-- Credit: @MBimrose
import OMAReductions.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R3
import Mathlib
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.List.OfFn
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# H1 of the two modular obstructions to the A245211 squarefree fixed point

Self-contained formalisation: the proven branch engines (branch 1 "same /
adjacent / non-adjacent"; branch 2 "one 9" / "two 3s", including `v_3 = 2` and the
`q ≡ 1 (mod l)` divisor congruence), followed by the counting/assembly layer that
derives the multiplier residue class of every token and dispatches the two
branches.  Everything is derived: no free token or multiplier hypotheses.
-/

open Finset Function
open OMA.R_OeisA245211_conjecture_R2 (baseProduct_lt large_prime squarefree_fixed_point_product)

namespace A245211B1

def cycleNext {r : ℕ} (i : Fin r) : Fin r :=
  ⟨(i.val + 1) % r, Nat.mod_lt _ (by have hi := i.isLt; omega)⟩


/-- The cyclic successor is `(· + 1)` in `Fin r`. -/
theorem cycleNext_eq_add_one {r : ℕ} [NeZero r] (i : Fin r) : cycleNext i = i + 1 := by
  apply Fin.ext
  simp [cycleNext, Fin.val_add, Nat.add_mod]

/-- The cyclic successor is bijective. -/
theorem cycleNext_bijective {r : ℕ} [NeZero r] : Function.Bijective (@cycleNext r) := by
  have hinj : Function.Injective (@cycleNext r) := by
    intro i j hij
    rw [cycleNext_eq_add_one, cycleNext_eq_add_one] at hij
    exact add_right_cancel hij
  exact Finite.injective_iff_bijective.mp hinj

/-- The cyclic successor commutes with transporting the index type. -/
theorem cycleNext_cast {a b : ℕ} [NeZero a] [NeZero b] (h : a = b) (i : Fin a) :
    cycleNext (Fin.cast h i) = Fin.cast h (cycleNext i) := by
  subst h
  apply Fin.ext
  rfl

section Core

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The product of `2 * p + 1` is invariant under a map that injects and
preserves a finite set. -/
theorem prod_step_of_inj (p : ι → ℕ) (f : ι → ι) (S : Finset ι)
    (hmap : ∀ i ∈ S, f i ∈ S)
    (hinj : ∀ i ∈ S, ∀ j ∈ S, f i = f j → i = j) :
    (∏ i ∈ S, (2 * p (f i) + 1)) = ∏ i ∈ S, (2 * p i + 1) := by
  have hsub : S.image f ⊆ S := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
    exact hmap i hi
  have hcard : (S.image f).card = S.card := card_image_of_injOn hinj
  have himg : S.image f = S := eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
  refine Finset.prod_bij (fun i _ => f i) (fun i hi => hmap i hi) ?_ ?_ (fun i hi => rfl)
  · exact fun a1 ha1 a2 ha2 heq => hinj a1 ha1 a2 ha2 heq
  · intro b hb
    rw [← himg] at hb
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hb
    exact ⟨a, ha, rfl⟩

/-- A nonempty set that a prime-divisibility map injects into itself must be
everything: the multiplier of the restricted product would otherwise exceed
`2 ^ card + 1`. -/
theorem invariant_eq_univ (p : ι → ℕ) (hp : ∀ i, (p i).Prime) (hi : Injective p)
    (hbalance : (∏ i, (2 * p i + 1)) = (2 ^ Fintype.card ι + 1) * ∏ i, p i)
    (f : ι → ι) (hf : ∀ i, p i ∣ 2 * p (f i) + 1)
    (S : Finset ι) (hS : S.Nonempty) (hmap : ∀ i ∈ S, f i ∈ S)
    (hinj : ∀ i ∈ S, ∀ j ∈ S, f i = f j → i = j) : S = univ := by
  classical
  have hSpos : 0 < ∏ i ∈ S, p i := prod_pos fun i _ => (hp i).pos
  have hdiv : (∏ i ∈ S, p i) ∣ ∏ i ∈ S, (2 * p (f i) + 1) :=
    Finset.prod_dvd_prod_of_dvd _ _ fun i _ => hf i
  obtain ⟨k, hk⟩ := hdiv
  have hper := prod_step_of_inj p f S hmap hinj
  have hk' : (∏ i ∈ S, (2 * p i + 1)) = k * ∏ i ∈ S, p i := by
    rw [← hper, hk, mul_comm]
  have hkmin : 2 ^ S.card + 1 ≤ k := by
    have hstrict := baseProduct_lt p S hS hp
    rw [hk'] at hstrict
    exact Nat.succ_le_of_lt ((Nat.mul_lt_mul_right hSpos).mp hstrict)
  let T : Finset ι := univ \ S
  have hcover : T ∪ S = univ := sdiff_union_of_subset (subset_univ S)
  have hdisj : Disjoint T S := disjoint_sdiff_self_left
  have hcard : Fintype.card ι = T.card + S.card := by
    rw [← card_union_of_disjoint hdisj, hcover, card_univ]
  have hremaining : (2 ^ Fintype.card ι + 1) * ∏ i ∈ T, p i =
      k * ∏ i ∈ T, (2 * p i + 1) := by
    have htotal := hbalance
    rw [← hcover, prod_union hdisj, prod_union hdisj, hk'] at htotal
    -- htotal : k * ∏_S p * ∏_T (2p+1) = (2^r+1) * (∏_S p * ∏_T p)
    apply Nat.eq_of_mul_eq_mul_right hSpos
    nlinarith only [htotal]
  by_contra hproper
  have hTne : T.Nonempty := by
    rcases T.eq_empty_or_nonempty with h | h
    · exfalso
      exact hproper (by rw [← hcover, h, empty_union])
    · exact h
  have hTpos : 0 < ∏ i ∈ T, p i := prod_pos fun i _ => (hp i).pos
  have hTbound : 2 ^ T.card * (∏ i ∈ T, p i) ≤ ∏ i ∈ T, (2 * p i + 1) := by
    rw [← prod_const, ← prod_mul_distrib]
    exact prod_le_prod' fun _ _ => Nat.le_succ _
  have htwo : 2 ≤ 2 ^ T.card := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (card_pos.mpr hTne)
  have hcancel : k * 2 ^ T.card ≤ 2 ^ Fintype.card ι + 1 := by
    have hineq : k * (2 ^ T.card * (∏ i ∈ T, p i)) ≤
        (2 ^ Fintype.card ι + 1) * ∏ i ∈ T, p i := by
      rw [hremaining]
      exact Nat.mul_le_mul_left k hTbound
    rw [← mul_assoc] at hineq
    exact Nat.le_of_mul_le_mul_right hineq hTpos
  have hlow : 2 ^ Fintype.card ι + 2 ≤ k * 2 ^ T.card := by
    have h1 : (2 ^ S.card + 1) * 2 ^ T.card ≤ k * 2 ^ T.card :=
      Nat.mul_le_mul_right _ hkmin
    have h2 : (2 ^ S.card + 1) * 2 ^ T.card = 2 ^ Fintype.card ι + 2 ^ T.card := by
      rw [add_mul, one_mul, ← pow_add, Nat.add_comm S.card T.card, ← hcard]
    rw [h2] at h1
    omega
  omega

/-- Pigeonhole plus a minimal-gap choice turn the successor map into a single
`cycleNext`-orbit on `Fin (card ι)`. -/
theorem successor_equiv (p : ι → ℕ) (hp : ∀ i, (p i).Prime) (hi : Injective p)
    (hbalance : (∏ i, (2 * p i + 1)) = (2 ^ Fintype.card ι + 1) * ∏ i, p i)
    (f : ι → ι) (hf : ∀ i, p i ∣ 2 * p (f i) + 1) (x : ι) :
    ∃ e : Fin (Fintype.card ι) → ι, Function.Bijective e ∧
      ∀ i, f (e i) = e (cycleNext i) := by
  classical
  obtain ⟨k1, k2, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun k : Fin (Fintype.card ι + 1) => f^[k.val] x) (by simp)
  have hvne : k1.val ≠ k2.val := fun hv => hne (Fin.ext hv)
  have hex : ∃ g, 0 < g ∧ ∃ a, f^[a] x = f^[a + g] x := by
    rcases Nat.lt_or_gt_of_ne hvne with h | h
    · refine ⟨k2.val - k1.val, by omega, k1.val, ?_⟩
      rw [show k1.val + (k2.val - k1.val) = k2.val by omega]
      exact heq
    · refine ⟨k1.val - k2.val, by omega, k2.val, ?_⟩
      rw [show k2.val + (k1.val - k2.val) = k1.val by omega]
      exact heq.symm
  set g' := Nat.find hex with hgdef
  have hg'pos : 0 < g' := (Nat.find_spec hex).1
  obtain ⟨a', ha'⟩ := (Nat.find_spec hex).2
  have hmin : ∀ m, m < g' → ¬ (0 < m ∧ ∃ a'', f^[a''] x = f^[a'' + m] x) :=
    fun m hm => Nat.find_min hex hm
  -- all iterates of the gap are distinct up to the exceptional shift
  have hiter : ∀ u v : ℕ, u ≤ g' → v ≤ g' → f^[a' + u] x = f^[a' + v] x →
      u = v ∨ (u = 0 ∧ v = g') ∨ (u = g' ∧ v = 0) := by
    intro u v hu hv he
    rcases le_total u v with h | h
    · rcases Nat.eq_or_lt_of_le h with heq0 | hlt0
      · left; omega
      · rcases Nat.lt_or_ge (v - u) g' with hlt | hge
        · exfalso
          exact hmin (v - u) hlt ⟨by omega, a' + u, by
            rw [show a' + u + (v - u) = a' + v by omega]; exact he⟩
        · right; left; omega
    · rcases Nat.eq_or_lt_of_le h with heq0 | hlt0
      · left; omega
      · rcases Nat.lt_or_ge (u - v) g' with hlt | hge
        · exfalso
          exact hmin (u - v) hlt ⟨by omega, a' + v, by
            rw [show a' + v + (u - v) = a' + u by omega]; exact he.symm⟩
        · right; right; omega
  let S : Finset ι := (Finset.range g').image (fun k => f^[a' + k] x)
  have hSmem : ∀ k, k < g' → f^[a' + k] x ∈ S := fun k hk =>
    mem_image_of_mem _ (mem_range.mpr hk)
  have hSne : S.Nonempty := ⟨_, hSmem 0 hg'pos⟩
  have hstep : ∀ k, f (f^[a' + k] x) = f^[a' + (k + 1)] x := by
    intro k
    rw [show a' + (k + 1) = (a' + k) + 1 by omega, Function.iterate_succ_apply']
  have hSmap : ∀ i ∈ S, f i ∈ S := by
    intro i hi
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hi
    have hk' : k < g' := mem_range.mp hk
    rcases Nat.lt_or_eq_of_le (show k + 1 ≤ g' by omega) with hlt | heq'
    · rw [hstep k]; exact hSmem (k + 1) hlt
    · rw [hstep k, heq', ← ha']
      exact hSmem 0 hg'pos
  have hSinj : ∀ i ∈ S, ∀ j ∈ S, f i = f j → i = j := by
    intro i hi j hj hfij
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hi
    obtain ⟨l, hl, rfl⟩ := mem_image.mp hj
    have hk' : k < g' := mem_range.mp hk
    have hl' : l < g' := mem_range.mp hl
    have hle1 : k + 1 ≤ g' := by omega
    have hle2 : l + 1 ≤ g' := by omega
    have heq2 : f^[a' + (k + 1)] x = f^[a' + (l + 1)] x := by
      rw [← hstep k, ← hstep l]; exact hfij
    have hkl : k = l := by
      rcases hiter (k + 1) (l + 1) hle1 hle2 heq2 with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · omega
      · omega
      · omega
    rw [hkl]
  have hS : S = univ := invariant_eq_univ p hp hi hbalance f hf S hSne hSmap hSinj
  have hcardg : Fintype.card ι = g' := by
    have h1 : S.card = g' := by
      rw [Finset.card_image_of_injOn]
      · simp
      · intro u hu v hv he
        have hu' : u < g' := mem_range.mp hu
        have hv' : v < g' := mem_range.mp hv
        rcases hiter u v (by omega) (by omega) he with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact h
        · omega
        · omega
    rw [← h1, hS, Finset.card_univ]
  refine ⟨fun i : Fin (Fintype.card ι) => f^[a' + i.val] x, ?_, ?_⟩
  · constructor
    · intro i j hij
      have hi' : i.val < g' := by have := i.isLt; omega
      have hj' : j.val < g' := by have := j.isLt; omega
      have hle1 : i.val ≤ g' := by omega
      have hle2 : j.val ≤ g' := by omega
      have hij' : i.val = j.val := by
        rcases hiter i.val j.val hle1 hle2 hij with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact h
        · omega
        · omega
      exact Fin.ext hij'
    · intro y
      have hy : y ∈ S := by rw [hS]; exact mem_univ y
      obtain ⟨k, hk, hky⟩ := mem_image.mp hy
      have hk' : k < g' := mem_range.mp hk
      exact ⟨⟨k, by rw [hcardg]; exact hk'⟩, hky⟩
  · intro i
    show f (f^[a' + i.val] x) = f^[a' + (cycleNext i).val] x
    rw [hstep i.val]
    rcases Nat.lt_or_ge (i.val + 1) g' with hlt | hge
    · have hmod : (cycleNext i).val = i.val + 1 := by
        simp only [cycleNext, hcardg, Nat.mod_eq_of_lt hlt]
      rw [hmod]
    · have hnat : i.val + 1 = Fintype.card ι := by have := i.isLt; omega
      have hzero : (cycleNext i).val = 0 := by
        show (i.val + 1) % Fintype.card ι = 0
        rw [hnat, Nat.mod_self]
      rw [hzero, Nat.add_zero]
      rw [show a' + (i.val + 1) = a' + g' by omega]
      exact (ha').symm

/-- The Fin-form prime product cycle: every prime of the product equation sits on
one `cycleNext`-orbit with multipliers whose product is the RHS. -/
theorem cycle_fin [Nonempty ι] (p : ι → ℕ) (hp : ∀ i, (p i).Prime) (hi : Injective p)
    (hsize : 2 ≤ Fintype.card ι)
    (hbalance : (∏ i, (2 * p i + 1)) = (2 ^ Fintype.card ι + 1) * ∏ i, p i) :
    ∃ P d : Fin (Fintype.card ι) → ℕ,
      (∀ i, (P i).Prime ∧ 2 ^ (Fintype.card ι - 1) < P i) ∧
      (∀ i, 2 * P (cycleNext i) + 1 = d i * P i) ∧
      (∏ i, d i) = 2 ^ Fintype.card ι + 1 := by
  classical
  haveI : NeZero (Fintype.card ι) := ⟨by omega⟩
  have hfactor : ∀ i, ∃ j, p i ∣ 2 * p j + 1 := by
    intro i
    have hdiv : p i ∣ ∏ j, (2 * p j + 1) := by
      rw [hbalance]
      exact dvd_mul_of_dvd_right (dvd_prod_of_mem p (mem_univ i)) _
    obtain ⟨j, -, hj⟩ := ((hp i).prime.dvd_finsetProd_iff
      (fun j => 2 * p j + 1)).mp hdiv
    exact ⟨j, hj⟩
  choose f hf using hfactor
  obtain ⟨e, hbij, he⟩ := successor_equiv p hp hi hbalance f hf (Classical.arbitrary ι)
  choose d hd using hf
  have hbalance' : (∏ i : Fin (Fintype.card ι), (2 * p (e i) + 1)) =
      (2 ^ Fintype.card ι + 1) * ∏ i : Fin (Fintype.card ι), p (e i) := by
    rw [hbij.prod_comp (fun i => 2 * p i + 1), hbij.prod_comp p]
    exact hbalance
  refine ⟨fun i => p (e i), fun i => d (e i), ?_, ?_, ?_⟩
  · intro i
    exact ⟨hp _, large_prime p hp hsize hbalance _⟩
  · intro i
    change 2 * p (e (cycleNext i)) + 1 = d (e i) * p (e i)
    rw [← he i, hd (e i), mul_comm]
  · have hmul : (∏ i : Fin (Fintype.card ι), (2 * p (e (cycleNext i)) + 1)) =
        (∏ i, d (e i)) * ∏ i, p (e i) := by
      rw [← prod_mul_distrib]
      apply prod_congr rfl
      intro i _
      rw [← he i, hd (e i), mul_comm]
    rw [cycleNext_bijective.prod_comp (fun i => 2 * p (e i) + 1)] at hmul
    rw [hbalance'] at hmul
    exact (Nat.eq_of_mul_eq_mul_right
      (show 0 < ∏ i, p (e i) from prod_pos fun i _ => (hp (e i)).pos) hmul).symm

/-- The same cycle, extracted from a squarefree fixed point. -/
theorem squarefree_cycle' {n r : ℕ} (hs : Squarefree n)
    (ha : OeisA245211.a n = n) (hr : n.primeFactors.card = r) (hr3 : 3 ≤ r) :
    ∃ p d : Fin r → ℕ,
      (∀ i, (p i).Prime ∧ 2 ^ (r - 1) < p i) ∧
      (∀ i, 2 * p (cycleNext i) + 1 = d i * p i) ∧
      (∏ i, d i) = 2 ^ r + 1 := by
  classical
  have hne : n.primeFactors.Nonempty := Finset.card_pos.mp (by rw [hr]; omega)
  letI : Nonempty ↥(n.primeFactors) := hne.to_subtype
  have hcp : Fintype.card ↥(n.primeFactors) = r := by simpa using hr
  haveI : NeZero r := ⟨by omega⟩
  haveI : NeZero (Fintype.card ↥(n.primeFactors)) := ⟨by omega⟩
  have hsize : 2 ≤ Fintype.card ↥(n.primeFactors) := by omega
  have hbalance : (∏ i : ↥(n.primeFactors), (2 * ((i : ℕ)) + 1)) =
      (2 ^ Fintype.card ↥(n.primeFactors) + 1) *
        ∏ i : ↥(n.primeFactors), ((i : ℕ)) := by
    calc
      (∏ i : ↥(n.primeFactors), (2 * ((i : ℕ)) + 1)) =
          ∏ q ∈ n.primeFactors, (2 * q + 1) :=
        Finset.prod_coe_sort _ (fun q => 2 * q + 1)
      _ = (2 ^ n.primeFactors.card + 1) * ∏ q ∈ n.primeFactors, q :=
        squarefree_fixed_point_product hs ha
      _ = (2 ^ Fintype.card ↥(n.primeFactors) + 1) *
          ∏ i : ↥(n.primeFactors), ((i : ℕ)) := by
        rw [Fintype.card_coe]
        exact congrArg (fun v : ℕ => (2 ^ n.primeFactors.card + 1) * v)
          (Finset.prod_coe_sort _ (fun q => q)).symm
  obtain ⟨P, d, hP, hrec, hprod⟩ := cycle_fin
    (fun i : ↥(n.primeFactors) => (i : ℕ))
    (fun i => Nat.prime_of_mem_primeFactors i.property) Subtype.val_injective hsize hbalance
  have hτbij : Function.Bijective (Fin.cast hcp.symm) := by
    constructor
    · intro i j hij
      exact Fin.ext (by simpa using congrArg Fin.val hij)
    · intro j
      refine ⟨Fin.cast hcp j, ?_⟩
      apply Fin.ext
      rfl
  refine ⟨fun i => P (Fin.cast hcp.symm i), fun i => d (Fin.cast hcp.symm i), ?_, ?_, ?_⟩
  · intro i
    have h := hP (Fin.cast hcp.symm i)
    rw [show Fintype.card ↥(n.primeFactors) - 1 = r - 1 by omega] at h
    exact h
  · intro i
    have h := hrec (Fin.cast hcp.symm i)
    rw [cycleNext_cast hcp.symm i] at h
    exact h
  · calc
      (∏ i, d (Fin.cast hcp.symm i)) = ∏ j, d j := hτbij.prod_comp d
      _ = 2 ^ Fintype.card ↥(n.primeFactors) + 1 := hprod
      _ = 2 ^ r + 1 := by rw [hcp]

/-- The product of the list entries allocated to a single index. -/
def tokenMult {ι : Type*} [DecidableEq ι] (L : List ℕ) (pos : Fin L.length → ι) (i : ι) : ℕ :=
  ∏ j : Fin L.length, if pos j = i then L.get j else 1

/-- Splitting the multiplier at the head of the list. -/
theorem tokenMult_cons {ι : Type*} [DecidableEq ι] (a : ℕ) (L : List ℕ)
    (pos0 : ι) (pos : Fin L.length → ι) (i : ι) :
    tokenMult (a :: L) (Fin.cons pos0 pos) i = (if pos0 = i then a else 1) * tokenMult L pos i := by
  simp only [tokenMult, List.length_cons, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
    List.get_cons_zero, List.get_cons_succ]
  split <;> simp

/-- Every prime factorization of the total product can be allocated to the indices so
that each index receives exactly its own factor. -/
theorem allocate_tokens {ι : Type*} [Fintype ι] [DecidableEq ι] (L : List ℕ)
    (hL : ∀ q ∈ L, q.Prime) (d : ι → ℕ) (hprod : (∏ i, d i) = L.prod) :
    ∃ pos : Fin L.length → ι, ∀ i, d i = tokenMult L pos i := by
  classical
  revert d
  induction L with
  | nil =>
    intro d hprod
    have h1 : ∀ i, d i = 1 := by
      intro i
      have hdvd : d i ∣ ∏ j, d j := Finset.dvd_prod_of_mem d (Finset.mem_univ i)
      rw [hprod] at hdvd
      simpa using hdvd
    exact ⟨fun j => j.elim0, fun i => by simp [tokenMult, h1 i]⟩
  | cons a L ih =>
    intro d hprod
    have ha : a.Prime := hL a (by simp)
    have htail : ∀ q ∈ L, q.Prime := fun q hq => hL q (by simp [hq])
    have hdiv : a ∣ ∏ i, d i := by rw [hprod]; exact dvd_mul_right a _
    obtain ⟨i₀, -, hi₀⟩ := (ha.prime.dvd_finsetProd_iff d).mp hdiv
    obtain ⟨c, hc⟩ : ∃ c, d i₀ = a * c := hi₀
    let d' : ι → ℕ := Function.update d i₀ c
    have hd'prod : (∏ i, d' i) = L.prod := by
      have hsplit := Finset.mul_prod_erase (Finset.univ : Finset ι) d (Finset.mem_univ i₀)
      rw [hprod, List.prod_cons, hc] at hsplit
      have hgoal : c * ∏ x ∈ (Finset.univ : Finset ι).erase i₀, d x = L.prod := by
        have : a * (c * ∏ x ∈ (Finset.univ : Finset ι).erase i₀, d x) = a * L.prod := by
          rw [← hsplit]; ring
        exact Nat.eq_of_mul_eq_mul_left ha.pos this
      rw [Finset.prod_update_of_mem (Finset.mem_univ i₀), Finset.sdiff_singleton_eq_erase]
      exact hgoal
    obtain ⟨pos, hpos⟩ := ih htail d' hd'prod
    refine ⟨Fin.cons i₀ pos, fun i => ?_⟩
    rw [tokenMult_cons]
    by_cases h : i = i₀
    · subst h
      rw [if_pos rfl, hc]
      have h3 := hpos i
      rw [show d' i = c from Function.update_self i c d] at h3
      rw [h3]
    · rw [if_neg (Ne.symm h), one_mul]
      have h3 := hpos i
      rw [show d' i = d i from Function.update_of_ne h c d] at h3
      exact h3

/-- Moving the origin of a finite cycle commutes with cyclic successor. -/
theorem cycleNext_add {r : ℕ} [NeZero r] (i s : Fin r) : cycleNext (i + s) = cycleNext i + s := by
  rw [cycleNext_eq_add_one, cycleNext_eq_add_one, add_right_comm]

/-- Translate all cycle positions so that a chosen token sits at zero; the prime
bound and the exact integer recurrence are preserved. -/
theorem normalize_token_cycle {r : ℕ} [NeZero r] (L : List ℕ) (pos : Fin L.length → Fin r)
    (p : Fin r → ℕ) (j₀ : Fin L.length) (hp : ∀ i, (p i).Prime ∧ 2 ^ (r - 1) < p i)
    (hrec : ∀ i, 2 * p (cycleNext i) + 1 = tokenMult L pos i * p i) :
    ∃ pos' : Fin L.length → Fin r, ∃ p' : Fin r → ℕ,
      pos' j₀ = 0 ∧ (∀ i, (p' i).Prime ∧ 2 ^ (r - 1) < p' i) ∧
      (∀ i, 2 * p' (cycleNext i) + 1 = tokenMult L pos' i * p' i) := by
  let s := pos j₀
  refine ⟨fun j => pos j - s, fun i => p (i + s), ?_, ?_, ?_⟩
  · show pos j₀ - s = 0
    simp [s]
  · intro i
    exact hp (i + s)
  · intro i
    simp only []
    rw [← cycleNext_add i s, hrec]
    congr 1
    unfold tokenMult
    apply prod_congr rfl
    intro j _
    simp only [sub_eq_iff_eq_add]

/-- A squarefree fixed point gives a normalized prime-token cycle as soon as the
prescribed multiplier product is factored into a list of primes. -/
theorem squarefree_token_cycle' {n r : ℕ} [NeZero r] (hs : Squarefree n)
    (ha : OeisA245211.a n = n)
    (hr : n.primeFactors.card = r) (hr3 : 3 ≤ r) (L : List ℕ) (hL : ∀ q ∈ L, q.Prime)
    (hfactor : L.prod = 2 ^ r + 1) (j₀ : Fin L.length) :
    ∃ pos : Fin L.length → Fin r, ∃ p : Fin r → ℕ, pos j₀ = 0 ∧
      (∀ i, (p i).Prime ∧ 2 ^ (r - 1) < p i) ∧
      (∀ i, 2 * p (cycleNext i) + 1 = tokenMult L pos i * p i) := by
  classical
  obtain ⟨p, d, hp, hrec, hprod⟩ := squarefree_cycle' hs ha hr hr3
  have hd : (∏ i, d i) = L.prod := by rw [hprod, hfactor]
  obtain ⟨pos, hpos⟩ := allocate_tokens L hL d hd
  have hcycle : ∀ i, 2 * p (cycleNext i) + 1 = tokenMult L pos i * p i := by
    intro i
    rw [hrec i, hpos i]
  obtain ⟨pos', p', h0, hp', hrec'⟩ := normalize_token_cycle L pos p j₀ hp hcycle
  exact ⟨pos', p', h0, hp', hrec'⟩

/-- A token product whose entries are all `1` modulo `m` is `1` modulo `m`. -/
theorem tokenMult_mod_one {ι : Type*} [DecidableEq ι] {m : ℕ} (hm : 1 < m) (L : List ℕ)
    (hL : ∀ q ∈ L, q % m = 1) (pos : Fin L.length → ι) (i : ι) :
    tokenMult L pos i % m = 1 := by
  have hcast : (tokenMult L pos i : ZMod m) = 1 := by
    unfold tokenMult
    push_cast
    refine Finset.prod_eq_one (fun j _ => ?_)
    split_ifs with h
    · have hq := hL _ (List.get_mem L j)
      have h' : (L.get j : ZMod m) = ((1 : ℕ) : ZMod m) :=
        (ZMod.natCast_eq_natCast_iff' (L.get j) 1 m).mpr (by rw [hq, Nat.mod_eq_of_lt hm])
      simpa using h'
    · norm_num
  have h1 : (tokenMult L pos i : ZMod m) = ((1 : ℕ) : ZMod m) := by simpa using hcast
  rw [(ZMod.natCast_eq_natCast_iff' (tokenMult L pos i) 1 m).mp h1, Nat.mod_eq_of_lt hm]

/-! ### The mod-3 walk: the two `3`-factors cannot sit at non-adjacent positions

Every `p i` is a prime `> 3` (in the H1 use `p i > m > 4`), so `(p i : ZMod 3) ≠ 0`.
Reducing `2 * p (cycleNext i) + 1 = c i * p i` mod 3 gives a walk on `{1, 2}`:
`c i ≡ 0` forces the next value to be `1`, `c i ≡ 1` sends `1` to `0` (impossible) and
fixes `2`, `c i ≡ 2` sends `1` to `2` and `2` to `0`.  Hence a position followed by a
`c ≡ 1` position cannot carry the value `1`, i.e. every successor of a `c ≡ 0` position
has `c ≡ 0` or `c ≡ 2`.  In H1 the token list is `3 :: 3 :: e :: L` with `e ≡ 2` and
`L ≡ 1 (mod 3)`, so there are exactly two positions with `c ≡ 0` (the two `3`-tokens,
possibly equal) and exactly one position `J` with `c ≡ 2`.  If the two `3`-tokens sit at
adjacent positions `a`, `a + 1` then `cycleNext a = a + 1` and `cycleNext (a+1) = J`; if
they sit at distinct non-adjacent positions the successor of each must be `J`, forcing
both to be `J`, hence `a = b` — contradiction.  (The same-position case is not excluded
here; it is killed by the mod-`m` walk, see `branch1_same`.) -/

theorem mod3_ne_zero {r : ℕ} (p : Fin r → ℕ) (hp : ∀ i, (p i).Prime) (hl : ∀ i, 3 < p i)
    (i : Fin r) : (p i : ZMod 3) ≠ 0 := by
  intro h
  have h' : (p i : ZMod 3) = ((0 : ℕ) : ZMod 3) := h
  rw [ZMod.natCast_eq_natCast_iff'] at h'
  have hd : p i % 3 = 0 := by simpa using h'
  have heq : p i = 3 := (hp i).dvd_iff_eq (by norm_num : 3 ≠ 1) |>.mp (Nat.dvd_of_mod_eq_zero hd)
  have h3 := hl i
  omega

/-- A `c i ≡ 0 (mod 3)` position forces the next walk value to be `1`. -/
theorem mod3_step_zero {r : ℕ} (p c : Fin r → ℕ)
    (hrec : ∀ i, 2 * p (cycleNext i) + 1 = c i * p i) (i : Fin r) (hc : c i % 3 = 0) :
    (p (cycleNext i) : ZMod 3) = 1 := by
  have h : (2 : ZMod 3) * (p (cycleNext i) : ZMod 3) + 1 = (c i : ZMod 3) * (p i : ZMod 3) := by
    have h' := congrArg (fun n : ℕ => (n : ZMod 3)) (hrec i)
    simpa using h'
  have hc0 : (c i : ZMod 3) = 0 := by
    have h' : (c i : ZMod 3) = ((0 : ℕ) : ZMod 3) := by
      rw [ZMod.natCast_eq_natCast_iff']; simpa using hc
    exact h'
  rw [hc0, zero_mul] at h
  have hy : (2 : ZMod 3) * (p (cycleNext i) : ZMod 3) = -1 := add_eq_zero_iff_eq_neg.mp h
  calc (p (cycleNext i) : ZMod 3) = 1 * (p (cycleNext i) : ZMod 3) := by ring
    _ = ((2 : ZMod 3) * 2) * (p (cycleNext i) : ZMod 3) := by rw [show (2 : ZMod 3) * 2 = 1 by decide]
    _ = 2 * (2 * (p (cycleNext i) : ZMod 3)) := by ring
    _ = 2 * (-1) := by rw [hy]
    _ = 1 := by decide

/-- At a `c i ≡ 1 (mod 3)` position the walk value cannot be `1`. -/
theorem mod3_step_one {r : ℕ} (p c : Fin r → ℕ) (hp : ∀ i, (p i).Prime) (hl : ∀ i, 3 < p i)
    (hrec : ∀ i, 2 * p (cycleNext i) + 1 = c i * p i) (i : Fin r)
    (hc : c i % 3 = 1) (hy : (p i : ZMod 3) = 1) : False := by
  have h : (2 : ZMod 3) * (p (cycleNext i) : ZMod 3) + 1 = (c i : ZMod 3) * (p i : ZMod 3) := by
    have h' := congrArg (fun n : ℕ => (n : ZMod 3)) (hrec i)
    simpa using h'
  have hc1 : (c i : ZMod 3) = 1 := by
    have h' : (c i : ZMod 3) = ((1 : ℕ) : ZMod 3) := by
      rw [ZMod.natCast_eq_natCast_iff']; simpa using hc
    exact h'
  rw [hc1, one_mul, hy] at h
  have h2 : (2 : ZMod 3) * (p (cycleNext i) : ZMod 3) = 0 := by
    have hh := congrArg (fun t : ZMod 3 => t - 1) h
    simpa using hh
  have hzero : (p (cycleNext i) : ZMod 3) = 0 := by
    calc (p (cycleNext i) : ZMod 3) = 1 * (p (cycleNext i) : ZMod 3) := by ring
      _ = ((2 : ZMod 3) * 2) * (p (cycleNext i) : ZMod 3) := by rw [show (2 : ZMod 3) * 2 = 1 by decide]
      _ = 2 * (2 * (p (cycleNext i) : ZMod 3)) := by ring
      _ = 0 := by rw [h2, mul_zero]
  exact mod3_ne_zero p hp hl (cycleNext i) hzero

/-- `cycleNext` has no fixed point when `1 < r`. -/
theorem cycleNext_ne_self {r : ℕ} (hr1 : 1 < r) (x : Fin r) : cycleNext x ≠ x := by
  intro hxx
  have hmod : (x.val + 1) % r = x.val := by
    have := congrArg Fin.val hxx
    simpa [cycleNext] using this
  by_cases hc : x.val + 1 < r
  · rw [Nat.mod_eq_of_lt hc] at hmod; omega
  · have hxr : x.val + 1 = r := by have := x.isLt; omega
    rw [hxr, Nat.mod_self] at hmod; omega

/-- **Branch 1, non-adjacent `3`-tokens.** Two distinct non-adjacent positions
`a`, `b` with `c a ≡ c b ≡ 0 (mod 3)`, no other position `≡ 0`, and at most one
position `≡ 2` are impossible. -/
theorem branch1_mod3 {r : ℕ} [NeZero r] (p c : Fin r → ℕ) (hp : ∀ i, (p i).Prime)
    (hl : ∀ i, 3 < p i) (hrec : ∀ i, 2 * p (cycleNext i) + 1 = c i * p i)
    (a b J : Fin r) (hab : a ≠ b) (hna : cycleNext a ≠ b) (hnb : cycleNext b ≠ a)
    (hca : c a % 3 = 0) (hcb : c b % 3 = 0)
    (honly : ∀ i, c i % 3 = 0 → i = a ∨ i = b)
    (hJ : ∀ i, c i % 3 = 2 → i = J) (hr1 : 1 < r) : False := by
  have key : ∀ x : Fin r, c x % 3 = 0 →
      cycleNext x = a ∨ cycleNext x = b ∨ cycleNext x = J := by
    intro x hx
    have hy : (p (cycleNext x) : ZMod 3) = 1 := mod3_step_zero p c hrec x hx
    have hlt : c (cycleNext x) % 3 < 3 := Nat.mod_lt _ (by norm_num)
    have hnot1 : c (cycleNext x) % 3 ≠ 1 := fun h1 => mod3_step_one p c hp hl hrec _ h1 hy
    have hcase : c (cycleNext x) % 3 = 0 ∨ c (cycleNext x) % 3 = 2 := by omega
    rcases hcase with h0 | h2
    · rcases honly _ h0 with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (hJ _ h2))
  have h1 : cycleNext a = J := by
    rcases key a hca with h | h | h
    · exact absurd h (cycleNext_ne_self hr1 a)
    · exact absurd h hna
    · exact h
  have h2 : cycleNext b = J := by
    rcases key b hcb with h | h | h
    · exact absurd h hnb
    · exact absurd h (cycleNext_ne_self hr1 b)
    · exact h
  exact hab (cycleNext_bijective.injective (by rw [h1, h2]))

end Core


theorem cycleNext_val {r : ℕ} (i : Fin r) : (cycleNext i).val = (i.val + 1) % r := rfl

/-- The index `i ↦ i mod r` is compatible with the cyclic successor. -/
theorem cycleNext_modIndex {r : ℕ} [NeZero r] (hr2 : 1 < r) (i : ℕ) :
    cycleNext ⟨i % r, Nat.mod_lt _ (Nat.pos_of_neZero r)⟩
      = ⟨(i + 1) % r, Nat.mod_lt _ (Nat.pos_of_neZero r)⟩ := by
  apply Fin.ext
  simp only [cycleNext_val]
  rw [Nat.add_mod i 1 r, Nat.mod_eq_of_lt hr2]

/-- **Forced closed form of the walk.**  Under the cyclic recurrence with the
`9`-step at `0` and neutral steps elsewhere, `2^k * y k = 9 * y 0 + 1 - 2^k`
for every `1 ≤ k ≤ r`. -/
theorem walk_forced {r m : ℕ} [NeZero r] (hr2 : 1 < r) (hm : m.Prime)
    (p c : Fin r → ℕ)
    (hrec : ∀ i, 2 * p (cycleNext i) + 1 = c i * p i)
    (h9 : c 0 % m = 9 % m) (h1 : ∀ i, i ≠ 0 → c i % m = 1) :
    ∀ k, 1 ≤ k → k ≤ r →
      (2 : ZMod m) ^ k * ((p ⟨k % r, Nat.mod_lt _ (Nat.pos_of_neZero r)⟩ : ℕ) : ZMod m)
        = 9 * ((p 0 : ℕ) : ZMod m) + 1 - (2 : ZMod m) ^ k := by
  have hr0 : 0 < r := Nat.pos_of_neZero r
  -- congruence bookkeeping: the multipliers, reduced modulo `m`
  have hCone : ∀ i : ℕ, i % r ≠ 0 →
      ((c ⟨i % r, Nat.mod_lt _ hr0⟩ : ℕ) : ZMod m) = 1 := by
    intro i hi
    have hfin : (⟨i % r, Nat.mod_lt _ hr0⟩ : Fin r) ≠ 0 := by
      intro hcon
      apply hi
      have : (⟨i % r, Nat.mod_lt _ hr0⟩ : Fin r).val = (0 : Fin r).val := by rw [hcon]
      simpa using this
    have hc := h1 _ hfin
    have h1lt : 1 < m := Nat.Prime.one_lt hm
    have hmod : c ⟨i % r, Nat.mod_lt _ hr0⟩ % m = 1 % m := by
      rw [hc, Nat.mod_eq_of_lt h1lt]
    rw [← ZMod.natCast_mod (c ⟨i % r, Nat.mod_lt _ hr0⟩) m, hmod, ZMod.natCast_mod,
      Nat.cast_one]
  have hC0 : ((c ⟨0 % r, Nat.mod_lt _ hr0⟩ : ℕ) : ZMod m) = 9 := by
    have hidx : (⟨0 % r, Nat.mod_lt _ hr0⟩ : Fin r) = 0 := Fin.ext (by simp)
    have h9' : c ⟨0 % r, Nat.mod_lt _ hr0⟩ % m = 9 % m := by rw [hidx]; exact h9
    rw [← ZMod.natCast_mod (c ⟨0 % r, Nat.mod_lt _ hr0⟩) m, h9', ZMod.natCast_mod,
      Nat.cast_ofNat]
  -- one step of the walk
  have step : ∀ i : ℕ,
      2 * ((p ⟨(i + 1) % r, Nat.mod_lt _ hr0⟩ : ℕ) : ZMod m)
        = ((c ⟨i % r, Nat.mod_lt _ hr0⟩ : ℕ) : ZMod m)
            * ((p ⟨i % r, Nat.mod_lt _ hr0⟩ : ℕ) : ZMod m) - 1 := by
    intro i
    have h := hrec ⟨i % r, Nat.mod_lt _ hr0⟩
    rw [cycleNext_modIndex hr2] at h
    have hcast : ((2 * p ⟨(i + 1) % r, Nat.mod_lt _ hr0⟩ + 1 : ℕ) : ZMod m)
        = ((c ⟨i % r, Nat.mod_lt _ hr0⟩ * p ⟨i % r, Nat.mod_lt _ hr0⟩ : ℕ) : ZMod m) := by
      rw [h]
    push_cast at hcast
    linear_combination hcast
  -- the induction
  have key : ∀ k, 1 ≤ k → k ≤ r →
      (2 : ZMod m) ^ k * ((p ⟨k % r, Nat.mod_lt _ hr0⟩ : ℕ) : ZMod m)
        = 9 * ((p 0 : ℕ) : ZMod m) + 1 - (2 : ZMod m) ^ k := by
    intro k
    induction k with
    | zero => intro h1k; omega
    | succ j ih =>
      intro hk1 hkr
      rcases Nat.eq_zero_or_pos j with hj | hj
      · subst hj
        have hidx0 : ((p ⟨0 % r, Nat.mod_lt _ hr0⟩ : ℕ) : ZMod m)
            = ((p 0 : ℕ) : ZMod m) := by
          have : (⟨0 % r, Nat.mod_lt _ hr0⟩ : Fin r) = 0 := Fin.ext (by simp)
          rw [this]
        have h := step 0
        rw [hC0] at h
        rw [pow_one, h, hidx0]
        ring
      · have hjlt : j < r := by omega
        have ihj : (2 : ZMod m) ^ j * ((p ⟨j % r, Nat.mod_lt _ hr0⟩ : ℕ) : ZMod m)
            = 9 * ((p 0 : ℕ) : ZMod m) + 1 - (2 : ZMod m) ^ j := ih (by omega) (by omega)
        have hCj : ((c ⟨j % r, Nat.mod_lt _ hr0⟩ : ℕ) : ZMod m) = 1 := by
          apply hCone
          rw [Nat.mod_eq_of_lt hjlt]
          omega
        have h := step j
        rw [hCj, one_mul] at h
        have hpow : (2 : ZMod m) ^ (j + 1) = (2 : ZMod m) ^ j * 2 := by rw [pow_succ]
        have hkeyeq : (2 : ZMod m) ^ (j + 1)
              * ((p ⟨(j + 1) % r, Nat.mod_lt _ hr0⟩ : ℕ) : ZMod m)
            = (2 : ZMod m) ^ j
              * (((p ⟨j % r, Nat.mod_lt _ hr0⟩ : ℕ) : ZMod m) - 1) := by
          rw [hpow, show (2 : ZMod m) ^ j * 2
                * ((p ⟨(j + 1) % r, Nat.mod_lt _ hr0⟩ : ℕ) : ZMod m)
              = (2 : ZMod m) ^ j
                * (2 * ((p ⟨(j + 1) % r, Nat.mod_lt _ hr0⟩ : ℕ) : ZMod m)) by ring, h]
        rw [hkeyeq, mul_sub, mul_one, ihj, hpow]
        ring
  exact key

/-- **Branch 1 with both factors of three in one multiplier.**  The forced walk
reaches `y 6 = 0`, which a prime `p 6 > m` cannot satisfy. -/
theorem branch1_same_mod {r m : ℕ} [NeZero r] (hr : 6 < r) (hm : m.Prime)
    (hm2 : m ≤ 2 ^ (r - 1)) (h4 : 2 ^ (r - 1) % m = 4) (h32 : 32 % m ≠ 0)
    (p c : Fin r → ℕ) (hp : ∀ i, (p i).Prime) (hl : ∀ i, m < p i)
    (hrec : ∀ i, 2 * p (cycleNext i) + 1 = c i * p i)
    (h9 : c 0 % m = 9 % m) (h1 : ∀ i, i ≠ 0 → c i % m = 1) : False := by
  have hr0 : 0 < r := by omega
  haveI : Fact m.Prime := ⟨hm⟩
  have hmpos : 0 < m := hm.pos
  have h4lt : 4 < m := by
    have := Nat.mod_lt (2 ^ (r - 1)) hmpos
    omega
  have h2ne : (2 : ZMod m) ≠ 0 := by
    intro h
    have hdvd : m ∣ 2 := (ZMod.natCast_eq_zero_iff 2 m).mp h
    have := Nat.le_of_dvd (by norm_num) hdvd
    omega
  -- `2^(r-1) ≡ 4`, hence `2^r ≡ 8`
  have h4z : (2 : ZMod m) ^ (r - 1) = 4 := by
    have hcast : ((2 ^ (r - 1) : ℕ) : ZMod m) = (2 : ZMod m) ^ (r - 1) := by push_cast; ring
    rw [← hcast]
    have hmod : 2 ^ (r - 1) % m = 4 % m := by rw [h4, Nat.mod_eq_of_lt h4lt]
    rw [← ZMod.natCast_mod (2 ^ (r - 1)) m, hmod, ZMod.natCast_mod, Nat.cast_ofNat]
  have h2r : (2 : ZMod m) ^ r = 8 := by
    have hrs : r = (r - 1) + 1 := by omega
    rw [hrs, pow_succ, h4z]; norm_num
  -- `y r = y 0`
  have hPr : ((p ⟨r % r, Nat.mod_lt _ hr0⟩ : ℕ) : ZMod m)
      = ((p 0 : ℕ) : ZMod m) := by
    have hfin : (⟨r % r, Nat.mod_lt _ hr0⟩ : Fin r) = (0 : Fin r) := by
      apply Fin.ext; simp
    rw [hfin]
  -- closure: `y 0 = 7`
  have hmain := walk_forced (by omega : 1 < r) hm p c hrec h9 h1 r (by omega) le_rfl
  rw [hPr, h2r] at hmain
  have hP0 : ((p 0 : ℕ) : ZMod m) = 7 := by linear_combination -hmain
  -- six steps force `y 6 = 0`
  have h6 := walk_forced (by omega : 1 < r) hm p c hrec h9 h1 6 (by norm_num) (by omega)
  rw [hP0] at h6
  have hzero : (2 : ZMod m) ^ 6 * ((p ⟨6 % r, Nat.mod_lt _ hr0⟩ : ℕ) : ZMod m) = 0 := by
    rw [h6]; norm_num
  have hP6 : ((p ⟨6 % r, Nat.mod_lt _ hr0⟩ : ℕ) : ZMod m) = 0 := by
    rcases mul_eq_zero.mp hzero with h | h
    · exact absurd h (pow_ne_zero 6 h2ne)
    · exact h
  -- a prime `> m` is not `0` modulo `m`
  have hdiv : m ∣ p ⟨6 % r, Nat.mod_lt _ hr0⟩ :=
    (ZMod.natCast_eq_zero_iff _ m).mp hP6
  have hprime := hp ⟨6 % r, Nat.mod_lt _ hr0⟩
  have hmeq : m = p ⟨6 % r, Nat.mod_lt _ hr0⟩ := by
    rcases (Nat.dvd_prime hprime).mp hdiv with h | h
    · omega
    · exact h
  have := hl ⟨6 % r, Nat.mod_lt _ hr0⟩
  omega

/-- `branch1_same` restated in the **exact signature of the reduction step** (no
`[NeZero r]` binder, `⟨0, by omega⟩` index), for direct assembly. -/
theorem branch1_same' {r m : ℕ} (hr : 6 < r) (hm : m.Prime)
    (hm2 : m ≤ 2 ^ (r - 1)) (h4 : 2 ^ (r - 1) % m = 4) (h32 : 32 % m ≠ 0)
    (p c : Fin r → ℕ) (hp : ∀ i, (p i).Prime) (hl : ∀ i, m < p i)
    (hrec : ∀ i, 2 * p (cycleNext i) + 1 = c i * p i)
    (h9 : c ⟨0, by omega⟩ % m = 9 % m)
    (h1 : ∀ i, i ≠ ⟨0, by omega⟩ → c i % m = 1) : False := by
  haveI : NeZero r := ⟨by omega⟩
  have h0eq : (⟨0, by omega⟩ : Fin r) = 0 := Fin.ext (by simp)
  refine branch1_same_mod hr hm hm2 h4 h32 p c hp hl hrec ?_ ?_
  · simpa [h0eq] using h9
  · intro i hi
    exact h1 i (by simpa [h0eq] using hi)


/-! ### Splitting the three leading tokens -/

theorem fin_three_cons {n : ℕ} {ι : Type*} (pos : Fin (n + 3) → ι) :
    pos = Fin.cons (pos ⟨0, by omega⟩)
      (Fin.cons (pos ⟨1, by omega⟩)
        (Fin.cons (pos ⟨2, by omega⟩)
          (fun j : Fin n => pos ⟨j.val + 3, by have := j.isLt; omega⟩))) := by
  conv_lhs => rw [← Fin.cons_self_tail pos]
  conv_lhs => rw [← Fin.cons_self_tail (Fin.tail pos)]
  conv_lhs => rw [← Fin.cons_self_tail (Fin.tail (Fin.tail pos))]
  rfl

theorem tokenMult_three {ι : Type*} [DecidableEq ι] (a b d : ℕ) (L' : List ℕ)
    (pos : Fin (L'.length + 3) → ι) (i : ι) :
    tokenMult (a :: b :: d :: L') pos i =
      (if pos ⟨0, by omega⟩ = i then a else 1) *
      (if pos ⟨1, by omega⟩ = i then b else 1) *
      (if pos ⟨2, by omega⟩ = i then d else 1) *
      tokenMult L' (fun j => pos ⟨j.val + 3, by have := j.isLt; omega⟩) i := by
  conv_lhs => rw [fin_three_cons pos]
  rw [tokenMult_cons, tokenMult_cons, tokenMult_cons]
  ring

theorem tokenMult_cast_one {ι : Type*} [DecidableEq ι] {m : ℕ} (hm : 1 < m) (L : List ℕ)
    (hL : ∀ q ∈ L, q % m = 1) (pos : Fin L.length → ι) (i : ι) :
    ((tokenMult L pos i : ℕ) : ZMod m) = 1 := by
  have h := tokenMult_mod_one hm L hL pos i
  have h' : ((tokenMult L pos i : ℕ) : ZMod m) = ((1 : ℕ) : ZMod m) := by
    rw [ZMod.natCast_eq_natCast_iff', h, Nat.mod_eq_of_lt hm]
  simpa using h'

theorem tokenMult_three_ZMod3 {ι : Type*} [DecidableEq ι] (e : ℕ) (L' : List ℕ)
    (he3 : e % 3 = 2) (hL'3 : ∀ q ∈ L', q % 3 = 1)
    (pos : Fin (L'.length + 3) → ι) (i : ι) :
    ((tokenMult (3 :: 3 :: e :: L') pos i : ℕ) : ZMod 3) =
      (if pos ⟨0, by omega⟩ = i then 0 else 1) *
      (if pos ⟨1, by omega⟩ = i then 0 else 1) *
      (if pos ⟨2, by omega⟩ = i then 2 else 1) := by
  rw [tokenMult_three]
  have hT : ((tokenMult L' (fun j => pos ⟨j.val + 3, by have := j.isLt; omega⟩) i : ℕ) : ZMod 3) = 1 :=
    tokenMult_cast_one (by norm_num) L' hL'3 _ i
  have hE : ((e : ℕ) : ZMod 3) = 2 := by
    have h := (ZMod.natCast_eq_natCast_iff' e 2 3).mpr
      (by rw [he3, Nat.mod_eq_of_lt (by norm_num)])
    simpa using h
  push_cast
  rw [hT, hE]
  split_ifs <;> decide

/-! ### The mod-3 residue of the multiplier -/

theorem branch1_mod3_zero {r : ℕ} (e : ℕ) (L' : List ℕ) (he3 : e % 3 = 2)
    (hL'3 : ∀ q ∈ L', q % 3 = 1) (pos : Fin (L'.length + 3) → Fin r) (i : Fin r)
    (hc : tokenMult (3 :: 3 :: e :: L') pos i % 3 = 0) :
    i = pos ⟨0, by omega⟩ ∨ i = pos ⟨1, by omega⟩ := by
  have hz : ((tokenMult (3 :: 3 :: e :: L') pos i : ℕ) : ZMod 3) = 0 :=
    (ZMod.natCast_eq_zero_iff _ 3).mpr (Nat.dvd_of_mod_eq_zero hc)
  rw [tokenMult_three_ZMod3 e L' he3 hL'3 pos i] at hz
  rcases mul_eq_zero.mp hz with h | h
  · rcases mul_eq_zero.mp h with h0 | h1
    · left
      by_contra hp
      rw [if_neg (Ne.symm hp)] at h0
      exact one_ne_zero h0
    · right
      by_contra hp
      rw [if_neg (Ne.symm hp)] at h1
      exact one_ne_zero h1
  · by_cases h2 : pos ⟨2, by omega⟩ = i
    · rw [if_pos h2] at h
      exact absurd h (by decide)
    · rw [if_neg h2] at h
      exact absurd h (by decide)

theorem branch1_mod3_two {r : ℕ} (e : ℕ) (L' : List ℕ) (he3 : e % 3 = 2)
    (hL'3 : ∀ q ∈ L', q % 3 = 1) (pos : Fin (L'.length + 3) → Fin r) (i : Fin r)
    (hc : tokenMult (3 :: 3 :: e :: L') pos i % 3 = 2) :
    i = pos ⟨2, by omega⟩ := by
  have hz : ((tokenMult (3 :: 3 :: e :: L') pos i : ℕ) : ZMod 3) = 2 :=
    (ZMod.natCast_eq_natCast_iff' (tokenMult (3 :: 3 :: e :: L') pos i) 2 3).mpr
      (by rw [hc, Nat.mod_eq_of_lt (by norm_num)])
  rw [tokenMult_three_ZMod3 e L' he3 hL'3 pos i] at hz
  have h0 : ¬ (pos ⟨0, by omega⟩ = i) := by
    intro h
    rw [if_pos h] at hz
    simp only [zero_mul] at hz
    exact absurd hz (by decide)
  rw [if_neg h0] at hz
  simp only [one_mul] at hz
  have h1 : ¬ (pos ⟨1, by omega⟩ = i) := by
    intro h
    rw [if_pos h] at hz
    simp only [zero_mul] at hz
    exact absurd hz (by decide)
  rw [if_neg h1] at hz
  by_contra h2
  rw [if_neg (Ne.symm h2)] at hz
  exact absurd hz (by decide)

/-! ### The mod-`m` residue of the multiplier -/

theorem tokenMult_three_ZMod_m {ι : Type*} [DecidableEq ι] {m : ℕ} (hm1 : 1 < m)
    (e : ℕ) (L' : List ℕ) (hem : e % m = 1) (hLm : ∀ q ∈ L', q % m = 1)
    (pos : Fin (L'.length + 3) → ι) (i : ι) :
    ((tokenMult (3 :: 3 :: e :: L') pos i : ℕ) : ZMod m) =
      (((if pos ⟨0, by omega⟩ = i then 3 else 1) *
        (if pos ⟨1, by omega⟩ = i then 3 else 1) : ℕ) : ZMod m) := by
  rw [tokenMult_three]
  have hT : ((tokenMult L' (fun j => pos ⟨j.val + 3, by have := j.isLt; omega⟩) i : ℕ) : ZMod m) = 1 :=
    tokenMult_cast_one hm1 L' hLm _ i
  have hE : ((e : ℕ) : ZMod m) = 1 := by
    have h := (ZMod.natCast_eq_natCast_iff' e 1 m).mpr (by rw [hem, Nat.mod_eq_of_lt hm1])
    simpa using h
  push_cast
  rw [hT, hE]
  split_ifs <;> push_cast <;> ring

theorem tokenMult_three_mod_m {ι : Type*} [DecidableEq ι] {m : ℕ} (hm1 : 1 < m)
    (e : ℕ) (L' : List ℕ) (hem : e % m = 1) (hLm : ∀ q ∈ L', q % m = 1)
    (pos : Fin (L'.length + 3) → ι) (i : ι) :
    tokenMult (3 :: 3 :: e :: L') pos i % m =
      ((if pos ⟨0, by omega⟩ = i then 3 else 1) *
        (if pos ⟨1, by omega⟩ = i then 3 else 1)) % m := by
  have h := tokenMult_three_ZMod_m hm1 e L' hem hLm pos i
  exact (ZMod.natCast_eq_natCast_iff' _ _ m).mp h

end A245211B1

namespace A245211B1A

/-- Cyclic successor on `Fin r` (the cyclic successor, proved here from `Fin` arithmetic). -/
def cycleNext {r : ℕ} (i : Fin r) : Fin r :=
  ⟨(i.val + 1) % r, Nat.mod_lt _ (by have h := i.isLt; omega)⟩

theorem cycleNext_val {r : ℕ} (i : Fin r) : (cycleNext i).val = (i.val + 1) % r := rfl

theorem cycleNext_modIndex {r : ℕ} [NeZero r] (hr2 : 1 < r) (i : ℕ) :
    cycleNext ⟨i % r, Nat.mod_lt _ (Nat.pos_of_neZero r)⟩
      = ⟨(i + 1) % r, Nat.mod_lt _ (Nat.pos_of_neZero r)⟩ := by
  apply Fin.ext
  simp only [cycleNext_val]
  rw [Nat.add_mod i 1 r, Nat.mod_eq_of_lt hr2]

/-- `shift a j` is the `j`-th index cyclically after `a`. -/
def shift {r : ℕ} [NeZero r] (a : Fin r) (j : ℕ) : Fin r :=
  ⟨(a.val + j) % r, Nat.mod_lt _ (Nat.pos_of_neZero r)⟩

@[simp]
theorem shift_val {r : ℕ} [NeZero r] (a : Fin r) (j : ℕ) :
    (shift a j).val = (a.val + j) % r := rfl

theorem shift_zero {r : ℕ} [NeZero r] (a : Fin r) : shift a 0 = a := by
  apply Fin.ext
  simp only [shift_val, Nat.add_zero]
  exact Nat.mod_eq_of_lt a.isLt

theorem shift_succ {r : ℕ} [NeZero r] (hr2 : 1 < r) (a : Fin r) (j : ℕ) :
    shift a (j + 1) = cycleNext (shift a j) := by
  have h := cycleNext_modIndex (r := r) hr2 (a.val + j)
  simpa [shift, Nat.add_assoc] using h.symm

/-- If `0 < d < r` and `s < r`, then `s + d` cannot be `≡ s` modulo `r`. -/
private theorem mod_add_not_cancel {r s d : ℕ} (hs : s < r) (hd0 : 0 < d) (hdlt : d < r)
    (h : (s + d) % r = s) : False := by
  by_cases hlt : s + d < r
  · rw [Nat.mod_eq_of_lt hlt] at h
    omega
  · have hge : r ≤ s + d := by omega
    have hge' : r ≤ s % r + d % r := by
      rw [Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt hdlt]; omega
    have h3 : (s + d) % r + r = s % r + d % r := Nat.add_mod_add_of_le_add_mod hge'
    rw [Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt hdlt] at h3
    have h2 : (s + d) % r = s + d - r := by omega
    rw [h2] at h
    omega

/-- Residues of `a + j` modulo `r` determine `j` below `r`. -/
theorem mod_add_cancel {r a j₁ j₂ : ℕ} (h₁ : j₁ < r) (h₂ : j₂ < r)
    (h : (a + j₁) % r = (a + j₂) % r) : j₁ = j₂ := by
  have hstep : ∀ j, j < r → (a + j) % r = (a % r + j) % r := by
    intro j hj
    rw [Nat.add_mod, Nat.mod_eq_of_lt hj]
  rw [hstep j₁ h₁, hstep j₂ h₂] at h
  rcases lt_trichotomy j₁ j₂ with hlt | heq | hgt
  · exfalso
    have hd0 : 0 < j₂ - j₁ := by omega
    have hdlt : j₂ - j₁ < r := by omega
    have hsel : a % r + j₂ = (a % r + j₁) + (j₂ - j₁) := by omega
    rw [hsel] at h
    have hS : ((a % r + j₁) % r + (j₂ - j₁)) % r = (a % r + j₁) % r := by
      have e : ((a % r + j₁) % r + (j₂ - j₁)) % r = ((a % r + j₁) + (j₂ - j₁)) % r := by
        conv_rhs => rw [Nat.add_mod, Nat.mod_eq_of_lt hdlt]
      rw [e, ← h]
    exact mod_add_not_cancel (Nat.mod_lt _ (by omega)) hd0 hdlt hS
  · exact heq
  · exfalso
    have hd0 : 0 < j₁ - j₂ := by omega
    have hdlt : j₁ - j₂ < r := by omega
    have hsel : a % r + j₁ = (a % r + j₂) + (j₁ - j₂) := by omega
    rw [hsel] at h
    have hS : ((a % r + j₂) % r + (j₁ - j₂)) % r = (a % r + j₂) % r := by
      have e : ((a % r + j₂) % r + (j₁ - j₂)) % r = ((a % r + j₂) + (j₁ - j₂)) % r := by
        conv_rhs => rw [Nat.add_mod, Nat.mod_eq_of_lt hdlt]
      rw [e, h]
    exact mod_add_not_cancel (Nat.mod_lt _ (by omega)) hd0 hdlt hS

theorem shift_inj {r : ℕ} [NeZero r] {a : Fin r} {j₁ j₂ : ℕ} (h₁ : j₁ < r)
    (h₂ : j₂ < r) (h : shift a j₁ = shift a j₂) : j₁ = j₂ := by
  apply mod_add_cancel h₁ h₂
  have hval := congrArg Fin.val h
  simpa using hval

/-- **Neutral arc.**  If the `L` steps starting at `shift a 2` are neutral
(multiplier `1` mod `m`), then `2^L * y (shift a (2+L)) = y (shift a 2) + 1 - 2^L`. -/
theorem arc {r m : ℕ} [NeZero r] (hr2 : 1 < r) (hm : m.Prime)
    (p c : Fin r → ℕ)
    (hrec : ∀ i, 2 * p (cycleNext i) + 1 = c i * p i)
    (a : Fin r) (hneu : ∀ j, 2 ≤ j → j < r → c (shift a j) % m = 1) :
    ∀ L, L + 2 ≤ r →
      (2 : ZMod m) ^ L * ((p (shift a (2 + L)) : ℕ) : ZMod m)
        = ((p (shift a 2) : ℕ) : ZMod m) + 1 - (2 : ZMod m) ^ L := by
  have hr0 : 0 < r := Nat.pos_of_neZero r
  -- the recurrence, cast to `ZMod m`
  have step : ∀ i : Fin r,
      2 * ((p (cycleNext i) : ℕ) : ZMod m)
        = ((c i : ℕ) : ZMod m) * ((p i : ℕ) : ZMod m) - 1 := by
    intro i
    have h := hrec i
    have hcast : ((2 * p (cycleNext i) + 1 : ℕ) : ZMod m)
        = ((c i * p i : ℕ) : ZMod m) := by rw [h]
    push_cast at hcast
    linear_combination hcast
  -- the multipliers on the arc are `1`
  have hC1 : ∀ j, 2 ≤ j → j < r → ((c (shift a j) : ℕ) : ZMod m) = 1 := by
    intro j hj2 hjr
    have hc := hneu j hj2 hjr
    have hmod : c (shift a j) % m = 1 % m := by
      rw [hc, Nat.mod_eq_of_lt (Nat.Prime.one_lt hm)]
    rw [← ZMod.natCast_mod (c (shift a j)) m, hmod, ZMod.natCast_mod, Nat.cast_one]
  intro L
  induction L with
  | zero =>
    intro _
    simp
  | succ L ih =>
    intro hL
    have hL' : L + 2 ≤ r := by omega
    have ihL := ih hL'
    have hj2 : 2 ≤ 2 + L := by omega
    have hjr : 2 + L < r := by omega
    have hc := hC1 (2 + L) hj2 hjr
    have hstep := step (shift a (2 + L))
    rw [← shift_succ hr2, hc, one_mul] at hstep
    have hidx : 2 + (L + 1) = (2 + L) + 1 := by omega
    rw [hidx]
    have hpow : (2 : ZMod m) ^ (L + 1) = (2 : ZMod m) ^ L * 2 := pow_succ ..
    rw [hpow, show (2 : ZMod m) ^ L * 2 * ((p (shift a ((2 + L) + 1)) : ℕ) : ZMod m)
        = (2 : ZMod m) ^ L * (2 * ((p (shift a ((2 + L) + 1)) : ℕ) : ZMod m)) by ring,
      hstep, mul_sub, mul_one, ihL]
    ring

/-- **Branch 1 with two adjacent factors of three.** -/
theorem branch1_adj {r m : ℕ} [NeZero r] (hr : 6 < r) (hm : m.Prime)
    (hm2 : m ≤ 2 ^ (r - 1)) (h4 : 2 ^ (r - 1) % m = 4)
    (h2 : 2 ^ (r - 2) % m = 2)
    (t : ℕ) (ht : t + 2 ≤ r) (h2t : 2 ^ t % m = 20)
    (h20 : 20 % m ≠ 0) (h32 : 32 % m ≠ 0)
    (p c : Fin r → ℕ) (hp : ∀ i, (p i).Prime) (hl : ∀ i, m < p i)
    (hrec : ∀ i, 2 * p (cycleNext i) + 1 = c i * p i)
    (a : Fin r) (h3a : c a % m = 3) (h3b : c (a + 1) % m = 3)
    (h1 : ∀ i, i ≠ a → i ≠ a + 1 → c i % m = 1) : False := by
  have hr0 : 0 < r := Nat.pos_of_neZero r
  have hr2 : 1 < r := by omega
  haveI : Fact m.Prime := ⟨hm⟩
  -- `4 < m`, `2 ≠ 0`, `4 ≠ 0` in `ZMod m`
  have h4lt : 4 < m := by
    have := Nat.mod_lt (2 ^ (r - 1)) hm.pos
    omega
  have h2ne : (2 : ZMod m) ≠ 0 := by
    intro h
    have hdvd : m ∣ 2 := (ZMod.natCast_eq_zero_iff 2 m).mp h
    have := Nat.le_of_dvd (by norm_num) hdvd
    omega
  have h4ne : (4 : ZMod m) ≠ 0 := by
    intro h
    have hdvd : m ∣ 4 := (ZMod.natCast_eq_zero_iff 4 m).mp h
    have := Nat.le_of_dvd (by norm_num) hdvd
    omega
  -- `a + 1 = shift a 1` and `shift a 2 = cycleNext (a + 1)`
  have haji : a + 1 = shift a 1 := by
    apply Fin.ext
    simp [shift_val, Fin.val_add]
  have hs1 : shift a 1 = cycleNext a := by
    have := shift_succ hr2 a 0
    simpa [shift_zero] using this
  have hs2 : shift a 2 = cycleNext (shift a 1) := by
    have := shift_succ hr2 a 1
    simpa using this
  have hra : shift a r = a := by
    apply Fin.ext
    have hr0' : 0 < r := hr0
    simp only [shift_val]
    rw [Nat.add_mod]
    simp [Nat.mod_eq_of_lt a.isLt]
  -- the arc indices avoid `a` and `a + 1`
  have hne_a : ∀ j, 0 < j → j < r → shift a j ≠ a := by
    intro j hj0 hjr hcon
    have h0 : shift a 0 = a := shift_zero a
    have := shift_inj hjr hr0 (by rw [hcon, h0])
    omega
  have hne_a1 : ∀ j, j ≠ 1 → j < r → shift a j ≠ a + 1 := by
    intro j hj1 hjr hcon
    have h1s : shift a 1 = a + 1 := haji.symm
    have := shift_inj hjr hr2 (by rw [hcon, h1s])
    omega
  have hneu : ∀ j, 2 ≤ j → j < r → c (shift a j) % m = 1 := by
    intro j hj2 hjr
    exact h1 _ (hne_a j (by omega) hjr) (hne_a1 j (by omega) hjr)
  -- the 3-steps at `a` and `a + 1`
  have hca : ((c a : ℕ) : ZMod m) = 3 := by
    have hmod : c a % m = 3 % m := by rw [h3a, Nat.mod_eq_of_lt (by omega : 3 < m)]
    rw [← ZMod.natCast_mod (c a) m, hmod, ZMod.natCast_mod, Nat.cast_ofNat]
  have hcb : ((c (a + 1) : ℕ) : ZMod m) = 3 := by
    have hmod : c (a + 1) % m = 3 % m := by rw [h3b, Nat.mod_eq_of_lt (by omega : 3 < m)]
    rw [← ZMod.natCast_mod (c (a + 1)) m, hmod, ZMod.natCast_mod, Nat.cast_ofNat]
  have stepA : ∀ i : Fin r,
      2 * ((p (cycleNext i) : ℕ) : ZMod m)
        = ((c i : ℕ) : ZMod m) * ((p i : ℕ) : ZMod m) - 1 := by
    intro i
    have h := hrec i
    have hcast : ((2 * p (cycleNext i) + 1 : ℕ) : ZMod m)
        = ((c i * p i : ℕ) : ZMod m) := by rw [h]
    push_cast at hcast
    linear_combination hcast
  have hsA : 2 * ((p (shift a 1) : ℕ) : ZMod m)
      = 3 * ((p a : ℕ) : ZMod m) - 1 := by
    have h := stepA a
    rw [← hs1, hca] at h
    exact h
  have hsB : 2 * ((p (shift a 2) : ℕ) : ZMod m)
      = 3 * ((p (shift a 1) : ℕ) : ZMod m) - 1 := by
    have h := stepA (shift a 1)
    rw [← hs2] at h
    have hc : ((c (shift a 1) : ℕ) : ZMod m) = 3 := by rw [← haji]; exact hcb
    rw [hc] at h
    exact h
  -- `4 y(a+2) = 9 y a - 5`
  have hcomb : 4 * ((p (shift a 2) : ℕ) : ZMod m)
      = 9 * ((p a : ℕ) : ZMod m) - 5 := by
    linear_combination 2 * hsB + 3 * hsA
  -- the long arc returns to `a`, and `2^(r-2) = 2`
  have hlong := arc hr2 hm p c hrec a hneu (r - 2) (by omega)
  rw [show 2 + (r - 2) = r by omega, hra] at hlong
  have h2r2 : (2 : ZMod m) ^ (r - 2) = 2 := by
    have hnat : ((2 ^ (r - 2) : ℕ) : ZMod m) = ((2 : ℕ) : ZMod m) := by
      rw [← ZMod.natCast_mod (2 ^ (r - 2)) m, h2]
    simpa using hnat
  rw [h2r2] at hlong
  -- `y(a+2) = 2 y a + 1`
  have hy2 : ((p (shift a 2) : ℕ) : ZMod m) = 2 * ((p a : ℕ) : ZMod m) + 1 := by
    calc ((p (shift a 2) : ℕ) : ZMod m)
        = (((p (shift a 2) : ℕ) : ZMod m) + 1 - 2) + 1 := by ring
      _ = 2 * ((p a : ℕ) : ZMod m) + 1 := by rw [← hlong]
  -- hence `y a = 9`
  have hya : ((p a : ℕ) : ZMod m) = 9 := by
    rw [hy2] at hcomb
    have h9 : 9 * ((p a : ℕ) : ZMod m) = 8 * ((p a : ℕ) : ZMod m) + 9 := by
      have h' : 8 * ((p a : ℕ) : ZMod m) + 4 = 9 * ((p a : ℕ) : ZMod m) - 5 := by
        calc 8 * ((p a : ℕ) : ZMod m) + 4 = 4 * (2 * ((p a : ℕ) : ZMod m) + 1) := by ring
          _ = 9 * ((p a : ℕ) : ZMod m) - 5 := hcomb
      calc 9 * ((p a : ℕ) : ZMod m)
          = (9 * ((p a : ℕ) : ZMod m) - 5) + 5 := by ring
        _ = (8 * ((p a : ℕ) : ZMod m) + 4) + 5 := by rw [← h']
        _ = 8 * ((p a : ℕ) : ZMod m) + 9 := by ring
    calc ((p a : ℕ) : ZMod m)
        = 9 * ((p a : ℕ) : ZMod m) - 8 * ((p a : ℕ) : ZMod m) := by ring
      _ = (8 * ((p a : ℕ) : ZMod m) + 9) - 8 * ((p a : ℕ) : ZMod m) := by rw [h9]
      _ = 9 := by ring
  have hy2' : ((p (shift a 2) : ℕ) : ZMod m) = 19 := by
    rw [hy2, hya]
    norm_num
  -- the short arc kills the branch
  have hshort := arc hr2 hm p c hrec a hneu t ht
  have h2t' : (2 : ZMod m) ^ t = 20 := by
    have hnat : ((2 ^ t : ℕ) : ZMod m) = ((20 : ℕ) : ZMod m) := by
      rw [← ZMod.natCast_mod (2 ^ t) m, h2t]
    simpa using hnat
  rw [h2t'] at hshort
  rw [hy2'] at hshort
  have hzero : (2 : ZMod m) ^ t * ((p (shift a (2 + t)) : ℕ) : ZMod m) = 0 := by
    rw [h2t']
    rcases mul_eq_zero.mp (show (20 : ZMod m) * ((p (shift a (2 + t)) : ℕ) : ZMod m) = 0 by
      linear_combination hshort) with h | h
    · exact absurd h (by
        intro hc
        exact h20 (Nat.dvd_iff_mod_eq_zero.mp ((ZMod.natCast_eq_zero_iff 20 m).mp hc)))
    · rw [h]; ring
  have hP : ((p (shift a (2 + t)) : ℕ) : ZMod m) = 0 := by
    rcases mul_eq_zero.mp hzero with h | h
    · exact absurd h (pow_ne_zero t h2ne)
    · exact h
  have hdiv : m ∣ p (shift a (2 + t)) := (ZMod.natCast_eq_zero_iff _ m).mp hP
  have hprime := hp (shift a (2 + t))
  have hmeq : m = p (shift a (2 + t)) := by
    rcases (Nat.dvd_prime hprime).mp hdiv with h | h
    · omega
    · exact h
  have := hl (shift a (2 + t))
  omega

end A245211B1A


namespace A245211Gen

/-- `n ≡ k (mod l)` implies the same residue in `ZMod l` (`k` need not be reduced). -/
theorem cast_mod' {l : ℕ} (n k : ℕ) (h : n % l = k % l) : ((n : ℕ) : ZMod l) = k := by
  have h1 : ((n : ℕ) : ZMod l) = ((n % l : ℕ) : ZMod l) := (ZMod.natCast_mod n l).symm
  have h2 : ((k : ℕ) : ZMod l) = ((k % l : ℕ) : ZMod l) := (ZMod.natCast_mod k l).symm
  rw [h1, h]
  exact h2.symm

/-- A function on a finite type with total sum `2` is either `2` at one point and
`0` elsewhere, or `1` at two distinct points and `0` elsewhere. -/
theorem sum_two_dichotomy {ι : Type*} [Fintype ι] (f : ι → ℕ) (hsum : ∑ i, f i = 2) :
    (∃ i, f i = 2 ∧ ∀ j, j ≠ i → f j = 0) ∨
      (∃ i j, i ≠ j ∧ f i = 1 ∧ f j = 1 ∧ ∀ k, k ≠ i → k ≠ j → f k = 0) := by
  classical
  have hle : ∀ i, f i ≤ 2 := by
    intro i
    have h := Finset.single_le_sum (f := f) (fun j _ => Nat.zero_le (f j)) (Finset.mem_univ i)
    rw [hsum] at h
    exact h
  by_cases h2 : ∃ i, f i = 2
  · obtain ⟨i, hi⟩ := h2
    refine Or.inl ⟨i, hi, fun j hj => ?_⟩
    have hsplit : f i + ∑ k ∈ Finset.univ.erase i, f k = 2 := by
      rw [← hsum]
      exact Finset.add_sum_erase Finset.univ f (Finset.mem_univ i)
    have hzero : ∑ k ∈ Finset.univ.erase i, f k = 0 := by rw [hi] at hsplit; omega
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => Nat.zero_le (f k))).mp hzero j
      (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
    exact this
  · push_neg at h2
    have hle1 : ∀ i, f i ≤ 1 := fun i => by have := hle i; have := h2 i; omega
    have hterm : ∀ i, f i = if f i = 1 then 1 else 0 := by
      intro i; have := hle1 i; split_ifs with h <;> omega
    have hcard : (Finset.univ.filter (fun i => f i = 1)).card = 2 := by
      have h1 : ∑ i, (if f i = 1 then (1 : ℕ) else 0) = 2 := by
        rw [← hsum]
        exact Finset.sum_congr rfl (fun i _ => (hterm i).symm)
      rw [← Finset.sum_filter] at h1
      simpa using h1
    obtain ⟨i, j, hij, hset⟩ := Finset.card_eq_two.mp hcard
    refine Or.inr ⟨i, j, hij, ?_, ?_, ?_⟩
    · have : i ∈ Finset.univ.filter (fun k => f k = 1) := by rw [hset]; simp
      simpa using this
    · have : j ∈ Finset.univ.filter (fun k => f k = 1) := by rw [hset]; simp
      simpa using this
    · intro k hki hkj
      have hk : k ∉ Finset.univ.filter (fun m => f m = 1) := by
        rw [hset]; simp [hki, hkj]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      have := hle1 k; omega

end A245211Gen


namespace A245211Asm2

/-!
# A245211 H1, branch 2: neutral-arc lemmas for a cyclic prime sequence

Setting: `l` is a prime with `3 < l` and `2` a primitive root modulo `l`
(`IsPrimitiveRoot (2 : ZMod l) (l - 1)`); `r = 3 * l`; `p c : Fin r → ℕ` satisfy
the cyclic relation `2 * p (i+1) + 1 = c i * p i`, all `p i` are prime and `> l`.

This file proves the two "branch 2" lemmas of the argument: no configuration can
have its multiplier `9` at the vertex `0` and `1` everywhere else (`branch2_same`),
and no configuration can have the multiplier `3` at two distinct vertices and `1`
everywhere else (`branch2_distinct`).

The main tool is a multiplicative-orbit lemma: a maximal run of "neutral" steps
(`c i ≡ 1` mod `l`) forces all its vertices to vanish in `ZMod l`, because a
nonzero vertex would run through all nonzero residues modulo `l` (the powers of
`2` exhaust `(ZMod l)ˣ`, as `2` has order `l - 1`) and therefore hit `1`, which
is impossible since `y i = 1` would force `l ∣ p i`.
-/

/-- Successor on the cycle `Fin r`. -/
def cycleNext {r : ℕ} (i : Fin r) : Fin r :=
  ⟨(i.val + 1) % r, Nat.mod_lt _ (by have := i.isLt; omega)⟩

/-- The `k`-th successor of `s` on the cycle `Fin r`. -/
def cycIdx {r : ℕ} (s : Fin r) (k : ℕ) : Fin r :=
  ⟨(s.val + k) % r, Nat.mod_lt _ (by have := s.isLt; omega)⟩

/-- The vertex value `y i = p i + 1` in `ZMod l`. -/
def yseq {r l : ℕ} (p : Fin r → ℕ) (i : Fin r) : ZMod l := ((p i : ℕ) : ZMod l) + 1

/-! ### Index arithmetic on the cycle -/

@[simp] theorem cycIdx_zero {r : ℕ} (s : Fin r) : cycIdx s 0 = s := by
  apply Fin.ext
  show (s.val + 0) % r = s.val
  rw [Nat.add_zero, Nat.mod_eq_of_lt s.isLt]

theorem cycIdx_val {r : ℕ} (s : Fin r) (k : ℕ) : (cycIdx s k).val = (s.val + k) % r := rfl

theorem cycIdx_succ {r : ℕ} (s : Fin r) (k : ℕ) :
    cycIdx s (k + 1) = cycleNext (cycIdx s k) := by
  apply Fin.ext
  show (s.val + (k + 1)) % r = ((s.val + k) % r + 1) % r
  rw [show s.val + (k + 1) = (s.val + k) + 1 by omega, Nat.add_mod (s.val + k) 1 r,
    Nat.add_mod ((s.val + k) % r) 1 r, Nat.mod_mod]

theorem cycIdx_cycleNext {r : ℕ} (s : Fin r) (k : ℕ) :
    cycIdx (cycleNext s) k = cycIdx s (k + 1) := by
  apply Fin.ext
  show ((s.val + 1) % r + k) % r = (s.val + (k + 1)) % r
  rw [show s.val + (k + 1) = (s.val + 1) + k by omega, Nat.add_mod (s.val + 1) k r,
    Nat.add_mod ((s.val + 1) % r) k r, Nat.mod_mod]

theorem cycIdx_ne_self {r : ℕ} (s : Fin r) {j : ℕ} (hj0 : 0 < j) (hjr : j < r) :
    cycIdx s j ≠ s := by
  intro h
  have hval : (s.val + j) % r = s.val := by
    have h' := congrArg Fin.val h
    simpa [cycIdx] using h'
  have hmod : Nat.ModEq r s.val (s.val + j) := by
    show s.val % r = (s.val + j) % r
    rw [Nat.mod_eq_of_lt s.isLt, hval]
  have hdvd : r ∣ (s.val + j) - s.val := hmod.dvd'
  rw [Nat.add_sub_cancel_left] at hdvd
  exact absurd (Nat.le_of_dvd hj0 hdvd) (by omega)

theorem cycIdx_inj {r : ℕ} (s : Fin r) {i j : ℕ} (hi : i < r) (hj : j < r)
    (h : cycIdx s i = cycIdx s j) : i = j := by
  have hval : (s.val + i) % r = (s.val + j) % r := by
    have h' := congrArg Fin.val h
    simpa [cycIdx] using h'
  rcases lt_trichotomy i j with hlt | heq | hgt
  · exfalso
    have hmod : Nat.ModEq r (s.val + i) (s.val + j) := hval
    have hdvd : r ∣ (s.val + j) - (s.val + i) := hmod.dvd'
    have hpos : 0 < (s.val + j) - (s.val + i) := by omega
    have hlt' : (s.val + j) - (s.val + i) < r := by omega
    exact absurd (Nat.le_of_dvd hpos hdvd) (by omega)
  · exact heq
  · exfalso
    have hmod : Nat.ModEq r (s.val + j) (s.val + i) := hval.symm
    have hdvd : r ∣ (s.val + i) - (s.val + j) := hmod.dvd'
    have hpos : 0 < (s.val + i) - (s.val + j) := by omega
    have hlt' : (s.val + i) - (s.val + j) < r := by omega
    exact absurd (Nat.le_of_dvd hpos hdvd) (by omega)

/-- The vertex just after `x` never comes back to `x` before a full turn. -/
theorem cycleNext_idx_ne_self {r : ℕ} (x : Fin r) {j : ℕ} (hj : j + 1 < r) :
    cycIdx (cycleNext x) j ≠ x := by
  rw [cycIdx_cycleNext]
  exact cycIdx_ne_self x (by omega) (by omega)

/-! ### Powers of `2` modulo `l`, and the power sequence -/

theorem zmod_two_ne_zero {l : ℕ} (hl : l.Prime) (hl3 : 3 < l) : (2 : ZMod l) ≠ 0 := by
  haveI : Fact l.Prime := ⟨hl⟩
  intro h
  have hdvd : l ∣ 2 := (CharP.cast_eq_zero_iff (ZMod l) l 2).mp h
  have h2 : l = 2 := (Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp hdvd
  omega

theorem zmod_three_ne_zero {l : ℕ} (hl : l.Prime) (hl3 : 3 < l) : (3 : ZMod l) ≠ 0 := by
  haveI : Fact l.Prime := ⟨hl⟩
  intro h
  have hdvd : l ∣ 3 := (CharP.cast_eq_zero_iff (ZMod l) l 3).mp h
  have h3 : l = 3 := (Nat.prime_dvd_prime_iff_eq hl (by norm_num)).mp hdvd
  omega

/-- If `2` is a primitive root modulo `l`, its powers exhaust all nonzero residues. -/
theorem two_pow_surj {l : ℕ} (hl : l.Prime) (hl3 : 3 < l)
    (hprim : IsPrimitiveRoot (2 : ZMod l) (l - 1)) :
    ∀ u : ZMod l, u ≠ 0 → ∃ j : ℕ, j < l - 1 ∧ (2 : ZMod l) ^ j = u := by
  haveI : Fact l.Prime := ⟨hl⟩
  haveI : NeZero l := ⟨hl.ne_zero⟩
  have h2ne : (2 : ZMod l) ≠ 0 := zmod_two_ne_zero hl hl3
  intro u hu
  have hsub : (Finset.range (l - 1)).image (fun j => (2 : ZMod l) ^ j) ⊆
      Finset.univ.erase (0 : ZMod l) := by
    intro x hx
    simp only [Finset.mem_image, Finset.mem_range] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    exact Finset.mem_erase.mpr ⟨pow_ne_zero j h2ne, Finset.mem_univ _⟩
  have hcard : ((Finset.range (l - 1)).image (fun j => (2 : ZMod l) ^ j)).card =
      (Finset.univ.erase (0 : ZMod l)).card := by
    rw [Finset.card_image_of_injOn hprim.injOn_pow, Finset.card_range,
      Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod l)), Finset.card_univ, ZMod.card]
  have heq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
  have hu' : u ∈ (Finset.range (l - 1)).image (fun j => (2 : ZMod l) ^ j) := by
    rw [heq]
    exact Finset.mem_erase.mpr ⟨hu, Finset.mem_univ _⟩
  simp only [Finset.mem_image, Finset.mem_range] at hu'
  obtain ⟨j, hj, hju⟩ := hu'
  exact ⟨j, hj, hju⟩

/-- Iterating a multiplicative step: `2 ^ k * v k = v 0`. -/
theorem run_pow {l : ℕ} (v : ℕ → ZMod l) (k : ℕ)
    (hstep : ∀ j < k, 2 * v (j + 1) = v j) : (2 : ZMod l) ^ k * v k = v 0 := by
  induction k with
  | zero => simp
  | succ n ih =>
    have h1 : (2 : ZMod l) ^ n * v n = v 0 :=
      ih (fun j hj => hstep j (Nat.lt_trans hj (Nat.lt_succ_self n)))
    have h2 : 2 * v (n + 1) = v n := hstep n (Nat.lt_succ_self n)
    rw [pow_succ, mul_assoc, h2]
    exact h1

/-- A neutral run of length `≥ l - 2` avoiding `1` consists entirely of zeros. -/
theorem zero_run {l : ℕ} (hl : l.Prime) (hl3 : 3 < l)
    (hprim : IsPrimitiveRoot (2 : ZMod l) (l - 1))
    (v : ℕ → ZMod l) (k : ℕ) (hk : l - 2 ≤ k)
    (hstep : ∀ j < k, 2 * v (j + 1) = v j)
    (hne1 : ∀ j ≤ k, v j ≠ 1) : ∀ j ≤ k, v j = 0 := by
  haveI : Fact l.Prime := ⟨hl⟩
  have h2ne : (2 : ZMod l) ≠ 0 := zmod_two_ne_zero hl hl3
  have hrun : ∀ m ≤ k, (2 : ZMod l) ^ m * v m = v 0 := by
    intro m hm
    exact run_pow v m (fun j hj => hstep j (lt_of_lt_of_le hj hm))
  by_cases h0 : v 0 = 0
  · intro j hj
    have h := hrun j hj
    rw [h0] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero j h2ne)
  · exfalso
    obtain ⟨j, hj, hju⟩ := two_pow_surj hl hl3 hprim (v 0) h0
    have hjle : j ≤ k := by omega
    refine hne1 j hjle ?_
    refine mul_left_cancel₀ (pow_ne_zero j h2ne) ?_
    rw [mul_one, hrun j hjle, hju]

/-- Since `2` has order `l - 1`, its `(l-1)/2`-th power is `-1`. -/
theorem two_half_pow {l : ℕ} (hl : l.Prime) (hl3 : 3 < l)
    (hprim : IsPrimitiveRoot (2 : ZMod l) (l - 1)) :
    (2 : ZMod l) ^ ((l - 1) / 2) = -1 := by
  haveI : Fact l.Prime := ⟨hl⟩
  obtain ⟨n, hn⟩ : ∃ n, l = 2 * n + 1 := hl.odd_of_ne_two (by omega)
  have hm : (l - 1) / 2 = n := by omega
  rw [hm]
  have hsq : ((2 : ZMod l) ^ n) ^ 2 = 1 := by
    rw [← pow_mul, show n * 2 = l - 1 by omega, hprim.pow_eq_one]
  have hne : (2 : ZMod l) ^ n ≠ 1 := by
    intro h
    have hdvd : orderOf (2 : ZMod l) ∣ n := orderOf_dvd_iff_pow_eq_one.mpr h
    have ho : l - 1 = orderOf (2 : ZMod l) := hprim.eq_orderOf
    rw [← ho] at hdvd
    have hle : l - 1 ≤ n := Nat.le_of_dvd (by omega) hdvd
    omega
  rcases sq_eq_one_iff.mp hsq with h | h
  · exact absurd h hne
  · exact h

/-! ### The vertex values `y i = p i + 1` -/

/-- The recursion, transported to `ZMod l` and to the values `y i = p i + 1`. -/
theorem step_rel {r l : ℕ} (hl : l.Prime) (p c : Fin r → ℕ)
    (hrec : ∀ i, 2 * p (cycleNext i) + 1 = c i * p i) (i : Fin r) :
    (2 : ZMod l) * yseq (l := l) p (cycleNext i) + ((c i : ZMod l) - 1) =
      (c i : ZMod l) * yseq (l := l) p i := by
  haveI : Fact l.Prime := ⟨hl⟩
  have h := congrArg (fun n : ℕ => (n : ZMod l)) (hrec i)
  push_cast at h
  simp only [yseq]
  linear_combination h

/-- A neutral multiplier (`c i ≡ 1 mod l`) gives a purely multiplicative step. -/
theorem step_neutral {r l : ℕ} (hl : l.Prime) (p c : Fin r → ℕ)
    (hrec : ∀ i, 2 * p (cycleNext i) + 1 = c i * p i) (i : Fin r)
    (h : c i % l = 1) : (2 : ZMod l) * yseq (l := l) p (cycleNext i) = yseq (l := l) p i := by
  haveI : Fact l.Prime := ⟨hl⟩
  have hs := step_rel hl p c hrec i
  have hc : ((c i : ℕ) : ZMod l) = 1 := by
    have h' := ZMod.natCast_mod (c i) l
    rw [h] at h'
    simpa using h'.symm
  simpa [hc] using hs

/-- `y i = 1` is impossible: it would force `l ∣ p i`. -/
theorem y_ne_one {r l : ℕ} (hl : l.Prime) (p : Fin r → ℕ) (hp : ∀ i, (p i).Prime)
    (hlarge : ∀ i, l < p i) (i : Fin r) : yseq (l := l) p i ≠ (1 : ZMod l) := by
  haveI : Fact l.Prime := ⟨hl⟩
  intro h
  have hcast : ((p i : ℕ) : ZMod l) = 0 := by
    simp only [yseq] at h
    linear_combination h
  have hdvd : l ∣ p i := (CharP.cast_eq_zero_iff (ZMod l) l (p i)).mp hcast
  have hpeq : l = p i := (Nat.prime_dvd_prime_iff_eq hl (hp i)).mp hdvd
  have hgt := hlarge i
  omega

/-- A neutral run of length `≥ l - 2` starting at `s` is identically zero. -/
theorem gap_zero {r l : ℕ} (hl : l.Prime) (hl3 : 3 < l)
    (hprim : IsPrimitiveRoot (2 : ZMod l) (l - 1))
    (p c : Fin r → ℕ) (hp : ∀ i, (p i).Prime) (hlarge : ∀ i, l < p i)
    (hrec : ∀ i, 2 * p (cycleNext i) + 1 = c i * p i)
    (s : Fin r) (k : ℕ) (hk : l - 2 ≤ k)
    (hstep : ∀ j < k, c (cycIdx s j) % l = 1) :
    ∀ j ≤ k, yseq (l := l) p (cycIdx s j) = (0 : ZMod l) := by
  refine zero_run hl hl3 hprim (fun j => yseq (l := l) p (cycIdx s j)) k hk ?_
    (fun j _ => y_ne_one hl p hp hlarge _)
  intro j hj
  rw [cycIdx_succ]
  exact step_neutral hl p c hrec _ (hstep j hj)

/-- Casting a residue class into `ZMod l`. -/
theorem cast_mod {l : ℕ} (n k : ℕ) (h : n % l = k) : ((n : ℕ) : ZMod l) = k := by
  have h' := ZMod.natCast_mod n l
  rw [h] at h'
  simpa using h'.symm

/-- `(y + r) % r = y % r`. -/
theorem add_r_mod (y r : ℕ) : (y + r) % r = y % r := by
  rw [Nat.add_comm]
  simpa using Nat.add_mul_mod_self_left y r 1

/-- `(A % r + k) % r = (A + k) % r`. -/
theorem mod_add_mod (A k r : ℕ) : (A % r + k) % r = (A + k) % r := by
  rw [Nat.add_mod A k r, Nat.add_mod (A % r) k r, Nat.mod_mod]

/-- The value of the `k`-th vertex after `s`, without any case analysis on
whether the first increment wraps around. -/
theorem cycIdx_cycleNext_val {r : ℕ} (s : Fin r) (k : ℕ) :
    (cycIdx (cycleNext s) k).val = (s.val + 1 + k) % r := by
  show ((s.val + 1) % r + k) % r = (s.val + 1 + k) % r
  rw [mod_add_mod, show s.val + 1 + k = (s.val + 1) + k by omega]

/-- For two distinct vertices there are gap lengths `g` (from `x+1` to `z`) and
`h` (from `z+1` to `x`) adding up to `r - 2`. -/
theorem exists_gap {r : ℕ} (x z : Fin r) (hne : x ≠ z) :
    ∃ g h : ℕ, g + h = r - 2 ∧ cycIdx (cycleNext x) g = z ∧ cycIdx (cycleNext z) h = x := by
  have hvalne : x.val ≠ z.val := fun h => hne (Fin.ext h)
  rcases lt_or_gt_of_ne hvalne with hlt | hgt
  · refine ⟨z.val - x.val - 1, r - z.val + x.val - 1, by omega, ?_, ?_⟩
    · apply Fin.ext
      rw [cycIdx_cycleNext_val, show x.val + 1 + (z.val - x.val - 1) = z.val by omega,
        Nat.mod_eq_of_lt z.isLt]
    · apply Fin.ext
      rw [cycIdx_cycleNext_val, show z.val + 1 + (r - z.val + x.val - 1) = x.val + r by omega,
        add_r_mod, Nat.mod_eq_of_lt x.isLt]
  · refine ⟨r - x.val + z.val - 1, x.val - z.val - 1, by omega, ?_, ?_⟩
    · apply Fin.ext
      rw [cycIdx_cycleNext_val, show x.val + 1 + (r - x.val + z.val - 1) = z.val + r by omega,
        add_r_mod, Nat.mod_eq_of_lt z.isLt]
    · apply Fin.ext
      rw [cycIdx_cycleNext_val, show z.val + 1 + (x.val - z.val - 1) = x.val by omega,
        Nat.mod_eq_of_lt x.isLt]

/-! ### The two branch-2 lemmas -/

/-- **Branch 2, degenerate case.** The multiplier `9` at vertex `0` and `1` at
every other vertex is impossible. -/
theorem branch2_same {r l : ℕ} (hl : l.Prime) (hl3 : 3 < l) (hr : r = 3 * l)
    (hprim : IsPrimitiveRoot (2 : ZMod l) (l - 1))
    (p c : Fin r → ℕ) (hp : ∀ i, (p i).Prime) (hlarge : ∀ i, l < p i)
    (hrec : ∀ i, 2 * p (cycleNext i) + 1 = c i * p i)
    (h9 : c ⟨0, by omega⟩ % l = 9 % l)
    (h1 : ∀ i, i ≠ ⟨0, by omega⟩ → c i % l = 1) : False := by
  haveI : Fact l.Prime := ⟨hl⟩
  -- the cycle from the vertex `1` back to `0` has `r - 1 ≥ l - 2` neutral steps
  have hcyc : cycIdx (⟨1, by omega⟩ : Fin r) (r - 1) = ⟨0, by omega⟩ := by
    apply Fin.ext
    show (1 + (r - 1)) % r = 0
    rw [show 1 + (r - 1) = r by omega, Nat.mod_self]
  have hnext : cycleNext (⟨0, by omega⟩ : Fin r) = ⟨1, by omega⟩ := by
    apply Fin.ext
    show (0 + 1) % r = 1
    rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
  have hstep : ∀ j < r - 1, c (cycIdx (⟨1, by omega⟩ : Fin r) j) % l = 1 := by
    intro j hj
    refine h1 _ ?_
    intro hcontra
    have hv : (cycIdx (⟨1, by omega⟩ : Fin r) j).val = 1 + j := by
      show (1 + j) % r = 1 + j
      rw [Nat.mod_eq_of_lt (by omega)]
    have h0 : (cycIdx (⟨1, by omega⟩ : Fin r) j).val = 0 := by rw [hcontra]
    omega
  have hz := gap_zero hl hl3 hprim p c hp hlarge hrec (⟨1, by omega⟩ : Fin r) (r - 1)
    (by omega) hstep
  have hy0 : yseq (l := l) p (⟨0, by omega⟩ : Fin r) = 0 := by
    have h := hz (r - 1) (le_refl _)
    rwa [hcyc] at h
  have hy1 : yseq (l := l) p (⟨1, by omega⟩ : Fin r) = 0 := by
    have h := hz 0 (Nat.zero_le _)
    simpa using h
  -- the exceptional relation at `0` becomes `8 = 0` in `ZMod l`
  have hrel := step_rel hl p c hrec (⟨0, by omega⟩ : Fin r)
  have hc0 : ((c ⟨0, by omega⟩ : ℕ) : ZMod l) = 9 := A245211Gen.cast_mod' _ _ h9
  rw [hnext, hy1, hy0, mul_zero, hc0] at hrel
  have h8 : ((8 : ℕ) : ZMod l) = 0 := by
    have h := hrel
    rw [mul_zero, zero_add] at h
    push_cast
    linear_combination h
  have hdvd : l ∣ 8 := (CharP.cast_eq_zero_iff (ZMod l) l 8).mp h8
  have hdvd2 : l ∣ 2 ^ 3 := by
    rw [show (2 : ℕ) ^ 3 = 8 by norm_num]
    exact hdvd
  have h2 : l = 2 := (Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp (hl.dvd_of_dvd_pow hdvd2)
  omega

/-- Auxiliary core of the distinct-vertices case: if the run from `z+1` back to
`x` is neutral and has length `≥ l - 2`, then `2^(g+1) = -3` where `g` is the
length of the other (neutral) run, hence `g + 1 = d`, contradicting `g + 1 < d`. -/
theorem distinct_core {r l : ℕ} (hl : l.Prime) (hl3 : 3 < l)
    (hprim : IsPrimitiveRoot (2 : ZMod l) (l - 1))
    (p c : Fin r → ℕ) (hp : ∀ i, (p i).Prime) (hlarge : ∀ i, l < p i)
    (hrec : ∀ i, 2 * p (cycleNext i) + 1 = c i * p i)
    (x z : Fin r) (hx : c x % l = 3 % l) (hz : c z % l = 3 % l)
    (d : ℕ) (hd1 : (l - 1) / 2 < d) (hd2 : d < l - 1) (hd3 : (2 : ZMod l) ^ d = -3)
    (g h : ℕ) (hgapH : cycIdx (cycleNext z) h = x) (hH : l - 2 ≤ h)
    (hstepH : ∀ j < h, c (cycIdx (cycleNext z) j) % l = 1)
    (hgapG : cycIdx (cycleNext x) g = z)
    (hstepG : ∀ j < g, c (cycIdx (cycleNext x) j) % l = 1) : False := by
  haveI : Fact l.Prime := ⟨hl⟩
  have h2ne : (2 : ZMod l) ≠ 0 := zmod_two_ne_zero hl hl3
  have h3ne : (3 : ZMod l) ≠ 0 := zmod_three_ne_zero hl hl3
  -- the `h`-run is neutral and long, so it is identically zero
  have hZH := gap_zero hl hl3 hprim p c hp hlarge hrec (cycleNext z) h hH hstepH
  have hyz1 : yseq (l := l) p (cycleNext z) = 0 := by
    have h := hZH 0 (Nat.zero_le h)
    simpa using h
  have hyx : yseq (l := l) p x = 0 := by
    have h := hZH h (le_refl h)
    rw [hgapH] at h
    exact h
  -- the step at `x` gives `y (x+1) = -1`
  have h3x : ((c x : ℕ) : ZMod l) = 3 := A245211Gen.cast_mod' _ _ hx
  have hrelx := step_rel hl p c hrec x
  rw [h3x, hyx, mul_zero] at hrelx
  have hynextx : yseq (l := l) p (cycleNext x) = -1 := by
    refine mul_left_cancel₀ h2ne ?_
    rw [mul_neg, mul_one]
    linear_combination hrelx
  -- the step at `z` gives `3 * y z = 2`
  have h3z : ((c z : ℕ) : ZMod l) = 3 := A245211Gen.cast_mod' _ _ hz
  have hrelz := step_rel hl p c hrec z
  rw [h3z, hyz1, mul_zero] at hrelz
  have h3yz : (3 : ZMod l) * yseq (l := l) p z = 2 := by
    linear_combination hrelz.symm
  have hyz : yseq (l := l) p z = 2 * (3 : ZMod l)⁻¹ := by
    calc yseq (l := l) p z
        = (3 : ZMod l)⁻¹ * ((3 : ZMod l) * yseq (l := l) p z) := by
          rw [← mul_assoc, inv_mul_cancel₀ h3ne, one_mul]
      _ = (3 : ZMod l)⁻¹ * 2 := by rw [h3yz]
      _ = 2 * (3 : ZMod l)⁻¹ := by ring
  -- running the neutral steps from `x+1` to `z`
  have hrunG := run_pow (fun j => yseq (l := l) p (cycIdx (cycleNext x) j)) g (fun j hj => by
    rw [cycIdx_succ]
    exact step_neutral hl p c hrec _ (hstepG j hj))
  rw [hgapG, hyz, cycIdx_zero, hynextx] at hrunG
  -- hence `2^(g+1) = -3`
  have hpow : (2 : ZMod l) ^ (g + 1) = -3 := by
    have h1 : (2 : ZMod l) ^ (g + 1) * (3 : ZMod l)⁻¹ = -1 := by
      calc (2 : ZMod l) ^ (g + 1) * (3 : ZMod l)⁻¹
          = (2 : ZMod l) ^ g * 2 * (3 : ZMod l)⁻¹ := by rw [pow_succ]
        _ = (2 : ZMod l) ^ g * (2 * (3 : ZMod l)⁻¹) := by ring
        _ = -1 := hrunG
    calc (2 : ZMod l) ^ (g + 1)
        = (2 : ZMod l) ^ (g + 1) * (3 : ZMod l)⁻¹ * 3 := by
          rw [mul_assoc, inv_mul_cancel₀ h3ne, mul_one]
      _ = -1 * 3 := by rw [h1]
      _ = -3 := by ring
  -- the `g`-run must be shorter than `(l-1)/2`, because `2^((l-1)/2) = -1`
  have hg_lt : g < (l - 1) / 2 := by
    by_contra hcon
    have hcon' : (l - 1) / 2 ≤ g := by omega
    have hrunM := run_pow (fun j => yseq (l := l) p (cycIdx (cycleNext x) j)) ((l - 1) / 2)
      (fun j hj => by
        rw [cycIdx_succ]
        exact step_neutral hl p c hrec _ (hstepG j (lt_of_lt_of_le hj hcon')))
    rw [cycIdx_zero, hynextx, two_half_pow hl hl3 hprim] at hrunM
    have h1 : yseq (l := l) p (cycIdx (cycleNext x) ((l - 1) / 2)) = 1 := by
      linear_combination -hrunM
    exact y_ne_one hl p hp hlarge _ h1
  -- but then `g + 1 < d` while `2^(g+1) = 2^d = -3` forces `g + 1 = d`
  have hlt1 : g + 1 < d := by omega
  have hlt2 : g + 1 < l - 1 := by omega
  have heq : g + 1 = d := hprim.pow_inj hlt2 hd2 (by rw [hpow, hd3])
  omega

/-- **Branch 2, distinct vertices.** The multiplier `3` at two distinct vertices
`a ≠ b` and `1` at every other vertex is impossible. -/
theorem branch2_distinct {r l : ℕ} (hl : l.Prime) (hl3 : 3 < l) (hr : r = 3 * l)
    (hprim : IsPrimitiveRoot (2 : ZMod l) (l - 1))
    (hd : ∃ d : ℕ, (l - 1) / 2 < d ∧ d < l - 1 ∧ (2 : ZMod l) ^ d = -3)
    (p c : Fin r → ℕ) (hp : ∀ i, (p i).Prime) (hlarge : ∀ i, l < p i)
    (hrec : ∀ i, 2 * p (cycleNext i) + 1 = c i * p i)
    (a b : Fin r) (hab : a ≠ b) (h3a : c a % l = 3 % l) (h3b : c b % l = 3 % l)
    (h1 : ∀ i, i ≠ a → i ≠ b → c i % l = 1) : False := by
  obtain ⟨d, hd1, hd2, hd3⟩ := hd
  obtain ⟨g, h, hsum, hgapG, hgapH⟩ := exists_gap a b hab
  -- every vertex strictly between `a+1` and `b` (the `g`-gap) is neutral
  have hstepG : ∀ j < g, c (cycIdx (cycleNext a) j) % l = 1 := by
    intro j hj
    refine h1 _ ?_ ?_
    · exact cycleNext_idx_ne_self a (by omega)
    · intro hcontra
      have hjr : j < r := by omega
      have hgr : g < r := by omega
      have := cycIdx_inj (cycleNext a) hjr hgr (by rw [hcontra, hgapG])
      omega
  -- every vertex strictly between `b+1` and `a` (the `h`-gap) is neutral
  have hstepH : ∀ j < h, c (cycIdx (cycleNext b) j) % l = 1 := by
    intro j hj
    refine h1 _ ?_ ?_
    · intro hcontra
      have hjr : j < r := by omega
      have hhr : h < r := by omega
      have := cycIdx_inj (cycleNext b) hjr hhr (by rw [hcontra, hgapH])
      omega
    · exact cycleNext_idx_ne_self b (by omega)
  -- the two gaps add up to `r - 2 = 3l - 2`, so one of them is `≥ l - 2`
  by_cases hlong : l - 2 ≤ h
  · exact distinct_core hl hl3 hprim p c hp hlarge hrec a b h3a h3b d hd1 hd2 hd3
      g h hgapH hlong hstepH hgapG hstepG
  · have hlong : l - 2 ≤ g := by omega
    exact distinct_core hl hl3 hprim p c hp hlarge hrec b a h3b h3a d hd1 hd2 hd3
      h g hgapG hlong hstepG hgapH hstepH

/-! ### Branch 2 arithmetic: `v₃(2^(3l)+1) = 2` and the divisor congruence -/

theorem nine_dvd (l : ℕ) (hl : l.Prime) (hl3 : 3 < l) : 9 ∣ 2 ^ (3 * l) + 1 := by
  have hodd : Odd l := by
    rcases hl.eq_two_or_odd' with h | h
    · omega
    · exact h
  have h8 : (2 : ZMod 9) ^ 3 = -1 := by decide
  have hpow : (2 : ZMod 9) ^ (3 * l) = -1 := by
    rw [pow_mul, h8, hodd.neg_one_pow]
  have hcast : ((2 ^ (3 * l) + 1 : ℕ) : ZMod 9) = 0 := by
    push_cast
    rw [hpow]
    ring
  exact (ZMod.natCast_eq_zero_iff _ 9).mp hcast

theorem not_twentyseven_dvd (l : ℕ) (hl : l.Prime) (hl3 : 3 < l) :
    ¬ 27 ∣ 2 ^ (3 * l) + 1 := by
  rintro hdvd
  have hcast27 : ((2 ^ (3 * l) + 1 : ℕ) : ZMod 27) = 0 :=
    (ZMod.natCast_eq_zero_iff _ 27).mpr hdvd
  push_cast at hcast27
  have h2cube : (2 : ZMod 27) ^ 3 = 8 := by decide
  have h8cube : ((8 : ZMod 27) ^ 3) = -1 := by decide
  have h8sq : (8 : ZMod 27) ^ 2 = 10 := by decide
  have h3l : l % 3 ≠ 0 := by
    intro h
    have h3dvd : 3 ∣ l := Nat.dvd_of_mod_eq_zero h
    rcases (Nat.dvd_prime hl).mp h3dvd with h1 | h1
    · exact absurd h1 (by norm_num)
    · rw [h1] at hl3
      exact absurd hl3 (Nat.lt_irrefl l)
  have hmod : l % 3 = 1 ∨ l % 3 = 2 := by
    have hlt := Nat.mod_lt l (by norm_num : 0 < 3)
    omega
  -- reduce `8^l` with `l = 3 * (l / 3) + l % 3` and `8^3 = -1`
  have hsplit : (8 : ZMod 27) ^ l = ((8 : ZMod 27) ^ 3) ^ (l / 3) * (8 : ZMod 27) ^ (l % 3) := by
    conv_lhs => rw [← Nat.div_add_mod l 3]
    rw [pow_add, pow_mul]
  have hval : (8 : ZMod 27) ^ l = 8 ∨ (8 : ZMod 27) ^ l = -8 ∨
      (8 : ZMod 27) ^ l = 10 ∨ (8 : ZMod 27) ^ l = -10 := by
    rw [hsplit, h8cube]
    rcases hmod with h1 | h2
    · rw [h1, pow_one]
      rcases neg_one_pow_eq_or (R := ZMod 27) (l / 3) with h | h
      · left
        rw [h, one_mul]
      · right; left
        rw [h]
        ring
    · rw [h2, h8sq]
      rcases neg_one_pow_eq_or (R := ZMod 27) (l / 3) with h | h
      · right; right; left
        rw [h, one_mul]
      · right; right; right
        rw [h]
        ring
  have h2pow : (2 : ZMod 27) ^ (3 * l) = (8 : ZMod 27) ^ l := by
    rw [pow_mul, h2cube]
  have hne : (8 : ZMod 27) ^ l + 1 ≠ 0 := by
    rcases hval with h | h | h | h <;> rw [h] <;> decide
  rw [h2pow] at hcast27
  exact hne hcast27

theorem prime_dvd_pow_three_l_add_one {l q : ℕ} (hl : l.Prime) (hl3 : 3 < l)
    (hq : q.Prime) (hdiv : q ∣ 2 ^ (3 * l) + 1) (hq3 : q ≠ 3) : l ∣ q - 1 := by
  haveI : Fact q.Prime := ⟨hq⟩
  have hl3' : 0 < 3 * l := by omega
  have h7cube : (2 : ZMod 7) ^ 3 = 1 := by decide
  -- `2^(3l) = -1` in `ZMod q`
  have hp : (2 : ZMod q) ^ (3 * l) = -1 := by
    have hcast : ((2 ^ (3 * l) + 1 : ℕ) : ZMod q) = 0 :=
      (ZMod.natCast_eq_zero_iff _ q).mpr hdiv
    push_cast at hcast
    linear_combination hcast
  -- `2 ≠ 0`, i.e. `q ≠ 2`
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h0
    rw [h0, zero_pow hl3'.ne'] at hp
    have hp' : (-1 : ZMod q) = 0 := hp.symm
    have h1 : (1 : ZMod q) = 0 := neg_eq_zero.mp hp'
    have h1' : ((1 : ℕ) : ZMod q) = 0 := by rw [Nat.cast_one]; exact h1
    have hq1 : q ∣ 1 := (ZMod.natCast_eq_zero_iff 1 q).mp h1'
    have h2le : 2 ≤ q := hq.two_le
    rw [Nat.dvd_one.mp hq1] at h2le
    exact absurd h2le (by norm_num)
  -- the order of `2` divides `6 * l` and `q - 1`
  have hord6l : orderOf (2 : ZMod q) ∣ 6 * l := by
    refine orderOf_dvd_of_pow_eq_one ?_
    have h6 : (2 : ZMod q) ^ (6 * l) = ((2 : ZMod q) ^ (3 * l)) ^ 2 := by
      rw [show 6 * l = 3 * l * 2 by ring, pow_mul]
    rw [h6, hp]
    ring
  have hordq : orderOf (2 : ZMod q) ∣ q - 1 := ZMod.orderOf_dvd_card_sub_one h2ne
  -- the order does not divide `3 * l`: else `2^(3l) = 1 = -1`, so `2 = 0`
  have hnot3l : ¬ orderOf (2 : ZMod q) ∣ 3 * l := by
    intro hd
    have h1 : (2 : ZMod q) ^ (3 * l) = 1 :=
      (orderOf_dvd_iff_pow_eq_one (x := (2 : ZMod q)) (n := 3 * l)).mp hd
    rw [hp] at h1
    have h2 : (2 : ZMod q) = 0 := by linear_combination -h1
    exact h2ne h2
  -- the order does not divide `6`: else `q ∣ 63`, and `q ∈ {3, 7}`, both impossible
  have hnot6 : ¬ orderOf (2 : ZMod q) ∣ 6 := by
    intro hd
    have h26 : (2 : ZMod q) ^ 6 = 1 :=
      (orderOf_dvd_iff_pow_eq_one (x := (2 : ZMod q)) (n := 6)).mp hd
    have h63 : q ∣ 63 := by
      have h0 : ((2 ^ 6 - 1 : ℕ) : ZMod q) = 0 := by
        have hc : ((2 ^ 6 : ℕ) : ZMod q) = 1 := by
          rw [Nat.cast_pow, Nat.cast_ofNat]
          exact h26
        rw [Nat.cast_sub (by norm_num : 1 ≤ 2 ^ 6), hc]
        ring
      have := (ZMod.natCast_eq_zero_iff (2 ^ 6 - 1) q).mp h0
      norm_num at this
      exact this
    have hq7 : q = 7 := by
      have hmem : q ∣ 3 ^ 2 * 7 := by
        rw [show 3 ^ 2 * 7 = 63 by norm_num]
        exact h63
      rcases hq.dvd_mul.mp hmem with h | h
      · have h3 : q ∣ 3 := hq.dvd_of_dvd_pow h
        rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp h3 with h1 | h1
        · exfalso
          have h2le : 2 ≤ q := hq.two_le
          rw [h1] at h2le
          exact absurd h2le (by norm_num)
        · exfalso
          exact hq3 h1
      · rcases (Nat.dvd_prime (by norm_num : Nat.Prime 7)).mp h with h1 | h1
        · exfalso
          have h2le : 2 ≤ q := hq.two_le
          rw [h1] at h2le
          exact absurd h2le (by norm_num)
        · exact h1
    subst hq7
    have h1 : (2 : ZMod 7) ^ (3 * l) = 1 := by
      rw [pow_mul, h7cube, one_pow]
    rw [hp] at h1
    have h2 : (2 : ZMod 7) = 0 := by linear_combination -h1
    have hdvd : (7 : ℕ) ∣ 2 := (ZMod.natCast_eq_zero_iff 2 7).mp (by rw [Nat.cast_ofNat]; exact h2)
    exact absurd hdvd (by norm_num)
  -- hence `l` divides the order (else `ord` is coprime to `l` and divides `6`)
  have hlord : l ∣ orderOf (2 : ZMod q) := by
    by_contra hnl
    have hcop : Nat.Coprime (orderOf (2 : ZMod q)) l := ((hl.coprime_iff_not_dvd).mpr hnl).symm
    exact hnot6 (hcop.dvd_mul_right.mp hord6l)
  exact dvd_trans hlord hordq

/-! ### Token allocation machinery (from the lead cycle block) -/

/-- The cyclic successor is `(· + 1)` in `Fin r`. -/
theorem cycleNext_eq_add_one {r : ℕ} [NeZero r] (i : Fin r) : cycleNext i = i + 1 := by
  apply Fin.ext
  simp [cycleNext, Fin.val_add, Nat.add_mod]

/-- The cyclic successor is bijective. -/
theorem cycleNext_bijective {r : ℕ} [NeZero r] : Function.Bijective (@cycleNext r) := by
  have hinj : Function.Injective (@cycleNext r) := by
    intro i j hij
    rw [cycleNext_eq_add_one, cycleNext_eq_add_one] at hij
    exact add_right_cancel hij
  exact Finite.injective_iff_bijective.mp hinj


/-- The product of the list entries allocated to a single index. -/
def tokenMult {ι : Type*} [DecidableEq ι] (L : List ℕ) (pos : Fin L.length → ι) (i : ι) : ℕ :=
  ∏ j : Fin L.length, if pos j = i then L.get j else 1

/-- Splitting the multiplier at the head of the list. -/
theorem tokenMult_cons {ι : Type*} [DecidableEq ι] (a : ℕ) (L : List ℕ)
    (pos0 : ι) (pos : Fin L.length → ι) (i : ι) :
    tokenMult (a :: L) (Fin.cons pos0 pos) i = (if pos0 = i then a else 1) * tokenMult L pos i := by
  simp only [tokenMult, List.length_cons, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
    List.get_cons_zero, List.get_cons_succ]
  split <;> simp


/-- Moving the origin of a finite cycle commutes with cyclic successor. -/
theorem cycleNext_add {r : ℕ} [NeZero r] (i s : Fin r) : cycleNext (i + s) = cycleNext i + s := by
  rw [cycleNext_eq_add_one, cycleNext_eq_add_one, add_right_comm]

/-- A token product whose entries are all `1` modulo `m` is `1` modulo `m`. -/
theorem tokenMult_mod_one {ι : Type*} [DecidableEq ι] {m : ℕ} (hm : 1 < m) (L : List ℕ)
    (hL : ∀ q ∈ L, q % m = 1) (pos : Fin L.length → ι) (i : ι) :
    tokenMult L pos i % m = 1 := by
  have hcast : (tokenMult L pos i : ZMod m) = 1 := by
    unfold tokenMult
    push_cast
    refine Finset.prod_eq_one (fun j _ => ?_)
    split_ifs with h
    · have hq := hL _ (List.get_mem L j)
      have h' : (L.get j : ZMod m) = ((1 : ℕ) : ZMod m) :=
        (ZMod.natCast_eq_natCast_iff' (L.get j) 1 m).mpr (by rw [hq, Nat.mod_eq_of_lt hm])
      simpa using h'
    · norm_num
  have h1 : (tokenMult L pos i : ZMod m) = ((1 : ℕ) : ZMod m) := by simpa using hcast
  rw [(ZMod.natCast_eq_natCast_iff' (tokenMult L pos i) 1 m).mp h1, Nat.mod_eq_of_lt hm]

/-! ### The mod-3 walk: the two `3`-factors cannot sit at non-adjacent positions

Every `p i` is a prime `> 3` (in the H1 use `p i > m > 4`), so `(p i : ZMod 3) ≠ 0`.
Reducing `2 * p (cycleNext i) + 1 = c i * p i` mod 3 gives a walk on `{1, 2}`:
`c i ≡ 0` forces the next value to be `1`, `c i ≡ 1` sends `1` to `0` (impossible) and
fixes `2`, `c i ≡ 2` sends `1` to `2` and `2` to `0`.  Hence a position followed by a
`c ≡ 1` position cannot carry the value `1`, i.e. every successor of a `c ≡ 0` position
has `c ≡ 0` or `c ≡ 2`.  In H1 the token list is `3 :: 3 :: e :: L` with `e ≡ 2` and
`L ≡ 1 (mod 3)`, so there are exactly two positions with `c ≡ 0` (the two `3`-tokens,
possibly equal) and exactly one position `J` with `c ≡ 2`.  If the two `3`-tokens sit at
adjacent positions `a`, `a + 1` then `cycleNext a = a + 1` and `cycleNext (a+1) = J`; if
they sit at distinct non-adjacent positions the successor of each must be `J`, forcing
both to be `J`, hence `a = b` — contradiction.  (The same-position case is not excluded
here; it is killed by the mod-`m` walk, see `branch1_same`.) -/

/-! ### Counting the tokens equal to `3` -/

/-- A product over `Fin L.length` of the entries of `L` is the product of `L`. -/
theorem prod_get_eq_prod {α : Type*} [CommMonoid α] (L : List α) :
    ∏ i : Fin L.length, L.get i = L.prod := by
  induction L with
  | nil => simp
  | cons a L ih =>
      rw [List.prod_cons, ← ih]
      simp only [List.length_cons]
      rw [Fin.prod_univ_succ]
      congr 1

/-- A prime factorization of `2^(3l)+1` contains exactly two factors `3`. -/
theorem three_count_eq_two {r l : ℕ} (hl : l.Prime) (hl3 : 3 < l) (hr : r = 3 * l)
    (L : List ℕ) (hL : ∀ q ∈ L, q.Prime) (hprod : L.prod = 2 ^ r + 1) :
    (Finset.univ.filter (fun j : Fin L.length => L.get j = 3)).card = 2 := by
  classical
  have hne0 : L.prod ≠ 0 := by rw [hprod]; positivity
  have h9 : (3 : ℕ) ^ 2 ∣ L.prod := by rw [hprod, hr]; simpa using nine_dvd l hl hl3
  have h27 : ¬ (3 : ℕ) ^ 3 ∣ L.prod := by
    rw [hprod, hr]; simpa using not_twentyseven_dvd l hl hl3
  have hlow : 2 ≤ (L.prod).factorization 3 :=
    (Nat.prime_three.pow_dvd_iff_le_factorization hne0).mp h9
  have hhigh : ¬ 3 ≤ (L.prod).factorization 3 := fun h =>
    h27 ((Nat.prime_three.pow_dvd_iff_le_factorization hne0).mpr h)
  have hfact : (L.prod).factorization 3
      = (Finset.univ.filter (fun j : Fin L.length => L.get j = 3)).card := by
    conv_lhs => rw [← prod_get_eq_prod (L := L)]
    rw [Nat.factorization_prod_apply (fun x _ => (hL _ (List.get_mem ..)).ne_zero)]
    trans ∑ j : Fin L.length, (if L.get j = 3 then 1 else 0)
    · refine Finset.sum_congr rfl (fun j _ => ?_)
      by_cases hj : L.get j = 3
      · rw [if_pos hj, hj]; exact Nat.Prime.factorization_self Nat.prime_three
      · rw [if_neg hj, Nat.factorization_eq_zero_of_not_dvd]
        intro hdvd
        exact hj (((hL _ (List.get_mem ..)).dvd_iff_eq (a := 3) (by norm_num)).mp hdvd)
    · exact (Finset.card_filter (fun j : Fin L.length => L.get j = 3) Finset.univ).symm
  omega

end A245211Asm2

namespace A245211Rot

open Function

/-- Cyclic successor on `Fin r`, defined also for the empty domain. -/
def cycleNext {r : ℕ} (i : Fin r) : Fin r :=
  ⟨(i.val + 1) % r, Nat.mod_lt _ (by have hi := i.isLt; omega)⟩

/-- The explicit modular successor agrees with addition in `Fin r`. -/
theorem cycleNext_eq_add_one {r : ℕ} [NeZero r] (i : Fin r) :
    cycleNext i = i + 1 := by
  apply Fin.ext
  simp [cycleNext, Fin.val_add, Nat.add_mod]

/-- Moving the origin of a finite cycle commutes with cyclic successor. -/
theorem cycleNext_add {r : ℕ} [NeZero r] (i s : Fin r) :
    cycleNext i + s = cycleNext (i + s) := by
  simp only [cycleNext_eq_add_one]
  abel

/-- **The rotation lemma.**  If the multiplier `c` is `9` modulo `l` at a single
position `i0` and `1` modulo `l` everywhere else, then the cyclic rotation by `i0`
puts the `9` at position `0`, keeps the exact recurrence `2 p (next ·) + 1 = c · p`,
and preserves primality and any lower bound on the tokens. -/
theorem rotate_nine {r : ℕ} [NeZero r] (p c : Fin r → ℕ) (l : ℕ) (i0 : Fin r)
    (hrec : ∀ i, 2 * p (cycleNext i) + 1 = c i * p i)
    (h9 : c i0 % l = 9 % l)
    (h1 : ∀ i, i ≠ i0 → c i % l = 1)
    (hprime : ∀ i, (p i).Prime)
    (hbig : ∀ i, l < p i) :
    ∃ p' c' : Fin r → ℕ,
      (∀ i, 2 * p' (cycleNext i) + 1 = c' i * p' i) ∧
      c' 0 % l = 9 % l ∧
      (∀ i, i ≠ 0 → c' i % l = 1) ∧
      (∀ i, (p' i).Prime) ∧
      (∀ i, l < p' i) := by
  refine ⟨fun i => p (i + i0), fun i => c (i + i0), ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    have h := hrec (i + i0)
    rw [← cycleNext_add] at h
    exact h
  · simpa using h9
  · intro i hi
    exact h1 _ (by
      intro h
      have h' : i + i0 = 0 + i0 := by rw [h]; simp
      exact hi (add_right_cancel h'))
  · intro i
    exact hprime (i + i0)
  · intro i
    exact hbig (i + i0)

/-- The same rotation read as an exponent-only statement: the rotated pattern is
exactly the hypothesis pair of `branch2_same`, so a caller cannot apply it to the
wrong vertex by accident. -/
theorem rotate_nine_pattern {r : ℕ} [NeZero r] (c : Fin r → ℕ) (l : ℕ) (i0 : Fin r)
    (h9 : c i0 % l = 9 % l) (h1 : ∀ i, i ≠ i0 → c i % l = 1) :
    (fun i : Fin r => c (i + i0)) 0 % l = 9 % l ∧
      (∀ i : Fin r, i ≠ 0 → (fun i : Fin r => c (i + i0)) i % l = 1) := by
  refine ⟨by simpa using h9, ?_⟩
  intro i hi
  exact h1 _ (by
    intro h
    have h' : i + i0 = 0 + i0 := by rw [h]; simp
    exact hi (add_right_cancel h'))

/-- **Call-site form.**  With `branch2_same` at the fixed origin taken as a
hypothesis, the version at an ARBITRARY origin `i0` follows with no extra
hypotheses: this is exactly the `False` needed when the `9` sits at a general
position, and it fixes the shape of the rotation's output. -/
theorem branch2_same_general {r l : ℕ} [NeZero r] (hl : l.Prime) (hl3 : 3 < l) (hr : r = 3 * l)
    (hprim : IsPrimitiveRoot (2 : ZMod l) (l - 1))
    (branch2_same : ∀ (p c : Fin r → ℕ), (∀ i, (p i).Prime) → (∀ i, l < p i) →
      (∀ i, 2 * p (cycleNext i) + 1 = c i * p i) → c 0 % l = 9 % l →
      (∀ i, i ≠ 0 → c i % l = 1) → False)
    (p c : Fin r → ℕ) (hp : ∀ i, (p i).Prime) (hlarge : ∀ i, l < p i)
    (hrec : ∀ i, 2 * p (cycleNext i) + 1 = c i * p i)
    (i0 : Fin r) (h9 : c i0 % l = 9 % l) (h1 : ∀ i, i ≠ i0 → c i % l = 1) : False := by
  obtain ⟨p', c', hrec', h9', h1', hp', hbig'⟩ :=
    rotate_nine p c l i0 hrec h9 h1 hp hlarge
  exact branch2_same p' c' hp' hbig' hrec' h9' h1'

end A245211Rot


namespace A245211Cast

open Finset

-- `hl3` is part of the caller's interface (it fixes the modulus range); the cast
-- computation itself works for any `l`, so the hypothesis is not used in the proof.
theorem cast_factorization_three {l : ℕ} (hl3 : 3 < l)
    (hF2 : ∀ q : ℕ, q.Prime → q ∣ 2 ^ (3 * l) + 1 → q ≠ 3 → ((q : ℕ) : ZMod l) = 1)
    (d : ℕ) (hdpos : 0 < d) (hdvd : d ∣ 2 ^ (3 * l) + 1) :
    ((d : ℕ) : ZMod l) = (3 : ZMod l) ^ (d.factorization 3) := by
  have hne : d ≠ 0 := hdpos.ne'
  have hcast : ((∏ p ∈ d.primeFactors, p ^ d.factorization p : ℕ) : ZMod l)
      = ∏ p ∈ d.primeFactors, (p : ZMod l) ^ (d.factorization p) := by
    push_cast
    rfl
  calc ((d : ℕ) : ZMod l)
      = ((∏ p ∈ d.primeFactors, p ^ d.factorization p : ℕ) : ZMod l) := by
        conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hne]
    _ = ∏ p ∈ d.primeFactors, (p : ZMod l) ^ (d.factorization p) := hcast
    _ = ∏ p ∈ d.primeFactors,
          (if 3 = p then (3 : ZMod l) ^ (d.factorization 3) else 1) := by
        refine Finset.prod_congr rfl ?_
        intro p hp
        have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hpd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
        by_cases h3 : p = 3
        · subst h3
          simp
        · have hq : (p : ZMod l) = 1 := hF2 p hpp (hpd.trans hdvd) h3
          rw [hq, one_pow]
          simp only [if_neg (fun h : 3 = p => h3 h.symm)]
    _ = (3 : ZMod l) ^ (d.factorization 3) := by
        rw [Finset.prod_ite_eq]
        by_cases hmem : 3 ∈ d.primeFactors
        · rw [if_pos hmem]
        · rw [if_neg hmem]
          have hzero : d.factorization 3 = 0 := by
            rw [Nat.factorization_eq_zero_of_not_dvd]
            intro h3d
            exact hmem ((Nat.mem_primeFactors).mpr
              ⟨Nat.prime_three, h3d, hne⟩)
          rw [hzero, pow_zero]

end A245211Cast

namespace A245211B2E

/-- Read a residue equality `mod l` off a `ZMod l` cast equality. -/
theorem mod_eq_of_cast {l a b : ℕ} (h : ((a : ℕ) : ZMod l) = ((b : ℕ) : ZMod l)) :
    a % l = b % l := (ZMod.natCast_eq_natCast_iff' a b l).mp h

/-- **Branch 2 elimination.**  A cyclic prime-token sequence of period `r = 3l`
(`l > 3` prime, `2` a primitive root mod `l`) whose multiplier product is `2^r + 1`
cannot have every multiplier of the shape `3 ^ v_3(c)`.  Indeed `v_3(2^(3l)+1) = 2`,
so the multipliers carry either one `9` or two `3`s, and both cases are killed by
`A245211Asm2.branch2_same` (after rotation) and `A245211Asm2.branch2_distinct`. -/
theorem branch2_elim {r l : ℕ} [NeZero r] (hl : l.Prime) (hl3 : 3 < l) (hr : r = 3 * l)
    (hprim : IsPrimitiveRoot (2 : ZMod l) (l - 1))
    (hd : ∃ d : ℕ, (l - 1) / 2 < d ∧ d < l - 1 ∧ (2 : ZMod l) ^ d = -3)
    (p c : Fin r → ℕ) (hp : ∀ i, (p i).Prime) (hlarge : ∀ i, l < p i)
    (hrec : ∀ i, 2 * p (A245211B1.cycleNext i) + 1 = c i * p i)
    (hprod : (∏ i, c i) = 2 ^ r + 1)
    (hcast : ∀ i, ((c i : ℕ) : ZMod l) = (3 : ZMod l) ^ ((c i).factorization 3)) : False := by
  classical
  have hl1 : 1 < l := by have := hl.two_le; omega
  -- every multiplier is positive, hence nonzero
  have hprodpos : 0 < ∏ i, c i := by rw [hprod]; positivity
  have hcpos : ∀ i, 0 < c i := fun i =>
    Nat.pos_of_dvd_of_pos (Finset.dvd_prod_of_mem c (Finset.mem_univ i)) hprodpos
  -- `v_3` of the product is exactly two
  have h9 : (3 : ℕ) ^ 2 ∣ ∏ i, c i := by
    rw [hprod, hr]; simpa using A245211Asm2.nine_dvd l hl hl3
  have h27 : ¬ (3 : ℕ) ^ 3 ∣ ∏ i, c i := by
    rw [hprod, hr]; simpa using A245211Asm2.not_twentyseven_dvd l hl hl3
  have hlow : 2 ≤ (∏ i, c i).factorization 3 :=
    (Nat.prime_three.pow_dvd_iff_le_factorization hprodpos.ne').mp h9
  have hhigh : ¬ 3 ≤ (∏ i, c i).factorization 3 := fun h =>
    h27 ((Nat.prime_three.pow_dvd_iff_le_factorization hprodpos.ne').mpr h)
  have hv3 : (∏ i, c i).factorization 3 = 2 := by omega
  have hsum : ∑ i, (c i).factorization 3 = 2 := by
    rw [← hv3, Nat.factorization_prod_apply (p := 3) (S := Finset.univ) (g := c)
      (fun i _ => (hcpos i).ne')]
  rcases A245211Gen.sum_two_dichotomy (fun i => (c i).factorization 3) hsum with
      ⟨i0, hi0, hrest⟩ | ⟨i, j, hij, hi1, hj1, hrest⟩
  · -- Case A: a single `9 = 3^2`, `1 = 3^0` elsewhere
    have h9mod : c i0 % l = 9 % l := by
      refine (ZMod.natCast_eq_natCast_iff' (c i0) 9 l).mp ?_
      rw [hcast i0, hi0]
      norm_num
    have h1 : ∀ k, k ≠ i0 → c k % l = 1 := by
      intro k hk
      have h : ((c k : ℕ) : ZMod l) = ((1 : ℕ) : ZMod l) := by
        rw [hcast k, hrest k hk]
        norm_num
      have hmod := (ZMod.natCast_eq_natCast_iff' (c k) 1 l).mp h
      rwa [Nat.mod_eq_of_lt hl1] at hmod
    obtain ⟨p', c', hrec', h9', h1', hp', hbig'⟩ :=
      A245211Rot.rotate_nine p c l i0 hrec h9mod h1 hp hlarge
    exact A245211Asm2.branch2_same hl hl3 hr hprim p' c' hp' hbig' hrec' h9' h1'
  · -- Case B: two `3`s and `1` elsewhere
    have h3i : c i % l = 3 % l := by
      refine (ZMod.natCast_eq_natCast_iff' (c i) 3 l).mp ?_
      rw [hcast i, hi1]
      norm_num
    have h3j : c j % l = 3 % l := by
      refine (ZMod.natCast_eq_natCast_iff' (c j) 3 l).mp ?_
      rw [hcast j, hj1]
      norm_num
    have h1 : ∀ k, k ≠ i → k ≠ j → c k % l = 1 := by
      intro k hki hkj
      have h : ((c k : ℕ) : ZMod l) = ((1 : ℕ) : ZMod l) := by
        rw [hcast k, hrest k hki hkj]
        norm_num
      have hmod := (ZMod.natCast_eq_natCast_iff' (c k) 1 l).mp h
      rwa [Nat.mod_eq_of_lt hl1] at hmod
    exact A245211Asm2.branch2_distinct hl hl3 hr hprim hd p c hp hlarge hrec i j hij h3i h3j h1

end A245211B2E

namespace A245211B1E

/- **Branch 1 elimination.**  In the A245211 reduction, branch 1 puts
the two `3`-tokens in the multiplier list `3 :: 3 :: e :: L`.  Case-splitting on
the positions of those two tokens (same / adjacent / non-adjacent), the mod-`m`
walk kills the first two cases and the mod-`3` walk kills the third. -/
theorem branch1_elim {r m : ℕ} [NeZero r] (hr : 6 < r) (hm : m.Prime)
    (hm2 : m ≤ 2 ^ (r - 1)) (h4 : 2 ^ (r - 1) % m = 4)
    (h2r : 2 ^ (r - 2) % m = 2) (t : ℕ) (ht : t + 2 ≤ r) (h2t : 2 ^ t % m = 20)
    (h20 : 20 % m ≠ 0) (h32 : 32 % m ≠ 0)
    (e : ℕ) (L : List ℕ) (he3 : e % 3 = 2) (hem : e % m = 1)
    (hL : ∀ q ∈ L, q % 3 = 1 ∧ q % m = 1)
    (p : Fin r → ℕ) (hp : ∀ i, (p i).Prime) (hbig : ∀ i, 2 ^ (r - 1) < p i)
    (pos : Fin (3 :: 3 :: e :: L).length → Fin r) (hpos0 : pos ⟨0, by simp⟩ = 0)
    (hrec : ∀ i, 2 * p (A245211B1.cycleNext i) + 1 =
      A245211B1.tokenMult (3 :: 3 :: e :: L) pos i * p i) : False := by
  let c : Fin r → ℕ := fun i => A245211B1.tokenMult (3 :: 3 :: e :: L) pos i
  have hrec' : ∀ i, 2 * p (A245211B1.cycleNext i) + 1 = c i * p i := hrec
  have hm1 : 1 < m := hm.one_lt
  have h4lt : 4 < m := by
    have h := Nat.mod_lt (2 ^ (r - 1)) hm.pos
    omega
  have hmod3 : 3 % m = 3 := Nat.mod_eq_of_lt (by omega)
  have hl : ∀ i, m < p i := fun i => lt_of_le_of_lt hm2 (hbig i)
  have hl3 : ∀ i, 3 < p i := fun i => lt_trans (by omega) (hl i)
  have hLm : ∀ q ∈ L, q % m = 1 := fun q hq => (hL q hq).2
  have hL3 : ∀ q ∈ L, q % 3 = 1 := fun q hq => (hL q hq).1
  -- the mod-`m` residue of every multiplier only sees the two leading tokens
  have hmod : ∀ i : Fin r, c i % m =
      ((if pos ⟨0, by simp⟩ = i then 3 else 1) *
        (if pos ⟨1, by simp⟩ = i then 3 else 1)) % m := by
    intro i
    exact A245211B1.tokenMult_three_mod_m hm1 e L hem hLm pos i
  by_cases hsame : pos ⟨1, by simp⟩ = (0 : Fin r)
  · -- both `3`-tokens at the origin: the walk reaches `y 6 = 0`
    have h9 : c (0 : Fin r) % m = 9 % m := by
      rw [hmod (0 : Fin r), hpos0, if_pos rfl, if_pos hsame]
    have h1 : ∀ i : Fin r, i ≠ (0 : Fin r) → c i % m = 1 := by
      intro i hi
      rw [hmod i]
      have hA : ¬ (pos ⟨0, by simp⟩ = i) := fun h => hi (by rw [← h, hpos0])
      have hB : ¬ (pos ⟨1, by simp⟩ = i) := fun h => hi (by rw [← h, hsame])
      rw [if_neg hA, if_neg hB, mul_one, Nat.mod_eq_of_lt hm1]
    exact A245211B1.branch1_same' hr hm hm2 h4 h32 p c hp hl hrec' h9 h1
  · -- the two `3`-tokens sit at distinct positions `0` and `pos 1`
    have hne : pos ⟨1, by simp⟩ ≠ (0 : Fin r) := hsame
    have h30 : c (0 : Fin r) % m = 3 % m := by
      rw [hmod (0 : Fin r), hpos0, if_pos rfl, if_neg hsame]
    have h3b0 : c (pos ⟨1, by simp⟩) % m = 3 % m := by
      rw [hmod (pos ⟨1, by simp⟩)]
      rw [if_neg (fun h => hsame (by rw [← h, hpos0]))]
      rw [if_pos rfl]
    by_cases hadj : pos ⟨1, by simp⟩ = (1 : Fin r)
    · -- adjacent at the origin
      have hone : (0 : Fin r) + 1 = pos ⟨1, by simp⟩ := by
        rw [hadj]
        apply Fin.ext
        simp
      have h3a : c (0 : Fin r) % m = 3 := by rw [h30, hmod3]
      have h3b : c ((0 : Fin r) + 1) % m = 3 := by rw [hone, h3b0, hmod3]
      have h1n : ∀ i : Fin r, i ≠ (0 : Fin r) → i ≠ (0 : Fin r) + 1 → c i % m = 1 := by
        intro i hi0 hi1
        rw [hmod i]
        have hA : ¬ (pos ⟨0, by simp⟩ = i) := fun h => hi0 (by rw [← h, hpos0])
        have hB : ¬ (pos ⟨1, by simp⟩ = i) := fun h => hi1 (by rw [← h, hone])
        rw [if_neg hA, if_neg hB, mul_one, Nat.mod_eq_of_lt hm1]
      exact A245211B1A.branch1_adj hr hm hm2 h4 h2r t ht h2t h20 h32 p c hp hl
        hrec' (0 : Fin r) h3a h3b h1n
    · by_cases hwrap : pos ⟨1, by simp⟩ = (⟨r - 1, by omega⟩ : Fin r)
      · -- adjacent across the wrap-around
        have ha1 : (⟨r - 1, by omega⟩ : Fin r) + 1 = 0 := by
          apply Fin.ext
          simp only [Fin.val_add, Fin.val_zero]
          rw [Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < r)]
          rw [Nat.sub_add_cancel (by omega : 1 ≤ r), Nat.mod_self]
        have h3a : c (⟨r - 1, by omega⟩ : Fin r) % m = 3 := by
          rw [← hwrap, h3b0, hmod3]
        have h3b : c ((⟨r - 1, by omega⟩ : Fin r) + 1) % m = 3 := by
          rw [ha1, h30, hmod3]
        have h1n : ∀ i : Fin r, i ≠ (⟨r - 1, by omega⟩ : Fin r) →
            i ≠ (⟨r - 1, by omega⟩ : Fin r) + 1 → c i % m = 1 := by
          intro i hi0 hi1
          rw [hmod i]
          have hA : ¬ (pos ⟨0, by simp⟩ = i) := fun h => hi1 (by rw [← h, hpos0]; exact ha1.symm)
          have hB : ¬ (pos ⟨1, by simp⟩ = i) := fun h => hi0 (by rw [← h, hwrap])
          rw [if_neg hA, if_neg hB, mul_one, Nat.mod_eq_of_lt hm1]
        exact A245211B1A.branch1_adj hr hm hm2 h4 h2r t ht h2t h20 h32 p c hp hl
          hrec' (⟨r - 1, by omega⟩ : Fin r) h3a h3b h1n
      · -- non-adjacent: killed modulo `3`
        have hcyc : A245211B1.cycleNext (0 : Fin r) = (1 : Fin r) := by
          rw [A245211B1.cycleNext_eq_add_one]
          apply Fin.ext
          simp
        have hna : A245211B1.cycleNext (0 : Fin r) ≠ pos ⟨1, by simp⟩ := by
          intro h
          exact hadj (by rw [← h]; exact hcyc)
        have hnb : A245211B1.cycleNext (pos ⟨1, by simp⟩) ≠ (0 : Fin r) := by
          intro h
          have hval : ((pos ⟨1, by simp⟩).val + 1) % r = 0 := by
            have h1 := A245211B1.cycleNext_val (i := pos ⟨1, by simp⟩)
            rw [h] at h1
            simpa using h1.symm
          have hlt := (pos ⟨1, by simp⟩).isLt
          have hb : (pos ⟨1, by simp⟩).val = r - 1 := by
            rcases Nat.lt_or_ge ((pos ⟨1, by simp⟩).val + 1) r with hc | hc
            · rw [Nat.mod_eq_of_lt hc] at hval
              omega
            · omega
          refine hwrap (Fin.ext ?_)
          show (pos ⟨1, by simp⟩).val = (⟨r - 1, by omega⟩ : Fin r).val
          rw [hb]
        have ht0 : ((A245211B1.tokenMult (3 :: 3 :: e :: L) pos (0 : Fin r) : ℕ) : ZMod 3) = 0 := by
          have h := A245211B1.tokenMult_three_ZMod3 e L he3 hL3 pos (0 : Fin r)
          rw [hpos0] at h
          rw [if_pos rfl] at h
          simpa using h
        have htb : ((A245211B1.tokenMult (3 :: 3 :: e :: L) pos (pos ⟨1, by simp⟩) : ℕ)
            : ZMod 3) = 0 := by
          have h := A245211B1.tokenMult_three_ZMod3 e L he3 hL3 pos (pos ⟨1, by simp⟩)
          rw [if_neg (fun hh => hsame (by rw [← hh, hpos0]))] at h
          rw [if_pos rfl] at h
          simpa using h
        have hca : c (0 : Fin r) % 3 = 0 := by
          have hz : ((c (0 : Fin r) : ℕ) : ZMod 3) = 0 := ht0
          exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ 3).mp hz)
        have hcb : c (pos ⟨1, by simp⟩) % 3 = 0 := by
          have hz : ((c (pos ⟨1, by simp⟩) : ℕ) : ZMod 3) = 0 := htb
          exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ 3).mp hz)
        have honly : ∀ i : Fin r, c i % 3 = 0 → i = (0 : Fin r) ∨ i = pos ⟨1, by simp⟩ := by
          intro i hi
          rcases A245211B1.branch1_mod3_zero e L he3 hL3 pos i hi with h | h
          · exact Or.inl (by rw [h, hpos0])
          · exact Or.inr h
        have hJ : ∀ i : Fin r, c i % 3 = 2 → i = pos ⟨2, by simp⟩ :=
          A245211B1.branch1_mod3_two e L he3 hL3 pos
        exact A245211B1.branch1_mod3 p c hp hl3 hrec' (0 : Fin r) (pos ⟨1, by simp⟩)
          (pos ⟨2, by simp⟩) (fun h => hne h.symm) hna hnb hca hcb honly hJ (by omega)

end A245211B1E

open OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R3

set_option maxHeartbeats 1600000 in
theorem OMA.solution : OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R3.H1 := by
  intro n hn hcard h ha
  rcases h with h | h
  · obtain ⟨m, t, e, L, hm, hm2, ht, h4, h2r, h2t, h32, h20, hprime, hprod, he3, hem, hL⟩ := h
    set r : ℕ := n.primeFactors.card with hrdef
    have hr6 : 6 < r := hcard
    have hr3 : 3 ≤ r := by omega
    haveI : NeZero r := ⟨by omega⟩
    obtain ⟨pos, p, hpos0, hp2, hrec⟩ :=
      A245211B1.squarefree_token_cycle' hn ha hrdef.symm hr3 (3 :: 3 :: e :: L) hprime hprod
        ⟨0, by simp⟩
    exact A245211B1E.branch1_elim hr6 hm hm2 h4 h2r t ht h2t h20 h32 e L he3 hem hL
      p (fun i => (hp2 i).1) (fun i => (hp2 i).2) pos hpos0 hrec
  · obtain ⟨l, hl, hl3, hcard3, hprim, hd⟩ := h
    set r : ℕ := n.primeFactors.card with hrdef
    have hr : r = 3 * l := by rw [hrdef]; exact hcard3
    have hr3 : 3 ≤ r := by omega
    haveI : NeZero r := ⟨by omega⟩
    obtain ⟨p, c, hp2, hrec, hprod⟩ := A245211B1.squarefree_cycle' hn ha hrdef.symm hr3
    have hlarge : ∀ i, l < p i := by
      intro i
      have h1 : l ≤ 2 ^ (r - 1) := by
        have hle : l ≤ r - 1 := by omega
        calc l ≤ 2 ^ l := le_of_lt l.lt_two_pow_self
          _ ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by norm_num) hle
      exact lt_of_le_of_lt h1 (hp2 i).2
    have hF2 : ∀ q : ℕ, q.Prime → q ∣ 2 ^ (3 * l) + 1 → q ≠ 3 → ((q : ℕ) : ZMod l) = 1 := by
      intro q hq hdvd hq3
      have hdiv : l ∣ q - 1 := A245211Asm2.prime_dvd_pow_three_l_add_one hl hl3 hq hdvd hq3
      obtain ⟨k, hk⟩ := hdiv
      have hk' : q - 1 = k * l := by rw [hk, Nat.mul_comm]
      have hq1 : 1 ≤ q := hq.one_le
      have hq' : q = k * l + 1 := by omega
      have hqcast : ((q : ℕ) : ZMod l) = ((k * l + 1 : ℕ) : ZMod l) := by rw [hq']
      rw [hqcast, Nat.cast_add, Nat.cast_mul, Nat.cast_one, ZMod.natCast_self]
      ring
    have hcpos : ∀ i, 0 < c i := by
      have hprodpos : 0 < ∏ i, c i := by rw [hprod]; positivity
      intro i
      exact Nat.pos_of_dvd_of_pos (Finset.dvd_prod_of_mem c (Finset.mem_univ i)) hprodpos
    have hcdvd : ∀ i, c i ∣ 2 ^ (3 * l) + 1 := by
      intro i
      have h : c i ∣ ∏ j, c j := Finset.dvd_prod_of_mem c (Finset.mem_univ i)
      rw [hprod, hr] at h
      exact h
    have hcast : ∀ i, ((c i : ℕ) : ZMod l) = (3 : ZMod l) ^ ((c i).factorization 3) :=
      fun i => A245211Cast.cast_factorization_three hl3 hF2 (c i) (hcpos i) (hcdvd i)
    exact A245211B2E.branch2_elim hl hl3 hr hprim hd p c (fun i => (hp2 i).1) hlarge hrec hprod hcast
