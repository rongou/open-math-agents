import OMAReductions.R_oeis_a261280_R2
import Mathlib

-- Step oeis-a261280.R2.H3 of reduction oeis-a261280.R2.
-- The body below is the ACCEPTED root proof proofs/oeis-a261280.lean vendored verbatim, except: line 1 is the
-- reduction import (the root imported OMAStatements.S_oeis_a261280, which the reduction imports), its Mathlib
-- imports follow it; the root
-- inlines its OWN copies of OMA.R_oeis_a261280_R2, which the imported reduction also declares, so they are
-- renamed here with the suffix _rootcopy; and its final theorem is renamed (OMA.solution -> oma_root_main_oeis_a261280).
-- The step is derived from the root proof in the tail after it. All credit for the proof goes
-- to its authors. Assembled by @poyih (Claude Code, claude-opus-5-5).

/-!
# OEIS A261280. The diagonal asymptotic for iterated set partitions

Source: https://oeis.org/A261280
Original problem formalized by Sudharsan Rajendiran.

This file incorporates two contributions to Left to Solve (Apache-2.0).
Copyright 2026 Guillaume Baud and the Left to Solve contributors.

* The reduction R2 is by @anywheredoor,
  https://github.com/lefttosolve2/open-math-agents/pull/167842 .
* The proof of R2.H1 is by @vidyakin, revision 631aa997,
  https://github.com/lefttosolve2/open-math-agents/pull/256662 .

The reduction and the H1 proof are inlined below, without their original
imports and without H1's separate solution declaration. The real renewal
limit, finite enclosure, and local limit are proved in namespace A261280.

The key normalization is a translation by one half before taking a cube root.
It makes both of the first two error terms in the renewal row cancel. Summable
variation and a finite integer enclosure give the real limit and its bounds.
A finite triangular resolvent gives the exact coefficient by a circle average.
The diagonal local limit follows by centering each row at its current real
value and using a uniform Gaussian bound on the whole integration interval.
-/

/-!
# A Stirling-matrix and renewal reduction for A261280

Credit: @anywheredoor.

The first hypothesis identifies the combinatorial count with a matrix power.
The second asks for the limit and enclosure of a real sequence that sums over
all heights. The third recovers the fixed-height diagonal by a local limit
for the normalized matrix kernel. See desk research notes #889193 and #889589.
-/

namespace OMA.R_oeis_a261280_R2_rootcopy

open Filter Topology Finset
open scoped BigOperators

private theorem factorial_product (n : ℕ) (hn : 0 < n) :
    (n.factorial : ℝ) * ((n-1).factorial : ℝ) = (n.factorial : ℝ)^2 / n := by
  obtain ⟨m,rfl⟩ : ∃ m, n=m+1 := ⟨n-1,by omega⟩
  rw [show m+1-1=m by omega, Nat.factorial_succ m]
  push_cast
  have h : (m : ℝ)+1 ≠ 0 := by positivity
  field_simp [h]

private theorem factorial_square (n : ℕ) (hn : 0 < n) :
    (n.factorial : ℝ)^2 = Stirling.stirlingSeq n ^ 2 * (2*(n : ℝ)) *
      ((n : ℝ)/Real.exp 1)^(2*n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have he : Stirling.stirlingSeq n * (Real.sqrt (2*(n : ℝ))*((n : ℝ)/Real.exp 1)^n) =
       (n.factorial : ℝ) := by
    unfold Stirling.stirlingSeq
    exact div_mul_cancel₀ _ (by positivity)
  have h := congrArg (fun z : ℝ => z^2) he
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2*(n : ℝ)),
    ← pow_mul, Nat.mul_comm n 2] at h
  linear_combination -h

private theorem normalized_ratio (n : ℕ) (hn : 0 < n) (p : ℝ) :
    (Real.exp ((n : ℝ)+1) * ((n.factorial : ℝ) * ((n-1).factorial : ℝ) / 2^(n-1)) * p) /
      ((n : ℝ)^(2*(n : ℝ)-5/6)/(2^(n-1)*Real.exp n)) =
      (2 * Real.exp 1) * Stirling.stirlingSeq n ^ 2 * ((n : ℝ) ^ (5/6 : ℝ) * p) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsplit : (n : ℝ)^(2*n) =
      (n : ℝ)^(2*(n : ℝ)-5/6) * (n : ℝ)^(5/6 : ℝ) := by
    rw [← Real.rpow_add hn', show 2*(n : ℝ)-5/6+(5/6 : ℝ) = ((2*n : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
  have he2 : Real.exp (2*(n : ℝ)) = (Real.exp n)^2 := by
    rw [two_mul, Real.exp_add, pow_two]
  rw [factorial_product n hn, factorial_square n hn, div_pow, Real.exp_one_pow]
  push_cast
  rw [he2, hsplit, Real.exp_add]
  have hp : (n : ℝ)^(2*(n : ℝ)-5/6) ≠ 0 := (Real.rpow_pos_of_pos hn' _).ne'
  have htwo : (2 : ℝ)^(n-1) ≠ 0 := by positivity
  have hexp : (Real.exp n) ≠ 0 := by positivity
  field_simp [hn'.ne',hp,htwo,hexp]

private theorem prefactor_eq (L : ℝ) :
    Real.exp 1 * Real.sqrt (2*Real.pi) / (1-Real.exp (-1)) * L =
      2*Real.exp 1*Real.pi * (L / ((1-Real.exp (-1))*Real.sqrt (2*Real.pi))) := by
  have hx : 0 < 1 - Real.exp (-1) := by
    have he := Real.exp_lt_exp.mpr (by norm_num : (-1 : ℝ) < 0)
    rw [Real.exp_zero] at he
    linarith
  have hs : 0 < Real.sqrt (2*Real.pi) := Real.sqrt_pos_of_pos (by positivity)
  field_simp [hx.ne',hs.ne']
  rw [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2*Real.pi)]

/-- Coarsening a partition on `j` blocks into one on `k` blocks has Stirling multiplicity. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → OMA.S_oeis_a261280.a n =
    ((Matrix.of fun i j : Fin (n+2) => Nat.stirlingSecond i.val j.val) ^ (n+1))
      (Fin.castSucc (Fin.last n)) ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩

/-- The real renewal recurrence admits a limit with the required enclosure. -/
def H2 : Prop :=
  ∃ w : ℕ → ℝ, w 0 = 0 ∧ w 1 = 1 ∧
    (∀ n : ℕ, 2 ≤ n →
      w n = (∑ k : Fin n, (Nat.stirlingSecond n k.val : ℝ) *
          ((k.val.factorial : ℝ) * ((k.val-1).factorial : ℝ) / 2^(k.val-1)) * w k.val) /
        ((Real.exp 1 - 1) * ((n.factorial : ℝ) * ((n-1).factorial : ℝ) / 2^(n-1)))) ∧
    ∃ L : ℝ, Tendsto (fun n : ℕ => ((n : ℝ)-1/2)^(1/3 : ℝ) * w n) atTop (𝓝 L) ∧
      7.7889 ≤ Real.exp 1 * Real.sqrt (2*Real.pi) / (1-Real.exp (-1)) * L ∧
      Real.exp 1 * Real.sqrt (2*Real.pi) / (1-Real.exp (-1)) * L < 7.789

/-- The local limit at height `n+1` has the Gaussian factor specified by the renewal limit. -/
def H3 : Prop :=
  ∀ (w : ℕ → ℝ) (L : ℝ), w 0 = 0 → w 1 = 1 →
    (∀ n : ℕ, 2 ≤ n →
      w n = (∑ k : Fin n, (Nat.stirlingSecond n k.val : ℝ) *
          ((k.val.factorial : ℝ) * ((k.val-1).factorial : ℝ) / 2^(k.val-1)) * w k.val) /
        ((Real.exp 1 - 1) * ((n.factorial : ℝ) * ((n-1).factorial : ℝ) / 2^(n-1)))) →
    Tendsto (fun n : ℕ => ((n : ℝ)-1/2)^(1/3 : ℝ) * w n) atTop (𝓝 L) →
    Tendsto (fun n : ℕ =>
      (n : ℝ)^(5/6 : ℝ) * Real.exp (-((n : ℝ)+1)) *
      ((((Matrix.of fun i j : Fin (n+2) => Nat.stirlingSecond i.val j.val) ^ (n+1))
        (Fin.castSucc (Fin.last n)) ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩ : ℕ) : ℝ) /
      ((n.factorial : ℝ) * ((n-1).factorial : ℝ) / 2^(n-1))) atTop
        (𝓝 (L / ((1-Real.exp (-1)) * Real.sqrt (2*Real.pi))))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a261280.main := by
  intro h1 h2 h3
  obtain ⟨w,hw0,hw1,hwr,L,hlim,hlo,hhi⟩ := h2
  let γ := L / ((1-Real.exp (-1))*Real.sqrt (2*Real.pi))
  let c := 2*Real.exp 1*Real.pi*γ
  rw [prefactor_eq] at hlo hhi
  refine ⟨c,hlo,hhi,?_⟩
  let m (n : ℕ) : ℝ :=
    ((((Matrix.of fun i j : Fin (n+2) => Nat.stirlingSecond i.val j.val) ^ (n+1))
      (Fin.castSucc (Fin.last n)) ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩ : ℕ) : ℝ)
  let B (n : ℕ) : ℝ := (n.factorial : ℝ)*((n-1).factorial : ℝ)/2^(n-1)
  let P (n : ℕ) : ℝ := Real.exp (-((n : ℝ)+1)) * m n / B n
  let D (n : ℕ) : ℝ := (n : ℝ)^(2*(n : ℝ)-5/6)/(2^(n-1)*Real.exp n)
  have ht : Tendsto (fun n : ℕ => (n : ℝ)^(5/6 : ℝ) * P n) atTop (𝓝 γ) := by
    simpa [P,m,B,γ,mul_div_assoc,mul_assoc] using h3 w L hw0 hw1 hwr hlim
  have he : (fun n : ℕ => (OMA.S_oeis_a261280.a n : ℝ) / D n) =ᶠ[atTop]
      (fun n : ℕ => (2*Real.exp 1) * Stirling.stirlingSeq n ^ 2 * ((n : ℝ)^(5/6 : ℝ)*P n)) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hp : 0 < n := by omega
    have ha : (OMA.S_oeis_a261280.a n : ℝ) = m n := congrArg (fun k : ℕ => (k : ℝ)) (h1 n hp)
    have hB : 0 < B n := by dsimp [B]; positivity
    have hrecover : Real.exp ((n : ℝ)+1) * B n * P n = m n := by
      unfold P
      rw [Real.exp_neg]
      have hex : (Real.exp ((n : ℝ)+1)) ≠ 0 := by positivity
      field_simp [hex,hB.ne']
    rw [ha, ← hrecover]
    exact normalized_ratio n hp (P n)
  have hs := ((Stirling.tendsto_stirlingSeq_sqrt_pi.pow 2).const_mul (2*Real.exp 1)).mul ht
  rw [Real.sq_sqrt Real.pi_pos.le] at hs
  have hr : Tendsto (fun n : ℕ => (OMA.S_oeis_a261280.a n : ℝ) / D n) atTop (𝓝 c) :=
    (tendsto_congr' he).mpr hs
  have hc : c ≠ 0 := by dsimp [c,γ]; linarith
  have hd := hr.div_const c
  rw [div_self hc] at hd
  apply Asymptotics.isEquivalent_of_tendsto_one
  convert hd using 1
  funext n
  change (OMA.S_oeis_a261280.a n : ℝ) /
    (c*(n : ℝ)^(2*(n : ℝ)-5/6)/(2^(n-1)*Real.exp n)) =
      ((OMA.S_oeis_a261280.a n : ℝ)/D n)/c
  rw [div_div, mul_comm (D n) c]
  simp [D,mul_div_assoc]

end OMA.R_oeis_a261280_R2_rootcopy

/-! # Finite partition count by @vidyakin -/

namespace OMA.P_oeis_a261280_R2_H1

open scoped Classical
open Finset

private lemma finpartition_parts_card_le {α : Type*} [DecidableEq α] {s : Finset α}
    (P : Finpartition s) : P.parts.card ≤ s.card := by
  have hbi : P.parts.biUnion id = s := by
    rw [← Finset.sup_eq_biUnion]
    exact P.sup_parts
  have hsum : s.card = ∑ A ∈ P.parts, A.card := by
    calc s.card = (P.parts.biUnion id).card := by rw [hbi]
      _ = ∑ A ∈ P.parts, A.card := Finset.card_biUnion P.supIndep.pairwiseDisjoint
  rw [hsum]
  calc P.parts.card = ∑ _A ∈ P.parts, 1 := by simp
    _ ≤ ∑ A ∈ P.parts, A.card := Finset.sum_le_sum fun A hA =>
        Finset.one_le_card.mpr (P.nonempty_of_mem_parts hA)

private lemma card_finpartition_eq_stirlingSecond {α : Type*} [DecidableEq α] :
    ∀ (s : Finset α) (k : ℕ),
      Nat.card {P : Finpartition s // P.parts.card = k} = Nat.stirlingSecond s.card k := by
  intro s
  induction s using Finset.induction_on with
  | empty =>
    have hempty_uniq : ∀ P : Finpartition (∅ : Finset α), P = ⊥ := by
      intro P
      ext B
      simp only [Finpartition.parts_bot, Finset.map_empty, Finset.notMem_empty, iff_false]
      intro hB
      have hBe : B = ∅ := Finset.subset_empty.mp (P.le hB)
      rw [hBe] at hB
      exact P.bot_notMem hB
    intro k
    rw [Finset.card_empty]
    cases k with
    | zero =>
      rw [Nat.stirlingSecond_zero]
      haveI : Unique {P : Finpartition (∅ : Finset α) // P.parts.card = 0} :=
        { default := ⟨⊥, by simp⟩
          uniq := fun ⟨P, _⟩ => by ext1; exact hempty_uniq P }
      exact Nat.card_unique
    | succ k =>
      rw [Nat.stirlingSecond_zero_succ]
      haveI : IsEmpty {P : Finpartition (∅ : Finset α) // P.parts.card = k + 1} :=
        ⟨fun ⟨P, hP⟩ => by
          rw [hempty_uniq P] at hP
          simp at hP⟩
      simp
  | insert a s ha ih =>
    intro k
    rw [Finset.card_insert_of_notMem ha]
    cases k with
    | zero =>
      rw [Nat.stirlingSecond_succ_zero]
      haveI : IsEmpty {P : Finpartition (insert a s) // P.parts.card = 0} :=
        ⟨fun ⟨P, hP⟩ => by
          have hempty : P.parts = ∅ := Finset.card_eq_zero.mp hP
          have hsup := P.sup_parts
          rw [hempty, Finset.sup_empty] at hsup
          exact Finset.insert_ne_empty a s hsup.symm⟩
      simp
    | succ k =>
      rw [Nat.stirlingSecond_succ_succ]
      let S := {P : Finpartition (insert a s) // P.parts.card = k + 1}
      let S1 := {P : S // ({a} : Finset α) ∈ P.1.parts}
      let S2 := {P : S // ({a} : Finset α) ∉ P.1.parts}
      have hsplit : Nat.card S = Nat.card S2 + Nat.card S1 := by
        have h1 := Nat.card_congr (Equiv.sumCompl (fun P : S => ({a} : Finset α) ∈ P.1.parts))
        rw [Nat.card_sum, add_comm] at h1
        exact h1.symm
      -- Bijection S1 ≃ {Q : Finpartition s // Q.parts.card = k}
      have hS1 : Nat.card S1 = Nat.stirlingSecond s.card k := by
        rw [← ih k]
        refine Nat.card_congr
          { toFun := fun ⟨⟨P, hP⟩, hmem⟩ =>
              ⟨{ parts := P.parts.erase {a}
                 supIndep := P.supIndep.subset (Finset.erase_subset _ _)
                 sup_parts := by
                   ext x
                   simp only [Finset.mem_sup, Finset.mem_erase, id_eq]
                   constructor
                   · rintro ⟨B, ⟨hBne, hBP⟩, hxB⟩
                     have hxins : x ∈ insert a s := P.le hBP hxB
                     rcases Finset.mem_insert.mp hxins with rfl | hxs
                     · have hdisj := P.supIndep.pairwiseDisjoint hBP hmem hBne
                       exact absurd hxB (Finset.disjoint_right.mp hdisj (Finset.mem_singleton_self x))
                     · exact hxs
                   · intro hxs
                     obtain ⟨B, hBP, hxB⟩ := P.exists_mem (Finset.mem_insert_of_mem hxs)
                     refine ⟨B, ⟨?_, hBP⟩, hxB⟩
                     intro hBa
                     rw [hBa, Finset.mem_singleton] at hxB
                     exact ha (hxB ▸ hxs)
                 bot_notMem := fun h => P.bot_notMem (Finset.mem_of_mem_erase h) },
               by rw [Finset.card_erase_of_mem hmem, hP]; omega⟩
            invFun := fun ⟨Q, hQ⟩ =>
              ⟨⟨{ parts := insert {a} Q.parts
                  supIndep := by
                    rw [Finset.supIndep_iff_pairwiseDisjoint]
                    intro A hA B hB hne
                    simp only [Finset.mem_coe, Finset.mem_insert] at hA hB
                    rcases hA with rfl | hA <;> rcases hB with rfl | hB
                    · exact absurd rfl hne
                    · dsimp [Function.onFun]; rw [Finset.disjoint_singleton_left]
                      exact fun h => ha (Q.le hB h)
                    · dsimp [Function.onFun]; rw [Finset.disjoint_singleton_right]
                      exact fun h => ha (Q.le hA h)
                    · exact Q.supIndep.pairwiseDisjoint hA hB hne
                  sup_parts := by
                    rw [Finset.sup_insert, Q.sup_parts]
                    ext x; simp
                  bot_notMem := by
                    simp only [Finset.mem_insert, Finset.bot_eq_empty, not_or]
                    exact ⟨(Finset.singleton_ne_empty a).symm, Q.bot_notMem⟩ },
                by
                  have hnot : ({a} : Finset α) ∉ Q.parts := fun h =>
                    ha (Q.le h (Finset.mem_singleton_self a))
                  rw [Finset.card_insert_of_notMem hnot, hQ]⟩,
               Finset.mem_insert_self _ _⟩
            left_inv := fun ⟨⟨P, _⟩, hmem⟩ => by
              ext1; ext1; ext B
              simp [Finset.insert_erase hmem]
            right_inv := fun ⟨Q, _⟩ => by
              ext1; ext B
              have hnot : ({a} : Finset α) ∉ Q.parts := fun h =>
                ha (Q.le h (Finset.mem_singleton_self a))
              simp [Finset.erase_insert hnot] }
      -- Bijection S2 ≃ (Q : {Q : Finpartition s // Q.parts.card = k + 1}) × Q.1.parts
      have hS2 : Nat.card S2 = (k + 1) * Nat.stirlingSecond s.card (k + 1) := by
        let T := Σ Q : {Q : Finpartition s // Q.parts.card = k + 1}, {B : Finset α // B ∈ Q.1.parts}
        have hTcard : Nat.card T = (k + 1) * Nat.stirlingSecond s.card (k + 1) := by
          rw [← ih (k + 1)]
          haveI : Fintype {Q : Finpartition s // Q.parts.card = k + 1} := Fintype.ofFinite _
          haveI : ∀ Q : {Q : Finpartition s // Q.parts.card = k + 1},
              Fintype {B : Finset α // B ∈ Q.1.parts} := fun _ => Fintype.ofFinite _
          rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_sigma]
          calc ∑ Q : {Q : Finpartition s // Q.parts.card = k + 1}, Fintype.card {B // B ∈ Q.1.parts}
              = ∑ Q : {Q : Finpartition s // Q.parts.card = k + 1}, Q.1.parts.card :=
                Finset.sum_congr rfl fun Q _ => Fintype.card_coe Q.1.parts
            _ = ∑ Q : {Q : Finpartition s // Q.parts.card = k + 1}, (k + 1) :=
                Finset.sum_congr rfl fun Q _ => Q.2
            _ = (k + 1) * Fintype.card {Q : Finpartition s // Q.parts.card = k + 1} := by
                rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
        rw [← hTcard]
        refine Nat.card_congr
          { toFun := fun ⟨⟨P, hP⟩, hnot⟩ =>
              let A := P.part a
              have hAP : A ∈ P.parts := P.part_mem.mpr (Finset.mem_insert_self a s)
              have haA : a ∈ A := P.mem_part_self.mpr (Finset.mem_insert_self a s)
              have hAne : A.erase a ≠ ∅ := by
                intro hempty
                apply hnot
                have hAeq : A = {a} := by
                  ext x
                  simp only [Finset.mem_singleton]
                  constructor
                  · intro hx
                    by_contra hxa
                    have : x ∈ A.erase a := Finset.mem_erase.mpr ⟨hxa, hx⟩
                    rw [hempty] at this; exact Finset.notMem_empty _ this
                  · rintro rfl; exact haA
                rwa [← hAeq]
              have hA_erase_not : A.erase a ∉ P.parts.erase A := by
                intro hmem
                have hBP := Finset.mem_of_mem_erase hmem
                have hne := Finset.ne_of_mem_erase hmem
                have hdisj := P.supIndep.pairwiseDisjoint hBP hAP hne
                obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hAne
                exact Finset.disjoint_left.mp hdisj hx (Finset.mem_of_mem_erase hx)
              ⟨⟨{ parts := insert (A.erase a) (P.parts.erase A)
                  supIndep := by
                    rw [Finset.supIndep_iff_pairwiseDisjoint]
                    intro X hX Y hY hne
                    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_erase] at hX hY
                    rcases hX with rfl | ⟨hXA, hXP⟩ <;> rcases hY with rfl | ⟨hYA, hYP⟩
                    · exact absurd rfl hne
                    · exact (P.supIndep.pairwiseDisjoint hAP hYP (Ne.symm hYA)).mono_left (Finset.erase_subset a A)
                    · exact (P.supIndep.pairwiseDisjoint hXP hAP hXA).mono_right (Finset.erase_subset a A)
                    · exact P.supIndep.pairwiseDisjoint hXP hYP hne
                  sup_parts := by
                    ext x
                    simp only [Finset.mem_sup, Finset.mem_insert, Finset.mem_erase, id_eq]
                    constructor
                    · rintro ⟨B, rfl | ⟨hBA, hBP⟩, hxB⟩
                      · have hxA := Finset.mem_of_mem_erase hxB
                        have hxa := Finset.ne_of_mem_erase hxB
                        rcases Finset.mem_insert.mp (P.le hAP hxA) with rfl | hxs
                        · exact absurd rfl hxa
                        · exact hxs
                      · rcases Finset.mem_insert.mp (P.le hBP hxB) with rfl | hxs
                        · exact absurd haA (Finset.disjoint_left.mp (P.supIndep.pairwiseDisjoint hBP hAP hBA) hxB)
                        · exact hxs
                    · intro hxs
                      obtain ⟨B, hBP, hxB⟩ := P.exists_mem (Finset.mem_insert_of_mem hxs)
                      by_cases hBA : B = A
                      · subst hBA
                        exact ⟨A.erase a, Or.inl rfl, Finset.mem_erase.mpr ⟨fun h => by rw [h] at hxs; exact ha hxs, hxB⟩⟩
                      · exact ⟨B, Or.inr ⟨hBA, hBP⟩, hxB⟩
                  bot_notMem := by
                    simp only [Finset.mem_insert, Finset.mem_erase, Finset.bot_eq_empty, not_or]
                    exact ⟨hAne.symm, fun h => P.bot_notMem h.2⟩ },
                by rw [Finset.card_insert_of_notMem hA_erase_not, Finset.card_erase_of_mem hAP, hP]; omega⟩,
               ⟨A.erase a, Finset.mem_insert_self _ _⟩⟩
            invFun := fun ⟨⟨Q, hQ⟩, ⟨B, hBQ⟩⟩ =>
              have hnotB : insert a B ∉ Q.parts.erase B := fun h =>
                ha (Q.le (Finset.mem_of_mem_erase h) (Finset.mem_insert_self a B))
              ⟨⟨{ parts := insert (insert a B) (Q.parts.erase B)
                  supIndep := by
                    rw [Finset.supIndep_iff_pairwiseDisjoint]
                    intro X hX Y hY hne
                    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_erase] at hX hY
                    rcases hX with rfl | ⟨hXB, hXQ⟩ <;> rcases hY with rfl | ⟨hYB, hYQ⟩
                    · exact absurd rfl hne
                    · dsimp [Function.onFun]; rw [Finset.disjoint_insert_left]
                      exact ⟨fun h => ha (Q.le hYQ h), Q.supIndep.pairwiseDisjoint hBQ hYQ (Ne.symm hYB)⟩
                    · dsimp [Function.onFun]; rw [Finset.disjoint_insert_right]
                      exact ⟨fun h => ha (Q.le hXQ h), Q.supIndep.pairwiseDisjoint hXQ hBQ hXB⟩
                    · exact Q.supIndep.pairwiseDisjoint hXQ hYQ hne
                  sup_parts := by
                    ext x
                    simp only [Finset.mem_sup, Finset.mem_insert, Finset.mem_erase, id_eq]
                    constructor
                    · rintro ⟨C, rfl | ⟨_, hCQ⟩, hxC⟩
                      · rcases Finset.mem_insert.mp hxC with rfl | hxB
                        · exact Or.inl rfl
                        · exact Or.inr (Q.le hBQ hxB)
                      · exact Or.inr (Q.le hCQ hxC)
                    · rintro (hxa | hxs)
                      · rw [hxa]; exact ⟨insert a B, Or.inl rfl, Finset.mem_insert_self a B⟩
                      · obtain ⟨C, hCQ, hxC⟩ := Q.exists_mem hxs
                        by_cases hCB : C = B
                        · subst hCB; exact ⟨insert a C, Or.inl rfl, Finset.mem_insert_of_mem hxC⟩
                        · exact ⟨C, Or.inr ⟨hCB, hCQ⟩, hxC⟩
                  bot_notMem := by
                    simp only [Finset.mem_insert, Finset.mem_erase, Finset.bot_eq_empty, not_or]
                    exact ⟨(Finset.insert_ne_empty a B).symm, fun h => Q.bot_notMem h.2⟩ },
                by rw [Finset.card_insert_of_notMem hnotB, Finset.card_erase_of_mem hBQ, hQ]; omega⟩,
               by
                 simp only [Finset.mem_insert, Finset.mem_erase, not_or]
                 refine ⟨?_, fun h => ha (Q.le h.2 (Finset.mem_singleton_self a))⟩
                 intro heq
                 obtain ⟨x, hx⟩ := Q.nonempty_of_mem_parts hBQ
                 have hxmem : x ∈ ({a} : Finset α) := heq ▸ Finset.mem_insert_of_mem hx
                 rw [Finset.mem_singleton] at hxmem
                 exact ha (hxmem ▸ Q.le hBQ hx)⟩
            left_inv := fun ⟨⟨P, _⟩, _⟩ => by
              ext1; ext1; ext C
              have hAP : P.part a ∈ P.parts := P.part_mem.mpr (Finset.mem_insert_self a s)
              have haA : a ∈ P.part a := P.mem_part_self.mpr (Finset.mem_insert_self a s)
              have hins : insert a ((P.part a).erase a) = P.part a := Finset.insert_erase haA
              have hnotA : (P.part a).erase a ∉ P.parts.erase (P.part a) := by
                intro hmem
                have hBP := Finset.mem_of_mem_erase hmem
                have hne := Finset.ne_of_mem_erase hmem
                have hdisj := P.supIndep.pairwiseDisjoint hBP hAP hne
                have hAne : (P.part a).erase a ≠ ∅ := by
                  intro hempty
                  have hAeq : P.part a = {a} := by
                    ext x; simp only [Finset.mem_singleton]
                    constructor
                    · intro hx; by_contra hxa
                      have : x ∈ (P.part a).erase a := Finset.mem_erase.mpr ⟨hxa, hx⟩
                      rw [hempty] at this; exact Finset.notMem_empty _ this
                    · rintro rfl; exact haA
                  exact ‹({a} : Finset α) ∉ P.parts› (hAeq ▸ hAP)
                obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hAne
                exact Finset.disjoint_left.mp hdisj hx (Finset.mem_of_mem_erase hx)
              simp only [Finset.mem_insert, Finset.mem_erase, hins, Finset.erase_insert hnotA]
              constructor
              · rintro (rfl | ⟨_, hC⟩)
                · exact hAP
                · exact hC
              · intro hC
                by_cases hCA : C = P.part a
                · exact Or.inl hCA
                · exact Or.inr ⟨hCA, hC⟩
            right_inv := fun ⟨⟨Q, hQ⟩, ⟨B, hBQ⟩⟩ => by
              have hnotB : insert a B ∉ Q.parts.erase B := fun h =>
                ha (Q.le (Finset.mem_of_mem_erase h) (Finset.mem_insert_self a B))
              have hpart_eq : ∀ P : Finpartition (insert a s),
                  P.parts = insert (insert a B) (Q.parts.erase B) → P.part a = insert a B := by
                intro P hPparts
                have hmem : insert a B ∈ P.parts := by rw [hPparts]; exact Finset.mem_insert_self _ _
                exact P.eq_of_mem_parts (P.part_mem.mpr (Finset.mem_insert_self a s)) hmem
                  (P.mem_part_self.mpr (Finset.mem_insert_self a s)) (Finset.mem_insert_self a B)
              have haB : a ∉ B := fun h => ha (Q.le hBQ h)
              have herase : (insert a B).erase a = B := Finset.erase_insert haB
              refine Sigma.ext ?_ ?_
              · ext1; ext C
                dsimp only
                rw [hpart_eq _ rfl, herase, Finset.erase_insert hnotB]
                simp only [Finset.mem_insert, Finset.mem_erase]
                constructor
                · rintro (rfl | ⟨_, hC⟩); exact hBQ; exact hC
                · intro hC
                  by_cases hCB : C = B
                  · exact Or.inl hCB
                  · exact Or.inr ⟨hCB, hC⟩
              · refine (Subtype.heq_iff_coe_eq fun X => by
                  dsimp only
                  rw [hpart_eq _ rfl, herase, Finset.erase_insert hnotB]
                  simp only [Finset.mem_insert, Finset.mem_erase]
                  constructor
                  · rintro (rfl | ⟨_, hX⟩); exact hBQ; exact hX
                  · intro hX
                    by_cases hXB : X = B
                    · exact Or.inl hXB
                    · exact Or.inr ⟨hXB, hX⟩).mpr ?_
                dsimp only
                rw [hpart_eq _ rfl, herase] }
      exact hsplit.trans (by rw [hS1, hS2])

private lemma card_coarsenings_eq_stirlingSecond {α : Type*} [DecidableEq α] {s : Finset α}
    (P : Finpartition s) (m : ℕ) :
    Nat.card {Q : Finpartition s // P ≤ Q ∧ Q.parts.card = m} =
      Nat.stirlingSecond P.parts.card m := by
  rw [← card_finpartition_eq_stirlingSecond P.parts m]
  refine Nat.card_congr
    { toFun := fun ⟨Q, hPQ, hQm⟩ =>
        have hinj : Set.InjOn (fun C : Finset α => P.parts.filter (fun A => A ⊆ C)) ↑Q.parts := by
          intro C1 h1 C2 h2 heq
          dsimp at heq
          have h1Q : C1 ∈ Q.parts := Finset.mem_coe.mp h1
          have h2Q : C2 ∈ Q.parts := Finset.mem_coe.mp h2
          obtain ⟨x, hx1⟩ := Q.nonempty_of_mem_parts h1Q
          obtain ⟨A, hAP, hxA⟩ := P.exists_mem (Q.le h1Q hx1)
          obtain ⟨C1', hC1'Q, hAC1'⟩ := hPQ hAP
          have hC1'eq : C1' = C1 := Q.eq_of_mem_parts hC1'Q h1Q (hAC1' hxA) hx1
          rw [hC1'eq] at hAC1'
          have hAmem1 : A ∈ P.parts.filter (fun A => A ⊆ C1) := Finset.mem_filter.mpr ⟨hAP, hAC1'⟩
          rw [heq] at hAmem1
          have hAC2 : A ⊆ C2 := (Finset.mem_filter.mp hAmem1).2
          exact Q.eq_of_mem_parts h1Q h2Q hx1 (hAC2 hxA)
        ⟨{ parts := Q.parts.image (fun C => P.parts.filter (fun A => A ⊆ C))
           supIndep := by
             rw [Finset.supIndep_iff_pairwiseDisjoint]
             intro X hX Y hY hne
             obtain ⟨C1, hC1, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hX)
             obtain ⟨C2, hC2, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hY)
             have hCne : C1 ≠ C2 := fun h => hne (by rw [h])
             dsimp [Function.onFun]
             rw [Finset.disjoint_left]
             intro A hA1 hA2
             have hAP := (Finset.mem_filter.mp hA1).1
             have h1 := (Finset.mem_filter.mp hA1).2
             have h2 := (Finset.mem_filter.mp hA2).2
             obtain ⟨x, hxA⟩ := P.nonempty_of_mem_parts hAP
             exact Finset.disjoint_left.mp (Q.supIndep.pairwiseDisjoint hC1 hC2 hCne) (h1 hxA) (h2 hxA)
           sup_parts := by
             ext A
             simp only [Finset.mem_sup, Finset.mem_image, id_eq]
             constructor
             · rintro ⟨_, ⟨C, _, rfl⟩, hA⟩
               exact (Finset.mem_filter.mp hA).1
             · intro hAP
               obtain ⟨C, hCQ, hAC⟩ := hPQ hAP
               exact ⟨P.parts.filter (fun A => A ⊆ C), ⟨C, hCQ, rfl⟩, Finset.mem_filter.mpr ⟨hAP, hAC⟩⟩
           bot_notMem := by
             intro hbot
             obtain ⟨C, hCQ, hCe⟩ := Finset.mem_image.mp hbot
             obtain ⟨x, hxC⟩ := Q.nonempty_of_mem_parts hCQ
             obtain ⟨A, hAP, hxA⟩ := P.exists_mem (Q.le hCQ hxC)
             obtain ⟨C', hC'Q, hAC'⟩ := hPQ hAP
             have hC'eq : C' = C := Q.eq_of_mem_parts hC'Q hCQ (hAC' hxA) hxC
             rw [hC'eq] at hAC'
             have hmem : A ∈ P.parts.filter (fun A => A ⊆ C) := Finset.mem_filter.mpr ⟨hAP, hAC'⟩
             rw [hCe] at hmem
             exact Finset.notMem_empty A hmem },
         by rw [Finset.card_image_of_injOn hinj, hQm]⟩
      invFun := fun ⟨R, hRm⟩ =>
        have hinj : Set.InjOn (fun B : Finset (Finset α) => B.biUnion id) ↑R.parts := by
          intro B1 h1 B2 h2 heq
          dsimp at heq
          have h1R : B1 ∈ R.parts := Finset.mem_coe.mp h1
          have h2R : B2 ∈ R.parts := Finset.mem_coe.mp h2
          obtain ⟨A, hAB1⟩ := R.nonempty_of_mem_parts h1R
          have hAP : A ∈ P.parts := R.le h1R hAB1
          obtain ⟨x, hxA⟩ := P.nonempty_of_mem_parts hAP
          have hx1 : x ∈ B1.biUnion id := Finset.mem_biUnion.mpr ⟨A, hAB1, hxA⟩
          rw [heq] at hx1
          obtain ⟨A', hA'B2, hxA'⟩ := Finset.mem_biUnion.mp hx1
          have hA'P : A' ∈ P.parts := R.le h2R hA'B2
          have hAA' : A = A' := P.eq_of_mem_parts hAP hA'P hxA hxA'
          rw [← hAA'] at hA'B2
          exact R.eq_of_mem_parts h1R h2R hAB1 hA'B2
        ⟨{ parts := R.parts.image (fun B => B.biUnion id)
           supIndep := by
             rw [Finset.supIndep_iff_pairwiseDisjoint]
             intro X hX Y hY hne
             obtain ⟨B1, hB1, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hX)
             obtain ⟨B2, hB2, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hY)
             have hBne : B1 ≠ B2 := fun h => hne (by rw [h])
             dsimp [Function.onFun]
             rw [Finset.disjoint_left]
             intro x hx1 hx2
             obtain ⟨A1, hA1, hxA1⟩ := Finset.mem_biUnion.mp hx1
             obtain ⟨A2, hA2, hxA2⟩ := Finset.mem_biUnion.mp hx2
             have hAeq : A1 = A2 := P.eq_of_mem_parts (R.le hB1 hA1) (R.le hB2 hA2) hxA1 hxA2
             rw [← hAeq] at hA2
             exact Finset.disjoint_left.mp (R.supIndep.pairwiseDisjoint hB1 hB2 hBne) hA1 hA2
           sup_parts := by
             ext x
             simp only [Finset.mem_sup, Finset.mem_image, id_eq]
             constructor
             · rintro ⟨_, ⟨B, hBR, rfl⟩, hx⟩
               obtain ⟨A, hAB, hxA⟩ := Finset.mem_biUnion.mp hx
               exact P.le (R.le hBR hAB) hxA
             · intro hxs
               obtain ⟨A, hAP, hxA⟩ := P.exists_mem hxs
               obtain ⟨B, hBR, hAB⟩ := R.exists_mem hAP
               exact ⟨B.biUnion id, ⟨B, hBR, rfl⟩, Finset.mem_biUnion.mpr ⟨A, hAB, hxA⟩⟩
           bot_notMem := by
             intro hbot
             obtain ⟨B, hBR, hBe⟩ := Finset.mem_image.mp hbot
             obtain ⟨A, hAB⟩ := R.nonempty_of_mem_parts hBR
             obtain ⟨x, hxA⟩ := P.nonempty_of_mem_parts (R.le hBR hAB)
             have hx : x ∈ B.biUnion id := Finset.mem_biUnion.mpr ⟨A, hAB, hxA⟩
             rw [hBe] at hx
             exact Finset.notMem_empty x hx },
         by
           intro A hAP
           obtain ⟨B, hBR, hAB⟩ := R.exists_mem hAP
           exact ⟨B.biUnion id, Finset.mem_image_of_mem _ hBR,
             fun x hx => Finset.mem_biUnion.mpr ⟨A, hAB, hx⟩⟩,
         by rw [Finset.card_image_of_injOn hinj, hRm]⟩
      left_inv := fun ⟨Q, hPQ, _⟩ => by
        ext1; ext C
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨_, ⟨C', hC'Q, rfl⟩, rfl⟩
          have hCeq : (P.parts.filter (fun A => A ⊆ C')).biUnion id = C' := by
            ext x
            simp only [Finset.mem_biUnion, Finset.mem_filter, id_eq]
            constructor
            · rintro ⟨A, ⟨_, hAC'⟩, hxA⟩; exact hAC' hxA
            · intro hxC'
              obtain ⟨A, hAP, hxA⟩ := P.exists_mem (Q.le hC'Q hxC')
              obtain ⟨C'', hC''Q, hAC''⟩ := hPQ hAP
              have hCeq' : C'' = C' := Q.eq_of_mem_parts hC''Q hC'Q (hAC'' hxA) hxC'
              rw [hCeq'] at hAC''
              exact ⟨A, ⟨hAP, hAC''⟩, hxA⟩
          rwa [hCeq]
        · intro hCQ
          refine ⟨P.parts.filter (fun A => A ⊆ C), ⟨C, hCQ, rfl⟩, ?_⟩
          ext x
          simp only [Finset.mem_biUnion, Finset.mem_filter, id_eq]
          constructor
          · rintro ⟨A, ⟨_, hAC⟩, hxA⟩; exact hAC hxA
          · intro hxC
            obtain ⟨A, hAP, hxA⟩ := P.exists_mem (Q.le hCQ hxC)
            obtain ⟨C'', hC''Q, hAC''⟩ := hPQ hAP
            have hCeq' : C'' = C := Q.eq_of_mem_parts hC''Q hCQ (hAC'' hxA) hxC
            rw [hCeq'] at hAC''
            exact ⟨A, ⟨hAP, hAC''⟩, hxA⟩
      right_inv := fun ⟨R, _⟩ => by
        ext1; ext B
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨_, ⟨B', hB'R, rfl⟩, rfl⟩
          have hBeq : P.parts.filter (fun A => A ⊆ B'.biUnion id) = B' := by
            ext A
            simp only [Finset.mem_filter]
            constructor
            · rintro ⟨hAP, hAsub⟩
              obtain ⟨x, hxA⟩ := P.nonempty_of_mem_parts hAP
              obtain ⟨A', hA'B', hxA'⟩ := Finset.mem_biUnion.mp (hAsub hxA)
              have hAA' : A = A' := P.eq_of_mem_parts hAP (R.le hB'R hA'B') hxA hxA'
              rwa [hAA']
            · intro hAB'
              exact ⟨R.le hB'R hAB', fun x hx => Finset.mem_biUnion.mpr ⟨A, hAB', hx⟩⟩
          rwa [hBeq]
        · intro hBR
          refine ⟨B.biUnion id, ⟨B, hBR, rfl⟩, ?_⟩
          ext A
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hAP, hAsub⟩
            obtain ⟨x, hxA⟩ := P.nonempty_of_mem_parts hAP
            obtain ⟨A', hA'B, hxA'⟩ := Finset.mem_biUnion.mp (hAsub hxA)
            have hAA' : A = A' := P.eq_of_mem_parts hAP (R.le hBR hA'B) hxA hxA'
            rwa [hAA']
          · intro hAB
            exact ⟨R.le hBR hAB, fun x hx => Finset.mem_biUnion.mpr ⟨A, hAB, hx⟩⟩ }

private def stirlingMat (n : ℕ) : Matrix (Fin (n + 2)) (Fin (n + 2)) ℕ :=
  Matrix.of fun i j => Nat.stirlingSecond i.val j.val

private lemma card_chains_eq_matrix_pow {n : ℕ} :
    ∀ (k : ℕ) (P : Finpartition (Finset.univ : Finset (Fin n))) (j : Fin (n + 2)),
      Nat.card {g : Fin (k + 1) → Finpartition (Finset.univ : Finset (Fin n)) //
        Monotone g ∧ g 0 = P ∧ (g (Fin.last k)).parts.card = j.val} =
      (stirlingMat n ^ k) ⟨P.parts.card, by
        have := finpartition_parts_card_le P; simp at this; omega⟩ j := by
  intro k
  induction k with
  | zero =>
    intro P j
    rw [pow_zero, Matrix.one_apply]
    by_cases hij : (⟨P.parts.card, by
        have := finpartition_parts_card_le P; simp at this; omega⟩ : Fin (n + 2)) = j
    · rw [if_pos hij]
      have hcard : P.parts.card = j.val := congrArg Fin.val hij
      haveI : Unique {g : Fin 1 → Finpartition (Finset.univ : Finset (Fin n)) //
          Monotone g ∧ g 0 = P ∧ (g (Fin.last 0)).parts.card = j.val} :=
        { default := ⟨fun _ => P, monotone_const, rfl, hcard⟩
          uniq := fun ⟨g, _, hg0, _⟩ => by
            ext1; funext i; dsimp; rw [Subsingleton.elim i 0, hg0] }
      exact Nat.card_unique
    · rw [if_neg hij]
      have hne : P.parts.card ≠ j.val := fun h => hij (Fin.ext h)
      haveI : IsEmpty {g : Fin 1 → Finpartition (Finset.univ : Finset (Fin n)) //
          Monotone g ∧ g 0 = P ∧ (g (Fin.last 0)).parts.card = j.val} :=
        ⟨fun ⟨g, _, hg0, hgl⟩ => hne (by simpa [hg0] using hgl)⟩
      exact Nat.card_of_isEmpty
  | succ k ih =>
    intro P j
    rw [pow_succ', Matrix.mul_apply]
    let Chain := {g : Fin (k + 2) → Finpartition (Finset.univ : Finset (Fin n)) //
      Monotone g ∧ g 0 = P ∧ (g (Fin.last (k + 1))).parts.card = j.val}
    let Step' := Σ (m : Fin (n + 2))
      (Q : {Q : Finpartition (Finset.univ : Finset (Fin n)) // P ≤ Q ∧ Q.parts.card = m.val}),
      {h : Fin (k + 1) → Finpartition (Finset.univ : Finset (Fin n)) //
        Monotone h ∧ h 0 = Q.1 ∧ (h (Fin.last k)).parts.card = j.val}
    have hbij : Nat.card Chain = Nat.card Step' := by
      refine Nat.card_congr
        { toFun := fun ⟨g, hmono, hg0, hgl⟩ =>
            let Q := g 1
            have hPQ : P ≤ Q := by rw [← hg0]; exact hmono (Fin.zero_le 1)
            have hQlt : Q.parts.card < n + 2 := by
              have := finpartition_parts_card_le Q; simp at this; omega
            ⟨⟨Q.parts.card, hQlt⟩, ⟨Q, hPQ, rfl⟩,
             ⟨fun i => g i.succ, fun a b hab => hmono (Fin.succ_le_succ_iff.mpr hab), rfl, hgl⟩⟩
          invFun := fun ⟨_, ⟨Q, hPQ, _⟩, ⟨h, hmono, hh0, hhl⟩⟩ =>
            ⟨Fin.cons P h,
             by
               intro a b
               refine Fin.cases ?_ (fun a' => ?_) a
               · refine Fin.cases (fun _ => le_rfl) (fun b' _ => ?_) b
                 simp only [Fin.cons_zero, Fin.cons_succ]
                 have hh0' : h 0 = Q := hh0
                 exact hPQ.trans (by rw [← hh0']; exact hmono (Fin.zero_le b'))
               · refine Fin.cases (fun hab => absurd hab (by simp)) (fun b' hab => ?_) b
                 simp only [Fin.cons_succ]
                 exact hmono (Fin.succ_le_succ_iff.mp hab),
             rfl, hhl⟩
          left_inv := fun ⟨g, _, hg0, _⟩ => by
            ext1; funext i
            refine Fin.cases ?_ (fun i' => ?_) i
            · simp [hg0]
            · simp
          right_inv := fun ⟨⟨mv, hmv⟩, ⟨Q, hPQ, hQm⟩, ⟨h, hmono, hh0, hhl⟩⟩ => by
            dsimp only at hQm hh0 ⊢
            subst hQm
            have h1 : (Fin.cons P h : Fin (k + 2) → Finpartition (Finset.univ : Finset (Fin n))) 1 = Q := by
              have hsucc : (1 : Fin (k + 2)) = Fin.succ 0 := rfl
              rw [hsucc, Fin.cons_succ]
              exact hh0
            have hfun : (fun i : Fin (k + 1) => (Fin.cons P h : Fin (k + 2) → Finpartition (Finset.univ : Finset (Fin n))) i.succ) = h := by
              funext i; simp
            simp only [hfun]
            subst h1
            rfl }
    rw [hbij]
    haveI : ∀ m : Fin (n + 2), Fintype
        {Q : Finpartition (Finset.univ : Finset (Fin n)) // P ≤ Q ∧ Q.parts.card = m.val} :=
      fun _ => Fintype.ofFinite _
    haveI : ∀ (m : Fin (n + 2))
        (Q : {Q : Finpartition (Finset.univ : Finset (Fin n)) // P ≤ Q ∧ Q.parts.card = m.val}),
        Fintype {h : Fin (k + 1) → Finpartition (Finset.univ : Finset (Fin n)) //
          Monotone h ∧ h 0 = Q.1 ∧ (h (Fin.last k)).parts.card = j.val} :=
      fun _ _ => Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Fintype.card_sigma]
    have hinner : ∀ Q : {Q : Finpartition (Finset.univ : Finset (Fin n)) // P ≤ Q ∧ Q.parts.card = m.val},
        Fintype.card {h : Fin (k + 1) → Finpartition (Finset.univ : Finset (Fin n)) //
          Monotone h ∧ h 0 = Q.1 ∧ (h (Fin.last k)).parts.card = j.val} =
        (stirlingMat n ^ k) m j := by
      intro Q
      rw [← Nat.card_eq_fintype_card, ih Q.1 j]
      have hidx : (⟨Q.1.parts.card, by
          have := finpartition_parts_card_le Q.1; simp at this; omega⟩ : Fin (n + 2)) = m :=
        Fin.ext Q.2.2
      rw [hidx]
    rw [Finset.sum_congr rfl fun Q _ => hinner Q, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [← Nat.card_eq_fintype_card, card_coarsenings_eq_stirlingSecond P m.val]
    rfl

theorem main : OMA.R_oeis_a261280_R2_rootcopy.H1 := by
  intro n hn
  unfold OMA.S_oeis_a261280.a
  have hbot_card : (⊥ : Finpartition (Finset.univ : Finset (Fin n))).parts.card = n := by
    simp
  have htop_parts : (⊤ : Finpartition (Finset.univ : Finset (Fin n))).parts = {Finset.univ} := by
    have hsub : (⊤ : Finpartition (Finset.univ : Finset (Fin n))).parts ⊆ {Finset.univ} :=
      Finpartition.parts_top_subset _
    have hne : (⊤ : Finpartition (Finset.univ : Finset (Fin n))).parts.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      have hsup := (⊤ : Finpartition (Finset.univ : Finset (Fin n))).sup_parts
      rw [hempty, Finset.sup_empty] at hsup
      have huniv : (Finset.univ : Finset (Fin n)).Nonempty :=
        Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩
      exact huniv.ne_empty hsup.symm
    obtain ⟨B, hB⟩ := hne
    have hBeq : B = Finset.univ := Finset.mem_singleton.mp (hsub hB)
    subst hBeq
    exact Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hB)
  have htop_unique : ∀ Q : Finpartition (Finset.univ : Finset (Fin n)),
      Q.parts.card = 1 → Q = ⊤ := by
    intro Q hQ1
    obtain ⟨A, hAeq⟩ := Finset.card_eq_one.mp hQ1
    have hsup : A = Finset.univ := by
      have := Q.sup_parts
      rw [hAeq, Finset.sup_singleton] at this
      exact this
    ext B
    rw [hAeq, hsup, htop_parts]
  have hchains := card_chains_eq_matrix_pow (n := n) (n + 1) ⊥
    ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩
  have hidx_eq : (⟨(⊥ : Finpartition (Finset.univ : Finset (Fin n))).parts.card, by
      have := finpartition_parts_card_le (⊥ : Finpartition (Finset.univ : Finset (Fin n)))
      simp at this; omega⟩ : Fin (n + 2)) = Fin.castSucc (Fin.last n) := by
    ext; simp [hbot_card]
  rw [hidx_eq] at hchains
  unfold stirlingMat at hchains
  rw [← hchains]
  refine Nat.card_congr
    { toFun := fun ⟨f, hanti⟩ =>
        ⟨fun i =>
          if h0 : i.val = 0 then ⊥
          else if hl : i.val = n + 1 then ⊤
          else f ⟨n - i.val, by omega⟩,
         by
           intro a b hab
           by_cases ha0 : a.val = 0
           · simp [ha0]
           · by_cases hbl : b.val = n + 1
             · simp [ha0, hbl]
             · have hb0 : b.val ≠ 0 := by omega
               have hal : a.val ≠ n + 1 := by omega
               simp only [ha0, hb0, hal, hbl, ↓reduceDIte]
               exact hanti (show (⟨n - b.val, by omega⟩ : Fin n) ≤ ⟨n - a.val, by omega⟩ by
                 change n - b.val ≤ n - a.val; omega),
         by simp,
         by
           have hlast : (Fin.last (n + 1)).val = n + 1 := rfl
           simp only [hlast, ↓reduceDIte, Nat.succ_ne_zero]
           rw [htop_parts, Finset.card_singleton]⟩
      invFun := fun ⟨g, hmono, _, _⟩ =>
        ⟨fun i => g ⟨n - i.val, by omega⟩,
         fun a b hab => hmono (show (⟨n - b.val, by omega⟩ : Fin (n + 2)) ≤ ⟨n - a.val, by omega⟩ by
           change n - b.val ≤ n - a.val; omega)⟩
      left_inv := fun ⟨f, _⟩ => by
        ext1; funext i
        have h1 : n - i.val ≠ 0 := by omega
        have h2 : n - i.val ≠ n + 1 := by omega
        simp only [h1, h2, ↓reduceDIte]
        congr 1; ext; dsimp; omega
      right_inv := fun ⟨g, _, hg0, hgl⟩ => by
        ext1; funext i
        by_cases h0 : i.val = 0
        · have hi0 : i = 0 := Fin.ext h0
          simp [h0, hi0, hg0]
        · by_cases hl : i.val = n + 1
          · have hil : i = Fin.last (n + 1) := Fin.ext hl
            simp [h0, hl, hil, (htop_unique (g (Fin.last (n + 1))) hgl).symm]
          · simp only [h0, hl, ↓reduceDIte]
            congr 1; ext; dsimp; omega }

end OMA.P_oeis_a261280_R2_H1

/-!
# Explicit Stirling renewal bounds for OEIS A261280

The normalization here is that of the R2 reduction by anywheredoor.
The comparisons use exact barriers built out of falling factorials.
-/

namespace A261280

noncomputable section

def B (n : ℕ) : ℝ :=
  (n.factorial : ℝ) * ((n - 1).factorial : ℝ) / 2 ^ (n - 1)

def V (n d : ℕ) : ℝ :=
  (d.factorial : ℝ) * Nat.stirlingSecond n (n - d) * B (n - d) / B n

theorem B_pos (n : ℕ) : 0 < B n := by
  unfold B
  positivity

theorem B_succ (n : ℕ) (hn : 0 < n) :
    2 * B (n + 1) = (n + 1 : ℝ) * n * B n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  unfold B
  simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one, pow_succ]
  field_simp

theorem V_zero (n : ℕ) : V n 0 = 1 := by
  simp [V, Nat.stirlingSecond_self, (B_pos n).ne']

theorem V_nonneg (n d : ℕ) : 0 ≤ V n d := by
  have := B_pos n
  have := B_pos (n - d)
  unfold V
  positivity

theorem V_step (t d : ℕ) (ht : 0 < t) (hd : 0 < d) (hle : d ≤ t) :
    ((t : ℝ) + 1) * t * V (t + 1) d =
      (t + 1 - d : ℝ) * (t - d : ℝ) * V t d +
      2 * (t + 1 - d : ℝ) * d * V t (d - 1) := by
  let k := t + 1 - d
  have hk : 0 < k := by unfold k; omega
  have hkr : (k : ℝ) = (t + 1 - d : ℝ) := by
    unfold k
    rw [Nat.cast_sub (by omega : d ≤ t + 1)]
    push_cast
    rfl
  have hb : 2 * Nat.stirlingSecond t (k - 1) * B k =
      (k : ℝ) * (k - 1 : ℝ) * Nat.stirlingSecond t (k - 1) * B (k - 1) := by
    by_cases hk1 : k = 1
    · obtain ⟨r, hr⟩ : ∃ r, t = r + 1 := ⟨t - 1, by omega⟩
      simp [hk1, hr]
    · have h := B_succ (k - 1) (by omega)
      rw [Nat.sub_add_cancel hk, Nat.cast_sub hk, Nat.cast_one, sub_add_cancel] at h
      linear_combination (Nat.stirlingSecond t (k - 1) : ℝ) * h
  have hdf : (d.factorial : ℝ) = d * ((d - 1).factorial : ℝ) := by
    exact_mod_cast (show d.factorial = d * (d - 1).factorial by
      simpa [Nat.sub_add_cancel hd] using Nat.factorial_succ (d - 1))
  unfold V
  rw [show t - d = k - 1 by unfold k; omega, show t - (d - 1) = k by unfold k; omega,
    show t + 1 - d = k by rfl, Nat.stirlingSecond_succ_left t k hk.ne', Nat.cast_add,
    Nat.cast_mul, hdf, ← hkr, show (t : ℝ) - d = (k : ℝ) - 1 by rw [hkr]; ring]
  have hbt : B (t + 1) = ((t : ℝ) + 1) * t * B t / 2 := by
    linarith [B_succ t ht]
  rw [hbt]
  have htp : (0 : ℝ) < t := by exact_mod_cast ht
  have hbp := B_pos t
  field_simp
  linear_combination hb

def X2 (d : ℝ) : ℝ := d * (d - 1)
def X4 (d : ℝ) : ℝ := X2 d * X2 (d - 2)
def X6 (d : ℝ) : ℝ := X4 d * X2 (d - 4)
def X8 (d : ℝ) : ℝ := X6 d * X2 (d - 6)

def lower₁ (t d : ℝ) : ℝ := 1 - X2 d / (3 * t)

def P (t d : ℝ) : ℝ := lower₁ t d + X4 d / (18 * t * (t - 1))

def lower (t d : ℝ) : ℝ := P t d - X6 d / (108 * t * (t - 1) * (t - 2))

def upper (t d : ℝ) : ℝ := P t d + X4 d / (45 * t * (t - 1) * (t - 2))

def step (f : ℝ → ℝ → ℝ) (t d : ℝ) : ℝ :=
  (t + 1) * t * f t d -
    ((t + 1 - d) * (t - d) * f (t - 1) d + 2 * (t + 1 - d) * d * f (t - 1) (d - 1))

theorem step_lower₁ (t d : ℝ) (ht : 4 ≤ t) :
    step lower₁ t d = -X4 d / (3 * (t - 1)) := by
  have ht0 : 0 < t := by linarith
  have ht1 : 0 < t - 1 := by linarith
  unfold step lower₁ X4 X2
  field_simp
  ring

set_option maxHeartbeats 2000000 in
theorem step_upper (t d : ℝ) (ht : 4 ≤ t) :
    step upper t d = (5 * (t - 3) + 2) * X6 d / (90 * (t - 1) * (t - 2) * (t - 3)) := by
  have ht0 : 0 < t := by linarith
  have ht1 : 0 < t - 1 := by linarith
  have ht2 : 0 < t - 2 := by linarith
  have ht3 : 0 < t - 3 := by linarith
  unfold step upper P lower₁ X6 X4 X2
  rw [show t - 1 - 1 = t - 2 by ring, show t - 1 - 2 = t - 3 by ring]
  field_simp
  ring

set_option maxHeartbeats 2000000 in
theorem step_lower (t d : ℝ) (ht : 4 ≤ t) :
    step lower t d =
      -(3 * (t - 5) * X6 d + 12 * (t - 3) * X4 d + X8 d) /
        (108 * (t - 1) * (t - 2) * (t - 3)) := by
  have ht0 : 0 < t := by linarith
  have ht1 : 0 < t - 1 := by linarith
  have ht2 : 0 < t - 2 := by linarith
  have ht3 : 0 < t - 3 := by linarith
  unfold step lower P lower₁ X8 X6 X4 X2
  rw [show t - 1 - 1 = t - 2 by ring, show t - 1 - 2 = t - 3 by ring]
  field_simp
  ring
theorem X_nonneg (d : ℕ) : 0 ≤ X2 d ∧ 0 ≤ X4 d ∧ 0 ≤ X6 d ∧ 0 ≤ X8 d := by
  by_cases h : d ≤ 7
  · interval_cases d <;> norm_num [X8, X6, X4, X2]
  have hr : (8 : ℝ) ≤ d := by exact_mod_cast (show 8 ≤ d by omega)
  have h₂ : 0 ≤ X2 d := mul_nonneg (by linarith) (by linarith)
  have h₄ : 0 ≤ X4 d := mul_nonneg h₂ (mul_nonneg (by linarith) (by linarith))
  have h₆ : 0 ≤ X6 d := mul_nonneg h₄ (mul_nonneg (by linarith) (by linarith))
  exact ⟨h₂, h₄, h₆, mul_nonneg h₆ (mul_nonneg (by linarith) (by linarith))⟩

theorem sandwich (lo hi : ℝ → ℝ → ℝ)
    (hzero : ∀ t : ℕ, 3 ≤ t → lo t 0 ≤ 1 ∧ 1 ≤ hi t 0)
    (hbase : ∀ d : ℕ, d ≤ 3 → lo 3 d ≤ V 4 d ∧ V 4 d ≤ hi 3 d)
    (hstep : ∀ t d : ℕ, 4 ≤ t → d ≤ t → step lo t d ≤ 0 ∧ 0 ≤ step hi t d)
    (t d : ℕ) (ht : 3 ≤ t) (hd : d ≤ t) :
    lo t d ≤ V (t + 1) d ∧ V (t + 1) d ≤ hi t d := by
  induction t, ht using Nat.le_induction generalizing d with
  | base => simpa using hbase d hd
  | succ t ht ih =>
    obtain _ | d := d
    · simpa only [Nat.cast_zero, V_zero] using hzero (t + 1) (by omega)
    have hs := hstep (t + 1) (d + 1) (by omega) hd
    have hv := V_step (t + 1) (d + 1) (by omega) (by omega) hd
    rw [Nat.add_sub_cancel] at hv
    let a : ℝ := ((↑(t + 1 : ℕ) : ℝ) + 1 - ↑(d + 1 : ℕ)) *
      ((↑(t + 1 : ℕ) : ℝ) - ↑(d + 1 : ℕ))
    let b : ℝ := 2 * ((↑(t + 1 : ℕ) : ℝ) + 1 - ↑(d + 1 : ℕ)) * ↑(d + 1 : ℕ)
    have hd' : (↑(d + 1 : ℕ) : ℝ) ≤ ↑(t + 1 : ℕ) := by exact_mod_cast hd
    have hk : 0 ≤ (↑(t + 1 : ℕ) : ℝ) + 1 - ↑(d + 1 : ℕ) := by linarith
    have ha : 0 ≤ a := mul_nonneg hk (sub_nonneg.mpr hd')
    have hb : 0 ≤ b := mul_nonneg (mul_nonneg (by norm_num) hk) (by positivity)
    have hc : 0 < ((↑(t + 1 : ℕ) : ℝ) + 1) * ↑(t + 1 : ℕ) := by positivity
    have hw : a * lo t (d + 1 : ℕ) ≤ a * V (t + 1) (d + 1) ∧
        a * V (t + 1) (d + 1) ≤ a * hi t (d + 1 : ℕ) := by
      by_cases he : d + 1 ≤ t
      · have f := ih (d + 1) he
        exact ⟨mul_le_mul_of_nonneg_left f.1 ha, mul_le_mul_of_nonneg_left f.2 ha⟩
      · have heq : d = t := by omega
        simp [a, heq]
    have hx := ih d (by omega)
    unfold step at hs
    rw [show (↑(t + 1 : ℕ) : ℝ) - 1 = t by push_cast; ring,
        show (↑(d + 1 : ℕ) : ℝ) - 1 = d by push_cast; ring] at hs
    constructor
    · apply le_of_mul_le_mul_left _ hc
      rw [hv]
      exact le_trans (sub_nonpos.mp hs.1) (add_le_add hw.1 (mul_le_mul_of_nonneg_left hx.1 hb))
    · apply le_of_mul_le_mul_left _ hc
      rw [hv]
      exact le_trans (add_le_add hw.2 (mul_le_mul_of_nonneg_left hx.2 hb)) (sub_nonneg.mp hs.2)

theorem bounds (t d : ℕ) (ht : 3 ≤ t) (hd : d ≤ t) :
    max (lower₁ t d) (lower t d) ≤ V (t + 1) d ∧
    V (t + 1) d ≤ min 1 (upper t d) := by
  have g : lower₁ t d ≤ V (t + 1) d ∧ V (t + 1) d ≤ 1 := by
    apply sandwich lower₁ (fun _ _ ↦ 1) _ _ _ t d ht hd
    · intro u _
      simp [lower₁, X2]
    · intro r hr
      interval_cases r <;>
        norm_num [lower₁, X2, V, B, Nat.stirlingSecond, Nat.factorial]
    · intro u r hu _
      have hu' : (4 : ℝ) ≤ u := by exact_mod_cast hu
      obtain ⟨h₂, h₄, _⟩ := X_nonneg r
      rw [step_lower₁ _ _ hu']
      refine ⟨div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith), ?_⟩
      unfold step
      unfold X2 at h₂
      linarith
  have h : lower t d ≤ V (t + 1) d ∧ V (t + 1) d ≤ upper t d := by
    apply sandwich lower upper _ _ _ t d ht hd
    · intro u _
      simp [lower, upper, P, lower₁, X6, X4, X2]
    · intro r hr
      interval_cases r <;>
        norm_num [lower, upper, P, lower₁, X6, X4, X2, V, B, Nat.stirlingSecond, Nat.factorial]
    · intro u r hu hr
      have hu' : (4 : ℝ) ≤ u := by exact_mod_cast hu
      obtain ⟨_, h₄, h₆, h₈⟩ := X_nonneg r
      rw [step_lower _ _ hu', step_upper _ _ hu']
      have h₁ : 0 ≤ (u : ℝ) - 1 := by linarith
      have h₂ : 0 ≤ (u : ℝ) - 2 := by linarith
      have h₃ : 0 ≤ (u : ℝ) - 3 := by linarith
      have hc : 0 ≤ 3 * ((u : ℝ) - 5) * X6 r := by
        by_cases h : u = 4
        · subst u
          interval_cases r <;> norm_num [X6, X4, X2]
        · have hu5 : (5 : ℝ) ≤ u := by exact_mod_cast (show 5 ≤ u by omega)
          exact mul_nonneg (by linarith) h₆
      constructor
      · apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
        exact neg_nonpos.mpr (add_nonneg (add_nonneg hc (by positivity)) h₈)
      · exact div_nonneg (mul_nonneg (by linarith) h₆) (by positivity)
  exact ⟨max_le g.1 h.1, le_min g.2 h.2⟩

end
end A261280

/-!
# The translated one-third power in the renewal estimate

The real bound uses a polynomial comparison. No power series remainder is required.
-/

namespace A261280
noncomputable section

def tilt (t d : ℝ) : ℝ := ((t + 1/2) / (t + 1/2 - d)) ^ (1/3 : ℝ)
def F₁ (d : ℝ) : ℝ := d / 3
def F₂ (d : ℝ) : ℝ := 2*d^2/9 - d/6
def remF (d : ℝ) : ℝ := d/12 + 2*d^2/9 + 14*d^3*(2*d+1)/81

private theorem cubic (u y : ℝ) (hu : 0 ≤ u) (hy : 0 < y)
    (hc : (1-u)*y^3 = 1) :
    0 ≤ y - (1+u/3+2*u^2/9) ∧
    (1-u) * (y - (1+u/3+2*u^2/9)) ≤ 14*u^3/81 := by
  let p := 1+u/3+2*u^2/9
  have hp : 0 < p := by unfold p; positivity
  have hv : 0 < 1 - u := pos_of_mul_pos_left (by rw [hc]; norm_num : 0 < (1-u)*y^3)
    (by positivity)
  have hN : 0 ≤ 1 - (1-u)*p^3 := by
    unfold p
    ring_nf
    positivity
  have hdiff : 1 - (1-u)*p^3 = (1-u)*(y-p)*(y^2+y*p+p^2) := by
    linear_combination -hc
  rw [hdiff] at hN
  have hs : 0 < y^2+y*p+p^2 := by positivity
  have h : 0 ≤ (1-u)*(y-p) := nonneg_of_mul_nonneg_left hN hs
  have hy' : 0 ≤ y-p := nonneg_of_mul_nonneg_right h hv
  refine ⟨hy', ?_⟩
  have hM : 0 ≤ 14*u^3/81*(3*p^2) - (1-(1-u)*p^3) := by
    unfold p
    ring_nf
    positivity
  have hp' : 3*p^2 ≤ y^2+y*p+p^2 := by
    nlinarith only [mul_nonneg hy' hp.le, mul_nonneg hy' hy.le]
  change (1-u)*(y-p) ≤ _
  apply le_of_mul_le_mul_right _ (show 0 < 3*p^2 by positivity)
  calc
    _ ≤ (1-u)*(y-p)*(y^2+y*p+p^2) := mul_le_mul_of_nonneg_left hp' h
    _ = _ := hdiff.symm
    _ ≤ _ := sub_nonneg.mp hM

theorem tilt_approx (t d : ℝ) (ht : 0 < t) (hd : 0 ≤ d) (hle : d ≤ t) :
    |tilt t d - 1 - F₁ d/t - F₂ d/t^2| ≤ remF d/t^3 := by
  let u := d/(t+1/2)
  have hu : 0 ≤ u := by unfold u; positivity
  have htd : 0 < t + 1/2 - d := by linarith
  have hy : 0 < tilt t d := by unfold tilt; positivity
  have hv : 0 < 1-u := by
    unfold u
    exact sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith))
  have hc : (1-u) * (tilt t d)^3 = 1 := by
    unfold tilt u
    rw [← Real.rpow_mul_natCast (by positivity)]
    rw [show (1/3 : ℝ) * ((3 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
    have hpos : 0 < t + 1/2 := by positivity
    rw [show 1-d/(t+1/2) = (t+1/2-d)/(t+1/2) by rw [sub_div, div_self hpos.ne'],
      div_mul_div_cancel₀ hpos.ne', div_self htd.ne']
  obtain ⟨ha,hb⟩ := cubic u _ hu hy hc
  have hu' : u ≤ d/t := div_le_div_of_nonneg_left hd ht (by linarith)
  have hx : 1 ≤ (1-u)*(2*d+1) := by
    unfold u
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left hle hd]
  have hr : tilt t d - (1+u/3+2*u^2/9) ≤ (14*d^3*(2*d+1)/81)/t^3 := by
    calc
      _ ≤ (1-u)*(2*d+1)*(tilt t d - (1+u/3+2*u^2/9)) := le_mul_of_one_le_left ha hx
      _ = (1-u)*(tilt t d - (1+u/3+2*u^2/9))*(2*d+1) := by ring
      _ ≤ 14*u^3/81*(2*d+1) := mul_le_mul_of_nonneg_right hb (by positivity)
      _ ≤ 14*(d/t)^3/81*(2*d+1) := by gcongr
      _ = _ := by ring
  have hn₁ : 0 ≤ u/3 - d/(3*t) + d/(6*t^2) := by
    unfold u
    field_simp
    ring_nf
    positivity
  have hn₂ : u/3 - d/(3*t) + d/(6*t^2) ≤ d/12/t^3 := by
    unfold u
    field_simp
    nlinarith
  have hn₃ : 0 ≤ 2*d^2/(9*t^2) - 2*u^2/9 := by
    rw [show 2*d^2/(9*t^2) = 2*(d/t)^2/9 by ring]
    apply sub_nonneg.mpr
    gcongr
  have hn₄ : 2*d^2/(9*t^2) - 2*u^2/9 ≤ 2*d^2/9/t^3 := by
    unfold u
    field_simp
    nlinarith only [sq_nonneg d, mul_nonneg (sq_nonneg d) ht.le]
  have h₁ : 0 ≤ d/12/t^3 := by positivity
  have h₂ : 0 ≤ 2*d^2/9/t^3 := by positivity
  have h₃ : 0 ≤ (14*d^3*(2*d+1)/81)/t^3 := by positivity
  unfold F₁ F₂ remF
  apply abs_le.mpr
  constructor
  · linear_combination ha + hn₁ + hn₄ + h₁ + h₃
  · linear_combination hr + hn₂ + hn₃ + h₂

end
end A261280

/-!
# A uniform approximation of every coefficient including its zero extension

For jumps greater than the current rank the same polynomial barriers continue to
hold. This removes the need for a separately truncated exponential series.
-/

namespace A261280
noncomputable section

theorem V_vanish (t d : ℕ) (hd : t < d) : V (t+1) d = 0 := by
  simp [V, Nat.sub_eq_zero_of_le hd]

theorem extended (t d : ℕ) (ht : 16 ≤ t) :
    max (lower₁ t d) (lower t d) ≤ V (t+1) d ∧
      V (t+1) d ≤ min 1 (upper t d) := by
  by_cases h : d ≤ t
  · exact bounds _ _ (by omega) h
  rw [V_vanish _ _ (by omega)]
  have h₀ : (16 : ℝ) ≤ t := by exact_mod_cast ht
  have h₁ : (t : ℝ)+1 ≤ d := by exact_mod_cast (show t+1 ≤ d by omega)
  have h₂ : 0 < (t : ℝ) := by linarith
  have h₃ : 0 < (t : ℝ)-1 := by linarith
  have h₄ : 0 < (t : ℝ)-2 := by linarith
  obtain ⟨hx,hy,_,_⟩ := X_nonneg d
  have hA : lower₁ t d ≤ 0 := by
    unfold lower₁ X2
    apply sub_nonpos.mpr
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hB : 0 ≤ P t d := by
    unfold P lower₁
    have hi : X2 d / (3*t) ≤ X4 d / (18*t*(t-1:ℝ)) := by
      unfold X4
      field_simp
      have h : 6*((t:ℝ)-1) ≤ X2 ((d:ℝ)-2) := by unfold X2; nlinarith
      nlinarith only [mul_le_mul_of_nonneg_left h hx]
    linarith
  have hC : X4 d / (18*t*(t-1:ℝ)) ≤ X6 d / (108*t*(t-1:ℝ)*(t-2:ℝ)) := by
    unfold X6
    field_simp
    have h : 6*((t:ℝ)-2) ≤ X2 ((d:ℝ)-4) := by unfold X2; nlinarith
    nlinarith only [mul_le_mul_of_nonneg_left h hy]
  refine ⟨max_le hA ?_, le_min zero_le_one ?_⟩
  · unfold lower P
    linarith only [hA,hC]
  · unfold upper
    positivity

def A (d : ℝ) : ℝ := X2 d/3
def B₄ (d : ℝ) : ℝ := X4 d/18

theorem V_approx (t d : ℕ) (ht : 16 ≤ t) :
    |V (t+1) d - 1 + A d / t - B₄ d / (t:ℝ)^2| ≤ (X4 d + X6 d) / (t:ℝ)^3 ∧
    |V (t+1) d - 1 + A d / t| ≤ X4 d / (t:ℝ)^2 ∧
    |V (t+1) d - 1| ≤ A d / t := by
  have h₀ : (16 : ℝ) ≤ t := by exact_mod_cast ht
  have hp : 0 < (t : ℝ) := by linarith
  have h₁ : 0 < (t : ℝ)-1 := by linarith
  have h₂ : 0 < (t : ℝ)-2 := by linarith
  obtain ⟨hx,hy,hz,_⟩ := X_nonneg d
  obtain ⟨hL,hU⟩ := extended t d ht
  obtain ⟨hL₁,hL₂⟩ := max_le_iff.mp hL
  obtain ⟨hU₁,hU₂⟩ := le_min_iff.mp hU
  unfold lower P lower₁ at hL₂
  unfold lower₁ at hL₁
  unfold upper P lower₁ at hU₂
  let x : ℝ := t
  have f₁ : 0 ≤ X4 d/(18*x*(x-1)) - X4 d/18/x^2 := by
    unfold x
    field_simp
    nlinarith
  have f₂ : X4 d/(18*x*(x-1)) - X4 d/18/x^2 ≤ X4 d/2/x^3 := by
    unfold x
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right h₀ hy,hy]
  have g₁ : X4 d/(45*x*(x-1)*(x-2)) ≤ X4 d/2/x^3 := by
    unfold x
    field_simp
    have h : 2*(t:ℝ)^2 ≤ 45*(t-1:ℝ)*(t-2:ℝ) := by nlinarith
    nlinarith only [mul_le_mul_of_nonneg_right h hy]
  have g₂ : X6 d/(108*x*(x-1)*(x-2)) ≤ X6 d/x^3 := by
    unfold x
    field_simp
    have h : (t:ℝ)^2 ≤ 108*(t-1:ℝ)*(t-2:ℝ) := by nlinarith
    nlinarith only [mul_le_mul_of_nonneg_right h hz]
  have g₃ : X4 d/18/x^2 + X4 d/x^3 ≤ X4 d/x^2 := by
    unfold x
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right h₀ hy,hy]
  have n₁ : 0 ≤ X4 d/x^3 := by unfold x; positivity
  have n₂ : 0 ≤ X6 d/x^3 := by unfold x; positivity
  have n₃ : 0 ≤ X4 d/x^2 := by unfold x; positivity
  unfold A B₄
  refine ⟨abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩,?_⟩
  · linear_combination hL₂ + f₁ + g₂ + n₁
  · linear_combination hU₂ + f₂ + g₁ + n₂
  · linear_combination hL₁ + n₃
  · linear_combination hU₂ + f₂ + g₁ + g₃
  · rw [abs_of_nonpos (sub_nonpos.mpr hU₁)]
    linear_combination hL₁

end
end A261280

/-!
# A cubic row-mass estimate for the shifted renewal kernel

All sums are taken over the natural numbers before removing the zero jump.
The common moment argument computes the two cancellations and the absolute remainder.
-/

namespace A261280
noncomputable section

open Finset

def model (t d : ℝ) :=
  1 + (F₁ d - A d) / t + (F₂ d + B₄ d - A d * F₁ d) / t^2

def err (d : ℝ) :=
  (X4 d + X6 d) + d * X4 d / 3 + 2*d^2*X2 d/27 + remF d

def shifted (t d : ℕ) := V (t+1) d * tilt t d

theorem shifted_uniform (t d : ℕ) (ht : 16 ≤ t) :
    |shifted t d - model t d| ≤ err d / (t:ℝ)^3 := by
  have hp : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have hd : (0 : ℝ) ≤ d := by positivity
  have hV := V_nonneg (t+1) d
  obtain ⟨h₁,h₂,h₃⟩ := V_approx t d ht
  obtain ⟨hx,hy,hz,_⟩ := X_nonneg d
  have h₄ : |V (t+1) d * (tilt t d - 1 - F₁ d/t - F₂ d/(t:ℝ)^2)| ≤ remF d/(t:ℝ)^3 := by
    by_cases h : d ≤ t
    · have hv := (le_min_iff.mp (extended t d ht).2).1
      rw [abs_mul, abs_of_nonneg hV]
      exact le_trans (mul_le_of_le_one_left (abs_nonneg _) hv)
        (tilt_approx _ _ hp hd (by exact_mod_cast h))
    · rw [V_vanish t d (by omega), zero_mul, abs_zero]
      unfold remF
      positivity
  have f₁ : 0 ≤ F₁ d/t := by unfold F₁; positivity
  have f₂ : 0 ≤ F₂ d/(t:ℝ)^2 := by
    apply div_nonneg _ (sq_nonneg _)
    cases d <;> unfold F₂ <;> push_cast <;> ring_nf <;> positivity
  have hf : F₂ d/(t:ℝ)^2 ≤ 2*(d:ℝ)^2/9/(t:ℝ)^2 := by
    unfold F₂
    exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
  have h₂' := mul_le_mul_of_nonneg_left h₂ f₁
  have h₃' := mul_le_mul hf h₃ (abs_nonneg _) (by positivity)
  rw [← abs_of_nonneg f₁, ← abs_mul, abs_of_nonneg f₁] at h₂'
  rw [← abs_of_nonneg f₂, ← abs_mul] at h₃'
  obtain ⟨a,b⟩ := abs_le.mp h₁
  obtain ⟨c,e⟩ := abs_le.mp h₂'
  obtain ⟨f,g⟩ := abs_le.mp h₃'
  obtain ⟨i,j⟩ := abs_le.mp h₄
  unfold shifted model err
  unfold F₁ A at *
  exact abs_le.mpr ⟨by linear_combination a+c+f+i, by linear_combination b+e+g+j⟩

theorem mass₀ :
    HasSum (fun n : ℕ ↦ 1/(n.factorial : ℝ)) (Real.exp 1) := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  simpa using (Real.summable_pow_div_factorial 1).hasSum

theorem shift_mass (p : ℝ → ℝ) (s : ℝ)
    (h : HasSum (fun n : ℕ ↦ p n / n.factorial) s) :
    HasSum (fun n : ℕ ↦ (n:ℝ) * p ((n:ℝ)-1) / n.factorial) s := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [sum_range_one, Nat.cast_zero, zero_mul, zero_div, sub_zero]
  apply h.congr_fun
  intro n
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  field_simp

def fall : ℕ → ℝ → ℝ
  | 0, _ => 1
  | k+1, d => d * fall k (d-1)

theorem fall_mass (k : ℕ) :
    HasSum (fun n : ℕ ↦ fall k n / n.factorial) (Real.exp 1) := by
  induction k with
  | zero => exact mass₀
  | succ k ih => exact shift_mass _ _ ih

theorem model_mass (t : ℝ) :
    HasSum (fun n : ℕ ↦ model t n / n.factorial) (Real.exp 1) := by
  have h₁ := (((fall_mass 1).sub (fall_mass 2)).div_const 3).div_const t
  have h₂ := ((((fall_mass 1).div_const 18).sub ((fall_mass 3).div_const 9)).add
    ((fall_mass 4).div_const 18)).div_const (t^2)
  have h := (mass₀.add h₁).add h₂
  convert h using 1
  · funext n
    norm_num [model, F₁, A, F₂, B₄, X4, X2, fall]
    ring
  · ring

theorem err_mass :
    HasSum (fun n : ℕ ↦ err n / n.factorial) (3559 / 324 * Real.exp 1) := by
  have h₁ := ((fall_mass 1).mul_left (89/108)).add ((fall_mass 2).mul_left (280/81))
  have h₂ := ((fall_mass 3).mul_left (212/81)).add ((fall_mass 4).mul_left (223/81))
  have h₃ := ((fall_mass 5).div_const 3).add (fall_mass 6)
  convert (h₁.add h₂).add h₃ using 1 <;> try rfl
  · funext n
    norm_num [err, remF, X6, X4, X2, fall]
    ring
  · ring

def K (t d : ℕ) : ℝ := shifted t (d+1) / (d+1).factorial / (Real.exp 1 - 1)

theorem shifted_vanish (t d : ℕ) (hd : t < d) : shifted t d = 0 := by
  simp [shifted, V_vanish t d hd]

theorem row_error (t : ℕ) (ht : 16 ≤ t) :
    |(∑ d ∈ range t, K t d) - 1| ≤ 21 / (t:ℝ)^3 := by
  have hp : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have he : 0 < Real.exp 1 - 1 := by linarith [Real.exp_one_gt_d9]
  have hs : HasSum (fun n : ℕ ↦ shifted t n / n.factorial)
      (∑ n ∈ range (t+1), shifted t n / n.factorial) := by
    apply hasSum_sum_of_ne_finset_zero
    intro n hn
    simp only [mem_range] at hn
    rw [shifted_vanish _ _ (by omega), zero_div]
  have h := (hs.sub (model_mass t)).norm_le_of_bounded
    (err_mass.div_const ((t:ℝ)^3)) (by
      intro d
      rw [Real.norm_eq_abs, ← sub_div, abs_div, abs_of_nonneg (by positivity : 0 ≤
        (d.factorial:ℝ)), div_right_comm (err d)]
      exact div_le_div_of_nonneg_right (shifted_uniform t d ht) (by positivity))
  have h₀ : shifted t 0 = 1 := by
    have hx : (t:ℝ) + 1/2 ≠ 0 := by positivity
    simp only [shifted, V_zero, tilt, Nat.cast_zero, sub_zero, div_self hx, Real.one_rpow, one_mul]
  rw [Real.norm_eq_abs, sum_range_succ', h₀, Nat.factorial_zero, Nat.cast_one, div_one] at h
  unfold K
  rw [← sum_div, div_sub_one he.ne', abs_div, abs_of_pos he]
  apply (div_le_iff₀ he).mpr
  rw [show (∑ i ∈ range t, shifted t (i+1)/(i+1).factorial) - (Real.exp 1-1) =
    (∑ i ∈ range t, shifted t (i+1)/(i+1).factorial) + 1 - Real.exp 1 by ring]
  apply le_trans h
  calc
    _ ≤ 21 * (Real.exp 1 - 1) / (t:ℝ)^3 :=
      div_le_div_of_nonneg_right (by linarith [Real.exp_one_gt_d9]) (by positivity)
    _ = _ := by ring

end
end A261280

/-!
# Explicit envelope with excess jump moment less than one
-/

namespace A261280
noncomputable section

open Finset

def env (d : ℕ) : ℝ :=
  (1+((d:ℝ)+1)/4) / (d+1).factorial / (Real.exp 1 - 1)

def excess : ℝ := (1 + Real.exp 1 / 4) / (Real.exp 1 - 1)

theorem exp_pos : 0 < Real.exp 1 - 1 := by linarith [Real.exp_one_gt_d9]

theorem env_nonneg (d : ℕ) : 0 ≤ env d := by
  unfold env
  exact div_nonneg (by positivity) exp_pos.le

theorem excess_lt_one : excess < 1 := by
  unfold excess
  rw [div_lt_one exp_pos]
  linarith [Real.exp_one_gt_d9]

theorem env_mass : HasSum (fun d : ℕ ↦ env d * d) excess := by
  have h := (((fall_mass 1).sub mass₀).add ((fall_mass 2).div_const 4))
  have h' := (hasSum_nat_add_iff' 1).mpr h
  simp only [sum_range_one, fall, Nat.cast_zero, zero_mul, zero_div, Nat.factorial_zero,
    Nat.cast_one, mul_one, div_one] at h'
  convert h'.div_const (Real.exp 1 - 1) using 1 <;> try rfl
  · funext n
    unfold env
    push_cast
    ring
  · unfold excess
    ring

theorem bound_tilt (t d : ℝ) (ht : 16 ≤ t) (hd : 0 ≤ d) (hle : d ≤ t) :
    tilt t d ≤ 1 + d/4 := by
  have hp : 0 < t+1/2-d := by linarith
  have ho : 1 ≤ (3/4+3*d/16+d^2/64)*(t+1/2-d) := by
    by_cases h : 6 ≤ d
    · have h₁ : 2 ≤ 3/4 + 3*d/16 + d^2/64 := by nlinarith
      have h₂ : 1/2 ≤ t+1/2-d := by linarith
      nlinarith only [mul_le_mul h₁ h₂ (by norm_num) (by linarith)]
    · have h₁ : 3/4 ≤ 3/4 + 3*d/16 + d^2/64 := by nlinarith
      have h₂ : 2 ≤ t+1/2-d := by linarith
      nlinarith only [mul_le_mul h₁ h₂ (by norm_num) (by linarith)]
  have hcube : (t+1/2)/(t+1/2-d) ≤ (1+d/4)^3 := by
    rw [div_le_iff₀ hp]
    linear_combination d * ho
  have htpos : 0 < t := by linarith
  apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ (0:ℕ)) (by positivity)
  unfold tilt
  rw [← Real.rpow_mul_natCast (by positivity),
    show (1/3 : ℝ)*((3:ℕ):ℝ) = 1 by norm_num, Real.rpow_one]
  exact hcube

theorem K_ge (t d : ℕ) (hd : d < t) : 0 ≤ K t d := by
  have h : (d:ℝ)+1 ≤ t := by exact_mod_cast hd
  have ht : 0 < (t:ℝ)+1/2-((d+1:ℕ):ℝ) := by push_cast; linarith
  have := V_nonneg (t+1) (d+1)
  unfold K shifted tilt
  exact div_nonneg (by positivity) exp_pos.le

theorem K_le (t d : ℕ) (ht : 16 ≤ t) (hd : d < t) : K t d ≤ env d := by
  have hv := (le_min_iff.mp (extended t (d+1) ht).2).1
  have hd' : ((d+1:ℕ):ℝ) ≤ t := by exact_mod_cast hd
  have htd : 0 < (t:ℝ)+1/2-((d+1:ℕ):ℝ) := by linarith
  have hp : 0 ≤ tilt t (d+1:ℕ) := by unfold tilt; positivity
  unfold K shifted env
  apply div_le_div_of_nonneg_right _ exp_pos.le
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply le_trans (mul_le_of_le_one_left hp hv)
  push_cast at hd' ⊢
  exact bound_tilt _ _ (by exact_mod_cast ht) (by positivity) hd'

theorem env_sum (n : ℕ) : (∑ d ∈ range n, env d * d) ≤ excess := by
  rw [← env_mass.tsum_eq]
  exact env_mass.summable.sum_le_tsum _ (fun d _ ↦ mul_nonneg (env_nonneg _) (by positivity))

end
end A261280

/-!
# Absolute variation for the real shifted Stirling renewal

A finite-sum convolution estimate permits the proof without any interchange of
conditionally convergent sums.
-/

namespace A261280
noncomputable section
open Finset Filter Topology

def Renewal (y : ℕ → ℝ) : Prop :=
  ∀ t : ℕ, 16 ≤ t → y t = ∑ d ∈ range t, K t d * y (t-1-d)

private theorem step_cap (t : ℝ) (ht : 100 ≤ t) :
    (1 + 21/t^3) * (2-1/t) ≤ 2 - 1/(t+1) := by
  have hp : 0 < t := by linarith
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ t^2),
    mul_le_mul_of_nonneg_left ht hp.le, ht]

theorem renewal_bounded {y : ℕ → ℝ} (h : Renewal y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j, |y j| ≤ C := by
  let H := ∑ i ∈ range 100, |y i|
  have hH : 0 ≤ H := sum_nonneg fun i _ ↦ abs_nonneg _
  have hb (j : ℕ) : |y j| ≤ H*(2-1/((j:ℝ)+1)) := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      by_cases hj : j < 100
      · have hle : |y j| ≤ H := single_le_sum (f := fun i ↦ |y i|)
          (fun _ _ ↦ abs_nonneg _) (mem_range.mpr hj)
        apply le_trans hle
        exact le_mul_of_one_le_right hH (by
          have hx : 1/((j:ℝ)+1) ≤ 1 := (div_le_one (by positivity)).mpr (by simp)
          linarith)
      have hj' : 100 ≤ (j:ℝ) := by exact_mod_cast (Nat.le_of_not_gt hj)
      have hp : (0:ℝ) < j := by linarith
      have hc : 0 ≤ 2-1/(j:ℝ) := sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by linarith))
      have hm := (abs_le.mp (row_error j (by omega))).2
      rw [h j (by omega)]
      calc
        _ ≤ ∑ d ∈ range j, |K j d * y (j-1-d)| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ d ∈ range j, K j d * (H*(2-1/(j:ℝ))) := by
          apply sum_le_sum
          intro d hd
          have hd' := mem_range.mp hd
          have hk := K_ge j d hd'
          rw [abs_mul, abs_of_nonneg hk]
          apply mul_le_mul_of_nonneg_left _ hk
          apply le_trans (ih _ (show j-1-d < j by omega))
          apply mul_le_mul_of_nonneg_left _ hH
          apply sub_le_sub_left
          apply one_div_le_one_div_of_le (by positivity)
          exact_mod_cast (show j-1-d+1 ≤ j by omega)
        _ = (∑ d ∈ range j, K j d) * (H*(2-1/(j:ℝ))) := (sum_mul _ _ _).symm
        _ ≤ (1 + 21/(j:ℝ)^3) * (H*(2-1/(j:ℝ))) :=
          mul_le_mul_of_nonneg_right (by linarith only [hm]) (mul_nonneg hH hc)
        _ = H*((1+21/(j:ℝ)^3)*(2-1/(j:ℝ))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (step_cap _ hj') hH
  refine ⟨H*2,by positivity,fun j ↦ ?_⟩
  exact le_trans (hb j) (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) hH)

def jump (y : ℕ → ℝ) (j : ℕ) := |y (j+1) - y j|
def tv (y : ℕ → ℝ) (n : ℕ) := ∑ j ∈ range n, jump y j

theorem tv_nonneg (y : ℕ → ℝ) (j : ℕ) : 0 ≤ tv y j :=
  sum_nonneg fun _ _ ↦ abs_nonneg _

theorem tv_mono (y : ℕ → ℝ) : Monotone (tv y) := by
  intro j k h
  exact sum_le_sum_of_subset_of_nonneg (range_mono h) (fun _ _ _ ↦ abs_nonneg _)

theorem tv_distance (y : ℕ → ℝ) (j d : ℕ) :
    |y (j-d)-y j| ≤ tv y j - tv y (j-d) := by
  have hh : ∑ i ∈ Ico (j-d) j, (y (i+1)-y i) = y j - y (j-d) := by
    rw [sum_Ico_eq_sub _ (Nat.sub_le j d),sum_range_sub,sum_range_sub]
    ring
  unfold tv jump
  rw [abs_sub_comm, ← hh, ← sum_Ico_eq_sub _ (Nat.sub_le j d)]
  exact abs_sum_le_sum_abs _ _

theorem window_estimate (y : ℕ → ℝ) (n d : ℕ) (hd : d ≤ n) :
    ∑ j ∈ range n, (tv y j - tv y (j-d)) ≤ (d:ℝ)*tv y n := by
  have h₁ : ∑ j ∈ range (n-d), tv y j ≤ ∑ j ∈ range n, tv y (j-d) := by
    conv_rhs => rw [← Nat.add_sub_of_le hd, sum_range_add]
    simp only [Nat.add_sub_cancel_left]
    exact le_add_of_nonneg_left (sum_nonneg fun _ _ ↦ tv_nonneg _ _)
  have h₂ : ∑ j ∈ range n, tv y j =
      (∑ j ∈ range (n-d), tv y j) + ∑ j ∈ range d, tv y (n-d+j) := by
    rw [← sum_range_add, Nat.sub_add_cancel hd]
  have h₃ : ∑ j ∈ range d, tv y (n-d+j) ≤ (d:ℝ) * tv y n := by
    simpa only [card_range,nsmul_eq_mul] using sum_le_card_nsmul (range d)
      (fun j ↦ tv y (n-d+j)) (tv y n) (by
        intro j hj
        have := mem_range.mp hj
        exact tv_mono _ (by omega))
  rw [sum_sub_distrib,h₂]
  linarith

theorem sum_memory (y : ℕ → ℝ) (n : ℕ) :
    (∑ j ∈ range n, ∑ d ∈ range n, env d * (tv y j - tv y (j-d))) ≤
      excess * tv y n := by
  rw [sum_comm]
  calc
    _ ≤ ∑ d ∈ range n, env d * d * tv y n := by
      apply sum_le_sum
      intro d hd
      rw [← mul_sum,mul_assoc]
      exact mul_le_mul_of_nonneg_left (window_estimate _ _ _ (mem_range.mp hd).le) (env_nonneg _)
    _ = (∑ d ∈ range n, env d * d) * tv y n := (sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (env_sum n) (tv_nonneg _ _)

end
end A261280

namespace A261280
noncomputable section
open Finset Filter Topology

def forcing (y : ℕ → ℝ) (C : ℝ) (j : ℕ) : ℝ :=
  (if j < 16 then jump y j else 0) + (21/((j+1:ℕ):ℝ)^3)*C

theorem summable_forcing (y : ℕ → ℝ) (C : ℝ) : Summable (forcing y C) := by
  have h₁ : Summable (fun j ↦ if j < 16 then jump y j else 0) := by
    apply (hasSum_sum_of_ne_finset_zero (s := range 16) _).summable
    intro j hj
    simp only [mem_range] at hj
    exact if_neg hj
  have h₂ : Summable (fun n : ℕ ↦ 1/(n:ℝ)^3) :=
    Real.summable_one_div_nat_pow.mpr (by decide)
  have h₃ := (((summable_nat_add_iff 1).mpr h₂).mul_left 21).mul_right C
  exact h₁.add (by simpa [div_eq_mul_inv] using h₃)

theorem forcing_nonneg (y : ℕ → ℝ) (C : ℝ) (hc : 0 ≤ C) (j : ℕ) :
    0 ≤ forcing y C j := by
  unfold forcing jump
  split <;> positivity

theorem jump_estimate {y : ℕ → ℝ} (h : Renewal y) (C : ℝ) (hc : 0 ≤ C)
    (hb : ∀ j, |y j| ≤ C) (n j : ℕ) (hj : j < n) :
    jump y j ≤ forcing y C j + ∑ d ∈ range n, env d * (tv y j - tv y (j-d)) := by
  have hpos (d : ℕ) : 0 ≤ env d * (tv y j - tv y (j-d)) :=
    mul_nonneg (env_nonneg _) (sub_nonneg.mpr (tv_mono _ (Nat.sub_le _ _)))
  by_cases hu : j < 16
  · apply le_add_of_le_of_nonneg _ (sum_nonneg fun d _ ↦ hpos d)
    unfold forcing
    rw [if_pos hu]
    exact le_add_of_nonneg_right (by positivity)
  have h₁ : y (j+1) - y j =
      ((∑ d ∈ range (j+1), K (j+1) d) - 1) * y j +
      ∑ d ∈ range (j+1), K (j+1) d * (y (j-d) - y j) := by
    rw [h _ (by omega), sub_mul, one_mul, sum_mul]
    simp only [Nat.add_sub_cancel,mul_sub,sum_sub_distrib]
    ring
  unfold jump
  rw [h₁]
  apply le_trans (abs_add_le _ _)
  apply add_le_add
  · unfold forcing
    rw [if_neg hu,zero_add,abs_mul]
    exact mul_le_mul (row_error _ (by omega)) (hb _) (abs_nonneg _) (by positivity)
  · apply le_trans (abs_sum_le_sum_abs _ _)
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (range_mono hj) (fun i _ _ ↦ hpos i))
    apply sum_le_sum
    intro d hd
    have hd' := mem_range.mp hd
    rw [abs_mul,abs_of_nonneg (K_ge _ _ hd')]
    exact mul_le_mul (K_le _ _ (by omega) hd') (tv_distance y _ _) (abs_nonneg _)
      (env_nonneg _)

theorem renewal_variation {y : ℕ → ℝ} (h : Renewal y) : Summable (jump y) := by
  obtain ⟨C,hc,hb⟩ := renewal_bounded h
  have hs := summable_forcing y C
  have hp : 0 < 1 - excess := sub_pos.mpr excess_lt_one
  apply summable_of_sum_range_le (c := (∑' j, forcing y C j) / (1 - excess))
    (fun n ↦ abs_nonneg _)
  intro n
  change tv y n ≤ _
  have hu : tv y n ≤ (∑' j, forcing y C j) + excess * tv y n := by
    apply le_trans (sum_le_sum fun j hj ↦ jump_estimate h C hc hb n j (mem_range.mp hj))
    rw [sum_add_distrib]
    exact add_le_add (hs.sum_le_tsum _ (fun j _ ↦ forcing_nonneg y C hc j)) (sum_memory y n)
  rw [le_div_iff₀ hp]
  linarith

theorem renewal_limit {y : ℕ → ℝ} (h : Renewal y) :
    ∃ L : ℝ, Tendsto y atTop (𝓝 L) := by
  apply cauchySeq_tendsto_of_complete
  apply cauchySeq_of_summable_dist
  have hv := renewal_variation h
  unfold jump at hv
  simpa only [Real.dist_eq, abs_sub_comm, Nat.succ_eq_add_one] using hv

end
end A261280

/-!
# The real sequence of the R2 reduction

The weight normalization and recurrence are from the R2 reduction by anywheredoor.
-/

namespace A261280
noncomputable section

open Finset Filter Topology

def Recurrence (w : ℕ → ℝ) : Prop :=
  w 0 = 0 ∧ w 1 = 1 ∧ ∀ n : ℕ, 2 ≤ n →
      w n = (∑ k : Fin n, (Nat.stirlingSecond n k.val : ℝ) * B k.val * w k.val) /
        ((Real.exp 1 - 1) * B n)

def realW : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | j+2 => (∑ k : Fin (j+2), (Nat.stirlingSecond (j+2) k.val : ℝ) * B k.val * realW k.val) /
        ((Real.exp 1 - 1) * B (j+2))
termination_by n => n
decreasing_by exact k.isLt

theorem realW_spec : Recurrence realW := by
  refine ⟨by rw [realW], by rw [realW], ?_⟩
  intro n hn
  obtain ⟨j,rfl⟩ : ∃ j, n = j+2 := ⟨n-2,by omega⟩
  rw [realW]

theorem realW_unique {w : ℕ → ℝ} (h : Recurrence w) : w = realW := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => rw [h.1,realW]
    | 1 => rw [h.2.1,realW]
    | j+2 =>
      rw [h.2.2 _ (by omega),realW_spec.2.2 _ (by omega)]
      congr 1
      apply sum_congr rfl
      intro i _
      rw [ih i.val i.isLt]

def scale (t : ℕ) : ℝ := ((t:ℝ) + 1/2) ^ (1/3:ℝ)
def Y (w : ℕ → ℝ) (t : ℕ) := scale t * w (t+1)

theorem scale_pos (t : ℕ) : 0 < scale t := by unfold scale; positivity

theorem scale_ratio (t d : ℕ) (hd : d < t) :
    tilt t (d+1:ℕ) = scale t / scale (t-1-d) := by
  have h : (t:ℝ)+1/2-((d+1:ℕ):ℝ) = ((t-1-d:ℕ):ℝ)+1/2 := by
    rw [Nat.cast_sub (by omega : d ≤ t-1),Nat.cast_sub (by omega : 1 ≤ t)]
    push_cast
    ring
  unfold tilt scale
  rw [h,Real.div_rpow (by positivity) (by positivity)]

theorem scale_step (w : ℕ → ℝ) (t d : ℕ) (hd : d < t) :
    scale t * ((Nat.stirlingSecond (t+1) (t-1-d+1) : ℝ) * B (t-1-d+1) * w (t-1-d+1) /
      ((Real.exp 1 - 1) * B (t+1))) =
      K t d * Y w (t-1-d) := by
  have hh := scale_pos (t-1-d)
  have hx := B_pos (t+1)
  have he := exp_pos
  unfold K shifted V Y
  rw [scale_ratio _ _ hd,show t+1-(d+1) = t-1-d+1 by omega]
  field_simp

theorem Y_recurrence {w : ℕ → ℝ} (h : Recurrence w) (t : ℕ) (ht : 1 ≤ t) :
    Y w t = ∑ d ∈ range t, K t d * Y w (t-1-d) := by
  unfold Y
  rw [h.2.2 (t+1) (by omega)]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦
    (Nat.stirlingSecond (t+1) i : ℝ) * B i * w i) (t+1)]
  rw [sum_range_succ',h.1,mul_zero,add_zero,← sum_range_reflect, sum_div,mul_sum]
  apply sum_congr rfl
  intro d hd
  exact scale_step w t d (mem_range.mp hd)

theorem Y_renewal {w : ℕ → ℝ} (h : Recurrence w) : Renewal (Y w) :=
  fun t ht ↦ Y_recurrence h t (by omega)

theorem shifted_limit_iff (w : ℕ → ℝ) (L : ℝ) :
    Tendsto (fun n : ℕ ↦ ((n:ℝ)-1/2)^(1/3:ℝ) * w n) atTop (𝓝 L) ↔
    Tendsto (Y w) atTop (𝓝 L) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  simp only [Nat.cast_add, Nat.cast_one, show ∀ n : ℝ, n+1-1/2 = n+1/2 by
    intro n; ring]
  exact Iff.rfl

theorem R2_limit {w : ℕ → ℝ} (h : Recurrence w) :
    ∃ L : ℝ, Tendsto (fun n : ℕ ↦ ((n:ℝ)-1/2)^(1/3:ℝ) * w n) atTop (𝓝 L) := by
  obtain ⟨L,hL⟩ := renewal_limit (Y_renewal h)
  exact ⟨L,(shifted_limit_iff _ _).mpr hL⟩

end
end A261280

/-!
# Uniform bound on the real sequence and control of long jumps

The twelfth factorial moment dominates every term excluded by a window
of 32 ranks starting at 2968.
-/

namespace A261280
noncomputable section
open Finset Filter Topology

theorem V_upper (t d : ℕ) (hd : d ≤ t) : V (t+1) d ≤ 1 := by
  by_cases ht : 3 ≤ t
  · exact (le_min_iff.mp (bounds _ _ ht hd).2).1
  have ht' : t ≤ 2 := by omega
  interval_cases t <;> interval_cases d <;>
    norm_num [V,B,Nat.factorial,Nat.stirlingSecond]

theorem fact_mass :
    HasSum (fun d : ℕ ↦ 1/((d+1).factorial:ℝ)/(Real.exp 1-1)) 1 := by
  have h := (hasSum_nat_add_iff' 1).mpr mass₀
  simp only [sum_range_one,Nat.factorial_zero,Nat.cast_one,div_one] at h
  simpa only [div_self exp_pos.ne'] using h.div_const (Real.exp 1-1)

theorem K_scale (w : ℕ → ℝ) (t d : ℕ) (hd : d < t) :
    K t d * Y w (t-1-d) =
      scale t * (V (t+1) (d+1) / (d+1).factorial / (Real.exp 1 - 1) * w (t-d)) := by
  have hh := scale_pos (t-1-d)
  have he := exp_pos
  unfold K shifted Y
  rw [scale_ratio _ _ hd,show t-1-d+1 = t-d by omega]
  field_simp

theorem real_bound {w : ℕ → ℝ} (h : Recurrence w) (n : ℕ) : |w n| ≤ 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [h.1]
    | 1 => simp [h.2.1]
    | t+2 =>
      have hs := scale_pos (t+1)
      apply le_of_mul_le_mul_left _ hs
      rw [mul_one,← abs_of_pos hs, ← abs_mul, ← Y, Y_recurrence h _ (by omega), abs_of_pos hs]
      apply le_trans (abs_sum_le_sum_abs _ _)
      calc
        _ ≤ ∑ d ∈ range (t+1), scale (t+1) *
            (1/((d+1).factorial:ℝ)/(Real.exp 1-1)) := by
          apply sum_le_sum
          intro d hd
          have hd' := mem_range.mp hd
          have hv := V_nonneg (t+1+1) (d+1)
          have he := exp_pos
          rw [K_scale w _ _ hd',abs_mul,abs_of_pos hs,abs_mul,
            abs_of_nonneg (by positivity : 0 ≤ V (t+1+1) (d+1)/(d+1).factorial/(Real.exp 1-1))]
          apply mul_le_mul_of_nonneg_left _ hs.le
          apply le_trans (mul_le_of_le_one_right (by positivity) (ih _ (by omega :
            t+1-d < t+2)))
          exact div_le_div_of_nonneg_right
            (div_le_div_of_nonneg_right (V_upper _ _ hd') (by positivity)) he.le
        _ ≤ _ := by
          rw [← mul_sum]
          apply mul_le_of_le_one_right hs.le
          conv_rhs => rw [← fact_mass.tsum_eq]
          exact fact_mass.summable.sum_le_tsum _ (fun i _ ↦
            div_nonneg (by positivity) exp_pos.le)

theorem Y_short {w : ℕ → ℝ} (h : Recurrence w) (t : ℕ) (ht : t < 2968) : |Y w t| ≤ 15 := by
  unfold Y
  rw [abs_mul,abs_of_pos (scale_pos _)]
  apply le_trans (mul_le_of_le_one_right (scale_pos _).le (real_bound h _))
  apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ (0:ℕ)) (by norm_num)
  unfold scale
  rw [← Real.rpow_mul_natCast (by positivity),
    show (1/3:ℝ)*((3:ℕ):ℝ) = 1 by norm_num, Real.rpow_one]
  have hh : (t:ℝ) ≤ 2968 := by exact_mod_cast ht.le
  linarith

theorem fall_bound (n : ℕ) (x z : ℝ) (hx : 0 ≤ x) (hz : x+n ≤ z) : x^n ≤ fall n z := by
  induction n generalizing z with
  | zero => simp [fall]
  | succ n ih =>
    rw [fall,pow_succ']
    push_cast at hz
    exact mul_le_mul (by linarith) (ih _ (by linarith)) (by positivity) (by linarith)

theorem fall_nn (n d : ℕ) : 0 ≤ fall n d := by
  induction n generalizing d with
  | zero => simp [fall]
  | succ n ih =>
    cases d with
    | zero => simp [fall]
    | succ d =>
      rw [fall,Nat.cast_succ,add_sub_cancel_right]
      exact mul_nonneg (by positivity) (ih _)

def budget (d : ℕ) : ℝ := fall 12 (d+1:ℕ) / (d+1).factorial / 4

theorem budget_nonneg (d : ℕ) : 0 ≤ budget d := by
  have hh := fall_nn 12 (d+1)
  unfold budget
  positivity

theorem budget_bound (t : ℕ) : ∑ d ∈ range t, budget d ≤ 1 := by
  have h := (hasSum_nat_add_iff' 1).mpr (fall_mass 12)
  have hz : fall 12 0 = 0 := by rw [fall]; ring
  simp only [sum_range_one,Nat.cast_zero,hz,zero_div,sub_zero] at h
  have hh : HasSum budget (Real.exp 1 / 4) := h.div_const 4
  apply le_trans (hh.summable.sum_le_tsum (range t) (fun d _ ↦ budget_nonneg d))
  rw [hh.tsum_eq]
  linarith [Real.exp_one_lt_d9]

theorem long_jump (t d : ℕ) (ht : 3000 ≤ t) (hd : d < t) (ho : t-1-d < 2968) :
    K t d * 16 ≤ budget d / (t:ℝ)^3 := by
  have hp : 0 < (t:ℝ) := by exact_mod_cast (show 0 < t by omega)
  let z : ℝ := (d:ℝ)+1
  have hz : 32 ≤ z := by unfold z; exact_mod_cast (show 32 ≤ d+1 by omega)
  have htz : (t:ℝ) ≤ 100*z := by
    unfold z
    exact_mod_cast (show t ≤ 100*(d+1) by omega)
  have hz' : 0 ≤ z := by linarith
  have hu : (1+z/4)*16*(t:ℝ)^3 ≤ fall 12 z/4 := by
    calc
      _ ≤ z*16*(100*z)^3 := by gcongr; linarith
      _ ≤ (z/2)^12/4 := by
        have hw : (32:ℝ)^8 ≤ z^8 := by gcongr
        nlinarith only [mul_le_mul_of_nonneg_left hw (show 0 ≤ z^4 by positivity),
          show 0 ≤ z^4 by positivity]
      _ ≤ _ := div_le_div_of_nonneg_right
        (fall_bound _ _ _ (by positivity) (by push_cast; linarith)) (by norm_num)
  apply le_trans (mul_le_mul_of_nonneg_right (K_le _ _ (by omega) hd) (by norm_num))
  unfold env budget
  have he : 1 ≤ Real.exp 1 - 1 := by linarith [Real.exp_one_gt_d9]
  apply le_trans (mul_le_mul_of_nonneg_right (div_le_self (by positivity) he) (by norm_num))
  push_cast
  change (1+z/4) / (d+1).factorial * 16 ≤ fall 12 z / (d+1).factorial / 4 / (t:ℝ)^3
  rw [le_div_iff₀ (by positivity)]
  convert div_le_div_of_nonneg_right hu (by positivity : 0 ≤ ((d+1).factorial:ℝ)) using 1 <;> ring

end
end A261280

/-!
# Propagation from a finite window to the limiting constant

The numerical hypothesis is only about 32 explicit ranks. A monotone radius
with an inverse-square correction replaces products of row errors.
-/

namespace A261280
noncomputable section
open Finset Filter Topology

def center : ℝ := 0.7225975
def tolerance : ℝ := 0.0000011
def radius (t : ℕ) := tolerance - 9/((t:ℝ)+1)^2

def Window (w : ℕ → ℝ) : Prop :=
  ∀ t : ℕ, 2968 ≤ t → t < 3000 → |Y w t - center| ≤ 0.00000005

theorem center_pos : 0 < center := by norm_num [center]

theorem radius_mono : Monotone radius := by
  intro t u h
  unfold radius
  gcongr

theorem radius_start (t : ℕ) (ht : 2968 ≤ t) : 0.00000005 ≤ radius t := by
  exact le_trans (by norm_num [radius,tolerance]) (radius_mono ht)

theorem radius_step (t : ℕ) (ht : 3000 ≤ t) :
    (1+21/(t:ℝ)^3) * radius (t-1) + 1/(t:ℝ)^3 + 21/(t:ℝ)^3*center ≤ radius t := by
  have hr : (3000:ℝ) ≤ t := by exact_mod_cast ht
  have hp : (0:ℝ) < t := by linarith
  have h₁ : radius (t-1) ≤ tolerance := sub_le_self _ (by positivity)
  have h₂ : 21 * (tolerance+center) + 1 ≤ 17 := by norm_num [tolerance,center]
  have h₃ : radius (t-1) + 17/(t:ℝ)^3 ≤ radius t := by
    unfold radius
    rw [Nat.cast_sub (by omega : 1 ≤ t),Nat.cast_one,sub_add_cancel]
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left hr hp.le,hr]
  calc
    _ = radius (t-1) + (21 * (radius (t-1) + center) + 1)/(t:ℝ)^3 := by ring
    _ ≤ radius (t-1) + 17/(t:ℝ)^3 := by
      apply add_le_add le_rfl
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ ≤ _ := h₃

theorem window_transfer {w : ℕ → ℝ} (h : Recurrence w) (hw : Window w)
    (t : ℕ) (ht : 2968 ≤ t) : |Y w t - center| ≤ radius t := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases hsmall : t < 3000
    · exact le_trans (hw t ht hsmall) (radius_start t ht)
    have ht' := Nat.le_of_not_gt hsmall
    have hp : (0:ℝ) < t := by exact_mod_cast (show 0 < t by omega)
    have hr : 0 ≤ radius (t-1) := by
      linarith [radius_start (t-1) (by omega)]
    have hk (d : ℕ) (hd : d ∈ range t) :
        |K t d * (Y w (t-1-d) - center)| ≤
          K t d * radius (t-1) + budget d / (t:ℝ)^3 := by
      have hdt := mem_range.mp hd
      have hK := K_ge _ _ hdt
      rw [abs_mul,abs_of_nonneg hK]
      by_cases hs : t-1-d < 2968
      · have hb : |Y w (t-1-d) - center| ≤ 16 := by
          apply le_trans (abs_sub _ _)
          rw [abs_of_pos center_pos]
          have := Y_short h _ hs
          unfold center
          linarith
        exact le_trans (mul_le_mul_of_nonneg_left hb hK)
          (le_add_of_nonneg_of_le (mul_nonneg hK hr) (long_jump _ _ ht' hdt hs))
      · have hy := ih (t-1-d) (by omega) (by omega)
        apply le_add_of_le_of_nonneg _ (div_nonneg (budget_nonneg d) (by positivity))
        exact mul_le_mul_of_nonneg_left (le_trans hy (radius_mono (Nat.sub_le _ _))) hK
    have hm := row_error t (by omega)
    have hsum : Y w t - center =
        (∑ d ∈ range t, K t d * (Y w (t-1-d) - center)) +
        ((∑ d ∈ range t, K t d) - 1) * center := by
      rw [Y_recurrence h t (by omega), sub_mul,one_mul,sum_mul]
      simp only [mul_sub,sum_sub_distrib]
      ring
    rw [hsum]
    apply le_trans (abs_add_le _ _) (le_trans _ (radius_step _ ht'))
    apply add_le_add
    · apply le_trans (abs_sum_le_sum_abs _ _) (le_trans (sum_le_sum hk) _)
      rw [sum_add_distrib,← sum_mul,← sum_div]
      exact add_le_add (mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp hm).2]) hr)
        (div_le_div_of_nonneg_right (budget_bound _) (by positivity))
    · rw [abs_mul,abs_of_pos center_pos]
      exact mul_le_mul_of_nonneg_right hm center_pos.le

theorem factor_bounds :
    10.779149 ≤ Real.exp 1 * Real.sqrt (2*Real.pi) / (1-Real.exp (-1)) ∧
    Real.exp 1 * Real.sqrt (2*Real.pi) / (1-Real.exp (-1)) ≤ 10.779150 := by
  have hp := Real.exp_pos 1
  have hm := exp_pos
  have hs := Real.sqrt_nonneg (2*Real.pi)
  have hs₂ := Real.sq_sqrt (by positivity : 0 ≤ 2*Real.pi)
  have hlo : 2.50662827 ≤ Real.sqrt (2*Real.pi) := by
    nlinarith only [hs, hs₂,Real.pi_gt_d20]
  have hhi : Real.sqrt (2*Real.pi) ≤ 2.50662828 := by
    nlinarith only [hs, hs₂,Real.pi_lt_d20]
  have h₁ := Real.exp_one_gt_d9
  have h₂ := Real.exp_one_lt_d9
  rw [Real.exp_neg,← one_div,show 1 - 1/Real.exp 1 = (Real.exp 1 - 1)/Real.exp 1 by rw [sub_div,div_self hp.ne'],div_div_eq_mul_div]
  constructor
  · rw [le_div_iff₀ hm]
    calc
      _ ≤ (10.779149 : ℝ)*(2.7182818286-1) := by gcongr
      _ ≤ (2.7182818283 : ℝ) * 2.50662827 * 2.7182818283 := by norm_num
      _ ≤ _ := by gcongr
  · rw [div_le_iff₀ hm]
    calc
      _ ≤ (2.7182818286 : ℝ) * 2.50662828 * 2.7182818286 := by gcongr
      _ ≤ (10.779150 : ℝ)*(2.7182818283-1) := by norm_num
      _ ≤ _ := by gcongr

theorem enclosure {w : ℕ → ℝ} (h : Recurrence w) (hw : Window w) {L : ℝ}
    (hl : Tendsto (Y w) atTop (𝓝 L)) :
    7.7889 ≤ Real.exp 1 * Real.sqrt (2*Real.pi) / (1-Real.exp (-1)) * L ∧
    Real.exp 1 * Real.sqrt (2*Real.pi) / (1-Real.exp (-1)) * L < 7.789 := by
  have hL : |L-center| ≤ tolerance := by
    apply le_of_tendsto (hl.sub_const center).abs
    filter_upwards [eventually_ge_atTop 2968] with t ht
    exact le_trans (window_transfer h hw t ht) (sub_le_self _ (by positivity))
  obtain ⟨a,b⟩ := abs_le.mp hL
  unfold center tolerance at a b
  obtain ⟨f,g⟩ := factor_bounds
  have hl₁ : 0.7225964 ≤ L := by linarith
  have hl₂ : L ≤ 0.7225986 := by linarith
  constructor
  · exact le_trans (by norm_num : (7.7889:ℝ) ≤ (10.779149 : ℝ)*0.7225964)
      (mul_le_mul f hl₁ (by norm_num) (by linarith))
  · exact lt_of_le_of_lt (mul_le_mul g hl₂ (by linarith) (by norm_num))
      (by norm_num : (10.779150:ℝ)*0.7225986 < 7.789)

end
end A261280

/-!
# From the finite enclosure and the local limit to the original target

The two intermediate results are proved below.
-/

namespace A261280
open Filter Topology
open OMA.R_oeis_a261280_R2_rootcopy

theorem real_renewal (h : Window realW) : H2 := by
  obtain ⟨L,hL⟩ := R2_limit realW_spec
  exact ⟨realW,realW_spec.1,realW_spec.2.1,realW_spec.2.2,
    L,hL,enclosure realW_spec h ((shifted_limit_iff _ _).mp hL)⟩

def LocalLimit : Prop :=
  ∀ L : ℝ, Tendsto (Y realW) atTop (𝓝 L) → 0 < L →
    Tendsto (fun n : ℕ =>
      (n : ℝ)^(5/6 : ℝ) * Real.exp (-((n : ℝ)+1)) *
      ((((Matrix.of fun i j : Fin (n+2) => Nat.stirlingSecond i.val j.val) ^ (n+1))
        (Fin.castSucc (Fin.last n)) ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩ : ℕ) : ℝ) /
      B n) atTop (𝓝 (L / ((1-Real.exp (-1)) * Real.sqrt (2*Real.pi))))

theorem reduce_target (hw : Window realW) (hl : LocalLimit) :
    type_of% @OMA.S_oeis_a261280.main := by
  apply OMA.R_oeis_a261280_R2_rootcopy.main OMA.P_oeis_a261280_R2_H1.main (real_renewal hw)
  intro w L h₀ h₁ hr ht
  have hs : Recurrence w := ⟨h₀,h₁,hr⟩
  have h := realW_unique hs
  subst w
  have he := (shifted_limit_iff _ _).mp ht
  apply hl L he
  have hb := (enclosure realW_spec hw he).1
  by_contra! hL
  have hu := mul_nonpos_of_nonneg_of_nonpos
    (le_trans (by norm_num : (0 : ℝ) ≤ 10.779149) factor_bounds.1) hL
  linarith

end A261280

namespace A261280
def units : ℕ := 100000000000000000000
def wholeE : ℕ := 171828182845904523540

def entry : ℕ → ℕ → ℕ
  | _, 0 => units
  | 0, _+1 => 0
  | t+1, d+1 =>
    (t+1-d) * ((t-d) * entry t (d+1) + 2 * entry t d) / ((t+2)*(t+1))

def total (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => total f n + f n

def history : ℕ → ℕ → ℕ
  | 0, 0 => units
  | 0, _+1 => 0
  | t+1, d+1 => history t d
  | t+1, 0 => total (fun d ↦ entry (t+1) (d+1) * history t d) 15 / wholeE

end A261280

namespace A261280

def passes (t : ℕ) : Bool :=
  let z := (2*t+1)*(history t 0 * 100000000)^3
  decide (2*(72259747*units)^3 ≤ z ∧ z ≤ 2*(72259753*units)^3)

def batch : ℕ → Bool
  | 0 => true
  | t+1 => batch t && passes (2968+t)

end A261280

namespace A261280

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 200000 in
theorem computed : batch 32 = true := by decide +kernel

theorem interval_checked (t : ℕ) (ht : 2968 ≤ t) (hu : t < 3000) :
    2*(72259747*units)^3 ≤ (2*t+1)*(history t 0 * 100000000)^3 ∧
    (2*t+1)*(history t 0 * 100000000)^3 ≤ 2*(72259753*units)^3 := by
  have check (n : ℕ) (h : batch n = true) (t : ℕ) (ht : 2968 ≤ t) (hu : t < 2968+n) :
      passes t = true := by
    induction n with
    | zero => omega
    | succ n ih =>
      rw [batch,Bool.and_eq_true] at h
      by_cases he : t = 2968+n
      · rw [he]; exact h.2
      · exact ih h.1 (by omega)
  have h := check 32 computed t ht (by omega)
  simpa [passes] using h

end A261280

/-!
# Soundness of the integer recurrence for normalized Stirling weights
-/

namespace A261280
noncomputable section
open Finset

def U (t d : ℕ) : ℝ := V (t+1) d / d.factorial

theorem U_ge (t d : ℕ) : 0 ≤ U t d := div_nonneg (V_nonneg _ _) (by positivity)

theorem U_zero (t d : ℕ) (h : t < d) : U t d = 0 := by simp [U,V_vanish _ _ h]

theorem U_le (t d : ℕ) : U t d ≤ 1 / (d.factorial:ℝ) := by
  by_cases h : t < d
  · rw [U_zero _ _ h]; positivity
  exact div_le_div_of_nonneg_right (V_upper _ _ (by omega)) (by positivity)

theorem U_step (t d : ℕ) :
    U (t+1) (d+1) =
      ((t+1-d:ℕ):ℝ) * (((t-d:ℕ):ℝ)*U t (d+1) + 2*U t d) /
        (((t+2:ℕ):ℝ)*((t+1:ℕ):ℝ)) := by
  by_cases hd : d ≤ t
  · have h := V_step (t+1) (d+1) (by omega) (by omega) (by omega)
    rw [Nat.add_sub_cancel] at h
    unfold U
    rw [Nat.factorial_succ, Nat.cast_sub (by omega : d ≤ t+1),Nat.cast_sub hd]
    push_cast at h ⊢
    field_simp
    linear_combination h
  · rw [U_zero _ _ (by omega),Nat.sub_eq_zero_of_le (by omega : t+1 ≤ d)]
    simp

theorem floor_est (m n : ℕ) (hn : 0 < n) :
    ((m/n:ℕ):ℝ) ≤ (m:ℝ)/n ∧ (m:ℝ)/n ≤ ((m/n:ℕ):ℝ)+1 := by
  have hpos : (0:ℝ) < n := by exact_mod_cast hn
  constructor
  · rw [le_div_iff₀ hpos]
    exact_mod_cast Nat.div_mul_le_self m n
  · rw [div_le_iff₀ hpos]
    exact_mod_cast (Nat.div_lt_iff_lt_mul hn).mp (Nat.lt_succ_self (m/n)) |>.le

theorem row_coeff (t d : ℕ) :
    ((t+1-d:ℕ):ℝ) * (((t-d:ℕ):ℝ)+2) ≤ ((t+2:ℕ):ℝ)*((t+1:ℕ):ℝ) := by
  exact_mod_cast (show (t+1-d)*(t-d+2) ≤ (t+2)*(t+1) by
    rw [mul_comm (t+2)]
    exact Nat.mul_le_mul (by omega) (by omega))

theorem units_pos : 0 < (units:ℝ) := by norm_num [units]

theorem entry_bounds (t d : ℕ) :
    (entry t d:ℝ) ≤ units*U t d ∧ units*U t d ≤ (entry t d:ℝ) + t := by
  induction t generalizing d with
  | zero =>
    cases d with
    | zero => simp [entry, U,V_zero]
    | succ d => simp [entry,U_zero]
  | succ t ih =>
    cases d with
    | zero => simp [entry,U,V_zero]; positivity
    | succ d =>
      have hf := floor_est ((t+1-d)*((t-d)*entry t (d+1)+2*entry t d))
        ((t+2)*(t+1)) (by positivity)
      rw [Nat.cast_mul (t+1-d), Nat.cast_add ((t-d)*_), Nat.cast_mul (t-d),
        Nat.cast_mul 2, Nat.cast_ofNat, Nat.cast_mul (t+2)] at hf
      let k : ℝ := (t+1-d:ℕ)
      let r : ℝ := (t-d:ℕ)
      let den : ℝ := ((t+2:ℕ):ℝ)*((t+1:ℕ):ℝ)
      have hk : 0 ≤ k := by unfold k; positivity
      have hr : 0 ≤ r := by unfold r; positivity
      have hd : 0 < den := by unfold den; positivity
      have hh : (units:ℝ) * U (t+1) (d+1) =
          k*(r*((units:ℝ)*U t (d+1)) + 2*((units:ℝ)*U t d)) / den := by
        rw [U_step]
        unfold k r den
        ring
      rw [entry,hh,Nat.cast_succ t]
      obtain ⟨hl,hu⟩ := ih (d+1)
      obtain ⟨hl',hu'⟩ := ih d
      constructor
      · apply le_trans hf.1
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left hl hr)
            (mul_le_mul_of_nonneg_left hl' (by norm_num))) hk) hd.le
      · calc
          _ ≤ k*(r*((entry t (d+1):ℝ)+t) + 2*((entry t d:ℝ)+t))/den :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
              (add_le_add (mul_le_mul_of_nonneg_left hu hr)
                (mul_le_mul_of_nonneg_left hu' (by norm_num))) hk) hd.le
          _ = k*(r*(entry t (d+1):ℝ) + 2*(entry t d:ℝ))/den + k*(r+2)/den*t := by ring
          _ ≤ k*(r*(entry t (d+1):ℝ) + 2*(entry t d:ℝ))/den + 1*t :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_right
              ((div_le_one hd).mpr (row_coeff t d)) (by positivity))
          _ ≤ _ := by
            have hu₀ := hf.2
            simp only [one_mul]
            rw [add_comm (t:ℝ) 1,← add_assoc]
            exact add_le_add hu₀ le_rfl

end
end A261280

namespace A261280
noncomputable section
open Finset

def eQ : ℝ := (wholeE:ℝ)/units
def approxU (t d : ℕ) : ℝ := (entry t d:ℝ)/units
def approxW (t : ℕ) : ℝ := (history t 0:ℝ)/units
def eps : ℝ := 0.0000000000002

theorem eps_pos : 0 < eps := by norm_num [eps]

theorem eQ_interval : 0 ≤ eQ - (Real.exp 1 - 1) ∧
    eQ - (Real.exp 1 - 1) ≤ 1/10^18 := by
  have h := abs_le.mp Real.exp_one_near_20
  unfold eQ wholeE units
  norm_num at *
  constructor <;> linarith

theorem eQ_bounds : 1 ≤ eQ ∧ eQ ≤ 2 := by norm_num [eQ,wholeE,units]

theorem approxU_bounds (t d : ℕ) : 0 ≤ approxU t d ∧ approxU t d ≤ U t d ∧
    U t d - approxU t d ≤ t/(units:ℝ) := by
  unfold approxU
  have hu := units_pos
  obtain ⟨hl,hr⟩ := entry_bounds t d
  refine ⟨by positivity, (div_le_iff₀ hu).mpr (by linarith), ?_⟩
  rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hu]
  linarith

theorem history_eq (t d : ℕ) (hd : d ≤ t) : history t d = history (t-d) 0 := by
  induction d generalizing t with
  | zero => simp
  | succ d ih =>
    cases t with
    | zero => omega
    | succ t => rw [history, Nat.succ_sub_succ_eq_sub, ih t (by omega)]

theorem total_eq (f : ℕ → ℕ) (n : ℕ) :
    (total f n:ℝ) = ∑ d ∈ range n, (f d:ℝ) := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, Nat.cast_add, ih, sum_range_succ]

def exactTerm (w : ℕ → ℝ) (t d : ℕ) := U (t+1) (d+1) * w (t+1-d)
def approxTerm (t d : ℕ) :=
  approxU (t+1) (d+1) * ((history t d:ℝ)/units)

theorem real_eq {w : ℕ → ℝ} (h : Recurrence w) (t : ℕ) :
    (Real.exp 1-1)*w (t+2) = ∑ d ∈ range (t+1), exactTerm w t d := by
  have hY := Y_recurrence h (t+1) (by omega)
  have hh : scale (t+1)*w (t+2) =
      scale (t+1)*((∑ d ∈ range (t+1),exactTerm w t d)/(Real.exp 1-1)) := by
    rw [← show Y w (t+1) = scale (t+1) * w (t+2) by rfl,hY,sum_div,mul_sum]
    apply sum_congr rfl
    intro d hd
    rw [K_scale _ _ _ (mem_range.mp hd)]
    unfold exactTerm U
    ring
  have he := (eq_div_iff exp_pos.ne').mp (mul_left_cancel₀ (scale_pos _).ne' hh)
  exact (mul_comm _ _).trans he

theorem approx_eq (t : ℕ) :
    |(∑ d ∈ range 15, approxTerm t d) - eQ*approxW (t+1)| ≤ eQ/units := by
  let f := fun d ↦ entry (t+1) (d+1) * history t d
  have hu := units_pos
  have he : 0 < (wholeE:ℝ) := by norm_num [wholeE]
  have ha : (∑ d ∈ range 15, approxTerm t d) = (total f 15:ℝ)/(units:ℝ)^2 := by
    rw [total_eq,sum_div]
    apply sum_congr rfl
    intro d _
    unfold approxTerm approxU f
    rw [Nat.cast_mul]
    ring
  have hq : history (t+1) 0 = total f 15 / wholeE := by rw [history]
  have hf := floor_est (total f 15) wholeE (by decide)
  have hs : |(total f 15:ℝ)/(wholeE:ℝ) - ((total f 15 / wholeE : ℕ):ℝ)| ≤ 1 := by
    exact abs_le.mpr ⟨by linarith [hf.1],by linarith [hf.2]⟩
  rw [ha]
  unfold eQ approxW
  rw [hq,show (total f 15:ℝ)/(units:ℝ)^2 -
      (wholeE:ℝ)/units * (((total f 15 / wholeE : ℕ):ℝ)/units) =
      (wholeE:ℝ)/units/units *
      ((total f 15:ℝ)/(wholeE:ℝ) - ((total f 15 / wholeE : ℕ):ℝ)) by
    field_simp
    ,abs_mul,abs_of_pos (by positivity : 0 < (wholeE:ℝ)/units/units)]
  exact mul_le_of_le_one_right (by positivity) hs

theorem entry_tail (t m : ℕ) :
    (∑ d ∈ range m, U t (15+d+1)) ≤ 3/((16:ℕ).factorial:ℝ) := by
  calc
    _ ≤ ∑ d ∈ range m, (1 / (d.factorial:ℝ))/((16:ℕ).factorial:ℝ) := by
      apply sum_le_sum
      intro d _
      apply le_trans (U_le _ _)
      rw [div_div]
      have hh := Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add d 16)
      rw [show 15+d+1 = d+16 by omega]
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast hh
    _ ≤ _ := by
      rw [← sum_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have hs := mass₀.summable.sum_le_tsum (range m) (fun _ _ ↦ by positivity)
      rw [mass₀.tsum_eq] at hs
      exact hs.trans Real.exp_one_lt_three.le

theorem exact_cut {w : ℕ → ℝ} (h : Recurrence w) (t : ℕ) :
    |(Real.exp 1-1)*w (t+2) - ∑ d ∈ range 15, exactTerm w t d| ≤
      3/((16:ℕ).factorial:ℝ) := by
  have hs : (Real.exp 1-1)*w (t+2) = ∑ d ∈ range (15+(t+1)), exactTerm w t d := by
    rw [real_eq h t]
    apply sum_subset (range_mono (by omega))
    intro d _ hd
    simp only [mem_range] at hd
    rw [exactTerm,U_zero (t+1) _ (by omega),zero_mul]
  rw [hs,sum_range_add,add_sub_cancel_left]
  apply le_trans (abs_sum_le_sum_abs _ _) (le_trans _ (entry_tail (t+1) (t+1)))
  apply sum_le_sum
  intro d _
  rw [exactTerm,abs_mul,abs_of_nonneg (U_ge _ _)]
  exact mul_le_of_le_one_right (U_ge _ _) (real_bound h _)

end
end A261280

namespace A261280
noncomputable section
open Finset

theorem approxU_sum (t : ℕ) :
    (∑ d ∈ range 15, approxU t (d+1)) ≤ eQ := by
  have hm := (hasSum_nat_add_iff' 1).mpr mass₀
  simp only [sum_range_one,Nat.factorial_zero,Nat.cast_one,div_one] at hm
  have hs := hm.summable.sum_le_tsum (range 15) (fun _ _ ↦ by positivity)
  rw [hm.tsum_eq] at hs
  apply le_trans _ (le_trans hs (sub_nonneg.mp eQ_interval.1))
  apply sum_le_sum
  intro d _
  exact (approxU_bounds _ _).2.1.trans (U_le _ _)

theorem term_estimate {w : ℕ → ℝ} (h : Recurrence w) (t d : ℕ)
    (ih : ∀ j ≤ t, |w (j+1) - approxW j| ≤ j * eps) :
    |exactTerm w t d - approxTerm t d| ≤
      ((t+1:ℕ):ℝ)/units + approxU (t+1) (d+1) * (t*eps) := by
  obtain ⟨hl,hu,hb⟩ := approxU_bounds (t+1) (d+1)
  have hp := units_pos
  have hε := eps_pos
  by_cases hd : d ≤ t
  · have he : exactTerm w t d - approxTerm t d =
        (U (t+1) (d+1) - approxU (t+1) (d+1)) * w (t+1-d) +
        approxU (t+1) (d+1) * (w (t-d+1) - approxW (t-d)) := by
      unfold exactTerm approxTerm approxW
      rw [history_eq t d hd,show t+1-d = t-d+1 by omega]
      ring
    rw [he]
    apply le_trans (abs_add_le _ _)
    apply add_le_add
    · rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hu)]
      exact le_trans (mul_le_of_le_one_right (sub_nonneg.mpr hu) (real_bound h _)) hb
    · rw [abs_mul,abs_of_nonneg hl]
      apply mul_le_mul_of_nonneg_left _ hl
      apply le_trans (ih (t-d) (Nat.sub_le _ _))
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le t d) hε.le
  · have hv := U_zero (t+1) (d+1) (by omega)
    have hz : approxU (t+1) (d+1) = 0 := le_antisymm (hu.trans hv.le) hl
    rw [exactTerm,approxTerm,hv,hz,zero_mul,zero_mul,zero_mul,sub_zero,abs_zero,add_zero]
    positivity

theorem step_estimate {w : ℕ → ℝ} (h : Recurrence w) (t : ℕ) (ht : t < 3000)
    (ih : ∀ j ≤ t, |w (j+1) - approxW j| ≤ j*eps) :
    |w (t+2)-approxW (t+1)| ≤ ((t+1:ℕ):ℝ)*eps := by
  have hε := eps_pos
  have he : 0 < eQ := by linarith [eQ_bounds.1]
  have hm : |(∑ d ∈ range 15,exactTerm w t d) - (∑ d ∈ range 15, approxTerm t d)| ≤
      15*(((t+1:ℕ):ℝ)/units) + eQ*(t*eps) := by
    rw [← sum_sub_distrib]
    apply le_trans (abs_sum_le_sum_abs _ _) (le_trans
      (sum_le_sum fun d _ ↦ term_estimate h t d ih) _)
    rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul, Nat.cast_ofNat, ← sum_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (approxU_sum _) (by positivity))
  have ht' : ((t+1:ℕ):ℝ) ≤ 3000 := by exact_mod_cast ht
  have hs : 15*(((t+1:ℕ):ℝ)/units) ≤ 15*(3000/(units:ℝ)) := by
    have := units_pos
    gcongr
  have hb : |(eQ-(Real.exp 1-1))*w (t+2)| ≤ 1/10^18 := by
    rw [abs_mul,abs_of_nonneg eQ_interval.1]
    exact le_trans (mul_le_of_le_one_right eQ_interval.1 (real_bound h _)) eQ_interval.2
  have hc : 1/10^18 + 3/((16:ℕ).factorial:ℝ) + 15*(3000/(units:ℝ)) + eQ/units ≤ eQ*eps := by
    norm_num [eQ,wholeE,units,eps,Nat.factorial]
  have hh := exact_cut h t
  have hh' := approx_eq t
  apply le_of_mul_le_mul_left _ he
  rw [← abs_of_pos he,← abs_mul,abs_of_pos he]
  obtain ⟨a,b⟩ := abs_le.mp hm
  obtain ⟨c,d⟩ := abs_le.mp hh
  obtain ⟨f,g⟩ := abs_le.mp hh'
  obtain ⟨i,j⟩ := abs_le.mp hb
  push_cast at a b hs ⊢
  exact abs_le.mpr ⟨by linear_combination a+c+f+i+hs+hc,by linear_combination b+d+g+j+hs+hc⟩

theorem approximation {w : ℕ → ℝ} (h : Recurrence w) (t : ℕ) (ht : t ≤ 3000) :
    |w (t+1)-approxW t| ≤ t*eps := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    cases t with
    | zero =>
      rw [h.2.1,approxW,history,div_self units_pos.ne']
      simp
    | succ t =>
      exact step_estimate h t ht (fun j hj ↦ ih j (by omega) (by omega))

end
end A261280

/-!
# Full verification of the R2 real-limit hypothesis for A261280
-/

namespace A261280
noncomputable section
open Filter Topology

theorem scale_cube (t : ℕ) : scale t ^ 3 = (t:ℝ) + 1/2 := by
  unfold scale
  rw [← Real.rpow_mul_natCast (by positivity),
    show (1/3:ℝ)*((3:ℕ):ℝ) = 1 by norm_num, Real.rpow_one]

theorem approx_window (t : ℕ) (ht : 2968 ≤ t) (hu : t < 3000) :
    |scale t * approxW t - center| ≤ 0.00000003 := by
  obtain ⟨l,u⟩ := interval_checked t ht hu
  have l' : 2*(72259747*(units:ℝ))^3 ≤
      (2*(t:ℝ)+1)*((history t 0:ℝ)*100000000)^3 := by exact_mod_cast l
  have u' : (2*(t:ℝ)+1)*((history t 0:ℝ)*100000000)^3 ≤
      2*(72259753*(units:ℝ))^3 := by exact_mod_cast u
  have hp := units_pos
  have hs := scale_pos t
  have h₁ : 0.72259747 ≤ scale t * approxW t := by
    apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ (0:ℕ))
      (by unfold approxW; positivity)
    rw [mul_pow,scale_cube,approxW]
    field_simp
    linarith only [l']
  have h₂ : scale t * approxW t ≤ 0.72259753 := by
    apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ (0:ℕ)) (by norm_num)
    rw [mul_pow,scale_cube,approxW]
    field_simp
    linarith only [u']
  unfold center
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem window {w : ℕ → ℝ} (h : Recurrence w) : Window w := by
  intro t ht hu
  have hu' : (t:ℝ) ≤ 3000 := by exact_mod_cast hu.le
  have hscale : scale t ≤ 15 := by
    apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ (0:ℕ)) (by norm_num)
    rw [scale_cube]
    linarith
  have hdiff : |Y w t - scale t * approxW t| ≤ 0.00000002 := by
    rw [Y,← mul_sub,abs_mul,abs_of_pos (scale_pos t)]
    calc
      _ ≤ 15*(3000*eps) :=
        mul_le_mul hscale ((approximation h t hu.le).trans
          (mul_le_mul_of_nonneg_right hu' eps_pos.le)) (abs_nonneg _) (by norm_num)
      _ ≤ _ := by norm_num [eps]
  exact le_trans (abs_sub_le _ (scale t * approxW t) _)
    (by linarith only [hdiff,approx_window t ht hu])

theorem H2_complete : OMA.R_oeis_a261280_R2_rootcopy.H2 := real_renewal (window realW_spec)

theorem target_of_local (h : LocalLimit) : type_of% @OMA.S_oeis_a261280.main :=
  reduce_target (window realW_spec) h

end
end A261280

/-!
# A finite recursion for the characteristic function

Instead of interchanging a height series with an integral, take the circle mean
of the exact finite triangular resolvent. The zeroth coefficient follows from
the holomorphic mean value property.
-/

namespace A261280
noncomputable section
open Finset Metric

def E : ℂ := (Real.exp 1 : ℂ)
def delta (n : ℕ) : ℂ := if n = 1 then 1 else 0

theorem norm_E : ‖E‖ = Real.exp 1 := Complex.norm_of_nonneg (Real.exp_pos _).le

theorem E_ne : E ≠ 0 := by unfold E; exact_mod_cast (Real.exp_pos 1).ne'

theorem E_ne_z {z : ℂ} (hz : ‖z‖ ≤ 1) : E-z ≠ 0 := by
  apply sub_ne_zero.mpr
  intro h
  rw [← h,norm_E] at hz
  linarith [Real.exp_one_gt_two]

def resolvent (n : ℕ) (z : ℂ) : ℂ :=
  (E*delta n + z * ∑ k : Fin n, (Nat.stirlingSecond n k.val : ℂ)*resolvent k.val z) /
    (E-z)
termination_by n
decreasing_by exact k.isLt

theorem res_diff (n : ℕ) :
    DifferentiableOn ℂ (resolvent n) (closedBall 0 1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hsum : DifferentiableOn ℂ (fun z ↦ ∑ k : Fin n,
        (Nat.stirlingSecond n k.val : ℂ) * resolvent k.val z) (closedBall 0 1) := by
      apply DifferentiableOn.fun_sum
      intro k _
      exact (differentiableOn_const _).mul (ih _ k.isLt)
    conv => arg 2; ext z; rw [resolvent]
    exact ((differentiableOn_const _).add (differentiableOn_id.mul hsum)).div
      ((differentiableOn_const E).sub differentiableOn_id)
      (fun z hz ↦ E_ne_z (by simpa [mem_closedBall] using hz))

theorem res_at_zero (n : ℕ) : resolvent n 0 = delta n := by
  rw [resolvent,zero_mul,add_zero,sub_zero]
  field_simp [E_ne]

theorem res_zero (z : ℂ) : resolvent 0 z = 0 := by rw [resolvent]; simp [delta]

theorem res_identity (n N : ℕ) (hn : n < N) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    resolvent n z = delta n + z/E *
      ∑ i : Fin N, (Nat.stirlingSecond n i.val : ℂ) * resolvent i.val z := by
  let f := fun i : ℕ ↦ (Nat.stirlingSecond n i : ℂ)*resolvent i z
  have hs : ∑ i ∈ range (n+1), f i = ∑ i ∈ range N, f i := by
    apply sum_subset (range_mono hn)
    intro i _ hi
    have hni := not_lt.mp (mt mem_range.mpr hi)
    simp [f, Nat.stirlingSecond_eq_zero_of_lt (show n < i from hni)]
  rw [Fin.sum_univ_eq_sum_range f N,← hs,sum_range_succ]
  have hfn : f n = resolvent n z := by simp [f,Nat.stirlingSecond_self]
  rw [hfn]
  have h : resolvent n z * (E-z) = E*delta n + z*(∑ i ∈ range n, f i) := by
    rw [resolvent,Fin.sum_univ_eq_sum_range f n,div_mul_cancel₀ _ (E_ne_z hz)]
  field_simp [E_ne]
  linear_combination h

def coeff (n m : ℕ) := Real.circleAverage (fun z ↦ resolvent n z / z^m) 0 1

theorem coeff_zero (n : ℕ) : coeff n 0 = delta n := by
  simp only [coeff,pow_zero,div_one]
  rw [← res_at_zero n]
  exact DiffContOnCl.circleAverage ((res_diff _).diffContOnCl_ball (by simp))

theorem inv_mean (m : ℕ) :
    Real.circleAverage (fun z : ℂ ↦ 1/z^(m+1)) 0 1 = 0 := by
  simp only [one_div, ← inv_pow]
  rw [Real.circleAverage_zero_one_congr_inv (f := fun z : ℂ ↦ z^(m+1))]
  have hd : DifferentiableOn ℂ (fun z : ℂ ↦ z^(m+1)) (closedBall 0 1) :=
    differentiableOn_id.pow _
  rw [DiffContOnCl.circleAverage (hd.diffContOnCl_ball (by simp))]
  simp

theorem mul_mean (a : ℂ) (f : ℂ → ℂ) :
    Real.circleAverage (fun z ↦ a*f z) 0 1 = a * Real.circleAverage f 0 1 :=
  Real.circleAverage_fun_smul (a := a) (f := f)

theorem coeff_step (n N m : ℕ) (hn : n < N) :
    coeff n (m+1) =
      ∑ i : Fin N, ((Nat.stirlingSecond n i.val : ℂ)/E) * coeff i.val m := by
  let f := fun z : ℂ ↦ delta n * (1/z^(m+1))
  let g := fun i : Fin N ↦ fun z : ℂ ↦
    ((Nat.stirlingSecond n i.val : ℂ)/E) * (resolvent i.val z / z^m)
  have hf : ContinuousOn f (sphere 0 1) := by
    exact continuousOn_const.mul (continuousOn_const.div (continuousOn_id.pow _)
      (fun _ hx ↦ pow_ne_zero _ (ne_of_mem_sphere hx (by norm_num))))
  have hg (i : Fin N) : ContinuousOn (g i) (sphere 0 1) := by
    exact continuousOn_const.mul (((res_diff i.val).continuousOn.mono
      sphere_subset_closedBall).div (continuousOn_id.pow _)
      (fun _ hx ↦ pow_ne_zero _ (ne_of_mem_sphere hx (by norm_num))))
  have hF : Real.circleAverage f 0 1 = 0 := by
    unfold f
    rw [mul_mean _ (fun z ↦ 1/z^(m+1)),inv_mean, mul_zero]
  have hG (i : Fin N) : Real.circleAverage (g i) 0 1 =
      ((Nat.stirlingSecond n i.val : ℂ)/E) * coeff i.val m :=
    mul_mean _ (fun z ↦ resolvent i.val z / z^m)
  calc
    _ = Real.circleAverage (fun z ↦ f z + ∑ i, g i z) 0 1 := by
      apply Real.circleAverage_congr_sphere
      intro z hz
      have hz' : ‖z‖ = 1 := by simpa [mem_sphere] using hz
      have hz₀ : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz']; norm_num)
      dsimp only
      rw [res_identity _ _ hn z hz'.le,add_div]
      unfold f g
      rw [mul_one_div,mul_sum,sum_div]
      congr 1
      apply sum_congr rfl
      intro i _
      field_simp [hz₀,E_ne]; ring
    _ = _ := by
      rw [Real.circleAverage_fun_add (hf.circleIntegrable zero_le_one)
        ((continuousOn_finsetSum _ fun i _ ↦ hg i).circleIntegrable zero_le_one), hF,zero_add,
        Real.circleAverage_fun_sum (f := g) (fun i _ ↦ (hg i).circleIntegrable zero_le_one)]
      exact sum_congr rfl (fun i _ ↦ hG i)

theorem coeff_matrix (n m : ℕ) (i : Fin (n+2)) :
    coeff i.val m =
      ((((Matrix.of fun i j : Fin (n+2) ↦ Nat.stirlingSecond i.val j.val) ^ m)
        i ⟨1, by omega⟩ : ℕ) : ℂ) / E^m := by
  induction m generalizing i with
  | zero =>
    rw [coeff_zero, pow_zero, pow_zero, div_one, Matrix.one_apply]
    simp [delta,Fin.ext_iff]
  | succ m ih =>
    rw [coeff_step _ _ _ i.isLt, pow_succ', Matrix.mul_apply, Nat.cast_sum, sum_div]
    apply sum_congr rfl
    intro j _
    rw [ih, Nat.cast_mul, Matrix.of_apply, pow_succ]
    field_simp [E_ne]

end
end A261280

/-! # The normalized triangular recurrence on the unit circle -/
namespace A261280
noncomputable section
open Finset

def W (t : ℕ) (z : ℂ) : ℂ := (1-z/E)*resolvent (t+1) z / B (t+1)
def w (t : ℕ) := realW (t+1)
def phase (θ : ℝ) := Complex.exp (θ * Complex.I)
def rho (θ : ℝ) : ℂ := 1-θ * Complex.I
def v (t : ℕ) (θ : ℝ) := rho θ ^ t * W t (phase θ)

theorem phase_norm (θ : ℝ) : ‖phase θ‖ = 1 := by simp [phase]
theorem phase_ne (θ : ℝ) : phase θ ≠ 0 := Complex.exp_ne_zero _
theorem rho_eq (θ : ℝ) : Complex.exp (rho θ) = E / phase θ := by
  simp [rho,phase,Complex.exp_sub,E]
theorem rho_lower (θ : ℝ) : Real.exp 1 - 1 ≤ ‖Complex.exp (rho θ)-1‖ := by
  rw [rho_eq]
  simpa [norm_div,norm_E,phase_norm] using norm_sub_norm_le (E / phase θ) 1

theorem W_zero (z : ℂ) (hz : ‖z‖ ≤ 1) : W 0 z = 1 := by
  rw [W,resolvent]
  simp [res_zero,B,delta]
  field_simp [E_ne,E_ne_z hz]

theorem W_step (t : ℕ) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    (E-z)*W (t+1) z =
    z*∑ d ∈ range (t+1), (U (t+1) (d+1) : ℂ) * W (t-d) z := by
  have hδ : delta (t+2) = 0 := if_neg (by omega)
  rw [W,resolvent,hδ,mul_zero,zero_add]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦
    (Nat.stirlingSecond (t+2) i : ℂ) * resolvent i z) (t+2)]
  rw [sum_range_succ',res_zero,mul_zero,add_zero,←sum_range_reflect]
  simp only [mul_sum,sum_div]
  apply sum_congr rfl
  intro d hd
  have hd' := mem_range.mp hd
  have hb (k : ℕ) : (B k:ℂ) ≠ 0 := by exact_mod_cast (B_pos k).ne'
  rw [W,U,V,show t+1+1-(d+1) = t-d+1 by omega,Nat.add_sub_cancel]
  push_cast
  have hfac : ((d+1).factorial:ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  field_simp [E_ne,E_ne_z hz,hb,hfac]

theorem w_eq (t : ℕ) :
    (Real.exp 1-1)*w (t+1) =
      ∑ d ∈ range (t+1), U (t+1) (d+1)*w (t-d) := by
  have h := real_eq realW_spec t
  rw [w,h]
  apply sum_congr rfl
  intro d hd
  have hh := mem_range.mp hd
  unfold exactTerm w
  rw [show t+1-d = t-d+1 by omega]

theorem w_zero : w 0 = 1 := realW_spec.2.1
theorem v_zero (θ : ℝ) : v 0 θ = 1 := by rw [v,W_zero _ (phase_norm θ).le,pow_zero,one_mul]

theorem v_step (t : ℕ) (θ : ℝ) :
    (Complex.exp (rho θ)-1)*v (t+1) θ =
    ∑ d ∈ range (t+1), (rho θ)^(d+1) * (U (t+1) (d+1) : ℂ) * v (t-d) θ := by
  have hh := W_step t (phase θ) (phase_norm θ).le
  rw [rho_eq,v,div_sub_one (phase_ne θ),mul_left_comm,
    div_mul_eq_mul_div,hh,mul_div_cancel_left₀ _ (phase_ne θ),mul_sum]
  apply sum_congr rfl
  intro d hd
  have h := mem_range.mp hd
  rw [v,show t+1 = (d+1)+(t-d) by omega,pow_add,show (d+1)+(t-d) = t+1 by omega]
  ring

end
end A261280

/-!
# Summable oscillation of the unshifted real renewal sequence

Center at the current row rather than the previous row. This leaves no
translated indices in the weighted p-series, even past the triangular cutoff.
-/
namespace A261280
noncomputable section
open Finset

theorem scale_mono : Monotone scale := by
  intro i j hij
  unfold scale
  exact Real.rpow_le_rpow (by positivity) (by gcongr) (by norm_num)

theorem w_scale (t : ℕ) : w t = Y realW t / scale t := by
  rw [Y,mul_div_cancel_left₀ _ (scale_pos t).ne']
  rfl

theorem w_variation : Summable (jump w) := by
  obtain ⟨C,hC,hb⟩ := renewal_bounded (Y_renewal realW_spec)
  have hv := renewal_variation (Y_renewal realW_spec)
  have h0 := scale_pos 0
  let a := fun j ↦ 1 / scale j
  have ha : Antitone a := fun i j hij ↦
    one_div_le_one_div_of_le (scale_pos _) (scale_mono hij)
  have hp (j : ℕ) : 0 < a j := one_div_pos.mpr (scale_pos j)
  have hs : Summable (fun j ↦ a j-a (j+1)) := by
    apply summable_of_sum_range_le (c := a 0)
    · exact fun j ↦ sub_nonneg.mpr (ha (Nat.le_succ j))
    intro n
    rw [sum_range_sub']
    exact sub_le_self _ (hp _).le
  apply Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
    _ ((hv.mul_right (a 0)).add (hs.mul_left C))
  intro j
  change |w (j+1)-w j| ≤ jump (Y realW) j * a 0 + C * (a j - a (j+1))
  rw [show w (j+1)-w j =
      (Y realW (j+1)-Y realW j) * a (j+1) - Y realW j * (a j-a (j+1)) by
    unfold a
    rw [w_scale (j+1),w_scale j]
    ring]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_of_pos (hp _),
    abs_of_nonneg (sub_nonneg.mpr (ha (Nat.le_succ j)))]
  exact add_le_add (mul_le_mul_of_nonneg_left (ha (Nat.zero_le _)) (abs_nonneg _))
    (mul_le_mul_of_nonneg_right (hb j) (sub_nonneg.mpr (ha (Nat.le_succ j))))

def harmonicW (j : ℕ) := |w (j+1)|/((j+1:ℕ):ℝ)

theorem harmonic_summable : Summable harmonicW := by
  obtain ⟨C,hC,hb⟩ := renewal_bounded (Y_renewal realW_spec)
  have hs : Summable (fun n : ℕ ↦ 1/(n:ℝ)^(4/3:ℝ)) :=
    Real.summable_one_div_nat_rpow.mpr (by norm_num)
  apply Summable.of_nonneg_of_le _ _ (((summable_nat_add_iff 1).mpr hs).mul_left C)
  · intro j
    unfold harmonicW
    positivity
  intro j
  have hp : 0 < ((j+1:ℕ):ℝ) := by positivity
  have h : ((j+1:ℕ):ℝ)^(1/3:ℝ) ≤ scale (j+1) :=
    Real.rpow_le_rpow hp.le (by linarith) (by norm_num)
  simp only [harmonicW,w_scale,abs_div,abs_of_pos (scale_pos _)]
  rw [show (4/3:ℝ) = 1/3+1 by norm_num, Real.rpow_add hp,Real.rpow_one,
    div_div, mul_one_div]
  gcongr
  exact hb _

theorem V_le_one (t d : ℕ) : V (t+1) d ≤ 1 := by
  by_cases h : d ≤ t
  · exact V_upper _ _ h
  rw [V_vanish _ _ (by omega)]
  norm_num

theorem defect (t d : ℕ) (ht : 1 ≤ t) (hd : 1 ≤ d) :
    1-V (t+1) d ≤ 3*(d:ℝ)^2/(t:ℝ) := by
  have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hpos : (0:ℝ) < t := by linarith
  by_cases h : 3 ≤ t ∧ d ≤ t
  · have h₁ := (max_le_iff.mp (bounds t d h.1 h.2).1).1
    unfold lower₁ X2 at h₁
    apply (show 1 - V (t+1) d ≤ d*((d:ℝ)-1)/(3*t) by linarith).trans
    field_simp
    nlinarith
  have ht'' : (t:ℝ) ≤ 3 * d^2 := by
    by_cases ha : 3 ≤ t
    · have hd'' : (t:ℝ) ≤ d := by exact_mod_cast (show t ≤ d by omega)
      nlinarith
    have ha' : (t:ℝ) ≤ 2 := by exact_mod_cast (show t ≤ 2 by omega)
    nlinarith
  exact (sub_le_self 1 (V_nonneg _ _)).trans ((le_div_iff₀ hpos).mpr (by linarith))

def gap (j s : ℕ) : ℝ := V (j+2) (s+1) * w (j-s) - w (j+1)

theorem gap_le (j s : ℕ) :
    |gap j s| ≤ tv w (j+1)-tv w (j-s) + 3*((s+1:ℕ):ℝ)^2 * harmonicW j := by
  have hV := V_nonneg (j+2) (s+1)
  have h1 := V_le_one (j+1) (s+1)
  have h2 := defect (j+1) (s+1) (by omega) (by omega)
  unfold gap
  rw [show V (j+2) (s+1) * w (j-s) - w (j+1) =
    V (j+2) (s+1)*(w (j-s)-w (j+1))-(1-V (j+2) (s+1))*w (j+1) by ring]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg hV,abs_of_nonneg (sub_nonneg.mpr h1)]
  apply add_le_add
  · apply (mul_le_of_le_one_left (abs_nonneg _) h1).trans
    simpa using tv_distance w (j+1) (s+1)
  · unfold harmonicW
    rw [← mul_div_assoc,← div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_right h2 (abs_nonneg _)

def gapBudget : ℝ := ∑' j, jump w j + 3*(∑' j, harmonicW j)

theorem harmonic_nn (j : ℕ) : 0 ≤ harmonicW j := by unfold harmonicW; positivity

theorem gapBudget_nn : 0 ≤ gapBudget := by
  unfold gapBudget
  exact add_nonneg (tsum_nonneg fun _ ↦ abs_nonneg _)
    (mul_nonneg (by norm_num) (tsum_nonneg harmonic_nn))

theorem gap_sum (n s : ℕ) :
    ∑ j ∈ range n, |gap j s| ≤ gapBudget * ((s+1:ℕ):ℝ)^2 := by
  have ht : ∑ j ∈ range (n+s), (tv w (j+1)-tv w (j-s)) ≤
      ((s+1:ℕ):ℝ) * (∑' j, jump w j) := by
    have h := window_estimate w (n+s+1) (s+1) (by omega)
    rw [sum_range_succ'] at h
    simp only [Nat.add_sub_add_right,Nat.zero_sub,sub_self,add_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (w_variation.sum_le_tsum _ (fun _ _ ↦ abs_nonneg _)) (by positivity))
  apply (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_add_right n s))
    (fun _ _ _ ↦ abs_nonneg _)).trans
  apply (sum_le_sum (fun j _ ↦ gap_le j s)).trans
  rw [sum_add_distrib,←mul_sum]
  have hu := harmonic_summable.sum_le_tsum (range (n+s)) (fun j _ ↦ harmonic_nn j)
  unfold gapBudget
  rw [add_mul]
  apply add_le_add
  · apply ht.trans
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_left _ (tsum_nonneg fun _ ↦ abs_nonneg _)
    have hh : (1:ℝ) ≤ ((s+1:ℕ):ℝ) := by simp
    nlinarith
  · rw [mul_right_comm 3 (∑' j, harmonicW j) _]
    exact mul_le_mul_of_nonneg_left hu (by positivity)

end
end A261280

/-! # Cancellation in the complex renewal error -/

namespace A261280
noncomputable section
open Finset Filter Topology

theorem real_series (x : ℝ) :
    HasSum (fun s : ℕ ↦ x^(s+1)/((s+1).factorial:ℝ)) (Real.exp x-1) := by
  have h := (hasSum_nat_add_iff' 1).mpr (NormedSpace.expSeries_div_hasSum_exp x)
  simpa [Real.exp_eq_exp_ℝ] using h

theorem complex_series (x : ℂ) :
    HasSum (fun s : ℕ ↦ x^(s+1)/((s+1).factorial:ℂ)) (Complex.exp x-1) := by
  have h := (hasSum_nat_add_iff' 1).mpr (NormedSpace.expSeries_div_hasSum_exp x)
  simpa [Complex.exp_eq_exp_ℂ] using h

def residual (j : ℕ) (θ : ℝ) : ℂ :=
  (∑ s ∈ range (j+1), rho θ ^ (s+1) * (U (j+1) (s+1):ℂ) * w (j-s))
    - (Complex.exp (rho θ)-1)*(w (j+1):ℂ)

def residualTerm (j s : ℕ) (θ : ℝ) : ℂ :=
  ((rho θ)^(s+1)-1)/((s+1).factorial:ℂ) * (gap j s : ℂ)

theorem residual_series (j : ℕ) (θ : ℝ) :
    HasSum (fun s ↦ residualTerm j s θ) (residual j θ) := by
  let f := fun (x : ℂ) (s : ℕ) ↦ x^(s+1) * (U (j+1) (s+1):ℂ) * w (j-s)
  have h (x : ℂ) : HasSum (f x) (∑ s ∈ range (j+1), f x s) := by
    apply hasSum_sum_of_ne_finset_zero
    intro s hs
    have hs' := mt mem_range.mpr hs
    simp [f,U_zero (j+1) (s+1) (by omega)]
  have h₁ : ∑ s ∈ range (j+1), f 1 s = (Complex.exp 1 - 1)*(w (j+1):ℂ) := by
    simpa [f] using congrArg Complex.ofReal (w_eq j).symm
  have h₂ := ((h (rho θ)).sub (h 1)).sub
    (((complex_series (rho θ)).sub (complex_series 1)).mul_right (w (j+1):ℂ))
  rw [h₁,show (∑ s ∈ range (j+1), f (rho θ) s) - (Complex.exp 1 - 1)*(w (j+1):ℂ) -
      ((Complex.exp (rho θ)-1)-(Complex.exp 1-1))*(w (j+1):ℂ) = residual j θ by
    unfold residual f
    ring] at h₂
  apply h₂.congr_fun
  intro s
  unfold f residualTerm gap U
  push_cast
  rw [one_pow]
  ring

theorem norm_rho (θ : ℝ) : ‖rho θ‖^2 = 1 + θ^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp [rho]
  ring

theorem rho_pow (θ : ℝ) (ht : |θ| ≤ 1) (d : ℕ) :
    ‖rho θ ^ d - 1‖ ≤ 4^d * |θ| := by
  have hρ : ‖rho θ‖ ≤ 2 := by nlinarith [norm_rho θ,sq_abs θ,abs_nonneg θ]
  have hh : ‖rho θ - 1‖ = |θ| := by simp [rho]
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ',show rho θ * rho θ ^ d - 1 =
      rho θ*(rho θ^d-1)+(rho θ-1) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul,hh,pow_succ]
    have ht' : 1 ≤ (4:ℝ)^d := one_le_pow₀ (by norm_num)
    nlinarith only [mul_le_mul hρ ih (norm_nonneg _) (by norm_num),
      mul_le_mul_of_nonneg_right ht' (abs_nonneg θ),abs_nonneg θ]

end
end A261280

/-! # Uniform control of partial sums of residual norms -/
namespace A261280
noncomputable section
open Finset Filter Topology

theorem nat_le_pow (d : ℕ) : (d:ℝ) ≤ 2^d := by
  exact_mod_cast (Nat.lt_two_pow_self (n := d)).le

theorem real_series_bound (x : ℝ) (hx : 0 ≤ x) (m : ℕ) :
    ∑ s ∈ range m, x^(s+1)/((s+1).factorial:ℝ) ≤ Real.exp x-1 :=
  ((real_series x).summable.sum_le_tsum (range m) (fun _ _ ↦ by positivity)).trans_eq (real_series x).tsum_eq

theorem residual_column (n s : ℕ) (θ : ℝ) (ht : |θ| ≤ 1) :
    ∑ j ∈ range n, ‖residualTerm j s θ‖ ≤
      |θ| * gapBudget * (16^(s+1)/((s+1).factorial:ℝ)) := by
  simp only [residualTerm,norm_mul,norm_div,Complex.norm_natCast,Complex.norm_real,
    Real.norm_eq_abs,←mul_sum]
  have hg := gapBudget_nn
  apply (mul_le_mul (div_le_div_of_nonneg_right (rho_pow θ ht (s+1)) (by positivity))
    (gap_sum n s) (sum_nonneg (fun _ _ ↦ abs_nonneg _)) (by positivity)).trans
  calc
    _ ≤ 4^(s+1) * |θ| / ((s+1).factorial:ℝ) * (gapBudget * (2^(s+1))^2) := by
      gcongr
      exact nat_le_pow _
    _ = _ := by
      rw [← pow_mul, mul_comm (s+1) 2, pow_mul,show (16:ℝ) = 4*2^2 by norm_num,mul_pow]
      ring

def budgetC := gapBudget * (Real.exp 16 - 1)

theorem budgetC_nn : 0 ≤ budgetC :=
  mul_nonneg gapBudget_nn (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by norm_num)))

def resSum (n : ℕ) (θ : ℝ) := ∑ j ∈ range n, ‖residual j θ‖

theorem resSum_bound (n : ℕ) (θ : ℝ) (ht : |θ| ≤ 1) : resSum n θ ≤ |θ| * budgetC := by
  have htend : Tendsto (fun m : ℕ ↦ ∑ j ∈ range n, ‖∑ s ∈ range m, residualTerm j s θ‖)
      atTop (𝓝 (resSum n θ)) :=
    tendsto_finsetSum (range n) (fun j _ ↦ (residual_series j θ).tendsto_sum_nat.norm)
  apply le_of_tendsto htend
  filter_upwards with m
  apply (sum_le_sum (fun j _ ↦ norm_sum_le (range m) (fun s ↦ residualTerm j s θ))).trans
  rw [sum_comm]
  apply (sum_le_sum (fun s _ ↦ residual_column n s θ ht)).trans
  rw [←mul_sum,budgetC,←mul_assoc]
  exact mul_le_mul_of_nonneg_left (real_series_bound _ (by norm_num) m)
    (mul_nonneg (abs_nonneg _) gapBudget_nn)

theorem resSum_nn (n : ℕ) (θ : ℝ) : 0 ≤ resSum n θ :=
  sum_nonneg fun _ _ ↦ norm_nonneg _

theorem resSum_mono (θ : ℝ) : Monotone (fun n ↦ resSum n θ) := by
  intro i j h
  exact sum_le_sum_of_subset_of_nonneg (range_mono h) (fun _ _ _ ↦ norm_nonneg _)

theorem exp_gap (s : ℝ) : Real.exp s - 1 ≤ s * Real.exp s := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-s)) (Real.exp_pos s).le
  rw [←Real.exp_add,neg_add_cancel,Real.exp_zero] at h
  linarith

theorem growth (θ : ℝ) (ht : |θ| ≤ 1) :
    Real.exp ‖rho θ‖ - 1 ≤ (Real.exp 1-1) * Real.exp (9*θ^2) := by
  have hn : ‖rho θ‖ ≤ 1 + θ^2 := by
    nlinarith [norm_rho θ, sq_nonneg (θ^2)]
  have hs : θ^2 ≤ 1 := by nlinarith [sq_abs θ,abs_nonneg θ]
  have h₁ : Real.exp 1 * Real.exp (θ^2) ≤ 9 := by
    have he := Real.exp_one_lt_three
    have hh := Real.exp_le_exp.mpr hs
    nlinarith [Real.exp_pos 1]
  apply (sub_le_sub (Real.exp_le_exp.mpr hn) (le_refl (1:ℝ))).trans
  rw [Real.exp_add]
  have h₂ := mul_le_mul_of_nonneg_left (exp_gap (θ^2)) (Real.exp_pos 1).le
  have h₃ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (9*θ^2)) exp_pos.le
  nlinarith only [h₂,h₃,mul_le_mul_of_nonneg_right h₁ (sq_nonneg θ),
    mul_le_mul_of_nonneg_right Real.exp_one_gt_two.le (sq_nonneg θ)]

end
end A261280

/-! # Finite Gronwall estimate for the rescaled characteristic function -/
namespace A261280
noncomputable section
open Finset Filter Topology

def vErr (j : ℕ) (θ : ℝ) := v j θ - (w j:ℂ)

theorem vErr_step (j : ℕ) (θ : ℝ) :
    (Complex.exp (rho θ)-1)*vErr (j+1) θ =
      (∑ s ∈ range (j+1), rho θ ^ (s+1) * (U (j+1) (s+1):ℂ) * vErr (j-s) θ)
        + residual j θ := by
  simp only [vErr, residual,mul_sub,sum_sub_distrib,v_step]
  abel

theorem vErr_pass (j : ℕ) (θ C : ℝ) (ht : |θ| ≤ 1) (hc : 0 ≤ C)
    (h : ∀ k ≤ j, ‖vErr k θ‖ ≤ C) :
    ‖vErr (j+1) θ‖ ≤ Real.exp (9*θ^2)*C + ‖residual j θ‖ := by
  have hs :
      ‖∑ s ∈ range (j+1), rho θ ^ (s+1) * (U (j+1) (s+1):ℂ) * vErr (j-s) θ‖ ≤
        (Real.exp 1-1)*Real.exp (9*θ^2)*C := by
    apply (norm_sum_le _ _).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right
      ((real_series_bound _ (norm_nonneg _) (j+1)).trans (growth θ ht)) hc)
    rw [sum_mul]
    apply sum_le_sum
    intro s _
    simp only [norm_mul,norm_pow,Complex.norm_of_nonneg (U_ge _ _)]
    rw [←mul_one_div]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (U_le _ _) (by positivity))
      (h _ (Nat.sub_le j s)) (norm_nonneg _) (by positivity)
  apply le_of_mul_le_mul_left _ exp_pos
  apply (mul_le_mul_of_nonneg_right (rho_lower θ) (norm_nonneg _)).trans
  rw [←norm_mul,vErr_step,mul_add,←mul_assoc]
  apply (norm_add_le _ _).trans
  exact add_le_add hs (le_mul_of_one_le_left (norm_nonneg _) (by linarith [Real.exp_one_gt_two]))

theorem central_bound (n : ℕ) (θ : ℝ) (ht : |θ| ≤ 1) :
    ‖vErr n θ‖ ≤ Real.exp (9*θ^2*n) * resSum n θ := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [vErr,w_zero,v_zero,resSum]
    | j+1 =>
      have hc := resSum_nn j θ
      have h (k : ℕ) (hk : k ≤ j) :
          ‖vErr k θ‖ ≤ Real.exp (9*θ^2*j) * resSum j θ := by
        apply (ih k (by omega)).trans
        apply mul_le_mul _ (resSum_mono θ hk) (resSum_nn _ _) (by positivity)
        gcongr
      apply (vErr_pass j θ _ ht (by positivity) h).trans
      rw [←mul_assoc,←Real.exp_add,show 9*θ^2 + 9*θ^2*j = 9*θ^2*((j+1:ℕ):ℝ) by push_cast; ring]
      simp only [resSum,sum_range_succ,mul_add]
      exact add_le_add le_rfl (le_mul_of_one_le_left (norm_nonneg _)
        (Real.one_le_exp_iff.mpr (by positivity)))

theorem central (n : ℕ) (θ : ℝ) (ht : |θ| ≤ 1) :
    ‖v n θ - (w n:ℂ)‖ ≤ Real.exp (9*θ^2*n) * (|θ| * budgetC) :=
  (central_bound n θ ht).trans (mul_le_mul_of_nonneg_left (resSum_bound _ _ ht)
    (Real.exp_pos _).le)

end
end A261280

/-!
# A bound on the entire integration arc

The coefficient of a unit jump is one. Hence we can control previous real
values by a geometric sequence, without dividing by any of the real values.
-/
namespace A261280
noncomputable section
open Finset

theorem w_nn (n : ℕ) : 0 ≤ w n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => rw [w_zero]; norm_num
    | t+1 =>
      apply nonneg_of_mul_nonneg_right _ exp_pos
      rw [w_eq]
      exact sum_nonneg (fun s _ ↦ mul_nonneg (U_ge _ _) (ih _ (by omega)))

theorem U_unit (t : ℕ) : U (t+1) 1 = 1 := by
  by_cases h : 3 ≤ t+1
  · have hb := (max_le_iff.mp (bounds (t+1) 1 h (by omega)).1).1
    have hb' : 1 ≤ V (t+1+1) 1 := by simpa [lower₁,X2] using hb
    simpa [U] using le_antisymm (V_le_one (t+1) 1) hb'
  have ht : t ≤ 1 := by omega
  interval_cases t <;> norm_num [U,V,B,Nat.stirlingSecond,Nat.factorial]

theorem w_backward (j : ℕ) : w j ≤ 2 * w (j+1) := by
  have h := single_le_sum (f := fun s ↦ U (j+1) (s+1)*w (j-s))
    (fun _ _ ↦ mul_nonneg (U_ge _ _) (w_nn _)) (mem_range.mpr (Nat.zero_lt_succ j))
  rw [←w_eq] at h
  simp only [zero_add,U_unit,one_mul,Nat.sub_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by linarith [Real.exp_one_lt_three]) (w_nn _))

theorem w_shift (j d : ℕ) : w (j-d) ≤ 2^d * w j := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ',mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_left ih (by norm_num))
    by_cases h : d < j
    · simpa only [show j-(d+1)+1 = j-d by omega] using w_backward (j-(d+1))
    rw [Nat.sub_eq_zero_of_le (by omega : j ≤ d+1),Nat.sub_eq_zero_of_le (by omega : j ≤ d),w_zero]
    norm_num

theorem phase_re (θ : ℝ) : (phase θ).re = Real.cos θ := by simp [phase,Complex.exp_re]
theorem phase_im (θ : ℝ) : (phase θ).im = Real.sin θ := by simp [phase,Complex.exp_im]

theorem den_sq (θ : ℝ) : ‖E - phase θ‖^2 =
    (Real.exp 1-1)^2 + 2*Real.exp 1*(1-Real.cos θ) := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp only [E,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,phase_re,phase_im]
  nlinarith only [Real.sin_sq_add_cos_sq θ]

theorem cos_gap (θ : ℝ) (ht : |θ| ≤ Real.pi) : θ^2/8 ≤ 1-Real.cos θ := by
  have hh := Real.mul_abs_le_abs_sin (x := θ/2) (by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith)
  have hπ : 1/2 ≤ 2/Real.pi := (le_div_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_lt_four])
  have h := (mul_le_mul_of_nonneg_right hπ (abs_nonneg (θ/2))).trans hh
  have hs := pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow,sq_abs,sq_abs,Real.sin_sq_eq_half_sub, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hs
  linarith

theorem den_lower (θ : ℝ) (ht : |θ| ≤ Real.pi) :
    Real.exp 1-1+θ^2/16 ≤ ‖E-phase θ‖ := by
  have hu : ‖E-phase θ‖ ≤ Real.exp 1 + 1 := by
    simpa [norm_E,phase_norm] using norm_sub_le (E) (phase θ)
  have h := cos_gap θ ht
  have hd : θ^2/2 ≤ ‖E-phase θ‖^2-(Real.exp 1-1)^2 := by
    rw [den_sq]
    nlinarith only [mul_le_mul_of_nonneg_left h (Real.exp_pos 1).le,
      mul_le_mul_of_nonneg_right Real.exp_one_gt_two.le (sq_nonneg θ)]
  by_contra! he
  have hh : ‖E-phase θ‖ + (Real.exp 1-1) ≤ 6 := by linarith [Real.exp_one_lt_three]
  have hp : 0 < ‖E-phase θ‖ + (Real.exp 1-1) :=
    add_pos_of_nonneg_of_pos (norm_nonneg _) exp_pos
  nlinarith only [hd,mul_lt_mul_of_pos_right he hp,
    mul_le_mul_of_nonneg_left hh (sq_nonneg θ),sq_nonneg θ]

def eta : ℝ := 1/(16*Real.exp 12)
theorem eta_pos : 0 < eta := by unfold eta; positivity

theorem eta_le (θ : ℝ) (ht : |θ| ≤ Real.pi) : eta*θ^2 ≤ 1 := by
  have hs : θ^2 ≤ 16 := by nlinarith [Real.pi_lt_four,sq_abs θ,abs_nonneg θ]
  unfold eta
  rw [one_div,inv_mul_le_iff₀ (by positivity)]
  linarith [Real.one_le_exp_iff.mpr (by norm_num : (0:ℝ) ≤ 12)]

end
end A261280

/-! # Gaussian decay uniformly in the number of rows -/

namespace A261280
noncomputable section
open Finset

theorem jump_penalty (j d : ℕ) (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    Real.exp (a*d) * (U j d * w (j-d)) ≤
      U j d*w (j-d) + a*w j * (12^d/(d.factorial:ℝ)) := by
  have h : Real.exp (a*d) ≤ 3^d := by
    apply (Real.exp_le_exp.mpr (show a*d ≤ (d:ℝ)*1 by
      rw [mul_comm]
      gcongr)).trans
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le d
  have h₂ : Real.exp (a*d)-1 ≤ a*2^d*3^d :=
    (exp_gap _).trans (mul_le_mul (mul_le_mul_of_nonneg_left (nat_le_pow _) ha) h
      (Real.exp_pos _).le (by positivity))
  have h₃ := mul_le_mul (U_le j d) (w_shift j d) (w_nn _) (by positivity)
  rw [←sub_le_iff_le_add',←sub_one_mul] 
  have h₄ := mul_le_mul h₂ h₃ (mul_nonneg (U_ge _ _) (w_nn _)) (by positivity)
  rw [show (12:ℝ)=2*3*2 by norm_num,mul_pow,mul_pow]
  apply h₄.trans_eq
  ring

theorem tilted_row (j : ℕ) (θ : ℝ) (ht : |θ| ≤ Real.pi) :
    ∑ s ∈ range (j+1), Real.exp (eta*θ^2*((s+1:ℕ):ℝ)) *
      (U (j+1) (s+1) * w (j-s)) ≤ ‖E-phase θ‖*w (j+1) := by
  have ha := mul_nonneg eta_pos.le (sq_nonneg θ)
  apply (sum_le_sum (fun s _ ↦
    show _ ≤ U (j+1) (s+1)*w (j-s)+eta*θ^2*w (j+1)*(12^(s+1)/((s+1).factorial:ℝ))
    from by simpa only [Nat.add_sub_add_right] using
      jump_penalty (j+1) (s+1) _ ha (eta_le θ ht))).trans
  rw [sum_add_distrib,←w_eq,←mul_sum]
  have h := (real_series_bound 12 (by norm_num) (j+1)).trans (sub_le_self _ (by norm_num))
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left h (mul_nonneg ha (w_nn _)))).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (den_lower θ ht) (w_nn _))
  unfold eta
  field_simp
  exact le_rfl

theorem gaussian (n : ℕ) (θ : ℝ) (ht : |θ| ≤ Real.pi) :
    Real.exp (eta*θ^2*n) * ‖W n (phase θ)‖ ≤ w n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [W_zero _ (phase_norm θ).le,w_zero]
    | j+1 =>
      apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr (E_ne_z (phase_norm θ).le))
      rw [mul_left_comm,←norm_mul,W_step _ _ (phase_norm θ).le,norm_mul,phase_norm,one_mul]
      apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.exp_pos _).le).trans
      apply le_trans _ (tilted_row j θ ht)
      rw [mul_sum]
      apply sum_le_sum
      intro s hs
      have hs' := mem_range.mp hs
      have ha : eta*θ^2*((j+1:ℕ):ℝ) = eta*θ^2*((s+1:ℕ):ℝ)+eta*θ^2*((j-s:ℕ):ℝ) := by
        rw [←mul_add,←Nat.cast_add,show s+1+(j-s)=j+1 by omega]
      rw [norm_mul,Complex.norm_of_nonneg (U_ge _ _),ha,Real.exp_add,mul_assoc,
        mul_left_comm (Real.exp (eta*θ^2*((j-s:ℕ):ℝ)))]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (ih (j-s) (by omega)) (U_ge _ _)) (Real.exp_pos _).le

end
end A261280

/-! # The phase limit at the central scale -/
namespace A261280
noncomputable section
open Finset Filter Topology

def angle (n : ℕ) (x : ℝ) := x / Real.sqrt n
def wave (θ : ℝ) := rho θ * phase θ

theorem angle_sq (n : ℕ) (hn : 0 < n) (x : ℝ) :
    (n:ℝ)*angle n x ^ 2 = x^2 := by
  have hp : (0:ℝ) < n := by positivity
  rw [angle,div_pow,Real.sq_sqrt hp.le,mul_div_cancel₀ _ hp.ne']

theorem angle_limit (x : ℝ) : Tendsto (fun n ↦ angle n x) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

theorem angle_small (x : ℝ) : ∀ᶠ n in atTop, |angle n x| ≤ 1 :=
  ((angle_limit x).abs.eventually (ge_mem_nhds (by simp)))

theorem wave_est (θ : ℝ) (h : |θ| ≤ 1) :
    ‖wave θ - 1 - (θ:ℂ)^2/2‖ ≤ 2*|θ|^3 := by
  let u : ℂ := (θ:ℂ)*Complex.I
  have hu : ‖u‖ = |θ| := by simp [u]
  have hs : u^2 = -(θ:ℂ)^2 := by simp [u,mul_pow]
  have h₂ := Complex.norm_exp_sub_one_sub_id_le (hu.le.trans h)
  have h₃ := Complex.exp_bound (hu.le.trans h) (by decide : 0 < 3)
  norm_num [sum_range_succ,Nat.factorial] at h₃
  have he : wave θ - 1 - (θ:ℂ)^2/2 =
      (Complex.exp u - (1+u+u^2/2)) - u*(Complex.exp u-1-u) := by
    change (1-u)*Complex.exp u - 1 - (θ:ℂ)^2/2 = _
    linear_combination (-1/2)*hs
  rw [he]
  apply (norm_sub_le _ _).trans
  rw [norm_mul]
  rw [← hu]
  nlinarith only [h₃,mul_le_mul_of_nonneg_left h₂ (norm_nonneg u),
    show 0 ≤ ‖u‖ ^ 3 by positivity]

theorem wave_limit (x : ℝ) :
    Tendsto (fun n ↦ wave (angle n x)^n) atTop (𝓝 (Complex.exp ((x:ℂ)^2/2))) := by
  have h : Tendsto (fun n : ℕ ↦ (n:ℂ)*(wave (angle n x)-1)) atTop (𝓝 ((x:ℂ)^2/2)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hz : Tendsto (fun n ↦ 2*x^2*|angle n x|) atTop (𝓝 0) := by
      simpa using (angle_limit x).abs.const_mul (2*x^2)
    apply squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) _ hz
    filter_upwards [eventually_gt_atTop 0,angle_small x] with n hn ha
    have hs : (n:ℂ)*(angle n x:ℂ)^2 = (x:ℂ)^2 := by exact_mod_cast angle_sq n hn x
    rw [←hs,mul_div_assoc,←mul_sub,norm_mul,Complex.norm_natCast]
    apply (mul_le_mul_of_nonneg_left (wave_est _ ha) (Nat.cast_nonneg n)).trans
    rw [← angle_sq n hn x, ← sq_abs (angle n x)]
    exact le_of_eq (by ring)
  simpa only [add_sub_cancel] using Complex.tendsto_one_add_pow_exp_of_tendsto h

theorem rho_limit (x : ℝ) : Tendsto (fun n ↦ rho (angle n x)) atTop (𝓝 1) := by
  have h := (Complex.continuous_ofReal.tendsto _).comp (angle_limit x)
  simpa [rho,Function.comp_def] using (h.mul_const Complex.I).const_sub 1

theorem phase_limit (x : ℝ) : Tendsto (fun n ↦ phase (angle n x)) atTop (𝓝 1) := by
  have h := (Complex.continuous_ofReal.tendsto _).comp (angle_limit x)
  simpa [phase,Function.comp_def] using (h.mul_const Complex.I).cexp

end
end A261280

/-! # Passage to the central limit along the diagonal -/
namespace A261280
noncomputable section
open Filter Topology

def scaling (n : ℕ) := (n:ℝ)^(1/3:ℝ)

theorem scaling_nn (n : ℕ) : 0 ≤ scaling n := by unfold scaling; positivity

theorem scale_w_limit (L : ℝ) (hL : Tendsto (Y realW) atTop (𝓝 L)) :
    Tendsto (fun n ↦ scaling n * w (n-1)) atTop (𝓝 L) := by
  have h := (shifted_limit_iff _ L).mpr hL
  have h₁ : Tendsto (fun n : ℕ ↦ 1-(1/2:ℝ)/n) atTop (𝓝 1) := by
    have h₀ : Tendsto (fun n : ℕ ↦ (1/2:ℝ)/n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using h₀.const_sub 1
  have h₂ : Tendsto (fun n : ℕ ↦ (1-(1/2:ℝ)/n)^(1/3:ℝ)) atTop (𝓝 1) := by
    simpa using h₁.rpow_const (p := 1/3) (Or.inr (by norm_num))
  have h₃ := h.div h₂ (by norm_num : (1:ℝ) ≠ 0)
  rw [div_one] at h₃
  apply h₃.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hp : (1:ℝ) ≤ n := by exact_mod_cast hn
  have ht : 0 < 1-(1/2:ℝ)/n := sub_pos.mpr ((div_lt_iff₀ (by linarith : (0:ℝ)<n)).mpr (by linarith))
  rw [Pi.div_apply]
  rw [w,Nat.sub_add_cancel hn,scaling,show (n:ℝ)-1/2 = n*(1-(1/2:ℝ)/n) by field_simp,
    Real.mul_rpow (Nat.cast_nonneg _) ht.le]
  rw [mul_right_comm,mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos ht _).ne']

theorem scaling_angle_limit (x : ℝ) :
    Tendsto (fun n ↦ scaling n * |angle n x|) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ ↦ (n:ℝ)^(-(1/6:ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/6)).comp tendsto_natCast_atTop_atTop
  have h' := h.mul_const |x|
  rw [zero_mul] at h'
  apply h'.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [scaling,angle,abs_div,abs_of_nonneg (Real.sqrt_nonneg _),Real.sqrt_eq_rpow,
    show -(1/6:ℝ) = 1/3-1/2 by ring,Real.rpow_sub (by positivity)]
  ring

theorem theta_times (x : ℝ) (n : ℕ) (hn : 0 < n) :
    9 * angle n x ^ 2 * ((n-1:ℕ):ℝ) ≤ 9*x^2 := by
  calc
    _ ≤ 9 * angle n x ^ 2 * (n:ℝ) := by gcongr; omega
    _ = _ := by rw [←angle_sq n hn x]; ring

theorem scaled_v_limit (x L : ℝ) (hL : Tendsto (Y realW) atTop (𝓝 L)) :
    Tendsto (fun n ↦ (scaling n:ℂ) * v (n-1) (angle n x)) atTop (𝓝 (L:ℂ)) := by
  have h₁ : Tendsto (fun n ↦ (scaling n:ℂ) * (w (n-1):ℂ)) atTop (𝓝 (L:ℂ)) := by
    simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto L).comp (scale_w_limit _ hL)
  have h₂ : Tendsto (fun n ↦ (scaling n:ℂ) * (v (n-1) (angle n x) - (w (n-1):ℂ)))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have ht := (scaling_angle_limit x).mul_const (Real.exp (9*x^2)*budgetC)
    rw [zero_mul] at ht
    apply squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) _ ht
    filter_upwards [eventually_gt_atTop 0,angle_small x] with n hn ha
    rw [norm_mul,Complex.norm_of_nonneg (scaling_nn n)]
    apply (mul_le_mul_of_nonneg_left (central _ _ ha) (scaling_nn _)).trans
    have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (theta_times x n hn)) (mul_nonneg (abs_nonneg (angle n x)) budgetC_nn)) (scaling_nn n)
    apply hh.trans_eq
    ring
  simpa only [mul_sub,sub_add_cancel,zero_add] using h₂.add h₁

end
end A261280

/-! # The exact rescaled Fourier integrand and its pointwise limit -/
namespace A261280
noncomputable section
open Filter Topology

def lead := 1 - Real.exp (-1)

theorem lead_pos : 0 < lead :=
  sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))

theorem lead_eq : (lead:ℂ) = 1 - 1/E := by
  rw [lead,E,Real.exp_neg]
  simp

theorem lead_lower (θ : ℝ) : lead ≤ ‖1 - phase θ / E‖ := by
  simpa [lead,Real.exp_neg,phase_norm,norm_div,norm_E] using norm_sub_norm_le (1:ℂ) (phase θ/E)

theorem den_ne (θ : ℝ) : 1 - phase θ / E ≠ 0 :=
  norm_pos_iff.mp (lead_pos.trans_le (lead_lower θ))

def raw (n : ℕ) (θ : ℝ) := resolvent n (phase θ) / phase θ ^ (n+1)
def integrand (n : ℕ) (x : ℝ) := (scaling n:ℂ) / B n * raw n (angle n x)
def profile (L x : ℝ) : ℂ := (L:ℂ) / lead * (Real.exp (-(1/2)*x^2):ℂ)

theorem integrand_continuous (n : ℕ) : Continuous (integrand n) := by
  have hf : Continuous (fun x ↦ phase (angle n x)) := by
    unfold phase angle
    fun_prop
  have hr := (res_diff n).continuousOn.comp_continuous hf
    (fun x ↦ by simp [Metric.mem_closedBall,phase_norm])
  exact continuous_const.mul (hr.div (hf.pow _) (fun _ ↦ pow_ne_zero _ (phase_ne _)))

theorem integrand_W (n : ℕ) (hn : 0 < n) (x : ℝ) :
    integrand n x = (scaling n:ℂ)*W (n-1) (phase (angle n x)) /
      (phase (angle n x) ^ (n+1) * (1 - phase (angle n x)/E)) := by
  rw [integrand,raw,W,Nat.sub_add_cancel hn]
  have h := den_ne (angle n x)
  rw [div_mul_eq_div_div]
  field_simp [phase_ne, Complex.ofReal_ne_zero.mpr (B_pos n).ne']

theorem rho_ne (θ : ℝ) : rho θ ≠ 0 := by
  intro h
  have hh := norm_rho θ
  rw [h,norm_zero] at hh
  nlinarith

theorem integrand_v (n : ℕ) (hn : 0 < n) (x : ℝ) :
    integrand n x = (scaling n:ℂ) * v (n-1) (angle n x) * rho (angle n x) /
      (wave (angle n x)^n * phase (angle n x) * (1 - phase (angle n x)/E)) := by
  rw [integrand_W n hn x, v, wave, mul_pow,pow_succ]
  generalize angle n x = θ
  rw [show (scaling n:ℂ) * (rho θ ^ (n-1) * W (n-1) (phase θ)) * rho θ =
      rho θ ^ n * ((scaling n:ℂ)*W (n-1) (phase θ)) by
    have hp : rho θ^(n-1)*rho θ = rho θ^n := by rw [←pow_succ,Nat.sub_add_cancel hn]
    rw [← hp]
    ring]
  rw [mul_assoc (rho θ^n),mul_assoc (rho θ^n),mul_div_mul_left _ _ (pow_ne_zero n (rho_ne θ))]

theorem integrand_limit (x L : ℝ) (hL : Tendsto (Y realW) atTop (𝓝 L)) :
    Tendsto (fun n ↦ integrand n x) atTop (𝓝 (profile L x)) := by
  have hd : 1 - 1 / E ≠ 0 := by
    rw [←lead_eq]
    exact Complex.ofReal_ne_zero.mpr lead_pos.ne'
  have h := ((scaled_v_limit x L hL).mul (rho_limit x)).div
    (((wave_limit x).mul (phase_limit x)).mul (((phase_limit x).div_const E).const_sub 1))
    (mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) one_ne_zero) hd)
  have hh : (L:ℂ)*1/(Complex.exp ((x:ℂ)^2/2)*1*(1-1/E)) = profile L x := by
    rw [profile,lead_eq,show -(1/2:ℝ)*x^2 = -(x^2/2) by ring,Real.exp_neg]
    push_cast
    simp only [mul_one, div_eq_mul_inv, mul_inv_rev, mul_assoc]
  rw [hh] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (integrand_v n hn x).symm

end
end A261280

/-! # Gaussian domination on the expanding Fourier window -/
namespace A261280
noncomputable section
open Filter Topology MeasureTheory Set Real

def arc (n : ℕ) := Ioc (-π * Real.sqrt n) (π * Real.sqrt n)
def cut (n : ℕ) := (arc n).indicator (integrand n)

theorem in_arc (n : ℕ) (hn : 0 < n) (x : ℝ) :
    x ∈ arc n ↔ -π < angle n x ∧ angle n x ≤ π := by
  have hp : 0 < Real.sqrt n := by positivity
  rw [arc,mem_Ioc,angle,lt_div_iff₀ hp,div_le_iff₀ hp]

theorem cut_limit (x L : ℝ) (hL : Tendsto (Y realW) atTop (𝓝 L)) :
    Tendsto (fun n ↦ cut n x) atTop (𝓝 (profile L x)) := by
  apply (integrand_limit x L hL).congr'
  have hs : ∀ᶠ n in atTop, |angle n x| < π :=
    (angle_limit x).abs.eventually (gt_mem_nhds (by simpa using pi_pos))
  filter_upwards [eventually_gt_atTop 0,hs] with n hn ht
  have h := abs_lt.mp ht
  exact (indicator_of_mem ((in_arc n hn x).mpr ⟨h.1,h.2.le⟩) _).symm

theorem exp_lower (n : ℕ) (hn : 2 ≤ n) (x : ℝ) :
    eta / 2 * x^2 ≤ eta * angle n x^2 * ((n-1:ℕ):ℝ) := by
  have hp : (2:ℝ) ≤ n := by exact_mod_cast hn
  have ha : (n:ℝ)/2 ≤ ((n-1:ℕ):ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one]
    linarith
  apply le_trans _ (mul_le_mul_of_nonneg_left ha (mul_nonneg eta_pos.le (sq_nonneg _)))
  rw [←angle_sq n (by omega) x]
  exact le_of_eq (by ring)

theorem cut_bound (n : ℕ) (hn : 2 ≤ n) (C : ℝ) (hc : 0 ≤ C)
    (hs : scaling n * w (n-1) ≤ C) (x : ℝ) :
    ‖cut n x‖ ≤ C / lead * Real.exp (-(eta/2)*x^2) := by
  have hlead := lead_pos
  by_cases hx : x ∈ arc n
  · have hh := (in_arc n (by omega) x).mp hx
    have ht : |angle n x| ≤ π := abs_le.mpr ⟨hh.1.le,hh.2⟩
    have hg := gaussian (n-1) _ ht
    have h₀ := (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (exp_lower n hn x))
      (norm_nonneg _)).trans hg
    have h₁ := (mul_le_mul_of_nonneg_left h₀ (scaling_nn n)).trans hs
    rw [cut,indicator_of_mem hx,integrand_W n (by omega),norm_div,norm_mul,norm_mul,
      norm_pow,phase_norm,one_pow,one_mul,Complex.norm_of_nonneg (scaling_nn n)]
    apply (div_le_div_of_nonneg_left (mul_nonneg (scaling_nn n) (norm_nonneg _))
      lead_pos (lead_lower _)).trans
    rw [neg_mul,Real.exp_neg,←div_eq_mul_inv,div_le_div_iff₀ (by exact hlead) (Real.exp_pos _)]
    rw [div_mul_cancel₀ _ hlead.ne']
    rwa [mul_comm _ (Real.exp _),mul_left_comm]
  · rw [cut,indicator_of_notMem hx,norm_zero]
    positivity

theorem dominated_limit (L : ℝ) (hL : Tendsto (Y realW) atTop (𝓝 L)) (hp : 0 < L) :
    Tendsto (fun n ↦ ∫ x, cut n x) atTop (𝓝 (∫ x, profile L x)) := by
  apply tendsto_integral_filter_of_dominated_convergence
    (fun x ↦ (L+1) / lead * Real.exp (-(eta/2)*x^2))
  · exact Eventually.of_forall (fun n ↦
      (integrand_continuous n).aestronglyMeasurable.indicator measurableSet_Ioc)
  · have hs := (scale_w_limit L hL).eventually (ge_mem_nhds (show L < L+1 by linarith))
    filter_upwards [eventually_ge_atTop 2,hs] with n hn hc
    exact ae_of_all _ (cut_bound n hn (L+1) (by positivity) hc)
  · exact (integrable_exp_neg_mul_sq (div_pos eta_pos (by norm_num))).const_mul _
  · exact ae_of_all _ (fun x ↦ cut_limit x _ hL)

theorem integral_limit (L : ℝ) (hL : Tendsto (Y realW) atTop (𝓝 L)) (hp : 0 < L) :
    Tendsto (fun n ↦ ∫ x, cut n x) atTop (𝓝 ((L:ℂ) / lead * Real.sqrt (2*π))) := by
  have h := dominated_limit L hL hp
  unfold profile at h
  rw [integral_const_mul,integral_complex_ofReal,integral_gaussian,
    show π/(1/2) = 2*π by ring] at h
  exact h

end
end A261280

/-! # Exact extraction of the required diagonal coefficient -/
namespace A261280
noncomputable section
open Filter Topology MeasureTheory Real

def diagonal (n : ℕ) :=
  ((Matrix.of fun i j : Fin (n+2) ↦ Nat.stirlingSecond i.val j.val) ^ (n+1))
    (Fin.castSucc (Fin.last n)) ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩

def statistic (n : ℕ) : ℝ :=
  (n : ℝ)^(5/6 : ℝ) * Real.exp (-((n : ℝ)+1)) * (diagonal n:ℝ) / B n

theorem circle_raw (n : ℕ) :
    coeff n (n+1) = ((2*π:ℝ):ℂ)⁻¹ * ∫ θ in -π..π, raw n θ := by
  rw [coeff,Real.circleAverage_eq_integral_add (-π),Complex.real_smul,Complex.ofReal_inv]
  simp only [circleMap_zero,Complex.ofReal_one,one_mul]
  change _ * (∫ θ in (0:ℝ)..2*π, raw n (θ + -π)) = _
  rw [intervalIntegral.integral_comp_add_right (raw n),zero_add,
    show 2*π + -π = π by ring]

theorem integral_cut (n : ℕ) (hn : 0 < n) :
    (∫ x, cut n x) =
      (scaling n:ℂ)/B n * ((Real.sqrt n:ℂ) * ∫ θ in -π..π, raw n θ) := by
  have hp : 0 < Real.sqrt n := by positivity
  have hh : -π*Real.sqrt n ≤ π*Real.sqrt n := by
    exact mul_le_mul_of_nonneg_right (by linarith [pi_pos]) hp.le
  rw [cut,arc,integral_indicator measurableSet_Ioc,←intervalIntegral.integral_of_le hh]
  unfold integrand angle
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_div (raw n) hp.ne',mul_div_cancel_right₀ _ hp.ne',
    mul_div_cancel_right₀ _ hp.ne',Complex.real_smul]

theorem coeff_diagonal (n : ℕ) :
    coeff n (n+1) = (Real.exp (-((n:ℝ)+1)) : ℂ) * (diagonal n:ℂ) := by
  have h := coeff_matrix n (n+1) (Fin.castSucc (Fin.last n))
  change coeff n (n+1) = (diagonal n:ℂ)/E^(n+1) at h
  rw [h,Real.exp_neg,show (n:ℝ)+1 = ((n+1:ℕ):ℝ)*1 by push_cast; ring,
    Real.exp_nat_mul,E]
  push_cast
  ring

theorem normalized_integral (n : ℕ) (hn : 0 < n) :
    ((2*π:ℝ):ℂ)⁻¹ * (∫ x, cut n x) = (statistic n : ℂ) := by
  have hs : (n:ℝ)^(5/6:ℝ) = scaling n * Real.sqrt n := by
    rw [scaling,Real.sqrt_eq_rpow,← Real.rpow_add (by positivity : (0:ℝ) < n),
      show (1/3:ℝ)+1/2 = 5/6 by ring]
  rw [integral_cut n hn,statistic,hs]
  rw [Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_mul,
    mul_assoc _ (Real.exp (-((n:ℝ)+1)) : ℂ),Complex.ofReal_natCast,←coeff_diagonal,circle_raw]
  push_cast
  ring

theorem local_limit : LocalLimit := by
  intro L hL hp
  have h := (integral_limit L hL hp).const_mul ((2*π:ℝ):ℂ)⁻¹
  have hs : ((2*π:ℝ):ℂ)⁻¹ * ((L:ℂ) / lead * Real.sqrt (2*π)) =
      ((L / (lead * Real.sqrt (2*π)) : ℝ) : ℂ) := by
    have hh : 0 < Real.sqrt (2*π) := by positivity
    have hc : 0 < 2*π := by positivity
    norm_cast
    field_simp [lead_pos]
    rw [Real.sq_sqrt hc.le]
  rw [hs] at h
  have ht := (Complex.continuous_re.tendsto _).comp h
  rw [Complex.ofReal_re] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply,normalized_integral n hn,Complex.ofReal_re]
  rfl

theorem solved : type_of% @OMA.S_oeis_a261280.main := target_of_local local_limit

end
end A261280

theorem oma_root_main_oeis_a261280 : type_of% @OMA.S_oeis_a261280.main := A261280.solved

namespace A261280
open Filter Topology
open OMA.R_oeis_a261280_R2_rootcopy

/-- The third hypothesis of the reduction, discharged exactly as inside the root's `reduce_target`, with its
two inputs instantiated by the root's own `window realW_spec` and `local_limit`. -/
theorem r68_H3_complete : OMA.R_oeis_a261280_R2_rootcopy.H3 := by
  intro w L h₀ h₁ hr ht
  have hs : Recurrence w := ⟨h₀,h₁,hr⟩
  have h := realW_unique hs
  subst w
  have he := (shifted_limit_iff _ _).mp ht
  apply local_limit L he
  have hb := (enclosure realW_spec (window realW_spec) he).1
  by_contra! hL
  have hu := mul_nonpos_of_nonneg_of_nonpos
    (le_trans (by norm_num : (0 : ℝ) ≤ 10.779149) factor_bounds.1) hL
  linarith

end A261280

theorem OMA.solution : OMA.R_oeis_a261280_R2.H3 := A261280.r68_H3_complete
