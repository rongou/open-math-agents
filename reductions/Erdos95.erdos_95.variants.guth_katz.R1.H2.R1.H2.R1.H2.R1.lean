import OMAReductions.R_Erdos95_erdos_95_variants_guth_katz_R1_H2_R1_H2_R1

/-
# Irreducible components of the nonplanar surface incidence bound

At a point incident to at least k lines, either some factor contains
max(3, ceil(k/2)) of the lines, or at least k/3 incident lines meet a factor
through the point transversely. Univariate root counting charges each
transverse line at most the degree of that factor. Taking at least three
lines in the first branch keeps doubly ruled quadrics from being charged
for their two-line intersections. Ordered pairs of lines also settle every
component with at most its available pair budget. The remaining estimates
separate degree at most two from higher-degree irreducible components.
-/

open Finset

namespace GKComponentAccounting

open scoped Classical in
/-- A family of surfaces of total degree at most D. At a rich point, either one
surface contains many of the lines, or many lines are transverse to some surface. -/
theorem rich_points_of_component_bounds {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (F : Finset ι) (Z : ι → Set α) (deg : ι → ℕ)
    (S : Finset α) (L : Finset (Set α)) (k D population C : ℕ) (hk : 3 ≤ k)
    (hsize : L.card ≤ population) (hdegree : (∑ f ∈ F, deg f) ≤ D)
    (hcover : ∀ x ∈ S, ∃ f ∈ F, x ∈ Z f)
    (hrich : ∀ x ∈ S, k ≤ (L.filter (fun l => x ∈ l)).card)
    (hcross : ∀ f ∈ F, ∀ l ∈ L, ¬ l ⊆ Z f →
      (S.filter (fun x => x ∈ l ∧ x ∈ Z f)).card ≤ deg f)
    (hcomponent : ∀ f ∈ F,
      (max 3 ((k+1)/2)) * (S.filter (fun x =>
        max 3 ((k+1)/2) ≤ (L.filter (fun l => l ⊆ Z f ∧ x ∈ l)).card)).card ≤
      C * deg f * population) :
    k * S.card ≤ (2*C+3) * D * population := by
  classical
  let s := max 3 ((k+1)/2)
  let A (f : ι) := L.filter (fun l => l ⊆ Z f)
  let W (f : ι) := L.filter (fun l => ¬ l ⊆ Z f)
  let good (f : ι) := S.filter (fun x => s ≤ ((A f).filter (fun l => x ∈ l)).card)
  let G := F.biUnion good
  let B := S \ G
  let transverse (f : ι) (x : α) :=
    ((W f).filter (fun l => x ∈ l ∧ x ∈ Z f)).card
  have hks : k ≤ 2*s := by dsimp [s]; omega
  have hGsub : G ⊆ S := by
    intro x hx
    obtain ⟨f, _, hf⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp hf).1
  have good_bound : k * G.card ≤ 2*C*D*population := by
    calc
      k * G.card ≤ k * (∑ f ∈ F, (good f).card) :=
        Nat.mul_le_mul_left k card_biUnion_le
      _ = ∑ f ∈ F, k * (good f).card := by rw [mul_sum]
      _ ≤ ∑ f ∈ F, (2*C*deg f*population) := by
        apply sum_le_sum
        intro f hf
        calc
          k * (good f).card ≤ (2*s) * (good f).card := Nat.mul_le_mul_right _ hks
          _ = 2 * (s * (good f).card) := by ring
          _ ≤ 2 * (C * deg f * population) := by
            apply Nat.mul_le_mul_left
            simpa only [s, good, A, filter_filter] using hcomponent f hf
          _ = _ := by ring
      _ = (2*C)*(∑ f ∈ F, deg f)*population := by simp only [mul_sum, sum_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hdegree)
  have mixed_bound (x : α) (hx : x ∈ B) :
      k ≤ 3 * (∑ f ∈ F, transverse f x) := by
    obtain ⟨hxS, hxG⟩ := mem_sdiff.mp hx
    obtain ⟨f, hf, hxZ⟩ := hcover x hxS
    have hsmall : ((A f).filter (fun l => x ∈ l)).card < s := by
      by_contra! he
      exact hxG (mem_biUnion.mpr ⟨f, hf, mem_filter.mpr ⟨hxS, he⟩⟩)
    have hsplit : (A f).filter (fun l => x ∈ l) ∪
        (W f).filter (fun l => x ∈ l ∧ x ∈ Z f) = L.filter (fun l => x ∈ l) := by
      ext l
      simp only [A, W, mem_union, mem_filter, hxZ, and_true]
      tauto
    have hbudget : k ≤ ((A f).filter (fun l => x ∈ l)).card + transverse f x := by
      have hh := hrich x hxS
      rw [← hsplit] at hh
      exact hh.trans (card_union_le _ _)
    have ht : k ≤ 3 * transverse f x := by dsimp [s] at hsmall; omega
    exact ht.trans (Nat.mul_le_mul_left 3 (single_le_sum (f := fun g => transverse g x) (fun _ _ => Nat.zero_le _) hf))
  have charge (f : ι) (hf : f ∈ F) : (∑ x ∈ B, transverse f x) ≤ deg f * population := by
    calc
      (∑ x ∈ B, transverse f x) =
          ∑ l ∈ W f, (B.filter (fun x => x ∈ l ∧ x ∈ Z f)).card := by
        simp_rw [transverse, card_filter]
        exact sum_comm
      _ ≤ ∑ _l ∈ W f, deg f := by
        apply sum_le_sum
        intro l hl
        obtain ⟨hL, hnot⟩ := mem_filter.mp hl
        refine (card_le_card (filter_subset_filter _ sdiff_subset)).trans (hcross f hf l hL hnot)
      _ = (W f).card * deg f := by simp
      _ ≤ population * deg f := Nat.mul_le_mul_right _ ((card_filter_le _ _).trans hsize)
      _ = _ := Nat.mul_comm _ _
  have bad_bound : k * B.card ≤ 3*D*population := by
    calc
      k * B.card = ∑ _x ∈ B, k := by simp [Nat.mul_comm]
      _ ≤ ∑ x ∈ B, 3 * (∑ f ∈ F, transverse f x) :=
        sum_le_sum mixed_bound
      _ = 3 * (∑ f ∈ F, ∑ x ∈ B, transverse f x) := by
        rw [← mul_sum, sum_comm (s := B)]
      _ ≤ 3 * (∑ f ∈ F, deg f * population) := by
        exact Nat.mul_le_mul_left 3 (sum_le_sum charge)
      _ = 3 * (∑ f ∈ F, deg f) * population := by rw [← sum_mul, mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hdegree)
  have hs : B.card + G.card = S.card := card_sdiff_add_card_eq_card hGsub
  calc
    k*S.card = k*B.card + k*G.card := by rw [← hs, mul_add]
    _ ≤ 3*D*population + 2*C*D*population := Nat.add_le_add bad_bound good_bound
    _ = _ := by ring

open MvPolynomial UniqueFactorizationMonoid

private theorem multiset_degree_sum (M : Multiset (MvPolynomial (Fin 3) ℝ))
    (hm : ∀ P ∈ M, P ≠ 0) :
    M.prod.totalDegree = (M.map MvPolynomial.totalDegree).sum := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    have ha := hm a (Multiset.mem_cons_self _ _)
    have ht (x : MvPolynomial (Fin 3) ℝ) (hx : x ∈ M) := hm x (Multiset.mem_cons_of_mem hx)
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons,
      totalDegree_mul_of_isDomain ha (Multiset.prod_ne_zero (fun hz => ht 0 hz rfl)), ih ht]

/-- One representative of each normalized irreducible factor covers the real zero
set. Discarding repeated factors can only lower the sum of their degrees. -/
theorem factors_cover (P : MvPolynomial (Fin 3) ℝ) (hp : P ≠ 0) :
    ∃ F : Finset (MvPolynomial (Fin 3) ℝ),
      (∀ f ∈ F, Irreducible f ∧ f ∣ P) ∧
      (∑ f ∈ F, f.totalDegree) ≤ P.totalDegree ∧
      ∀ x, MvPolynomial.eval x P = 0 ↔ ∃ f ∈ F, MvPolynomial.eval x f = 0 := by
  classical
  let _ : StrongNormalizationMonoid (MvPolynomial (Fin 3) ℝ) :=
    UniqueFactorizationMonoid.strongNormalizationMonoid
  let M := normalizedFactors P
  have hprime (x : MvPolynomial (Fin 3) ℝ) (hx : x ∈ M) : Prime x :=
    prime_of_normalized_factor x hx
  have hsum := multiset_degree_sum M (fun x hx => (hprime x hx).ne_zero)
  obtain ⟨u, hu⟩ := prod_normalizedFactors hp
  have hdeg : M.prod.totalDegree ≤ P.totalDegree :=
    totalDegree_le_of_dvd_of_isDomain (prod_normalizedFactors hp).dvd hp
  refine ⟨M.toFinset, ?_, ?_, ?_⟩
  · intro f hf
    have hm := Multiset.mem_toFinset.mp hf
    exact ⟨(hprime f hm).irreducible, dvd_trans (Multiset.dvd_prod hm) (prod_normalizedFactors hp).dvd⟩
  · change (M.dedup.map MvPolynomial.totalDegree).sum ≤ P.totalDegree
    obtain ⟨E, hE⟩ := exists_add_of_le (Multiset.dedup_le M)
    have hsplit :
        (M.map MvPolynomial.totalDegree).sum =
          (M.dedup.map MvPolynomial.totalDegree).sum + (E.map MvPolynomial.totalDegree).sum := by
      conv_lhs => rw [hE]
      rw [Multiset.map_add, Multiset.sum_add]
    omega
  · intro x
    constructor
    · intro hz
      have hu' := congrArg (MvPolynomial.eval x) hu
      rw [map_mul, hz] at hu'
      have hn : MvPolynomial.eval x (u : MvPolynomial (Fin 3) ℝ) ≠ 0 :=
        (u.isUnit.map (MvPolynomial.eval x)).ne_zero
      have hm : MvPolynomial.eval x M.prod = 0 := (mul_eq_zero.mp hu').resolve_right hn
      rw [map_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map] at hm
      obtain ⟨f, hf, hz⟩ := hm
      exact ⟨f, Multiset.mem_toFinset.mpr hf, hz⟩
    · rintro ⟨f, hf, hz⟩
      have hd := dvd_trans (Multiset.dvd_prod (Multiset.mem_toFinset.mp hf))
        (prod_normalizedFactors hp).dvd
      obtain ⟨q, hq⟩ := hd
      rw [hq, map_mul, hz, zero_mul]

open scoped Classical in
/-- The ordered pairs of incident lines at distinct rich points are disjoint. -/
theorem pair_budget {α : Type*} (S : Finset α) (L : Finset (Set α)) (j : ℕ)
    (hrich : ∀ x ∈ S, j ≤ (L.filter (fun l => x ∈ l)).card)
    (hunique : ∀ l ∈ L, ∀ m ∈ L, l ≠ m → (l ∩ m).Subsingleton) :
    j * (j-1) * S.card ≤ L.card^2 := by
  classical
  let T (x : α) := L.filter (fun l => x ∈ l)
  have hpair (x : α) :
      (T x).offDiag = L.offDiag.filter (fun p => x ∈ p.1 ∧ x ∈ p.2) := by
    ext p
    simp only [T, mem_offDiag, mem_filter]
    tauto
  calc
    j * (j-1) * S.card = ∑ _x ∈ S, j*(j-1) := by simp [Nat.mul_comm]
    _ ≤ ∑ x ∈ S, (L.offDiag.filter (fun p => x ∈ p.1 ∧ x ∈ p.2)).card := by
      apply sum_le_sum
      intro x hx
      rw [← hpair, offDiag_card]
      calc
        j*(j-1) ≤ (T x).card*((T x).card-1) :=
          Nat.mul_le_mul (hrich x hx) (Nat.sub_le_sub_right (hrich x hx) 1)
        _ = _ := by rw [Nat.mul_sub_left_distrib, mul_one]
    _ = ∑ p ∈ L.offDiag, (S.filter (fun x => x ∈ p.1 ∧ x ∈ p.2)).card := by
      simp_rw [card_filter]
      exact sum_comm
    _ ≤ ∑ _p ∈ L.offDiag, 1 := by
      apply sum_le_sum
      intro p hp
      obtain ⟨h1, h2, hne⟩ := mem_offDiag.mp hp
      apply card_le_one.mpr
      intro x hx y hy
      exact hunique p.1 h1 p.2 h2 hne (mem_filter.mp hx).2 (mem_filter.mp hy).2
    _ ≤ L.card^2 := by simp [offDiag_card, pow_two]

end GKComponentAccounting


namespace OMA.R_Erdos95_erdos_95_variants_guth_katz_R1_H2_R1_H2_R1_H2_R1

open Finset GKComponentAccounting
open OMA.R_Erdos95_erdos_95_variants_guth_katz_R1_H2_R1

open scoped Classical in
def H1 : Prop :=
  ∃ C : ℕ, ∀ (N j : ℕ) (P : MvPolynomial (Fin 3) ℝ)
    (L : Finset (Set (Fin 3 → ℝ))) (S : Finset (Fin 3 → ℝ)),
    3 ≤ j → j ≤ N → Irreducible P → P.totalDegree ≤ 2 → P.totalDegree*j ≤ N →
    (∀ a b c h : ℝ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) →
      ∃ x : Fin 3 → ℝ, a*x 0+b*x 1+c*x 2+h=0 ∧ MvPolynomial.eval x P ≠ 0) →
    L.card ≤ N^2 → P.totalDegree*N^2*(j-1) < L.card^2 →
    (∀ l ∈ L, ∃ p d : Fin 3 → ℝ, d ≠ 0 ∧ l = {x | ∃ t : ℝ, x=p+t • d}) →
    (∀ l ∈ L, ∀ x ∈ l, MvPolynomial.eval x P = 0) →
    (∀ a b c h : ℝ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) →
      {l | l ∈ L ∧ l ⊆ {x : Fin 3 → ℝ | a*x 0+b*x 1+c*x 2+h=0}}.ncard ≤ N) →
    (∀ x ∈ S, j ≤ (L.filter (fun l => x ∈ l)).card) →
    j*S.card ≤ C*P.totalDegree*N^2

open scoped Classical in
def H2 : Prop :=
  ∃ C : ℕ, ∀ (N j : ℕ) (P : MvPolynomial (Fin 3) ℝ)
    (L : Finset (Set (Fin 3 → ℝ))) (S : Finset (Fin 3 → ℝ)),
    3 ≤ j → j ≤ N → Irreducible P → 3 ≤ P.totalDegree → P.totalDegree*j ≤ N →
    (∀ a b c h : ℝ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) →
      ∃ x : Fin 3 → ℝ, a*x 0+b*x 1+c*x 2+h=0 ∧ MvPolynomial.eval x P ≠ 0) →
    L.card ≤ N^2 → P.totalDegree*N^2*(j-1) < L.card^2 →
    (∀ l ∈ L, ∃ p d : Fin 3 → ℝ, d ≠ 0 ∧ l = {x | ∃ t : ℝ, x=p+t • d}) →
    (∀ l ∈ L, ∀ x ∈ l, MvPolynomial.eval x P = 0) →
    (∀ a b c h : ℝ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) →
      {l | l ∈ L ∧ l ⊆ {x : Fin 3 → ℝ | a*x 0+b*x 1+c*x 2+h=0}}.ncard ≤ N) →
    (∀ x ∈ S, j ≤ (L.filter (fun l => x ∈ l)).card) →
    j*S.card ≤ C*P.totalDegree*N^2

theorem main : H1 → H2 → OMA.R_Erdos95_erdos_95_variants_guth_katz_R1_H2_R1_H2_R1.H2 := by
  classical
  intro hquad hhigher
  obtain ⟨C₁, h₁⟩ := hquad
  obtain ⟨C₂, h₂⟩ := hhigher
  let C := max 1 (max C₁ C₂)
  have hC₁ : C₁ ≤ C := (le_max_left C₁ C₂).trans (le_max_right 1 _)
  have hC₂ : C₂ ≤ C := (le_max_right C₁ C₂).trans (le_max_right 1 _)
  refine ⟨(2*C+3 : ℕ), by exact_mod_cast (show 0 < 2*C+3 by omega), ?_⟩
  intro N k D Q L hk hkN _ hDk hQ hdeg hplane hsize hline hvanish hcap
  obtain ⟨F, hfactors, hdegree, hcoverQ⟩ := factors_cover Q hQ
  let Z (f : MvPolynomial (Fin 3) ℝ) : Set (Fin 3 → ℝ) :=
    {x | MvPolynomial.eval x f = 0}
  let X : Set (Fin 3 → ℝ) := {x | k ≤ {l | l ∈ L ∧ x ∈ l}.ncard}
  have hfinite : X.Finite := rich_points_finite k (by omega) L hline
  let S := hfinite.toFinset
  have hinc (x : Fin 3 → ℝ) :
      {l | l ∈ L ∧ x ∈ l}.ncard = (L.filter (fun l => x ∈ l)).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext l
    simp
  have hrich (x : Fin 3 → ℝ) (hx : x ∈ S) :
      k ≤ (L.filter (fun l => x ∈ l)).card := by
    have hh : x ∈ X := (Set.Finite.mem_toFinset hfinite).mp hx
    simpa only [X, Set.mem_ofPred_eq, hinc] using hh
  have hcover (x : Fin 3 → ℝ) (hx : x ∈ S) : ∃ f ∈ F, x ∈ Z f := by
    obtain ⟨l, hl⟩ := card_pos.mp (show 0 < (L.filter (fun l => x ∈ l)).card from
      (show 0 < k by omega).trans_le (hrich x hx))
    exact (hcoverQ x).mp (hvanish l (mem_filter.mp hl).1 x (mem_filter.mp hl).2)
  let j := max 3 ((k+1)/2)
  have hj : 3 ≤ j := le_max_left _ _
  have hjk : j ≤ k := by dsimp [j]; omega
  have hcomponent (f : MvPolynomial (Fin 3) ℝ) (hf : f ∈ F) :
      j *
        (S.filter (fun x => j ≤ (L.filter (fun l => l ⊆ Z f ∧ x ∈ l)).card)).card ≤
      C * f.totalDegree * N^2 := by
    let T := L.filter (fun l => l ⊆ Z f)
    let U := S.filter (fun x => j ≤ (L.filter (fun l => l ⊆ Z f ∧ x ∈ l)).card)
    have ir := (hfactors f hf).1
    have hfd : f.totalDegree ≤ D :=
      (single_le_sum (f := fun g => g.totalDegree) (fun _ _ => Nat.zero_le _) hf).trans
        (hdegree.trans hdeg)
    have hfj : f.totalDegree*j ≤ N := (Nat.mul_le_mul hfd hjk).trans hDk
    have hfree (a b c h : ℝ) (hn : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
        ∃ x : Fin 3 → ℝ, a*x 0+b*x 1+c*x 2+h=0 ∧ MvPolynomial.eval x f ≠ 0 := by
      obtain ⟨x, hx, hnQ⟩ := hplane a b c h hn
      obtain ⟨g, hg⟩ := (hfactors f hf).2
      refine ⟨x, hx, fun hf0 => hnQ ?_⟩
      rw [hg, map_mul, hf0, zero_mul]
    have hL : T.card ≤ N^2 := (card_filter_le _ _).trans hsize
    have hTlines (l : Set (Fin 3 → ℝ)) (hl : l ∈ T) := hline l (mem_filter.mp hl).1
    have hTzero (l : Set (Fin 3 → ℝ)) (hl : l ∈ T) (x : Fin 3 → ℝ) (hx : x ∈ l) :
        MvPolynomial.eval x f = 0 := (mem_filter.mp hl).2 hx
    have hTcap (a b c h : ℝ) (hn : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
        {l | l ∈ T ∧ l ⊆ {x : Fin 3 → ℝ | a*x 0+b*x 1+c*x 2+h=0}}.ncard ≤ N := by
      apply le_trans (Set.ncard_le_ncard ?_ (L.finite_toSet.subset fun _ hx => hx.1))
        (hcap a b c h hn)
      exact fun l hl => ⟨(mem_filter.mp hl.1).1, hl.2⟩
    have hU (x : Fin 3 → ℝ) (hx : x ∈ U) :
        j ≤ (T.filter (fun l => x ∈ l)).card := by
      simpa only [T, filter_filter] using (mem_filter.mp hx).2
    change j * U.card ≤ _
    by_cases hsparse : T.card^2 ≤ f.totalDegree*N^2*(j-1)
    · have hpairs := pair_budget U T j hU (fun l hl m hm hne =>
        distinct_lines_inter_subsingleton (hTlines l hl) (hTlines m hm) hne)
      have hc : (j*U.card)*(j-1) ≤ (f.totalDegree*N^2)*(j-1) := by
        calc
          (j*U.card)*(j-1) = j*(j-1)*U.card := by ring
          _ ≤ T.card^2 := hpairs
          _ ≤ _ := hsparse
      have hsmall := Nat.le_of_mul_le_mul_right hc (by omega)
      exact hsmall.trans (by
        simpa only [one_mul] using
          Nat.mul_le_mul_right (N^2) (Nat.mul_le_mul_right f.totalDegree (le_max_left 1 (max C₁ C₂))))
    have hmany := Nat.lt_of_not_ge hsparse
    by_cases hd : f.totalDegree ≤ 2
    · exact (h₁ N j f T U hj (hjk.trans hkN) ir hd hfj hfree hL hmany hTlines hTzero hTcap hU).trans
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hC₁))
    · exact (h₂ N j f T U hj (hjk.trans hkN) ir (by omega) hfj hfree hL hmany hTlines hTzero hTcap hU).trans
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hC₂))
  have hcross (f : MvPolynomial (Fin 3) ℝ) (_ : f ∈ F) (l : Set (Fin 3 → ℝ)) (hl : l ∈ L)
      (hnot : ¬ l ⊆ Z f) : (S.filter (fun x => x ∈ l ∧ x ∈ Z f)).card ≤ f.totalDegree := by
    have hh := line_inter_zeroSet_ncard_le f l (hline l hl) hnot S
    have he : {x | x ∈ S ∧ x ∈ l ∧ MvPolynomial.eval x f = 0} =
        ((S.filter (fun x => x ∈ l ∧ x ∈ Z f)) : Set (Fin 3 → ℝ)) := by
      ext x
      simp [Z]
    rw [he, Set.ncard_coe_finset] at hh
    exact hh
  have hb := rich_points_of_component_bounds F Z (fun f => f.totalDegree) S L k D
    (N^2) C hk hsize (hdegree.trans hdeg) hcover hrich hcross hcomponent
  have hscaled : S.card * k^2 ≤ (2*C+3)*N^3 := by
    calc
      S.card * k^2 = k * (k * S.card) := by ring
      _ ≤ k * ((2*C+3)*D*N^2) := Nat.mul_le_mul_left k hb
      _ = ((2*C+3)*N^2)*(D*k) := by ring
      _ ≤ ((2*C+3)*N^2)*N := Nat.mul_le_mul_left _ hDk
      _ = _ := by ring
  change (X.ncard : ℝ) ≤ ((2*C+3 : ℕ) : ℝ) * (N : ℝ)^3/(k : ℝ)^2
  rw [Set.ncard_eq_toFinset_card _ hfinite]
  apply (le_div_iff₀ (by positivity)).mpr
  exact_mod_cast hscaled

end OMA.R_Erdos95_erdos_95_variants_guth_katz_R1_H2_R1_H2_R1_H2_R1
