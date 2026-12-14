import FormalConjectures.ErdosProblems.«857»

/-!
# An inclusion-exclusion formula for the weak sunflower threshold

The vertices are the subsets of the ground set and the hyperedges are the
sunflowers with the specified number of petals. Evaluating the independence
polynomial at a q2 larger than its total coefficient sum recovers its degree.
-/

-- Problem: Erdős Problem 857 (it asks for a value)
-- Upstream: formal-conjectures FormalConjectures/ErdosProblems/857.lean:49 (declaration Erdos857.erdos_857; placeholder Erdos857.erdos_857.answer := sorry)
-- Credit: @El-Mallakh (solver; proof adapted from the inclusion-exclusion construction of @dongbei-vb, PR #113190)
-- Give the value explicitly as OMA.answer (same type as the placeholder; not built from Erdos857.…,
-- no choice / infimum / supremum of the quantity asked for), then prove the statement with the placeholder
-- replaced by it: start with `intro h; rw [h]`. No sorry, no axiom, no native_decide. A person checks the answer.

open scoped BigOperators

namespace SunflowerFormula857

open Finset

private def q0 (n k : ℕ) : Finset (Finset (Finset (Fin n))) :=
  ((univ : Finset (Finset (Fin n))).powersetCard k).filter fun E =>
    ∃ C ∈ (univ : Finset (Finset (Fin n))),
      ∀ A ∈ E, ∀ D ∈ E, A ≠ D → A ∩ D = C

private def q1 {α : Type*} [DecidableEq α] (U : Finset α)
    (H : Finset (Finset α)) (b : ℕ) : ℤ :=
  ∑ J ∈ H.powerset,
    let d := (J.biUnion id).card
    (-1 : ℤ) ^ J.card * ((b : ℤ) ^ d * (1 + (b : ℤ)) ^ (U.card - d))

private def q2 (n : ℕ) : ℕ := 2 ^ (2 ^ n) + 1

/-- The weighted sum over all families that contain a fixed collection of vertices. -/
private theorem q3 {α : Type*} [DecidableEq α]
    (U W : Finset α) (b : ℤ) (hWU : W ⊆ U) :
    (∑ F ∈ U.powerset, if W ⊆ F then b ^ F.card else 0) =
      b ^ W.card * (1 + b) ^ (U.card - W.card) := by
  rw [← Finset.sum_filter]
  calc
    (∑ F ∈ U.powerset.filter (fun F => W ⊆ F), b ^ F.card) =
        ∑ T ∈ (U \ W).powerset, b ^ (W.card + T.card) := by
      symm
      refine Finset.sum_bij (fun T _ => W ∪ T) ?_ ?_ ?_ ?_
      · intro T hT
        rw [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨Finset.union_subset hWU ((Finset.mem_powerset.mp hT).trans Finset.sdiff_subset),
          Finset.subset_union_left⟩
      · intro T hT R hR h
        have hTD := Finset.mem_powerset.mp hT
        have hRD := Finset.mem_powerset.mp hR
        ext x
        by_cases hx : x ∈ W
        · have hxt : x ∉ T := fun ht => (Finset.mem_sdiff.mp (hTD ht)).2 hx
          have hxr : x ∉ R := fun hr => (Finset.mem_sdiff.mp (hRD hr)).2 hx
          simp [hxt, hxr]
        · simpa [hx] using Finset.ext_iff.mp h x
      · intro F hF
        obtain ⟨hFU, hWF⟩ := Finset.mem_filter.mp hF
        refine ⟨F \ W, Finset.mem_powerset.mpr ?_, ?_⟩
        · intro x hx
          obtain ⟨hxF, hxW⟩ := Finset.mem_sdiff.mp hx
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_powerset.mp hFU hxF, hxW⟩
        · ext x
          simp only [Finset.mem_union, Finset.mem_sdiff]
          constructor
          · rintro (hx | hx)
            · exact hWF hx
            · exact hx.1
          · intro hx
            by_cases hxW : x ∈ W
            · exact Or.inl hxW
            · exact Or.inr ⟨hx, hxW⟩
      · intro T hT
        have hWT : Disjoint W T := by
          rw [Finset.disjoint_left]
          exact fun x hxW hxT => (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hT hxT)).2 hxW
        rw [Finset.card_union_of_disjoint hWT]
    _ = b ^ W.card * (1 + b) ^ (U.card - W.card) := by
      simp only [pow_add, ← Finset.mul_sum]
      congr 1
      rw [← Finset.card_sdiff_of_subset hWU]
      simpa [Finset.prod_const, add_comm] using
        (Finset.prod_add_one (f := fun _ : α => b) (s := U \ W)).symm

private def q4 {α : Type*} [DecidableEq α] (H : Finset (Finset α))
    (F : Finset α) : Prop := ∀ E ∈ H, ¬ E ⊆ F

private instance {α : Type*} [DecidableEq α] (H : Finset (Finset α)) (F : Finset α) :
    Decidable (q4 H F) := by unfold q4; infer_instance

private theorem q5 {α : Type*} [DecidableEq α]
    (H : Finset (Finset α)) (F : Finset α) :
    (∑ J ∈ H.powerset, if J.biUnion id ⊆ F then (-1 : ℤ) ^ J.card else 0) =
      if q4 H F then 1 else 0 := by
  classical
  rw [← Finset.sum_filter]
  have hfilter : H.powerset.filter (fun J => J.biUnion id ⊆ F) =
      (H.filter fun E => E ⊆ F).powerset := by
    ext J
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.biUnion_subset, id_eq]
    constructor
    · rintro ⟨hJ, hJF⟩ E hE
      exact Finset.mem_filter.mpr ⟨hJ hE, hJF E hE⟩
    · intro h
      exact ⟨fun E hE => (Finset.mem_filter.mp (h hE)).1,
        fun E hE => (Finset.mem_filter.mp (h hE)).2⟩
  rw [hfilter]
  by_cases h : q4 H F
  · have he : H.filter (fun E => E ⊆ F) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro E hE
      exact h E (Finset.mem_filter.mp hE).1 (Finset.mem_filter.mp hE).2
    simp [h, he]
  · have he : (H.filter (fun E => E ⊆ F)).Nonempty := by
      unfold q4 at h
      push Not at h
      obtain ⟨E, hE, hEF⟩ := h
      exact ⟨E, Finset.mem_filter.mpr ⟨hE, hEF⟩⟩
    rw [Finset.sum_powerset_neg_one_pow_card_of_nonempty he, if_neg h]

private theorem q6 {α : Type*} [DecidableEq α] (U : Finset α)
    (H : Finset (Finset α)) (b : ℕ) (hH : ∀ E ∈ H, E ⊆ U) :
    q1 U H b = ((∑ F ∈ U.powerset.filter (q4 H), b ^ F.card : ℕ) : ℤ) := by
  classical
  unfold q1
  calc
    _ = ∑ J ∈ H.powerset, ∑ F ∈ U.powerset,
        (if J.biUnion id ⊆ F then (-1 : ℤ) ^ J.card else 0) * (b : ℤ) ^ F.card := by
      refine Finset.sum_congr rfl (fun J hJ => ?_)
      have hJU : J.biUnion id ⊆ U := by
        apply Finset.biUnion_subset.mpr
        exact fun E hE => hH E (Finset.mem_powerset.mp hJ hE)
      dsimp only
      rw [← q3 U (J.biUnion id) (b : ℤ) hJU, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun F _ => by split_ifs <;> simp)
    _ = ∑ F ∈ U.powerset, (if q4 H F then 1 else 0 : ℤ) * (b : ℤ) ^ F.card := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun F _ => ?_)
      rw [← Finset.sum_mul, q5]
    _ = _ := by
      push_cast
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl (fun F _ => by split_ifs <;> simp)

/-- The q2 exceeds the total number of families, so its logarithm recovers the degree. -/
private theorem q7 {α : Type*} [DecidableEq α] (U : Finset α)
    (H : Finset (Finset α)) (b : ℕ) (hb : 2 ^ U.card < b) (hH : ∀ E ∈ H, E ⊆ U)
    {F : Finset α} (hFU : F ⊆ U) (hF : q4 H F)
    (hmax : ∀ G ⊆ U, q4 H G → G.card ≤ F.card) :
    Nat.log b (q1 U H b).toNat = F.card := by
  rw [q6 U H b hH, Int.toNat_natCast]
  let S := U.powerset.filter (q4 H)
  change Nat.log b (∑ G ∈ S, b ^ G.card) = F.card
  apply Nat.log_eq_of_pow_le_of_lt_pow
  · have hFS : F ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hFU, hF⟩
    exact Finset.single_le_sum (f := fun G => b ^ G.card) (fun _ _ => Nat.zero_le _) hFS
  · have hb0 : 0 < b := (Nat.zero_le _).trans_lt hb
    calc
      (∑ G ∈ S, b ^ G.card) ≤ ∑ _G ∈ S, b ^ F.card := by
        refine Finset.sum_le_sum (fun G hG => Nat.pow_le_pow_right hb0 ?_)
        obtain ⟨hGU, hGf⟩ := Finset.mem_filter.mp hG
        exact hmax G (Finset.mem_powerset.mp hGU) hGf
      _ = S.card * b ^ F.card := by simp
      _ < b ^ (F.card + 1) := by
        have hScard : S.card ≤ 2 ^ U.card := by
          simpa [Finset.card_powerset] using Finset.card_le_card
            (Finset.filter_subset (q4 H) U.powerset)
        rw [pow_succ', Nat.mul_lt_mul_right (pow_pos hb0 _)]
        exact hScard.trans_lt hb

end SunflowerFormula857

/-- An exact finite expression in terms of the unions of k-petal sunflowers. -/
def OMA.answer : ℕ → ℕ → ℝ := fun k n =>
  ((Nat.log (SunflowerFormula857.q2 n)
    (SunflowerFormula857.q1 Finset.univ (SunflowerFormula857.q0 n k)
      (SunflowerFormula857.q2 n)).toNat + 1 : ℕ) : ℝ)

namespace SunflowerFormula857

open Finset

private def q8 {n : ℕ} (F : Finset (Finset (Fin n))) : Set (Set (Fin n)) :=
  (fun A : Finset (Fin n) => (A : Set (Fin n))) '' (F : Set (Finset (Fin n)))

private theorem q9 (n : ℕ) : Function.Surjective (@q8 n) := by
  classical
  intro F
  let G := (univ : Finset (Finset (Fin n))).filter fun (A : Finset (Fin n)) =>
    (A : Set (Fin n)) ∈ F
  refine ⟨G, ?_⟩
  ext A
  constructor
  · rintro ⟨D, hD, rfl⟩
    exact (Finset.mem_filter.mp hD).2
  · intro hA
    let D := (Set.toFinite A).toFinset
    have hD : (D : Set (Fin n)) = A := Set.Finite.coe_toFinset _
    exact ⟨D, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hD.symm ▸ hA⟩, hD⟩

private theorem q10 {n : ℕ} (F : Finset (Finset (Fin n))) :
    (q8 F).ncard = F.card := by
  rw [q8, Set.ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset]

private theorem q11 {n : ℕ} {F G : Finset (Finset (Fin n))} :
    q8 F ⊆ q8 G ↔ F ⊆ G := by
  constructor
  · intro h A hA
    obtain ⟨D, hD, hDA⟩ := h (show (A : Set (Fin n)) ∈ q8 F from ⟨A, hA, rfl⟩)
    exact (Finset.coe_injective hDA) ▸ hD
  · exact Set.image_mono

private theorem q12 {n k : ℕ} (E : Finset (Finset (Fin n))) :
    E ∈ q0 n k ↔ E.card = k ∧ IsSunflower (q8 E) := by
  classical
  simp only [q0, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
    true_and, Finset.mem_univ, IsSunflower, IsSunflowerWithKernel, Set.Pairwise]
  constructor
  · rintro ⟨hcard, C, hC⟩
    refine ⟨hcard, (C : Set (Fin n)), ?_⟩
    rintro _ ⟨A, hA, rfl⟩ _ ⟨D, hD, rfl⟩ hne
    change (A : Set (Fin n)) ∩ (D : Set (Fin n)) = (C : Set (Fin n))
    rw [← Finset.coe_inter, hC A hA D hD]
    exact fun h => hne (congrArg (fun T : Finset (Fin n) => (T : Set (Fin n))) h)
  · rintro ⟨hcard, C, hC⟩
    let K := (Set.toFinite C).toFinset
    have hK : (K : Set (Fin n)) = C := Set.Finite.coe_toFinset _
    refine ⟨hcard, K, fun A hA D hD hne => ?_⟩
    apply Finset.coe_injective
    rw [Finset.coe_inter, hK]
    exact hC ⟨A, hA, rfl⟩ ⟨D, hD, rfl⟩ (fun h => hne (Finset.coe_injective h))

private theorem q13 {n k : ℕ} (F : Finset (Finset (Fin n))) :
    q4 (q0 n k) F ↔ ¬ ∃ S ⊆ q8 F, S.ncard = k ∧ IsSunflower S := by
  constructor
  · rintro hF ⟨S, hS, hcard, hsun⟩
    obtain ⟨E, rfl⟩ := q9 n S
    exact hF E ((q12 E).mpr ⟨(q10 E).symm.trans hcard, hsun⟩)
      (q11.mp hS)
  · intro hF E hE hEF
    obtain ⟨hc, hs⟩ := (q12 E).mp hE
    exact hF ⟨q8 E, q11.mpr hEF, (q10 E).trans hc, hs⟩

private theorem q14 {n k : ℕ} {F : Finset (Finset (Fin n))}
    (hF : q4 (q0 n k) F) (hmax : ∀ G, q4 (q0 n k) G → G.card ≤ F.card) :
    Erdos857.m n k = F.card + 1 := by
  classical
  let P : Set ℕ := {t | ∀ (G : Set (Set (Fin n))), t ≤ G.ncard →
    ∃ S ⊆ G, S.ncard = k ∧ IsSunflower S}
  change sInf P = _
  have hP : F.card + 1 ∈ P := by
    intro G hG
    obtain ⟨G', rfl⟩ := q9 n G
    by_contra hno
    have hle := hmax G' ((q13 G').mpr hno)
    rw [q10] at hG
    omega
  apply le_antisymm (Nat.sInf_le hP)
  have hinf := Nat.sInf_mem (show P.Nonempty from ⟨F.card + 1, hP⟩)
  by_contra! h
  have hle : sInf P ≤ (q8 F).ncard := by rw [q10]; omega
  exact (q13 F).mp hF (hinf (q8 F) hle)

theorem q15 (k n : ℕ) (hk : 3 ≤ k) : OMA.answer k n = (Erdos857.m n k : ℝ) := by
  let U : Finset (Finset (Fin n)) := univ
  let H := q0 n k
  let S := U.powerset.filter (q4 H)
  have hS : S.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩⟩
    intro E hE hsub
    have hc := Finset.card_le_card hsub
    have he := ((q12 E).mp hE).1
    simp only [Finset.card_empty] at hc
    omega
  obtain ⟨F, hFS, hmax⟩ := Finset.exists_max_image S Finset.card hS
  have hF : q4 H F := (Finset.mem_filter.mp hFS).2
  have hm : ∀ G, q4 H G → G.card ≤ F.card := by
    intro G hG
    exact hmax G (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hG⟩)
  have hb : 2 ^ U.card < q2 n := by
    simp [U, q2, Fintype.card_finset]
  have hlog := q7 U H (q2 n) hb (fun E _ => Finset.subset_univ E)
    (Finset.subset_univ F) hF (fun G _ => hm G)
  unfold OMA.answer
  rw [hlog, q14 hF hm]

theorem q16 (k n : ℕ) (hk : 3 ≤ k) : 0 < Erdos857.m n k := by
  have hb : 0 < Nat.log (q2 n) (q1 univ (q0 n k) (q2 n)).toNat + 1 := by omega
  have h := q15 k n hk
  unfold OMA.answer at h
  exact_mod_cast (show (0 : ℝ) < (Erdos857.m n k : ℝ) from h ▸ (by exact_mod_cast hb))

open Filter in
theorem q17 (k : ℕ) (hk : 3 ≤ k) :
    Tendsto (fun n : ℕ => (Erdos857.m n k : ℝ) / OMA.answer k n) atTop (nhds 1) := by
  have heq : (fun n : ℕ => (Erdos857.m n k : ℝ) / OMA.answer k n) = fun _ => 1 := by
    funext n
    rw [q15 k n hk, div_self]
    exact_mod_cast (q16 k n hk).ne'
  rw [heq]
  exact tendsto_const_nhds

end SunflowerFormula857

theorem OMA.solution : Erdos857.erdos_857.answer = OMA.answer → type_of% @Erdos857.erdos_857 := by
  intro h
  rw [h]
  exact SunflowerFormula857.q17
-- retrigger check-proof resync 20261208T102241Z
