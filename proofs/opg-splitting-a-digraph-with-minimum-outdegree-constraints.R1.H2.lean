-- Credit: @MBimrose
import OMAReductions.R_opg_splitting_a_digraph_with_minimum_outdegree_constraints_R1
import Mathlib

/-!
# Step `opg-splitting-a-digraph-with-minimum-outdegree-constraints.R1.H2`

`H2` of the reduction `opg-splitting-a-digraph-with-minimum-outdegree-constraints.R1`: a uniform
hypergraph of rank `r` whose maximum vertex incidence is small enough that the symmetric Lovász
local lemma applies admits a two-colouring in which every edge has two vertices of each colour.

The mathematics is the symmetric Lovász local lemma (Erdős–Lovász 1975) for the uniform measure on
the `2 ^ |V|` subsets of `V`: sample a random subset, and let the bad event of the edge `i` be that
`S i` receives at most one vertex of the subset, or at most one vertex of its complement.  Both have
probability `(r + 1) / 2 ^ r`, and the dependency graph is the "edges of `S` meeting" graph, of
degree at most `r * M` where `M` is the maximum vertex incidence.  The hypothesis
`6 * (r + 1) * (r * (deg z + 1)) ≤ 2 ^ r` is exactly what the symmetric local lemma needs
(`p ≤ s * (1 - s) ^ D` with `s = 1 / (D + 1)` and `(1 - 1 / (D + 1)) ^ D ≥ 1/3`), and the chosen
subset is the colouring.

The engine in `namespace OAI.GeneralizedStarHeight.FiniteAvoidance` below (weighted masses
`mass`, the cylinder sets `avoids`, and `local_lemma`) is copied verbatim from
`proofs/wp-generalized-star-height-problem.lean` (lefttosolve main, Apache-2.0, itself OpenAI's
`OAI.Computability.StarHeight`, https://github.com/openai/math): only the weighted form of the
local lemma is reused, no statement of that problem.  Credits: @perturbedmuffin (reduction
`opg-splitting-a-digraph-with-minimum-outdegree-constraints.R1`), and the local lemma engine as
credited above; the probabilistic instantiation below is new.
-/

section
namespace OAI
namespace GeneralizedStarHeight
universe u
universe uΩ uι
namespace FiniteAvoidance
variable {Ω : Type uΩ} {ι : Type uι} [Fintype Ω]
noncomputable def mass (w : Ω → ℝ) (A : Set Ω) : ℝ := by
  classical
  exact ∑ x : Ω, if x ∈ A then w x else 0
lemma mass_nonneg {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x) (A : Set Ω) :
    0 ≤ mass w A := by
  classical
  exact Finset.sum_nonneg fun x _ => by
    by_cases hx : x ∈ A <;> simp [hx, hw x]
lemma mass_mono {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x) {A C : Set Ω}
    (hAC : A ⊆ C) : mass w A ≤ mass w C := by
  classical
  apply Finset.sum_le_sum
  intro x _
  by_cases hx : x ∈ A
  · simp [hx, hAC hx]
  · by_cases hc : x ∈ C <;> simp [hx, hc, hw x]
@[simp] lemma mass_empty (w : Ω → ℝ) : mass w ∅ = 0 := by
  classical
  simp [mass]
lemma mass_diff (w : Ω → ℝ) (A C : Set Ω) :
    mass w (A \ C) = mass w A - mass w (C ∩ A) := by
  classical
  simp only [mass, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : x ∈ A <;> by_cases hc : x ∈ C <;> simp [hx, hc]
def avoids (B : ι → Set Ω) (J : Finset ι) : Set Ω :=
  {x | ∀ i ∈ J, x ∉ B i}
omit [Fintype Ω] in
@[simp] lemma avoids_empty (B : ι → Set Ω) : avoids B ∅ = Set.univ := by
  ext x
  simp [avoids]
omit [Fintype Ω] in
lemma avoids_antitone (B : ι → Set Ω) {J K : Finset ι} (hJK : J ⊆ K) :
    avoids B K ⊆ avoids B J := by
  intro x hx i hi
  exact hx i (hJK hi)
omit [Fintype Ω] in
lemma avoids_insert [DecidableEq ι] (B : ι → Set Ω) (J : Finset ι) (i : ι) :
    avoids B (insert i J) = avoids B J \ B i := by
  ext x
  simp only [avoids, Set.mem_ofPred_eq, Finset.mem_insert, forall_eq_or_imp,
    Set.mem_sdiff]
  exact and_comm
lemma mass_avoids_insert [DecidableEq ι] (w : Ω → ℝ) (B : ι → Set Ω)
    (J : Finset ι) (i : ι) :
    mass w (avoids B (insert i J)) =
      mass w (avoids B J) - mass w (B i ∩ avoids B J) := by
  rw [avoids_insert, mass_diff]
lemma avoid_union_lower [DecidableEq ι] (w : Ω → ℝ) (B : ι → Set Ω)
    (s : ℝ) (hs : s ≤ 1) (J K : Finset ι) (hd : Disjoint J K)
    (hb : ∀ U : Finset ι, U ⊆ K → U.card < K.card →
      ∀ i, i ∉ J ∪ U → mass w (B i ∩ avoids B (J ∪ U)) ≤
        s * mass w (avoids B (J ∪ U))) :
    (1 - s) ^ K.card * mass w (avoids B J) ≤ mass w (avoids B (J ∪ K)) := by
  induction K using Finset.induction_on with
  | empty => simp
  | @insert i K hi ih =>
      have hdK : Disjoint J K := hd.mono_right (Finset.subset_insert _ _)
      have hiJ : i ∉ J := by
        intro hm
        exact Finset.disjoint_left.mp hd hm (Finset.mem_insert_self _ _)
      have hbK : ∀ U : Finset ι, U ⊆ K → U.card < K.card →
          ∀ j, j ∉ J ∪ U → mass w (B j ∩ avoids B (J ∪ U)) ≤
            s * mass w (avoids B (J ∪ U)) := by
        intro U hU hcard j hj
        apply hb U (hU.trans (Finset.subset_insert _ _))
        · simpa [Finset.card_insert_of_notMem hi] using hcard.trans_le (Nat.le_succ _)
        · exact hj
      have hstep := hb K (Finset.subset_insert _ _) (by simp [hi]) i
        (by simp [hiJ, hi])
      have hrec := ih hdK hbK
      rw [Finset.card_insert_of_notMem hi, pow_succ,
        mul_comm ((1 - s) ^ K.card) (1 - s), mul_assoc]
      calc
        (1 - s) * ((1 - s) ^ K.card * mass w (avoids B J))
            ≤ (1 - s) * mass w (avoids B (J ∪ K)) :=
              mul_le_mul_of_nonneg_left hrec (sub_nonneg.mpr hs)
        _ ≤ mass w (avoids B (J ∪ insert i K)) := by
          rw [Finset.union_insert, mass_avoids_insert]
          linarith
theorem local_lemma [DecidableEq ι] (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x)
    (htotal : 0 < mass w Set.univ) (B : ι → Set Ω)
    (neighbors : ι → Finset ι) (D : ℕ) (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1)
    (hdegree : ∀ i, (neighbors i).card ≤ D)
    (hbad : ∀ i, mass w (B i) ≤ s * (1 - s) ^ D * mass w Set.univ)
    (hind : ∀ i (J : Finset ι), i ∉ J → Disjoint J (neighbors i) →
      mass w (B i ∩ avoids B J) * mass w Set.univ =
        mass w (B i) * mass w (avoids B J))
    (J : Finset ι) : 0 < mass w (avoids B J) := by
  have hconditional : ∀ n : ℕ, ∀ K : Finset ι, K.card = n →
      0 < mass w (avoids B K) ∧ ∀ i, i ∉ K →
        mass w (B i ∩ avoids B K) ≤ s * mass w (avoids B K) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro K hK
      have hpos : 0 < mass w (avoids B K) := by
        by_cases he : K = ∅
        · simpa [he] using htotal
        · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr he
          have hsmall : (K.erase i).card < n := by
            rw [← hK]
            exact Finset.card_erase_lt_of_mem hi
          have hprev := ih (K.erase i).card hsmall (K.erase i) rfl
          have hb := hprev.2 i (Finset.notMem_erase i K)
          have hins : insert i (K.erase i) = K := Finset.insert_erase hi
          rw [← hins, mass_avoids_insert]
          have hp : 0 < (1 - s) * mass w (avoids B (K.erase i)) :=
            mul_pos (sub_pos.mpr hs1) hprev.1
          linarith
      refine ⟨hpos, ?_⟩
      intro i hi
      let N := K ∩ neighbors i
      let F := K \ neighbors i
      have hFN : Disjoint F N := by
        exact Finset.disjoint_sdiff_inter _ _
      have hUF : F ∪ N = K := by
        exact Finset.sdiff_union_inter _ _
      have hFsub : F ⊆ K := Finset.sdiff_subset
      have hFdisj : Disjoint F (neighbors i) := by
        apply Finset.disjoint_left.mpr
        intro x hx hnx
        exact (Finset.mem_sdiff.mp hx).2 hnx
      have hiF : i ∉ F := fun h => hi (hFsub h)
      have hInd := hind i F hiF hFdisj
      have hBF : mass w (B i ∩ avoids B F) ≤
          s * (1 - s) ^ D * mass w (avoids B F) := by
        apply (mul_le_mul_iff_left₀ htotal).mp
        rw [hInd]
        calc
          mass w (B i) * mass w (avoids B F)
              ≤ (s * (1 - s) ^ D * mass w Set.univ) * mass w (avoids B F) :=
                mul_le_mul_of_nonneg_right (hbad i) (mass_nonneg hw _)
          _ = (s * (1 - s) ^ D * mass w (avoids B F)) * mass w Set.univ := by ring
      have hchain : (1 - s) ^ N.card * mass w (avoids B F) ≤
          mass w (avoids B K) := by
        rw [← hUF]
        apply avoid_union_lower w B s hs1.le F N hFN
        intro U hU hcard j hj
        have hdu : Disjoint F U := hFN.mono_right hU
        have hsmall : (F ∪ U).card < n := by
          rw [Finset.card_union_of_disjoint hdu, ← hK, ← hUF,
            Finset.card_union_of_disjoint hFN]
          exact Nat.add_lt_add_left hcard _
        exact (ih (F ∪ U).card hsmall (F ∪ U) rfl).2 j hj
      have hNcard : N.card ≤ D :=
        (Finset.card_le_card (Finset.inter_subset_right)).trans (hdegree i)
      have hpow : (1 - s) ^ D ≤ (1 - s) ^ N.card :=
        pow_le_pow_of_le_one (sub_nonneg.mpr hs1.le)
          (by linarith) hNcard
      calc
        mass w (B i ∩ avoids B K) ≤ mass w (B i ∩ avoids B F) :=
          mass_mono hw (Set.inter_subset_inter_right _ (avoids_antitone B hFsub))
        _ ≤ s * (1 - s) ^ D * mass w (avoids B F) := hBF
        _ ≤ s * ((1 - s) ^ N.card * mass w (avoids B F)) := by
          have hh := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow hs0.le) (mass_nonneg hw (avoids B F))
          simpa only [mul_assoc] using hh
        _ ≤ s * mass w (avoids B K) := mul_le_mul_of_nonneg_left hchain hs0.le
  exact (hconditional J.card J rfl).1
lemma mass_one_eq_card (A : Set Ω) :
    mass (fun _ : Ω => (1 : ℝ)) A = Nat.card A := by
  classical
  simp [mass, Nat.card_eq_fintype_card, Fintype.card_subtype]
@[simp] lemma mass_one_univ :
    mass (fun _ : Ω => (1 : ℝ)) Set.univ = Fintype.card Ω := by
  classical
  simp [mass]
noncomputable def probability (E : Set Ω) : ℝ :=
  mass (fun _ => (1 : ℝ)) E / Fintype.card Ω
@[simp] lemma probability_univ [Nonempty Ω] :
    probability (Set.univ : Set Ω) = 1 := by
  simp [probability, ne_of_gt Fintype.card_pos]
lemma probability_compl [Nonempty Ω] (E : Set Ω) :
    probability Eᶜ = 1 - probability E := by
  have hd := mass_diff (fun _ : Ω => (1 : ℝ)) Set.univ E
  simp only [← Set.compl_eq_univ_sdiff, Set.inter_univ, mass_one_univ] at hd
  unfold probability
  rw [hd, sub_div, div_self (by exact_mod_cast ne_of_gt Fintype.card_pos)]
lemma probability_eq_of_equiv (E F : Set Ω) (e : E ≃ F) :
    probability E = probability F := by
  unfold probability
  rw [mass_one_eq_card, mass_one_eq_card, Nat.card_congr e]
lemma probability_inter_of_independent [Nonempty Ω] (E F : Set Ω)
    (hind : mass (fun _ : Ω => (1 : ℝ)) (E ∩ F) *
        mass (fun _ : Ω => (1 : ℝ)) Set.univ =
      mass (fun _ : Ω => (1 : ℝ)) E * mass (fun _ : Ω => (1 : ℝ)) F) :
    probability (E ∩ F) = probability E * probability F := by
  have hp : (Fintype.card Ω : ℝ) ≠ 0 := by
    exact_mod_cast ne_of_gt Fintype.card_pos
  simp only [mass_one_univ] at hind
  unfold probability
  field_simp
  exact hind
lemma nonempty_of_mass_pos {w : Ω → ℝ} {E : Set Ω} (h : 0 < mass w E) :
    E.Nonempty := by
  by_contra hn
  have he := Set.not_nonempty_iff_eq_empty.mp hn
  simp [he] at h
lemma local_parameter (D : ℕ) (p : ℝ)
    (hp : 4 * ((D : ℝ) + 1) * p ≤ 1) :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧ p ≤ s * (1 - s) ^ D := by
  let s : ℝ := (2 * ((D : ℝ) + 1))⁻¹
  have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have hden : 0 < 2 * ((D : ℝ) + 1) := by positivity
  have hs0 : 0 < s := inv_pos.mpr hden
  have heq : s * (2 * ((D : ℝ) + 1)) = 1 := inv_mul_cancel₀ hden.ne'
  have hsD : 0 ≤ s * D := mul_nonneg hs0.le hD
  have hshalf : s ≤ 1 / 2 := by nlinarith
  have hs1 : s < 1 := by linarith
  have hbern : 1 - (D : ℝ) * s ≤ (1 - s) ^ D := by
    simpa only [sub_eq_add_neg, mul_neg] using
      (one_add_mul_le_pow (a := -s) (by linarith) D)
  have hhalf : (1 : ℝ) / 2 ≤ (1 - s) ^ D := by nlinarith
  have hp' : p ≤ s / 2 := by
    apply (mul_le_mul_iff_right₀ (show 0 < 4 * ((D : ℝ) + 1) by positivity)).mp
    nlinarith [heq]
  refine ⟨s, hs0, hs1, hp'.trans ?_⟩
  nlinarith
end FiniteAvoidance
end GeneralizedStarHeight
end OAI
end

namespace OMA.OpgH2

open Finset
open OAI.GeneralizedStarHeight.FiniteAvoidance
open OMA.R_opg_splitting_a_digraph_with_minimum_outdegree_constraints_R1

/-! ## 1. Counting: the bad event of an edge has density `(r + 1) / 2 ^ r` -/

section Counting

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Splitting a subset into the part inside `T` and the part inside its complement. -/
lemma compl_inter_card_add (A T : Finset V) :
    (A ∩ T).card + (Aᶜ ∩ T).card = T.card := by
  have hun : T = (A ∩ T) ∪ (Aᶜ ∩ T) := by
    ext x
    simp only [mem_union, mem_inter, mem_compl]
    tauto
  have hdisj : Disjoint (A ∩ T) (Aᶜ ∩ T) := by
    rw [disjoint_iff_inter_eq_empty]
    ext x
    simp only [mem_inter, mem_compl]
    tauto
  calc (A ∩ T).card + (Aᶜ ∩ T).card = ((A ∩ T) ∪ (Aᶜ ∩ T)).card :=
        (card_union_of_disjoint hdisj).symm
    _ = T.card := by rw [hun.symm]

/-- The number of subsets of `V` meeting a fixed `r`-set `T` in at most one element, or in all but
at most one element, is at most `2 * (r + 1) * 2 ^ (|V| - r)`. -/
lemma bad_card (T : Finset V) (r : ℕ) (hT : T.card = r) :
    (univ.filter (fun A : Finset V => (A ∩ T).card ≤ 1 ∨ r - 1 ≤ (A ∩ T).card)).card
      ≤ 2 * (r + 1) * 2 ^ (Fintype.card V - r) := by
  classical
  set X : Finset (Finset V) := univ.filter (fun A => (A ∩ T).card ≤ 1) with hX
  set Y : Finset (Finset V) := univ.filter (fun A => r - 1 ≤ (A ∩ T).card) with hY
  have hXY : univ.filter (fun A : Finset V => (A ∩ T).card ≤ 1 ∨ r - 1 ≤ (A ∩ T).card)
      ⊆ X ∪ Y := by
    intro A hA
    rw [Finset.mem_filter] at hA
    rw [Finset.mem_union, hX, hY, Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    exact hA.2
  have hXcard : X.card ≤ (r + 1) * 2 ^ (Fintype.card V - r) := by
    have h := sparse_choices (V := V) T 2
    rw [hT] at h
    have h2 : (∑ i ∈ range 2, r.choose i) = r + 1 := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, Finset.sum_range_succ, Finset.sum_range_one]
      simp [Nat.add_comm]
    rw [h2] at h
    have hXeq : X = univ.filter (fun A : Finset V => (A ∩ T).card < 2) := by
      rw [hX]
      exact filter_congr (fun A _ => by omega)
    rw [hXeq]
    exact h
  have hYcard : Y.card ≤ (r + 1) * 2 ^ (Fintype.card V - r) := by
    have hcompl : Y.card ≤ X.card := by
      refine card_le_card_of_injOn (fun A : Finset V => Aᶜ) ?_ ?_
      · intro A hA
        simp only [Finset.mem_coe, hX, hY, Finset.mem_filter, Finset.mem_univ, true_and] at hA ⊢
        have hc := compl_inter_card_add A T
        omega
      · intro A _ B _ h
        simpa using h
    exact hcompl.trans hXcard
  calc (univ.filter (fun A : Finset V => (A ∩ T).card ≤ 1 ∨ r - 1 ≤ (A ∩ T).card)).card
      ≤ (X ∪ Y).card := card_le_card hXY
    _ ≤ X.card + Y.card := card_union_le X Y
    _ ≤ 2 * (r + 1) * 2 ^ (Fintype.card V - r) := by
        have h : X.card + Y.card ≤ 2 * ((r + 1) * 2 ^ (Fintype.card V - r)) := by omega
        calc X.card + Y.card ≤ 2 * ((r + 1) * 2 ^ (Fintype.card V - r)) := h
          _ = 2 * (r + 1) * 2 ^ (Fintype.card V - r) := by ring

end Counting

/-! ## 2. The local-lemma constants -/

/-- The symmetric local lemma's constant: `s = 1/(D+1)` with `p ≤ s (1-s)^D` needs
`(1 - 1/(D+1))^D ≥ 1/3`. -/
lemma one_sub_inv_pow_ge_third (D : ℕ) (hD : 1 ≤ D) :
    (1 / 3 : ℝ) ≤ (1 - 1 / ((D : ℝ) + 1)) ^ D := by
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hprod : ((1 : ℝ) + 1 / (D : ℝ)) * (1 - 1 / ((D : ℝ) + 1)) = 1 := by
    field_simp
    ring
  have hpow : ((1 : ℝ) + 1 / (D : ℝ)) ^ D * (1 - 1 / ((D : ℝ) + 1)) ^ D = 1 := by
    rw [← mul_pow, hprod, one_pow]
  have hinv : (1 - 1 / ((D : ℝ) + 1)) ^ D = (((1 : ℝ) + 1 / (D : ℝ)) ^ D)⁻¹ := by
    have hb : (1 - 1 / ((D : ℝ) + 1)) ^ D * ((1 : ℝ) + 1 / (D : ℝ)) ^ D = 1 := by
      rw [mul_comm]
      exact hpow
    exact eq_inv_of_mul_eq_one_left hb
  have hlt : ((1 : ℝ) + 1 / (D : ℝ)) ^ D < 3 := by
    have hle : (1 : ℝ) + 1 / (D : ℝ) ≤ Real.exp (1 / (D : ℝ)) := by
      simpa [add_comm] using Real.add_one_le_exp (1 / (D : ℝ))
    have h2 : ((1 : ℝ) + 1 / (D : ℝ)) ^ D ≤ (Real.exp (1 / (D : ℝ))) ^ D :=
      pow_le_pow_left₀ (by positivity) hle D
    have h3 : (Real.exp (1 / (D : ℝ))) ^ D = Real.exp 1 := by
      rw [← Real.exp_nat_mul]
      congr 1
      field_simp
    linarith [Real.exp_one_lt_three]
  have hpos : (0 : ℝ) < ((1 : ℝ) + 1 / (D : ℝ)) ^ D := by positivity
  rw [hinv, show (1 / 3 : ℝ) = 3⁻¹ from by norm_num]
  exact (inv_le_inv₀ (by norm_num) hpos).mpr hlt.le

/-- The local-lemma parameter choice: `p ≤ s (1-s)^D` with `s = 1/(D+1)`, provided
`3(D+1) p ≤ 1`. -/
lemma exists_s (D : ℕ) (p : ℝ) (hD : 1 ≤ D) (hp : 3 * ((D : ℝ) + 1) * p ≤ 1) :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧ p ≤ s * (1 - s) ^ D := by
  refine ⟨1 / ((D : ℝ) + 1), by positivity, ?_, ?_⟩
  · have h2 : (2 : ℝ) ≤ (D : ℝ) + 1 := by
      have h1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
      linarith
    have h3 : 1 / ((D : ℝ) + 1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2
    linarith
  · have hs : (0 : ℝ) < 1 / ((D : ℝ) + 1) := by positivity
    have hp' : p ≤ 1 / (3 * ((D : ℝ) + 1)) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [hp]
    calc p ≤ 1 / (3 * ((D : ℝ) + 1)) := hp'
      _ = 1 / ((D : ℝ) + 1) * (1 / 3) := by field_simp
      _ ≤ 1 / ((D : ℝ) + 1) * (1 - 1 / ((D : ℝ) + 1)) ^ D :=
          mul_le_mul_of_nonneg_left (one_sub_inv_pow_ge_third D hD) hs.le

/-- Cast form of the hypothesis budget `6 (r+1) (r M + 1) ≤ 2^r`. -/
lemma budget (r M : ℕ) (h : 6 * (r + 1) * (r * M + 1) ≤ 2 ^ r) :
    3 * (((r * M : ℕ) : ℝ) + 1) * (2 * ((r : ℝ) + 1) / (2 : ℝ) ^ r) ≤ 1 := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
  rw [← mul_div_assoc, div_le_iff₀ h2]
  have h' : 6 * ((r : ℝ) + 1) * ((r : ℝ) * (M : ℝ) + 1) ≤ (2 : ℝ) ^ r := by
    exact_mod_cast h
  push_cast
  nlinarith


/-! ## 2b. Independence: swapping the `U`-parts of two subsets -/

section Independence

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Swap the parts of `A` and `B` inside `U`. -/
private def swapU (U : Finset V) (A B : Finset V) : Finset V × Finset V :=
  ((A ∩ U) ∪ (B \ U), (B ∩ U) ∪ (A \ U))

private lemma swapU_swapU (U A B : Finset V) :
    swapU U (swapU U A B).1 (swapU U A B).2 = (A, B) := by
  have h1 : ((A ∩ U) ∪ (B \ U)) ∩ U = A ∩ U := by
    ext x
    by_cases hx : x ∈ U <;> simp [Finset.mem_sdiff, hx]
  have h2 : ((B ∩ U) ∪ (A \ U)) ∩ U = B ∩ U := by
    ext x
    by_cases hx : x ∈ U <;> simp [Finset.mem_sdiff, hx]
  have h3 : ((A ∩ U) ∪ (B \ U)) \ U = B \ U := by
    ext x
    by_cases hx : x ∈ U <;> simp [Finset.mem_sdiff, hx]
  have h4 : ((B ∩ U) ∪ (A \ U)) \ U = A \ U := by
    ext x
    by_cases hx : x ∈ U <;> simp [Finset.mem_sdiff, hx]
  simp only [swapU, h1, h2, h3, h4, Finset.union_comm (A ∩ U) (A \ U),
    Finset.union_comm (B ∩ U) (B \ U), Finset.sdiff_union_inter]

private lemma swapU_fst (U A B : Finset V) : (swapU U A B).1 ∩ U = A ∩ U := by
  ext x
  by_cases hx : x ∈ U <;> simp [swapU, Finset.mem_sdiff, hx]

private lemma swapU_snd (U A B : Finset V) : (swapU U A B).2 ∩ U = B ∩ U := by
  ext x
  by_cases hx : x ∈ U <;> simp [swapU, Finset.mem_sdiff, hx]

private lemma swapU_fst_W (U W A B : Finset V) (hUW : Disjoint U W) :
    (swapU U A B).1 ∩ W = B ∩ W := by
  ext x
  by_cases hx : x ∈ U
  · have hxW : x ∉ W := Finset.disjoint_left.mp hUW hx
    simp [swapU, Finset.mem_sdiff, hx, hxW]
  · simp [swapU, Finset.mem_sdiff, hx]

private lemma swapU_snd_W (U W A B : Finset V) (hUW : Disjoint U W) :
    (swapU U A B).2 ∩ W = A ∩ W := by
  ext x
  by_cases hx : x ∈ U
  · have hxW : x ∉ W := Finset.disjoint_left.mp hUW hx
    simp [swapU, Finset.mem_sdiff, hx, hxW]
  · simp [swapU, Finset.mem_sdiff, hx]

/-- The swapping bijection behind the product rule for events that read disjoint sets of
coordinates: `P` only reads coordinates in `U`, `Q` only coordinates in `W`, and `U`, `W` are
disjoint. -/
private noncomputable def swapEquiv (U W : Finset V) (P Q : Finset V → Prop)
    [DecidablePred P] [DecidablePred Q] (hUW : Disjoint U W)
    (hP : ∀ A B : Finset V, A ∩ U = B ∩ U → (P A ↔ P B))
    (hQ : ∀ A B : Finset V, A ∩ W = B ∩ W → (Q A ↔ Q B)) :
    {A : Finset V // P A ∧ Q A} × {B : Finset V // True} ≃
      {A : Finset V // P A} × {B : Finset V // Q B} where
  toFun p :=
    (⟨(swapU U p.1.1 p.2.1).1, (hP _ _ (swapU_fst U p.1.1 p.2.1)).mpr p.1.2.1⟩,
     ⟨(swapU U p.1.1 p.2.1).2, (hQ _ _ (swapU_snd_W U W p.1.1 p.2.1 hUW)).mpr p.1.2.2⟩)
  invFun q :=
    (⟨(swapU U q.1.1 q.2.1).1,
      ⟨(hP _ _ (swapU_fst U q.1.1 q.2.1)).mpr q.1.2,
        (hQ _ _ (swapU_fst_W U W q.1.1 q.2.1 hUW)).mpr q.2.2⟩⟩,
     ⟨(swapU U q.1.1 q.2.1).2, trivial⟩)
  left_inv p := by
    have h := swapU_swapU U p.1.1 p.2.1
    simp only [swapU_fst, swapU_snd, swapU_snd_W U W _ _ hUW, h]
  right_inv q := by
    have h := swapU_swapU U q.1.1 q.2.1
    simp only [swapU_fst, swapU_snd, swapU_snd_W U W _ _ hUW, h]

/-- Product rule: if `P` depends only on the part of the set inside `U`, `Q` only on the part
inside `W`, and `U`, `W` are disjoint, then `P` and `Q` are independent. -/
theorem card_inter_mul (U W : Finset V) (P Q : Finset V → Prop)
    [DecidablePred P] [DecidablePred Q] (hUW : Disjoint U W)
    (hP : ∀ A B : Finset V, A ∩ U = B ∩ U → (P A ↔ P B))
    (hQ : ∀ A B : Finset V, A ∩ W = B ∩ W → (Q A ↔ Q B)) :
    (univ.filter (fun A : Finset V => P A ∧ Q A)).card * Fintype.card (Finset V) =
      (univ.filter P).card * (univ.filter Q).card := by
  classical
  have h := Fintype.card_congr (swapEquiv U W P Q hUW hP hQ)
  rw [Fintype.card_prod, Fintype.card_prod] at h
  rw [Fintype.card_subtype_true] at h
  rw [Fintype.card_subtype, Fintype.card_subtype, Fintype.card_subtype] at h
  exact h

end Independence

/-! ## 3. The local lemma instantiation -/

theorem lll_split {V I : Type*} [Fintype V] [Fintype I] [DecidableEq V]
    (r : ℕ) (S : I → Finset V) (hr : 32 ≤ r) (hcard : ∀ i, (S i).card = r)
    (hinc : ∀ z : V, 6 * (r + 1) * (r * (univ.filter (fun i : I => z ∈ S i)).card + 1) ≤ 2 ^ r) :
    ∃ A : Finset V, ∀ i, 2 ≤ (A ∩ S i).card ∧ 2 ≤ (Aᶜ ∩ S i).card := by
  classical
  rcases isEmpty_or_nonempty I with hI | hI
  · exact ⟨∅, fun i => isEmptyElim i⟩
  obtain ⟨i0⟩ := hI
  obtain ⟨z0, hz0⟩ : (S i0).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    have h0 := hcard i0
    rw [h] at h0
    simp only [Finset.card_empty] at h0
    omega
  have hVr : r ≤ Fintype.card V := by
    calc r = (S i0).card := (hcard i0).symm
      _ ≤ Fintype.card V := Finset.card_le_univ _
  set M : ℕ := univ.sup (fun z : V => (univ.filter (fun i : I => z ∈ S i)).card) with hMdef
  have hMbound : ∀ z : V, (univ.filter (fun i : I => z ∈ S i)).card ≤ M := by
    intro z
    exact Finset.le_sup (f := fun z : V => (univ.filter (fun i : I => z ∈ S i)).card) (mem_univ z)
  have hdeg0 : 1 ≤ (univ.filter (fun i : I => z0 ∈ S i)).card := by
    have hmem : i0 ∈ univ.filter (fun i : I => z0 ∈ S i) := by
      rw [mem_filter]
      exact ⟨mem_univ i0, hz0⟩
    have h := Finset.card_pos.mpr ⟨i0, hmem⟩
    omega
  have hM1 : 1 ≤ M := le_trans hdeg0 (hMbound z0)
  set D : ℕ := r * M with hDdef
  have hD1 : 1 ≤ D := by
    rw [hDdef]
    have : 1 ≤ r * M := Nat.one_le_iff_ne_zero.mpr (by positivity)
    exact this
  obtain ⟨z1, -, hz1⟩ := exists_mem_eq_sup (univ : Finset V) ⟨z0, mem_univ z0⟩
    (fun z : V => (univ.filter (fun i : I => z ∈ S i)).card)
  have hbudget : 6 * (r + 1) * (r * M + 1) ≤ 2 ^ r := by
    have h2 := hinc z1
    have hM : (univ.filter (fun i : I => z1 ∈ S i)).card = M := hz1.symm
    rw [hM] at h2
    exact h2
  have hDp : 3 * ((D : ℝ) + 1) * (2 * ((r : ℝ) + 1) / (2 : ℝ) ^ r) ≤ 1 := by
    rw [hDdef]
    exact budget r M hbudget
  obtain ⟨s, hs0, hs1, hpdensity⟩ := exists_s D (2 * ((r : ℝ) + 1) / (2 : ℝ) ^ r) hD1 hDp
  set B : I → Set (Finset V) :=
    fun i => {A : Finset V | (A ∩ S i).card ≤ 1 ∨ r - 1 ≤ (A ∩ S i).card} with hB
  set Nbr : I → Finset I := fun i => univ.filter (fun j : I => (S i ∩ S j).Nonempty) with hNbr
  have hdegree : ∀ i, (Nbr i).card ≤ D := by
    intro i
    have hsub : Nbr i ⊆ (S i).biUnion (fun z : V => univ.filter (fun j : I => z ∈ S j)) := by
      intro j hj
      rw [hNbr, mem_filter] at hj
      obtain ⟨-, hj2⟩ := hj
      obtain ⟨z, hz⟩ := hj2
      exact mem_biUnion.mpr
        ⟨z, (mem_inter.mp hz).1, mem_filter.mpr ⟨mem_univ j, (mem_inter.mp hz).2⟩⟩
    calc (Nbr i).card ≤ ((S i).biUnion (fun z : V => univ.filter (fun j : I => z ∈ S j))).card :=
          card_le_card hsub
      _ ≤ ∑ z ∈ S i, (univ.filter (fun j : I => z ∈ S j)).card := card_biUnion_le
      _ ≤ ∑ z ∈ S i, M := sum_le_sum (fun z _ => hMbound z)
      _ = (S i).card * M := by
          rw [sum_const, smul_eq_mul]
      _ = D := by rw [hcard i, hDdef, Nat.mul_comm]
  have hbad : ∀ i, mass (fun _ : Finset V => (1 : ℝ)) (B i) ≤
      s * (1 - s) ^ D * mass (fun _ : Finset V => (1 : ℝ)) (Set.univ : Set (Finset V)) := by
    intro i
    have hL : mass (fun _ : Finset V => (1 : ℝ)) (B i) =
        ((univ.filter (fun A : Finset V => (A ∩ S i).card ≤ 1 ∨ r - 1 ≤ (A ∩ S i).card)).card : ℝ) := by
      rw [mass_one_eq_card, Nat.card_eq_fintype_card, Fintype.card_subtype]
      simp [hB]
    have hR : mass (fun _ : Finset V => (1 : ℝ)) (Set.univ : Set (Finset V)) =
        (2 : ℝ) ^ Fintype.card V := by
      rw [mass_one_eq_card, Nat.card_eq_fintype_card]
      simp [Fintype.card_finset]
    have hc := bad_card (S i) r (hcard i)
    have hcR : ((univ.filter (fun A : Finset V => (A ∩ S i).card ≤ 1 ∨ r - 1 ≤ (A ∩ S i).card)).card : ℝ)
        ≤ 2 * ((r : ℝ) + 1) * (2 : ℝ) ^ (Fintype.card V - r) := by
      have h1 : ((univ.filter (fun A : Finset V => (A ∩ S i).card ≤ 1 ∨ r - 1 ≤ (A ∩ S i).card)).card : ℝ)
          ≤ ((2 * (r + 1) * 2 ^ (Fintype.card V - r) : ℕ) : ℝ) := by exact_mod_cast hc
      have h2 : ((2 * (r + 1) * 2 ^ (Fintype.card V - r) : ℕ) : ℝ) =
          2 * ((r : ℝ) + 1) * (2 : ℝ) ^ (Fintype.card V - r) := by push_cast; ring
      linarith
    have hpow : (2 : ℝ) ^ (Fintype.card V - r) * (2 : ℝ) ^ r = (2 : ℝ) ^ Fintype.card V :=
      pow_sub_mul_pow 2 hVr
    have hp2 : 2 * ((r : ℝ) + 1) * (2 : ℝ) ^ (Fintype.card V - r) ≤
        s * (1 - s) ^ D * (2 : ℝ) ^ Fintype.card V := by
      have h1 : 2 * ((r : ℝ) + 1) * (2 : ℝ) ^ (Fintype.card V - r) =
          (2 * ((r : ℝ) + 1) / (2 : ℝ) ^ r) * (2 : ℝ) ^ Fintype.card V := by
        rw [← hpow]
        field_simp
      rw [h1]
      exact mul_le_mul_of_nonneg_right hpdensity (by positivity)
    rw [hL, hR]
    exact hcR.trans hp2
  have hind : ∀ i (J : Finset I), i ∉ J → Disjoint J (Nbr i) →
      mass (fun _ : Finset V => (1 : ℝ)) (B i ∩ avoids B J) *
          mass (fun _ : Finset V => (1 : ℝ)) (Set.univ : Set (Finset V)) =
        mass (fun _ : Finset V => (1 : ℝ)) (B i) *
          mass (fun _ : Finset V => (1 : ℝ)) (avoids B J) := by
    intro i J hiJ hdisj
    set U : Finset V := S i with hU
    set W : Finset V := J.biUnion (fun j : I => S j) with hW
    have hUW : Disjoint U W := by
      rw [Finset.disjoint_left]
      intro z hzU hzW
      rw [hW, mem_biUnion] at hzW
      obtain ⟨j, hjJ, hzj⟩ := hzW
      have hjn : j ∈ Nbr i := by
        rw [hNbr, mem_filter]
        exact ⟨mem_univ j, ⟨z, mem_inter.mpr ⟨by rw [← hU]; exact hzU, hzj⟩⟩⟩
      exact (Finset.disjoint_left.mp hdisj hjJ) hjn
    have hP : ∀ A B : Finset V, A ∩ U = B ∩ U →
        (((A ∩ U).card ≤ 1 ∨ r - 1 ≤ (A ∩ U).card) ↔
          ((B ∩ U).card ≤ 1 ∨ r - 1 ≤ (B ∩ U).card)) := by
      intro A B h
      rw [h]
    have hQ : ∀ A₁ A₂ : Finset V, A₁ ∩ W = A₂ ∩ W →
        (A₁ ∈ avoids B J ↔ A₂ ∈ avoids B J) := by
      intro A₁ A₂ h
      have key : ∀ j, j ∈ J → (A₁ ∈ B j ↔ A₂ ∈ B j) := by
        intro j hj
        have hsub : S j ⊆ W := by
          intro z hz
          rw [hW]
          exact mem_biUnion.mpr ⟨j, hj, hz⟩
        have h1 : A₁ ∩ S j = (A₁ ∩ W) ∩ S j := by
          rw [Finset.inter_assoc, Finset.inter_comm W (S j), Finset.inter_eq_left.mpr hsub]
        have h2 : A₂ ∩ S j = (A₂ ∩ W) ∩ S j := by
          rw [Finset.inter_assoc, Finset.inter_comm W (S j), Finset.inter_eq_left.mpr hsub]
        have hAj : A₁ ∩ S j = A₂ ∩ S j := by
          rw [h1, h2, h]
        show ((A₁ ∩ S j).card ≤ 1 ∨ r - 1 ≤ (A₁ ∩ S j).card) ↔
          ((A₂ ∩ S j).card ≤ 1 ∨ r - 1 ≤ (A₂ ∩ S j).card)
        rw [hAj]
      constructor
      · intro hx j hj
        exact (key j hj).not.mp (hx j hj)
      · intro hx j hj
        exact (key j hj).not.mpr (hx j hj)
    have hmain := card_inter_mul (V := V) U W
      (fun A : Finset V => (A ∩ U).card ≤ 1 ∨ r - 1 ≤ (A ∩ U).card)
      (fun A : Finset V => A ∈ avoids B J) hUW hP hQ
    have hmainR : (((univ.filter (fun A : Finset V =>
          ((A ∩ U).card ≤ 1 ∨ r - 1 ≤ (A ∩ U).card) ∧ A ∈ avoids B J)).card : ℝ) *
        (Fintype.card (Finset V) : ℝ) =
      ((univ.filter (fun A : Finset V =>
          (A ∩ U).card ≤ 1 ∨ r - 1 ≤ (A ∩ U).card)).card : ℝ) *
        ((univ.filter (fun A : Finset V => A ∈ avoids B J)).card : ℝ)) := by
      exact_mod_cast hmain
    have h3 : mass (fun _ : Finset V => (1 : ℝ)) (B i ∩ avoids B J) =
        (((univ.filter (fun A : Finset V =>
          ((A ∩ U).card ≤ 1 ∨ r - 1 ≤ (A ∩ U).card) ∧ A ∈ avoids B J)).card : ℝ)) := by
      rw [mass_one_eq_card, Nat.card_eq_fintype_card, Fintype.card_subtype]
      simp [hB, hU, Set.mem_inter_iff]
    have h1 : mass (fun _ : Finset V => (1 : ℝ)) (B i) =
        (((univ.filter (fun A : Finset V =>
          (A ∩ U).card ≤ 1 ∨ r - 1 ≤ (A ∩ U).card)).card : ℝ)) := by
      rw [mass_one_eq_card, Nat.card_eq_fintype_card, Fintype.card_subtype]
      simp [hB, hU]
    have h4 : mass (fun _ : Finset V => (1 : ℝ)) (avoids B J) =
        (((univ.filter (fun A : Finset V => A ∈ avoids B J)).card : ℝ)) := by
      rw [mass_one_eq_card, Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [h3, h1, h4, mass_one_univ]
    exact hmainR
  have hpos := local_lemma (fun _ : Finset V => (1 : ℝ)) (fun _ => zero_le_one)
    (by rw [mass_one_eq_card, Nat.card_eq_fintype_card]; positivity) B Nbr D s hs0 hs1
    hdegree hbad hind univ
  obtain ⟨A, hA⟩ := nonempty_of_mass_pos hpos
  refine ⟨A, fun i => ?_⟩
  have hi : A ∉ B i := hA i (mem_univ i)
  rw [hB] at hi
  simp only [Set.mem_ofPred_eq, not_or, not_le] at hi
  have hc := compl_inter_card_add A (S i)
  have hr' := hcard i
  exact ⟨by omega, by omega⟩

end OMA.OpgH2

theorem OMA.solution : OMA.R_opg_splitting_a_digraph_with_minimum_outdegree_constraints_R1.H2 :=
  fun V I _ _ _ r S hr hcard hinc => OMA.OpgH2.lll_split r S hr hcard hinc
