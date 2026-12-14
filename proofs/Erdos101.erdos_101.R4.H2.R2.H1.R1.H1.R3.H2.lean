import OMAReductions.R_Erdos101_erdos_101_R4_H2_R2_H1_R1_H1_R3
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic
import Mathlib.Tactic.Ring

-- Step Erdos101.erdos_101.R4.H2.R2.H1.R1.H1.R3.H2: hypothesis H2 of reduction Erdos101.erdos_101.R4.H2.R2.H1.R1.H1.R3
-- Credit: @YevhenDiachenko0 (retargeted copy; the proof itself is the merged main proof cited below)
-- H2 has the same text as hypothesis H2 of reduction Erdos101.erdos_101.R4.H2.R2.H1.R1.H1.R2, proved on main.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos101.erdos_101.R4.H2.R2.H1.R1.H1.R2.H2.lean

/-! Count polynomial-dependent tuples by their first linear dependence. -/

namespace E101TupleRank

/-- A square family annihilated by a nonzero functional has a vector
in the span of the vectors that precede it. -/
theorem pivot_of_kernel {κ : Type} [Fintype κ] {m : ℕ}
    (hm : m = Fintype.card κ) (v : Fin m → κ → ℝ)
    (L : (κ → ℝ) →ₗ[ℝ] ℝ) (hL : L ≠ 0) (hzero : ∀ j, L (v j) = 0) :
    ∃ i : Fin m, v i ∈ Submodule.span ℝ (v '' {j | j < i}) := by
  classical
  have hli : ¬ LinearIndependent ℝ v := by
    intro hi
    have hspan : Submodule.span ℝ (Set.range v) ≤ L.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j, rfl⟩
      exact LinearMap.mem_ker.mpr (hzero j)
    have htop := hi.span_eq_top_of_card_eq_finrank' (by
      rw [Fintype.card_fin, Module.finrank_fintype_fun_eq_card, hm])
    rw [htop, top_le_iff] at hspan
    exact hL (LinearMap.ker_eq_top.mp hspan)
  obtain ⟨g, hsum, j, hj⟩ := Fintype.not_linearIndependent_iff.mp hli
  let J : Finset (Fin m) := Finset.univ.filter (fun j => g j ≠ 0)
  have hJ : J.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  let i := J.max' hJ
  have hi : i ∈ J := Finset.max'_mem J hJ
  have hgi : g i ≠ 0 := (Finset.mem_filter.mp hi).2
  refine ⟨i, ?_⟩
  let S := Submodule.span ℝ (v '' {j | j < i})
  let w : κ → ℝ := ∑ j ∈ Finset.univ.erase i, g j • v j
  have hw : w ∈ S := by
    apply S.sum_mem
    intro a ha
    by_cases hga : g a = 0
    · simp [hga]
    · have haJ : a ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ a, hga⟩
      have hai : a < i := lt_of_le_of_ne (Finset.le_max' J a haJ) ((Finset.mem_erase.mp ha).1)
      exact S.smul_mem (g a) (Submodule.subset_span ⟨a, hai, rfl⟩)
  have hrel : g i • v i + w = 0 := by
    rw [add_comm, show w + g i • v i = ∑ j, g j • v j from
      Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    exact hsum
  have hpivot : g i • v i ∈ S := by
    rw [eq_neg_of_add_eq_zero_left hrel]
    exact S.neg_mem hw
  have hp := S.smul_mem (g i)⁻¹ hpivot
  simpa only [smul_smul, inv_mul_cancel₀ hgi, one_smul] using hp

end E101TupleRank

open scoped BigOperators

namespace E101TupleRank

/-- Monomial coordinate box for a bivariate polynomial of total degree at most d. -/
abbrev Exponent (d : ℕ) := Fin 2 → Fin (d + 1)

private noncomputable def exponentFinsupp (d : ℕ) : Exponent d ↪ (Fin 2 →₀ ℕ) where
  toFun a := Finsupp.equivFunOnFinite.symm fun i => (a i).val
  inj' := by
    intro a b h
    funext i
    exact Fin.ext (DFunLike.congr_fun h i)

noncomputable def evaluationVector (d : ℕ) (p : Fin 2 → ℝ) : Exponent d → ℝ :=
  fun a => ∏ i, p i ^ (a i).val

noncomputable def coefficientFunctional (d : ℕ) (F : MvPolynomial (Fin 2) ℝ) :
    (Exponent d → ℝ) →ₗ[ℝ] ℝ where
  toFun v := ∑ a, F.coeff (exponentFinsupp d a) * v a
  map_add' v w := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

private theorem support_in_box (d : ℕ) (F : MvPolynomial (Fin 2) ℝ) (hD : F.totalDegree ≤ d) :
    F.support ⊆ Finset.univ.map (exponentFinsupp d) := by
  intro s hs
  have h := (MvPolynomial.le_totalDegree hs).trans hD
  rw [Finsupp.sum_fintype s (fun _ n => n) (fun _ => rfl)] at h
  let a (i : Fin 2) : Fin (d + 1) :=
    ⟨s i, Nat.lt_succ_of_le
      ((Finset.single_le_sum (fun j _ => Nat.zero_le (s j)) (Finset.mem_univ i)).trans h)⟩
  exact Finset.mem_map.mpr ⟨a, Finset.mem_univ a, by ext i; rfl⟩

theorem coefficientFunctional_evaluate (d : ℕ) (F : MvPolynomial (Fin 2) ℝ)
    (hD : F.totalDegree ≤ d) (p : Fin 2 → ℝ) :
    coefficientFunctional d F (evaluationVector d p) = MvPolynomial.eval p F := by
  classical
  rw [MvPolynomial.eval_eq']
  change (∑ a : Exponent d, F.coeff (exponentFinsupp d a) * ∏ i, p i ^ (a i).val) = _
  calc
    _ = ∑ s ∈ Finset.univ.map (exponentFinsupp d), F.coeff s * ∏ i, p i ^ s i := by
      exact (Finset.sum_map Finset.univ (exponentFinsupp d)
        (fun s => F.coeff s * ∏ i, p i ^ s i)).symm
    _ = _ := (Finset.sum_subset (support_in_box d F hD) (by
      intro s _ hs
      simp [MvPolynomial.notMem_support_iff.mp hs])).symm

theorem coefficientFunctional_ne_zero (d : ℕ) (F : MvPolynomial (Fin 2) ℝ)
    (hF : F ≠ 0) (hD : F.totalDegree ≤ d) : coefficientFunctional d F ≠ 0 := by
  classical
  obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.mpr hF
  obtain ⟨a, _, ha⟩ := Finset.mem_map.mp (support_in_box d F hD hs)
  intro h
  have hv := LinearMap.congr_fun h (fun b => if b = a then (1 : ℝ) else 0)
  apply MvPolynomial.mem_support_iff.mp hs
  simpa [coefficientFunctional, mul_ite, ha] using hv

end E101TupleRank

namespace E101TupleRank

open scoped BigOperators Classical

/-- If each bad tuple has a distinguished coordinate and every fiber of
that coordinate admits at most `b * n` local choices, a union bound over
coordinates gives at most `m * b * n^m` bad tuples. -/
theorem count_bad_tuples {α : Type} [DecidableEq α]
    (T : Finset α) (m n : ℕ) (b : ℝ) (hT : T.card ≤ n) (hb : 0 ≤ b)
    (Bad : (Fin m → α) → Prop) (Local : Fin m → (Fin m → α) → Prop)
    (hcover : ∀ t, Bad t → ∃ i, Local i t)
    (hlocal : ∀ i t, Local i t → ∃ U : Finset α, (U.card : ℝ) ≤ b * (n : ℝ) ∧
      ∀ s, (∀ j, s j ∈ T) → (∀ j, j ≠ i → s j = t j) → Local i s → s i ∈ U) :
    (((Fintype.piFinset (fun _ : Fin m => T)).filter Bad).card : ℝ) ≤
      (m : ℝ) * b * (n : ℝ)^m := by
  classical
  cases m with
  | zero =>
      have hempty : (Fintype.piFinset (fun _ : Fin 0 => T)).filter Bad = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        intro t _ ht
        obtain ⟨i, _⟩ := hcover t ht
        exact Fin.elim0 i
      rw [hempty]
      simp
  | succ k =>
      let A : Finset (Fin (k + 1) → α) := Fintype.piFinset (fun _ => T)
      let B : Finset (Fin k → α) := Fintype.piFinset (fun _ => T)
      let S (i : Fin (k + 1)) := A.filter (Local i)
      have hcoverSet : A.filter Bad ⊆ Finset.univ.biUnion S := by
        intro t ht
        obtain ⟨hA,hbad⟩ := Finset.mem_filter.mp ht
        obtain ⟨i,hi⟩ := hcover t hbad
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨hA,hi⟩⟩
      have hB : (B.card : ℝ) ≤ (n : ℝ)^k := by
        have hBn : B.card ≤ n^k := by
          rw [show B.card = T.card^k from Fintype.card_piFinset_const T k]
          exact Nat.pow_le_pow_left hT k
        exact_mod_cast hBn
      have hS (i : Fin (k + 1)) : ((S i).card : ℝ) ≤ b * (n : ℝ)^(k + 1) := by
        let proj (t : Fin (k + 1) → α) : Fin k → α := fun j => t (i.succAbove j)
        have hproj : (↑(S i) : Set (Fin (k + 1) → α)).MapsTo proj (↑B : Set (Fin k → α)) := by
          intro t ht
          change t ∈ A.filter (Local i) at ht
          exact Fintype.mem_piFinset.mpr fun j =>
            Fintype.mem_piFinset.mp (show t ∈ A from (Finset.mem_filter.mp ht).1) (i.succAbove j)
        have hF (u : Fin k → α) :
            (((S i).filter (fun t => proj t = u)).card : ℝ) ≤ b * (n : ℝ) := by
          let F := (S i).filter (fun t => proj t = u)
          change (F.card : ℝ) ≤ b * (n : ℝ)
          by_cases hne : F.Nonempty
          · obtain ⟨t,ht⟩ := hne
            have htF : t ∈ (S i).filter (fun s => proj s = u) := ht
            have htLocal : Local i t := (Finset.mem_filter.mp (Finset.mem_filter.mp htF).1).2
            obtain ⟨U,hU,hcapture⟩ := hlocal i t htLocal
            have hdata (s : Fin (k + 1) → α) (hs : s ∈ F) :
                (∀ j, s j ∈ T) ∧ Local i s ∧ ∀ j, j ≠ i → s j = t j := by
              have hsF : s ∈ (S i).filter (fun v => proj v = u) := hs
              obtain ⟨hsS,hsu⟩ := Finset.mem_filter.mp hsF
              obtain ⟨hsA,hsLocal⟩ := Finset.mem_filter.mp (show s ∈ A.filter (Local i) from hsS)
              refine ⟨Fintype.mem_piFinset.mp hsA,hsLocal,?_⟩
              intro j hj
              obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq hj
              exact congrFun (hsu.trans (Finset.mem_filter.mp htF).2.symm) l
            have hcard : F.card ≤ U.card := by
              apply Finset.card_le_card_of_injOn (fun s => s i)
              · intro s hs
                obtain ⟨hsT,hsLoc,hsEq⟩ := hdata s hs
                exact hcapture s hsT hsEq hsLoc
              · intro x hx y hy he
                funext j
                by_cases hj : j = i
                · simpa only [hj] using he
                · exact ((hdata x hx).2.2 j hj).trans (((hdata y hy).2.2 j hj).symm)
            exact (Nat.cast_le.mpr hcard).trans hU
          · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
            simpa only [Finset.card_empty, Nat.cast_zero] using
              mul_nonneg hb (Nat.cast_nonneg n)
        rw [Finset.card_eq_sum_card_fiberwise hproj, Nat.cast_sum]
        calc
          _ ≤ ∑ _u ∈ B, b * (n : ℝ) := Finset.sum_le_sum fun u _ => hF u
          _ = (B.card : ℝ) * (b * (n : ℝ)) := by simp
          _ ≤ (n : ℝ)^k * (b * (n : ℝ)) :=
            mul_le_mul_of_nonneg_right hB (mul_nonneg hb (Nat.cast_nonneg n))
          _ = b * (n : ℝ)^(k + 1) := by rw [pow_succ]; ring
      have hsum : (A.filter Bad).card ≤ ∑ i : Fin (k + 1), (S i).card :=
        (Finset.card_le_card hcoverSet).trans Finset.card_biUnion_le
      change ((A.filter Bad).card : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * b * (n : ℝ)^(k + 1)
      calc
        _ ≤ ((∑ i : Fin (k + 1), (S i).card : ℕ) : ℝ) := Nat.cast_le.mpr hsum
        _ ≤ ∑ _i : Fin (k + 1), b * (n : ℝ)^(k + 1) := by
          rw [Nat.cast_sum]
          exact Finset.sum_le_sum fun i _ => hS i
        _ = _ := by simp [mul_assoc]

end E101TupleRank

open EuclideanGeometry MvPolynomial E101TupleRank
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R4_H2_R2_H1_R1_H1_R3.H2 := by
  intro d c hc
  let m := (d + 1)^2
  have hm : 0 < m := by dsimp [m]; positivity
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hcard : m = Fintype.card (Exponent d) := by
    simp [m, Exponent]
  let b := c / (2 * (m : ℝ))
  have hb : 0 < b := div_pos hc (mul_pos (by norm_num) hmR)
  refine ⟨b, hb, ?_⟩
  intro n T hn hmany
  by_cases hz : n = 0
  · subst n
    exact ⟨1, one_ne_zero, by simp, by simp⟩
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hz
  by_contra hnone
  have hsmall (F : MvPolynomial (Fin 2) ℝ) (hF : F ≠ 0) (hD : F.totalDegree ≤ d) :
      ((T.filter (fun p => eval (fun i => p i) F = 0)).card : ℝ) < b * (n : ℝ) :=
    lt_of_not_ge (fun h => hnone ⟨F, hF, hD, h⟩)
  let Bad : (Fin m → ℝ²) → Prop := fun t =>
    ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
      ∀ j, eval (fun a => t j a) F = 0
  let vec : ℝ² → Exponent d → ℝ := fun p => evaluationVector d (fun a => p a)
  let Local : Fin m → (Fin m → ℝ²) → Prop := fun i t =>
    (∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
      ∀ j < i, eval (fun a => t j a) F = 0) ∧
    vec (t i) ∈ Submodule.span ℝ ((fun j => vec (t j)) '' {j | j < i})
  have hcover : ∀ t, Bad t → ∃ i, Local i t := by
    intro t ht
    obtain ⟨F, hF, hD, hrows⟩ := ht
    let L := coefficientFunctional d F
    have hl (j : Fin m) : L (vec (t j)) = 0 := by
      rw [show L (vec (t j)) = eval (fun a => t j a) F from
        coefficientFunctional_evaluate d F hD _]
      exact hrows j
    obtain ⟨i, hmem⟩ := pivot_of_kernel hcard (fun j => vec (t j)) L
      (coefficientFunctional_ne_zero d F hF hD) hl
    exact ⟨i, ⟨F, hF, hD, fun j _ => hrows j⟩, hmem⟩
  have hlocal : ∀ i t, Local i t → ∃ U : Finset ℝ²,
      (U.card : ℝ) ≤ b * (n : ℝ) ∧
      ∀ s, (∀ j, s j ∈ T) → (∀ j, j ≠ i → s j = t j) →
        Local i s → s i ∈ U := by
    intro i t ht
    obtain ⟨⟨F, hF, hD, hprefix⟩, _⟩ := ht
    refine ⟨T.filter (fun p => eval (fun j => p j) F = 0), (hsmall F hF hD).le, ?_⟩
    intro s hs hsame hlocal_s
    let L := coefficientFunctional d F
    have hspan : Submodule.span ℝ ((fun j => vec (s j)) '' {j | j < i}) ≤ L.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j, hj, rfl⟩
      change j < i at hj
      apply LinearMap.mem_ker.mpr
      rw [show L (vec (s j)) = eval (fun a => s j a) F from
        coefficientFunctional_evaluate d F hD _]
      rw [hsame j (ne_of_lt hj)]
      exact hprefix j hj
    have hz' := LinearMap.mem_ker.mp (hspan hlocal_s.2)
    rw [show L (vec (s i)) = eval (fun a => s i a) F from
      coefficientFunctional_evaluate d F hD _] at hz'
    exact Finset.mem_filter.mpr ⟨hs i, hz'⟩
  have hcount := count_bad_tuples T m n b hn hb.le Bad Local hcover hlocal
  have hmany' : c * (n : ℝ)^m ≤ (((Fintype.piFinset (fun _ : Fin m => T)).filter Bad).card : ℝ) :=
    hmany
  have hb_eq : (m : ℝ) * b = c / 2 := by
    dsimp [b]
    field_simp [hmR.ne']
  rw [hb_eq] at hcount
  have hpow : 0 < (n : ℝ)^m := pow_pos hnpos _
  have hlt : c / 2 * (n : ℝ)^m < c * (n : ℝ)^m :=
    mul_lt_mul_of_pos_right (by linarith only [hc]) hpow
  exact (not_lt_of_ge hmany') (hcount.trans_lt hlt)
