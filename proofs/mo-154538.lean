import OMAStatements.S_mo_154538
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators NNReal ENNReal
open OMA.S_mo_154538

section
variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma cr_nn (M : Model V) (s t : Finset V) : 0 ≤ changeRate M s t := by
  classical
  refine add_nonneg (Finset.sum_nonneg fun _ _ => by split <;> positivity)
    (Finset.sum_nonneg fun _ _ => ?_)
  split
  · exact Finset.sum_nonneg fun _ _ => by split <;> positivity
  · rfl

private lemma er_nn (M : Model V) (s : Finset V) : 0 ≤ exitRate M s :=
  Finset.sum_nonneg fun t _ => cr_nn M s t

private lemma ck_pos (M : Model V) : 0 < clockRate M := by
  have : 0 ≤ ∑ s, exitRate M s := Finset.sum_nonneg fun s _ => er_nn M s
  unfold clockRate; linarith

private lemma tr_nn (M : Model V) (s t : Finset V) : 0 ≤ transition M s t := by
  have h : exitRate M s ≤ clockRate M := by
    have := Finset.single_le_sum (fun u _ => er_nn M u) (Finset.mem_univ s); unfold clockRate; linarith
  exact div_nonneg (add_nonneg (cr_nn M s t) (by split; linarith; rfl)) (ck_pos M).le

private lemma tr_sum (M : Model V) (s : Finset V) : ∑ t, transition M s t = 1 := by
  classical
  simp only [transition, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [← exitRate, add_sub_cancel, mul_inv_cancel₀ (ck_pos M).ne']
end

section
variable {S : Type*} [Fintype S]

private lemma st_mono {K : S → S → ℝ} (hK : ∀ s t, 0 ≤ K s t) {f g : S → ℝ}
    (h : ∀ s, f s ≤ g s) (s : S) : step K f s ≤ step K g s :=
  Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (h t) (hK s t)

private lemma st_sum {ι : Type*} (K : S → S → ℝ) (a : Finset ι) (f : ι → S → ℝ) (s : S) :
    step K (fun t => ∑ n ∈ a, f n t) s = ∑ n ∈ a, step K (f n) s := by
  simp only [step, Finset.mul_sum]; exact Finset.sum_comm

private lemma st_tsum (K : S → S → ℝ) {f : ℕ → S → ℝ} (hf : ∀ s, Summable (fun n => f n s)) (s : S) :
    Summable (fun n => step K (f n) s) ∧ (∑' n, step K (f n) s) = step K (fun t => ∑' n, f n t) s := by
  have h t : Summable (fun n => K s t * f n t) := (hf t).mul_left _
  exact ⟨(hasSum_sum fun t _ => (h t).hasSum).summable, by
    unfold step; rw [Summable.tsum_finsetSum fun t _ => h t]
    exact Finset.sum_congr rfl fun t _ => (hf t).tsum_mul_left _⟩

private lemma sup_nn {P : S → S → ℝ} {A : S → Prop} (hP : ∀ s t, 0 ≤ P s t)
    (h1 : ∀ s, ∑ t, P s t = 1) (hs : ∀ s, ∃ t, Reach P s t ∧ ¬ A t)
    {f : S → ℝ} (hf : ∀ s, step (stopped P A) f s ≤ f s) : ∀ s, 0 ≤ f s := by
  classical
  intro s; by_contra! h
  obtain ⟨m, _, hm⟩ := Finset.exists_min_image Finset.univ f ⟨s, Finset.mem_univ s⟩
  have hmn x : f m ≤ f x := hm x (Finset.mem_univ x)
  have hlt : f m < 0 := (hmn s).trans_lt h
  have hb x (hx : ¬ A x) : 0 ≤ f x := by simpa [step, stopped, hx] using hf x
  obtain ⟨t, hp, ht⟩ := hs m
  suffices f t = f m from (hb t ht).not_gt (this ▸ hlt)
  clear ht
  induction hp with
  | refl => rfl
  | @tail x y _ hxy ih =>
    have hax : A x := by_contra fun hx => (hb x hx).not_gt (ih ▸ hlt)
    have hsum : ∑ z, P x z * (f z - f m) ≤ 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h1 x, one_mul]
      have hx := hf x; simp only [step, stopped, hax, ↓reduceIte] at hx; linarith
    have hy := (Finset.single_le_sum (fun z _ => mul_nonneg (hP x z) (sub_nonneg.2 (hmn z)))
      (Finset.mem_univ y)).trans hsum
    linarith [nonpos_of_mul_nonpos_right hy hxy, hmn y]

private lemma solve {P : S → S → ℝ} {A : S → Prop} (hP : ∀ s t, 0 ≤ P s t)
    (h1 : ∀ s, ∑ t, P s t = 1) (hs : ∀ s, ∃ t, Reach P s t ∧ ¬ A t) (r : S → ℝ) :
    ∃! f : S → ℝ, ∀ s, f s = r s + step (stopped P A) f s := by
  let K := stopped P A
  let L : (S → ℝ) →ₗ[ℝ] (S → ℝ) := LinearMap.id - Matrix.mulVecLin (Matrix.of K)
  have hL (f : S → ℝ) (s : S) : L f s = f s - step K f s := rfl
  have hle {f g : S → ℝ} (h : L f = L g) (s : S) : g s ≤ f s :=
    sub_nonneg.1 (sup_nn hP h1 hs (f := f - g) (fun t => by
      have ht : L (f - g) t = 0 := by simp [h]
      rw [hL] at ht; linarith) s)
  have hinj : Function.Injective L := fun _ _ h => funext fun s => le_antisymm (hle h.symm s) (hle h s)
  obtain ⟨f, hf⟩ := (LinearMap.injective_iff_surjective.1 hinj) r
  exact ⟨f, fun s => by have := congrFun hf s; rw [hL] at this; linarith,
    fun g hg => hinj (hf.symm ▸ funext fun s => by rw [hL]; linarith [hg s])⟩

private lemma tk_nn {K : S → S → ℝ} (hK : ∀ s t, 0 ≤ K s t) {r : S → ℝ} (hr : ∀ s, 0 ≤ r s) :
    ∀ n s, 0 ≤ tickReward K r n s
  | 0, s => hr s
  | n + 1, s => Finset.sum_nonneg fun t _ => mul_nonneg (hK s t) (tk_nn hK hr n t)

private lemma tk_ser {K : S → S → ℝ} {r f : S → ℝ} (hK : ∀ s t, 0 ≤ K s t)
    (hr : ∀ s, 0 ≤ r s) (hf : ∀ s, 0 ≤ f s) (heq : ∀ s, f s = r s + step K f s) :
    (∀ s, Summable (fun n => tickReward K r n s)) ∧
      (∀ s, (∑' n, tickReward K r n s) = r s + step K (fun t => ∑' n, tickReward K r n t) s) := by
  have hb (n : ℕ) (s : S) : ∑ j ∈ Finset.range n, tickReward K r j s ≤ f s := by
    induction n generalizing s with
    | zero => simpa using hf s
    | succ n ih =>
      rw [Finset.sum_range_succ']; simp only [tickReward, ← st_sum]
      linarith [st_mono hK ih s, heq s]
  have hs s := summable_of_sum_range_le (fun n => tk_nn hK hr n s) (fun n => hb n s)
  exact ⟨hs, fun s => (hs s).tsum_eq_zero_add.trans (congrArg (r s + ·) (st_tsum K hs s).2)⟩

private lemma mom_ser {K : S → S → ℝ} {r h m : S → ℝ} {c : ℝ} (hK : ∀ s t, 0 ≤ K s t)
    (hr : ∀ s, 0 ≤ r s) (hc : 0 ≤ c) (hh : ∀ s, Summable (fun n => tickReward K r n s))
    (hv : ∀ s, (∑' n, tickReward K r n s) = h s) (hm : ∀ s, 0 ≤ m s)
    (hme : ∀ s, m s = c * step K h s + step K m s) :
    (∀ s, Summable (fun n : ℕ => (n : ℝ) * c * tickReward K r n s)) ∧
      (∀ s, (∑' n : ℕ, (n : ℝ) * c * tickReward K r n s) =
        c * step K h s + step K (fun t => ∑' n : ℕ, (n : ℝ) * c * tickReward K r n t) s) := by
  let q (n : ℕ) (s : S) := (n : ℝ) * c * tickReward K r n s
  have hqs n s : q (n + 1) s = c * step K (tickReward K r n) s + step K (q n) s := by
    simp only [q, tickReward, Nat.cast_succ, step, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hb (n : ℕ) (s : S) : ∑ j ∈ Finset.range n, q j s ≤ m s := by
    induction n generalizing s with
    | zero => simpa using hm s
    | succ n ih =>
      rw [Finset.sum_range_succ']; simp only [q, Nat.cast_zero, zero_mul, add_zero]
      simp_rw [show ∀ j, (j + 1 : ℕ) * c * tickReward K r (j + 1) s =
        c * step K (tickReward K r j) s + step K (q j) s from fun j => hqs j s]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← st_sum, ← st_sum]
      have hp t : ∑ j ∈ Finset.range n, tickReward K r j t ≤ h t :=
        hv t ▸ (hh t).sum_le_tsum _ fun j _ => tk_nn hK hr j t
      have := mul_le_mul_of_nonneg_left (st_mono hK hp s) hc
      linarith [st_mono hK ih s, hme s]
  have hq s : Summable (fun n => q n s) :=
    summable_of_sum_range_le (fun n => mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hc) (tk_nn hK hr n s))
      (fun n => hb n s)
  refine ⟨hq, fun s => ?_⟩
  have h1 := st_tsum K hh s; have h2 := st_tsum K hq s
  change (∑' n, q n s) = _
  rw [(hq s).tsum_eq_zero_add, show q 0 s = 0 by simp [q], zero_add]
  simp_rw [hqs]
  rw [(h1.1.mul_left c).tsum_add h2.1, h1.1.tsum_mul_left, h1.2, h2.2, funext hv]
end

theorem OMA.solution : type_of% @OMA.S_mo_154538.main := by
  classical
  intro V _ _ M initial _ he i
  let c := (clockRate M)⁻¹
  have hc : 0 ≤ c := inv_nonneg.2 (ck_pos M).le
  have hstop {A : Finset V → Prop} (ha : ∀ s, A s → live M initial s) s :
      ∃ t, Reach (transition M) s t ∧ ¬ A t :=
    if hs : A s then ⟨∅, he s (ha s hs).1, fun h => (ha ∅ h).2 rfl⟩ else ⟨s, .refl, hs⟩
  have hsA := hstop (A := live M initial) fun _ h => h
  have hsB := hstop (A := fun s => live M initial s ∧ i ∉ s) fun _ h => h.1
  have hst {A : Finset V → Prop} s t : 0 ≤ stopped (transition M) A s t := by
    unfold stopped; split_ifs; exact tr_nn M s t; rfl
  have hinf s : 0 ≤ infected i s := by unfold infected; split <;> positivity
  obtain ⟨u, hu, huu⟩ := solve (tr_nn M) (tr_sum M) hsA (occupationReward M i)
  obtain ⟨h, hh, hhu⟩ := solve (tr_nn M) (tr_sum M) hsB (infected i)
  obtain ⟨m, hm, hmu⟩ := solve (tr_nn M) (tr_sum M) hsB (fun s => c * step (hittingKernel M initial i) h s)
  have hun : ∀ s, 0 ≤ u s := sup_nn (tr_nn M) (tr_sum M) hsA fun s => by
    have := hu s; unfold occupationReward at this; linarith [mul_nonneg hc (hinf s)]
  have hhn : ∀ s, 0 ≤ h s := sup_nn (tr_nn M) (tr_sum M) hsB fun s => by linarith [hh s, hinf s]
  have hmn : ∀ s, 0 ≤ m s := sup_nn (tr_nn M) (tr_sum M) hsB fun s => by
    have : 0 ≤ step (hittingKernel M initial i) h s :=
      Finset.sum_nonneg fun t _ => mul_nonneg (hst (A := fun s => live M initial s ∧ i ∉ s) s t) (hhn t)
    have hms := hm s
    change step (hittingKernel M initial i) m s ≤ m s
    change m s = c * step (hittingKernel M initial i) h s + step (hittingKernel M initial i) m s at hms
    linarith [mul_nonneg hc this]
  have hle : ∀ s, h s ≤ 1 := fun s => sub_nonneg.1 (sup_nn (tr_nn M) (tr_sum M) hsB (f := fun t => 1 - h t) (fun s => by
    have hb : infected i s + step (hittingKernel M initial i) (fun _ => 1) s ≤ 1 := by
      by_cases hs : live M initial s ∧ i ∉ s
      · simp [hittingKernel, stopped, hs, infected, step, tr_sum]
      · have hz t : hittingKernel M initial i s t = 0 := by unfold hittingKernel stopped; exact if_neg hs
        by_cases hi : i ∈ s <;> simp [infected, hi, step, hz]
    have hd : step (hittingKernel M initial i) (fun t => 1 - h t) s =
        step (hittingKernel M initial i) (fun _ => 1) s - step (hittingKernel M initial i) h s := by
      simp only [step, mul_sub, Finset.sum_sub_distrib]
    have hhs : h s = infected i s + step (hittingKernel M initial i) h s := hh s
    change step (hittingKernel M initial i) (fun t => 1 - h t) s ≤ 1 - h s
    linarith) s)
  obtain ⟨us, ue⟩ := tk_ser hst (fun s => mul_nonneg hc (hinf s)) hun hu
  obtain ⟨hs, heq⟩ := tk_ser hst hinf hhn hh
  have uv := huu _ ue; have hv := hhu _ heq
  obtain ⟨ms, me⟩ := mom_ser hst hinf hc hs (congrFun hv) hmn hm
  have mv := hmu _ me
  refine ⟨(u, h, m), ⟨hu, hh, hm⟩, ?_, us initial, hs initial, ms initial, hhn initial, hle initial,
    (congrFun uv initial).symm, (congrFun hv initial).symm, (congrFun mv initial).symm, ?_⟩
  · rintro ⟨u', h', m'⟩ ⟨hu', hh', hm'⟩
    have hh'e := hhu h' hh'; rw [hh'e] at hm'; rw [huu u' hu', hh'e, hmu m' hm']
  · unfold expectedFirstHit everInfected firstHitMoment firstHitAt hittingKernel
    rw [congrFun hv initial, congrFun mv initial]
