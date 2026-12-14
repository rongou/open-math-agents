import OMAReductions.R_oeis_a399903_R1
import Mathlib

/-!
Existence for the greedy construction in Dębski et al., *Finite and infinite
barrycades* (arXiv:2609.18476). An injective sequence of natural numbers
eventually exceeds any fixed bound. Thus adding one old row can at worst
spoil one half of a sufficiently late empty interval of twice the desired size.
-/
-- Credit: @DTitovAI

open OMA.S_oeis_a399903 Filter

private def Gaps (P : ℕ → Prop) : Prop :=
  ∀ L N : ℕ, ∃ a ≥ N, ∀ y : ℕ, a ≤ y → y ≤ a + L → P y

private lemma room (u : ℕ → ℕ → ℕ) (hu : ∀ i, Function.Injective (u i)) (r : ℕ) :
    Gaps (Available u r) := by
  induction r with
  | zero =>
    intro L N
    exact ⟨N, le_rfl, fun _ _ _ i hi => (Nat.not_lt_zero i hi).elim⟩
  | succ r ih =>
    intro L N
    have mono : Monotone (sumPrefix u r) := by
      apply monotone_nat_of_le_succ
      intro i
      simp [sumPrefix, Finset.sum_range_succ]
    obtain ⟨C, hC⟩ := eventually_atTop.1
      ((hu r).nat_tendsto_atTop.eventually (eventually_gt_atTop (2 * L + 1)))
    obtain ⟨a, ha, h⟩ := ih (2 * L + 1) (N + sumPrefix u r C + 1)
    by_cases hit : ∃ c, a ≤ sumPrefix u r c ∧ sumPrefix u r c ≤ a + L
    · obtain ⟨c, hc, hc'⟩ := hit
      refine ⟨a + L + 1, by omega, ?_⟩
      intro y hy hy' i hi d hd e
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hir
      · exact h y (by omega) (by omega) i hi d hd e
      subst i
      have hCc : C ≤ c := by
        by_contra! he
        have := mono he.le
        omega
      have hcd : c + 1 ≤ d := by
        by_contra! he
        have := mono (show d ≤ c by omega)
        omega
      have he := mono hcd
      have hs : sumPrefix u r (c + 1) = sumPrefix u r c + u r c :=
        Finset.sum_range_succ _ _
      have hl : 2 * L + 1 < u r c := hC c hCc
      omega
    · refine ⟨a, by omega, ?_⟩
      intro y hy hy' i hi d hd e
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hir
      · exact h y hy (by omega) i hi d hd e
      subst i
      exact hit ⟨d, by omega, by omega⟩

private def total (x : ℕ → ℕ) (c : ℕ) := (Finset.range c).sum x

private def eligible (P : ℕ → Prop) (x : ℕ → ℕ) (c k v : ℕ) : Prop :=
  Fresh x c v ∧ v ≠ k ∧ P (total x c + v) ∧ P (total x c + v + k)

private def rule (P : ℕ → Prop) (x : ℕ → ℕ) (c d : ℕ) : Prop :=
  ∃ k, IsLeast {v | Fresh x c v} k ∧
    (P (total x c + k) → x c = k ∧ d = c + 1) ∧
    (¬ P (total x c + k) → IsLeast {v | eligible P x c k v} (x c) ∧
      x (c + 1) = k ∧ d = c + 2)

private structure RowPrefix where
  x : ℕ → ℕ
  n : ℕ
  valid : ∀ i < n, Fresh x i (x i)

private lemma fresh_above (x : ℕ → ℕ) (c : ℕ) :
    ∃ M : ℕ, ∀ v ≥ M, Fresh x c v := by
  refine ⟨(Finset.range c).sup x + 1, ?_⟩
  intro v hv
  refine ⟨by omega, fun i hi => ?_⟩
  have := Finset.le_sup (f := x) (Finset.mem_range.mpr hi)
  omega

private lemma prefix_eq {x z : ℕ → ℕ} {n : ℕ} (h : ∀ j < n, z j = x j) :
    {v | Fresh z n v} = {v | Fresh x n v} ∧ total z n = total x n := by
  constructor
  · ext v
    simp only [Set.mem_ofPred_eq, Fresh]
    exact and_congr_right fun _ => forall_congr' fun j =>
      forall_congr' fun hj => by rw [h j hj]
  · exact Finset.sum_congr rfl fun j hj => h j (Finset.mem_range.mp hj)

private lemma put (X : RowPrefix) (k : ℕ) (hk : Fresh X.x X.n k) :
    ∃ Y : RowPrefix, Y.n = X.n + 1 ∧ Y.x X.n = k ∧ ∀ j < X.n, Y.x j = X.x j := by
  let y := fun i => if i = X.n then k else X.x i
  have old (j : ℕ) (hj : j < X.n) : y j = X.x j := if_neg hj.ne
  have new : y X.n = k := if_pos rfl
  refine ⟨⟨y, X.n + 1, ?_⟩, rfl, new, old⟩
  intro i hi
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
  · rw [old i hi]
    exact ⟨(X.valid i hi).1, fun j hj => by
      rw [old j (hj.trans hi)]
      exact (X.valid i hi).2 j hj⟩
  · rw [new]
    exact ⟨hk.1, fun j hj => by rw [old j hj]; exact hk.2 j hj⟩

private lemma extendRowPrefix (P : ℕ → Prop) (gap : Gaps P) (X : RowPrefix) :
    ∃ Y : RowPrefix, X.n < Y.n ∧ (∀ j < X.n, Y.x j = X.x j) ∧
      ∀ z : ℕ → ℕ, (∀ j < Y.n, z j = Y.x j) → rule P z X.n Y.n := by
  classical
  obtain ⟨M, hM⟩ := fresh_above X.x X.n
  have ex : ∃ v, Fresh X.x X.n v := ⟨M, hM M le_rfl⟩
  let k := Nat.find ex
  have hk : IsLeast {v | Fresh X.x X.n v} k :=
    ⟨Nat.find_spec ex, fun _ hv => Nat.find_min' ex hv⟩
  by_cases ha : P (total X.x X.n + k)
  · obtain ⟨Y, hn, he, old⟩ := put X k hk.1
    refine ⟨Y, by omega, old, fun z hz => ?_⟩
    obtain ⟨hf, ht⟩ := prefix_eq (x := X.x) (n := X.n)
      (fun j hj => (hz j (by omega)).trans (old j hj))
    refine ⟨k, hf.symm ▸ hk, fun _ => ⟨(hz _ (by omega)).trans he, hn⟩, ?_⟩
    rw [ht]
    exact fun h => (h ha).elim
  · obtain ⟨a, hbound, hav⟩ := gap k (total X.x X.n + M + k + 1)
    have aux : ∃ v, eligible P X.x X.n k v := by
      refine ⟨a - total X.x X.n, hM _ (by omega), by omega,
        hav _ (by omega) (by omega), hav _ (by omega) (by omega)⟩
    let v := Nat.find aux
    have hv : IsLeast {t | eligible P X.x X.n k t} v :=
      ⟨Nat.find_spec aux, fun _ ht => Nat.find_min' aux ht⟩
    have helper : eligible P X.x X.n k v := hv.1
    obtain ⟨U, hn, he, old⟩ := put X v helper.1
    have hku : Fresh U.x U.n k := by
      have h : Fresh X.x X.n k := hk.1
      refine ⟨h.1, fun j hj => ?_⟩
      rcases lt_or_eq_of_le (show j ≤ X.n by omega) with hj' | hj'
      · rw [old j hj']
        exact h.2 j hj'
      · rw [hj', he]
        exact helper.2.1
    obtain ⟨Y, hn', he', old'⟩ := put U k hku
    have keep (j : ℕ) (hj : j < X.n) : Y.x j = X.x j :=
      (old' j (by omega)).trans (old j hj)
    refine ⟨Y, by omega, keep, fun z hz => ?_⟩
    obtain ⟨hf, ht⟩ := prefix_eq (x := X.x) (n := X.n)
      (fun j hj => (hz j (by omega)).trans (keep j hj))
    have hset : {t | eligible P z X.n k t} = {t | eligible P X.x X.n k t} := by
      ext t
      have heq : Fresh z X.n t ↔ Fresh X.x X.n t := Set.ext_iff.mp hf t
      simp only [Set.mem_ofPred_eq, eligible, heq, ht]
    refine ⟨k, hf.symm ▸ hk, ?_, fun _ => ⟨?_, ?_, by omega⟩⟩
    · rw [ht]
      exact fun h => (ha h).elim
    · rw [hset, hz _ (by omega), old' _ (by omega), he]
      exact hv
    · rw [← hn, hz _ (by omega), he']

private structure Row where
  x : ℕ → ℕ
  cut : ℕ → ℕ
  inj : Function.Injective x

private def follows (P : ℕ → Prop) (R : Row) : Prop :=
  R.cut 0 = 0 ∧ ∀ b, rule P R.x (R.cut b) (R.cut (b+1))

/-- Strictly increasing cuts ensure every index stabilizes. -/
private lemma makeRow (P : ℕ → Prop) (gap : Gaps P) : ∃ R, follows P R := by
  classical
  choose step hstep using extendRowPrefix P gap
  let start : RowPrefix := ⟨fun _ => 0, 0, fun i hi => (Nat.not_lt_zero i hi).elim⟩
  let X : ℕ → RowPrefix := Nat.rec start (fun _ => step)
  have grows (b : ℕ) : (X b).n < (X (b+1)).n := (hstep (X b)).1
  have lower (b : ℕ) : b ≤ (X b).n := by
    induction b with
    | zero => exact Nat.zero_le _
    | succ b ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (grows b))
  have stable (i b t : ℕ) (hi : i < (X b).n) (ht : b ≤ t) :
      (X t).x i = (X b).x i := by
    induction t, ht using Nat.le_induction with
    | base => rfl
    | succ t h ih =>
      have hm : (X b).n ≤ (X t).n :=
        (strictMono_nat_of_lt_succ grows).monotone h
      exact ((hstep (X t)).2.1 i (hi.trans_le hm)).trans ih
  let z : ℕ → ℕ := fun i => (X (i+1)).x i
  have agrees (b i : ℕ) (hi : i < (X b).n) : z i = (X b).x i := by
    have hi' : i < (X (i+1)).n := lower (i+1)
    exact (stable i (i+1) (i+1+b) hi' (by omega)).symm.trans
      (stable i b (i+1+b) hi (by omega))
  have sep (i j : ℕ) (h : i < j) : z i ≠ z j := by
    have hj : j < (X (j+1)).n := lower (j+1)
    rw [agrees (j+1) i (h.trans hj), agrees (j+1) j hj]
    exact ((X (j+1)).valid j hj).2 i h
  have inj : Function.Injective z := by
    intro i j he
    rcases lt_trichotomy i j with h | h | h
    · exact (sep _ _ h he).elim
    · exact h
    · exact (sep _ _ h he.symm).elim
  exact ⟨⟨z, fun b => (X b).n, inj⟩, rfl, fun b =>
    (hstep (X b)).2.2 z (agrees (b+1))⟩

private def prior (r : ℕ) (f : ∀ i, i < r → Row) (i : ℕ) : ℕ → ℕ :=
  if h : i < r then (f i h).x else id

private lemma build (r : ℕ) (f : ∀ i, i < r → Row) :
    ∃ R, follows (Available (prior r f) r) R := by
  apply makeRow
  apply room
  intro i
  unfold prior
  split
  · exact Row.inj _
  · exact Function.injective_id

theorem OMA.solution : OMA.R_oeis_a399903_R1.H1 := by
  classical
  let make : (r : ℕ) → (∀ i, i < r → Row) → Row :=
    fun r f => Classical.choose (build r f)
  let T : ℕ → Row := Nat.lt_wfRel.wf.fix make
  let u := fun i => (T i).x
  have spec (r : ℕ) : follows (Available u r) (T r) := by
    let f : ∀ i, i < r → Row := fun i _ => T i
    have heq : T r = make r f := by
      change Nat.lt_wfRel.wf.fix make r = _
      rw [WellFounded.fix_eq]
    have same : Available u r = Available (prior r f) r := by
      funext s
      apply propext
      unfold Available
      apply forall_congr'
      intro i
      apply forall_congr'
      intro hi
      simp only [sumPrefix, prior, dif_pos hi, f, u]
    rw [same, heq]
    exact Classical.choose_spec (build r f)
  exact ⟨u, fun r => (T r).cut, fun r => (spec r).1, fun r b => (spec r).2 b⟩


