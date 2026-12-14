import FormalConjectures.ErdosProblems.«886»
import Mathlib

-- Reduction Erdos886.erdos_886.R2 of Erdős Problem 886
-- Credit: @Ethant35
/-!
# A criterion for Ruzsa's short divisor conjecture

Give each prime power p^j dividing n weight log p. A divisor d records
the layers p^j dividing d, of total weight log d. Distinct divisors in
the window differ in each direction by at least ε log n.

For a tuple x, the layers which divide exactly the entries indexed by A
have weight log G - log gcd(G,L), where G is the gcd on A and L the lcm
on the complement. Only nonempty proper A are needed. The total weight
on which the tuple varies is log lcm(x) - log gcd(x).

The proof uses two extraction lemmas for weighted binary rows.
* full_cells uses finite Ramsey and disjoint pairs to make every cell
  heavy on a fixed tuple.
* uniform_cells uses a second moment argument to make every cell nearly
  uniform when distinct rows have small pairwise correlations.

Pair Ramsey separates the two regimes. A cluster that loses its high
correlation after restricting to a smaller tuple loses at least γ log n
of varying weight. Induction on the number of possible losses gives a
uniform bound. Removing constant layers prevents a common multiplier
from creating spurious clustering. The converse is in criterion.
-/

namespace OMA.R_Erdos886_erdos_886_R2
open Finset Filter Erdos886

/-- A finite Ramsey lemma on increasing tuples. First thin so that only
the first entry affects the color, then pigeonhole those first entries. -/
lemma tuple_ramsey (C : Type) [Fintype C] [Nonempty C] (k m : ℕ) :
    ∃ N : ℕ, ∀ s : Finset ℕ, N ≤ s.card → ∀ c : (Fin k → ℕ) → C,
    ∃ t ⊆ s, m ≤ t.card ∧ ∃ a : C, ∀ x : Fin k → ℕ, StrictMono x →
      (∀ i, x i ∈ t) → c x = a := by
  classical
  induction k generalizing m with
  | zero =>
    refine ⟨m, fun s hs c => ⟨s, by simp, hs, c (fun _ => 0), ?_⟩⟩
    intro x _ _
    exact congrArg c (Subsingleton.elim _ _)
  | succ k ih =>
    have aux (r : ℕ) : ∃ N : ℕ, ∀ s : Finset ℕ, N ≤ s.card →
        ∀ c : (Fin (k+1) → ℕ) → C, ∃ t ⊆ s, r ≤ t.card ∧ ∃ f : ℕ → C,
        ∀ x : Fin (k+1) → ℕ, StrictMono x → (∀ i, x i ∈ t) → c x = f (x 0) := by
      induction r with
      | zero =>
        refine ⟨0, fun s _ c => ⟨∅, empty_subset _, by simp, fun _ => Classical.arbitrary C, ?_⟩⟩
        intro x _ hx
        exact (notMem_empty _ (hx 0)).elim
      | succ r ir =>
        obtain ⟨M,hM⟩ := ir
        obtain ⟨N,hN⟩ := ih M
        refine ⟨N+1, ?_⟩
        intro s hs c
        have hs' : s.Nonempty := card_pos.mp (by omega)
        let b := s.min' hs'
        have hb : b ∈ s := s.min'_mem hs'
        obtain ⟨u,hu,hMu,a,ha⟩ := hN (s.erase b)
          (by rw [card_erase_of_mem hb]; omega) (fun x => c (Fin.cons b x))
        obtain ⟨v,hv,hrv,f,hf⟩ := hM u hMu c
        have hvb : ∀ z ∈ v, b < z := fun _ hz => s.min'_lt_of_mem_erase_min' hs' (hu (hv hz))
        have hbv : b ∉ v := fun h => lt_irrefl b (hvb b h)
        refine ⟨insert b v, insert_subset hb ((hv.trans hu).trans (erase_subset _ _)),
          by rw [card_insert_of_notMem hbv]; omega, fun z => if z = b then a else f z, ?_⟩
        intro x hx hm
        by_cases h : x 0 = b
        · simp only [if_pos h]
          have he : Fin.cons b (fun i : Fin k => x i.succ) = x := by
            funext i
            cases i using Fin.cases with
            | zero => exact h.symm
            | succ j => simp
          have hm' (i : Fin k) : x i.succ ∈ u := by
            have hne : x i.succ ≠ b := h ▸ (hx (Fin.succ_pos i)).ne'
            exact hv ((mem_insert.mp (hm i.succ)).resolve_left hne)
          exact he ▸ ha _ (fun _ _ h => hx (Fin.succ_lt_succ_iff.mpr h)) hm'
        · simp only [if_neg h]
          apply hf x hx
          intro i
          apply (mem_insert.mp (hm i)).resolve_left
          have h0 : b < x 0 := hvb _ ((mem_insert.mp (hm 0)).resolve_left h)
          exact (h0.trans_le (hx.monotone (Fin.zero_le i))).ne'
    obtain ⟨N,hN⟩ := aux (Fintype.card C * m)
    refine ⟨N, ?_⟩
    intro s hs c
    obtain ⟨t,ht,hmt,f,hf⟩ := hN s hs c
    obtain ⟨a,_,ha⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
      (fun x (_ : x ∈ t) => mem_univ (f x)) univ_nonempty (by simpa using hmt)
    refine ⟨t.filter (fun z => f z = a), (filter_subset _ _).trans ht, ha, a, ?_⟩
    intro x hx hm
    exact (hf x hx (fun i => (mem_filter.mp (hm i)).1)).trans (mem_filter.mp (hm 0)).2

/-- From each of k disjoint pairs which disagree at a coordinate,
select the member with the prescribed bit at this coordinate. -/
lemma select_bits {m k : ℕ} (b : Fin (2*m) → Bool) (a : Fin k → Bool)
    (h : k ≤ (univ.filter (fun i : Fin m =>
      b ⟨2*i,by omega⟩ = true ∧ b ⟨2*i+1,by omega⟩ = false)).card) :
    ∃ x : Fin k → Fin (2*m), StrictMono x ∧ ∀ i, b (x i) = a i := by
  obtain ⟨s,hs,hc⟩ := exists_subset_card_eq h
  let f := s.orderEmbOfFin hc
  let x : Fin k → Fin (2*m) := fun i => if a i then ⟨2*(f i).val,by omega⟩
    else ⟨2*(f i).val+1,by omega⟩
  refine ⟨x, ?_, ?_⟩
  · intro i j hij
    have hf : f i < f j := f.strictMono hij
    unfold x
    split <;> split <;> simp only [Fin.mk_lt_mk] <;> omega
  · intro i
    have ht := (mem_filter.mp (hs (s.orderEmbOfFin_mem hc i))).2
    cases h : a i
    · simpa [x,h,f] using ht.2
    · simpa [x,h,f] using ht.1

/-- If each ordered pair of rows differs in weight at least εT, then
a sufficiently large family contains k rows with every incidence pattern
of weight at least δT. Here T is the total weight of the coordinates. -/
lemma full_cells {α : Type} (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ (s : Finset ℕ) (U : Finset α)
      (w : α → ℝ) (B : ℕ → α → Bool) (T : ℝ), N ≤ s.card →
      (∀ y ∈ U, 0 ≤ w y) → 0 < T → (∑ y ∈ U, w y) = T →
      (∀ d ∈ s, ∀ e ∈ s, d < e →
        ε * T ≤ ∑ y ∈ U, if B d y = true ∧ B e y = false then w y else 0) →
      ∃ x : Fin k → ℕ, StrictMono x ∧ (∀ i, x i ∈ s) ∧
        ∀ a : Fin k → Bool, δ * T ≤ ∑ y ∈ U, if ∀ i, B (x i) y = a i then w y else 0 := by
  classical
  obtain ⟨m,hm⟩ := exists_nat_gt (((k : ℝ)+1) / ε)
  have hme := (div_lt_iff₀ hε).mp hm
  let M := Fintype.card (Fin k → Fin (2*m))
  let δ := 1 / ((m : ℝ) * M + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨N,hN⟩ := tuple_ramsey (Fin k → Bool) k (2*m)
  refine ⟨δ,hδ,N,?_⟩
  intro s U w B T hsc hw hT htot hdiff
  by_contra! he
  have bad (x : Fin k → ℕ) : ∃ a : Fin k → Bool, StrictMono x → (∀ i, x i ∈ s) →
      (∑ y ∈ U, if ∀ i, B (x i) y = a i then w y else 0) < δ * T := by
    by_cases h : StrictMono x ∧ ∀ i, x i ∈ s
    · obtain ⟨a,ha⟩ := he x h.1 h.2
      exact ⟨a, fun _ _ => ha⟩
    · exact ⟨fun _ => false, fun h₁ h₂ => (h ⟨h₁,h₂⟩).elim⟩
  choose c hc using bad
  obtain ⟨t,ht,hmt,a,ha⟩ := hN s hsc c
  obtain ⟨v,hv,hvcard⟩ := exists_subset_card_eq hmt
  let f := v.orderEmbOfFin hvcard
  have hft (i) : f i ∈ t := hv (v.orderEmbOfFin_mem hvcard i)
  let l := fun i : Fin m => (⟨2*i, by omega⟩ : Fin (2*m))
  let r := fun i : Fin m => (⟨2*i+1, by omega⟩ : Fin (2*m))
  let d := fun (i : Fin m) (y : α) =>
    if B (f (l i)) y = true ∧ B (f (r i)) y = false then w y else 0
  let q := fun (x : Fin k → Fin (2*m)) (y : α) =>
    if StrictMono x ∧ ∀ i, B (f (x i)) y = a i then w y else 0
  have qpos x y (hy : y ∈ U) : 0 ≤ q x y := by
    unfold q
    split
    · exact hw y hy
    · exact le_rfl
  have hq (x : Fin k → Fin (2*m)) : (∑ y ∈ U, q x y) ≤ δ*T := by
    by_cases hx : StrictMono x
    · have h := hc (f ∘ x) (f.strictMono.comp hx) (fun i => ht (hft _))
      rw [ha _ (f.strictMono.comp hx) (fun i => hft _)] at h
      simpa only [q, hx, true_and, Function.comp_apply] using h.le
    · simp [q,hx,(mul_pos hδ hT).le]
  have hpoint (y : α) (hy : y ∈ U) :
      (∑ i : Fin m, d i y) ≤ (k : ℝ) * w y + (m : ℝ) * ∑ x, q x y := by
    let b := fun j => B (f j) y
    let V := univ.filter (fun i : Fin m => b (l i) = true ∧ b (r i) = false)
    have heq : (∑ i : Fin m, d i y) = (V.card : ℝ) * w y := by
      simp only [d, ← sum_filter, sum_const, nsmul_eq_mul]
      rfl
    rw [heq]
    by_cases h : k ≤ V.card
    · obtain ⟨x,hx,hb⟩ := select_bits b a h
      have hh : w y ≤ ∑ z, q z y := by
        have hh' : q x y = w y := if_pos ⟨hx,hb⟩
        exact hh' ▸ single_le_sum (f := fun z => q z y) (fun z _ => qpos z y hy) (mem_univ x)
      have hV : V.card ≤ m := by simpa using card_le_univ V
      exact le_add_of_nonneg_of_le (mul_nonneg (Nat.cast_nonneg _) (hw _ hy))
        (mul_le_mul (Nat.cast_le.mpr hV) hh (hw _ hy) (Nat.cast_nonneg _))
    · exact le_add_of_le_of_nonneg
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_of_not_ge h)) (hw _ hy))
        (mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun x _ => qpos x y hy))
  have hlo : (m : ℝ) * (ε*T) ≤ ∑ y ∈ U, ∑ i : Fin m, d i y := by
    rw [sum_comm]
    calc
      _ = ∑ _i : Fin m, ε*T := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro i _
        exact hdiff _ (ht (hft _)) _ (ht (hft _)) (f.strictMono (show l i < r i by
          unfold l r
          exact Nat.lt_succ_self _))
  have hhi : (∑ y ∈ U, ∑ i : Fin m, d i y) ≤ (k : ℝ)*T + (m : ℝ)*(M*(δ*T)) := by
    apply (sum_le_sum hpoint).trans
    rw [sum_add_distrib, ← mul_sum, htot, ← mul_sum, sum_comm]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by
      simpa only [M, card_univ, nsmul_eq_mul] using
        sum_le_card_nsmul univ (fun x => ∑ y ∈ U, q x y) (δ*T) (fun x _ => hq x))
      (Nat.cast_nonneg _))
  have hbound : (m : ℝ)*(M*(δ*T)) ≤ T := by
    have hone : ((m : ℝ) * M + 1) * δ = 1 := mul_one_div_cancel (by positivity)
    nlinarith only [congrArg (fun z => z*T) hone, mul_pos hδ hT]
  nlinarith only [mul_lt_mul_of_pos_right hme hT, hlo.trans hhi, hbound]

/-- A second moment bound. If distinct rows have small inner products,
no one signed test can have large positive correlation with all of them. -/
lemma no_bias {α : Type} (s : Finset ℕ) (U : Finset α) (w : α → ℝ)
    (v : ℕ → α → ℝ) (T η : ℝ) (hη : 0 < η) (hT : 0 < T)
    (hw : ∀ y ∈ U, 0 ≤ w y) (htot : (∑ y ∈ U, w y) = T)
    (hs : 2 < η^2 * s.card)
    (hv : ∀ d ∈ s, ∀ y ∈ U, v d y ^ 2 = 1)
    (horth : ∀ d ∈ s, ∀ e ∈ s, d ≠ e →
      (∑ y ∈ U, v d y * v e y * w y) ≤ η^2/2*T)
    (g : α → ℝ) (hg : ∀ y ∈ U, g y ^ 2 ≤ 1)
    (hb : ∀ d ∈ s, η*T ≤ ∑ y ∈ U, v d y * g y * w y) : False := by
  let S := fun y => ∑ d ∈ s, v d y
  let m : ℝ := s.card
  have hm : 0 < m := by
    by_contra! h
    have h' : η^2 * m ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h
    exact (lt_irrefl 0) (lt_of_lt_of_le ((by norm_num : (0:ℝ)<2).trans hs) h')
  have hsum (d : ℕ) (hd : d ∈ s) :
      (∑ e ∈ s, ∑ y ∈ U, v d y * v e y * w y) ≤ T + m * (η^2/2*T) := by
    calc
      _ ≤ ∑ e ∈ s, ((if d = e then T else 0) + η^2/2*T) := by
        apply sum_le_sum
        intro e he
        by_cases h : d = e
        · subst e
          rw [if_pos rfl]
          have h1 : (∑ y ∈ U, v d y * v d y * w y) = T := by
            refine Eq.trans (sum_congr rfl ?_) htot
            intro y hy
            rw [← sq, hv d hd y hy, one_mul]
          rw [h1]
          exact le_add_of_nonneg_right (by positivity)
        · rw [if_neg h, zero_add]
          exact horth d hd e he h
      _ = _ := by simp [sum_add_distrib, hd, m]
  have hhi : (∑ y ∈ U, S y ^ 2 * w y) ≤ m * (T + m * (η^2/2*T)) := by
    calc
      _ = ∑ d ∈ s, ∑ e ∈ s, ∑ y ∈ U, v d y * v e y * w y := by
        simp only [S, sq, sum_mul]; simp only [mul_sum, sum_mul]
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_comm
      _ ≤ _ := by
        simpa only [m, nsmul_eq_mul] using
          sum_le_card_nsmul s _ (T + m * (η^2/2*T)) hsum
  have hlow : m * (η*T) ≤ ∑ y ∈ U, S y * g y * w y := by
    simp only [S, sum_mul]
    rw [sum_comm]
    simpa only [m, sum_const, nsmul_eq_mul] using sum_le_sum hb
  have hpoint (y : α) (hy : y ∈ U) :
      2*(m*η)*(S y * g y * w y) ≤ S y^2*w y + (m*η)^2*w y := by
    have he : 2*(m*η)*(S y * g y) ≤ S y^2 + (m*η)^2 := by
      nlinarith only [sq_nonneg (S y - m*η*g y),
        mul_le_mul_of_nonneg_left (hg y hy) (sq_nonneg (m*η))]
    rw [← mul_assoc, ← add_mul]
    exact mul_le_mul_of_nonneg_right he (hw y hy)
  have hmid := sum_le_sum hpoint
  rw [← mul_sum, sum_add_distrib, ← mul_sum, htot] at hmid
  have hlt := mul_lt_mul_of_pos_right hs (mul_pos hm hT)
  change 2 * (m*T) < η^2 * m * (m*T) at hlt
  nlinarith only [hlt, hhi, hmid, mul_le_mul_of_nonneg_left hlow (by positivity : 0 ≤ 2*(m*η))]

/-- For any fixed finite list of tests there is a row splitting every
tested cell to within the given tolerance. -/
lemma split_many {α β : Type} [Fintype β] [Nonempty β]
    (η : ℝ) (hη : 0 < η) :
    ∃ N : ℕ, ∀ (s : Finset ℕ) (U : Finset α) (w : α → ℝ) (B : ℕ → α → Bool)
      (T : ℝ) (A : β → α → Prop) [∀ a, DecidablePred (A a)], N ≤ s.card →
      (∀ y ∈ U, 0 ≤ w y) → 0 < T → (∑ y ∈ U, w y) = T →
      (∀ d ∈ s, ∀ e ∈ s, d ≠ e →
        (∑ y ∈ U, (if B d y then (1:ℝ) else -1) * (if B e y then 1 else -1) * w y) ≤
            η^2/2*T) →
      ∃ d ∈ s, ∀ a : β,
        |∑ y ∈ U, if A a y then (if B d y then w y else -w y) else 0| ≤ η*T := by
  classical
  obtain ⟨m,hm⟩ := exists_nat_gt (2 / η^2)
  refine ⟨Fintype.card (β × Bool) * m, ?_⟩
  intro s U w B T A inst hs hw hT htot horth
  let v := fun (d : ℕ) (y : α) => if B d y then (1:ℝ) else -1
  let g := fun (z : β × Bool) (y : α) =>
    if A z.1 y then (if z.2 then (1:ℝ) else -1) else 0
  by_contra! hn
  have ht (d : ℕ) : ∃ z : β × Bool, d ∈ s → η*T ≤ ∑ y ∈ U, v d y * g z y * w y := by
    by_cases hd : d ∈ s
    · obtain ⟨a,ha⟩ := hn d hd
      rcases lt_abs.mp ha with ha | ha
      · refine ⟨(a,true), fun _ => ha.le.trans (le_of_eq ?_)⟩
        apply sum_congr rfl
        intro y _
        by_cases h : A a y <;> cases h' : B d y <;> simp [g,v,h,h']
      · refine ⟨(a,false), fun _ => ha.le.trans (le_of_eq ?_)⟩
        rw [← sum_neg_distrib]
        apply sum_congr rfl
        intro y _
        by_cases h : A a y <;> cases h' : B d y <;> simp [g,v,h,h']
    · exact ⟨Classical.arbitrary _, fun h => (hd h).elim⟩
  choose f hf using ht
  obtain ⟨z,_,hz⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (fun d (_ : d ∈ s) => mem_univ (f d)) univ_nonempty
    (show univ.card * m ≤ s.card by simpa using hs)
  let t := s.filter (fun d => f d = z)
  have hts : t ⊆ s := filter_subset _ _
  have hsize : 2 < η^2 * t.card := by
    rw [mul_comm]
    exact (div_lt_iff₀ (by positivity : 0 < η^2)).mp (hm.trans_le (Nat.cast_le.mpr hz))
  apply no_bias t U w v T η hη hT hw htot hsize _ _ (g z) _ _
  · intro d hd y _
    cases h : B d y <;> simp [v,h]
  · exact fun d hd e he => horth d (hts hd) e (hts he)
  · intro y _
    unfold g
    split <;> simp
  · intro d hd
    obtain ⟨hd',heq⟩ := mem_filter.mp hd
    exact heq ▸ hf d hd'

/-- Small pairwise correlations force arbitrary finite, approximately
uniform joint distributions after thinning the family. -/
lemma uniform_cells {α : Type} (k : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ N : ℕ, ∀ (s : Finset ℕ) (U : Finset α) (w : α → ℝ) (B : ℕ → α → Bool)
      (T : ℝ), N ≤ s.card → (∀ y ∈ U, 0 ≤ w y) → 0 < T → (∑ y ∈ U, w y) = T →
      (∀ d ∈ s, ∀ e ∈ s, d ≠ e →
        (∑ y ∈ U, (if B d y then (1:ℝ) else -1) * (if B e y then 1 else -1) * w y) ≤
            η^2/2*T) →
      ∃ x : Fin k → ℕ, Function.Injective x ∧ (∀ i, x i ∈ s) ∧
        ∀ a : Fin k → Bool,
          |(∑ y ∈ U, if ∀ i, B (x i) y = a i then w y else 0) - (1/2)^k*T| ≤ η*T := by
  classical
  induction k with
  | zero =>
    refine ⟨0, ?_⟩
    intro s U w B T _ hw hT htot horth
    refine ⟨Fin.elim0, isEmptyElim, fun i => Fin.elim0 i, ?_⟩
    intro a
    simp [htot, (mul_pos hη hT).le]
  | succ k ih =>
    obtain ⟨M,hM⟩ := ih
    obtain ⟨N,hN⟩ := split_many (α := α) (β := Fin k → Bool) η hη
    refine ⟨M + N + k, ?_⟩
    intro s U w B T hs hw hT htot horth
    obtain ⟨x,hx,hxs,hxmass⟩ := hM s U w B T (by omega) hw hT htot horth
    let t := s \ (univ.image x)
    have hts : t ⊆ s := sdiff_subset
    have ht : N ≤ t.card := by
      have hu : (univ.image x).card ≤ k := by simpa using card_image_le (s := univ) (f := x)
      have hb := le_card_sdiff (univ.image x) s
      unfold t
      omega
    let A := fun (a : Fin k → Bool) (y : α) => ∀ i, B (x i) y = a i
    obtain ⟨d,hd,hdb⟩ := hN t U w B T A ht hw hT htot
      (fun d hd e he => horth d (hts hd) e (hts he))
    have hne (i : Fin k) : d ≠ x i := by
      intro h
      exact (mem_sdiff.mp hd).2 (mem_image.mpr ⟨i, mem_univ _, h.symm⟩)
    refine ⟨Fin.cons d x, ?_, ?_, ?_⟩
    · intro i j hij
      cases i using Fin.cases <;> cases j using Fin.cases
      · rfl
      · exact (hne _ hij).elim
      · exact (hne _ hij.symm).elim
      · exact congrArg Fin.succ (hx hij)
    · intro i
      cases i using Fin.cases with
      | zero => exact hts hd
      | succ j => exact hxs j
    · intro a
      let b := fun i : Fin k => a i.succ
      let q := if a 0 then (1:ℝ) else -1
      have hsplit :
          2 * (∑ y ∈ U, if ∀ i, B (Fin.cons (α := fun _ => ℕ) d x i) y = a i then w y else 0) =
          (∑ y ∈ U, if A b y then w y else 0) +
          q * ∑ y ∈ U, if A b y then (if B d y then w y else -w y) else 0 := by
        rw [mul_sum, mul_sum, ← sum_add_distrib]
        apply sum_congr rfl
        intro y _
        have he : (∀ i, B (Fin.cons (α := fun _ => ℕ) d x i) y = a i) ↔
            B d y = a 0 ∧ A b y := by
          constructor
          · exact fun h => ⟨h 0,fun i => h i.succ⟩
          · rintro ⟨h0,h⟩ i
            cases i using Fin.cases with
            | zero => exact h0
            | succ j => exact h j
        simp only [he]
        by_cases hy : A b y <;> cases ha : a 0 <;> cases hd' : B d y <;>
          simp [hy,q,ha] <;> ring
      have hb := abs_le.mp (hxmass b)
      change -(η*T) ≤ (∑ y ∈ U, if A b y then w y else 0) - (1/2)^k*T ∧
        (∑ y ∈ U, if A b y then w y else 0) - (1/2)^k*T ≤ η*T at hb
      have he := abs_le.mp (hdb b)
      rw [abs_le, pow_succ]
      unfold q at hsplit
      split at hsplit <;> constructor <;> linarith

/-- One layer per copy of a prime, with weight log p. Summing the
weights of the layers of a divisor exactly recovers its logarithm. -/
lemma layer_sum {n d : ℕ} (hn : n ≠ 0) (hd : d ∣ n) :
    (∑ z ∈ n.primeFactors.sigma (fun p => range (n.factorization p)),
      if z.2 < d.factorization z.1 then Real.log z.1 else 0) = Real.log d := by
  have hd0 := ne_zero_of_dvd_ne_zero hn hd
  have hf := (Nat.factorization_le_iff_dvd hd0 hn).mpr hd
  have hp : d = ∏ p ∈ n.primeFactors, p ^ d.factorization p := by
    apply (Nat.prod_factorization_pow_eq_self hd0).symm.trans
    apply Finsupp.prod_of_support_subset
    · rw [Nat.support_factorization]; exact Nat.primeFactors_mono hd hn
    · intro i hi
      simp
  have hp' : (d : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) ^ d.factorization p := by
    exact_mod_cast hp
  rw [sum_sigma, hp', Real.log_prod]
  · apply sum_congr rfl
    intro p hp
    have he : (range (n.factorization p)).filter (fun j => j < d.factorization p) =
        range (d.factorization p) := by
      ext j
      simp only [mem_filter, mem_range]
      exact and_iff_right_of_imp fun h => h.trans_le (hf p)
    simp only [← sum_filter, he, sum_const, card_range, nsmul_eq_mul, Real.log_pow]
  · intro p hp
    have h := (Nat.prime_of_mem_primeFactors hp).pos
    exact pow_ne_zero _ (by positivity)

lemma layer_total {n : ℕ} (hn : n ≠ 0) :
    (∑ z ∈ n.primeFactors.sigma (fun p => range (n.factorization p)),
        Real.log z.1) = Real.log n := by
  refine Eq.trans (sum_congr rfl ?_) (layer_sum hn (dvd_refl n))
  intro z hz
  exact (if_pos (mem_range.mp (mem_sigma.mp hz).2)).symm

lemma layer_meet {n d e : ℕ} (hn : n ≠ 0) (hd : d ∣ n) (he : e ∣ n) :
    (∑ z ∈ n.primeFactors.sigma (fun p => range (n.factorization p)),
      if z.2 < d.factorization z.1 ∧ z.2 < e.factorization z.1 then Real.log z.1 else 0) =
        Real.log (d.gcd e) := by
  refine Eq.trans (sum_congr rfl ?_) (layer_sum hn ((Nat.gcd_dvd_left d e).trans hd))
  intro z hz
  simp only [Nat.factorization_gcd (ne_zero_of_dvd_ne_zero hn hd)
    (ne_zero_of_dvd_ne_zero hn he), Finsupp.inf_apply, lt_inf_iff]

lemma directed_distance {n d e : ℕ} (hn : n ≠ 0) (hd : d ∣ n) (he : e ∣ n) :
    (∑ z ∈ n.primeFactors.sigma (fun p => range (n.factorization p)),
      if decide (z.2 < d.factorization z.1) = true ∧ decide (z.2 < e.factorization z.1) = false
        then Real.log z.1 else 0) = Real.log d - Real.log (d.gcd e) := by
  rw [← layer_sum hn hd, ← layer_meet hn hd he, ← sum_sub_distrib]
  apply sum_congr rfl
  intro z _
  by_cases h : z.2 < d.factorization z.1 <;> by_cases h' : z.2 < e.factorization z.1 <;>
    simp [h,h']

lemma window_facts {n d : ℕ} {ε : ℝ} (hd : d ∈ Erdos886Divisors n ε 1) :
    d ∣ n ∧ (1/2 : ℝ) * Real.log n < Real.log d := by
  obtain ⟨hd,hd',_⟩ := mem_filter.mp hd
  obtain ⟨hd,hn⟩ := Nat.mem_divisors.mp hd
  have hn' : (0:ℝ) < n := by positivity
  refine ⟨hd,?_⟩
  rw [← Real.log_rpow hn']
  exact Real.log_lt_log (by positivity) hd'

/-- Distinct divisors in the window have a small gcd, since it divides
their difference. This gives separation by ε in normalized log weight. -/
lemma window_distance {n d e : ℕ} {ε : ℝ} (hd : d ∈ Erdos886Divisors n ε 1)
    (he : e ∈ Erdos886Divisors n ε 1) (h : d < e) :
    ε * Real.log n ≤ Real.log d - Real.log (d.gcd e) := by
  have hd' := (window_facts hd).2
  obtain ⟨hd,hl,_⟩ := mem_filter.mp hd
  obtain ⟨_,_,hu⟩ := mem_filter.mp he
  obtain ⟨hd,hn⟩ := Nat.mem_divisors.mp hd
  have hn' : (0:ℝ) < n := by positivity
  have hg : d.gcd e ≤ e-d := Nat.le_of_dvd (by omega)
    (Nat.dvd_sub (Nat.gcd_dvd_right d e) (Nat.gcd_dvd_left d e))
  have hg' : (d.gcd e : ℝ) ≤ (n:ℝ)^(1/2-ε) := by
    have h' : (d.gcd e : ℝ) ≤ (e:ℝ) - d := by rw [← Nat.cast_sub h.le]; exact_mod_cast hg
    linarith
  have hgp : 0 < d.gcd e := Nat.gcd_pos_of_pos_right d (by omega)
  have hlog := Real.log_le_log (by positivity) hg'
  rw [Real.log_rpow hn'] at hlog
  linarith

/-- Homogeneous pairs suffice to distinguish the two regimes. -/
lemma pair_dichotomy (m : ℕ) :
    ∃ N : ℕ, ∀ s : Finset ℕ, N ≤ s.card → ∀ (g : ℕ → ℕ → ℝ),
    (∀ d e, g d e = g e d) → ∀ r : ℝ, ∃ t ⊆ s, m ≤ t.card ∧
      ((∀ d ∈ t, ∀ e ∈ t, d ≠ e → g d e ≤ r) ∨
       (∀ d ∈ t, ∀ e ∈ t, d ≠ e → r < g d e)) := by
  classical
  obtain ⟨N,hN⟩ := tuple_ramsey Bool 2 m
  refine ⟨N, ?_⟩
  intro s hs g hg r
  obtain ⟨t,ht,hmt,a,ha⟩ := hN s hs (fun x => decide (g (x 0) (x 1) ≤ r))
  have hl {d e : ℕ} (hd : d ∈ t) (he : e ∈ t) (h : d < e) :
      decide (g d e ≤ r) = a := by
    let x : Fin 2 → ℕ := Fin.cons d (fun _ => e)
    have hx : StrictMono x := by
      intro i j hij
      have hi : i = 0 := by omega
      have hj : j = 1 := by omega
      rw [hi,hj]
      exact h
    exact ha x hx (by
      intro i
      rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
      · exact hd
      · exact he)
  have ht' (d : ℕ) (hd : d ∈ t) (e : ℕ) (he : e ∈ t) (hne : d ≠ e) :
      decide (g d e ≤ r) = a := by
    rcases lt_or_gt_of_ne hne with h|h
    · exact hl hd he h
    · rw [hg]; exact hl he hd h
  refine ⟨t,ht,hmt,?_⟩
  cases a
  · right
    simpa using ht'
  · left
    simpa using ht'

/-- Constant layers do not contribute to directed distance. -/
lemma restrict_distance {α : Type} (U : Finset α) (w : α → ℝ)
    (B : ℕ → α → Bool) (s : Finset ℕ) {d e : ℕ} (hd : d ∈ s) (he : e ∈ s) :
    (∑ z ∈ U.filter (fun z => ∃ a ∈ s, ∃ b ∈ s, B a z ≠ B b z),
        if B d z = true ∧ B e z = false then w z else 0) =
      ∑ z ∈ U, if B d z = true ∧ B e z = false then w z else 0 := by
  rw [sum_filter]
  apply sum_congr rfl
  intro z _
  by_cases h : B d z = true ∧ B e z = false
  · exact if_pos ⟨d,hd,e,he,by simp [h.1,h.2]⟩
  · simp [h]

/-- Correlations are recomputed after deleting all constant layers.
They are invariant under multiplying every divisor by a common scale. -/
lemma variable_correlation {α : Type} (U : Finset α) (w : α → ℝ)
    (B : ℕ → α → Bool) (s : Finset ℕ) {d e : ℕ} (hd : d ∈ s) (he : e ∈ s) :
    (∑ z ∈ U.filter (fun z => ∃ a ∈ s, ∃ b ∈ s, B a z ≠ B b z),
        (if B d z then (1:ℝ) else -1) * (if B e z then 1 else -1) * w z) =
    (∑ z ∈ U.filter (fun z => ∃ a ∈ s, ∃ b ∈ s, B a z ≠ B b z), w z) -
      2 * ((∑ z ∈ U, if B d z = true ∧ B e z = false then w z else 0) +
           (∑ z ∈ U, if B e z = true ∧ B d z = false then w z else 0)) := by
  rw [← restrict_distance U w B s hd he, ← restrict_distance U w B s he hd,
      ← sum_add_distrib, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro z _
  cases B d z <;> cases B e z <;> simp <;> ring

lemma restrict_cell {α : Type} {k : ℕ} (U : Finset α) (w : α → ℝ)
    (B : ℕ → α → Bool) (s : Finset ℕ) (x : Fin k → ℕ) (hx : ∀ i, x i ∈ s)
    (a : Fin k → Bool) (ha : ∃ i j, a i ≠ a j) :
    (∑ z ∈ U.filter (fun z => ∃ d ∈ s, ∃ e ∈ s, B d z ≠ B e z),
        if ∀ i, B (x i) z = a i then w z else 0) =
      ∑ z ∈ U, if ∀ i, B (x i) z = a i then w z else 0 := by
  obtain ⟨i,j,hij⟩ := ha
  rw [sum_filter]
  apply sum_congr rfl
  intro z _
  by_cases h : ∀ l, B (x l) z = a l
  · exact if_pos ⟨x i,hx i,x j,hx j,by simpa only [h] using hij⟩
  · simp [h]

lemma layer_gcd {ι : Type} {p j : ℕ} (hp : p.Prime) (s : Finset ι) (hs : s.Nonempty)
    (x : ι → ℕ) (hx : ∀ i, x i ≠ 0) :
    j < (s.gcd x).factorization p ↔ ∀ i ∈ s, j < (x i).factorization p := by
  obtain ⟨b,hb⟩ := hs
  have h0 := ne_zero_of_dvd_ne_zero (hx b) (gcd_dvd (f := x) hb)
  change j+1 ≤ (s.gcd x).factorization p ↔ ∀ i ∈ s, j+1 ≤ (x i).factorization p
  rw [← hp.pow_dvd_iff_le_factorization h0, Finset.dvd_gcd_iff]
  exact forall_congr' fun i => forall_congr' fun _ => hp.pow_dvd_iff_le_factorization (hx i)

lemma layer_lcm {ι : Type} {p j : ℕ} (s : Finset ι) (x : ι → ℕ) (hx : ∀ i, x i ≠ 0) :
    j < (s.lcm x).factorization p ↔ ∃ i ∈ s, j < (x i).factorization p := by
  rw [Finset.factorization_lcm (fun i _ => hx i), Finset.lt_sup_iff]

/-- The weight of a nonconstant pattern is the log of the part of its
gcd left after cancellation against the complementary lcm. -/
lemma pattern_weight {k n : ℕ} (hn : n ≠ 0) (x : Fin k → ℕ)
    (hx : ∀ i, x i ∣ n) (a : Finset (Fin k)) (ha : a.Nonempty) :
    (∑ z ∈ n.primeFactors.sigma (fun p => range (n.factorization p)),
      if ∀ i, decide (z.2 < (x i).factorization z.1) = decide (i ∈ a) then Real.log z.1 else 0) =
      Real.log (a.gcd x : ℕ) - Real.log ((a.gcd x).gcd (aᶜ.lcm x)) := by
  have hx0 := fun i => ne_zero_of_dvd_ne_zero hn (hx i)
  obtain ⟨b,hb⟩ := ha
  have hg : a.gcd x ∣ n := (gcd_dvd hb).trans (hx b)
  have hl : aᶜ.lcm x ∣ n := Finset.lcm_dvd fun i _ => hx i
  rw [← directed_distance hn hg hl]
  apply sum_congr rfl
  intro z hz
  have hp := Nat.prime_of_mem_primeFactors (mem_sigma.mp hz).1
  simp only [decide_eq_decide, decide_eq_true_eq, decide_eq_false_iff_not,
    layer_gcd hp a ⟨b,hb⟩ x hx0, layer_lcm aᶜ x hx0, mem_compl]
  have he : (∀ i, z.2 < (x i).factorization z.1 ↔ i ∈ a) ↔
      (∀ i ∈ a, z.2 < (x i).factorization z.1) ∧
      ¬ ∃ i, i ∉ a ∧ z.2 < (x i).factorization z.1 := by
    constructor
    · exact fun h => ⟨fun i hi => (h i).mpr hi, fun ⟨i,h1,h2⟩ => h1 ((h i).mp h2)⟩
    · exact fun h i => ⟨fun hi => Classical.byContradiction fun h' => h.2 ⟨i,h',hi⟩, h.1 i⟩
  simp only [he]

open scoped Classical in
lemma tuple_width {k n : ℕ} (hn : n ≠ 0) (hk : 0 < k) (x : Fin k → ℕ)
    (hx : ∀ i, x i ∣ n) :
    (∑ z ∈ (n.primeFactors.sigma (fun p => range (n.factorization p))).filter
      (fun z : Σ _ : ℕ, ℕ => ∃ d ∈ univ.image x, ∃ e ∈ univ.image x,
        decide (z.2 < d.factorization z.1) ≠ decide (z.2 < e.factorization z.1)), Real.log z.1) =
        Real.log (univ.lcm x : ℕ) - Real.log (univ.gcd x : ℕ) := by
  let i₀ : Fin k := ⟨0,hk⟩
  have hx0 := fun i => ne_zero_of_dvd_ne_zero hn (hx i)
  have hgl : univ.gcd x ∣ univ.lcm x :=
    (gcd_dvd (mem_univ i₀)).trans (dvd_lcm (mem_univ i₀))
  have hl : univ.lcm x ∣ n := Finset.lcm_dvd fun i _ => hx i
  have h := directed_distance hn hl (hgl.trans hl)
  rw [Nat.gcd_eq_right hgl] at h
  rw [← h, sum_filter]
  apply sum_congr rfl
  intro z hz
  have hp := Nat.prime_of_mem_primeFactors (mem_sigma.mp hz).1
  simp only [decide_eq_true_eq, decide_eq_false_iff_not,
    layer_gcd hp univ ⟨i₀,mem_univ _⟩ x hx0, layer_lcm univ x hx0, mem_univ, true_implies,
    true_and, exists_mem_image, ne_eq, decide_eq_decide]
  apply if_congr _ rfl rfl
  constructor
  · rintro ⟨i,j,hij⟩
    by_cases hi : z.2 < (x i).factorization z.1
    · exact ⟨⟨i,hi⟩,fun hh => hij ⟨fun _ => hh j, fun _ => hi⟩⟩
    · have hj : z.2 < (x j).factorization z.1 := by
        by_contra h'
        exact hij (iff_of_false hi h')
      exact ⟨⟨j,hj⟩,fun hh => hi (hh i)⟩
  · rintro ⟨⟨i,hi⟩,h⟩
    push Not at h
    obtain ⟨j,hj⟩ := h
    exact ⟨i,j,fun he => (not_lt.mpr hj) (he.mp hi)⟩

/-- The balanced obstruction. No large n should have k distinct rows
whose nonconstant cells all have approximately equal log weight at a
common scale between ε log n and log n. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, 2 ≤ k ∧ ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop,
    ∀ x : Fin k → ℕ, Function.Injective x → (∀ i, x i ∈ Erdos886Divisors n ε 1) →
    ∀ R : ℝ, ε * Real.log n ≤ R → R ≤ Real.log n →
    ∃ a : Finset (Fin k), a.Nonempty ∧ aᶜ.Nonempty ∧
      η * R < |Real.log (a.gcd x : ℕ) - Real.log ((a.gcd x).gcd (aᶜ.lcm x)) - (1/2)^k * R|

/-- The clustered obstruction, for arbitrarily large fixed tuple lengths.
The log weight W uses only prime powers on which some pair disagrees.
Every pair differs on less than half of W by a prescribed margin.
Such a tuple should have a cell of arbitrarily small relative weight. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ γ : ℝ, 0 < γ → ∀ m : ℕ, ∃ k : ℕ, m ≤ k ∧
    ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
    ∀ x : Fin k → ℕ, StrictMono x → (∀ i, x i ∈ Erdos886Divisors n ε 1) →
    let W := Real.log (univ.lcm x : ℕ) - Real.log (univ.gcd x : ℕ)
    (∀ i j, i ≠ j → 2 * (Real.log (x i) + Real.log (x j) - 2 * Real.log ((x i).gcd (x j))) +
        γ * Real.log n < W) →
    ∃ a : Finset (Fin k), a.Nonempty ∧ aᶜ.Nonempty ∧
      Real.log (a.gcd x : ℕ) - Real.log ((a.gcd x).gcd (aᶜ.lcm x)) < δ * Real.log n

/-- Each passage to the clustered alternative costs at least γ log n of
variable weight. This can only be repeated a bounded number of times. -/
theorem bound_of_obstructions (h₁ : H1) (h₂ : H2) (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℕ, ∀ᶠ n in atTop, (Erdos886Divisors n ε 1).card ≤ K := by
  classical
  obtain ⟨k,_,η,hη,hk⟩ := h₁ ε hε
  let γ := η^2 * ε / 4
  have hγ : 0 < γ := by unfold γ; positivity
  obtain ⟨M,hM⟩ := uniform_cells (α := (Σ _ : ℕ, ℕ)) k η hη
  let U := fun n : ℕ => n.primeFactors.sigma (fun p => range (n.factorization p))
  let B := fun (d : ℕ) (z : Σ _ : ℕ, ℕ) => decide (z.2 < d.factorization z.1)
  let w := fun (z : Σ _ : ℕ, ℕ) => Real.log z.1
  let V := fun n (s : Finset ℕ) => (U n).filter (fun z => ∃ d ∈ s, ∃ e ∈ s, B d z ≠ B e z)
  let W := fun n s => ∑ z ∈ V n s, w z
  let D := fun d e : ℕ => Real.log d + Real.log e - 2 * Real.log (d.gcd e)
  have hw {n : ℕ} (z) (hz : z ∈ U n) : 0 ≤ w z := by
    have hp := (Nat.prime_of_mem_primeFactors (mem_sigma.mp hz).1).one_lt
    exact Real.log_nonneg (by exact_mod_cast hp.le)
  have hv {n : ℕ} {s : Finset ℕ} (z) (hz : z ∈ V n s) : 0 ≤ w z :=
    hw z (mem_filter.mp hz).1
  have hup (n : ℕ) (hn : n ≠ 0) (s : Finset ℕ) : W n s ≤ Real.log n := by
    apply le_trans _ (layer_total hn).le
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun z hz _ => hw z hz)
  have grow (j : ℕ) : ∃ K : ℕ, ∀ᶠ n : ℕ in atTop, ∀ s ⊆ Erdos886Divisors n ε 1,
      K ≤ s.card → (j : ℝ) * γ * Real.log n ≤ W n s := by
    induction j with
    | zero =>
      refine ⟨0, Eventually.of_forall fun n s _ _ => ?_⟩
      simp only [Nat.cast_zero, zero_mul]
      exact sum_nonneg fun z hz => hv z hz
    | succ j ih =>
      obtain ⟨L,hL⟩ := ih
      obtain ⟨l,hlmin,hl⟩ := h₂ ε hε γ hγ (max L 2)
      have hlL : L ≤ l := (le_max_left _ _).trans hlmin
      obtain ⟨δ,hδ,N,hN⟩ := full_cells (α := (Σ _ : ℕ, ℕ)) l ε hε
      obtain ⟨K,hK⟩ := pair_dichotomy (max M N)
      refine ⟨max 2 K,?_⟩
      filter_upwards [eventually_ge_atTop 2,hL,hk,hl δ hδ] with n hn hL hk hl
      intro s hs hsc
      have hn' : n ≠ 0 := by omega
      have hT : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
      have htot : (∑ z ∈ U n, w z) = Real.log n := layer_total hn'
      have hdiff (d : ℕ) (hd : d ∈ s) (e : ℕ) (he : e ∈ s) (hde : d < e) :
          ε*Real.log n ≤ ∑ z ∈ U n, if B d z = true ∧ B e z = false then w z else 0 := by
        have hd' := hs hd
        have he' := hs he
        exact (window_distance hd' he' hde).trans
          (directed_distance hn' (window_facts hd').1 (window_facts he').1).ge
      have hlo : ε * Real.log n ≤ W n s := by
        have hex : ∃ d ∈ s, ∃ e ∈ s, d < e := by
          obtain ⟨d,e,hd,he,hne⟩ := one_lt_card_iff.mp (show 1 < s.card by omega)
          rcases lt_or_gt_of_ne hne with h|h
          · exact ⟨d,hd,e,he,h⟩
          · exact ⟨e,he,d,hd,h⟩
        obtain ⟨d,hd,e,he,hde⟩ := hex
        apply (hdiff d hd e he hde).trans
        rw [← restrict_distance (U n) w B s hd he]
        apply sum_le_sum
        intro z hz
        split
        · exact le_rfl
        · exact hv z hz
      have hm : 0 < W n s := (mul_pos hε hT).trans_le hlo
      let g := fun d e => W n s - 2 * D d e
      have hsym (d e) : g d e = g e d := by
        simp only [g,D,Nat.gcd_comm d e, add_comm (Real.log d) (Real.log e)]
      obtain ⟨t,ht,hmt,htype⟩ :=
        hK s ((le_max_right _ _).trans hsc) g hsym (η^2/2 * W n s)
      rcases htype with hgood|hcluster
      · have horth : ∀ d ∈ t, ∀ e ∈ t, d ≠ e →
            (∑ z ∈ V n s, (if B d z then (1:ℝ) else -1) *
              (if B e z then 1 else -1) * w z) ≤ η^2/2 * W n s := by
          intro d hd e he hde
          apply le_trans _ (hgood d hd e he hde)
          have hdn := (window_facts (hs (ht hd))).1
          have hen := (window_facts (hs (ht he))).1
          refine (variable_correlation (U n) w B s (ht hd) (ht he)).le.trans ?_
          have h1 : (∑ z ∈ U n, if B d z = true ∧ B e z = false then w z else 0) =
              Real.log d - Real.log (d.gcd e) := directed_distance hn' hdn hen
          have h2 : (∑ z ∈ U n, if B e z = true ∧ B d z = false then w z else 0) =
              Real.log e - Real.log (e.gcd d) := directed_distance hn' hen hdn
          rw [h1,h2,Nat.gcd_comm e d]
          change W n s - _ ≤ W n s - 2 * (Real.log d + Real.log e - 2 * Real.log (d.gcd e))
          linarith
        obtain ⟨x,hx,hx',hp⟩ := hM t (V n s) w B (W n s)
          ((le_max_left _ _).trans hmt) hv hm rfl horth
        have hxs i := hs (ht (hx' i))
        obtain ⟨a,ha,hac,hbad⟩ := hk x hx hxs (W n s) hlo (hup n hn' s)
        let b := fun i => decide (i ∈ a)
        have hb : ∃ i j, b i ≠ b j := by
          obtain ⟨i,hi⟩ := ha
          obtain ⟨j,hj⟩ := hac
          exact ⟨i,j,by simp [b,hi,mem_compl.mp hj]⟩
        have hp' := hp b
        unfold V at hp'
        rw [restrict_cell (U n) w B s x (fun i => ht (hx' i)) b hb] at hp'
        rw [← pattern_weight hn' x (fun i => (window_facts (hxs i)).1) a ha] at hbad
        exact (not_lt_of_ge hp' hbad).elim
      · obtain ⟨x,hx,hx',ha⟩ := hN t (U n) w B (Real.log n) ((le_max_right _ _).trans hmt)
          hw hT htot (fun d hd e he => hdiff d (ht hd) e (ht he))
        let u := univ.image x
        have hu : u ⊆ s := image_subset_iff.mpr fun i _ => ht (hx' i)
        have huc : L ≤ u.card := by
          unfold u
          rwa [card_image_of_injective _ hx.injective, card_univ, Fintype.card_fin]
        have hprev := hL u (hu.trans hs) huc
        have hdrop : W n u + γ * Real.log n ≤ W n s := by
          by_contra! hfail
          have hpair (i j : Fin l) (h : i ≠ j) :
              2 * D (x i) (x j) + γ * Real.log n < W n u := by
            have hc := hcluster _ (hx' i) _ (hx' j) (hx.injective.ne h)
            unfold g at hc
            have hb : 2 * (γ * Real.log n) ≤ η^2/2 * W n s := by
              unfold γ
              nlinarith only [mul_le_mul_of_nonneg_left hlo (sq_nonneg η)]
            linarith
          have hxs i := hs (ht (hx' i))
          have hxn i := (window_facts (hxs i)).1
          have hwidth : W n u = Real.log (univ.lcm x : ℕ) - Real.log (univ.gcd x : ℕ) := by
            convert! tuple_width hn' (by omega : 0 < l) x hxn using 1
            unfold W V w B U u
            congr 2
          rw [hwidth] at hpair
          obtain ⟨a,hmem,_,hbad⟩ := hl x hx hxs hpair
          rw [← pattern_weight hn' x hxn a hmem] at hbad
          exact not_lt_of_ge (ha (fun i => decide (i ∈ a))) hbad
        rw [Nat.cast_succ]
        linarith
  obtain ⟨j,hj⟩ := exists_nat_gt (1 / γ)
  obtain ⟨K,hK⟩ := grow j
  refine ⟨K,?_⟩
  filter_upwards [eventually_ge_atTop 2, hK] with n hn hK
  by_contra! h
  have hT : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  have hlt := mul_lt_mul_of_pos_right ((div_lt_iff₀ hγ).mp hj) hT
  rw [one_mul] at hlt
  exact not_lt_of_ge ((hK _ (by exact subset_rfl) h.le).trans (hup n (by omega) _)) hlt

/-- The two obstructions are necessary as well as sufficient. -/
theorem criterion :
    (∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ᶠ n in atTop, (Erdos886Divisors n ε 1).card ≤ K) ↔
      H1 ∧ H2 := by
  classical
  constructor
  · intro h
    have hshort {n K l : ℕ} {ε : ℝ} (hn : (Erdos886Divisors n ε 1).card ≤ K)
        (hKl : K < l) (x : Fin l → ℕ) (hx : Function.Injective x)
        (hm : ∀ i, x i ∈ Erdos886Divisors n ε 1) : False := by
      have hi : univ.image x ⊆ Erdos886Divisors n ε 1 :=
        image_subset_iff.mpr fun i _ => hm i
      have hc := (card_le_card hi).trans hn
      rw [card_image_of_injective _ hx, card_univ, Fintype.card_fin] at hc
      exact not_lt_of_ge hc hKl
    constructor
    · intro ε hε
      obtain ⟨K,hK⟩ := h ε hε
      refine ⟨K+2,by omega,1,one_pos,?_⟩
      filter_upwards [hK] with n hn
      exact fun x hx hm => (hshort hn (by omega : K < K+2) x hx hm).elim
    · intro ε hε γ _ m
      obtain ⟨K,hK⟩ := h ε hε
      refine ⟨K+m+1,by omega, fun _ _ => ?_⟩
      filter_upwards [hK] with n hn
      exact fun x hx hm => (hshort hn (by omega : K < K+m+1) x hx.injective hm).elim
  · exact fun h => bound_of_obstructions h.1 h.2

theorem main : H1 → H2 → type_of% @Erdos886.erdos_886 := by
  exact fun h₁ h₂ => criterion.mpr ⟨h₁,h₂⟩

end OMA.R_Erdos886_erdos_886_R2
