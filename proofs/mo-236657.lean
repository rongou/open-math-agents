import OMAStatements.S_mo_236657
-- Source: key potential-function argument adapted from bufoproover's proof of the earlier version of this statement, https://github.com/lefttosolve2/open-math-agents/pull/188600

open Finset
open scoped BigOperators
namespace OMA.Regular236657

variable {V : Type*} [DecidableEq V]

def dg (N : V → Finset V) (S : Finset V) (v : V) : ℝ := ((S.filter fun w => w ∈ N v).card : ℝ)

lemma dg_nonneg (N : V → Finset V) (S : Finset V) (v : V) : 0 ≤ dg N S v := by
  unfold dg
  positivity

lemma dg_mono (N : V → Finset V) {S T : Finset V} (h : S ⊆ T) (v : V) : dg N S v ≤ dg N T v := by
  unfold dg
  exact_mod_cast card_le_card (filter_subset_filter (fun w => w ∈ N v) h)

lemma dg_insert (N : V → Finset V) {S : Finset V} {w : V} (hw : w ∉ S) (v : V) :
    dg N (insert w S) v = dg N S v + if w ∈ N v then 1 else 0 := by
  unfold dg
  rw [filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (fun hh => hw (mem_filter.mp hh).1)]
    push_cast
    rfl
  · simp

lemma swap_sum (N : V → Finset V) (S H : Finset V) (f : V → ℝ) :
    (∑ w ∈ S, ∑ v ∈ H.filter (fun v => w ∈ N v), f v) = ∑ v ∈ H, dg N S v * f v := by
  simp_rw [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro v hv
  rw [← sum_filter]
  simp [dg]

lemma inv_diff {x : ℝ} (hx : 0 ≤ x) :
    1 / (x + 1) = 1 / (x + 1 + 1) + 1 / ((x + 1) * (x + 1 + 1)) := by
  field_simp

lemma diff_cost (N : V → Finset V) (H S : Finset V) (c : V → ℝ) {w : V} (hw : w ∉ H ∪ S) :
    (∑ v ∈ H, 1 / (dg N (H ∪ S) v + 1)) + (∑ v ∈ S, c v) =
    ((∑ v ∈ H, 1 / (dg N (H ∪ insert w S) v + 1)) + ∑ v ∈ insert w S, c v) - c w +
      ∑ v ∈ H.filter (fun v => w ∈ N v), 1 / ((dg N (H ∪ S) v + 1) * (dg N (H ∪ insert w S) v + 1)) := by
  have hwS : w ∉ S := fun h => hw (mem_union_right _ h)
  have hU : H ∪ insert w S = insert w (H ∪ S) := by ext x; simp
  rw [hU, sum_filter, sum_insert hwS]
  have hh : ∀ v : V, 1 / (dg N (H ∪ S) v + 1) = 1 / (dg N (insert w (H ∪ S)) v + 1) +
      if w ∈ N v then 1 / ((dg N (H ∪ S) v + 1) * (dg N (insert w (H ∪ S)) v + 1)) else 0 := by
    intro v
    rw [dg_insert N hw v]
    split_ifs with h
    · exact inv_diff (dg_nonneg N (H ∪ S) v)
    · simp
  have he := sum_congr (f := fun v => 1 / (dg N (H ∪ S) v + 1)) (s₁ := H) rfl (fun v _ => hh v)
  rw [sum_add_distrib] at he
  rw [he]
  ring

lemma sum_at_most_one {W : Type*} (T : Finset W) (x : W → ℝ) (hx : ∀ v, 0 ≤ x v)
    (h : (∑ v ∈ T, 1 / ((x v + 1) * (x v + 1 + 1))) ≤ 1 / ((T.card : ℝ) + 1)) :
    (∑ v ∈ T, 1 / (x v + 1 + 1)) ≤ 1 := by
  let a := fun v => 1 / (x v + 1 + 1)
  let b := fun v => 1 / ((x v + 1) * (x v + 1 + 1))
  have hab : ∀ v, a v ^ 2 ≤ b v := by
    intro v
    have hp := hx v
    dsimp [a, b]
    rw [div_pow, one_pow]
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  have hb : ∀ v, 0 ≤ b v := by intro v; have := hx v; dsimp [b]; positivity
  have hcs : (∑ v ∈ T, a v) ^ 2 ≤ (T.card : ℝ) * ∑ v ∈ T, b v := by
    simpa using (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul T
      (f := fun _ => (1 : ℝ)) (g := b) (r := a) (fun _ _ => zero_le_one)
      (fun v _ => hb v) (fun v _ => by simpa using hab v))
  have hmul := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) T.card)
  have hone : (T.card : ℝ) * (1 / ((T.card : ℝ) + 1)) ≤ 1 := by
    rw [mul_one_div]
    exact (div_le_one (by positivity)).2 (by linarith)
  change (∑ v ∈ T, a v) ≤ 1
  have hsq := hcs.trans (hmul.trans hone)
  nlinarith

set_option maxHeartbeats 800000 in
lemma exists_small_recip [Fintype V] (N : V → Finset V) (H : Finset V)
    (hN : ∀ v w, w ∈ N v ↔ v ∈ N w) (L : ℝ) (hL : 0 < L)
    (hH : ∀ v ∈ H, L ≤ dg N univ v) :
    ∃ R : Finset V, H ⊆ R ∧ (∑ v ∈ R, 1 / (dg N R v + 1)) ≤ 4 * Fintype.card V / L := by
  classical
  let c := fun w => 1 / (dg N H w + 1)
  let F := fun S : Finset V => (∑ v ∈ H, 1 / (dg N (H ∪ S) v + 1)) + ∑ w ∈ S, c w
  obtain ⟨S, hS, hmin⟩ := exists_min_image (univ \ H).powerset F
    ⟨∅, mem_powerset.mpr (empty_subset _)⟩
  have hSH := mem_powerset.mp hS
  let R := H ∪ S
  let x := dg N R
  let f := fun v => 1 / (x v + 1 + 1)
  have hR : H ⊆ R := subset_union_left
  have hSR : S ⊆ R := subset_union_right
  have hx : ∀ v, 0 ≤ x v := dg_nonneg N R
  have hf : ∀ v, 0 ≤ f v := by intro v; have := hx v; dsimp [f]; positivity
  have hcol : ∀ w ∉ R, (∑ v ∈ H.filter (fun v => w ∈ N v), f v) ≤ 1 := by
    intro w hw
    have hwH : w ∉ H := fun hh => hw (hR hh)
    have hsub : insert w S ⊆ univ \ H := by
      intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · simp [hwH]
      · exact hSH hz
    have hm := hmin _ (mem_powerset.mpr hsub)
    have hd := diff_cost N H S c hw
    change F S = F (insert w S) - c w + _ at hd
    have hadd : (∑ v ∈ H.filter (fun v => w ∈ N v), 1 / ((x v + 1) * (x v + 1 + 1))) ≤ c w := by
      have heq : (∑ v ∈ H.filter (fun v => w ∈ N v), 1 / ((x v + 1) * (x v + 1 + 1))) =
          ∑ v ∈ H.filter (fun v => w ∈ N v), 1 / ((dg N (H ∪ S) v + 1) * (dg N (H ∪ insert w S) v + 1)) := by
        apply sum_congr rfl
        intro v hv
        have hu : H ∪ insert w S = insert w R := by ext z; simp [R]
        rw [hu, dg_insert N hw, if_pos (mem_filter.mp hv).2]
      rw [heq]
      linarith
    apply sum_at_most_one _ x hx
    have hfilter : H.filter (fun v => w ∈ N v) = H.filter (fun v => v ∈ N w) :=
      filter_congr fun v _ => hN v w
    rw [show 1 / (((H.filter fun v => w ∈ N v).card : ℝ) + 1) = c w by rw [hfilter]; rfl]
    exact hadd
  have hleft : (∑ v ∈ H, dg N univ v * f v) ≤ Fintype.card V := by
    rw [← swap_sum, ← sum_sdiff (subset_univ R)]
    have hu : (∑ w ∈ univ \ R, ∑ v ∈ H.filter (fun v => w ∈ N v), f v) ≤ ((univ \ R).card : ℝ) := by
      simpa using (sum_le_sum (s := univ \ R) (g := fun _ => (1 : ℝ))
        (fun w hw => hcol w (mem_sdiff.mp hw).2))
    have hr : (∑ w ∈ R, ∑ v ∈ H.filter (fun v => w ∈ N v), f v) ≤ (R.card : ℝ) := by
      rw [swap_sum]
      calc
        (∑ v ∈ H, x v * f v) ≤ ∑ _v ∈ H, (1 : ℝ) := by
          apply sum_le_sum
          intro v hv
          have := hx v
          dsimp [f]
          rw [mul_one_div]
          exact (div_le_one (by positivity)).2 (by linarith)
        _ ≤ (R.card : ℝ) := by simpa using (show (H.card : ℝ) ≤ R.card by exact_mod_cast card_le_card hR)
    have hc : (univ \ R).card + R.card = Fintype.card V := by
      simpa using card_sdiff_add_card_eq_card (subset_univ R)
    have hc' : ((univ \ R).card : ℝ) + (R.card : ℝ) = Fintype.card V := by exact_mod_cast hc
    linarith
  have hsmall : (∑ v ∈ H, f v) ≤ Fintype.card V / L := by
    apply (le_div_iff₀ hL).2
    rw [mul_comm, mul_sum]
    exact (sum_le_sum fun v hv => mul_le_mul_of_nonneg_right (hH v hv) (hf v)).trans hleft
  have hrec : (∑ v ∈ H, 1 / (x v + 1)) ≤ 2 * Fintype.card V / L := by
    calc
      _ ≤ ∑ v ∈ H, 2 * f v := by
        apply sum_le_sum
        intro v hv
        have := hx v
        dsimp [f]
        rw [mul_one_div]
        apply (div_le_div_iff₀ (by positivity) (by positivity)).2
        linarith
      _ = 2 * (∑ v ∈ H, f v) := by rw [mul_sum]
      _ ≤ _ := by rw [mul_div_assoc]; gcongr
  have hrem : ∀ w ∈ S, c w ≤ ∑ v ∈ H.filter (fun v => w ∈ N v), 1 / (x v * (x v + 1)) := by
    intro w hw
    have hwH := (mem_sdiff.mp (hSH hw)).2
    have hw' : w ∉ H ∪ S.erase w := by simp [hwH]
    have hh := diff_cost N H (S.erase w) c hw'
    rw [insert_erase hw] at hh
    change F (S.erase w) = F S - c w + _ at hh
    have hm := hmin (S.erase w) (mem_powerset.mpr ((erase_subset _ _).trans hSH))
    have hc : c w ≤ ∑ v ∈ H.filter (fun v => w ∈ N v),
        1 / ((dg N (H ∪ S.erase w) v + 1) * (x v + 1)) := by linarith
    refine hc.trans (le_of_eq (sum_congr rfl fun v hv => ?_))
    have hu : H ∪ insert w (S.erase w) = insert w (H ∪ S.erase w) := by ext z; simp
    have heq := dg_insert N hw' v
    rw [← hu, insert_erase hw, if_pos (mem_filter.mp hv).2] at heq
    rw [← heq]
  have hcost : (∑ w ∈ S, c w) ≤ ∑ v ∈ H, 1 / (x v + 1) := by
    refine (sum_le_sum hrem).trans ?_
    rw [swap_sum]
    apply sum_le_sum
    intro v hv
    have hxv := hx v
    have hd := dg_mono N hSR v
    change dg N S v ≤ x v at hd
    calc
      _ ≤ x v * (1 / (x v * (x v + 1))) := by gcongr
      _ ≤ 1 / (x v + 1) := by
        by_cases hz : x v = 0
        · simp [hz]
        · have hp : 0 < x v := lt_of_le_of_ne hxv (Ne.symm hz)
          have he : x v * (1 / (x v * (x v + 1))) = 1 / (x v + 1) := by field_simp
          rw [he]
  refine ⟨R, hR, ?_⟩
  have hdisj : Disjoint H S := disjoint_left.mpr fun v hvH hvS => (mem_sdiff.mp (hSH hvS)).2 hvH
  change (∑ v ∈ H ∪ S, 1 / (x v + 1)) ≤ _
  rw [sum_union hdisj]
  have hc' : (∑ w ∈ S, 1 / (x w + 1)) ≤ ∑ w ∈ S, c w := by
    apply sum_le_sum
    intro w hw
    have := dg_nonneg N H w
    apply one_div_le_one_div_of_le (by positivity)
    gcongr
    exact dg_mono N hR w
  calc
    _ ≤ 2 * Fintype.card V / L + 2 * Fintype.card V / L := add_le_add hrec ((hc'.trans hcost).trans hrec)
    _ = _ := by rw [← add_div]; congr 1; ring

lemma tail_bound (N : V → Finset V) (R : Finset V) {k B : ℝ} (hk : 1 ≤ k)
    (hB : (∑ v ∈ R, 1 / (dg N R v + 1)) ≤ B) :
    ((R.filter fun v => dg N R v ≤ k).card : ℝ) ≤ (k + 1) * B := by
  classical
  let T := R.filter fun v => dg N R v ≤ k
  have hk' : 0 < k + 1 := by linarith
  have hT : (T.card : ℝ) / (k + 1) ≤ ∑ v ∈ T, 1 / (dg N R v + 1) := by
    rw [← mul_one_div]
    simpa using (sum_le_sum (s := T) (f := fun _ => 1 / (k + 1)) (g := fun v => 1 / (dg N R v + 1))
      (fun v hv => one_div_le_one_div_of_le (by have := dg_nonneg N R v; positivity)
        (add_le_add (mem_filter.mp hv).2 le_rfl)))
  have hh : (∑ v ∈ T, 1 / (dg N R v + 1)) ≤ ∑ v ∈ R, 1 / (dg N R v + 1) :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun v _ _ => by have := dg_nonneg N R v; positivity)
  rw [mul_comm]
  exact (div_le_iff₀ hk').mp (hT.trans (hh.trans hB))

end OMA.Regular236657

open OMA.Regular236657 in
set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_236657.main := by
  classical
  intro d hd
  refine ⟨d + 4, ?_⟩
  intro n hn2 t G hb hD
  have hn0 : (0 : ℝ) < n := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    linarith
  let L : ℝ := (2 : ℝ) ^ t / (n : ℝ) ^ d
  have hL : 0 < L := by positivity
  let N : OMA.S_mo_236657.Vertices n → Finset (OMA.S_mo_236657.Vertices n) :=
    fun v => G.neighborFinset v
  let H : Finset (OMA.S_mo_236657.Vertices n) := univ.filter (fun v => L ≤ dg N univ v)
  have hN : ∀ v w, w ∈ N v ↔ v ∈ N w := by
    intro v w
    simpa only [N, SimpleGraph.mem_neighborFinset] using G.adj_comm v w
  obtain ⟨R, hHR, hrec⟩ := exists_small_recip N H hN L hL (fun v hv => (mem_filter.mp hv).2)
  let G₁ : G.Subgraph := (⊤ : G.Subgraph).induce (↑R : Set (OMA.S_mo_236657.Vertices n))
  have hdeg : ∀ v, dg N univ v = (G.degree v : ℝ) := by
    intro v
    have hh : univ.filter (fun w => w ∈ N v) = N v := by ext w; simp
    rw [dg, hh]
    simp only [N]
    rw [G.card_neighborFinset_eq_degree]
  have hdeg₁ : ∀ v ∈ R, dg N R v = (G₁.degree v : ℝ) := by
    intro v hv
    rw [← G₁.finset_card_neighborSet_eq_degree]
    have hh : R.filter (fun w => w ∈ N v) = (G₁.neighborSet v).toFinset := by
      ext w
      simp [G₁, N, hv]
    rw [dg, hh]
  refine ⟨G₁, ?_, ?_⟩
  · intro v hv
    have hvR : v ∈ R := hHR (mem_filter.mpr ⟨mem_univ _, by rw [hdeg]; exact hv⟩)
    simpa [G₁] using hvR
  intro s hs
  let k : ℝ := (2 : ℝ) ^ (t - s)
  have hk : 1 ≤ k := Real.one_le_rpow (by norm_num) (by linarith)
  let T := R.filter (fun v => dg N R v ≤ k)
  refine le_trans (Nat.cast_le.mpr (Finset.card_le_card (t := T) ?_)) ?_
  · intro v hv
    rw [mem_filter] at hv
    obtain ⟨-, hvG, hvd⟩ := hv
    have hvR : v ∈ R := by simpa [G₁] using hvG
    rw [mem_filter]
    refine ⟨hvR, ?_⟩
    rw [hdeg₁ v hvR]
    convert hvd using 3
  have hcard : (Fintype.card (OMA.S_mo_236657.Vertices n) : ℝ) = 2 * (2 : ℝ) ^ (n : ℝ) := by
    simp [Fintype.card_sum, Real.rpow_natCast, two_mul]
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hn4 : (16 : ℝ) ≤ (n : ℝ) ^ (4 : ℝ) := by
    have h4 : (n : ℝ) ^ (4 : ℝ) = (n : ℝ) ^ (4 : ℕ) := by
      exact_mod_cast Real.rpow_natCast (n : ℝ) 4
    rw [h4]
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    nlinarith [mul_le_mul this this (by norm_num) (by linarith)]
  have hpos : 0 < (2 : ℝ) ^ ((n : ℝ) - s) * (n : ℝ) ^ d := by positivity
  have hexp : (2 : ℝ) ^ (n : ℝ) * k / (2 : ℝ) ^ t = (2 : ℝ) ^ ((n : ℝ) - s) := by
    simp only [k]
    rw [← Real.rpow_add h2, ← Real.rpow_sub h2]
    congr 1
    ring
  calc
    (T.card : ℝ) ≤ (k + 1) * (4 * Fintype.card (OMA.S_mo_236657.Vertices n) / L) :=
      tail_bound N R hk hrec
    _ ≤ (2 * k) * (4 * Fintype.card (OMA.S_mo_236657.Vertices n) / L) := by
      apply mul_le_mul_of_nonneg_right (by linarith)
      positivity
    _ = 16 * ((2 : ℝ) ^ (n : ℝ) * k / (2 : ℝ) ^ t) * (n : ℝ) ^ d := by
      rw [hcard]
      simp only [L]
      have : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
      have : (0 : ℝ) < (n : ℝ) ^ d := by positivity
      field_simp
      ring
    _ = 16 * ((2 : ℝ) ^ ((n : ℝ) - s) * (n : ℝ) ^ d) := by rw [hexp]; ring
    _ ≤ (n : ℝ) ^ (4 : ℝ) * ((2 : ℝ) ^ ((n : ℝ) - s) * (n : ℝ) ^ d) :=
      mul_le_mul_of_nonneg_right hn4 hpos.le
    _ = (2 : ℝ) ^ ((n : ℝ) - s) * (n : ℝ) ^ (d + 4) := by
      rw [Real.rpow_add hn0]
      ring
