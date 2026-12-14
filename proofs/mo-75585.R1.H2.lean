import OMAReductions.R_mo_75585_R1

-- Step mo-75585.R1.H2 of reduction mo-75585.R1.
-- The body below is the ACCEPTED root proof proofs/mo-75585.lean vendored verbatim, except: line 1 is the
-- reduction import (the root imported OMAStatements.S_mo_75585) and its final theorem is renamed
-- (OMA.solution -> oma_root_main_mo_75585); all credit for that proof goes to its author(s).
-- The step is derived from the root theorem in the tail after it.
-- Assembled by @poyih (Claude Code, claude-opus-5-5).

/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @max-otc (upstream commit 73484916d60da8262f30c2ed5a18a92033a2b5bd).
Proof from @bufoproover (PR #201393, commit 5506b5607e98fd48f5206d10fb100523f7261e74).
Source: https://github.com/bufoproover/open-math-agents/blob/5506b5607e98fd48f5206d10fb100523f7261e74/proofs/mo-75585.lean
Changes: added source attribution, normalized line endings, and addressed Lean warnings.
-/

open Finset
namespace OMAC

def unionClosure {α : Type*} [DecidableEq α] (F : Finset (Finset α)) : Finset (Finset α) :=
  (F.powerset.erase ∅).image (fun G => G.biUnion id)

lemma gen_eq (F : Finset (Finset ℕ)) : OMA.S_mo_75585.gen F = unionClosure F := by
  unfold OMA.S_mo_75585.gen unionClosure
  have h : F.powerset.filter (fun G => G.Nonempty) = F.powerset.erase ∅ := by
    ext G
    simp [nonempty_iff_ne_empty, and_comm]
  rw [h]
  simp only [Finset.sup_eq_biUnion]

def w (k t : ℕ) : ℚ := 1 / ((k+t).choose k : ℚ)
lemma wp (k t : ℕ) : 0 < w k t := by
  have h := Nat.choose_pos (show k ≤ k+t by omega)
  unfold w
  positivity
lemma wrec (k t : ℕ) : (t+1 : ℚ) * w k t = (k+t+1 : ℚ) * w k (t+1) := by
  have h := Nat.add_one_mul_choose_eq (t+k) t
  rw [Nat.choose_symm_add, show t+k+1 = t+1+k by omega, Nat.choose_symm_add] at h
  unfold w
  have h1 := (Nat.choose_pos (show k ≤ k+t by omega)).ne'
  have h2 := (Nat.choose_pos (show k ≤ k+(t+1) by omega)).ne'
  field_simp
  exact_mod_cast (by simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc, Nat.mul_comm] using h.symm : (t+1)*((k+(t+1)).choose k) = ((k+t).choose k)*(k+t+1))
lemma wdiff (k t : ℕ) : w k (t+1) - w k t = -(k : ℚ) * w k (t+1) / (t+1) := by
  have h := wrec k t
  field_simp
  linarith
lemma wdec {k : ℕ} (hk : 0 < k) (t : ℕ) : w k (t+1) - w k t < 0 := by
  rw [wdiff]; have := wp k (t+1)
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by exact_mod_cast neg_lt_zero.mpr (show (0:ℤ) < k by exact_mod_cast hk)) this) (by positivity)
lemma wconv (k : ℕ) : Monotone (fun t => w k (t+1) - w k t) := by
  apply monotone_nat_of_le_succ
  intro t
  by_cases hk : k = 0
  · simp [hk,w]
  have h := wdec (Nat.pos_of_ne_zero hk) (t+1)
  simp only [wdiff, Nat.cast_add,Nat.cast_one,mul_div_assoc]
  have hle : w k (t+1+1) ≤ w k (t+1) := by linarith
  exact mul_le_mul_of_nonpos_left (div_le_div₀ (wp _ _).le hle (by positivity) (by linarith : (t:ℚ)+1 ≤ t+1+1)) (neg_nonpos.mpr (Nat.cast_nonneg k))

lemma tangent (f : ℕ → ℚ) (h : Monotone (fun t => f (t+1)-f t)) (d t : ℕ) :
    f d + ((t:ℚ)-d)*(f (d+1)-f d) ≤ f t := by
  by_cases ht : d ≤ t
  · induction t, ht using Nat.le_induction with
    | base => simp
    | succ t ht ih => have hh := h ht; dsimp at hh; push_cast; linarith
  · have lower (s j : ℕ) (hj : s+j=d) : f d + ((s:ℚ)-d)*(f (d+1)-f d) ≤ f s := by
      induction j generalizing s with
      | zero => simp_all
      | succ j ih =>
        have hh := h (show s ≤ d by omega)
        have hi := ih (s+1) (by omega)
        dsimp at hh; push_cast at hi; linarith
    exact lower t (d-t) (by omega)
lemma sum_tangent {ι : Type*} (I : Finset ι) (T : ι → ℕ) (f : ℕ → ℚ) (h : Monotone (fun t => f (t+1)-f t)) (d : ℕ) :
    (I.card : ℚ)*f d + ((∑ i ∈ I, (T i : ℚ)) - I.card*d)*(f (d+1)-f d) ≤ ∑ i ∈ I, f (T i) := by
  have hh := sum_le_sum (s := I) (fun i _ => tangent f h d (T i))
  simpa only [sum_add_distrib, ← sum_mul, sum_sub_distrib,sum_const,nsmul_eq_mul] using hh

def value (k M t : ℕ) : ℚ := ∑ j ∈ range (M+1), (t.choose j : ℚ)* w k j
lemma valconv (k M : ℕ) : Monotone (fun t => value k M (t+1)- value k M t) := by
  have diff (t : ℕ) : value k M (t+1) - value k M t = ∑ j ∈ range (M+1), (if j = 0 then 0 else (t.choose (j-1) : ℚ) * w k j) := by
    rw [value, value, ← sum_sub_distrib]
    apply sum_congr rfl; intro j hj
    cases j with
    | zero => simp
    | succ j => simp [Nat.choose_succ_succ, add_mul]
  intro a b hab
  simp only [diff]
  apply sum_le_sum; intro j hj; split <;> first | rfl | exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_choose j.pred hab) (wp _ _).le
lemma valinc (k d : ℕ) : 0 < value k (d+1) (d+1) - value k (d+1) d := by
  apply sub_pos.mpr
  apply sum_lt_sum
  · intro j hj; exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_succ d j) (wp ..).le
  · refine ⟨1,mem_range.mpr (by omega),?_⟩
    apply mul_lt_mul_of_pos_right _ (wp ..); simp
lemma identity (k d : ℕ) : (((k+d).choose k : ℚ)*value k (d+1) d) = ((Icc k (k+d)).sum (Nat.choose (k+d)) : ℕ) := by
  unfold value
  rw [sum_range_succ]; simp only [Nat.choose_succ_self,Nat.cast_zero,zero_mul,add_zero,mul_sum,Nat.cast_sum]
  apply sum_bij' (fun i _ => k+i) (fun j _ => j-k)
  · intro i hi; simp only [mem_range] at hi; simp; omega
  · intro j hj; simp only [mem_Icc] at hj; simp; omega
  · intro i _; omega
  · intro j hj; simp only [mem_Icc] at hj; omega
  · intro i hi
    have hh := Nat.choose_mul (n := k+d) (k := k+i) (s := k) (by omega : k ≤ k+i)
    simp only [Nat.add_sub_cancel_left] at hh
    have hp := Nat.choose_pos (show k ≤ k+i by omega)
    dsimp [w]
    field_simp
    exact_mod_cast (by simpa [Nat.mul_comm] using hh.symm : (k+d).choose k * d.choose i = (k+i).choose k * (k+d).choose (k+i))

variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)} {B : Finset α → Finset α} {k : ℕ} {V : Finset α}
structure Good (F : Finset (Finset α)) (B : Finset α → Finset α) (k : ℕ) (V : Finset α) : Prop where
  asub : ∀ A ∈ F, A ⊆ V
  bsub : ∀ A ∈ F, B A ⊆ V
  size : ∀ A ∈ F, A.card = k
  selfDis : ∀ A ∈ F, Disjoint A (B A)
  cross : ∀ A ∈ F, ∀ C ∈ F, A ≠ C → ¬Disjoint A (B C)
def tot (F : Finset (Finset α)) (B : Finset α → Finset α) (k : ℕ) : ℚ := ∑ A ∈ F, w k (B A).card
def cut (F : Finset (Finset α)) (x : α) := F.filter (fun A => x ∉ A)
def del (B : Finset α → Finset α) (x : α) (A : Finset α) := (B A).erase x
lemma goodCut (g : Good F B k V) (x : α) : Good (cut F x) (del B x) k (V.erase x) := by
  constructor
  · intro A h; obtain ⟨ha,hx⟩ := mem_filter.mp h
    exact fun y hy => mem_erase.mpr ⟨fun e => hx (e ▸ hy), g.asub A ha hy⟩
  · intro A h y hy; exact mem_erase.mpr ⟨(mem_erase.mp hy).1, g.bsub A (mem_filter.mp h).1 (mem_erase.mp hy).2⟩
  · intro A h; exact g.size A (mem_filter.mp h).1
  · intro A h; exact (g.selfDis A (mem_filter.mp h).1).mono_right (erase_subset _ _)
  · intro A ha C hc hne hdis
    obtain ⟨y,hy,hy'⟩ := not_disjoint_iff.mp (g.cross A (mem_filter.mp ha).1 C (mem_filter.mp hc).1 hne)
    exact disjoint_left.mp hdis hy (mem_erase.mpr ⟨fun e => (mem_filter.mp ha).2 (e ▸ hy),hy'⟩)
lemma sumCuts (g : Good F B k V) (hb : ∀ A ∈ F, (B A).Nonempty) :
    (∑ x ∈ V, tot (cut F x) (del B x) k) = V.card * tot F B k := by
  classical
  simp only [tot, cut, sum_filter, del]
  rw [sum_comm, mul_sum]
  apply sum_congr rfl; intro A hA
  have hD := g.selfDis A hA
  have hun := union_subset (g.asub A hA) (g.bsub A hA)
  have part := union_sdiff_of_subset hun
  have dj := disjoint_sdiff (s := A ∪ B A) (t := V)
  conv_lhs => arg 1; rw [← part]
  rw [sum_union dj, sum_union hD]
  have hz : (∑ x ∈ A, if x ∉ A then w k ((B A).erase x).card else 0) = 0 := sum_eq_zero (fun x hx => by simp [hx])
  rw [hz, zero_add]
  have hb' : 0 < (B A).card := (hb A hA).card_pos
  obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hb'.ne'
  have h1 : (∑ x ∈ B A, if x ∉ A then w k ((B A).erase x).card else 0) = (t+1 : ℚ)*w k t := by
    rw [sum_congr rfl (g := fun _ => w k t) (fun x hx => by simp [disjoint_right.mp hD hx,card_erase_of_mem hx,ht])]; simp [ht]
  have h2 : (∑ x ∈ V \ (A ∪ B A), if x ∉ A then w k ((B A).erase x).card else 0) = ((V \ (A ∪ B A)).card : ℚ)*w k (t+1) := by
    rw [sum_congr rfl (g := fun _ => w k (t+1)) (fun x hx => by
      have hh := (mem_sdiff.mp hx).2
      simp only [mem_union,not_or] at hh
      simp [hh.1, erase_eq_of_notMem hh.2,ht])]; simp
  rw [h1,h2,wrec, ht]
  have hc := card_sdiff_add_card_eq_card hun
  rw [card_union_of_disjoint hD, g.size _ hA, ht] at hc
  have hc' : (((V \ (A ∪ B A)).card : ℚ) + (k+(t+1)) = V.card) := by exact_mod_cast hc
  linear_combination w k (t+1) * hc'
lemma boll (g : Good F B k V) : tot F B k ≤ 1 := by
  classical
  induction V using Finset.strongInduction generalizing F B with
  | H V ih =>
    by_cases hb : ∀ A ∈ F, (B A).Nonempty
    · by_cases hV : V.Nonempty
      · have hs := sum_le_sum (s := V) (g := fun _ => (1:ℚ)) fun x hx => ih (V.erase x) (erase_ssubset hx) (goodCut g x)
        rw [sumCuts g hb] at hs
        simp only [sum_const,nsmul_eq_mul,mul_one] at hs
        exact (le_of_mul_le_mul_left (by simpa using hs : (V.card : ℚ)*tot F B k ≤ V.card*1) (by exact_mod_cast hV.card_pos))
      · have hF : F = ∅ := eq_empty_iff_forall_notMem.mpr fun A ha => hV ((hb A ha).mono (g.bsub A ha))
        simp [hF,tot]
    · push Not at hb
      obtain ⟨A,hA,hB⟩ := hb
      have h0 : B A = ∅ := by simpa using hB
      have hF : F = {A} := eq_singleton_iff_unique_mem.mpr ⟨hA,fun C hc => by
        by_contra hn
        exact g.cross C hc A hA hn (by simp [h0])⟩
      simp [hF,tot,h0,w]
lemma satCut (g : Good F B k V) (hb : ∀ A ∈ F, (B A).Nonempty) (he : tot F B k = 1) (x : α) (hx : x ∈ V) : tot (cut F x) (del B x) k = 1 := by
  have hh := sumCuts g hb
  rw [he,mul_one] at hh
  by_contra hn
  have hs := sum_lt_sum (s := V) (g := fun _ => (1:ℚ)) (fun y _ => boll (goodCut g y)) ⟨x,hx,lt_of_le_of_ne (boll (goodCut g x)) hn⟩
  simp [hh] at hs
lemma swapMem (g : Good F B k V) (he : tot F B k = 1) {A : Finset α} (ha : A ∈ F) {x b : α} (hx : x ∈ A) (hb : b ∈ B A) : insert b (A.erase x) ∈ F := by
  classical
  induction V using Finset.strongInduction generalizing F B with
  | H V ih =>
    have hbA : b ∉ A := disjoint_right.mp (g.selfDis A ha) hb
    have hn : ∀ C ∈ F, (B C).Nonempty := by
      intro C hc; by_cases hh : C = A
      · exact hh ▸ ⟨b,hb⟩
      · obtain ⟨z,_,hz⟩ := not_disjoint_iff.mp (g.cross A ha C hc (Ne.symm hh)); exact ⟨z,hz⟩
    by_cases hs : V ⊆ insert b A
    · have h := satCut g hn he x (g.asub A ha hx)
      have hh : (cut F x).Nonempty := by
        by_contra! h0
        simp [h0,tot] at h
      obtain ⟨C,hC⟩ := hh
      obtain ⟨hc,hxc⟩ := mem_filter.mp hC
      have hsub : C ⊆ insert b (A.erase x) := by
        intro z hz
        rcases mem_insert.mp (hs (g.asub C hc hz)) with h | h
        · exact mem_insert.mpr (Or.inl h)
        · exact mem_insert.mpr (Or.inr (mem_erase.mpr ⟨fun e => hxc (e ▸ hz),h⟩))
      have hcard : (insert b (A.erase x)).card = k := by rw [card_insert_of_notMem (fun h => hbA (mem_of_mem_erase h)),card_erase_of_mem hx,← g.size A ha]; have := card_pos.mpr ⟨x,hx⟩; omega
      exact eq_of_subset_of_card_le hsub (by rw [hcard,g.size C hc]) ▸ hc
    · obtain ⟨z,hz,hz'⟩ := not_subset.mp hs
      simp only [mem_insert,not_or] at hz'
      have h := ih (V.erase z) (erase_ssubset hz) (goodCut g z) (satCut g hn he z hz) (show A ∈ cut F z from mem_filter.mpr ⟨ha,hz'.2⟩) (show b ∈ del B z A from mem_erase.mpr ⟨Ne.symm hz'.1,hb⟩)
      exact (mem_filter.mp h).1
lemma clique (g : Good F B k V) (he : tot F B k = 1) {A : Finset α} (ha : A ∈ F) : (A ∪ B A).powersetCard k ⊆ F := by
  classical
  intro C hC
  obtain ⟨hc,hkc⟩ := mem_powersetCard.mp hC
  generalize ht : (A \ C).card = t
  induction t using Nat.strong_induction_on generalizing A with
  | h t ih =>
    by_cases hs : A ⊆ C
    · have heq := eq_of_subset_of_card_le hs (by rw [hkc,g.size A ha]); simpa [←heq] using ha
    obtain ⟨x,hx,hxc⟩ := not_subset.mp hs
    have hns : ¬ C ⊆ A := fun h => hs (eq_of_subset_of_card_le h (by rw [hkc,g.size A ha])).ge
    obtain ⟨b,hb,hba⟩ := not_subset.mp hns
    have hbB := (mem_union.mp (hc hb)).resolve_left hba
    let D := insert b (A.erase x)
    have hd : D ∈ F := swapMem g he ha hx hbB
    have hsub : C ⊆ D ∪ B D := by
      intro y hy
      by_cases hyD : y ∈ D
      · exact mem_union_left _ hyD
      · have hyx : y ≠ x := fun e => hxc (e ▸ hy)
        have hya : y ∉ A := fun h => hyD (mem_insert_of_mem (mem_erase.mpr ⟨hyx,h⟩))
        let E := insert y (A.erase x)
        have hyE : y ∈ E := mem_insert_self _ _
        have hE := swapMem g he ha hx ((mem_union.mp (hc hy)).resolve_left hya)
        obtain ⟨z,hz,hz'⟩ := not_disjoint_iff.mp (g.cross E hE D hd (fun e => hyD (e ▸ hyE)))
        rcases mem_insert.mp hz with e | h
        · exact mem_union_right _ (e ▸ hz')
        · exact ((disjoint_left.mp (g.selfDis D hd)) (mem_insert_of_mem h) hz').elim
    have hlt : (D \ C).card < t := by
      rw [←ht]; apply card_lt_card; apply ssubset_iff_subset_ne.mpr
      refine ⟨?_,fun e => ?_⟩
      · intro y hy
        obtain ⟨hm,hn⟩ := mem_sdiff.mp hy
        rcases mem_insert.mp hm with rfl | h
        · contradiction
        · exact mem_sdiff.mpr ⟨mem_of_mem_erase h,hn⟩
      · have h := e.symm ▸ (mem_sdiff.mpr ⟨hx,hxc⟩ : x ∈ A \ C)
        have hh := (mem_sdiff.mp h).1
        rcases mem_insert.mp hh with rfl | h
        · exact hba hx
        · exact notMem_erase _ _ h
    exact ih _ hlt hd (mem_powersetCard.mpr ⟨hsub,hkc⟩) hsub rfl

def Private (F : Finset (Finset α)) (_A T : Finset α) := ∀ x ∈ T, ∃ C ∈ F, x ∈ C ∧ C ∩ T ⊆ {x}
lemma mkB (hs : ∀ A ∈ F, A.card = k) : ∃ B : Finset α → Finset α, Good F B k (F.biUnion id) ∧ ∀ A ∈ F, Private F A (B A) := by
  classical
  let V := F.biUnion id
  have hv : ∀ A ∈ F, A ⊆ V := fun A hA x hx => mem_biUnion.mpr ⟨A,hA,hx⟩
  have aux (A : Finset α) (ha : A ∈ F) : ∃ T : Finset α, T ⊆ V \ A ∧ (∀ C ∈ F, C ≠ A → ¬ Disjoint C T) ∧ Private F A T := by
    let H := (V \ A).powerset.filter fun T => ∀ C ∈ F, C ≠ A → ¬Disjoint C T
    have hH : V \ A ∈ H := by
      apply mem_filter.mpr; refine ⟨mem_powerset.mpr Subset.rfl,?_⟩
      intro C hc hn hd
      apply hn; apply eq_of_subset_of_card_le _ (by rw [hs A ha, hs C hc])
      intro x hx; by_contra hxa
      exact disjoint_left.mp hd hx (mem_sdiff.mpr ⟨hv _ hc hx,hxa⟩)
    obtain ⟨T,hT,hmin⟩ := H.exists_min_image card ⟨_,hH⟩
    obtain ⟨ht,hcross⟩ := mem_filter.mp hT
    refine ⟨T,mem_powerset.mp ht,hcross,?_⟩
    intro x hx
    have hn : T.erase x ∉ H := fun h => (not_le_of_gt (card_lt_card (erase_ssubset hx))) (hmin _ h)
    have hh : ¬ ∀ C ∈ F, C ≠ A → ¬Disjoint C (T.erase x) := fun h => hn (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans (mem_powerset.mp ht)),h⟩)
    push Not at hh
    obtain ⟨C,hc,hne,hd⟩ := hh
    obtain ⟨y,hy,hy'⟩ := not_disjoint_iff.mp (hcross C hc hne)
    have hun : C ∩ T ⊆ {x} := by
      intro z hz; apply mem_singleton.mpr; by_contra hn
      exact disjoint_left.mp hd (mem_inter.mp hz).1 (mem_erase.mpr ⟨hn,(mem_inter.mp hz).2⟩)
    exact ⟨C,hc, (mem_singleton.mp (hun (mem_inter.mpr ⟨hy,hy'⟩))) ▸ hy,hun⟩
  choose! B hsub hcross hpriv using aux
  exact ⟨B,⟨hv,fun A ha => (hsub A ha).trans sdiff_subset,hs,fun A ha => disjoint_left.mpr (fun x hx hx' => (mem_sdiff.mp (hsub A ha hx')).2 hx),fun A ha C hc hn => hcross C hc A ha hn⟩,hpriv⟩

lemma traces (g : Good F B k V) (hp : ∀ A ∈ F, Private F A (B A)) {A : Finset α} (ha : A ∈ F) {J : Finset α} (hj : J ⊆ B A) : ∃ U ∈ unionClosure F, A ⊆ U ∧ U ∩ B A = J := by
  classical
  let G := F.filter fun C => C ∩ B A ⊆ J
  have hag : A ∈ G := mem_filter.mpr ⟨ha,by simp [disjoint_iff_inter_eq_empty.mp (g.selfDis A ha)]⟩
  refine ⟨G.biUnion id,mem_image.mpr ⟨G,mem_erase.mpr ⟨nonempty_iff_ne_empty.mp ⟨A,hag⟩,mem_powerset.mpr (filter_subset ..)⟩,rfl⟩,fun x hx => mem_biUnion.mpr ⟨A,hag,hx⟩,?_⟩
  ext x; constructor
  · intro hx; obtain ⟨hx,hb⟩ := mem_inter.mp hx
    obtain ⟨C,hc,hx⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp hc).2 (mem_inter.mpr ⟨hx,hb⟩)
  · intro hx; obtain ⟨C,hc,hxC,hsub⟩ := hp A ha x (hj hx)
    exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨C,mem_filter.mpr ⟨hc,hsub.trans (singleton_subset_iff.mpr hx)⟩,hxC⟩,hj hx⟩
omit [DecidableEq α] in
lemma value_le (k M : ℕ) (T : Finset α) : value k M T.card ≤ ∑ J ∈ T.powerset, w k J.card := by
  classical
  have h (j : ℕ) : (T.card.choose j : ℚ) * w k j = ∑ J ∈ T.powerset with J.card = j, w k J.card := by
    rw [sum_congr rfl (g := fun _ => w k j) (fun J hJ => by rw [(mem_filter.mp hJ).2])]
    simp [← powersetCard_eq_filter]
  simp only [value,h]
  rw [sum_fiberwise_eq_sum_filter]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun i _ _ => (wp ..).le)
lemma bound (g : Good F B k V) (hp : ∀ A ∈ F, Private F A (B A)) (M : ℕ) : (∑ A ∈ F, value k M (B A).card) ≤ (unionClosure F).card := by
  classical
  let L := unionClosure F
  let weight := fun (U A : Finset α) => if A ⊆ U then w k (U ∩ B A).card else 0
  have hU (U : Finset α) : (∑ A ∈ F, weight U A) ≤ 1 := by
    let H := F.filter fun A => A ⊆ U
    have gg : Good H (fun A => U ∩ B A) k U := by
      refine ⟨fun A ha => (mem_filter.mp ha).2, fun _ _ => inter_subset_left, fun A ha => g.size A (mem_filter.mp ha).1, fun A ha => (g.selfDis A (mem_filter.mp ha).1).mono_right inter_subset_right,?_⟩
      intro A ha C hc hn
      obtain ⟨z,hz,hz'⟩ := not_disjoint_iff.mp (g.cross A (mem_filter.mp ha).1 C (mem_filter.mp hc).1 hn)
      exact not_disjoint_iff.mpr ⟨z,hz,mem_inter.mpr ⟨(mem_filter.mp ha).2 hz,hz'⟩⟩
    simpa [weight,tot,H,sum_filter] using boll gg
  have hA (A : Finset α) (ha : A ∈ F) : value k M (B A).card ≤ ∑ U ∈ L, weight U A := by
    apply (value_le k M (B A)).trans
    have hh := fun J (hj : J ∈ (B A).powerset) => traces g hp ha (mem_powerset.mp hj)
    choose! f hf hsub htrace using hh
    calc
      _ = ∑ J ∈ (B A).powerset, weight (f J) A := sum_congr rfl fun J hj => by simp [weight,hsub J hj,htrace J hj]
      _ = ∑ U ∈ (B A).powerset.image f, weight U A := by
        symm; apply sum_image; intro i hi j hj he; rw [←htrace i hi,he,htrace j hj]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hf) (fun U _ _ => by dsimp [weight]; split <;> first | exact (wp ..).le | rfl)
  calc
    _ ≤ _ := sum_le_sum hA
    _ = _ := sum_comm
    _ ≤ ∑ U ∈ L, (1:ℚ) := sum_le_sum (fun U _ => hU U)
    _ = _ := by simp [L]

lemma complete (S : Finset α) (k : ℕ) (hk : 0 < k) :
    (unionClosure (S.powersetCard k)).card = (Icc k S.card).sum (Nat.choose S.card) := by
  classical
  have he : unionClosure (S.powersetCard k) = S.powerset.filter (fun t => k ≤ t.card) := by
    ext t
    simp only [unionClosure, mem_image, mem_erase, mem_powerset,mem_filter]
    constructor
    · rintro ⟨G, ⟨hne, hG⟩, rfl⟩
      obtain ⟨s, hs⟩ := nonempty_iff_ne_empty.mpr hne
      have hin : s ⊆ G.biUnion id := fun x hx => mem_biUnion.mpr ⟨s, hs, hx⟩
      exact ⟨fun x hx => by
        obtain ⟨u, hu, hxu⟩ := mem_biUnion.mp hx
        exact (mem_powersetCard.mp (hG hu)).1 hxu,
        (mem_powersetCard.mp (hG hs)).2 ▸ card_le_card hin⟩
    · rintro ⟨ht, htk⟩
      refine ⟨t.powersetCard k, ⟨nonempty_iff_ne_empty.mp (powersetCard_nonempty.mpr htk), fun s hs => ?_⟩, ?_⟩
      · obtain ⟨hst, hc⟩ := mem_powersetCard.mp hs
        exact mem_powersetCard.mpr ⟨hst.trans ht, hc⟩
      · ext x
        constructor
        · intro hx; obtain ⟨s, hs, hxs⟩ := mem_biUnion.mp hx
          exact (mem_powersetCard.mp hs).1 hxs
        · intro hx
          obtain ⟨s, hxs, hst, hc⟩ := exists_subsuperset_card_eq (singleton_subset_iff.mpr hx) (by simp; omega : ({x} : Finset α).card ≤ k) htk
          exact mem_biUnion.mpr ⟨s, mem_powersetCard.mpr ⟨hst, hc⟩, singleton_subset_iff.mp hxs⟩
  rw [he,card_eq_sum_card_fiberwise (f := card) (t := Icc k S.card) (fun t ht => mem_Icc.mpr ⟨(mem_filter.mp ht).2,card_le_card (mem_powerset.mp (mem_filter.mp ht).1)⟩)]
  apply sum_congr rfl; intro j hj
  rw [← card_powersetCard (s := S) (n := j)]
  congr 1; ext A; simp only [mem_filter,mem_powerset,mem_powersetCard]
  constructor
  · rintro ⟨⟨h,_⟩,e⟩; exact ⟨h,e⟩
  · rintro ⟨h,e⟩; exact ⟨⟨h,by rw [e]; exact (mem_Icc.mp hj).1⟩,e⟩
end OMAC
open OMAC

set_option maxHeartbeats 800000 in
theorem oma_root_main_mo_75585 : type_of% @OMA.S_mo_75585.main := by
  classical
  intro n k hk hkn F hF hs
  rw [gen_eq]
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hkn
  obtain ⟨B,g,hp⟩ := mkB hs
  let delta : ℚ := (∑ A ∈ F, ((B A).card : ℚ)) - F.card*d
  have hw := sum_tangent F (fun A => (B A).card) _ (wconv k) d
  change F.card * w k d + delta * _ ≤ tot F B k at hw
  have hneq := Nat.choose_ne_zero (by omega : k ≤ k+d)
  have hunit : (F.card : ℚ) * w k d = 1 := by simp [hF,w,hneq]
  rw [hunit] at hw
  have hbo := boll g
  have hde : 0 ≤ delta := by by_contra! h; linarith [mul_pos_of_neg_of_neg h (wdec hk d)]
  have hv := sum_tangent F (fun A => (B A).card) _ (valconv k (d+1)) d
  change (F.card : ℚ)*value k (d+1) d + delta * _ ≤ _ at hv
  rw [hF, identity] at hv
  have hu := hv.trans (bound g hp (d+1))
  have hi := valinc k d
  constructor
  · exact_mod_cast (by linarith [mul_nonneg hde hi.le] : (((Icc k (k+d)).sum (k+d).choose : ℕ) : ℚ) ≤ (unionClosure F).card)
  constructor
  · intro he
    rw [he] at hu
    have hd0 : delta = 0 := le_antisymm (by by_contra! h; linarith [mul_pos h hi]) hde
    have hsat : tot F B k = 1 := by rw [hd0, zero_mul,add_zero] at hw; exact le_antisymm hbo hw
    have hne : F.Nonempty := card_pos.mp (hF ▸ Nat.choose_pos (by omega))
    obtain ⟨A,ha,hmax⟩ := F.exists_max_image (fun A => (B A).card) hne
    have hmax' : d ≤ (B A).card := by
      by_contra! hh
      have hlt := sum_lt_sum (s := F) (f := fun C => ((B C).card : ℚ)) (g := fun _ => (d:ℚ)) (fun C hc => by exact_mod_cast (hmax _ hc).trans hh.le) ⟨A,ha, by exact_mod_cast hh⟩
      simp only [sum_const,nsmul_eq_mul] at hlt
      dsimp [delta] at hd0; linarith
    have hcard : k+d ≤ (A ∪ B A).card := by rw [card_union_of_disjoint (g.selfDis A ha), hs A ha]; omega
    obtain ⟨S,hsub,hSc⟩ := exists_subset_card_eq hcard
    have hin : S.powersetCard k ⊆ F := fun C hc => clique g hsat ha (powersetCard_mono hsub hc)
    exact ⟨S,hSc,(eq_of_subset_of_card_le hin (by rw [card_powersetCard,hSc,hF])).symm⟩
  · rintro ⟨S,hSc,rfl⟩; simpa [← hSc] using complete S k hk

/-- Root restricted to the case n < (F.sup id).card (the extra hypothesis is unused). -/
theorem OMA.solution : OMA.R_mo_75585_R1.H2 := by
  intro n k hk hkn F hF hA _
  exact oma_root_main_mo_75585 n k hk hkn F hF hA
