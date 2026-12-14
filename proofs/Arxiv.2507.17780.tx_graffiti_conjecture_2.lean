import FormalConjectures.Arxiv.«2507.17780».«2»

/-! Fischer's counterexample, with the zero-forcing lower bound certified by forts. -/

open SimpleGraph Finset Arxiv.«2507.17780»

namespace OMA.Fischer

abbrev Vertex := Fin 3 ⊕ (Fin 3 × Fin 7)

def attachment (t : Fin 2) : Fin 7 := if t = 0 then 1 else 4

def leaf (t e : Fin 2) : Fin 7 :=
  if t = 0 then (if e = 0 then 2 else 3) else (if e = 0 then 5 else 6)

def block : Vertex → Fin 3 × Fin 3
  | .inl j => (j, 0)
  | .inr (j, i) => (j, if i = 0 then 0 else if i.val ≤ 3 then 1 else 2)

def asc : Vertex → Vertex → Bool
  | .inl j, .inl k => j != k
  | .inl j, .inr (k, i) => j == k && i == 0
  | .inr (j, i), .inr (k, l) =>
      j == k && ((i == 0 && (l == 1 || l == 4)) ||
        (i != l && ((i.val > 0 && i.val ≤ 3 && l.val > 0 && l.val ≤ 3) ||
          (i.val > 3 && l.val > 3))))
  | _, _ => false

def graph : SimpleGraph Vertex where
  Adj x y := (asc x y || asc y x) = true
  symm := ⟨fun _ _ h => by simpa only [Bool.or_comm] using h⟩
  loopless := ⟨show ∀ x : Vertex, ¬ (asc x x || asc x x) = true from by decide⟩

instance : DecidableRel graph.Adj := by unfold graph; infer_instance

lemma graphConnected : graph.Connected := by
  refine (connected_iff_exists_forall_reachable graph).2 ⟨.inl 0, ?_⟩
  have hc : ∀ j : Fin 3, graph.Reachable (.inl 0) (.inl j) := fun j => by
    fin_cases j
    · exact .refl _
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
  have h0 : ∀ j : Fin 3, graph.Adj (.inl j) (.inr (j, 0)) := by decide
  have h1 : ∀ j t, graph.Adj (.inr (j, 0)) (.inr (j, attachment t)) := by decide
  have h2 : ∀ j t e, graph.Adj (.inr (j, attachment t)) (.inr (j, leaf t e)) := by decide
  rintro (j | ⟨j, i⟩)
  · exact hc j
  · refine (hc j).trans ((h0 j).reachable.trans ?_)
    fin_cases i
    · exact .refl _
    · exact (h1 j 0).reachable
    · exact (h1 j 0).reachable.trans (h2 j 0 0).reachable
    · exact (h1 j 0).reachable.trans (h2 j 0 1).reachable
    · exact (h1 j 1).reachable
    · exact (h1 j 1).reachable.trans (h2 j 1 0).reachable
    · exact (h1 j 1).reachable.trans (h2 j 1 1).reachable

lemma indepBound : graph.indepNum ≤ 9 := by
  obtain ⟨s, hs⟩ := graph.exists_isNIndepSet_indepNum
  have hc : ∀ x y : Vertex, block x = block y → x ≠ y → graph.Adj x y := by decide
  have hcard := card_le_card_of_injOn block (fun _ _ => mem_univ _) fun x hx y hy hxy =>
    by_contra fun hne => hs.1 hx hy hne (hc x y hxy hne)
  rw [hs.2] at hcard; simpa using hcard

def Fort (F : Finset Vertex) : Prop :=
  F.Nonempty ∧ ∀ v ∉ F, ∀ w ∈ F, graph.Adj v w → ∃ u ∈ F, graph.Adj v u ∧ u ≠ w

instance (F : Finset Vertex) : Decidable (Fort F) := by
  unfold Fort
  letI (v w : Vertex) : Decidable (∃ u : Vertex, u ∈ F ∧ graph.Adj v u ∧ u ≠ w) :=
    Fintype.decidableExistsFintype
  infer_instance

lemma force_hits_fort {F S : Finset Vertex} (hF : Fort F) (hS : IsZeroForcingSet graph S) :
    ¬ Disjoint S F := fun hSF => by
  have hiter (n : ℕ) : Disjoint ((zeroForcingStep graph)^[n] S) F := by
    induction n with
    | zero => exact hSF
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      refine disjoint_left.2 fun w hw hwF => ?_
      simp only [zeroForcingStep, mem_union, mem_filter, mem_univ, true_and] at hw
      rcases hw with hw | ⟨_, v, hv, hadj, hu⟩
      · exact disjoint_left.1 ih hw hwF
      · obtain ⟨u, huF, huv, hne⟩ := hF.2 v (fun h => disjoint_left.1 ih hv h) w hwF hadj
        exact hne (hu u huv fun h => disjoint_left.1 ih h huF)
  have hd : Disjoint (zeroForcingClosure graph S) F := hiter _
  rw [hS] at hd
  obtain ⟨w, hw⟩ := hF.1
  exact disjoint_left.1 hd (mem_univ w) hw

def bPair (j : Fin 3) (t e : Fin 2) : Finset Vertex :=
  {.inr (j, attachment t), .inr (j, leaf t e)}

set_option maxRecDepth 100000 in
lemma leafPair_fort : ∀ j t, Fort ({.inr (j, leaf t 0), .inr (j, leaf t 1)} : Finset Vertex) := by
  decide

set_option maxRecDepth 100000 in
lemma twoLeaves_fort : ∀ j a b, Fort (bPair j 0 a ∪ bPair j 1 b) := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
lemma acrossBranches_fort : ∀ j k a b c d, j ≠ k →
    Fort ({.inl j, .inl k} ∪ bPair j a b ∪ bPair k c d) := by decide

def cSeeds (S : Finset Vertex) : Finset (Fin 3) := univ.filter fun j => .inl j ∈ S
def bSeeds (S : Finset Vertex) (j : Fin 3) : Finset (Fin 7) := univ.filter fun i => .inr (j, i) ∈ S

lemma seedCount (S : Finset Vertex) :
    S.card = (cSeeds S).card + (bSeeds S 0).card + (bSeeds S 1).card + (bSeeds S 2).card := by
  have h := card_filter (p := (· ∈ S)) (s := (univ : Finset Vertex))
  simp only [filter_mem_eq_inter, univ_inter] at h
  rw [h, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [cSeeds, bSeeds, card_filter, Fin.sum_univ_three, add_assoc]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
lemma profile_two : ∀ S : Finset (Fin 7), S.card ≤ 2 → (∀ t, ∃ e, leaf t e ∈ S) →
    ∀ t, ∃ e, attachment t ∉ S ∧ leaf t e ∉ S := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
lemma profile_three : ∀ S : Finset (Fin 7), S.card ≤ 3 → (∀ t, ∃ e, leaf t e ∈ S) →
    ∃ t e, attachment t ∉ S ∧ leaf t e ∉ S := by decide

lemma hits_leaf {S : Finset Vertex} (hS : IsZeroForcingSet graph S) (j : Fin 3) (t : Fin 2) :
    ∃ e, leaf t e ∈ bSeeds S j := by
  by_contra! hn
  refine force_hits_fort (leafPair_fort j t) hS (disjoint_left.2 fun v hv hleaf => ?_)
  simp only [mem_insert, mem_singleton] at hleaf
  rcases hleaf with rfl | rfl
  · exact hn 0 (by simp [bSeeds, hv])
  · exact hn 1 (by simp [bSeeds, hv])

lemma branch_three {S : Finset Vertex} (hS : IsZeroForcingSet graph S) (j : Fin 3) :
    3 ≤ (bSeeds S j).card := by
  by_contra hcard
  have hp := profile_two (bSeeds S j) (by omega) (hits_leaf hS j)
  obtain ⟨a, ha, ha'⟩ := hp 0
  obtain ⟨b, hb, hb'⟩ := hp 1
  refine force_hits_fort (twoLeaves_fort j a b) hS (disjoint_left.2 fun v hv hv' => ?_)
  simp only [bPair, mem_union, mem_insert, mem_singleton] at hv'
  rcases hv' with (rfl | rfl) | (rfl | rfl)
  · exact ha (by simp [bSeeds, hv])
  · exact ha' (by simp [bSeeds, hv])
  · exact hb (by simp [bSeeds, hv])
  · exact hb' (by simp [bSeeds, hv])

lemma no_small_force {S : Finset Vertex} (hS : IsZeroForcingSet graph S) : 11 ≤ S.card := by
  by_contra hcard
  have hcnt := seedCount S
  have h0 := branch_three hS 0; have h1 := branch_three hS 1; have h2 := branch_three hS 2
  obtain ⟨j, k, hjk, hj, hk, hjc, hkc⟩ :
      ∃ j k : Fin 3, j ≠ k ∧ j ∉ cSeeds S ∧ k ∉ cSeeds S ∧
        (bSeeds S j).card ≤ 3 ∧ (bSeeds S k).card ≤ 3 := by
    by_cases hc : (cSeeds S).card = 0
    · have he := card_eq_zero.1 hc
      by_cases l0 : (bSeeds S 0).card ≤ 3
      · by_cases l1 : (bSeeds S 1).card ≤ 3
        · exact ⟨0, 1, by decide, by simp [he], by simp [he], l0, l1⟩
        · exact ⟨0, 2, by decide, by simp [he], by simp [he], l0, by omega⟩
      · exact ⟨1, 2, by decide, by simp [he], by simp [he], by omega, by omega⟩
    · obtain ⟨i, hi⟩ := card_eq_one.1 (show (cSeeds S).card = 1 by omega)
      have hs : (cSeeds S).card = 1 := by rw [hi]; simp
      fin_cases i
      · exact ⟨1, 2, by decide, by simp [hi], by simp [hi], by omega, by omega⟩
      · exact ⟨0, 2, by decide, by simp [hi], by simp [hi], by omega, by omega⟩
      · exact ⟨0, 1, by decide, by simp [hi], by simp [hi], by omega, by omega⟩
  obtain ⟨a, b, hab, hab'⟩ := profile_three (bSeeds S j) hjc (hits_leaf hS j)
  obtain ⟨c, d, hcd, hcd'⟩ := profile_three (bSeeds S k) hkc (hits_leaf hS k)
  refine force_hits_fort (acrossBranches_fort j k a b c d hjk) hS (disjoint_left.2 fun v hv hv' => ?_)
  simp only [bPair, mem_union, mem_insert, mem_singleton] at hv'
  rcases hv' with (((rfl | rfl) | (rfl | rfl)) | (rfl | rfl))
  · exact hj (by simp [cSeeds, hv])
  · exact hk (by simp [cSeeds, hv])
  · exact hab (by simp [bSeeds, hv])
  · exact hab' (by simp [bSeeds, hv])
  · exact hcd (by simp [bSeeds, hv])
  · exact hcd' (by simp [bSeeds, hv])

end OMA.Fischer

open OMA.Fischer in
theorem OMA.solution : type_of% @Arxiv.«2507.17780».tx_graffiti_conjecture_2 := fun h => by
  have hb := h Vertex graph graphConnected (graph.maxDegree_le_of_forall_degree_le _ (by decide))
    (fun _ => by decide)
  have hindep := indepBound
  have hforce : 11 ≤ zeroForcingNumber graph := le_csInf
    ⟨Fintype.card Vertex, univ, card_univ, by
      have hiter (n : ℕ) : (zeroForcingStep graph)^[n] univ = univ := by
        induction n with
        | zero => rfl
        | succ n ih => simp [Function.iterate_succ_apply', ih, zeroForcingStep]
      exact hiter _⟩
    fun _ ⟨_, h1, hs⟩ => h1 ▸ no_small_force hs
  omega
