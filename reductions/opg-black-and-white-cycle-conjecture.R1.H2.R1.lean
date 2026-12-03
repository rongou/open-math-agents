import OMAReductions.R_opg_black_and_white_cycle_conjecture_R1
import Mathlib

/-!
In the cut-parity formulation a certificate on a cubic graph is a spanning
2-factor. It uses exactly two edges of any triangle. Either it already avoids
the deleted edge, or replacing the two used edges by the omitted edge gives
the deletion certificate. In the second case a cut can be made compatible
with the original factor by changing membership at the one middle vertex.
That vertex has even degree after the deletion, so cut parity is preserved.
The degree-sum cut-parity identity follows the merged R1.H1 proof (#28722).
-/

namespace OMA.R_opg_black_and_white_cycle_conjecture_R1_H2_R1

open OMA.S_opg_black_and_white_cycle_conjecture

private lemma degIn_eq_sum {V E : Type*} [DecidableEq V]
    (src tgt : E → V) (C : Finset E) (v : V) :
    degIn src tgt C v =
      ∑ e ∈ C, ((if src e = v then 1 else 0) + (if tgt e = v then 1 else 0)) := by
  simp only [degIn, Finset.sum_add_distrib, Finset.card_filter]

private lemma degIn_disjoint_union {V E : Type*} [DecidableEq V] [DecidableEq E]
    (src tgt : E → V) {A B : Finset E} (h : Disjoint A B) (v : V) :
    degIn src tgt (A ∪ B) v = degIn src tgt A v + degIn src tgt B v := by
  simp [degIn_eq_sum, Finset.sum_union h]

private lemma degIn_insert_of_notMem {V E : Type*} [DecidableEq V] [DecidableEq E]
    (src tgt : E → V) {C : Finset E} {e : E} (he : e ∉ C) (v : V) :
    degIn src tgt (insert e C) v =
      degIn src tgt C v + ((if src e = v then 1 else 0) + (if tgt e = v then 1 else 0)) := by
  rw [degIn_eq_sum, Finset.sum_insert he, ← degIn_eq_sum, add_comm]

private lemma degIn_singleton {V E : Type*} [DecidableEq V]
    (src tgt : E → V) (e : E) (v : V) :
    degIn src tgt {e} v = (if src e = v then 1 else 0) + (if tgt e = v then 1 else 0) := by
  simp [degIn_eq_sum]

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

private lemma sum_degIn_zmod2 {V E : Type*} [DecidableEq V]
    (src tgt : E → V) (B : Finset E) (S : Finset V) :
    (∑ v ∈ S, (degIn src tgt B v : ZMod 2)) =
      ((B.filter fun e => decide (src e ∈ S) != decide (tgt e ∈ S)).card : ZMod 2) := by
  have h1 : ∀ v : V, (degIn src tgt B v : ZMod 2) =
      ∑ e ∈ B, ((if src e = v then (1 : ZMod 2) else 0) + (if tgt e = v then 1 else 0)) := by
    intro v
    rw [degIn_eq_sum]
    push_cast
    refine Finset.sum_congr rfl ?_
    intro e _
    split_ifs <;> simp
  simp_rw [h1]
  rw [Finset.sum_comm]
  rw [Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl ?_
  intro e _
  rw [Finset.sum_add_distrib]
  have hs : (∑ v ∈ S, if src e = v then (1 : ZMod 2) else 0) = if src e ∈ S then 1 else 0 := by
    by_cases h : src e ∈ S
    · rw [if_pos h, Finset.sum_eq_single (src e)]
      · simp
      · intro v _ hv; simp [Ne.symm hv]
      · intro h'; exact (h' h).elim
    · rw [if_neg h, Finset.sum_eq_zero]
      intro v hv
      have hne : src e ≠ v := fun heq => h (heq ▸ hv)
      simp [hne]
  have ht : (∑ v ∈ S, if tgt e = v then (1 : ZMod 2) else 0) = if tgt e ∈ S then 1 else 0 := by
    by_cases h : tgt e ∈ S
    · rw [if_pos h, Finset.sum_eq_single (tgt e)]
      · simp
      · intro v _ hv; simp [Ne.symm hv]
      · intro h'; exact (h' h).elim
    · rw [if_neg h, Finset.sum_eq_zero]
      intro v hv
      have hne : tgt e ≠ v := fun heq => h (heq ▸ hv)
      simp [hne]
  rw [hs, ht]
  by_cases h1 : src e ∈ S <;> by_cases h2 : tgt e ∈ S <;> simp [h1, h2]
  exact zmod2_add_self 1


variable {V E : Type*} [DecidableEq V] [DecidableEq E]
variable (s t : E → V)

omit [DecidableEq E] in
private theorem cut_parity {D : Finset E} {S : Finset V} :
    Even ((D.filter fun e => decide (s e ∈ S) != decide (t e ∈ S)).card) ↔ ∑ v ∈ S, (degIn s t D v : ZMod 2) = 0 := by
  rw [sum_degIn_zmod2]
  rw [ZMod.natCast_eq_zero_iff, even_iff_two_dvd]

omit [DecidableEq E] in
private theorem degree_mono {D A : Finset E} (h : A ⊆ D) (v : V) :
    degIn s t A v ≤ degIn s t D v := by
  unfold degIn
  exact Nat.add_le_add (Finset.card_le_card (Finset.filter_subset_filter _ h))
    (Finset.card_le_card (Finset.filter_subset_filter _ h))

private theorem degree_partition {A T : Finset E} (v : V) :
    degIn s t (A \ T) v + degIn s t (A ∩ T) v = degIn s t A v := by
  have h : Disjoint (A \ T) (A ∩ T) := by
    rw [Finset.disjoint_left]
    intro e he he'
    exact (Finset.mem_sdiff.mp he).2 (Finset.mem_inter.mp he').2
  rw [← degIn_disjoint_union s t h]
  congr 1
  ext e
  simp
  tauto

omit [DecidableEq E] in
private theorem no_incidence {A : Finset E} {v : V} (h : degIn s t A v = 0)
    {e : E} (he : e ∈ A) : s e ≠ v ∧ t e ≠ v := by
  have hm := degree_mono s t (Finset.singleton_subset_iff.mpr he) v
  rw [h, degIn_singleton] at hm
  by_cases h₁ : s e = v <;> by_cases h₂ : t e = v <;> simp_all

private theorem positive_factor_degree [Fintype E] (A : Finset E)
    (h3 : ∀ v, degIn s t (Finset.univ : Finset E) v = 3)
    (hEven : ∀ v, Even (degIn s t A v))
    (hcuts : ∀ S : Finset V, (∀ e ∈ A, s e ∈ S ↔ t e ∈ S) → Even ((Finset.univ.filter fun e => decide (s e ∈ S) != decide (t e ∈ S)).card)) :
    ∀ v, degIn s t A v = 2 := by
  intro v
  have hb := degree_mono s t (Finset.subset_univ A) v
  rw [h3] at hb
  by_contra ht
  have h0 : degIn s t A v = 0 := by obtain ⟨k,hk⟩ := hEven v; omega
  have hs := hcuts {v} (fun e he => by
    obtain ⟨h₁,h₂⟩ := no_incidence s t h0 he
    simp [h₁,h₂])
  have hu := (cut_parity s t).mp hs
  simp only [Finset.sum_singleton, h3] at hu
  exact (by decide : ((3 : ℕ) : ZMod 2) ≠ 0) hu

private theorem cut_parity_erase_balanced {D : Finset E} {S : Finset V} {e : E}
    (he : s e ∈ S ↔ t e ∈ S) :
    ((D.erase e).filter fun e => decide (s e ∈ S) != decide (t e ∈ S)).card = (D.filter fun e => decide (s e ∈ S) != decide (t e ∈ S)).card := by
  congr 1
  ext f
  by_cases h : f = e
  · subst f
    have htest : (decide (s e ∈ S) != decide (t e ∈ S)) = false := by
      by_cases hs : s e ∈ S
      · simp [hs, he.mp hs]
      · have ht : t e ∉ S := fun h => hs (he.mpr h)
        simp [hs,ht]
    simp only [Finset.mem_filter, htest, Bool.false_eq_true, and_false]
  · simp [h]

omit [DecidableEq E] in
private theorem change_even_degree {D : Finset E} (S : Finset V) (v : V)
    (he : Even (degIn s t D v)) :
    (Even ((D.filter fun e => decide (s e ∈ (insert v S)) != decide (t e ∈ (insert v S))).card) ↔ Even ((D.filter fun e => decide (s e ∈ S) != decide (t e ∈ S)).card)) ∧
      (Even ((D.filter fun e => decide (s e ∈ (S.erase v)) != decide (t e ∈ (S.erase v))).card) ↔ Even ((D.filter fun e => decide (s e ∈ S) != decide (t e ∈ S)).card)) := by
  have hzero : (degIn s t D v : ZMod 2) = 0 := by
    rw [ZMod.natCast_eq_zero_iff, ← even_iff_two_dvd]
    exact he
  have hins :
      (∑ x ∈ insert v S, (degIn s t D x : ZMod 2)) = ∑ x ∈ S, (degIn s t D x : ZMod 2) := by
    by_cases h : v ∈ S
    · simp [h]
    · rw [Finset.sum_insert h, hzero, zero_add]
  have herase :
      (∑ x ∈ S.erase v, (degIn s t D x : ZMod 2)) = ∑ x ∈ S, (degIn s t D x : ZMod 2) :=
    Finset.sum_erase S hzero
  simp only [cut_parity s t, hins, herase, iff_self, and_self]

omit [DecidableEq E] in
private theorem edge_degree {x y : V} {a : E}
    (ha : (s a = x ∧ t a = y) ∨ (s a = y ∧ t a = x)) (v : V) :
    degIn s t {a} v = (if x = v then 1 else 0) + (if y = v then 1 else 0) := by
  rw [degIn_singleton]
  rcases ha with ⟨hs,ht⟩ | ⟨hs,ht⟩
  · rw [hs,ht]
  · rw [hs,ht,add_comm]

omit [DecidableEq V] [DecidableEq E] in
private theorem edge_closed {x y : V} {a : E}
    (ha : (s a = x ∧ t a = y) ∨ (s a = y ∧ t a = x)) (S : Finset V) :
    (s a ∈ S ↔ t a ∈ S) ↔ (x ∈ S ↔ y ∈ S) := by
  rcases ha with ⟨hs,ht⟩ | ⟨hs,ht⟩
  · rw [hs,ht]
  · rw [hs,ht]
    exact ⟨Iff.symm,Iff.symm⟩

private theorem marker_degrees (A : Finset E) (a b c : E)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (v : V) :
    degIn s t (A ∩ {a,b,c}) v =
      (if a ∈ A then degIn s t {a} v else 0) +
        (if b ∈ A then degIn s t {b} v else 0) +
        (if c ∈ A then degIn s t {c} v else 0) := by
  rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, degIn_eq_sum, Finset.sum_filter]
  rw [Finset.sum_insert (by simp [hab,hac]), Finset.sum_insert (by simp [hbc]), Finset.sum_singleton]
  rw [degIn_singleton, degIn_singleton, degIn_singleton]
  omega

private theorem replace_two [Fintype E] (A R : Finset E)
    (h3 : ∀ v, degIn s t (Finset.univ : Finset E) v = 3)
    (hA : ∀ v, degIn s t A v = 2)
    (hcuts : ∀ S : Finset V, (∀ e ∈ A, s e ∈ S ↔ t e ∈ S) → Even ((Finset.univ.filter fun e => decide (s e ∈ S) != decide (t e ∈ S)).card))
    (x y z : V) (hxy : x ≠ y) (hyz : y ≠ z)
    (a b c : E) (hab : a ≠ b) (hac : a ≠ c)
    (ha : (s a = x ∧ t a = y) ∨ (s a = y ∧ t a = x))
    (hb : (s b = y ∧ t b = z) ∨ (s b = z ∧ t b = y))
    (hc : (s c = z ∧ t c = x) ∨ (s c = x ∧ t c = z))
    (hra : a ∉ R) (hrb : b ∉ R) (hrc : c ∉ R)
    (hAR : A = insert a (insert b R)) :
    ∃ B ⊆ (Finset.univ : Finset E).erase a, (∀ v, Even (degIn s t B v)) ∧
      ∀ S : Finset V, (∀ e ∈ B, s e ∈ S ↔ t e ∈ S) → Even (((Finset.univ.erase a).filter fun e => decide (s e ∈ S) != decide (t e ∈ S)).card) := by
  let B := insert c R
  have eqA (v) : degIn s t A v = degIn s t R v + degIn s t {a} v + degIn s t {b} v := by
    rw [hAR, degIn_insert_of_notMem s t (by simp [hab,hra]),
      degIn_insert_of_notMem s t hrb, degIn_singleton, degIn_singleton]
    omega
  have eqB (v) : degIn s t B v = degIn s t R v + degIn s t {c} v := by
    rw [degIn_insert_of_notMem s t hrc, degIn_singleton]
  have mid_deg : degIn s t R y = 0 := by
    have h := eqA y
    rw [edge_degree s t ha, edge_degree s t hb] at h
    simp [hA, hxy, hyz.symm] at h
    omega
  have hDy : degIn s t (Finset.univ.erase a) y = 2 := by
    have h := degIn_insert_of_notMem s t (Finset.notMem_erase a (Finset.univ : Finset E)) y
    rw [Finset.insert_erase (Finset.mem_univ a), h3, ← degIn_singleton, edge_degree s t ha] at h
    simp [hxy] at h
    omega
  refine ⟨B, ?_, ?_, ?_⟩
  · intro e he
    simp only [B, Finset.mem_insert] at he
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ e⟩
    rcases he with rfl | he
    · exact hac.symm
    · exact fun h => hra (h ▸ he)
  · intro v
    have h4 := eqA v
    have h5 := eqB v
    rw [hA, edge_degree s t ha, edge_degree s t hb] at h4
    rw [edge_degree s t hc] at h5
    by_cases hv : y = v
    · simp [hv] at h4
      have he : degIn s t B v = 0 := by omega
      simp [he]
    · simp [hv] at h4
      have he : degIn s t B v = 2 := by omega
      simp [he]
  · intro S hclosed
    have hxz : x ∈ S ↔ z ∈ S :=
      ((edge_closed s t hc S).mp (hclosed c (by simp [B]))).symm
    let U := if x ∈ S then insert y S else S.erase y
    have hU (v : V) (hv : v ≠ y) : v ∈ U ↔ v ∈ S := by
      unfold U
      split <;> simp [hv]
    have hmid : y ∈ U ↔ x ∈ S := by
      unfold U
      split <;> simp_all
    have hxU := hU x hxy
    have hzU := hU z hyz.symm
    have haU := (edge_closed s t ha U).mpr (hxU.trans hmid.symm)
    have hbU := (edge_closed s t hb U).mpr (hmid.trans (hxz.trans hzU.symm))
    have hgood : Even ((Finset.univ.filter fun e => decide (s e ∈ U) != decide (t e ∈ U)).card) := by
      apply hcuts
      intro e he
      rw [hAR] at he
      rcases Finset.mem_insert.mp he with rfl | he
      · exact haU
      rcases Finset.mem_insert.mp he with rfl | he
      · exact hbU
      obtain ⟨hs,ht⟩ := no_incidence s t mid_deg he
      exact (hU _ hs).trans ((hclosed e (Finset.mem_insert_of_mem he)).trans (hU _ ht).symm)
    have hd : Even (((Finset.univ.erase a).filter fun e => decide (s e ∈ U) != decide (t e ∈ U)).card) := by
      rw [cut_parity_erase_balanced s t haU]
      exact hgood
    have he := change_even_degree s t (D := Finset.univ.erase a) S y (by simp [hDy])
    unfold U at hd
    split at hd
    · exact he.1.mp hd
    · exact he.2.mp hd


private theorem first_edge_passes [Fintype E] (A : Finset E)
    (h3 : ∀ v, degIn s t (Finset.univ : Finset E) v = 3)
    (hEven : ∀ v, Even (degIn s t A v))
    (hcuts : ∀ S : Finset V, (∀ e ∈ A, s e ∈ S ↔ t e ∈ S) → Even ((Finset.univ.filter fun e => decide (s e ∈ S) != decide (t e ∈ S)).card))
    (x y z : V) (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (a b c : E) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : (s a = x ∧ t a = y) ∨ (s a = y ∧ t a = x))
    (hb : (s b = y ∧ t b = z) ∨ (s b = z ∧ t b = y))
    (hc : (s c = z ∧ t c = x) ∨ (s c = x ∧ t c = z)) :
    ∃ B ⊆ (Finset.univ : Finset E).erase a, (∀ v, Even (degIn s t B v)) ∧
      ∀ S : Finset V, (∀ e ∈ B, s e ∈ S ↔ t e ∈ S) → Even (((Finset.univ.erase a).filter fun e => decide (s e ∈ S) != decide (t e ∈ S)).card) := by
  let T : Finset E := {a,b,c}
  let R := A \ T
  have hA := positive_factor_degree s t A h3 hEven hcuts
  have all_deg (v : V) :
      degIn s t T v = degIn s t {a} v + degIn s t {b} v + degIn s t {c} v := by
    simpa only [Finset.univ_inter, Finset.mem_univ, if_true, T] using
      marker_degrees s t (Finset.univ : Finset E) a b c hab hac hbc v
  have sumR (v : V) :
      degIn s t R v +
        ((if a ∈ A then degIn s t {a} v else 0) + (if b ∈ A then degIn s t {b} v else 0) +
          (if c ∈ A then degIn s t {c} v else 0)) = 2 := by
    have h := degree_partition s t (A := A) (T := T) v
    rw [hA] at h
    simpa only [T, R, marker_degrees s t A a b c hab hac hbc] using h
  have rest_bound (v : V) (hv : degIn s t T v = 2) : degIn s t R v ≤ 1 := by
    have hp := degree_partition s t (A := (Finset.univ : Finset E)) (T := T) v
    rw [Finset.univ_inter, h3, hv] at hp
    have hle := degree_mono s t (show R ⊆ Finset.univ \ T from by
      intro d hd
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ d, (Finset.mem_sdiff.mp hd).2⟩) v
    omega
  have dx : degIn s t T x = 2 := by
    rw [all_deg, edge_degree s t ha, edge_degree s t hb, edge_degree s t hc]
    simp [hxy.symm,hxz.symm]
  have dy : degIn s t T y = 2 := by
    rw [all_deg, edge_degree s t ha, edge_degree s t hb, edge_degree s t hc]
    simp [hxy,hyz.symm]
  have dz : degIn s t T z = 2 := by
    rw [all_deg, edge_degree s t ha, edge_degree s t hb, edge_degree s t hc]
    simp [hxz,hyz]
  have rx := rest_bound x dx
  have ry := rest_bound y dy
  have rz := rest_bound z dz
  have sx := sumR x
  have sy := sumR y
  have sz := sumR z
  simp only [edge_degree s t ha, edge_degree s t hb, edge_degree s t hc] at sx sy sz
  simp [hxy.symm,hxz.symm] at sx
  simp [hxy,hyz.symm] at sy
  simp [hxz,hyz] at sz
  have no_all (haa : a ∈ A) (hba : b ∈ A) (hca : c ∈ A) : False := by
    let S : Finset V := {x,y,z}
    have hzero (v : V) (hv : v ∈ S) : degIn s t R v = 0 := by
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · simp [haa,hca] at sx
        omega
      · simp [haa,hba] at sy
        omega
      · simp [hba,hca] at sz
        omega
    have hclose : ∀ e ∈ A, s e ∈ S ↔ t e ∈ S := by
      intro e he
      by_cases hT : e ∈ T
      · simp only [T, Finset.mem_insert, Finset.mem_singleton] at hT
        rcases hT with rfl | rfl | rfl
        · exact (edge_closed s t ha S).mpr (by simp [S])
        · exact (edge_closed s t hb S).mpr (by simp [S])
        · exact (edge_closed s t hc S).mpr (by simp [S])
      · have heR : e ∈ R := Finset.mem_sdiff.mpr ⟨he,hT⟩
        constructor
        · intro hs
          exact ((no_incidence s t (hzero _ hs) heR).1 rfl).elim
        · intro ht
          exact ((no_incidence s t (hzero _ ht) heR).2 rfl).elim
    have hbad := (cut_parity s t).mp (hcuts S hclose)
    change (∑ v ∈ ({x,y,z} : Finset V), (degIn s t Finset.univ v : ZMod 2)) = 0 at hbad
    have hxx : x ∉ ({y,z} : Finset V) := by simp [hxy,hxz]
    have hyy : y ∉ ({z} : Finset V) := by simp [hyz]
    rw [Finset.sum_insert hxx, Finset.sum_insert hyy, Finset.sum_singleton, h3, h3, h3] at hbad
    exact (by decide : ((3 : ℕ) : ZMod 2) + 3 + 3 ≠ 0) hbad
  by_cases haa : a ∈ A
  · by_cases hba : b ∈ A
    · have hca : c ∉ A := fun hh => no_all haa hba hh
      have hAR : A = insert a (insert b R) := by
        ext e
        simp [R,T]
        grind
      exact replace_two s t A R h3 hA hcuts x y z hxy hyz a b c hab hac ha hb hc
        (by simp [R,T]) (by simp [R,T]) (by simp [R,T]) hAR
    · have hca : c ∈ A := by
        by_contra hc'
        simp [hba,hc'] at sz
        omega
      have hAR : A = insert a (insert c R) := by
        ext e
        simp [R,T]
        grind
      exact replace_two s t A R h3 hA hcuts y x z hxy.symm hxz a c b hac hab
        (ha.elim Or.inr Or.inl) (hc.elim Or.inr Or.inl) (hb.elim Or.inr Or.inl)
        (by simp [R,T]) (by simp [R,T]) (by simp [R,T]) hAR
  · have hba : b ∈ A := by
      by_contra hb'
      simp [haa,hb'] at sy
      omega
    have hca : c ∈ A := by
      by_contra hc'
      simp [haa,hc'] at sx
      omega
    refine ⟨A, fun e he => Finset.mem_erase.mpr ⟨fun h => haa (h ▸ he), Finset.mem_univ e⟩,
      hEven, ?_⟩
    intro S hclose
    have hxb := (edge_closed s t hb S).mp (hclose b hba)
    have hxc := (edge_closed s t hc S).mp (hclose c hca)
    rw [cut_parity_erase_balanced s t ((edge_closed s t ha S).mpr (hxc.symm.trans hxb.symm))]
    exact hcuts S hclose

/-- Triangle-free bipartite cubic graphs. -/
def H1 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (src tgt : E → V), Nonempty V →
    (∀ v, degIn src tgt Finset.univ v = 3) →
    ¬ (∃ (x y z : V) (a b c : E), x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      ((src a = x ∧ tgt a = y) ∨ (src a = y ∧ tgt a = x)) ∧
      ((src b = y ∧ tgt b = z) ∨ (src b = z ∧ tgt b = y)) ∧
      ((src c = z ∧ tgt c = x) ∨ (src c = x ∧ tgt c = z))) →
    (∃ χ : V → Bool, ∀ e, χ (src e) ≠ χ (tgt e)) →
    ∀ P : Finset E → Prop, (∀ D, P D ↔
      ∃ A ⊆ D, (∀ v, Even (degIn src tgt A v)) ∧
        ∀ S : Finset V, (∀ e ∈ A, src e ∈ S ↔ tgt e ∈ S) →
          Even ((D.filter fun e => decide (src e ∈ S) != decide (tgt e ∈ S)).card)) →
    P Finset.univ →
    ∃ W : Finset E, W.Nonempty ∧ (∀ v, Even (degIn src tgt W v)) ∧
      ∀ e ∈ W, P (Finset.univ.erase e)

/-- Triangle-free nonbipartite cubic graphs. -/
def H2 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (src tgt : E → V), Nonempty V →
    (∀ v, degIn src tgt Finset.univ v = 3) →
    ¬ (∃ (x y z : V) (a b c : E), x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      ((src a = x ∧ tgt a = y) ∨ (src a = y ∧ tgt a = x)) ∧
      ((src b = y ∧ tgt b = z) ∨ (src b = z ∧ tgt b = y)) ∧
      ((src c = z ∧ tgt c = x) ∨ (src c = x ∧ tgt c = z))) →
    ¬ (∃ χ : V → Bool, ∀ e, χ (src e) ≠ χ (tgt e)) →
    ∀ P : Finset E → Prop, (∀ D, P D ↔
      ∃ A ⊆ D, (∀ v, Even (degIn src tgt A v)) ∧
        ∀ S : Finset V, (∀ e ∈ A, src e ∈ S ↔ tgt e ∈ S) →
          Even ((D.filter fun e => decide (src e ∈ S) != decide (tgt e ∈ S)).card)) →
    P Finset.univ →
    ∃ W : Finset E, W.Nonempty ∧ (∀ v, Even (degIn src tgt W v)) ∧
      ∀ e ∈ W, P (Finset.univ.erase e)

theorem main : H1 → H2 → OMA.R_opg_black_and_white_cycle_conjecture_R1.H2 := by
  intro h1 h2 V E _ _ _ _ src tgt hV h3 P hP hfull
  classical
  by_cases htri : (∃ (x y z : V) (a b c : E), x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      ((src a = x ∧ tgt a = y) ∨ (src a = y ∧ tgt a = x)) ∧
      ((src b = y ∧ tgt b = z) ∨ (src b = z ∧ tgt b = y)) ∧
      ((src c = z ∧ tgt c = x) ∨ (src c = x ∧ tgt c = z)))
  · obtain ⟨x,y,z,a,b,c,hxy,hyz,hxz,hab,hac,hbc,ha,hb,hc⟩ := htri
    obtain ⟨A, _, hEven, hcuts⟩ := (hP Finset.univ).mp hfull
    refine ⟨{a,b,c}, ⟨a, by simp⟩, ?_, ?_⟩
    · intro v
      have h := marker_degrees src tgt (Finset.univ : Finset E) a b c hab hac hbc v
      simp only [Finset.univ_inter, Finset.mem_univ, if_true] at h
      rw [h, edge_degree src tgt ha, edge_degree src tgt hb, edge_degree src tgt hc]
      refine ⟨(if x = v then 1 else 0) + (if y = v then 1 else 0) + (if z = v then 1 else 0), ?_⟩
      omega
    · intro e he
      apply (hP _).mpr
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with he | he | he
      · rw [he]
        exact first_edge_passes src tgt A h3 hEven hcuts x y z hxy hyz hxz a b c hab hac hbc ha hb hc
      · rw [he]
        exact first_edge_passes src tgt A h3 hEven hcuts y z x hyz hxz.symm hxy.symm b c a hbc hab.symm hac.symm hb hc ha
      · rw [he]
        exact first_edge_passes src tgt A h3 hEven hcuts z x y hxz.symm hxy hyz.symm c a b hac.symm hbc.symm hab hc ha hb
  · by_cases hBip : (∃ χ : V → Bool, ∀ e, χ (src e) ≠ χ (tgt e))
    · exact h1 V E src tgt hV h3 htri hBip P hP hfull
    · exact h2 V E src tgt hV h3 htri hBip P hP hfull

end OMA.R_opg_black_and_white_cycle_conjecture_R1_H2_R1
