import OMAReductions.R_opg_friendly_partitions_R1

namespace OMA.R_opg_friendly_partitions_R1_H2_R1

open OMA.S_opg_friendly_partitions

open SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Number of neighbors inside a vertex set. -/
private def degIn (v : V) (A : Finset V) : ℕ :=
  ((G.neighborFinset v).filter fun w => w ∈ A).card

/-- Every vertex in a cohesive set has at least half its neighbors in the set. -/
private def Cohesive (A : Finset V) : Prop :=
  A.Nonempty ∧ ∀ v ∈ A, G.degree v ≤ 2 * degIn G v A

private theorem degree_inside_mono (v : V) {A B : Finset V} (h : A ⊆ B) :
    degIn G v A ≤ degIn G v B := by
  apply Finset.card_le_card
  intro w hw
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1, h (Finset.mem_filter.mp hw).2⟩

private theorem degree_halves (v : V) (A : Finset V) :
    degIn G v A + degIn G v Aᶜ = G.degree v := by
  simpa only [degIn, Finset.mem_compl, card_neighborFinset_eq_degree] using
    Finset.card_filter_add_card_filter_not (p := fun w => w ∈ A) (s := G.neighborFinset v)

/-- Two disjoint cohesive sets extend to a friendly partition; regularity is unnecessary. -/
private theorem friendly_of_disjoint_cohesive {A B : Finset V} (ha : Cohesive G A)
    (hb : Cohesive G B) (hab : Disjoint A B) :
    ∃ P : Finset V, IsFriendlyPartition G P ∧ A ⊆ P ∧ B ⊆ Pᶜ := by
  classical
  let choices : Finset (Finset V) := Finset.univ.filter fun P =>
    A ⊆ P ∧ Disjoint P B ∧ Cohesive G P
  have hChoice : A ∈ choices := by simp [choices,hab,ha]
  obtain ⟨P,hP,hMax⟩ := Finset.exists_max_image choices Finset.card ⟨A,hChoice⟩
  have hProps : A ⊆ P ∧ Disjoint P B ∧ Cohesive G P := by
    simpa [choices] using hP
  have hbpc : B ⊆ Pᶜ := by
    intro w hw
    rw [Finset.mem_compl]
    intro hp
    exact Finset.disjoint_left.mp hProps.2.1 hp hw
  refine ⟨P, ⟨hProps.2.2.1,hb.1.mono hbpc,?_⟩,hProps.1,hbpc⟩
  intro v
  have hdeg := degree_halves G v P
  by_cases hv : v ∈ P
  · simp only [hv, iff_true, not_false_eq_true]
    have hi := hProps.2.2.2 v hv
    simp only [← Finset.mem_compl]
    change degIn G v Pᶜ ≤ degIn G v P
    omega
  · suffices hh : G.degree v ≤ 2*degIn G v Pᶜ by
      simp only [hv, iff_false, not_not]
      simp only [← Finset.mem_compl]
      change degIn G v P ≤ degIn G v Pᶜ
      omega
    by_cases hvb : v ∈ B
    · have h := hb.2 v hvb
      have hd := degree_inside_mono G v hbpc
      omega
    · by_contra hbad
      have hsub := Finset.subset_insert v P
      have hDis : Disjoint (insert v P) B := by
        simpa [Finset.disjoint_insert_left,hvb] using hProps.2.1
      have hCoh : Cohesive G (insert v P) := by
        refine ⟨Finset.insert_nonempty _ _,?_⟩
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw
        · have hmono := degree_inside_mono G w hsub
          omega
        · have hmono := degree_inside_mono G w hsub
          have hpre := hProps.2.2.2 w hw
          omega
      have hins : insert v P ∈ choices := by
        simp [choices,hProps.1.trans hsub,hDis,hCoh]
      have hle := hMax _ hins
      rw [Finset.card_insert_of_notMem hv] at hle
      omega

/-- Twice the number of internal edges, counted at their endpoints. -/
private def internalTwice (A : Finset V) : ℕ := ∑ v ∈ A, degIn G v A

/-- Each crossing edge is counted once from its endpoint in A. -/
private def crossing (A : Finset V) : ℕ := ∑ v ∈ A, degIn G v Aᶜ

private theorem degIn_eq_card_filter (v : V) (A : Finset V) :
    degIn G v A = (A.filter fun w => G.Adj v w).card := by
  unfold degIn
  congr 1
  ext w
  simp [Finset.mem_filter, mem_neighborFinset, and_comm]

private theorem degIn_insert (u v : V) (A : Finset V) (hv : v ∉ A) :
    degIn G u (insert v A) = degIn G u A + if G.Adj u v then 1 else 0 := by
  simp only [degIn_eq_card_filter, Finset.filter_insert]
  by_cases h : G.Adj u v
  · simp [h, Finset.card_insert_of_notMem, hv]
  · simp [h]

private theorem internalTwice_insert (v : V) (A : Finset V) (hv : v ∉ A) :
    internalTwice G (insert v A) = internalTwice G A + 2 * degIn G v A := by
  unfold internalTwice
  rw [Finset.sum_insert hv]
  simp_rw [degIn_insert G _ v A hv, Finset.sum_add_distrib]
  have hsum : (∑ w ∈ A, if G.Adj w v then (1 : ℕ) else 0) = degIn G v A := by
    rw [degIn_eq_card_filter, show (A.filter fun w => G.Adj v w).card =
      ∑ w ∈ A.filter (fun w => G.Adj v w), (1 : ℕ) by simp, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro w _
    exact if_congr (adj_comm G w v) rfl rfl
  rw [hsum]
  simp [G.irrefl]
  omega

private theorem internalTwice_add_crossing (A : Finset V) (r : ℕ)
    (hreg : G.IsRegularOfDegree r) :
    internalTwice G A + crossing G A = r * A.card := by
  unfold internalTwice crossing
  rw [← Finset.sum_add_distrib]
  simp_rw [degree_halves G _ A, show ∀ v, G.degree v = r from hreg]
  simp [Nat.mul_comm]

private theorem crossing_compl (A : Finset V) : crossing G Aᶜ = crossing G A := by
  unfold crossing
  simp_rw [compl_compl, degIn_eq_card_filter, show ∀ s : Finset V, s.card = ∑ _ ∈ s, (1 : ℕ) by simp,
    Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro w _
  exact if_congr (adj_comm G w v) rfl rfl

private theorem internalTwice_bound_of_no_cohesive (A : Finset V) (r h : ℕ)
    (hreg : G.IsRegularOfDegree r) (hhalf : ∀ d : ℕ, 2 * d < r → d ≤ h)
    (hA : h ≤ A.card) (hn : ∀ S ⊆ A, ¬ Cohesive G S) :
    internalTwice G A + h*(h+1) ≤ (2*h)*A.card := by
  classical
  induction A using Finset.strongInduction with
  | H A ih =>
    by_cases hc : A.card = h
    · have hdeg (v : V) (hv : v ∈ A) : degIn G v A ≤ h-1 := by
        rw [degIn_eq_card_filter]
        refine (Finset.card_le_card (t := A.erase v) ?_).trans ?_
        · intro w hw
          obtain ⟨hwA, hadj⟩ := Finset.mem_filter.mp hw
          exact Finset.mem_erase.mpr ⟨hadj.ne.symm,hwA⟩
        · rw [Finset.card_erase_of_mem hv, hc]
      have hsum : internalTwice G A ≤ h*(h-1) := by
        unfold internalTwice
        calc
          _ ≤ ∑ _ ∈ A, (h-1) := Finset.sum_le_sum hdeg
          _ = _ := by simp [hc]
      rw [hc]
      rcases h with _ | h
      · simp at hsum ⊢
        omega
      · simp only [Nat.succ_sub_one] at hsum
        nlinarith
    · have hpos : A.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨v,hv,hdeg⟩ : ∃ v ∈ A, 2 * degIn G v A < r := by
        have hh := hn A Finset.Subset.rfl
        simp only [Cohesive,hpos,true_and,not_forall,not_le] at hh
        obtain ⟨v,hv,hh⟩ := hh
        exact ⟨v,hv,by simpa only [hreg v] using hh⟩
      have hc' := Finset.card_erase_of_mem hv
      have hsub : A.erase v ⊆ A := Finset.erase_subset _ _
      have hi := ih (A.erase v) (Finset.erase_ssubset hv) (by omega)
        (fun S hS => hn S (hS.trans hsub))
      have hv' : v ∉ A.erase v := Finset.notMem_erase _ _
      have hd := (degree_inside_mono G v hsub).trans (hhalf _ hdeg)
      have he := internalTwice_insert G v (A.erase v) hv'
      rw [Finset.insert_erase hv] at he
      rw [show A.card = (A.erase v).card+1 by omega]
      simp only [Nat.mul_add,Nat.mul_one] at hi ⊢
      omega

/-- A cut whose two sides are at least h vertices and whose size falls below both
degeneracy lower bounds yields a friendly partition in an r-regular graph. -/
private theorem friendly_of_small_crossing (A : Finset V) (r h : ℕ)
    (hreg : G.IsRegularOfDegree r) (hhalf : ∀ d : ℕ, 2*d < r → d ≤ h)
    (ha : h ≤ A.card) (hb : h ≤ Aᶜ.card)
    (hc : crossing G A + (2*h)*min A.card Aᶜ.card <
      r*min A.card Aᶜ.card + h*(h+1))
    (hr : 2*h ≤ r) :
    ∃ P : Finset V, IsFriendlyPartition G P := by
  have hp (S : Finset V) (hS : h ≤ S.card) (hSc : crossing G S = crossing G A)
      (hmin : min A.card Aᶜ.card ≤ S.card) : ∃ U ⊆ S, Cohesive G U := by
    by_contra hneg
    push Not at hneg
    have hh := internalTwice_bound_of_no_cohesive G S r h hreg hhalf hS hneg
    have hcs := internalTwice_add_crossing G S r hreg
    have hshift : (r-2*h)*min A.card Aᶜ.card ≤ (r-2*h)*S.card :=
      Nat.mul_le_mul_left _ hmin
    have hs : r = 2*h + (r-2*h) := by omega
    have h1 (k : ℕ) : r*k = (2*h)*k + (r-2*h)*k :=
      calc
        r*k = (2*h+(r-2*h))*k := congrArg (fun x => x*k) hs
        _ = _ := Nat.add_mul _ _ _
    rw [h1] at hcs
    rw [h1] at hc
    omega
  obtain ⟨U,hU,hu⟩ := hp A ha rfl (min_le_left _ _)
  obtain ⟨W,hW,hw⟩ := hp Aᶜ hb (crossing_compl G A) (min_le_right _ _)
  have hd : Disjoint U W := Finset.disjoint_left.mpr (fun v hvu hvw =>
    (Finset.mem_compl.mp (hW hvw)) (hU hvu))
  obtain ⟨P,hP,_,_⟩ := friendly_of_disjoint_cohesive G hu hw hd
  exact ⟨P,hP⟩


/-- A lower bound on all cuts with smaller side of size at least the degeneracy threshold. -/
private def HasExpansion {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (r c : ℕ) : Prop :=
  let h := (r - 1) / 2
  ∀ A : Finset V, h ≤ A.card → A.card ≤ Aᶜ.card →
    c * A.card + h * (h + 1) ≤ crossing G A

/-- Odd degrees in the remaining class have cut size at least |A|+h(h+1). -/
def H1 : Prop :=
  ∀ r : ℕ, 4 ≤ r → Odd r → ∃ N : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj], N ≤ Fintype.card V →
    G.IsRegularOfDegree r → HasExpansion G r 1 → ∃ A : Finset V, IsFriendlyPartition G A

/-- Even degrees in the remaining class have cut size at least 2|A|+h(h+1). -/
def H2 : Prop :=
  ∀ r : ℕ, 4 ≤ r → Even r → ∃ N : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj], N ≤ Fintype.card V →
    G.IsRegularOfDegree r → HasExpansion G r 2 → ∃ A : Finset V, IsFriendlyPartition G A

private theorem of_not_expansion {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r c : ℕ) (hreg : G.IsRegularOfDegree r)
    (hr : r = 2*((r-1)/2)+c) (hno : ¬ HasExpansion G r c) :
    ∃ P : Finset V, IsFriendlyPartition G P := by
  let h := (r-1)/2
  have hr' : r = 2*h+c := hr
  change ¬ (∀ A : Finset V, h ≤ A.card → A.card ≤ Aᶜ.card →
    c*A.card+h*(h+1) ≤ crossing G A) at hno
  push Not at hno
  obtain ⟨A,ha,hbal,hc⟩ := hno
  apply friendly_of_small_crossing G A r h hreg (fun d hd => by dsimp [h]; omega)
    ha (ha.trans hbal) ?_ (by omega)
  rw [min_eq_left hbal, hr', Nat.add_mul]
  omega

theorem main : H1 → H2 → OMA.R_opg_friendly_partitions_R1.H2 := by
  intro hodd heven r hr
  rcases Nat.even_or_odd r with he | ho
  · obtain ⟨N,hN⟩ := heven r hr he
    refine ⟨N,?_⟩
    intro V _ _ G _ hV hG
    by_cases hcut : HasExpansion G r 2
    · exact hN V G hV hG hcut
    · apply of_not_expansion G r 2 hG ?_ hcut
      obtain ⟨k,hk⟩ := he
      omega
  · obtain ⟨N,hN⟩ := hodd r hr ho
    refine ⟨N,?_⟩
    intro V _ _ G _ hV hG
    by_cases hcut : HasExpansion G r 1
    · exact hN V G hV hG hcut
    · apply of_not_expansion G r 1 hG ?_ hcut
      obtain ⟨k,hk⟩ := ho
      omega

end OMA.R_opg_friendly_partitions_R1_H2_R1
