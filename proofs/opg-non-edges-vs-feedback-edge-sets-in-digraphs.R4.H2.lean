import OMAReductions.R_opg_non_edges_vs_feedback_edge_sets_in_digraphs_R4

/-!
Credit: @AlexZander-666
Mathematical reference: Liang and Xu, arXiv:1204.4516.
Specialization to the strict cut core using two triple counts.
License: Apache-2.0.
-/

namespace FourFreeCutCore

open OMA.S_opg_non_edges_vs_feedback_edge_sets_in_digraphs
open scoped BigOperators Classical

private noncomputable def pc {V : Type}
    (S : Finset V) (P : V → V → Prop) : ℕ :=
  ((S ×ˢ S).filter (fun p => P p.1 p.2)).card

private theorem pc_sum {V : Type}
    (S : Finset V) (P : V → V → Prop) :
    pc S P =
      ∑ x ∈ S, ∑ y ∈ S, (if P x y then 1 else 0 : ℕ) := by
  unfold pc
  first
  | rw [Finset.card_filter, Finset.sum_product]
  | rw [← Finset.sum_boole (R := ℕ), Finset.sum_product]

private theorem pc_congr {V : Type}
    (S : Finset V) (P Q : V → V → Prop)
    (h : ∀ x ∈ S, ∀ y ∈ S, P x y ↔ Q x y) :
    pc S P = pc S Q := by
  unfold pc
  congr 1
  ext p
  rcases p with ⟨x,y⟩
  simp only [Finset.mem_filter, Finset.mem_product]
  constructor
  · rintro ⟨⟨hx,hy⟩,hp⟩
    exact ⟨⟨hx,hy⟩,(h x hx y hy).mp hp⟩
  · rintro ⟨⟨hx,hy⟩,hq⟩
    exact ⟨⟨hx,hy⟩,(h x hx y hy).mpr hq⟩

private theorem pc_swap {V : Type}
    (S : Finset V) (P : V → V → Prop) :
    pc S (fun x y => P y x) = pc S P := by
  simp only [pc_sum]
  exact Finset.sum_comm

private theorem pc_add_le {V : Type}
    (S : Finset V) (P Q M : V → V → Prop)
    (hp : ∀ x ∈ S, ∀ y ∈ S, P x y → M x y)
    (hq : ∀ x ∈ S, ∀ y ∈ S, Q x y → M x y)
    (hd : ∀ x ∈ S, ∀ y ∈ S, P x y → Q x y → False) :
    pc S P + pc S Q ≤ pc S M := by
  simp only [pc_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x hx
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro y hy
  by_cases hP : P x y <;> by_cases hQ : Q x y
  · exact False.elim (hd x hx y hy hP hQ)
  · have hM := hp x hx y hy hP
    simp [hP, hQ, hM]
  · have hM := hq x hx y hy hQ
    simp [hP, hQ, hM]
  · simp [hP, hQ]

private noncomputable def tc {V : Type}
    (S : Finset V) (P : V → V → V → Prop) : ℕ :=
  ∑ x ∈ S, pc S (P x)

private theorem tc_congr {V : Type}
    (S : Finset V) (P Q : V → V → V → Prop)
    (h : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S,
      P x y z ↔ Q x y z) :
    tc S P = tc S Q := by
  unfold tc
  apply Finset.sum_congr rfl
  intro x hx
  apply pc_congr
  intro y hy z hz
  exact h x hx y hy z hz

private theorem tc_middle {V : Type}
    (S : Finset V) (P : V → V → V → Prop) :
    (∑ y ∈ S, pc S (fun x z => P x y z)) = tc S P := by
  simp only [tc, pc_sum]
  exact Finset.sum_comm

private theorem tc_reverse {V : Type}
    (S : Finset V) (P : V → V → V → Prop) :
    tc S (fun x y z => P z y x) = tc S P := by
  simp only [tc, pc_sum]
  calc
    (∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S,
        (if P z y x then 1 else 0 : ℕ)) =
      ∑ y ∈ S, ∑ x ∈ S, ∑ z ∈ S,
        (if P z y x then 1 else 0 : ℕ) :=
      Finset.sum_comm
    _ = ∑ y ∈ S, ∑ z ∈ S, ∑ x ∈ S,
        (if P z y x then 1 else 0 : ℕ) := by
      apply Finset.sum_congr rfl
      intro y hy
      exact Finset.sum_comm
    _ = ∑ z ∈ S, ∑ y ∈ S, ∑ x ∈ S,
        (if P z y x then 1 else 0 : ℕ) :=
      Finset.sum_comm

private theorem pc_cross {V : Type} [DecidableEq V]
    (S A : Finset V) (T : V → V → Prop)
    [DecidableRel T] (hA : A ⊆ S) :
    pc S (fun x y => x ∈ A ∧ y ∉ A ∧ T x y) =
      ((A ×ˢ (S \ A)).filter
        (fun p => T p.1 p.2)).card := by
  unfold pc
  congr 1
  ext p
  rcases p with ⟨x,y⟩
  simp only [Finset.mem_filter, Finset.mem_product,
    Finset.mem_sdiff]
  constructor
  · rintro ⟨⟨hx,hy⟩,ha,hb,ht⟩
    exact ⟨⟨ha,hy,hb⟩,ht⟩
  · rintro ⟨⟨ha,hy,hb⟩,ht⟩
    exact ⟨⟨hA ha,hy⟩,ha,hb,ht⟩

private theorem pc_cross_rev {V : Type} [DecidableEq V]
    (S A : Finset V) (R : V → V → Prop)
    [DecidableRel R] (hA : A ⊆ S) :
    pc S (fun x y => x ∈ A ∧ y ∉ A ∧ R y x) =
      (((S \ A) ×ˢ A).filter
        (fun p => R p.1 p.2)).card := by
  rw [pc_cross S A (fun x y => R y x) hA]
  have he :
      (((A ×ˢ (S \ A)).filter
        (fun p => R p.2 p.1)).map
          (Equiv.prodComm V V).toEmbedding) =
      (((S \ A) ×ˢ A).filter
        (fun p => R p.1 p.2)) := by
    ext ⟨x,y⟩
    simp [and_comm, and_left_comm]
  rw [← he, Finset.card_map]

private def PathP {V : Type}
    (R N : V → V → Prop) (x y z : V) : Prop :=
  N x y ∧ R y z ∧ ¬ N x z

private def PathQ {V : Type}
    (R N : V → V → Prop) (x y z : V) : Prop :=
  R x y ∧ N y z ∧ ¬ N x z

private def Missing {V : Type}
    (R : V → V → Prop) (A : Finset V)
    (x y : V) : Prop :=
  x ∈ A ∧ y ∉ A ∧ x ≠ y ∧ ¬ R x y ∧ ¬ R y x

private def Outgoing {V : Type}
    (R : V → V → Prop) (A : Finset V)
    (x y : V) : Prop :=
  x ∈ A ∧ y ∉ A ∧ R x y

set_option maxHeartbeats 2000000 in
private theorem forward_count {V : Type} [DecidableEq V]
    (S : Finset V) (R N : V → V → Prop)
    (hSn : S.Nonempty)
    (hnear : ∀ x y, N x y ↔
      x = y ∨ R x y ∨ ∃ t ∈ S, R x t ∧ R t y)
    (hin : ∀ v ∈ S, ∃ w ∈ S, R w v)
    (hback : ∀ x ∈ S, ∀ y ∈ S,
      N x y → ¬ R y x)
    (hback2 : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S,
      R x y → N y z → ¬ R z x)
    (hcut : ∀ A : Finset V, A.Nonempty → A ⊂ S →
      pc S (Missing R A) < 2 * pc S (Outgoing R A)) :
    tc S (PathQ R N) < tc S (PathP R N) := by
  have per : ∀ v ∈ S,
      pc S (fun y z => PathQ R N v y z) +
      pc S (fun x z => PathQ R N x v z) <
        2 * pc S (fun y z => PathP R N v y z) := by
    intro v hv
    let A : Finset V := S.filter (N v)
    have hsub : A ⊆ S := by
      intro x hx
      exact (Finset.mem_filter.mp hx).1
    have hvA : v ∈ A :=
      Finset.mem_filter.mpr
        ⟨hv,(hnear v v).mpr (Or.inl rfl)⟩
    have hnA : A.Nonempty := ⟨v,hvA⟩
    obtain ⟨w,hw,hwv⟩ := hin v hv
    have hwA : w ∉ A := by
      intro h
      exact hback v hv w hw
        (Finset.mem_filter.mp h).2 hwv
    have hne : A ≠ S := by
      intro e
      exact hwA (e.symm ▸ hw)
    have hproper : A ⊂ S :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hsub,hne⟩
    have hc := hcut A hnA hproper
    have hfirst : ∀ y ∈ S, ∀ z ∈ S,
        PathQ R N v y z → Missing R A y z := by
      intro y hy z hz h
      rcases h with ⟨hvy,hyz,hnvz⟩
      have hny : N v y :=
        (hnear v y).mpr (Or.inr (Or.inl hvy))
      have hyne : y ≠ z := by
        intro e
        subst z
        exact hnvz hny
      have hnedge : ¬ R y z := by
        intro he
        exact hnvz ((hnear v z).mpr
          (Or.inr (Or.inr ⟨y,hy,hvy,he⟩)))
      exact ⟨
        Finset.mem_filter.mpr ⟨hy,hny⟩,
        fun h => hnvz (Finset.mem_filter.mp h).2,
        hyne,
        hnedge,
        hback y hy z hz hyz⟩
    have hsecond : ∀ z ∈ S, ∀ x ∈ S,
        PathQ R N x v z → Missing R A z x := by
      intro z hz x hx h
      rcases h with ⟨hxv,hvz,hnxz⟩
      have hzx : z ≠ x := by
        intro e
        subst z
        exact hnxz ((hnear x x).mpr (Or.inl rfl))
      have hxA : x ∉ A := by
        intro hA
        exact hback v hv x hx
          (Finset.mem_filter.mp hA).2 hxv
      exact ⟨
        Finset.mem_filter.mpr ⟨hz,hvz⟩,
        hxA,
        hzx,
        hback2 x hx v hv z hz hxv hvz,
        fun h => hnxz
          ((hnear x z).mpr (Or.inr (Or.inl h)))⟩
    have hdis : ∀ y ∈ S, ∀ z ∈ S,
        PathQ R N v y z →
        PathQ R N z v y → False := by
      intro y hy z hz h₁ h₂
      rcases h₁ with ⟨hvy,_,_⟩
      rcases h₂ with ⟨hzv,_,hnzy⟩
      exact hnzy ((hnear z y).mpr
        (Or.inr (Or.inr ⟨v,hv,hzv,hvy⟩)))
    have hb := pc_add_le S
      (fun y z => PathQ R N v y z)
      (fun y z => PathQ R N z v y)
      (Missing R A) hfirst hsecond hdis
    have hp :
        pc S (fun y z => PathP R N v y z) =
        pc S (Outgoing R A) := by
      apply pc_congr
      intro y hy z hz
      simp only [PathP, Outgoing, A, Finset.mem_filter,
        hy, hz, true_and]
      tauto
    have hswap :
        pc S (fun y z => PathQ R N z v y) =
        pc S (fun y z => PathQ R N y v z) :=
      pc_swap S (fun y z => PathQ R N y v z)
    rw [hswap] at hb
    omega
  obtain ⟨v,hv⟩ := hSn
  have hs := Finset.sum_lt_sum
    (fun x hx => Nat.le_of_lt (per x hx))
    ⟨v,hv,per v hv⟩
  rw [Finset.sum_add_distrib, ← Finset.mul_sum,
    tc_middle S (PathQ R N)] at hs
  change tc S (PathQ R N) + tc S (PathQ R N) <
    2 * tc S (PathP R N) at hs
  omega

set_option maxHeartbeats 1000000 in
private theorem no_nontrivial_core {V : Type}
    [DecidableEq V]
    (S : Finset V) (R N : V → V → Prop)
    (hSn : S.Nonempty)
    (hnear : ∀ x y, N x y ↔
      x = y ∨ R x y ∨ ∃ t ∈ S, R x t ∧ R t y)
    (hin : ∀ v ∈ S, ∃ w ∈ S, R w v)
    (hout : ∀ v ∈ S, ∃ w ∈ S, R v w)
    (hback : ∀ x ∈ S, ∀ y ∈ S,
      N x y → ¬ R y x)
    (hback2 : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S,
      R x y → N y z → ¬ R z x)
    (hcut : ∀ A : Finset V, A.Nonempty → A ⊂ S →
      pc S (Missing R A) <
        2 * pc S (Outgoing R A) ∧
      pc S (Missing R A) <
        2 * pc S (Outgoing (fun x y => R y x) A)) :
    False := by
  let R' : V → V → Prop := fun x y => R y x
  let N' : V → V → Prop := fun x y => N y x
  have hf := forward_count S R N hSn hnear hin
    hback hback2 (fun A hn hp => (hcut A hn hp).1)
  have hnear' : ∀ x y, N' x y ↔
      x = y ∨ R' x y ∨ ∃ t ∈ S, R' x t ∧ R' t y := by
    intro x y
    change N y x ↔
      x = y ∨ R y x ∨ ∃ t ∈ S, R t x ∧ R y t
    rw [hnear y x]
    constructor
    · rintro (h | h | ⟨t,ht,h₁,h₂⟩)
      · exact Or.inl h.symm
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨t,ht,h₂,h₁⟩)
    · rintro (h | h | ⟨t,ht,h₁,h₂⟩)
      · exact Or.inl h.symm
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨t,ht,h₂,h₁⟩)
  have hb' : ∀ x ∈ S, ∀ y ∈ S,
      N' x y → ¬ R' y x := by
    intro x hx y hy h
    exact hback y hy x hx h
  have hb2' : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S,
      R' x y → N' y z → ¬ R' z x := by
    intro x hx y hy z hz hxy hyz hzx
    exact hback2 x hx z hz y hy hzx hyz hxy
  have hc' : ∀ A : Finset V, A.Nonempty → A ⊂ S →
      pc S (Missing R' A) <
        2 * pc S (Outgoing R' A) := by
    intro A hn hp
    have he : pc S (Missing R' A) =
        pc S (Missing R A) := by
      apply pc_congr
      intro x hx y hy
      change
        (x ∈ A ∧ y ∉ A ∧ x ≠ y ∧
          ¬ R y x ∧ ¬ R x y) ↔
        (x ∈ A ∧ y ∉ A ∧ x ≠ y ∧
          ¬ R x y ∧ ¬ R y x)
      tauto
    rw [he]
    exact (hcut A hn hp).2
  have hr := forward_count S R' N' hSn hnear' hout
    hb' hb2' hc'
  have hp' : tc S (PathP R' N') =
      tc S (PathQ R N) := by
    calc
      _ = tc S (fun x y z => PathQ R N z y x) := by
        apply tc_congr
        intro x hx y hy z hz
        change
          (N y x ∧ R z y ∧ ¬ N z x) ↔
          (R z y ∧ N y x ∧ ¬ N z x)
        tauto
      _ = _ := tc_reverse S (PathQ R N)
  have hq' : tc S (PathQ R' N') =
      tc S (PathP R N) := by
    calc
      _ = tc S (fun x y z => PathP R N z y x) := by
        apply tc_congr
        intro x hx y hy z hz
        change
          (R y x ∧ N z y ∧ ¬ N z x) ↔
          (N z y ∧ R y x ∧ ¬ N z x)
        tauto
      _ = _ := tc_reverse S (PathP R N)
  rw [hp',hq'] at hr
  omega

private theorem mkcycle {V : Type} (G : Digraph V)
    {m : ℕ} {c : Fin m → V}
    (hm : 0 < m) (hi : Function.Injective c)
    (he : ∀ i, G.Adj (c i) (c (finRotate m i))) :
    IsDirectedCycle G c := by
  unfold IsDirectedCycle
  first
  | exact ⟨hm,hi,he⟩
  | exact ⟨hi,hm,he⟩
  | exact ⟨hm.ne',hi,he⟩
  | repeat' apply And.intro
    all_goals first | assumption | omega

set_option maxHeartbeats 2000000 in
private theorem short_closed_walks {V : Type}
    (G : Digraph V) (S : Finset V)
    (hsmall : ∀ (m : ℕ) (c : Fin m → V),
      m ≤ 3 → ¬ IsDirectedCycle G c)
    (hfour : ∀ c : Fin 4 → V, (∀ i, c i ∈ S) →
      ¬ IsDirectedCycle G c) :
    (∀ a, ¬ G.Adj a a) ∧
    (∀ a b, G.Adj a b → ¬ G.Adj b a) ∧
    (∀ a b c, G.Adj a b → G.Adj b c →
      ¬ G.Adj c a) ∧
    (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
      G.Adj a b → G.Adj b c → G.Adj c d →
      ¬ G.Adj d a) := by
  have hloop : ∀ a, ¬ G.Adj a a := by
    intro a ha
    apply hsmall 1 (![a]) (by omega)
    apply mkcycle G (by decide)
    · intro i j hij
      exact Subsingleton.elim i j
    · intro i
      fin_cases i
      exact ha
  have htwo : ∀ a b, G.Adj a b → ¬ G.Adj b a := by
    intro a b hab hba
    have hne : a ≠ b := by
      intro e
      subst b
      exact hloop a hab
    apply hsmall 2 (![a,b]) (by omega)
    apply mkcycle G (by decide)
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    · intro i
      fin_cases i <;> first | exact hab | exact hba
  have hthree : ∀ a b c, G.Adj a b → G.Adj b c →
      ¬ G.Adj c a := by
    intro a b c hab hbc hca
    have hab' : a ≠ b := by
      intro e
      subst b
      exact hloop a hab
    have hbc' : b ≠ c := by
      intro e
      subst c
      exact hloop b hbc
    have hac' : a ≠ c := by
      intro e
      subst c
      exact hloop a hca
    apply hsmall 3 (![a,b,c]) (by omega)
    apply mkcycle G (by decide)
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    · intro i
      fin_cases i <;>
        first | exact hab | exact hbc | exact hca
  refine ⟨hloop,htwo,hthree,?_⟩
  intro a ha b hb c hc d hd hab hbc hcd hda
  have hab' : a ≠ b := by
    intro e
    subst b
    exact hloop a hab
  have hbc' : b ≠ c := by
    intro e
    subst c
    exact hloop b hbc
  have hcd' : c ≠ d := by
    intro e
    subst d
    exact hloop c hcd
  have had' : a ≠ d := by
    intro e
    subst d
    exact hloop a hda
  have hac' : a ≠ c := by
    intro e
    subst c
    exact htwo a b hab hbc
  have hbd' : b ≠ d := by
    intro e
    subst d
    exact htwo b c hbc hcd
  apply hfour (![a,b,c,d])
  · intro i
    fin_cases i <;>
      first | exact ha | exact hb | exact hc | exact hd
  · apply mkcycle G (by decide)
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    · intro i
      fin_cases i <;>
        first | exact hab | exact hbc | exact hcd | exact hda

set_option maxHeartbeats 2000000 in
theorem solve {V : Type} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj]
    (hsmall : ∀ (m : ℕ) (c : Fin m → V),
      m ≤ 3 → ¬ IsDirectedCycle G c)
    (S : Finset V)
    (hcut : ∀ A : Finset V, A.Nonempty → A ⊂ S →
      ((A ×ˢ (S \ A)).filter
        (fun p => p.1 ≠ p.2 ∧
          ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1)).card <
      2 * min
        ((A ×ˢ (S \ A)).filter
          (fun p => G.Adj p.1 p.2)).card
        (((S \ A) ×ˢ A).filter
          (fun p => G.Adj p.1 p.2)).card)
    (hfour : ∀ c : Fin 4 → V, (∀ i, c i ∈ S) →
      ¬ IsDirectedCycle G c) :
    ∃ F : Finset (V × V),
      F ⊆ (S ×ˢ S).filter
        (fun p => G.Adj p.1 p.2) ∧
      (∀ (m : ℕ) (c : Fin m → V),
        (∀ i, c i ∈ S) →
        ¬ IsDirectedCycle (deleteArcs G F) c) ∧
      4 * F.card ≤
        ((S ×ˢ S).filter
          (fun p => p.1 ≠ p.2 ∧
            ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1)).card := by
  obtain ⟨hloop,htwo,hthree,hquad⟩ :=
    short_closed_walks G S hsmall hfour
  let R : V → V → Prop := G.Adj
  let N : V → V → Prop := fun x y =>
    x = y ∨ R x y ∨ ∃ t ∈ S, R x t ∧ R t y
  have hnear : ∀ x y, N x y ↔
      x = y ∨ R x y ∨ ∃ t ∈ S, R x t ∧ R t y :=
    fun x y => Iff.rfl
  have hback : ∀ x ∈ S, ∀ y ∈ S,
      N x y → ¬ R y x := by
    intro x hx y hy h
    rcases h with h | h | ⟨t,ht,h₁,h₂⟩
    · subst y
      exact hloop x
    · exact htwo x y h
    · exact hthree x t y h₁ h₂
  have hback2 : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S,
      R x y → N y z → ¬ R z x := by
    intro x hx y hy z hz hxy h
    rcases h with h | h | ⟨t,ht,h₁,h₂⟩
    · subst z
      exact htwo x y hxy
    · exact hthree x y z hxy h
    · exact hquad x hx y hy t ht z hz hxy h₁ h₂
  have hcut' : ∀ A : Finset V, A.Nonempty → A ⊂ S →
      pc S (Missing R A) <
        2 * pc S (Outgoing R A) ∧
      pc S (Missing R A) <
        2 * pc S (Outgoing (fun x y => R y x) A) := by
    intro A hn hp
    have hsub := (Finset.ssubset_iff_subset_ne.mp hp).1
    have h := hcut A hn hp
    have hM := pc_cross S A
      (fun x y => x ≠ y ∧
        ¬ G.Adj x y ∧ ¬ G.Adj y x) hsub
    have hO := pc_cross S A G.Adj hsub
    have hI := pc_cross_rev S A G.Adj hsub
    change
      pc S (fun x y => x ∈ A ∧ y ∉ A ∧
        x ≠ y ∧ ¬ G.Adj x y ∧ ¬ G.Adj y x) <
      2 * pc S (fun x y =>
        x ∈ A ∧ y ∉ A ∧ G.Adj x y) ∧
      pc S (fun x y => x ∈ A ∧ y ∉ A ∧
        x ≠ y ∧ ¬ G.Adj x y ∧ ¬ G.Adj y x) <
      2 * pc S (fun x y =>
        x ∈ A ∧ y ∉ A ∧ G.Adj y x)
    rw [hM,hO,hI]
    have hl := min_le_left
      ((A ×ˢ (S \ A)).filter
        (fun p => G.Adj p.1 p.2)).card
      (((S \ A) ×ˢ A).filter
        (fun p => G.Adj p.1 p.2)).card
    have hr := min_le_right
      ((A ×ˢ (S \ A)).filter
        (fun p => G.Adj p.1 p.2)).card
      (((S \ A) ×ˢ A).filter
        (fun p => G.Adj p.1 p.2)).card
    exact ⟨by omega,by omega⟩
  have hcard : S.card ≤ 1 := by
    by_contra h
    have hlarge : 1 < S.card := by omega
    have hSn : S.Nonempty :=
      Finset.card_pos.mp (by omega)
    have hsingle : ∀ v ∈ S, ({v} : Finset V) ⊂ S := by
      intro v hv
      obtain ⟨w,hw,hne⟩ := Finset.exists_mem_ne hlarge v
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨?_,?_⟩
      · intro x hx
        have e : x = v := Finset.mem_singleton.mp hx
        exact e.symm ▸ hv
      · intro e
        have hw' : w ∈ ({v} : Finset V) := e.symm ▸ hw
        exact hne (Finset.mem_singleton.mp hw')
    have hdeg : ∀ v ∈ S,
        (∃ w ∈ S, R w v) ∧
        (∃ w ∈ S, R v w) := by
      intro v hv
      have hs := hcut' {v} (by simp) (hsingle v hv)
      have hi : 0 <
          pc S (Outgoing (fun x y => R y x) {v}) := by
        have h' := hs.2
        omega
      have ho : 0 < pc S (Outgoing R {v}) := by
        have h' := hs.1
        omega
      unfold pc at hi ho
      obtain ⟨p,hp⟩ := Finset.card_pos.mp hi
      obtain ⟨q,hq⟩ := Finset.card_pos.mp ho
      rcases p with ⟨a,b⟩
      rcases q with ⟨c,d⟩
      rcases Finset.mem_filter.mp hp with ⟨hpS,hpR⟩
      rcases Finset.mem_filter.mp hq with ⟨hqS,hqR⟩
      have ea : a = v := Finset.mem_singleton.mp hpR.1
      have ec : c = v := Finset.mem_singleton.mp hqR.1
      refine ⟨⟨b,(Finset.mem_product.mp hpS).2,?_⟩,
        ⟨d,(Finset.mem_product.mp hqS).2,?_⟩⟩
      · simpa only [ea] using hpR.2.2
      · simpa only [ec] using hqR.2.2
    exact no_nontrivial_core S R N hSn hnear
      (fun v hv => (hdeg v hv).1)
      (fun v hv => (hdeg v hv).2)
      hback hback2 hcut'
  refine ⟨∅,by simp,?_,by simp⟩
  intro m c hc hcyc
  have hm : 0 < m := by
    unfold IsDirectedCycle at hcyc
    first
    | tauto
    | rcases hcyc with ⟨h₁,h₂,h₃⟩
      omega
  have hedge : ∀ i,
      (deleteArcs G (∅ : Finset (V × V))).Adj
        (c i) (c (finRotate m i)) := by
    unfold IsDirectedCycle at hcyc
    tauto
  let i : Fin m := ⟨0,hm⟩
  have heq : c i = c (finRotate m i) :=
    Finset.card_le_one.mp hcard
      (c i) (hc i) (c (finRotate m i)) (hc _)
  have he : G.Adj (c i) (c (finRotate m i)) := by
    have h := hedge i
    first
    | exact h.1
    | simpa [deleteArcs] using h
  rw [← heq] at he
  exact hloop (c i) he

end FourFreeCutCore

theorem OMA.solution :
    OMA.R_opg_non_edges_vs_feedback_edge_sets_in_digraphs_R4.H2 := by
  intro V instF instEq G instAdj hsmall S hcut hcommon hfour
  exact FourFreeCutCore.solve G hsmall S hcut hfour
