import OMAReductions.R_Erdos544_erdos_544_parts_ii_R1_H2_R1

-- Reduction Erdos544.erdos_544.parts.ii.R1.H2.R1.H2.R1 of step Erdos544.erdos_544.parts.ii.R1.H2.R1.H2
-- Credit: @Ethant35

/-!
# A density-one gap theorem and a reduction to transversals

Count pairs of vertices and independent sets in triangle-free graphs. This
gives an explicit bound for every L on the order of a graph with independence
number at most k. Telescoping the resulting Ramsey bound proves that the
proportion of bad indices in [t,2t) tends to zero, even without the degree
window in the original step. See exceptional_indices and almost_everywhere.

Start at one of the arbitrarily late good indices. For an attempted first
failure, pass to a largest graph without an independent (k+1)-set and
saturate it. Such a graph avoids any prescribed independent set by a maximum
independent set. It also has many vertices with large codegree at each
centre, by many_partners. Deletion of up to N-R(3,k) vertices never hits
all its independent k-sets.

The remaining two statements are sufficient transversal bounds, not claimed
to be equivalent to the original question. The threshold 1/c is chosen by
the small-codegree statement. In the linear-codegree case the previous good
index supplies a second triangle-free graph at level k-1.
-/

namespace OMA.R_Erdos544_erdos_544_parts_ii_R1_H2_R1_H2_R1

open Finset Classical

/-- Double count incidences, with no typeclass assumptions on the relation. -/
lemma incidence {α β : Type} (s : Finset α) (t : Finset β) (R : α → β → Prop)
    [∀ a, DecidablePred (R a)] [∀ b, DecidablePred (fun a => R a b)] :
    (∑ a ∈ s, (t.filter (R a)).card) = ∑ b ∈ t, (s.filter (fun a => R a b)).card := by
  have h (T : Finset β) (p : β → Prop) [DecidablePred p] :
      (T.filter p).card = ∑ x ∈ T, if p x then 1 else 0 := by simp
  simp_rw [h]
  rw [sum_comm]
  simp

/-- With all independent sets equally weighted, availability counts twice as
often as occupation. The inequality direction alone suffices. -/
lemma available_count {N : ℕ} (G : SimpleGraph (Fin N)) (F : Finset (Finset (Fin N)))
    (hf : ∀ I, I ∈ F ↔ ∀ i ∈ I, ∀ j ∈ I, ¬ G.Adj i j) (v : Fin N) :
    (F.filter (fun I => ∀ u ∈ I, ¬ G.Adj v u)).card ≤
      2 * (F.filter (fun I => v ∈ I)).card := by
  let T := F.filter (fun I => ∀ u ∈ I, ¬ G.Adj v u)
  let U := F.filter (fun I => v ∈ I)
  change T.card ≤ 2 * U.card
  rw [← card_filter_add_card_filter_not (s := T) (fun I => v ∈ I), two_mul]
  apply Nat.add_le_add
  · apply card_le_card
    intro I hI
    obtain ⟨hi,hv⟩ := mem_filter.mp hI
    exact mem_filter.mpr ⟨(mem_filter.mp hi).1,hv⟩
  · apply card_le_card_of_injOn (fun I => insert v I)
    · intro I hI
      obtain ⟨hI,hv⟩ := mem_filter.mp hI
      obtain ⟨hh,ha⟩ := mem_filter.mp hI
      refine mem_filter.mpr ⟨(hf _).mpr ?_,mem_insert_self _ _⟩
      intro i hi j hj h
      rcases mem_insert.mp hi with hi' | hi' <;> rcases mem_insert.mp hj with hj' | hj'
      · exact h.ne (hi'.trans hj'.symm)
      · exact ha _ hj' (hi' ▸ h)
      · exact ha _ hi' (hj' ▸ h.symm)
      · exact (hf _).mp hh _ hi' _ hj' h
    · intro I hI J hJ h
      simpa [erase_insert (mem_filter.mp hI).2, erase_insert (mem_filter.mp hJ).2]
        using congrArg (fun W : Finset (Fin N) => W.erase v) h

/-- If at most L neighbours are available, the sets with the same exterior
have at most 2^L choices of occupied neighbours. -/
lemma local_count {N : ℕ} (G : SimpleGraph (Fin N))
    (ht : ∀ a b c, ¬ (G.Adj a b ∧ G.Adj b c ∧ G.Adj a c))
    (F : Finset (Finset (Fin N)))
    (hf : ∀ I, I ∈ F ↔ ∀ i ∈ I, ∀ j ∈ I, ¬ G.Adj i j) (v : Fin N) (L : ℕ) :
    L * F.card ≤ L * (1+2^L) * (F.filter (fun I => v ∈ I)).card +
      ∑ I ∈ F, ((univ.filter (fun u => ∀ w ∈ I, ¬ G.Adj u w)).filter (G.Adj v)).card := by
  let D := univ.filter (G.Adj v)
  let A := fun I : Finset (Fin N) => univ.filter (fun u => ∀ w ∈ I, ¬ G.Adj u w)
  let B := fun I => (A I).filter (G.Adj v)
  let U := F.filter (fun I => v ∈ I)
  let P := fun I : Finset (Fin N) => v ∉ I ∧ (B I).card ≤ L
  let S := F.filter P
  let f := fun I : Finset (Fin N) => insert v (I \ D)
  have maps : Set.MapsTo f S U := by
    intro I hi
    have hI := (hf I).mp (mem_filter.mp hi).1
    refine mem_filter.mpr ⟨(hf _).mpr ?_,mem_insert_self _ _⟩
    intro i hi j hj h
    rcases mem_insert.mp hi with hi | hi <;> rcases mem_insert.mp hj with hj | hj
    · exact h.ne (hi.trans hj.symm)
    · exact (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨mem_univ _,hi ▸ h⟩)
    · exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,hj ▸ h.symm⟩)
    · exact hI i (mem_sdiff.mp hi).1 j (mem_sdiff.mp hj).1 h
  have ext_eq {I J : Finset (Fin N)} (hi : I ∈ S) (hj : J ∈ S) (h : f I = f J) :
      I \ D = J \ D := by
    have hvi : v ∉ I \ D := fun hv => (mem_filter.mp hi).2.1 (mem_sdiff.mp hv).1
    have hvj : v ∉ J \ D := fun hv => (mem_filter.mp hj).2.1 (mem_sdiff.mp hv).1
    simpa [f,erase_insert hvi,erase_insert hvj] using congrArg (fun W => W.erase v) h
  have fib (Z : Finset (Fin N)) : (S.filter (fun I => f I = Z)).card ≤ 2^L := by
    by_cases h : (S.filter (fun I => f I = Z)).Nonempty
    · obtain ⟨J,hj⟩ := h
      obtain ⟨hj,hjz⟩ := mem_filter.mp hj
      have hBJ : (B J).powerset.card ≤ 2^L := by
        rw [card_powerset]
        exact Nat.pow_le_pow_right (by decide) (mem_filter.mp hj).2.2
      refine le_trans ?_ hBJ
      apply card_le_card_of_injOn (fun I => I ∩ D)
      · intro I hi
        obtain ⟨hi,hiz⟩ := mem_filter.mp hi
        have he := ext_eq hi hj (hiz.trans hjz.symm)
        apply mem_powerset.mpr
        intro u hu
        obtain ⟨hui,hud⟩ := mem_inter.mp hu
        have hvu := (mem_filter.mp hud).2
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,hvu⟩
        intro w hw huw
        have hwD : w ∉ D := fun hwd => ht v u w ⟨hvu,huw,(mem_filter.mp hwd).2⟩
        have hw' : w ∈ I \ D := he.symm ▸ mem_sdiff.mpr ⟨hw,hwD⟩
        exact (hf _).mp (mem_filter.mp hi).1 u hui w (mem_sdiff.mp hw').1 huw
      · intro I hi K hk hIK
        obtain ⟨hi,hiz⟩ := mem_filter.mp hi
        obtain ⟨hk,hkz⟩ := mem_filter.mp hk
        have he := ext_eq hi hk (hiz.trans hkz.symm)
        calc I = (I \ D) ∪ (I ∩ D) := (sdiff_union_inter _ _).symm
             _ = (K \ D) ∪ (K ∩ D) := by rw [he,show I ∩ D = K ∩ D from hIK]
             _ = K := sdiff_union_inter _ _
    · rw [not_nonempty_iff_eq_empty.mp h,card_empty]; exact Nat.zero_le _
  have hsmall : S.card ≤ U.card * 2^L := by
    rw [card_eq_sum_card_fiberwise maps]
    exact (sum_le_sum (fun Z _ => fib Z)).trans_eq (by rw [sum_const,smul_eq_mul])
  have hbig : L * (F.filter (fun I => ¬P I)).card ≤
      L * U.card + ∑ I ∈ F, (B I).card := by
    have hsum := sum_le_sum (s := F) (f := fun I => if ¬P I then L else 0)
      (g := fun I => (if v ∈ I then L else 0) + (B I).card) (by
        intro I hi
        by_cases hv : v ∈ I
        · split <;> simp
        · by_cases hle : (B I).card ≤ L
          · simp [P,hv,hle]
          · simp [P,hv,hle,le_of_not_ge hle])
    rw [sum_add_distrib, ← sum_filter, ← sum_filter, sum_const, sum_const,
      smul_eq_mul,smul_eq_mul] at hsum
    simpa only [U, mul_comm L] using hsum
  change L * F.card ≤ L * (1+2^L) * U.card + ∑ I ∈ F, (B I).card
  have hs : S.card + (F.filter (fun I => ¬P I)).card = F.card :=
    card_filter_add_card_filter_not P
  nlinarith only [congrArg (L * ·) hs, Nat.mul_le_mul_left L hsmall, hbig]

/-- Finite form of the logarithmic improvement over the quadratic Ramsey bound.
The parameter L can be chosen independently at each scale. -/
lemma occupancy {N k : ℕ} (G : SimpleGraph (Fin N))
    (ht : ∀ a b c, ¬ (G.Adj a b ∧ G.Adj b c ∧ G.Adj a c))
    (ha : ¬ ∃ I : Finset (Fin N), I.card = k+1 ∧ ∀ i ∈ I, ∀ j ∈ I, ¬ G.Adj i j)
    (L : ℕ) : N*L ≤ L*(1+2^L)*k + 2*k^2 := by
  let F := univ.filter (fun I : Finset (Fin N) => ∀ i ∈ I, ∀ j ∈ I, ¬ G.Adj i j)
  let A := fun I : Finset (Fin N) => univ.filter (fun u => ∀ w ∈ I, ¬ G.Adj u w)
  have hf : ∀ I, I ∈ F ↔ ∀ i ∈ I, ∀ j ∈ I, ¬ G.Adj i j := by simp [F]
  have hp : 0 < F.card := card_pos.mpr ⟨∅,(hf _).mpr (by simp)⟩
  have hsize (I : Finset (Fin N)) (hi : I ∈ F) : I.card ≤ k := by
    by_contra! h
    obtain ⟨J,hJ,hc⟩ := exists_subset_card_eq h
    exact ha ⟨J,hc,fun i hi' j hj' => (hf _).mp hi i (hJ hi') j (hJ hj')⟩
  have hdeg (v : Fin N) : (univ.filter (G.Adj v)).card ≤ k := by
    apply hsize
    apply (hf _).mpr
    intro i hi j hj h
    exact ht v i j ⟨(mem_filter.mp hi).2,h,(mem_filter.mp hj).2⟩
  have hocc : (∑ v : Fin N, (F.filter (fun I => v ∈ I)).card) ≤ F.card*k := by
    rw [incidence univ F (fun v I => v ∈ I)]
    have hI (I : Finset (Fin N)) : univ.filter (fun v => v ∈ I) = I := by ext; simp
    simp_rw [hI]
    exact (sum_le_sum hsize).trans_eq (by rw [sum_const,smul_eq_mul])
  have hav : (∑ I ∈ F, (A I).card) ≤ 2*(F.card*k) := by
    unfold A
    rw [incidence F univ (fun I u => ∀ w ∈ I, ¬ G.Adj u w)]
    refine le_trans (sum_le_sum (fun v _ => available_count G F hf v)) ?_
    rw [← mul_sum]
    exact Nat.mul_le_mul_left 2 hocc
  have hng (I : Finset (Fin N)) :
      (∑ v : Fin N, ((A I).filter (G.Adj v)).card) ≤ (A I).card*k := by
    rw [incidence univ (A I) G.Adj]
    refine (sum_le_sum (g := fun _ => k) ?_).trans_eq (by rw [sum_const,smul_eq_mul])
    intro u _
    have he : univ.filter (fun v => G.Adj v u) = univ.filter (G.Adj u) := by
      ext x
      simp [G.adj_comm]
    rw [he]
    exact hdeg _
  have hng' : (∑ v : Fin N, ∑ I ∈ F, ((A I).filter (G.Adj v)).card) ≤
      2*(F.card*k)*k := by
    rw [sum_comm]
    refine (sum_le_sum (fun I _ => hng I)).trans ?_
    rw [← sum_mul]
    exact Nat.mul_le_mul_right _ hav
  have hagg := sum_le_sum (s := univ) (fun v _ => local_count G ht F hf v L)
  rw [sum_const, smul_eq_mul, card_fin, sum_add_distrib, ← mul_sum] at hagg
  refine Nat.le_of_mul_le_mul_right ?_ hp
  change N*(L*F.card) ≤ L*(1+2^L)*(∑ v : Fin N, (F.filter (fun I => v ∈ I)).card) +
    ∑ v : Fin N, ∑ I ∈ F, ((A I).filter (G.Adj v)).card at hagg
  nlinarith only [hagg,Nat.mul_le_mul_left (L*(1+2^L)) hocc,hng']

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/Erdos544.erdos_544.parts.ii.R1.H2.R1.lean#L28-L87 (via LTS Wiki)
-- Generalise the embedding from low_deg_indep to any prescribed subset.
lemma transfer {n k N : ℕ}
    (hG : ∀ G : SimpleGraph (Fin n),
      (∀ a b c, ¬ (G.Adj a b ∧ G.Adj b c ∧ G.Adj a c)) →
      ∃ I : Finset (Fin n), I.card = k ∧ ∀ i ∈ I, ∀ j ∈ I, ¬ G.Adj i j)
    (H : SimpleGraph (Fin N))
    (ht : ∀ a b c, ¬ (H.Adj a b ∧ H.Adj b c ∧ H.Adj a c))
    (A : Finset (Fin N)) (hA : n ≤ A.card) :
    ∃ I : Finset (Fin N), I ⊆ A ∧ I.card = k ∧ ∀ i ∈ I, ∀ j ∈ I, ¬ H.Adj i j := by
  obtain ⟨B,hB,hc⟩ := exists_subset_card_eq hA
  let e : Fin n ≃ B := (Fintype.equivFinOfCardEq (by simp [hc])).symm
  let f : Fin n ↪ Fin N := ⟨fun i => (e i).1, fun i j hij => e.injective (Subtype.ext hij)⟩
  obtain ⟨I,hi,hs⟩ := hG (H.comap f) (fun a b c => ht (f a) (f b) (f c))
  refine ⟨I.map f,?_,by rw [card_map,hi],?_⟩
  · intro v hv
    obtain ⟨i,_,rfl⟩ := mem_map.mp hv
    exact hB (e i).2
  · intro i hi j hj
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hi
    obtain ⟨b,hb,rfl⟩ := mem_map.mp hj
    exact hs a ha b hb

/-- Construct the triangle Ramsey thresholds without additional imports. -/
lemma thresholds :
    ∃ R : ℕ → ℕ, Monotone R ∧
      (∀ k n, R k ≤ n ↔ ∀ G : SimpleGraph (Fin n),
        (∀ a b c, ¬ (G.Adj a b ∧ G.Adj b c ∧ G.Adj a c)) →
        ∃ I : Finset (Fin n), I.card = k ∧ ∀ i ∈ I, ∀ j ∈ I, ¬ G.Adj i j) ∧
      (∀ k L, 0 < L → R (k+1) * L ≤ L*(1+2^L)*k + 2*k^2 + L) := by
  let P := fun k n : ℕ => ∀ G : SimpleGraph (Fin n),
    (∀ a b c, ¬ (G.Adj a b ∧ G.Adj b c ∧ G.Adj a c)) →
    ∃ I : Finset (Fin n), I.card = k ∧ ∀ i ∈ I, ∀ j ∈ I, ¬ G.Adj i j
  let R := fun k => sInf {n : ℕ | P k n}
  have sufficient (k L n : ℕ) (h : L*(1+2^L)*k + 2*k^2 < n*L) : P (k+1) n := by
    intro G ht
    by_contra ha
    exact h.not_ge (occupancy G ht ha L)
  have nonempty (k : ℕ) : {n : ℕ | P k n}.Nonempty := by
    cases k with
    | zero => exact ⟨0,fun _ _ => ⟨∅,by simp⟩⟩
    | succ k => exact ⟨3*k+2*k^2+1,sufficient _ 1 _ (by simp)⟩
  have spec (k : ℕ) : P k (R k) := Nat.sInf_mem (nonempty k)
  have least (k n : ℕ) : R k ≤ n ↔ P k n := by
    refine ⟨?_,fun h => Nat.sInf_le (s := {r : ℕ | P k r}) h⟩
    intro h G ht
    obtain ⟨I,_,hi,hs⟩ := transfer (spec k) G ht univ (by simpa using h)
    exact ⟨I,hi,hs⟩
  refine ⟨R,?_,least,?_⟩
  · intro a b hab
    apply (least _ _).mpr
    intro G ht
    obtain ⟨I,hi,hs⟩ := spec b G ht
    obtain ⟨J,hJ,hc⟩ := exists_subset_card_eq (hab.trans_eq hi.symm)
    exact ⟨J,hc,fun i hi j hj => hs i (hJ hi) j (hJ hj)⟩
  · intro k L hL
    by_contra! h
    have hp : 0 < R (k+1) := Nat.pos_of_mul_pos_right (by omega : 0 < R (k+1) * L)
    have hh : L*(1+2^L)*k + 2*k^2 < (R (k+1)-1)*L := by
      rw [Nat.sub_mul,one_mul]
      omega
    have := (least _ _).mpr (sufficient _ _ _ hh)
    omega

/-- In [t,2t), at most 11*m*t/L indices can fail even the version that
has no restriction on degrees, once t ≥ L*(1+2^L). -/
lemma exceptional_indices (m L t : ℕ) (hm : 0 < m) (hL : 0 < L)
    (ht : L*(1+2^L) ≤ t) (s : Finset ℕ)
    (hs : ∀ k ∈ s, t ≤ k ∧ k < 2*t ∧ ∃ n : ℕ,
      (∀ G : SimpleGraph (Fin n),
        (∀ a b c, ¬ (G.Adj a b ∧ G.Adj b c ∧ G.Adj a c)) →
        ∃ I : Finset (Fin n), I.card = k ∧ ∀ i ∈ I, ∀ j ∈ I, ¬ G.Adj i j) ∧
      ∃ H : SimpleGraph (Fin (n+k/m)),
        (∀ a b c, ¬ (H.Adj a b ∧ H.Adj b c ∧ H.Adj a c)) ∧
        ¬ ∃ I : Finset (Fin (n+k/m)), I.card = k+1 ∧ ∀ i ∈ I, ∀ j ∈ I, ¬ H.Adj i j) :
    L*s.card ≤ 11*m*t := by
  obtain ⟨R,hmono,hspec,hbound⟩ := thresholds
  have hLt : L ≤ t := (Nat.le_mul_of_pos_right _ (by positivity : 0 < 1+2^L)).trans ht
  have htp : 0 < t := hL.trans_le hLt
  have hgap (k : ℕ) (hk : k ∈ s) : t ≤ (R (k+1)-R k)*m := by
    obtain ⟨htk,_,n,hG,H,htf,hbad⟩ := hs k hk
    have hl := (hspec k n).mpr hG
    have hu : ¬ R (k+1) ≤ n+k/m := fun h => hbad ((hspec _ _).mp h H htf)
    exact htk.trans ((Nat.div_lt_iff_lt_mul hm).mp (by omega : k/m < R (k+1)-R k)).le
  have hsub : s ⊆ range (2*t) := fun k hk => mem_range.mpr (hs _ hk).2.1
  have htotal : s.card*t ≤ R (2*t+1)*m := by
    have h := sum_le_sum hgap
    rw [sum_const, smul_eq_mul, ← sum_mul] at h
    refine h.trans (Nat.mul_le_mul_right _ ?_)
    apply le_trans (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _))
    rw [sum_range_tsub hmono]
    exact (Nat.sub_le _ _).trans (hmono (by omega))
  have hu : R (2*t+1)*L ≤ 11*t^2 := by
    have hsq : L ≤ t^2 := by nlinarith
    nlinarith only [hbound (2*t) L hL, Nat.mul_le_mul_right (2*t) ht, hsq]
  apply Nat.le_of_mul_le_mul_right _ htp
  nlinarith only [Nat.mul_le_mul_left L htotal, Nat.mul_le_mul_right m hu]

/-- The potential exceptions have vanishing relative density on dyadic blocks. -/
lemma almost_everywhere (m d : ℕ) (hm : 0 < m) :
    ∃ T, ∀ t : ℕ, T ≤ t → ∀ s : Finset ℕ,
    (∀ k ∈ s, t ≤ k ∧ k < 2*t ∧ ∃ n : ℕ,
      (∀ G : SimpleGraph (Fin n),
        (∀ a b c, ¬ (G.Adj a b ∧ G.Adj b c ∧ G.Adj a c)) →
        ∃ I : Finset (Fin n), I.card = k ∧ ∀ i ∈ I, ∀ j ∈ I, ¬ G.Adj i j) ∧
      ∃ H : SimpleGraph (Fin (n+k/m)),
        (∀ a b c, ¬ (H.Adj a b ∧ H.Adj b c ∧ H.Adj a c)) ∧
        ¬ ∃ I : Finset (Fin (n+k/m)), I.card = k+1 ∧ ∀ i ∈ I, ∀ j ∈ I, ¬ H.Adj i j) →
    d*s.card < t := by
  let L := 11*m*d+1
  have hp : 0 < L := Nat.succ_pos _
  refine ⟨L*(1+2^L),?_⟩
  intro t ht s hs
  have h := exceptional_indices m L t hm hp ht s hs
  have ht' : 0 < t := lt_of_lt_of_le (by positivity) ht
  by_contra! hc
  dsimp [L] at h
  have hs' := Nat.pos_of_mul_pos_left (ht'.trans_le hc)
  nlinarith only [Nat.mul_le_mul_left (11*m) hc,h,hs']

/-- In a graph of largest possible order with independence number at most k,
every independent set is disjoint from a maximum independent set. Attach one
vertex with precisely the prescribed independent neighbourhood. -/
lemma extend_disjoint {N k : ℕ} (G : SimpleGraph (Fin N))
    (ht : ∀ a b c, ¬ (G.Adj a b ∧ G.Adj b c ∧ G.Adj a c))
    (ha : ¬ ∃ I : Finset (Fin N), I.card = k+1 ∧ ∀ i ∈ I, ∀ j ∈ I, ¬ G.Adj i j)
    (hmax : ∀ H : SimpleGraph (Fin (N+1)),
      (∀ a b c, ¬ (H.Adj a b ∧ H.Adj b c ∧ H.Adj a c)) →
      ∃ I : Finset (Fin (N+1)), I.card = k+1 ∧ ∀ i ∈ I, ∀ j ∈ I, ¬ H.Adj i j)
    (A : Finset (Fin N)) (hA : ∀ i ∈ A, ∀ j ∈ A, ¬ G.Adj i j) :
    ∃ I : Finset (Fin N), I.card = k ∧ (∀ i ∈ I, ∀ j ∈ I, ¬ G.Adj i j) ∧ Disjoint I A := by
  let R : Fin (N+1) → Fin (N+1) → Prop :=
    Fin.cases (Fin.cases False (fun j => j ∈ A))
      (fun i => Fin.cases (i ∈ A) (fun j => G.Adj i j))
  let H : SimpleGraph (Fin (N+1)) := ⟨R,by
    constructor
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp [R]
    exact fun h => h.symm,by
    constructor
    intro i
    cases i using Fin.cases <;> simp [R]⟩
  have htH : ∀ a b c, ¬ (H.Adj a b ∧ H.Adj b c ∧ H.Adj a c) := by
    intro a b c
    cases a using Fin.cases <;> cases b using Fin.cases <;> cases c using Fin.cases <;>
      simp only [H,R,Fin.cases_zero,Fin.cases_succ] <;> rintro ⟨h₁,h₂,h₃⟩
    all_goals first | assumption | exact hA _ h₁ _ h₃ h₂ | exact hA _ h₁ _ h₂ h₃ |
      exact hA _ h₃ _ h₂ h₁ | exact ht _ _ _ ⟨h₁,h₂,h₃⟩
  obtain ⟨S,hs,hi⟩ := hmax H htH
  let T := univ.filter (fun i : Fin N => i.succ ∈ S)
  have hT : ∀ i ∈ T, ∀ j ∈ T, ¬ G.Adj i j := by
    intro i hi' j hj
    simpa [H,R] using hi _ (mem_filter.mp hi').2 _ (mem_filter.mp hj).2
  have he : T.map (Fin.succEmb N) = S.erase 0 := by
    ext x
    cases x using Fin.cases <;> simp [T]
  have hc : T.card = (S.erase 0).card := by rw [← he, card_map]
  have hz : 0 ∈ S := by
    by_contra h
    exact ha ⟨T,by rw [hc,erase_eq_of_notMem h,hs],hT⟩
  refine ⟨T,by rw [hc,card_erase_of_mem hz,hs]; omega,hT,disjoint_left.mpr ?_⟩
  intro i hI ha'
  exact hi 0 hz _ (mem_filter.mp hI).2 (by simpa [H,R] using ha')

/-- Every large vertex set sends t edges to some vertex outside any small
exceptional set. In particular each neighbourhood has many vertices of large
codegree with its centre. -/
lemma many_partners {N m k t : ℕ} (hm : 0 < m) (hk : 2*m ≤ k)
    (ht : 24*m^2*t * (1+2^(24*m^2*t)) ≤ k)
    (G : SimpleGraph (Fin N))
    (hf : ∀ a b c, ¬ (G.Adj a b ∧ G.Adj b c ∧ G.Adj a c))
    (ha : ¬ ∃ I : Finset (Fin N), I.card = k+1 ∧ ∀ i ∈ I, ∀ j ∈ I, ¬ G.Adj i j)
    (hd : ∀ x, k/m ≤ (univ.filter (G.Adj x)).card)
    (A B : Finset (Fin N)) (hA : k/m ≤ A.card) (hB : 2*B.card ≤ k/m) :
    ∃ w ∉ B, t ≤ (A.filter (G.Adj w)).card := by
  let L := 24*m^2*t
  let r := k/m
  let C := univ \ B
  have hr : 2 ≤ r := (Nat.le_div_iff_mul_le hm).mpr hk
  have hkr : k < 2*m*r := by
    have hh : r+1 ≤ 2*r := by omega
    calc k < m*(r+1) := Nat.lt_mul_div_succ k hm
         _ ≤ m*(2*r) := Nat.mul_le_mul_left _ hh
         _ = 2*m*r := by ring
  have hoc : N*L ≤ 3*k^2 := by
    have h : L*(1+2^L) ≤ k := ht
    nlinarith only [occupancy G hf ha L,Nat.mul_le_mul_right k h]
  have hnt : 2*(N*t) < r*r := by
    apply Nat.lt_of_mul_lt_mul_left (a := 12*m^2)
    have hksq := Nat.pow_lt_pow_left hkr (by decide : 2 ≠ 0)
    dsimp [L] at hoc
    nlinarith only [hoc,hksq]
  have hsend (u : Fin N) : r ≤ 2*(C.filter (G.Adj u)).card := by
    let D := univ.filter (G.Adj u)
    have he : C.filter (G.Adj u) = D \ B := by ext; simp [C,D]; tauto
    have hl : D.card ≤ (D \ B).card + B.card := by
      refine le_trans (card_le_card (t := (D \ B) ∪ B) ?_) (card_union_le _ _)
      intro x hx
      by_cases hb : x ∈ B
      · exact mem_union_right _ hb
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hx,hb⟩)
    have hd' : r ≤ D.card := hd u
    rw [he]
    change 2*B.card ≤ r at hB
    omega
  by_contra! h
  have hsum : r*r ≤ 2*(N*t) := by
    calc r*r ≤ A.card*r := Nat.mul_le_mul_right r hA
         _ = ∑ _u ∈ A, r := by simp
         _ ≤ ∑ u ∈ A, 2*(C.filter (G.Adj u)).card := sum_le_sum (fun u _ => hsend u)
         _ = 2*∑ w ∈ C, (A.filter (fun u => G.Adj u w)).card := by
           rw [← mul_sum,incidence A C G.Adj]
         _ ≤ 2*∑ _w ∈ C, t := by
           apply Nat.mul_le_mul_left
           apply sum_le_sum
           intro w hw
           have he : A.filter (fun u => G.Adj u w) = A.filter (G.Adj w) := by
             ext x
             simp [G.adj_comm]
           rw [he]
           exact (h w (mem_sdiff.mp hw).2).le
         _ ≤ 2*(N*t) := by
           rw [sum_const,smul_eq_mul]
           exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by simpa using card_le_univ C))
  exact hnt.not_ge hsum

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/Erdos23.erdos_23.variants.n5.R2.H2.R2.H2.R1.H1.R1.lean#L829-L888 (via LTS Wiki)
-- The single-edge augmentation argument, here for the explicit triangle predicate.
lemma saturate {N : ℕ} (G : SimpleGraph (Fin N))
    (ht : ∀ a b c, ¬ (G.Adj a b ∧ G.Adj b c ∧ G.Adj a c)) :
    ∃ H : SimpleGraph (Fin N), G ≤ H ∧
      (∀ a b c, ¬ (H.Adj a b ∧ H.Adj b c ∧ H.Adj a c)) ∧
      ∀ x y, x ≠ y → ¬ H.Adj x y → ∃ z, H.Adj x z ∧ H.Adj y z := by
  let P := fun H : SimpleGraph (Fin N) => ∀ a b c, ¬ (H.Adj a b ∧ H.Adj b c ∧ H.Adj a c)
  obtain ⟨H,hle,hmax⟩ := Finite.exists_le_maximal (a := G) (p := P) ht
  refine ⟨H,hle,hmax.prop,?_⟩
  intro x y hxy hna
  by_contra h
  let E := fun a b : Fin N => (a = x ∧ b = y) ∨ (a = y ∧ b = x)
  let T : SimpleGraph (Fin N) := ⟨fun a b => H.Adj a b ∨ E a b,by
    constructor
    rintro a b (hab|⟨ha,hb⟩|⟨ha,hb⟩)
    · exact Or.inl hab.symm
    · exact Or.inr (Or.inr ⟨hb,ha⟩)
    · exact Or.inr (Or.inl ⟨hb,ha⟩),by
    constructor
    rintro a (ha|⟨ha,hb⟩|⟨ha,hb⟩)
    · exact ha.ne rfl
    · exact hxy (ha.symm.trans hb)
    · exact hxy (hb.symm.trans ha)⟩
  have bad (z) (hx : T.Adj x z) (hy : T.Adj y z) : False := by
    have hxz := hx.ne
    have hyz := hy.ne
    have h1 : H.Adj x z := hx.resolve_right (by simp [E,hxy,Ne.symm hyz])
    have h2 : H.Adj y z := hy.resolve_right (by simp [E,Ne.symm hxy,Ne.symm hxz])
    exact h ⟨z,h1,h2⟩
  have edge (a b c) (he : E a b) (hac : T.Adj a c) (hbc : T.Adj b c) : False := by
    rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact bad _ hac hbc
    · exact bad _ hbc hac
  have good : P T := by
    intro a b c ⟨hab,hbc,hac⟩
    exact hmax.prop a b c ⟨hab.resolve_right (fun e => edge a b c e hac hbc),
      hbc.resolve_right (fun e => edge b c a e hab.symm hac.symm),
      hac.resolve_right (fun e => edge a c b e hab hbc.symm)⟩
  have ht' : H ≤ T := fun _ _ h => Or.inl h
  exact hna (hmax.le_of_ge good ht' (show T.Adj x y from Or.inr (Or.inl ⟨rfl,rfl⟩)))

/-- A witness on N vertices above the n-vertex Ramsey threshold resists
every deletion of at most N-n vertices. -/
lemma avoids {N k n : ℕ} (G : SimpleGraph (Fin N))
    (ht : ∀ a b c, ¬ (G.Adj a b ∧ G.Adj b c ∧ G.Adj a c))
    (hp : ∀ H : SimpleGraph (Fin n),
      (∀ a b c, ¬ (H.Adj a b ∧ H.Adj b c ∧ H.Adj a c)) →
      ∃ I : Finset (Fin n), I.card = k ∧ ∀ i ∈ I, ∀ j ∈ I, ¬ H.Adj i j)
    (D : Finset (Fin N)) (hd : n + D.card ≤ N) :
    ∃ I : Finset (Fin N), I.card = k ∧ (∀ i ∈ I, ∀ j ∈ I, ¬ G.Adj i j) ∧ Disjoint I D := by
  have h := card_sdiff_add_card_eq_card (subset_univ D)
  rw [card_fin] at h
  obtain ⟨I,hI,hi,hs⟩ := transfer hp G ht (univ \ D) (by omega)
  exact ⟨I,hi,hs,disjoint_left.mpr (fun _ hx => (mem_sdiff.mp (hI hx)).2)⟩

lemma degree_window {N n k r : ℕ} (hn : n+r ≤ N)
    (hp : ∀ H : SimpleGraph (Fin n),
      (∀ a b c, ¬ (H.Adj a b ∧ H.Adj b c ∧ H.Adj a c)) →
      ∃ I : Finset (Fin n), I.card = k ∧ ∀ i ∈ I, ∀ j ∈ I, ¬ H.Adj i j)
    (G : SimpleGraph (Fin N))
    (ht : ∀ a b c, ¬ (G.Adj a b ∧ G.Adj b c ∧ G.Adj a c))
    (ha : ¬ ∃ I : Finset (Fin N), I.card = k+1 ∧ ∀ i ∈ I, ∀ j ∈ I, ¬ G.Adj i j)
    (v : Fin N) :
    r ≤ (univ.filter (G.Adj v)).card ∧ (univ.filter (G.Adj v)).card ≤ k := by
  let D := univ.filter (G.Adj v)
  change r ≤ D.card ∧ D.card ≤ k
  constructor
  · by_contra! hv
    have hsize := card_insert_le v D
    obtain ⟨I,hi,hs,hdis⟩ := avoids G ht hp (insert v D) (by omega)
    have hv' : v ∉ I := fun h => disjoint_left.mp hdis h (mem_insert_self _ _)
    have hsep (x) (hx : x ∈ I) (h : G.Adj v x) : False :=
      disjoint_left.mp hdis hx (mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,h⟩))
    apply ha
    refine ⟨insert v I,by rw [card_insert_of_notMem hv',hi],?_⟩
    intro i hi j hj h
    rcases mem_insert.mp hi with hi' | hi' <;> rcases mem_insert.mp hj with hj' | hj'
    · exact h.ne (hi'.trans hj'.symm)
    · exact hsep _ hj' (hi' ▸ h)
    · exact hsep _ hi' (hj' ▸ h.symm)
    · exact hs _ hi' _ hj' h
  · by_contra! hv
    obtain ⟨I,hI,hi⟩ := exists_subset_card_eq hv
    exact ha ⟨I,hi,fun i hi j hj h =>
      ht v i j ⟨(mem_filter.mp (hI hi)).2,h,(mem_filter.mp (hI hj)).2⟩⟩

/-- Good indices occur arbitrarily late. This will start an induction. -/
lemma seed (m : ℕ) (hm : 0 < m) (K : ℕ) (R : ℕ → ℕ)
    (hspec : ∀ k n, R k ≤ n ↔ ∀ G : SimpleGraph (Fin n),
      (∀ a b c, ¬ (G.Adj a b ∧ G.Adj b c ∧ G.Adj a c)) →
      ∃ I : Finset (Fin n), I.card = k ∧ ∀ i ∈ I, ∀ j ∈ I, ¬ G.Adj i j) :
    ∃ k ≥ K, R (k+1) ≤ R k + k/m := by
  obtain ⟨T,hT⟩ := almost_everywhere m 1 hm
  let t := T+K
  by_contra! hb
  have h := hT t (by dsimp [t]; omega) (Ico t (2*t)) (by
    intro k hk
    obtain ⟨h1,h2⟩ := mem_Ico.mp hk
    refine ⟨h1,h2,R k,(hspec _ _).mp le_rfl,?_⟩
    have he := mt (hspec (k+1) (R k+k/m)).mpr (hb k (by dsimp [t] at h1; omega)).not_ge
    obtain ⟨H,hH⟩ := not_forall.mp he
    exact ⟨H,Classical.not_imp.mp hH⟩)
  rw [one_mul,Nat.card_Ico] at h
  omega

/-- The immediately preceding Ramsey threshold provides an auxiliary graph
when a large jump is the first one after a good index. -/
lemma predecessor {k m N r : ℕ} (hk : 2 ≤ k) (R : ℕ → ℕ)
    (hspec : ∀ j n, R j ≤ n ↔ ∀ G : SimpleGraph (Fin n),
      (∀ a b c, ¬ (G.Adj a b ∧ G.Adj b c ∧ G.Adj a c)) →
      ∃ I : Finset (Fin n), I.card = j ∧ ∀ i ∈ I, ∀ j ∈ I, ¬ G.Adj i j)
    (hprev : R k ≤ R (k-1)+(k-1)/m) (hN : R k+r=N) :
    ∃ a : ℕ, N ≤ a+r+(k-1)/m+1 ∧ ∃ J : SimpleGraph (Fin a),
      (∀ x y z, ¬ (J.Adj x y ∧ J.Adj y z ∧ J.Adj x z)) ∧
      ¬ ∃ I : Finset (Fin a), I.card = k-1 ∧ ∀ i ∈ I, ∀ j ∈ I, ¬ J.Adj i j := by
  have hp : 0 < R (k-1) := by
    by_contra! h
    obtain ⟨I,hI,_⟩ := (hspec _ _).mp h ⊥ (by simp)
    have hh := card_le_univ I
    rw [Fintype.card_fin] at hh
    omega
  refine ⟨R (k-1)-1,by omega,?_⟩
  have hx := mt (hspec (k-1) (R (k-1)-1)).mpr (by omega)
  obtain ⟨J,hJ⟩ := not_forall.mp hx
  exact ⟨J,Classical.not_imp.mp hJ⟩

/-- Sublinear codegree regime. Uniformly small pair intersections should
permit a small transversal of the maximum independent sets. The small
constant 1/c may depend on the desired hitting fraction 1/m. -/
def H1 : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∃ c K : ℕ, 0 < c ∧ ∀ k : ℕ, K ≤ k → ∀ N : ℕ,
    ∀ G : SimpleGraph (Fin N),
    (∀ a b d, ¬ (G.Adj a b ∧ G.Adj b d ∧ G.Adj a d)) →
    (∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z) →
    (¬ ∃ I : Finset (Fin N), I.card = k+1 ∧ ∀ i ∈ I, ∀ j ∈ I, ¬ G.Adj i j) →
    (∀ A : Finset (Fin N), (∀ i ∈ A, ∀ j ∈ A, ¬ G.Adj i j) →
      ∃ I : Finset (Fin N), I.card = k ∧ (∀ i ∈ I, ∀ j ∈ I, ¬ G.Adj i j) ∧ Disjoint I A) →
    (∀ v, k/m ≤ (univ.filter (G.Adj v)).card ∧ (univ.filter (G.Adj v)).card ≤ k) →
    (∀ t : ℕ, 24*m^2*t * (1+2^(24*m^2*t)) ≤ k →
      ∀ A B : Finset (Fin N), k/m ≤ A.card → 2*B.card ≤ k/m →
        ∃ w ∉ B, t ≤ (A.filter (G.Adj w)).card) →
    (∀ x y, x ≠ y → c*(univ.filter (fun z => G.Adj x z ∧ G.Adj y z)).card < k) →
    ∃ D : Finset (Fin N), D.card ≤ k/m ∧ ∀ I : Finset (Fin N), I.card = k →
      (∀ i ∈ I, ∀ j ∈ I, ¬ G.Adj i j) → ¬ Disjoint I D

/-- Linear codegree regime. Here one may use an auxiliary triangle-free graph
J with independence number at most k-2, and the deletion budget r may be
as large as the minimum degree. The order comparison is supplied by the
previous good gap. -/
def H2 : Prop :=
  ∀ m c : ℕ, 2 ≤ m → 0 < c → ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ N r : ℕ, k/m ≤ r →
    (∃ a : ℕ, N ≤ a+r+(k-1)/m+1 ∧ ∃ J : SimpleGraph (Fin a),
      (∀ x y z, ¬ (J.Adj x y ∧ J.Adj y z ∧ J.Adj x z)) ∧
      ¬ ∃ I : Finset (Fin a), I.card = k-1 ∧ ∀ i ∈ I, ∀ j ∈ I, ¬ J.Adj i j) →
    ∀ G : SimpleGraph (Fin N),
    (∀ a b d, ¬ (G.Adj a b ∧ G.Adj b d ∧ G.Adj a d)) →
    (∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z) →
    (¬ ∃ I : Finset (Fin N), I.card = k+1 ∧ ∀ i ∈ I, ∀ j ∈ I, ¬ G.Adj i j) →
    (∀ A : Finset (Fin N), (∀ i ∈ A, ∀ j ∈ A, ¬ G.Adj i j) →
      ∃ I : Finset (Fin N), I.card = k ∧ (∀ i ∈ I, ∀ j ∈ I, ¬ G.Adj i j) ∧ Disjoint I A) →
    (∀ v, r ≤ (univ.filter (G.Adj v)).card ∧ (univ.filter (G.Adj v)).card ≤ k) →
    (∀ t : ℕ, 24*m^2*t * (1+2^(24*m^2*t)) ≤ k →
      ∀ A B : Finset (Fin N), k/m ≤ A.card → 2*B.card ≤ k/m →
        ∃ w ∉ B, t ≤ (A.filter (G.Adj w)).card) →
    (∃ x y, x ≠ y ∧ k ≤ c*(univ.filter (fun z => G.Adj x z ∧ G.Adj y z)).card) →
    ∃ D : Finset (Fin N), D.card ≤ r ∧ ∀ I : Finset (Fin N), I.card = k →
      (∀ i ∈ I, ∀ j ∈ I, ¬ G.Adj i j) → ¬ Disjoint I D

/-- In fact the two transversal claims imply the unrestricted gap estimate. -/
theorem gap_bound (h₁ : H1) (h₂ : H2) (m : ℕ) (hm : 2 ≤ m) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ n : ℕ,
      (∀ G : SimpleGraph (Fin n),
        (∀ a b c, ¬ (G.Adj a b ∧ G.Adj b c ∧ G.Adj a c)) →
        ∃ I : Finset (Fin n), I.card = k ∧ ∀ i ∈ I, ∀ j ∈ I, ¬ G.Adj i j) →
      ∀ H : SimpleGraph (Fin (n+k/m)),
        (∀ a b c, ¬ (H.Adj a b ∧ H.Adj b c ∧ H.Adj a c)) →
        ∃ I : Finset (Fin (n+k/m)), I.card = k+1 ∧ ∀ i ∈ I, ∀ j ∈ I, ¬ H.Adj i j := by
  obtain ⟨c,K₁,hc,hsmall⟩ := h₁ m hm
  obtain ⟨K₂,hlarge⟩ := h₂ m c hm hc
  obtain ⟨R,_,hspec,_⟩ := thresholds
  obtain ⟨K,hK,hgood⟩ := seed m (by omega) (K₁+K₂+2*m) R hspec
  have step (k : ℕ) (hk : K ≤ k) (hprev : R k ≤ R (k-1)+(k-1)/m) :
      R (k+1) ≤ R k + k/m := by
    by_contra! hb
    have hdiv := Nat.zero_le (k/m)
    let N := R (k+1)-1
    let r := N - R k
    have hn : R k+r=N := by dsimp [r,N]; omega
    have hr : k/m ≤ r := by dsimp [r,N]; omega
    have hm' : 0 < m := by omega
    have hmax : R (k+1) ≤ N+1 := by dsimp [N]; omega
    have hx := mt (hspec (k+1) N).mpr (by dsimp [N]; omega)
    obtain ⟨F,hF'⟩ := not_forall.mp hx
    obtain ⟨hF,haF⟩ := Classical.not_imp.mp hF'
    obtain ⟨G,hle,ht,hsat⟩ := saturate F hF
    have ha : ¬ ∃ I : Finset (Fin N), I.card = k+1 ∧ ∀ i ∈ I, ∀ j ∈ I, ¬ G.Adj i j := by
      rintro ⟨I,hi,hs⟩
      exact haF ⟨I,hi,fun i hi j hj h => hs i hi j hj (hle h)⟩
    have hext := extend_disjoint G ht ha ((hspec _ _).mp hmax)
    have hp := (hspec k (R k)).mp le_rfl
    have hd := degree_window hn.le hp G ht ha
    have hd' (v) := And.intro (hr.trans (hd v).1) (hd v).2
    have hmix (t : ℕ) (h : 24*m^2*t * (1+2^(24*m^2*t)) ≤ k) :=
      many_partners hm' (by omega : 2*m ≤ k) h G ht ha (fun v => (hd' v).1)
    have hhit : ∃ D : Finset (Fin N), D.card ≤ r ∧ ∀ I : Finset (Fin N), I.card = k →
        (∀ i ∈ I, ∀ j ∈ I, ¬ G.Adj i j) → ¬ Disjoint I D := by
      by_cases h : ∃ x y, x ≠ y ∧ k ≤ c*(univ.filter (fun z => G.Adj x z ∧ G.Adj y z)).card
      · have hJ := predecessor (by omega : 2 ≤ k) R hspec hprev hn
        exact hlarge k (by omega) N r hr hJ G ht hsat ha hext hd hmix h
      · push Not at h
        obtain ⟨D,hD,hI⟩ := hsmall k (by omega) N G ht hsat ha hext hd' hmix h
        exact ⟨D,hD.trans hr,hI⟩
    obtain ⟨D,hD,hI⟩ := hhit
    obtain ⟨I,hi,hs,hdis⟩ := avoids G ht hp D (by omega)
    exact hI I hi hs hdis
  have all_good (k : ℕ) (hk : K ≤ k) : R (k+1) ≤ R k+k/m := by
    induction k, hk using Nat.le_induction with
    | base => exact hgood
    | succ k hk ih => exact step (k+1) (by omega) (by simpa using ih)
  refine ⟨K,?_⟩
  intro k hk n hp
  exact (hspec _ _).mp ((all_good k hk).trans (Nat.add_le_add_right ((hspec _ _).mpr hp) _))

theorem main : H1 → H2 → OMA.R_Erdos544_erdos_544_parts_ii_R1_H2_R1.H2 := by
  intro h₁ h₂ m hm
  obtain ⟨K,hK⟩ := gap_bound h₁ h₂ m hm
  exact ⟨K,fun k hk n hp H ht _ => hK k hk n hp H ht⟩

end OMA.R_Erdos544_erdos_544_parts_ii_R1_H2_R1_H2_R1
