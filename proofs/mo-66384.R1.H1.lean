import OMAReductions.R_mo_66384_R1

-- Step mo-66384.R1.H1: the lemma nine_edges below is taken verbatim from the merged parent proof
-- proofs/mo-66384.lean (credit: @Oceanswave, as stated in its header); unused parts dropped.

/-!
# Minimum-edge diameter-two graphs

Credit: @Oceanswave

Binary edge encodings exhaust all finite graphs. A primitive-recursive
test recognizes feasible codes and compares their degree sums, giving a
computable minimum finder for every order and degree bound. Explicit
graphs realize all thirteen tabulated counts. Radius-two neighborhood
covers, handshaking, and a degree second-moment bound certify optimality
at ten orders. Intersecting pairs of neighbors force the nine-vertex
lower bound. Incidence counts between the degree-three and degree-four
vertices and the structure of their radius-two neighborhoods give the
remaining bounds at orders twelve and thirteen.
-/
namespace DiameterTwoMinimum
open OMA.S_mo_66384
open Finset
lemma degree_ncard {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (u : Fin n) :
    (G.neighborSet u).ncard = G.degree u := by
  rw [Set.ncard_eq_toFinset_card']
  rfl

lemma edge_double {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ∑ u, G.degree u = 2 * G.edgeSet.ncard := by
  rw [Set.ncard_eq_toFinset_card']
  exact G.sum_degrees_eq_twice_card_edges

lemma ball_bound {n D : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (h : qualifies D G) (v : Fin n) :
    n ≤ (∑ w ∈ G.neighborFinset v, G.degree w) + 1 := by
  let block (w : Fin n) := insert w ((G.neighborFinset w).erase v)
  let cover := (G.neighborFinset v).biUnion block
  have hall : univ ⊆ insert v cover := by
    intro x _
    by_cases hx : x = v
    · simp [hx]
    apply mem_insert_of_mem
    apply mem_biUnion.mpr
    rcases h.2.1 v x with he | he | ⟨w,hw,hwx⟩
    · exact (hx he.symm).elim
    · exact ⟨x, (G.mem_neighborFinset _ _).mpr he, mem_insert_self _ _⟩
    · exact ⟨w, (G.mem_neighborFinset _ _).mpr hw, mem_insert_of_mem <|
        mem_erase.mpr ⟨hx, (G.mem_neighborFinset _ _).mpr hwx⟩⟩
  have hb (w : Fin n) (hw : w ∈ G.neighborFinset v) : (block w).card ≤ G.degree w := by
    have hv : v ∈ G.neighborFinset w := (G.mem_neighborFinset _ _).mpr
      ((G.mem_neighborFinset _ _).mp hw).symm
    have := card_insert_le w ((G.neighborFinset w).erase v)
    have := Finset.card_erase_add_one hv
    change (insert w ((G.neighborFinset w).erase v)).card ≤ (G.neighborFinset w).card
    omega
  calc
    n = (univ : Finset (Fin n)).card := by simp
    _ ≤ (insert v cover).card := card_le_card hall
    _ ≤ cover.card + 1 := card_insert_le _ _
    _ ≤ (∑ w ∈ G.neighborFinset v, (block w).card) + 1 :=
      Nat.add_le_add_right card_biUnion_le 1
    _ ≤ _ := Nat.add_le_add_right (sum_le_sum hb) 1

lemma local_lower {n D : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (h : qualifies D G) (v : Fin n) : n ≤ G.degree v * D + 1 := by
  apply (ball_bound h v).trans
  apply Nat.add_le_add_right
  calc
    _ ≤ ∑ _w ∈ G.neighborFinset v, D := sum_le_sum fun w _ => by
      simpa only [degree_ncard] using h.1 w
    _ = _ := by simp only [sum_const, nsmul_eq_mul, Nat.cast_id, SimpleGraph.card_neighborFinset_eq_degree]

lemma uniform_edges {n D k : ℕ} {G : SimpleGraph (Fin n)} (h : qualifies D G)
    (hk : ∀ d : ℕ, n ≤ d * D + 1 → k ≤ d) : n*k ≤ 2*G.edgeSet.ncard := by
  classical
  rw [← edge_double]
  calc
    _ = ∑ _v : Fin n, k := by simp
    _ ≤ _ := sum_le_sum fun v _ => hk _ (local_lower h v)

lemma connected_edges {n D : ℕ} {G : SimpleGraph (Fin n)} (h : qualifies D G) :
    n ≤ G.edgeSet.ncard + 1 := by
  obtain ⟨v, _, _⟩ := h.2.2
  have hc : G.Connected := by
    apply (G.connected_iff_exists_forall_reachable).mpr
    refine ⟨v, fun w => ?_⟩
    rcases h.2.1 v w with rfl | hu | ⟨x,hx,hw⟩
    · exact SimpleGraph.Reachable.refl _
    · exact hu.reachable
    · exact hx.reachable.trans hw.reachable
  simpa [Set.ncard_eq_toFinset_card',Set.toFinset_card, Nat.card_eq_fintype_card] using
    hc.card_vert_le_card_edgeSet_add_one
lemma second_moment {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ∑ v, ∑ w ∈ G.neighborFinset v, G.degree w = ∑ w, G.degree w * G.degree w := by
  have hs (v) : G.neighborFinset v = univ.filter (G.Adj v) := by ext x; simp
  simp_rw [hs, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  simp_rw [show ∀ v, G.Adj v w ↔ G.Adj w v from fun v => G.adj_comm v w]
  rw [← sum_filter, ← hs]
  simp

lemma secant_sum {n D l : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (h : qualifies D G) (hl : ∀ d : ℕ, n ≤ d*D+1 → l ≤ d) :
    (∑ v, G.degree v * G.degree v) + n*(D*l) ≤ (D+l)*(2*G.edgeSet.ncard) := by
  have hquad (v : Fin n) : G.degree v * G.degree v + D*l ≤ (D+l)*G.degree v := by
    have hd : G.degree v ≤ D := by simpa only [degree_ncard] using h.1 v
    have hlow := hl _ (local_lower h v)
    nlinarith [Nat.sub_add_cancel hd, Nat.sub_add_cancel hlow,
      Nat.zero_le ((D-G.degree v)*(G.degree v-l))]
  have hbound := sum_le_sum (s := (univ : Finset (Fin n))) (fun v _ => hquad v)
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,
    ← mul_sum, edge_double] at hbound
  exact hbound

lemma degree_inequality {n D l : ℕ} {G : SimpleGraph (Fin n)} (h : qualifies D G)
    (hl : ∀ d : ℕ, n ≤ d*D+1 → l ≤ d) :
    n*(n-1) + n*(D*l) ≤ (D+l)*(2*G.edgeSet.ncard) := by
  classical
  have hfirst (v : Fin n) : n-1 ≤ ∑ w ∈ G.neighborFinset v, G.degree w := by
    have := ball_bound h v
    omega
  have hsum := sum_le_sum (s := (univ : Finset (Fin n))) (fun v _ => hfirst v)
  rw [second_moment] at hsum
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at hsum
  exact (Nat.add_le_add_right hsum _).trans (secant_sum h hl)

lemma eight_edges {G : SimpleGraph (Fin 8)} (h : qualifies 4 G) : 11 ≤ G.edgeSet.ncard := by
  classical
  by_cases high : ∃ v, G.degree v = 4
  · obtain ⟨v,hv⟩ := high
    have low (w : Fin 8) : 2 ≤ G.degree w := by have := local_lower h w; omega
    have strict : 7 < ∑ w ∈ G.neighborFinset v, G.degree w := by
      have hh := sum_le_sum (s := G.neighborFinset v) (fun w _ => low w)
      simp only [sum_const,nsmul_eq_mul,SimpleGraph.card_neighborFinset_eq_degree,hv] at hh
      omega
    have hsum := sum_lt_sum (s := (univ : Finset (Fin 8)))
      (f := fun _ => 7) (g := fun u => ∑ w ∈ G.neighborFinset u, G.degree w)
      (fun x _ => by have := ball_bound h x; omega) ⟨v,mem_univ _,strict⟩
    rw [second_moment] at hsum
    norm_num at hsum
    have hh := secant_sum (l := 2) h (by omega)
    omega
  · have h' : qualifies 3 G := by
      refine ⟨fun v => ?_,h.2⟩
      rw [degree_ncard]
      have hD := h.1 v
      rw [degree_ncard] at hD
      have hh : G.degree v ≠ 4 := fun he => high ⟨v,he⟩
      omega
    have hh := uniform_edges (k := 3) h' (by omega)
    omega
lemma intersecting_pairs {α : Type*} [DecidableEq α] (H : Finset α) (F : Finset (Finset α))
    (hs : ∀ s ∈ F, s ⊆ H) (hsize : ∀ s ∈ F, s.card = 2)
    (hinter : ∀ s ∈ F, ∀ t ∈ F, ∃ a ∈ s, a ∈ t) : F.card ≤ H.card := by
  classical
  by_cases small : H.card < 4
  · have hc : F.card ≤ H.card.choose 2 := by
      rw [← card_powersetCard]
      exact card_le_card fun s h => mem_powersetCard.mpr ⟨hs s h,hsize s h⟩
    have bound (k : ℕ) (hk : k < 4) : k.choose 2 ≤ k := by interval_cases k <;> decide
    exact hc.trans (bound _ small)
  let e := H.equivFin.symm
  let key (s : Finset α) := univ.filter (fun i : Fin H.card => (e i).val ∈ s)
  have readKey (s : Finset α) (a : H) : e.symm a ∈ key s ↔ a.val ∈ s := by simp [key]
  have hcard (s : Finset α) (hs' : s ⊆ H) : (key s).card = s.card := by
    apply card_bij (fun i _ => (e i).val)
    · intro i hi
      exact (mem_filter.mp hi).2
    · intro i _ j _ he
      exact e.injective (Subtype.ext he)
    · intro a ha
      exact ⟨e.symm ⟨a,hs' ha⟩, (readKey s _).mpr ha, by simp⟩
  let A := F.image key
  have hinj : Set.InjOn key (F : Set (Finset α)) := by
    intro s hs' t ht' he
    ext a
    by_cases ha : a ∈ H
    · let v : H := ⟨a,ha⟩
      exact (readKey s v).symm.trans (he ▸ readKey t v)
    · exact iff_of_false (fun h => ha (hs s hs' h)) (fun h => ha (hs t ht' h))
  have sized : (A : Set (Finset (Fin H.card))).Sized 2 := by
    intro s h
    obtain ⟨t,ht,rfl⟩ := mem_image.mp h
    exact (hcard t (hs t ht)).trans (hsize t ht)
  have inter : (A : Set (Finset (Fin H.card))).Intersecting := by
    intro s hs' t ht'
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hs'
    obtain ⟨d,hd,rfl⟩ := mem_image.mp ht'
    obtain ⟨a,hab,had⟩ := hinter b hb d hd
    let v : H := ⟨a,hs b hb hab⟩
    exact not_disjoint_iff_nonempty_inter.mpr ⟨e.symm v,
      mem_inter.mpr ⟨(readKey b v).mpr hab,(readKey d v).mpr had⟩⟩
  have hh := Finset.erdos_ko_rado inter sized (by omega)
  change (F.image key).card ≤ _ at hh
  rw [card_image_of_injOn hinj] at hh
  simpa using hh.trans (show (H.card-1).choose (2-1) ≤ H.card by simp)

lemma low_pair {G : SimpleGraph (Fin 9)} [DecidableRel G.Adj]
    (h : qualifies 4 G) {v : Fin 9} (hv : G.degree v = 2) :
    (∀ a ∈ G.neighborFinset v, G.degree a = 4) ∧
    ∀ w : Fin 9, G.neighborFinset w = G.neighborFinset v → w = v := by
  obtain ⟨a,b,hab,he⟩ := card_eq_two.mp (show (G.neighborFinset v).card = 2 from hv)
  let A := insert a (G.neighborFinset a)
  let B := insert b (G.neighborFinset b)
  have habv (x : Fin 9) : G.Adj v x ↔ x=a ∨ x=b := by
    rw [← G.mem_neighborFinset,he]; simp
  have av : G.Adj a v := ((habv a).mpr (Or.inl rfl)).symm
  have bv : G.Adj b v := ((habv b).mpr (Or.inr rfl)).symm
  have hvI : v ∈ A ∩ B := mem_inter.mpr ⟨mem_insert_of_mem ((G.mem_neighborFinset ..).mpr av),
    mem_insert_of_mem ((G.mem_neighborFinset ..).mpr bv)⟩
  have cover : univ ⊆ A ∪ B := by
    intro x _
    rcases h.2.1 v x with rfl | hx | ⟨y,hy,hyx⟩
    · exact mem_union_left _ (mem_inter.mp hvI).1
    · rcases (habv x).mp hx with rfl|rfl
      · exact mem_union_left _ (mem_insert_self ..)
      · exact mem_union_right _ (mem_insert_self ..)
    · rcases (habv y).mp hy with rfl|rfl
      · exact mem_union_left _ (mem_insert_of_mem ((G.mem_neighborFinset ..).mpr hyx))
      · exact mem_union_right _ (mem_insert_of_mem ((G.mem_neighborFinset ..).mpr hyx))
  have ca : A.card ≤ G.degree a+1 := card_insert_le ..
  have cb : B.card ≤ G.degree b+1 := card_insert_le ..
  have da : G.degree a ≤ 4 := by simpa only [degree_ncard] using h.1 a
  have db : G.degree b ≤ 4 := by simpa only [degree_ncard] using h.1 b
  have full : 9 ≤ (A ∪ B).card := by simpa using card_le_card cover
  have pos : 0 < (A ∩ B).card := card_pos.mpr ⟨v,hvI⟩
  have add := card_union_add_card_inter A B
  constructor
  · intro x hx
    rw [he] at hx
    rcases (by simpa using hx : x=a ∨ x=b) with rfl|rfl <;> omega
  · intro w hw
    have aw : G.Adj a w := ((G.mem_neighborFinset w a).mp (by simp [hw,he])).symm
    have bw : G.Adj b w := ((G.mem_neighborFinset w b).mp (by simp [hw,he])).symm
    exact card_le_one.mp (by omega : (A ∩ B).card ≤ 1) w
      (mem_inter.mpr ⟨mem_insert_of_mem ((G.mem_neighborFinset ..).mpr aw),
        mem_insert_of_mem ((G.mem_neighborFinset ..).mpr bw)⟩) v hvI

theorem nine_edges {G : SimpleGraph (Fin 9)} (h : qualifies 4 G) : 14 ≤ G.edgeSet.ncard := by
  classical
  let L := univ.filter (fun v => G.degree v = 2)
  let H := univ.filter (fun v => G.degree v = 4)
  let F := L.image (fun v => G.neighborFinset v)
  have degL (v : Fin 9) (hv : v ∈ L) : G.degree v = 2 := (mem_filter.mp hv).2
  have finj : Set.InjOn (fun v => G.neighborFinset v) (L : Set (Fin 9)) := by
    intro u _ v hv he
    exact (low_pair h (degL v hv)).2 u he
  have hs : ∀ s ∈ F, s ⊆ H := by
    intro s hh
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hh
    intro w hw
    exact mem_filter.mpr ⟨mem_univ _,(low_pair h (degL v hv)).1 w hw⟩
  have hsize : ∀ s ∈ F, s.card = 2 := by
    intro s hh
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hh
    exact degL v hv
  have inter : ∀ s ∈ F, ∀ t ∈ F, ∃ a ∈ s, a ∈ t := by
    intro s hs' t ht'
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hs'
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ht'
    rcases h.2.1 u v with rfl | ha | ⟨w,hw,hw'⟩
    · have hp : 0 < (G.neighborFinset u).card := by rw [G.card_neighborFinset_eq_degree,degL u hu]; decide
      obtain ⟨w,hw⟩ := card_pos.mp hp
      exact ⟨w,hw,hw⟩
    · have dh := (low_pair h (degL u hu)).1 v ((G.mem_neighborFinset ..).mpr ha)
      have dl := degL v hv
      omega
    · exact ⟨w,(G.mem_neighborFinset ..).mpr hw,(G.mem_neighborFinset ..).mpr hw'.symm⟩
  have hh := intersecting_pairs H F hs hsize inter
  change (L.image (fun v => G.neighborFinset v)).card ≤ H.card at hh
  rw [card_image_of_injOn finj] at hh
  have degrees (v : Fin 9) : G.degree v + (if G.degree v = 2 then 1 else 0) =
      3 + (if G.degree v = 4 then 1 else 0) := by
    have hd := local_lower h v
    have hD := h.1 v
    rw [degree_ncard] at hD
    split_ifs <;> omega
  have count := sum_congr (s₁ := (univ : Finset (Fin 9))) rfl (fun v _ => degrees v)
  simp only [sum_add_distrib, ← card_filter,edge_double,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at count
  change 2*G.edgeSet.ncard + L.card = 9*3+H.card at count
  omega


end DiameterTwoMinimum

theorem OMA.solution : OMA.R_mo_66384_R1.H1 :=
  fun _ h => DiameterTwoMinimum.nine_edges h
