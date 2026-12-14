import OMAReductions.R_mo_66384_R1

-- Step mo-66384.R1.H3: the lemma thirteen_edges below is taken verbatim from the merged parent proof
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

lemma saturated {G : SimpleGraph (Fin 13)} [DecidableRel G.Adj]
    (h : qualifies 4 G) {v : Fin 13} (hv : G.degree v = 3) :
    (∀ a, G.Adj v a → G.degree a = 4) ∧
    ∀ a b x, G.Adj v a → G.Adj v b → x ≠ v →
      (x=a ∨ G.Adj a x) → (x=b ∨ G.Adj b x) → a=b := by
  let step (a : Fin 13) := insert a ((G.neighborFinset a).erase v)
  let P : Finset (Σ _a : Fin 13, Fin 13) := (G.neighborFinset v).sigma step
  let last := fun p : (Σ _a : Fin 13, Fin 13) => p.2
  have hdeg (a : Fin 13) : G.degree a ≤ 4 := by simpa only [degree_ncard] using h.1 a
  have bound : (∑ a ∈ G.neighborFinset v, G.degree a) ≤ 12 := calc
    _ ≤ ∑ _a ∈ G.neighborFinset v, 4 := sum_le_sum fun a _ => hdeg a
    _ = 12 := by simp [hv]
  have hP : P.card ≤ 12 := by
    rw [show P.card = ∑ a ∈ G.neighborFinset v, (step a).card from card_sigma ..]
    apply le_trans (sum_le_sum ?_) bound
    intro a ha
    have av := (G.mem_neighborFinset a v).mpr ((G.mem_neighborFinset v a).mp ha).symm
    exact (card_insert_le _ _).trans_eq (card_erase_add_one av)
  have visit {x a : Fin 13} (va : G.Adj v a) (hx : x ≠ v) (ha : x=a ∨ G.Adj a x) :
      (⟨a,x⟩ : Σ _a : Fin 13, Fin 13) ∈ P := by
    refine mem_sigma.mpr ⟨(G.mem_neighborFinset ..).mpr va,?_⟩
    rcases ha with rfl|ha
    · exact mem_insert_self ..
    · exact mem_insert_of_mem (mem_erase.mpr ⟨hx,(G.mem_neighborFinset ..).mpr ha⟩)
  have cover : (univ.erase v) ⊆ P.image last := by
    intro x hx
    have ne := (mem_erase.mp hx).1
    rcases h.2.1 v x with he | ha | ⟨w,hw,hwx⟩
    · exact (ne he.symm).elim
    · exact mem_image.mpr ⟨⟨x,x⟩,visit ha ne (Or.inl rfl),rfl⟩
    · exact mem_image.mpr ⟨⟨w,x⟩,visit hw ne (Or.inr hwx),rfl⟩
  have lower : 12 ≤ (P.image last).card := by simpa using card_le_card cover
  have inj : Set.InjOn last (P : Set (Σ _a : Fin 13, Fin 13)) :=
    injOn_of_card_image_eq (le_antisymm card_image_le (by omega))
  constructor
  · intro a ha
    by_contra he
    have less : G.degree a < 4 := lt_of_le_of_ne (hdeg a) he
    have hs := sum_lt_sum (s := G.neighborFinset v) (g := fun _ => 4)
      (fun w _ => hdeg w) ⟨a,(G.mem_neighborFinset ..).mpr ha,less⟩
    simp only [sum_const,nsmul_eq_mul,SimpleGraph.card_neighborFinset_eq_degree,hv,Nat.cast_id] at hs
    have hh := ball_bound h v
    omega
  · intro a b x ha hb hx hax hbx
    exact congrArg Sigma.fst (inj (visit ha hx hax) (visit hb hx hbx) rfl)

lemma incidence {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S T : Finset (Fin n)) :
    (∑ x ∈ S, ((G.neighborFinset x) ∩ T).card) =
      ∑ y ∈ T, ((G.neighborFinset y) ∩ S).card := by
  have each (x : Fin n) (U : Finset (Fin n)) :
      ((G.neighborFinset x) ∩ U).card = ∑ y ∈ U, if G.Adj x y then 1 else 0 := by
    rw [← card_filter]
    congr 1
    ext y
    simp [and_comm]
  simp_rw [each]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by simp only [G.adj_comm x y]

lemma neighbor_budget {G : SimpleGraph (Fin 13)} [DecidableRel G.Adj] (h : qualifies 4 G)
    (H L : Finset (Fin 13)) (high : ∀ v, v ∈ H ↔ G.degree v = 4)
    (low : ∀ v, v ∈ L ↔ G.degree v = 3) (u : Fin 13) (hu : u ∈ H) :
    4 + ((G.neighborFinset u) ∩ L).card ≤ H.card - 1 := by
  classical
  let N := G.neighborFinset u
  let B (w : Fin 13) := if w ∈ H then {w} else (G.neighborFinset w).erase u
  have low_of_not {w : Fin 13} (hw : w ∉ H) : G.degree w = 3 := by
    have b := local_lower h w
    have d := h.1 w
    rw [degree_ncard] at d
    have ne := mt (high w).mpr hw
    omega
  have same {w z x : Fin 13} (hw : w ∈ N) (hz : z ∈ N) (wx : x ∈ B w) (zx : x ∈ B z) :
      w=z := by
    have uw := (G.mem_neighborFinset ..).mp hw
    have uz := (G.mem_neighborFinset ..).mp hz
    by_cases wh : w ∈ H <;> by_cases zh : z ∈ H
    · simpa [B,wh,zh] using (show x=w from by simpa [B,wh] using wx).symm.trans
        (show x=z from by simpa [B,zh] using zx)
    · have r : x=w := by simpa [B,wh] using wx
      subst x
      have wz := mem_erase.mp (show w ∈ (G.neighborFinset z).erase u by simpa [B,zh] using zx)
      have zw := (G.mem_neighborFinset ..).mp wz.2
      have eq := (saturated h (low_of_not zh)).2 u w w uz.symm zw zw.ne.symm (Or.inr uw) (Or.inl rfl)
      exact (wz.1 eq.symm).elim
    · have r : x=z := by simpa [B,zh] using zx
      subst x
      have zmem := mem_erase.mp (show z ∈ (G.neighborFinset w).erase u by simpa [B,wh] using wx)
      have wz := (G.mem_neighborFinset ..).mp zmem.2
      have eq := (saturated h (low_of_not wh)).2 u z z uw.symm wz wz.ne.symm (Or.inr uz) (Or.inl rfl)
      exact (zmem.1 eq.symm).elim
    · have xw := mem_erase.mp (show x ∈ (G.neighborFinset w).erase u by simpa [B,wh] using wx)
      have xz := mem_erase.mp (show x ∈ (G.neighborFinset z).erase u by simpa [B,zh] using zx)
      have aw := (G.mem_neighborFinset ..).mp xw.2
      have az := (G.mem_neighborFinset ..).mp xz.2
      by_contra ne
      have eq := (saturated h (low_of_not wh)).2 u x z uw.symm aw (Ne.symm ne) (Or.inr uz) (Or.inr az.symm)
      exact xw.1 eq.symm
  have dis : (N : Set (Fin 13)).PairwiseDisjoint B := by
    intro w hw z hz ne
    exact disjoint_left.mpr fun _ h1 h2 => ne (same hw hz h1 h2)
  have contained : N.biUnion B ⊆ H.erase u := by
    intro x hx
    obtain ⟨w,hw,wx⟩ := mem_biUnion.mp hx
    by_cases wh : w ∈ H
    · have eq : x=w := by simpa [B,wh] using wx
      subst x
      exact mem_erase.mpr ⟨((G.mem_neighborFinset ..).mp hw).ne.symm,wh⟩
    · have xm := mem_erase.mp (show x ∈ (G.neighborFinset w).erase u by simpa [B,wh] using wx)
      exact mem_erase.mpr ⟨xm.1,(high x).mpr ((saturated h (low_of_not wh)).1 x
        ((G.mem_neighborFinset ..).mp xm.2))⟩
  have cb (w : Fin 13) (hw : w ∈ N) : (B w).card = 1 + (if w ∈ L then 1 else 0) := by
    by_cases wh : w ∈ H
    · have hd := (high w).mp wh
      have wl : w ∉ L := fun a => by have := (low w).mp a; omega
      simp [B,wh,wl]
    · have hd := low_of_not wh
      have wl := (low w).mpr hd
      have uw := (G.mem_neighborFinset w u).mpr ((G.mem_neighborFinset ..).mp hw).symm
      simp [B,wh,wl,card_erase_of_mem uw,hd]
  have cnt := card_le_card contained
  rw [card_biUnion dis,sum_congr rfl cb,sum_add_distrib,← card_filter,card_erase_of_mem hu] at cnt
  have hn : N.card = 4 := (high u).mp hu
  simpa only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,hn,filter_mem_eq_inter] using cnt

theorem thirteen_edges {G : SimpleGraph (Fin 13)} (h : qualifies 4 G) : 24 ≤ G.edgeSet.ncard := by
  classical
  let L := univ.filter (fun v => G.degree v = 3)
  let H := univ.filter (fun v => G.degree v = 4)
  have high (v : Fin 13) : v ∈ H ↔ G.degree v = 4 := by simp [H]
  have low (v : Fin 13) : v ∈ L ↔ G.degree v = 3 := by simp [L]
  have types (v : Fin 13) : G.degree v = 3 ∨ G.degree v = 4 := by
    have b := local_lower h v
    have d := h.1 v
    rw [degree_ncard] at d
    omega
  have population (v : Fin 13) :
      (if G.degree v = 3 then 1 else 0) + (if G.degree v = 4 then 1 else 0) = 1 := by
    rcases types v with hv|hv <;> simp [hv]
  have degree (v : Fin 13) : G.degree v = 3 + (if G.degree v = 4 then 1 else 0) := by
    rcases types v with hv|hv <;> simp [hv]
  have pop := sum_congr (s₁ := (univ : Finset (Fin 13))) rfl (fun v _ => population v)
  have deg := sum_congr (s₁ := (univ : Finset (Fin 13))) rfl (fun v _ => degree v)
  simp only [sum_add_distrib,← card_filter,edge_double,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,mul_one] at pop deg
  change L.card + H.card = 13 at pop
  change 2*G.edgeSet.ncard = 13*3 + H.card at deg
  by_contra few
  have hsmall : H.card ≤ 7 := by omega
  have noLL (v : Fin 13) (hv : v ∈ L) : ((G.neighborFinset v) ∩ H).card = 3 := by
    have sub : G.neighborFinset v ⊆ H := fun w hw => (high _).mpr
      ((saturated h ((low v).mp hv)).1 w ((G.mem_neighborFinset ..).mp hw))
    rw [inter_eq_left.mpr sub,G.card_neighborFinset_eq_degree]
    exact (low v).mp hv
  have inc := incidence G L H
  rw [sum_const_nat noLL] at inc
  have cap := sum_le_sum (s := H) (f := fun u => ((G.neighborFinset u) ∩ L).card) (g := fun _ => 2) (fun u hu => by
    have := neighbor_budget h H L high low u hu
    omega)
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id] at cap
  omega


end DiameterTwoMinimum

theorem OMA.solution : OMA.R_mo_66384_R1.H3 :=
  fun _ h => DiameterTwoMinimum.thirteen_edges h
