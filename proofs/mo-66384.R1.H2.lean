import OMAReductions.R_mo_66384_R1

-- Step mo-66384.R1.H2: projection of the merged root proof proofs/mo-66384.lean,
-- copied verbatim below (credit to its authors as stated in its header), with its final
-- theorem renamed from OMA.solution to OMA.rootSolution_mo_66384.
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
lemma witness_checks (i : Fin 13) :
  let witnesses : List ℕ := [6,
    2184,
    898,
    232458,
    2207646754356,
    4027589830,
    4534394578716968,
    604463846767212318040588,
    649037262087697175391907959964944,
    2722258935377416670254224229219022752128,
    45677501352911121840887639025145968785348757656,
    93536105224744533498126534191363106075380298091532,
    12554395038562065526973374415905940146349477373008197339216]
  let n := i.val+3
  let c := witnesses[i.val]!
  let adj := fun u v : Fin n => u ≠ v ∧ ((u<v ∧ c.testBit (u.val*n+v.val) = true) ∨
    (v<u ∧ c.testBit (v.val*n+u.val) = true))
  let deg := fun u : Fin n => (univ.filter (adj u)).card
  (∀ u, deg u ≤ 4) ∧ (∀ u v, u=v ∨ adj u v ∨ ∃ w, adj u w ∧ adj w v) ∧
  (∃ u v, u ≠ v ∧ ¬ adj u v) ∧ (∑ u, deg u) = 2*degreeFourTable[i.val]! := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
lemma table_upper (i : Fin 13) : ∃ c, qualifies 4 (graphOfCode (i.val+3) c) ∧
    (graphOfCode (i.val+3) c).edgeSet.ncard = degreeFourTable[i.val]! := by
  let adjDec (n c : ℕ) : DecidableRel (graphOfCode n c).Adj := by
    unfold graphOfCode
    infer_instance

  let codeDeg (n c : ℕ) (u : Fin n) : ℕ :=
    (univ.filter fun w => (graphOfCode n c).Adj u w).card

  have deg_eq {n c : ℕ} (u : Fin n) : (graphOfCode n c).degree u = codeDeg n c u := by
    unfold codeDeg SimpleGraph.degree
    congr 1
    ext w
    simp

  let cert (n c e : ℕ) : Prop :=
    (∀ u, codeDeg n c u ≤ 4) ∧
    (∀ u v, u = v ∨ (graphOfCode n c).Adj u v ∨ ∃ w,
      (graphOfCode n c).Adj u w ∧ (graphOfCode n c).Adj w v) ∧
    (∃ u v, u ≠ v ∧ ¬(graphOfCode n c).Adj u v) ∧
    (∑ u, codeDeg n c u) = 2*e

  let certDec (n c e : ℕ) : Decidable (cert n c e) := by unfold cert; infer_instance

  have certify {n c e : ℕ} (h : cert n c e) :
      qualifies 4 (graphOfCode n c) ∧ (graphOfCode n c).edgeSet.ncard = e := by
    obtain ⟨hd,hr,hp,hs⟩ := h
    refine ⟨⟨fun u => ?_, hr, hp⟩, ?_⟩
    · simpa only [degree_ncard,deg_eq] using hd u
    · have hh := edge_double (graphOfCode n c)
      simp only [deg_eq] at hh
      omega

  let witnesses : List ℕ := [6,
    2184,
    898,
    232458,
    2207646754356,
    4027589830,
    4534394578716968,
    604463846767212318040588,
    649037262087697175391907959964944,
    2722258935377416670254224229219022752128,
    45677501352911121840887639025145968785348757656,
    93536105224744533498126534191363106075380298091532,
    12554395038562065526973374415905940146349477373008197339216]
  refine ⟨witnesses[i.val]!, certify ?_⟩
  exact witness_checks i

lemma represent {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∃ c < 2^(n*n), graphOfCode n c = G := by
  classical
  let S := (range (n*n)).filter fun k => ∃ u v : Fin n,
    G.Adj u v ∧ k = u.val*n+v.val
  let c := Finset.equivBitIndices.symm S
  have readBit (u v : Fin n) :
      (c % 2^(n*n)).testBit (u.val*n+v.val) = true ↔ G.Adj u v := by
    have hi : u.val*n+v.val < n*n := calc
      _ < u.val*n+n := Nat.add_lt_add_left v.isLt _
      _ = (u.val+1)*n := by ring
      _ ≤ n*n := Nat.mul_le_mul_right _ u.isLt
    have hm (k : ℕ) : c.testBit k = true ↔ k ∈ S := by
      have he : Finset.equivBitIndices c = S := Finset.equivBitIndices.apply_symm_apply _
      rw [← he,Finset.equivBitIndices_apply,List.mem_toFinset,Nat.mem_bitIndices]
    rw [Nat.testBit_mod_two_pow]
    simp only [hi,decide_true,Bool.true_and,hm,S,mem_filter,mem_range,true_and]
    constructor
    · rintro ⟨a,b,hab,he⟩
      have hn : 0 < n := by omega
      have hdiv := congrArg (· / n) he
      have hmod := congrArg (· % n) he
      simp [Nat.mul_comm _ n, Nat.add_comm (n * _) _, Nat.add_mul_div_left,
        Nat.div_eq_of_lt v.isLt, Nat.div_eq_of_lt b.isLt,hn] at hdiv
      simp [Nat.mul_comm _ n, Nat.mod_eq_of_lt v.isLt, Nat.mod_eq_of_lt b.isLt] at hmod
      have h₁ : u = a := Fin.ext hdiv
      have h₂ : v = b := Fin.ext hmod
      simpa [h₁,h₂] using hab
    · intro h
      exact ⟨u,v,h,rfl⟩
  refine ⟨c % 2^(n*n),Nat.mod_lt _ (by positivity), ?_⟩
  apply SimpleGraph.ext
  funext u v
  apply propext
  simp only [graphOfCode,SimpleGraph.fromRel_adj,readBit]
  constructor
  · rintro ⟨_, ⟨_,h⟩ | ⟨_,h⟩⟩
    · exact h
    · exact h.symm
  · intro h
    refine ⟨h.ne,?_⟩
    rcases lt_or_gt_of_ne h.ne with h' | h'
    · exact Or.inl ⟨h',h⟩
    · exact Or.inr ⟨h',h.symm⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
lemma general_finder : ∃ F : ℕ → ℕ → ℕ, Computable₂ F ∧
    ∀ n D, (F n D = 0 ↔ ¬∃ G : SimpleGraph (Fin n), qualifies D G) ∧
    ∀ c, F n D = c+1 → qualifies D (graphOfCode n c) ∧
      ∀ G : SimpleGraph (Fin n), qualifies D G →
        (graphOfCode n c).edgeSet.ncard ≤ G.edgeSet.ncard := by
  let adjDec (n c : ℕ) : DecidableRel (graphOfCode n c).Adj := by
    unfold graphOfCode
    infer_instance

  let codeDeg (n c : ℕ) (u : Fin n) : ℕ :=
    (univ.filter fun w => (graphOfCode n c).Adj u w).card

  have deg_eq {n c : ℕ} (u : Fin n) : (graphOfCode n c).degree u = codeDeg n c u := by
    unfold codeDeg SimpleGraph.degree
    congr 1
    ext w
    simp

  let arc (n c u v : ℕ) : Prop :=
    (u<v ∧ c.testBit (u*n+v) = true) ∨ (v<u ∧ c.testBit (v*n+u) = true)

  let arcDec (n c u v : ℕ) : Decidable (arc n c u v) := by unfold arc; infer_instance

  let valence (n c u : ℕ) : ℕ := ∑ v ∈ range n, if arc n c u v then 1 else 0

  let weight (n c : ℕ) : ℕ := ∑ u ∈ range n, valence n c u

  let good (n D c : ℕ) : Prop :=
    (∀ u < n, valence n c u ≤ D) ∧
    (∀ u < n, ∀ v < n, u=v ∨ arc n c u v ∨ ∃ w < n, arc n c u w ∧ arc n c w v) ∧
    (∃ u < n, ∃ v < n, u≠v ∧ ¬arc n c u v)

  have arc_iff {n c : ℕ} (u v : Fin n) :
      arc n c u.val v.val ↔ (graphOfCode n c).Adj u v := by
    simp only [arc,graphOfCode,SimpleGraph.fromRel_adj]
    constructor
    · intro h
      exact ⟨h.elim (fun q => ne_of_lt q.1) (fun q => ne_of_gt q.1), h⟩
    · exact And.right

  have valence_eq {n c : ℕ} (u : Fin n) : valence n c u.val = (graphOfCode n c).degree u := by
    unfold valence
    rw [← Fin.sum_univ_eq_sum_range,deg_eq]
    unfold codeDeg
    rw [Finset.card_filter]
    simp only [arc_iff]

  have weight_eq (n c : ℕ) : weight n c = 2*(graphOfCode n c).edgeSet.ncard := by
    unfold weight
    rw [← Fin.sum_univ_eq_sum_range, ← edge_double]
    simp only [valence_eq]

  have good_iff (n D c : ℕ) : good n D c ↔ qualifies D (graphOfCode n c) := by
    unfold good qualifies
    simp only [degree_ncard, ← valence_eq, ← arc_iff, ← Fin.val_inj, Fin.forall_iff, Fin.exists_iff, ne_eq, exists_prop]


  have prPow : Primrec (fun k : ℕ => 2^k) := by
    refine (Primrec.nat_rec₁ (f := fun _ r => r*2) 1
      (Primrec.nat_mul.comp Primrec.snd (Primrec.const 2)).to₂).of_eq ?_
    intro k
    induction k with
    | zero => rfl
    | succ k ih => simpa only [Nat.rec_add_one,pow_succ] using congrArg (·*2) ih

  have prSum {α : Type} [Primcodable α] {n : α → ℕ} {f : α × ℕ → ℕ} (hn : Primrec n) (hf : Primrec f) :
      Primrec (fun a => ∑ i ∈ range (n a), f (a,i)) := by
    refine (Primrec.nat_rec' (h := fun a t => t.2 + f (a,t.1)) hn (Primrec.const 0)
      (Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd)
        (hf.comp (Primrec.fst.pair (Primrec.fst.comp Primrec.snd)))).to₂).of_eq ?_
    intro a
    generalize n a = k
    induction k with
    | zero => simp
    | succ k ih => simp [sum_range_succ,ih]

  have prAll {α : Type} [Primcodable α] {n : α → ℕ} {p : α × ℕ → Prop} (hn : Primrec n) (hp : PrimrecPred p) :
      PrimrecPred (fun a => ∀ i < n a, p (a,i)) := by
    have hh : PrimrecRel (fun (a : α) (i : ℕ) => p (a,i)) := hp
    exact (hh.swap.forall_mem_list.comp (Primrec.list_range.comp hn) Primrec.id).of_eq (by simp)

  have prEx {α : Type} [Primcodable α] {n : α → ℕ} {p : α × ℕ → Prop} (hn : Primrec n) (hp : PrimrecPred p) :
      PrimrecPred (fun a => ∃ i < n a, p (a,i)) := by
    have hh : PrimrecRel (fun (a : α) (i : ℕ) => p (a,i)) := hp
    exact (hh.swap.exists_mem_list.comp (Primrec.list_range.comp hn) Primrec.id).of_eq (by simp)

  have prArc {α : Type} [Primcodable α] {n c u v : α → ℕ} (hn : Primrec n) (hc : Primrec c) (hu : Primrec u)
      (hv : Primrec v) : PrimrecPred (fun a => arc (n a) (c a) (u a) (v a)) := by
    have ordered {x y : α → ℕ} (hx : Primrec x) (hy : Primrec y) :
        PrimrecPred (fun a => x a < y a ∧ (c a).testBit (x a*n a+y a) = true) := by
      simp only [Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq]
      exact (Primrec.nat_lt.comp hx hy).and (Primrec.eq.comp
        (Primrec.nat_mod.comp (Primrec.nat_div.comp hc (prPow.comp
          (Primrec.nat_add.comp (Primrec.nat_mul.comp hx hn) hy))) (Primrec.const 2)) (Primrec.const 1))
    exact (ordered hu hv).or (ordered hv hu)

  have prValence {α : Type} [Primcodable α] {n c u : α → ℕ} (hn : Primrec n) (hc : Primrec c) (hu : Primrec u) :
      Primrec (fun a => valence (n a) (c a) (u a)) := by
    exact prSum hn <| Primrec.ite (prArc (hn.comp Primrec.fst) (hc.comp Primrec.fst)
      (hu.comp Primrec.fst) Primrec.snd) (Primrec.const 1) (Primrec.const 0)

  have prWeight {α : Type} [Primcodable α] {n c : α → ℕ} (hn : Primrec n) (hc : Primrec c) :
      Primrec (fun a => weight (n a) (c a)) :=
    prSum hn (prValence (hn.comp Primrec.fst) (hc.comp Primrec.fst) Primrec.snd)

  have prClose {α : Type} [Primcodable α] {N C U V : α → ℕ}
        (hN : Primrec N) (hC : Primrec C) (hU : Primrec U) (hV : Primrec V) :
        PrimrecPred (fun a => U a = V a ∨ arc (N a) (C a) (U a) (V a) ∨
          ∃ w < N a, arc (N a) (C a) (U a) w ∧ arc (N a) (C a) w (V a)) :=
      (Primrec.eq.comp hU hV).or <| (prArc hN hC hU hV).or <| prEx hN <|
        (prArc (hN.comp Primrec.fst) (hC.comp Primrec.fst) (hU.comp Primrec.fst) Primrec.snd).and
        (prArc (hN.comp Primrec.fst) (hC.comp Primrec.fst) Primrec.snd (hV.comp Primrec.fst))

  have prGood {α : Type} [Primcodable α] {n D c : α → ℕ} (hn : Primrec n) (hD : Primrec D) (hc : Primrec c) :
      PrimrecPred (fun a => good (n a) (D a) (c a)) := by
    have hdeg := prAll hn (Primrec.nat_le.comp
      (prValence (hn.comp Primrec.fst) (hc.comp Primrec.fst) Primrec.snd) (hD.comp Primrec.fst))
    have hn' := (hn.comp (Primrec.fst (α := α) (β := ℕ))).comp (Primrec.fst (β := ℕ))
    have hc' := (hc.comp (Primrec.fst (α := α) (β := ℕ))).comp (Primrec.fst (β := ℕ))
    have hu : Primrec (fun a : (α × ℕ) × ℕ => a.1.2) := Primrec.snd.comp Primrec.fst
    have hv : Primrec (fun a : (α × ℕ) × ℕ => a.2) := Primrec.snd
    have close := prClose hn' hc' hu hv
    have closeRows := prAll (hn.comp (Primrec.fst (β := ℕ))) close
    have allClose := prAll hn closeRows
    have missing := ((Primrec.eq.comp hu hv).not).and (prArc hn' hc' hu hv).not
    have missRows := prEx (hn.comp (Primrec.fst (β := ℕ))) missing
    exact hdeg.and (allClose.and (prEx hn missRows))



  let answer (n D k : ℕ) : Prop :=
    (k=0 ∧ ∀ c < 2^(n*n), ¬good n D c) ∨
    (0<k ∧ good n D (k-1) ∧ ∀ c < 2^(n*n), ¬good n D c ∨ weight n (k-1) ≤ weight n c)

  have prAnswer : PrimrecPred (fun p : (ℕ × ℕ) × ℕ => answer p.1.1 p.1.2 p.2) := by
    let hn : Primrec (fun p : (ℕ × ℕ) × ℕ => p.1.1) := Primrec.fst.comp Primrec.fst
    let hD : Primrec (fun p : (ℕ × ℕ) × ℕ => p.1.2) := Primrec.snd.comp Primrec.fst
    let hk : Primrec (fun p : (ℕ × ℕ) × ℕ => p.2) := Primrec.snd
    have hb := prPow.comp (Primrec.nat_mul.comp hn hn)
    have hc := Primrec.nat_sub.comp hk (Primrec.const 1)
    have hgc := prGood (hn.comp (Primrec.fst (β := ℕ))) (hD.comp Primrec.fst) Primrec.snd
    exact ((Primrec.eq.comp hk (Primrec.const 0)).and (prAll hb hgc.not)).or
      ((Primrec.nat_lt.comp (Primrec.const 0) hk).and ((prGood hn hD hc).and
      (prAll hb (hgc.not.or (Primrec.nat_le.comp ((prWeight hn hc).comp Primrec.fst)
        (prWeight (hn.comp Primrec.fst) Primrec.snd))))))

  have answer_exists (n D : ℕ) : ∃ k, answer n D k := by
    classical
    let S := (range (2^(n*n))).filter (good n D)
    by_cases h : S.Nonempty
    · obtain ⟨c,hc,hm⟩ := S.exists_min_image (weight n) h
      refine ⟨c+1,Or.inr ⟨by omega,by simpa using (mem_filter.mp hc).2,?_⟩⟩
      intro b hb
      by_cases hg : good n D b
      · exact Or.inr (by simpa using hm b (mem_filter.mpr ⟨mem_range.mpr hb,hg⟩))
      · exact Or.inl hg
    · exact ⟨0,Or.inl ⟨rfl, fun c hc hg => h ⟨c,mem_filter.mpr ⟨mem_range.mpr hc,hg⟩⟩⟩⟩

  let finder (n D : ℕ) : ℕ := by
    classical
    exact Nat.find (answer_exists n D)

  have finder_computable : Computable₂ finder := by
    classical
    exact Computable.find (P := fun p : ℕ × ℕ => answer p.1 p.2)
      prAnswer.computablePred (fun p => answer_exists p.1 p.2)

  have finder_spec (n D : ℕ) :
      (finder n D = 0 ↔ ¬∃ G : SimpleGraph (Fin n), qualifies D G) ∧
      ∀ c, finder n D = c+1 → qualifies D (graphOfCode n c) ∧
        ∀ G : SimpleGraph (Fin n), qualifies D G →
          (graphOfCode n c).edgeSet.ncard ≤ G.edgeSet.ncard := by
    classical
    have ha : answer n D (finder n D) := Nat.find_spec (answer_exists n D)
    rcases ha with ⟨hz,hn⟩ | ⟨hp,hg,hm⟩
    · refine ⟨⟨fun _ ⟨G,hG⟩ => ?_, fun _ => hz⟩,fun c he => by omega⟩
      obtain ⟨c,hc,rfl⟩ := represent G
      exact hn c hc ((good_iff ..).mpr hG)
    · constructor
      · constructor
        · omega
        · intro h
          exact (h ⟨_,(good_iff ..).mp hg⟩).elim
      · intro c he
        rw [he,Nat.add_sub_cancel] at hg hm
        refine ⟨(good_iff ..).mp hg,?_⟩
        intro G hG
        obtain ⟨b,hb,rfl⟩ := represent G
        have hh := (hm b hb).resolve_left (not_not_intro ((good_iff ..).mpr hG))
        simp only [weight_eq] at hh
        omega
  exact ⟨finder,finder_computable,finder_spec⟩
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

theorem twelve_edges {G : SimpleGraph (Fin 12)} (h : qualifies 4 G) : 21 ≤ G.edgeSet.ncard := by
  classical
  let L := univ.filter (fun v => G.degree v = 3)
  let H := univ.filter (fun v => G.degree v = 4)
  let A (v : Fin 12) := G.neighborFinset v ∩ H
  let B (v : Fin 12) := G.neighborFinset v ∩ L
  have high (v : Fin 12) : v ∈ H ↔ G.degree v = 4 := by simp [H]
  have low (v : Fin 12) : v ∈ L ↔ G.degree v = 3 := by simp [L]
  have types (v : Fin 12) : G.degree v = 3 ∨ G.degree v = 4 := by
    have b := local_lower h v
    have d := h.1 v
    rw [degree_ncard] at d
    omega
  have separate {v : Fin 12} (hL : v ∈ L) (hH : v ∈ H) : False := by
    have := (low v).mp hL
    have := (high v).mp hH
    omega
  have population (v : Fin 12) :
      (if G.degree v = 3 then 1 else 0) + (if G.degree v = 4 then 1 else 0) = 1 := by
    rcases types v with hv|hv <;> simp [hv]
  have degree (v : Fin 12) : G.degree v = 3 + (if G.degree v = 4 then 1 else 0) := by
    rcases types v with hv|hv <;> simp [hv]
  have pop := sum_congr (s₁ := (univ : Finset (Fin 12))) rfl (fun v _ => population v)
  have deg := sum_congr (s₁ := (univ : Finset (Fin 12))) rfl (fun v _ => degree v)
  simp only [sum_add_distrib,← card_filter,edge_double,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,mul_one] at pop deg
  change L.card + H.card = 12 at pop
  change 2*G.edgeSet.ncard = 12*3 + H.card at deg
  by_contra few
  have lower (v : Fin 12) (hv : v ∈ L) : 2 ≤ (A v).card := by
    have loc := ball_bound h v
    have count := sum_congr (s₁ := G.neighborFinset v) rfl (fun w _ => degree w)
    have eq : ((G.neighborFinset v).filter (fun w => G.degree w=4)) = A v := by
      ext x
      simp [A,high]
    simp only [sum_add_distrib,← card_filter,sum_const,SimpleGraph.card_neighborFinset_eq_degree,
      (low v).mp hv,nsmul_eq_mul,Nat.cast_id,eq] at count
    omega
  have upper (v : Fin 12) (hv : v ∈ H) : (B v).card ≤ 4 :=
    (card_le_card inter_subset_left).trans_eq ((high v).mp hv)
  have inc := incidence G L H
  change (∑ v ∈ L, (A v).card) = ∑ v ∈ H, (B v).card at inc
  have left := sum_le_sum (s := L) lower
  have right := sum_le_sum (s := H) upper
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id] at left right
  have hH : H.card = 4 := by omega
  have hL : L.card = 8 := by omega
  have low_two (v : Fin 12) (hv : v ∈ L) : (A v).card = 2 := by
    by_contra ne
    have lt : 2 < (A v).card := lt_of_le_of_ne (lower v hv) (Ne.symm ne)
    have strict := sum_lt_sum lower ⟨v,hv,lt⟩
    simp only [sum_const,nsmul_eq_mul,Nat.cast_id,hL] at strict
    omega
  have high_four (v : Fin 12) (hv : v ∈ H) : (B v).card = 4 := by
    by_contra ne
    have strict := sum_lt_sum upper ⟨v,hv,lt_of_le_of_ne (upper v hv) ne⟩
    simp only [sum_const,nsmul_eq_mul,Nat.cast_id,hH] at strict
    omega
  have high_neigh {v w : Fin 12} (hv : v ∈ H) (hw : G.Adj v w) : w ∈ L := by
    have eq : B v = G.neighborFinset v := eq_of_subset_of_card_le inter_subset_left (by
      rw [G.card_neighborFinset_eq_degree,high_four v hv,(high v).mp hv])
    exact (mem_inter.mp (show w ∈ B v from eq.symm ▸ (G.mem_neighborFinset ..).mpr hw)).2
  have single (v : Fin 12) (hv : v ∈ L) : (B v).card = 1 := by
    have eq : B v = G.neighborFinset v \ H := by
      ext x
      simp only [B,mem_inter,mem_sdiff,low,high]
      rcases types x with hh|hh <;> simp [hh]
    rw [eq,card_sdiff,G.card_neighborFinset_eq_degree,(low v).mp hv]
    rw [inter_comm H (G.neighborFinset v)]
    change 3 - (A v).card = 1
    rw [low_two v hv]
  have realize (s : Finset (Fin 12)) (hs : s ⊆ H) (hsize : s.card=2) :
      ∃ z ∈ L, A z = s := by
    obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp hsize
    have ha := hs (mem_insert_self a {b})
    have hb := hs (mem_insert_of_mem (mem_singleton_self b))
    rcases h.2.1 a b with he|he|⟨z,haz,hzb⟩
    · exact (hab he).elim
    · exact (separate (high_neigh ha he) hb).elim
    · have hz := high_neigh ha haz
      refine ⟨z,hz,Eq.symm (eq_of_subset_of_card_le ?_ ?_)⟩
      · intro x hx
        rcases (by simpa using hx : x=a ∨ x=b) with rfl|rfl
        · exact mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr haz.symm,ha⟩
        · exact mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr hzb,hb⟩
      · rw [low_two z hz,hsize]
  have across {v z : Fin 12} (hv : v ∈ L) (hz : z ∈ L) (dis : Disjoint (A v) (A z)) :
      G.Adj z v := by
    have ne : v ≠ z := by
      rintro rfl
      have he := disjoint_self.mp dis
      have hh := low_two v hv
      simp [he] at hh
    rcases h.2.1 v z with he|he|⟨w,hvw,hwz⟩
    · exact (ne he).elim
    · exact he.symm
    · rcases types w with wlow|whigh
      · have wl := (low w).mpr wlow
        have hcard := single w wl
        have one := card_le_one.mp (show (B w).card ≤ 1 by omega)
        exact (ne (one v (mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr hvw.symm,hv⟩)
          z (mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr hwz,hz⟩))).elim
      · have wh := (high w).mpr whigh
        exact (disjoint_left.mp dis (mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr hvw,wh⟩)
          (mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr hwz.symm,wh⟩)).elim
  have inject : Set.InjOn A (L : Set (Fin 12)) := by
    intro v hv w hw eq
    have sub : A v ⊆ H := inter_subset_right
    have two : (H \ A v).card = 2 := by rw [card_sdiff_of_subset sub,hH,low_two v hv]
    obtain ⟨z,hz,hpair⟩ := realize _ sdiff_subset two
    have dis : Disjoint (A v) (A z) := by rw [hpair]; exact disjoint_sdiff_self_right
    have zv := across hv hz dis
    have zw := across hw hz (eq ▸ dis)
    have hcard := single z hz
    exact card_le_one.mp (show (B z).card ≤ 1 by omega) v
      (mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr zv,hv⟩) w
      (mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr zw,hw⟩)
  have bound := card_le_card_of_injOn A (t := H.powersetCard 2) (s := L)
    (fun v hv => mem_powersetCard.mpr ⟨inter_subset_right,low_two v hv⟩) inject
  rw [card_powersetCard,hH,hL] at bound
  exact (by decide : ¬8 ≤ Nat.choose 4 2) bound

lemma table_lower (i : Fin 13) :
    ∀ G : SimpleGraph (Fin (i.val+3)), qualifies 4 G → degreeFourTable[i.val]! ≤ G.edgeSet.ncard := by
  fin_cases i <;> intro G h
  · change 2 ≤ _; have := connected_edges (n := 3) h; omega
  · change 3 ≤ _; have := connected_edges (n := 4) h; omega
  · change 4 ≤ _; have := connected_edges (n := 5) h; omega
  · change 7 ≤ _; have := degree_inequality (n := 6) (l := 2) h (by omega); omega
  · change 9 ≤ _; have := degree_inequality (n := 7) (l := 2) h (by omega); omega
  · exact eight_edges h
  · exact nine_edges h
  · change 15 ≤ _; have := uniform_edges (n := 10) (k := 3) h (by omega); omega
  · change 18 ≤ _; have := degree_inequality (n := 11) (l := 3) h (by omega); omega
  · exact twelve_edges h
  · exact thirteen_edges h
  · change 28 ≤ _; have := uniform_edges (n := 14) (k := 4) h (by omega); omega
  · change 30 ≤ _; have := uniform_edges (n := 15) (k := 4) h (by omega); omega

end DiameterTwoMinimum

open DiameterTwoMinimum OMA.S_mo_66384

theorem OMA.rootSolution_mo_66384 : type_of% @OMA.S_mo_66384.main := by
  obtain ⟨finder,hcomp,finder_spec⟩ := general_finder
  refine ⟨finder,hcomp,finder_spec,?_⟩
  intro i
  obtain ⟨a,ha,he⟩ := table_upper i
  obtain ⟨hz,hm⟩ := finder_spec (i.val+3) 4
  have hp : finder (i.val+3) 4 ≠ 0 := fun h => hz.mp h ⟨_,ha⟩
  obtain ⟨c,hc⟩ := Nat.exists_eq_succ_of_ne_zero hp
  obtain ⟨hq,hmin⟩ := hm c hc
  exact ⟨c,hc,le_antisymm ((hmin _ ha).trans he.le) (table_lower i _ hq)⟩

theorem OMA.solution : OMA.R_mo_66384_R1.H2 :=
  by
  obtain ⟨f, -, hf, htab⟩ := OMA.rootSolution_mo_66384
  obtain ⟨code, hc, hcard⟩ := htab ⟨9, by norm_num⟩
  intro G hG
  have h1 := ((hf 12 4).2 code hc).2 G hG
  have h2 : (OMA.S_mo_66384.graphOfCode 12 code).edgeSet.ncard = 21 := hcard
  omega
