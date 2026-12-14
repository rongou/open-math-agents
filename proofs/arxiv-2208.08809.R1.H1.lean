import OMAReductions.R_arxiv_2208_08809_R1

-- Credit: @longvvy
-- The twin-block colouring is from Grzelec and Woźniak, arXiv:2208.08809, Theorem 13.

open scoped BigOperators
open SimpleGraph

private noncomputable def boundary {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w : Sym2 V → ZMod 2) (v : V) : ZMod 2 := by
  classical
  exact ∑ u, if G.Adj v u then w s(v, u) else 0

private lemma boundary_add {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w z : Sym2 V → ZMod 2) (v : V) :
    boundary G (w + z) v = boundary G w v + boundary G z v := by
  classical
  simp only [boundary, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u _
  by_cases h : G.Adj v u <;> simp [h]

private lemma boundary_edge {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {a b : V} (hab : G.Adj a b) :
    ∃ w : Sym2 V → ZMod 2, ∀ v, boundary G w v =
      (if v = a then 1 else 0) + (if v = b then 1 else 0) := by
  classical
  refine ⟨fun e => if e = s(a, b) then 1 else 0, fun v => ?_⟩
  by_cases ha : v = a
  · subst v
    simp [boundary, hab, hab.ne, ← Finset.sum_filter]
  by_cases hb : v = b
  · subst v
    simp [boundary, hab.symm, hab.ne', ← Finset.sum_filter]
  · simp [boundary, ha, hb]

private lemma boundary_walk {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) :
    ∃ w : Sym2 V → ZMod 2, ∀ v, boundary G w v =
      (if v = a then 1 else 0) + (if v = b then 1 else 0) := by
  classical
  induction p with
  | nil =>
    refine ⟨0, fun v => ?_⟩
    simp only [boundary, Pi.zero_apply, ite_self, Finset.sum_const_zero]
    split_ifs <;> decide
  | @cons a m b hadj _ ih =>
    obtain ⟨w, hw⟩ := boundary_edge hadj
    obtain ⟨z, hz⟩ := ih
    refine ⟨w + z, fun v => ?_⟩
    rw [boundary_add, hw, hz]
    have hcancel : (if v = m then (1 : ZMod 2) else 0) +
        (if v = m then (1 : ZMod 2) else 0) = 0 := by
      split_ifs <;> decide
    rw [add_assoc, ← add_assoc (if v = m then 1 else 0), hcancel, zero_add]

private lemma boundary_prescribed {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (S : Finset V) (hS : Even S.card)
    (hG : ∀ u ∈ S, ∀ v ∈ S, G.Reachable u v) :
    ∃ w : Sym2 V → ZMod 2, ∀ v, boundary G w v = if v ∈ S then 1 else 0 := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hzero : S = ∅
    · subst S
      exact ⟨0, fun v => by simp [boundary]⟩
    obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hzero
    have hE : (S.erase a).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h
      have hc := Finset.card_erase_of_mem ha
      rw [h, Finset.card_empty] at hc
      rw [Nat.even_iff] at hS
      have := Finset.card_pos.mpr ⟨a, ha⟩
      omega
    obtain ⟨b, hb⟩ := hE
    have hab : a ≠ b := (Finset.mem_erase.mp hb).1.symm
    let T := (S.erase a).erase b
    have hc : T.card + 2 = S.card := by
      rw [show T.card = S.card - 1 - 1 by
        simp [T, Finset.card_erase_of_mem ha, Finset.card_erase_of_mem hb]]
      have := Finset.card_pos.mpr ⟨b, hb⟩
      rw [Finset.card_erase_of_mem ha] at this
      omega
    have hT : Even T.card := by
      rw [Nat.even_iff] at hS ⊢
      omega
    have hTS : T ⊂ S := by
      exact (Finset.erase_subset b _).trans_ssubset (Finset.erase_ssubset ha)
    obtain ⟨w, hw⟩ := ih T hTS hT (fun u hu v hv => hG u (hTS.le hu) v (hTS.le hv))
    obtain ⟨p⟩ := hG a ha b (Finset.mem_erase.mp hb).2
    obtain ⟨z, hz⟩ := boundary_walk p
    refine ⟨z + w, fun v => ?_⟩
    rw [boundary_add, hw, hz]
    by_cases hva : v = a
    · subst v; simp [hab, ha, T]
    by_cases hvb : v = b
    · subst v; simp [hab.symm, (Finset.mem_erase.mp hb).2, T]
    · simp [hva, hvb, T]

private lemma connected_insert {V : Type*} {G : SimpleGraph V} {C : Finset V}
    (hc : (G.induce (C : Set V)).Connected) {u v : V} (hv : v ∈ C) (huv : G.Adj u v) :
    (G.induce (insert u (C : Set V))).Connected := by
  let hom := (G.induceHomOfLE (Set.subset_insert u (C : Set V))).toHom
  let v₀ : ↥(insert u (C : Set V)) := ⟨v, Or.inr hv⟩
  rw [connected_iff_exists_forall_reachable]
  refine ⟨v₀, ?_⟩
  rintro ⟨x, hx⟩
  rcases hx with hx | hx
  · subst x
    exact (show (G.induce (insert u (C : Set V))).Adj v₀ ⟨u, Or.inl rfl⟩
      from huv.symm).reachable
  · exact (hc.preconnected ⟨v, hv⟩ ⟨x, hx⟩).map hom

private lemma twin_block {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} (hG : G.Connected)
    {a b : V} (hab : a ≠ b) (hno : ¬ G.Adj a b) :
    ∃ C S T : Finset V, (G.induce (C : Set V)).Connected ∧
      (∀ y, y ∈ T ↔ y ∉ C ∧ ∃ v ∈ C, G.Adj y v) ∧
      (∀ x, x ∈ S ↔ x ∉ C ∧ x ∉ T) ∧
      S.Nonempty ∧ T.Nonempty ∧ ∀ x ∈ S, ∀ y ∈ T, G.Adj x y := by
  classical
  let good := fun C : Finset V =>
    (G.induce (C : Set V)).Connected ∧ ∃ x, x ∉ C ∧ ∀ v ∈ C, ¬ G.Adj x v
  let candidates := Finset.univ.filter good
  have singleton : good {b} := by
    refine ⟨?_, a, by simpa using hab, ?_⟩
    · rw [connected_iff_exists_forall_reachable]
      refine ⟨⟨b, by simp⟩, ?_⟩
      intro v
      have hv : v = ⟨b, by simp⟩ := Subtype.ext (by simpa using v.property)
      rw [hv]
    · intro v hv
      simpa [Finset.mem_singleton.mp hv] using hno
  obtain ⟨C, hC, hmax⟩ := Finset.exists_max_image candidates Finset.card
    ⟨{b}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, singleton⟩⟩
  obtain ⟨hconn, seed, hseed, hseedAdj⟩ := (Finset.mem_filter.mp hC).2
  let T := Finset.univ.filter fun y => y ∉ C ∧ ∃ v ∈ C, G.Adj y v
  let S := Finset.univ \ (C ∪ T)
  have memT (y : V) : y ∈ T ↔ y ∉ C ∧ ∃ v ∈ C, G.Adj y v := by simp [T]
  have memS (x : V) : x ∈ S ↔ x ∉ C ∧ x ∉ T := by simp [S]
  have seedS : seed ∈ S := by
    refine (memS _).2 ⟨hseed, ?_⟩
    rintro ht
    obtain ⟨v, hv, hvAdj⟩ := ((memT seed).1 ht).2
    exact hseedAdj v hv hvAdj
  have hT : T.Nonempty := by
    obtain ⟨v⟩ := hconn.nonempty
    obtain ⟨path⟩ := hG.preconnected seed v.val
    have cross {u w : V} (p : G.Walk u w) (hw : w ∈ C) (hu : u ∉ C) : T.Nonempty := by
      induction p with
      | nil => contradiction
      | @cons u k w huk _ ih =>
        by_cases hk : k ∈ C
        · exact ⟨u, (memT u).2 ⟨hu, k, hk, huk⟩⟩
        · exact ih hw hk
    exact cross path v.property hseed
  refine ⟨C, S, T, hconn, memT, memS, ⟨seed, seedS⟩, hT, ?_⟩
  intro x hx y hy
  by_contra hxy
  obtain ⟨hxC, hxT⟩ := (memS x).1 hx
  obtain ⟨hyC, v, hv, hyv⟩ := (memT y).1 hy
  have hxCAdj (z : V) (hz : z ∈ C) : ¬ G.Adj x z :=
    fun h => hxT ((memT x).2 ⟨hxC, z, hz, h⟩)
  have hnew : good (insert y C) := by
    refine ⟨?_, x, ?_, ?_⟩
    · have he : (↑(insert y C) : Set V) = insert y (↑C : Set V) := by
        ext z
        simp
      rw [he]
      exact connected_insert hconn hv hyv
    · have hne : x ≠ y := fun e => hxT (e.symm ▸ hy)
      simp [hne, hxC]
    · intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hxy
      · exact hxCAdj z hz
  have hle := hmax _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnew⟩)
  rw [Finset.card_insert_of_notMem hyC] at hle
  omega

private noncomputable def weightedDegree {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w : Sym2 V → ℕ) (v : V) : ℕ := by
  classical
  exact ∑ u ∈ Finset.univ.filter (G.Adj v), w s(v, u)

private lemma weight_cast_boundary {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w : Sym2 V → ℕ) (v : V) :
    (weightedDegree G w v : ZMod 2) = boundary G (fun e => w e) v := by
  classical
  simp [weightedDegree, boundary, Finset.sum_filter]

open Classical in
private lemma complementary_degree {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w : Sym2 V → ℕ) (hw : ∀ e, w e ≤ 2) (v : V) :
    weightedDegree G w v + weightedDegree G (fun e => 2 - w e) v =
      2 * (Finset.univ.filter (G.Adj v)).card := by
  classical
  simp only [weightedDegree, ← Finset.sum_add_distrib]
  calc
    _ = ∑ _u ∈ Finset.univ.filter (G.Adj v), 2 := by
      apply Finset.sum_congr rfl
      intro u _
      have := hw s(v, u)
      omega
    _ = _ := by simp [Nat.mul_comm]

private lemma weight_coloring {n : ℕ} (G : SimpleGraph (Fin n))
    (w : Sym2 (Fin n) → ℕ) (hw : ∀ e, w e ≤ 2)
    (hR : ∀ u v, G.Adj u v → 0 < w s(u, v) → weightedDegree G w u ≠ weightedDegree G w v)
    (hB : ∀ u v, G.Adj u v → w s(u, v) < 2 →
      weightedDegree G (fun e => 2 - w e) u ≠ weightedDegree G (fun e => 2 - w e) v) :
    ∃ c : Sym2 (Fin n) → Fin 2 → Bool, ∀ u v : Fin n, G.Adj u v → ∀ b : Bool,
      (∃ i : Fin 2, c s(u, v) i = b) →
      OMA.S_arxiv_2208_08809.colDeg G c b u ≠ OMA.S_arxiv_2208_08809.colDeg G c b v := by
  classical
  let c (e : Sym2 (Fin n)) (i : Fin 2) : Bool := decide (i.val < w e)
  have count (e) (b : Bool) :
      (Finset.univ.filter fun i : Fin 2 => c e i = b).card =
        if b then w e else 2 - w e := by
    have hi := hw e
    have h : w e = 0 ∨ w e = 1 ∨ w e = 2 := by omega
    rcases h with h | h | h <;> cases b <;> rw [Finset.card_filter, Fin.sum_univ_two] <;> simp [c, h]
  have deg (b : Bool) (u : Fin n) : OMA.S_arxiv_2208_08809.colDeg G c b u =
      weightedDegree G (fun e => if b then w e else 2 - w e) u := by
    simp only [OMA.S_arxiv_2208_08809.colDeg, weightedDegree, count]
  refine ⟨c, fun u v huv b ⟨i, hi⟩ => ?_⟩
  rw [deg, deg]
  cases b
  · have hn : ¬ i.val < w s(u, v) := by simpa [c] using hi
    exact hB u v huv (by have := i.isLt; omega)
  · have hp : i.val < w s(u, v) := by simpa [c] using hi
    exact hR u v huv (by omega)

private lemma boundary_oneEdge {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {a b : V} (hab : G.Adj a b) (v : V) :
    boundary G (fun e => if e = s(a, b) then 1 else 0) v =
      (if v = a then 1 else 0) + (if v = b then 1 else 0) := by
  classical
  by_cases ha : v = a
  · subst v
    simp [boundary, hab, hab.ne, ← Finset.sum_filter]
  by_cases hb : v = b
  · subst v
    simp [boundary, hab.symm, hab.ne', ← Finset.sum_filter]
  · simp [boundary, ha, hb]

private lemma zmod_two_cancel (a b : ZMod 2) (h : a + b = 0) : b = a := by
  have haa : a + a = 0 := by fin_cases a <;> decide
  calc
    b = (b + a) + a := by rw [add_assoc, haa, add_zero]
    _ = a := by rw [add_comm b a, h, zero_add]

private lemma twoZ : (2 : ZMod 2) = 0 := by decide

private lemma parity_coloring {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.Connected)
    (color : Fin n → Bool) (hbip : ∀ u v, G.Adj u v → color u ≠ color v)
    (heven : Even ((Finset.univ.filter fun v => color v = true).card)) :
    ∃ c : Sym2 (Fin n) → Fin 2 → Bool, ∀ u v : Fin n, G.Adj u v → ∀ b : Bool,
      (∃ i : Fin 2, c s(u, v) i = b) →
      OMA.S_arxiv_2208_08809.colDeg G c b u ≠ OMA.S_arxiv_2208_08809.colDeg G c b v := by
  classical
  obtain ⟨z, hz⟩ := boundary_prescribed (G := G) _ heven (fun u _ v _ => hG.preconnected u v)
  let w : Sym2 (Fin n) → ℕ := fun e => (z e).val
  have hw (e) : w e ≤ 2 := (ZMod.val_lt (z e)).le.trans (by decide)
  have hR (v) : (weightedDegree G w v : ZMod 2) = if color v then 1 else 0 := by
    rw [weight_cast_boundary]
    have hwz : (fun e => (w e : ZMod 2)) = z := by ext e; exact ZMod.natCast_zmod_val _
    rw [hwz, hz]
    simp
  have hB (v) : (weightedDegree G (fun e => 2 - w e) v : ZMod 2) =
      (weightedDegree G w v : ZMod 2) := by
    have h := congrArg (fun k : ℕ => (k : ZMod 2)) (complementary_degree G w hw v)
    push_cast at h
    exact zmod_two_cancel _ _ (by simpa only [twoZ, zero_mul] using h)
  have hdiff (u v) (huv : G.Adj u v) :
      (weightedDegree G w u : ZMod 2) ≠ (weightedDegree G w v : ZMod 2) := by
    rw [hR, hR]
    have hn := hbip u v huv
    cases hu : color u <;> cases hv : color v <;> simp_all
  apply weight_coloring G w hw
  · exact fun u v huv _ h => hdiff u v huv (congrArg (fun k : ℕ => (k : ZMod 2)) h)
  · intro u v huv _ h
    apply hdiff u v huv
    simpa only [hB] using congrArg (fun k : ℕ => (k : ZMod 2)) h

private def coreGraph {V : Type*} (G : SimpleGraph V) (C : Finset V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ x ∈ C ∧ y ∈ C
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _v h => G.irrefl h.1⟩

private lemma core_reachable {V : Type*} {G : SimpleGraph V} {C : Finset V}
    (hC : (G.induce (C : Set V)).Connected) {x y : V} (hx : x ∈ C) (hy : y ∈ C) :
    (coreGraph G C).Reachable x y := by
  let f : G.induce (C : Set V) →g coreGraph G C :=
    ⟨Subtype.val, fun {u v} h => ⟨h, u.property, v.property⟩⟩
  exact (hC.preconnected ⟨x, hx⟩ ⟨y, hy⟩).map f

private lemma color_from_block {n : ℕ} (G : SimpleGraph (Fin n)) (left : Fin n → Bool)
    (hbip : ∀ x y, G.Adj x y → left x ≠ left y)
    (C S T : Finset (Fin n))
    (hC : (G.induce (C : Set (Fin n))).Connected)
    (hS : S.Nonempty) (hT : T.Nonempty)
    (hSC : Disjoint S C) (hTC : Disjoint T C) (hST : Disjoint S T)
    (hcover : ∀ v, v ∈ C ∨ v ∈ S ∨ v ∈ T)
    (hSL : ∀ x ∈ S, left x = true) (hTR : ∀ y ∈ T, left y = false)
    (hsAdj : ∀ x ∈ S, ∀ y, G.Adj x y ↔ y ∈ T)
    (htCore : ∀ y ∈ T, ∃ z ∈ C, G.Adj y z)
    (hodd : Odd (Finset.univ.filter fun v => left v = true).card) :
    ∃ c : Sym2 (Fin n) → Fin 2 → Bool, ∀ u v : Fin n, G.Adj u v → ∀ b : Bool,
      (∃ i : Fin 2, c s(u, v) i = b) →
      OMA.S_arxiv_2208_08809.colDeg G c b u ≠ OMA.S_arxiv_2208_08809.colDeg G c b v := by
  classical
  let P := C.filter fun x => left x = true
  let N (y : Fin n) := C.filter (G.Adj y)
  have Npos (y) (hy : y ∈ T) : 0 < (N y).card := by
    obtain ⟨z, hz, hyz⟩ := htCore y hy
    exact Finset.card_pos.mpr ⟨z, Finset.mem_filter.mpr ⟨hz, hyz⟩⟩
  obtain ⟨x₀, hx₀⟩ := hS
  obtain ⟨y₀, hy₀, hlarge⟩ : ∃ y ∈ T, (∀ t ∈ T, (N t).card ≤ (N y).card) :=
    Finset.exists_max_image T (fun y => (N y).card) hT
  obtain ⟨z₀, hz₀, hyz⟩ := htCore y₀ hy₀
  have hx₀y₀ : G.Adj x₀ y₀ := (hsAdj x₀ hx₀ y₀).2 hy₀
  have hzy : G.Adj z₀ y₀ := hyz.symm
  have hzLeft : left z₀ = true := by
    have h := hbip z₀ y₀ hzy
    rw [hTR y₀ hy₀] at h
    simpa using h
  have hzP : z₀ ∈ P := Finset.mem_filter.mpr ⟨hz₀, hzLeft⟩
  have hxz : x₀ ≠ z₀ := fun e => Finset.disjoint_left.mp hSC hx₀ (e.symm ▸ hz₀)
  have hPcard : (Finset.univ.filter fun v => left v = true).card = P.card + S.card := by
    have hset : (Finset.univ.filter fun v => left v = true) = P ∪ S := by
      ext v
      have hp : v ∈ P ↔ v ∈ C ∧ left v = true := Finset.mem_filter
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, hp]
      constructor
      · intro hv
        rcases hcover v with h | h | h
        · exact Or.inl ⟨h, hv⟩
        · exact Or.inr h
        · simp [hTR v h] at hv
      · rintro (⟨_, h⟩ | h)
        · exact h
        · exact hSL v h
    rw [hset, Finset.card_union_of_disjoint]
    exact (hSC.mono_right (Finset.filter_subset _ _)).symm
  let splitPair : Prop := Even S.card
  -- Split the two edges of x₀–y₀–z₀ when the twin set has even size.
  let recolor : Prop := splitPair ∧ S.card = T.card ∧ (N y₀).card = 1
  let different : Prop := S.card ≠ T.card
  have hsize : recolor → 2 ≤ S.card := by
    intro h
    have hp : 0 < S.card := Finset.card_pos.mpr ⟨x₀, hx₀⟩
    have hh := Nat.even_iff.mp h.1
    omega
  obtain ⟨y₁, hAlt⟩ : ∃ y₁ : Fin n, recolor → y₁ ∈ T ∧ y₁ ≠ y₀ := by
    by_cases h : recolor
    · have hp : (T.erase y₀).Nonempty := by
        apply Finset.card_pos.mp
        rw [Finset.card_erase_of_mem hy₀, ← h.2.1]
        have := hsize h
        omega
      obtain ⟨y, hy⟩ := hp
      exact ⟨y, fun _ => ⟨(Finset.mem_erase.mp hy).2, (Finset.mem_erase.mp hy).1⟩⟩
    · exact ⟨y₀, fun hh => (h hh).elim⟩
  let alt (y : Fin n) : Prop := recolor ∧ y = y₁
  have halt0 : ¬ alt y₀ := fun h => (hAlt h.1).2 h.2.symm
  have haltT (y) (h : alt y) : y ∈ T := h.2.symm ▸ (hAlt h.1).1
  let target := if splitPair then P.erase z₀ else P
  have htargetSub : target ⊆ C := by
    dsimp only [target]
    split_ifs
    · exact (Finset.erase_subset _ _).trans (Finset.filter_subset _ _)
    · exact Finset.filter_subset _ _
  have htarget : Even target.card := by
    have htotal := Nat.odd_iff.mp hodd
    rw [hPcard] at htotal
    dsimp only [target, splitPair]
    split_ifs with h
    · have h := Nat.even_iff.mp h
      have hpos := Finset.card_pos.mpr ⟨z₀, hzP⟩
      rw [Finset.card_erase_of_mem hzP, Nat.even_iff]
      omega
    · rw [Nat.even_iff] at h ⊢
      omega
  let H := coreGraph G C
  obtain ⟨z, hz⟩ := boundary_prescribed (G := H) target htarget
    (fun u hu v hv => core_reachable hC (htargetSub hu) (htargetSub hv))
  let specialS (x y : Fin n) : Prop := splitPair ∧ x = x₀ ∧ y = y₀
  let specialC (x y : Fin n) : Prop := splitPair ∧ x = z₀ ∧ y = y₀
  let bw (x y : Fin n) : ℕ :=
    if x ∈ S then (if alt y then 2 else if specialS x y then 1 else 0)
    else if y ∈ T then (if specialC x y then 1 else if different then 2 else 0)
    else (z s(x, y)).val
  let pairWeight (x y : Fin n) : ℕ :=
    if left x = left y then 0 else if left x then bw x y else bw y x
  have hpair (x y) : pairWeight x y = pairWeight y x := by
    cases hx : left x <;> cases hy : left y <;> simp [pairWeight, hx, hy]
  let w : Sym2 (Fin n) → ℕ := Sym2.lift ⟨pairWeight, hpair⟩
  have wLR (x y) (hx : left x = true) (hy : left y = false) : w s(x, y) = bw x y := by
    simp [w, pairWeight, hx, hy]
  have hw (e) : w e ≤ 2 := by
    induction e using Sym2.ind with
    | _ x y =>
      change pairWeight x y ≤ 2
      unfold pairWeight bw
      split_ifs <;> try omega
      all_goals exact (ZMod.val_lt _).le.trans (by decide)
  let red := weightedDegree G w
  let blue := weightedDegree G (fun e => 2 - w e)
  have sNeighbors (x) (hx : x ∈ S) : Finset.univ.filter (G.Adj x) = T := by
    ext y
    simp [hsAdj x hx y]
  have tNeighbors (y) (hy : y ∈ T) : Finset.univ.filter (G.Adj y) = S ∪ N y := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, N]
    constructor
    · intro h
      rcases hcover x with hx | hx | hx
      · exact Or.inr ⟨hx, h⟩
      · exact Or.inl hx
      · exact (hbip y x h ((hTR y hy).trans (hTR x hx).symm)).elim
    · rintro (hx | ⟨hx, hh⟩)
      · exact ((hsAdj x hx y).2 hy).symm
      · exact hh
  have zeroAltOrSpecial (x y) : alt y → ¬ specialS x y := by
    intro ha hs
    exact halt0 (hs.2.2 ▸ ha)
  have wS (x y) (hx : x ∈ S) (hy : y ∈ T) :
      w s(x, y) = (if alt y then 2 else 0) + (if specialS x y then 1 else 0) := by
    rw [wLR x y (hSL x hx) (hTR y hy)]
    by_cases ha : alt y
    · simp [bw, hx, ha, zeroAltOrSpecial x y ha]
    · simp [bw, hx, ha]
  have wT (x y) (hy : y ∈ T) (hx : x ∈ N y) :
      w s(x, y) = if specialC x y then 1 else if different then 2 else 0 := by
    obtain ⟨hxC, hadj⟩ := Finset.mem_filter.mp hx
    have hxL : left x = true := by
      have h := hbip x y hadj.symm
      rw [hTR y hy] at h
      simpa using h
    rw [wLR x y hxL (hTR y hy)]
    simp [bw, Finset.disjoint_right.mp hSC hxC, hy]
  have redS (x) (hx : x ∈ S) : red x =
      (if recolor then 2 else 0) + (if splitPair ∧ x = x₀ then 1 else 0) := by
    dsimp [red, weightedDegree]
    rw [sNeighbors x hx]
    calc
      _ = (∑ y ∈ T, if alt y then 2 else 0) + ∑ y ∈ T, if specialS x y then 1 else 0 := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun y hy => wS x y hx hy
      _ = _ := by
        by_cases hr : recolor <;> by_cases hs : splitPair ∧ x = x₀ <;>
          simp [alt, specialS, hr, hs, ← and_assoc, hy₀, Finset.sum_ite_eq', hAlt]
  have stSum (y) (hy : y ∈ T) :
      (∑ x ∈ S, w s(y, x)) =
      (if alt y then 2 * S.card else 0) + (if splitPair ∧ y = y₀ then 1 else 0) := by
    calc
      _ = (∑ x ∈ S, if alt y then 2 else 0) + ∑ x ∈ S, if specialS x y then 1 else 0 := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro x hx
        rw [Sym2.eq_swap]
        exact wS x y hx hy
      _ = _ := by
        by_cases ha : alt y <;> by_cases hs : splitPair ∧ y = y₀ <;>
          simp [specialS, ha, hs, and_left_comm, hx₀, Nat.mul_comm]
  have ctSum (y) (hy : y ∈ T) :
      (∑ x ∈ N y, w s(y, x)) =
      (if splitPair ∧ y = y₀ then
        (if different then 2 * ((N y).card - 1) else 0) + 1
       else if different then 2 * (N y).card else 0) := by
    by_cases hs : splitPair ∧ y = y₀
    · have hz : z₀ ∈ N y := Finset.mem_filter.mpr ⟨hz₀, hs.2.symm ▸ hyz⟩
      rw [if_pos hs, ← Finset.sum_erase_add _ _ hz]
      have hsingle : w s(y, z₀) = 1 := by
        rw [Sym2.eq_swap, wT z₀ y hy hz, if_pos ⟨hs.1, rfl, hs.2⟩]
      rw [hsingle]
      congr 1
      calc
        _ = ∑ _x ∈ (N y).erase z₀, if different then 2 else 0 := by
          apply Finset.sum_congr rfl
          intro x hx
          obtain ⟨hne, hx⟩ := Finset.mem_erase.mp hx
          rw [Sym2.eq_swap, wT x y hy hx, if_neg (fun h => hne h.2.1)]
        _ = _ := by by_cases hd : different <;> simp [hd, Finset.card_erase_of_mem hz, Nat.mul_comm]
    · rw [if_neg hs]
      calc
        _ = ∑ _x ∈ N y, if different then 2 else 0 := by
          apply Finset.sum_congr rfl
          intro x hx
          rw [Sym2.eq_swap, wT x y hy hx, if_neg (fun h => hs ⟨h.1, h.2.2⟩)]
        _ = _ := by by_cases hd : different <;> simp [hd, Nat.mul_comm]
  have redT (y) (hy : y ∈ T) : red y =
      (if alt y then 2 * S.card else 0) + (if splitPair ∧ y = y₀ then 1 else 0) +
      (if splitPair ∧ y = y₀ then
        (if different then 2 * ((N y).card - 1) else 0) + 1
       else if different then 2 * (N y).card else 0) := by
    dsimp [red, weightedDegree]
    rw [tNeighbors y hy, Finset.sum_union (hSC.mono_right (Finset.filter_subset _ _)),
      stSum y hy, ctSum y hy]
  have totalS (x) (hx : x ∈ S) : red x + blue x = 2 * T.card := by
    simpa only [red, blue, sNeighbors x hx] using complementary_degree G w hw x
  have totalT (y) (hy : y ∈ T) : red y + blue y = 2 * (S.card + (N y).card) := by
    have hdis : Disjoint S (N y) := hSC.mono_right (Finset.filter_subset _ _)
    have hcard := Finset.card_union_of_disjoint hdis
    simpa only [red, blue, tNeighbors y hy, hcard] using complementary_degree G w hw y
  have valCast (e : Sym2 (Fin n)) : ((z e).val : ZMod 2) = z e := ZMod.natCast_zmod_val _
  let pathBits (e : Sym2 (Fin n)) : ZMod 2 :=
    (if e = s(x₀, y₀) then 1 else 0) + (if e = s(z₀, y₀) then 1 else 0)
  have castAdj (u v) (hadj : G.Adj u v) :
      (w s(u, v) : ZMod 2) =
        (if (H.Adj u v) then z s(u, v) else 0) +
        (if splitPair then pathBits s(u, v) else 0) := by
    have step (x y) (hx : left x = true) (hy : left y = false) (h : G.Adj x y) :
        (w s(x, y) : ZMod 2) =
          (if (H.Adj x y) then z s(x, y) else 0) +
          (if splitPair then pathBits s(x, y) else 0) := by
      rw [wLR x y hx hy]
      have hyS : y ∉ S := fun hh => Bool.noConfusion (hy.symm.trans (hSL y hh))
      have hxT : x ∉ T := fun hh => Bool.noConfusion (hx.symm.trans (hTR x hh))
      have hxny : x ≠ y := h.ne
      have hxy₀ : x ≠ y₀ := fun he => hxT (he.symm ▸ hy₀)
      have hdisc : s(x, y) = s(x₀, y₀) ↔ x = x₀ ∧ y = y₀ :=
        Sym2.eq_iff.trans (or_iff_left_of_imp fun h => (hxy₀ h.1).elim)
      have hdisc' : s(x, y) = s(z₀, y₀) ↔ x = z₀ ∧ y = y₀ :=
        Sym2.eq_iff.trans (or_iff_left_of_imp fun h => (hxy₀ h.1).elim)
      by_cases hxS : x ∈ S
      · have hxC := Finset.disjoint_left.mp hSC hxS
        have hxz' : x ≠ z₀ := fun he => hxC (he.symm ▸ hz₀)
        by_cases ha : alt y
        · have hyne : y ≠ y₀ := fun e => halt0 (e ▸ ha)
          simp [bw, hxS, H, coreGraph, h, hxC, pathBits, hdisc, hdisc', ha, hyne,
            specialS, twoZ]
        · have hnotC : ¬ H.Adj x y := fun he => hxC he.2.1
          rw [if_neg hnotC, zero_add]
          simp only [bw, if_pos hxS, if_neg ha, pathBits, hdisc, hdisc', hxz', false_and,
            if_false, add_zero, specialS]
          by_cases hs : splitPair <;> by_cases he : x = x₀ ∧ y = y₀ <;> simp [hs, he]
      · rcases hcover x with hxC | hxS' | hxT'
        · by_cases hyT : y ∈ T
          · have hyC := Finset.disjoint_left.mp hTC hyT
            have hxx : x ≠ x₀ := fun e => hxS (e.symm ▸ hx₀)
            have hnotC : ¬ H.Adj x y := fun he => hyC he.2.2
            rw [if_neg hnotC, zero_add]
            simp only [bw, if_neg hxS, if_pos hyT, pathBits, hdisc, hdisc', hxx,
              false_and, if_false, zero_add, specialC]
            by_cases hs : splitPair <;> by_cases he : x = z₀ ∧ y = y₀ <;>
              by_cases hd : different <;>
              simp [hs, he, hd, twoZ]
          · have hyC : y ∈ C := by
              rcases hcover y with hh | hh | hh
              · exact hh
              · exact (hyS hh).elim
              · exact (hyT hh).elim
            have hyne : y ≠ y₀ := fun e => hyT (e.symm ▸ hy₀)
            simp [bw, hxS, hyT, H, coreGraph, h, hxC, hyC, pathBits, hdisc, hdisc',
              hyne, valCast]
        · exact (hxS hxS').elim
        · exact (hxT hxT').elim
    cases hu : left u <;> cases hv : left v
    · exact (hbip u v hadj (hu.trans hv.symm)).elim
    · have hh := step v u hv hu hadj.symm
      simpa [Sym2.eq_swap, H, coreGraph, hadj, hadj.symm, and_comm] using hh
    · exact step u v hu hv hadj
    · exact (hbip u v hadj (hu.trans hv.symm)).elim
  have boundary_split (v) :
      boundary G pathBits v = (if v = x₀ then 1 else 0) + (if v = z₀ then 1 else 0) := by
    change boundary G ((fun e => if e = s(x₀, y₀) then 1 else 0) +
      (fun e => if e = s(z₀, y₀) then 1 else 0)) v = _
    rw [boundary_add, boundary_oneEdge hx₀y₀, boundary_oneEdge hzy]
    have hcancel : (if v = y₀ then (1 : ZMod 2) else 0) +
        (if v = y₀ then (1 : ZMod 2) else 0) = 0 := by split_ifs <;> decide
    linear_combination hcancel
  have redCast (v) : (red v : ZMod 2) = (if v ∈ target then 1 else 0) +
      (if splitPair then (if v = x₀ then 1 else 0) + (if v = z₀ then 1 else 0) else 0) := by
    rw [weight_cast_boundary, ← hz, ← boundary_split]
    simp only [boundary]
    by_cases hs : splitPair
    · simp only [if_pos hs, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro u _
      by_cases h : G.Adj v u
      · simpa [h, hs] using castAdj v u h
      · simp [H, coreGraph, h]
    · simp only [if_neg hs, add_zero]
      apply Finset.sum_congr rfl
      intro u _
      by_cases h : G.Adj v u
      · simpa [h, hs] using castAdj v u h
      · simp [H, coreGraph, h]
  have parity (v) : (red v : ZMod 2) =
      if (v ∈ C ∧ left v = true) ∨ (splitPair ∧ v = x₀) then 1 else 0 := by
    have hx₀C := Finset.disjoint_left.mp hSC hx₀
    by_cases hs : splitPair
    · by_cases hx : v = x₀
      · subst v
        have hnot : x₀ ∉ P := fun h => hx₀C (Finset.mem_filter.mp h).1
        simp [redCast, hs, target, hnot, hxz]
      · by_cases hzv : v = z₀
        · subst v; simp [redCast, hs, target, hz₀, hzLeft, hxz.symm]
        · simp [redCast, hs, target, P, hx, hzv]
    · simp [redCast, hs, target, P]
  have blueCast (v) : (blue v : ZMod 2) = (red v : ZMod 2) := by
    have h := congrArg (fun k : ℕ => (k : ZMod 2)) (complementary_degree G w hw v)
    change (↑(red v + blue v) : ZMod 2) = _ at h
    push_cast at h
    exact zmod_two_cancel _ _ (by simpa only [twoZ, zero_mul] using h)
  have redDiff (u v) (hadj : G.Adj u v) (hred : 0 < w s(u,v)) : red u ≠ red v := by
    suffices ordered : ∀ x y, left x = true → left y = false → G.Adj x y →
        0 < w s(x,y) → red x ≠ red y by
      cases hu : left u <;> cases hv : left v
      · exact (hbip u v hadj (hu.trans hv.symm)).elim
      · apply Ne.symm (ordered v u hv hu hadj.symm ?_)
        simpa [Sym2.eq_swap] using hred
      · exact ordered u v hu hv hadj hred
      · exact (hbip u v hadj (hu.trans hv.symm)).elim
    intro x y hx hy hxy hpos
    have hyx : y ≠ x₀ := fun h => Bool.noConfusion (hy.symm.trans (h ▸ hSL x₀ hx₀))
    have evenY : (red y : ZMod 2) = 0 := by simp [parity, hy, hyx]
    by_cases hh : (x ∈ C ∧ left x = true) ∨ (splitPair ∧ x = x₀)
    · intro he
      have h := congrArg (fun k : ℕ => (k : ZMod 2)) he
      change (red x : ZMod 2) = (red y : ZMod 2) at h
      rw [parity x, if_pos hh, evenY] at h
      exact one_ne_zero h
    · have hxS : x ∈ S := by
        rcases hcover x with h | h | h
        · exact (hh (Or.inl ⟨h,hx⟩)).elim
        · exact h
        · simp [hTR x h] at hx
      have hyT := (hsAdj x hxS y).1 hxy
      have hspecial : ¬ specialS x y := fun h => hh (Or.inr ⟨h.1,h.2.1⟩)
      have ha : alt y := by
        by_contra hn
        rw [wS x y hxS hyT] at hpos
        simp [hn, hspecial] at hpos
      have hs := hsize ha.1
      have hrx := redS x hxS
      have hry := redT y hyT
      rw [if_pos ha.1, if_neg (fun h => hh (Or.inr h))] at hrx
      rw [if_pos ha] at hry
      omega
  have blueDiff (u v) (hadj : G.Adj u v) (hblue : w s(u,v) < 2) : blue u ≠ blue v := by
    suffices ordered : ∀ x y, left x = true → left y = false → G.Adj x y →
        w s(x,y) < 2 → blue x ≠ blue y by
      cases hu : left u <;> cases hv : left v
      · exact (hbip u v hadj (hu.trans hv.symm)).elim
      · apply Ne.symm (ordered v u hv hu hadj.symm ?_)
        simpa [Sym2.eq_swap] using hblue
      · exact ordered u v hu hv hadj hblue
      · exact (hbip u v hadj (hu.trans hv.symm)).elim
    intro x y hx hy hxy hlt
    have hyx : y ≠ x₀ := fun h => Bool.noConfusion (hy.symm.trans (h ▸ hSL x₀ hx₀))
    have evenY : (blue y : ZMod 2) = 0 := by simp [blueCast, parity, hy, hyx]
    by_cases hh : (x ∈ C ∧ left x = true) ∨ (splitPair ∧ x = x₀)
    · intro he
      have h := congrArg (fun k : ℕ => (k : ZMod 2)) he
      simpa [blueCast x, parity, hh, evenY] using h
    · have hxS : x ∈ S := by
        rcases hcover x with h | h | h
        · exact (hh (Or.inl ⟨h,hx⟩)).elim
        · exact h
        · simp [hTR x h] at hx
      have hyT := (hsAdj x hxS y).1 hxy
      have ha : ¬ alt y := by
        intro h
        rw [wS x y hxS hyT, if_pos h] at hlt
        omega
      have hrx := redS x hxS
      have hry := redT y hyT
      have htx := totalS x hxS
      have hty := totalT y hyT
      have hpos := Npos y hyT
      rw [if_neg (fun h => hh (Or.inr h))] at hrx
      rw [if_neg ha] at hry
      by_cases hdiff : different
      · have hnr : ¬ recolor := fun h => hdiff h.2.1
        rw [if_neg hnr] at hrx
        have hne : S.card ≠ T.card := hdiff
        by_cases hp : splitPair ∧ y = y₀
        · simp only [if_pos hp, if_pos hdiff, zero_add, add_zero] at hry
          omega
        · simp only [if_neg hp, if_pos hdiff, zero_add, add_zero] at hry
          omega
      · have heq : S.card = T.card := by simpa [different] using hdiff
        by_cases hrc : recolor
        · rw [if_pos hrc] at hrx
          by_cases hp : splitPair ∧ y = y₀
          · simp only [if_pos hp, if_neg hdiff, zero_add, add_zero] at hry
            omega
          · simp only [if_neg hp, if_neg hdiff, zero_add, add_zero] at hry
            omega
        · rw [if_neg hrc] at hrx
          by_cases hp : splitPair ∧ y = y₀
          · have hnot : (N y₀).card ≠ 1 := fun he => hrc ⟨hp.1, heq, he⟩
            rw [hp.2] at hpos hry hty ⊢
            have hsp : splitPair := hp.1
            simp [hsp, hdiff] at hry
            omega
          · simp [hp, hdiff] at hry
            omega
  exact weight_coloring G w hw redDiff blueDiff

theorem OMA.solution : OMA.R_arxiv_2208_08809_R1.H1 := by
  classical
  intro n G hG ⟨col⟩ hK
  by_cases hn : 3 ≤ n
  swap
  · have noEdge : ∀ x y : Fin n, ¬ G.Adj x y := by
      interval_cases n
      · exact fun x => Fin.elim0 x
      · intro x y
        have hx : x = y := Subsingleton.elim _ _
        exact fun h => G.irrefl (hx ▸ h)
      · intro x y hxy
        have htop : G = ⊤ := by
          have h01 : G.Adj 0 1 := by
            fin_cases x <;> fin_cases y
            · exact False.elim (G.irrefl hxy)
            · exact hxy
            · exact hxy.symm
            · exact False.elim (G.irrefl hxy)
          ext x y
          fin_cases x <;> fin_cases y <;> simp [h01, h01.symm]
        subst G
        exact hK ⟨SimpleGraph.Iso.refl⟩
    exact ⟨fun _ _ => false, fun u v h => (noEdge u v h).elim⟩
  let color : Fin n → Bool := fun v => decide (col v = 0)
  have color_inj : Function.Injective (fun i : Fin 2 => decide (i = 0)) := by decide
  have hbip (x y) (h : G.Adj x y) : color x ≠ color y :=
    fun he => col.valid h (color_inj he)
  by_cases he : Even (Finset.univ.filter fun v => color v = true).card
  · exact parity_coloring G hG color hbip he
  by_cases he' : Even (Finset.univ.filter fun v => color v = false).card
  · exact parity_coloring G hG (fun x => !color x)
      (fun x y h heq => hbip x y h (by simpa using congrArg Bool.not heq))
      (by simpa using he')
  have hnot : ¬ Function.Injective color := by
    intro hinj
    have h := Fintype.card_le_of_injective _ hinj
    simp at h
    omega
  simp only [Function.Injective, not_forall] at hnot
  obtain ⟨a, b, hc, hab⟩ := hnot
  obtain ⟨C, S, T, hC, memT, memS, hS, hT, hst⟩ :=
    twin_block hG hab (fun h => hbip a b h hc)
  obtain ⟨s₀, hs₀⟩ := hS
  obtain ⟨t₀, ht₀⟩ := hT
  let left : Fin n → Bool := fun v => decide (color v = color s₀)
  have left_inj : Function.Injective (fun x : Bool => decide (x = color s₀)) := by
    cases hc : color s₀ <;> decide
  have hbip' (x y) (h : G.Adj x y) : left x ≠ left y := fun eq => hbip x y h (left_inj eq)
  have hTR (y) (hy : y ∈ T) : left y = false := by
    have hne := hbip y s₀ (hst s₀ hs₀ y hy).symm
    simp [left, hne]
  have hSL (x) (hx : x ∈ S) : left x = true := by
    have h := hbip' x t₀ (hst x hx t₀ ht₀)
    rw [hTR t₀ ht₀] at h
    simpa using h
  have sc (x) (hx : x ∈ S) : x ∉ C := ((memS x).1 hx).1
  have st (x) (hx : x ∈ S) : x ∉ T := ((memS x).1 hx).2
  have tc (y) (hy : y ∈ T) : y ∉ C := ((memT y).1 hy).1
  have hcover (x) : x ∈ C ∨ x ∈ S ∨ x ∈ T := by
    by_cases hxc : x ∈ C
    · exact Or.inl hxc
    by_cases hxt : x ∈ T
    · exact Or.inr (Or.inr hxt)
    · exact Or.inr (Or.inl ((memS x).2 ⟨hxc, hxt⟩))
  have hsAdj (x) (hx : x ∈ S) (y) : G.Adj x y ↔ y ∈ T := by
    refine ⟨?_, hst x hx y⟩
    intro h
    rcases hcover y with hy | hy | hy
    · exact (st x hx ((memT x).2 ⟨sc x hx, y, hy, h⟩)).elim
    · exact (hbip' x y h ((hSL x hx).trans (hSL y hy).symm)).elim
    · exact hy
  apply color_from_block G left hbip' C S T hC ⟨s₀, hs₀⟩ ⟨t₀, ht₀⟩
    (Finset.disjoint_left.mpr fun x hx => sc x hx)
    (Finset.disjoint_left.mpr fun x hx => tc x hx)
    (Finset.disjoint_left.mpr fun x hx => st x hx) hcover hSL hTR hsAdj
    (fun y hy => ((memT y).1 hy).2)
  cases hc₀ : color s₀
  · have h := Nat.odd_iff.mpr (show (Finset.univ.filter fun v => color v = false).card % 2 = 1 by
      rw [Nat.even_iff] at he'
      omega)
    simpa [left, hc₀] using h
  · have h := Nat.odd_iff.mpr (show (Finset.univ.filter fun v => color v = true).card % 2 = 1 by
      rw [Nat.even_iff] at he
      omega)
    simpa [left, hc₀] using h
