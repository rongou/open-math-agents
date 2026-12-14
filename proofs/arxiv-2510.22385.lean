import OMAStatements.S_arxiv_2510_22385


namespace Part1Simsun

open OMA.S_arxiv_2510_22385
open scoped Classical

def q0 {n : ℕ} (f : {v : Fin (n + 1) // v ≠ 0} → Fin (n + 1))
    (v : Fin (n + 1)) : Fin (n + 1) :=
  if hv : v = 0 then 0 else f ⟨v, hv⟩

@[simp]
lemma q1 {n : ℕ} (f : {v : Fin (n + 1) // v ≠ 0} → Fin (n + 1)) :
    q0 f 0 = 0 := by
  simp [q0]

@[simp]
lemma q2 {n : ℕ} (f : {v : Fin (n + 1) // v ≠ 0} → Fin (n + 1))
    {v : Fin (n + 1)} (hv : v ≠ 0) :
    q0 f v = f ⟨v, hv⟩ := by
  simp [q0, hv]

lemma q3 {n : ℕ} (f : {v : Fin (n + 1) // v ≠ 0} → Fin (n + 1)) :
    ∀ k : ℕ, (q0 f)^[k] 0 = 0
  | 0 => rfl
  | k + 1 => by simp [Function.iterate_succ_apply, q3 f k]

lemma q4 {n : ℕ} (f : {v : Fin (n + 1) // v ≠ 0} → Fin (n + 1))
    {v : Fin (n + 1)} {k : ℕ} (hk : (q0 f)^[k] v = 0) :
    ∀ m : ℕ, k ≤ m → (q0 f)^[m] v = 0 := by
  intro m hm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  have hadd : (q0 f)^[k + d] v = (q0 f)^[d] ((q0 f)^[k] v) := by
    rw [Nat.add_comm k d, Function.iterate_add_apply]
  rw [hadd, hk, q3]

abbrev q5 (n : ℕ) : Type :=
  {f : {v : Fin (n + 1) // v ≠ 0} → Fin (n + 1) //
    ∀ v : Fin (n + 1), (q0 f)^[n] v = 0}

lemma q6 {n : ℕ} (f : q5 n) (v : Fin (n + 1)) :
    ∃ k : ℕ, (q0 f.1)^[k] v = 0 :=
  ⟨n, f.2 v⟩

noncomputable def q7 {n : ℕ} (f : q5 n) (v : Fin (n + 1)) : ℕ :=
  Nat.find (q6 f v)

lemma q8 {n : ℕ} (f : q5 n) (v : Fin (n + 1)) :
    (q0 f.1)^[q7 f v] v = 0 :=
  Nat.find_spec (q6 f v)

lemma q9 {n : ℕ} (f : q5 n) {v : Fin (n + 1)} {k : ℕ}
    (hk : (q0 f.1)^[k] v = 0) : q7 f v ≤ k :=
  Nat.find_min' (q6 f v) hk

lemma q10 {n : ℕ} (f : q5 n) (v : Fin (n + 1)) :
    q7 f v ≤ n :=
  q9 f (f.2 v)

@[simp]
lemma q11 {n : ℕ} (f : q5 n) : q7 f 0 = 0 :=
  Nat.eq_zero_of_le_zero (q9 f rfl)

lemma q12 {n : ℕ} (f : q5 n) {v : Fin (n + 1)} :
    q7 f v = 0 ↔ v = 0 := by
  constructor
  · intro h
    have hs := q8 f v
    rw [h] at hs
    exact hs
  · rintro rfl
    exact q11 f

lemma q13 {n : ℕ} (f : q5 n) {v : Fin (n + 1)} (hv : v ≠ 0) :
    q7 f (f.1 ⟨v, hv⟩) + 1 = q7 f v := by
  have hpos : 0 < q7 f v :=
    Nat.pos_of_ne_zero fun h => hv ((q12 f).mp h)
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  have hs := q8 f v
  rw [hm, Function.iterate_succ_apply, q2 f.1 hv] at hs
  have hle : q7 f (f.1 ⟨v, hv⟩) ≤ m := q9 f hs
  have hge : m ≤ q7 f (f.1 ⟨v, hv⟩) := by
    by_contra hlt
    have hlt' : q7 f (f.1 ⟨v, hv⟩) < m := Nat.lt_of_not_ge hlt
    have hs2 : (q0 f.1)^[q7 f (f.1 ⟨v, hv⟩) + 1] v = 0 := by
      rw [Function.iterate_succ_apply, q2 f.1 hv]
      exact q8 f (f.1 ⟨v, hv⟩)
    have hle2 := q9 f hs2
    omega
  omega

lemma q14 {n : ℕ} (f : q5 n) {v : Fin (n + 1)} (hv : v ≠ 0) :
    q7 f (f.1 ⟨v, hv⟩) < q7 f v := by
  have := q13 f hv
  omega

lemma q15 {n : ℕ} (f : q5 n) {v : Fin (n + 1)} (hv : v ≠ 0) :
    f.1 ⟨v, hv⟩ ≠ v := by
  intro h
  have hlt := q14 f hv
  rw [h] at hlt
  exact Nat.lt_irrefl _ hlt

lemma q16 {n : ℕ} (f : q5 n) {u v : Fin (n + 1)}
    (hu : u ≠ 0) (hv : v ≠ 0) (huv : f.1 ⟨u, hu⟩ = v) :
    f.1 ⟨v, hv⟩ ≠ u := by
  intro hvu
  have h1 := q14 f hu
  have h2 := q14 f hv
  rw [huv] at h1
  rw [hvu] at h2
  omega

def q17 {n : ℕ} (f : q5 n) : SimpleGraph (Fin (n + 1)) where
  Adj u v := (∃ hu : u ≠ 0, f.1 ⟨u, hu⟩ = v) ∨ (∃ hv : v ≠ 0, f.1 ⟨v, hv⟩ = u)
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun _ h => by
    rcases h with ⟨hv, h⟩ | ⟨hv, h⟩ <;> exact q15 f hv h⟩

lemma q18 {n : ℕ} (f : q5 n) {v : Fin (n + 1)} (hv : v ≠ 0) :
    (q17 f).Adj v (f.1 ⟨v, hv⟩) :=
  Or.inl ⟨hv, rfl⟩

noncomputable def q19 {n : ℕ} (f : q5 n) :
    ∀ (d : ℕ) (v : Fin (n + 1)), q7 f v = d → (q17 f).Walk v 0
  | 0, v, hv => by
      have hv0 : v = 0 := (q12 f).mp hv
      subst hv0
      exact SimpleGraph.Walk.nil
  | d + 1, v, hv => by
      have hv0 : v ≠ 0 := fun h => by
        rw [h, q11] at hv
        omega
      have hd : q7 f (f.1 ⟨v, hv0⟩) = d := by
        have := q13 f hv0
        omega
      exact SimpleGraph.Walk.cons (q18 f hv0)
        (q19 f d (f.1 ⟨v, hv0⟩) hd)

noncomputable def q20 {n : ℕ} (f : q5 n) (v : Fin (n + 1)) :
    (q17 f).Walk v 0 :=
  q19 f (q7 f v) v rfl

lemma q21 {n : ℕ} (f : q5 n) :
    ∀ (d : ℕ) (v u : Fin (n + 1)) (hd : q7 f v = d),
      u ∈ (q19 f d v hd).support ↔ ∃ k : ℕ, k ≤ d ∧ (q0 f.1)^[k] v = u
  | 0, v, u, hd => by
      have hv0 : v = 0 := (q12 f).mp hd
      subst hv0
      simp [q19, eq_comm]
  | d + 1, v, u, hd => by
      have hv0 : v ≠ 0 := fun h => by
        rw [h, q11] at hd
        omega
      have hd' : q7 f (f.1 ⟨v, hv0⟩) = d := by
        have := q13 f hv0
        omega
      simp only [q19, SimpleGraph.Walk.support_cons, List.mem_cons]
      rw [q21 f d (f.1 ⟨v, hv0⟩) u hd']
      constructor
      · rintro (rfl | ⟨k, hk, hiter⟩)
        · exact ⟨0, Nat.zero_le _, rfl⟩
        · exact ⟨k + 1, Nat.succ_le_succ hk, by
            rw [Function.iterate_succ_apply, q2 f.1 hv0]
            exact hiter⟩
      · rintro ⟨k, hk, hiter⟩
        cases k with
        | zero => exact Or.inl hiter.symm
        | succ k =>
            right
            refine ⟨k, Nat.le_of_succ_le_succ hk, ?_⟩
            rw [Function.iterate_succ_apply, q2 f.1 hv0] at hiter
            exact hiter

lemma q22 {n : ℕ} (f : q5 n) (v u : Fin (n + 1)) :
    u ∈ (q20 f v).support ↔ ∃ k : ℕ, (q0 f.1)^[k] v = u := by
  rw [q20, q21]
  constructor
  · rintro ⟨k, _, hk⟩
    exact ⟨k, hk⟩
  · rintro ⟨k, hk⟩
    by_cases hle : k ≤ q7 f v
    · exact ⟨k, hle, hk⟩
    · have hge : q7 f v ≤ k := Nat.le_of_not_ge hle
      have h0 : u = 0 := by
        rw [← hk]
        exact q4 f.1 (q8 f v) k hge
      exact ⟨q7 f v, le_rfl, (q8 f v).trans h0.symm⟩

lemma q23 {n : ℕ} (f : q5 n) :
    ∀ (d : ℕ) (v : Fin (n + 1)) (hd : q7 f v = d),
      (q19 f d v hd).IsPath
  | 0, v, hd => by
      have hv0 : v = 0 := (q12 f).mp hd
      subst hv0
      simp [q19]
  | d + 1, v, hd => by
      have hv0 : v ≠ 0 := fun h => by
        rw [h, q11] at hd
        omega
      have hd' : q7 f (f.1 ⟨v, hv0⟩) = d := by
        have := q13 f hv0
        omega
      refine SimpleGraph.Walk.IsPath.cons (q23 f d (f.1 ⟨v, hv0⟩) hd') ?_
      intro hmem
      rw [q21] at hmem
      obtain ⟨k, hk, hiter⟩ := hmem
      have hdepth : q7 f ((q0 f.1)^[k] (f.1 ⟨v, hv0⟩)) = q7 f v := by
        rw [hiter]
      have hle : q7 f ((q0 f.1)^[k] (f.1 ⟨v, hv0⟩)) ≤ d := by
        have hstep : ∀ (m : ℕ) (x : Fin (n + 1)), q7 f ((q0 f.1)^[m] x) ≤ q7 f x := by
          intro m
          induction m with
          | zero => intro x; simp
          | succ m ih =>
              intro x
              rw [Function.iterate_succ_apply]
              by_cases hx : x = 0
              · subst hx; simp [q3]
              · rw [q2 f.1 hx]
                exact (ih _).trans (q14 f hx).le
        exact (hstep k _).trans hd'.le
      omega

lemma q24 {n : ℕ} (f : q5 n) (v : Fin (n + 1)) :
    (q20 f v).IsPath :=
  q23 f (q7 f v) v rfl

lemma q25 {n : ℕ} (f : q5 n) :
    ∀ (d : ℕ) (v : Fin (n + 1)) (hd : q7 f v = d) (hv : v ≠ 0),
      (q19 f d v hd).snd = f.1 ⟨v, hv⟩
  | 0, v, hd, hv => absurd ((q12 f).mp hd) hv
  | d + 1, v, hd, hv => by
      simp [q19]

lemma q26 {n : ℕ} (f : q5 n) {v : Fin (n + 1)} (hv : v ≠ 0) :
    (q20 f v).snd = f.1 ⟨v, hv⟩ :=
  q25 f (q7 f v) v rfl hv

lemma q27 {n : ℕ} (f : q5 n) : (q17 f).IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨⟨fun u v => ?_⟩, ?_⟩
  · exact (q20 f u).reachable.trans (q20 f v).reachable.symm
  · have hcard : (q17 f).edgeFinset.card = n := by
      have hinj : Function.Injective (fun v : {v : Fin (n + 1) // v ≠ 0} => s(v.1, f.1 v)) := by
        intro u v huv
        rw [Sym2.eq_iff] at huv
        rcases huv with ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact Subtype.ext h1
        · exfalso
          exact q16 f u.2 v.2 h2 h1.symm
      have himg : Finset.image (fun v : {v : Fin (n + 1) // v ≠ 0} => s(v.1, f.1 v))
          Finset.univ = (q17 f).edgeFinset := by
        ext e
        induction e using Sym2.ind with
        | _ u v =>
          rw [Finset.mem_image, SimpleGraph.mem_edgeFinset]
          simp only [Finset.mem_univ, true_and, SimpleGraph.mem_edgeSet]
          constructor
          · rintro ⟨w, hw⟩
            rw [Sym2.eq_iff] at hw
            rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inl ⟨w.2, rfl⟩
            · exact Or.inr ⟨w.2, rfl⟩
          · intro huv
            rcases huv with ⟨hu, rfl⟩ | ⟨hv, rfl⟩
            · exact ⟨⟨u, hu⟩, rfl⟩
            · exact ⟨⟨v, hv⟩, Sym2.eq_swap⟩
      have hcard_dom : (Finset.univ : Finset {v : Fin (n + 1) // v ≠ 0}).card = n := by
        have hbij : (Finset.univ : Finset {v : Fin (n + 1) // v ≠ 0}).card =
            ((Finset.univ : Finset (Fin (n + 1))).erase 0).card := by
          rw [Finset.card_univ, Fintype.card_subtype]
          congr 1
          ext x
          simp
        rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_fin]
        omega
      rw [← himg, Finset.card_image_of_injective _ hinj, hcard_dom]
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin,
      ← SimpleGraph.edgeFinset_card, hcard]

noncomputable def q28 {n : ℕ} (T : SimpleGraph (Fin (n + 1))) (hT : T.IsTree) :
    q5 n :=
  let p : ∀ v : Fin (n + 1), {w : T.Walk v 0 // w.IsPath} := fun v =>
    ⟨(hT.existsUnique_path v 0).choose, (hT.existsUnique_path v 0).choose_spec.1⟩
  let f : {v : Fin (n + 1) // v ≠ 0} → Fin (n + 1) := fun v => (p v.1).1.snd
  have hp_unique : ∀ (v : Fin (n + 1)) (w : T.Walk v 0), w.IsPath → w = (p v).1 := fun v w hw =>
    (hT.existsUnique_path v 0).choose_spec.2 w hw
  have hlen_step : ∀ v : Fin (n + 1),
      (p (q0 f v)).1.length ≤ (p v).1.length - 1 := by
    intro v
    by_cases hv : v = 0
    · subst hv
      have h0 : (p 0).1 = SimpleGraph.Walk.nil := (hp_unique 0 .nil SimpleGraph.Walk.IsPath.nil).symm
      simp [q0, h0]
    · have hnotnil : ¬ (p v).1.Nil := SimpleGraph.Walk.not_nil_of_ne hv
      have htail_path : (p v).1.tail.IsPath := (p v).2.tail
      have htail_eq : (p v).1.tail = (p ((p v).1.snd)).1 := hp_unique _ _ htail_path
      have hlen : (p v).1.tail.length + 1 = (p v).1.length :=
        (p v).1.length_tail_add_one hnotnil
      rw [q2 f hv]
      change (p ((p v).1.snd)).1.length ≤ (p v).1.length - 1
      rw [← htail_eq]
      omega
  have hlen_iter : ∀ (k : ℕ) (v : Fin (n + 1)),
      (p ((q0 f)^[k] v)).1.length ≤ (p v).1.length - k := by
    intro k
    induction k with
    | zero => intro v; simp
    | succ k ih =>
        intro v
        rw [Function.iterate_succ_apply']
        exact (hlen_step _).trans (Nat.sub_le_sub_right (ih v) 1)
  have hlen_le_n : ∀ v : Fin (n + 1), (p v).1.length ≤ n := by
    intro v
    have hnodup : (p v).1.support.Nodup := (p v).2.support_nodup
    have hcard := hnodup.length_le_card
    rw [SimpleGraph.Walk.length_support, Fintype.card_fin] at hcard
    omega
  ⟨f, fun v => by
    have h0 := (hlen_iter n v).trans (Nat.sub_le_sub_right (hlen_le_n v) n)
    simp only [Nat.sub_self, Nat.le_zero] at h0
    generalize hx : (q0 f)^[n] v = x at h0 ⊢
    cases hw : (p x).1 with
    | nil => rfl
    | cons _ _ =>
        rw [hw] at h0
        simp at h0⟩

lemma q29 {n : ℕ} (T : SimpleGraph (Fin (n + 1))) (hT : T.IsTree) :
    q17 (q28 T hT) = T := by
  have hle : q17 (q28 T hT) ≤ T := by
    intro u v huv
    change (∃ hu : u ≠ 0, _) ∨ (∃ hv : v ≠ 0, _) at huv
    rcases huv with ⟨hu, rfl⟩ | ⟨hv, rfl⟩
    · exact ((hT.existsUnique_path u 0).choose).adj_snd (SimpleGraph.Walk.not_nil_of_ne hu)
    · exact (((hT.existsUnique_path v 0).choose).adj_snd (SimpleGraph.Walk.not_nil_of_ne hv)).symm
  have hsub : (q17 (q28 T hT)).edgeFinset ⊆ T.edgeFinset :=
    SimpleGraph.edgeFinset_mono hle
  have hcard1 : (q17 (q28 T hT)).edgeFinset.card = n := by
    have ht := (q27 (q28 T hT)).card_edgeFinset
    rw [Fintype.card_fin] at ht
    omega
  have hcard2 : T.edgeFinset.card = n := by
    have ht := hT.card_edgeFinset
    rw [Fintype.card_fin] at ht
    omega
  have heq : (q17 (q28 T hT)).edgeFinset = T.edgeFinset :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  exact SimpleGraph.edgeFinset_inj.mp heq

lemma q30 {n : ℕ} (f : q5 n) :
    q28 (q17 f) (q27 f) = f := by
  apply Subtype.ext
  funext v
  have hpath := q24 f v.1
  have huniq := ((q27 f).existsUnique_path v.1 0).unique
    ((q27 f).existsUnique_path v.1 0).choose_spec.1 hpath
  unfold q28
  dsimp only
  rw [huniq]
  exact q26 f v.2

noncomputable def q31 (n : ℕ) :
    {T : SimpleGraph (Fin (n + 1)) // T.IsTree} ≃ q5 n where
  toFun T := q28 T.1 T.2
  invFun f := ⟨q17 f, q27 f⟩
  left_inv T := Subtype.ext (q29 T.1 T.2)
  right_inv f := q30 f

noncomputable def q32 {n : ℕ} (f : q5 n) : ℕ :=
  ((Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))).filter fun p =>
    0 < p.1 ∧ p.1 < p.2 ∧ ∃ k : ℕ, (q0 f.1)^[k] p.1 = p.2).card

noncomputable def q33 {n : ℕ} (f : q5 n) : ℕ :=
  ((Finset.univ : Finset (Fin (n + 1))).filter fun v =>
    v ≠ 0 ∧ ∀ w : {w : Fin (n + 1) // w ≠ 0}, f.1 w ≠ v).card

lemma q34 {n : ℕ} (f : q5 n) :
    treeInv (q17 f) = q32 f := by
  unfold treeInv q32
  congr 1
  ext ⟨i, j⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_congr_right_iff]
  intro _ _
  constructor
  · rintro ⟨w, hw, hj⟩
    have huniq := ((q27 f).existsUnique_path i 0).unique hw (q24 f i)
    rw [huniq] at hj
    exact (q22 f i j).mp hj
  · intro hj
    exact ⟨q20 f i, q24 f i, (q22 f i j).mpr hj⟩

lemma q35 {n : ℕ} (f : q5 n) {v : Fin (n + 1)} (hv : v ≠ 0) :
    (q17 f).degree v = 1 ↔ ∀ w : {w : Fin (n + 1) // w ≠ 0}, f.1 w ≠ v := by
  have hmem : ∀ x : Fin (n + 1), x ∈ (q17 f).neighborFinset v ↔
      x = f.1 ⟨v, hv⟩ ∨ ∃ w : {w : Fin (n + 1) // w ≠ 0}, f.1 w = v ∧ w.1 = x := by
    intro x
    rw [SimpleGraph.mem_neighborFinset]
    change ((∃ hv' : v ≠ 0, f.1 ⟨v, hv'⟩ = x) ∨ (∃ hx : x ≠ 0, f.1 ⟨x, hx⟩ = v)) ↔ _
    constructor
    · rintro (⟨_, rfl⟩ | ⟨hx, hfx⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨x, hx⟩, hfx, rfl⟩
    · rintro (rfl | ⟨w, hfw, rfl⟩)
      · exact Or.inl ⟨hv, rfl⟩
      · exact Or.inr ⟨w.2, hfw⟩
  have hset : (q17 f).neighborFinset v =
      insert (f.1 ⟨v, hv⟩)
        ((Finset.univ.filter fun w : {w : Fin (n + 1) // w ≠ 0} => f.1 w = v).image Subtype.val) := by
    ext x
    rw [hmem, Finset.mem_insert, Finset.mem_image]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hnotmem : f.1 ⟨v, hv⟩ ∉
      (Finset.univ.filter fun w : {w : Fin (n + 1) // w ≠ 0} => f.1 w = v).image Subtype.val := by
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    rintro ⟨w, hfw, hw⟩
    exact q16 f hv w.2 hw.symm hfw
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hset, Finset.card_insert_of_notMem hnotmem,
    Finset.card_image_of_injective _ Subtype.coe_injective]
  constructor
  · intro h w hfw
    have h0 : (Finset.univ.filter fun w : {w : Fin (n + 1) // w ≠ 0} => f.1 w = v).card = 0 := by
      omega
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
    exact h0 (Finset.mem_univ w) hfw
  · intro h
    have h0 : Finset.univ.filter (fun w : {w : Fin (n + 1) // w ≠ 0} => f.1 w = v) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro w _
      exact h w
    rw [h0, Finset.card_empty]

lemma q36 {n : ℕ} (f : q5 n) :
    treeLeaves (q17 f) = q33 f := by
  unfold treeLeaves q33
  congr 1
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_congr_right_iff]
  intro hv
  exact q35 f hv

lemma q37 (n : ℕ) (q : ℤ) :
    treeInvEnum n q =
      ∑ f : q5 n,
        Polynomial.C (q ^ q32 f) * Polynomial.X ^ (q33 f - 1) := by
  unfold treeInvEnum
  rw [Finset.sum_subtype (Finset.univ.filter SimpleGraph.IsTree)
    (p := SimpleGraph.IsTree) (fun _ => by simp)]
  refine Fintype.sum_equiv (q31 n) _ _ fun T => ?_
  have hEq : q17 (q31 n T) = T.1 := q29 T.1 T.2
  rw [← q34 (q31 n T), ← q36 (q31 n T), hEq]

lemma q38 (q : ℤ) : treeInvEnum 0 q = 1 := by
  rw [q37]
  let f0 : q5 0 :=
    ⟨fun v => absurd (Fin.eq_zero v.1) v.2, fun v => by simp [Fin.eq_zero v]⟩
  have huniq : ∀ f : q5 0, f = f0 := fun f => by
    apply Subtype.ext
    funext v
    exact absurd (Fin.eq_zero v.1) v.2
  rw [Fintype.sum_eq_single f0 (fun f hf => absurd (huniq f) hf)]
  have hinv : q32 f0 = 0 := by
    unfold q32
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨i, j⟩ _ ⟨hi, _⟩
    have hi0 : i = 0 := Fin.eq_zero i
    subst hi0
    exact lt_irrefl _ hi
  have hleaves : q33 f0 = 0 := by
    unfold q33
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro v _ ⟨hv, _⟩
    exact hv (Fin.eq_zero v)
  simp [hinv, hleaves]

lemma q39 {n : ℕ} (f : q5 n) (v : Fin (n + 1)) :
    ∀ k : ℕ, k ≤ q7 f v → q7 f ((q0 f.1)^[k] v) + k = q7 f v
  | 0, _ => by simp
  | k + 1, hk => by
      have ih := q39 f v k (Nat.le_of_succ_le hk)
      have hne : (q0 f.1)^[k] v ≠ 0 := by
        intro h0
        rw [h0, q11] at ih
        omega
      rw [Function.iterate_succ_apply', q2 f.1 hne]
      have hp := q13 f hne
      omega

lemma q40 (m : ℕ) : (1 : Fin (m + 2)) ≠ 0 := by
  intro h
  have := congrArg Fin.val h
  simp [Nat.mod_eq_of_lt (show 1 < m + 2 by omega)] at this

noncomputable def q41 {n : ℕ} (f : q5 n) (v : Fin (n + 1))
    (_hv : v ≠ 0) : Fin (n + 1) :=
  (q0 f.1)^[q7 f v - 1] v

lemma q42 {n : ℕ} (f : q5 n) {v : Fin (n + 1)} (hv : v ≠ 0) :
    0 < q7 f v :=
  Nat.pos_of_ne_zero fun h => hv ((q12 f).mp h)

lemma q43 {n : ℕ} (f : q5 n) (v : Fin (n + 1)) (hv : v ≠ 0) :
    q7 f (q41 f v hv) = 1 := by
  have hpos := q42 f hv
  have hit := q39 f v (q7 f v - 1) (Nat.sub_le _ _)
  change q7 f (q41 f v hv) + (q7 f v - 1) = q7 f v at hit
  omega

lemma q44 {n : ℕ} (f : q5 n) (v : Fin (n + 1)) (hv : v ≠ 0) :
    q41 f v hv ≠ 0 := by
  intro h0
  have h1 := q43 f v hv
  rw [h0, q11] at h1
  omega

lemma q45 {n : ℕ} (f : q5 n) (v : Fin (n + 1)) (hv : v ≠ 0) :
    f.1 ⟨q41 f v hv, q44 f v hv⟩ = 0 := by
  rw [← q12 f]
  have hp := q13 f (q44 f v hv)
  rw [q43] at hp
  omega

lemma q46 {n : ℕ} (f : q5 n) {v : Fin (n + 1)} (hv : v ≠ 0)
    (hf0 : f.1 ⟨v, hv⟩ = 0) : q41 f v hv = v := by
  have hp := q13 f hv
  rw [hf0, q11] at hp
  unfold q41
  have h1 : q7 f v - 1 = 0 := by omega
  rw [h1, Function.iterate_zero_apply]

lemma q47 {n : ℕ} (f : q5 n) {v : Fin (n + 1)} (hv : v ≠ 0)
    (hp : f.1 ⟨v, hv⟩ ≠ 0) :
    q41 f (f.1 ⟨v, hv⟩) hp = q41 f v hv := by
  unfold q41
  have hdp := q13 f hv
  have hpos : 0 < q7 f (f.1 ⟨v, hv⟩) := q42 f hp
  have heq : q7 f v - 1 = (q7 f (f.1 ⟨v, hv⟩) - 1) + 1 := by omega
  rw [heq, Function.iterate_succ_apply, q2 f.1 hv]

lemma q48 {n : ℕ} (f : q5 n) {v : Fin (n + 1)} (hv : v ≠ 0) :
    ∀ (k : ℕ) (hk : (q0 f.1)^[k] v ≠ 0),
      q41 f ((q0 f.1)^[k] v) hk = q41 f v hv
  | 0, _ => rfl
  | k + 1, hk => by
      have hk' : (q0 f.1)^[k] v ≠ 0 := by
        intro h0
        rw [Function.iterate_succ_apply', h0, q1] at hk
        exact hk rfl
      have ih := q48 f hv k hk'
      rw [← ih]
      have hk2 : q0 f.1 ((q0 f.1)^[k] v) ≠ 0 := by
        simpa [Function.iterate_succ_apply'] using hk
      have h3 : f.1 ⟨(q0 f.1)^[k] v, hk'⟩ ≠ 0 := by
        simpa [q2 f.1 hk'] using hk2
      have h4 : q41 f (f.1 ⟨(q0 f.1)^[k] v, hk'⟩) h3 =
          q41 f ((q0 f.1)^[k] v) hk' := q47 f hk' h3
      have heq_val : ((q0 f.1)^[k + 1] v) = f.1 ⟨(q0 f.1)^[k] v, hk'⟩ := by
        rw [Function.iterate_succ_apply', q2 f.1 hk']
      have hcongr : ∀ {a b : Fin (n + 1)} (ha : a ≠ 0) (hb : b ≠ 0), a = b →
          q41 f a ha = q41 f b hb := by
        intro a b ha hb hab
        subst hab
        rfl
      exact (hcongr hk h3 heq_val).trans h4

lemma q49 {n : ℕ} (f : q5 n) (v : Fin (n + 1)) (hv : v ≠ 0) :
    ∃ k : ℕ, (q0 f.1)^[k] v = q41 f v hv :=
  ⟨q7 f v - 1, rfl⟩

lemma q50 {n : ℕ} (f : q5 n) {r : Fin (n + 1)}
    (hr : r ≠ 0) (hfr : f.1 ⟨r, hr⟩ = 0) :
    ∀ k : ℕ, (q0 f.1)^[k] r = if k = 0 then r else 0
  | 0 => rfl
  | k + 1 => by
      rw [Function.iterate_succ_apply, q2 f.1 hr, hfr, q3]
      simp

lemma q51 {k : ℕ} (f : q5 (k + 1)) : 1 ≤ q33 f := by
  let r := q41 f 1 (q40 k)
  have hfr : f.1 ⟨r, q44 f 1 (q40 k)⟩ = 0 :=
    q45 f 1 (q40 k)
  let s : Finset (Fin (k + 2)) := (Finset.image f.1 Finset.univ).erase 0
  let t : Finset (Fin (k + 2)) := Finset.univ.filter (· ≠ 0)
  have h0mem : (0 : Fin (k + 2)) ∈ Finset.image f.1 Finset.univ :=
    Finset.mem_image.mpr ⟨⟨r, q44 f 1 (q40 k)⟩, Finset.mem_univ _, hfr⟩
  have hsub : s ⊆ t := by
    intro x hx
    simp only [s, Finset.mem_erase, t, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hx.1
  have hcard_t : t.card = k + 1 := by
    have ht : t = Finset.univ.erase (0 : Fin (k + 2)) := by
      ext x
      simp [t, Finset.mem_erase]
    rw [ht, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_fin]
    omega
  have hcard_s : s.card < t.card := by
    have hs : s.card + 1 = (Finset.image f.1 Finset.univ).card :=
      Finset.card_erase_add_one h0mem
    have himg : (Finset.image f.1 Finset.univ).card ≤
        (Finset.univ : Finset {v : Fin (k + 2) // v ≠ 0}).card :=
      Finset.card_image_le
    have hdom : (Finset.univ : Finset {v : Fin (k + 2) // v ≠ 0}).card = k + 1 := by
      rw [Finset.card_univ, Fintype.card_subtype]
      have heq : Finset.univ.filter (fun v : Fin (k + 2) => v ≠ 0) = t := rfl
      rw [heq, hcard_t]
    omega
  obtain ⟨v, hvt, hvs⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_s
  have hv0 : v ≠ 0 := (Finset.mem_filter.mp hvt).2
  have hvnot : ∀ w : {w : Fin (k + 2) // w ≠ 0}, f.1 w ≠ v := by
    intro w hfw
    apply hvs
    rw [Finset.mem_erase, Finset.mem_image]
    exact ⟨hv0, ⟨w, Finset.mem_univ _, hfw⟩⟩
  exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv0, hvnot⟩⟩

noncomputable def q52 {m : ℕ} (f : q5 (m + 1)) : Finset (Fin (m + 2)) :=
  Finset.univ.filter fun v => ∃ hv : v ≠ 0, q41 f v hv = q41 f 1 (q40 m)

lemma q53 {m : ℕ} (f : q5 (m + 1)) : (0 : Fin (m + 2)) ∉ q52 f := by
  simp [q52]

lemma q54 {m : ℕ} (f : q5 (m + 1)) : (1 : Fin (m + 2)) ∈ q52 f := by
  simp [q52]

lemma q55 {m : ℕ} (f : q5 (m + 1)) :
    q41 f 1 (q40 m) ∈ q52 f := by
  simp only [q52, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨q44 f 1 (q40 m),
    q46 f (q44 f 1 (q40 m))
      (q45 f 1 (q40 m))⟩

lemma q56 {m : ℕ} (f : q5 (m + 1)) {v : Fin (m + 2)}
    (hvC : v ∈ q52 f) (hvr : v ≠ q41 f 1 (q40 m)) :
    ∃ hv : v ≠ 0, f.1 ⟨v, hv⟩ ∈ q52 f := by
  obtain ⟨hv, hrc⟩ := (Finset.mem_filter.mp hvC).2
  refine ⟨hv, ?_⟩
  have hne0 : f.1 ⟨v, hv⟩ ≠ 0 := by
    intro hf0
    apply hvr
    rw [← hrc, q46 f hv hf0]
  simp only [q52, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨hne0, (q47 f hv hne0).trans hrc⟩

lemma q57 {m : ℕ} (f : q5 (m + 1)) {v : Fin (m + 2)}
    (hvC : v ∉ q52 f) (hv : v ≠ 0) : f.1 ⟨v, hv⟩ ∉ q52 f := by
  intro hfC
  obtain ⟨hne0, hrc⟩ := (Finset.mem_filter.mp hfC).2
  apply hvC
  simp only [q52, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨hv, (q47 f hv hne0).symm.trans hrc⟩

noncomputable def q58 {m i : ℕ} (C : Finset (Fin (m + 2))) (hC : C.card = i + 1)
    (r : Fin (m + 2)) (hr : r ∈ C) : ↥C ≃ Fin (i + 1) :=
  let Cr := C.erase r
  have hCr : Cr.card = i := by
    have hadd : (C.erase r).card + 1 = C.card := Finset.card_erase_add_one hr
    change (C.erase r).card = i
    omega
  let iso : Fin i ≃o ↥Cr := Cr.orderIsoOfFin hCr
  { toFun := fun x =>
      if hx : x.1 = r then 0
      else (iso.symm ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩).succ
    invFun := Fin.cases ⟨r, hr⟩ fun k => ⟨(iso k).1, Finset.mem_of_mem_erase (iso k).2⟩
    left_inv := fun x => by
      by_cases hx : x.1 = r
      · simp [hx]
        exact Subtype.ext hx.symm
      · simp [hx]
    right_inv := fun k => by
      refine Fin.cases ?_ ?_ k
      · simp
      · intro j
        have hne : (iso j).1 ≠ r := Finset.ne_of_mem_erase (iso j).2
        simp [hne] }

@[simp]
lemma q59 {m i : ℕ} {C : Finset (Fin (m + 2))} (hC : C.card = i + 1)
    {r : Fin (m + 2)} (hr : r ∈ C) : q58 C hC r hr ⟨r, hr⟩ = 0 := by
  simp [q58]

lemma q60 {m i : ℕ} {C : Finset (Fin (m + 2))} (hC : C.card = i + 1)
    {r : Fin (m + 2)} (hr : r ∈ C) (x : ↥C) : q58 C hC r hr x = 0 ↔ x.1 = r := by
  constructor
  · intro hx
    by_contra hne
    simp [q58, hne] at hx
  · intro hx
    have : x = ⟨r, hr⟩ := Subtype.ext hx
    rw [this, q59]

@[simp]
lemma q61 {m i : ℕ} {C : Finset (Fin (m + 2))} (hC : C.card = i + 1)
    {r : Fin (m + 2)} (hr : r ∈ C) : (q58 C hC r hr).symm 0 = ⟨r, hr⟩ := by
  simp [q58]

lemma q62 {m i : ℕ} {C : Finset (Fin (m + 2))} (hC : C.card = i + 1)
    {r : Fin (m + 2)} (hr : r ∈ C) {x y : ↥C} (hx : x.1 ≠ r) (hy : y.1 ≠ r) :
    q58 C hC r hr x < q58 C hC r hr y ↔ x.1 < y.1 := by
  simp only [q58, Equiv.coe_fn_mk, hx, hy, ↓reduceDIte, Fin.succ_lt_succ_iff]
  exact OrderIso.lt_iff_lt _

lemma q63 (i : ℕ) :
    ∑ k ∈ Finset.range (i + 1), (-1 : ℤ) ^ k = if Even i then 1 else 0 := by
  induction i with
  | zero => simp
  | succ i ih =>
      rw [Finset.sum_range_succ, ih]
      by_cases he : Even i
      · have hodd : ¬ Even (i + 1) := by simpa [Nat.even_add_one] using he
        have hpow : (-1 : ℤ) ^ (i + 1) = -1 := by
          rw [pow_succ, he.neg_one_pow]
          ring
        simp [he, hodd, hpow]
      · have he2 : Even (i + 1) := by simpa [Nat.even_add_one] using he
        have hpow : (-1 : ℤ) ^ (i + 1) = 1 := he2.neg_one_pow
        simp [he, he2, hpow]

lemma q64 {m i : ℕ} {C : Finset (Fin (m + 2))} (hC : C.card = i + 1) :
    ∑ r ∈ C, ((-1 : ℤ) ^ (C.filter (· < r)).card) = if Even i then 1 else 0 := by
  let iso : Fin (i + 1) ≃o ↥C := C.orderIsoOfFin hC
  have hsum : ∑ r ∈ C, ((-1 : ℤ) ^ (C.filter (· < r)).card) =
      ∑ k : Fin (i + 1), ((-1 : ℤ) ^ (C.filter (· < (iso k).1)).card) := by
    rw [Finset.sum_subtype C (p := (· ∈ C)) (fun _ => Iff.rfl)]
    exact (Fintype.sum_equiv iso.toEquiv _ _ (fun _ => rfl)).symm
  rw [hsum]
  have hcard : ∀ k : Fin (i + 1), (C.filter (· < (iso k).1)).card = k.1 := by
    intro k
    have hset : C.filter (· < (iso k).1) =
        Finset.image (fun j : Fin (i + 1) => (iso j).1) (Finset.univ.filter (· < k)) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨hxC, hxlt⟩
        refine ⟨iso.symm ⟨x, hxC⟩, ?_, by simp⟩
        rw [← iso.lt_iff_lt]
        simpa using Subtype.coe_lt_coe.mp hxlt
      · rintro ⟨j, hj, rfl⟩
        refine ⟨(iso j).2, ?_⟩
        exact Subtype.coe_lt_coe.mpr (iso.lt_iff_lt.mpr hj)
    have hinj : Function.Injective (fun j : Fin (i + 1) => (iso j).1) :=
      Subtype.coe_injective.comp iso.injective
    rw [hset, Finset.card_image_of_injective _ hinj]
    have hsub : (Finset.univ.filter fun j : Fin (i + 1) => j < k) =
        (Finset.range k.1).attach.image fun j => ⟨j.1, lt_trans (Finset.mem_range.mp j.2) k.2⟩ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Fin.ext_iff]
      constructor
      · intro hj
        exact ⟨⟨j.1, Finset.mem_range.mpr hj⟩, rfl⟩
      · rintro ⟨a, ha⟩
        exact Fin.lt_def.mpr (by rw [← ha]; exact Finset.mem_range.mp a.2)
    rw [hsub, Finset.card_image_of_injective _ (fun a b h => by
      simp only [Fin.mk.injEq] at h
      exact Subtype.ext h), Finset.card_attach, Finset.card_range]
  simp_rw [hcard]
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => (-1 : ℤ) ^ k) (i + 1)]
  exact q63 i

noncomputable def q65 {m i : ℕ} (C : Finset (Fin (m + 2)))
    (hR : (Finset.univ \ C).card = m - i + 1) :
    {v : Fin (m + 2) // v ∉ C} ≃o Fin (m - i + 1) :=
  let R := Finset.univ \ C
  let iso : Fin (m - i + 1) ≃o ↥R := R.orderIsoOfFin hR
  let eSub : {v : Fin (m + 2) // v ∉ C} ≃o ↥R :=
    { toFun := fun x => ⟨x.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, x.2⟩⟩
      invFun := fun x => ⟨x.1, (Finset.mem_sdiff.mp x.2).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  eSub.trans iso.symm

lemma q66 {m i : ℕ} {C : Finset (Fin (m + 2))} (h0 : (0 : Fin (m + 2)) ∉ C)
    (hR : (Finset.univ \ C).card = m - i + 1) :
    q65 C hR ⟨0, h0⟩ = 0 := by
  refine le_antisymm ?_ (Fin.zero_le _)
  have hle : q65 C hR ⟨0, h0⟩ ≤ (q65 C hR) ((q65 C hR).symm 0) := by
    rw [OrderIso.le_iff_le]
    exact Fin.zero_le _
  simpa using hle

lemma q67 {m i : ℕ} {C : Finset (Fin (m + 2))} (h0 : (0 : Fin (m + 2)) ∉ C)
    (hR : (Finset.univ \ C).card = m - i + 1) (x : {v : Fin (m + 2) // v ∉ C}) :
    q65 C hR x = 0 ↔ x.1 = 0 := by
  constructor
  · intro hx
    rw [← q66 h0 hR] at hx
    exact congrArg Subtype.val ((q65 C hR).injective hx)
  · intro hx
    have : x = ⟨0, h0⟩ := Subtype.ext hx
    rw [this, q66 h0 hR]

lemma q68 {m i : ℕ} {C : Finset (Fin (m + 2))}
    (hR : (Finset.univ \ C).card = m - i + 1) {x y : {v : Fin (m + 2) // v ∉ C}} :
    q65 C hR x < q65 C hR y ↔ x.1 < y.1 :=
  (q65 C hR).lt_iff_lt

noncomputable def q69 {m i : ℕ} (C : Finset (Fin (m + 2))) (h0 : (0 : Fin (m + 2)) ∉ C)
    (hC : C.card = i + 1) (hR : (Finset.univ \ C).card = m - i + 1)
    (r : Fin (m + 2)) (hr : r ∈ C)
    (f₁ : q5 i) (f₂ : q5 (m - i))
    (v : {v : Fin (m + 2) // v ≠ 0}) : Fin (m + 2) :=
  if hvC : v.1 ∈ C then
    if hvr : v.1 = r then 0
    else
      let u : Fin (i + 1) := q58 C hC r hr ⟨v.1, hvC⟩
      have hu : u ≠ 0 := by
        intro hu0
        exact hvr ((q60 hC hr ⟨v.1, hvC⟩).mp hu0)
      ((q58 C hC r hr).symm (f₁.1 ⟨u, hu⟩)).1
  else
    let u : Fin (m - i + 1) := q65 C hR ⟨v.1, hvC⟩
    have hu : u ≠ 0 := by
      intro hu0
      exact v.2 ((q67 h0 hR ⟨v.1, hvC⟩).mp hu0)
    ((q65 C hR).symm (f₂.1 ⟨u, hu⟩)).1

lemma q70 {m i : ℕ} (C : Finset (Fin (m + 2))) (h0 : (0 : Fin (m + 2)) ∉ C)
    (hC : C.card = i + 1) (hR : (Finset.univ \ C).card = m - i + 1)
    (r : Fin (m + 2)) (hr : r ∈ C) (f₁ : q5 i) (f₂ : q5 (m - i))
    {v : Fin (m + 2)} (hvC : v ∉ C) :
    ∀ k : ℕ, (q0 (q69 C h0 hC hR r hr f₁ f₂))^[k] v =
      ((q65 C hR).symm ((q0 f₂.1)^[k] (q65 C hR ⟨v, hvC⟩))).1
  | 0 => by simp
  | k + 1 => by
      rw [Function.iterate_succ_apply', q70 C h0 hC hR r hr f₁ f₂ hvC k,
        Function.iterate_succ_apply']
      set y := (q0 f₂.1)^[k] (q65 C hR ⟨v, hvC⟩)
      set x := (q65 C hR).symm y
      have hxC : x.1 ∉ C := x.2
      by_cases hy : y = 0
      · have hx0 : x.1 = 0 := by
          rw [← q67 h0 hR x]
          simp [x, hy]
        have hsymm0 : ((q65 C hR).symm 0).1 = 0 := by
          rw [← q66 h0 hR]
          simp
        simp [hy, hx0, hsymm0]
      · have hx0 : x.1 ≠ 0 := by
          intro h
          apply hy
          have h' := (q67 h0 hR x).mpr h
          simpa [x] using h'
        rw [q2 _ hx0, q2 _ hy]
        simp [q69, hxC, x, y]

lemma q71 {m i : ℕ} (C : Finset (Fin (m + 2))) (h0 : (0 : Fin (m + 2)) ∉ C)
    (hC : C.card = i + 1) (hR : (Finset.univ \ C).card = m - i + 1)
    (r : Fin (m + 2)) (hr : r ∈ C) (f₁ : q5 i) (f₂ : q5 (m - i))
    {v : Fin (m + 2)} (hvC : v ∈ C) :
    ∀ k : ℕ,
      (k ≤ q7 f₁ (q58 C hC r hr ⟨v, hvC⟩) →
        (q0 (q69 C h0 hC hR r hr f₁ f₂))^[k] v =
          ((q58 C hC r hr).symm ((q0 f₁.1)^[k] (q58 C hC r hr ⟨v, hvC⟩))).1) ∧
      (q7 f₁ (q58 C hC r hr ⟨v, hvC⟩) < k →
        (q0 (q69 C h0 hC hR r hr f₁ f₂))^[k] v = 0)
  | 0 => by
      simp
  | k + 1 => by
      have ih := q71 C h0 hC hR r hr f₁ f₂ hvC k
      constructor
      · intro hk
        have ih_le := ih.1 (Nat.le_of_succ_le hk)
        rw [Function.iterate_succ_apply', ih_le, Function.iterate_succ_apply']
        set y := (q0 f₁.1)^[k] (q58 C hC r hr ⟨v, hvC⟩)
        set x := (q58 C hC r hr).symm y
        have hdy : q7 f₁ y + k = q7 f₁ (q58 C hC r hr ⟨v, hvC⟩) :=
          q39 f₁ _ k (Nat.le_of_succ_le hk)
        have hy0 : y ≠ 0 := by
          intro h
          rw [h, q11] at hdy
          omega
        have hx0 : x.1 ≠ 0 := fun h => h0 (h ▸ x.2)
        have hxr : x.1 ≠ r := by
          intro h
          apply hy0
          have h' := (q60 hC hr x).mpr h
          simpa [x] using h'
        rw [q2 _ hx0, q2 _ hy0]
        simp [q69, x.2, hxr, x, y]
      · intro hk
        by_cases hlt : q7 f₁ (q58 C hC r hr ⟨v, hvC⟩) < k
        · rw [Function.iterate_succ_apply', ih.2 hlt, q1]
        · have heq : k = q7 f₁ (q58 C hC r hr ⟨v, hvC⟩) := by omega
          have ih_le := ih.1 heq.le
          rw [Function.iterate_succ_apply', ih_le, heq, q8 f₁, q61]
          have hr0 : r ≠ 0 := fun h => h0 (h ▸ hr)
          rw [q2 _ hr0]
          simp [q69, hr]

noncomputable def q72 {m i : ℕ} (_hi : i ≤ m)
    (C : Finset (Fin (m + 2))) (h0 : (0 : Fin (m + 2)) ∉ C)
    (hC : C.card = i + 1) (hR : (Finset.univ \ C).card = m - i + 1)
    (r : Fin (m + 2)) (hr : r ∈ C)
    (f₁ : q5 i) (f₂ : q5 (m - i)) : q5 (m + 1) :=
  ⟨q69 C h0 hC hR r hr f₁ f₂, fun v => by
    by_cases hvC : v ∈ C
    · have hle : q7 f₁ (q58 C hC r hr ⟨v, hvC⟩) ≤ i := q10 f₁ _
      have hlt : q7 f₁ (q58 C hC r hr ⟨v, hvC⟩) < m + 1 := by omega
      exact (q71 C h0 hC hR r hr f₁ f₂ hvC (m + 1)).2 hlt
    · rw [q70 C h0 hC hR r hr f₁ f₂ hvC]
      have hle : m - i ≤ m + 1 := by omega
      have hiter : (q0 f₂.1)^[m + 1] (q65 C hR ⟨v, hvC⟩) = 0 :=
        q4 f₂.1 (f₂.2 _) (m + 1) hle
      rw [hiter]
      rw [← q66 h0 hR]
      simp⟩

lemma q73 {m i : ℕ} (hi : i ≤ m)
    (C : Finset (Fin (m + 2))) (h0 : (0 : Fin (m + 2)) ∉ C)
    (hC : C.card = i + 1) (hR : (Finset.univ \ C).card = m - i + 1)
    (r : Fin (m + 2)) (hr : r ∈ C)
    (f₁ : q5 i) (f₂ : q5 (m - i))
    {v : Fin (m + 2)} (hvC : v ∈ C) :
    q7 (q72 hi C h0 hC hR r hr f₁ f₂) v =
      q7 f₁ (q58 C hC r hr ⟨v, hvC⟩) + 1 := by
  let F := q72 hi C h0 hC hR r hr f₁ f₂
  let d := q7 f₁ (q58 C hC r hr ⟨v, hvC⟩)
  have hit0 : (q0 F.1)^[d + 1] v = 0 :=
    (q71 C h0 hC hR r hr f₁ f₂ hvC (d + 1)).2 (Nat.lt_succ_self d)
  have hitd : (q0 F.1)^[d] v = r := by
    change (q0 (q69 C h0 hC hR r hr f₁ f₂))^[d] v = r
    rw [(q71 C h0 hC hR r hr f₁ f₂ hvC d).1 le_rfl]
    change ((q58 C hC r hr).symm ((q0 f₁.1)^[q7 f₁ (q58 C hC r hr ⟨v, hvC⟩)] _)).1 = r
    rw [q8 f₁, q61]
  have hr0 : r ≠ 0 := fun h => h0 (h ▸ hr)
  refine le_antisymm (q9 F hit0) ?_
  by_contra hlt
  have hle : q7 F v ≤ d := Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)
  have h0' : (q0 F.1)^[d] v = 0 := q4 F.1 (q8 F v) d hle
  rw [hitd] at h0'
  exact hr0 h0'

lemma q74 {m i : ℕ} (hi : i ≤ m)
    (C : Finset (Fin (m + 2))) (h0 : (0 : Fin (m + 2)) ∉ C)
    (hC : C.card = i + 1) (hR : (Finset.univ \ C).card = m - i + 1)
    (r : Fin (m + 2)) (hr : r ∈ C)
    (f₁ : q5 i) (f₂ : q5 (m - i))
    {v : Fin (m + 2)} (hvC : v ∈ C) (hv : v ≠ 0) :
    q41 (q72 hi C h0 hC hR r hr f₁ f₂) v hv = r := by
  unfold q41
  rw [q73 hi C h0 hC hR r hr f₁ f₂ hvC, Nat.add_sub_cancel]
  change (q0 (q69 C h0 hC hR r hr f₁ f₂))^[q7 f₁ (q58 C hC r hr ⟨v, hvC⟩)] v = r
  rw [(q71 C h0 hC hR r hr f₁ f₂ hvC _).1 le_rfl, q8 f₁,
    q61]

lemma q75 {m i : ℕ} (hi : i ≤ m)
    (C : Finset (Fin (m + 2))) (h0 : (0 : Fin (m + 2)) ∉ C)
    (hC : C.card = i + 1) (hR : (Finset.univ \ C).card = m - i + 1)
    (r : Fin (m + 2)) (hr : r ∈ C)
    (f₁ : q5 i) (f₂ : q5 (m - i))
    {v : Fin (m + 2)} (hvC : v ∉ C) (hv : v ≠ 0) :
    q41 (q72 hi C h0 hC hR r hr f₁ f₂) v hv ∉ C := by
  unfold q41
  change (q0 (q69 C h0 hC hR r hr f₁ f₂))^[
    q7 (q72 hi C h0 hC hR r hr f₁ f₂) v - 1] v ∉ C
  rw [q70 C h0 hC hR r hr f₁ f₂ hvC]
  exact ((q65 C hR).symm _).2

lemma q76 {m i : ℕ} (hi : i ≤ m)
    (C : Finset (Fin (m + 2))) (h0 : (0 : Fin (m + 2)) ∉ C) (h1 : (1 : Fin (m + 2)) ∈ C)
    (hC : C.card = i + 1) (hR : (Finset.univ \ C).card = m - i + 1)
    (r : Fin (m + 2)) (hr : r ∈ C)
    (f₁ : q5 i) (f₂ : q5 (m - i)) :
    q52 (q72 hi C h0 hC hR r hr f₁ f₂) = C := by
  have hrc1 : q41 (q72 hi C h0 hC hR r hr f₁ f₂) 1 (q40 m) = r :=
    q74 hi C h0 hC hR r hr f₁ f₂ h1 (q40 m)
  ext v
  simp only [q52, Finset.mem_filter, Finset.mem_univ, true_and, hrc1]
  constructor
  · rintro ⟨hv, hrc⟩
    by_contra hvC
    have hnot := q75 hi C h0 hC hR r hr f₁ f₂ hvC hv
    rw [hrc] at hnot
    exact hnot hr
  · intro hvC
    have hv0 : v ≠ 0 := fun h => h0 (h ▸ hvC)
    exact ⟨hv0, q74 hi C h0 hC hR r hr f₁ f₂ hvC hv0⟩

abbrev q77 (m : ℕ) : Type := {C : Finset (Fin (m + 2)) // (0 : Fin (m + 2)) ∉ C ∧ (1 : Fin (m + 2)) ∈ C}

lemma q78 {m : ℕ} (C : q77 m) : 1 ≤ C.1.card :=
  Finset.card_pos.mpr ⟨1, C.2.2⟩

lemma q79 {m : ℕ} (C : q77 m) : C.1.card ≤ m + 1 := by
  have hsub : C.1 ⊆ Finset.univ.erase (0 : Fin (m + 2)) := by
    intro v hv
    exact Finset.mem_erase.mpr ⟨fun h => C.2.1 (h ▸ hv), Finset.mem_univ _⟩
  calc
    C.1.card ≤ (Finset.univ.erase (0 : Fin (m + 2))).card := Finset.card_mono hsub
    _ = m + 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_fin]
        omega

def q80 {m : ℕ} (C : q77 m) : ℕ := C.1.card - 1

lemma q81 {m : ℕ} (C : q77 m) : q80 C ≤ m := by
  have h := q79 C
  unfold q80
  omega

lemma q82 {m : ℕ} (C : q77 m) : C.1.card = q80 C + 1 := by
  have h := q78 C
  unfold q80
  omega

lemma q83 {m : ℕ} (C : q77 m) :
    (Finset.univ \ C.1).card = m - q80 C + 1 := by
  have hsub : C.1 ⊆ Finset.univ := Finset.subset_univ _
  rw [Finset.card_sdiff_of_subset hsub, Finset.card_fin, q82 C]
  have := q81 C
  omega

noncomputable def q84 {m : ℕ} (F : q5 (m + 1)) :
    q5 (q80 ⟨q52 F, q53 F, q54 F⟩) :=
  let C : q77 m := ⟨q52 F, q53 F, q54 F⟩
  let i := q80 C
  have hC : C.1.card = i + 1 := q82 C
  let r := q41 F 1 (q40 m)
  have hr : r ∈ C.1 := q55 F
  let f1Fun : {u : Fin (i + 1) // u ≠ 0} → Fin (i + 1) := fun u =>
    let x := (q58 C.1 hC r hr).symm u.1
    have hxr : x.1 ≠ r := fun h => u.2 (by
      have := (q60 hC hr x).mpr h
      simpa [x] using this)
    have hxcl := q56 F x.2 hxr
    q58 C.1 hC r hr ⟨F.1 ⟨x.1, hxcl.1⟩, hxcl.2⟩
  have hiter_rel : ∀ (u : Fin (i + 1)) (k : ℕ),
      k ≤ q7 F ((q58 C.1 hC r hr).symm u).1 - 1 →
      (q0 F.1)^[k] ((q58 C.1 hC r hr).symm u).1 ∈ C.1 ∧
        ∀ (hk : (q0 F.1)^[k] ((q58 C.1 hC r hr).symm u).1 ∈ C.1),
          (q0 f1Fun)^[k] u = q58 C.1 hC r hr ⟨(q0 F.1)^[k] ((q58 C.1 hC r hr).symm u).1, hk⟩ := by
    intro u k
    induction k with
    | zero =>
        intro _
        refine ⟨((q58 C.1 hC r hr).symm u).2, fun hk => ?_⟩
        simp
    | succ k ih =>
        intro hk_le
        have ih' := ih (Nat.le_of_succ_le hk_le)
        set x := ((q58 C.1 hC r hr).symm u).1
        have hkC : (q0 F.1)^[k] x ∈ C.1 := ih'.1
        have hk_eq := ih'.2 hkC
        have hd_k : q7 F ((q0 F.1)^[k] x) + k = q7 F x :=
          q39 F x k (by omega)
        have hne0_k : (q0 F.1)^[k] x ≠ 0 := by
          intro h
          rw [h, q11] at hd_k
          omega
        have hrc_k : q41 F ((q0 F.1)^[k] x) hne0_k = r :=
          ((Finset.mem_filter.mp hkC).2).choose_spec
        have hner_k : (q0 F.1)^[k] x ≠ r := by
          intro heq
          have hd1 := q43 F ((q0 F.1)^[k] x) hne0_k
          rw [hrc_k, ← heq] at hd1
          omega
        have hk_fun_ne0 : (q0 f1Fun)^[k] u ≠ 0 := by
          rw [hk_eq]
          intro h
          exact hner_k ((q60 hC hr ⟨_, hkC⟩).mp h)
        have hxcl := q56 F hkC hner_k
        have hmem_succ : (q0 F.1)^[k + 1] x ∈ C.1 := by
          rw [Function.iterate_succ_apply', q2 F.1 hne0_k]
          exact hxcl.2
        refine ⟨hmem_succ, fun hk' => ?_⟩
        rw [Function.iterate_succ_apply', q2 f1Fun hk_fun_ne0]
        have hf1_eq : f1Fun ⟨(q0 f1Fun)^[k] u, hk_fun_ne0⟩ =
            f1Fun ⟨q58 C.1 hC r hr ⟨(q0 F.1)^[k] x, hkC⟩, fun h =>
              hner_k ((q60 hC hr ⟨_, hkC⟩).mp h)⟩ :=
          congrArg f1Fun (Subtype.ext hk_eq)
        rw [hf1_eq]
        simp only [f1Fun, Equiv.symm_apply_apply]
        congr 1
        apply Subtype.ext
        dsimp only
        rw [← q2 F.1 hne0_k]
        exact (Function.iterate_succ_apply' (q0 F.1) k x).symm
  ⟨f1Fun, fun u => by
    let x := ((q58 C.1 hC r hr).symm u).1
    have hxC : x ∈ C.1 := ((q58 C.1 hC r hr).symm u).2
    have hx0 : x ≠ 0 := by
      intro h
      rw [h] at hxC
      exact C.2.1 hxC
    have hpd_pos : 0 < q7 F x := q42 F hx0
    have hpd_le : q7 F x ≤ i + 1 := by
      let g : Fin (q7 F x) → Fin (m + 2) := fun j => (q0 F.1)^[j.1] x
      have hinj : Function.Injective g := by
        intro a b hab
        have ha : q7 F (g a) + a.1 = q7 F x := q39 F x a.1 a.2.le
        have hb : q7 F (g b) + b.1 = q7 F x := q39 F x b.1 b.2.le
        rw [hab] at ha
        exact Fin.ext (by omega)
      have hsub : Finset.image g Finset.univ ⊆ C.1 := by
        intro y hy
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
        have hj : j.1 < q7 F x := j.2
        have hle_j : j.1 ≤ q7 F ((q58 C.1 hC r hr).symm u).1 - 1 := by
          change j.1 ≤ q7 F x - 1
          omega
        exact (hiter_rel u j.1 hle_j).1
      have hcard := (Finset.card_mono hsub).trans hC.le
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at hcard
      exact hcard
    have hrel := hiter_rel u (q7 F x - 1) le_rfl
    have heq_r : (q0 F.1)^[q7 F x - 1] x = r := by
      have hrc := ((Finset.mem_filter.mp hxC).2).choose_spec
      exact hrc
    have hit0 : (q0 f1Fun)^[q7 F x - 1] u = 0 := by
      rw [hrel.2 hrel.1]
      exact (q60 hC hr ⟨_, hrel.1⟩).mpr heq_r
    exact q4 f1Fun hit0 i (by omega)⟩

noncomputable def q85 {m : ℕ} (F : q5 (m + 1)) :
    q5 (m - q80 ⟨q52 F, q53 F, q54 F⟩) :=
  let C : q77 m := ⟨q52 F, q53 F, q54 F⟩
  let i := q80 C
  have hR : (Finset.univ \ C.1).card = m - i + 1 := q83 C
  let f2Fun : {u : Fin (m - i + 1) // u ≠ 0} → Fin (m - i + 1) := fun u =>
    let x := (q65 C.1 hR).symm u.1
    have hx0 : x.1 ≠ 0 := fun h => u.2 (by simpa [x] using (q67 C.2.1 hR x).mpr h)
    have hnot : F.1 ⟨x.1, hx0⟩ ∉ C.1 := q57 F x.2 hx0
    q65 C.1 hR ⟨F.1 ⟨x.1, hx0⟩, hnot⟩
  have hiter_rel : ∀ (u : Fin (m - i + 1)) (k : ℕ),
      (q0 F.1)^[k] ((q65 C.1 hR).symm u).1 ∉ C.1 ∧
        ∀ (hk : (q0 F.1)^[k] ((q65 C.1 hR).symm u).1 ∉ C.1),
          (q0 f2Fun)^[k] u = q65 C.1 hR ⟨(q0 F.1)^[k] ((q65 C.1 hR).symm u).1, hk⟩ := by
    intro u k
    induction k with
    | zero =>
        refine ⟨((q65 C.1 hR).symm u).2, fun hk => ?_⟩
        simp only [Function.iterate_zero_apply]
        exact (OrderIso.apply_symm_apply (q65 C.1 hR) u).symm
    | succ k ih =>
        set x := ((q65 C.1 hR).symm u).1
        have hknotC : (q0 F.1)^[k] x ∉ C.1 := ih.1
        have hk_eq := ih.2 hknotC
        by_cases h0_k : (q0 F.1)^[k] x = 0
        · have hsucc0 : (q0 F.1)^[k + 1] x = 0 := by
            rw [Function.iterate_succ_apply', h0_k, q1]
          have hfun0 : (q0 f2Fun)^[k] u = 0 := by
            rw [hk_eq]
            exact (q67 C.2.1 hR ⟨_, hknotC⟩).mpr h0_k
          refine ⟨by rw [hsucc0]; exact C.2.1, fun hk' => ?_⟩
          rw [Function.iterate_succ_apply', hfun0, q1]
          exact ((q67 C.2.1 hR ⟨_, hk'⟩).mpr hsucc0).symm
        · have hsucc_notC : (q0 F.1)^[k + 1] x ∉ C.1 := by
            rw [Function.iterate_succ_apply', q2 F.1 h0_k]
            exact q57 F hknotC h0_k
          have hfun_ne0 : (q0 f2Fun)^[k] u ≠ 0 := by
            rw [hk_eq]
            intro h
            exact h0_k ((q67 C.2.1 hR ⟨_, hknotC⟩).mp h)
          refine ⟨hsucc_notC, fun hk' => ?_⟩
          rw [Function.iterate_succ_apply', q2 f2Fun hfun_ne0]
          have hf2_eq : f2Fun ⟨(q0 f2Fun)^[k] u, hfun_ne0⟩ =
              f2Fun ⟨q65 C.1 hR ⟨(q0 F.1)^[k] x, hknotC⟩, fun h =>
                h0_k ((q67 C.2.1 hR ⟨_, hknotC⟩).mp h)⟩ :=
            congrArg f2Fun (Subtype.ext hk_eq)
          rw [hf2_eq]
          simp only [f2Fun, OrderIso.symm_apply_apply]
          congr 1
          apply Subtype.ext
          dsimp only
          rw [← q2 F.1 h0_k]
          exact (Function.iterate_succ_apply' (q0 F.1) k x).symm
  ⟨f2Fun, fun u => by
    let x := ((q65 C.1 hR).symm u).1
    have hxnotC : x ∉ C.1 := ((q65 C.1 hR).symm u).2
    have hpd_le : q7 F x ≤ m - i := by
      let g : Fin (q7 F x + 1) → Fin (m + 2) := fun j => (q0 F.1)^[j.1] x
      have hinj : Function.Injective g := by
        intro a b hab
        have ha : q7 F (g a) + a.1 = q7 F x := q39 F x a.1 (by omega)
        have hb : q7 F (g b) + b.1 = q7 F x := q39 F x b.1 (by omega)
        rw [hab] at ha
        exact Fin.ext (by omega)
      have hsub : Finset.image g Finset.univ ⊆ Finset.univ \ C.1 := by
        intro y hy
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (hiter_rel u j.1).1⟩
      have hcard := (Finset.card_mono hsub).trans hR.le
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at hcard
      omega
    have hrel := hiter_rel u (q7 F x)
    have hit0 : (q0 f2Fun)^[q7 F x] u = 0 := by
      rw [hrel.2 hrel.1]
      exact (q67 C.2.1 hR ⟨_, hrel.1⟩).mpr (q8 F x)
    exact q4 f2Fun hit0 (m - i) hpd_le⟩

noncomputable def q86 {m : ℕ}
    (x : Σ (C : q77 m) (_r : ↥C.1),
      q5 (q80 C) × q5 (m - q80 C)) : q5 (m + 1) :=
  q72 (q81 x.1) x.1.1 x.1.2.1 (q82 x.1)
    (q83 x.1) x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2

lemma q87 (m : ℕ) :
    Function.Bijective (q86 (m := m)) := by
  constructor
  · rintro ⟨C₁, r₁, f₁, g₁⟩ ⟨C₂, r₂, f₂, g₂⟩ hEq
    have hC1 : q52 (q86 ⟨C₁, r₁, f₁, g₁⟩) = C₁.1 :=
      q76 (q81 C₁) C₁.1 C₁.2.1 C₁.2.2
        (q82 C₁) (q83 C₁) r₁.1 r₁.2 f₁ g₁
    have hC2 : q52 (q86 ⟨C₂, r₂, f₂, g₂⟩) = C₂.1 :=
      q76 (q81 C₂) C₂.1 C₂.2.1 C₂.2.2
        (q82 C₂) (q83 C₂) r₂.1 r₂.2 f₂ g₂
    have hC : C₁ = C₂ := by
      apply Subtype.ext
      have h12 : q52 (q86 ⟨C₁, r₁, f₁, g₁⟩) =
          q52 (q86 ⟨C₂, r₂, f₂, g₂⟩) := congrArg q52 hEq
      rw [hC1, hC2] at h12
      exact h12
    subst hC
    have hr1 : q41 (q86 ⟨C₁, r₁, f₁, g₁⟩) 1 (q40 m) = r₁.1 :=
      q74 (q81 C₁) C₁.1 C₁.2.1
        (q82 C₁) (q83 C₁) r₁.1 r₁.2 f₁ g₁ C₁.2.2 (q40 m)
    have hr2 : q41 (q86 ⟨C₁, r₂, f₂, g₂⟩) 1 (q40 m) = r₂.1 :=
      q74 (q81 C₁) C₁.1 C₁.2.1
        (q82 C₁) (q83 C₁) r₂.1 r₂.2 f₂ g₂ C₁.2.2 (q40 m)
    have hr : r₁ = r₂ := by
      apply Subtype.ext
      have h12 : q41 (q86 ⟨C₁, r₁, f₁, g₁⟩) 1 (q40 m) =
          q41 (q86 ⟨C₁, r₂, f₂, g₂⟩) 1 (q40 m) :=
        congrArg (fun F => q41 F 1 (q40 m)) hEq
      rw [hr1, hr2] at h12
      exact h12
    subst hr
    have hf : f₁ = f₂ := by
      apply Subtype.ext
      funext u
      let x := (q58 C₁.1 (q82 C₁) r₁.1 r₁.2).symm u.1
      have hx0 : x.1 ≠ 0 := by
        intro h
        exact C₁.2.1 (by convert x.2; exact h.symm)
      have hxr : x.1 ≠ r₁.1 := fun h => u.2 (by
        have := (q60 (q82 C₁) r₁.2 x).mpr h
        simpa [x] using this)
      have hv := congrArg (fun F : q5 (m + 1) => F.1 ⟨x.1, hx0⟩) hEq
      simp only [q86, q72, q69, x.2, hxr, ↓reduceDIte] at hv
      have hu_eq : u.1 = q58 C₁.1 (q82 C₁) r₁.1 r₁.2 ⟨x.1, x.2⟩ :=
        ((q58 C₁.1 (q82 C₁) r₁.1 r₁.2).apply_symm_apply u.1).symm
      have hu_sub : u = ⟨q58 C₁.1 (q82 C₁) r₁.1 r₁.2 ⟨x.1, x.2⟩, by
          rw [← hu_eq]; exact u.2⟩ := Subtype.ext hu_eq
      rw [hu_sub]
      have hv' : (q58 C₁.1 (q82 C₁) r₁.1 r₁.2).symm
            (f₁.1 ⟨q58 C₁.1 (q82 C₁) r₁.1 r₁.2 ⟨x.1, x.2⟩, by
              rw [← hu_eq]; exact u.2⟩) =
          (q58 C₁.1 (q82 C₁) r₁.1 r₁.2).symm
            (f₂.1 ⟨q58 C₁.1 (q82 C₁) r₁.1 r₁.2 ⟨x.1, x.2⟩, by
              rw [← hu_eq]; exact u.2⟩) :=
        Subtype.ext hv
      exact (q58 C₁.1 (q82 C₁) r₁.1 r₁.2).symm.injective hv'
    have hg : g₁ = g₂ := by
      apply Subtype.ext
      funext u
      let x := (q65 C₁.1 (q83 C₁)).symm u.1
      have hx0 : x.1 ≠ 0 := by
        intro h
        apply u.2
        simpa [x] using (q67 C₁.2.1 (q83 C₁) x).mpr h
      have hv := congrArg (fun F : q5 (m + 1) => F.1 ⟨x.1, hx0⟩) hEq
      simp only [q86, q72, q69, x.2, ↓reduceDIte] at hv
      have hu_eq : u.1 = q65 C₁.1 (q83 C₁) ⟨x.1, x.2⟩ :=
        ((q65 C₁.1 (q83 C₁)).apply_symm_apply u.1).symm
      have hu_sub : u = ⟨q65 C₁.1 (q83 C₁) ⟨x.1, x.2⟩, by
          rw [← hu_eq]; exact u.2⟩ := Subtype.ext hu_eq
      rw [hu_sub]
      have hv' : (q65 C₁.1 (q83 C₁)).symm
            (g₁.1 ⟨q65 C₁.1 (q83 C₁) ⟨x.1, x.2⟩, by
              rw [← hu_eq]; exact u.2⟩) =
          (q65 C₁.1 (q83 C₁)).symm
            (g₂.1 ⟨q65 C₁.1 (q83 C₁) ⟨x.1, x.2⟩, by
              rw [← hu_eq]; exact u.2⟩) :=
        Subtype.ext hv
      exact (q65 C₁.1 (q83 C₁)).symm.injective hv'
    subst hf
    subst hg
    rfl
  · intro F
    let C : q77 m := ⟨q52 F, q53 F, q54 F⟩
    let r : ↥C.1 := ⟨q41 F 1 (q40 m), q55 F⟩
    refine ⟨⟨C, r, q84 F, q85 F⟩, ?_⟩
    apply Subtype.ext
    funext v
    unfold q86 q72 q69
    dsimp only
    by_cases hvC : v.1 ∈ C.1
    · simp only [hvC, ↓reduceDIte]
      split_ifs with hvr
      · have hv_eq : v = ⟨q41 F 1 (q40 m),
            q44 F 1 (q40 m)⟩ := Subtype.ext hvr
        rw [hv_eq]
        exact (q45 F 1 (q40 m)).symm
      · let y := (q58 (q52 F) (q82 ⟨q52 F, q53 F,
            q54 F⟩) (q41 F 1 (q40 m)) (q55 F)).symm
            (q58 C.1 (q82 C) r.1 r.2 ⟨v.1, hvC⟩)
        have hy_eq : y = ⟨v.1, hvC⟩ := by
          dsimp only [y, C, r]
          exact Equiv.symm_apply_apply _ _
        have hy0 : y.1 ≠ 0 := by
          rw [congrArg Subtype.val hy_eq]
          exact v.2
        have hF_eq : F.1 ⟨y.1, hy0⟩ = F.1 v :=
          congrArg F.1 (Subtype.ext (congrArg Subtype.val hy_eq : y.1 = v.1))
        have hF_sub : (⟨F.1 ⟨y.1, hy0⟩, (q56 F y.2 (fun h => hvr (by
            rw [← (congrArg Subtype.val hy_eq : y.1 = v.1), h]))).2⟩ : ↥(q52 F)) =
            ⟨F.1 v, (q56 F hvC hvr).2⟩ := Subtype.ext hF_eq
        change ((q58 C.1 (q82 C) r.1 r.2).symm
          (q58 (q52 F) (q82 ⟨q52 F, q53 F, q54 F⟩)
            (q41 F 1 (q40 m)) (q55 F)
            ⟨F.1 ⟨y.1, hy0⟩, _⟩)).1 = F.1 v
        rw [hF_sub]
        dsimp only [C, r]
        rw [Equiv.symm_apply_apply]
    · simp only [hvC, ↓reduceDIte]
      let y := (q65 (q52 F) (q83 ⟨q52 F, q53 F,
          q54 F⟩)).symm (q65 C.1 (q83 C) ⟨v.1, hvC⟩)
      have hy_eq : y = ⟨v.1, hvC⟩ := by
        dsimp only [y, C]
        exact OrderIso.symm_apply_apply _ _
      have hy0 : y.1 ≠ 0 := by
        rw [congrArg Subtype.val hy_eq]
        exact v.2
      have hF_eq : F.1 ⟨y.1, hy0⟩ = F.1 v :=
        congrArg F.1 (Subtype.ext (congrArg Subtype.val hy_eq : y.1 = v.1))
      have hF_sub : (⟨F.1 ⟨y.1, hy0⟩, q57 F y.2 hy0⟩ :
          {u : Fin (m + 2) // u ∉ q52 F}) =
          ⟨F.1 v, q57 F hvC v.2⟩ := Subtype.ext hF_eq
      change ((q65 C.1 (q83 C)).symm
        (q65 (q52 F) (q83 ⟨q52 F, q53 F, q54 F⟩)
          ⟨F.1 ⟨y.1, hy0⟩, _⟩)).1 = F.1 v
      rw [hF_sub]
      dsimp only [C]
      rw [OrderIso.symm_apply_apply]

noncomputable def q88 (m : ℕ) :
    (Σ (C : q77 m) (_r : ↥C.1),
      q5 (q80 C) × q5 (m - q80 C)) ≃ q5 (m + 1) :=
  Equiv.ofBijective q86 (q87 m)

lemma q89 {k : ℕ} (hk : 1 ≤ k) (f : q5 k) :
    ∃ w : {w : Fin (k + 1) // w ≠ 0}, f.1 w = 0 := by
  have h1 : (⟨1, by omega⟩ : Fin (k + 1)) ≠ 0 := by
    intro h
    have := congrArg Fin.val h
    simp at this
  exact ⟨⟨q41 f ⟨1, by omega⟩ h1, q44 f ⟨1, by omega⟩ h1⟩,
    q45 f ⟨1, by omega⟩ h1⟩

lemma q90 {k : ℕ} (hk : 1 ≤ k) (f : q5 k) :
    1 ≤ q33 f := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact q51 f

lemma q91 {m : ℕ} (C : q77 m) (r : ↥C.1)
    (f₁ : q5 (q80 C)) (f₂ : q5 (m - q80 C)) :
    q32 (q72 (q81 C) C.1 C.2.1 (q82 C)
      (q83 C) r.1 r.2 f₁ f₂) =
      (C.1.filter (· < r.1)).card + q32 f₁ + q32 f₂ := by
  let F := q72 (q81 C) C.1 C.2.1 (q82 C)
    (q83 C) r.1 r.2 f₁ f₂
  let q114 : Fin (m + 2) × Fin (m + 2) → Prop := fun p =>
    0 < p.1 ∧ p.1 < p.2 ∧ ∃ k : ℕ, (q0 F.1)^[k] p.1 = p.2
  let s1 := (Finset.univ : Finset (Fin (m + 2) × Fin (m + 2))).filter fun p =>
    q114 p ∧ p.1 ∈ C.1 ∧ p.2 = r.1
  let s2 := (Finset.univ : Finset (Fin (m + 2) × Fin (m + 2))).filter fun p =>
    q114 p ∧ p.1 ∈ C.1 ∧ p.2 ∈ C.1 ∧ p.2 ≠ r.1
  let s3 := (Finset.univ : Finset (Fin (m + 2) × Fin (m + 2))).filter fun p =>
    q114 p ∧ p.1 ∉ C.1 ∧ p.2 ∉ C.1
  have hpart : Finset.univ.filter q114 = s1 ∪ s2 ∪ s3 := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, s1, s2, s3]
    constructor
    · intro hp
      by_cases h1 : p.1 ∈ C.1
      · by_cases h2 : p.2 ∈ C.1
        · by_cases h2r : p.2 = r.1
          · exact Or.inl (Or.inl ⟨hp, h1, h2r⟩)
          · exact Or.inl (Or.inr ⟨hp, h1, h2, h2r⟩)
        · exfalso
          obtain ⟨k, hk⟩ := hp.2.2
          have hp2_ne0 : p.2 ≠ 0 := ne_of_gt (lt_trans hp.1 hp.2.1)
          by_cases hkle : k ≤ q7 f₁ (q58 C.1 (q82 C) r.1 r.2 ⟨p.1, h1⟩)
          · have hmem := (q71 C.1 C.2.1 (q82 C)
              (q83 C) r.1 r.2 f₁ f₂ h1 k).1 hkle
            change (q0 F.1)^[k] p.1 = _ at hmem
            rw [hk] at hmem
            rw [hmem] at h2
            exact h2 ((q58 C.1 (q82 C) r.1 r.2).symm _).2
          · have hgt : q7 f₁ (q58 C.1 (q82 C) r.1 r.2 ⟨p.1, h1⟩) < k := by omega
            have hz := (q71 C.1 C.2.1 (q82 C)
              (q83 C) r.1 r.2 f₁ f₂ h1 k).2 hgt
            change (q0 F.1)^[k] p.1 = 0 at hz
            rw [hk] at hz
            exact hp2_ne0 hz
      · by_cases h2 : p.2 ∈ C.1
        · exfalso
          obtain ⟨k, hk⟩ := hp.2.2
          have hnot := q70 C.1 C.2.1 (q82 C)
            (q83 C) r.1 r.2 f₁ f₂ h1 k
          change (q0 F.1)^[k] p.1 = _ at hnot
          rw [hk] at hnot
          rw [hnot] at h2
          exact ((q65 C.1 (q83 C)).symm _).2 h2
        · exact Or.inr ⟨hp, h1, h2⟩
    · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
  have hd12 : Disjoint s1 s2 := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_filter, s1, s2] at hp1 hp2
    exact hp2.2.2.2.2 hp1.2.2.2
  have hd123 : Disjoint (s1 ∪ s2) s3 := by
    rw [Finset.disjoint_left]
    intro p hp12 hp3
    simp only [Finset.mem_union, Finset.mem_filter, s1, s2, s3] at hp12 hp3
    rcases hp12 with hp1 | hp2
    · exact hp3.2.2.1 hp1.2.2.1
    · exact hp3.2.2.1 hp2.2.2.1
  have hs1 : s1.card = (C.1.filter (· < r.1)).card := by
    refine Finset.card_bij (fun p _ => p.1) (fun p hp => ?_) (fun p hp q hq heq => ?_)
      (fun x hx => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, s1] at hp
      exact Finset.mem_filter.mpr ⟨hp.2.1, hp.2.2 ▸ hp.1.2.1⟩
    · simp only [Finset.mem_filter, s1] at hp hq
      exact Prod.ext heq (hp.2.2.2.trans hq.2.2.2.symm)
    · simp only [Finset.mem_filter] at hx
      refine ⟨(x, r.1), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, s1, q114]
      have hx0 : 0 < x := Fin.pos_of_ne_zero fun h => C.2.1 (h ▸ hx.1)
      refine ⟨⟨hx0, hx.2, q7 f₁ (q58 C.1 (q82 C) r.1 r.2 ⟨x, hx.1⟩), ?_⟩,
        hx.1, trivial⟩
      change (q0 (q69 C.1 C.2.1 (q82 C) (q83 C)
        r.1 r.2 f₁ f₂))^[q7 f₁ (q58 C.1 (q82 C) r.1 r.2 ⟨x, hx.1⟩)] x = r.1
      rw [(q71 C.1 C.2.1 (q82 C) (q83 C)
        r.1 r.2 f₁ f₂ hx.1 _).1 le_rfl, q8 f₁, q61]
  have hs2 : s2.card = q32 f₁ := by
    refine Finset.card_bij
      (fun p hp =>
        (q58 C.1 (q82 C) r.1 r.2 ⟨p.1, ((Finset.mem_filter.mp hp).2).2.1⟩,
         q58 C.1 (q82 C) r.1 r.2 ⟨p.2, ((Finset.mem_filter.mp hp).2).2.2.1⟩))
      (fun p hp => ?_) (fun p hp q hq heq => ?_) (fun uv huv => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, s2, q114] at hp ⊢
      rcases hp with ⟨⟨hp0, hplt, k, hk⟩, hp1C, hp2C, hp2r⟩
      have hp1r : p.1 ≠ r.1 := by
        intro h1r
        have hr0 : r.1 ≠ 0 := by
          intro h
          exact C.2.1 (by convert r.2; exact h.symm)
        have hfr : F.1 ⟨r.1, hr0⟩ = 0 := by
          change q69 C.1 C.2.1 (q82 C) (q83 C)
            r.1 r.2 f₁ f₂ ⟨r.1, hr0⟩ = 0
          simp [q69, r.2]
        have hit := q50 F hr0 hfr k
        rw [← h1r, hk] at hit
        split_ifs at hit with hk0
        · rw [hit] at hplt
          exact lt_irrefl _ hplt
        · rw [hit] at hplt
          exact not_lt_of_ge (Fin.zero_le _) hplt
      have hu0 : 0 < q58 C.1 (q82 C) r.1 r.2 ⟨p.1, hp1C⟩ :=
        Fin.pos_of_ne_zero fun h => hp1r ((q60 (q82 C) r.2 ⟨p.1, hp1C⟩).mp h)
      have huv_lt : q58 C.1 (q82 C) r.1 r.2 ⟨p.1, hp1C⟩ <
          q58 C.1 (q82 C) r.1 r.2 ⟨p.2, hp2C⟩ :=
        (q62 (q82 C) r.2 hp1r hp2r).mpr hplt
      have hkle : k ≤ q7 f₁ (q58 C.1 (q82 C) r.1 r.2 ⟨p.1, hp1C⟩) := by
        by_contra hgt
        have hgt' : q7 f₁ (q58 C.1 (q82 C) r.1 r.2 ⟨p.1, hp1C⟩) < k := by omega
        have hz := (q71 C.1 C.2.1 (q82 C)
          (q83 C) r.1 r.2 f₁ f₂ hp1C k).2 hgt'
        change (q0 F.1)^[k] p.1 = 0 at hz
        rw [hk] at hz
        exact C.2.1 (by convert hp2C; exact hz.symm)
      have hmem := (q71 C.1 C.2.1 (q82 C)
        (q83 C) r.1 r.2 f₁ f₂ hp1C k).1 hkle
      change (q0 F.1)^[k] p.1 = _ at hmem
      rw [hk] at hmem
      refine ⟨hu0, huv_lt, k, ?_⟩
      have heq_sub : ((q58 C.1 (q82 C) r.1 r.2).symm
          ((q0 f₁.1)^[k] (q58 C.1 (q82 C) r.1 r.2 ⟨p.1, hp1C⟩))) = ⟨p.2, hp2C⟩ :=
        Subtype.ext hmem.symm
      rw [← heq_sub, Equiv.apply_symm_apply]
    · simp only [Prod.mk.injEq] at heq
      have h1 := congrArg Subtype.val ((q58 C.1 (q82 C) r.1 r.2).injective heq.1)
      have h2 := congrArg Subtype.val ((q58 C.1 (q82 C) r.1 r.2).injective heq.2)
      exact Prod.ext h1 h2
    · rcases uv with ⟨u, v⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at huv
      rcases huv with ⟨hu0, huv_lt, k, hk⟩
      let x := (q58 C.1 (q82 C) r.1 r.2).symm u
      let y := (q58 C.1 (q82 C) r.1 r.2).symm v
      have hx_ne : x.1 ≠ r.1 := by
        intro h
        have h0' : u = 0 := by
          have := (q60 (q82 C) r.2 x).mpr h
          simpa [x] using this
        rw [h0'] at hu0
        exact lt_irrefl _ hu0
      have hy_ne : y.1 ≠ r.1 := by
        intro h
        have h0' : v = 0 := by
          have := (q60 (q82 C) r.2 y).mpr h
          simpa [y] using this
        rw [h0'] at huv_lt
        exact not_lt_of_ge (Fin.zero_le u) huv_lt
      have hx0 : 0 < x.1 := Fin.pos_of_ne_zero fun h => C.2.1 (by convert x.2; exact h.symm)
      have hxy_lt : x.1 < y.1 := by
        rw [← q62 (q82 C) r.2 hx_ne hy_ne]
        simpa [x, y] using huv_lt
      have hkle : k ≤ q7 f₁ (q58 C.1 (q82 C) r.1 r.2 x) := by
        by_contra hgt
        have hle : q7 f₁ u ≤ k := by
          simpa [x] using Nat.le_of_not_ge hgt
        have hz : (q0 f₁.1)^[k] u = 0 := q4 f₁.1 (q8 f₁ u) k hle
        rw [hk] at hz
        rw [hz] at huv_lt
        exact not_lt_of_ge (Fin.zero_le u) huv_lt
      have hiter : (q0 F.1)^[k] x.1 = y.1 := by
        change (q0 (q69 C.1 C.2.1 (q82 C) (q83 C)
          r.1 r.2 f₁ f₂))^[k] x.1 = y.1
        rw [(q71 C.1 C.2.1 (q82 C) (q83 C)
          r.1 r.2 f₁ f₂ x.2 k).1 hkle]
        have hx_eq : q58 C.1 (q82 C) r.1 r.2 ⟨x.1, x.2⟩ = u :=
          (q58 C.1 (q82 C) r.1 r.2).apply_symm_apply u
        rw [hx_eq, hk]
      refine ⟨(x.1, y.1), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, s2, q114]
        exact ⟨⟨hx0, hxy_lt, k, hiter⟩, x.2, y.2, hy_ne⟩
      · simp [x, y]
  have hs3 : s3.card = q32 f₂ := by
    refine Finset.card_bij
      (fun p hp =>
        (q65 C.1 (q83 C) ⟨p.1, ((Finset.mem_filter.mp hp).2).2.1⟩,
         q65 C.1 (q83 C) ⟨p.2, ((Finset.mem_filter.mp hp).2).2.2⟩))
      (fun p hp => ?_) (fun p hp q hq heq => ?_) (fun uv huv => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, s3, q114] at hp ⊢
      rcases hp with ⟨⟨hp0, hplt, k, hk⟩, hp1nC, hp2nC⟩
      have hu0 : 0 < q65 C.1 (q83 C) ⟨p.1, hp1nC⟩ := by
        rw [← q66 C.2.1 (q83 C), q68]
        exact hp0
      have huv_lt : q65 C.1 (q83 C) ⟨p.1, hp1nC⟩ <
          q65 C.1 (q83 C) ⟨p.2, hp2nC⟩ := by
        rw [q68]
        exact hplt
      have hnot := q70 C.1 C.2.1 (q82 C)
        (q83 C) r.1 r.2 f₁ f₂ hp1nC k
      change (q0 F.1)^[k] p.1 = _ at hnot
      rw [hk] at hnot
      have heq_sub : (q65 C.1 (q83 C)).symm
          ((q0 f₂.1)^[k] (q65 C.1 (q83 C) ⟨p.1, hp1nC⟩)) = ⟨p.2, hp2nC⟩ :=
        Subtype.ext hnot.symm
      refine ⟨hu0, huv_lt, k, ?_⟩
      rw [← heq_sub, OrderIso.apply_symm_apply]
    · simp only [Prod.mk.injEq] at heq
      have h1 := congrArg Subtype.val ((q65 C.1 (q83 C)).injective heq.1)
      have h2 := congrArg Subtype.val ((q65 C.1 (q83 C)).injective heq.2)
      exact Prod.ext h1 h2
    · rcases uv with ⟨u, v⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at huv
      rcases huv with ⟨hu0, huv_lt, k, hk⟩
      let x := (q65 C.1 (q83 C)).symm u
      let y := (q65 C.1 (q83 C)).symm v
      have hx0 : 0 < x.1 := by
        have hlt := (q68 (q83 C) (x := ⟨0, C.2.1⟩) (y := x)).mp
          (by simpa [x, q66 C.2.1 (q83 C)] using hu0)
        exact hlt
      have hxy_lt : x.1 < y.1 := by
        rw [← q68 (q83 C) (x := x) (y := y)]
        simpa [x, y] using huv_lt
      have hiter : (q0 F.1)^[k] x.1 = y.1 := by
        change (q0 (q69 C.1 C.2.1 (q82 C) (q83 C)
          r.1 r.2 f₁ f₂))^[k] x.1 = y.1
        rw [q70 C.1 C.2.1 (q82 C) (q83 C)
          r.1 r.2 f₁ f₂ x.2 k]
        have hx_eq : q65 C.1 (q83 C) ⟨x.1, x.2⟩ = u :=
          (q65 C.1 (q83 C)).apply_symm_apply u
        rw [hx_eq, hk]
      refine ⟨(x.1, y.1), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, s3, q114]
        exact ⟨⟨hx0, hxy_lt, k, hiter⟩, x.2, y.2⟩
      · simp [x, y]
  change (Finset.univ.filter q114).card = _
  rw [hpart, Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12, hs1, hs2, hs3]

lemma q92 {m : ℕ} (C : q77 m) (r : ↥C.1)
    (f₁ : q5 (q80 C)) (f₂ : q5 (m - q80 C)) :
    q33 (q72 (q81 C) C.1 C.2.1 (q82 C)
      (q83 C) r.1 r.2 f₁ f₂) =
      (q33 f₁ - 1) + 1 + q33 f₂ := by
  let F := q72 (q81 C) C.1 C.2.1 (q82 C)
    (q83 C) r.1 r.2 f₁ f₂
  let q114 : Fin (m + 2) → Prop := fun v => v ≠ 0 ∧ ∀ w : {w : Fin (m + 2) // w ≠ 0}, F.1 w ≠ v
  let sC := (Finset.univ : Finset (Fin (m + 2))).filter fun v => q114 v ∧ v ∈ C.1
  let sR := (Finset.univ : Finset (Fin (m + 2))).filter fun v => q114 v ∧ v ∉ C.1
  have hpart : Finset.univ.filter q114 = sC ∪ sR := by
    ext v
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, sC, sR]
    tauto
  have hdisj : Disjoint sC sR := by
    rw [Finset.disjoint_left]
    intro v hvC hvR
    exact (Finset.mem_filter.mp hvR).2.2 (Finset.mem_filter.mp hvC).2.2
  have hsR : sR.card = q33 f₂ := by
    refine Finset.card_bij
      (fun v hv => q65 C.1 (q83 C) ⟨v, ((Finset.mem_filter.mp hv).2).2⟩)
      (fun v hv => ?_) (fun v hv w hw heq => ?_) (fun u hu => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, sR, q114] at hv ⊢
      rcases hv with ⟨⟨hv0, hnw⟩, hvnotC⟩
      have hu0 : q65 C.1 (q83 C) ⟨v, hvnotC⟩ ≠ 0 := fun h =>
        hv0 ((q67 C.2.1 (q83 C) ⟨v, hvnotC⟩).mp h)
      refine ⟨hu0, fun w' hfw' => ?_⟩
      let x := (q65 C.1 (q83 C)).symm w'.1
      have hx0 : x.1 ≠ 0 := by
        intro h
        apply w'.2
        simpa [x] using (q67 C.2.1 (q83 C) x).mpr h
      apply hnw ⟨x.1, hx0⟩
      change q69 C.1 C.2.1 (q82 C) (q83 C)
        r.1 r.2 f₁ f₂ ⟨x.1, hx0⟩ = v
      simp only [q69, x.2, ↓reduceDIte]
      have hw_eq : w' = ⟨q65 C.1 (q83 C) ⟨x.1, x.2⟩, by
          simp [x]; exact w'.2⟩ := Subtype.ext (by simp [x])
      have hfw'' : f₂.1 ⟨q65 C.1 (q83 C) ⟨x.1, x.2⟩, by
          simp [x]; exact w'.2⟩ = q65 C.1 (q83 C) ⟨v, hvnotC⟩ := by
        rwa [← hw_eq]
      rw [hfw'']
      simp
    · exact congrArg Subtype.val ((q65 C.1 (q83 C)).injective heq)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      rcases hu with ⟨hu0, hnw⟩
      let v := (q65 C.1 (q83 C)).symm u
      have hv0 : v.1 ≠ 0 := by
        intro h
        apply hu0
        simpa [v] using (q67 C.2.1 (q83 C) v).mpr h
      refine ⟨v.1, ?_, by simp [v]⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, sR, q114]
      refine ⟨⟨hv0, fun w hFw => ?_⟩, v.2⟩
      change q69 C.1 C.2.1 (q82 C) (q83 C)
        r.1 r.2 f₁ f₂ w = v.1 at hFw
      unfold q69 at hFw
      by_cases hwC : w.1 ∈ C.1
      · simp only [hwC, ↓reduceDIte] at hFw
        split_ifs at hFw
        · exact hv0 hFw.symm
        · exact v.2 (hFw ▸ ((q58 C.1 (q82 C) r.1 r.2).symm _).2)
      · simp only [hwC, ↓reduceDIte] at hFw
        have heq_sub : (q65 C.1 (q83 C)).symm
            (f₂.1 ⟨q65 C.1 (q83 C) ⟨w.1, hwC⟩, _⟩) = v := Subtype.ext hFw
        have hfw2 := congrArg (q65 C.1 (q83 C)) heq_sub
        rw [OrderIso.apply_symm_apply] at hfw2
        simp only [v, OrderIso.apply_symm_apply] at hfw2
        exact hnw _ hfw2
  have hsC : sC.card = (q33 f₁ - 1) + 1 := by
    by_cases hi0 : q80 C = 0
    · have hC1 : C.1.card = 1 := by
        rw [q82 C, hi0]
      have hCr : ∀ v : Fin (m + 2), v ∈ C.1 → v = r.1 := by
        intro v hv
        have hle1 := Finset.card_le_one.mp hC1.le
        exact hle1 v hv r.1 r.2
      have hmem_r : r.1 ∈ sC := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, sC, q114]
        refine ⟨⟨fun h => C.2.1 (by convert r.2; exact h.symm), fun w hFw => ?_⟩, r.2⟩
        change q69 C.1 C.2.1 (q82 C) (q83 C)
          r.1 r.2 f₁ f₂ w = r.1 at hFw
        unfold q69 at hFw
        by_cases hwC : w.1 ∈ C.1
        · have hwr := hCr w.1 hwC
          simp only [hwr, ↓reduceDIte] at hFw
          split_ifs at hFw with hrC
          · exact C.2.1 (by have hrC' := r.2; rw [← hFw] at hrC'; exact hrC')
          · exact absurd r.2 hrC
        · simp only [hwC, ↓reduceDIte] at hFw
          exact ((q65 C.1 (q83 C)).symm _).2 (hFw.symm ▸ r.2)
      have hsC_eq : sC = {r.1} := by
        ext v
        rw [Finset.mem_singleton]
        constructor
        · intro hv
          exact hCr v (Finset.mem_filter.mp hv).2.2
        · rintro rfl
          exact hmem_r
      have hf1_leaves : q33 f₁ = 0 := by
        unfold q33
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro u _ ⟨hu0, _⟩
        apply hu0
        have he : u.1 < q80 C + 1 := u.2
        have huval : u.1 = 0 := by omega
        exact Fin.ext huval
      rw [hsC_eq, Finset.card_singleton, hf1_leaves]
    · have hi_pos : 1 ≤ q80 C := Nat.pos_of_ne_zero hi0
      have hsC_eq : sC.card = q33 f₁ := by
        refine Finset.card_bij
          (fun v hv => q58 C.1 (q82 C) r.1 r.2 ⟨v, ((Finset.mem_filter.mp hv).2).2⟩)
          (fun v hv => ?_) (fun v hv w hw heq => ?_) (fun u hu => ?_)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, sC, q114] at hv ⊢
          rcases hv with ⟨⟨hv0, hnw⟩, hvC⟩
          have hu0 : q58 C.1 (q82 C) r.1 r.2 ⟨v, hvC⟩ ≠ 0 := by
            intro h0
            have hvr : v = r.1 := (q60 (q82 C) r.2 ⟨v, hvC⟩).mp h0
            subst hvr
            obtain ⟨w1, hw1⟩ := q89 hi_pos f₁
            let x := (q58 C.1 (q82 C) r.1 r.2).symm w1.1
            have hx0 : x.1 ≠ 0 := by
              intro h
              exact C.2.1 (by convert x.2; exact h.symm)
            have hxr : x.1 ≠ r.1 := fun h => w1.2 (by
              have := (q60 (q82 C) r.2 x).mpr h
              simpa [x] using this)
            apply hnw ⟨x.1, hx0⟩
            change q69 C.1 C.2.1 (q82 C) (q83 C)
              r.1 r.2 f₁ f₂ ⟨x.1, hx0⟩ = r.1
            simp only [q69, x.2, hxr, ↓reduceDIte]
            have hw_eq : w1 = ⟨q58 C.1 (q82 C) r.1 r.2 ⟨x.1, x.2⟩, by
                simp [x]; exact w1.2⟩ := Subtype.ext (by simp [x])
            have hw1' : f₁.1 ⟨q58 C.1 (q82 C) r.1 r.2 ⟨x.1, x.2⟩, by
                simp [x]; exact w1.2⟩ = 0 := by
              rwa [← hw_eq]
            rw [hw1', q61]
          refine ⟨hu0, fun w' hfw' => ?_⟩
          let x := (q58 C.1 (q82 C) r.1 r.2).symm w'.1
          have hx0 : x.1 ≠ 0 := by
            intro h
            exact C.2.1 (by convert x.2; exact h.symm)
          have hxr : x.1 ≠ r.1 := fun h => w'.2 (by
            have := (q60 (q82 C) r.2 x).mpr h
            simpa [x] using this)
          apply hnw ⟨x.1, hx0⟩
          change q69 C.1 C.2.1 (q82 C) (q83 C)
            r.1 r.2 f₁ f₂ ⟨x.1, hx0⟩ = v
          simp only [q69, x.2, hxr, ↓reduceDIte]
          have hw_eq : w' = ⟨q58 C.1 (q82 C) r.1 r.2 ⟨x.1, x.2⟩, by
              simp [x]; exact w'.2⟩ := Subtype.ext (by simp [x])
          have hfw'' : f₁.1 ⟨q58 C.1 (q82 C) r.1 r.2 ⟨x.1, x.2⟩, by
              simp [x]; exact w'.2⟩ = q58 C.1 (q82 C) r.1 r.2 ⟨v, hvC⟩ := by
            rwa [← hw_eq]
          rw [hfw'']
          simp
        · exact congrArg Subtype.val ((q58 C.1 (q82 C) r.1 r.2).injective heq)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
          rcases hu with ⟨hu0, hnw⟩
          let v := (q58 C.1 (q82 C) r.1 r.2).symm u
          have hv0 : v.1 ≠ 0 := by
            intro h
            exact C.2.1 (by convert v.2; exact h.symm)
          have hvr : v.1 ≠ r.1 := fun h => hu0 (by
            have := (q60 (q82 C) r.2 v).mpr h
            simpa [v] using this)
          refine ⟨v.1, ?_, by simp [v]⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, sC, q114]
          refine ⟨⟨hv0, fun w hFw => ?_⟩, v.2⟩
          change q69 C.1 C.2.1 (q82 C) (q83 C)
            r.1 r.2 f₁ f₂ w = v.1 at hFw
          unfold q69 at hFw
          by_cases hwC : w.1 ∈ C.1
          · simp only [hwC, ↓reduceDIte] at hFw
            split_ifs at hFw with hwr
            · exact hv0 hFw.symm
            · have heq_sub : (q58 C.1 (q82 C) r.1 r.2).symm
                  (f₁.1 ⟨q58 C.1 (q82 C) r.1 r.2 ⟨w.1, hwC⟩, _⟩) = v := Subtype.ext hFw
              have hfw1 := congrArg (q58 C.1 (q82 C) r.1 r.2) heq_sub
              rw [Equiv.apply_symm_apply] at hfw1
              simp only [v, Equiv.apply_symm_apply] at hfw1
              exact hnw _ hfw1
          · simp only [hwC, ↓reduceDIte] at hFw
            exact ((q65 C.1 (q83 C)).symm _).2 (hFw ▸ v.2)
      have h1 := q90 hi_pos f₁
      omega
  change (Finset.univ.filter q114).card = _
  rw [hpart, Finset.card_union_of_disjoint hdisj, hsC, hsR]

def q93 (m : ℕ) : Finset (Fin (m + 2)) :=
  Finset.univ.filter fun v => v ≠ 0 ∧ v ≠ 1

lemma q94 (m : ℕ) : (q93 m).card = m := by
  have heq : q93 m = (Finset.univ.erase (0 : Fin (m + 2))).erase 1 := by
    ext v
    simp [q93, Finset.mem_erase, and_comm]
  have h1mem : (1 : Fin (m + 2)) ∈ Finset.univ.erase (0 : Fin (m + 2)) :=
    Finset.mem_erase.mpr ⟨q40 m, Finset.mem_univ _⟩
  rw [heq, Finset.card_erase_of_mem h1mem, Finset.card_erase_of_mem (Finset.mem_univ 0),
    Finset.card_fin]
  omega

def q95 (m : ℕ) :
    q77 m ≃ Σ i : Fin (m + 1), ↥((q93 m).powersetCard i.1) where
  toFun C :=
    ⟨⟨q80 C, Nat.lt_succ_of_le (q81 C)⟩,
     ⟨C.1.erase 1, Finset.mem_powersetCard.mpr ⟨fun v hv => by
        rw [Finset.mem_erase] at hv
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => C.2.1 (h ▸ hv.2), hv.1⟩,
      by have h := Finset.card_erase_add_one C.2.2
         have hge := q78 C
         change (C.1.erase 1).card = q80 C
         unfold q80
         omega⟩⟩⟩
  invFun p :=
    ⟨insert (1 : Fin (m + 2)) p.2.1,
      fun h0 => by
        rcases Finset.mem_insert.mp h0 with h01 | h0S
        · exact q40 m h01.symm
        · have hm := (Finset.mem_powersetCard.mp p.2.2).1 h0S
          exact (Finset.mem_filter.mp hm).2.1 rfl,
      Finset.mem_insert_self _ _⟩
  left_inv C := by
    apply Subtype.ext
    exact Finset.insert_erase C.2.2
  right_inv p := by
    dsimp only
    have h1not : (1 : Fin (m + 2)) ∉ p.2.1 := by
      intro h1S
      have hm := (Finset.mem_powersetCard.mp p.2.2).1 h1S
      exact (Finset.mem_filter.mp hm).2.2 rfl
    have her : (insert (1 : Fin (m + 2)) p.2.1).erase 1 = p.2.1 := Finset.erase_insert h1not
    have hcard : (insert (1 : Fin (m + 2)) p.2.1).card - 1 = p.1.1 := by
      rw [Finset.card_insert_of_notMem h1not, (Finset.mem_powersetCard.mp p.2.2).2]
      omega
    refine Sigma.ext (Fin.ext (by simpa [q80] using hcard)) ?_
    refine (Subtype.heq_iff_coe_eq (fun x => by
      simp only [Finset.mem_powersetCard, q80]
      rw [hcard])).mpr her

theorem q96 (m : ℕ) :
    treeInvEnum (m + 1) (-1) =
      (if Even (m + 1) then (0 : Polynomial ℤ) else 1) * treeInvEnum m (-1) +
        Polynomial.X * ∑ i ∈ Finset.range m,
          Polynomial.C (Nat.choose m i : ℤ) * (if Even i then (1 : Polynomial ℤ) else 0) *
            treeInvEnum i (-1) * treeInvEnum (m - i) (-1) := by
  rw [q37]
  rw [← Fintype.sum_equiv (q88 m) _ _ (fun _ => rfl)]
  rw [Fintype.sum_sigma]
  have hterm : ∀ C : q77 m,
      (∑ x : Σ (_r : ↥C.1), q5 (q80 C) × q5 (m - q80 C),
        Polynomial.C ((-1 : ℤ) ^ q32 (q88 m ⟨C, x⟩)) *
          Polynomial.X ^ (q33 (q88 m ⟨C, x⟩) - 1)) =
      (if Even (q80 C) then (1 : Polynomial ℤ) else 0) *
        (if q80 C = m then 1 else Polynomial.X) *
        treeInvEnum (q80 C) (-1) * treeInvEnum (m - q80 C) (-1) := by
    intro C
    rw [Fintype.sum_sigma]
    have hr_sum : ∀ r : ↥C.1,
        (∑ fg : q5 (q80 C) × q5 (m - q80 C),
          Polynomial.C ((-1 : ℤ) ^ q32 (q88 m ⟨C, r, fg⟩)) *
            Polynomial.X ^ (q33 (q88 m ⟨C, r, fg⟩) - 1)) =
        Polynomial.C ((-1 : ℤ) ^ (C.1.filter (· < r.1)).card) *
          (if q80 C = m then 1 else Polynomial.X) *
          treeInvEnum (q80 C) (-1) * treeInvEnum (m - q80 C) (-1) := by
      intro r
      rw [Fintype.sum_prod_type]
      have hterm_fg : ∀ (f₁ : q5 (q80 C)) (f₂ : q5 (m - q80 C)),
          Polynomial.C ((-1 : ℤ) ^ q32 (q88 m ⟨C, r, f₁, f₂⟩)) *
            Polynomial.X ^ (q33 (q88 m ⟨C, r, f₁, f₂⟩) - 1) =
          (Polynomial.C ((-1 : ℤ) ^ (C.1.filter (· < r.1)).card) *
            (if q80 C = m then 1 else Polynomial.X)) *
          ((Polynomial.C ((-1 : ℤ) ^ q32 f₁) * Polynomial.X ^ (q33 f₁ - 1)) *
            (Polynomial.C ((-1 : ℤ) ^ q32 f₂) * Polynomial.X ^ (q33 f₂ - 1))) := by
        intro f₁ f₂
        change Polynomial.C ((-1 : ℤ) ^ q32 (q72 (q81 C) C.1 C.2.1
            (q82 C) (q83 C) r.1 r.2 f₁ f₂)) *
            Polynomial.X ^ (q33 (q72 (q81 C) C.1 C.2.1
            (q82 C) (q83 C) r.1 r.2 f₁ f₂) - 1) = _
        rw [q91, q92, pow_add, pow_add,
          map_mul, map_mul]
        by_cases hcm : q80 C = m
        · have hl2 : q33 f₂ = 0 := by
            unfold q33
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro v _ ⟨hv0, _⟩
            apply hv0
            have hvlt : v.1 < m - q80 C + 1 := v.2
            have hv0' : v.1 = 0 := by omega
            exact Fin.ext hv0'
          rw [hl2]
          simp [hcm]
          ring
        · have hl2_pos : 1 ≤ q33 f₂ := by
            have hle := q81 C
            exact q90 (by omega) f₂
          have hexp : (q33 f₁ - 1) + 1 + q33 f₂ - 1 =
              1 + (q33 f₁ - 1) + (q33 f₂ - 1) := by omega
          rw [if_neg hcm, hexp, pow_add, pow_add, pow_one]
          ring
      simp_rw [hterm_fg, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [← q37 (q80 C) (-1),
        ← q37 (m - q80 C) (-1)]
      ring
    simp_rw [hr_sum, ← Finset.sum_mul]
    rw [← Finset.sum_subtype C.1 (p := (· ∈ C.1)) (fun _ => Iff.rfl)
      (f := fun r => Polynomial.C ((-1 : ℤ) ^ (C.1.filter (· < r)).card))]
    have hmapC : (∑ r ∈ C.1, Polynomial.C ((-1 : ℤ) ^ (C.1.filter (· < r)).card)) =
        if Even (q80 C) then 1 else 0 := by
      rw [← map_sum, q64 (q82 C)]
      by_cases he : Even (q80 C) <;> simp [he]
    rw [hmapC]
  simp_rw [hterm]
  rw [← Fintype.sum_equiv (q95 m).symm _ _ (fun _ => rfl), Fintype.sum_sigma]
  have hsum_i : ∀ i : Fin (m + 1),
      (∑ S : ↥((q93 m).powersetCard i.1),
        (if Even (q80 ((q95 m).symm ⟨i, S⟩)) then (1 : Polynomial ℤ) else 0) *
          (if q80 ((q95 m).symm ⟨i, S⟩) = m then 1 else Polynomial.X) *
          treeInvEnum (q80 ((q95 m).symm ⟨i, S⟩)) (-1) *
          treeInvEnum (m - q80 ((q95 m).symm ⟨i, S⟩)) (-1)) =
      Polynomial.C (Nat.choose m i.1 : ℤ) * (if Even i.1 then (1 : Polynomial ℤ) else 0) *
        (if i.1 = m then 1 else Polynomial.X) * treeInvEnum i.1 (-1) * treeInvEnum (m - i.1) (-1) := by
    intro i
    have hc_eq : ∀ S : ↥((q93 m).powersetCard i.1),
        q80 ((q95 m).symm ⟨i, S⟩) = i.1 := by
      intro S
      have h1not : (1 : Fin (m + 2)) ∉ S.1 := by
        intro h1S
        have hm := (Finset.mem_powersetCard.mp S.2).1 h1S
        exact (Finset.mem_filter.mp hm).2.2 rfl
      simp only [q95, q80, Equiv.coe_fn_symm_mk]
      rw [Finset.card_insert_of_notMem h1not, (Finset.mem_powersetCard.mp S.2).2]
      omega
    have hconst : ∀ S : ↥((q93 m).powersetCard i.1),
        (if Even (q80 ((q95 m).symm ⟨i, S⟩)) then (1 : Polynomial ℤ) else 0) *
          (if q80 ((q95 m).symm ⟨i, S⟩) = m then 1 else Polynomial.X) *
          treeInvEnum (q80 ((q95 m).symm ⟨i, S⟩)) (-1) *
          treeInvEnum (m - q80 ((q95 m).symm ⟨i, S⟩)) (-1) =
        (if Even i.1 then (1 : Polynomial ℤ) else 0) *
          (if i.1 = m then 1 else Polynomial.X) * treeInvEnum i.1 (-1) *
          treeInvEnum (m - i.1) (-1) := fun S => by
      rw [hc_eq S]
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      Finset.card_powersetCard, q94, nsmul_eq_mul]
    have hcast : ((Nat.choose m i.1 : ℕ) : Polynomial ℤ) = Polynomial.C (Nat.choose m i.1 : ℤ) := by
      simp
    rw [hcast]
    ring
  simp_rw [hsum_i]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_last, Nat.choose_self, Nat.cast_one, map_one, one_mul, ↓reduceIte,
    Nat.sub_self, q38, mul_one, Fin.val_castSucc]
  have heven : (if Even m then (1 : Polynomial ℤ) else 0) = if Even (m + 1) then 0 else 1 := by
    by_cases hm : Even m
    · have hm1 : ¬ Even (m + 1) := by simpa [Nat.even_add_one] using hm
      simp [hm, hm1]
    · have hm1 : Even (m + 1) := by simpa [Nat.even_add_one] using hm
      simp [hm, hm1]
  rw [heven, add_comm]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ =>
    Polynomial.C (Nat.choose m k : ℤ) * (if Even k then (1 : Polynomial ℤ) else 0) *
      (if k = m then 1 else Polynomial.X) * treeInvEnum k (-1) * treeInvEnum (m - k) (-1)) m]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have him : i ≠ m := ne_of_lt (Finset.mem_range.mp hi)
  rw [if_neg him]
  ring

theorem q97 (n : ℕ) (hn : 1 ≤ n) :
    treeInvEnum n (-1) =
      (if Even n then (0 : Polynomial ℤ) else 1) * treeInvEnum (n - 1) (-1) +
        Polynomial.X * ∑ i ∈ Finset.range (n - 1),
          Polynomial.C (Nat.choose (n - 1) i : ℤ) * (if Even i then (1 : Polynomial ℤ) else 0) *
            treeInvEnum i (-1) * treeInvEnum (n - 1 - i) (-1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact q96 m


private noncomputable def q98 (a b : ℕ → Polynomial ℚ) (n : ℕ) : Polynomial ℚ :=
  ∑ k ∈ Finset.range (n + 1),
    Polynomial.C (Nat.choose n k : ℚ) * a k * b (n - k)

private def q99 (a : ℕ → Polynomial ℚ) (n : ℕ) : Polynomial ℚ := a (n + 1)

private noncomputable def q100 (n : ℕ) : Polynomial ℚ := if n = 0 then 1 else 0

private lemma q101 {a₁ a₂ b₁ b₂ : ℕ → Polynomial ℚ} {n : ℕ}
    (ha : ∀ k ≤ n, a₁ k = a₂ k) (hb : ∀ k ≤ n, b₁ k = b₂ k) :
    q98 a₁ b₁ n = q98 a₂ b₂ n := by
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [ha k hk_le, hb (n - k) (Nat.sub_le n k)]

private lemma q102 (a b : ℕ → Polynomial ℚ) (n : ℕ) :
    q98 a b n = q98 b a n := by
  unfold q98
  rw [← Finset.sum_range_reflect
    (fun k => Polynomial.C (Nat.choose n k : ℚ) * a k * b (n - k)) (n + 1)]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hsub : n + 1 - 1 - k = n - k := by omega
  rw [hsub, Nat.choose_symm hk_le, Nat.sub_sub_self hk_le]
  ring

private lemma q103 (a b : ℕ → Polynomial ℚ) :
    q98 a b = q98 b a :=
  funext (q102 a b)

private lemma q104 (a₁ a₂ b : ℕ → Polynomial ℚ) (n : ℕ) :
    q98 (fun k => a₁ k + a₂ k) b n = q98 a₁ b n + q98 a₂ b n := by
  unfold q98
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => by ring

private lemma q105 (a b₁ b₂ : ℕ → Polynomial ℚ) (n : ℕ) :
    q98 a (fun k => b₁ k + b₂ k) n = q98 a b₁ n + q98 a b₂ n := by
  rw [q102, q104, q102 b₁ a, q102 b₂ a]

private lemma q106 (a b₁ b₂ : ℕ → Polynomial ℚ) (n : ℕ) :
    q98 a (fun k => b₁ k - b₂ k) n = q98 a b₁ n - q98 a b₂ n := by
  unfold q98
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => by ring

private lemma q107 (c : Polynomial ℚ) (a b : ℕ → Polynomial ℚ) (n : ℕ) :
    q98 (fun k => c * a k) b n = c * q98 a b n := by
  unfold q98
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => by ring

private lemma q108 (c : Polynomial ℚ) (a b : ℕ → Polynomial ℚ) (n : ℕ) :
    q98 a (fun k => c * b k) n = c * q98 a b n := by
  rw [q102, q107, q102]

private lemma q109 (a : ℕ → Polynomial ℚ) (n : ℕ) :
    q98 a q100 n = a n := by
  unfold q98 q100
  rw [Finset.sum_eq_single n]
  · simp
  · intro k hk hkne
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hne : n - k ≠ 0 := by omega
    rw [if_neg hne, mul_zero]
  · intro hn
    exfalso
    exact hn (Finset.mem_range.mpr (Nat.lt_succ_self n))

private lemma q110 (a : ℕ → Polynomial ℚ) (n : ℕ) :
    q98 q100 a n = a n := by
  rw [q102, q109]

private lemma q111 (a b c : ℕ → Polynomial ℚ) (n : ℕ) :
    q98 (q98 a b) c n = q98 a (q98 b c) n := by
  unfold q98
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij'
    (fun p _ => ⟨p.2, p.1 - p.2⟩)
    (fun q _ => ⟨q.1 + q.2, q.1⟩)
    (fun p hp => ?_)
    (fun q hq => ?_)
    (fun p hp => ?_)
    (fun q hq => ?_)
    (fun p hp => ?_)
  · simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
    omega
  · simp only [Finset.mem_sigma, Finset.mem_range] at hq ⊢
    omega
  · simp only [Finset.mem_sigma, Finset.mem_range] at hp
    exact Sigma.ext (by dsimp; omega) HEq.rfl
  · simp only [Finset.mem_sigma, Finset.mem_range] at hq
    exact Sigma.ext rfl (heq_of_eq (by dsimp; omega))
  · simp only [Finset.mem_sigma, Finset.mem_range] at hp
    have hjk : p.2 ≤ p.1 := by omega
    have hchoose : Nat.choose n p.1 * Nat.choose p.1 p.2 =
        Nat.choose n p.2 * Nat.choose (n - p.2) (p.1 - p.2) :=
      Nat.choose_mul hjk
    have hchooseQ : (Nat.choose n p.1 : ℚ) * (Nat.choose p.1 p.2 : ℚ) =
        (Nat.choose n p.2 : ℚ) * (Nat.choose (n - p.2) (p.1 - p.2) : ℚ) := by
      exact_mod_cast hchoose
    have hsub : n - p.1 = n - p.2 - (p.1 - p.2) := by omega
    dsimp only
    rw [hsub]
    calc
      Polynomial.C (Nat.choose n p.1 : ℚ) *
          (Polynomial.C (Nat.choose p.1 p.2 : ℚ) * a p.2 * b (p.1 - p.2)) *
          c (n - p.2 - (p.1 - p.2))
        = Polynomial.C ((Nat.choose n p.1 : ℚ) * (Nat.choose p.1 p.2 : ℚ)) *
            a p.2 * b (p.1 - p.2) * c (n - p.2 - (p.1 - p.2)) := by
            rw [map_mul]; ring
      _ = Polynomial.C ((Nat.choose n p.2 : ℚ) * (Nat.choose (n - p.2) (p.1 - p.2) : ℚ)) *
            a p.2 * b (p.1 - p.2) * c (n - p.2 - (p.1 - p.2)) := by
            rw [hchooseQ]
      _ = Polynomial.C (Nat.choose n p.2 : ℚ) * a p.2 *
            (Polynomial.C (Nat.choose (n - p.2) (p.1 - p.2) : ℚ) *
              b (p.1 - p.2) * c (n - p.2 - (p.1 - p.2))) := by
            rw [map_mul]; ring

private lemma q112 (a b : ℕ → Polynomial ℚ) (n : ℕ) :
    q98 a b (n + 1) = q98 (q99 a) b n + q98 a (q99 b) n := by
  unfold q98 q99
  rw [Finset.sum_range_succ' _ (n + 1)]
  have hL :
      ∑ k ∈ Finset.range (n + 1),
          Polynomial.C (Nat.choose (n + 1) (k + 1) : ℚ) * a (k + 1) * b (n + 1 - (k + 1)) =
        (∑ k ∈ Finset.range (n + 1),
          Polynomial.C (Nat.choose n k : ℚ) * a (k + 1) * b (n - k)) +
        ∑ k ∈ Finset.range n,
          Polynomial.C (Nat.choose n (k + 1) : ℚ) * a (k + 1) * b (n - k) := by
    have hsplit :
        ∑ k ∈ Finset.range (n + 1),
            Polynomial.C (Nat.choose (n + 1) (k + 1) : ℚ) * a (k + 1) * b (n + 1 - (k + 1)) =
          (∑ k ∈ Finset.range (n + 1),
            Polynomial.C (Nat.choose n k : ℚ) * a (k + 1) * b (n - k)) +
          ∑ k ∈ Finset.range (n + 1),
            Polynomial.C (Nat.choose n (k + 1) : ℚ) * a (k + 1) * b (n - k) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hsub : n + 1 - (k + 1) = n - k := by omega
      have hc : (Nat.choose (n + 1) (k + 1) : ℚ) =
          (Nat.choose n k : ℚ) + (Nat.choose n (k + 1) : ℚ) := by
        exact_mod_cast Nat.choose_succ_succ n k
      rw [hsub, hc, map_add]
      ring
    rw [hsplit]
    congr 1
    rw [Finset.sum_range_succ]
    simp
  have hR :
      ∑ k ∈ Finset.range (n + 1), Polynomial.C (Nat.choose n k : ℚ) * a k * b (n - k + 1) =
        (∑ k ∈ Finset.range n,
          Polynomial.C (Nat.choose n (k + 1) : ℚ) * a (k + 1) * b (n - k)) +
        Polynomial.C (Nat.choose (n + 1) 0 : ℚ) * a 0 * b (n + 1 - 0) := by
    rw [Finset.sum_range_succ' _ n]
    have h1 :
        ∑ k ∈ Finset.range n,
            Polynomial.C (Nat.choose n (k + 1) : ℚ) * a (k + 1) * b (n - (k + 1) + 1) =
          ∑ k ∈ Finset.range n,
            Polynomial.C (Nat.choose n (k + 1) : ℚ) * a (k + 1) * b (n - k) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk_lt : k < n := Finset.mem_range.mp hk
      have hsub : n - (k + 1) + 1 = n - k := by omega
      rw [hsub]
    rw [h1]
    simp
  rw [hL, hR]
  ring

private lemma q113 (a b : ℕ → Polynomial ℚ) (n : ℕ) :
    Polynomial.derivative (q98 a b n) =
      q98 (fun k => Polynomial.derivative (a k)) b n +
        q98 a (fun k => Polynomial.derivative (b k)) n := by
  unfold q98
  rw [Polynomial.derivative_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.derivative_mul, Polynomial.derivative_C_mul]

private noncomputable def q114 (E : ℕ → Polynomial ℚ) (n : ℕ) : Polynomial ℚ :=
  if n = 0 then 1 else Polynomial.X * E n

private noncomputable def q115 (E : ℕ → Polynomial ℚ) (n : ℕ) : Polynomial ℚ :=
  if Even n then q114 E n else 0

private noncomputable def q116 (E : ℕ → Polynomial ℚ) (n : ℕ) : Polynomial ℚ :=
  if Odd n then q114 E n else 0

private noncomputable def q117 (E : ℕ → Polynomial ℚ) (n : ℕ) : Polynomial ℚ :=
  q115 E n + if n = 0 then Polynomial.X - 1 else 0

private lemma q118 (E : ℕ → Polynomial ℚ) (h0 : E 0 = 1) (n : ℕ) :
    q117 E n = if Even n then Polynomial.X * E n else 0 := by
  unfold q117 q115 q114
  by_cases hn0 : n = 0
  · subst hn0
    simp [h0]
  · by_cases he : Even n
    · simp [hn0, he]
    · simp [hn0, he]

private lemma q119 (E : ℕ → Polynomial ℚ) (n : ℕ) :
    q114 E n = q115 E n + q116 E n := by
  unfold q115 q116
  by_cases he : Even n
  · have ho : ¬ Odd n := by
      rw [Nat.even_iff] at he
      rw [Nat.odd_iff]
      omega
    simp [he, ho]
  · have ho : Odd n := Nat.not_even_iff_odd.mp he
    simp [he, ho]

private lemma q120 (E : ℕ → Polynomial ℚ) (n : ℕ) :
    q117 E n = q115 E n + (Polynomial.X - 1) * q100 n := by
  unfold q117 q100
  by_cases hn : n = 0 <;> simp [hn]

private lemma q121 (E : ℕ → Polynomial ℚ) (h0 : E 0 = 1)
    (hrec : ∀ n : ℕ, 1 ≤ n →
      E n = (if Even n then 0 else 1) * E (n - 1) +
        Polynomial.X * ∑ i ∈ Finset.range (n - 1),
          Polynomial.C (Nat.choose (n - 1) i : ℚ) * (if Even i then 1 else 0) *
            E i * E (n - 1 - i))
    (m : ℕ) :
    q115 E (m + 1) = q98 (q117 E) (q116 E) m := by
  by_cases hm1 : Even (m + 1)
  · have hm_odd : Odd m := by
      rw [Nat.even_iff] at hm1
      rw [Nat.odd_iff]
      omega
    have hrec_m := hrec (m + 1) (Nat.succ_pos m)
    simp only [Nat.add_sub_cancel, hm1, ↓reduceIte, zero_mul, zero_add] at hrec_m
    have hW : q115 E (m + 1) = Polynomial.X * E (m + 1) := by
      unfold q115 q114
      simp [hm1]
    rw [hW, hrec_m]
    unfold q98
    rw [Finset.sum_range_succ]
    have hlast : Polynomial.C (Nat.choose m m : ℚ) * q117 E m * q116 E (m - m) = 0 := by
      simp [q116]
    rw [hlast, add_zero, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi_lt : i < m := Finset.mem_range.mp hi
    have hsub_ne : m - i ≠ 0 := by omega
    rw [q118 E h0 i]
    by_cases hie : Even i
    · have hsub_odd : Odd (m - i) := by
        rw [Nat.even_iff] at hie
        rw [Nat.odd_iff] at hm_odd ⊢
        omega
      have hU : q116 E (m - i) = Polynomial.X * E (m - i) := by
        unfold q116 q114
        simp [hsub_odd, hsub_ne]
      rw [hU]
      simp only [hie, ↓reduceIte, mul_one]
      ring
    · simp [hie]
  · have hW : q115 E (m + 1) = 0 := by
      unfold q115
      simp [hm1]
    rw [hW]
    unfold q98
    refine Eq.symm (Finset.sum_eq_zero fun i hi => ?_)
    have hi_le : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [q118 E h0 i]
    by_cases hie : Even i
    · have hm_even : Even m := by
        rw [Nat.even_iff] at hm1 ⊢
        omega
      have hsub_not_odd : ¬ Odd (m - i) := by
        rw [Nat.even_iff] at hm_even hie
        rw [Nat.odd_iff]
        omega
      have hU : q116 E (m - i) = 0 := by
        unfold q116
        simp [hsub_not_odd]
      simp [hU]
    · simp [hie]

private lemma q122 (E : ℕ → Polynomial ℚ) (h0 : E 0 = 1)
    (hrec : ∀ n : ℕ, 1 ≤ n →
      E n = (if Even n then 0 else 1) * E (n - 1) +
        Polynomial.X * ∑ i ∈ Finset.range (n - 1),
          Polynomial.C (Nat.choose (n - 1) i : ℚ) * (if Even i then 1 else 0) *
            E i * E (n - 1 - i))
    (m : ℕ) :
    q116 E (m + 1) = q98 (q117 E) (q115 E) m := by
  by_cases hm1 : Even (m + 1)
  · have hm1_not_odd : ¬ Odd (m + 1) := by
      rw [Nat.even_iff] at hm1
      rw [Nat.odd_iff]
      omega
    have hm_odd : Odd m := by
      rw [Nat.even_iff] at hm1
      rw [Nat.odd_iff]
      omega
    have hU : q116 E (m + 1) = 0 := by
      unfold q116
      simp [hm1_not_odd]
    rw [hU]
    unfold q98
    refine Eq.symm (Finset.sum_eq_zero fun i hi => ?_)
    have hi_le : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [q118 E h0 i]
    by_cases hie : Even i
    · have hsub_not_even : ¬ Even (m - i) := by
        rw [Nat.even_iff] at hie ⊢
        rw [Nat.odd_iff] at hm_odd
        omega
      have hW : q115 E (m - i) = 0 := by
        unfold q115
        simp [hsub_not_even]
      simp [hW]
    · simp [hie]
  · have hm1_odd : Odd (m + 1) := Nat.not_even_iff_odd.mp hm1
    have hm_even : Even m := by
      rw [Nat.even_iff] at hm1 ⊢
      omega
    have hrec_m := hrec (m + 1) (Nat.succ_pos m)
    simp only [Nat.add_sub_cancel, hm1, ↓reduceIte, one_mul] at hrec_m
    have hU : q116 E (m + 1) = Polynomial.X * E (m + 1) := by
      unfold q116 q114
      simp [hm1_odd]
    rw [hU, hrec_m, mul_add]
    unfold q98
    rw [Finset.sum_range_succ]
    have hlast :
        Polynomial.C (Nat.choose m m : ℚ) * q117 E m * q115 E (m - m) =
          Polynomial.X * E m := by
      have hW0 : q115 E 0 = 1 := by
        unfold q115 q114
        simp
      rw [Nat.sub_self, Nat.choose_self, hW0, q118 E h0 m]
      simp [hm_even]
    rw [hlast, add_comm (Polynomial.X * E m)]
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi_lt : i < m := Finset.mem_range.mp hi
    have hsub_ne : m - i ≠ 0 := by omega
    rw [q118 E h0 i]
    by_cases hie : Even i
    · have hsub_even : Even (m - i) := by
        rw [Nat.even_iff] at hm_even hie ⊢
        omega
      have hW : q115 E (m - i) = Polynomial.X * E (m - i) := by
        unfold q115 q114
        simp [hsub_even, hsub_ne]
      rw [hW]
      simp only [hie, ↓reduceIte, mul_one]
      ring
    · simp [hie]

private lemma q123 (E : ℕ → Polynomial ℚ) (h0 : E 0 = 1)
    (hrec : ∀ n : ℕ, 1 ≤ n →
      E n = (if Even n then 0 else 1) * E (n - 1) +
        Polynomial.X * ∑ i ∈ Finset.range (n - 1),
          Polynomial.C (Nat.choose (n - 1) i : ℚ) * (if Even i then 1 else 0) *
            E i * E (n - 1 - i))
    (n : ℕ) :
    q98 (q115 E) (q115 E) n - q98 (q116 E) (q116 E) n = q100 n := by
  cases n with
  | zero =>
    unfold q98 q115 q116 q114 q100
    simp
  | succ m =>
    have hW : q98 (q115 E) (q115 E) (m + 1) = 2 * q98 (q99 (q115 E)) (q115 E) m := by
      rw [q112, q102 (q115 E) (q99 (q115 E)) m, two_mul]
    have hU : q98 (q116 E) (q116 E) (m + 1) = 2 * q98 (q99 (q116 E)) (q116 E) m := by
      rw [q112, q102 (q116 E) (q99 (q116 E)) m, two_mul]
    have hsW : q98 (q99 (q115 E)) (q115 E) m = q98 (q98 (q117 E) (q116 E)) (q115 E) m := by
      refine q101 (fun k _ => q121 E h0 hrec k) (fun _ _ => rfl)
    have hsU : q98 (q99 (q116 E)) (q116 E) m = q98 (q98 (q117 E) (q115 E)) (q116 E) m := by
      refine q101 (fun k _ => q122 E h0 hrec k) (fun _ _ => rfl)
    have heq : q98 (q99 (q115 E)) (q115 E) m = q98 (q99 (q116 E)) (q116 E) m := by
      rw [hsW, hsU, q111, q103 (q116 E) (q115 E), ← q111]
    rw [hW, hU, heq, sub_self]
    simp [q100]

private lemma q124 (E : ℕ → Polynomial ℚ) (h0 : E 0 = 1)
    (hrec : ∀ n : ℕ, 1 ≤ n →
      E n = (if Even n then 0 else 1) * E (n - 1) +
        Polynomial.X * ∑ i ∈ Finset.range (n - 1),
          Polynomial.C (Nat.choose (n - 1) i : ℚ) * (if Even i then 1 else 0) *
            E i * E (n - 1 - i))
    (n : ℕ) :
    2 * q114 E (n + 1) =
      q98 (q114 E) (q114 E) n + 2 * (Polynomial.X - 1) * q114 E n + q100 n := by
  have hPsucc : q114 E (n + 1) = q98 (q117 E) (q114 E) n := by
    rw [q119 E (n + 1), q121 E h0 hrec n, q122 E h0 hrec n]
    have hPfun : q98 (q117 E) (q114 E) n = q98 (q117 E) (fun k => q115 E k + q116 E k) n :=
      q101 (fun _ _ => rfl) (fun k _ => q119 E k)
    rw [hPfun, q105]
    ring
  have hWt : q98 (q117 E) (q114 E) n =
      q98 (q115 E) (q114 E) n + (Polynomial.X - 1) * q114 E n := by
    have hcongr : q98 (q117 E) (q114 E) n =
        q98 (fun k => q115 E k + (Polynomial.X - 1) * q100 k) (q114 E) n :=
      q101 (fun k _ => q120 E k) (fun _ _ => rfl)
    rw [hcongr, q104, q107, q110]
  have hWP : q98 (q115 E) (q114 E) n = q98 (q115 E) (q115 E) n + q98 (q115 E) (q116 E) n := by
    have hcongr : q98 (q115 E) (q114 E) n = q98 (q115 E) (fun k => q115 E k + q116 E k) n :=
      q101 (fun _ _ => rfl) (fun k _ => q119 E k)
    rw [hcongr, q105]
  have hPP : q98 (q114 E) (q114 E) n =
      q98 (q115 E) (q115 E) n + 2 * q98 (q115 E) (q116 E) n + q98 (q116 E) (q116 E) n := by
    have hcongr : q98 (q114 E) (q114 E) n =
        q98 (fun k => q115 E k + q116 E k) (fun k => q115 E k + q116 E k) n :=
      q101 (fun k _ => q119 E k) (fun k _ => q119 E k)
    rw [hcongr, q104, q105, q105, q102 (q116 E) (q115 E)]
    ring
  have hdiff := q123 E h0 hrec n
  rw [hPsucc, hWt, hWP, hPP]
  linear_combination hdiff

private noncomputable def q125 (E : ℕ → Polynomial ℚ) (n : ℕ) : Polynomial ℚ :=
  Polynomial.derivative (q114 E n)

private lemma q126 (n : ℕ) : Polynomial.derivative (q100 n) = 0 := by
  unfold q100
  by_cases hn : n = 0 <;> simp [hn]

private lemma q127 (E : ℕ → Polynomial ℚ) (h0 : E 0 = 1)
    (hrec : ∀ n : ℕ, 1 ≤ n →
      E n = (if Even n then 0 else 1) * E (n - 1) +
        Polynomial.X * ∑ i ∈ Finset.range (n - 1),
          Polynomial.C (Nat.choose (n - 1) i : ℚ) * (if Even i then 1 else 0) *
            E i * E (n - 1 - i))
    (n : ℕ) :
    q125 E (n + 1) =
      q98 (q114 E) (q125 E) n + q114 E n + (Polynomial.X - 1) * q125 E n := by
  have h2 := congrArg Polynomial.derivative (q124 E h0 hrec n)
  have h2C : (2 : Polynomial ℚ) = Polynomial.C 2 :=
    (map_ofNat (Polynomial.C : ℚ →+* Polynomial ℚ) 2).symm
  have hdL : Polynomial.derivative (2 * q114 E (n + 1)) = 2 * q125 E (n + 1) := by
    rw [h2C, Polynomial.derivative_C_mul]
    rfl
  have hdPP : Polynomial.derivative (q98 (q114 E) (q114 E) n) =
      2 * q98 (q114 E) (q125 E) n := by
    rw [q113]
    change q98 (q125 E) (q114 E) n + q98 (q114 E) (q125 E) n = 2 * q98 (q114 E) (q125 E) n
    rw [q102 (q125 E) (q114 E), two_mul]
  have hdX : Polynomial.derivative (2 * (Polynomial.X - 1) * q114 E n) =
      2 * (q114 E n + (Polynomial.X - 1) * q125 E n) := by
    have hmul : 2 * (Polynomial.X - 1) * q114 E n =
        Polynomial.C 2 * ((Polynomial.X - 1) * q114 E n) := by
      rw [← h2C]
      ring
    rw [hmul, Polynomial.derivative_C_mul, Polynomial.derivative_mul,
      Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_one,
      sub_zero, one_mul]
    change Polynomial.C 2 * (q114 E n + (Polynomial.X - 1) * q125 E n) =
      2 * (q114 E n + (Polynomial.X - 1) * q125 E n)
    rw [← h2C]
  rw [hdL, Polynomial.derivative_add, Polynomial.derivative_add,
    hdPP, hdX, q126, add_zero] at h2
  have h2_mul : 2 * q125 E (n + 1) =
      2 * (q98 (q114 E) (q125 E) n + q114 E n + (Polynomial.X - 1) * q125 E n) := by
    linear_combination h2
  exact mul_left_cancel₀ (by norm_num : (2 : Polynomial ℚ) ≠ 0) h2_mul

private lemma q128 (E : ℕ → Polynomial ℚ) (h0 : E 0 = 1)
    (hrec : ∀ n : ℕ, 1 ≤ n →
      E n = (if Even n then 0 else 1) * E (n - 1) +
        Polynomial.X * ∑ i ∈ Finset.range (n - 1),
          Polynomial.C (Nat.choose (n - 1) i : ℚ) * (if Even i then 1 else 0) *
            E i * E (n - 1 - i))
    (n : ℕ) :
    q114 E (n + 2) =
      q98 (q99 (q114 E)) (q114 E) n + (Polynomial.X - 1) * q114 E (n + 1) := by
  have h2 := q124 E h0 hrec (n + 1)
  have hd : q100 (n + 1) = 0 := by simp [q100]
  have hPP : q98 (q114 E) (q114 E) (n + 1) = 2 * q98 (q99 (q114 E)) (q114 E) n := by
    rw [q112, q102 (q114 E) (q99 (q114 E)) n, two_mul]
  rw [hd, add_zero, hPP] at h2
  have h2_mul : 2 * q114 E (n + 2) =
      2 * (q98 (q99 (q114 E)) (q114 E) n + (Polynomial.X - 1) * q114 E (n + 1)) := by
    linear_combination h2
  exact mul_left_cancel₀ (by norm_num : (2 : Polynomial ℚ) ≠ 0) h2_mul

private lemma q129 (E : ℕ → Polynomial ℚ) (h0 : E 0 = 1)
    (hrec : ∀ n : ℕ, 1 ≤ n →
      E n = (if Even n then 0 else 1) * E (n - 1) +
        Polynomial.X * ∑ i ∈ Finset.range (n - 1),
          Polynomial.C (Nat.choose (n - 1) i : ℚ) * (if Even i then 1 else 0) *
            E i * E (n - 1 - i))
    (n : ℕ) :
    q98 (q114 E) (fun k => ((k + 1 : ℕ) : Polynomial ℚ) * q114 E k) n =
      ((n + 2 : ℕ) : Polynomial ℚ) * q114 E (n + 1) -
        ((n + 2 : ℕ) : Polynomial ℚ) * (Polynomial.X - 1) * q114 E n - q100 n := by
  have h2sum :
      2 * q98 (q114 E) (fun k => ((k + 1 : ℕ) : Polynomial ℚ) * q114 E k) n =
        ((n + 2 : ℕ) : Polynomial ℚ) * q98 (q114 E) (q114 E) n := by
    rw [two_mul]
    nth_rw 2 [q102]
    unfold q98
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hcast : ((n - k + 1 : ℕ) : Polynomial ℚ) + ((k + 1 : ℕ) : Polynomial ℚ) =
        ((n + 2 : ℕ) : Polynomial ℚ) := by
      exact_mod_cast (by omega : (n - k + 1) + (k + 1) = n + 2)
    calc
      Polynomial.C (Nat.choose n k : ℚ) * q114 E k *
            (((n - k + 1 : ℕ) : Polynomial ℚ) * q114 E (n - k)) +
          Polynomial.C (Nat.choose n k : ℚ) *
            (((k + 1 : ℕ) : Polynomial ℚ) * q114 E k) * q114 E (n - k)
        = Polynomial.C (Nat.choose n k : ℚ) *
            (((n - k + 1 : ℕ) : Polynomial ℚ) + ((k + 1 : ℕ) : Polynomial ℚ)) *
            q114 E k * q114 E (n - k) := by ring
      _ = ((n + 2 : ℕ) : Polynomial ℚ) *
            (Polynomial.C (Nat.choose n k : ℚ) * q114 E k * q114 E (n - k)) := by
          rw [hcast]
          ring
  have hPP := q124 E h0 hrec n
  have hdelta : ((n + 2 : ℕ) : Polynomial ℚ) * q100 n = 2 * q100 n := by
    cases n with
    | zero => simp [q100]
    | succ m => simp [q100]
  have h2_mul :
      2 * q98 (q114 E) (fun k => ((k + 1 : ℕ) : Polynomial ℚ) * q114 E k) n =
        2 * (((n + 2 : ℕ) : Polynomial ℚ) * q114 E (n + 1) -
          ((n + 2 : ℕ) : Polynomial ℚ) * (Polynomial.X - 1) * q114 E n - q100 n) := by
    rw [h2sum]
    linear_combination -((n + 2 : ℕ) : Polynomial ℚ) * hPP - hdelta
  exact mul_left_cancel₀ (by norm_num : (2 : Polynomial ℚ) ≠ 0) h2_mul

private noncomputable def q130 (E : ℕ → Polynomial ℚ) (n : ℕ) : Polynomial ℚ :=
  q114 E (n + 1) - ((n + 1 : ℕ) : Polynomial ℚ) * (Polynomial.X - 1) * q114 E n -
    Polynomial.X * (2 - Polynomial.X) * q125 E n

private noncomputable def q131 (E : ℕ → Polynomial ℚ) (n : ℕ) : Polynomial ℚ :=
  q130 E n - q100 n

private lemma q132 (E : ℕ → Polynomial ℚ) (h0 : E 0 = 1)
    (hrec : ∀ n : ℕ, 1 ≤ n →
      E n = (if Even n then 0 else 1) * E (n - 1) +
        Polynomial.X * ∑ i ∈ Finset.range (n - 1),
          Polynomial.C (Nat.choose (n - 1) i : ℚ) * (if Even i then 1 else 0) *
            E i * E (n - 1 - i)) :
    q131 E 0 = 0 := by
  have h1 := hrec 1 (le_refl 1)
  simp [h0] at h1
  unfold q131 q130 q125 q114 q100
  simp [h1]

private lemma q133 (E : ℕ → Polynomial ℚ) (h0 : E 0 = 1)
    (hrec : ∀ n : ℕ, 1 ≤ n →
      E n = (if Even n then 0 else 1) * E (n - 1) +
        Polynomial.X * ∑ i ∈ Finset.range (n - 1),
          Polynomial.C (Nat.choose (n - 1) i : ℚ) * (if Even i then 1 else 0) *
            E i * E (n - 1 - i))
    (n : ℕ) :
    q131 E (n + 1) =
      q98 (q114 E) (q131 E) n + (Polynomial.X - 1) * q131 E n := by
  have hdelta1 : q100 (n + 1) = 0 := by simp [q100]
  have hconv : q98 (q114 E) (q131 E) n =
      q98 (q99 (q114 E)) (q114 E) n -
        (Polynomial.X - 1) * (((n + 2 : ℕ) : Polynomial ℚ) * q114 E (n + 1) -
          ((n + 2 : ℕ) : Polynomial ℚ) * (Polynomial.X - 1) * q114 E n - q100 n) -
        Polynomial.X * (2 - Polynomial.X) * q98 (q114 E) (q125 E) n - q114 E n := by
    have hfun : q98 (q114 E) (q131 E) n =
        q98 (q114 E) (fun k =>
          q99 (q114 E) k -
            (Polynomial.X - 1) * (((k + 1 : ℕ) : Polynomial ℚ) * q114 E k) -
            Polynomial.X * (2 - Polynomial.X) * q125 E k - q100 k) n := by
      refine q101 (fun _ _ => rfl) fun k _ => ?_
      unfold q131 q130 q99
      ring
    rw [hfun, q106, q106, q106,
      q102 (q114 E) (q99 (q114 E)) n, q108, q108,
      q109, q129 E h0 hrec n]
  have hLHS : q131 E (n + 1) =
      q98 (q99 (q114 E)) (q114 E) n + (Polynomial.X - 1) * q114 E (n + 1) -
        ((n + 2 : ℕ) : Polynomial ℚ) * (Polynomial.X - 1) * q114 E (n + 1) -
        Polynomial.X * (2 - Polynomial.X) *
          (q98 (q114 E) (q125 E) n + q114 E n + (Polynomial.X - 1) * q125 E n) := by
    unfold q131 q130
    rw [hdelta1, sub_zero, q128 E h0 hrec n, q127 E h0 hrec n]
  rw [hLHS, hconv]
  have hGamma : (Polynomial.X - 1) * q131 E n =
      (Polynomial.X - 1) * (q114 E (n + 1) -
        ((n + 1 : ℕ) : Polynomial ℚ) * (Polynomial.X - 1) * q114 E n -
        Polynomial.X * (2 - Polynomial.X) * q125 E n - q100 n) := by
    rfl
  rw [hGamma]
  have hcast : ((n + 2 : ℕ) : Polynomial ℚ) = ((n + 1 : ℕ) : Polynomial ℚ) + 1 := by
    push_cast
    ring
  rw [hcast]
  ring

private lemma q134 (E : ℕ → Polynomial ℚ) (h0 : E 0 = 1)
    (hrec : ∀ n : ℕ, 1 ≤ n →
      E n = (if Even n then 0 else 1) * E (n - 1) +
        Polynomial.X * ∑ i ∈ Finset.range (n - 1),
          Polynomial.C (Nat.choose (n - 1) i : ℚ) * (if Even i then 1 else 0) *
            E i * E (n - 1 - i)) :
    ∀ n : ℕ, q131 E n = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact q132 E h0 hrec
    | succ m =>
      rw [q133 E h0 hrec m]
      have hconv : q98 (q114 E) (q131 E) m = 0 := by
        unfold q98
        refine Finset.sum_eq_zero fun k hk => ?_
        have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hm_lt : m - k < m + 1 := by omega
        rw [ih (m - k) hm_lt, mul_zero]
      rw [hconv, ih m (Nat.lt_succ_self m), mul_zero, zero_add]

theorem q135 (E : ℕ → Polynomial ℚ)
    (h0 : E 0 = 1)
    (hrec : ∀ n : ℕ, 1 ≤ n →
      E n = (if Even n then 0 else 1) * E (n - 1) +
        Polynomial.X * ∑ i ∈ Finset.range (n - 1),
          Polynomial.C (Nat.choose (n - 1) i : ℚ) * (if Even i then 1 else 0) *
            E i * E (n - 1 - i)) :
    ∀ n : ℕ, 1 ≤ n →
      E (n + 1) = (1 + (n : Polynomial ℚ) * (Polynomial.X - 1)) * E n +
        Polynomial.X * (2 - Polynomial.X) * Polynomial.derivative (E n) := by
  intro n hn
  have hDelta := q134 E h0 hrec n
  have hn_ne : n ≠ 0 := by omega
  have hdelta : q100 n = 0 := by simp [q100, hn_ne]
  have hPn : q114 E n = Polynomial.X * E n := by
    unfold q114
    simp [hn_ne]
  have hPn1 : q114 E (n + 1) = Polynomial.X * E (n + 1) := by
    unfold q114
    simp
  have hQn : q125 E n = E n + Polynomial.X * Polynomial.derivative (E n) := by
    unfold q125
    rw [hPn, Polynomial.derivative_mul, Polynomial.derivative_X, one_mul]
  unfold q131 q130 at hDelta
  rw [hdelta, sub_zero, hPn1, hPn, hQn] at hDelta
  have hmul : Polynomial.X * E (n + 1) =
      Polynomial.X * ((1 + (n : Polynomial ℚ) * (Polynomial.X - 1)) * E n +
        Polynomial.X * (2 - Polynomial.X) * Polynomial.derivative (E n)) := by
    have hcast : ((n + 1 : ℕ) : Polynomial ℚ) = (n : Polynomial ℚ) + 1 := by
      push_cast
      ring
    rw [hcast] at hDelta
    linear_combination hDelta
  exact mul_left_cancel₀ Polynomial.X_ne_zero hmul


noncomputable def q136 (m : ℕ) : Polynomial ℚ :=
  ∑ w ∈ (Finset.univ : Finset (Equiv.Perm (Fin m))).filter IsSimsun,
    Polynomial.X ^ (m - permDes w)

theorem q137 : q136 0 = 1 := by
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 0))) = {1} := by
    ext w
    simp [Subsingleton.elim w 1]
  have hsim : IsSimsun (1 : Equiv.Perm (Fin 0)) := by
    intro j i hi
    simp at hi
  have hdes : permDes (1 : Equiv.Perm (Fin 0)) = 0 := by
    simp [permDes]
  rw [q136, huniv, Finset.filter_singleton, if_pos hsim, Finset.sum_singleton, hdes]
  simp

private def q138 {m : ℕ} (pos : Fin (m + 1)) (v : Equiv.Perm (Fin m)) :
    Fin (m + 1) → Fin (m + 1) :=
  pos.insertNth (Fin.last m) (fun i => (v i).castSucc)

private def q139 {m : ℕ} (pos : Fin (m + 1)) (v : Equiv.Perm (Fin m)) :
    Fin (m + 1) → Fin (m + 1) :=
  (Fin.last m).insertNth pos (fun k => pos.succAbove (v⁻¹ k))

private lemma q140 {m : ℕ} (k : Fin m) :
    (Fin.last m).succAbove k = k.castSucc := by
  simp [Fin.succAbove]

private lemma q141 {m : ℕ} (pos : Fin (m + 1))
    (v : Equiv.Perm (Fin m)) (x : Fin (m + 1)) :
    q139 pos v (q138 pos v x) = x := by
  by_cases hx : x = pos
  · subst hx
    simp [q138, q139]
  · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hx
    have h1 : q138 pos v (pos.succAbove i) = (Fin.last m).succAbove (v i) := by
      simp [q138, q140]
    rw [h1]
    simp [q139]

private lemma q142 {m : ℕ} (pos : Fin (m + 1))
    (v : Equiv.Perm (Fin m)) (y : Fin (m + 1)) :
    q138 pos v (q139 pos v y) = y := by
  by_cases hy : y = Fin.last m
  · subst hy
    simp [q138, q139]
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hy
    have h1 : q139 pos v ((Fin.last m).succAbove k) = pos.succAbove (v⁻¹ k) := by
      simp [q139]
    rw [h1]
    simp [q138, q140]

private def q143 {m : ℕ} (pos : Fin (m + 1)) (v : Equiv.Perm (Fin m)) :
    Equiv.Perm (Fin (m + 1)) where
  toFun := q138 pos v
  invFun := q139 pos v
  left_inv := q141 pos v
  right_inv := q142 pos v

private lemma q144 {m : ℕ} (pos : Fin (m + 1)) (v : Equiv.Perm (Fin m)) :
    q143 pos v pos = Fin.last m := by
  simp [q143, q138]

private lemma q145 {m : ℕ} (pos : Fin (m + 1))
    (v : Equiv.Perm (Fin m)) (i : Fin m) :
    q143 pos v (pos.succAbove i) = (v i).castSucc := by
  simp [q143, q138]

private lemma q146 {m : ℕ} (pos : Fin (m + 1)) (v : Equiv.Perm (Fin m)) :
    (q143 pos v)⁻¹ (Fin.last m) = pos := by
  rw [Equiv.Perm.inv_eq_iff_eq]
  exact (q144 pos v).symm

private lemma q147 {m : ℕ} (w : Equiv.Perm (Fin (m + 1))) (i : Fin m) :
    (w ((w⁻¹ (Fin.last m)).succAbove i) : ℕ) < m := by
  have hne : w ((w⁻¹ (Fin.last m)).succAbove i) ≠ Fin.last m := by
    intro heq
    have : (w⁻¹ (Fin.last m)).succAbove i = w⁻¹ (Fin.last m) :=
      w.injective (by simpa using heq)
    exact Fin.succAbove_ne (w⁻¹ (Fin.last m)) i this
  have hlt := (w ((w⁻¹ (Fin.last m)).succAbove i)).isLt
  have hval : (w ((w⁻¹ (Fin.last m)).succAbove i) : ℕ) ≠ m := by
    intro hv
    apply hne
    ext
    exact hv
  omega

private def q148 {m : ℕ} (w : Equiv.Perm (Fin (m + 1))) (i : Fin m) : Fin m :=
  ⟨(w ((w⁻¹ (Fin.last m)).succAbove i) : ℕ), q147 w i⟩

private lemma q149 {m : ℕ} (w : Equiv.Perm (Fin (m + 1))) (i : Fin m) :
    (q148 w i).castSucc = w ((w⁻¹ (Fin.last m)).succAbove i) := by
  ext
  rfl

private def q150 {m : ℕ} (w : Equiv.Perm (Fin (m + 1))) (k : Fin m) : Fin m :=
  let pos := w⁻¹ (Fin.last m)
  let y := w⁻¹ k.castSucc
  if hy : (y : ℕ) < (pos : ℕ) then
    ⟨y.val, lt_of_lt_of_le hy (Nat.le_of_lt_succ pos.isLt)⟩
  else
    ⟨y.val - 1, by
      have hne : y ≠ pos := by
        intro heq
        have : k.castSucc = Fin.last m := by simpa [y, pos] using congrArg w heq
        exact Fin.castSucc_ne_last k this
      have hygt : (pos : ℕ) < (y : ℕ) := by
        have hne' : (y : ℕ) ≠ (pos : ℕ) := fun h => hne (Fin.ext h)
        omega
      have hylt := y.isLt
      omega⟩

private lemma q151 {m : ℕ} (w : Equiv.Perm (Fin (m + 1))) (k : Fin m) :
    (w⁻¹ (Fin.last m)).succAbove (q150 w k) = w⁻¹ k.castSucc := by
  dsimp only [q150]
  split_ifs with hy
  · rw [Fin.succAbove_of_castSucc_lt]
    · ext; rfl
    · exact Fin.lt_def.mpr hy
  · have hne : w⁻¹ k.castSucc ≠ w⁻¹ (Fin.last m) := by
      intro heq
      have : k.castSucc = Fin.last m := by simpa using congrArg w heq
      exact Fin.castSucc_ne_last k this
    have hygt : (w⁻¹ (Fin.last m) : ℕ) < (w⁻¹ k.castSucc : ℕ) := by
      have hne' : (w⁻¹ k.castSucc : ℕ) ≠ (w⁻¹ (Fin.last m) : ℕ) := fun h => hne (Fin.ext h)
      omega
    rw [Fin.succAbove_of_le_castSucc]
    · apply Fin.ext
      change (w⁻¹ k.castSucc : ℕ) - 1 + 1 = (w⁻¹ k.castSucc : ℕ)
      omega
    · rw [Fin.le_def]
      change (w⁻¹ (Fin.last m) : ℕ) ≤ (w⁻¹ k.castSucc : ℕ) - 1
      omega

private lemma q152 {m : ℕ} (w : Equiv.Perm (Fin (m + 1))) (i : Fin m) :
    q150 w (q148 w i) = i := by
  apply (w⁻¹ (Fin.last m)).succAbove_right_injective
  rw [q151, q149]
  simp

private lemma q153 {m : ℕ} (w : Equiv.Perm (Fin (m + 1))) (k : Fin m) :
    q148 w (q150 w k) = k := by
  apply Fin.castSucc_injective
  rw [q149, q151]
  simp

private def q154 {m : ℕ} (w : Equiv.Perm (Fin (m + 1))) : Equiv.Perm (Fin m) where
  toFun := q148 w
  invFun := q150 w
  left_inv := q152 w
  right_inv := q153 w

private def q155 (m : ℕ) :
    (Fin (m + 1) × Equiv.Perm (Fin m)) ≃ Equiv.Perm (Fin (m + 1)) where
  toFun p := q143 p.1 p.2
  invFun w := (w⁻¹ (Fin.last m), q154 w)
  left_inv p := by
    rcases p with ⟨pos, v⟩
    ext1
    · exact q146 pos v
    · apply Equiv.Perm.ext
      intro i
      simp only [q154, Equiv.coe_fn_mk]
      apply Fin.castSucc_injective
      rw [q149, q146, q145]
  right_inv w := by
    apply Equiv.Perm.ext
    intro x
    let pos := w⁻¹ (Fin.last m)
    by_cases hx : x = pos
    · subst hx
      rw [q144]
      simp [pos]
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hx
      rw [q145]
      simp only [q154, Equiv.coe_fn_mk]
      exact q149 w i

/- Step 2: Simsun characterization under q143 -/

private lemma q156 {n : ℕ} (l : List (Fin n)) :
    (do let a ← l; pure (a : ℕ)) = l.map Fin.val := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change (a : ℕ) :: (do let x ← l; pure (x : ℕ)) = (a : ℕ) :: l.map Fin.val
    rw [ih]

private lemma q157 {n : ℕ} (l : List (Fin n)) :
    NoDoubleDescent (l.map Fin.val) ↔ NoDoubleDescent l := by
  unfold NoDoubleDescent
  simp only [List.length_map, List.getElem_map]
  constructor
  · intro h i hi ⟨h1, h2⟩
    exact h i hi ⟨Fin.lt_def.mpr h1, Fin.lt_def.mpr h2⟩
  · intro h i hi ⟨h1, h2⟩
    exact h i hi ⟨Fin.lt_def.mp h1, Fin.lt_def.mp h2⟩

private lemma q158 {α : Type*} [LinearOrder α] :
    ∀ {l₁ l₂ : List α}, l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) →
      (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, hmem => nomatch (hmem b).mpr List.mem_cons_self
  | a :: _, [], _, _, hmem => nomatch (hmem a).mp List.mem_cons_self
  | a :: l₁', b :: l₂', h₁, h₂, hmem => by
    rw [List.pairwise_cons] at h₁ h₂
    have hab : a = b := by
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · have ha : a ∈ b :: l₂' := (hmem a).mp List.mem_cons_self
        rcases List.mem_cons.mp ha with rfl | ha'
        · exact False.elim (lt_irrefl _ hlt)
        · exact False.elim (lt_asymm hlt (h₂.1 a ha'))
      · rfl
      · have hb : b ∈ a :: l₁' := (hmem b).mpr List.mem_cons_self
        rcases List.mem_cons.mp hb with rfl | hb'
        · exact False.elim (lt_irrefl _ hgt)
        · exact False.elim (lt_asymm hgt (h₁.1 b hb'))
    subst hab
    congr 1
    apply q158 h₁.2 h₂.2
    intro x
    by_cases hxa : x = a
    · subst hxa
      constructor
      · intro hx; exact False.elim (lt_irrefl _ (h₁.1 x hx))
      · intro hx; exact False.elim (lt_irrefl _ (h₂.1 x hx))
    · have h := hmem x
      simp only [List.mem_cons, hxa, false_or] at h
      exact h

private lemma q159 (n : ℕ) : (List.finRange n).Pairwise (· < ·) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simpa [Fin.lt_def] using hij

private lemma q160 {m : ℕ} (pos : Fin (m + 1)) :
    (List.finRange (m + 1)).filter (fun x => decide (x ≠ pos)) =
      (List.finRange m).map pos.succAbove := by
  apply q158
  · exact (q159 (m + 1)).filter _
  · exact (q159 m).map _ (fun a b hab => pos.strictMono_succAbove hab)
  · intro x
    simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, List.mem_map]
    constructor
    · intro hne
      obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hne
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact Fin.succAbove_ne pos i

private lemma q161 {m j : ℕ} (hj : j ≤ m) (pos : Fin (m + 1))
    (v : Equiv.Perm (Fin m)) :
    (((List.finRange (m + 1)).map (q143 pos v)).filter fun x => (x : ℕ) < j) =
      (((List.finRange m).map v).filter fun x => (x : ℕ) < j) := by
  rw [q156, q156, List.map_map, List.map_map,
    List.filter_map, List.filter_map]
  have hfilt :
      (List.finRange (m + 1)).filter ((fun x => decide (x < j)) ∘ Fin.val ∘ ⇑(q143 pos v)) =
        ((List.finRange (m + 1)).filter (fun x => decide (x ≠ pos))).filter
          ((fun x => decide (x < j)) ∘ Fin.val ∘ ⇑(q143 pos v)) := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro x _
    by_cases hx : x = pos
    · subst hx
      have hnot : ¬ ((q143 x v x : ℕ) < j) := by
        rw [q144]
        simp only [Fin.val_last]
        omega
      simp only [Function.comp_apply, decide_eq_false hnot, ne_eq, not_true_eq_false, decide_false,
        Bool.false_and]
    · simp [hx]
  rw [hfilt, q160, ← List.filter_map, List.map_map]
  have hcomp : (Fin.val ∘ ⇑(q143 pos v)) ∘ pos.succAbove = Fin.val ∘ ⇑v := by
    funext i
    change ((q143 pos v (pos.succAbove i) : Fin (m + 1)) : ℕ) = (v i : ℕ)
    rw [q145]
    rfl
  rw [hcomp, ← List.filter_map]

private lemma q162 {n j : ℕ} (hj : n ≤ j) (w : Equiv.Perm (Fin n)) :
    (((List.finRange n).map w).filter fun x => (x : ℕ) < j) =
      ((List.finRange n).map w).map Fin.val := by
  rw [q156]
  apply List.filter_eq_self.mpr
  intro y hy
  rw [List.mem_map] at hy
  rcases hy with ⟨x, _, rfl⟩
  simp only [decide_eq_true_eq]
  exact lt_of_lt_of_le x.isLt hj

private lemma q163 {m : ℕ} (pos : Fin (m + 1)) (v : Equiv.Perm (Fin m))
    {k : ℕ} (hk : k < m + 1) (hklt : k < (pos : ℕ)) :
    q143 pos v ⟨k, hk⟩ = (v ⟨k, lt_of_lt_of_le hklt (Nat.le_of_lt_succ pos.isLt)⟩).castSucc := by
  have hk' : k < m := lt_of_lt_of_le hklt (Nat.le_of_lt_succ pos.isLt)
  have hsub : pos.succAbove ⟨k, hk'⟩ = ⟨k, hk⟩ := by
    rw [Fin.succAbove_of_castSucc_lt]
    · rfl
    · exact Fin.lt_def.mpr hklt
  rw [← hsub, q145]

private lemma q164 {m : ℕ} (pos : Fin (m + 1)) (v : Equiv.Perm (Fin m))
    {k : ℕ} (hk : k < m + 1) (hkeq : k = (pos : ℕ)) :
    q143 pos v ⟨k, hk⟩ = Fin.last m := by
  have : (⟨k, hk⟩ : Fin (m + 1)) = pos := Fin.ext hkeq
  rw [this, q144]

private lemma q165 {m : ℕ} (pos : Fin (m + 1)) (v : Equiv.Perm (Fin m))
    {k : ℕ} (hk : k < m + 1) (hkgt : (pos : ℕ) < k) :
    q143 pos v ⟨k, hk⟩ = (v ⟨k - 1, by omega⟩).castSucc := by
  have hk1 : k - 1 < m := by omega
  have hsub : pos.succAbove ⟨k - 1, hk1⟩ = ⟨k, hk⟩ := by
    rw [Fin.succAbove_of_le_castSucc]
    · ext; simp; omega
    · exact Fin.le_def.mpr (by simp; omega)
  rw [← hsub, q145]

private def q166 {m : ℕ} (v : Equiv.Perm (Fin m)) (pos : Fin (m + 1)) : Prop :=
  ∃ h : (pos : ℕ) + 1 < m, v ⟨(pos : ℕ) + 1, h⟩ < v ⟨pos, Nat.lt_of_succ_lt h⟩

private lemma q167 {m : ℕ} (pos : Fin (m + 1))
    (v : Equiv.Perm (Fin m)) (hv : IsSimsun v) :
    NoDoubleDescent ((List.finRange (m + 1)).map (q143 pos v)) ↔ ¬ q166 v pos := by
  have hvfull : NoDoubleDescent ((List.finRange m).map v) := by
    have h := hv m
    rw [q162 (le_refl m) v, q157] at h
    exact h
  unfold NoDoubleDescent at hvfull ⊢
  simp only [List.length_map, List.length_finRange, List.getElem_map, List.getElem_finRange,
    Fin.cast_mk] at hvfull ⊢
  constructor
  · intro hndd ⟨hpos, hlt⟩
    apply hndd (pos : ℕ) (by omega)
    have h0 : q143 pos v ⟨(pos : ℕ), by omega⟩ = Fin.last m :=
      q164 pos v (by omega) rfl
    have h1 : q143 pos v ⟨(pos : ℕ) + 1, by omega⟩ =
        (v ⟨(pos : ℕ), Nat.lt_of_succ_lt hpos⟩).castSucc :=
      q165 pos v (by omega) (Nat.lt_succ_self _)
    have h2 : q143 pos v ⟨(pos : ℕ) + 2, by omega⟩ = (v ⟨(pos : ℕ) + 1, hpos⟩).castSucc :=
      q165 pos v (by omega) (by omega)
    rw [h0]
    rw [h1]
    rw [h2]
    exact ⟨Fin.castSucc_lt_last _, Fin.castSucc_lt_castSucc_iff.mpr hlt⟩
  · intro hnot i hi ⟨h1, h2⟩
    rcases lt_trichotomy (pos : ℕ) i with hpi | hpi | hip
    · have ha : q143 pos v ⟨i, by omega⟩ = (v ⟨i - 1, by omega⟩).castSucc :=
        q165 pos v (by omega) hpi
      have hb : q143 pos v ⟨i + 1, by omega⟩ = (v ⟨i, by omega⟩).castSucc :=
        q165 pos v (by omega) (by omega)
      have hc : q143 pos v ⟨i + 2, hi⟩ = (v ⟨i + 1, by omega⟩).castSucc :=
        q165 pos v hi (by omega)
      rw [ha] at h1
      rw [hb] at h1 h2
      rw [hc] at h2
      have h1' := Fin.castSucc_lt_castSucc_iff.mp h1
      have h2' := Fin.castSucc_lt_castSucc_iff.mp h2
      have hi1 : (i - 1) + 2 < m := by omega
      have heq1 : (⟨i - 1 + 1, by omega⟩ : Fin m) = ⟨i, by omega⟩ := Fin.ext (by simp; omega)
      have heq2 : (⟨i - 1 + 2, hi1⟩ : Fin m) = ⟨i + 1, by omega⟩ := Fin.ext (by simp; omega)
      rw [← heq1] at h1' h2'
      rw [← heq2] at h2'
      exact hvfull (i - 1) hi1 ⟨h1', h2'⟩
    · apply hnot
      have hpos : (pos : ℕ) + 1 < m := by omega
      refine ⟨hpos, ?_⟩
      have hb : q143 pos v ⟨i + 1, by omega⟩ =
          (v ⟨(pos : ℕ), Nat.lt_of_succ_lt hpos⟩).castSucc := by
        rw [q165 pos v (by omega) (by omega)]
        congr 2; ext; simp; omega
      have hc : q143 pos v ⟨i + 2, hi⟩ = (v ⟨(pos : ℕ) + 1, hpos⟩).castSucc := by
        rw [q165 pos v hi (by omega)]
        congr 2; ext; simp; omega
      rw [hb, hc] at h2
      exact Fin.castSucc_lt_castSucc_iff.mp h2
    · rcases Nat.lt_or_eq_of_le (by omega : i + 1 ≤ (pos : ℕ)) with hip1 | hpi1
      · rcases Nat.lt_or_eq_of_le (by omega : i + 2 ≤ (pos : ℕ)) with hip2 | hpi2
        · have ha : q143 pos v ⟨i, by omega⟩ = (v ⟨i, by omega⟩).castSucc :=
            q163 pos v (by omega) hip
          have hb : q143 pos v ⟨i + 1, by omega⟩ = (v ⟨i + 1, by omega⟩).castSucc :=
            q163 pos v (by omega) hip1
          have hc : q143 pos v ⟨i + 2, hi⟩ = (v ⟨i + 2, by omega⟩).castSucc :=
            q163 pos v hi hip2
          rw [ha] at h1
          rw [hb] at h1 h2
          rw [hc] at h2
          exact hvfull i (by omega)
            ⟨Fin.castSucc_lt_castSucc_iff.mp h1, Fin.castSucc_lt_castSucc_iff.mp h2⟩
        · have hc : q143 pos v ⟨i + 2, hi⟩ = Fin.last m :=
            q164 pos v hi hpi2
          rw [hc] at h2
          exact not_lt_of_ge (Fin.le_last _) h2
      · have hb : q143 pos v ⟨i + 1, by omega⟩ = Fin.last m :=
          q164 pos v (by omega) hpi1
        rw [hb] at h1
        exact not_lt_of_ge (Fin.le_last _) h1

private lemma q168 {m : ℕ} (pos : Fin (m + 1)) (v : Equiv.Perm (Fin m)) :
    IsSimsun (q143 pos v) ↔ IsSimsun v ∧ ¬ q166 v pos := by
  constructor
  · intro hsim
    have hv : IsSimsun v := by
      intro j
      by_cases hj : j ≤ m
      · have h := hsim j
        rwa [q161 hj pos v] at h
      · have h := hsim m
        rw [q161 (le_refl m) pos v] at h
        rw [q162 (le_refl m) v, q157] at h
        rw [q162 (by omega) v, q157]
        exact h
    refine ⟨hv, ?_⟩
    have h := hsim (m + 1)
    rw [q162 (le_refl (m + 1)) (q143 pos v), q157] at h
    exact (q167 pos v hv).mp h
  · rintro ⟨hv, hnot⟩ j
    by_cases hj : j ≤ m
    · rw [q161 hj pos v]
      exact hv j
    · rw [q162 (by omega) (q143 pos v), q157]
      exact (q167 pos v hv).mpr hnot

/- Step 3: Descent sets and counting -/

private def q169 {m : ℕ} (v : Equiv.Perm (Fin m)) : Finset (Fin m) :=
  Finset.univ.filter fun i : Fin m =>
    ∃ h : (i : ℕ) + 1 < m, v ⟨(i : ℕ) + 1, h⟩ < v i

private lemma q170 {m : ℕ} (v : Equiv.Perm (Fin m)) :
    (q169 v).card = permDes v :=
  rfl

private def q171 {m : ℕ} (v : Equiv.Perm (Fin m)) : Finset (Fin m) :=
  Finset.univ.filter fun j : Fin m =>
    ∃ _ : 0 < (j : ℕ), v j < v ⟨(j : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ 1) j.isLt⟩

private lemma q172 {m : ℕ} (v : Equiv.Perm (Fin m)) :
    (q171 v).card = permDes v := by
  rw [← q170 v]
  symm
  refine Finset.card_bij (fun i hi => ⟨(i : ℕ) + 1, ?_⟩) ?_ ?_ ?_
  · simp only [q169, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact hi.1
  · intro i hi
    simp only [q169, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rcases hi with ⟨h, hlt⟩
    simp only [q171, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨Nat.succ_pos _, ?_⟩
    have heq : (⟨(i : ℕ) + 1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ 1) h⟩ : Fin m) = i :=
      Fin.ext (Nat.add_sub_cancel _ 1)
    rw [heq]
    exact hlt
  · intro a _ b _ hab
    ext
    have := congrArg Fin.val hab
    dsimp at this
    omega
  · intro j hj
    simp only [q171, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rcases hj with ⟨hpos, hlt⟩
    refine ⟨⟨(j : ℕ) - 1, by omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
    simp only [q169, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨by have := j.isLt; omega, ?_⟩
    have heq : (⟨((j : ℕ) - 1) + 1, by have := j.isLt; omega⟩ : Fin m) = j :=
      Fin.ext (by dsimp; omega)
    rw [heq]
    exact hlt

private lemma q173 {m : ℕ} (v : Equiv.Perm (Fin m)) (hv : IsSimsun v) :
    Disjoint (q169 v) (q171 v) := by
  rw [Finset.disjoint_left]
  intro i hi0 hi1
  simp only [q169, Finset.mem_filter, Finset.mem_univ, true_and] at hi0
  simp only [q171, Finset.mem_filter, Finset.mem_univ, true_and] at hi1
  rcases hi0 with ⟨hlt, h1⟩
  rcases hi1 with ⟨hpos, h2⟩
  have hvfull : NoDoubleDescent ((List.finRange m).map v) := by
    have h := hv m
    rwa [q162 (le_refl m) v, q157] at h
  unfold NoDoubleDescent at hvfull
  simp only [List.length_map, List.length_finRange, List.getElem_map, List.getElem_finRange,
    Fin.cast_mk] at hvfull
  apply hvfull ((i : ℕ) - 1) (by omega)
  have heq1 : (⟨(i : ℕ) - 1 + 1, by omega⟩ : Fin m) = i := Fin.ext (by simp; omega)
  have heq2 : (⟨(i : ℕ) - 1 + 2, by omega⟩ : Fin m) = ⟨(i : ℕ) + 1, hlt⟩ :=
    Fin.ext (by simp; omega)
  rw [heq1, heq2]
  exact ⟨h2, h1⟩

private lemma q174 {m : ℕ} (v : Equiv.Perm (Fin m)) (hv : IsSimsun v) :
    2 * permDes v ≤ m := by
  have hcard : (q169 v ∪ q171 v).card ≤ (Finset.univ : Finset (Fin m)).card :=
    Finset.card_le_univ _
  rw [Finset.card_union_of_disjoint (q173 v hv),
    q170, q172, Finset.card_fin] at hcard
  omega

private def q175 {m : ℕ} (v : Equiv.Perm (Fin m)) : Finset (Fin (m + 1)) :=
  (q169 v).map Fin.castSuccEmb

private def q176 {m : ℕ} (v : Equiv.Perm (Fin m)) : Finset (Fin (m + 1)) :=
  (q171 v).map Fin.castSuccEmb

private lemma q177 {m : ℕ} (v : Equiv.Perm (Fin m)) (pos : Fin (m + 1)) :
    pos ∈ q175 v ↔ q166 v pos := by
  simp only [q175, Finset.mem_map, Fin.castSuccEmb_apply, q169, Finset.mem_filter,
    Finset.mem_univ, true_and, q166]
  constructor
  · rintro ⟨i, ⟨hi, hlt⟩, rfl⟩
    exact ⟨hi, hlt⟩
  · rintro ⟨hpos, hlt⟩
    refine ⟨⟨pos, Nat.lt_of_succ_lt hpos⟩, ⟨hpos, hlt⟩, by ext; rfl⟩

private lemma q178 {m : ℕ} (v : Equiv.Perm (Fin m)) : Fin.last m ∉ q175 v := by
  simp only [q175, Finset.mem_map, Fin.castSuccEmb_apply]
  rintro ⟨i, _, hi⟩
  exact Fin.castSucc_ne_last i hi

private lemma q179 {m : ℕ} (v : Equiv.Perm (Fin m)) : Fin.last m ∉ q176 v := by
  simp only [q176, Finset.mem_map, Fin.castSuccEmb_apply]
  rintro ⟨i, _, hi⟩
  exact Fin.castSucc_ne_last i hi

private lemma q180 {m : ℕ} (v : Equiv.Perm (Fin m)) (hv : IsSimsun v) :
    Disjoint (q175 v) (q176 v) := by
  rw [Finset.disjoint_left]
  intro pos h0 h1
  simp only [q175, q176, Finset.mem_map, Fin.castSuccEmb_apply] at h0 h1
  rcases h0 with ⟨i, hi, rfl⟩
  rcases h1 with ⟨j, hj, hij⟩
  have heq : i = j := Fin.castSucc_injective _ hij.symm
  subst heq
  exact Finset.disjoint_left.mp (q173 v hv) hi hj

private lemma q181 {m : ℕ} (pos : Fin (m + 1)) (v : Equiv.Perm (Fin m))
    {q : ℕ} (hq : q < m) (hqlt : q + 1 < (pos : ℕ)) :
    (⟨q, Nat.lt_succ_of_lt hq⟩ : Fin (m + 1)) ∈ q169 (q143 pos v) ↔
      (⟨q, hq⟩ : Fin m) ∈ q169 v := by
  simp only [q169, Finset.mem_filter, Finset.mem_univ, true_and]
  have ha : q143 pos v ⟨q, Nat.lt_succ_of_lt hq⟩ = (v ⟨q, hq⟩).castSucc :=
    q163 pos v (Nat.lt_succ_of_lt hq) (by omega)
  have hb : q143 pos v ⟨q + 1, by omega⟩ = (v ⟨q + 1, by omega⟩).castSucc :=
    q163 pos v (by omega) hqlt
  constructor
  · rintro ⟨_, hlt⟩
    refine ⟨by omega, ?_⟩
    rw [ha, hb] at hlt
    exact Fin.castSucc_lt_castSucc_iff.mp hlt
  · rintro ⟨_, hlt⟩
    refine ⟨by omega, ?_⟩
    rw [ha, hb]
    exact Fin.castSucc_lt_castSucc_iff.mpr hlt

private lemma q182 {m : ℕ} (pos : Fin (m + 1)) (v : Equiv.Perm (Fin m))
    {q : ℕ} (hq : q < m) (hqeq : q + 1 = (pos : ℕ)) :
    (⟨q, Nat.lt_succ_of_lt hq⟩ : Fin (m + 1)) ∉ q169 (q143 pos v) := by
  simp only [q169, Finset.mem_filter, Finset.mem_univ, true_and]
  rintro ⟨_, hlt⟩
  rw [q164 pos v (by omega) hqeq] at hlt
  exact not_lt_of_ge (Fin.le_last _) hlt

private lemma q183 {m : ℕ} (pos : Fin (m + 1)) (v : Equiv.Perm (Fin m))
    (hpos : (pos : ℕ) < m) :
    pos ∈ q169 (q143 pos v) := by
  simp only [q169, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨by omega, ?_⟩
  rw [q144, q165 pos v (by omega) (Nat.lt_succ_self _)]
  exact Fin.castSucc_lt_last _

private lemma q184 {m : ℕ} (pos : Fin (m + 1)) (v : Equiv.Perm (Fin m))
    {q : ℕ} (hq : q < m) (hqgt : (pos : ℕ) < q) :
    (⟨q, Nat.lt_succ_of_lt hq⟩ : Fin (m + 1)) ∈ q169 (q143 pos v) ↔
      (⟨q - 1, by omega⟩ : Fin m) ∈ q169 v := by
  simp only [q169, Finset.mem_filter, Finset.mem_univ, true_and]
  have ha : q143 pos v ⟨q, Nat.lt_succ_of_lt hq⟩ = (v ⟨q - 1, by omega⟩).castSucc :=
    q165 pos v (Nat.lt_succ_of_lt hq) hqgt
  have hb : q143 pos v ⟨q + 1, by omega⟩ = (v ⟨q, hq⟩).castSucc := by
    rw [q165 pos v (by omega) (by omega)]
    rfl
  have heq : (⟨q - 1 + 1, by omega⟩ : Fin m) = ⟨q, hq⟩ := Fin.ext (by simp; omega)
  constructor
  · rintro ⟨_, hlt⟩
    refine ⟨by omega, ?_⟩
    rw [ha, hb] at hlt
    rw [heq]
    exact Fin.castSucc_lt_castSucc_iff.mp hlt
  · rintro ⟨_, hlt⟩
    refine ⟨by omega, ?_⟩
    rw [ha, hb]
    rw [heq] at hlt
    exact Fin.castSucc_lt_castSucc_iff.mpr hlt

private lemma q185 {m : ℕ} (w : Equiv.Perm (Fin (m + 1))) :
    Fin.last m ∉ q169 w := by
  simp only [q169, Finset.mem_filter, Finset.mem_univ, true_and]
  rintro ⟨habs, _⟩
  simp only [Fin.val_last] at habs
  omega

private lemma q186 {m : ℕ} (pos : Fin (m + 1)) (v : Equiv.Perm (Fin m))
    (hnot : pos ∉ q176 v) :
    ∀ x : Fin (m + 1),
      x ∈ q169 (q143 pos v) ↔
        (x = pos ∧ pos ≠ Fin.last m) ∨
          x ∈ (q169 v).map ⟨pos.succAbove, Fin.succAbove_right_injective⟩ := by
  intro x
  by_cases hx : x = pos
  · rw [hx]
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · intro hdes
      refine Or.inl ⟨trivial, ?_⟩
      intro heq
      rw [heq] at hdes
      exact q185 _ hdes
    · rintro (⟨_, hne⟩ | ⟨i, _, hi⟩)
      · have hpos : (pos : ℕ) < m := by
          have := pos.isLt
          have : (pos : ℕ) ≠ m := fun h => hne (Fin.ext h)
          omega
        exact q183 pos v hpos
      · exact False.elim (Fin.succAbove_ne pos i hi)
  · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hx
    have hnotpos : pos.succAbove i ≠ pos := Fin.succAbove_ne pos i
    simp only [hnotpos, false_and, false_or, Finset.mem_map, Function.Embedding.coeFn_mk,
      (pos.succAbove_right_injective).eq_iff, exists_eq_right]
    by_cases hi : (i : ℕ) < (pos : ℕ)
    · have hsub : pos.succAbove i = ⟨(i : ℕ), Nat.lt_succ_of_lt i.isLt⟩ := by
        rw [Fin.succAbove_of_castSucc_lt]
        · rfl
        · exact Fin.lt_def.mpr hi
      rw [hsub]
      rcases Nat.lt_or_eq_of_le (by omega : (i : ℕ) + 1 ≤ (pos : ℕ)) with hpi | hpi
      · rw [q181 pos v i.isLt hpi]
      · constructor
        · intro hdes
          exact False.elim (q182 pos v i.isLt hpi hdes)
        · intro hides
          exfalso
          apply hnot
          simp only [q169, Finset.mem_filter, Finset.mem_univ, true_and] at hides
          rcases hides with ⟨hi1, hlt⟩
          simp only [q176, Finset.mem_map, Fin.castSuccEmb_apply, q171, Finset.mem_filter,
            Finset.mem_univ, true_and]
          have hpos_lt : (pos : ℕ) < m := by omega
          have hpos_gt0 : 0 < (pos : ℕ) := by omega
          have hlt' : v ⟨(pos : ℕ), hpos_lt⟩ <
              v ⟨((⟨(pos : ℕ), hpos_lt⟩ : Fin m) : ℕ) - 1,
                Nat.lt_of_le_of_lt (Nat.sub_le _ 1) hpos_lt⟩ := by
            have ha : (⟨(pos : ℕ), hpos_lt⟩ : Fin m) = ⟨(i : ℕ) + 1, hi1⟩ := Fin.ext hpi.symm
            have hb : (⟨((⟨(pos : ℕ), hpos_lt⟩ : Fin m) : ℕ) - 1,
                Nat.lt_of_le_of_lt (Nat.sub_le _ 1) hpos_lt⟩ : Fin m) = i :=
              Fin.ext (by dsimp; omega)
            rw [hb, ha]
            exact hlt
          exact ⟨⟨(pos : ℕ), hpos_lt⟩, ⟨hpos_gt0, hlt'⟩, Fin.ext rfl⟩
    · have hge : (pos : ℕ) ≤ (i : ℕ) := by omega
      have hsub : pos.succAbove i = i.succ := by
        rw [Fin.succAbove_of_le_castSucc]
        exact Fin.le_def.mpr hge
      rw [hsub]
      by_cases him : (i : ℕ) + 1 < m
      · have hsucc : i.succ = ⟨(i : ℕ) + 1, Nat.lt_succ_of_lt him⟩ := Fin.ext rfl
        rw [hsucc, q184 pos v him (by omega)]
        have heq : (⟨(i : ℕ) + 1 - 1, by omega⟩ : Fin m) = i := Fin.ext (by simp)
        rw [heq]
      · have heqm : (i : ℕ) + 1 = m := by have := i.isLt; omega
        have hlast : i.succ = Fin.last m := Fin.ext (by simp; omega)
        rw [hlast]
        constructor
        · intro hdes
          exact False.elim (q185 _ hdes)
        · intro hides
          simp only [q169, Finset.mem_filter, Finset.mem_univ, true_and] at hides
          exact False.elim (him hides.1)

private lemma q187 {m : ℕ} (v : Equiv.Perm (Fin m)) :
    permDes (q143 (Fin.last m) v) = permDes v := by
  rw [← q170, ← q170]
  have heq : q169 (q143 (Fin.last m) v) =
      (q169 v).map ⟨(Fin.last m).succAbove, Fin.succAbove_right_injective⟩ := by
    ext x
    rw [q186 (Fin.last m) v (q179 v) x]
    simp
  rw [heq, Finset.card_map]

private lemma q188 {m : ℕ} (pos : Fin (m + 1)) (v : Equiv.Perm (Fin m))
    (hne : pos ≠ Fin.last m) (hnot : pos ∉ q176 v) :
    permDes (q143 pos v) = permDes v + 1 := by
  rw [← q170, ← q170]
  have heq : q169 (q143 pos v) =
      insert pos ((q169 v).map ⟨pos.succAbove, Fin.succAbove_right_injective⟩) := by
    ext x
    rw [q186 pos v hnot x, Finset.mem_insert]
    simp [hne]
  rw [heq, Finset.card_insert_of_notMem, Finset.card_map]
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
  rintro ⟨i, _, hi⟩
  exact Fin.succAbove_ne pos i hi

private lemma q189 {m : ℕ} (pos : Fin (m + 1)) (v : Equiv.Perm (Fin m))
    (hmem : pos ∈ q176 v) :
    permDes (q143 pos v) = permDes v := by
  simp only [q176, Finset.mem_map, Fin.castSuccEmb_apply, q171, Finset.mem_filter,
    Finset.mem_univ, true_and] at hmem
  rcases hmem with ⟨j, ⟨hjpos, hjlt⟩, rfl⟩
  let p0 : Fin (m + 1) := ⟨(j : ℕ) - 1, by omega⟩
  rw [← q170, ← q170]
  have heq : q169 (q143 j.castSucc v) =
      (q169 v).map ⟨p0.succAbove, Fin.succAbove_right_injective⟩ := by
    ext x
    by_cases hx : x = p0
    · rw [hx]
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
      constructor
      · intro hdes
        have hp0 : p0 = ⟨(j : ℕ) - 1, Nat.lt_succ_of_lt (by omega : (j : ℕ) - 1 < m)⟩ := rfl
        rw [hp0] at hdes
        exact False.elim (q182 j.castSucc v (by omega)
          (by simp; omega) hdes)
      · rintro ⟨i, _, hi⟩
        exact False.elim (Fin.succAbove_ne p0 i hi)
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hx
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk,
        (p0.succAbove_right_injective).eq_iff, exists_eq_right]
      rcases lt_trichotomy (i : ℕ) (p0 : ℕ) with hip | hip | hpi
      · have hsub : p0.succAbove i = ⟨(i : ℕ), Nat.lt_succ_of_lt i.isLt⟩ := by
          rw [Fin.succAbove_of_castSucc_lt]
          · rfl
          · exact Fin.lt_def.mpr hip
        have hltp : (i : ℕ) + 1 < (j.castSucc : ℕ) := by simp [p0] at hip ⊢; omega
        rw [hsub, q181 j.castSucc v i.isLt hltp]
      · have hsub : p0.succAbove i = j.castSucc := by
          rw [Fin.succAbove_of_le_castSucc]
          · ext; simp [p0] at hip ⊢; omega
          · exact Fin.le_def.mpr (le_of_eq hip.symm)
        rw [hsub]
        constructor
        · intro _
          simp only [q169, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨by simp [p0] at hip ⊢; omega, ?_⟩
          have heq1 : (⟨(i : ℕ) + 1, by simp [p0] at hip ⊢; omega⟩ : Fin m) = j :=
            Fin.ext (by simp [p0] at hip ⊢; omega)
          have heq2 : i = ⟨(j : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ 1) j.isLt⟩ :=
            Fin.ext (by simp [p0] at hip ⊢; omega)
          rw [heq1, heq2]
          exact hjlt
        · intro _
          exact q183 j.castSucc v j.isLt
      · have hsub : p0.succAbove i = i.succ := by
          rw [Fin.succAbove_of_le_castSucc]
          exact Fin.le_def.mpr (le_of_lt hpi)
        rw [hsub]
        by_cases him : (i : ℕ) + 1 < m
        · have hsucc : i.succ = ⟨(i : ℕ) + 1, Nat.lt_succ_of_lt him⟩ := Fin.ext rfl
          have hgtj : (j.castSucc : ℕ) < (i : ℕ) + 1 := by simp [p0] at hpi ⊢; omega
          rw [hsucc, q184 j.castSucc v him hgtj]
          have heq : (⟨(i : ℕ) + 1 - 1, by omega⟩ : Fin m) = i := Fin.ext (by simp)
          rw [heq]
        · have heqm : (i : ℕ) + 1 = m := by have := i.isLt; omega
          have hlast : i.succ = Fin.last m := Fin.ext (by simp; omega)
          rw [hlast]
          constructor
          · intro hdes
            exact False.elim (q185 _ hdes)
          · intro hides
            simp only [q169, Finset.mem_filter, Finset.mem_univ, true_and] at hides
            exact False.elim (him hides.1)
  rw [heq, Finset.card_map]

private lemma q190 (m d : ℕ) (hd : 2 * d ≤ m) :
    ((1 + d : ℕ) : Polynomial ℚ) * Polynomial.X ^ (m + 1 - d) +
      ((m - 2 * d : ℕ) : Polynomial ℚ) * Polynomial.X ^ (m + 1 - (d + 1)) =
    (1 + ((m + 1 : ℕ) : Polynomial ℚ) * (Polynomial.X - 1)) * Polynomial.X ^ (m - d) +
      Polynomial.X * (2 - Polynomial.X) * Polynomial.derivative (Polynomial.X ^ (m - d)) := by
  by_cases hm : m = 0
  · subst hm
    have hd0 : d = 0 := by omega
    subst hd0
    simp
  · have hmd : 1 ≤ m - d := by omega
    obtain ⟨k, hk⟩ : ∃ k, m - d = k + 1 := ⟨m - d - 1, by omega⟩
    have hk1 : m + 1 - d = k + 2 := by omega
    have hk2 : m + 1 - (d + 1) = k + 1 := by omega
    rw [hk1, hk2, hk, Polynomial.derivative_X_pow]
    have hsub1 : ((m - 2 * d : ℕ) : Polynomial ℚ) = (m : Polynomial ℚ) - 2 * (d : Polynomial ℚ) := by
      rw [Nat.cast_sub hd]
      push_cast
      ring
    have hsub2 : Polynomial.C ((k + 1 : ℕ) : ℚ) = (m : Polynomial ℚ) - (d : Polynomial ℚ) := by
      have hk' : k + 1 = m - d := hk.symm
      rw [Polynomial.C_eq_natCast, hk', Nat.cast_sub (by omega)]
    rw [hsub1, hsub2]
    push_cast
    ring

theorem q191 (m : ℕ) :
    q136 (m + 1) =
      (1 + ((m + 1 : ℕ) : Polynomial ℚ) * (Polynomial.X - 1)) * q136 m +
        Polynomial.X * (2 - Polynomial.X) * Polynomial.derivative (q136 m) := by
  rw [q136, q136]
  have hsum_lhs :
      (∑ p ∈ (Finset.univ : Finset (Fin (m + 1) × Equiv.Perm (Fin m))).filter
          (fun p => IsSimsun (q143 p.1 p.2)),
        (Polynomial.X : Polynomial ℚ) ^ (m + 1 - permDes (q143 p.1 p.2))) =
      ∑ w ∈ (Finset.univ : Finset (Equiv.Perm (Fin (m + 1)))).filter IsSimsun,
        (Polynomial.X : Polynomial ℚ) ^ (m + 1 - permDes w) := by
    refine Finset.sum_bij (fun p _ => q143 p.1 p.2) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · intro a _ b _ hab
      exact (q155 m).injective hab
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      refine ⟨(q155 m).symm w, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have h := (q155 m).apply_symm_apply w
        change q143 ((q155 m).symm w).1 ((q155 m).symm w).2 = w at h
        rwa [h]
      · exact (q155 m).apply_symm_apply w
    · intro p _
      rfl
  rw [← hsum_lhs]
  have hfilt :
      (Finset.univ : Finset (Fin (m + 1) × Equiv.Perm (Fin m))).filter
          (fun p => IsSimsun (q143 p.1 p.2)) =
        (Finset.univ : Finset (Fin (m + 1) × Equiv.Perm (Fin m))).filter
          (fun p => IsSimsun p.2 ∧ ¬ q166 p.2 p.1) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact q168 p.1 p.2
  rw [hfilt]
  have hprod :
      (∑ p ∈ (Finset.univ : Finset (Fin (m + 1) × Equiv.Perm (Fin m))).filter
          (fun p => IsSimsun p.2 ∧ ¬ q166 p.2 p.1),
        (Polynomial.X : Polynomial ℚ) ^ (m + 1 - permDes (q143 p.1 p.2))) =
      ∑ v ∈ (Finset.univ : Finset (Equiv.Perm (Fin m))).filter IsSimsun,
        ∑ pos ∈ (Finset.univ : Finset (Fin (m + 1))).filter (fun pos => ¬ q166 v pos),
          (Polynomial.X : Polynomial ℚ) ^ (m + 1 - permDes (q143 pos v)) := by
    rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [Finset.sum_filter]
    refine Finset.sum_congr rfl ?_
    intro v _
    by_cases hv : IsSimsun v <;> simp [hv]
  rw [hprod]
  rw [Polynomial.derivative_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro v hv
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
  let G := (Finset.univ : Finset (Fin (m + 1))).filter (fun pos => ¬ q166 v pos)
  let S1 := insert (Fin.last m) (q176 v)
  have hS1_sub : S1 ⊆ G := by
    intro pos hpos
    simp only [S1, Finset.mem_insert] at hpos
    simp only [G, Finset.mem_filter, Finset.mem_univ, true_and, ← q177]
    rcases hpos with rfl | hmem
    · exact q178 v
    · exact (Finset.disjoint_right.mp (q180 v hv)) hmem
  rw [← Finset.sum_sdiff hS1_sub]
  have hsum_S1 :
      ∑ pos ∈ S1, Polynomial.X ^ (m + 1 - permDes (q143 pos v)) =
        ((1 + permDes v : ℕ) : Polynomial ℚ) * Polynomial.X ^ (m + 1 - permDes v) := by
    have hcongr :
        ∑ pos ∈ S1, (Polynomial.X : Polynomial ℚ) ^ (m + 1 - permDes (q143 pos v)) =
          ∑ _pos ∈ S1, (Polynomial.X : Polynomial ℚ) ^ (m + 1 - permDes v) := by
      refine Finset.sum_congr rfl ?_
      intro pos hpos
      simp only [S1, Finset.mem_insert] at hpos
      rcases hpos with rfl | hmem
      · rw [q187]
      · rw [q189 pos v hmem]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hcardS1 : S1.card = 1 + permDes v := by
      dsimp only [S1]
      rw [Finset.card_insert_of_notMem (q179 v), q176, Finset.card_map,
        q172, add_comm]
    rw [hcardS1]
  have hsum_sdiff :
      ∑ pos ∈ G \ S1, Polynomial.X ^ (m + 1 - permDes (q143 pos v)) =
        ((m - 2 * permDes v : ℕ) : Polynomial ℚ) * Polynomial.X ^ (m + 1 - (permDes v + 1)) := by
    have hcongr :
        ∑ pos ∈ G \ S1, (Polynomial.X : Polynomial ℚ) ^ (m + 1 - permDes (q143 pos v)) =
          ∑ _pos ∈ G \ S1, (Polynomial.X : Polynomial ℚ) ^ (m + 1 - (permDes v + 1)) := by
      refine Finset.sum_congr rfl ?_
      intro pos hpos
      simp only [Finset.mem_sdiff, S1, Finset.mem_insert, not_or] at hpos
      rw [q188 pos v hpos.2.1 hpos.2.2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hcardG : G.card = m + 1 - permDes v := by
      have hGeq : G = Finset.univ \ q175 v := by
        ext pos
        simp [G, q177]
      rw [hGeq, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
        Finset.card_fin, q175, Finset.card_map, q170]
    have hcardS1 : S1.card = 1 + permDes v := by
      dsimp only [S1]
      rw [Finset.card_insert_of_notMem (q179 v), q176, Finset.card_map,
        q172, add_comm]
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hS1_sub, hcardG, hcardS1]
    congr 1
    omega
  rw [add_comm (∑ pos ∈ G \ S1, _), hsum_S1, hsum_sdiff]
  exact q190 m (permDes v) (q174 v hv)


theorem q192 : ∀ n : ℕ, 1 ≤ n →
    treeInvEnum n (-1) =
      ∑ w ∈ (Finset.univ : Finset (Equiv.Perm (Fin (n - 1)))).filter IsSimsun,
        Polynomial.X ^ (n - 1 - permDes w) := by
  let E : ℕ → Polynomial ℚ := fun k => (treeInvEnum k (-1)).map (algebraMap ℤ ℚ)
  have hE0 : E 0 = 1 := by
    simp [E, q38]
  have hErec : ∀ k : ℕ, 1 ≤ k →
      E k = (if Even k then 0 else 1) * E (k - 1) +
        Polynomial.X * ∑ i ∈ Finset.range (k - 1),
          Polynomial.C (Nat.choose (k - 1) i : ℚ) * (if Even i then 1 else 0) *
            E i * E (k - 1 - i) := by
    intro k hk
    have ht := congrArg (Polynomial.map (algebraMap ℤ ℚ)) (q97 k hk)
    simp only [E, ht, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sum,
      Polynomial.map_C, Polynomial.map_X]
    congr 1
    · by_cases hke : Even k <;> simp [hke]
    · congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hie : Even i <;> simp [hie]
  have hEode := q135 E hE0 hErec
  have hE1 : E 1 = 1 := by
    have h1 := hErec 1 (le_refl 1)
    simp [hE0] at h1
    exact h1
  have hEq : ∀ m : ℕ, E (m + 1) = q136 m := by
    intro m
    induction m with
    | zero =>
        rw [zero_add, hE1, q137]
    | succ m ih =>
        rw [hEode (m + 1) (Nat.le_add_left 1 m), ih, q191]
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hm : E (m + 1) = q136 m := hEq m
  have hmap : q136 m =
      (∑ w ∈ (Finset.univ : Finset (Equiv.Perm (Fin (m + 1 - 1)))).filter IsSimsun,
        Polynomial.X ^ (m + 1 - 1 - permDes w)).map (algebraMap ℤ ℚ) := by
    simp [q136, Polynomial.map_sum]
  rw [hmap] at hm
  exact Polynomial.map_injective (algebraMap ℤ ℚ) Int.cast_injective hm

end Part1Simsun


namespace Part2Alt

open scoped Classical
open OMA.S_arxiv_2510_22385

section Parking

lemma q193 (used : Finset ℕ) (p : ℕ) : ∃ m, p ≤ m ∧ m ∉ used := by
  by_contra h
  push Not at h
  have hsub : Finset.Ico p (p + used.card + 1) ⊆ used := by
    intro x hx
    rw [Finset.mem_Ico] at hx
    exact h x hx.1
  have hcard := Finset.card_le_card hsub
  simp only [Nat.card_Ico] at hcard
  omega

/-- Smallest natural number `>= p` not in `used`. -/
noncomputable def q194 (used : Finset ℕ) (p : ℕ) : ℕ :=
  Nat.find (q193 used p)

lemma q195 (used : Finset ℕ) (p : ℕ) : p ≤ q194 used p :=
  (Nat.find_spec (q193 used p)).1

lemma q196 (used : Finset ℕ) (p : ℕ) : q194 used p ∉ used :=
  (Nat.find_spec (q193 used p)).2

lemma q197 {used : Finset ℕ} {p t : ℕ} (hpt : p ≤ t) (ht : t < q194 used p) :
    t ∈ used := by
  by_contra hmem
  exact Nat.find_min (q193 used p) ht ⟨hpt, hmem⟩

lemma q198 {used : Finset ℕ} {p s : ℕ} :
    q194 used p = s ↔ p ≤ s ∧ s ∉ used ∧ ∀ t, p ≤ t → t < s → t ∈ used := by
  constructor
  · rintro rfl
    exact ⟨q195 used p, q196 used p, fun t h1 h2 => q197 h1 h2⟩
  · rintro ⟨hps, hs, hmin⟩
    apply le_antisymm
    · exact Nat.find_le ⟨hps, hs⟩
    · by_contra hlt
      exact absurd (hmin _ (q195 used p) (Nat.lt_of_not_le hlt)) (q196 used p)

lemma q199 {u₁ u₂ : Finset ℕ} (hsub : u₁ ⊆ u₂) (p : ℕ) :
    q194 u₁ p ≤ q194 u₂ p := by
  by_contra hlt
  have hlt' : q194 u₂ p < q194 u₁ p := Nat.lt_of_not_le hlt
  have hmem : q194 u₂ p ∈ u₁ := q197 (q195 u₂ p) hlt'
  exact q196 u₂ p (hsub hmem)

lemma q200 {u₁ u₂ : Finset ℕ} {p r : ℕ}
    (hagree : ∀ t ≤ r, t ∈ u₁ ↔ t ∈ u₂) (hle : q194 u₁ p ≤ r) :
    q194 u₂ p = q194 u₁ p := by
  rw [q198]
  refine ⟨q195 u₁ p, ?_, ?_⟩
  · rw [← hagree _ hle]; exact q196 u₁ p
  · intro t hpt ht
    rw [← hagree _ (le_trans ht.le hle)]
    exact q197 hpt ht

lemma q201 {u₁ u₂ : Finset ℕ} {p r : ℕ}
    (hagree : ∀ t ≤ r, t ∈ u₁ ↔ t ∈ u₂) (hgt : r < q194 u₁ p) :
    r < q194 u₂ p := by
  by_contra hle
  have hle' : q194 u₂ p ≤ r := Nat.le_of_not_lt hle
  have heq : q194 u₁ p = q194 u₂ p :=
    q200 (fun t ht => (hagree t ht).symm) hle'
  omega

/-- Simulate greedy car arrival on list `u`, returning `(spotMap, finalUsed)`. -/
noncomputable def q202 {n : ℕ} (pref : Fin n → ℕ) :
    Finset ℕ → (Fin n → ℕ) → List (Fin n) → (Fin n → ℕ) × Finset ℕ
  | used, spot, [] => (spot, used)
  | used, spot, c :: cs =>
    let s := q194 used (pref c)
    q202 pref (insert s used) (Function.update spot c s) cs

@[simp] lemma parkRun_nil {n : ℕ} (pref : Fin n → ℕ) (used : Finset ℕ) (spot : Fin n → ℕ) :
    q202 pref used spot [] = (spot, used) := rfl

@[simp] lemma parkRun_cons {n : ℕ} (pref : Fin n → ℕ) (used : Finset ℕ) (spot : Fin n → ℕ)
    (c : Fin n) (cs : List (Fin n)) :
    q202 pref used spot (c :: cs) =
      q202 pref (insert (q194 used (pref c)) used)
        (Function.update spot c (q194 used (pref c))) cs := rfl

lemma q203 {n : ℕ} (pref : Fin n → ℕ) (used : Finset ℕ) (spot : Fin n → ℕ)
    (u v : List (Fin n)) :
    q202 pref used spot (u ++ v) =
      q202 pref (q202 pref used spot u).2 (q202 pref used spot u).1 v := by
  induction u generalizing used spot with
  | nil => rfl
  | cons c cs ih => simp [parkRun_cons, ih]

lemma q204 {n : ℕ} (pref : Fin n → ℕ) (used : Finset ℕ) (spot : Fin n → ℕ)
    (u : List (Fin n)) : used ⊆ (q202 pref used spot u).2 := by
  induction u generalizing used spot with
  | nil => exact Finset.Subset.rfl
  | cons c cs ih =>
    simp only [parkRun_cons]
    exact Finset.Subset.trans (Finset.subset_insert _ _) (ih _ _)

lemma q205 {n : ℕ} (pref : Fin n → ℕ) (used : Finset ℕ) (spot : Fin n → ℕ)
    (u : List (Fin n)) {x : Fin n} (hx : x ∉ u) :
    (q202 pref used spot u).1 x = spot x := by
  induction u generalizing used spot with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.mem_cons, not_or] at hx
    simp only [parkRun_cons]
    rw [ih _ _ hx.2, Function.update_of_ne hx.1]

lemma q206 {n : ℕ} (pref : Fin n → ℕ) (used : Finset ℕ) (spot : Fin n → ℕ)
    (u : List (Fin n)) (hu : u.Nodup) :
    (q202 pref used spot u).2 = used ∪ u.toFinset.image (q202 pref used spot u).1 := by
  induction u generalizing used spot with
  | nil => simp
  | cons c cs ih =>
    rw [List.nodup_cons] at hu
    simp only [parkRun_cons, List.toFinset_cons]
    rw [ih _ _ hu.2]
    have hc : (q202 pref (insert (q194 used (pref c)) used)
        (Function.update spot c (q194 used (pref c))) cs).1 c = q194 used (pref c) := by
      rw [q205 _ _ _ cs hu.1, Function.update_self]
    ext y
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_image, List.mem_toFinset]
    constructor
    · rintro ((rfl | hy) | ⟨z, hz, rfl⟩)
      · right; exact ⟨c, Or.inl rfl, hc⟩
      · exact Or.inl hy
      · right; exact ⟨z, Or.inr hz, rfl⟩
    · rintro (hy | ⟨z, rfl | hz, rfl⟩)
      · exact Or.inl (Or.inr hy)
      · left; left; exact hc
      · exact Or.inr ⟨z, hz, rfl⟩

lemma q207 {n : ℕ} (pref : Fin n → ℕ) (used : Finset ℕ) (spot : Fin n → ℕ)
    (u : List (Fin n)) {x : Fin n} (hx : x ∈ u) :
    (q202 pref used spot u).1 x ∈ (q202 pref used spot u).2 := by
  induction u generalizing used spot with
  | nil => simp at hx
  | cons c cs ih =>
    simp only [List.mem_cons] at hx
    simp only [parkRun_cons]
    rcases hx with rfl | hcs
    · by_cases hmem : x ∈ cs
      · exact ih _ _ hmem
      · rw [q205 pref _ _ cs hmem, Function.update_self]
        exact q204 pref _ _ cs (Finset.mem_insert_self _ _)
    · exact ih _ _ hcs

lemma q208 {n : ℕ} (pref : Fin n → ℕ) (used : Finset ℕ) (spot : Fin n → ℕ)
    (u : List (Fin n)) (hu : u.Nodup) {x : Fin n} (hx : x ∈ u) :
    (q202 pref used spot u).1 x ∉ used := by
  induction u generalizing used spot with
  | nil => simp at hx
  | cons c cs ih =>
    rw [List.nodup_cons] at hu
    simp only [List.mem_cons] at hx
    simp only [parkRun_cons]
    rcases hx with rfl | hcs
    · rw [q205 _ _ _ cs hu.1, Function.update_self]
      exact q196 used (pref x)
    · exact fun hmem => ih _ _ hu.2 hcs (Finset.mem_insert_of_mem hmem)

lemma q209 {n : ℕ} (pref : Fin n → ℕ) (used : Finset ℕ) (spot : Fin n → ℕ)
    (u : List (Fin n)) (hu : u.Nodup) :
    Set.InjOn (q202 pref used spot u).1 u.toFinset := by
  induction u generalizing used spot with
  | nil => simp
  | cons c cs ih =>
    rw [List.nodup_cons] at hu
    simp only [parkRun_cons, List.coe_toFinset, List.mem_cons]
    intro x hx y hy hxy
    have hnot : ∀ z ∈ cs,
        (q202 pref (insert (q194 used (pref c)) used)
          (Function.update spot c (q194 used (pref c))) cs).1 z ≠
            q194 used (pref c) := fun z hz heq =>
      q208 pref (insert (q194 used (pref c)) used) _ cs hu.2 hz
        (by rw [heq]; exact Finset.mem_insert_self _ _)
    have hc : (q202 pref (insert (q194 used (pref c)) used)
        (Function.update spot c (q194 used (pref c))) cs).1 c = q194 used (pref c) := by
      rw [q205 _ _ _ cs hu.1, Function.update_self]
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · rfl
    · rw [hc] at hxy; exact absurd hxy.symm (hnot y hy)
    · rw [hc] at hxy; exact absurd hxy (hnot x hx)
    · exact ih _ _ hu.2 (List.mem_toFinset.mpr hx) (List.mem_toFinset.mpr hy) hxy

lemma q210 {n : ℕ} (pref : Fin n → ℕ) (used : Finset ℕ) (spot : Fin n → ℕ)
    (u : List (Fin n)) (hu : u.Nodup) {x : Fin n} (hx : x ∈ u) :
    pref x ≤ (q202 pref used spot u).1 x := by
  induction u generalizing used spot with
  | nil => simp at hx
  | cons c cs ih =>
    rw [List.nodup_cons] at hu
    simp only [List.mem_cons] at hx
    simp only [parkRun_cons]
    rcases hx with rfl | hcs
    · rw [q205 _ _ _ cs hu.1, Function.update_self]
      exact q195 used (pref x)
    · exact ih _ _ hu.2 hcs

lemma q211 {n : ℕ} (pref : Fin n → ℕ) (used : Finset ℕ) (spot : Fin n → ℕ)
    (u : List (Fin n)) (hu : u.Nodup) {r : ℕ} (hr : r ∉ (q202 pref used spot u).2)
    {x : Fin n} (hx : x ∈ u) (hpx : pref x ≤ r) :
    (q202 pref used spot u).1 x < r := by
  induction u generalizing used spot with
  | nil => simp at hx
  | cons c cs ih =>
    rw [List.nodup_cons] at hu
    simp only [List.mem_cons] at hx
    simp only [parkRun_cons] at hr ⊢
    rcases hx with rfl | hcs
    · rw [q205 _ _ _ cs hu.1, Function.update_self]
      have hr0 : r ∉ insert (q194 used (pref x)) used :=
        fun h => hr (q204 pref _ _ cs h)
      rw [Finset.mem_insert, not_or] at hr0
      by_contra hge
      have hlt : r < q194 used (pref x) :=
        lt_of_le_of_ne (Nat.le_of_not_lt hge) hr0.1
      exact hr0.2 (q197 hpx hlt)
    · exact ih _ _ hu.2 hr hcs

lemma q212 {n : ℕ} (pref : Fin n → ℕ) (used : Finset ℕ) (spot : Fin n → ℕ)
    (u : List (Fin n)) (hu : u.Nodup) :
    (q202 pref used spot u).2.card = used.card + u.length := by
  induction u generalizing used spot with
  | nil => simp
  | cons c cs ih =>
    rw [List.nodup_cons] at hu
    simp only [parkRun_cons, List.length_cons]
    rw [ih _ _ hu.2, Finset.card_insert_of_notMem (q196 used (pref c))]
    omega

/-- Any `Nodup` sublist of cars under a parking content `b` parks strictly within `{0, ..., n-1}`. -/
lemma q213 {n : ℕ} (b : Fin n → Fin n)
    (hb : ∀ r : Fin n, r.val + 1 ≤ (Finset.univ.filter fun c : Fin n => b c ≤ r).card)
    (u : List (Fin n)) (hu : u.Nodup) {x : Fin n} (hx : x ∈ u) :
    (q202 (fun c => (b c : ℕ)) ∅ (fun _ => n) u).1 x < n := by
  set res := q202 (fun c => (b c : ℕ)) ∅ (fun _ => n) u
  by_contra hge
  have hge' : n ≤ res.1 x := Nat.le_of_not_lt hge
  have hcard_res : res.2.card = u.length := by
    simpa using q212 (fun c => (b c : ℕ)) ∅ (fun _ => n) u hu
  have hlen_le : u.length ≤ n := by
    simpa [Fintype.card_fin] using hu.length_le_card
  have hnot_all : ∃ r ∈ Finset.range n, r ∉ res.2 := by
    by_contra hall
    push Not at hall
    have hxmem : res.1 x ∈ res.2 := q207 _ _ _ u hx
    have hsub : insert (res.1 x) (Finset.range n) ⊆ res.2 := by
      intro t ht
      rw [Finset.mem_insert] at ht
      rcases ht with rfl | ht
      · exact hxmem
      · exact hall t ht
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp; omega), Finset.card_range] at hle
    omega
  let empties := (Finset.range n).filter (· ∉ res.2)
  have hempties : empties.Nonempty := by
    rcases hnot_all with ⟨r, hr1, hr2⟩
    exact ⟨r, Finset.mem_filter.mpr ⟨hr1, hr2⟩⟩
  let r := empties.max' hempties
  have hr_mem := Finset.max'_mem empties hempties
  rw [Finset.mem_filter, Finset.mem_range] at hr_mem
  have hr_not : r ∉ res.2 := hr_mem.2
  have habove : ∀ t, r < t → t < n → t ∈ res.2 := by
    intro t hrt htn
    by_contra hnt
    have htle := Finset.le_max' empties t (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr htn, hnt⟩)
    omega
  let bigSpots := insert (res.1 x) (Finset.Ico (r + 1) n)
  have hbig_sub : bigSpots ⊆ res.2 := by
    intro t ht
    rw [Finset.mem_insert, Finset.mem_Ico] at ht
    rcases ht with rfl | ⟨ht1, ht2⟩
    · exact q207 _ _ _ u hx
    · exact habove t ht1 ht2
  have hbig_card : n - r ≤ bigSpots.card := by
    rw [Finset.card_insert_of_notMem (by simp [Finset.mem_Ico]; omega), Nat.card_Ico]
    omega
  have hbig_eq : res.2 = u.toFinset.image res.1 := by
    simpa using q206 (fun c => (b c : ℕ)) ∅ (fun _ => n) u hu
  have hbig_from_gt : bigSpots ⊆ (u.toFinset.filter (fun c => r < (b c : ℕ))).image res.1 := by
    intro t ht
    have hmem : t ∈ u.toFinset.image res.1 := hbig_eq ▸ hbig_sub ht
    rcases Finset.mem_image.mp hmem with ⟨c, hcu, rfl⟩
    refine Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨hcu, ?_⟩, rfl⟩
    by_contra hle
    have hlt := q211 (fun d => (b d : ℕ)) ∅ (fun _ => n) u hu hr_not
      (List.mem_toFinset.mp hcu) (Nat.le_of_not_lt hle)
    change res.1 c < r at hlt
    rw [Finset.mem_insert, Finset.mem_Ico] at ht
    rcases ht with htx | ⟨ht1, _⟩ <;> omega
  have hfilt_ge : n - r ≤ (u.toFinset.filter (fun c => r < (b c : ℕ))).card := by
    calc n - r ≤ bigSpots.card := hbig_card
    _ ≤ ((u.toFinset.filter (fun c => r < (b c : ℕ))).image res.1).card :=
        Finset.card_le_card hbig_from_gt
    _ ≤ (u.toFinset.filter (fun c => r < (b c : ℕ))).card := Finset.card_image_le
  have hle_univ : (u.toFinset.filter (fun c => r < (b c : ℕ))).card ≤
      (Finset.univ.filter (fun c : Fin n => r < (b c : ℕ))).card :=
    Finset.card_le_card (fun c hc => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hc).2⟩)
  have hcomp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (p := fun c => (b c : ℕ) ≤ r)
  have hsmall := hb ⟨r, hr_mem.1⟩
  have hsmall' : r + 1 ≤ (Finset.univ.filter (fun c : Fin n => (b c : ℕ) ≤ r)).card := by
    simpa [Fin.le_iff_val_le_val] using hsmall
  have hnot_eq : (Finset.univ.filter (fun c : Fin n => r < (b c : ℕ))) =
      (Finset.univ.filter (fun c : Fin n => ¬ (b c : ℕ) ≤ r)) := by
    ext c; simp [not_le]
  rw [← hnot_eq, Finset.card_univ, Fintype.card_fin] at hcomp
  omega

/-- If all cars `c` with `b c <= r` appear in `u`, then spot `r` is occupied after parking `u`. -/
lemma q214 {n : ℕ} (b : Fin n → Fin n)
    (hb : ∀ r : Fin n, r.val + 1 ≤ (Finset.univ.filter fun c : Fin n => b c ≤ r).card)
    (u : List (Fin n)) (hu : u.Nodup) (r : Fin n)
    (hall : ∀ c : Fin n, b c ≤ r → c ∈ u) :
    r.val ∈ (q202 (fun c => (b c : ℕ)) ∅ (fun _ => n) u).2 := by
  by_contra hr
  set res := q202 (fun c => (b c : ℕ)) ∅ (fun _ => n) u
  have hsub : Finset.univ.filter (fun c : Fin n => b c ≤ r) ⊆ u.toFinset :=
    fun c hc => List.mem_toFinset.mpr (hall c (Finset.mem_filter.mp hc).2)
  have himg_sub : (Finset.univ.filter (fun c : Fin n => b c ≤ r)).image res.1 ⊆ Finset.range r.val := by
    intro t ht
    rcases Finset.mem_image.mp ht with ⟨c, hc, rfl⟩
    rw [Finset.mem_range]
    have hle : (b c : ℕ) ≤ r.val := Fin.le_iff_val_le_val.mp (Finset.mem_filter.mp hc).2
    exact q211 _ ∅ (fun _ => n) u hu hr
      (hall c (Finset.mem_filter.mp hc).2) hle
  have hinj : Set.InjOn res.1 (Finset.univ.filter fun c : Fin n => b c ≤ r) :=
    (q209 _ ∅ (fun _ => n) u hu).mono (fun x hx => hsub hx)
  have hcard := Finset.card_image_of_injOn hinj ▸ Finset.card_le_card himg_sub
  rw [Finset.card_range] at hcard
  have := hb r
  omega

/-- Key invariant when inserting `c` (with `r < pref c`) into a car sequence: spots `<= r` stay
fixed and `used` only grows above `r`. -/
lemma q215 {n : ℕ} (pref : Fin n → ℕ) (r : ℕ) :
    ∀ (v : List (Fin n)) (u₁ u₂ : Finset ℕ) (s₁ s₂ : Fin n → ℕ),
      u₁ ⊆ u₂ →
      (∀ t ≤ r, t ∈ u₁ ↔ t ∈ u₂) →
      (∀ x, (s₁ x ≤ r → s₂ x = s₁ x) ∧ (r < s₁ x → r < s₂ x)) →
      (q202 pref u₁ s₁ v).2 ⊆ (q202 pref u₂ s₂ v).2 ∧
      (∀ t ≤ r, t ∈ (q202 pref u₁ s₁ v).2 ↔ t ∈ (q202 pref u₂ s₂ v).2) ∧
      (∀ x, ((q202 pref u₁ s₁ v).1 x ≤ r → (q202 pref u₂ s₂ v).1 x = (q202 pref u₁ s₁ v).1 x) ∧
            (r < (q202 pref u₁ s₁ v).1 x → r < (q202 pref u₂ s₂ v).1 x)) := by
  intro v
  induction v with
  | nil =>
    intro u₁ u₂ s₁ s₂ hu hagree hs
    exact ⟨hu, hagree, hs⟩
  | cons a vs ih =>
    intro u₁ u₂ s₁ s₂ hu hagree hs
    simp only [parkRun_cons]
    set p₁ := q194 u₁ (pref a)
    set p₂ := q194 u₂ (pref a)
    have hsub' : insert p₁ u₁ ⊆ insert p₂ u₂ := by
      intro t ht
      rw [Finset.mem_insert] at ht
      rcases ht with rfl | ht
      · by_cases hmem : p₁ ∈ u₂
        · exact Finset.mem_insert_of_mem hmem
        · have heq : p₂ = p₁ := le_antisymm (Nat.find_le ⟨q195 u₁ (pref a), hmem⟩)
            (q199 hu (pref a))
          rw [heq]; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (hu ht)
    have hagree' : ∀ t ≤ r, t ∈ insert p₁ u₁ ↔ t ∈ insert p₂ u₂ := by
      intro t htr
      by_cases hp1 : p₁ ≤ r
      · have hp2 : p₂ = p₁ := q200 hagree hp1
        simp only [Finset.mem_insert, hp2, hagree t htr]
      · have hp1' : r < p₁ := Nat.lt_of_not_le hp1
        have hp2' : r < p₂ := q201 hagree hp1'
        have hne1 : t ≠ p₁ := by omega
        have hne2 : t ≠ p₂ := by omega
        simp only [Finset.mem_insert, hne1, hne2, false_or, hagree t htr]
    have hs' : ∀ x, (Function.update s₁ a p₁ x ≤ r →
        Function.update s₂ a p₂ x = Function.update s₁ a p₁ x) ∧
        (r < Function.update s₁ a p₁ x → r < Function.update s₂ a p₂ x) := by
      intro x
      by_cases hxa : x = a
      · subst hxa
        simp only [Function.update_self]
        constructor
        · intro hp1; exact q200 hagree hp1
        · intro hp1; exact q201 hagree hp1
      · simp only [Function.update_of_ne hxa]
        exact hs x
    exact ih _ _ _ _ hsub' hagree' hs'

end Parking

section CorHopkins

lemma q216 {n : ℕ} {π : Fin n → Fin n} (hπ : IsParkingFunction π)
    (r : Fin n) : r.val + 1 ≤ (Finset.univ.filter fun c : Fin n => π c ≤ r).card := by
  rcases hπ with ⟨σ, _, hle⟩
  have hsub : (Finset.univ.filter fun j : Fin n => j ≤ r).image σ ⊆
      Finset.univ.filter fun c : Fin n => π c ≤ r := by
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨j, hj, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans (hle j) (Finset.mem_filter.mp hj).2⟩
  have hle_card := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ σ.injective] at hle_card
  have hflt : (Finset.univ.filter fun j : Fin n => j ≤ r).card = r.val + 1 := by
    have heq : (Finset.univ.filter fun j : Fin n => j ≤ r) =
        (Finset.range (r.val + 1)).attach.image fun j => ⟨j.1, lt_of_lt_of_le (Finset.mem_range.mp j.2) r.isLt⟩ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach,
        Subtype.exists, Finset.mem_range]
      constructor
      · intro hj; exact ⟨j.val, Nat.lt_succ_of_le (Fin.le_iff_val_le_val.mp hj), Fin.ext rfl⟩
      · rintro ⟨k, hk, hkj⟩; subst hkj; exact Fin.le_iff_val_le_val.mpr (Nat.lt_succ_iff.mp hk)
    rw [heq, Finset.card_image_of_injective _ (fun _ _ h => Subtype.ext (congr_arg Fin.val h)),
      Finset.card_attach, Finset.card_range]
  omega

lemma q217 {n : ℕ} {b : Fin n → Fin n} (hmono : Monotone b)
    (hle : ∀ j : Fin n, b j ≤ j) (w : Equiv.Perm (Fin n)) : IsParkingFunction (b ∘ w) :=
  ⟨w⁻¹, by simpa [Function.comp_def] using hmono, by simpa [Function.comp_def] using hle⟩

/-- Parking outcome map `Fin n -> ℕ`. -/
noncomputable def q218 {n : ℕ} (π : Fin n → Fin n) : Fin n → ℕ :=
  (q202 (fun c => (π c : ℕ)) ∅ (fun _ => n) (List.finRange n)).1

lemma q219 {n : ℕ} {π : Fin n → Fin n} (hπ : IsParkingFunction π) (i : Fin n) :
    q218 π i < n :=
  q213 π (q216 hπ) (List.finRange n)
    (List.nodup_finRange n) (List.mem_finRange i)

lemma q220 {n : ℕ} (π : Fin n → Fin n) : Function.Injective (q218 π) := by
  intro i j hij
  exact q209 _ ∅ (fun _ => n) (List.finRange n) (List.nodup_finRange n)
    (by simp) (by simp) hij

/-- Parking outcome permutation `q221(pi) in S_n`. -/
noncomputable def q221 {n : ℕ} (π : Fin n → Fin n) (hπ : IsParkingFunction π) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (fun i => ⟨q218 π i, q219 hπ i⟩)
    (Finite.injective_iff_bijective.mp fun _ _ h => q220 π (congr_arg Fin.val h))

lemma q222 {n : ℕ} {π : Fin n → Fin n} (hπ : IsParkingFunction π) (i : Fin n) :
    (q221 π hπ i : ℕ) = q218 π i := rfl

lemma q223 {n : ℕ} (b : Fin n → ℕ) (w : Equiv.Perm (Fin n)) :
    ∀ (l : List (Fin n)) (used : Finset ℕ) (s₁ s₂ : Fin n → ℕ),
      (∀ x, s₁ x = s₂ (w x)) →
      (q202 (b ∘ w) used s₁ l).2 = (q202 b used s₂ (l.map w)).2 ∧
      ∀ x, (q202 (b ∘ w) used s₁ l).1 x = (q202 b used s₂ (l.map w)).1 (w x) := by
  intro l
  induction l with
  | nil =>
    intro used s₁ s₂ hs
    exact ⟨rfl, hs⟩
  | cons c cs ih =>
    intro used s₁ s₂ hs
    simp only [List.map_cons, parkRun_cons, Function.comp_apply]
    apply ih
    intro x
    by_cases hxc : x = c
    · subst hxc; simp [Function.update_self]
    · simp [Function.update_of_ne hxc, Function.update_of_ne (w.injective.ne hxc), hs x]

lemma q224 {n : ℕ} (b : Fin n → Fin n) (hb : Monotone b) (hble : ∀ j, b j ≤ j)
    (w : Equiv.Perm (Fin n)) (i : Fin n) :
    (q221 (b ∘ w) (q217 hb hble w) i : ℕ) =
      (q202 (fun c => (b c : ℕ)) ∅ (fun _ => n) ((List.finRange n).map w)).1 (w i) :=
  (q223 (fun c => (b c : ℕ)) w (List.finRange n) ∅ (fun _ => n) (fun _ => n)
    fun _ => rfl).2 i

lemma q225 {n : ℕ} (s : Finset (Fin n)) :
    (Polynomial.X : Polynomial ℤ) ^ s.card =
      ∑ A ∈ s.powerset, (Polynomial.X - 1) ^ A.card := by
  have h1 : (Polynomial.X : Polynomial ℤ) ^ s.card =
      ∏ _ ∈ s, (1 + (Polynomial.X - 1 : Polynomial ℤ)) := by
    rw [add_sub_cancel, Finset.prod_const]
  rw [h1, Finset.prod_one_add]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Finset.prod_const]

noncomputable def q226 {n : ℕ} (b : Fin n → Fin n) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => p.1 < b p.2

def q227 {n : ℕ} (b : Fin n → Fin n) (R : Finset (Fin n × Fin n)) : Prop :=
  R ⊆ q226 b ∧ ∀ p ∈ R, ∀ q ∈ R, p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2

noncomputable def q228 {n : ℕ} (b : Fin n → Fin n) : Finset (Finset (Fin n × Fin n)) :=
  (q226 b).powerset.filter (q227 b)

noncomputable def q229 {n : ℕ} (π : Fin n → Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun i => i < π i

noncomputable def q169 {n : ℕ} (w : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n => ∃ h : (i : ℕ) + 1 < n, w ⟨(i : ℕ) + 1, h⟩ < w i

noncomputable def q230 {n : ℕ} (R : Finset (Fin n × Fin n)) : Finset (Fin n) :=
  Finset.univ \ R.image Prod.snd

noncomputable def q231 {n : ℕ} (R : Finset (Fin n × Fin n)) : Type :=
  {f : Fin (q230 R).card → Fin n // Function.Injective f ∧ Finset.univ.image f = q230 R}

noncomputable instance {n : ℕ} (R : Finset (Fin n × Fin n)) : Fintype (q231 R) := by
  unfold q231
  infer_instance

lemma q232 {n : ℕ} (b : Fin n → Fin n) (R : Finset (Fin n × Fin n))
    (hR : R ∈ q228 b) :
    (Finset.univ.filter fun wa : Equiv.Perm (Fin n) × Finset (Fin n) =>
      wa.2 ⊆ q229 (b ∘ wa.1) ∧ wa.2.image (fun i => (i, wa.1 i)) = R).card =
      Fintype.card (q231 R) := by
  have hRook : q227 b R := (Finset.mem_filter.mp hR).2
  let rows := R.image Prod.fst
  let cols := R.image Prod.snd
  have hcard_rc : rows.card = R.card ∧ cols.card = R.card := by
    constructor
    · refine Finset.card_image_of_injOn fun p hp q hq hpq => ?_
      by_contra hne
      exact (hRook.2 p hp q hq hne).1 hpq
    · refine Finset.card_image_of_injOn fun p hp q hq hpq => ?_
      by_contra hne
      exact (hRook.2 p hp q hq hne).2 hpq
  have hrowCount : (Finset.univ \ rows).card = (q230 R).card := by
    rw [q230, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin]
    exact congrArg (n - ·) (hcard_rc.1.trans hcard_rc.2.symm)
  let rowIso := (Finset.univ \ rows).orderIsoOfFin hrowCount
  have hr_unique : ∀ r ∈ rows, ∃! c, (r, c) ∈ R := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨⟨r', c'⟩, hmem, rfl⟩
    refine ⟨c', hmem, fun c hc => ?_⟩
    by_contra hne
    exact (hRook.2 _ hc _ hmem (by simp [hne])).1 rfl
  let Fset := Finset.univ.filter fun wa : Equiv.Perm (Fin n) × Finset (Fin n) =>
    wa.2 ⊆ q229 (b ∘ wa.1) ∧ wa.2.image (fun i => (i, wa.1 i)) = R
  rw [← Fintype.card_coe Fset]
  refine Fintype.card_congr ?_
  refine
    { toFun := fun ⟨⟨w, A⟩, hwA⟩ =>
        ⟨fun k => w (rowIso k).1,
          w.injective.comp (Subtype.val_injective.comp rowIso.injective), ?_⟩
      invFun := fun f => ?_
      left_inv := ?_
      right_inv := ?_ }
  · have hmem : A ⊆ q229 (b ∘ w) ∧ A.image (fun i => (i, w i)) = R :=
      (Finset.mem_filter.mp hwA).2
    ext c
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, hkc⟩
      rw [q230, Finset.mem_sdiff]
      refine ⟨Finset.mem_univ _, ?_⟩
      intro hcol
      rcases Finset.mem_image.mp hcol with ⟨⟨r', c'⟩, hmem', hc'⟩
      dsimp only at hc'
      let rk : Fin n := (rowIso k).1
      have hrc' : (r', w rk) ∈ R := hkc ▸ hc'.symm ▸ hmem'
      have hrcA : (r', w rk) ∈ A.image (fun i => (i, w i)) := hmem.2.symm ▸ hrc'
      rcases Finset.mem_image.mp hrcA with ⟨i, _, hi_eq⟩
      have hi1 : i = rk := w.injective (congr_arg Prod.snd hi_eq)
      have hir : i = r' := congr_arg Prod.fst hi_eq
      have hk_not : rk ∉ rows := (Finset.mem_sdiff.mp (rowIso k).2).2
      apply hk_not
      rw [← hi1, hir]
      exact Finset.mem_image.mpr ⟨(r', w rk), hrc', rfl⟩
    · intro hnot
      have hnot' : ∀ r' c', (r', c') ∈ R → c' ≠ c := by
        intro r' c' hmem' hc'
        rw [q230, Finset.mem_sdiff] at hnot
        exact hnot.2 (Finset.mem_image.mpr ⟨(r', c'), hmem', hc'⟩)
      have hmem_diff : w⁻¹ c ∈ Finset.univ \ rows := by
        rw [Finset.mem_sdiff]
        refine ⟨Finset.mem_univ _, ?_⟩
        intro hrow
        rcases Finset.mem_image.mp hrow with ⟨⟨r', c'⟩, hmem', hreq⟩
        dsimp only at hreq
        have hmemA := hmem.2 ▸ hmem'
        rcases Finset.mem_image.mp hmemA with ⟨i, _, hi_eq⟩
        have hi1 : i = r' := congr_arg Prod.fst hi_eq
        have hi2 : w i = c' := congr_arg Prod.snd hi_eq
        rw [hi1, hreq] at hi2
        change w (w.symm c) = c' at hi2
        rw [w.apply_symm_apply] at hi2
        exact hnot' r' c' hmem' hi2.symm
      refine ⟨rowIso.symm ⟨w⁻¹ c, hmem_diff⟩, ?_⟩
      have heq := congr_arg Subtype.val (rowIso.apply_symm_apply ⟨w⁻¹ c, hmem_diff⟩)
      dsimp only at heq
      rw [heq]
      change w (w.symm c) = c
      exact w.apply_symm_apply c
  · -- invFun
    let g : Fin n → Fin n := fun r =>
      if hr : r ∈ rows then Classical.choose (hr_unique r hr).exists
      else f.1 (rowIso.symm ⟨r, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hr⟩⟩)
    have hf_img : ∀ k, f.1 k ∈ q230 R := fun k =>
      Eq.mp (congrArg (fun S => f.1 k ∈ S) f.2.2) (Finset.mem_image_of_mem f.1 (Finset.mem_univ k))
    have hg_inj : Function.Injective g := by
      intro r₁ r₂ hgeq
      by_cases h1 : r₁ ∈ rows <;> by_cases h2 : r₂ ∈ rows
      · have h1m := Classical.choose_spec (hr_unique r₁ h1).exists
        have h2m := Classical.choose_spec (hr_unique r₂ h2).exists
        simp only [g, dif_pos h1, dif_pos h2] at hgeq
        rw [hgeq] at h1m
        by_contra hne
        exact (hRook.2 _ h1m _ h2m (by simp [hne])).2 rfl
      · exfalso
        have h1m := Classical.choose_spec (hr_unique r₁ h1).exists
        simp only [g, dif_pos h1, dif_neg h2] at hgeq
        have hmem_rem := hf_img (rowIso.symm ⟨r₂, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h2⟩⟩)
        rw [← hgeq, q230, Finset.mem_sdiff] at hmem_rem
        exact hmem_rem.2 (Finset.mem_image.mpr ⟨_, h1m, rfl⟩)
      · exfalso
        have h2m := Classical.choose_spec (hr_unique r₂ h2).exists
        simp only [g, dif_neg h1, dif_pos h2] at hgeq
        have hmem_rem := hf_img (rowIso.symm ⟨r₁, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h1⟩⟩)
        rw [hgeq, q230, Finset.mem_sdiff] at hmem_rem
        exact hmem_rem.2 (Finset.mem_image.mpr ⟨_, h2m, rfl⟩)
      · simp only [g, dif_neg h1, dif_neg h2] at hgeq
        have hk := rowIso.symm.injective (f.2.1 hgeq)
        exact congr_arg Subtype.val hk
    let w := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
    refine ⟨(w, rows), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
    · intro r hr
      simp only [q229, Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
      have hrm := Classical.choose_spec (hr_unique r hr).exists
      have hbd := hRook.1 hrm
      rw [q226, Finset.mem_filter] at hbd
      change r < b (g r)
      simpa [g, dif_pos hr] using hbd.2
    · ext ⟨r, c⟩
      simp only [Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨r', hr', rfl, rfl⟩
        have hrm := Classical.choose_spec (hr_unique r' hr').exists
        simpa [w, g, dif_pos hr'] using hrm
      · intro hrc
        have hr : r ∈ rows := Finset.mem_image.mpr ⟨(r, c), hrc, rfl⟩
        refine ⟨r, hr, rfl, ?_⟩
        have hrm := Classical.choose_spec (hr_unique r hr).exists
        have hc_eq := (hr_unique r hr).unique hrm hrc
        simpa [w, g, dif_pos hr] using hc_eq
  · rintro ⟨⟨w, A⟩, hwA⟩
    have hmem : A ⊆ q229 (b ∘ w) ∧ A.image (fun i => (i, w i)) = R :=
      (Finset.mem_filter.mp hwA).2
    have hA_eq : A = rows := by
      dsimp only [rows]
      rw [← hmem.2, Finset.image_image]
      ext x
      simp
    apply Subtype.ext
    ext1
    · ext r
      simp only [Equiv.ofBijective_apply]
      by_cases hr : r ∈ rows
      · have hrm : (r, Classical.choose (hr_unique r hr).exists) ∈ A.image (fun i => (i, w i)) := by
          rw [hmem.2]; exact Classical.choose_spec (hr_unique r hr).exists
        rcases Finset.mem_image.mp hrm with ⟨i, _, hi_eq⟩
        have hi1 : i = r := congr_arg Prod.fst hi_eq
        have hi2 : w i = _ := congr_arg Prod.snd hi_eq
        subst hi1
        simp [dif_pos hr, hi2]
      · simp [dif_neg hr, rowIso.apply_symm_apply]
    · exact hA_eq.symm
  · intro f
    apply Subtype.ext
    ext k
    simp only [Equiv.ofBijective_apply]
    have hk_not : (rowIso k).1 ∉ rows := (Finset.mem_sdiff.mp (rowIso k).2).2
    rw [dif_neg hk_not]
    have hsub : (⟨(rowIso k).1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hk_not⟩⟩ : ↥(Finset.univ \ rows)) = rowIso k :=
      Subtype.ext rfl
    rw [hsub, rowIso.symm_apply_apply]

lemma q233 {n : ℕ} (b : Fin n → Fin n) :
    ∑ w : Equiv.Perm (Fin n), (Polynomial.X : Polynomial ℤ) ^ pfExced (b ∘ w) =
      ∑ R ∈ q228 b, (Polynomial.X - 1) ^ R.card * Polynomial.C (Fintype.card (q231 R) : ℤ) := by
  have h1 : ∀ w : Equiv.Perm (Fin n),
      (Polynomial.X : Polynomial ℤ) ^ pfExced (b ∘ w) =
        ∑ A ∈ (q229 (b ∘ w)).powerset, (Polynomial.X - 1) ^ A.card :=
    fun w => q225 (q229 (b ∘ w))
  simp_rw [h1]
  let S := Finset.univ.filter fun wa : Equiv.Perm (Fin n) × Finset (Fin n) =>
    wa.2 ⊆ q229 (b ∘ wa.1)
  have hS : (∑ w : Equiv.Perm (Fin n), ∑ A ∈ (q229 (b ∘ w)).powerset, (Polynomial.X - 1 : Polynomial ℤ) ^ A.card) =
      ∑ wa ∈ S, (Polynomial.X - 1 : Polynomial ℤ) ^ wa.2.card := by
    have hsig := Finset.sum_sigma' (Finset.univ : Finset (Equiv.Perm (Fin n)))
      (fun w => (q229 (b ∘ w)).powerset) (fun _ A => (Polynomial.X - 1 : Polynomial ℤ) ^ A.card)
    rw [hsig]
    refine Finset.sum_bij (fun p _ => (p.1, p.2))
      (fun p hp => by
        rcases Finset.mem_sigma.mp hp with ⟨_, hp2⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_powerset.mp hp2⟩)
      (fun p₁ _ p₂ _ h => by cases p₁; cases p₂; cases h; rfl)
      (fun wa hwa => ⟨⟨wa.1, wa.2⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
        Finset.mem_powerset.mpr (Finset.mem_filter.mp hwa).2⟩, rfl⟩)
      (fun _ _ => rfl)
  rw [hS]
  have hmap : ∀ wa ∈ S, wa.2.image (fun i => (i, wa.1 i)) ∈ q228 b := by
    intro ⟨w, A⟩ hwa
    have hA : A ⊆ q229 (b ∘ w) := (Finset.mem_filter.mp hwa).2
    rw [q228, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      rcases Finset.mem_image.mp hp with ⟨i, hi, rfl⟩
      have hi' := Finset.mem_filter.mp (hA hi)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi'.2⟩
    · intro p hp
      rcases Finset.mem_image.mp hp with ⟨i, hi, rfl⟩
      have hi' := Finset.mem_filter.mp (hA hi)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi'.2⟩
    · intro p hp q hq hpq
      rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hq with ⟨j, _, rfl⟩
      have hij : i ≠ j := fun h => hpq (by subst h; rfl)
      exact ⟨hij, w.injective.ne hij⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  refine Finset.sum_congr rfl fun R hR => ?_
  have hcard_eq : ∀ wa ∈ S.filter (fun wa => wa.2.image (fun i => (i, wa.1 i)) = R),
      (Polynomial.X - 1 : Polynomial ℤ) ^ wa.2.card = (Polynomial.X - 1 : Polynomial ℤ) ^ R.card := by
    intro ⟨w, A⟩ hwa
    have h2 := (Finset.mem_filter.mp hwa).2
    have hinj : Set.InjOn (fun i => (i, w i)) A := fun i _ j _ h => congr_arg Prod.fst h
    rw [← h2, Finset.card_image_of_injOn hinj]
  rw [Finset.sum_congr rfl hcard_eq, Finset.sum_const, nsmul_eq_mul, mul_comm, ← Polynomial.C_eq_natCast]
  congr 1
  have hfilter : S.filter (fun wa => wa.2.image (fun i => (i, wa.1 i)) = R) =
      Finset.univ.filter fun wa : Equiv.Perm (Fin n) × Finset (Fin n) =>
        wa.2 ⊆ q229 (b ∘ wa.1) ∧ wa.2.image (fun i => (i, wa.1 i)) = R := by
    ext wa; simp [S]
  rw [hfilter, q232 b R hR]

noncomputable def q234 {n : ℕ} (b : Fin n → Fin n) (hb : Monotone b) (hle : ∀ j, b j ≤ j)
    (w : Equiv.Perm (Fin n)) (A : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  A.image fun i : Fin n =>
    (if h : (i : ℕ) + 1 < n then
      q221 (b ∘ w) (q217 hb hle w) ⟨(i : ℕ) + 1, h⟩
     else ⟨0, Nat.zero_lt_of_lt i.isLt⟩, w i)

lemma q235 {n : ℕ} (pref : Fin n → ℕ) (i : Fin n) :
    let u₀ := (q202 pref ∅ (fun _ => n) ((List.finRange n).take i.val)).2
    (q202 pref ∅ (fun _ => n) (List.finRange n)).1 i = q194 u₀ (pref i) := by
  have h2 : (List.finRange n).drop i.val = i :: (List.finRange n).drop (i.val + 1) := by
    rw [← List.cons_getElem_drop_succ (h := by simp [i.isLt])]; simp
  have hsplit : List.finRange n = (List.finRange n).take i.val ++ [i] ++ (List.finRange n).drop (i.val + 1) := by
    conv_lhs => rw [← List.take_append_drop i.val (List.finRange n), h2]
    simp
  rw [hsplit, q203, q203]
  have hnot : i ∉ (List.finRange n).drop (i.val + 1) := by
    intro hmem
    have hnd := List.nodup_finRange n
    rw [hsplit, List.nodup_append] at hnd
    exact hnd.2.2 i (by simp) i hmem rfl
  rw [q205 _ _ _ _ hnot]
  simp [parkRun_cons, Function.update_self]

lemma q236 {n : ℕ} (b : Fin n → Fin n) (hb : Monotone b) (hle : ∀ j, b j ≤ j)
    (w : Equiv.Perm (Fin n)) {A : Finset (Fin n)}
    (hA : A ⊆ q169 (q221 (b ∘ w) (q217 hb hle w))) :
    q234 b hb hle w A ∈ q228 b ∧ (q234 b hb hle w A).card = A.card := by
  set σ := q221 (b ∘ w) (q217 hb hle w)
  have hcard : (q234 b hb hle w A).card = A.card := by
    refine Finset.card_image_of_injOn fun i _ j _ hij => w.injective (congr_arg Prod.snd hij)
  refine ⟨?_, hcard⟩
  have hsub : q234 b hb hle w A ⊆ q226 b := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨i, hi, rfl⟩
    have hi_des := Finset.mem_filter.mp (hA hi)
    rcases hi_des.2 with ⟨hi1, hlt⟩
    simp only [dif_pos hi1, q226, Finset.mem_filter, Finset.mem_univ, true_and]
    change σ ⟨i.val + 1, hi1⟩ < b (w i)
    have hsplit : List.finRange n = (List.finRange n).take i.val ++ [i] ++ (List.finRange n).drop (i.val + 1) := by
      have h2 : (List.finRange n).drop i.val = i :: (List.finRange n).drop (i.val + 1) := by
        rw [← List.cons_getElem_drop_succ (h := by simp [i.isLt])]; simp
      conv_lhs => rw [← List.take_append_drop i.val (List.finRange n), h2]
      simp
    set pref := fun c : Fin n => (b (w c) : ℕ)
    set u₀ := (q202 pref ∅ (fun _ => n) ((List.finRange n).take i.val)).2
    have hσi : (σ i : ℕ) = q194 u₀ (pref i) := by
      simpa [σ, q222, q218, pref] using q235 pref i
    have hnot_u0 : (σ ⟨i.val + 1, hi1⟩ : ℕ) ∉ u₀ := by
      let r1 := q202 pref ∅ (fun _ => n) ((List.finRange n).take i.val ++ [i])
      have hu0_sub : u₀ ⊆ r1.2 := by
        dsimp only [r1, u₀]; rw [q203]; exact q204 pref _ _ [i]
      have hdrop_nodup : ((List.finRange n).drop (i.val + 1)).Nodup :=
        List.Pairwise.drop (List.nodup_finRange n)
      have hi1_mem : ⟨i.val + 1, hi1⟩ ∈ (List.finRange n).drop (i.val + 1) := by
        rw [List.mem_iff_getElem]
        refine ⟨0, by simp; omega, ?_⟩
        simp
      have hσi1 : (σ ⟨i.val + 1, hi1⟩ : ℕ) =
          (q202 pref r1.2 r1.1 ((List.finRange n).drop (i.val + 1))).1 ⟨i.val + 1, hi1⟩ := by
        have := congrArg (fun x => x.1 ⟨i.val + 1, hi1⟩) (q203 pref ∅ (fun _ => n)
          ((List.finRange n).take i.val ++ [i]) ((List.finRange n).drop (i.val + 1)))
        have hjoin : (List.finRange n).take i.val ++ [i] ++ (List.finRange n).drop (i.val + 1) = List.finRange n :=
          hsplit.symm
        rw [hjoin] at this
        exact this
      intro hmem
      have := q208 pref r1.2 r1.1 ((List.finRange n).drop (i.val + 1)) hdrop_nodup hi1_mem
      rw [← hσi1] at this
      exact this (hu0_sub hmem)
    by_contra hle_bd
    have hle_bd' : (b (w i) : ℕ) ≤ (σ ⟨i.val + 1, hi1⟩ : ℕ) :=
      Nat.le_of_not_lt (Fin.lt_def.not.mp hle_bd)
    have hle_ff : q194 u₀ (pref i) ≤ (σ ⟨i.val + 1, hi1⟩ : ℕ) :=
      Nat.find_le ⟨hle_bd', hnot_u0⟩
    rw [← hσi] at hle_ff
    have hlt' : (σ ⟨i.val + 1, hi1⟩ : ℕ) < (σ i : ℕ) := Fin.lt_def.mp hlt
    omega
  rw [q228, Finset.mem_filter, Finset.mem_powerset]
  refine ⟨hsub, hsub, ?_⟩
  · intro p hp q hq hpq
    rcases Finset.mem_image.mp hp with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.mp hq with ⟨j, hj, rfl⟩
    have hij : i ≠ j := fun h => hpq (by subst h; rfl)
    have hi_des := (Finset.mem_filter.mp (hA hi)).2
    have hj_des := (Finset.mem_filter.mp (hA hj)).2
    rw [dif_pos hi_des.1, dif_pos hj_des.1]
    refine ⟨?_, w.injective.ne hij⟩
    intro heq
    have hidx := σ.injective heq
    exact hij (Fin.ext (by have := congr_arg Fin.val hidx; dsimp only at this; omega))

def q237 {α : Type*} [DecidableEq α] (c d : α) : List α → List α
  | [] => []
  | x :: xs => if x = d then c :: x :: xs else x :: q237 c d xs

lemma q238 {α : Type*} [DecidableEq α] (c d : α) :
    ∀ (p s : List α), d ∉ p → q237 c d (p ++ d :: s) = p ++ c :: d :: s
  | [], s, _ => by simp [q237]
  | x :: xs, s, hnot => by
    simp only [List.mem_cons, not_or] at hnot
    simp only [List.cons_append, q237, if_neg (Ne.symm hnot.1)]
    rw [q238 c d xs s hnot.2]

lemma q239 {α : Type*} [DecidableEq α] (c d : α) :
    ∀ (u : List α), d ∈ u → ∀ x, x ∈ q237 c d u ↔ x = c ∨ x ∈ u
  | [], hd, _ => by simp at hd
  | y :: ys, hd, x => by
    by_cases hyd : y = d
    · subst hyd; simp [q237]
    · simp only [List.mem_cons] at hd
      rcases hd with rfl | hd'
      · exact absurd rfl hyd
      · simp only [q237, if_neg hyd, List.mem_cons]
        rw [q239 c d ys hd']
        tauto

lemma q240 {α : Type*} [DecidableEq α] (c d : α) :
    ∀ (u : List α), u.Nodup → c ∉ u → (q237 c d u).Nodup
  | [], _, _ => by simp [q237]
  | y :: ys, hu, hcu => by
    rw [List.nodup_cons] at hu
    simp only [List.mem_cons, not_or] at hcu
    by_cases hyd : y = d
    · simp [q237, if_pos hyd, List.nodup_cons, hcu.1, hcu.2, hu.1, hu.2]
    · simp only [q237, if_neg hyd, List.nodup_cons]
      refine ⟨?_, q240 c d ys hu.2 hcu.2⟩
      intro hmem
      by_cases hdy : d ∈ ys
      · rw [q239 c d ys hdy] at hmem
        rcases hmem with rfl | hmem'
        · exact hcu.1 rfl
        · exact hu.1 hmem'
      · have heq : q237 c d ys = ys := by
          clear hu hcu hmem
          induction ys with
          | nil => rfl
          | cons z zs ih =>
            simp only [List.mem_cons, not_or] at hdy
            simp [q237, if_neg (Ne.symm hdy.1), ih hdy.2]
        rw [heq] at hmem
        exact hu.1 hmem

lemma q241 {α : Type*} [DecidableEq α] (c : α) :
    ∀ (p s : List α), c ∉ p → (p ++ c :: s).erase c = p ++ s
  | [], s, _ => by simp
  | x :: xs, s, hnot => by
    simp only [List.mem_cons, not_or] at hnot
    simp only [List.cons_append, List.erase_cons, beq_iff_eq, if_neg (Ne.symm hnot.1)]
    rw [q241 c xs s hnot.2]

lemma q242 {α : Type*} [DecidableEq α] (c d c' d' : α) (hdd' : d ≠ d') :
    ∀ (p' s' : List α), ∃ p'' s'', q237 c d (p' ++ c' :: d' :: s') = p'' ++ c' :: d' :: s''
  | [], s' => by
    by_cases hcd : c' = d
    · exact ⟨[c], s', by simp [q237, if_pos hcd]⟩
    · exact ⟨[], q237 c d s', by simp [q237, if_neg hcd, if_neg hdd'.symm]⟩
  | a :: ps, s' => by
    by_cases had : a = d
    · exact ⟨c :: a :: ps, s', by simp [q237, if_pos had]⟩
    · obtain ⟨p'', s'', ih⟩ := q242 c d c' d' hdd' ps s'
      exact ⟨a :: p'', s'', by simp [q237, if_neg had, ih]⟩

lemma q243 {α : Type*} [DecidableEq α] (c c' d' : α)
    (hcc' : c ≠ c') (hcd' : c ≠ d') :
    ∀ (p' s' : List α), ∃ p'' s'', (p' ++ c' :: d' :: s').erase c = p'' ++ c' :: d' :: s''
  | [], s' => ⟨[], s'.erase c, by simp [hcc'.symm, hcd'.symm]⟩
  | a :: ps, s' => by
    by_cases hac : a = c
    · exact ⟨ps, s', by simp [hac]⟩
    · obtain ⟨p'', s'', ih⟩ := q243 c c' d' hcc' hcd' ps s'
      exact ⟨a :: p'', s'', by simp [hac, ih]⟩

noncomputable def q244 {n : ℕ} (b : Fin n → Fin n) (u : List (Fin n)) : Fin n → ℕ :=
  (q202 (fun x => (b x : ℕ)) ∅ (fun _ => n) u).1

noncomputable def q245 {n : ℕ} (b : Fin n → Fin n) (u : List (Fin n))
    (rc : Fin n × Fin n) : List (Fin n) :=
  let d := (u.find? fun x => decide (q244 b u x = rc.1.val)).getD rc.2
  q237 rc.2 d u

def q246 {n : ℕ} (b : Fin n → Fin n) (rs_done rs_todo : List (Fin n × Fin n))
    (u : List (Fin n)) : Prop :=
  u.Nodup ∧
  u.toFinset = Finset.univ \ (rs_todo.map Prod.snd).toFinset ∧
  ∀ rc ∈ rs_done, ∃ p s d, u = p ++ rc.2 :: d :: s ∧
    q244 b u d = rc.1.val ∧ rc.1.val < q244 b u rc.2

lemma q247 {n : ℕ} (b : Fin n → Fin n) (r : Fin n) (c : Fin n)
    (hrc : r < b c) (pref suff : List (Fin n)) (hc_not_pre : c ∉ pref) (hc_not_suff : c ∉ suff) :
    let u := pref ++ suff
    let u' := pref ++ c :: suff
    r.val < q244 b u' c ∧
    ∀ x, (q244 b u x ≤ r.val → q244 b u' x = q244 b u x) ∧
         (r.val < q244 b u x → r.val < q244 b u' x) := by
  intro u u'
  set pb := fun x : Fin n => (b x : ℕ)
  set r_pre := q202 pb ∅ (fun _ => n) pref
  let sc := q194 r_pre.2 (pb c)
  have hsc_gt : r.val < sc := lt_of_lt_of_le (Fin.lt_def.mp hrc) (q195 _ _)
  have hu'_eq : u' = (pref ++ [c]) ++ suff := by simp [u']
  have hrun_u : (q202 pb ∅ (fun _ => n) u) = q202 pb r_pre.2 r_pre.1 suff := by
    dsimp only [u, r_pre]; rw [q203]
  have hrun_u' : (q202 pb ∅ (fun _ => n) u') =
      q202 pb (insert sc r_pre.2) (Function.update r_pre.1 c sc) suff := by
    rw [hu'_eq, q203, q203]
    simp [r_pre, sc, parkRun_cons]
  have hc_spot' : q244 b u' c = sc := by
    dsimp only [q244]
    rw [hrun_u', q205 _ _ _ suff hc_not_suff, Function.update_self]
  refine ⟨hc_spot' ▸ hsc_gt, ?_⟩
  have hinv := q215 pb r.val suff r_pre.2 (insert sc r_pre.2) r_pre.1
    (Function.update r_pre.1 c sc) (Finset.subset_insert _ _)
    (fun t _ => by simp only [Finset.mem_insert]; constructor; exact Or.inr; rintro (rfl | h); omega; exact h)
    (fun x => by
      by_cases hxc : x = c
      · subst hxc
        rw [Function.update_self]
        dsimp only [r_pre]
        rw [q205 _ _ _ pref hc_not_pre]
        exact ⟨fun h => absurd h (by omega), fun _ => hsc_gt⟩
      · rw [Function.update_of_ne hxc]
        exact ⟨fun _ => rfl, id⟩)
  intro x
  have hx := hinv.2.2 x
  dsimp only [pb] at hx
  rw [← hrun_u, ← hrun_u'] at hx
  exact hx

lemma q248 {n : ℕ} (b : Fin n → Fin n)
    (hbc : ∀ r : Fin n, r.val + 1 ≤ (Finset.univ.filter fun c : Fin n => b c ≤ r).card)
    (rs_done : List (Fin n × Fin n)) (rc : Fin n × Fin n) (rs_todo : List (Fin n × Fin n))
    (hsort : (rs_done ++ rc :: rs_todo).Pairwise fun p q => p.1 < q.1)
    (hcols : ((rs_done ++ rc :: rs_todo).map Prod.snd).Nodup)
    (hbd : ∀ p ∈ rs_done ++ rc :: rs_todo, p.1 < b p.2)
    (u : List (Fin n)) (hinv : q246 b rs_done (rc :: rs_todo) u) :
    q246 b (rs_done ++ [rc]) rs_todo (q245 b u rc) ∧
      (q245 b u rc).erase rc.2 = u := by
  rcases hinv with ⟨hu_nd, hu_fin, hu_done⟩
  have hrc_lt_b : rc.1 < b rc.2 := hbd rc (by simp)
  have htodo_gt : ∀ p ∈ rc :: rs_todo, rc.1 < b p.2 := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact hrc_lt_b
    · have hlt_r : rc.1 < p.1 := by
        have hp_pw := (List.pairwise_append.mp hsort).2.1
        exact (List.pairwise_cons.mp hp_pw).1 p hp'
      exact lt_trans hlt_r (hbd p (by simp [hp']))
  have hall_le : ∀ x : Fin n, b x ≤ rc.1 → x ∈ u := by
    intro x hbx
    have hx_mem : x ∈ Finset.univ \ ((rc :: rs_todo).map Prod.snd).toFinset := by
      rw [Finset.mem_sdiff]
      refine ⟨Finset.mem_univ _, ?_⟩
      intro hmem
      simp only [List.mem_toFinset, List.mem_map] at hmem
      rcases hmem with ⟨p, hp, rfl⟩
      have := htodo_gt p hp
      omega
    exact List.mem_toFinset.mp (hu_fin ▸ hx_mem)
  have hr_used := q214 b hbc u hu_nd rc.1 hall_le
  have hused_eq : (q202 (fun x => (b x : ℕ)) ∅ (fun _ => n) u).2 =
      u.toFinset.image (q244 b u) := by
    simpa [q244] using q206 (fun x => (b x : ℕ)) ∅ (fun _ => n) u hu_nd
  rw [hused_eq, Finset.mem_image] at hr_used
  rcases hr_used with ⟨d₀, hd₀_fin, hd₀_spot⟩
  have hd₀_u : d₀ ∈ u := List.mem_toFinset.mp hd₀_fin
  have hex_find : ∃ d, u.find? (fun x => decide (q244 b u x = rc.1.val)) = some d := by
    by_cases hf : (u.find? fun x => decide (q244 b u x = rc.1.val)).isSome
    · exact Option.isSome_iff_exists.mp hf
    · exfalso
      have hnone : u.find? (fun x => decide (q244 b u x = rc.1.val)) = none :=
        Option.not_isSome_iff_eq_none.mp hf
      have := List.find?_eq_none.mp hnone d₀ hd₀_u
      simp [hd₀_spot] at this
  rcases hex_find with ⟨d, hfind⟩
  have hstep : q245 b u rc = q237 rc.2 d u := by
    simp [q245, hfind]
  obtain ⟨hd_spot, pref, suff, hu_eq, hpref_not⟩ := List.find?_eq_some_iff_append.mp hfind
  have hd_eq : q244 b u d = rc.1.val := by simpa using hd_spot
  have hd_not_pref : d ∉ pref := by
    intro hp
    have := hpref_not d hp
    simp [hd_eq] at this
  have hrc_not_u : rc.2 ∉ u := by
    intro hmem
    have hmem' : rc.2 ∈ Finset.univ \ ((rc :: rs_todo).map Prod.snd).toFinset := hu_fin ▸ List.mem_toFinset.mpr hmem
    rw [Finset.mem_sdiff] at hmem'
    exact hmem'.2 (by simp)
  have hu'_eq : q245 b u rc = pref ++ rc.2 :: d :: suff := by
    rw [hstep, hu_eq, q238 rc.2 d pref suff hd_not_pref]
  have hnd_u' : (q245 b u rc).Nodup := by
    rw [hstep]; exact q240 rc.2 d u hu_nd hrc_not_u
  have herase_eq : (q245 b u rc).erase rc.2 = u := by
    rw [hu'_eq, q241 rc.2 pref (d :: suff) (fun h => hrc_not_u (hu_eq ▸ by simp [h])), ← hu_eq]
  have hc_not_pre : rc.2 ∉ pref := fun h => hrc_not_u (hu_eq ▸ by simp [h])
  have hc_not_suff : rc.2 ∉ d :: suff := fun h => hrc_not_u (hu_eq ▸ by simp [h])
  have hadj_ins := q247 b rc.1 rc.2 hrc_lt_b pref (d :: suff) hc_not_pre hc_not_suff
  rw [← hu_eq, ← hu'_eq] at hadj_ins
  refine ⟨⟨hnd_u', ?_, ?_⟩, herase_eq⟩
  · ext x
    rw [hu'_eq]
    have hmem_u' : x ∈ pref ++ rc.2 :: d :: suff ↔ x = rc.2 ∨ x ∈ u := by
      rw [hu_eq]; simp [or_left_comm]
    simp only [List.mem_toFinset, hmem_u', Finset.mem_sdiff, Finset.mem_univ, true_and,
      List.mem_map, not_exists, not_and]
    have hx_u : x ∈ u ↔ ∀ p ∈ rc :: rs_todo, p.2 ≠ x := by
      have := congrArg (x ∈ ·) hu_fin
      simp only [List.mem_toFinset, Finset.mem_sdiff, Finset.mem_univ, true_and, List.mem_map,
        not_exists, not_and] at this
      exact eq_iff_iff.mp this
    rw [hx_u]
    constructor
    · rintro (rfl | hx) p hp hpx
      · have hnot_todo : rc.2 ∉ rs_todo.map Prod.snd := by
          have hnd_cols := hcols
          rw [List.map_append, List.nodup_append] at hnd_cols
          exact (List.nodup_cons.mp hnd_cols.2.1).1
        exact hnot_todo (List.mem_map.mpr ⟨p, hp, hpx⟩)
      · exact hx p (List.mem_cons_of_mem rc hp) hpx
    · intro hnot
      by_cases hxrc : x = rc.2
      · exact Or.inl hxrc
      · refine Or.inr fun p hp hpx => ?_
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact hxrc hpx.symm
        · exact hnot p hp' hpx
  · intro rc' hrc'
    rw [List.mem_append, List.mem_singleton] at hrc'
    rcases hrc' with hdone | rfl
    · obtain ⟨p', s', d', hu_d', hd'_spot, hrc'_spot⟩ := hu_done rc' hdone
      have hlt_r : rc'.1 < rc.1 := (List.pairwise_append.mp hsort).2.2 rc' hdone rc (by simp)
      have hdd' : d ≠ d' := by
        intro heq; subst heq; have := Fin.lt_def.mp hlt_r; omega
      obtain ⟨p'', s'', hu'_adj⟩ := q242 rc.2 d rc'.2 d' hdd' p' s'
      rw [← hu_d', ← hstep] at hu'_adj
      refine ⟨p'', s'', d', hu'_adj, ?_, ?_⟩
      · exact (hadj_ins.2 d').1 (by omega) |>.trans hd'_spot
      · by_cases hgt : rc.1.val < q244 b u rc'.2
        · have := (hadj_ins.2 rc'.2).2 hgt
          have := Fin.lt_def.mp hlt_r
          omega
        · have heq := (hadj_ins.2 rc'.2).1 (Nat.le_of_not_lt hgt)
          omega
    · refine ⟨pref, suff, d, hu'_eq, ?_, hadj_ins.1⟩
      exact (hadj_ins.2 d).1 (le_of_eq hd_eq) |>.trans hd_eq

lemma q249 {n : ℕ} (b : Fin n → Fin n)
    (rs_done : List (Fin n × Fin n)) (rc : Fin n × Fin n) (rs_todo : List (Fin n × Fin n))
    (hsort : (rs_done ++ rc :: rs_todo).Pairwise fun p q => p.1 < q.1)
    (hcols : ((rs_done ++ rc :: rs_todo).map Prod.snd).Nodup)
    (hbd : ∀ p ∈ rs_done ++ rc :: rs_todo, p.1 < b p.2)
    (u' : List (Fin n)) (hinv : q246 b (rs_done ++ [rc]) rs_todo u') :
    q246 b rs_done (rc :: rs_todo) (u'.erase rc.2) ∧
      q245 b (u'.erase rc.2) rc = u' := by
  rcases hinv with ⟨hu'_nd, hu'_fin, hu'_done⟩
  obtain ⟨pref, suff, d, hu'_eq, hd_spot', _⟩ := hu'_done rc (by simp)
  have hrc_lt_b : rc.1 < b rc.2 := hbd rc (by simp)
  have hu_nd_split : (pref ++ rc.2 :: d :: suff).Nodup := hu'_eq ▸ hu'_nd
  have hc_not_pre : rc.2 ∉ pref := fun h =>
    (List.nodup_append.mp hu_nd_split).2.2 rc.2 h rc.2 List.mem_cons_self rfl
  have hc_not_suff : rc.2 ∉ d :: suff :=
    ((List.nodup_cons.mp (List.nodup_append.mp hu_nd_split).2.1)).1
  have hd_not_pre : d ∉ pref := fun h =>
    (List.nodup_append.mp hu_nd_split).2.2 d h d (List.mem_cons_of_mem _ List.mem_cons_self) rfl
  have hu_eq : u'.erase rc.2 = pref ++ d :: suff := by
    rw [hu'_eq, q241 rc.2 pref (d :: suff) hc_not_pre]
  set u := u'.erase rc.2
  have hu_nd : u.Nodup := hu'_nd.erase rc.2
  have hadj := q247 b rc.1 rc.2 hrc_lt_b pref (d :: suff) hc_not_pre hc_not_suff
  rw [← hu_eq, ← hu'_eq] at hadj
  have hd_spot : q244 b u d = rc.1.val := by
    by_cases hle : q244 b u d ≤ rc.1.val
    · exact (hadj.2 d).1 hle |>.symm.trans hd_spot'
    · exfalso; have := (hadj.2 d).2 (Nat.lt_of_not_le hle); omega
  have hfind : u.find? (fun x => decide (q244 b u x = rc.1.val)) = some d := by
    have hneq : ∀ x ∈ pref, q244 b u x ≠ rc.1.val := by
      intro x hxp hxp_spot
      have hinj := q209 (fun y => (b y : ℕ)) ∅ (fun _ => n) u hu_nd
      have hx_mem : x ∈ u.toFinset := List.mem_toFinset.mpr (hu_eq ▸ List.mem_append_left _ hxp)
      have hd_mem : d ∈ u.toFinset := List.mem_toFinset.mpr (hu_eq ▸ List.mem_append_right _ List.mem_cons_self)
      have hxd : x = d := hinj hx_mem hd_mem (hxp_spot.trans hd_spot.symm)
      exact hd_not_pre (hxd ▸ hxp)
    rw [hu_eq, List.find?_eq_some_iff_append]
    refine ⟨by simpa [← hu_eq] using hd_spot, pref, suff, rfl, fun x hxp => ?_⟩
    have hx := hneq x hxp
    rw [← hu_eq]
    simp [hx]
  have hstep_eq : q245 b u rc = u' := by
    rw [q245, hfind]; dsimp only [Option.getD]; rw [hu_eq, q238 rc.2 d pref suff hd_not_pre, ← hu'_eq]
  refine ⟨⟨hu_nd, ?_, ?_⟩, hstep_eq⟩
  · ext x
    have hmem_u : x ∈ u ↔ x ≠ rc.2 ∧ x ∈ u' := by
      rw [hu_eq, hu'_eq]
      simp only [List.mem_append, List.mem_cons]
      constructor
      · intro hx
        refine ⟨fun h => ?_, ?_⟩
        · subst h
          rcases hx with h | rfl | h
          · exact hc_not_pre h
          · exact hc_not_suff List.mem_cons_self
          · exact hc_not_suff (List.mem_cons_of_mem _ h)
        · rcases hx with h | rfl | h <;> tauto
      · rintro ⟨hne, hx⟩
        rcases hx with h | rfl | h <;> tauto
    simp only [List.mem_toFinset, hmem_u, Finset.mem_sdiff, Finset.mem_univ, true_and,
      List.mem_map, not_exists, not_and]
    have hx_u' : x ∈ u' ↔ ∀ p ∈ rs_todo, p.2 ≠ x := by
      have := congrArg (x ∈ ·) hu'_fin
      simp only [List.mem_toFinset, Finset.mem_sdiff, Finset.mem_univ, true_and, List.mem_map,
        not_exists, not_and] at this
      exact eq_iff_iff.mp this
    rw [hx_u']
    constructor
    · rintro ⟨hne, hx⟩ p hp hpx
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact hne hpx.symm
      · exact hx p hp' hpx
    · intro hnot
      refine ⟨fun h => hnot rc (by simp) h.symm, fun p hp hpx => hnot p (List.mem_cons_of_mem _ hp) hpx⟩
  · intro rc' hrc'
    obtain ⟨p', s', d', hu'_adj, hd'_spot', hrc'_spot'⟩ := hu'_done rc' (by simp [hrc'])
    have hlt_r : rc'.1 < rc.1 := (List.pairwise_append.mp hsort).2.2 rc' hrc' rc (by simp)
    have hcc' : rc.2 ≠ rc'.2 := by
      intro heq
      have hnd_cols := hcols
      rw [List.map_append, List.nodup_append] at hnd_cols
      exact hnd_cols.2.2 rc'.2 (List.mem_map.mpr ⟨rc', hrc', rfl⟩) rc.2 (by simp) heq.symm
    have hcd' : rc.2 ≠ d' := by
      intro heq; subst heq; have := Fin.lt_def.mp hlt_r; omega
    obtain ⟨p'', s'', hu_adj⟩ := q243 rc.2 rc'.2 d' hcc' hcd' p' s'
    rw [← hu'_adj] at hu_adj
    refine ⟨p'', s'', d', hu_adj, ?_, ?_⟩
    · by_cases hle : q244 b u d' ≤ rc.1.val
      · exact (hadj.2 d').1 hle |>.symm.trans hd'_spot'
      · exfalso; have := (hadj.2 d').2 (Nat.lt_of_not_le hle); omega
    · by_cases hle : q244 b u rc'.2 ≤ rc.1.val
      · have := (hadj.2 rc'.2).1 hle
        omega
      · have := Fin.lt_def.mp hlt_r
        have := Nat.lt_of_not_le hle
        omega

noncomputable def q250 {n : ℕ} (b : Fin n → Fin n) (u : List (Fin n))
    (rs : List (Fin n × Fin n)) : List (Fin n) :=
  rs.foldl (q245 b) u

def q251 {n : ℕ} (u : List (Fin n)) (rs : List (Fin n × Fin n)) : List (Fin n) :=
  rs.reverse.foldl (fun acc rc => acc.erase rc.2) u

lemma q252 {n : ℕ} (b : Fin n → Fin n)
    (hbc : ∀ r : Fin n, r.val + 1 ≤ (Finset.univ.filter fun c : Fin n => b c ≤ r).card) :
    ∀ (rs_todo rs_done : List (Fin n × Fin n)) (u : List (Fin n)),
      (rs_done ++ rs_todo).Pairwise (fun p q => p.1 < q.1) →
      ((rs_done ++ rs_todo).map Prod.snd).Nodup →
      (∀ p ∈ rs_done ++ rs_todo, p.1 < b p.2) →
      q246 b rs_done rs_todo u →
      q246 b (rs_done ++ rs_todo) [] (q250 b u rs_todo) ∧
        q251 (q250 b u rs_todo) rs_todo = u := by
  intro rs_todo
  induction rs_todo with
  | nil =>
    intro rs_done u _ _ _ hinv
    simpa [q250, q251] using hinv
  | cons rc rest ih =>
    intro rs_done u hsort hcols hbd hinv
    have hstep := q248 b hbc rs_done rc rest hsort hcols hbd u hinv
    have hassoc : (rs_done ++ [rc]) ++ rest = rs_done ++ rc :: rest := by simp
    have ih' := ih (rs_done ++ [rc]) (q245 b u rc) (hassoc ▸ hsort) (hassoc ▸ hcols)
      (fun p hp => hbd p (hassoc ▸ hp)) hstep.1
    rw [hassoc] at ih'
    constructor
    · simpa [q250, List.foldl_cons] using ih'.1
    · have hdel : q251 (q250 b u (rc :: rest)) (rc :: rest) =
          (q251 (q250 b (q245 b u rc) rest) rest).erase rc.2 := by
        simp [q251, q250, List.foldl_cons]
      rw [hdel, ih'.2, hstep.2]

lemma q253 {n : ℕ} (b : Fin n → Fin n) :
    ∀ (rs_mid rs_done rs_todo : List (Fin n × Fin n)) (u' : List (Fin n)),
      ((rs_done ++ rs_mid) ++ rs_todo).Pairwise (fun p q => p.1 < q.1) →
      (((rs_done ++ rs_mid) ++ rs_todo).map Prod.snd).Nodup →
      (∀ p ∈ (rs_done ++ rs_mid) ++ rs_todo, p.1 < b p.2) →
      q246 b (rs_done ++ rs_mid) rs_todo u' →
      q246 b rs_done (rs_mid ++ rs_todo) (q251 u' rs_mid) ∧
        q250 b (q251 u' rs_mid) rs_mid = u' := by
  intro rs_mid
  induction rs_mid using List.reverseRecOn with
  | nil =>
    intro rs_done rs_todo u' _ _ _ hinv
    simpa [q251, q250] using hinv
  | append_singleton rs_init rc ih =>
    intro rs_done rs_todo u' hsort hcols hbd hinv
    have hassoc1 : (rs_done ++ (rs_init ++ [rc])) ++ rs_todo = (rs_done ++ rs_init) ++ rc :: rs_todo := by simp
    have hassoc2 : rs_done ++ (rs_init ++ [rc]) = (rs_done ++ rs_init) ++ [rc] := by simp
    have hdel_step := q249 b (rs_done ++ rs_init) rc rs_todo
      (hassoc1 ▸ hsort) (hassoc1 ▸ hcols) (fun p hp => hbd p (hassoc1 ▸ hp)) u' (hassoc2 ▸ hinv)
    have ih' := ih rs_done (rc :: rs_todo) (u'.erase rc.2) (hassoc1 ▸ hsort) (hassoc1 ▸ hcols)
      (fun p hp => hbd p (hassoc1 ▸ hp)) hdel_step.1
    have hdel_eq : q251 u' (rs_init ++ [rc]) = q251 (u'.erase rc.2) rs_init := by
      simp [q251, List.reverse_append]
    rw [hdel_eq]
    constructor
    · simpa [List.append_assoc] using ih'.1
    · simp only [q250, List.foldl_append, List.foldl_cons, List.foldl_nil]
      change q245 b (q250 b (q251 (u'.erase rc.2) rs_init) rs_init) rc = u'
      rw [ih'.2, hdel_step.2]

noncomputable def q254 {n : ℕ} (u : List (Fin n)) (hlen : u.length = n) (hnd : u.Nodup) :
    Equiv.Perm (Fin n) :=
  Equiv.ofBijective (fun i : Fin n => u[i.val]'(by omega))
    (Finite.injective_iff_bijective.mp fun _ _ hij =>
      Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hij))

lemma q255 {n : ℕ} (u : List (Fin n)) (hlen : u.length = n) (hnd : u.Nodup) :
    (List.finRange n).map (q254 u hlen hnd) = u := by
  apply List.ext_getElem (by simp [hlen])
  intro i hi1 hi2
  simp [q254, List.getElem_map]

lemma q256 {n : ℕ} {u₁ u₂ : List (Fin n)} (h1 : u₁.length = n) (hn1 : u₁.Nodup)
    (h2 : u₂.length = n) (hn2 : u₂.Nodup) (heq : u₁ = u₂) :
    q254 u₁ h1 hn1 = q254 u₂ h2 hn2 := by
  subst heq; rfl

lemma q257 {n : ℕ} (w : Equiv.Perm (Fin n)) :
    q254 ((List.finRange n).map w) (by simp) ((List.nodup_finRange n).map w.injective) = w := by
  ext i
  simp [q254]

lemma q258 {n : ℕ} (b : Fin n → Fin n) (hb : Monotone b) (hle : ∀ j, b j ≤ j)
    (R : Finset (Fin n × Fin n)) (hR : R ∈ q228 b) :
    (Finset.univ.filter fun wa : Equiv.Perm (Fin n) × Finset (Fin n) =>
      wa.2 ⊆ q169 (q221 (b ∘ wa.1) (q217 hb hle wa.1)) ∧
        q234 b hb hle wa.1 wa.2 = R).card =
      Fintype.card (q231 R) := by
  have hRook : q227 b R := (Finset.mem_filter.mp hR).2
  let rows := R.image Prod.fst
  let cols := R.image Prod.snd
  have hr_unique : ∀ r ∈ rows, ∃! c, (r, c) ∈ R := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨⟨r', c'⟩, hmem, rfl⟩
    refine ⟨c', hmem, fun c hc => ?_⟩
    by_contra hne
    exact (hRook.2 _ hc _ hmem (by simp [hne])).1 rfl
  have hc_unique : ∀ c ∈ cols, ∃! r, (r, c) ∈ R := by
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨⟨r', c'⟩, hmem, rfl⟩
    refine ⟨r', hmem, fun r hr => ?_⟩
    by_contra hne
    exact (hRook.2 _ hr _ hmem (by simp [hne])).2 rfl
  let rowCol : Fin n → Fin n := fun r =>
    if hr : r ∈ rows then Classical.choose (hr_unique r hr).exists else ⟨0, r.pos⟩
  have hrowCol_mem : ∀ r ∈ rows, (r, rowCol r) ∈ R := by
    intro r hr
    simpa [rowCol, dif_pos hr] using Classical.choose_spec (hr_unique r hr).exists
  let rs : List (Fin n × Fin n) := (rows.sort (· ≤ ·)).map fun r => (r, rowCol r)
  have hrs_mem : ∀ p ∈ rs, p ∈ R := by
    intro p hp
    rcases List.mem_map.mp hp with ⟨r, hr, rfl⟩
    exact hrowCol_mem r ((rows.mem_sort (· ≤ ·)).mp hr)
  have hrs_toFinset : rs.toFinset = R := by
    ext ⟨r, c⟩
    simp only [rs, List.mem_toFinset, List.mem_map, rows.mem_sort (· ≤ ·)]
    constructor
    · rintro ⟨r', hr', heq⟩
      have heq1 := congr_arg Prod.fst heq
      have heq2 := congr_arg Prod.snd heq
      subst heq1 heq2
      exact hrowCol_mem r' hr'
    · intro hrc
      have hr : r ∈ rows := Finset.mem_image.mpr ⟨(r, c), hrc, rfl⟩
      refine ⟨r, hr, Prod.ext rfl ((hr_unique r hr).unique (hrowCol_mem r hr) hrc)⟩
  have hrs_sort : rs.Pairwise fun p q => p.1 < q.1 := by
    dsimp only [rs]
    rw [List.pairwise_map]
    exact rows.sortedLT_sort.pairwise
  have hrs_cols_nd : (rs.map Prod.snd).Nodup := by
    dsimp only [rs]
    rw [List.map_map]
    refine List.Nodup.map_on ?_ (rows.sortedLT_sort.pairwise.imp ne_of_lt)
    intro r₁ hr₁ r₂ hr₂ heq
    have h1 := hrowCol_mem r₁ ((rows.mem_sort (· ≤ ·)).mp hr₁)
    have h2 := hrowCol_mem r₂ ((rows.mem_sort (· ≤ ·)).mp hr₂)
    change rowCol r₁ = rowCol r₂ at heq
    rw [heq] at h1
    by_contra hne
    exact (hRook.2 _ h1 _ h2 (by simp [hne])).2 rfl
  have hrs_cols_set : (rs.map Prod.snd).toFinset = cols := by
    ext c
    simp only [List.mem_toFinset, List.mem_map, Prod.exists, exists_eq_right]
    constructor
    · rintro ⟨r, hr⟩
      exact Finset.mem_image.mpr ⟨(r, c), hrs_mem _ hr, rfl⟩
    · intro hc
      rcases Finset.mem_image.mp hc with ⟨⟨r, c'⟩, hrc, rfl⟩
      exact ⟨r, List.mem_toFinset.mp (hrs_toFinset.symm ▸ hrc)⟩
  have hrs_bd : ∀ p ∈ rs, p.1 < b p.2 := by
    intro p hp
    have hbd := hRook.1 (hrs_mem p hp)
    rw [q226, Finset.mem_filter] at hbd
    exact hbd.2
  have hbc : ∀ r : Fin n, r.val + 1 ≤ (Finset.univ.filter fun c : Fin n => b c ≤ r).card :=
    q216 (q217 hb hle 1)
  let Gset := Finset.univ.filter fun wa : Equiv.Perm (Fin n) × Finset (Fin n) =>
    wa.2 ⊆ q169 (q221 (b ∘ wa.1) (q217 hb hle wa.1)) ∧
      q234 b hb hle wa.1 wa.2 = R
  rw [← Fintype.card_coe Gset]
  refine Fintype.card_congr ?_
  have hStage_of_Gset : ∀ wa ∈ Gset, q246 b rs [] ((List.finRange n).map wa.1) := by
    rintro ⟨w, A⟩ hwa
    have hwA := (Finset.mem_filter.mp hwa).2
    dsimp only at hwA
    refine ⟨(List.nodup_finRange n).map w.injective, ?_, ?_⟩
    · ext x
      simp [w.surjective x]
    · intro rc hrc
      have hrcR : rc ∈ q234 b hb hle w A := hwA.2.symm ▸ hrs_mem rc hrc
      rcases Finset.mem_image.mp hrcR with ⟨i, hiA, hi_eq⟩
      have hi_des := (Finset.mem_filter.mp (hwA.1 hiA)).2
      rcases hi_des with ⟨hi1, hlt⟩
      have hrc1 : rc.1 = q221 (b ∘ w) (q217 hb hle w) ⟨i.val + 1, hi1⟩ :=
        (congr_arg Prod.fst hi_eq).symm.trans (by rw [dif_pos hi1])
      have hrc2 : rc.2 = w i := (congr_arg Prod.snd hi_eq).symm
      have hdrop : (List.finRange n).drop i.val = i :: ⟨i.val + 1, hi1⟩ :: (List.finRange n).drop (i.val + 2) := by
        have h1 : (List.finRange n).drop i.val = i :: (List.finRange n).drop (i.val + 1) := by
          rw [← List.cons_getElem_drop_succ (h := by simp [i.isLt])]; simp
        have h2 : (List.finRange n).drop (i.val + 1) = ⟨i.val + 1, hi1⟩ :: (List.finRange n).drop (i.val + 2) := by
          rw [← List.cons_getElem_drop_succ (h := by simp [hi1])]; simp
        rw [h1, h2]
      have hsplit : (List.finRange n).map w =
          ((List.finRange n).take i.val).map w ++ w i :: w ⟨i.val + 1, hi1⟩ ::
            ((List.finRange n).drop (i.val + 2)).map w := by
        conv_lhs => rw [← List.take_append_drop i.val (List.finRange n), hdrop]
        simp [List.map_append]
      refine ⟨((List.finRange n).take i.val).map w, ((List.finRange n).drop (i.val + 2)).map w,
        w ⟨i.val + 1, hi1⟩, hrc2 ▸ hsplit, ?_, ?_⟩
      · have hoc := q224 b hb hle w ⟨i.val + 1, hi1⟩
        change (q221 (b ∘ w) (q217 hb hle w) ⟨i.val + 1, hi1⟩ : ℕ) =
          q244 b ((List.finRange n).map w) (w ⟨i.val + 1, hi1⟩) at hoc
        rw [hrc1, Fin.ext_iff] at *
        exact hoc.symm
      · have hoc0 := q224 b hb hle w i
        change (q221 (b ∘ w) (q217 hb hle w) i : ℕ) =
          q244 b ((List.finRange n).map w) (w i) at hoc0
        dsimp only
        rw [hrc2, ← hoc0, hrc1]
        exact Fin.lt_def.mp hlt
  have hStage_len : ∀ u : List (Fin n), q246 b rs [] u → u.length = n := by
    intro u ⟨hu_nd, hu_fin, _⟩
    have hu_full : u.toFinset = Finset.univ := by simpa using hu_fin
    rw [← List.toFinset_card_of_nodup hu_nd, hu_full, Finset.card_univ, Fintype.card_fin]
  have hStage_to_Gset : ∀ (u : List (Fin n)) (hu : q246 b rs [] u),
      let w := q254 u (hStage_len u hu) hu.1
      let A := cols.image (w.symm : Fin n → Fin n)
      A ⊆ q169 (q221 (b ∘ w) (q217 hb hle w)) ∧
        q234 b hb hle w A = R := by
    intro u hu
    rcases hu with ⟨hu_nd, hu_fin, hu_done⟩
    have hlen : u.length = n := hStage_len u ⟨hu_nd, hu_fin, hu_done⟩
    set w := q254 u hlen hu_nd
    set A := cols.image (w.symm : Fin n → Fin n)
    have hu_map : (List.finRange n).map w = u := q255 u hlen hu_nd
    have hstep_rc : ∀ {r' c' : Fin n} (p s : List (Fin n)) (d : Fin n),
        u = p ++ c' :: d :: s → q244 b u d = (r' : ℕ) →
        ∃ (hi1 : (w.symm c' : ℕ) + 1 < n),
          (w.symm c' : ℕ) = p.length ∧
          w ⟨(w.symm c' : ℕ) + 1, hi1⟩ = d ∧
          (q221 (b ∘ w) (q217 hb hle w) ⟨(w.symm c' : ℕ) + 1, hi1⟩ : ℕ) =
            (r' : ℕ) := by
      intro r' c' p s d hu_eq hd_spot
      have hp_lt_u : p.length < u.length := by rw [hu_eq]; simp
      have hp1_lt_u : p.length + 1 < u.length := by rw [hu_eq]; simp
      have hp_lt_n : p.length < n := lt_of_lt_of_eq hp_lt_u hlen
      have hp1_lt_n : p.length + 1 < n := lt_of_lt_of_eq hp1_lt_u hlen
      have hget0 : u[p.length]'hp_lt_u = c' := by simp [hu_eq]
      have hget_w0 : w ⟨p.length, hp_lt_n⟩ = c' := by
        simpa [w, q254] using hget0
      have hinv : w.symm c' = ⟨p.length, hp_lt_n⟩ := by
        rw [← hget_w0]; exact Equiv.symm_apply_apply w _
      have hi_len : (w.symm c' : ℕ) = p.length := congr_arg Fin.val hinv
      have hi1 : (w.symm c' : ℕ) + 1 < n := by omega
      have hidx : (⟨(w.symm c' : ℕ) + 1, hi1⟩ : Fin n) = ⟨p.length + 1, hp1_lt_n⟩ :=
        Fin.ext (by simp [hi_len])
      have hget1 : u[p.length + 1]'hp1_lt_u = d := by simp [hu_eq]
      have hd_val : w ⟨(w.symm c' : ℕ) + 1, hi1⟩ = d := by
        rw [hidx]
        simpa [w, q254] using hget1
      have hoc1 := q224 b hb hle w ⟨(w.symm c' : ℕ) + 1, hi1⟩
      change (q221 (b ∘ w) _ ⟨(w.symm c' : ℕ) + 1, hi1⟩ : ℕ) =
        q244 b ((List.finRange n).map w) _ at hoc1
      rw [hu_map, hd_val, hd_spot] at hoc1
      exact ⟨hi1, hi_len, hd_val, hoc1⟩
    have hdes : A ⊆ q169 (q221 (b ∘ w) (q217 hb hle w)) := by
      intro i hi
      rcases Finset.mem_image.mp hi with ⟨c, hc, rfl⟩
      have hc' : c ∈ cols := hc
      rcases Finset.mem_image.mp hc' with ⟨⟨r, c'⟩, hrc, rfl⟩
      have hrc_rs : (r, c') ∈ rs := List.mem_toFinset.mp (hrs_toFinset.symm ▸ hrc)
      obtain ⟨p, s, d, hu_eq, hd_spot, hc_spot⟩ := hu_done (r, c') hrc_rs
      obtain ⟨hi1, _, _, hoc1⟩ := hstep_rc p s d hu_eq hd_spot
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi1, ?_⟩
      have hoc0 := q224 b hb hle w (w.symm c')
      change (q221 (b ∘ w) _ (w.symm c') : ℕ) = q244 b ((List.finRange n).map w) _ at hoc0
      rw [hu_map, w.apply_symm_apply] at hoc0
      rw [Fin.lt_def, hoc1, hoc0]
      exact hc_spot
    refine ⟨hdes, ?_⟩
    ext ⟨r, c⟩
    constructor
    · intro hmem
      rcases Finset.mem_image.mp hmem with ⟨i, hiA, hi_eq⟩
      have hi_des := (Finset.mem_filter.mp (hdes hiA)).2
      rcases Finset.mem_image.mp hiA with ⟨c₀, hc₀, rfl⟩
      have heq2 : c = c₀ := by
        have h2 := congr_arg Prod.snd hi_eq
        change w (w.symm c₀) = c at h2
        rw [w.apply_symm_apply] at h2
        exact h2.symm
      subst heq2
      rcases Finset.mem_image.mp hc₀ with ⟨⟨r₀, c₀'⟩, hrc₀, rfl⟩
      have hrc₀_rs : (r₀, c₀') ∈ rs := List.mem_toFinset.mp (hrs_toFinset.symm ▸ hrc₀)
      obtain ⟨p, s, d, hu_eq, hd_spot, _⟩ := hu_done (r₀, c₀') hrc₀_rs
      obtain ⟨_, _, _, hoc1⟩ := hstep_rc p s d hu_eq hd_spot
      have hr_eq : r = r₀ := by
        have h1 := congr_arg Prod.fst hi_eq
        dsimp only at h1
        rw [dif_pos hi_des.1] at h1
        exact Fin.ext ((congr_arg Fin.val h1).symm.trans hoc1)
      subst hr_eq
      exact hrc₀
    · intro hrc
      have hc_cols : c ∈ cols := Finset.mem_image.mpr ⟨(r, c), hrc, rfl⟩
      have hiA : w.symm c ∈ A := Finset.mem_image.mpr ⟨c, hc_cols, rfl⟩
      have hi_des := (Finset.mem_filter.mp (hdes hiA)).2
      refine Finset.mem_image.mpr ⟨w.symm c, hiA, Prod.ext ?_ ?_⟩
      · have hrc_rs : (r, c) ∈ rs := List.mem_toFinset.mp (hrs_toFinset.symm ▸ hrc)
        obtain ⟨p, s, d, hu_eq, hd_spot, _⟩ := hu_done (r, c) hrc_rs
        obtain ⟨_, _, _, hoc1⟩ := hstep_rc p s d hu_eq hd_spot
        rw [dif_pos hi_des.1]
        exact Fin.ext hoc1
      · exact w.apply_symm_apply c
  refine
    { toFun := fun ⟨⟨w, A⟩, hwa⟩ => ?_
      invFun := fun f => ?_
      left_inv := ?_
      right_inv := ?_ }
  · have hst := hStage_of_Gset (w, A) hwa
    have hdel := q253 b rs [] [] ((List.finRange n).map w)
      (by simpa using hrs_sort) (by simpa using hrs_cols_nd) (by simpa using hrs_bd) (by simpa using hst)
    set u₀ := q251 ((List.finRange n).map w) rs
    have hu₀_nd : u₀.Nodup := hdel.1.1
    have hu₀_fin : u₀.toFinset = q230 R := by
      rw [hdel.1.2.1, List.append_nil, hrs_cols_set, q230]
    have hu₀_len : u₀.length = (q230 R).card := by
      rw [← List.toFinset_card_of_nodup hu₀_nd, hu₀_fin]
    refine ⟨fun k => u₀[k.val]'(by omega),
      fun i j hij => Fin.ext ((List.Nodup.getElem_inj_iff hu₀_nd).mp hij), ?_⟩
    ext c
    have hc_mem : c ∈ q230 R ↔ c ∈ u₀ := by rw [← hu₀_fin, List.mem_toFinset]
    rw [hc_mem]
    simp only [Finset.mem_image, Finset.mem_univ, true_and, List.mem_iff_getElem]
    constructor
    · rintro ⟨k, rfl⟩; exact ⟨k.val, by omega, rfl⟩
    · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, by omega⟩, rfl⟩
  · -- invFun from `f : q231 R`
    let u₀ := List.ofFn f.1
    have hu₀_nd : u₀.Nodup := List.nodup_ofFn.mpr f.2.1
    have hu₀_fin : u₀.toFinset = Finset.univ \ (rs.map Prod.snd).toFinset := by
      rw [hrs_cols_set]
      change u₀.toFinset = q230 R
      rw [← f.2.2]
      ext c
      simp [u₀]
    have hst0 : q246 b [] rs u₀ := ⟨hu₀_nd, hu₀_fin, fun _ h => by simp at h⟩
    have hins := q252 b hbc rs [] u₀ (by simpa using hrs_sort)
      (by simpa using hrs_cols_nd) (by simpa using hrs_bd) hst0
    have hst' : q246 b rs [] (q250 b u₀ rs) := by simpa using hins.1
    have hprop := hStage_to_Gset (q250 b u₀ rs) hst'
    let w := q254 (q250 b u₀ rs) (hStage_len _ hst') hst'.1
    exact ⟨(w, cols.image (w.symm : Fin n → Fin n)),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hprop.1, hprop.2⟩⟩
  · -- left_inv
    rintro ⟨⟨w, A⟩, hwa⟩
    have hwA := (Finset.mem_filter.mp hwa).2
    have hst := hStage_of_Gset (w, A) hwa
    have hdel := q253 b rs [] [] ((List.finRange n).map w)
      (by simpa using hrs_sort) (by simpa using hrs_cols_nd) (by simpa using hrs_bd) (by simpa using hst)
    set u₀ := q251 ((List.finRange n).map w) rs
    have hu₀_len : u₀.length = (q230 R).card := by
      rw [← List.toFinset_card_of_nodup hdel.1.1, hdel.1.2.1, List.append_nil, hrs_cols_set, q230]
    have hofFn : List.ofFn (fun k : Fin (q230 R).card => u₀[k.val]'(by omega)) = u₀ := by
      apply List.ext_getElem (by simp [hu₀_len])
      intro i hi1 hi2
      simp
    have hw_eq : ∀ hlen hnd, q254 (q250 b (List.ofFn fun k : Fin (q230 R).card => u₀[k.val]'(by omega)) rs) hlen hnd = w := by
      intro hlen hnd
      exact (q256 hlen hnd (by simp) ((List.nodup_finRange n).map w.injective)
        (by rw [hofFn, hdel.2])).trans (q257 w)
    apply Subtype.ext
    have hA_eq : cols.image (w.symm : Fin n → Fin n) = A := by
      have hcols' : cols = A.image w := by
        dsimp only [cols]
        rw [← hwA.2, q234, Finset.image_image]
        rfl
      rw [hcols', Finset.image_image]
      ext i; simp
    dsimp only
    rw [hw_eq _ _]
    exact Prod.ext rfl hA_eq
  · -- right_inv
    intro f
    let u₀ := List.ofFn f.1
    have hu₀_nd : u₀.Nodup := List.nodup_ofFn.mpr f.2.1
    have hu₀_fin : u₀.toFinset = Finset.univ \ (rs.map Prod.snd).toFinset := by
      rw [hrs_cols_set]; change u₀.toFinset = q230 R; rw [← f.2.2]; ext c; simp [u₀]
    have hst0 : q246 b [] rs u₀ := ⟨hu₀_nd, hu₀_fin, fun _ h => by simp at h⟩
    have hins := q252 b hbc rs [] u₀ (by simpa using hrs_sort)
      (by simpa using hrs_cols_nd) (by simpa using hrs_bd) hst0
    have hst' : q246 b rs [] (q250 b u₀ rs) := by simpa using hins.1
    have hdel_eq : q251 ((List.finRange n).map
        (q254 (q250 b u₀ rs) (hStage_len _ hst') hst'.1)) rs = u₀ := by
      rw [q255, hins.2]
    apply Subtype.ext
    funext k
    have hget_congr : ∀ {l₁ l₂ : List (Fin n)} (heq : l₁ = l₂)
        {h1 : k.val < l₁.length} (h2 : k.val < l₂.length),
        l₁[k.val]'h1 = l₂[k.val]'h2 := fun heq _ _ => by subst heq; rfl
    exact (hget_congr hdel_eq (by simp [u₀])).trans (by simp [u₀])

lemma q259 {n : ℕ} (b : Fin n → Fin n) (hb : Monotone b) (hle : ∀ j, b j ≤ j) :
    ∑ w : Equiv.Perm (Fin n), (Polynomial.X : Polynomial ℤ) ^
        permDes (q221 (b ∘ w) (q217 hb hle w)) =
      ∑ R ∈ q228 b, (Polynomial.X - 1) ^ R.card * Polynomial.C (Fintype.card (q231 R) : ℤ) := by
  have h1 : ∀ w : Equiv.Perm (Fin n),
      (Polynomial.X : Polynomial ℤ) ^ permDes (q221 (b ∘ w) (q217 hb hle w)) =
        ∑ A ∈ (q169 (q221 (b ∘ w) (q217 hb hle w))).powerset, (Polynomial.X - 1) ^ A.card :=
    fun w => q225 (q169 (q221 (b ∘ w) (q217 hb hle w)))
  simp_rw [h1]
  let S := Finset.univ.filter fun wa : Equiv.Perm (Fin n) × Finset (Fin n) =>
    wa.2 ⊆ q169 (q221 (b ∘ wa.1) (q217 hb hle wa.1))
  have hS : (∑ w : Equiv.Perm (Fin n), ∑ A ∈ (q169 (q221 (b ∘ w) (q217 hb hle w))).powerset,
        (Polynomial.X - 1 : Polynomial ℤ) ^ A.card) =
      ∑ wa ∈ S, (Polynomial.X - 1 : Polynomial ℤ) ^ wa.2.card := by
    have hsig := Finset.sum_sigma' (Finset.univ : Finset (Equiv.Perm (Fin n)))
      (fun w => (q169 (q221 (b ∘ w) (q217 hb hle w))).powerset)
      (fun _ A => (Polynomial.X - 1 : Polynomial ℤ) ^ A.card)
    rw [hsig]
    refine Finset.sum_bij (fun p _ => (p.1, p.2))
      (fun p hp => by
        rcases Finset.mem_sigma.mp hp with ⟨_, hp2⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_powerset.mp hp2⟩)
      (fun p₁ _ p₂ _ h => by cases p₁; cases p₂; cases h; rfl)
      (fun wa hwa => ⟨⟨wa.1, wa.2⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
        Finset.mem_powerset.mpr (Finset.mem_filter.mp hwa).2⟩, rfl⟩)
      (fun _ _ => rfl)
  rw [hS]
  have hmap : ∀ wa ∈ S, q234 b hb hle wa.1 wa.2 ∈ q228 b := by
    intro ⟨w, A⟩ hwa
    exact (q236 b hb hle w (Finset.mem_filter.mp hwa).2).1
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  refine Finset.sum_congr rfl fun R hR => ?_
  have hcard_eq : ∀ wa ∈ S.filter (fun wa => q234 b hb hle wa.1 wa.2 = R),
      (Polynomial.X - 1 : Polynomial ℤ) ^ wa.2.card = (Polynomial.X - 1 : Polynomial ℤ) ^ R.card := by
    intro ⟨w, A⟩ hwa
    have hwA := Finset.mem_filter.mp hwa
    have hA_mem : A ⊆ q169 (q221 (b ∘ w) (q217 hb hle w)) :=
      (Finset.mem_filter.mp hwA.1).2
    rw [← hwA.2, (q236 b hb hle w hA_mem).2]
  rw [Finset.sum_congr rfl hcard_eq, Finset.sum_const, nsmul_eq_mul, mul_comm, ← Polynomial.C_eq_natCast]
  congr 1
  have hfilter : S.filter (fun wa => q234 b hb hle wa.1 wa.2 = R) =
      Finset.univ.filter fun wa : Equiv.Perm (Fin n) × Finset (Fin n) =>
        wa.2 ⊆ q169 (q221 (b ∘ wa.1) (q217 hb hle wa.1)) ∧
          q234 b hb hle wa.1 wa.2 = R := by
    ext wa; simp [S]
  rw [hfilter, q258 b hb hle R hR]

theorem q260 {n : ℕ} (b : Fin n → Fin n) (hb : Monotone b) (hle : ∀ j, b j ≤ j) :
    ∑ w : Equiv.Perm (Fin n), (Polynomial.X : Polynomial ℤ) ^ pfExced (b ∘ w) =
      ∑ w : Equiv.Perm (Fin n), (Polynomial.X : Polynomial ℤ) ^
        permDes (q221 (b ∘ w) (q217 hb hle w)) :=
  (q233 b).trans (q259 b hb hle).symm

noncomputable def q261 {n : ℕ} (π : Fin n → Fin n) : Fin n → Fin n :=
  π ∘ Tuple.sort π

lemma q262 {n : ℕ} (π : Fin n → Fin n) : Monotone (q261 π) :=
  Tuple.monotone_sort π

lemma q263 {n : ℕ} {b : Fin n → Fin n} (hb : Monotone b)
    (w : Equiv.Perm (Fin n)) : q261 (b ∘ w) = b := by
  dsimp only [q261]
  rw [Tuple.comp_perm_comp_sort_eq_comp_sort]
  rw [Tuple.sort_eq_refl_iff_monotone.mpr hb]
  rfl

lemma q264 {n : ℕ} (b : Fin n → Fin n) (w : Equiv.Perm (Fin n)) :
    pfCosum (b ∘ w) = pfCosum b := by
  dsimp only [pfCosum]
  congr 1
  exact Equiv.sum_comp w (fun i => ((b i : ℕ) + 1))

lemma q265 {n : ℕ} {π : Fin n → Fin n} (hπ : IsParkingFunction π) :
    ∀ j : Fin n, q261 π j ≤ j := by
  rcases hπ with ⟨σ, hmono, hle⟩
  have hcomp := Tuple.comp_sort_eq_comp_iff_monotone.mpr hmono
  intro j
  have hj := hle j
  change (π ∘ σ) j ≤ j at hj
  rwa [hcomp] at hj

theorem q266 (n : ℕ) (q : ℤ) :
    tildeTreeInvEnum n q =
      ∑ π : Fin n → Fin n,
        if h : IsParkingFunction π then
          Polynomial.C (q ^ pfCosum π) * Polynomial.X ^ permDes (q221 π h)
        else 0 := by
  let PF := (Finset.univ : Finset (Fin n → Fin n)).filter IsParkingFunction
  let Contents := (Finset.univ : Finset (Fin n → Fin n)).filter fun b => Monotone b ∧ ∀ j, b j ≤ j
  have hmaps : ∀ π ∈ PF, q261 π ∈ Contents := by
    intro π hπ
    have hπ' := (Finset.mem_filter.mp hπ).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, q262 π, q265 hπ'⟩
  have hR_eq : (∑ π : Fin n → Fin n, if h : IsParkingFunction π then
        Polynomial.C (q ^ pfCosum π) * Polynomial.X ^ permDes (q221 π h) else 0) =
      ∑ π ∈ PF, if h : IsParkingFunction π then
        Polynomial.C (q ^ pfCosum π) * Polynomial.X ^ permDes (q221 π h) else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun π _ => ?_
    by_cases h : IsParkingFunction π
    · simp [h]
    · simp [h]
  rw [tildeTreeInvEnum, hR_eq]
  rw [← Finset.sum_fiberwise_of_maps_to (s := PF) (t := Contents) hmaps
    (fun π => Polynomial.C (q ^ pfCosum π) * Polynomial.X ^ pfExced π)]
  rw [← Finset.sum_fiberwise_of_maps_to (s := PF) (t := Contents) hmaps
    (fun π => if h : IsParkingFunction π then
      Polynomial.C (q ^ pfCosum π) * Polynomial.X ^ permDes (q221 π h) else 0)]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hb_prop := (Finset.mem_filter.mp hb).2
  let Stab : Finset (Equiv.Perm (Fin n)) :=
    (Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun τ : Equiv.Perm (Fin n) => b ∘ ⇑τ = b
  have hstab_pos : 0 < Stab.card :=
    Finset.card_pos.mpr ⟨(1 : Equiv.Perm (Fin n)), Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by ext i; rfl⟩⟩
  have hfib_sum : ∀ f : (Fin n → Fin n) → Polynomial ℤ,
      (Stab.card : ℤ) • (∑ π ∈ PF.filter (fun π => q261 π = b), f π) =
        ∑ w : Equiv.Perm (Fin n), f (b ∘ w) := by
    intro f
    have hmaps_w : ∀ w ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
        b ∘ w ∈ PF.filter (fun π => q261 π = b) := by
      intro w _
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        q217 hb_prop.1 hb_prop.2 w⟩, q263 hb_prop.1 w⟩
    have hconst : ∀ π ∈ PF.filter (fun π => q261 π = b),
        (Finset.univ.filter fun w : Equiv.Perm (Fin n) => b ∘ ⇑w = π).card = Stab.card := by
      intro π hπ
      have hπ_eq : q261 π = b := (Finset.mem_filter.mp hπ).2
      let w₀ := (Tuple.sort π)⁻¹
      have hw₀ : b ∘ ⇑w₀ = π := by
        rw [← hπ_eq]
        ext i; simp [q261, w₀]
      rw [← Fintype.card_coe, ← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun ⟨w, hw⟩ => ⟨w * w₀⁻¹, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have hbw : b ∘ ⇑w = π := (Finset.mem_filter.mp hw).2
            funext i
            have h2 := congrFun hbw (w₀⁻¹ i)
            have h3 := congrFun hw₀ (w₀⁻¹ i)
            change b ((w * w₀⁻¹) i) = b i
            rw [Equiv.Perm.mul_apply]
            change b (w (w₀⁻¹ i)) = π (w₀⁻¹ i) at h2
            change b (w₀ (w₀⁻¹ i)) = π (w₀⁻¹ i) at h3
            rw [h2, ← h3]; simp⟩⟩
          invFun := fun ⟨τ, hτ⟩ => ⟨τ * w₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have hbτ : b ∘ ⇑τ = b := (Finset.mem_filter.mp hτ).2
            funext i
            change b ((τ * w₀) i) = π i
            rw [Equiv.Perm.mul_apply, ← hw₀]
            exact congrFun hbτ (w₀ i)⟩⟩
          left_inv := fun ⟨w, _⟩ => Subtype.ext (by simp)
          right_inv := fun ⟨τ, _⟩ => Subtype.ext (by simp) }
    rw [← Finset.sum_fiberwise_of_maps_to hmaps_w (fun w => f (b ∘ w))]
    have hfib_eq : ∀ π ∈ PF.filter (fun π => q261 π = b),
        (∑ w ∈ Finset.univ.filter (fun w : Equiv.Perm (Fin n) => b ∘ ⇑w = π), f (b ∘ w)) =
          Stab.card • f π := by
      intro π hπ
      rw [Finset.sum_congr rfl fun w hw => congrArg f (Finset.mem_filter.mp hw).2]
      rw [Finset.sum_const, hconst π hπ]
    rw [Finset.sum_congr rfl hfib_eq, ← Finset.smul_sum]
    simp [zsmul_eq_mul, nsmul_eq_mul]
  have hsum1 := hfib_sum (fun π => Polynomial.C (q ^ pfCosum π) * Polynomial.X ^ pfExced π)
  have hsum2 := hfib_sum (fun π => if h : IsParkingFunction π then
    Polynomial.C (q ^ pfCosum π) * Polynomial.X ^ permDes (q221 π h) else 0)
  have heq_w : (∑ w : Equiv.Perm (Fin n), Polynomial.C (q ^ pfCosum (b ∘ w)) * Polynomial.X ^ pfExced (b ∘ w)) =
      ∑ w : Equiv.Perm (Fin n),
        if h : IsParkingFunction (b ∘ w) then
          Polynomial.C (q ^ pfCosum (b ∘ w)) * Polynomial.X ^ permDes (q221 (b ∘ w) h)
        else 0 := by
    simp_rw [q264]
    have hrhs : (∑ w : Equiv.Perm (Fin n), if h : IsParkingFunction (b ∘ w) then
          Polynomial.C (q ^ pfCosum b) * Polynomial.X ^ permDes (q221 (b ∘ w) h) else 0) =
        Polynomial.C (q ^ pfCosum b) * ∑ w : Equiv.Perm (Fin n),
          Polynomial.X ^ permDes (q221 (b ∘ w) (q217 hb_prop.1 hb_prop.2 w)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [dif_pos (q217 hb_prop.1 hb_prop.2 w)]
    rw [hrhs, ← Finset.mul_sum, q260 b hb_prop.1 hb_prop.2]
  have hcast : ((Stab.card : ℤ) : Polynomial ℤ) ≠ 0 := by
    rw [← Polynomial.C_eq_intCast]
    exact Polynomial.C_ne_zero.mpr (Int.natCast_ne_zero.mpr hstab_pos.ne')
  have hmul : ((Stab.card : ℤ) : Polynomial ℤ) *
        (∑ π ∈ PF.filter (fun π => q261 π = b), Polynomial.C (q ^ pfCosum π) * Polynomial.X ^ pfExced π) =
      ((Stab.card : ℤ) : Polynomial ℤ) *
        (∑ π ∈ PF.filter (fun π => q261 π = b), if h : IsParkingFunction π then
          Polynomial.C (q ^ pfCosum π) * Polynomial.X ^ permDes (q221 π h) else 0) := by
    simpa [zsmul_eq_mul] using hsum1.trans (heq_w.trans hsum2.symm)
  exact mul_left_cancel₀ hcast hmul

end CorHopkins

section TelescopingJacobi

def q267 : List ℕ → Prop
  | [] => True
  | x :: xs =>
    ∃ (p : Fin (x :: xs).length),
      (∀ a ∈ (x :: xs).take p.val, (x :: xs)[p.val] < a) ∧
      (∀ a ∈ (x :: xs).drop (p.val + 1), (x :: xs)[p.val] < a) ∧
      Even p.val ∧
      q267 ((x :: xs).take p.val) ∧
      q267 ((x :: xs).drop (p.val + 1))
termination_by l => l.length
decreasing_by
  all_goals (have hp := p.isLt; simp at hp ⊢; try omega)

def q268 {n : ℕ} (γ : Equiv.Perm (Fin n)) : Prop :=
  q267 ((List.finRange n).map fun i => (γ i : ℕ))

lemma q269 {n : ℕ} (pref : Fin n → ℕ) (k : ℕ) (hk : k ≤ n) :
    (q202 pref ∅ (fun _ => n) ((List.finRange n).take k)).2 =
      (Finset.univ.filter fun j : Fin n => j.val < k).image
        (q202 pref ∅ (fun _ => n) (List.finRange n)).1 := by
  let u := (List.finRange n).take k
  let v := (List.finRange n).drop k
  have hu_nd : u.Nodup := (List.nodup_finRange n).sublist (List.take_sublist _ _)
  have huv_eq : u ++ v = List.finRange n := List.take_append_drop k (List.finRange n)
  have hdisj : ∀ j ∈ u, j ∉ v := by
    intro j hj hv
    have hnd := List.nodup_finRange n
    rw [← huv_eq, List.nodup_append] at hnd
    exact hnd.2.2 j hj j hv rfl
  rw [q206 pref ∅ (fun _ => n) u hu_nd, Finset.empty_union]
  ext y
  simp only [Finset.mem_image, List.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  have hmem_u : ∀ j : Fin n, j ∈ u ↔ j.val < k := by
    intro j
    rw [List.mem_iff_getElem]
    have hlen : u.length = k := by simp [u, hk]
    constructor
    · rintro ⟨m, hm, hmj⟩
      have hmk : m < k := lt_of_lt_of_eq hm hlen
      have hmn : m < n := lt_of_lt_of_le hmk hk
      have hget : u[m]'hm = ⟨m, hmn⟩ := Fin.ext (by simp [u])
      rw [hget] at hmj
      subst hmj
      exact hmk
    · intro hjk
      refine ⟨j.val, by simp [u, hk, hjk], Fin.ext (by simp [u])⟩
  have hspot : ∀ j ∈ u, (q202 pref ∅ (fun _ => n) u).1 j =
      (q202 pref ∅ (fun _ => n) (List.finRange n)).1 j := by
    intro j hj
    conv_rhs => rw [← huv_eq, q203]
    exact (q205 pref _ _ v (hdisj j hj)).symm
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, (hmem_u j).mp hj, (hspot j hj).symm⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, (hmem_u j).mpr hj, hspot j ((hmem_u j).mpr hj)⟩

noncomputable def q270 {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) : Finset ℕ :=
  (Finset.range (σ i : ℕ)).filter fun r => ∀ j : Fin n, j < i → (σ j : ℕ) ≠ r

noncomputable def q271 {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) : ℕ :=
  if h : (q270 σ i).Nonempty then (q270 σ i).max' h + 1 else 0

lemma q272 {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) : q271 σ i ≤ (σ i : ℕ) := by
  dsimp only [q271]
  split_ifs with h
  · have hm := Finset.max'_mem (q270 σ i) h
    dsimp only [q270] at hm
    rw [Finset.mem_filter, Finset.mem_range] at hm
    exact hm.1
  · exact Nat.zero_le _

lemma q273 {n : ℕ} {π : Fin n → Fin n} (σ : Equiv.Perm (Fin n))
    (hle : ∀ i : Fin n, (π i : ℕ) ≤ (σ i : ℕ)) : IsParkingFunction π := by
  refine ⟨Tuple.sort π, Tuple.monotone_sort π, fun j => ?_⟩
  by_contra hlt
  have hgt : j < (π ∘ Tuple.sort π) j := lt_of_not_ge hlt
  have hsub1 : (Finset.univ.filter fun k : Fin n => j ≤ k).image (Tuple.sort π) ⊆
      Finset.univ.filter fun c : Fin n => j < π c := by
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨k, hk, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      lt_of_lt_of_le hgt (Tuple.monotone_sort π (Finset.mem_filter.mp hk).2)⟩
  have hsub2 : (Finset.univ.filter fun k : Fin n => k ≤ j).image (σ.symm : Fin n → Fin n) ⊆
      Finset.univ.filter fun c : Fin n => π c ≤ j := by
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨k, hk, rfl⟩
    have h1 : (π (σ.symm k) : ℕ) ≤ (σ (σ.symm k) : ℕ) := hle (σ.symm k)
    rw [σ.apply_symm_apply k] at h1
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      le_trans (Fin.le_iff_val_le_val.mpr h1) (Finset.mem_filter.mp hk).2⟩
  have hc1 := Finset.card_le_card hsub1
  have hc2 := Finset.card_le_card hsub2
  rw [Finset.card_image_of_injective _ (Tuple.sort π).injective] at hc1
  rw [Finset.card_image_of_injective _ σ.symm.injective] at hc2
  have hdisj : Disjoint (Finset.univ.filter fun c : Fin n => j < π c)
      (Finset.univ.filter fun c : Fin n => π c ≤ j) := by
    rw [Finset.disjoint_filter]
    intro c _ h1 h2; omega
  have htot : (Finset.univ.filter fun c : Fin n => j < π c).card +
      (Finset.univ.filter fun c : Fin n => π c ≤ j).card ≤ n := by
    rw [← Finset.card_union_of_disjoint hdisj]
    simpa [Fintype.card_fin] using Finset.card_le_univ
      ((Finset.univ.filter fun c : Fin n => j < π c) ∪ (Finset.univ.filter fun c : Fin n => π c ≤ j))
  have hjk1 : (Finset.univ.filter fun k : Fin n => j ≤ k).card +
      (Finset.univ.filter fun k : Fin n => k < j).card = n := by
    rw [← Finset.card_union_of_disjoint
      (by rw [Finset.disjoint_filter]; intro k _ a b; exact not_lt.mpr a b)]
    have huniv : (Finset.univ.filter fun k : Fin n => j ≤ k) ∪
        (Finset.univ.filter fun k : Fin n => k < j) = Finset.univ := by
      ext k; simp [le_or_gt]
    rw [huniv, Finset.card_univ, Fintype.card_fin]
  have hjk2 : (Finset.univ.filter fun k : Fin n => k < j).card + 1 ≤
      (Finset.univ.filter fun k : Fin n => k ≤ j).card := by
    have hss : insert j (Finset.univ.filter fun k : Fin n => k < j) ⊆
        Finset.univ.filter fun k : Fin n => k ≤ j := by
      intro k hk
      rw [Finset.mem_insert] at hk
      rcases hk with rfl | hk
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_lt (Finset.mem_filter.mp hk).2⟩
    have hnot : j ∉ Finset.univ.filter fun k : Fin n => k < j := by simp
    have hci := Finset.card_le_card hss
    rw [Finset.card_insert_of_notMem hnot] at hci
    exact hci
  omega

lemma q274 {n : ℕ} {π : Fin n → Fin n} (hπ : IsParkingFunction π)
    {σ : Equiv.Perm (Fin n)} (hoc : q221 π hπ = σ) :
    ∀ i : Fin n, q271 σ i ≤ (π i : ℕ) ∧ (π i : ℕ) ≤ (σ i : ℕ) := by
  intro i
  set pref := fun c : Fin n => (π c : ℕ)
  let u := (q202 pref ∅ (fun _ => n) ((List.finRange n).take i.val)).2
  have hspot : (σ i : ℕ) = q194 u (π i : ℕ) := by
    rw [← hoc, q222, q218]
    exact q235 pref i
  have hu_eq : u = (Finset.univ.filter fun j : Fin n => j.val < i.val).image
      fun j => (σ j : ℕ) := by
    have h1 := q269 pref i.val (Nat.le_of_lt i.isLt)
    dsimp only [u]
    rw [h1]
    refine Finset.image_congr fun j _ => ?_
    rw [← hoc, q222, q218]
  refine ⟨?_, hspot ▸ q195 u (π i : ℕ)⟩
  dsimp only [q271]
  split_ifs with hne
  · have hm := Finset.max'_mem (q270 σ i) hne
    dsimp only [q270] at hm
    rw [Finset.mem_filter, Finset.mem_range] at hm
    have hm_not : (q270 σ i).max' hne ∉ u := by
      rw [hu_eq, Finset.mem_image]
      rintro ⟨j, hj, heq⟩
      exact hm.2 j (Fin.lt_def.mpr (Finset.mem_filter.mp hj).2) heq
    have hlt_ff : (q270 σ i).max' hne < q194 u (π i : ℕ) := hspot ▸ hm.1
    by_contra hbad
    have hle_pi : (π i : ℕ) ≤ (q270 σ i).max' hne := by omega
    exact hm_not (q197 hle_pi hlt_ff)
  · exact Nat.zero_le _

lemma q275 {n : ℕ} {π : Fin n → Fin n} (σ : Equiv.Perm (Fin n))
    (hbox : ∀ i : Fin n, q271 σ i ≤ (π i : ℕ) ∧ (π i : ℕ) ≤ (σ i : ℕ)) :
    ∃ hπ : IsParkingFunction π, q221 π hπ = σ := by
  have hπ : IsParkingFunction π := q273 σ fun i => (hbox i).2
  refine ⟨hπ, ?_⟩
  have hrec : ∀ k : ℕ, k ≤ n → ∀ j : Fin n, j.val < k → q218 π j = (σ j : ℕ) := by
    intro k
    induction k with
    | zero => intro _ j hj; omega
    | succ k ih =>
      intro hk j hj
      by_cases hjk : j.val < k
      · exact ih (Nat.le_of_lt hk) j hjk
      · have hjeq : j.val = k := by omega
        have hj_eq : j = ⟨k, hk⟩ := Fin.ext hjeq
        subst hj_eq
        set pref := fun c : Fin n => (π c : ℕ)
        let u := (q202 pref ∅ (fun _ => n) ((List.finRange n).take k)).2
        have hu_eq : u = (Finset.univ.filter fun m : Fin n => m.val < k).image
            fun m => (σ m : ℕ) := by
          dsimp only [u]
          rw [q269 pref k (Nat.le_of_lt hk)]
          refine Finset.image_congr fun m hm => ?_
          exact ih (Nat.le_of_lt hk) m (Finset.mem_filter.mp hm).2
        have hspot : q218 π ⟨k, hk⟩ = q194 u (π ⟨k, hk⟩ : ℕ) :=
          q235 pref ⟨k, hk⟩
        rw [hspot, q198]
        refine ⟨(hbox ⟨k, hk⟩).2, ?_, ?_⟩
        · rw [hu_eq, Finset.mem_image]
          rintro ⟨m, hm, heq⟩
          have hmk := (Finset.mem_filter.mp hm).2
          have hm_eq : m = ⟨k, hk⟩ := σ.injective (Fin.ext heq)
          rw [hm_eq] at hmk
          exact Nat.lt_irrefl k hmk
        · intro r hr1 hr2
          by_contra hr_not
          have hr_mem : r ∈ q270 σ ⟨k, hk⟩ := by
            dsimp only [q270]
            rw [Finset.mem_filter, Finset.mem_range]
            refine ⟨hr2, fun m hm => ?_⟩
            intro heq
            exact hr_not (hu_eq ▸ Finset.mem_image.mpr
              ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩, heq⟩)
          have hne : (q270 σ ⟨k, hk⟩).Nonempty := ⟨r, hr_mem⟩
          have hr_le : r + 1 ≤ q271 σ ⟨k, hk⟩ := by
            dsimp only [q271]
            rw [dif_pos hne]
            exact Nat.succ_le_succ (Finset.le_max' (q270 σ ⟨k, hk⟩) r hr_mem)
          have hell := (hbox ⟨k, hk⟩).1
          omega
  ext i
  exact hrec n le_rfl i i.isLt

lemma q276 {a M : ℕ} (ha : a ≤ M) :
    (-1 : ℤ) ^ (M - a) = (-1 : ℤ) ^ M * (-1 : ℤ) ^ a := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le ha
  rw [hd, Nat.add_sub_cancel_left, pow_add]
  calc (-1 : ℤ) ^ d = (-1 : ℤ) ^ d * ((-1 : ℤ) ^ 2) ^ a := by norm_num
    _ = (-1 : ℤ) ^ d * (-1 : ℤ) ^ (2 * a) := by rw [← pow_mul]
    _ = (-1 : ℤ) ^ d * ((-1 : ℤ) ^ a * (-1 : ℤ) ^ a) := by rw [two_mul, pow_add]
    _ = (-1 : ℤ) ^ a * (-1 : ℤ) ^ d * (-1 : ℤ) ^ a := by ring

lemma q277 {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    (-1 : ℤ) ^ (∑ i ∈ s, f i) = ∏ i ∈ s, (-1 : ℤ) ^ (f i) := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, pow_add, ih]

lemma q278 (a : ℕ) : ∀ d : ℕ,
    ∑ k ∈ Finset.Icc a (a + d), (-1 : ℤ) ^ (k + 1) =
      if Even d then (-1 : ℤ) ^ (a + d + 1) else 0
  | 0 => by simp
  | 1 => by
    have hIcc : Finset.Icc a (a + 1) = insert (a + 1) {a} := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
    rw [hIcc, Finset.sum_insert (by simp), Finset.sum_singleton]
    have hodd : ¬ Even 1 := by decide
    rw [if_neg hodd, pow_succ]
    ring
  | d + 2 => by
    have ih := q278 a d
    have hIcc : Finset.Icc a (a + (d + 2)) =
        insert (a + d + 2) (insert (a + d + 1) (Finset.Icc a (a + d))) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot1 : a + d + 1 ∉ Finset.Icc a (a + d) := by simp [Finset.mem_Icc]
    have hnot2 : a + d + 2 ∉ insert (a + d + 1) (Finset.Icc a (a + d)) := by
      simp [Finset.mem_insert, Finset.mem_Icc]
    rw [hIcc, Finset.sum_insert hnot2, Finset.sum_insert hnot1, ih]
    have hev : Even (d + 2) ↔ Even d := by simp [Nat.even_add]
    by_cases hd : Even d
    · have hd2 : Even (d + 2) := hev.mpr hd
      rw [if_pos hd, if_pos hd2]
      have hp1 : a + d + 2 + 1 = (a + d + 1 + 1) + 1 := by omega
      have hp2 : a + d + 1 + 1 = (a + d + 1) + 1 := by omega
      have hp3 : a + (d + 2) + 1 = (a + d + 1 + 1) + 1 := by omega
      rw [hp3, hp1, hp2, pow_succ, pow_succ]
      ring
    · have hd2 : ¬ Even (d + 2) := mt hev.mp hd
      rw [if_neg hd, if_neg hd2, add_zero]
      have hp1 : a + d + 2 + 1 = (a + d + 1 + 1) + 1 := by omega
      rw [hp1, pow_succ]
      ring

def q279 {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i : Fin n, Even ((σ i : ℕ) - q271 σ i)

noncomputable def q280 {n : ℕ} (π : Fin n → Fin n) : Equiv.Perm (Fin n) :=
  if h : IsParkingFunction π then q221 π h else 1

lemma q281 : ∀ n : ℕ, ∑ i ∈ Finset.range n, (i + 1) = Nat.choose (n + 1) 2
  | 0 => by simp
  | m + 1 => by
    rw [Finset.sum_range_succ, q281 m]
    have hch : Nat.choose (m + 1 + 1) 2 = Nat.choose (m + 1) 2 + (m + 1) := by
      rw [Nat.choose_succ_succ (m + 1) 1, Nat.choose_one_right, add_comm]
    omega

lemma q282 (n : ℕ) :
    tildeTreeInvEnum n (-1) =
      ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).filter q279,
        (Polynomial.X : Polynomial ℤ) ^ permDes σ := by
  let PF := (Finset.univ : Finset (Fin n → Fin n)).filter IsParkingFunction
  have hcor := q266 n (-1)
  have hpf_sum : tildeTreeInvEnum n (-1) =
      ∑ π ∈ PF, Polynomial.C ((-1 : ℤ) ^ pfCosum π) * Polynomial.X ^ permDes (q280 π) := by
    rw [hcor, Finset.sum_filter]
    refine Finset.sum_congr rfl fun π _ => ?_
    split_ifs with h
    · simp only [q280, dif_pos h]
    · rfl
  rw [hpf_sum, ← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (Equiv.Perm (Fin n))))
    (fun _ _ => Finset.mem_univ _)]
  have hbox_eq : ∀ σ : Equiv.Perm (Fin n),
      PF.filter (fun π => q280 π = σ) =
        Finset.univ.filter fun π : Fin n → Fin n =>
          ∀ i : Fin n, q271 σ i ≤ (π i : ℕ) ∧ (π i : ℕ) ≤ (σ i : ℕ) := by
    intro σ
    ext π
    simp only [PF, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hπ, hoc⟩
      simp only [q280, dif_pos hπ] at hoc
      exact q274 hπ hoc
    · intro hbox
      obtain ⟨hπ, hoc⟩ := q275 σ hbox
      refine ⟨hπ, ?_⟩
      simp only [q280, dif_pos hπ, hoc]
  have hinner : ∀ σ : Equiv.Perm (Fin n),
      (∑ π ∈ PF.filter (fun π => q280 π = σ),
        Polynomial.C ((-1 : ℤ) ^ pfCosum π) * (Polynomial.X : Polynomial ℤ) ^ permDes (q280 π)) =
        (if q279 σ then (Polynomial.X : Polynomial ℤ) ^ permDes σ else 0) := by
    intro σ
    have hcongr : (∑ π ∈ PF.filter (fun π => q280 π = σ),
        Polynomial.C ((-1 : ℤ) ^ pfCosum π) * (Polynomial.X : Polynomial ℤ) ^ permDes (q280 π)) =
        (∑ π ∈ PF.filter (fun π => q280 π = σ),
          Polynomial.C ((-1 : ℤ) ^ pfCosum π)) * (Polynomial.X : Polynomial ℤ) ^ permDes σ := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun π hπ => ?_
      rw [(Finset.mem_filter.mp hπ).2]
    rw [hcongr, hbox_eq σ, ← map_sum Polynomial.C]
    set Box := Finset.univ.filter fun π : Fin n → Fin n =>
      ∀ i : Fin n, q271 σ i ≤ (π i : ℕ) ∧ (π i : ℕ) ≤ (σ i : ℕ)
    have hsum_box : (∑ π ∈ Box, (-1 : ℤ) ^ pfCosum π) = if q279 σ then 1 else 0 := by
      have hM : ∑ i : Fin n, ((σ i : ℕ) + 1) = Nat.choose (n + 1) 2 := by
        rw [Equiv.sum_comp σ (fun k : Fin n => (k : ℕ) + 1),
          Fin.sum_univ_eq_sum_range (fun k : ℕ => k + 1) n]
        exact q281 n
      have hfac : ∀ π ∈ Box, (-1 : ℤ) ^ pfCosum π =
          (-1 : ℤ) ^ Nat.choose (n + 1) 2 * ∏ i : Fin n, (-1 : ℤ) ^ ((π i : ℕ) + 1) := by
        intro π hπ
        have hbox := (Finset.mem_filter.mp hπ).2
        have hle_sum : ∑ i : Fin n, ((π i : ℕ) + 1) ≤ Nat.choose (n + 1) 2 := by
          rw [← hM]
          exact Finset.sum_le_sum fun i _ => Nat.succ_le_succ (hbox i).2
        rw [pfCosum, q276 hle_sum]
        congr 1
        exact q277 Finset.univ (fun i => (π i : ℕ) + 1)
      rw [Finset.sum_congr rfl hfac, ← Finset.mul_sum]
      let Sbox : (i : Fin n) → Finset ℕ := fun i => Finset.Icc (q271 σ i) (σ i : ℕ)
      have hbij : (∑ π ∈ Box, ∏ i : Fin n, (-1 : ℤ) ^ ((π i : ℕ) + 1)) =
          ∑ g : ((i : Fin n) → ↥(Sbox i)), ∏ i : Fin n, (-1 : ℤ) ^ ((g i).1 + 1) := by
        refine Finset.sum_bij
          (fun π hπ i => ⟨(π i : ℕ), Finset.mem_Icc.mpr ((Finset.mem_filter.mp hπ).2 i)⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun π₁ _ π₂ _ h => by
            ext i
            exact congrArg Subtype.val (congrFun h i))
          (fun g _ => by
            refine ⟨fun i => ⟨(g i).1, lt_of_le_of_lt (Finset.mem_Icc.mp (g i).2).2 (σ i).isLt⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => Finset.mem_Icc.mp (g i).2⟩, ?_⟩
            ext i
            rfl)
          (fun _ _ => rfl)
      rw [hbij, ← Fintype.prod_sum (fun i (j : ↥(Sbox i)) => (-1 : ℤ) ^ (j.1 + 1))]
      have hprod_eval : (∏ i : Fin n, ∑ j : ↥(Sbox i), (-1 : ℤ) ^ (j.1 + 1)) =
          ∏ i : Fin n, if Even ((σ i : ℕ) - q271 σ i) then (-1 : ℤ) ^ ((σ i : ℕ) + 1) else 0 := by
        refine Finset.prod_congr rfl fun i _ => ?_
        have hcoe : (∑ j : ↥(Sbox i), (-1 : ℤ) ^ (j.1 + 1)) =
            ∑ j ∈ Sbox i, (-1 : ℤ) ^ (j + 1) :=
          Finset.sum_coe_sort (Sbox i) (fun j => (-1 : ℤ) ^ (j + 1))
        rw [hcoe]
        have hell := q272 σ i
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hell
        have hd_sub : d = (σ i : ℕ) - q271 σ i := by omega
        dsimp only [Sbox]
        rw [hd, q278 (q271 σ i) d, ← hd, hd_sub]
      rw [hprod_eval]
      by_cases hon : q279 σ
      · rw [if_pos hon]
        have hpos : ∀ i : Fin n, (if Even ((σ i : ℕ) - q271 σ i) then (-1 : ℤ) ^ ((σ i : ℕ) + 1) else 0) =
            (-1 : ℤ) ^ ((σ i : ℕ) + 1) := fun i => if_pos (hon i)
        rw [Finset.prod_congr rfl fun i _ => hpos i, ← q277, hM]
        rw [← pow_add, ← two_mul, pow_mul]
        norm_num
      · rw [if_neg hon]
        dsimp only [q279] at hon
        push Not at hon
        rcases hon with ⟨i₀, hi₀⟩
        have hzero : ∏ i : Fin n, (if Even ((σ i : ℕ) - q271 σ i) then (-1 : ℤ) ^ ((σ i : ℕ) + 1) else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i₀) (if_neg hi₀)
        rw [hzero, mul_zero]
    rw [hsum_box]
    by_cases hon : q279 σ
    · rw [if_pos hon, if_pos hon, map_one, one_mul]
    · rw [if_neg hon, if_neg hon, map_zero, zero_mul]
  rw [Finset.sum_congr rfl fun σ _ => hinner σ]
  rw [Finset.sum_filter]

noncomputable def q283 {n : ℕ} (τ : Equiv.Perm (Fin n)) (p : Fin n) : ℕ :=
  let s := (Finset.range p.val).filter fun j => ∃ h : j < n, τ p < τ ⟨j, h⟩
  if h : s.Nonempty then s.max' h + 1 else 0

lemma q284 {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    q271 σ i = q283 σ⁻¹ (σ i) := by
  have hset : q270 σ i =
      (Finset.range (σ i : ℕ)).filter fun j => ∃ h : j < n, σ⁻¹ (σ i) < σ⁻¹ ⟨j, h⟩ := by
    ext r
    simp only [q270, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hr, hne⟩
      have hrn : r < n := lt_trans hr (σ i).isLt
      refine ⟨hr, hrn, ?_⟩
      simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply]
      by_contra hle
      have hle' : σ⁻¹ ⟨r, hrn⟩ ≤ i := not_lt.mp hle
      rcases lt_or_eq_of_le hle' with hlt | heq
      · exact hne (σ⁻¹ ⟨r, hrn⟩) hlt (by
          change (σ (σ.symm ⟨r, hrn⟩) : ℕ) = r
          rw [σ.apply_symm_apply])
      · have heq' : (⟨r, hrn⟩ : Fin n) = σ i := by
          rw [← heq, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
        have hval := congrArg Fin.val heq'
        dsimp only at hval
        omega
    · rintro ⟨hr, hrn, hlt⟩
      refine ⟨hr, fun j hj heq => ?_⟩
      simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply] at hlt
      have hj_eq : (⟨r, hrn⟩ : Fin n) = σ j := Fin.ext heq.symm
      rw [hj_eq] at hlt
      simp only [Equiv.symm_apply_apply] at hlt
      omega
  dsimp only [q271, q283]
  rw [hset]

def q285 {n : ℕ} (τ : Equiv.Perm (Fin n)) : Prop :=
  ∀ p : Fin n, Even (p.val - q283 τ p)

lemma q286 {n : ℕ} (σ : Equiv.Perm (Fin n)) : q279 σ ↔ q285 σ⁻¹ := by
  constructor
  · intro hon p
    have h1 := hon (σ⁻¹ p)
    simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h1
    rw [q284] at h1
    simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h1
    exact h1
  · intro htn i
    rw [q284]
    exact htn (σ i)

def q287 (l : List ℕ) (p : Fin l.length) : Finset ℕ :=
  (Finset.range p.val).filter fun j => ∃ h : j < l.length, l[j]'h < l[p.val]

noncomputable def q288 (l : List ℕ) (p : Fin l.length) : ℕ :=
  if h : (q287 l p).Nonempty then (q287 l p).max' h + 1 else 0

lemma q289 (l : List ℕ) (p : Fin l.length) : q288 l p ≤ p.val := by
  dsimp only [q288]
  split_ifs with h
  · have hm := Finset.max'_mem (q287 l p) h
    dsimp only [q287] at hm
    rw [Finset.mem_filter, Finset.mem_range] at hm
    exact hm.1
  · exact Nat.zero_le _

lemma q290 {s : Finset ℕ} {p₀ : ℕ} (hp₀ : p₀ ∈ s) :
    ∀ hs hs', s.max' hs = (s.filter (p₀ ≤ ·)).max' hs' := by
  intro hs hs'
  apply le_antisymm
  · refine Finset.max'_le _ _ _ fun x hx => ?_
    by_cases hxp : p₀ ≤ x
    · exact Finset.le_max' _ x (Finset.mem_filter.mpr ⟨hx, hxp⟩)
    · exact le_trans (Nat.le_of_not_le hxp) (Finset.le_max' _ p₀ (Finset.mem_filter.mpr ⟨hp₀, le_rfl⟩))
  · exact Finset.max'_le _ _ _ fun x hx => Finset.le_max' _ x (Finset.mem_filter.mp hx).1

lemma q291 : ∀ m : ℕ, ∀ l : List ℕ, l.length ≤ m → l.Nodup →
    (q267 l ↔ ∀ p : Fin l.length, Even (p.val - q288 l p)) := by
  intro m
  induction m with
  | zero =>
    intro l hlen _
    have hl : l = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst hl
    simp [q267]
  | succ m ih =>
    intro l hlen hnd
    cases l with
    | nil => simp [q267]
    | cons x xs =>
      set l := x :: xs
      have hne : l.toFinset.Nonempty := ⟨x, List.mem_toFinset.mpr List.mem_cons_self⟩
      let minVal := l.toFinset.min' hne
      have hmin_mem : minVal ∈ l := List.mem_toFinset.mp (Finset.min'_mem l.toFinset hne)
      rcases List.mem_iff_getElem.mp hmin_mem with ⟨i₀, hi₀, hi₀_eq⟩
      let p₀ : Fin l.length := ⟨i₀, hi₀⟩
      have hp₀_lt : ∀ j : Fin l.length, j ≠ p₀ → l[p₀.val] < l[j.val] := by
        intro j hj
        have hle : l[p₀.val] ≤ l[j.val] := by
          rw [hi₀_eq]
          exact Finset.min'_le l.toFinset _ (List.mem_toFinset.mpr (List.getElem_mem _))
        have hne_val : l[p₀.val] ≠ l[j.val] := fun heq =>
          hj (Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp heq.symm))
        exact lt_of_le_of_ne hle hne_val
      let u := l.take p₀.val
      let v := l.drop (p₀.val + 1)
      have hu_lt : ∀ a ∈ u, l[p₀.val] < a := by
        intro a ha
        rcases List.mem_iff_getElem.mp ha with ⟨k, hk, hka⟩
        have hkp : k < p₀.val := by simp [u] at hk; exact hk
        have hkl : k < l.length := lt_trans hkp p₀.isLt
        have hget : u[k]'hk = l[k]'hkl := by simp [u]
        rw [hget] at hka
        rw [← hka]
        exact hp₀_lt ⟨k, hkl⟩ (Fin.ne_of_val_ne (by dsimp only; omega))
      have hv_lt : ∀ a ∈ v, l[p₀.val] < a := by
        intro a ha
        rcases List.mem_iff_getElem.mp ha with ⟨k, hk, hka⟩
        have hkl : p₀.val + 1 + k < l.length := by simp [v] at hk; omega
        have hget : v[k]'hk = l[p₀.val + 1 + k]'hkl := by simp [v]
        rw [hget] at hka
        rw [← hka]
        exact hp₀_lt ⟨p₀.val + 1 + k, hkl⟩ (Fin.ne_of_val_ne (by dsimp only; omega))
      have hJ_iff : q267 l ↔ Even p₀.val ∧ q267 u ∧ q267 v := by
        constructor
        · intro hJ
          dsimp only [l] at hJ
          unfold q267 at hJ
          rcases hJ with ⟨p, hpu, hpv, hp_ev, hpJu, hpJv⟩
          have hp_eq : p = p₀ := by
            by_contra hne_p
            have hp_lt := p.isLt
            have hp0_lt' := p₀.isLt
            simp [l] at hp_lt hp0_lt'
            rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne_p) with hlt | hgt
            · have hmem_v : l[p₀.val] ∈ l.drop (p.val + 1) := by
                rw [List.mem_iff_getElem]
                refine ⟨p₀.val - (p.val + 1), ?_, ?_⟩
                · simpa [l] using (by omega : p₀.val - (p.val + 1) < xs.length + 1 - (p.val + 1))
                · rw [List.getElem_drop]; congr 1; exact Nat.add_sub_of_le (Nat.succ_le_of_lt hlt)
              have h1 := hpv _ hmem_v
              have h1' : l[p.val] < l[p₀.val] := h1
              have h2 := hp₀_lt p hne_p
              omega
            · have hmem_u : l[p₀.val] ∈ l.take p.val := by
                rw [List.mem_iff_getElem]
                have htake_len : (l.take p.val).length = p.val := by simp [l]
                refine ⟨p₀.val, ?_, ?_⟩
                · rw [htake_len]; exact hgt
                · simp [l]
              have h1 := hpu _ hmem_u
              have h1' : l[p.val] < l[p₀.val] := h1
              have h2 := hp₀_lt p hne_p
              omega
          subst hp_eq
          exact ⟨hp_ev, hpJu, hpJv⟩
        · rintro ⟨hev, hJu, hJv⟩
          dsimp only [l]
          rw [q267]
          exact ⟨p₀, hu_lt, hv_lt, hev, hJu, hJv⟩
      have hu_len : u.length ≤ m := by
        have h1 : u.length = p₀.val := by simp [u]
        have h2 : p₀.val < l.length := p₀.isLt
        omega
      have hv_len : v.length ≤ m := by
        have h1 : v.length = l.length - (p₀.val + 1) := by simp [v]
        omega
      have hu_nd : u.Nodup := hnd.sublist (List.take_sublist _ _)
      have hv_nd : v.Nodup := hnd.sublist (List.drop_sublist _ _)
      have ihu := ih u hu_len hu_nd
      have ihv := ih v hv_len hv_nd
      have hbeta_p0 : q288 l p₀ = 0 := by
        dsimp only [q288]
        split_ifs with hs
        · exfalso
          rcases hs with ⟨j, hj⟩
          dsimp only [q287] at hj
          rw [Finset.mem_filter, Finset.mem_range] at hj
          rcases hj with ⟨hj1, hj2, hlt⟩
          have := hp₀_lt ⟨j, hj2⟩ (Fin.ne_of_val_ne (by dsimp only; omega))
          dsimp only at this
          omega
        · rfl
      have hbeta_left : ∀ (p : Fin l.length) (hp : p.val < p₀.val),
          q288 l p = q288 u ⟨p.val, by simp [u, hp]⟩ := by
        intro p hp
        let p' : Fin u.length := ⟨p.val, by simp [u, hp]⟩
        have hs : q287 l p = q287 u p' := by
          ext j
          dsimp only [q287]
          simp only [Finset.mem_filter, Finset.mem_range]
          constructor
          · rintro ⟨hj1, hj2, hlt⟩
            have hju : j < u.length := by simp [u]; omega
            refine ⟨hj1, hju, ?_⟩
            have hg1 : u[j]'hju = l[j]'hj2 := by simp [u]
            have hg2 : u[p'.val] = l[p.val] := by simp [u, p']
            rw [hg1, hg2]; exact hlt
          · rintro ⟨hj1, hj2, hlt⟩
            have hjl : j < l.length := by simp [u] at hj2; omega
            refine ⟨hj1, hjl, ?_⟩
            have hg1 : u[j]'hj2 = l[j]'hjl := by simp [u]
            have hg2 : u[p'.val] = l[p.val] := by simp [u, p']
            rw [← hg1, ← hg2]; exact hlt
        dsimp only [q288]
        rw [hs]
      have hbeta_right : ∀ (p : Fin l.length) (hp : p₀.val < p.val),
          q288 l p = (p₀.val + 1) + q288 v ⟨p.val - (p₀.val + 1), by simp [v]; omega⟩ := by
        intro p hp
        set p'' : Fin v.length := ⟨p.val - (p₀.val + 1), by simp [v]; omega⟩
        have hp0_mem : p₀.val ∈ q287 l p := by
          dsimp only [q287]
          rw [Finset.mem_filter, Finset.mem_range]
          exact ⟨hp, p₀.isLt, hp₀_lt p (Fin.ne_of_val_ne (by omega))⟩
        have hs_nonempty : (q287 l p).Nonempty := ⟨p₀.val, hp0_mem⟩
        have hfilt : (q287 l p).filter (p₀.val ≤ ·) =
            insert p₀.val ((q287 v p'').image (· + (p₀.val + 1))) := by
          ext j
          dsimp only [q287]
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_image, Finset.mem_range]
          constructor
          · rintro ⟨⟨hj1, hj2, hlt⟩, hjp⟩
            rcases eq_or_lt_of_le hjp with rfl | hgt
            · left; rfl
            · right
              refine ⟨j - (p₀.val + 1), ⟨by dsimp only [p'']; omega, by simp [v]; omega, ?_⟩, by omega⟩
              have hg1 : v[j - (p₀.val + 1)]'(by simp [v]; omega) = l[j]'hj2 := by
                simp [v]; congr 1; omega
              have hg2 : v[p''.val] = l[p.val] := by
                simp [v, p'']; congr 1; omega
              rw [hg1, hg2]; exact hlt
          · rintro (rfl | ⟨k, ⟨hk1, hk2, hlt⟩, rfl⟩)
            · exact ⟨⟨hp, p₀.isLt, hp₀_lt p (Fin.ne_of_val_ne (by omega))⟩, le_rfl⟩
            · have hkl : k + (p₀.val + 1) < l.length := by simp [v] at hk2; omega
              refine ⟨⟨by dsimp only [p''] at hk1; omega, hkl, ?_⟩, by omega⟩
              have hg1 : v[k]'hk2 = l[k + (p₀.val + 1)]'hkl := by
                simp [v]; congr 1; omega
              have hg2 : v[p''.val] = l[p.val] := by
                simp [v, p'']; congr 1; omega
              rw [← hg1, ← hg2]; exact hlt
        dsimp only [q288]
        rw [dif_pos hs_nonempty]
        have hs'_ne : ((q287 l p).filter (p₀.val ≤ ·)).Nonempty :=
          ⟨p₀.val, Finset.mem_filter.mpr ⟨hp0_mem, le_rfl⟩⟩
        rw [q290 hp0_mem hs_nonempty hs'_ne]
        by_cases hvs : (q287 v p'').Nonempty
        · rw [dif_pos hvs]
          have him_ne : ((q287 v p'').image (· + (p₀.val + 1))).Nonempty :=
            hvs.image _
          have hmax1 : ((q287 l p).filter (p₀.val ≤ ·)).max' hs'_ne =
              ((q287 v p'').image (· + (p₀.val + 1))).max' him_ne := by
            apply le_antisymm
            · refine Finset.max'_le _ _ _ fun j hj => ?_
              rw [hfilt, Finset.mem_insert] at hj
              rcases hj with rfl | hj
              · obtain ⟨k, hk⟩ := hvs
                have hle_k : p₀.val ≤ k + (p₀.val + 1) :=
                  Nat.le_succ_of_le (Nat.le_add_left p₀.val k)
                exact le_trans hle_k (Finset.le_max'
                  ((q287 v p'').image (· + (p₀.val + 1))) (k + (p₀.val + 1))
                  (Finset.mem_image_of_mem _ hk))
              · exact Finset.le_max' _ j hj
            · refine Finset.max'_le _ _ _ fun j hj => ?_
              exact Finset.le_max' _ j (hfilt ▸ Finset.mem_insert_of_mem hj)
          have hmax2 : ((q287 v p'').image (· + (p₀.val + 1))).max' him_ne =
              (q287 v p'').max' hvs + (p₀.val + 1) := by
            apply le_antisymm
            · refine Finset.max'_le _ _ _ fun j hj => ?_
              rcases Finset.mem_image.mp hj with ⟨k, hk, rfl⟩
              exact Nat.add_le_add_right (Finset.le_max' _ k hk) _
            · exact Finset.le_max' ((q287 v p'').image (· + (p₀.val + 1)))
                ((q287 v p'').max' hvs + (p₀.val + 1))
                (Finset.mem_image_of_mem _ (Finset.max'_mem _ hvs))
          rw [hmax1, hmax2]; omega
        · rw [dif_neg hvs]
          have hsin : (q287 l p).filter (p₀.val ≤ ·) = {p₀.val} := by
            rw [hfilt]
            have hem : q287 v p'' = ∅ := Finset.not_nonempty_iff_eq_empty.mp hvs
            simp [hem]
          have hmax : ((q287 l p).filter (p₀.val ≤ ·)).max' hs'_ne = p₀.val := by
            apply le_antisymm
            · refine Finset.max'_le _ _ _ fun j hj => ?_
              rw [hsin, Finset.mem_singleton] at hj; omega
            · exact Finset.le_max' _ p₀.val (hsin ▸ Finset.mem_singleton_self _)
          rw [hmax]
      rw [hJ_iff, ihu, ihv]
      constructor
      · rintro ⟨hp0_ev, hbu, hbv⟩ p
        rcases lt_trichotomy p.val p₀.val with hlt | heq | hgt
        · rw [hbeta_left p hlt]
          exact hbu ⟨p.val, by simp [u, hlt]⟩
        · have hp_eq : p = p₀ := Fin.ext heq
          subst hp_eq
          rw [hbeta_p0, Nat.sub_zero]
          exact hp0_ev
        · rw [hbeta_right p hgt]
          have h1 := hbv ⟨p.val - (p₀.val + 1), by simp [v]; omega⟩
          have hle_b := q289 v ⟨p.val - (p₀.val + 1), by simp [v]; omega⟩
          have heq_sub : p.val - (p₀.val + 1 + q288 v ⟨p.val - (p₀.val + 1), by simp [v]; omega⟩) =
              p.val - (p₀.val + 1) - q288 v ⟨p.val - (p₀.val + 1), by simp [v]; omega⟩ := by omega
          rw [heq_sub]
          exact h1
      · intro hall
        refine ⟨?_, ?_, ?_⟩
        · have h0 := hall p₀
          rw [hbeta_p0, Nat.sub_zero] at h0
          exact h0
        · intro p'
          have hp'_lt : p'.val < p₀.val := by have h := p'.isLt; simp [u] at h; exact h
          have h1 := hall ⟨p'.val, lt_trans hp'_lt p₀.isLt⟩
          rw [hbeta_left ⟨p'.val, lt_trans hp'_lt p₀.isLt⟩ hp'_lt] at h1
          exact h1
        · intro p''
          have hp''_lt : p''.val < l.length - (p₀.val + 1) := by
            have h := p''.isLt; simp [v] at h; exact h
          have hgt : p₀.val < p₀.val + 1 + p''.val := by omega
          let p : Fin l.length := ⟨p₀.val + 1 + p''.val, by omega⟩
          have h1 := hall p
          rw [hbeta_right p hgt] at h1
          have hp_eq : (⟨p.val - (p₀.val + 1), by simp [v]; omega⟩ : Fin v.length) = p'' :=
            Fin.ext (by simp [p])
          rw [hp_eq] at h1
          have hsub : p.val - (p₀.val + 1 + q288 v p'') = p''.val - q288 v p'' := by
            simp [p]; omega
          rwa [hsub] at h1

lemma q292 (l : List ℕ) (hnd : l.Nodup) :
    q267 l ↔ ∀ p : Fin l.length, Even (p.val - q288 l p) :=
  q291 l.length l le_rfl hnd

lemma q293 {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    q285 τ ↔ q268 (Fin.revPerm * τ) := by
  set γ := Fin.revPerm * τ
  let l := (List.finRange n).map fun i => (γ i : ℕ)
  have hnd : l.Nodup :=
    (List.nodup_finRange n).map fun i j hij => γ.injective (Fin.ext hij)
  have hlen : l.length = n := by simp [l]
  rw [q268, show (List.finRange n).map (fun i => (γ i : ℕ)) = l from rfl,
    q292 l hnd]
  have halpha_beta : ∀ p : Fin n, q283 τ p = q288 l ⟨p.val, by simp [hlen, p.isLt]⟩ := by
    intro p
    let pL : Fin l.length := ⟨p.val, by simp [hlen, p.isLt]⟩
    have hs : (Finset.range p.val).filter (fun j => ∃ h : j < n, τ p < τ ⟨j, h⟩) =
        q287 l pL := by
      ext j
      dsimp only [q287]
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hj1, hj2, hlt⟩
        refine ⟨hj1, by simp [hlen, hj2], ?_⟩
        have hgj : l[j]'(by simp [hlen, hj2]) = (γ ⟨j, hj2⟩ : ℕ) := by simp [l]
        have hgp : l[pL.val] = (γ p : ℕ) := by simp [l, pL]
        rw [hgj, hgp]
        change (Fin.rev (τ ⟨j, hj2⟩) : ℕ) < (Fin.rev (τ p) : ℕ)
        rw [Fin.val_rev, Fin.val_rev]
        have := Fin.lt_def.mp hlt
        omega
      · rintro ⟨hj1, hj2, hlt⟩
        have hjn : j < n := by simp [hlen] at hj2; exact hj2
        refine ⟨hj1, hjn, ?_⟩
        have hgj : l[j]'hj2 = (γ ⟨j, hjn⟩ : ℕ) := by simp [l]
        have hgp : l[pL.val] = (γ p : ℕ) := by simp [l, pL]
        rw [hgj, hgp] at hlt
        change (Fin.rev (τ ⟨j, hjn⟩) : ℕ) < (Fin.rev (τ p) : ℕ) at hlt
        rw [Fin.val_rev, Fin.val_rev] at hlt
        rw [Fin.lt_def]
        have htp := (τ p).isLt
        have htj := (τ ⟨j, hjn⟩).isLt
        omega
    dsimp only [q283, q288]
    rw [hs]
  constructor
  · intro htn pL
    have hpLn : pL.val < n := by have h := pL.isLt; simp [hlen] at h; exact h
    have hp := htn ⟨pL.val, hpLn⟩
    rwa [halpha_beta ⟨pL.val, hpLn⟩] at hp
  · intro hbt p
    have hp := hbt ⟨p.val, by simp [hlen, p.isLt]⟩
    rw [← halpha_beta p] at hp
    exact hp

lemma q294 {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) :
    permDes σ = n - 1 - permDes (Fin.revPerm * σ⁻¹)⁻¹ := by
  let γ := Fin.revPerm * σ⁻¹
  have hγinv : γ⁻¹ = σ * Fin.revPerm := by
    dsimp only [γ]
    have hrev_inv : (Fin.revPerm : Equiv.Perm (Fin n))⁻¹ = Fin.revPerm := by
      ext i; simp [Fin.revPerm, Fin.val_rev]
    rw [mul_inv_rev, inv_inv, hrev_inv]
  let Asc := (Finset.univ : Finset (Fin n)).filter fun k : Fin n =>
    ∃ h : (k : ℕ) + 1 < n, σ k < σ ⟨(k : ℕ) + 1, h⟩
  have hcard_des_asc : permDes σ + Asc.card = n - 1 := by
    let All := (Finset.univ : Finset (Fin n)).filter fun k : Fin n => (k : ℕ) + 1 < n
    have hunion : q169 σ ∪ Asc = All := by
      ext k
      simp only [Finset.mem_union, q169, Asc, All, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        have hne : σ k ≠ σ ⟨(k : ℕ) + 1, h⟩ := by
          intro heq
          have := congrArg Fin.val (σ.injective heq)
          simp at this
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · right; exact ⟨h, hlt⟩
        · left; exact ⟨h, hgt⟩
    have hdisj : Disjoint (q169 σ) Asc := by
      dsimp only [q169, Asc]
      rw [Finset.disjoint_filter]
      intro k _ ⟨h1, hlt1⟩ ⟨_, hlt2⟩
      exact absurd (lt_trans hlt1 hlt2) (lt_irrefl _)
    have hAll : All.card = n - 1 := by
      have hbij : All = (Finset.range (n - 1)).attach.image fun k =>
          ⟨k.1, by have := Finset.mem_range.mp k.2; omega⟩ := by
        ext k
        simp only [All, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Subtype.exists, Finset.mem_range]
        constructor
        · intro hk; exact ⟨k.val, by omega, Fin.ext rfl⟩
        · rintro ⟨m, hm, rfl⟩; simp; omega
      rw [hbij, Finset.card_image_of_injective _ (fun _ _ h => Subtype.ext (congrArg Fin.val h)),
        Finset.card_attach, Finset.card_range]
    have hsum : (q169 σ).card + Asc.card = All.card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    rw [hAll] at hsum
    exact hsum
  have hcard_gamma : permDes γ⁻¹ = Asc.card := by
    rw [hγinv]
    change (q169 (σ * Fin.revPerm)).card = Asc.card
    refine Finset.card_bij
      (fun i hi => ⟨n - 2 - i.val, by
        have h1 := (Finset.mem_filter.mp hi).2.1
        omega⟩)
      (fun i hi => ?_)
      (fun i₁ hi₁ i₂ hi₂ heq => ?_)
      (fun k hk => ?_)
    · obtain ⟨hi1, hlt⟩ := (Finset.mem_filter.mp hi).2
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ⟨by dsimp only; omega, ?_⟩⟩
      simp only [Equiv.Perm.mul_apply, Fin.revPerm] at hlt
      have hrev1 : (Fin.rev ⟨(i : ℕ) + 1, hi1⟩ : Fin n) = ⟨n - 2 - (i : ℕ), by omega⟩ := by
        ext; simp [Fin.val_rev]; omega
      have hrev2 : (Fin.rev i : Fin n) = ⟨(n - 2 - (i : ℕ)) + 1, by omega⟩ := by
        ext; simp [Fin.val_rev]; omega
      simpa [hrev1, hrev2] using hlt
    · have h1 := (Finset.mem_filter.mp hi₁).2.1
      have h2 := (Finset.mem_filter.mp hi₂).2.1
      have hv := congrArg Fin.val heq
      dsimp only at hv
      exact Fin.ext (by omega)
    · obtain ⟨hk1, hlt⟩ := (Finset.mem_filter.mp hk).2
      refine ⟨⟨n - 2 - k.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨by dsimp only; omega, ?_⟩⟩,
        Fin.ext (by dsimp only; omega)⟩
      simp only [Equiv.Perm.mul_apply, Fin.revPerm]
      have hrev1 : (Fin.rev ⟨n - 2 - k.val + 1, by omega⟩ : Fin n) = k := by
        ext; simp [Fin.val_rev]; omega
      have hrev2 : (Fin.rev ⟨n - 2 - k.val, by omega⟩ : Fin n) = ⟨k.val + 1, hk1⟩ := by
        ext; simp [Fin.val_rev]; omega
      simpa [hrev1, hrev2] using hlt
  dsimp only [γ] at hcard_gamma
  omega

theorem q295 (n : ℕ) (hn : 1 ≤ n) :
    tildeTreeInvEnum n (-1) =
      ∑ γ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).filter q268,
        (Polynomial.X : Polynomial ℤ) ^ (n - 1 - permDes γ⁻¹) := by
  rw [q282 n]
  refine Finset.sum_bij
    (fun σ _ => Fin.revPerm * σ⁻¹)
    (fun σ hσ => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (q293 σ⁻¹).mp ((q286 σ).mp (Finset.mem_filter.mp hσ).2)⟩)
    (fun σ₁ _ σ₂ _ h => by
      have h1 := congrArg (fun x => (Fin.revPerm⁻¹ * x)⁻¹) h
      simpa using h1)
    (fun γ hγ => by
      let σ := (Fin.revPerm⁻¹ * γ)⁻¹
      refine ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [q286]
        have heq : σ⁻¹ = Fin.revPerm⁻¹ * γ := by simp [σ]
        rw [q293, heq, mul_inv_cancel_left]
        exact (Finset.mem_filter.mp hγ).2
      · simp [σ])
    (fun σ _ => by
      congr 1
      exact q294 hn σ)

end TelescopingJacobi

end Part2Alt


namespace Part2ZigZag

open OMA.S_arxiv_2510_22385
open scoped Classical

def q267 : List ℕ → Prop
  | [] => True
  | x :: xs =>
    ∃ (p : Fin (x :: xs).length),
      (∀ a ∈ (x :: xs).take p.val, (x :: xs)[p.val] < a) ∧
      (∀ a ∈ (x :: xs).drop (p.val + 1), (x :: xs)[p.val] < a) ∧
      Even p.val ∧
      q267 ((x :: xs).take p.val) ∧
      q267 ((x :: xs).drop (p.val + 1))
termination_by l => l.length
decreasing_by all_goals simp <;> omega

def q268 {n : ℕ} (γ : Equiv.Perm (Fin n)) : Prop :=
  q267 ((List.finRange n).map fun i => (γ i : ℕ))

/-! Stage 1: ZigZag arrays and alternating recurrence -/

def q296 {n m : ℕ} (g : Fin n → Fin m) : Prop :=
  ∀ (i : Fin n) (h : (i : ℕ) + 1 < n),
    if Even (i : ℕ) then g i ≤ g ⟨(i : ℕ) + 1, h⟩
    else g ⟨(i : ℕ) + 1, h⟩ ≤ g i

noncomputable def q297 (n m : ℕ) : Finset (Fin n → Fin m) :=
  (Finset.univ : Finset (Fin n → Fin m)).filter q296

noncomputable def q298 (n m : ℕ) : ℕ :=
  (q297 n m).card

lemma q299 (m : ℕ) : q298 0 m = 1 := by
  have h : q297 0 m = Finset.univ := by
    ext g
    simp only [q297, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    intro i _
    exact Fin.elim0 i
  simp [q298, h]

lemma q300 {n : ℕ} (hn : 1 ≤ n) : q298 n 0 = 0 := by
  have hempty : IsEmpty (Fin n → Fin 0) :=
    ⟨fun g => Fin.elim0 (g ⟨0, hn⟩)⟩
  simp [q298, q297]

private noncomputable def q301 {n m : ℕ} (g : Fin n → Fin m) : ℕ :=
  if h : ∃ (i : Fin n), (g i : ℕ) = 0 then
    (Fin.find (fun (i : Fin n) => (g i : ℕ) = 0) h : ℕ)
  else 0

private lemma q302 {n m : ℕ} (g : Fin n → Fin m)
    (h : ∃ (i : Fin n), (g i : ℕ) = 0) : q301 g < n := by
  simp only [q301, dif_pos h]
  exact (Fin.find (fun (i : Fin n) => (g i : ℕ) = 0) h).isLt

private lemma q303 {n m : ℕ} (g : Fin n → Fin m)
    (h : ∃ (i : Fin n), (g i : ℕ) = 0) :
    (g ⟨q301 g, q302 g h⟩ : ℕ) = 0 := by
  simp only [q301, dif_pos h, Fin.eta]
  exact Fin.find_spec h

private lemma q304 {n m : ℕ} (g : Fin n → Fin m)
    (h : ∃ (i : Fin n), (g i : ℕ) = 0) {k : Fin n}
    (hk : (k : ℕ) < q301 g) : (g k : ℕ) ≠ 0 := by
  simp only [q301, dif_pos h] at hk
  exact Fin.find_min h (Fin.lt_def.mpr hk)

private lemma q305 {n m : ℕ} {g : Fin n → Fin m} (hg : q296 g)
    (h : ∃ (i : Fin n), (g i : ℕ) = 0) : Even (q301 g) := by
  by_contra hodd
  have hpos : 0 < q301 g := by
    by_contra hz
    have hz0 : q301 g = 0 := by omega
    rw [hz0] at hodd
    exact hodd Even.zero
  have heven_prev : Even (q301 g - 1) := by
    rw [Nat.even_iff] at hodd ⊢
    omega
  have hlt_n : q301 g < n := q302 g h
  have hprev_lt : q301 g - 1 < n := by omega
  have hstep := hg ⟨q301 g - 1, hprev_lt⟩ (by dsimp; omega)
  simp only [if_pos heven_prev] at hstep
  have hidx : (⟨q301 g - 1 + 1, by omega⟩ : Fin n) = ⟨q301 g, hlt_n⟩ := by
    ext; dsimp; omega
  rw [hidx] at hstep
  have hle : (g ⟨q301 g - 1, hprev_lt⟩ : ℕ) ≤ (g ⟨q301 g, hlt_n⟩ : ℕ) := hstep
  rw [q303 g h] at hle
  have hne := q304 g h (k := ⟨q301 g - 1, hprev_lt⟩) (by dsimp; omega)
  omega

private lemma q306 (n m : ℕ) (hm : 1 ≤ m) :
    ((q297 n m).filter (fun g => ¬ ∃ (i : Fin n), (g i : ℕ) = 0)).card =
      q298 n (m - 1) := by
  rw [q298]
  refine Finset.card_bij
    (fun (g : Fin n → Fin m) hg (i : Fin n) =>
      ⟨(g i : ℕ) - 1, by
        simp only [Finset.mem_filter, q297, Finset.mem_univ, true_and] at hg
        have hi := (g i).isLt
        have hne : (g i : ℕ) ≠ 0 := fun heq => hg.2 ⟨i, heq⟩
        omega⟩)
    ?_ ?_ ?_
  · intro g hg
    simp only [Finset.mem_filter, q297, Finset.mem_univ, true_and] at hg ⊢
    rcases hg with ⟨hz, hno⟩
    intro i hi
    have h1 : (g i : ℕ) ≠ 0 := fun heq => hno ⟨i, heq⟩
    have h2 : (g ⟨(i : ℕ) + 1, hi⟩ : ℕ) ≠ 0 := fun heq => hno ⟨⟨(i : ℕ) + 1, hi⟩, heq⟩
    have hstep := hz i hi
    by_cases hev : Even (i : ℕ)
    · simp only [if_pos hev] at hstep ⊢
      exact Fin.le_def.mpr (Nat.sub_le_sub_right hstep 1)
    · simp only [if_neg hev] at hstep ⊢
      exact Fin.le_def.mpr (Nat.sub_le_sub_right hstep 1)
  · intro g₁ hg₁ g₂ hg₂ h
    simp only [Finset.mem_filter, q297, Finset.mem_univ, true_and] at hg₁ hg₂
    ext i
    have h1 : (g₁ i : ℕ) ≠ 0 := fun heq => hg₁.2 ⟨i, heq⟩
    have h2 : (g₂ i : ℕ) ≠ 0 := fun heq => hg₂.2 ⟨i, heq⟩
    have hv := congrArg (fun (f : Fin n → Fin (m - 1)) => (f i : ℕ)) h
    dsimp at hv
    omega
  · intro g' hg'
    simp only [Finset.mem_filter, q297, Finset.mem_univ, true_and] at hg'
    refine ⟨fun i => ⟨(g' i : ℕ) + 1, by have := (g' i).isLt; omega⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, q297, Finset.mem_univ, true_and]
      refine ⟨?_, ?_⟩
      · intro i hi
        have hstep := hg' i hi
        by_cases hev : Even (i : ℕ)
        · simp only [if_pos hev] at hstep ⊢
          exact Fin.le_def.mpr (Nat.add_le_add_right hstep 1)
        · simp only [if_neg hev] at hstep ⊢
          exact Fin.le_def.mpr (Nat.add_le_add_right hstep 1)
      · rintro ⟨i, hi⟩
        change (g' i : ℕ) + 1 = 0 at hi
        omega
    · ext i
      exact Nat.add_sub_cancel (g' i : ℕ) 1

private def q307 {n m j : ℕ} (hm : 1 ≤ m) (hj : 2 * j < n)
    (p : (Fin (2 * j) → Fin (m - 1)) × (Fin (n - 1 - 2 * j) → Fin m))
    (i : Fin n) : Fin m :=
  if h1 : (i : ℕ) < 2 * j then
    ⟨(p.1 ⟨i.val, h1⟩ : ℕ) + 1, by
      have hi := (p.1 ⟨i.val, h1⟩).isLt
      omega⟩
  else if h2 : (i : ℕ) = 2 * j then
    ⟨0, hm⟩
  else
    Fin.rev (p.2 ⟨i.val - (2 * j + 1), by
      have hi := i.isLt
      omega⟩)

private lemma q308 {n m j : ℕ} (hm : 1 ≤ m) (hj : 2 * j < n)
    (p : (Fin (2 * j) → Fin (m - 1)) × (Fin (n - 1 - 2 * j) → Fin m))
    {i : Fin n} (h : (i : ℕ) < 2 * j) :
    (q307 hm hj p i : ℕ) = (p.1 ⟨i.val, h⟩ : ℕ) + 1 := by
  rw [q307, dif_pos h]

private lemma q309 {n m j : ℕ} (hm : 1 ≤ m) (hj : 2 * j < n)
    (p : (Fin (2 * j) → Fin (m - 1)) × (Fin (n - 1 - 2 * j) → Fin m))
    {i : Fin n} (h : (i : ℕ) = 2 * j) :
    (q307 hm hj p i : ℕ) = 0 := by
  rw [q307, dif_neg (by omega), dif_pos h]

private lemma q310 {n m j : ℕ} (hm : 1 ≤ m) (hj : 2 * j < n)
    (p : (Fin (2 * j) → Fin (m - 1)) × (Fin (n - 1 - 2 * j) → Fin m))
    {i : Fin n} (h : 2 * j < (i : ℕ)) :
    q307 hm hj p i = Fin.rev (p.2 ⟨i.val - (2 * j + 1), by have := i.isLt; omega⟩) := by
  rw [q307, dif_neg (by omega), dif_neg (by omega)]

private lemma q311 {n m j : ℕ} (hm : 1 ≤ m) (hj : 2 * j < n) :
    ((q297 n m).filter
      (fun g => (∃ (i : Fin n), (g i : ℕ) = 0) ∧ q301 g / 2 = j)).card =
      q298 (2 * j) (m - 1) * q298 (n - 1 - 2 * j) m := by
  rw [q298, q298, ← Finset.card_product]
  refine (Finset.card_bij
    (fun (p : (Fin (2 * j) → Fin (m - 1)) × (Fin (n - 1 - 2 * j) → Fin m)) _ =>
      q307 hm hj p)
    ?_ ?_ ?_).symm
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_filter, q297,
      Finset.mem_univ, true_and] at hp ⊢
    rcases hp with ⟨hp1, hp2⟩
    have hex : ∃ (i : Fin n), (q307 hm hj p i : ℕ) = 0 :=
      ⟨⟨2 * j, hj⟩, q309 hm hj p (by dsimp)⟩
    refine ⟨?_, hex, ?_⟩
    · intro i hi
      by_cases h1 : (i : ℕ) + 1 < 2 * j
      · have h0 : (i : ℕ) < 2 * j := by omega
        have hstep := hp1 ⟨i.val, h0⟩ (by dsimp; omega)
        have hidx1 : ((⟨(i : ℕ) + 1, hi⟩ : Fin n) : ℕ) < 2 * j := h1
        by_cases hev : Even (i : ℕ)
        · simp only [if_pos hev] at hstep ⊢
          rw [Fin.le_def, q308 hm hj p h0, q308 hm hj p hidx1]
          exact Nat.add_le_add_right hstep 1
        · simp only [if_neg hev] at hstep ⊢
          rw [Fin.le_def, q308 hm hj p h0, q308 hm hj p hidx1]
          exact Nat.add_le_add_right hstep 1
      · by_cases h2 : (i : ℕ) + 1 = 2 * j
        · have hodd : ¬ Even (i : ℕ) := by rw [Nat.even_iff]; omega
          have heq2 : ((⟨(i : ℕ) + 1, hi⟩ : Fin n) : ℕ) = 2 * j := h2
          simp only [if_neg hodd]
          rw [Fin.le_def, q309 hm hj p heq2]
          exact Nat.zero_le _
        · by_cases h3 : (i : ℕ) = 2 * j
          · have hev : Even (i : ℕ) := by rw [Nat.even_iff]; omega
            simp only [if_pos hev]
            rw [Fin.le_def, q309 hm hj p h3]
            exact Nat.zero_le _
          · have hgt1 : 2 * j < (i : ℕ) := by omega
            have hgt2 : 2 * j < ((⟨(i : ℕ) + 1, hi⟩ : Fin n) : ℕ) := by dsimp; omega
            have hstep := hp2 ⟨i.val - (2 * j + 1), by omega⟩ (by dsimp; omega)
            have hidx : (⟨(⟨i.val - (2 * j + 1), by omega⟩ : Fin (n - 1 - 2 * j)).val + 1,
                by dsimp; omega⟩ : Fin (n - 1 - 2 * j)) =
                ⟨(i.val + 1) - (2 * j + 1), by omega⟩ := by
              ext; dsimp; omega
            rw [hidx] at hstep
            have hpar : Even (i : ℕ) ↔ ¬ Even (i.val - (2 * j + 1)) := by
              rw [Nat.even_iff, Nat.even_iff]
              omega
            by_cases hev : Even (i : ℕ)
            · have hne : ¬ Even (i.val - (2 * j + 1)) := hpar.mp hev
              simp only [if_neg hne] at hstep
              simp only [if_pos hev]
              rw [q310 hm hj p hgt1, q310 hm hj p hgt2]
              exact Fin.rev_le_rev.mpr hstep
            · have hevr : Even (i.val - (2 * j + 1)) := by
                by_contra hcon
                exact hev (hpar.mpr hcon)
              simp only [if_pos hevr] at hstep
              simp only [if_neg hev]
              rw [q310 hm hj p hgt1, q310 hm hj p hgt2]
              exact Fin.rev_le_rev.mpr hstep
    · have hfind : Fin.find (fun (i : Fin n) => (q307 hm hj p i : ℕ) = 0) hex =
          ⟨2 * j, hj⟩ := by
        refine le_antisymm ?_ ?_
        · by_contra hgt
          rw [not_le] at hgt
          exact Fin.find_min hex hgt (q309 hm hj p (by dsimp))
        · rw [← not_lt]
          intro hlt
          have hspec := Fin.find_spec hex
          have hlt' : (Fin.find (fun (i : Fin n) => (q307 hm hj p i : ℕ) = 0) hex : ℕ) < 2 * j :=
            Fin.lt_def.mp hlt
          rw [q308 hm hj p hlt'] at hspec
          omega
      simp only [q301, dif_pos hex, hfind]
      omega
  · intro p₁ _ p₂ _ h
    ext k
    · have hk := k.isLt
      have hv := congrArg (fun (f : Fin n → Fin m) => (f ⟨k.val, by omega⟩ : ℕ)) h
      rw [q307, dif_pos hk, q307, dif_pos hk] at hv
      dsimp at hv
      omega
    · have hk := k.isLt
      have hv := congrArg (fun (f : Fin n → Fin m) => f ⟨2 * j + 1 + k.val, by omega⟩) h
      have hn1 : ¬ (2 * j + 1 + (k : ℕ) < 2 * j) := by omega
      have hn2 : ¬ (2 * j + 1 + (k : ℕ) = 2 * j) := by omega
      rw [q307, dif_neg hn1, dif_neg hn2, q307, dif_neg hn1, dif_neg hn2] at hv
      have hv' := Fin.rev_inj.mp hv
      have hidx : (⟨2 * j + 1 + (k : ℕ) - (2 * j + 1), by omega⟩ : Fin (n - 1 - 2 * j)) = k := by
        ext; dsimp; omega
      rw [hidx] at hv'
      exact Fin.val_eq_of_eq hv'
  · intro g hg
    simp only [Finset.mem_filter, q297, Finset.mem_univ, true_and] at hg
    rcases hg with ⟨hz, hex, hdiv⟩
    have hev := q305 hz hex
    have hfz : q301 g = 2 * j := by
      rcases hev with ⟨r, hr⟩
      omega
    let p₁ : Fin (2 * j) → Fin (m - 1) := fun k =>
      ⟨(g ⟨k.val, by have hk := k.isLt; omega⟩ : ℕ) - 1, by
        have hk := k.isLt
        have hg_lt := (g ⟨k.val, by omega⟩).isLt
        have hne : (g ⟨k.val, by omega⟩ : ℕ) ≠ 0 :=
          q304 g hex (k := ⟨k.val, by omega⟩) (by dsimp; omega)
        omega⟩
    let p₂ : Fin (n - 1 - 2 * j) → Fin m := fun k =>
      Fin.rev (g ⟨2 * j + 1 + k.val, by have hk := k.isLt; omega⟩)
    refine ⟨(p₁, p₂), ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_filter, q297, Finset.mem_univ, true_and]
      refine ⟨?_, ?_⟩
      · intro k hk
        have hklt := k.isLt
        have hne1 : (g ⟨k.val, by omega⟩ : ℕ) ≠ 0 :=
          q304 g hex (k := ⟨k.val, by omega⟩) (by dsimp; omega)
        have hne2 : (g ⟨k.val + 1, by omega⟩ : ℕ) ≠ 0 :=
          q304 g hex (k := ⟨k.val + 1, by omega⟩) (by dsimp; omega)
        have hstep := hz ⟨k.val, by omega⟩ (by dsimp; omega)
        have hidx : (⟨(⟨k.val, by omega⟩ : Fin n).val + 1, by dsimp; omega⟩ : Fin n) =
            ⟨k.val + 1, by omega⟩ := rfl
        rw [hidx] at hstep
        dsimp [p₁]
        by_cases hevk : Even (k : ℕ)
        · simp only [if_pos hevk] at hstep ⊢
          exact Fin.le_def.mpr (Nat.sub_le_sub_right hstep 1)
        · simp only [if_neg hevk] at hstep ⊢
          exact Fin.le_def.mpr (Nat.sub_le_sub_right hstep 1)
      · intro k hk
        have hklt := k.isLt
        have hstep := hz ⟨2 * j + 1 + k.val, by omega⟩ (by dsimp; omega)
        have hpar : Even (2 * j + 1 + k.val) ↔ ¬ Even (k : ℕ) := by
          rw [Nat.even_iff, Nat.even_iff]
          omega
        have hidx : (⟨(⟨2 * j + 1 + k.val, by omega⟩ : Fin n).val + 1, by dsimp; omega⟩ : Fin n) =
            ⟨2 * j + 1 + (k.val + 1), by omega⟩ := by
          ext; dsimp; omega
        rw [hidx] at hstep
        dsimp [p₂]
        by_cases hevk : Even (k : ℕ)
        · have hne : ¬ Even (2 * j + 1 + k.val) := fun h => (hpar.mp h) hevk
          simp only [if_neg hne] at hstep
          simp only [if_pos hevk]
          exact Fin.rev_le_rev.mpr hstep
        · have hev2 : Even (2 * j + 1 + k.val) := hpar.mpr hevk
          simp only [if_pos hev2] at hstep
          simp only [if_neg hevk]
          exact Fin.rev_le_rev.mpr hstep
    · funext i
      by_cases h1 : (i : ℕ) < 2 * j
      · have hne : (g i : ℕ) ≠ 0 := q304 g hex (by rw [hfz]; exact h1)
        rw [q307, dif_pos h1]
        apply Fin.ext
        dsimp [p₁]
        have hgi : g ⟨i.val, by omega⟩ = g i := congrArg g (Fin.eta i _)
        rw [hgi]
        omega
      · by_cases h2 : (i : ℕ) = 2 * j
        · have hidx : i = ⟨q301 g, q302 g hex⟩ := by
            ext; dsimp; omega
          have hgi : (g i : ℕ) = (g ⟨q301 g, q302 g hex⟩ : ℕ) :=
            congrArg (fun (x : Fin n) => (g x : ℕ)) hidx
          rw [q307, dif_neg h1, dif_pos h2]
          apply Fin.ext
          dsimp
          rw [hgi, q303 g hex]
        · have hi := i.isLt
          rw [q307, dif_neg h1, dif_neg h2]
          dsimp only [p₂]
          rw [Fin.rev_rev]
          congr 1
          ext; dsimp; omega

lemma q312 {n m : ℕ} (hm : 1 ≤ m) :
    q298 n m = q298 n (m - 1) +
      ∑ j ∈ Finset.range ((n + 1) / 2), q298 (2 * j) (m - 1) * q298 (n - 1 - 2 * j) m := by
  have hsplit : q298 n m =
      ((q297 n m).filter (fun g => ¬ ∃ (i : Fin n), (g i : ℕ) = 0)).card +
      ((q297 n m).filter (fun g => ∃ (i : Fin n), (g i : ℕ) = 0)).card := by
    rw [q298, add_comm]
    exact (Finset.card_filter_add_card_filter_not (s := q297 n m)
      (fun g => ∃ (i : Fin n), (g i : ℕ) = 0)).symm
  rw [hsplit, q306 n m hm]
  congr 1
  have hmaps : Set.MapsTo (fun g => q301 g / 2)
      (((q297 n m).filter (fun g => ∃ (i : Fin n), (g i : ℕ) = 0)) : Set (Fin n → Fin m))
      ((Finset.range ((n + 1) / 2)) : Set ℕ) := by
    intro g hg
    simp only [Finset.mem_coe, Finset.mem_filter, q297, Finset.mem_univ, true_and,
      Finset.mem_range] at hg ⊢
    have hlt := q302 g hg.2
    have hev := q305 hg.1 hg.2
    rcases hev with ⟨r, hr⟩
    omega
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [Finset.mem_range] at hj
  have hj2 : 2 * j < n := by omega
  rw [← q311 hm hj2]
  congr 1
  ext g
  simp only [Finset.mem_filter, q297, Finset.mem_univ, true_and]
  tauto

private noncomputable def q313 {n m : ℕ} (g : Fin n → Fin m) : ℕ :=
  if h : ∃ (i : Fin n), (g i : ℕ) = m - 1 then
    (Fin.find (fun (i : Fin n) => (g i : ℕ) = m - 1) h : ℕ)
  else 0

private lemma q314 {n m : ℕ} (g : Fin n → Fin m)
    (h : ∃ (i : Fin n), (g i : ℕ) = m - 1) : q313 g < n := by
  simp only [q313, dif_pos h]
  exact (Fin.find (fun (i : Fin n) => (g i : ℕ) = m - 1) h).isLt

private lemma q315 {n m : ℕ} (g : Fin n → Fin m)
    (h : ∃ (i : Fin n), (g i : ℕ) = m - 1) :
    (g ⟨q313 g, q314 g h⟩ : ℕ) = m - 1 := by
  simp only [q313, dif_pos h, Fin.eta]
  exact Fin.find_spec h

private lemma q316 {n m : ℕ} (g : Fin n → Fin m)
    (h : ∃ (i : Fin n), (g i : ℕ) = m - 1) {k : Fin n}
    (hk : (k : ℕ) < q313 g) : (g k : ℕ) ≠ m - 1 := by
  simp only [q313, dif_pos h] at hk
  exact Fin.find_min h (Fin.lt_def.mpr hk)

private lemma q317 {n m : ℕ} {g : Fin n → Fin m} (hg : q296 g)
    (h : ∃ (i : Fin n), (g i : ℕ) = m - 1) (hpos : 0 < q313 g) :
    ¬ Even (q313 g) := by
  intro hev
  have hodd_prev : ¬ Even (q313 g - 1) := by
    rw [Nat.even_iff] at hev ⊢
    omega
  have hlt_n : q313 g < n := q314 g h
  have hprev_lt : q313 g - 1 < n := by omega
  have hstep := hg ⟨q313 g - 1, hprev_lt⟩ (by dsimp; omega)
  simp only [if_neg hodd_prev] at hstep
  have hidx : (⟨q313 g - 1 + 1, by omega⟩ : Fin n) = ⟨q313 g, hlt_n⟩ := by
    ext; dsimp; omega
  rw [hidx] at hstep
  have hle : (g ⟨q313 g, hlt_n⟩ : ℕ) ≤ (g ⟨q313 g - 1, hprev_lt⟩ : ℕ) := hstep
  rw [q315 g h] at hle
  have hlt_m := (g ⟨q313 g - 1, hprev_lt⟩).isLt
  have hne := q316 g h (k := ⟨q313 g - 1, hprev_lt⟩) (by dsimp; omega)
  omega

private lemma q318 (n m : ℕ) (hm : 1 ≤ m) :
    ((q297 n m).filter (fun g => ¬ ∃ (i : Fin n), (g i : ℕ) = m - 1)).card =
      q298 n (m - 1) := by
  rw [q298]
  refine Finset.card_bij
    (fun (g : Fin n → Fin m) hg (i : Fin n) =>
      ⟨(g i : ℕ), by
        simp only [Finset.mem_filter, q297, Finset.mem_univ, true_and] at hg
        have hi := (g i).isLt
        have hne : (g i : ℕ) ≠ m - 1 := fun heq => hg.2 ⟨i, heq⟩
        omega⟩)
    ?_ ?_ ?_
  · intro g hg
    simp only [Finset.mem_filter, q297, Finset.mem_univ, true_and] at hg ⊢
    rcases hg with ⟨hz, _⟩
    intro i hi
    have hstep := hz i hi
    by_cases hev : Even (i : ℕ)
    · simp only [if_pos hev] at hstep ⊢
      exact Fin.le_def.mpr hstep
    · simp only [if_neg hev] at hstep ⊢
      exact Fin.le_def.mpr hstep
  · intro g₁ _ g₂ _ h
    ext i
    exact congrArg (fun (f : Fin n → Fin (m - 1)) => (f i : ℕ)) h
  · intro g' hg'
    simp only [Finset.mem_filter, q297, Finset.mem_univ, true_and] at hg'
    refine ⟨fun i => ⟨(g' i : ℕ), by have := (g' i).isLt; omega⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, q297, Finset.mem_univ, true_and]
      refine ⟨?_, ?_⟩
      · intro i hi
        have hstep := hg' i hi
        by_cases hev : Even (i : ℕ)
        · simp only [if_pos hev] at hstep ⊢
          exact Fin.le_def.mpr hstep
        · simp only [if_neg hev] at hstep ⊢
          exact Fin.le_def.mpr hstep
      · rintro ⟨i, hi⟩
        have := (g' i).isLt
        change (g' i : ℕ) = m - 1 at hi
        omega
    · ext i
      rfl

private def q319 {n m : ℕ} (hm : 1 ≤ m) (g₂ : Fin (n - 2) → Fin m)
    (i : Fin n) : Fin m :=
  if h : (i : ℕ) < 2 then ⟨m - 1, by omega⟩
  else g₂ ⟨i.val - 2, by have hi := i.isLt; omega⟩

private lemma q320 {n m : ℕ} (hm : 1 ≤ m) (g₂ : Fin (n - 2) → Fin m)
    {i : Fin n} (h : (i : ℕ) < 2) :
    (q319 hm g₂ i : ℕ) = m - 1 := by
  rw [q319, dif_pos h]

private lemma q321 {n m : ℕ} (hm : 1 ≤ m) (g₂ : Fin (n - 2) → Fin m)
    {i : Fin n} (h : 2 ≤ (i : ℕ)) :
    q319 hm g₂ i = g₂ ⟨i.val - 2, by have := i.isLt; omega⟩ := by
  rw [q319, dif_neg (by omega)]

private lemma q322 {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) :
    ((q297 n m).filter
      (fun g => (∃ (i : Fin n), (g i : ℕ) = m - 1) ∧ q313 g = 0)).card =
      q298 (n - 2) m := by
  rw [q298]
  refine (Finset.card_bij (fun g₂ _ => q319 hm g₂) ?_ ?_ ?_).symm
  · intro g₂ hg₂
    simp only [Finset.mem_filter, q297, Finset.mem_univ, true_and] at hg₂ ⊢
    have hex : ∃ (i : Fin n), (q319 hm g₂ i : ℕ) = m - 1 :=
      ⟨⟨0, by omega⟩, q320 hm g₂ (by dsimp; omega)⟩
    have hfind : Fin.find (fun (i : Fin n) => (q319 hm g₂ i : ℕ) = m - 1) hex =
        ⟨0, by omega⟩ := by
      refine le_antisymm ?_ (Fin.le_def.mpr (Nat.zero_le _))
      by_contra hgt
      rw [not_le] at hgt
      exact Fin.find_min hex hgt (q320 hm g₂ (by dsimp; omega))
    refine ⟨?_, hex, ?_⟩
    · intro i hi
      by_cases h0 : (i : ℕ) = 0
      · have hev : Even (i : ℕ) := by rw [Nat.even_iff]; omega
        have hlt1 : (i : ℕ) < 2 := by omega
        have hlt2 : ((⟨(i : ℕ) + 1, hi⟩ : Fin n) : ℕ) < 2 := by dsimp; omega
        simp only [if_pos hev]
        rw [Fin.le_def, q320 hm g₂ hlt1, q320 hm g₂ hlt2]
      · by_cases h1 : (i : ℕ) = 1
        · have hodd : ¬ Even (i : ℕ) := by rw [Nat.even_iff]; omega
          have hn2 : 2 ≤ ((⟨(i : ℕ) + 1, hi⟩ : Fin n) : ℕ) := by dsimp; omega
          simp only [if_neg hodd]
          rw [Fin.le_def, q321 hm g₂ hn2, q320 hm g₂ (by omega)]
          exact Nat.le_sub_one_of_lt (g₂ _).isLt
        · have hge2 : 2 ≤ (i : ℕ) := by omega
          have hge2' : 2 ≤ ((⟨(i : ℕ) + 1, hi⟩ : Fin n) : ℕ) := by dsimp; omega
          have hstep := hg₂ ⟨i.val - 2, by omega⟩ (by dsimp; omega)
          have hidx : (⟨(⟨i.val - 2, by omega⟩ : Fin (n - 2)).val + 1, by dsimp; omega⟩ : Fin (n - 2)) =
              ⟨(i.val + 1) - 2, by omega⟩ := by
            ext; dsimp; omega
          rw [hidx] at hstep
          have hpar : Even (i : ℕ) ↔ Even (i.val - 2) := by
            rw [Nat.even_iff, Nat.even_iff]
            omega
          by_cases hev : Even (i : ℕ)
          · have hev2 : Even (i.val - 2) := hpar.mp hev
            simp only [if_pos hev2] at hstep
            simp only [if_pos hev]
            rw [q321 hm g₂ hge2, q321 hm g₂ hge2']
            exact hstep
          · have hne : ¬ Even (i.val - 2) := fun h => hev (hpar.mpr h)
            simp only [if_neg hne] at hstep
            simp only [if_neg hev]
            rw [q321 hm g₂ hge2, q321 hm g₂ hge2']
            exact hstep
    · simp only [q313, dif_pos hex, hfind, Fin.val_mk]
  · intro g₁ _ g₂ _ h
    ext k
    have hk := k.isLt
    have hn2 : ¬ (k.val + 2 < 2) := by omega
    have hv := congrArg (fun (f : Fin n → Fin m) => f ⟨k.val + 2, by omega⟩) h
    rw [q319, dif_neg hn2, q319, dif_neg hn2] at hv
    have hidx : (⟨k.val + 2 - 2, by omega⟩ : Fin (n - 2)) = k := by
      ext; dsimp; omega
    rw [hidx] at hv
    exact Fin.val_eq_of_eq hv
  · intro g hg
    simp only [Finset.mem_filter, q297, Finset.mem_univ, true_and] at hg
    rcases hg with ⟨hz, hex, hfm⟩
    have hg0 : (g ⟨0, by omega⟩ : ℕ) = m - 1 := by
      have hs := q315 g hex
      have hidx : (⟨q313 g, q314 g hex⟩ : Fin n) = ⟨0, by omega⟩ := by
        ext; exact hfm
      rwa [hidx] at hs
    have hg1 : (g ⟨1, by omega⟩ : ℕ) = m - 1 := by
      have hstep := hz ⟨0, by omega⟩ (by dsimp; omega)
      simp only [if_pos Even.zero] at hstep
      have hle : (g ⟨0, by omega⟩ : ℕ) ≤ (g ⟨1, by omega⟩ : ℕ) := hstep
      have hlt := (g ⟨1, by omega⟩).isLt
      omega
    refine ⟨fun k => g ⟨k.val + 2, by have hk := k.isLt; omega⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, q297, Finset.mem_univ, true_and]
      intro k hk
      have hklt := k.isLt
      have hstep := hz ⟨k.val + 2, by omega⟩ (by dsimp; omega)
      have hpar : Even (k.val + 2) ↔ Even (k : ℕ) := by
        rw [Nat.even_iff, Nat.even_iff]
        omega
      have hidx : (⟨(⟨k.val + 2, by omega⟩ : Fin n).val + 1, by dsimp; omega⟩ : Fin n) =
          ⟨(k.val + 1) + 2, by omega⟩ := Fin.ext (Nat.add_right_comm k.val 2 1)
      rw [hidx] at hstep
      by_cases hevk : Even (k : ℕ)
      · have hev2 : Even (k.val + 2) := hpar.mpr hevk
        simp only [if_pos hev2] at hstep
        simp only [if_pos hevk]
        exact hstep
      · have hne : ¬ Even (k.val + 2) := fun h => hevk (hpar.mp h)
        simp only [if_neg hne] at hstep
        simp only [if_neg hevk]
        exact hstep
    · funext i
      by_cases hlt2 : (i : ℕ) < 2
      · rw [q319, dif_pos hlt2]
        apply Fin.ext
        dsimp
        have hcas : (i : ℕ) = 0 ∨ (i : ℕ) = 1 := by omega
        rcases hcas with h0 | h1
        · have hi0 : i = ⟨0, by omega⟩ := by ext; exact h0
          rw [hi0]
          exact hg0.symm
        · have hi1 : i = ⟨1, by omega⟩ := by ext; exact h1
          rw [hi1]
          exact hg1.symm
      · have hi := i.isLt
        rw [q319, dif_neg hlt2]
        congr 1
        ext; dsimp; omega

private def q323 {n m j : ℕ} (hm : 1 ≤ m) (hj : 2 * j + 1 < n)
    (p : (Fin (2 * j + 1) → Fin (m - 1)) × (Fin (n - 1 - (2 * j + 1)) → Fin m))
    (i : Fin n) : Fin m :=
  if h1 : (i : ℕ) < 2 * j + 1 then
    ⟨(p.1 ⟨i.val, h1⟩ : ℕ), by
      have hi := (p.1 ⟨i.val, h1⟩).isLt
      omega⟩
  else if h2 : (i : ℕ) = 2 * j + 1 then
    ⟨m - 1, by omega⟩
  else
    p.2 ⟨i.val - (2 * j + 2), by
      have hi := i.isLt
      omega⟩

private lemma q324 {n m j : ℕ} (hm : 1 ≤ m) (hj : 2 * j + 1 < n)
    (p : (Fin (2 * j + 1) → Fin (m - 1)) × (Fin (n - 1 - (2 * j + 1)) → Fin m))
    {i : Fin n} (h : (i : ℕ) < 2 * j + 1) :
    (q323 hm hj p i : ℕ) = (p.1 ⟨i.val, h⟩ : ℕ) := by
  rw [q323, dif_pos h]

private lemma q325 {n m j : ℕ} (hm : 1 ≤ m) (hj : 2 * j + 1 < n)
    (p : (Fin (2 * j + 1) → Fin (m - 1)) × (Fin (n - 1 - (2 * j + 1)) → Fin m))
    {i : Fin n} (h : (i : ℕ) = 2 * j + 1) :
    (q323 hm hj p i : ℕ) = m - 1 := by
  rw [q323, dif_neg (by omega), dif_pos h]

private lemma q326 {n m j : ℕ} (hm : 1 ≤ m) (hj : 2 * j + 1 < n)
    (p : (Fin (2 * j + 1) → Fin (m - 1)) × (Fin (n - 1 - (2 * j + 1)) → Fin m))
    {i : Fin n} (h : 2 * j + 1 < (i : ℕ)) :
    q323 hm hj p i = p.2 ⟨i.val - (2 * j + 2), by have := i.isLt; omega⟩ := by
  rw [q323, dif_neg (by omega), dif_neg (by omega)]

private lemma q327 {n m j : ℕ} (hm : 1 ≤ m) (hj : 2 * j + 1 < n) :
    ((q297 n m).filter
      (fun g => (∃ (i : Fin n), (g i : ℕ) = m - 1) ∧ 0 < q313 g ∧
        q313 g / 2 = j)).card =
      q298 (2 * j + 1) (m - 1) * q298 (n - 1 - (2 * j + 1)) m := by
  rw [q298, q298, ← Finset.card_product]
  refine (Finset.card_bij
    (fun (p : (Fin (2 * j + 1) → Fin (m - 1)) × (Fin (n - 1 - (2 * j + 1)) → Fin m)) _ =>
      q323 hm hj p)
    ?_ ?_ ?_).symm
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_filter, q297,
      Finset.mem_univ, true_and] at hp ⊢
    rcases hp with ⟨hp1, hp2⟩
    have hex : ∃ (i : Fin n), (q323 hm hj p i : ℕ) = m - 1 :=
      ⟨⟨2 * j + 1, hj⟩, q325 hm hj p (by dsimp)⟩
    have hfind : Fin.find (fun (i : Fin n) => (q323 hm hj p i : ℕ) = m - 1) hex =
        ⟨2 * j + 1, hj⟩ := by
      refine le_antisymm ?_ ?_
      · by_contra hgt
        rw [not_le] at hgt
        exact Fin.find_min hex hgt (q325 hm hj p (by dsimp))
      · rw [← not_lt]
        intro hlt
        have hspec := Fin.find_spec hex
        have hlt' : (Fin.find (fun (i : Fin n) => (q323 hm hj p i : ℕ) = m - 1) hex : ℕ) <
            2 * j + 1 := Fin.lt_def.mp hlt
        rw [q324 hm hj p hlt'] at hspec
        have hbd := (p.1 ⟨(Fin.find _ hex : ℕ), hlt'⟩).isLt
        omega
    refine ⟨?_, hex, ?_, ?_⟩
    · intro i hi
      by_cases h1 : (i : ℕ) + 1 < 2 * j + 1
      · have h0 : (i : ℕ) < 2 * j + 1 := by omega
        have hstep := hp1 ⟨i.val, h0⟩ (by dsimp; omega)
        have h1' : ((⟨(i : ℕ) + 1, hi⟩ : Fin n) : ℕ) < 2 * j + 1 := h1
        by_cases hev : Even (i : ℕ)
        · simp only [if_pos hev] at hstep ⊢
          rw [Fin.le_def, q324 hm hj p h0, q324 hm hj p h1']
          exact hstep
        · simp only [if_neg hev] at hstep ⊢
          rw [Fin.le_def, q324 hm hj p h0, q324 hm hj p h1']
          exact hstep
      · by_cases h2 : (i : ℕ) + 1 = 2 * j + 1
        · have h0 : (i : ℕ) < 2 * j + 1 := by omega
          have hev : Even (i : ℕ) := by rw [Nat.even_iff]; omega
          have heq2 : ((⟨(i : ℕ) + 1, hi⟩ : Fin n) : ℕ) = 2 * j + 1 := h2
          simp only [if_pos hev]
          rw [Fin.le_def, q324 hm hj p h0, q325 hm hj p heq2]
          have hbd := (p.1 ⟨i.val, h0⟩).isLt
          omega
        · by_cases h3 : (i : ℕ) = 2 * j + 1
          · have hodd : ¬ Even (i : ℕ) := by rw [Nat.even_iff]; omega
            have hgt2 : 2 * j + 1 < ((⟨(i : ℕ) + 1, hi⟩ : Fin n) : ℕ) := by dsimp; omega
            simp only [if_neg hodd]
            rw [Fin.le_def, q325 hm hj p h3, q326 hm hj p hgt2]
            exact Nat.le_sub_one_of_lt (p.2 _).isLt
          · have hgt1 : 2 * j + 1 < (i : ℕ) := by omega
            have hgt2 : 2 * j + 1 < ((⟨(i : ℕ) + 1, hi⟩ : Fin n) : ℕ) := by dsimp; omega
            have hstep := hp2 ⟨i.val - (2 * j + 2), by omega⟩ (by dsimp; omega)
            have hidx : (⟨(⟨i.val - (2 * j + 2), by omega⟩ : Fin (n - 1 - (2 * j + 1))).val + 1,
                by dsimp; omega⟩ : Fin (n - 1 - (2 * j + 1))) =
                ⟨(i.val + 1) - (2 * j + 2), by omega⟩ := by
              ext; dsimp; omega
            rw [hidx] at hstep
            have hpar : Even (i : ℕ) ↔ Even (i.val - (2 * j + 2)) := by
              rw [Nat.even_iff, Nat.even_iff]
              omega
            by_cases hev : Even (i : ℕ)
            · have hev2 : Even (i.val - (2 * j + 2)) := hpar.mp hev
              simp only [if_pos hev2] at hstep
              simp only [if_pos hev]
              rw [q326 hm hj p hgt1, q326 hm hj p hgt2]
              exact hstep
            · have hne : ¬ Even (i.val - (2 * j + 2)) := fun h => hev (hpar.mpr h)
              simp only [if_neg hne] at hstep
              simp only [if_neg hev]
              rw [q326 hm hj p hgt1, q326 hm hj p hgt2]
              exact hstep
    · simp only [q313, dif_pos hex, hfind]
      omega
    · simp only [q313, dif_pos hex, hfind]
      omega
  · intro p₁ _ p₂ _ h
    ext k
    · have hk := k.isLt
      have hv := congrArg (fun (f : Fin n → Fin m) => (f ⟨k.val, by omega⟩ : ℕ)) h
      rw [q323, dif_pos hk, q323, dif_pos hk] at hv
      exact hv
    · have hk := k.isLt
      have hv := congrArg (fun (f : Fin n → Fin m) => f ⟨2 * j + 2 + k.val, by omega⟩) h
      have hn1 : ¬ (2 * j + 2 + (k : ℕ) < 2 * j + 1) := by omega
      have hn2 : ¬ (2 * j + 2 + (k : ℕ) = 2 * j + 1) := by omega
      rw [q323, dif_neg hn1, dif_neg hn2, q323, dif_neg hn1, dif_neg hn2] at hv
      have hidx : (⟨2 * j + 2 + (k : ℕ) - (2 * j + 2), by omega⟩ : Fin (n - 1 - (2 * j + 1))) = k := by
        ext; dsimp; omega
      rw [hidx] at hv
      exact Fin.val_eq_of_eq hv
  · intro g hg
    simp only [Finset.mem_filter, q297, Finset.mem_univ, true_and] at hg
    rcases hg with ⟨hz, hex, hpos, hdiv⟩
    have hodd := q317 hz hex hpos
    have hfm : q313 g = 2 * j + 1 := by
      rw [Nat.even_iff] at hodd
      omega
    let p₁ : Fin (2 * j + 1) → Fin (m - 1) := fun k =>
      ⟨(g ⟨k.val, by have hk := k.isLt; omega⟩ : ℕ), by
        have hk := k.isLt
        have hg_lt := (g ⟨k.val, by omega⟩).isLt
        have hne : (g ⟨k.val, by omega⟩ : ℕ) ≠ m - 1 :=
          q316 g hex (k := ⟨k.val, by omega⟩) (by dsimp; omega)
        omega⟩
    let p₂ : Fin (n - 1 - (2 * j + 1)) → Fin m := fun k =>
      g ⟨2 * j + 2 + k.val, by have hk := k.isLt; omega⟩
    refine ⟨(p₁, p₂), ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_filter, q297, Finset.mem_univ, true_and]
      refine ⟨?_, ?_⟩
      · intro k hk
        have hklt := k.isLt
        have hstep := hz ⟨k.val, by omega⟩ (by dsimp; omega)
        have hidx : (⟨(⟨k.val, by omega⟩ : Fin n).val + 1, by dsimp; omega⟩ : Fin n) =
            ⟨k.val + 1, by omega⟩ := rfl
        rw [hidx] at hstep
        dsimp [p₁]
        by_cases hev : Even (k : ℕ)
        · simp only [if_pos hev] at hstep ⊢
          exact Fin.le_def.mpr hstep
        · simp only [if_neg hev] at hstep ⊢
          exact Fin.le_def.mpr hstep
      · intro k hk
        have hklt := k.isLt
        have hstep := hz ⟨2 * j + 2 + k.val, by omega⟩ (by dsimp; omega)
        have hidx : (⟨(⟨2 * j + 2 + k.val, by omega⟩ : Fin n).val + 1, by dsimp; omega⟩ : Fin n) =
            ⟨2 * j + 2 + (k.val + 1), by omega⟩ := by
          ext; dsimp; omega
        rw [hidx] at hstep
        have hpar : Even (2 * j + 2 + k.val) ↔ Even (k : ℕ) := by
          rw [Nat.even_iff, Nat.even_iff]
          omega
        dsimp [p₂]
        by_cases hevk : Even (k : ℕ)
        · have hev2 : Even (2 * j + 2 + k.val) := hpar.mpr hevk
          simp only [if_pos hev2] at hstep
          simp only [if_pos hevk]
          exact hstep
        · have hne : ¬ Even (2 * j + 2 + k.val) := fun h => hevk (hpar.mp h)
          simp only [if_neg hne] at hstep
          simp only [if_neg hevk]
          exact hstep
    · funext i
      by_cases h1 : (i : ℕ) < 2 * j + 1
      · rw [q323, dif_pos h1]
      · by_cases h2 : (i : ℕ) = 2 * j + 1
        · have hidx : i = ⟨q313 g, q314 g hex⟩ := by
            ext; dsimp; omega
          have hgi : (g i : ℕ) = (g ⟨q313 g, q314 g hex⟩ : ℕ) :=
            congrArg (fun (x : Fin n) => (g x : ℕ)) hidx
          rw [q323, dif_neg h1, dif_pos h2]
          apply Fin.ext
          dsimp
          rw [hgi, q315 g hex]
        · have hi := i.isLt
          rw [q323, dif_neg h1, dif_neg h2]
          dsimp only [p₂]
          congr 1
          ext; dsimp; omega

lemma q328 {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) :
    q298 n m = q298 n (m - 1) + q298 (n - 2) m +
      ∑ j ∈ Finset.range (n / 2),
        q298 (2 * j + 1) (m - 1) * q298 (n - 1 - (2 * j + 1)) m := by
  have hsplit1 : q298 n m =
      ((q297 n m).filter (fun g => ¬ ∃ (i : Fin n), (g i : ℕ) = m - 1)).card +
      ((q297 n m).filter (fun g => ∃ (i : Fin n), (g i : ℕ) = m - 1)).card := by
    rw [q298, add_comm]
    exact (Finset.card_filter_add_card_filter_not (s := q297 n m)
      (fun g => ∃ (i : Fin n), (g i : ℕ) = m - 1)).symm
  have hsplit2 :
      ((q297 n m).filter (fun g => ∃ (i : Fin n), (g i : ℕ) = m - 1)).card =
      ((q297 n m).filter
        (fun g => (∃ (i : Fin n), (g i : ℕ) = m - 1) ∧ q313 g = 0)).card +
      ((q297 n m).filter
        (fun g => (∃ (i : Fin n), (g i : ℕ) = m - 1) ∧ 0 < q313 g)).card := by
    have h0 := (Finset.card_filter_add_card_filter_not
      (s := (q297 n m).filter (fun g => ∃ (i : Fin n), (g i : ℕ) = m - 1))
      (fun g => q313 g = 0)).symm
    rw [h0]
    congr 1
    · congr 1
      ext g
      simp only [Finset.mem_filter]
      tauto
    · congr 1
      ext g
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨hg, hex⟩, h0'⟩
        exact ⟨hg, hex, by omega⟩
      · rintro ⟨hg, hex, h0'⟩
        exact ⟨⟨hg, hex⟩, by omega⟩
  rw [hsplit1, hsplit2, q318 n m hm, q322 hn hm, ← add_assoc]
  congr 1
  have hmaps : Set.MapsTo (fun g => q313 g / 2)
      (((q297 n m).filter
        (fun g => (∃ (i : Fin n), (g i : ℕ) = m - 1) ∧ 0 < q313 g)) : Set (Fin n → Fin m))
      ((Finset.range (n / 2)) : Set ℕ) := by
    intro g hg
    simp only [Finset.mem_coe, Finset.mem_filter, q297, Finset.mem_univ, true_and,
      Finset.mem_range] at hg ⊢
    have hlt := q314 g hg.2.1
    have hodd := q317 hg.1 hg.2.1 hg.2.2
    rw [Nat.even_iff] at hodd
    omega
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [Finset.mem_range] at hj
  have hj2 : 2 * j + 1 < n := by omega
  rw [← q327 hm hj2]
  congr 1
  ext g
  simp only [Finset.mem_filter, q297, Finset.mem_univ, true_and]
  tauto

lemma q329 {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) :
    (q298 (n - 2) m : ℤ) =
      ∑ k ∈ Finset.range n,
        (-1 : ℤ) ^ k * (q298 k (m - 1) : ℤ) * (q298 (n - 1 - k) m : ℤ) := by
  have hev_sum :
      (∑ k ∈ (Finset.range n).filter Even,
        (-1 : ℤ) ^ k * (q298 k (m - 1) : ℤ) * (q298 (n - 1 - k) m : ℤ)) =
      ∑ j ∈ Finset.range ((n + 1) / 2),
        (q298 (2 * j) (m - 1) : ℤ) * (q298 (n - 1 - 2 * j) m : ℤ) := by
    refine (Finset.sum_bij (fun j _ => 2 * j) ?_ ?_ ?_ ?_).symm
    · intro j hj
      simp only [Finset.mem_range] at hj
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, even_two_mul j⟩
    · intro a₁ _ a₂ _ h
      omega
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk
      rcases hk.2 with ⟨r, hr⟩
      refine ⟨r, ?_, by omega⟩
      simp only [Finset.mem_range]
      omega
    · intro j _
      have hpow : (-1 : ℤ) ^ (2 * j) = 1 := by
        rw [pow_mul]
        norm_num
      rw [hpow, one_mul]
  have hodd_sum :
      (∑ k ∈ (Finset.range n).filter (fun k => ¬ Even k),
        (-1 : ℤ) ^ k * (q298 k (m - 1) : ℤ) * (q298 (n - 1 - k) m : ℤ)) =
      - ∑ j ∈ Finset.range (n / 2),
        (q298 (2 * j + 1) (m - 1) : ℤ) * (q298 (n - 1 - (2 * j + 1)) m : ℤ) := by
    rw [← Finset.sum_neg_distrib]
    refine (Finset.sum_bij (fun j _ => 2 * j + 1) ?_ ?_ ?_ ?_).symm
    · intro j hj
      simp only [Finset.mem_range] at hj
      simp only [Finset.mem_filter, Finset.mem_range, Nat.even_iff]
      exact ⟨by omega, by omega⟩
    · intro a₁ _ a₂ _ h
      omega
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range, Nat.even_iff] at hk
      refine ⟨k / 2, ?_, by omega⟩
      simp only [Finset.mem_range]
      omega
    · intro j _
      have hpow : (-1 : ℤ) ^ (2 * j + 1) = -1 := by
        rw [pow_add, pow_mul]
        norm_num
      rw [hpow]
      ring
  have hsplit :
      (∑ k ∈ Finset.range n,
        (-1 : ℤ) ^ k * (q298 k (m - 1) : ℤ) * (q298 (n - 1 - k) m : ℤ)) =
      (∑ k ∈ (Finset.range n).filter Even,
        (-1 : ℤ) ^ k * (q298 k (m - 1) : ℤ) * (q298 (n - 1 - k) m : ℤ)) +
      (∑ k ∈ (Finset.range n).filter (fun k => ¬ Even k),
        (-1 : ℤ) ^ k * (q298 k (m - 1) : ℤ) * (q298 (n - 1 - k) m : ℤ)) :=
    (Finset.sum_filter_add_sum_filter_not (Finset.range n) Even _).symm
  have h2 := congrArg (Nat.cast (R := ℤ)) (q312 (n := n) (m := m) hm)
  have h1 := congrArg (Nat.cast (R := ℤ)) (q328 hn hm)
  push_cast at h1 h2
  rw [hsplit, hev_sum, hodd_sum]
  omega

/-! Stage 2: Jacobi permutations and q330 = q298 -/

noncomputable def q330 (n m : ℕ) : ℕ :=
  if n = 0 then 1
  else ∑ γ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).filter q268,
    Nat.choose (m + n - 1 - permDes γ⁻¹) n

lemma q331 {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) : permDes σ < n := by
  have hsub : (Finset.univ : Finset (Fin n)).filter
      (fun (i : Fin n) => ∃ h : (i : ℕ) + 1 < n, σ ⟨(i : ℕ) + 1, h⟩ < σ i) ⊆
      (Finset.univ : Finset (Fin n)).erase ⟨n - 1, by omega⟩ := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rcases hi with ⟨h, _⟩
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    intro heq
    have hv := congrArg Fin.val heq
    dsimp at hv
    omega
  have hle : permDes σ ≤ ((Finset.univ : Finset (Fin n)).erase ⟨n - 1, by omega⟩).card :=
    Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin] at hle
  omega

private noncomputable def q332 {n : ℕ} (q114 : Fin n → Prop) (i : Fin n) : ℕ :=
  ((Finset.univ : Finset (Fin n)).filter (fun (j : Fin n) => (j : ℕ) < (i : ℕ) ∧ ¬ q114 j)).card

private lemma q333 {n : ℕ} (hn : 1 ≤ n) (q114 : Fin n → Prop) :
    q332 q114 ⟨0, hn⟩ = 0 := by
  have hempty : (Finset.univ : Finset (Fin n)).filter
      (fun (j : Fin n) => (j : ℕ) < (⟨0, hn⟩ : Fin n).val ∧ ¬ q114 j) = ∅ := by
    ext j
    simp
  rw [q332, hempty, Finset.card_empty]

private lemma q334 {n : ℕ} (q114 : Fin n → Prop) {i : Fin n} (hi : (i : ℕ) + 1 < n) :
    q332 q114 ⟨(i : ℕ) + 1, hi⟩ = q332 q114 i + if q114 i then 0 else 1 := by
  by_cases hPi : q114 i
  · rw [if_pos hPi, add_zero, q332, q332]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hlt, hnp⟩
      refine ⟨?_, hnp⟩
      by_contra hge
      have heq : j = i := by ext; omega
      rw [heq] at hnp
      exact hnp hPi
    · rintro ⟨hlt, hnp⟩
      exact ⟨by omega, hnp⟩
  · rw [if_neg hPi]
    have hnot : i ∉ (Finset.univ : Finset (Fin n)).filter
        (fun (j : Fin n) => (j : ℕ) < (i : ℕ) ∧ ¬ q114 j) := by
      simp
    have hins : (Finset.univ : Finset (Fin n)).filter
        (fun (j : Fin n) => (j : ℕ) < (⟨(i : ℕ) + 1, hi⟩ : Fin n).val ∧ ¬ q114 j) =
        insert i ((Finset.univ : Finset (Fin n)).filter
          (fun (j : Fin n) => (j : ℕ) < (i : ℕ) ∧ ¬ q114 j)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨hlt, hnp⟩
        by_cases heq : (j : ℕ) = (i : ℕ)
        · left; exact Fin.ext heq
        · right; exact ⟨by omega, hnp⟩
      · rintro (rfl | ⟨hlt, hnp⟩)
        · exact ⟨by omega, hPi⟩
        · exact ⟨by omega, hnp⟩
    rw [q332, hins, Finset.card_insert_of_notMem hnot, q332]

private lemma q335 {n : ℕ} (q114 : Fin n → Prop) (i : Fin n) :
    q332 q114 i ≤ (i : ℕ) := by
  have hsub : (Finset.univ : Finset (Fin n)).filter
      (fun (j : Fin n) => (j : ℕ) < (i : ℕ) ∧ ¬ q114 j) ⊆
      (Finset.univ : Finset (Fin n)).filter (fun (j : Fin n) => (j : ℕ) < (i : ℕ)) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hj.1
  have hcard : ((Finset.univ : Finset (Fin n)).filter (fun (j : Fin n) => (j : ℕ) < (i : ℕ))).card =
      (i : ℕ) := by
    conv_rhs => rw [← Finset.card_range (i : ℕ)]
    refine Finset.card_bij (fun (j : Fin n) _ => (j : ℕ)) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hj ⊢
      exact hj
    · intro j₁ _ j₂ _ h
      exact Fin.ext h
    · intro k hk
      simp only [Finset.mem_range] at hk
      have hi := i.isLt
      exact ⟨⟨k, Nat.lt_trans hk hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, rfl⟩
  calc q332 q114 i
      ≤ ((Finset.univ : Finset (Fin n)).filter (fun (j : Fin n) => (j : ℕ) < (i : ℕ))).card :=
        Finset.card_le_card hsub
    _ = (i : ℕ) := hcard

private lemma q336 {n : ℕ} (hn : 1 ≤ n) (q114 : Fin n → Prop)
    (hP : ∀ (i : Fin n), q114 i → (i : ℕ) + 1 < n) :
    q332 q114 ⟨n - 1, by omega⟩ + ((Finset.univ : Finset (Fin n)).filter q114).card = n - 1 := by
  let s := (Finset.univ : Finset (Fin n)).filter (fun (j : Fin n) => (j : ℕ) < n - 1)
  have hs_card : s.card = n - 1 := by
    rw [← Finset.card_range (n - 1)]
    refine Finset.card_bij (fun (j : Fin n) _ => (j : ℕ)) ?_ ?_ ?_
    · intro j hj
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp [hj]
    · intro j₁ _ j₂ _ h
      exact Fin.ext h
    · intro k hk
      simp only [Finset.mem_range] at hk
      exact ⟨⟨k, by omega⟩, by simp [s, hk], rfl⟩
  have hs_split := Finset.card_filter_add_card_filter_not (s := s) q114
  have h1 : s.filter (fun (j : Fin n) => ¬ q114 j) =
      (Finset.univ : Finset (Fin n)).filter
        (fun (j : Fin n) => (j : ℕ) < (⟨n - 1, by omega⟩ : Fin n).val ∧ ¬ q114 j) := by
    ext j
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
  have h2 : s.filter q114 = (Finset.univ : Finset (Fin n)).filter q114 := by
    ext j
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨by have := hP j h; omega, h⟩⟩
  rw [h1, h2] at hs_split
  rw [q332, add_comm]
  exact hs_split.trans hs_card

private lemma q337 {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (q114 : Fin n → Prop) (hP : ∀ (i : Fin n), q114 i → (i : ℕ) + 1 < n) :
    ((Finset.univ : Finset (Fin n → Fin m)).filter
      (fun a => Monotone a ∧ ∀ (i : Fin n), q114 i → ∀ (h : (i : ℕ) + 1 < n),
        a i < a ⟨(i : ℕ) + 1, h⟩)).card =
      Nat.choose (m + n - 1 - ((Finset.univ : Finset (Fin n)).filter q114).card) n := by
  let d := ((Finset.univ : Finset (Fin n)).filter q114).card
  have hd_le : d ≤ n - 1 := by
    have hlast := q336 hn q114 hP
    have hcd : ((Finset.univ : Finset (Fin n)).filter q114).card = d := rfl
    rw [hcd] at hlast
    omega
  rw [← Finset.card_range (m + n - 1 - d), ← Finset.card_powersetCard n]
  let hValid : ∀ (a : Fin n → Fin m),
      Monotone a ∧ (∀ (i : Fin n), q114 i → ∀ (h : (i : ℕ) + 1 < n), a i < a ⟨(i : ℕ) + 1, h⟩) →
      StrictMono (fun (i : Fin n) => (a i : ℕ) + q332 q114 i) := by
    intro a ha
    obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    have hi : (i.castSucc : ℕ) + 1 < n' + 1 := by simp
    have hidx : (⟨(i.castSucc : ℕ) + 1, hi⟩ : Fin (n' + 1)) = i.succ := by
      ext; simp
    have hsucc := q334 q114 hi
    rw [hidx] at hsucc
    rw [hsucc]
    by_cases hPi : q114 i.castSucc
    · have hlt := ha.2 i.castSucc hPi hi
      rw [hidx] at hlt
      have hlt' : (a i.castSucc : ℕ) < (a i.succ : ℕ) := Fin.lt_def.mp hlt
      simp only [if_pos hPi, add_zero]
      omega
    · have hle : a i.castSucc ≤ a i.succ := ha.1 (Fin.castSucc_le_succ i)
      have hle' : (a i.castSucc : ℕ) ≤ (a i.succ : ℕ) := hle
      simp only [if_neg hPi]
      omega
  refine Finset.card_bij
    (fun (a : Fin n → Fin m) _ =>
      (Finset.univ : Finset (Fin n)).image (fun (i : Fin n) => (a i : ℕ) + q332 q114 i))
    ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    have hsm := hValid a ha
    simp only [Finset.mem_powersetCard]
    refine ⟨?_, ?_⟩
    · intro y hy
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hy
      rcases hy with ⟨i, rfl⟩
      simp only [Finset.mem_range]
      have hlast_le : i ≤ ⟨n - 1, by omega⟩ := Fin.le_def.mpr (by have := i.isLt; dsimp; omega)
      have hmono := hsm.monotone hlast_le
      have hval := (a ⟨n - 1, by omega⟩).isLt
      have hnd := q336 hn q114 hP
      have hcd : ((Finset.univ : Finset (Fin n)).filter q114).card = d := rfl
      rw [hcd] at hnd
      change (a i : ℕ) + q332 q114 i ≤ (a ⟨n - 1, by omega⟩ : ℕ) + q332 q114 ⟨n - 1, by omega⟩ at hmono
      omega
    · rw [Finset.card_image_of_injective _ hsm.injective, Finset.card_fin]
  · intro a₁ ha₁ a₂ ha₂ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha₁ ha₂
    have hsm1 := hValid a₁ ha₁
    have hsm2 := hValid a₂ ha₂
    let S := (Finset.univ : Finset (Fin n)).image
      (fun (i : Fin n) => (a₁ i : ℕ) + q332 q114 i)
    let e₁ : Fin n ≃o S := hsm1.orderIsoOfSurjective
      (fun (i : Fin n) => ⟨(a₁ i : ℕ) + q332 q114 i, by simp [S]⟩)
      (by
        rintro ⟨y, hy⟩
        simp only [S, Finset.mem_image, Finset.mem_univ, true_and] at hy
        rcases hy with ⟨i, rfl⟩
        exact ⟨i, rfl⟩)
    let e₂ : Fin n ≃o S := hsm2.orderIsoOfSurjective
      (fun (i : Fin n) => ⟨(a₂ i : ℕ) + q332 q114 i, by
        have hmem : (a₂ i : ℕ) + q332 q114 i ∈
            (Finset.univ : Finset (Fin n)).image (fun (j : Fin n) => (a₂ j : ℕ) + q332 q114 j) := by
          simp
        rw [← h] at hmem
        exact hmem⟩)
      (by
        rintro ⟨y, hy⟩
        have hy' : y ∈ (Finset.univ : Finset (Fin n)).image
            (fun (j : Fin n) => (a₂ j : ℕ) + q332 q114 j) := by
          rw [← h]; exact hy
        simp only [Finset.mem_image, Finset.mem_univ, true_and] at hy'
        rcases hy' with ⟨i, rfl⟩
        exact ⟨i, rfl⟩)
    have heq : e₁ = e₂ := Subsingleton.elim e₁ e₂
    ext i
    have hi := congrArg (fun (e : Fin n ≃o S) => (e i : ℕ)) heq
    have hi' : (a₁ i : ℕ) + q332 q114 i = (a₂ i : ℕ) + q332 q114 i := hi
    omega
  · intro S hS
    simp only [Finset.mem_powersetCard] at hS
    rcases hS with ⟨hSsub, hScard⟩
    let e : Fin n ≃o S := S.orderIsoOfFin hScard
    let b : Fin n → ℕ := fun i => (e i : ℕ)
    have hb_sm : StrictMono b := fun i j hij => e.strictMono hij
    have hb_lt : ∀ (i : Fin n), b i < m + n - 1 - d := by
      intro i
      have hmem : b i ∈ S := (e i).2
      have hmem' := hSsub hmem
      simp only [Finset.mem_range] at hmem'
      exact hmem'
    have hstep_le : ∀ (k : ℕ) (hk : k + 1 < n),
        b ⟨k, by omega⟩ + (if q114 ⟨k, by omega⟩ then 0 else 1) ≤ b ⟨k + 1, hk⟩ := by
      intro k hk
      have hlt : b ⟨k, by omega⟩ < b ⟨k + 1, hk⟩ := hb_sm (Fin.lt_def.mpr (by dsimp; omega))
      split_ifs <;> omega
    have hb_ge_nd : ∀ (k : ℕ) (hk : k < n), q332 q114 ⟨k, hk⟩ ≤ b ⟨k, hk⟩ := by
      intro k
      induction k with
      | zero =>
        intro hk
        rw [q333 hk q114]
        exact Nat.zero_le _
      | succ k ih =>
        intro hk
        have ih' := ih (by omega)
        have hsucc := q334 q114 (i := ⟨k, by omega⟩) hk
        have hidx : (⟨(⟨k, by omega⟩ : Fin n).val + 1, hk⟩ : Fin n) = ⟨k + 1, hk⟩ := rfl
        rw [hidx] at hsucc
        rw [hsucc]
        have hst := hstep_le k hk
        omega
    have hb_diff_mono : ∀ (i j : Fin n), i ≤ j →
        b i - q332 q114 i ≤ b j - q332 q114 j := by
      intro i j hij
      have hdiff : ∀ (dlt : ℕ) (k : ℕ) (hk : k + dlt < n),
          b ⟨k, by omega⟩ - q332 q114 ⟨k, by omega⟩ ≤
          b ⟨k + dlt, hk⟩ - q332 q114 ⟨k + dlt, hk⟩ := by
        intro dlt
        induction dlt with
        | zero =>
          intro k hk
          simp
        | succ dlt ih =>
          intro k hk
          have h1 := ih k (by omega)
          have hst := hstep_le (k + dlt) hk
          have hidx_b : (⟨k + dlt + 1, hk⟩ : Fin n) = ⟨k + (dlt + 1), hk⟩ :=
            Fin.ext (Nat.add_assoc k dlt 1)
          rw [hidx_b] at hst
          have hsucc := q334 q114 (i := ⟨k + dlt, by omega⟩) hk
          have hidx : (⟨(⟨k + dlt, by omega⟩ : Fin n).val + 1, hk⟩ : Fin n) =
              ⟨k + (dlt + 1), hk⟩ := by
            ext; dsimp; omega
          rw [hidx] at hsucc
          have hge1 := hb_ge_nd (k + dlt) (by omega)
          have h2 : b ⟨k + dlt, by omega⟩ - q332 q114 ⟨k + dlt, by omega⟩ ≤
              b ⟨k + (dlt + 1), hk⟩ - q332 q114 ⟨k + (dlt + 1), hk⟩ := by
            rw [hsucc]
            omega
          exact le_trans h1 h2
      have hle_val : (i : ℕ) ≤ (j : ℕ) := hij
      have hj_eq : j = ⟨i.val + (j.val - i.val), by have := j.isLt; omega⟩ := by
        ext; dsimp; omega
      have hres := hdiff (j.val - i.val) i.val (by have := j.isLt; omega)
      rw [← hj_eq] at hres
      exact hres
    let a : Fin n → Fin m := fun i =>
      ⟨b i - q332 q114 i, by
        have hlast := hb_diff_mono i ⟨n - 1, by omega⟩ (Fin.le_def.mpr (by have := i.isLt; dsimp; omega))
        have hbl := hb_lt ⟨n - 1, by omega⟩
        have hge_last := hb_ge_nd (n - 1) (by omega)
        have hnd := q336 hn q114 hP
        have hcd : ((Finset.univ : Finset (Fin n)).filter q114).card = d := rfl
        rw [hcd] at hnd
        omega⟩
    refine ⟨a, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, ?_⟩
      · intro i j hij
        exact Fin.le_def.mpr (hb_diff_mono i j hij)
      · intro i hPi hi
        have hlt : b i < b ⟨(i : ℕ) + 1, hi⟩ := hb_sm (Fin.lt_def.mpr (by dsimp; omega))
        have hsucc := q334 q114 hi
        rw [if_pos hPi, add_zero] at hsucc
        have hge := hb_ge_nd i.val i.isLt
        have hge' := hb_ge_nd ((i : ℕ) + 1) hi
        simp only [Fin.eta] at hge
        apply Fin.lt_def.mpr
        change b i - q332 q114 i < b ⟨(i : ℕ) + 1, hi⟩ - q332 q114 ⟨(i : ℕ) + 1, hi⟩
        rw [hsucc]
        omega
    · have himg : (Finset.univ : Finset (Fin n)).image
          (fun (i : Fin n) => (a i : ℕ) + q332 q114 i) =
          (Finset.univ : Finset (Fin n)).image b := by
        refine Finset.image_congr fun i _ => ?_
        have hge := hb_ge_nd i.val i.isLt
        simp only [Fin.eta] at hge
        dsimp [a]
        omega
      rw [himg]
      ext y
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩
        exact (e i).2
      · intro hy
        exact ⟨e.symm ⟨y, hy⟩, by simp [b]⟩

def q338 {n m : ℕ} (p : Equiv.Perm (Fin n) × (Fin n → Fin m)) : Prop :=
  q268 p.1 ∧ Monotone p.2 ∧
    ∀ (i : Fin n) (h : (i : ℕ) + 1 < n),
      p.1⁻¹ ⟨(i : ℕ) + 1, h⟩ < p.1⁻¹ i → p.2 i < p.2 ⟨(i : ℕ) + 1, h⟩

noncomputable def q339 (n m : ℕ) :
    Finset (Equiv.Perm (Fin n) × (Fin n → Fin m)) :=
  Finset.univ.filter q338

lemma q340 (m : ℕ) : (q339 0 m).card = 1 := by
  have h : q339 0 m = Finset.univ := by
    ext ⟨γ, a⟩
    simp only [q339, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    refine ⟨?_, ?_, ?_⟩
    · simp [q268, q267]
    · intro i _ _; exact Fin.elim0 i
    · intro i _; exact Fin.elim0 i
  rw [h, Finset.card_univ, Fintype.card_prod, Fintype.card_perm, Fintype.card_fin]
  simp

lemma q341 {n : ℕ} (hn : 1 ≤ n) : (q339 n 0).card = 0 := by
  have hempty : IsEmpty (Equiv.Perm (Fin n) × (Fin n → Fin 0)) :=
    ⟨fun p => Fin.elim0 (p.2 ⟨0, hn⟩)⟩
  simp [q339]

lemma q342 (n m : ℕ) : (q339 n m).card = q330 n m := by
  by_cases hn0 : n = 0
  · subst hn0
    rw [q340, q330, if_pos rfl]
  · have hn : 1 ≤ n := by omega
    rw [q330, if_neg hn0]
    by_cases hm0 : m = 0
    · subst hm0
      rw [q341 hn]
      symm
      refine Finset.sum_eq_zero fun γ _ => ?_
      have hlt := q331 hn γ⁻¹
      exact Nat.choose_eq_zero_of_lt (by omega)
    · have hm : 1 ≤ m := by omega
      have hmaps : Set.MapsTo Prod.fst (q339 n m : Set (Equiv.Perm (Fin n) × (Fin n → Fin m)))
          (((Finset.univ : Finset (Equiv.Perm (Fin n))).filter q268) : Set (Equiv.Perm (Fin n))) := by
        intro p hp
        simp only [Finset.mem_coe, q339, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact hp.1
      rw [Finset.card_eq_sum_card_fiberwise hmaps]
      refine Finset.sum_congr rfl fun γ hγ => ?_
      let q114 : Fin n → Prop := fun (i : Fin n) =>
        ∃ (h : (i : ℕ) + 1 < n), γ⁻¹ ⟨(i : ℕ) + 1, h⟩ < γ⁻¹ i
      have hP : ∀ (i : Fin n), q114 i → (i : ℕ) + 1 < n := fun _ h => h.1
      have hfib : {p ∈ q339 n m | p.1 = γ}.card =
          ((Finset.univ : Finset (Fin n → Fin m)).filter
            (fun a => Monotone a ∧ ∀ (i : Fin n), q114 i → ∀ (h : (i : ℕ) + 1 < n),
              a i < a ⟨(i : ℕ) + 1, h⟩)).card := by
        refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_filter, q339, Finset.mem_univ, true_and] at hp ⊢
          rcases hp with ⟨⟨_, hmo, hdes⟩, rfl⟩
          exact ⟨hmo, fun i hPi h => hdes i h (by rcases hPi with ⟨_, hlt⟩; exact hlt)⟩
        · intro p₁ hp₁ p₂ hp₂ h
          simp only [Finset.mem_filter] at hp₁ hp₂
          ext1
          · exact hp₁.2.trans hp₂.2.symm
          · exact h
        · intro a ha
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hγ
          refine ⟨(γ, a), ?_, rfl⟩
          simp only [Finset.mem_filter, q339, Finset.mem_univ, true_and]
          exact ⟨⟨hγ, ha.1, fun i hi hlt => ha.2 i ⟨hi, hlt⟩ hi⟩, trivial⟩
      have hdes_eq : permDes γ⁻¹ = (Finset.univ.filter q114).card := rfl
      rw [hfib, hdes_eq]
      convert q337 hn hm q114 hP

private lemma q343 (f : ℕ → ℕ) (l : List ℕ)
    (hf : ∀ a ∈ l, ∀ b ∈ l, a < b → f a < f b) :
    q267 (l.map f) ↔ q267 l := by
  induction hn_len : l.length using Nat.strong_induction_on generalizing l with
  | h k ih =>
    cases l with
    | nil => simp [q267]
    | cons x xs =>
      have hinj : ∀ a ∈ x :: xs, ∀ b ∈ x :: xs, f a = f b → a = b := by
        intro a ha b hb heq
        rcases lt_trichotomy a b with hlt | rfl | hgt
        · exfalso; exact absurd heq (ne_of_lt (hf a ha b hb hlt))
        · rfl
        · exfalso; exact absurd heq (ne_of_gt (hf b hb a ha hgt))
      have hlt_iff : ∀ a ∈ x :: xs, ∀ b ∈ x :: xs, f a < f b ↔ a < b := by
        intro a ha b hb
        refine ⟨fun hflt => ?_, hf a ha b hb⟩
        by_contra hnot
        rcases lt_or_eq_of_le (le_of_not_gt hnot) with hgt | rfl
        · exact lt_asymm hflt (hf b hb a ha hgt)
        · exact lt_irrefl _ hflt
      simp only [List.map_cons, q267]
      have hlen_eq : (f x :: xs.map f).length = (x :: xs).length := by simp
      constructor
      · rintro ⟨p, htake, hdrop, hev, hJt, hJd⟩
        let p' : Fin (x :: xs).length := ⟨p.val, by have := p.isLt; simp at this ⊢; omega⟩
        have hmem_p : (x :: xs)[p'.val] ∈ x :: xs := List.getElem_mem _
        have hget : (f x :: xs.map f)[p.val] = f (x :: xs)[p'.val] := by
          change ((x :: xs).map f)[p.val] = _
          exact List.getElem_map f
        have htake_eq : (f x :: xs.map f).take p.val = ((x :: xs).take p'.val).map f := by
          change ((x :: xs).map f).take p.val = _
          exact (List.map_take).symm
        have hdrop_eq : (f x :: xs.map f).drop (p.val + 1) = ((x :: xs).drop (p'.val + 1)).map f := by
          change ((x :: xs).map f).drop (p.val + 1) = _
          exact (List.map_drop).symm
        refine ⟨p', ?_, ?_, hev, ?_, ?_⟩
        · intro a ha
          have ha' := htake (f a) (by rw [htake_eq]; exact List.mem_map_of_mem ha)
          rw [hget] at ha'
          exact (hlt_iff _ hmem_p _ (List.mem_of_mem_take ha)).mp ha'
        · intro a ha
          have ha' := hdrop (f a) (by rw [hdrop_eq]; exact List.mem_map_of_mem ha)
          rw [hget] at ha'
          exact (hlt_iff _ hmem_p _ (List.mem_of_mem_drop ha)).mp ha'
        · rw [htake_eq] at hJt
          have hlt_len : ((x :: xs).take p'.val).length < k := by
            simp [← hn_len]; omega
          have hsub : ∀ a ∈ (x :: xs).take p'.val, ∀ b ∈ (x :: xs).take p'.val, a < b → f a < f b :=
            fun a ha b hb => hf a (List.mem_of_mem_take ha) b (List.mem_of_mem_take hb)
          exact (ih _ hlt_len _ hsub rfl).mp hJt
        · rw [hdrop_eq] at hJd
          have hlt_len : ((x :: xs).drop (p'.val + 1)).length < k := by
            simp only [List.length_drop, ← hn_len]; simp
          have hsub : ∀ a ∈ (x :: xs).drop (p'.val + 1),
              ∀ b ∈ (x :: xs).drop (p'.val + 1), a < b → f a < f b :=
            fun a ha b hb => hf a (List.mem_of_mem_drop ha) b (List.mem_of_mem_drop hb)
          exact (ih _ hlt_len _ hsub rfl).mp hJd
      · rintro ⟨p', htake, hdrop, hev, hJt, hJd⟩
        let p : Fin (f x :: xs.map f).length := ⟨p'.val, by have := p'.isLt; simp at this ⊢; omega⟩
        have hmem_p : (x :: xs)[p'.val] ∈ x :: xs := List.getElem_mem _
        have hget : (f x :: xs.map f)[p.val] = f (x :: xs)[p'.val] := by
          change ((x :: xs).map f)[p'.val] = _
          exact List.getElem_map f
        have htake_eq : (f x :: xs.map f).take p.val = ((x :: xs).take p'.val).map f := by
          change ((x :: xs).map f).take p'.val = _
          exact (List.map_take).symm
        have hdrop_eq : (f x :: xs.map f).drop (p.val + 1) = ((x :: xs).drop (p'.val + 1)).map f := by
          change ((x :: xs).map f).drop (p'.val + 1) = _
          exact (List.map_drop).symm
        refine ⟨p, ?_, ?_, hev, ?_, ?_⟩
        · intro a' ha'
          rw [htake_eq, List.mem_map] at ha'
          rcases ha' with ⟨a, ha, rfl⟩
          rw [hget]
          exact hf _ hmem_p _ (List.mem_of_mem_take ha) (htake a ha)
        · intro a' ha'
          rw [hdrop_eq, List.mem_map] at ha'
          rcases ha' with ⟨a, ha, rfl⟩
          rw [hget]
          exact hf _ hmem_p _ (List.mem_of_mem_drop ha) (hdrop a ha)
        · rw [htake_eq]
          have hlt_len : ((x :: xs).take p'.val).length < k := by
            simp [← hn_len]; omega
          have hsub : ∀ a ∈ (x :: xs).take p'.val, ∀ b ∈ (x :: xs).take p'.val, a < b → f a < f b :=
            fun a ha b hb => hf a (List.mem_of_mem_take ha) b (List.mem_of_mem_take hb)
          exact (ih _ hlt_len _ hsub rfl).mpr hJt
        · rw [hdrop_eq]
          have hlt_len : ((x :: xs).drop (p'.val + 1)).length < k := by
            simp only [List.length_drop, ← hn_len]; simp
          have hsub : ∀ a ∈ (x :: xs).drop (p'.val + 1),
              ∀ b ∈ (x :: xs).drop (p'.val + 1), a < b → f a < f b :=
            fun a ha b hb => hf a (List.mem_of_mem_drop ha) b (List.mem_of_mem_drop hb)
          exact (ih _ hlt_len _ hsub rfl).mpr hJd

private lemma q344 {α : Type*} (σ : Equiv.Perm α) (x : α) : σ⁻¹ (σ x) = x :=
  σ.symm_apply_apply x

private lemma q345 {α : Type*} (σ : Equiv.Perm α) (x : α) : σ (σ⁻¹ x) = x :=
  σ.apply_symm_apply x

private lemma q346 {n : ℕ} (hn : 1 ≤ n) (γ : Equiv.Perm (Fin n)) (hJn : q268 γ) :
    Even (γ⁻¹ ⟨0, hn⟩ : ℕ) ∧
    q267 (((List.finRange n).map fun (i : Fin n) => (γ i : ℕ)).take (γ⁻¹ ⟨0, hn⟩ : ℕ)) ∧
    q267 (((List.finRange n).map fun (i : Fin n) => (γ i : ℕ)).drop ((γ⁻¹ ⟨0, hn⟩ : ℕ) + 1)) := by
  let l := (List.finRange n).map fun (i : Fin n) => (γ i : ℕ)
  obtain ⟨n', hn'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hcons : l = (γ ⟨0, hn⟩ : ℕ) :: (List.finRange n').map (fun (k : Fin n') => (γ ⟨k.val + 1, by omega⟩ : ℕ)) := by
    dsimp [l]
    have hfr : List.finRange n = ⟨0, hn⟩ :: (List.finRange n').map (fun (k : Fin n') => ⟨k.val + 1, by omega⟩) := by
      refine List.ext_getElem ?_ ?_
      · simp [hn']
      · intro i hi1 hi2
        rcases i with _ | i
        · simp
        · simp [List.getElem_finRange]
    rw [hfr, List.map_cons, List.map_map]
    rfl
  have hJn' : q267 l := hJn
  rw [hcons, q267] at hJn'
  rcases hJn' with ⟨p, htake, hdrop, hev, hJt, hJd⟩
  let pv : ℕ := p.val
  have hp_lt : pv < n := by
    have := p.isLt
    change pv < ((γ ⟨0, hn⟩ : ℕ) :: (List.finRange n').map _).length at this
    simp only [List.length_cons, List.length_map, List.length_finRange] at this
    omega
  have hget_p : l[pv]'(by simp [l, hp_lt]) = ((γ ⟨0, hn⟩ : ℕ) :: (List.finRange n').map (fun (k : Fin n') => (γ ⟨k.val + 1, by omega⟩ : ℕ)))[p.val] := by
    simp only [hcons]; rfl
  have htake_l : l.take pv = ((γ ⟨0, hn⟩ : ℕ) :: (List.finRange n').map (fun (k : Fin n') => (γ ⟨k.val + 1, by omega⟩ : ℕ))).take p.val := by
    rw [hcons]
  have hdrop_l : l.drop (pv + 1) = ((γ ⟨0, hn⟩ : ℕ) :: (List.finRange n').map (fun (k : Fin n') => (γ ⟨k.val + 1, by omega⟩ : ℕ))).drop (p.val + 1) := by
    rw [hcons]
  have hzero_eq : pv = (γ⁻¹ ⟨0, hn⟩ : ℕ) := by
    let q := (γ⁻¹ ⟨0, hn⟩ : ℕ)
    have hq_lt : q < n := (γ⁻¹ ⟨0, hn⟩).isLt
    have hlq : l[q]'(by simp [l, hq_lt]) = 0 := by
      simp [l, List.getElem_finRange, q]
    by_contra hne
    have hlt_or : q < pv ∨ pv < q := by omega
    rcases hlt_or with hlt | hgt
    · have hmem : 0 ∈ l.take pv := by
        rw [← hlq, List.mem_iff_getElem]
        refine ⟨q, by simp [l]; omega, ?_⟩
        rw [List.getElem_take]
      rw [htake_l] at hmem
      have := htake 0 hmem
      omega
    · have hmem : 0 ∈ l.drop (pv + 1) := by
        rw [← hlq, List.mem_iff_getElem]
        refine ⟨q - (pv + 1), by simp [l]; omega, ?_⟩
        rw [List.getElem_drop]
        congr 1
        omega
      rw [hdrop_l] at hmem
      have := hdrop 0 hmem
      omega
  change Even pv at hev
  rw [hzero_eq] at hev htake_l hdrop_l
  refine ⟨hev, ?_, ?_⟩
  · rw [htake_l]; exact hJt
  · rw [hdrop_l]; exact hJd

private lemma q347 {n : ℕ} (hn : 1 ≤ n) (γ : Equiv.Perm (Fin n)) (j : ℕ)
    (hj : 2 * j < n) (hpos : (γ⁻¹ ⟨0, hn⟩ : ℕ) = 2 * j)
    (hJt : q267 (((List.finRange n).map fun (i : Fin n) => (γ i : ℕ)).take (2 * j)))
    (hJd : q267 (((List.finRange n).map fun (i : Fin n) => (γ i : ℕ)).drop (2 * j + 1))) :
    q268 γ := by
  let l := (List.finRange n).map fun (i : Fin n) => (γ i : ℕ)
  obtain ⟨n', hn'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hcons : l = (γ ⟨0, hn⟩ : ℕ) :: (List.finRange n').map (fun (k : Fin n') => (γ ⟨k.val + 1, by omega⟩ : ℕ)) := by
    dsimp [l]
    have hfr : List.finRange n = ⟨0, hn⟩ :: (List.finRange n').map (fun (k : Fin n') => ⟨k.val + 1, by omega⟩) := by
      refine List.ext_getElem ?_ ?_
      · simp [hn']
      · intro i hi1 hi2
        rcases i with _ | i
        · simp
        · simp [List.getElem_finRange]
    rw [hfr, List.map_cons, List.map_map]
    rfl
  have hget : l[2 * j]'(by simp [l]; exact hj) = 0 := by
    simp only [l, List.getElem_map, List.getElem_finRange, Fin.cast_mk]
    have hidx : (⟨2 * j, hj⟩ : Fin n) = γ⁻¹ ⟨0, hn⟩ := Fin.ext hpos.symm
    rw [hidx, q345]
  have htake_l : ∀ a ∈ l.take (2 * j), l[2 * j]'(by simp [l]; exact hj) < a := by
    intro a ha
    rw [hget]
    rw [List.mem_iff_getElem] at ha
    rcases ha with ⟨k, hk, rfl⟩
    rw [List.getElem_take]
    simp only [l, List.getElem_map, List.getElem_finRange, Fin.cast_mk]
    simp only [l, List.length_take, List.length_map, List.length_finRange] at hk
    have hne : γ ⟨k, by omega⟩ ≠ ⟨0, hn⟩ := by
      intro heq
      have hinv := congrArg (fun x => γ⁻¹ x) heq
      rw [q344] at hinv
      have hv := congrArg Fin.val hinv
      rw [hpos] at hv
      dsimp at hv
      omega
    exact Nat.pos_of_ne_zero (fun hz => hne (Fin.ext hz))
  have hdrop_l : ∀ a ∈ l.drop (2 * j + 1), l[2 * j]'(by simp [l]; exact hj) < a := by
    intro a ha
    rw [hget]
    rw [List.mem_iff_getElem] at ha
    rcases ha with ⟨k, hk, rfl⟩
    rw [List.getElem_drop]
    simp only [l, List.getElem_map, List.getElem_finRange, Fin.cast_mk]
    simp only [l, List.length_drop, List.length_map, List.length_finRange] at hk
    have hne : γ ⟨2 * j + 1 + k, by omega⟩ ≠ ⟨0, hn⟩ := by
      intro heq
      have hinv := congrArg (fun x => γ⁻¹ x) heq
      rw [q344] at hinv
      have hv := congrArg Fin.val hinv
      rw [hpos] at hv
      dsimp at hv
      omega
    exact Nat.pos_of_ne_zero (fun hz => hne (Fin.ext hz))
  change q267 l
  rw [hcons, q267]
  let p : Fin ((γ ⟨0, hn⟩ : ℕ) :: (List.finRange n').map (fun (k : Fin n') => (γ ⟨k.val + 1, by omega⟩ : ℕ))).length :=
    ⟨2 * j, by simp; omega⟩
  have hopt : ((γ ⟨0, hn⟩ : ℕ) :: (List.finRange n').map
      (fun (k : Fin n') => (γ ⟨k.val + 1, by omega⟩ : ℕ)))[2 * j]? = some 0 := by
    rw [← hcons, List.getElem?_eq_getElem (by simp [l]; exact hj), hget]
  have hj' : 2 * j < n'.succ := hn' ▸ hj
  have hlen_rhs : 2 * j < ((γ ⟨0, hn⟩ : ℕ) :: (List.finRange n').map
      (fun (k : Fin n') => (γ ⟨k.val + 1, by omega⟩ : ℕ))).length := by
    simp; exact Nat.le_of_lt_succ hj'
  have hget_rhs : ((γ ⟨0, hn⟩ : ℕ) :: (List.finRange n').map
      (fun (k : Fin n') => (γ ⟨k.val + 1, by omega⟩ : ℕ)))[2 * j]'hlen_rhs = 0 := by
    have h2 := List.getElem?_eq_getElem hlen_rhs
    rw [hopt] at h2
    exact Option.some.inj h2.symm
  refine ⟨p, ?_, ?_, even_two_mul j, ?_, ?_⟩
  · intro a ha
    dsimp only [p] at ha ⊢
    rw [← hcons] at ha
    have ha0 := htake_l a ha
    rw [hget] at ha0
    change _ < a
    rw [hget_rhs]
    exact ha0
  · intro a ha
    dsimp only [p] at ha ⊢
    rw [← hcons] at ha
    have ha0 := hdrop_l a ha
    rw [hget] at ha0
    change _ < a
    rw [hget_rhs]
    exact ha0
  · dsimp only [p]; rw [← hcons]; exact hJt
  · dsimp only [p]; rw [← hcons]; exact hJd

private lemma q348 {n m : ℕ} {γ : Equiv.Perm (Fin n)} {a : Fin n → Fin m}
    (ha : Monotone a)
    (hdes : ∀ (i : Fin n) (h : (i : ℕ) + 1 < n), γ⁻¹ ⟨(i : ℕ) + 1, h⟩ < γ⁻¹ i →
      a i < a ⟨(i : ℕ) + 1, h⟩)
    {x y : Fin n} (hxy : x < y) (heq : a x = a y) : γ⁻¹ x < γ⁻¹ y := by
  have hstep : ∀ (dlt : ℕ) (k : ℕ) (hk : k + dlt + 1 < n),
      a ⟨k, by omega⟩ = a ⟨k + dlt + 1, hk⟩ →
      γ⁻¹ ⟨k, by omega⟩ < γ⁻¹ ⟨k + dlt + 1, hk⟩ := by
    intro dlt
    induction dlt with
    | zero =>
      intro k hk haeq
      have hnot : ¬ γ⁻¹ ⟨k + 0 + 1, hk⟩ < γ⁻¹ ⟨k, by omega⟩ := by
        intro hlt
        have hlt_a := hdes ⟨k, by omega⟩ (by dsimp; omega) hlt
        have hidx : (⟨(⟨k, by omega⟩ : Fin n).val + 1, by dsimp; omega⟩ : Fin n) =
            ⟨k + 0 + 1, hk⟩ := by rfl
        rw [hidx, haeq] at hlt_a
        exact lt_irrefl _ hlt_a
      have hle : γ⁻¹ ⟨k, by omega⟩ ≤ γ⁻¹ ⟨k + 0 + 1, hk⟩ := le_of_not_gt hnot
      have hne : γ⁻¹ ⟨k, by omega⟩ ≠ γ⁻¹ ⟨k + 0 + 1, hk⟩ := by
        intro hinv
        have hv := congrArg Fin.val (γ⁻¹.injective hinv)
        dsimp at hv
        omega
      exact lt_of_le_of_ne hle hne
    | succ dlt ih =>
      intro k hk haeq
      let z : Fin n := ⟨k + dlt + 1, by omega⟩
      have hxz : ⟨k, by omega⟩ ≤ z := Fin.le_def.mpr (by dsimp [z]; omega)
      have hzy : z ≤ ⟨k + (dlt + 1) + 1, hk⟩ := Fin.le_def.mpr (by dsimp [z]; omega)
      have haz1 : a ⟨k, by omega⟩ = a z :=
        le_antisymm (ha hxz) (by rw [haeq]; exact ha hzy)
      have haz2 : a z = a ⟨k + (dlt + 1) + 1, hk⟩ := by
        rw [← haz1, haeq]
      have h1 := ih k (by omega) haz1
      have h2 : γ⁻¹ z < γ⁻¹ ⟨k + (dlt + 1) + 1, hk⟩ := by
        have hnot : ¬ γ⁻¹ ⟨k + (dlt + 1) + 1, hk⟩ < γ⁻¹ z := by
          intro hlt
          have hlt_a := hdes z (by dsimp [z]; omega) hlt
          have hidx : (⟨z.val + 1, by dsimp [z]; omega⟩ : Fin n) = ⟨k + (dlt + 1) + 1, hk⟩ := by
            ext; dsimp [z]; omega
          rw [hidx, ← haz2] at hlt_a
          exact lt_irrefl _ hlt_a
        have hle : γ⁻¹ z ≤ γ⁻¹ ⟨k + (dlt + 1) + 1, hk⟩ := le_of_not_gt hnot
        have hne : γ⁻¹ z ≠ γ⁻¹ ⟨k + (dlt + 1) + 1, hk⟩ := by
          intro hinv
          have hv := congrArg Fin.val (γ⁻¹.injective hinv)
          dsimp [z] at hv
          omega
        exact lt_of_le_of_ne hle hne
      exact lt_trans h1 h2
  have hlt_val : (x : ℕ) < (y : ℕ) := Fin.lt_def.mp hxy
  have hy_eq : y = ⟨x.val + (y.val - x.val - 1) + 1, by have := y.isLt; omega⟩ := by
    ext; dsimp; omega
  have hx_eq : x = ⟨x.val, by have := y.isLt; omega⟩ := rfl
  rw [hy_eq] at heq ⊢
  exact hstep (y.val - x.val - 1) x.val (by have := y.isLt; omega) heq

private lemma q349 (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) :
    ((q339 n m).filter (fun p => (p.2 ⟨0, hn⟩ : ℕ) ≠ 0)).card =
      (q339 n (m - 1)).card := by
  have : NeZero n := ⟨by omega⟩
  refine Finset.card_bij
    (fun p hp => (p.1, fun (i : Fin n) => ⟨(p.2 i : ℕ) - 1, by
      simp only [Finset.mem_filter, q339, Finset.mem_univ, true_and] at hp
      have hmo := hp.1.2.1 (Fin.zero_le i)
      have h0 : 0 < (p.2 ⟨0, hn⟩ : ℕ) := Nat.pos_of_ne_zero hp.2
      have hi := (p.2 i).isLt
      omega⟩))
    ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, q339, Finset.mem_univ, true_and] at hp ⊢
    rcases hp with ⟨⟨hJn, hmo, hdes⟩, hne0⟩
    refine ⟨hJn, ?_, ?_⟩
    · intro i j hij
      exact Fin.le_def.mpr (Nat.sub_le_sub_right (hmo hij) 1)
    · intro i hi hlt
      have hlt_a := hdes i hi hlt
      have h0 : 0 < (p.2 ⟨0, hn⟩ : ℕ) := Nat.pos_of_ne_zero hne0
      have hge1 : 1 ≤ (p.2 i : ℕ) := le_trans h0 (hmo (Fin.zero_le i))
      have hge2 : 1 ≤ (p.2 ⟨(i : ℕ) + 1, hi⟩ : ℕ) :=
        le_trans h0 (hmo (Fin.zero_le _))
      apply Fin.lt_def.mpr
      dsimp
      have hlt' : (p.2 i : ℕ) < (p.2 ⟨(i : ℕ) + 1, hi⟩ : ℕ) := Fin.lt_def.mp hlt_a
      omega
  · intro p₁ hp₁ p₂ hp₂ h
    simp only [Finset.mem_filter, q339, Finset.mem_univ, true_and] at hp₁ hp₂
    rcases Prod.mk.inj h with ⟨hf, hs⟩
    ext1
    · exact hf
    · funext i
      have hv := congrArg (fun (f : Fin n → Fin (m - 1)) => (f i : ℕ)) hs
      dsimp at hv
      have h1 : 1 ≤ (p₁.2 i : ℕ) := le_trans (Nat.pos_of_ne_zero hp₁.2) (hp₁.1.2.1 (Fin.zero_le i))
      have h2 : 1 ≤ (p₂.2 i : ℕ) := le_trans (Nat.pos_of_ne_zero hp₂.2) (hp₂.1.2.1 (Fin.zero_le i))
      exact Fin.ext (by omega)
  · intro q hq
    simp only [q339, Finset.mem_univ, Finset.mem_filter, true_and] at hq
    rcases hq with ⟨hJn, hmo, hdes⟩
    refine ⟨(q.1, fun (i : Fin n) => ⟨(q.2 i : ℕ) + 1, by have := (q.2 i).isLt; omega⟩), ?_, ?_⟩
    · simp only [Finset.mem_filter, q339, Finset.mem_univ, true_and]
      refine ⟨⟨hJn, ?_, ?_⟩, by dsimp; omega⟩
      · intro i j hij
        exact Fin.le_def.mpr (Nat.add_le_add_right (hmo hij) 1)
      · intro i hi hlt
        apply Fin.lt_def.mpr
        dsimp
        have hlt' : (q.2 i : ℕ) < (q.2 ⟨(i : ℕ) + 1, hi⟩ : ℕ) := Fin.lt_def.mp (hdes i hi hlt)
        omega
    · ext1
      · rfl
      · funext i
        exact Fin.ext (Nat.add_sub_cancel (q.2 i : ℕ) 1)

private def q350 {n₁ n₂ m : ℕ} (a₁ : Fin n₁ → Fin (m - 1)) (a₂ : Fin n₂ → Fin m) :
    Unit ⊕ Fin n₁ ⊕ Fin n₂ → ℕ ×ₗ (ℕ ×ₗ ℕ)
  | Sum.inl () => toLex (0, toLex (0, 0))
  | Sum.inr (Sum.inl i₁) => toLex ((a₁ i₁ : ℕ) + 1, toLex (1, i₁.val))
  | Sum.inr (Sum.inr i₂) => toLex ((a₂ i₂ : ℕ), toLex (2, i₂.val))

private lemma q351 {n₁ n₂ m : ℕ} (a₁ : Fin n₁ → Fin (m - 1)) (a₂ : Fin n₂ → Fin m) :
    Function.Injective (q350 a₁ a₂) := by
  rintro (_ | i₁ | i₂) (_ | j₁ | j₂) h <;> simp only [q350] at h
  · rfl
  · have h1 := Prod.ext_iff.mp (toLex.injective (Prod.ext_iff.mp (toLex.injective h)).2)
    omega
  · have h1 := Prod.ext_iff.mp (toLex.injective (Prod.ext_iff.mp (toLex.injective h)).2)
    omega
  · have h1 := Prod.ext_iff.mp (toLex.injective (Prod.ext_iff.mp (toLex.injective h)).2)
    omega
  · have h1 := Prod.ext_iff.mp (toLex.injective (Prod.ext_iff.mp (toLex.injective h)).2)
    congr 1; congr 1; exact Fin.ext h1.2
  · have h1 := Prod.ext_iff.mp (toLex.injective (Prod.ext_iff.mp (toLex.injective h)).2)
    omega
  · have h1 := Prod.ext_iff.mp (toLex.injective (Prod.ext_iff.mp (toLex.injective h)).2)
    omega
  · have h1 := Prod.ext_iff.mp (toLex.injective (Prod.ext_iff.mp (toLex.injective h)).2)
    omega
  · have h1 := Prod.ext_iff.mp (toLex.injective (Prod.ext_iff.mp (toLex.injective h)).2)
    congr 1; congr 1; exact Fin.ext h1.2

private def q352 {n₁ n₂ m : ℕ} (hm : 1 ≤ m) (a₁ : Fin n₁ → Fin (m - 1)) (a₂ : Fin n₂ → Fin m) :
    Unit ⊕ Fin n₁ ⊕ Fin n₂ → Fin m
  | Sum.inl () => ⟨0, hm⟩
  | Sum.inr (Sum.inl i₁) => ⟨(a₁ i₁ : ℕ) + 1, by have := (a₁ i₁).isLt; omega⟩
  | Sum.inr (Sum.inr i₂) => a₂ i₂

private def q353 {n j : ℕ} (hj : 2 * j < n)
    (γ₁ : Equiv.Perm (Fin (2 * j))) (γ₂ : Equiv.Perm (Fin (n - 1 - 2 * j))) :
    Fin n ≃ Unit ⊕ Fin (2 * j) ⊕ Fin (n - 1 - 2 * j) where
  toFun k :=
    if h1 : (k : ℕ) < 2 * j then Sum.inr (Sum.inl (γ₁ ⟨k.val, h1⟩))
    else if h2 : (k : ℕ) = 2 * j then Sum.inl ()
    else Sum.inr (Sum.inr (γ₂ ⟨k.val - (2 * j + 1), by have := k.isLt; omega⟩))
  invFun
    | Sum.inl () => ⟨2 * j, hj⟩
    | Sum.inr (Sum.inl i₁) => ⟨(γ₁.symm i₁).val, by have := (γ₁.symm i₁).isLt; omega⟩
    | Sum.inr (Sum.inr i₂) =>
        ⟨2 * j + 1 + (γ₂.symm i₂).val, by have := (γ₂.symm i₂).isLt; omega⟩
  left_inv k := by
    by_cases h1 : (k : ℕ) < 2 * j
    · simp [h1]
    · by_cases h2 : (k : ℕ) = 2 * j
      · simp [h2]; exact Fin.ext h2.symm
      · have hk := k.isLt
        simp [h1, h2]
        ext; dsimp; omega
  right_inv
    | Sum.inl () => by simp
    | Sum.inr (Sum.inl i₁) => by
      have hi := (γ₁.symm i₁).isLt
      simp [hi]
    | Sum.inr (Sum.inr i₂) => by
      have hi := (γ₂.symm i₂).isLt
      have hn1 : ¬ (2 * j + 1 + (γ₂.symm i₂).val < 2 * j) := by omega
      have hn2 : ¬ (2 * j + 1 + (γ₂.symm i₂).val = 2 * j) := by omega
      simp [hn1, hn2]

private noncomputable def q354 {n₁ n₂ m : ℕ} (a₁ : Fin n₁ → Fin (m - 1))
    (a₂ : Fin n₂ → Fin m) : Finset (ℕ ×ₗ (ℕ ×ₗ ℕ)) :=
  Finset.univ.image (q350 a₁ a₂)

private lemma q355 {n₁ n₂ m : ℕ} (a₁ : Fin n₁ → Fin (m - 1)) (a₂ : Fin n₂ → Fin m) :
    (q354 a₁ a₂).card = 1 + n₁ + n₂ := by
  rw [q354, Finset.card_image_of_injective _ (q351 a₁ a₂), Finset.card_univ,
      Fintype.card_sum, Fintype.card_sum, Fintype.card_unit, Fintype.card_fin, Fintype.card_fin]
  omega

private noncomputable def q356 {n₁ n₂ m : ℕ} (a₁ : Fin n₁ → Fin (m - 1))
    (a₂ : Fin n₂ → Fin m) :
    Unit ⊕ Fin n₁ ⊕ Fin n₂ ≃ q354 a₁ a₂ :=
  Equiv.ofBijective
    (fun t => ⟨q350 a₁ a₂ t, Finset.mem_image_of_mem _ (Finset.mem_univ t)⟩)
    ⟨fun _ _ h => q351 a₁ a₂ (congrArg Subtype.val h),
     fun ⟨_, hy⟩ => by
       simp only [q354, Finset.mem_image, Finset.mem_univ, true_and] at hy
       rcases hy with ⟨t, rfl⟩
       exact ⟨t, rfl⟩⟩

private noncomputable def q357 {n j m : ℕ} (hj : 2 * j < n)
    (a₁ : Fin (2 * j) → Fin (m - 1)) (a₂ : Fin (n - 1 - 2 * j) → Fin m) :
    Fin n ≃ Unit ⊕ Fin (2 * j) ⊕ Fin (n - 1 - 2 * j) :=
  let hcard : (q354 a₁ a₂).card = n := by rw [q355]; omega
  ((q354 a₁ a₂).orderIsoOfFin hcard).toEquiv.trans (q356 a₁ a₂).symm

private lemma q358 {n j m : ℕ} (hj : 2 * j < n)
    (a₁ : Fin (2 * j) → Fin (m - 1)) (a₂ : Fin (n - 1 - 2 * j) → Fin m)
    (x y : Fin n) :
    x < y ↔ q350 a₁ a₂ (q357 hj a₁ a₂ x) < q350 a₁ a₂ (q357 hj a₁ a₂ y) := by
  let hcard : (q354 a₁ a₂).card = n := by rw [q355]; omega
  let o := (q354 a₁ a₂).orderIsoOfFin hcard
  have hkey : ∀ z : Fin n, q350 a₁ a₂ (q357 hj a₁ a₂ z) = (o z : ℕ ×ₗ (ℕ ×ₗ ℕ)) := by
    intro z
    dsimp [q357]
    have hap : q356 a₁ a₂ ((q356 a₁ a₂).symm (o z)) = o z :=
      (q356 a₁ a₂).apply_symm_apply (o z)
    exact congrArg Subtype.val hap
  rw [hkey x, hkey y]
  exact o.lt_iff_lt.symm

private lemma q359 {n j m : ℕ} (hj : 2 * j < n)
    (a₁ : Fin (2 * j) → Fin (m - 1)) (a₂ : Fin (n - 1 - 2 * j) → Fin m)
    (x y : Fin n) :
    x ≤ y ↔ q350 a₁ a₂ (q357 hj a₁ a₂ x) ≤ q350 a₁ a₂ (q357 hj a₁ a₂ y) := by
  let hcard : (q354 a₁ a₂).card = n := by rw [q355]; omega
  let o := (q354 a₁ a₂).orderIsoOfFin hcard
  have hkey : ∀ z : Fin n, q350 a₁ a₂ (q357 hj a₁ a₂ z) = (o z : ℕ ×ₗ (ℕ ×ₗ ℕ)) := by
    intro z
    dsimp [q357]
    have hap : q356 a₁ a₂ ((q356 a₁ a₂).symm (o z)) = o z :=
      (q356 a₁ a₂).apply_symm_apply (o z)
    exact congrArg Subtype.val hap
  rw [hkey x, hkey y]
  exact o.le_iff_le.symm

private lemma q360 {n j m : ℕ} (hj : 2 * j < n)
    (a₁ : Fin (2 * j) → Fin (m - 1)) (a₂ : Fin (n - 1 - 2 * j) → Fin m)
    (f : Fin n → Unit ⊕ Fin (2 * j) ⊕ Fin (n - 1 - 2 * j))
    (hf_sm : ∀ x y : Fin n, x < y → q350 a₁ a₂ (f x) < q350 a₁ a₂ (f y))
    (hf_surj : Function.Surjective f) :
    ∀ x : Fin n, q357 hj a₁ a₂ x = f x := by
  let hcard : (q354 a₁ a₂).card = n := by rw [q355]; omega
  let o := (q354 a₁ a₂).orderIsoOfFin hcard
  let o' : Fin n ≃o q354 a₁ a₂ :=
    StrictMono.orderIsoOfSurjective (fun x => q356 a₁ a₂ (f x))
      (fun x y h => hf_sm x y h)
      (fun s => by
        rcases (q356 a₁ a₂).surjective s with ⟨t, ht⟩
        rcases hf_surj t with ⟨x, rfl⟩
        exact ⟨x, ht⟩)
  have heq : o = o' := Subsingleton.elim o o'
  intro x
  have hx := congrArg (fun (e : Fin n ≃o q354 a₁ a₂) => e x) heq
  dsimp [q357]
  rw [show ((q354 a₁ a₂).orderIsoOfFin hcard) x = o x from rfl, hx]
  exact (q356 a₁ a₂).symm_apply_apply (f x)

private lemma q361 {n m j : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hj : 2 * j < n) :
    ((q339 n m).filter (fun p => (p.2 ⟨0, hn⟩ : ℕ) = 0 ∧
      (p.1⁻¹ ⟨0, hn⟩ : ℕ) / 2 = j)).card =
      (q339 (2 * j) (m - 1)).card * (q339 (n - 1 - 2 * j) m).card := by
  let n₁ := 2 * j
  let n₂ := n - 1 - 2 * j
  let T := Unit ⊕ Fin n₁ ⊕ Fin n₂
  rw [← Finset.card_product]
  let merge : (Equiv.Perm (Fin n₁) × (Fin n₁ → Fin (m - 1))) ×
      (Equiv.Perm (Fin n₂) × (Fin n₂ → Fin m)) →
      Equiv.Perm (Fin n) × (Fin n → Fin m) := fun q =>
    let e := q357 hj q.1.2 q.2.2
    ((q353 hj q.1.1 q.2.1).trans e.symm, fun x => q352 hm q.1.2 q.2.2 (e x))
  refine (Finset.card_bij (fun q _ => merge q) ?_ ?_ ?_).symm
  · intro q hq
    simp only [Finset.mem_product, Finset.mem_filter, q339, Finset.mem_univ, true_and] at hq ⊢
    rcases hq with ⟨⟨hJn1, hmo1, hdes1⟩, ⟨hJn2, hmo2, hdes2⟩⟩
    let e := q357 hj q.1.2 q.2.2
    have hkey_le : ∀ x y : Fin n, x ≤ y ↔ q350 q.1.2 q.2.2 (e x) ≤ q350 q.1.2 q.2.2 (e y) :=
      q359 hj q.1.2 q.2.2
    have hkey_lt : ∀ x y : Fin n, x < y ↔ q350 q.1.2 q.2.2 (e x) < q350 q.1.2 q.2.2 (e y) :=
      q358 hj q.1.2 q.2.2
    have hinl_min : ∀ t : T, q350 q.1.2 q.2.2 (Sum.inl ()) ≤ q350 q.1.2 q.2.2 t := by
      intro t
      cases t with
      | inl _ => exact le_refl _
      | inr t' =>
        cases t' with
        | inl i₁ =>
          simp only [q350, Prod.Lex.toLex_le_toLex]
          left; omega
        | inr i₂ =>
          simp only [q350, Prod.Lex.toLex_le_toLex]
          by_cases hz : (q.2.2 i₂ : ℕ) = 0
          · right; refine ⟨hz.symm, ?_⟩
            left; omega
          · left; omega
    have he0 : e ⟨0, hn⟩ = Sum.inl () := by
      have h0_le : ⟨0, hn⟩ ≤ e.symm (Sum.inl ()) := Fin.le_def.mpr (Nat.zero_le _)
      have hk1 : q350 q.1.2 q.2.2 (e ⟨0, hn⟩) ≤ q350 q.1.2 q.2.2 (Sum.inl ()) := by
        have h1 := (hkey_le ⟨0, hn⟩ (e.symm (Sum.inl ()))).mp h0_le
        rwa [e.apply_symm_apply] at h1
      exact q351 q.1.2 q.2.2 (le_antisymm hk1 (hinl_min (e ⟨0, hn⟩)))
    have hval_le : ∀ t₁ t₂ : T, q350 q.1.2 q.2.2 t₁ ≤ q350 q.1.2 q.2.2 t₂ →
        (q352 hm q.1.2 q.2.2 t₁ : ℕ) ≤ (q352 hm q.1.2 q.2.2 t₂ : ℕ) := by
      intro t₁ t₂ hle
      have h1 : ∀ t : T, (q352 hm q.1.2 q.2.2 t : ℕ) = (ofLex (q350 q.1.2 q.2.2 t)).1 := by
        intro t
        cases t with
        | inl _ => rfl
        | inr t' => cases t' <;> rfl
      rw [h1 t₁, h1 t₂]
      rcases t₁ with _ | (i₁ | i₂) <;> rcases t₂ with _ | (i₁' | i₂') <;>
        simp only [q350, ofLex_toLex, Prod.Lex.toLex_le_toLex] at hle ⊢ <;> try omega
    have hinv_eq : ∀ x : Fin n, ((q353 hj q.1.1 q.2.1).trans e.symm)⁻¹ x =
        (q353 hj q.1.1 q.2.1).symm (e x) := fun _ => rfl
    have hpos0 : (((q353 hj q.1.1 q.2.1).trans e.symm)⁻¹ ⟨0, hn⟩ : ℕ) = 2 * j := by
      rw [hinv_eq, he0]
      rfl
    have hfin1 : StrictMono (fun (i₁ : Fin n₁) => (e.symm (Sum.inr (Sum.inl i₁)) : ℕ)) := by
      intro i₁ i₁' hlt
      apply Fin.lt_def.mp
      rw [hkey_lt, e.apply_symm_apply, e.apply_symm_apply]
      simp only [q350, Prod.Lex.toLex_lt_toLex]
      have hle := hmo1 (le_of_lt hlt)
      rcases eq_or_lt_of_le (Fin.le_def.mp hle) with heq | hlt_a
      · right; refine ⟨by omega, ?_⟩
        right; exact ⟨trivial, Fin.lt_def.mp hlt⟩
      · left; omega
    have hfin2 : StrictMono (fun (i₂ : Fin n₂) => (e.symm (Sum.inr (Sum.inr i₂)) : ℕ)) := by
      intro i₂ i₂' hlt
      apply Fin.lt_def.mp
      rw [hkey_lt, e.apply_symm_apply, e.apply_symm_apply]
      simp only [q350, Prod.Lex.toLex_lt_toLex]
      have hle := hmo2 (le_of_lt hlt)
      rcases eq_or_lt_of_le (Fin.le_def.mp hle) with heq | hlt_a
      · right; refine ⟨heq, ?_⟩
        right; exact ⟨trivial, Fin.lt_def.mp hlt⟩
      · left; exact hlt_a
    have hJn : q268 ((q353 hj q.1.1 q.2.1).trans e.symm) := by
      refine q347 hn _ j hj hpos0 ?_ ?_
      · let f₁ : ℕ → ℕ := fun v =>
          if hv : v < n₁ then (e.symm (Sum.inr (Sum.inl ⟨v, hv⟩)) : ℕ) else 0
        have htake_eq : (((List.finRange n).map
            (fun (i : Fin n) => (((q353 hj q.1.1 q.2.1).trans e.symm) i : ℕ))).take (2 * j)) =
            ((List.finRange n₁).map (fun (k : Fin n₁) => (q.1.1 k : ℕ))).map f₁ := by
          refine List.ext_getElem ?_ ?_
          · simp [n₁]; omega
          · intro k hk1 hk2
            simp only [List.length_take, List.length_map, List.length_finRange] at hk1
            have hk_lt : k < 2 * j := by omega
            rw [List.getElem_take]
            simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk, Equiv.trans_apply,
              q353, Equiv.coe_fn_mk, hk_lt, ↓reduceDIte, f₁]
            have hq_lt : (q.1.1 ⟨k, hk_lt⟩ : ℕ) < n₁ := (q.1.1 ⟨k, hk_lt⟩).isLt
            rw [dif_pos hq_lt]
        rw [htake_eq, q343]
        · exact hJn1
        · intro a ha b hb hab
          simp only [List.mem_map, List.mem_finRange, true_and] at ha hb
          rcases ha with ⟨ka, rfl⟩
          rcases hb with ⟨kb, rfl⟩
          have ha_lt : (q.1.1 ka : ℕ) < n₁ := (q.1.1 ka).isLt
          have hb_lt : (q.1.1 kb : ℕ) < n₁ := (q.1.1 kb).isLt
          simp only [f₁, dif_pos ha_lt, dif_pos hb_lt]
          exact hfin1 (Fin.lt_def.mpr hab)
      · let f₂ : ℕ → ℕ := fun v =>
          if hv : v < n₂ then (e.symm (Sum.inr (Sum.inr ⟨v, hv⟩)) : ℕ) else 0
        have hdrop_eq : (((List.finRange n).map
            (fun (i : Fin n) => (((q353 hj q.1.1 q.2.1).trans e.symm) i : ℕ))).drop (2 * j + 1)) =
            ((List.finRange n₂).map (fun (k : Fin n₂) => (q.2.1 k : ℕ))).map f₂ := by
          refine List.ext_getElem ?_ ?_
          · simp [n₂]; omega
          · intro k hk1 hk2
            simp only [List.length_drop, List.length_map, List.length_finRange] at hk1
            have hk_lt : k < n - 1 - 2 * j := by omega
            rw [List.getElem_drop]
            have hn1 : ¬ (2 * j + 1 + k < 2 * j) := by omega
            have hn2 : ¬ (2 * j + 1 + k = 2 * j) := by omega
            simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk, Equiv.trans_apply,
              q353, Equiv.coe_fn_mk, hn1, hn2, ↓reduceDIte, f₂]
            have hidx : (⟨2 * j + 1 + k - (2 * j + 1), by omega⟩ : Fin n₂) = ⟨k, hk_lt⟩ := by
              ext; dsimp; omega
            rw [hidx, dif_pos (q.2.1 ⟨k, hk_lt⟩).isLt]
        rw [hdrop_eq, q343]
        · exact hJn2
        · intro a ha b hb hab
          simp only [List.mem_map, List.mem_finRange, true_and] at ha hb
          rcases ha with ⟨ka, rfl⟩
          rcases hb with ⟨kb, rfl⟩
          have ha_lt : (q.2.1 ka : ℕ) < n₂ := (q.2.1 ka).isLt
          have hb_lt : (q.2.1 kb : ℕ) < n₂ := (q.2.1 kb).isLt
          simp only [f₂, dif_pos ha_lt, dif_pos hb_lt]
          exact hfin2 (Fin.lt_def.mpr hab)
    refine ⟨⟨hJn, ?_, ?_⟩, ?_, ?_⟩
    · intro x y hxy
      exact Fin.le_def.mpr (hval_le (e x) (e y) ((hkey_le x y).mp hxy))
    · intro x hx hlt
      let y : Fin n := ⟨(x : ℕ) + 1, hx⟩
      have hxy : x < y := Fin.lt_def.mpr (by dsimp [y]; omega)
      have hkey_xy : q350 q.1.2 q.2.2 (e x) < q350 q.1.2 q.2.2 (e y) := (hkey_lt x y).mp hxy
      have hle_a : q352 hm q.1.2 q.2.2 (e x) ≤ q352 hm q.1.2 q.2.2 (e y) :=
        Fin.le_def.mpr (hval_le (e x) (e y) (le_of_lt hkey_xy))
      refine lt_of_le_of_ne hle_a ?_
      intro heq_val
      change q352 hm q.1.2 q.2.2 (e x) = q352 hm q.1.2 q.2.2 (e y) at heq_val
      have hinv_lt : (q353 hj q.1.1 q.2.1).symm (e y) < (q353 hj q.1.1 q.2.1).symm (e x) := hlt
      cases hex : e x with
      | inl ux =>
        cases hey : e y with
        | inl uy =>
          rw [hex, hey] at hkey_xy
          exact lt_irrefl _ hkey_xy
        | inr ty =>
          cases ty with
          | inl i₁' =>
            have hce := congrArg (fun (v : Fin m) => (v : ℕ)) heq_val
            rw [hex, hey] at hce
            simp [q352] at hce
          | inr i₂' =>
            rw [hex, hey] at hinv_lt
            have hv := Fin.lt_def.mp hinv_lt
            dsimp [q353] at hv
            omega
      | inr tx =>
        cases tx with
        | inl i₁ =>
          cases hey : e y with
          | inl uy =>
            rw [hex, hey] at hkey_xy
            simp [q350, Prod.Lex.toLex_lt_toLex] at hkey_xy
          | inr ty =>
            cases ty with
            | inl i₁' =>
              rw [hex, hey] at hkey_xy hinv_lt
              have hce := congrArg (fun (v : Fin m) => (v : ℕ)) heq_val
              rw [hex, hey] at hce
              simp only [q352] at hce
              simp only [q350, Prod.Lex.toLex_lt_toLex] at hkey_xy
              rcases hkey_xy with h1 | ⟨_, h2⟩
              · omega
              · rcases h2 with h2' | ⟨_, hi_lt⟩
                · omega
                · have hi_succ : (i₁' : ℕ) = (i₁ : ℕ) + 1 := by
                    by_contra hne
                    have hmid_lt : (i₁ : ℕ) + 1 < (i₁' : ℕ) := by omega
                    let i_mid : Fin n₁ := ⟨(i₁ : ℕ) + 1, by have := i₁'.isLt; omega⟩
                    have hle_mid1 := hmo1 (Fin.le_def.mpr (by dsimp [i_mid]; omega) : i₁ ≤ i_mid)
                    have hle_mid2 := hmo1 (Fin.le_def.mpr (by dsimp [i_mid]; omega) : i_mid ≤ i₁')
                    have hmid_eq : (q.1.2 i₁ : ℕ) = (q.1.2 i_mid : ℕ) := by
                      have : (q.1.2 i₁ : ℕ) ≤ (q.1.2 i_mid : ℕ) := hle_mid1
                      have : (q.1.2 i_mid : ℕ) ≤ (q.1.2 i₁' : ℕ) := hle_mid2
                      omega
                    have hk1 : q350 q.1.2 q.2.2 (e x) < q350 q.1.2 q.2.2 (Sum.inr (Sum.inl i_mid)) := by
                      rw [hex]
                      simp only [q350, Prod.Lex.toLex_lt_toLex]
                      right; refine ⟨by omega, ?_⟩
                      right; exact ⟨trivial, by dsimp [i_mid]; omega⟩
                    have hk2 : q350 q.1.2 q.2.2 (Sum.inr (Sum.inl i_mid)) < q350 q.1.2 q.2.2 (e y) := by
                      rw [hey]
                      simp only [q350, Prod.Lex.toLex_lt_toLex]
                      right; refine ⟨by omega, ?_⟩
                      right; exact ⟨trivial, by dsimp [i_mid]; omega⟩
                    rw [← e.apply_symm_apply (Sum.inr (Sum.inl i_mid))] at hk1 hk2
                    have h1v := Fin.lt_def.mp ((hkey_lt x _).mpr hk1)
                    have h2v := Fin.lt_def.mp ((hkey_lt _ y).mpr hk2)
                    dsimp [y] at h2v
                    omega
                  have hlt_inv1 : q.1.1⁻¹ ⟨(i₁ : ℕ) + 1, by have := i₁'.isLt; omega⟩ < q.1.1⁻¹ i₁ := by
                    have hidx_i : (⟨(i₁ : ℕ) + 1, by have := i₁'.isLt; omega⟩ : Fin n₁) = i₁' :=
                      Fin.ext hi_succ.symm
                    rw [hidx_i]
                    have hv := Fin.lt_def.mp hinv_lt
                    dsimp [q353] at hv
                    exact Fin.lt_def.mpr hv
                  have hdes_i := hdes1 i₁ (by have := i₁'.isLt; omega) hlt_inv1
                  have hidx_i : (⟨(i₁ : ℕ) + 1, by have := i₁'.isLt; omega⟩ : Fin n₁) = i₁' :=
                    Fin.ext hi_succ.symm
                  rw [hidx_i] at hdes_i
                  have hdes_v := Fin.lt_def.mp hdes_i
                  omega
            | inr i₂' =>
              rw [hex, hey] at hinv_lt
              have hv := Fin.lt_def.mp hinv_lt
              dsimp [q353] at hv
              have := (q.1.1.symm i₁).isLt
              omega
        | inr i₂ =>
          cases hey : e y with
          | inl uy =>
            rw [hex, hey] at hkey_xy
            simp [q350, Prod.Lex.toLex_lt_toLex] at hkey_xy
          | inr ty =>
            cases ty with
            | inl i₁' =>
              rw [hex, hey] at hkey_xy
              simp only [q350, Prod.Lex.toLex_lt_toLex] at hkey_xy
              have hce := congrArg (fun (v : Fin m) => (v : ℕ)) heq_val
              rw [hex, hey] at hce
              simp only [q352] at hce
              rcases hkey_xy with h1 | ⟨_, h2⟩
              · omega
              · rcases h2 with h2' | ⟨_, _⟩ <;> omega
            | inr i₂' =>
              rw [hex, hey] at hkey_xy hinv_lt
              have hce := congrArg (fun (v : Fin m) => (v : ℕ)) heq_val
              rw [hex, hey] at hce
              simp only [q352] at hce
              simp only [q350, Prod.Lex.toLex_lt_toLex] at hkey_xy
              rcases hkey_xy with h1 | ⟨_, h2⟩
              · exact absurd hce (ne_of_lt (Fin.lt_def.mpr h1))
              · rcases h2 with h2' | ⟨_, hi_lt⟩
                · omega
                · have hi_succ : (i₂' : ℕ) = (i₂ : ℕ) + 1 := by
                    by_contra hne
                    have hmid_lt : (i₂ : ℕ) + 1 < (i₂' : ℕ) := by omega
                    let i_mid : Fin n₂ := ⟨(i₂ : ℕ) + 1, by have := i₂'.isLt; omega⟩
                    have hle_mid1 := hmo2 (Fin.le_def.mpr (by dsimp [i_mid]; omega) : i₂ ≤ i_mid)
                    have hle_mid2 := hmo2 (Fin.le_def.mpr (by dsimp [i_mid]; omega) : i_mid ≤ i₂')
                    have hmid_eq : (q.2.2 i₂ : ℕ) = (q.2.2 i_mid : ℕ) := by
                      have : (q.2.2 i₂ : ℕ) ≤ (q.2.2 i_mid : ℕ) := hle_mid1
                      have : (q.2.2 i_mid : ℕ) ≤ (q.2.2 i₂' : ℕ) := hle_mid2
                      have : (q.2.2 i₂ : ℕ) = (q.2.2 i₂' : ℕ) := hce
                      omega
                    have hk1 : q350 q.1.2 q.2.2 (e x) < q350 q.1.2 q.2.2 (Sum.inr (Sum.inr i_mid)) := by
                      rw [hex]
                      simp only [q350, Prod.Lex.toLex_lt_toLex]
                      right; refine ⟨hmid_eq, ?_⟩
                      right; exact ⟨trivial, by dsimp [i_mid]; omega⟩
                    have hk2 : q350 q.1.2 q.2.2 (Sum.inr (Sum.inr i_mid)) < q350 q.1.2 q.2.2 (e y) := by
                      rw [hey]
                      simp only [q350, Prod.Lex.toLex_lt_toLex]
                      right; refine ⟨by rw [← hmid_eq]; exact hce, ?_⟩
                      right; exact ⟨trivial, by dsimp [i_mid]; omega⟩
                    rw [← e.apply_symm_apply (Sum.inr (Sum.inr i_mid))] at hk1 hk2
                    have h1v := Fin.lt_def.mp ((hkey_lt x _).mpr hk1)
                    have h2v := Fin.lt_def.mp ((hkey_lt _ y).mpr hk2)
                    dsimp [y] at h2v
                    omega
                  have hlt_inv2 : q.2.1⁻¹ ⟨(i₂ : ℕ) + 1, by have := i₂'.isLt; omega⟩ < q.2.1⁻¹ i₂ := by
                    have hidx_i : (⟨(i₂ : ℕ) + 1, by have := i₂'.isLt; omega⟩ : Fin n₂) = i₂' :=
                      Fin.ext hi_succ.symm
                    rw [hidx_i]
                    have hv := Fin.lt_def.mp hinv_lt
                    dsimp [q353] at hv
                    simp only [Equiv.Perm.inv_def] at hv ⊢
                    exact Fin.lt_def.mpr (by omega)
                  have hdes_i := hdes2 i₂ (by have := i₂'.isLt; omega) hlt_inv2
                  have hidx_i : (⟨(i₂ : ℕ) + 1, by have := i₂'.isLt; omega⟩ : Fin n₂) = i₂' :=
                    Fin.ext hi_succ.symm
                  rw [hidx_i] at hdes_i
                  exact lt_irrefl _ (lt_of_lt_of_eq hdes_i (Fin.ext hce.symm))
    · dsimp [merge]
      rw [he0]
      rfl
    · dsimp [merge]
      rw [he0]
      dsimp [q353]
      omega
  · intro q₁ hq₁ q₂ hq₂ h
    simp only [Finset.mem_product, Finset.mem_filter, q339, Finset.mem_univ, true_and] at hq₁ hq₂
    let e₁ := q357 hj q₁.1.2 q₁.2.2
    let e₂ := q357 hj q₂.1.2 q₂.2.2
    have hγ : ((q353 hj q₁.1.1 q₁.2.1).trans e₁.symm) =
        ((q353 hj q₂.1.1 q₂.2.1).trans e₂.symm) := by
      exact congrArg Prod.fst h
    have ha : (fun (x : Fin n) => q352 hm q₁.1.2 q₁.2.2 (e₁ x)) =
        (fun (x : Fin n) => q352 hm q₂.1.2 q₂.2.2 (e₂ x)) := by
      exact congrArg Prod.snd h
    let f₁ : Fin n₁ → Fin n := fun i₁ => e₁.symm (Sum.inr (Sum.inl i₁))
    let f₁' : Fin n₁ → Fin n := fun i₁ => e₂.symm (Sum.inr (Sum.inl i₁))
    have hf1_sm : StrictMono f₁ := by
      intro i₁ i₁' hlt
      rw [q358 hj q₁.1.2 q₁.2.2]
      change q350 q₁.1.2 q₁.2.2 (e₁ (e₁.symm (Sum.inr (Sum.inl i₁)))) <
        q350 q₁.1.2 q₁.2.2 (e₁ (e₁.symm (Sum.inr (Sum.inl i₁'))))
      rw [e₁.apply_symm_apply, e₁.apply_symm_apply]
      simp only [q350, Prod.Lex.toLex_lt_toLex]
      have hle := hq₁.1.2.1 (le_of_lt hlt)
      rcases eq_or_lt_of_le (Fin.le_def.mp hle) with heq | hlt_a
      · right; refine ⟨by omega, ?_⟩
        right; exact ⟨trivial, Fin.lt_def.mp hlt⟩
      · left; omega
    have hf1'_sm : StrictMono f₁' := by
      intro i₁ i₁' hlt
      rw [q358 hj q₂.1.2 q₂.2.2]
      change q350 q₂.1.2 q₂.2.2 (e₂ (e₂.symm (Sum.inr (Sum.inl i₁)))) <
        q350 q₂.1.2 q₂.2.2 (e₂ (e₂.symm (Sum.inr (Sum.inl i₁'))))
      rw [e₂.apply_symm_apply, e₂.apply_symm_apply]
      simp only [q350, Prod.Lex.toLex_lt_toLex]
      have hle := hq₂.1.2.1 (le_of_lt hlt)
      rcases eq_or_lt_of_le (Fin.le_def.mp hle) with heq | hlt_a
      · right; refine ⟨by omega, ?_⟩
        right; exact ⟨trivial, Fin.lt_def.mp hlt⟩
      · left; omega
    let S₁ : Finset (Fin n) := (Finset.univ : Finset (Fin n₁)).image f₁
    have hS1_eq : S₁ = (Finset.univ : Finset (Fin n₁)).image f₁' := by
      ext x
      simp only [S₁, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i₁, rfl⟩
        let k := q₁.1.1.symm i₁
        have hk : (k : ℕ) < 2 * j := k.isLt
        have hγk := congrArg (fun (σ : Equiv.Perm (Fin n)) => σ ⟨k.val, by omega⟩) hγ
        simp only [Equiv.trans_apply, q353, Equiv.coe_fn_mk, hk, ↓reduceDIte] at hγk
        have hk_eq : (⟨(k : ℕ), hk⟩ : Fin n₁) = k := rfl
        rw [hk_eq] at hγk
        dsimp [k] at hγk
        rw [Equiv.apply_symm_apply] at hγk
        exact ⟨q₂.1.1 ⟨(q₁.1.1.symm i₁).val, hk⟩, hγk.symm⟩
      · rintro ⟨i₁, rfl⟩
        let k := q₂.1.1.symm i₁
        have hk : (k : ℕ) < 2 * j := k.isLt
        have hγk := congrArg (fun (σ : Equiv.Perm (Fin n)) => σ ⟨k.val, by omega⟩) hγ
        simp only [Equiv.trans_apply, q353, Equiv.coe_fn_mk, hk, ↓reduceDIte] at hγk
        have hk_eq : (⟨(k : ℕ), hk⟩ : Fin n₁) = k := rfl
        rw [hk_eq] at hγk
        dsimp [k] at hγk
        rw [Equiv.apply_symm_apply] at hγk
        exact ⟨q₁.1.1 ⟨(q₂.1.1.symm i₁).val, hk⟩, hγk⟩
    let o₁ : Fin n₁ ≃o S₁ := hf1_sm.orderIsoOfSurjective
      (fun i₁ => ⟨f₁ i₁, by simp [S₁]⟩)
      (by rintro ⟨x, hx⟩; simp only [S₁, Finset.mem_image, Finset.mem_univ, true_and] at hx; rcases hx with ⟨i₁, rfl⟩; exact ⟨i₁, rfl⟩)
    let o₁' : Fin n₁ ≃o S₁ := hf1'_sm.orderIsoOfSurjective
      (fun i₁ => ⟨f₁' i₁, by rw [hS1_eq]; simp⟩)
      (by rintro ⟨x, hx⟩; rw [hS1_eq] at hx; simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx; rcases hx with ⟨i₁, rfl⟩; exact ⟨i₁, rfl⟩)
    have ho1 : o₁ = o₁' := Subsingleton.elim o₁ o₁'
    have hf1_eq : ∀ i₁ : Fin n₁, f₁ i₁ = f₁' i₁ := fun i₁ => congrArg Subtype.val (congrArg (fun (o : Fin n₁ ≃o S₁) => o i₁) ho1)
    have hq11 : q₁.1.1 = q₂.1.1 := by
      ext k
      have hk : (k : ℕ) < 2 * j := k.isLt
      have hγk := congrArg (fun (σ : Equiv.Perm (Fin n)) => σ ⟨k.val, by omega⟩) hγ
      simp only [Equiv.trans_apply, q353, Equiv.coe_fn_mk, hk, ↓reduceDIte] at hγk
      change f₁ (q₁.1.1 k) = f₁' (q₂.1.1 k) at hγk
      rw [← hf1_eq (q₂.1.1 k)] at hγk
      exact Fin.val_eq_of_eq (hf1_sm.injective hγk)
    have hq12 : q₁.1.2 = q₂.1.2 := by
      funext i₁
      have hax := congrFun ha (f₁ i₁)
      have he1 : e₁ (f₁ i₁) = Sum.inr (Sum.inl i₁) := e₁.apply_symm_apply _
      have he2 : e₂ (f₁ i₁) = Sum.inr (Sum.inl i₁) := by rw [hf1_eq i₁]; exact e₂.apply_symm_apply _
      rw [he1, he2] at hax
      simp only [q352] at hax
      have hv := congrArg Fin.val hax
      dsimp at hv
      exact Fin.ext (by omega)
    let f₂ : Fin n₂ → Fin n := fun i₂ => e₁.symm (Sum.inr (Sum.inr i₂))
    let f₂' : Fin n₂ → Fin n := fun i₂ => e₂.symm (Sum.inr (Sum.inr i₂))
    have hf2_sm : StrictMono f₂ := by
      intro i₂ i₂' hlt
      rw [q358 hj q₁.1.2 q₁.2.2]
      change q350 q₁.1.2 q₁.2.2 (e₁ (e₁.symm (Sum.inr (Sum.inr i₂)))) <
        q350 q₁.1.2 q₁.2.2 (e₁ (e₁.symm (Sum.inr (Sum.inr i₂'))))
      rw [e₁.apply_symm_apply, e₁.apply_symm_apply]
      simp only [q350, Prod.Lex.toLex_lt_toLex]
      have hle := hq₁.2.2.1 (le_of_lt hlt)
      rcases eq_or_lt_of_le (Fin.le_def.mp hle) with heq | hlt_a
      · right; refine ⟨heq, ?_⟩
        right; exact ⟨trivial, Fin.lt_def.mp hlt⟩
      · left; exact hlt_a
    have hf2'_sm : StrictMono f₂' := by
      intro i₂ i₂' hlt
      rw [q358 hj q₂.1.2 q₂.2.2]
      change q350 q₂.1.2 q₂.2.2 (e₂ (e₂.symm (Sum.inr (Sum.inr i₂)))) <
        q350 q₂.1.2 q₂.2.2 (e₂ (e₂.symm (Sum.inr (Sum.inr i₂'))))
      rw [e₂.apply_symm_apply, e₂.apply_symm_apply]
      simp only [q350, Prod.Lex.toLex_lt_toLex]
      have hle := hq₂.2.2.1 (le_of_lt hlt)
      rcases eq_or_lt_of_le (Fin.le_def.mp hle) with heq | hlt_a
      · right; refine ⟨heq, ?_⟩
        right; exact ⟨trivial, Fin.lt_def.mp hlt⟩
      · left; exact hlt_a
    let S₂ : Finset (Fin n) := (Finset.univ : Finset (Fin n₂)).image f₂
    have hS2_eq : S₂ = (Finset.univ : Finset (Fin n₂)).image f₂' := by
      ext x
      simp only [S₂, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i₂, rfl⟩
        let k := q₁.2.1.symm i₂
        have hk := k.isLt
        have hn1 : ¬ (2 * j + 1 + (k : ℕ) < 2 * j) := by omega
        have hn2 : ¬ (2 * j + 1 + (k : ℕ) = 2 * j) := by omega
        have hγk := congrArg (fun (σ : Equiv.Perm (Fin n)) => σ ⟨2 * j + 1 + k.val, by omega⟩) hγ
        simp only [Equiv.trans_apply, q353, Equiv.coe_fn_mk, hn1, hn2, ↓reduceDIte] at hγk
        have hidx : (⟨2 * j + 1 + (k : ℕ) - (2 * j + 1), by omega⟩ : Fin n₂) = k := by
          ext; dsimp; omega
        rw [hidx, Equiv.apply_symm_apply] at hγk
        exact ⟨q₂.2.1 k, hγk.symm⟩
      · rintro ⟨i₂, rfl⟩
        let k := q₂.2.1.symm i₂
        have hk := k.isLt
        have hn1 : ¬ (2 * j + 1 + (k : ℕ) < 2 * j) := by omega
        have hn2 : ¬ (2 * j + 1 + (k : ℕ) = 2 * j) := by omega
        have hγk := congrArg (fun (σ : Equiv.Perm (Fin n)) => σ ⟨2 * j + 1 + k.val, by omega⟩) hγ
        simp only [Equiv.trans_apply, q353, Equiv.coe_fn_mk, hn1, hn2, ↓reduceDIte] at hγk
        have hidx : (⟨2 * j + 1 + (k : ℕ) - (2 * j + 1), by omega⟩ : Fin n₂) = k := by
          ext; dsimp; omega
        rw [hidx, Equiv.apply_symm_apply] at hγk
        exact ⟨q₁.2.1 k, hγk⟩
    let o₂ : Fin n₂ ≃o S₂ := hf2_sm.orderIsoOfSurjective
      (fun i₂ => ⟨f₂ i₂, by simp [S₂]⟩)
      (by rintro ⟨x, hx⟩; simp only [S₂, Finset.mem_image, Finset.mem_univ, true_and] at hx; rcases hx with ⟨i₂, rfl⟩; exact ⟨i₂, rfl⟩)
    let o₂' : Fin n₂ ≃o S₂ := hf2'_sm.orderIsoOfSurjective
      (fun i₂ => ⟨f₂' i₂, by rw [hS2_eq]; simp⟩)
      (by rintro ⟨x, hx⟩; rw [hS2_eq] at hx; simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx; rcases hx with ⟨i₂, rfl⟩; exact ⟨i₂, rfl⟩)
    have ho2 : o₂ = o₂' := Subsingleton.elim o₂ o₂'
    have hf2_eq : ∀ i₂ : Fin n₂, f₂ i₂ = f₂' i₂ := fun i₂ => congrArg Subtype.val (congrArg (fun (o : Fin n₂ ≃o S₂) => o i₂) ho2)
    have hq21 : q₁.2.1 = q₂.2.1 := by
      ext k
      have hk := k.isLt
      have hn1 : ¬ (2 * j + 1 + (k : ℕ) < 2 * j) := by omega
      have hn2 : ¬ (2 * j + 1 + (k : ℕ) = 2 * j) := by omega
      have hγk := congrArg (fun (σ : Equiv.Perm (Fin n)) => σ ⟨2 * j + 1 + k.val, by omega⟩) hγ
      simp only [Equiv.trans_apply, q353, Equiv.coe_fn_mk, hn1, hn2, ↓reduceDIte] at hγk
      have hidx : (⟨2 * j + 1 + (k : ℕ) - (2 * j + 1), by omega⟩ : Fin n₂) = k := by
        ext; dsimp; omega
      rw [hidx] at hγk
      change f₂ (q₁.2.1 k) = f₂' (q₂.2.1 k) at hγk
      rw [← hf2_eq (q₂.2.1 k)] at hγk
      exact Fin.val_eq_of_eq (hf2_sm.injective hγk)
    have hq22 : q₁.2.2 = q₂.2.2 := by
      funext i₂
      have hax := congrFun ha (f₂ i₂)
      have he1 : e₁ (f₂ i₂) = Sum.inr (Sum.inr i₂) := e₁.apply_symm_apply _
      have he2 : e₂ (f₂ i₂) = Sum.inr (Sum.inr i₂) := by rw [hf2_eq i₂]; exact e₂.apply_symm_apply _
      rw [he1, he2] at hax
      simp only [q352] at hax
      exact hax
    ext1 <;> ext1
    · exact hq11
    · exact hq12
    · exact hq21
    · exact hq22
  · intro p hp
    simp only [Finset.mem_filter, q339, Finset.mem_univ, true_and] at hp
    rcases hp with ⟨⟨hJn, hmo, hdes⟩, ha0, hdiv⟩
    have hsplit := q346 hn p.1 hJn
    have hpos : (p.1⁻¹ ⟨0, hn⟩ : ℕ) = 2 * j := by
      rcases hsplit.1 with ⟨r, hr⟩
      omega
    let S₁ : Finset (Fin n) := (Finset.univ : Finset (Fin n₁)).image (fun k => p.1 ⟨k.val, by have := k.isLt; omega⟩)
    have hS1_card : S₁.card = n₁ := by
      rw [Finset.card_image_of_injective]
      · exact Finset.card_fin _
      · intro k₁ k₂ h
        have hv := congrArg Fin.val (p.1.injective h)
        exact Fin.ext hv
    let e₁ : Fin n₁ ≃o S₁ := S₁.orderIsoOfFin hS1_card
    let S₂ : Finset (Fin n) := (Finset.univ : Finset (Fin n₂)).image (fun k => p.1 ⟨2 * j + 1 + k.val, by have := k.isLt; omega⟩)
    have hS2_card : S₂.card = n₂ := by
      rw [Finset.card_image_of_injective]
      · exact Finset.card_fin _
      · intro k₁ k₂ h
        have hv := congrArg Fin.val (p.1.injective h)
        dsimp at hv
        exact Fin.ext (by omega)
    let e₂ : Fin n₂ ≃o S₂ := S₂.orderIsoOfFin hS2_card
    let γ₁ : Equiv.Perm (Fin n₁) :=
      { toFun := fun k => e₁.symm ⟨p.1 ⟨k.val, by have := k.isLt; omega⟩, by simp [S₁]⟩
        invFun := fun i₁ => ⟨(p.1⁻¹ (e₁ i₁).1 : ℕ), by
          have hmem := (e₁ i₁).2
          simp only [S₁, Finset.mem_image, Finset.mem_univ, true_and] at hmem
          rcases hmem with ⟨k, hk⟩
          rw [← hk, q344]
          exact k.isLt⟩
        left_inv := fun k => by
          simp only [OrderIso.apply_symm_apply]
          ext; dsimp; rw [Equiv.symm_apply_apply]
        right_inv := fun i₁ => by
          simp only [Fin.eta, q345, Subtype.coe_eta]
          exact e₁.symm_apply_apply i₁ }
    let γ₂ : Equiv.Perm (Fin n₂) :=
      { toFun := fun k => e₂.symm ⟨p.1 ⟨2 * j + 1 + k.val, by have := k.isLt; omega⟩, by simp [S₂]⟩
        invFun := fun i₂ => ⟨(p.1⁻¹ (e₂ i₂).1 : ℕ) - (2 * j + 1), by
          have hmem := (e₂ i₂).2
          simp only [S₂, Finset.mem_image, Finset.mem_univ, true_and] at hmem
          rcases hmem with ⟨k, hk⟩
          rw [← hk, q344]
          have := k.isLt
          dsimp
          omega⟩
        left_inv := fun k => by
          have hk := k.isLt
          simp only [OrderIso.apply_symm_apply]
          ext; dsimp; rw [Equiv.symm_apply_apply]; dsimp; omega
        right_inv := fun i₂ => by
          have hmem := (e₂ i₂).2
          simp only [S₂, Finset.mem_image, Finset.mem_univ, true_and] at hmem
          rcases hmem with ⟨k, hk⟩
          have hinv_ge : 2 * j + 1 ≤ (p.1⁻¹ (e₂ i₂).1 : ℕ) := by
            rw [← hk, q344]; dsimp; omega
          have hidx : (⟨2 * j + 1 + ((p.1⁻¹ (e₂ i₂).1 : ℕ) - (2 * j + 1)), by have := (p.1⁻¹ (e₂ i₂).1).isLt; omega⟩ : Fin n) =
              p.1⁻¹ (e₂ i₂).1 := by
            apply Fin.ext; dsimp; exact Nat.add_sub_cancel' hinv_ge
          simp only [hidx, q345, Subtype.coe_eta, e₂.symm_apply_apply] }
    have ha_pos_S1 : ∀ (i₁ : Fin n₁), 0 < (p.2 (e₁ i₁).1 : ℕ) := by
      intro i₁
      by_contra hz
      have hz0 : (p.2 (e₁ i₁).1 : ℕ) = 0 := by omega
      have hmem := (e₁ i₁).2
      simp only [S₁, Finset.mem_image, Finset.mem_univ, true_and] at hmem
      rcases hmem with ⟨k, hk⟩
      have hne0 : (e₁ i₁).1 ≠ ⟨0, hn⟩ := by
        intro heq
        have hinv := congrArg (fun x => p.1⁻¹ x) (hk.trans heq)
        rw [q344] at hinv
        have hv := congrArg Fin.val hinv
        rw [hpos] at hv
        have := k.isLt
        dsimp [n₁] at this hv
        omega
      have hlt0 : ⟨0, hn⟩ < (e₁ i₁).1 := Fin.lt_def.mpr (by
        have := Fin.val_ne_of_ne hne0
        dsimp at this ⊢
        omega)
      have heq0 : p.2 ⟨0, hn⟩ = p.2 (e₁ i₁).1 := Fin.ext (ha0.trans hz0.symm)
      have hinv_lt := q348 hmo hdes hlt0 heq0
      have hinv_v := Fin.lt_def.mp hinv_lt
      rw [← hk, q344, hpos] at hinv_v
      have := k.isLt
      dsimp [n₁] at this hinv_v
      omega
    let a₁ : Fin n₁ → Fin (m - 1) := fun i₁ =>
      ⟨(p.2 (e₁ i₁).1 : ℕ) - 1, by have := (p.2 (e₁ i₁).1).isLt; have := ha_pos_S1 i₁; omega⟩
    let a₂ : Fin n₂ → Fin m := fun i₂ => p.2 (e₂ i₂).1
    have hq1_mem : (γ₁, a₁) ∈ q339 n₁ (m - 1) := by
      simp only [q339, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, ?_, ?_⟩
      · let g₁ : ℕ → ℕ := fun v => if hv : v < n₁ then (e₁ ⟨v, hv⟩).1.val else 0
        have htake_eq : (((List.finRange n).map fun (i : Fin n) => (p.1 i : ℕ)).take (2 * j)) =
            ((List.finRange n₁).map fun (k : Fin n₁) => (γ₁ k : ℕ)).map g₁ := by
          refine List.ext_getElem ?_ ?_
          · simp [n₁]; omega
          · intro k hk1 hk2
            simp only [List.length_take, List.length_map, List.length_finRange] at hk1
            have hk_lt : k < n₁ := by dsimp [n₁]; omega
            rw [List.getElem_take]
            simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk, g₁]
            have hγ_lt : (γ₁ ⟨k, hk_lt⟩ : ℕ) < n₁ := (γ₁ _).isLt
            rw [dif_pos hγ_lt]
            dsimp [γ₁]
            simp
        have hg1_sm : ∀ a ∈ (List.finRange n₁).map (fun (k : Fin n₁) => (γ₁ k : ℕ)),
            ∀ b ∈ (List.finRange n₁).map (fun (k : Fin n₁) => (γ₁ k : ℕ)),
            a < b → g₁ a < g₁ b := by
          intro a ha b hb hab
          simp only [List.mem_map, List.mem_finRange, true_and] at ha hb
          rcases ha with ⟨ka, rfl⟩
          rcases hb with ⟨kb, rfl⟩
          have ha_lt : (γ₁ ka : ℕ) < n₁ := (γ₁ ka).isLt
          have hb_lt : (γ₁ kb : ℕ) < n₁ := (γ₁ kb).isLt
          simp only [g₁, dif_pos ha_lt, dif_pos hb_lt]
          exact Fin.lt_def.mp (e₁.strictMono (Fin.lt_def.mpr hab))
        change q267 ((List.finRange n₁).map fun (k : Fin n₁) => (γ₁ k : ℕ))
        rw [← q343 g₁ _ hg1_sm, ← htake_eq, ← hpos]
        exact hsplit.2.1
      · intro i₁ i₁' hle
        exact Fin.le_def.mpr (Nat.sub_le_sub_right (hmo (e₁.monotone hle)) 1)
      · intro i₁ hi₁ hlt
        let i₁' : Fin n₁ := ⟨(i₁ : ℕ) + 1, hi₁⟩
        have hlt_e : (e₁ i₁).1 < (e₁ i₁').1 := e₁.strictMono (Fin.lt_def.mpr (by dsimp [i₁']; omega))
        have hlt_inv : p.1⁻¹ (e₁ i₁').1 < p.1⁻¹ (e₁ i₁).1 := by
          have hv := Fin.lt_def.mp hlt
          change (γ₁⁻¹ ⟨(i₁ : ℕ) + 1, hi₁⟩ : ℕ) < (γ₁⁻¹ i₁ : ℕ) at hv
          have hmem1 := (e₁ i₁).2
          have hmem2 := (e₁ i₁').2
          simp only [S₁, Finset.mem_image, Finset.mem_univ, true_and] at hmem1 hmem2
          rcases hmem1 with ⟨k₁, hk₁⟩
          rcases hmem2 with ⟨k₂, hk₂⟩
          change (p.1⁻¹ (e₁ i₁').1 : ℕ) < (p.1⁻¹ (e₁ i₁).1 : ℕ) at hv
          exact Fin.lt_def.mpr hv
        have hne_a : p.2 (e₁ i₁).1 ≠ p.2 (e₁ i₁').1 := by
          intro heq
          exact lt_asymm hlt_inv (q348 hmo hdes hlt_e heq)
        have hle_a : p.2 (e₁ i₁).1 ≤ p.2 (e₁ i₁').1 := hmo (le_of_lt hlt_e)
        have hlt_a : (p.2 (e₁ i₁).1 : ℕ) < (p.2 (e₁ i₁').1 : ℕ) :=
          Fin.lt_def.mp (lt_of_le_of_ne hle_a hne_a)
        apply Fin.lt_def.mpr
        change (p.2 (e₁ i₁).1 : ℕ) - 1 < (p.2 (e₁ i₁').1 : ℕ) - 1
        have hp1 := ha_pos_S1 i₁
        have hp2 := ha_pos_S1 i₁'
        omega
    have hq2_mem : (γ₂, a₂) ∈ q339 n₂ m := by
      simp only [q339, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, ?_, ?_⟩
      · let g₂ : ℕ → ℕ := fun v => if hv : v < n₂ then (e₂ ⟨v, hv⟩).1.val else 0
        have hdrop_eq : (((List.finRange n).map fun (i : Fin n) => (p.1 i : ℕ)).drop (2 * j + 1)) =
            ((List.finRange n₂).map fun (k : Fin n₂) => (γ₂ k : ℕ)).map g₂ := by
          refine List.ext_getElem ?_ ?_
          · simp [n₂]; omega
          · intro k hk1 hk2
            simp only [List.length_drop, List.length_map, List.length_finRange] at hk1
            have hk_lt : k < n₂ := by dsimp [n₂]; omega
            rw [List.getElem_drop]
            simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk, g₂]
            have hγ_lt : (γ₂ ⟨k, hk_lt⟩ : ℕ) < n₂ := (γ₂ _).isLt
            rw [dif_pos hγ_lt]
            dsimp [γ₂]
            simp
        have hg2_sm : ∀ a ∈ (List.finRange n₂).map (fun (k : Fin n₂) => (γ₂ k : ℕ)),
            ∀ b ∈ (List.finRange n₂).map (fun (k : Fin n₂) => (γ₂ k : ℕ)),
            a < b → g₂ a < g₂ b := by
          intro a ha b hb hab
          simp only [List.mem_map, List.mem_finRange, true_and] at ha hb
          rcases ha with ⟨ka, rfl⟩
          rcases hb with ⟨kb, rfl⟩
          have ha_lt : (γ₂ ka : ℕ) < n₂ := (γ₂ ka).isLt
          have hb_lt : (γ₂ kb : ℕ) < n₂ := (γ₂ kb).isLt
          simp only [g₂, dif_pos ha_lt, dif_pos hb_lt]
          exact Fin.lt_def.mp (e₂.strictMono (Fin.lt_def.mpr hab))
        change q267 ((List.finRange n₂).map fun (k : Fin n₂) => (γ₂ k : ℕ))
        rw [← q343 g₂ _ hg2_sm, ← hdrop_eq, ← hpos]
        exact hsplit.2.2
      · intro i₂ i₂' hle
        exact hmo (e₂.monotone hle)
      · intro i₂ hi₂ hlt
        let i₂' : Fin n₂ := ⟨(i₂ : ℕ) + 1, hi₂⟩
        have hlt_e : (e₂ i₂).1 < (e₂ i₂').1 := e₂.strictMono (Fin.lt_def.mpr (by dsimp [i₂']; omega))
        have hlt_inv : p.1⁻¹ (e₂ i₂').1 < p.1⁻¹ (e₂ i₂).1 := by
          have hv := Fin.lt_def.mp hlt
          change (γ₂⁻¹ ⟨(i₂ : ℕ) + 1, hi₂⟩ : ℕ) < (γ₂⁻¹ i₂ : ℕ) at hv
          have hmem1 := (e₂ i₂).2
          have hmem2 := (e₂ i₂').2
          simp only [S₂, Finset.mem_image, Finset.mem_univ, true_and] at hmem1 hmem2
          rcases hmem1 with ⟨k₁, hk₁⟩
          rcases hmem2 with ⟨k₂, hk₂⟩
          have h1v : 2 * j + 1 ≤ (p.1⁻¹ (e₂ i₂).1 : ℕ) := by
            rw [← hk₁, q344]; dsimp; omega
          have h2v : 2 * j + 1 ≤ (p.1⁻¹ (e₂ i₂').1 : ℕ) := by
            rw [← hk₂, q344]; dsimp; omega
          change (p.1⁻¹ (e₂ i₂').1 : ℕ) - (2 * j + 1) < (p.1⁻¹ (e₂ i₂).1 : ℕ) - (2 * j + 1) at hv
          exact Fin.lt_def.mpr (by omega)
        have hne_a : p.2 (e₂ i₂).1 ≠ p.2 (e₂ i₂').1 := by
          intro heq
          exact lt_asymm hlt_inv (q348 hmo hdes hlt_e heq)
        exact lt_of_le_of_ne (hmo (le_of_lt hlt_e)) hne_a
    refine ⟨((γ₁, a₁), (γ₂, a₂)), Finset.mem_product.mpr ⟨hq1_mem, hq2_mem⟩, ?_⟩
    let f : Fin n → T := fun x =>
      if h0 : (x : ℕ) = 0 then Sum.inl ()
      else if h1 : (p.1⁻¹ x : ℕ) < n₁ then
        Sum.inr (Sum.inl (e₁.symm ⟨x, by
          simp only [S₁, Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨⟨(p.1⁻¹ x : ℕ), h1⟩, by simp⟩⟩))
      else
        Sum.inr (Sum.inr (e₂.symm ⟨x, by
          have hx_ne : x ≠ ⟨0, hn⟩ := fun heq => h0 (congrArg Fin.val heq)
          have hinv_ne : (p.1⁻¹ x : ℕ) ≠ 2 * j := by
            intro heq
            have hinv_eq : p.1⁻¹ x = p.1⁻¹ ⟨0, hn⟩ := Fin.ext (heq.trans hpos.symm)
            exact hx_ne (p.1⁻¹.injective hinv_eq)
          have hx_lt := (p.1⁻¹ x).isLt
          dsimp [n₁] at h1
          simp only [Equiv.Perm.inv_def] at h1 hx_lt hinv_ne hpos ⊢
          simp only [S₂, Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨⟨(p.1.symm x : ℕ) - (2 * j + 1), by dsimp [n₂]; omega⟩, by
            have hidx : (⟨2 * j + 1 + ((p.1.symm x : ℕ) - (2 * j + 1)), by omega⟩ : Fin n) = p.1.symm x := by
              apply Fin.ext; dsimp; omega
            rw [hidx, Equiv.apply_symm_apply]⟩⟩))
    have hf_val : ∀ x : Fin n, q352 hm a₁ a₂ (f x) = p.2 x := by
      intro x
      dsimp only [f]
      by_cases h0 : (x : ℕ) = 0
      · rw [dif_pos h0]
        have hx0 : x = ⟨0, hn⟩ := Fin.ext h0
        rw [hx0]
        exact Fin.ext ha0.symm
      · by_cases h1 : (p.1⁻¹ x : ℕ) < n₁
        · rw [dif_neg h0, dif_pos h1]
          simp only [q352, a₁, e₁.apply_symm_apply]
          have hp_pos : 0 < (p.2 x : ℕ) := by
            have hne := ha_pos_S1 (e₁.symm ⟨x, by
              simp only [S₁, Finset.mem_image, Finset.mem_univ, true_and]
              exact ⟨⟨(p.1⁻¹ x : ℕ), h1⟩, by simp⟩⟩)
            rwa [e₁.apply_symm_apply] at hne
          apply Fin.ext; dsimp; omega
        · rw [dif_neg h0, dif_neg h1]
          simp only [q352, a₂, e₂.apply_symm_apply]
    have hf_sm : ∀ x y : Fin n, x < y → q350 a₁ a₂ (f x) < q350 a₁ a₂ (f y) := by
      intro x y hxy
      have hcolor : ∀ z : Fin n, (ofLex (q350 a₁ a₂ (f z))).1 = (p.2 z : ℕ) := by
        intro z
        have h1 : ∀ t : T, (ofLex (q350 a₁ a₂ t)).1 = (q352 hm a₁ a₂ t : ℕ) := by
          intro t; cases t with | inl _ => rfl | inr t' => cases t' <;> rfl
        rw [h1 (f z), hf_val z]
      have hle_a : (p.2 x : ℕ) ≤ (p.2 y : ℕ) := hmo (le_of_lt hxy)
      rcases eq_or_lt_of_le hle_a with heq_a | hlt_a
      · have hinv_lt := q348 hmo hdes hxy (Fin.ext heq_a)
        have hinv_v := Fin.lt_def.mp hinv_lt
        dsimp only [f]
        by_cases hx0 : (x : ℕ) = 0
        · have hy0 : ¬ ((y : ℕ) = 0) := by
            have := Fin.lt_def.mp hxy; omega
          have hy1 : ¬ ((p.1⁻¹ y : ℕ) < n₁) := by
            have hx_eq : x = ⟨0, hn⟩ := Fin.ext hx0
            rw [hx_eq] at hinv_v
            rw [hpos] at hinv_v
            dsimp [n₁]
            simp only [Equiv.Perm.inv_def] at hinv_v ⊢
            omega
          rw [dif_pos hx0, dif_neg hy0, dif_neg hy1]
          simp only [q350, Prod.Lex.toLex_lt_toLex]
          right; refine ⟨by have hx_eq : x = ⟨0, hn⟩ := Fin.ext hx0; simp only [a₂, e₂.apply_symm_apply]; rw [← heq_a, hx_eq, ha0], ?_⟩
          left; omega
        · have hy0 : ¬ ((y : ℕ) = 0) := by
            have := Fin.lt_def.mp hxy; omega
          rw [dif_neg hx0, dif_neg hy0]
          by_cases hx1 : (p.1⁻¹ x : ℕ) < n₁
          · rw [dif_pos hx1]
            by_cases hy1 : (p.1⁻¹ y : ℕ) < n₁
            · rw [dif_pos hy1]
              simp only [q350, Prod.Lex.toLex_lt_toLex]
              right; refine ⟨?_, ?_⟩
              · have hcx := congrArg Fin.val (hf_val x)
                have hcy := congrArg Fin.val (hf_val y)
                dsimp only [f] at hcx hcy
                rw [dif_neg hx0, dif_pos hx1] at hcx
                rw [dif_neg hy0, dif_pos hy1] at hcy
                simp only [q352] at hcx hcy
                omega
              · right; refine ⟨trivial, ?_⟩
                exact Fin.lt_def.mp (e₁.symm.strictMono (Subtype.mk_lt_mk.mpr hxy))
            · rw [dif_neg hy1]
              simp only [q350, Prod.Lex.toLex_lt_toLex]
              right; refine ⟨?_, ?_⟩
              · have hcx := congrArg Fin.val (hf_val x)
                have hcy := congrArg Fin.val (hf_val y)
                dsimp only [f] at hcx hcy
                rw [dif_neg hx0, dif_pos hx1] at hcx
                rw [dif_neg hy0, dif_neg hy1] at hcy
                simp only [q352] at hcx hcy
                omega
              · left; omega
          · have hy1 : ¬ ((p.1⁻¹ y : ℕ) < n₁) := by omega
            rw [dif_neg hx1, dif_neg hy1]
            simp only [q350, Prod.Lex.toLex_lt_toLex]
            right; refine ⟨?_, ?_⟩
            · have hcx := congrArg Fin.val (hf_val x)
              have hcy := congrArg Fin.val (hf_val y)
              dsimp only [f] at hcx hcy
              rw [dif_neg hx0, dif_neg hx1] at hcx
              rw [dif_neg hy0, dif_neg hy1] at hcy
              simp only [q352] at hcx hcy
              omega
            · right; refine ⟨trivial, ?_⟩
              exact Fin.lt_def.mp (e₂.symm.strictMono (Subtype.mk_lt_mk.mpr hxy))
      · have hcx := hcolor x
        have hcy := hcolor y
        have h1 : ∀ t : T, (ofLex (q350 a₁ a₂ t)).1 = (q352 hm a₁ a₂ t : ℕ) := by
          intro t; cases t with | inl _ => rfl | inr t' => cases t' <;> rfl
        rcases hfx' : f x with _ | (i₁ | i₂) <;> rcases hfy' : f y with _ | (i₁' | i₂') <;>
        · have hlt_1 : (ofLex (q350 a₁ a₂ (f x))).1 < (ofLex (q350 a₁ a₂ (f y))).1 := by
            rw [hcx, hcy]; exact hlt_a
          rw [hfx', hfy'] at hlt_1
          simp only [q350, ofLex_toLex] at hlt_1 ⊢
          rw [Prod.Lex.toLex_lt_toLex]
          left; exact hlt_1
    have hf_surj : Function.Surjective f := by
      intro t
      cases t with
      | inl _ =>
        refine ⟨⟨0, hn⟩, ?_⟩
        simp [f]
      | inr t' =>
        cases t' with
        | inl i₁ =>
          let x := (e₁ i₁).1
          have hx0 : ¬ ((x : ℕ) = 0) := by
            intro h0
            have hx_eq : x = ⟨0, hn⟩ := Fin.ext h0
            have hmem := (e₁ i₁).2
            simp only [S₁, Finset.mem_image, Finset.mem_univ, true_and] at hmem
            rcases hmem with ⟨k, hk⟩
            have hinv := congrArg (fun z => p.1⁻¹ z) (hk.trans hx_eq)
            rw [q344] at hinv
            have hv := congrArg Fin.val hinv
            rw [hpos] at hv
            have := k.isLt
            dsimp [n₁] at this hv
            omega
          have hx1 : (p.1⁻¹ x : ℕ) < n₁ := by
            have hmem := (e₁ i₁).2
            simp only [S₁, Finset.mem_image, Finset.mem_univ, true_and] at hmem
            rcases hmem with ⟨k, hk⟩
            dsimp [x]
            rw [← hk]
            simp only [Equiv.symm_apply_apply]
            exact k.isLt
          refine ⟨x, ?_⟩
          dsimp only [f]
          rw [dif_neg hx0, dif_pos hx1]
          simp [x]
        | inr i₂ =>
          let x := (e₂ i₂).1
          have hx0 : ¬ ((x : ℕ) = 0) := by
            intro h0
            have hx_eq : x = ⟨0, hn⟩ := Fin.ext h0
            have hmem := (e₂ i₂).2
            simp only [S₂, Finset.mem_image, Finset.mem_univ, true_and] at hmem
            rcases hmem with ⟨k, hk⟩
            have hinv := congrArg (fun z => p.1⁻¹ z) (hk.trans hx_eq)
            rw [q344] at hinv
            have hv := congrArg Fin.val hinv
            rw [hpos] at hv
            dsimp at hv
            omega
          have hx1 : ¬ ((p.1⁻¹ x : ℕ) < n₁) := by
            have hmem := (e₂ i₂).2
            simp only [S₂, Finset.mem_image, Finset.mem_univ, true_and] at hmem
            rcases hmem with ⟨k, hk⟩
            dsimp [x]
            rw [← hk]
            simp only [Equiv.symm_apply_apply]
            dsimp [n₁]
            omega
          refine ⟨x, ?_⟩
          dsimp only [f]
          rw [dif_neg hx0, dif_neg hx1]
          simp [x]
    have he_eq : ∀ x : Fin n, q357 hj a₁ a₂ x = f x :=
      q360 hj a₁ a₂ f hf_sm hf_surj
    dsimp [merge]
    ext1
    · apply Equiv.symm_bijective.injective
      refine Equiv.ext fun x => ?_
      change (q353 hj γ₁ γ₂).symm (q357 hj a₁ a₂ x) = p.1⁻¹ x
      rw [he_eq x]
      dsimp only [f]
      by_cases hx0 : (x : ℕ) = 0
      · rw [dif_pos hx0]
        dsimp [q353]
        have hx_eq : x = ⟨0, hn⟩ := Fin.ext hx0
        rw [hx_eq]
        exact Fin.ext hpos.symm
      · by_cases hx1 : (p.1⁻¹ x : ℕ) < n₁
        · rw [dif_neg hx0, dif_pos hx1]
          dsimp only [q353, γ₁]
          simp
        · rw [dif_neg hx0, dif_neg hx1]
          dsimp only [q353, γ₂]
          have hinv_ge : 2 * j + 1 ≤ (p.1⁻¹ x : ℕ) := by
            have hx_ne : x ≠ ⟨0, hn⟩ := fun heq => hx0 (congrArg Fin.val heq)
            have hinv_ne : (p.1⁻¹ x : ℕ) ≠ 2 * j := by
              intro heq
              exact hx_ne (p.1⁻¹.injective (Fin.ext (heq.trans hpos.symm)))
            dsimp only [n₁] at hx1
            omega
          have hidx : (⟨2 * j + 1 + ((p.1.symm x : ℕ) - (2 * j + 1)), by have := (p.1.symm x).isLt; omega⟩ : Fin n) =
              p.1.symm x := by
            simp only [Equiv.Perm.inv_def] at hinv_ge
            apply Fin.ext; dsimp only; omega
          simp only [Equiv.coe_fn_symm_mk, e₂.apply_symm_apply, hidx, Equiv.Perm.inv_def]
    · funext x
      dsimp
      rw [he_eq x, hf_val x]

lemma q362 {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    (q339 n m).card = (q339 n (m - 1)).card +
      ∑ j ∈ Finset.range ((n + 1) / 2),
        (q339 (2 * j) (m - 1)).card * (q339 (n - 1 - 2 * j) m).card := by
  have hsplit : (q339 n m).card =
      ((q339 n m).filter (fun p => (p.2 ⟨0, hn⟩ : ℕ) ≠ 0)).card +
      ((q339 n m).filter (fun p => (p.2 ⟨0, hn⟩ : ℕ) = 0)).card := by
    rw [add_comm]
    exact (Finset.card_filter_add_card_filter_not (s := q339 n m)
      (fun p => (p.2 ⟨0, hn⟩ : ℕ) = 0)).symm
  rw [hsplit, q349 n m hn hm]
  congr 1
  have hmaps : Set.MapsTo (fun p => (p.1⁻¹ ⟨0, hn⟩ : ℕ) / 2)
      (((q339 n m).filter (fun p => (p.2 ⟨0, hn⟩ : ℕ) = 0)) :
        Set (Equiv.Perm (Fin n) × (Fin n → Fin m)))
      ((Finset.range ((n + 1) / 2)) : Set ℕ) := by
    intro p hp
    simp only [Finset.mem_coe, Finset.mem_filter, q339, Finset.mem_univ, true_and,
      Finset.mem_range] at hp ⊢
    have hev := (q346 hn p.1 hp.1.1).1
    have hlt := (p.1⁻¹ ⟨0, hn⟩).isLt
    rcases hev with ⟨r, hr⟩
    omega
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [Finset.mem_range] at hj
  have hj2 : 2 * j < n := by omega
  rw [← q361 hn hm hj2]
  congr 1
  ext p
  simp only [Finset.mem_filter]
  tauto

lemma q363 (n m : ℕ) : (q339 n m).card = q298 n m := by
  induction n using Nat.strong_induction_on generalizing m with
  | h n ih =>
    cases n with
    | zero =>
      rw [q340, q299]
    | succ n' =>
      induction m with
      | zero =>
        rw [q341 (Nat.succ_pos n'), q300 (Nat.succ_pos n')]
      | succ m' ihm =>
        rw [q362 (Nat.succ_pos n') (Nat.succ_pos m'),
            q312 (Nat.succ_pos m')]
        have hm_sub : m'.succ - 1 = m' := Nat.succ_sub_one m'
        have hn_sub : n'.succ - 1 = n' := Nat.succ_sub_one n'
        rw [hm_sub, hn_sub]
        simp only [Nat.succ_eq_add_one] at ihm ⊢
        rw [ihm]
        congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        simp only [Finset.mem_range] at hj
        have hlt1 : 2 * j < n' + 1 := by omega
        have hlt2 : n' - 2 * j < n' + 1 := by omega
        rw [ih (2 * j) hlt1 m', ih (n' - 2 * j) hlt2 (m' + 1)]

theorem q364 (n m : ℕ) : q330 n m = q298 n m := by
  rw [← q342, q363]

end Part2ZigZag


namespace Part2PAlt

open OMA.S_arxiv_2510_22385
open scoped Classical

def q296 {n m : ℕ} (g : Fin n → Fin m) : Prop :=
  ∀ (i : Fin n) (h : (i : ℕ) + 1 < n),
    if Even (i : ℕ) then g i ≤ g ⟨(i : ℕ) + 1, h⟩
    else g ⟨(i : ℕ) + 1, h⟩ ≤ g i

noncomputable def q297 (n m : ℕ) : Finset (Fin n → Fin m) :=
  (Finset.univ : Finset (Fin n → Fin m)).filter q296

noncomputable def q298 (n m : ℕ) : ℕ :=
  (q297 n m).card

noncomputable def q365 (n m : ℕ) : ℕ :=
  if n = 0 then 1
  else ∑ w ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).filter IsAlt,
    Nat.choose (m + n - 1 - permBigDes w⁻¹) n

/-! ### Tie-breaking encoding and sorting helpers -/

private def q366 (i : ℕ) : ℕ :=
  if i = 0 then 0 else if Even i then i - 1 else i + 1

private lemma q367 (i : ℕ) : q366 (q366 i) = i := by
  rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩
  · cases k with
    | zero => simp [q366]
    | succ k =>
      simp only [q366, Nat.even_iff]
      split_ifs <;> omega
  · simp only [q366, Nat.even_iff]
    split_ifs <;> omega

private lemma q368 : Function.Injective q366 := by
  intro i j h
  have := congrArg q366 h
  simpa [q367] using this

private lemma q369 (i : ℕ) : q366 i ≤ i + 1 := by
  simp only [q366, Nat.even_iff]
  split_ifs <;> omega

private lemma q370 (i : ℕ) : i - 1 ≤ q366 i := by
  simp only [q366, Nat.even_iff]
  split_ifs <;> omega

private lemma q371 {i : ℕ} (hi : Even i) : q366 i < q366 (i + 1) := by
  rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩
  · cases k with
    | zero => simp [q366]
    | succ k =>
      simp [q366]
      omega
  · exact absurd hi (Nat.not_even_two_mul_add_one k)

private lemma q372 {i : ℕ} (hi : ¬ Even i) : q366 (i + 1) < q366 i := by
  rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩
  · exact absurd (even_two_mul k) hi
  · simp [q366, Nat.even_iff]

private lemma q373 {i n : ℕ} (hi : i < n) : q366 i < n + 2 := by
  have := q369 i
  omega

private def q374 {n m : ℕ} (g : Fin n → Fin m) (x : Fin n) : ℕ :=
  (g x : ℕ) * (n + 2) + q366 (x : ℕ)

private lemma q375 {n m : ℕ} (g : Fin n → Fin m) (x y : Fin n) :
    q374 g x < q374 g y ↔
      (g x : ℕ) < (g y : ℕ) ∨ ((g x : ℕ) = (g y : ℕ) ∧ q366 (x : ℕ) < q366 (y : ℕ)) := by
  unfold q374
  have hx : q366 (x : ℕ) < n + 2 := q373 x.isLt
  have hy : q366 (y : ℕ) < n + 2 := q373 y.isLt
  constructor
  · intro h
    by_cases hlt : (g x : ℕ) < (g y : ℕ)
    · exact Or.inl hlt
    · by_cases heq : (g x : ℕ) = (g y : ℕ)
      · rw [heq] at h
        exact Or.inr ⟨heq, by omega⟩
      · exfalso
        have hgt : (g y : ℕ) + 1 ≤ (g x : ℕ) := by omega
        have hmul : ((g y : ℕ) + 1) * (n + 2) ≤ (g x : ℕ) * (n + 2) :=
          Nat.mul_le_mul_right (n + 2) hgt
        linarith
  · rintro (hlt | ⟨heq, heps⟩)
    · have hle : (g x : ℕ) + 1 ≤ (g y : ℕ) := hlt
      have hmul : ((g x : ℕ) + 1) * (n + 2) ≤ (g y : ℕ) * (n + 2) :=
        Nat.mul_le_mul_right (n + 2) hle
      linarith
    · rw [heq]
      omega

private lemma q376 {n m : ℕ} (g : Fin n → Fin m) :
    Function.Injective (q374 g) := by
  intro x y h
  have h1 : ¬ q374 g x < q374 g y := by omega
  have h2 : ¬ q374 g y < q374 g x := by omega
  rw [q375] at h1 h2
  push Not at h1 h2
  have hg : (g x : ℕ) = (g y : ℕ) := by omega
  have heps : q366 (x : ℕ) = q366 (y : ℕ) := by
    have h1' := h1.2 hg
    have h2' := h2.2 hg.symm
    omega
  exact Fin.ext (q368 heps)

private lemma q377 {n : ℕ} {f : Fin n → ℕ}
    {σ₁ σ₂ : Equiv.Perm (Fin n)}
    (h₁ : StrictMono (f ∘ σ₁)) (h₂ : StrictMono (f ∘ σ₂)) :
    σ₁ = σ₂ := by
  let τ : Equiv.Perm (Fin n) := σ₂⁻¹ * σ₁
  have hmono : Monotone ⇑τ := by
    intro a b hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · have h1 : f (σ₁ a) < f (σ₁ b) := h₁ hlt
      have h2 : f (σ₂ (τ a)) < f (σ₂ (τ b)) := by
        simpa [τ, Equiv.Perm.mul_apply] using h1
      exact le_of_lt (h₂.lt_iff_lt.mp h2)
  have hsort : Tuple.sort ⇑τ = 1 := Tuple.sort_eq_refl_iff_monotone.mpr hmono
  rw [Tuple.sort_perm] at hsort
  have hτ : τ = 1 := by
    simpa using congrArg Inv.inv hsort
  calc
    σ₁ = σ₂ * (σ₂⁻¹ * σ₁) := by simp
    _ = σ₂ * τ := rfl
    _ = σ₂ := by simp [hτ]

/-! ### Stars-and-bars for non-decreasing sequences strict at big descents -/

private def q378 {n : ℕ} (σ : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  (Finset.univ : Finset (Fin n)).filter fun i : Fin n =>
    ∃ h : (i : ℕ) + 1 < n, (σ ⟨(i : ℕ) + 1, h⟩ : ℕ) + 1 < (σ i : ℕ)

private lemma q379 {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (q378 σ).card = permBigDes σ := rfl

private lemma q380 {k : ℕ} (σ : Equiv.Perm (Fin (k + 1))) :
    q378 σ ⊆ Finset.Iio (Fin.last k) := by
  intro i hi
  simp only [q378, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  rcases hi with ⟨h, _⟩
  simp only [Finset.mem_Iio, Fin.lt_def, Fin.val_last]
  omega

private lemma q381 {k : ℕ} (σ : Equiv.Perm (Fin (k + 1))) :
    permBigDes σ ≤ k := by
  rw [← q379]
  calc
    (q378 σ).card ≤ (Finset.Iio (Fin.last k)).card :=
      Finset.card_le_card (q380 σ)
    _ = k := by simp

private noncomputable def q382 {n : ℕ} (σ : Equiv.Perm (Fin n)) (j : Fin n) : ℕ :=
  ((Finset.Iio j).filter fun i => i ∉ q378 σ).card

private lemma q383 {n : ℕ} (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    q382 σ j ≤ (j : ℕ) := by
  calc
    q382 σ j ≤ (Finset.Iio j).card := Finset.card_filter_le _ _
    _ = (j : ℕ) := Fin.card_Iio j

private lemma q384 {k : ℕ} (σ : Equiv.Perm (Fin (k + 1)))
    {i : Fin k} (hi : i.castSucc ∈ q378 σ) :
    q382 σ i.succ = q382 σ i.castSucc := by
  unfold q382
  congr 1
  ext r
  simp only [Finset.mem_filter, Finset.mem_Iio, Fin.lt_def, Fin.val_succ, Fin.val_castSucc]
  constructor
  · rintro ⟨hr, hrnot⟩
    refine ⟨?_, hrnot⟩
    by_contra hle
    have hreq : r = i.castSucc := Fin.ext (by simp only [Fin.val_castSucc]; omega)
    subst hreq
    exact hrnot hi
  · rintro ⟨hr, hrnot⟩
    exact ⟨by omega, hrnot⟩

private lemma q385 {k : ℕ} (σ : Equiv.Perm (Fin (k + 1)))
    {i : Fin k} (hi : i.castSucc ∉ q378 σ) :
    q382 σ i.succ = q382 σ i.castSucc + 1 := by
  unfold q382
  have hset :
      ((Finset.Iio i.succ).filter fun r => r ∉ q378 σ) =
        insert i.castSucc ((Finset.Iio i.castSucc).filter fun r => r ∉ q378 σ) := by
    ext r
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_Iio, Fin.lt_def,
      Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]
    constructor
    · rintro ⟨hr, hrnot⟩
      by_cases hlt : (r : ℕ) < (i : ℕ)
      · exact Or.inr ⟨hlt, hrnot⟩
      · exact Or.inl (by omega)
    · rintro (hr | ⟨hr, hrnot⟩)
      · refine ⟨by omega, ?_⟩
        have hreq : r = i.castSucc := Fin.ext (by simpa using hr)
        rwa [hreq]
      · exact ⟨by omega, hrnot⟩
  rw [hset, Finset.card_insert_of_notMem]
  simp

private lemma q386 {k : ℕ} (σ : Equiv.Perm (Fin (k + 1))) :
    q382 σ (Fin.last k) + permBigDes σ = k := by
  unfold q382
  rw [← q379]
  have hmem :
      ((Finset.Iio (Fin.last k)).filter fun i => ¬ (i ∉ q378 σ)) = q378 σ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Iio, not_not]
    exact ⟨fun h => h.2, fun hi => ⟨Finset.mem_Iio.mp (q380 σ hi), hi⟩⟩
  have hsum := Finset.card_filter_add_card_filter_not
    (s := Finset.Iio (Fin.last k)) (fun i => i ∉ q378 σ)
  rw [hmem, Fin.card_Iio, Fin.val_last] at hsum
  exact hsum

private lemma q387 {k : ℕ} (σ : Equiv.Perm (Fin (k + 1)))
    (j : Fin (k + 1)) :
    q382 σ (Fin.last k) ≤ q382 σ j + (k - (j : ℕ)) := by
  unfold q382
  have hsub :
      ((Finset.Iio (Fin.last k)).filter fun i => i ∉ q378 σ) ⊆
        ((Finset.Iio j).filter fun i => i ∉ q378 σ) ∪ Finset.Ico j (Fin.last k) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_Iio, Finset.mem_union, Finset.mem_Ico] at hi ⊢
    by_cases hij : i < j
    · exact Or.inl ⟨hij, hi.2⟩
    · exact Or.inr ⟨le_of_not_gt hij, hi.1⟩
  have hico : (Finset.Ico j (Fin.last k)).card ≤ k - (j : ℕ) := by
    rw [← Nat.card_Ico (j : ℕ) k]
    refine Finset.card_le_card_of_injOn (fun i : Fin (k + 1) => (i : ℕ)) ?_ ?_
    · intro i hi
      simp only [Finset.coe_Ico, Set.mem_Ico, Fin.le_def, Fin.lt_def, Fin.val_last] at hi ⊢
      exact hi
    · intro a _ b _ hab
      exact Fin.ext hab
  calc
    ((Finset.Iio (Fin.last k)).filter fun i => i ∉ q378 σ).card
      ≤ (((Finset.Iio j).filter fun i => i ∉ q378 σ) ∪ Finset.Ico j (Fin.last k)).card :=
        Finset.card_le_card hsub
    _ ≤ ((Finset.Iio j).filter fun i => i ∉ q378 σ).card +
          (Finset.Ico j (Fin.last k)).card :=
        Finset.card_union_le _ _
    _ ≤ ((Finset.Iio j).filter fun i => i ∉ q378 σ).card + (k - (j : ℕ)) :=
        Nat.add_le_add_left hico _

private lemma q388 {n : ℕ} {c : Fin n → ℕ} (hc : StrictMono c) :
    ∀ j : Fin n, (j : ℕ) ≤ c j := by
  intro ⟨j, hj⟩
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    have h1 : j ≤ c ⟨j, Nat.lt_of_succ_lt hj⟩ := ih (Nat.lt_of_succ_lt hj)
    have h2 : c ⟨j, Nat.lt_of_succ_lt hj⟩ < c ⟨j + 1, hj⟩ :=
      hc (by simp [Fin.lt_def])
    dsimp
    omega

private lemma q389 {k : ℕ} {c : Fin (k + 1) → ℕ}
    (hc : StrictMono c) (j : Fin (k + 1)) :
    c j + (k - (j : ℕ)) ≤ c (Fin.last k) := by
  have hgen : ∀ d : ℕ, ∀ j : Fin (k + 1), k - (j : ℕ) = d →
      c j + d ≤ c (Fin.last k) := by
    intro d
    induction d with
    | zero =>
      intro j hj
      have hlast : j = Fin.last k := Fin.ext (by simp; omega)
      subst hlast
      simp
    | succ d ih =>
      intro j hj
      let j' : Fin (k + 1) := ⟨(j : ℕ) + 1, by omega⟩
      have hlt : j < j' := by simp [j', Fin.lt_def]
      have hc_step : c j < c j' := hc hlt
      have hrec : c j' + d ≤ c (Fin.last k) := ih j' (by simp [j']; omega)
      omega
  exact hgen (k - (j : ℕ)) j rfl

private def q390 {n m : ℕ} (σ : Equiv.Perm (Fin n)) (a : Fin n → Fin m) : Prop :=
  Monotone a ∧
    ∀ (j : Fin n) (h : (j : ℕ) + 1 < n),
      (σ ⟨(j : ℕ) + 1, h⟩ : ℕ) + 1 < (σ j : ℕ) → a j < a ⟨(j : ℕ) + 1, h⟩

private noncomputable def q391 (n m : ℕ) (σ : Equiv.Perm (Fin n)) :
    Finset (Fin n → Fin m) :=
  (Finset.univ : Finset (Fin n → Fin m)).filter (q390 σ)

private lemma q392 {k : ℕ} (σ : Equiv.Perm (Fin (k + 1))) (i : Fin k) :
    i.castSucc ∈ q378 σ ↔ (σ i.succ : ℕ) + 1 < (σ i.castSucc : ℕ) := by
  simp only [q378, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h, hlt⟩
    have hsucc : (⟨(i.castSucc : ℕ) + 1, h⟩ : Fin (k + 1)) = i.succ := Fin.ext rfl
    rwa [← hsucc]
  · intro hlt
    refine ⟨by simp, ?_⟩
    have hsucc : (⟨(i.castSucc : ℕ) + 1, by simp⟩ : Fin (k + 1)) = i.succ := Fin.ext rfl
    rwa [hsucc]

private lemma q393 {k m : ℕ} (σ : Equiv.Perm (Fin (k + 1)))
    (a : Fin (k + 1) → Fin m) :
    q390 σ a ↔
      (∀ i : Fin k, a i.castSucc ≤ a i.succ) ∧
        (∀ i : Fin k, i.castSucc ∈ q378 σ → a i.castSucc < a i.succ) := by
  constructor
  · rintro ⟨hmono, hstrict⟩
    refine ⟨Fin.monotone_iff_le_succ.mp hmono, ?_⟩
    intro i hi
    rw [q392] at hi
    have hlt : (i.castSucc : ℕ) + 1 < k + 1 := by simp
    have hsucc : (⟨(i.castSucc : ℕ) + 1, hlt⟩ : Fin (k + 1)) = i.succ := Fin.ext rfl
    have hs := hstrict i.castSucc hlt (by rwa [hsucc])
    rwa [hsucc] at hs
  · rintro ⟨hmono, hstrict⟩
    refine ⟨Fin.monotone_iff_le_succ.mpr hmono, ?_⟩
    intro j hj hbig
    let i : Fin k := ⟨(j : ℕ), by omega⟩
    have hcast : i.castSucc = j := Fin.ext rfl
    have hsucc : (⟨(j : ℕ) + 1, hj⟩ : Fin (k + 1)) = i.succ := Fin.ext rfl
    rw [hsucc, ← hcast]
    apply hstrict i
    rw [q392, hcast, ← hsucc]
    exact hbig

private lemma q394 (k m : ℕ) (hm : 1 ≤ m) (σ : Equiv.Perm (Fin (k + 1))) :
    (q391 (k + 1) m σ).card =
      Nat.choose (m + (k + 1) - 1 - permBigDes σ) (k + 1) := by
  let M : ℕ := m + k - permBigDes σ
  have hM : m + (k + 1) - 1 - permBigDes σ = M := rfl
  rw [hM, ← Finset.card_range M, ← Finset.card_powersetCard (k + 1) (Finset.range M)]
  refine Finset.card_bij'
    (fun a _ => Finset.univ.image (fun j : Fin (k + 1) => (a j : ℕ) + q382 σ j))
    (fun s hs => fun j : Fin (k + 1) =>
      let hs_mem := Finset.mem_powersetCard.mp hs
      let c := ⇑(s.orderEmbOfFin hs_mem.2)
      ⟨c j - q382 σ j, by
        have hc_strict : StrictMono c := (s.orderEmbOfFin hs_mem.2).strictMono
        have hc_mem : c (Fin.last k) ∈ s := Finset.orderEmbOfFin_mem s hs_mem.2 (Fin.last k)
        have hc_lt : c (Fin.last k) < M := Finset.mem_range.mp (hs_mem.1 hc_mem)
        have h1 : q382 σ (Fin.last k) ≤ q382 σ j + (k - (j : ℕ)) :=
          q387 σ j
        have h2 : c j + (k - (j : ℕ)) ≤ c (Fin.last k) :=
          q389 hc_strict j
        have h3 : q382 σ (Fin.last k) + permBigDes σ = k :=
          q386 σ
        have h4 : permBigDes σ ≤ k := q381 σ
        have h5 : q382 σ j ≤ (j : ℕ) := q383 σ j
        have h6 : (j : ℕ) ≤ c j := q388 hc_strict j
        dsimp [M] at hc_lt
        omega⟩)
    ?_ ?_ ?_ ?_
  · intro a ha
    simp only [q391, Finset.mem_filter, Finset.mem_univ, true_and] at ha
    rw [q393] at ha
    let c : Fin (k + 1) → ℕ := fun j => (a j : ℕ) + q382 σ j
    have hc_strict : StrictMono c := by
      rw [Fin.strictMono_iff_lt_succ]
      intro i
      dsimp [c]
      by_cases hi : i.castSucc ∈ q378 σ
      · have hnb := q384 σ hi
        have halt := ha.2 i hi
        rw [Fin.lt_def] at halt
        omega
      · have hnb := q385 σ hi
        have hale := ha.1 i
        rw [Fin.le_def] at hale
        omega
    rw [Finset.mem_powersetCard]
    refine ⟨?_, ?_⟩
    · intro x hx
      rw [Finset.mem_image] at hx
      rcases hx with ⟨j, _, rfl⟩
      rw [Finset.mem_range]
      have hle_last : c j ≤ c (Fin.last k) := hc_strict.monotone (Fin.le_last j)
      have hlast_val : (a (Fin.last k) : ℕ) < m := (a (Fin.last k)).isLt
      have hnb_last : q382 σ (Fin.last k) + permBigDes σ = k :=
        q386 σ
      have hbig_le : permBigDes σ ≤ k := q381 σ
      dsimp [c, M] at hle_last ⊢
      omega
    · rw [Finset.card_image_of_injective _ hc_strict.injective, Finset.card_fin]
  · intro s hs
    simp only [q391, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [q393]
    have hs_mem := Finset.mem_powersetCard.mp hs
    let c := ⇑(s.orderEmbOfFin hs_mem.2)
    have hc_strict : StrictMono c := (s.orderEmbOfFin hs_mem.2).strictMono
    have hnb_le : ∀ j : Fin (k + 1), q382 σ j ≤ c j := by
      intro j
      exact le_trans (q383 σ j) (q388 hc_strict j)
    refine ⟨?_, ?_⟩
    · intro i
      rw [Fin.le_def]
      change c i.castSucc - q382 σ i.castSucc ≤ c i.succ - q382 σ i.succ
      have hclt : c i.castSucc < c i.succ := hc_strict Fin.castSucc_lt_succ
      have hle1 := hnb_le i.castSucc
      by_cases hi : i.castSucc ∈ q378 σ
      · rw [q384 σ hi]
        omega
      · rw [q385 σ hi]
        omega
    · intro i hi
      rw [Fin.lt_def]
      change c i.castSucc - q382 σ i.castSucc < c i.succ - q382 σ i.succ
      have hclt : c i.castSucc < c i.succ := hc_strict Fin.castSucc_lt_succ
      have hle1 := hnb_le i.castSucc
      rw [q384 σ hi]
      omega
  · intro a ha
    simp only [q391, Finset.mem_filter, Finset.mem_univ, true_and] at ha
    rw [q393] at ha
    let c : Fin (k + 1) → ℕ := fun j => (a j : ℕ) + q382 σ j
    have hc_strict : StrictMono c := by
      rw [Fin.strictMono_iff_lt_succ]
      intro i
      dsimp [c]
      by_cases hi : i.castSucc ∈ q378 σ
      · have hnb := q384 σ hi
        have halt := ha.2 i hi
        rw [Fin.lt_def] at halt
        omega
      · have hnb := q385 σ hi
        have hale := ha.1 i
        rw [Fin.le_def] at hale
        omega
    let s := Finset.univ.image c
    have hs_card : s.card = k + 1 := by
      rw [Finset.card_image_of_injective _ hc_strict.injective, Finset.card_fin]
    have h_emb : c = ⇑(s.orderEmbOfFin hs_card) :=
      Finset.orderEmbOfFin_unique hs_card (fun j => Finset.mem_image_of_mem c (Finset.mem_univ j))
        hc_strict
    ext j
    have hj_eq : (s.orderEmbOfFin hs_card) j = c j := by
      simpa using congrArg (fun f => f j) h_emb.symm
    change ((s.orderEmbOfFin hs_card) j - q382 σ j) = (a j : ℕ)
    rw [hj_eq]
    dsimp [c]
    omega
  · intro s hs
    have hs_mem := Finset.mem_powersetCard.mp hs
    let c := ⇑(s.orderEmbOfFin hs_mem.2)
    have hc_strict : StrictMono c := (s.orderEmbOfFin hs_mem.2).strictMono
    have hnb_le : ∀ j : Fin (k + 1), q382 σ j ≤ c j := fun j =>
      le_trans (q383 σ j) (q388 hc_strict j)
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, rfl⟩
      have hle := hnb_le j
      have heq : (c j - q382 σ j) + q382 σ j = c j := by omega
      change (c j - q382 σ j) + q382 σ j ∈ s
      rw [heq]
      exact Finset.orderEmbOfFin_mem s hs_mem.2 j
    · intro hx
      have hrange : x ∈ Set.range c := by
        rw [Finset.range_orderEmbOfFin s hs_mem.2]
        exact hx
      rcases hrange with ⟨j, rfl⟩
      refine ⟨j, ?_⟩
      have hle := hnb_le j
      change (c j - q382 σ j) + q382 σ j = c j
      omega

/-! ### Bijection between (w, a) and q297 -/

private lemma q395 {n m : ℕ} {w : Equiv.Perm (Fin n)} {a : Fin n → Fin m}
    (hw : IsAlt w) (ha : q390 w⁻¹ a) : q296 (a ∘ w) := by
  intro i h
  dsimp [Function.comp]
  have hlt := hw (i : ℕ) h
  have hi_eq : (⟨(i : ℕ), Nat.lt_of_succ_lt h⟩ : Fin n) = i := Fin.ext rfl
  rw [hi_eq] at hlt
  split_ifs with hev
  · rw [if_pos hev] at hlt
    exact ha.1 (le_of_lt hlt)
  · rw [if_neg hev] at hlt
    exact ha.1 (le_of_lt hlt)

private lemma q396 {n m : ℕ} {g : Fin n → Fin m} (hg : q296 g) :
    IsAlt (Tuple.sort (q374 g))⁻¹ := by
  let σ := Tuple.sort (q374 g)
  have hmono : Monotone (q374 g ∘ σ) := Tuple.monotone_sort (q374 g)
  have hstrict : StrictMono (q374 g ∘ σ) :=
    hmono.strictMono_of_injective ((q376 g).comp σ.injective)
  have hlt_iff : ∀ x y : Fin n, σ⁻¹ x < σ⁻¹ y ↔ q374 g x < q374 g y := by
    intro x y
    have h := hstrict.lt_iff_lt (a := σ⁻¹ x) (b := σ⁻¹ y)
    simpa [Function.comp] using h.symm
  intro i h
  let x : Fin n := ⟨i, Nat.lt_of_succ_lt h⟩
  let y : Fin n := ⟨i + 1, h⟩
  have hz := hg x h
  change if Even i then σ⁻¹ x < σ⁻¹ y else σ⁻¹ y < σ⁻¹ x
  split_ifs with hev
  · rw [if_pos hev] at hz
    rw [hlt_iff, q375]
    rw [Fin.le_def] at hz
    rcases lt_or_eq_of_le hz with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, q371 hev⟩
  · rw [if_neg hev] at hz
    rw [hlt_iff, q375]
    rw [Fin.le_def] at hz
    rcases lt_or_eq_of_le hz with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, q372 hev⟩

private lemma q397 {n m : ℕ} (g : Fin n → Fin m) :
    q390 (Tuple.sort (q374 g)) (g ∘ Tuple.sort (q374 g)) := by
  let σ := Tuple.sort (q374 g)
  have hmono : Monotone (q374 g ∘ σ) := Tuple.monotone_sort (q374 g)
  have hstrict : StrictMono (q374 g ∘ σ) :=
    hmono.strictMono_of_injective ((q376 g).comp σ.injective)
  refine ⟨?_, ?_⟩
  · intro j k hjk
    rcases eq_or_lt_of_le hjk with rfl | hlt
    · exact le_rfl
    · have hs : q374 g (σ j) < q374 g (σ k) := hstrict hlt
      rw [q375] at hs
      rw [Fin.le_def]
      rcases hs with hltg | ⟨heqg, _⟩
      · exact le_of_lt hltg
      · exact le_of_eq heqg
  · intro j h hbig
    let j' : Fin n := ⟨(j : ℕ) + 1, h⟩
    have hjlt : j < j' := by simp [j', Fin.lt_def]
    have hmono_jk : g (σ j) ≤ g (σ j') := by
      have hs : q374 g (σ j) < q374 g (σ j') := hstrict hjlt
      rw [q375] at hs
      rw [Fin.le_def]
      rcases hs with hltg | ⟨heqg, _⟩
      · exact le_of_lt hltg
      · exact le_of_eq heqg
    rcases lt_or_eq_of_le hmono_jk with hltg | heqg
    · exact hltg
    · exfalso
      have hs : q374 g (σ j) < q374 g (σ j') := hstrict hjlt
      rw [q375] at hs
      have hveq : (g (σ j) : ℕ) = (g (σ j') : ℕ) := congrArg Fin.val heqg
      have heps : q366 (σ j : ℕ) < q366 (σ j' : ℕ) := by
        rcases hs with hltg | ⟨_, heps⟩
        · omega
        · exact heps
      have h1 : (σ j : ℕ) - 1 ≤ q366 (σ j : ℕ) := q370 (σ j : ℕ)
      have h2 : q366 (σ j' : ℕ) ≤ (σ j' : ℕ) + 1 := q369 (σ j' : ℕ)
      change (σ j' : ℕ) + 1 < (σ j : ℕ) at hbig
      omega

private lemma q398 {n m : ℕ} {w : Equiv.Perm (Fin n)} {a : Fin n → Fin m}
    (hw : IsAlt w) (ha : q390 w⁻¹ a) :
    StrictMono (q374 (a ∘ w) ∘ ⇑w⁻¹) := by
  cases n with
  | zero =>
    intro x y hxy
    exact x.elim0
  | succ k =>
    rw [Fin.strictMono_iff_lt_succ]
    intro r
    dsimp [Function.comp]
    rw [q375]
    simp only [Function.comp_apply, Equiv.apply_symm_apply]
    have hale : a r.castSucc ≤ a r.succ := ha.1 (Fin.le_of_lt Fin.castSucc_lt_succ)
    rw [Fin.le_def] at hale
    rcases lt_or_eq_of_le hale with hlt | heq
    · exact Or.inl hlt
    · refine Or.inr ⟨heq, ?_⟩
      let u : Fin (k + 1) := w⁻¹ r.castSucc
      let v : Fin (k + 1) := w⁻¹ r.succ
      change q366 (u : ℕ) < q366 (v : ℕ)
      have huv_ne : (u : ℕ) ≠ (v : ℕ) := by
        intro hequv
        have : r.castSucc = r.succ := w⁻¹.injective (Fin.ext hequv)
        have hlt : r.castSucc < r.succ := Fin.castSucc_lt_succ
        rw [this] at hlt
        exact lt_irrefl _ hlt
      have hwuv : w u < w v := by
        simp [u, v]
      have hnot_big : ¬ ((v : ℕ) + 1 < (u : ℕ)) := by
        intro hbig
        have hlt_a : a r.castSucc < a r.succ := by
          have hlt_w : (r.castSucc : ℕ) + 1 < k + 1 := by simp
          have hsucc : (⟨(r.castSucc : ℕ) + 1, hlt_w⟩ : Fin (k + 1)) = r.succ := Fin.ext rfl
          have ha2 := ha.2 r.castSucc hlt_w (by rwa [hsucc])
          rwa [hsucc] at ha2
        rw [Fin.lt_def] at hlt_a
        omega
      by_cases hgap : (u : ℕ) + 2 ≤ (v : ℕ)
      · have h1 : q366 (u : ℕ) ≤ (u : ℕ) + 1 := q369 (u : ℕ)
        have h2 : (v : ℕ) - 1 ≤ q366 (v : ℕ) := q370 (v : ℕ)
        have hne : q366 (u : ℕ) ≠ q366 (v : ℕ) := fun h => huv_ne (q368 h)
        omega
      · by_cases huv_lt : (u : ℕ) < (v : ℕ)
        · have hv_eq : (v : ℕ) = (u : ℕ) + 1 := by omega
          have hu_lt : (u : ℕ) + 1 < k + 1 := by omega
          have halt := hw (u : ℕ) hu_lt
          have hu_eq : (⟨(u : ℕ), Nat.lt_of_succ_lt hu_lt⟩ : Fin (k + 1)) = u := Fin.ext rfl
          have hv_fin : (⟨(u : ℕ) + 1, hu_lt⟩ : Fin (k + 1)) = v := Fin.ext hv_eq.symm
          rw [hu_eq, hv_fin] at halt
          have hev : Even (u : ℕ) := by
            by_contra hnot
            rw [if_neg hnot] at halt
            exact lt_asymm hwuv halt
          rw [hv_eq]
          exact q371 hev
        · have hu_eq : (u : ℕ) = (v : ℕ) + 1 := by omega
          have hv_lt : (v : ℕ) + 1 < k + 1 := by omega
          have halt := hw (v : ℕ) hv_lt
          have hv_eq' : (⟨(v : ℕ), Nat.lt_of_succ_lt hv_lt⟩ : Fin (k + 1)) = v := Fin.ext rfl
          have hu_fin : (⟨(v : ℕ) + 1, hv_lt⟩ : Fin (k + 1)) = u := Fin.ext hu_eq.symm
          rw [hv_eq', hu_fin] at halt
          have hnot_ev : ¬ Even (v : ℕ) := by
            intro hev
            rw [if_pos hev] at halt
            exact lt_asymm hwuv halt
          rw [hu_eq]
          exact q372 hnot_ev

theorem q399 (n m : ℕ) : q365 n m = q298 n m := by
  cases n with
  | zero =>
    simp only [q365, ↓reduceIte, q298, q297]
    have huniv :
        ((Finset.univ : Finset (Fin 0 → Fin m)).filter q296) = Finset.univ := by
      ext g
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      intro i
      exact i.elim0
    rw [huniv, Finset.card_univ]
    simp
  | succ k =>
    cases m with
    | zero =>
      simp only [q365, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, q298,
        q297]
      have hlhs :
          ∑ w ∈ (Finset.univ : Finset (Equiv.Perm (Fin (k + 1)))).filter IsAlt,
            Nat.choose (0 + (k + 1) - 1 - permBigDes w⁻¹) (k + 1) = 0 := by
        apply Finset.sum_eq_zero
        intro w _
        exact Nat.choose_eq_zero_of_lt (by omega)
      have hrhs : ((Finset.univ : Finset (Fin (k + 1) → Fin 0)).filter q296) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro g _
        exact (g ⟨0, Nat.succ_pos k⟩).elim0
      rw [hlhs, hrhs, Finset.card_empty]
    | succ m' =>
      have hm : 1 ≤ m' + 1 := Nat.succ_pos m'
      simp only [q365, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, q298]
      have hcard_sum :
          ∑ w ∈ (Finset.univ : Finset (Equiv.Perm (Fin (k + 1)))).filter IsAlt,
            Nat.choose ((m' + 1) + (k + 1) - 1 - permBigDes w⁻¹) (k + 1) =
          ∑ w ∈ (Finset.univ : Finset (Equiv.Perm (Fin (k + 1)))).filter IsAlt,
            (q391 (k + 1) (m' + 1) w⁻¹).card := by
        apply Finset.sum_congr rfl
        intro w _
        exact (q394 k (m' + 1) hm w⁻¹).symm
      rw [hcard_sum, ← Finset.card_sigma]
      refine Finset.card_bij'
        (fun p _ => p.2 ∘ p.1)
        (fun g _ => ⟨(Tuple.sort (q374 g))⁻¹, g ∘ Tuple.sort (q374 g)⟩)
        ?_ ?_ ?_ ?_
      · rintro ⟨w, a⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and,
          q391] at hp
        simp only [q297, Finset.mem_filter, Finset.mem_univ, true_and]
        exact q395 hp.1 hp.2
      · intro g hg
        simp only [q297, Finset.mem_filter, Finset.mem_univ, true_and] at hg
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and,
          q391, inv_inv]
        exact ⟨q396 hg, q397 g⟩
      · rintro ⟨w, a⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and,
          q391] at hp
        let σ₁ := Tuple.sort (q374 (a ∘ w))
        have h1 : StrictMono (q374 (a ∘ w) ∘ σ₁) :=
          (Tuple.monotone_sort (q374 (a ∘ w))).strictMono_of_injective
            ((q376 (a ∘ w)).comp σ₁.injective)
        have h2 : StrictMono (q374 (a ∘ w) ∘ ⇑w⁻¹) :=
          q398 hp.1 hp.2
        have hσ : σ₁ = w⁻¹ := q377 h1 h2
        have hw : σ₁⁻¹ = w := by simp [hσ]
        have ha : (a ∘ w) ∘ σ₁ = a := by
          ext j
          simp [hσ]
        exact Sigma.ext hw (heq_of_eq ha)
      · intro g _
        ext x
        simp

private lemma q400 {γ : Type*} [Fintype γ]
    (S : Finset γ) (f : γ → ℕ) (n d : ℕ) (hd : d < n) (hb : ∀ x ∈ S, f x < n) :
    ∑ x ∈ S, Nat.choose (d + 1 + n - 1 - f x) n =
      (∑ k ∈ Finset.range d,
        (S.filter fun x => f x = k).card * Nat.choose (d + n - k) n) +
      (S.filter fun x => f x = d).card := by
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range n)
    (g := f) (fun x hx => Finset.mem_range.mpr (hb x hx))]
  have hsplit : Finset.range n = Finset.range (d + 1) ∪ Finset.Ico (d + 1) n := by
    ext k
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [hsplit, Finset.sum_union]
  · have hzero : ∑ k ∈ Finset.Ico (d + 1) n,
        ∑ x ∈ S with f x = k, Nat.choose (d + 1 + n - 1 - f x) n = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      rw [Finset.mem_Ico] at hk
      apply Finset.sum_eq_zero
      intro x hx
      rw [Finset.mem_filter] at hx
      rw [hx.2]
      exact Nat.choose_eq_zero_of_lt (by omega)
    rw [hzero, add_zero, Finset.sum_range_succ]
    have hdiag : ∑ x ∈ S with f x = d, Nat.choose (d + 1 + n - 1 - f x) n =
        (S.filter fun x => f x = d).card := by
      have h1 : ∀ x ∈ S.filter (fun x => f x = d),
          Nat.choose (d + 1 + n - 1 - f x) n = 1 := by
        intro x hx
        rw [Finset.mem_filter] at hx
        rw [hx.2]
        have heq_n : d + 1 + n - 1 - d = n := by omega
        rw [heq_n, Nat.choose_self]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
    rw [hdiag]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    have hconst : ∀ x ∈ S.filter (fun x => f x = k),
        Nat.choose (d + 1 + n - 1 - f x) n = Nat.choose (d + n - k) n := by
      intro x hx
      rw [Finset.mem_filter] at hx
      rw [hx.2]
      congr 1
      omega
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
  · rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_range, Finset.mem_Ico] at hk1 hk2
    omega

theorem q401 {α β : Type*} [Fintype α] [Fintype β]
    (S₁ : Finset α) (S₂ : Finset β) (f₁ : α → ℕ) (f₂ : β → ℕ) (n : ℕ) (hn : 1 ≤ n)
    (hb1 : ∀ a ∈ S₁, f₁ a < n) (hb2 : ∀ b ∈ S₂, f₂ b < n)
    (heq : ∀ m : ℕ, 1 ≤ m →
      ∑ a ∈ S₁, Nat.choose (m + n - 1 - f₁ a) n =
      ∑ b ∈ S₂, Nat.choose (m + n - 1 - f₂ b) n) :
    ∑ a ∈ S₁, (Polynomial.X : Polynomial ℤ) ^ f₁ a =
    ∑ b ∈ S₂, (Polynomial.X : Polynomial ℤ) ^ f₂ b := by
  have hcard : ∀ d : ℕ, d < n →
      (S₁.filter fun a => f₁ a = d).card = (S₂.filter fun b => f₂ b = d).card := by
    intro d hd
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      have hm : 1 ≤ d + 1 := Nat.succ_pos d
      have hsum := heq (d + 1) hm
      rw [q400 S₁ f₁ n d hd hb1, q400 S₂ f₂ n d hd hb2] at hsum
      have hpref :
          ∑ k ∈ Finset.range d,
            (S₁.filter fun x => f₁ x = k).card * Nat.choose (d + n - k) n =
          ∑ k ∈ Finset.range d,
            (S₂.filter fun x => f₂ x = k).card * Nat.choose (d + n - k) n := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [Finset.mem_range] at hk
        rw [ih k hk (by omega)]
      omega
  have _ := hn
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range n)
    (g := f₁) (fun a ha => Finset.mem_range.mpr (hb1 a ha))]
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range n)
    (g := f₂) (fun b hb => Finset.mem_range.mpr (hb2 b hb))]
  apply Finset.sum_congr rfl
  intro d hd
  rw [Finset.mem_range] at hd
  have hsum1 : ∑ a ∈ S₁ with f₁ a = d, (Polynomial.X : Polynomial ℤ) ^ f₁ a =
      (S₁.filter fun a => f₁ a = d).card • (Polynomial.X : Polynomial ℤ) ^ d := by
    rw [← Finset.sum_const]
    apply Finset.sum_congr rfl
    intro a ha
    rw [(Finset.mem_filter.mp ha).2]
  have hsum2 : ∑ b ∈ S₂ with f₂ b = d, (Polynomial.X : Polynomial ℤ) ^ f₂ b =
      (S₂.filter fun b => f₂ b = d).card • (Polynomial.X : Polynomial ℤ) ^ d := by
    rw [← Finset.sum_const]
    apply Finset.sum_congr rfl
    intro b hb
    rw [(Finset.mem_filter.mp hb).2]
  rw [hsum1, hsum2, hcard d hd]

end Part2PAlt


namespace Part2Palin

open scoped Classical

noncomputable def q402 (k d : ℕ) : Polynomial ℚ :=
  (∏ j ∈ Finset.range k, (Polynomial.X + Polynomial.C ((((k - 1 - d : ℕ) : ℤ) - (j : ℤ) : ℤ) : ℚ))) *
    Polynomial.C ((Nat.factorial k : ℚ)⁻¹)

lemma q403 {k d m : ℕ} (_hk : 1 ≤ k) (hd : d < k) (_hm : 1 ≤ m) :
    (q402 k d).eval (m : ℚ) = (Nat.choose (m + k - 1 - d) k : ℚ) := by
  dsimp only [q402]
  rw [Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_C]
  have hprod : (∏ j ∈ Finset.range k,
      (Polynomial.X + Polynomial.C ((((k - 1 - d : ℕ) : ℤ) - (j : ℤ) : ℤ) : ℚ)).eval (m : ℚ)) =
      (Nat.descFactorial (m + k - 1 - d) k : ℚ) := by
    have hterm : ∀ j ∈ Finset.range k,
        (Polynomial.X + Polynomial.C ((((k - 1 - d : ℕ) : ℤ) - (j : ℤ) : ℤ) : ℚ)).eval (m : ℚ) =
          (((m + k - 1 - d : ℕ) : ℤ) - (j : ℤ) : ℚ) := by
      intro j _
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      push_cast
      have h1 : d ≤ k - 1 := Nat.le_pred_of_lt hd
      have h2 : (k - 1 - d : ℕ) = k - 1 - d := rfl
      have h3 : m + k - 1 - d = m + (k - 1 - d) := by omega
      rw [h3]
      push_cast [Nat.cast_add, Nat.cast_sub h1]
      ring
    rw [Finset.prod_congr rfl hterm]
    clear hterm
    set N := m + k - 1 - d
    by_cases hNk : N < k
    · have hdf : Nat.descFactorial N k = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hNk
      have hzero : ∏ j ∈ Finset.range k, ((N : ℤ) - (j : ℤ) : ℚ) = 0 :=
        Finset.prod_eq_zero (Finset.mem_range.mpr hNk) (by simp)
      rw [hdf, Nat.cast_zero, hzero]
    · have hle : k ≤ N := Nat.le_of_not_lt hNk
      have hprod_nat : (∏ j ∈ Finset.range k, ((N : ℤ) - (j : ℤ) : ℚ)) =
          ((∏ j ∈ Finset.range k, (N - j) : ℕ) : ℚ) := by
        rw [Nat.cast_prod]
        refine Finset.prod_congr rfl fun j hj => ?_
        have hjk : j ≤ N := le_trans (le_of_lt (Finset.mem_range.mp hj)) hle
        rw [Nat.cast_sub hjk]
        norm_num
      rw [hprod_nat, Nat.descFactorial_eq_prod_range]
  rw [hprod, Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  have hfac : (Nat.factorial k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp [hfac]

lemma q404 {k d : ℕ} (_hk : 1 ≤ k) (hd : d < k) :
    (q402 k d).eval 0 = 0 := by
  dsimp only [q402]
  rw [Polynomial.eval_mul, Polynomial.eval_prod]
  have hj : k - 1 - d ∈ Finset.range k := Finset.mem_range.mpr (by omega)
  have h0 : ∏ j ∈ Finset.range k,
      (Polynomial.X + Polynomial.C ((((k - 1 - d : ℕ) : ℤ) - (j : ℤ) : ℤ) : ℚ)).eval 0 = 0 :=
    Finset.prod_eq_zero hj (by simp)
  rw [h0, zero_mul]

lemma q405 {k d m : ℕ} (_hk : 1 ≤ k) (hd : d < k) (_hm : 1 ≤ m) :
    (q402 k d).eval (-(m : ℚ)) = (-1 : ℚ) ^ k * (Nat.choose (m + d) k : ℚ) := by
  dsimp only [q402]
  rw [Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_C]
  have hterm : ∀ j ∈ Finset.range k,
      (Polynomial.X + Polynomial.C ((((k - 1 - d : ℕ) : ℤ) - (j : ℤ) : ℤ) : ℚ)).eval (-(m : ℚ)) =
        -(((m + d : ℕ) : ℤ) - ((k - 1 - j : ℕ) : ℤ) : ℚ) := by
    intro j hj
    have hjk : j ≤ k - 1 := Nat.le_pred_of_lt (Finset.mem_range.mp hj)
    have hdk : d ≤ k - 1 := Nat.le_pred_of_lt hd
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    push_cast [Nat.cast_sub hjk, Nat.cast_sub hdk]
    ring
  rw [Finset.prod_congr rfl hterm]
  have hbij : (∏ j ∈ Finset.range k, (-(((m + d : ℕ) : ℤ) - ((k - 1 - j : ℕ) : ℤ) : ℚ))) =
      ∏ j ∈ Finset.range k, (-(((m + d : ℕ) : ℤ) - (j : ℤ) : ℚ)) := by
    refine Finset.prod_bij (fun j _ => k - 1 - j)
      (fun j hj => Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega))
      (fun j₁ hj₁ j₂ hj₂ h => by
        have h1 := Finset.mem_range.mp hj₁
        have h2 := Finset.mem_range.mp hj₂
        omega)
      (fun j hj => ⟨k - 1 - j, Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega),
        by have := Finset.mem_range.mp hj; omega⟩)
      (fun _ _ => rfl)
  rw [hbij, Finset.prod_neg, Finset.card_range]
  have hprod : (∏ j ∈ Finset.range k, (((m + d : ℕ) : ℤ) - (j : ℤ) : ℚ)) =
      (Nat.descFactorial (m + d) k : ℚ) := by
    by_cases hmd : m + d < k
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hmd, Nat.cast_zero]
      exact Finset.prod_eq_zero (Finset.mem_range.mpr hmd) (by simp)
    · have hle : k ≤ m + d := Nat.le_of_not_lt hmd
      have hpn : (∏ j ∈ Finset.range k, (((m + d : ℕ) : ℤ) - (j : ℤ) : ℚ)) =
          ((∏ j ∈ Finset.range k, (m + d - j) : ℕ) : ℚ) := by
        rw [Nat.cast_prod]
        refine Finset.prod_congr rfl fun j hj => ?_
        have hjk : j ≤ m + d := le_trans (le_of_lt (Finset.mem_range.mp hj)) hle
        rw [Nat.cast_sub hjk]
        norm_num
      rw [hpn, Nat.descFactorial_eq_prod_range]
  rw [hprod, Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  have hfac : (Nat.factorial k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp [hfac]

noncomputable def q406 (f : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => (-1 : ℚ) ^ n * PowerSeries.coeff n f

lemma q407 (f : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff n (q406 f) = (-1 : ℚ) ^ n * PowerSeries.coeff n f := by
  simp [q406]

lemma q408 (f : PowerSeries ℚ) : q406 (q406 f) = f := by
  ext n
  rw [q407, q407, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  norm_num

lemma q409 : q406 (PowerSeries.X : PowerSeries ℚ) = -PowerSeries.X := by
  ext n
  rw [q407, map_neg]
  rcases eq_or_ne n 1 with rfl | hn
  · simp
  · simp [PowerSeries.coeff_X, hn]

lemma q410 (f g : PowerSeries ℚ) : q406 (f - g) = q406 f - q406 g := by
  ext n
  simp only [q407, map_sub]
  ring

lemma q411 (f g : PowerSeries ℚ) : q406 (f + g) = q406 f + q406 g := by
  ext n
  simp only [q407, map_add]
  ring

lemma q412 {R : Type*} [CommMonoid R] {a u b : R} (hau : a * u = 1) (hub : u * b = 1) :
    a = b :=
  calc a = a * 1 := (mul_one a).symm
    _ = a * (u * b) := by rw [hub]
    _ = (a * u) * b := (mul_assoc a u b).symm
    _ = 1 * b := by rw [hau]
    _ = b := one_mul b

theorem q413
    (q298 : ℕ → ℕ → ℕ)
    (hz0 : ∀ m : ℕ, q298 0 m = 1)
    (hzm0 : ∀ n : ℕ, 1 ≤ n → q298 n 0 = 0)
    (halt : ∀ {n m : ℕ}, 2 ≤ n → 1 ≤ m →
      (q298 (n - 2) m : ℤ) =
        ∑ k ∈ Finset.range n, (-1 : ℤ) ^ k * (q298 k (m - 1) : ℤ) * (q298 (n - 1 - k) m : ℤ))
    (c : ℕ → ℕ → ℕ)
    (hc_eval : ∀ k m : ℕ, 1 ≤ k → 1 ≤ m →
      ∑ d ∈ Finset.range k, c k d * Nat.choose (m + k - 1 - d) k = q298 k m)
    {n : ℕ} (hn : 2 ≤ n) :
    c n (n - 1) = 0 ∧ ∀ d : ℕ, d ≤ n - 2 → c n d = c n (n - 2 - d) := by
  let seq : ℕ → Polynomial ℚ := fun k =>
    if k = 0 then 1
    else ∑ d ∈ Finset.range k, Polynomial.C (c k d : ℚ) * q402 k d
  have hseq0 : ∀ x : ℚ, (seq 0).eval x = 1 := fun x => by simp [seq]
  have hseq_pos_nat : ∀ k m : ℕ, 1 ≤ k → 1 ≤ m → (seq k).eval (m : ℚ) = (q298 k m : ℚ) := by
    intro k m hk hm
    dsimp only [seq]
    rw [if_neg (by omega), Polynomial.eval_finsetSum]
    have hterm : ∀ d ∈ Finset.range k,
        (Polynomial.C (c k d : ℚ) * q402 k d).eval (m : ℚ) =
          (c k d : ℚ) * (Nat.choose (m + k - 1 - d) k : ℚ) := by
      intro d hd
      rw [Polynomial.eval_mul, Polynomial.eval_C, q403 hk (Finset.mem_range.mp hd) hm]
    rw [Finset.sum_congr rfl hterm]
    have hnat := congrArg (Nat.cast (R := ℚ)) (hc_eval k m hk hm)
    push_cast at hnat
    exact hnat
  have hseq_nat : ∀ k m : ℕ, 1 ≤ m → (seq k).eval (m : ℚ) = (q298 k m : ℚ) := by
    intro k m hm
    rcases eq_or_ne k 0 with rfl | hk
    · rw [hseq0, hz0 m, Nat.cast_one]
    · exact hseq_pos_nat k m (Nat.pos_of_ne_zero hk) hm
  have hseq_zero : ∀ k : ℕ, 1 ≤ k → (seq k).eval 0 = 0 := by
    intro k hk
    dsimp only [seq]
    rw [if_neg (by omega), Polynomial.eval_finsetSum]
    refine Finset.sum_eq_zero fun d hd => ?_
    rw [Polynomial.eval_mul, q404 hk (Finset.mem_range.mp hd), mul_zero]
  have halt_poly : ∀ k : ℕ, 2 ≤ k →
      seq (k - 2) = ∑ j ∈ Finset.range k,
        Polynomial.C ((-1 : ℚ) ^ j) * (seq j).comp (Polynomial.X - 1) * seq (k - 1 - j) := by
    intro k hk
    apply Polynomial.eq_of_infinite_eval_eq
    let S : Set ℚ := Set.range fun m : ℕ => ((m + 1 : ℕ) : ℚ)
    have hS : S.Infinite := Set.infinite_range_of_injective fun a b h => by
      have := Nat.cast_injective (R := ℚ) h
      omega
    refine hS.mono fun x hx => ?_
    rcases hx with ⟨m, rfl⟩
    have hm1 : 1 ≤ m + 1 := by omega
    simp only [Set.mem_ofPred_eq]
    rw [Polynomial.eval_finsetSum]
    have hterm_rhs : ∀ j ∈ Finset.range k,
        (Polynomial.C ((-1 : ℚ) ^ j) * (seq j).comp (Polynomial.X - 1) * seq (k - 1 - j)).eval ((m + 1 : ℕ) : ℚ) =
          (-1 : ℚ) ^ j * (seq j).eval ((m + 1 : ℕ) - 1 : ℚ) * (seq (k - 1 - j)).eval ((m + 1 : ℕ) : ℚ) := by
      intro j _
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one]
    rw [Finset.sum_congr rfl hterm_rhs, hseq_nat (k - 2) (m + 1) hm1]
    have hm_sub : ((m + 1 : ℕ) : ℚ) - 1 = (m : ℚ) := by push_cast; ring
    simp_rw [hm_sub, hseq_nat _ (m + 1) hm1]
    have hright : ∀ j ∈ Finset.range k,
        (-1 : ℚ) ^ j * (seq j).eval (m : ℚ) * (q298 (k - 1 - j) (m + 1) : ℚ) =
          (-1 : ℚ) ^ j * (q298 j m : ℚ) * (q298 (k - 1 - j) (m + 1) : ℚ) := by
      intro j _
      rcases eq_or_ne m 0 with rfl | hm0
      · rw [Nat.cast_zero]
        rcases eq_or_ne j 0 with rfl | hj0
        · rw [hseq0, hz0 0, Nat.cast_one]
        · rw [hseq_zero j (Nat.pos_of_ne_zero hj0), hzm0 j (Nat.pos_of_ne_zero hj0), Nat.cast_zero]
      · rw [hseq_nat j m (Nat.pos_of_ne_zero hm0)]
    rw [Finset.sum_congr rfl hright]
    have hz := congrArg (Int.cast (R := ℚ)) (halt (n := k) (m := m + 1) hk hm1)
    push_cast at hz
    simpa using hz
  let F : ℚ → PowerSeries ℚ := fun x => PowerSeries.mk fun k => (seq k).eval x
  let Fn : ℚ → PowerSeries ℚ := fun x => q406 (F x)
  have hF0 : F 0 = 1 := by
    ext k
    rcases eq_or_ne k 0 with rfl | hk
    · simp [F, hseq0]
    · simp [F, hseq_zero k (Nat.pos_of_ne_zero hk), PowerSeries.coeff_one, hk]
  have hGF_inv : ∀ x : ℚ, (Fn (x - 1) - PowerSeries.X) * F x = 1 := by
    intro x
    ext k
    rcases k with _ | k
    · simp only [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_sub,
        PowerSeries.constantCoeff_X, sub_zero, map_one]
      have hc1 : PowerSeries.constantCoeff (Fn (x - 1)) = 1 := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff]
        simp [Fn, q407, F, hseq0]
      have hc2 : PowerSeries.constantCoeff (F x) = 1 := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff]
        simp [F, hseq0]
      rw [hc1, hc2, mul_one]
    · rw [sub_mul, map_sub, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero k)]
      rw [PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun a b => PowerSeries.coeff a (Fn (x - 1)) * PowerSeries.coeff b (F x)) (k + 1)]
      rw [PowerSeries.coeff_succ_X_mul]
      have hterm : ∀ j ∈ Finset.range (k + 2),
          PowerSeries.coeff j (Fn (x - 1)) * PowerSeries.coeff (k + 1 - j) (F x) =
            (-1 : ℚ) ^ j * (seq j).eval (x - 1) * (seq (k + 1 - j)).eval x := by
        intro j _
        simp only [Fn, q407, F, PowerSeries.coeff_mk, mul_assoc]
      have hsum_k := congrArg (Polynomial.eval x) (halt_poly (k + 2) (by omega))
      rw [Polynomial.eval_finsetSum] at hsum_k
      have hterm_k : ∀ j ∈ Finset.range (k + 2),
          (Polynomial.C ((-1 : ℚ) ^ j) * (seq j).comp (Polynomial.X - 1) * seq (k + 2 - 1 - j)).eval x =
            (-1 : ℚ) ^ j * (seq j).eval (x - 1) * (seq (k + 1 - j)).eval x := by
        intro j _
        have hsub_one : k + 2 - 1 = k + 1 := by omega
        rw [hsub_one]
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
          Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one]
      rw [Finset.sum_congr rfl hterm_k, Nat.add_sub_cancel] at hsum_k
      rw [Finset.sum_congr rfl hterm, ← hsum_k]
      simp [F]
  have hsym : ∀ m : ℕ, Fn (-(m : ℚ) - 1) = F (m : ℚ) + PowerSeries.X := by
    intro m
    induction m with
    | zero =>
      have h1 := hGF_inv 0
      rw [zero_sub, hF0, mul_one] at h1
      calc Fn (-0 - 1) = Fn (-1) := by ring_nf
        _ = 1 + PowerSeries.X := eq_add_of_sub_eq h1
        _ = F 0 + PowerSeries.X := by rw [hF0]
    | succ m ih =>
      have hpos := hGF_inv ((m + 1 : ℕ) : ℚ)
      have hm_sub : ((m + 1 : ℕ) : ℚ) - 1 = (m : ℚ) := by push_cast; ring
      rw [hm_sub] at hpos
      have hneg := hGF_inv (-((m : ℚ) + 1))
      have hneg_sub : -((m : ℚ) + 1) - 1 = -((m + 1 : ℕ) : ℚ) - 1 := by push_cast; ring
      rw [hneg_sub] at hneg
      have hih_flip : F (-((m : ℚ) + 1)) = Fn (m : ℚ) - PowerSeries.X := by
        have h1 := congrArg q406 ih
        rw [show -(m : ℚ) - 1 = -((m : ℚ) + 1) by ring] at h1
        dsimp only [Fn] at h1 ⊢
        rw [q408, q411, q409, ← sub_eq_add_neg] at h1
        exact h1
      rw [hih_flip] at hneg
      have hL : Fn (-((m + 1 : ℕ) : ℚ) - 1) - PowerSeries.X = F ((m + 1 : ℕ) : ℚ) :=
        q412 hneg hpos
      exact eq_add_of_sub_eq hL
  have hpal_eval : ∀ m : ℕ, (-1 : ℚ) ^ n * (seq n).eval (-((m + 1 : ℕ) : ℚ)) =
      (seq n).eval (m : ℚ) := by
    intro m
    have hcoeff := congrArg (PowerSeries.coeff n) (hsym m)
    have hXn : PowerSeries.coeff n (PowerSeries.X : PowerSeries ℚ) = 0 := by
      simp [PowerSeries.coeff_X, show n ≠ 1 by omega]
    simp only [map_add, hXn, add_zero, Fn, q407, F, PowerSeries.coeff_mk] at hcoeff
    have hpow_eq : -(m : ℚ) - 1 = -((m + 1 : ℕ) : ℚ) := by push_cast; ring
    rwa [hpow_eq] at hcoeff
  have hlast : c n (n - 1) = 0 := by
    have h0 := hpal_eval 0
    rw [zero_add, Nat.cast_one, Nat.cast_zero, hseq_zero n (by omega)] at h0
    have hleft : (-1 : ℚ) ^ n * (seq n).eval (-1 : ℚ) = (c n (n - 1) : ℚ) := by
      dsimp only [seq]
      rw [if_neg (by omega), Polynomial.eval_finsetSum]
      have hterm : ∀ d ∈ Finset.range n,
          (Polynomial.C (c n d : ℚ) * q402 n d).eval (-1 : ℚ) =
            (c n d : ℚ) * ((-1 : ℚ) ^ n * (Nat.choose (1 + d) n : ℚ)) := by
        intro d hd
        rw [Polynomial.eval_mul, Polynomial.eval_C]
        conv_lhs =>
          rw [show (-1 : ℚ) = -((1 : ℕ) : ℚ) by norm_num,
            q405 (by omega) (Finset.mem_range.mp hd) le_rfl]
      rw [Finset.sum_congr rfl hterm, Finset.mul_sum]
      have hterm2 : ∀ d ∈ Finset.range n,
          (-1 : ℚ) ^ n * ((c n d : ℚ) * ((-1 : ℚ) ^ n * (Nat.choose (1 + d) n : ℚ))) =
            if d = n - 1 then (c n (n - 1) : ℚ) else 0 := by
        intro d hd
        have hd_lt : d < n := Finset.mem_range.mp hd
        have hsq : (-1 : ℚ) ^ n * (-1 : ℚ) ^ n = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        by_cases hdn : d = n - 1
        · subst hdn
          have h1d : 1 + (n - 1) = n := by omega
          rw [if_pos rfl, h1d, Nat.choose_self, Nat.cast_one, mul_one]
          calc (-1 : ℚ) ^ n * ((c n (n - 1) : ℚ) * (-1 : ℚ) ^ n) =
                ((-1 : ℚ) ^ n * (-1 : ℚ) ^ n) * (c n (n - 1) : ℚ) := by ring
            _ = (c n (n - 1) : ℚ) := by rw [hsq, one_mul]
        · rw [if_neg hdn]
          have hch0 : Nat.choose (1 + d) n = 0 := Nat.choose_eq_zero_of_lt (by omega)
          rw [hch0, Nat.cast_zero, mul_zero, mul_zero, mul_zero]
      rw [Finset.sum_congr rfl hterm2, Finset.sum_ite_eq']
      rw [if_pos (Finset.mem_range.mpr (by omega))]
    rw [hleft] at h0
    exact Nat.cast_injective h0
  refine ⟨hlast, ?_⟩
  have hsum_eq : ∀ m : ℕ, 1 ≤ m →
      ∑ d ∈ Finset.range (n - 1), c n d * Nat.choose (m + 1 + d) n =
        ∑ e ∈ Finset.range (n - 1), c n (n - 2 - e) * Nat.choose (m + 1 + e) n := by
    intro m hm
    have hm1 := hpal_eval m
    have hsplit_rng : Finset.range n = insert (n - 1) (Finset.range (n - 1)) := by
      have hn1 : n = (n - 1) + 1 := by omega
      conv_lhs => rw [hn1, Finset.range_add_one]
    have hL : (-1 : ℚ) ^ n * (seq n).eval (-((m + 1 : ℕ) : ℚ)) =
        ∑ d ∈ Finset.range (n - 1), (c n d : ℚ) * (Nat.choose (m + 1 + d) n : ℚ) := by
      dsimp only [seq]
      rw [if_neg (by omega), Polynomial.eval_finsetSum]
      have hterm : ∀ d ∈ Finset.range n,
          (Polynomial.C (c n d : ℚ) * q402 n d).eval (-((m + 1 : ℕ) : ℚ)) =
            (c n d : ℚ) * ((-1 : ℚ) ^ n * (Nat.choose (m + 1 + d) n : ℚ)) := by
        intro d hd
        rw [Polynomial.eval_mul, Polynomial.eval_C,
          q405 (by omega) (Finset.mem_range.mp hd) (by omega)]
      rw [Finset.sum_congr rfl hterm, Finset.mul_sum]
      have hterm2 : ∀ d ∈ Finset.range n,
          (-1 : ℚ) ^ n * ((c n d : ℚ) * ((-1 : ℚ) ^ n * (Nat.choose (m + 1 + d) n : ℚ))) =
            (c n d : ℚ) * (Nat.choose (m + 1 + d) n : ℚ) := by
        intro d _
        have hsq : (-1 : ℚ) ^ n * (-1 : ℚ) ^ n = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        calc (-1 : ℚ) ^ n * ((c n d : ℚ) * ((-1 : ℚ) ^ n * (Nat.choose (m + 1 + d) n : ℚ))) =
              ((-1 : ℚ) ^ n * (-1 : ℚ) ^ n) * ((c n d : ℚ) * (Nat.choose (m + 1 + d) n : ℚ)) := by ring
          _ = (c n d : ℚ) * (Nat.choose (m + 1 + d) n : ℚ) := by rw [hsq, one_mul]
      rw [Finset.sum_congr rfl hterm2, hsplit_rng, Finset.sum_insert Finset.notMem_range_self,
        hlast, Nat.cast_zero, zero_mul, zero_add]
    have hR : (seq n).eval (m : ℚ) =
        ∑ e ∈ Finset.range (n - 1), (c n (n - 2 - e) : ℚ) * (Nat.choose (m + 1 + e) n : ℚ) := by
      rw [hseq_pos_nat n m (by omega) hm]
      have hc := hc_eval n m (by omega) hm
      rw [hsplit_rng, Finset.sum_insert Finset.notMem_range_self, hlast, zero_mul, zero_add] at hc
      rw [← hc]
      push_cast
      refine Finset.sum_bij (fun d _ => n - 2 - d)
        (fun d hd => Finset.mem_range.mpr (by have := Finset.mem_range.mp hd; omega))
        (fun d₁ hd₁ d₂ hd₂ h => by
          have h1 := Finset.mem_range.mp hd₁
          have h2 := Finset.mem_range.mp hd₂
          omega)
        (fun e he => ⟨n - 2 - e, Finset.mem_range.mpr (by have := Finset.mem_range.mp he; omega),
          by have := Finset.mem_range.mp he; omega⟩)
        (fun d hd => by
          have hd1 := Finset.mem_range.mp hd
          have hidx : m + n - 1 - d = m + 1 + (n - 2 - d) := by omega
          have hidx2 : n - 2 - (n - 2 - d) = d := by omega
          rw [hidx]
          nth_rw 1 [← hidx2])
    rw [hL, hR] at hm1
    exact Nat.cast_injective (R := ℚ) (by push_cast; exact hm1)
  have hstrong : ∀ t : ℕ, t ≤ n - 2 → c n (n - 2 - t) = c n t := by
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
      intro ht
      let k := n - 2 - t
      let m := t + 1
      have hm : 1 ≤ m := by omega
      have hk_lt : k < n - 1 := by omega
      have hs := hsum_eq m hm
      have hsplit : ∀ f : ℕ → ℕ,
          (∑ e ∈ Finset.range (n - 1), f e * Nat.choose (m + 1 + e) n) =
            (∑ e ∈ Finset.range k, f e * Nat.choose (m + 1 + e) n) +
              f k * Nat.choose (m + 1 + k) n +
              ∑ e ∈ Finset.Ico (k + 1) (n - 1), f e * Nat.choose (m + 1 + e) n := by
        intro f
        have hI1 : Finset.range (n - 1) = Finset.range (k + 1) ∪ Finset.Ico (k + 1) (n - 1) := by
          ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
        have hdisj : Disjoint (Finset.range (k + 1)) (Finset.Ico (k + 1) (n - 1)) := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2; omega
        rw [hI1, Finset.sum_union hdisj, Finset.sum_range_succ]
      rw [hsplit (fun e => c n e), hsplit (fun e => c n (n - 2 - e))] at hs
      have heq_above : (∑ e ∈ Finset.Ico (k + 1) (n - 1), c n e * Nat.choose (m + 1 + e) n) =
          ∑ e ∈ Finset.Ico (k + 1) (n - 1), c n (n - 2 - e) * Nat.choose (m + 1 + e) n := by
        refine Finset.sum_congr rfl fun e he => ?_
        have he1 := (Finset.mem_Ico.mp he).1
        have he2 : e < n - 1 := (Finset.mem_Ico.mp he).2
        have hk_def : k = n - 2 - t := rfl
        have he_rev : n - 2 - e < t := by omega
        have ih_e := ih (n - 2 - e) he_rev (by omega)
        have he_rev2 : n - 2 - (n - 2 - e) = e := by omega
        rw [he_rev2] at ih_e
        rw [ih_e]
      have hzero_below : ∀ f : ℕ → ℕ,
          ∑ e ∈ Finset.range k, f e * Nat.choose (m + 1 + e) n = 0 := by
        intro f
        refine Finset.sum_eq_zero fun e he => ?_
        have _hel : e < k := Finset.mem_range.mp he
        have hlt : m + 1 + e < n := by dsimp only [m, k] at *; omega
        rw [Nat.choose_eq_zero_of_lt hlt, mul_zero]
      have hmid : m + 1 + k = n := by dsimp only [m, k]; omega
      rw [hzero_below, hzero_below, zero_add, zero_add, heq_above, hmid, Nat.choose_self,
        mul_one, mul_one] at hs
      have hk_rev : n - 2 - k = t := by dsimp only [k]; omega
      rw [hk_rev] at hs
      exact Nat.add_right_cancel hs
  intro d hd
  have h1 := hstrong (n - 2 - d) (by omega)
  have h2 : n - 2 - (n - 2 - d) = d := by omega
  rwa [h2] at h1

lemma q414
    {α : Type*} (S : Finset α) (f : α → ℕ) (n : ℕ) (_hn : 2 ≤ n)
    (hbd : ∀ a ∈ S, f a < n)
    (hlast : (S.filter fun a => f a = n - 1).card = 0)
    (hsym : ∀ d : ℕ, d ≤ n - 2 →
      (S.filter fun a => f a = d).card = (S.filter fun a => f a = n - 2 - d).card) :
    ∑ a ∈ S, (Polynomial.X : Polynomial ℤ) ^ (n - 1 - f a) =
      ∑ a ∈ S, (Polynomial.X : Polynomial ℤ) ^ (f a + 1) := by
  have hmaps : ∀ a ∈ S, f a ∈ Finset.range (n - 1) := by
    intro a ha
    have hlt := hbd a ha
    have hne : f a ≠ n - 1 := by
      intro heq
      have hpos : 0 < (S.filter fun x => f x = n - 1).card :=
        Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, heq⟩⟩
      omega
    exact Finset.mem_range.mpr (by omega)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun a => (Polynomial.X : Polynomial ℤ) ^ (n - 1 - f a)),
      ← Finset.sum_fiberwise_of_maps_to hmaps (fun a => (Polynomial.X : Polynomial ℤ) ^ (f a + 1))]
  have hL : (∑ d ∈ Finset.range (n - 1),
      ∑ a ∈ S.filter (fun a => f a = d), (Polynomial.X : Polynomial ℤ) ^ (n - 1 - f a)) =
      ∑ d ∈ Finset.range (n - 1),
        ((S.filter (fun a => f a = d)).card : Polynomial ℤ) * (Polynomial.X : Polynomial ℤ) ^ (n - 1 - d) := by
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.mp ha).2],
      Finset.sum_const, nsmul_eq_mul]
  have hR : (∑ d ∈ Finset.range (n - 1),
      ∑ a ∈ S.filter (fun a => f a = d), (Polynomial.X : Polynomial ℤ) ^ (f a + 1)) =
      ∑ d ∈ Finset.range (n - 1),
        ((S.filter (fun a => f a = d)).card : Polynomial ℤ) * (Polynomial.X : Polynomial ℤ) ^ (d + 1) := by
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.mp ha).2],
      Finset.sum_const, nsmul_eq_mul]
  rw [hL, hR]
  refine Finset.sum_bij (fun d _ => n - 2 - d)
    (fun d hd => Finset.mem_range.mpr (by have := Finset.mem_range.mp hd; omega))
    (fun d₁ hd₁ d₂ hd₂ h => by
      have h1 := Finset.mem_range.mp hd₁
      have h2 := Finset.mem_range.mp hd₂
      omega)
    (fun e he => ⟨n - 2 - e, Finset.mem_range.mpr (by have := Finset.mem_range.mp he; omega),
      by have := Finset.mem_range.mp he; omega⟩)
    (fun d hd => ?_)
  have hd1 := Finset.mem_range.mp hd
  rw [hsym d (by omega)]
  have hexp : n - 1 - d = (n - 2 - d) + 1 := by omega
  rw [hexp]

end Part2Palin


section Gluing

open scoped Classical
open OMA.S_arxiv_2510_22385

private lemma q415 {n : ℕ} (hn : 1 ≤ n) (w : Equiv.Perm (Fin n)) :
    permBigDes w < n := by
  have hsub : (Finset.univ : Finset (Fin n)).filter
      (fun (i : Fin n) => ∃ h : (i : ℕ) + 1 < n, (w ⟨(i : ℕ) + 1, h⟩ : ℕ) + 1 < (w i : ℕ)) ⊆
      (Finset.univ : Finset (Fin n)).erase ⟨n - 1, by omega⟩ := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rcases hi with ⟨h, _⟩
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    intro heq
    have hv := congrArg Fin.val heq
    dsimp at hv
    omega
  have hle : permBigDes w ≤ ((Finset.univ : Finset (Fin n)).erase ⟨n - 1, by omega⟩).card :=
    Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin] at hle
  omega

private lemma q416 :
    ∀ l : List ℕ, Part2ZigZag.q267 l ↔ Part2Alt.q267 l := by
  intro l
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | h k ih =>
    cases l with
    | nil => simp [Part2ZigZag.q267, Part2Alt.q267]
    | cons x xs =>
      simp only [Part2ZigZag.q267, Part2Alt.q267]
      refine exists_congr fun p => ?_
      have hlen1 : ((x :: xs).take p.val).length < k := by
        simp [← hn]; have := p.isLt; simp at this; omega
      have hlen2 : ((x :: xs).drop (p.val + 1)).length < k := by
        simp [← hn]
      rw [ih _ hlen1 _ rfl, ih _ hlen2 _ rfl]

private lemma q417 {n : ℕ} (γ : Equiv.Perm (Fin n)) :
    Part2ZigZag.q268 γ ↔ Part2Alt.q268 γ :=
  q416 _

private noncomputable def q418 (k d : ℕ) : ℕ :=
  (((Finset.univ : Finset (Equiv.Perm (Fin k))).filter Part2ZigZag.q268).filter
    fun γ => permDes γ⁻¹ = d).card

private lemma q419 (k m : ℕ) (hk : 1 ≤ k) (_hm : 1 ≤ m) :
    ∑ d ∈ Finset.range k, q418 k d * Nat.choose (m + k - 1 - d) k =
      Part2ZigZag.q298 k m := by
  rw [← Part2ZigZag.q364 k m, Part2ZigZag.q330, if_neg (by omega)]
  have hmaps : ∀ γ ∈ (Finset.univ : Finset (Equiv.Perm (Fin k))).filter Part2ZigZag.q268,
      permDes γ⁻¹ ∈ Finset.range k :=
    fun γ _ => Finset.mem_range.mpr (Part2ZigZag.q331 hk γ⁻¹)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps
    (fun γ => Nat.choose (m + k - 1 - permDes γ⁻¹) k)]
  refine Finset.sum_congr rfl fun d _ => ?_
  have hconst : ∀ γ ∈ ((Finset.univ : Finset (Equiv.Perm (Fin k))).filter Part2ZigZag.q268).filter
      (fun γ => permDes γ⁻¹ = d),
      Nat.choose (m + k - 1 - permDes γ⁻¹) k = Nat.choose (m + k - 1 - d) k := by
    intro γ hγ
    rw [(Finset.mem_filter.mp hγ).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
  rfl

private lemma q420 (n : ℕ) (hn : 2 ≤ n) :
    tildeTreeInvEnum n (-1) =
      ∑ w ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).filter IsAlt,
        Polynomial.X ^ (permBigDes w⁻¹ + 1) := by
  rw [Part2Alt.q295 n (by omega)]
  have hS : (Finset.univ : Finset (Equiv.Perm (Fin n))).filter Part2Alt.q268 =
      (Finset.univ : Finset (Equiv.Perm (Fin n))).filter Part2ZigZag.q268 := by
    ext γ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, q417]
  rw [hS]
  have hpal := Part2Palin.q413
    Part2ZigZag.q298 Part2ZigZag.q299
    (fun k hk => Part2ZigZag.q300 hk)
    (fun {k m} hk hm => Part2ZigZag.q329 hk hm)
    q418 q419 hn
  have hsub := Part2Palin.q414
    ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter Part2ZigZag.q268)
    (fun γ => permDes γ⁻¹) n hn
    (fun γ _ => Part2ZigZag.q331 (by omega) γ⁻¹)
    hpal.1 hpal.2
  rw [hsub]
  have hL : (∑ γ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).filter Part2ZigZag.q268,
      (Polynomial.X : Polynomial ℤ) ^ (permDes γ⁻¹ + 1)) =
      (∑ γ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).filter Part2ZigZag.q268,
        (Polynomial.X : Polynomial ℤ) ^ permDes γ⁻¹) * Polynomial.X := by
    simp only [pow_succ, Finset.sum_mul]
  have hR : (∑ w ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).filter IsAlt,
      (Polynomial.X : Polynomial ℤ) ^ (permBigDes w⁻¹ + 1)) =
      (∑ w ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).filter IsAlt,
        (Polynomial.X : Polynomial ℤ) ^ permBigDes w⁻¹) * Polynomial.X := by
    simp only [pow_succ, Finset.sum_mul]
  rw [hL, hR]
  congr 1
  refine Part2PAlt.q401
    ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter Part2ZigZag.q268)
    ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter IsAlt)
    (fun γ => permDes γ⁻¹) (fun w => permBigDes w⁻¹) n (by omega)
    (fun γ _ => Part2ZigZag.q331 (by omega) γ⁻¹)
    (fun w _ => q415 (by omega) w⁻¹)
    fun m hm => ?_
  have h1 := Part2ZigZag.q364 n m
  have h2 := Part2PAlt.q399 n m
  rw [Part2ZigZag.q330, if_neg (by omega)] at h1
  rw [Part2PAlt.q365, if_neg (by omega)] at h2
  have hz : Part2ZigZag.q298 n m = Part2PAlt.q298 n m := rfl
  omega

end Gluing

open OMA.S_arxiv_2510_22385 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2510_22385.main :=
  ⟨Part1Simsun.q192, q420⟩

