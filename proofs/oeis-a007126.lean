import OMAStatements.S_oeis_a007126

namespace OMA.P_oeis_a007126

open OMA.S_oeis_a007126
open Classical

/-! ## Step 1: Basic SimpleGraph helpers (degrees, isomorphism invariance, induced subgraphs, disjoint union) -/

private lemma x3 {m n : ℕ} {G : SimpleGraph (Fin m)} {H : SimpleGraph (Fin n)}
    (e : G ≃g H) (v : Fin m) :
    G.degree v = H.degree (e v) := by
  simp only [SimpleGraph.degree, SimpleGraph.neighborFinset, Set.toFinset_card]
  apply Fintype.card_congr
  refine {
    toFun := fun ⟨w, hw⟩ => ⟨e w, by simpa [SimpleGraph.mem_neighborSet] using e.map_rel_iff.mpr hw⟩
    invFun := fun ⟨u, hu⟩ => ⟨e.symm u, by
      have : H.Adj (e v) u := hu
      have h2 := e.symm.map_rel_iff.mpr this
      simpa [SimpleGraph.mem_neighborSet] using h2⟩
    left_inv := fun ⟨w, _⟩ => Subtype.ext (e.symm_apply_apply w)
    right_inv := fun ⟨u, _⟩ => Subtype.ext (e.apply_symm_apply u)
  }

private lemma x4 {m n : ℕ} {G : SimpleGraph (Fin m)} {H : SimpleGraph (Fin n)}
    (e : G ≃g H) : IsEulerian G ↔ IsEulerian H := by
  constructor
  · intro hG u
    have hdeg := x3 e (e.symm u)
    rw [e.apply_symm_apply] at hdeg
    rw [← hdeg]
    exact hG (e.symm u)
  · intro hH v
    rw [x3 e v]
    exact hH (e v)

private lemma x5 {m n : ℕ} {G : SimpleGraph (Fin m)} {H : SimpleGraph (Fin n)}
    (e : G ≃g H) : G.Connected ↔ H.Connected :=
  ⟨fun h => h.map e.toHom e.surjective, fun h => h.map e.symm.toHom e.symm.surjective⟩

/-- Transport a `SimpleGraph` along a bijection `τ : Fin n ≃ Fin m`. -/
private def x6 {m n : ℕ} (G : SimpleGraph (Fin m)) (τ : Fin n ≃ Fin m) :
    (G.comap τ) ≃g G where
  toEquiv := τ
  map_rel_iff' := Iff.rfl

/-- Graph isomorphism induced by a bijection `τ : Fin m ≃ Fin n` preserving adjacency. -/
private def x7 {m n : ℕ} {G : SimpleGraph (Fin m)} {H : SimpleGraph (Fin n)}
    (τ : Fin m ≃ Fin n) (h : ∀ u v, H.Adj (τ u) (τ v) ↔ G.Adj u v) : G ≃g H where
  toEquiv := τ
  map_rel_iff' := h _ _

/-- Disjoint union of simple graphs on `Fin m` and `Fin n`, placed on `Fin (m + n)`. -/
private def x8 {m n : ℕ} (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n)) :
    SimpleGraph (Fin (m + n)) where
  Adj x y :=
    match finSumFinEquiv.symm x, finSumFinEquiv.symm y with
    | Sum.inl a, Sum.inl b => G.Adj a b
    | Sum.inr a, Sum.inr b => H.Adj a b
    | _, _ => False
  symm := ⟨fun x y => by
    cases hx : finSumFinEquiv.symm x <;> cases hy : finSumFinEquiv.symm y
    · exact fun h => (G.adj_comm _ _).mp h
    · exact False.elim
    · exact False.elim
    · exact fun h => (H.adj_comm _ _).mp h⟩
  loopless := ⟨fun x => by
    cases hx : finSumFinEquiv.symm x
    · exact G.loopless.irrefl _
    · exact H.loopless.irrefl _⟩

private lemma x9 {m n : ℕ} (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n))
    (a b : Fin m) :
    (x8 G H).Adj (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inl b)) ↔ G.Adj a b := by
  simp [x8]

private lemma x10 {m n : ℕ} (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n))
    (a b : Fin n) :
    (x8 G H).Adj (finSumFinEquiv (Sum.inr a)) (finSumFinEquiv (Sum.inr b)) ↔ H.Adj a b := by
  simp [x8]

private lemma x11 {m n : ℕ} (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n))
    (a : Fin m) (b : Fin n) :
    ¬ (x8 G H).Adj (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inr b)) := by
  simp [x8]

private lemma x12 {m n : ℕ} (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n))
    (a : Fin n) (b : Fin m) :
    ¬ (x8 G H).Adj (finSumFinEquiv (Sum.inr a)) (finSumFinEquiv (Sum.inl b)) := by
  simp [x8]

private lemma x13 {m n : ℕ} (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n))
    (a : Fin m) :
    (x8 G H).degree (finSumFinEquiv (Sum.inl a)) = G.degree a := by
  classical
  simp only [SimpleGraph.degree, SimpleGraph.neighborFinset]
  symm
  apply Finset.card_bij (fun b _ => finSumFinEquiv (Sum.inl b))
  · intro b hb
    simp only [Set.mem_toFinset, SimpleGraph.mem_neighborSet] at hb ⊢
    exact (x9 G H a b).mpr hb
  · intro b1 _ b2 _ heq
    exact Sum.inl.inj (finSumFinEquiv.injective heq)
  · intro y hy
    simp only [Set.mem_toFinset, SimpleGraph.mem_neighborSet] at hy
    cases hy' : finSumFinEquiv.symm y with
    | inl b =>
      have hy_eq : y = finSumFinEquiv (Sum.inl b) := by
        rw [← hy', Equiv.apply_symm_apply]
      rw [hy_eq, x9] at hy
      exact ⟨b, by simpa [SimpleGraph.mem_neighborSet] using hy, hy_eq.symm⟩
    | inr b =>
      have hy_eq : y = finSumFinEquiv (Sum.inr b) := by
        rw [← hy', Equiv.apply_symm_apply]
      rw [hy_eq] at hy
      exact absurd hy (x11 G H a b)

private lemma x14 {m n : ℕ} (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n))
    (a : Fin n) :
    (x8 G H).degree (finSumFinEquiv (Sum.inr a)) = H.degree a := by
  classical
  simp only [SimpleGraph.degree, SimpleGraph.neighborFinset]
  symm
  apply Finset.card_bij (fun b _ => finSumFinEquiv (Sum.inr b))
  · intro b hb
    simp only [Set.mem_toFinset, SimpleGraph.mem_neighborSet] at hb ⊢
    exact (x10 G H a b).mpr hb
  · intro b1 _ b2 _ heq
    exact Sum.inr.inj (finSumFinEquiv.injective heq)
  · intro y hy
    simp only [Set.mem_toFinset, SimpleGraph.mem_neighborSet] at hy
    cases hy' : finSumFinEquiv.symm y with
    | inl b =>
      have hy_eq : y = finSumFinEquiv (Sum.inl b) := by
        rw [← hy', Equiv.apply_symm_apply]
      rw [hy_eq] at hy
      exact absurd hy (x12 G H a b)
    | inr b =>
      have hy_eq : y = finSumFinEquiv (Sum.inr b) := by
        rw [← hy', Equiv.apply_symm_apply]
      rw [hy_eq, x10] at hy
      exact ⟨b, by simpa [SimpleGraph.mem_neighborSet] using hy, hy_eq.symm⟩

private lemma x15 {m n : ℕ} (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n)) :
    IsEulerian (x8 G H) ↔ IsEulerian G ∧ IsEulerian H := by
  classical
  constructor
  · intro hU
    refine ⟨fun a => ?_, fun b => ?_⟩
    · have := hU (finSumFinEquiv (Sum.inl a))
      rwa [x13] at this
    · have := hU (finSumFinEquiv (Sum.inr b))
      rwa [x14] at this
  · intro ⟨hG, hH⟩ x
    cases hx : finSumFinEquiv.symm x with
    | inl a =>
      have hx_eq : x = finSumFinEquiv (Sum.inl a) := by rw [← hx, Equiv.apply_symm_apply]
      rw [hx_eq, x13]
      exact hG a
    | inr b =>
      have hx_eq : x = finSumFinEquiv (Sum.inr b) := by rw [← hx, Equiv.apply_symm_apply]
      rw [hx_eq, x14]
      exact hH b

private lemma x16 {m n : ℕ} (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n))
    (a : Fin m) (y : Fin (m + n)) :
    (x8 G H).Reachable (finSumFinEquiv (Sum.inl a)) y ↔
      ∃ b : Fin m, y = finSumFinEquiv (Sum.inl b) ∧ G.Reachable a b := by
  constructor
  · rintro ⟨w⟩
    suffices ∀ {x y : Fin (m + n)} (w : (x8 G H).Walk x y) (a : Fin m),
        x = finSumFinEquiv (Sum.inl a) →
        ∃ b : Fin m, y = finSumFinEquiv (Sum.inl b) ∧ G.Reachable a b from
      this w a rfl
    intro x y w
    induction w with
    | nil =>
      intro a ha
      exact ⟨a, ha, SimpleGraph.Reachable.refl a⟩
    | @cons u v z huv _ ih =>
      intro a ha
      subst ha
      cases hv : finSumFinEquiv.symm v with
      | inl a' =>
        have hv_eq : v = finSumFinEquiv (Sum.inl a') := by rw [← hv, Equiv.apply_symm_apply]
        rw [hv_eq, x9] at huv
        obtain ⟨b, hy, hreach⟩ := ih a' hv_eq
        exact ⟨b, hy, (SimpleGraph.Adj.reachable huv).trans hreach⟩
      | inr b' =>
        have hv_eq : v = finSumFinEquiv (Sum.inr b') := by rw [← hv, Equiv.apply_symm_apply]
        rw [hv_eq] at huv
        exact absurd huv (x11 G H a b')
  · rintro ⟨b, rfl, ⟨w⟩⟩
    refine ⟨w.map ⟨fun i => finSumFinEquiv (Sum.inl i), fun h => (x9 G H _ _).mpr h⟩⟩

private lemma x17 {m n : ℕ} (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n))
    (a : Fin n) (y : Fin (m + n)) :
    (x8 G H).Reachable (finSumFinEquiv (Sum.inr a)) y ↔
      ∃ b : Fin n, y = finSumFinEquiv (Sum.inr b) ∧ H.Reachable a b := by
  constructor
  · rintro ⟨w⟩
    suffices ∀ {x y : Fin (m + n)} (w : (x8 G H).Walk x y) (a : Fin n),
        x = finSumFinEquiv (Sum.inr a) →
        ∃ b : Fin n, y = finSumFinEquiv (Sum.inr b) ∧ H.Reachable a b from
      this w a rfl
    intro x y w
    induction w with
    | nil =>
      intro a ha
      exact ⟨a, ha, SimpleGraph.Reachable.refl a⟩
    | @cons u v z huv _ ih =>
      intro a ha
      subst ha
      cases hv : finSumFinEquiv.symm v with
      | inl b' =>
        have hv_eq : v = finSumFinEquiv (Sum.inl b') := by rw [← hv, Equiv.apply_symm_apply]
        rw [hv_eq] at huv
        exact absurd huv (x12 G H a b')
      | inr a' =>
        have hv_eq : v = finSumFinEquiv (Sum.inr a') := by rw [← hv, Equiv.apply_symm_apply]
        rw [hv_eq, x10] at huv
        obtain ⟨b, hy, hreach⟩ := ih a' hv_eq
        exact ⟨b, hy, (SimpleGraph.Adj.reachable huv).trans hreach⟩
  · rintro ⟨b, rfl, ⟨w⟩⟩
    refine ⟨w.map ⟨fun i => finSumFinEquiv (Sum.inr i), fun h => (x10 G H _ _).mpr h⟩⟩

/-! ## Step 2: Bijection 1 — Rooted Eulerian graphs on `n + 1` nodes ↔ simple graphs on `n` nodes -/

/-- Setoid of (not necessarily connected) rooted Eulerian simple graphs on `Fin n`. -/
private def x18 (n : ℕ) :
    Setoid { p : SimpleGraph (Fin n) × Fin n // IsEulerian p.1 } where
  r p q := ∃ e : p.1.1 ≃g q.1.1, e p.1.2 = q.1.2
  iseqv :=
    ⟨fun p => ⟨SimpleGraph.Iso.refl, rfl⟩,
     fun ⟨e, he⟩ => ⟨e.symm, by rw [← he, e.symm_apply_apply]⟩,
     fun ⟨e1, h1⟩ ⟨e2, h2⟩ => ⟨e1.trans e2, by simp [h1, h2]⟩⟩

/-- Add a new root vertex `0` to `H : SimpleGraph (Fin n)`, adjacent to every vertex of odd degree in `H`. -/
private noncomputable def x19 {n : ℕ} (H : SimpleGraph (Fin n)) :
    SimpleGraph (Fin (n + 1)) where
  Adj u v :=
    Fin.cases
      (Fin.cases False (fun j => Odd (H.degree j)) v)
      (fun i => Fin.cases (Odd (H.degree i)) (fun j => H.Adj i j) v)
      u
  symm := ⟨fun u v => by
    refine Fin.cases ?_ (fun i => ?_) u <;> refine Fin.cases ?_ (fun j => ?_) v
    · exact id
    · exact id
    · exact id
    · exact fun h => (H.adj_comm _ _).mp h⟩
  loopless := ⟨fun u => by
    refine Fin.cases ?_ (fun i => ?_) u
    · exact id
    · exact H.loopless.irrefl i⟩

private lemma x20 {n : ℕ} (H : SimpleGraph (Fin n)) :
    IsEulerian (x19 H) := by
  intro u
  refine Fin.cases ?_ (fun i => ?_) u
  · -- Degree of root `0` equals `#{j | Odd (H.degree j)}`, which is even by the handshaking lemma!
    have hcard :
        (x19 H).degree 0 =
          (Finset.univ.filter fun j : Fin n => Odd (H.degree j)).card := by
      rw [SimpleGraph.degree, SimpleGraph.neighborFinset]
      symm
      apply Finset.card_bij (fun j _ => j.succ)
      · intro j hj
        rw [Finset.mem_filter] at hj
        rw [Set.mem_toFinset, SimpleGraph.mem_neighborSet]
        exact hj.2
      · intro j1 _ j2 _ h; exact Fin.succ_injective _ h
      · intro v hv
        rw [Set.mem_toFinset, SimpleGraph.mem_neighborSet] at hv
        refine Fin.cases (fun h => False.elim h)
          (fun j h => ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩) v hv
    rw [hcard]
    exact H.even_card_odd_degree_vertices
  · -- Degree of `i.succ` equals `H.degree i + (if Odd (H.degree i) then 1 else 0)`, always even!
    have hcard :
        (x19 H).degree i.succ =
          H.degree i + if Odd (H.degree i) then 1 else 0 := by
      have hdegL : (x19 H).degree i.succ =
          ((x19 H).neighborSet i.succ).toFinset.card := rfl
      have hdegR : (H.neighborSet i).toFinset.card = H.degree i := rfl
      have hsplit := Finset.card_filter_add_card_filter_not
        (s := (x19 H).neighborSet i.succ |>.toFinset) (p := fun v => v = 0)
      have h0 :
          (((x19 H).neighborSet i.succ).toFinset.filter (fun v => v = 0)).card =
            if Odd (H.degree i) then 1 else 0 := by
        by_cases hodd : Odd (H.degree i)
        · rw [if_pos hodd]
          have heq : ((x19 H).neighborSet i.succ).toFinset.filter (fun v => v = 0) = {0} := by
            ext v
            rw [Finset.mem_filter, Set.mem_toFinset, SimpleGraph.mem_neighborSet, Finset.mem_singleton]
            constructor
            · exact fun h => h.2
            · rintro rfl; exact ⟨hodd, rfl⟩
          rw [heq, Finset.card_singleton]
        · rw [if_neg hodd]
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro v hv h0'
          subst h0'
          rw [Set.mem_toFinset, SimpleGraph.mem_neighborSet] at hv
          exact hodd hv
      have hsucc :
          (((x19 H).neighborSet i.succ).toFinset.filter (fun v => ¬ v = 0)).card =
            (H.neighborSet i).toFinset.card := by
        symm
        apply Finset.card_bij (fun j _ => j.succ)
        · intro j hj
          rw [Set.mem_toFinset, SimpleGraph.mem_neighborSet] at hj
          rw [Finset.mem_filter, Set.mem_toFinset, SimpleGraph.mem_neighborSet]
          exact ⟨hj, Fin.succ_ne_zero j⟩
        · intro j1 _ j2 _ h; exact Fin.succ_injective _ h
        · intro v hv
          rw [Finset.mem_filter, Set.mem_toFinset, SimpleGraph.mem_neighborSet] at hv
          refine Fin.cases (fun h => absurd rfl h.2) (fun j h => ?_) v hv
          exact ⟨j, by rw [Set.mem_toFinset, SimpleGraph.mem_neighborSet]; exact h.1, rfl⟩
      omega
    rw [hcard]
    rcases Nat.even_or_odd (H.degree i) with hev | hodd
    · rw [if_neg (Nat.not_odd_iff_even.mpr hev), add_zero]; exact hev
    · rw [if_pos hodd]; exact Odd.add_one hodd

/-- Bijection between unlabeled rooted Eulerian graphs on `n + 1` nodes and unlabeled simple graphs on `n` nodes. -/
private noncomputable def x21 (n : ℕ) :
    Quotient (x18 (n + 1)) ≃ Quotient (graphIsoSetoid n) := by
  classical
  refine {
    toFun := Quotient.lift (fun p => Quotient.mk (graphIsoSetoid n) (p.1.1.comap p.1.2.succAbove))
      (by
        rintro ⟨⟨G, r⟩, hG⟩ ⟨⟨H, s⟩, hH⟩ ⟨e, her⟩
        dsimp only at her
        apply Quotient.sound
        -- Conjugate `e` by `r.succAbove` and `s.succAbove`!
        let eR : Fin n ≃ {v : Fin (n + 1) // v ≠ r} :=
          Equiv.ofBijective (fun i : Fin n => (⟨r.succAbove i, Fin.succAbove_ne r i⟩ : {v : Fin (n + 1) // v ≠ r}))
            ⟨fun a b h => Fin.succAbove_right_injective (congrArg Subtype.val h),
             fun ⟨v, hv⟩ => by
               obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hv
               exact ⟨i, Subtype.ext hi⟩⟩
        let eS : Fin n ≃ {w : Fin (n + 1) // w ≠ s} :=
          Equiv.ofBijective (fun i : Fin n => (⟨s.succAbove i, Fin.succAbove_ne s i⟩ : {w : Fin (n + 1) // w ≠ s}))
            ⟨fun a b h => Fin.succAbove_right_injective (congrArg Subtype.val h),
             fun ⟨w, hw⟩ => by
               obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hw
               exact ⟨i, Subtype.ext hi⟩⟩
        let τ : Fin n ≃ Fin n :=
          eR.trans <|
          ({ toFun := fun ⟨v, hv⟩ => ⟨e v, fun h => hv (e.injective (by rw [h, her]))⟩
             invFun := fun ⟨w, hw⟩ => ⟨e.symm w, fun h => hw (by rw [← her, ← h, e.apply_symm_apply])⟩
             left_inv := fun ⟨v, _⟩ => Subtype.ext (e.symm_apply_apply v)
             right_inv := fun ⟨w, _⟩ => Subtype.ext (e.apply_symm_apply w) } :
            {v : Fin (n + 1) // v ≠ r} ≃ {w : Fin (n + 1) // w ≠ s}).trans eS.symm
        have hτ : ∀ i : Fin n, s.succAbove (τ i) = e (r.succAbove i) := by
          intro i
          have h1 := eS.apply_symm_apply
            (⟨e (r.succAbove i), fun h => Fin.succAbove_ne r i (e.injective (by rw [h, her]))⟩ : {w : Fin (n + 1) // w ≠ s})
          exact congrArg Subtype.val h1
        refine ⟨x7 τ fun u v => ?_⟩
        change H.Adj (s.succAbove (τ u)) (s.succAbove (τ v)) ↔ G.Adj (r.succAbove u) (r.succAbove v)
        rw [hτ u, hτ v, e.map_rel_iff])
    invFun := Quotient.lift (fun H => Quotient.mk (x18 (n + 1))
        ⟨(x19 H, 0), x20 H⟩)
      (by
        intro H1 H2 ⟨e⟩
        apply Quotient.sound
        let τ : Fin (n + 1) ≃ Fin (n + 1) :=
          { toFun := Fin.cases 0 (fun i => (e i).succ)
            invFun := Fin.cases 0 (fun j => (e.symm j).succ)
            left_inv := fun x => Fin.cases rfl (fun i => by simp) x
            right_inv := fun y => Fin.cases rfl (fun j => by simp) y }
        refine ⟨x7 τ fun u v => ?_, rfl⟩
        refine Fin.cases ?_ (fun i => ?_) u <;> refine Fin.cases ?_ (fun j => ?_) v
        · exact Iff.rfl
        · change Odd (H2.degree (e j)) ↔ Odd (H1.degree j)
          rw [x3 e j]
        · change Odd (H2.degree (e i)) ↔ Odd (H1.degree i)
          rw [x3 e i]
        · change H2.Adj (e i) (e j) ↔ H1.Adj i j
          exact e.map_rel_iff)
    left_inv := fun q => Quotient.inductionOn q fun ⟨⟨G, r⟩, hG⟩ => by
      apply Quotient.sound
      -- Map `0 ↦ r` and `i.succ ↦ r.succAbove i`
      let e0 : Fin n ≃ {v : Fin (n + 1) // v ≠ r} :=
        Equiv.ofBijective (fun i => ⟨r.succAbove i, Fin.succAbove_ne r i⟩)
          ⟨fun a b h => Fin.succAbove_right_injective (congrArg Subtype.val h),
           fun ⟨v, hv⟩ => by obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hv; exact ⟨i, Subtype.ext hi⟩⟩
      let τ : Fin (n + 1) ≃ Fin (n + 1) :=
        { toFun := Fin.cases r (fun i => r.succAbove i)
          invFun := fun v => if hv : v = r then 0 else (e0.symm ⟨v, hv⟩).succ
          left_inv := fun x => by
            refine Fin.cases ?_ (fun i => ?_) x
            · simp
            · change (if hv : r.succAbove i = r then 0 else (e0.symm ⟨r.succAbove i, hv⟩).succ) = i.succ
              rw [dif_neg (Fin.succAbove_ne r i)]
              congr 1
              exact e0.symm_apply_apply i
          right_inv := fun v => by
            by_cases hv : v = r
            · simp [hv]
            · simp only [dif_neg hv, Fin.cases_succ]
              exact congrArg Subtype.val (e0.apply_symm_apply ⟨v, hv⟩) }
      refine ⟨x7 τ fun u v => ?_, rfl⟩
      have hdeg_rel : ∀ i : Fin n,
          G.degree (r.succAbove i) =
            (G.comap r.succAbove).degree i + if G.Adj r (r.succAbove i) then 1 else 0 := by
        intro i
        simp only [SimpleGraph.degree, SimpleGraph.neighborFinset]
        have hsplit := Finset.card_filter_add_card_filter_not
          (s := (G.neighborSet (r.succAbove i)).toFinset) (p := fun v => v = r)
        have hroot :
            ((G.neighborSet (r.succAbove i)).toFinset.filter (fun v => v = r)).card =
              if G.Adj r (r.succAbove i) then 1 else 0 := by
          by_cases hadj : G.Adj r (r.succAbove i)
          · rw [if_pos hadj]
            have heq : (G.neighborSet (r.succAbove i)).toFinset.filter (fun v => v = r) = {r} := by
              ext v; simp only [Finset.mem_filter, Set.mem_toFinset, SimpleGraph.mem_neighborSet,
                Finset.mem_singleton]
              exact ⟨fun h => h.2, by rintro rfl; exact ⟨(G.adj_comm _ _).mp hadj, rfl⟩⟩
            rw [heq, Finset.card_singleton]
          · rw [if_neg hadj, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro v hv hr'
            subst hr'
            exact hadj ((G.adj_comm _ _).mp (by simpa using hv))
        have hrest :
            ((G.neighborSet (r.succAbove i)).toFinset.filter (fun v => ¬ v = r)).card =
              ((G.comap r.succAbove).neighborSet i).toFinset.card := by
          symm
          apply Finset.card_bij (fun j _ => r.succAbove j)
          · intro j hj
            simp only [Finset.mem_filter, Set.mem_toFinset, SimpleGraph.mem_neighborSet] at hj ⊢
            exact ⟨hj, Fin.succAbove_ne r j⟩
          · intro j1 _ j2 _ h; exact Fin.succAbove_right_injective h
          · intro v hv
            simp only [Finset.mem_filter, Set.mem_toFinset, SimpleGraph.mem_neighborSet] at hv
            obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hv.2
            exact ⟨j, by simpa using hv.1, rfl⟩
        omega
      refine Fin.cases ?_ (fun i => ?_) u <;> refine Fin.cases ?_ (fun j => ?_) v
      · change G.Adj r r ↔ False
        exact ⟨G.loopless.irrefl r, False.elim⟩
      · change G.Adj r (r.succAbove j) ↔ Odd ((G.comap r.succAbove).degree j)
        have hev := hG (r.succAbove j)
        rw [hdeg_rel j] at hev
        by_cases hadj : G.Adj r (r.succAbove j)
        · rw [if_pos hadj] at hev
          simp only [hadj, true_iff]
          exact Nat.odd_iff.mpr (by obtain ⟨t, ht⟩ := hev; omega)
        · rw [if_neg hadj, add_zero] at hev
          simp only [hadj, false_iff]
          exact Nat.not_odd_iff_even.mpr hev
      · change G.Adj (r.succAbove i) r ↔ Odd ((G.comap r.succAbove).degree i)
        have hev := hG (r.succAbove i)
        rw [hdeg_rel i] at hev
        rw [G.adj_comm]
        by_cases hadj : G.Adj r (r.succAbove i)
        · rw [if_pos hadj] at hev
          simp only [hadj, true_iff]
          exact Nat.odd_iff.mpr (by obtain ⟨t, ht⟩ := hev; omega)
        · rw [if_neg hadj, add_zero] at hev
          simp only [hadj, false_iff]
          exact Nat.not_odd_iff_even.mpr hev
      · exact Iff.rfl
    right_inv := fun q => Quotient.inductionOn q fun H => by
      have heq : (x19 H).comap (0 : Fin (n + 1)).succAbove = H := by
        ext i j
        simp [x19, Fin.succAbove_zero]
      exact congrArg (Quotient.mk (graphIsoSetoid n)) heq
  }

/-! ## Step 3: Induced subgraphs on `Adj`-closed vertex sets and Bijection 2 (component decomposition) -/

/-- Induced graph on a subset `C : Finset (Fin n)` using its canonical order isomorphism `Fin C.card ≃o C`. -/
private def x22 {n : ℕ} (G : SimpleGraph (Fin n)) (C : Finset (Fin n)) :
    SimpleGraph (Fin C.card) :=
  G.comap (fun i => (C.orderIsoOfFin rfl i).1)

private lemma x23 {n : ℕ} (C : Finset (Fin n)) (x : C) :
    (C.orderIsoOfFin rfl ((C.orderIsoOfFin rfl).symm x)).1 = x.1 :=
  congrArg Subtype.val ((C.orderIsoOfFin rfl).apply_symm_apply x)

/-- If `C` is closed under adjacency in `G`, then degrees inside `x22 G C` equal degrees in `G`. -/
private lemma x24 {n : ℕ} (G : SimpleGraph (Fin n)) (C : Finset (Fin n))
    (hclosed : ∀ u ∈ C, ∀ v, G.Adj u v → v ∈ C) (i : Fin C.card) :
    (x22 G C).degree i = G.degree (C.orderIsoOfFin rfl i).1 := by
  let eC := C.orderIsoOfFin rfl
  simp only [SimpleGraph.degree, SimpleGraph.neighborFinset]
  apply Finset.card_bij (fun j _ => (eC j).1)
  · intro j hj
    rw [Set.mem_toFinset, SimpleGraph.mem_neighborSet] at hj ⊢
    exact hj
  · intro j1 _ j2 _ h
    exact eC.injective (Subtype.ext h)
  · intro v hv
    rw [Set.mem_toFinset, SimpleGraph.mem_neighborSet] at hv
    have hvC : v ∈ C := hclosed (eC i).1 (eC i).2 v hv
    refine ⟨eC.symm ⟨v, hvC⟩, ?_, x23 C ⟨v, hvC⟩⟩
    rw [Set.mem_toFinset, SimpleGraph.mem_neighborSet]
    change G.Adj (eC i).1 (eC (eC.symm ⟨v, hvC⟩)).1
    rw [x23 C ⟨v, hvC⟩]
    exact hv

private lemma x25 {n : ℕ} (G : SimpleGraph (Fin n)) (C : Finset (Fin n))
    (hclosed : ∀ u ∈ C, ∀ v, G.Adj u v → v ∈ C) (hG : IsEulerian G) :
    IsEulerian (x22 G C) := by
  intro i
  rw [x24 G C hclosed i]
  exact hG (C.orderIsoOfFin rfl i).1

private lemma x26 {n : ℕ} (G : SimpleGraph (Fin n)) (C : Finset (Fin n))
    (hclosed : ∀ u ∈ C, ∀ v, G.Adj u v → v ∈ C) :
    ∀ u ∈ Cᶜ, ∀ v, G.Adj u v → v ∈ Cᶜ := by
  intro u hu v huv
  rw [Finset.mem_compl] at hu ⊢
  intro hvC
  exact hu (hclosed v hvC u ((G.adj_comm _ _).mp huv))

private lemma x27 {n : ℕ} (G : SimpleGraph (Fin n)) (C : Finset (Fin n))
    (hclosed : ∀ u ∈ C, ∀ v, G.Adj u v → v ∈ C) (i j : Fin C.card) :
    (x22 G C).Reachable i j ↔ G.Reachable (C.orderIsoOfFin rfl i).1 (C.orderIsoOfFin rfl j).1 := by
  let eC := C.orderIsoOfFin rfl
  constructor
  · rintro ⟨w⟩
    exact ⟨w.map ⟨fun k => (eC k).1, fun h => h⟩⟩
  · rintro ⟨w⟩
    suffices ∀ {u v : Fin n} (w : G.Walk u v) (hu : u ∈ C) (hv : v ∈ C),
        (x22 G C).Reachable (eC.symm ⟨u, hu⟩) (eC.symm ⟨v, hv⟩) by
      have h := this w (eC i).2 (eC j).2
      have hi : eC.symm ⟨(eC i).1, (eC i).2⟩ = i := eC.symm_apply_apply i
      have hj : eC.symm ⟨(eC j).1, (eC j).2⟩ = j := eC.symm_apply_apply j
      rwa [hi, hj] at h
    intro u v w
    induction w with
    | nil =>
      intro hu hv
      exact SimpleGraph.Reachable.refl _
    | @cons x y z hxy _ ih =>
      intro hx hz
      have hy : y ∈ C := hclosed x hx y hxy
      have hadj : (x22 G C).Adj (eC.symm ⟨x, hx⟩) (eC.symm ⟨y, hy⟩) := by
        change G.Adj (eC (eC.symm ⟨x, hx⟩)).1 (eC (eC.symm ⟨y, hy⟩)).1
        rw [x23, x23]
        exact hxy
      exact (SimpleGraph.Adj.reachable hadj).trans (ih hy hz)

/-- The connected component of `r` in `G` as a `Finset (Fin n)`. -/
private noncomputable def x28 {n : ℕ} (G : SimpleGraph (Fin n)) (r : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun v => G.Reachable r v)

private lemma x29 {n : ℕ} (G : SimpleGraph (Fin n)) (r : Fin n) :
    ∀ u ∈ x28 G r, ∀ v, G.Adj u v → v ∈ x28 G r := by
  classical
  intro u hu v huv
  simp only [x28, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
  exact hu.trans (SimpleGraph.Adj.reachable huv)

private lemma x30 {n : ℕ} (G : SimpleGraph (Fin n)) (r : Fin n) :
    r ∈ x28 G r := by
  classical
  simp [x28]

private lemma x31 {n : ℕ} (G : SimpleGraph (Fin n)) (r : Fin n) :
    (x22 G (x28 G r)).Connected := by
  classical
  let C := x28 G r
  have hrC : r ∈ C := x30 G r
  have hpos : 0 < C.card := Finset.card_pos.mpr ⟨r, hrC⟩
  haveI : Nonempty (Fin C.card) := ⟨⟨0, hpos⟩⟩
  refine ⟨fun i j => ?_⟩
  rw [x27 G C (x29 G r)]
  have hi : G.Reachable r (C.orderIsoOfFin rfl i).1 :=
    (Finset.mem_filter.mp (C.orderIsoOfFin rfl i).2).2
  have hj : G.Reachable r (C.orderIsoOfFin rfl j).1 :=
    (Finset.mem_filter.mp (C.orderIsoOfFin rfl j).2).2
  exact hi.symm.trans hj

/-- Decomposition isomorphism: if `C ⊆ Fin n` is `Adj`-closed in `G`, then `G` is isomorphic
to `x8 (x22 G C) (x22 G Cᶜ)` via a canonical bijection `Fin n ≃ Fin (C.card + Cᶜ.card)`. -/
private noncomputable def x32 {n : ℕ} (G : SimpleGraph (Fin n)) (C : Finset (Fin n))
    (hclosed : ∀ u ∈ C, ∀ v, G.Adj u v → v ∈ C) :
    G ≃g (x8 (x22 G C) (x22 G Cᶜ)) := by
  classical
  let eC := C.orderIsoOfFin rfl
  let eD := Cᶜ.orderIsoOfFin rfl
  let τ : Fin n ≃ Fin (C.card + Cᶜ.card) :=
    ({ toFun := fun v => if hv : v ∈ C then Sum.inl (eC.symm ⟨v, hv⟩)
          else Sum.inr (eD.symm ⟨v, Finset.mem_compl.mpr hv⟩)
       invFun := Sum.elim (fun i => (eC i).1) (fun j => (eD j).1)
       left_inv := fun v => by
         by_cases hv : v ∈ C
         · simp [hv]
         · simp [hv]
       right_inv := fun s => by
         cases s with
         | inl i => simp [(eC i).2]
         | inr j =>
           have hnot : (eD j).1 ∉ C := Finset.mem_compl.mp (eD j).2
           simp [hnot] } : Fin n ≃ Fin C.card ⊕ Fin Cᶜ.card).trans finSumFinEquiv
  refine x7 τ fun u v => ?_
  dsimp only [τ, Equiv.trans_apply, Equiv.coe_fn_mk]
  by_cases hu : u ∈ C <;> by_cases hv : v ∈ C
  · rw [dif_pos hu, dif_pos hv, x9]
    change G.Adj (eC (eC.symm ⟨u, hu⟩)).1 (eC (eC.symm ⟨v, hv⟩)).1 ↔ G.Adj u v
    rw [x23, x23]
  · rw [dif_pos hu, dif_neg hv]
    simp only [x11, false_iff]
    exact fun huv => hv (hclosed u hu v huv)
  · rw [dif_neg hu, dif_pos hv]
    simp only [x12, false_iff]
    exact fun huv => hu (hclosed v hv u ((G.adj_comm _ _).mp huv))
  · rw [dif_neg hu, dif_neg hv, x10]
    change G.Adj (eD (eD.symm ⟨u, _⟩)).1 (eD (eD.symm ⟨v, _⟩)).1 ↔ G.Adj u v
    rw [x23, x23]

private noncomputable def x33 (n : ℕ) :
    Quotient (x18 n) →
      Σ k : Fin n,
        Quotient (connRootedEulerIsoSetoid (k.1 + 1)) ×
          Quotient (eulerIsoSetoid (n - (k.1 + 1))) :=
  Quotient.lift (fun ⟨⟨G, r⟩, hG⟩ =>
    let C := x28 G r
    have hrC : r ∈ C := x30 G r
    have hpos : 1 ≤ C.card := Finset.card_pos.mpr ⟨r, hrC⟩
    have hle : C.card ≤ n := by simpa using Finset.card_le_univ C
    let k : Fin n := ⟨C.card - 1, by omega⟩
    have hk1 : k.1 + 1 = C.card := by dsimp only [k]; omega
    have hD : n - (k.1 + 1) = Cᶜ.card := by
      rw [Finset.card_compl, Fintype.card_fin]; omega
    let e1 : Fin (k.1 + 1) ≃ Fin C.card := finCongr hk1
    let e2 : Fin (n - (k.1 + 1)) ≃ Fin Cᶜ.card := finCongr hD
    let G1 : SimpleGraph (Fin (k.1 + 1)) := (x22 G C).comap e1
    let r1 : Fin (k.1 + 1) := e1.symm ((C.orderIsoOfFin rfl).symm ⟨r, hrC⟩)
    let G2 : SimpleGraph (Fin (n - (k.1 + 1))) := (x22 G Cᶜ).comap e2
    have hG1_conn : G1.Connected :=
      (x5 (x6 (x22 G C) e1)).mpr (x31 G r)
    have hG1_eul : IsEulerian G1 :=
      (x4 (x6 (x22 G C) e1)).mpr
        (x25 G C (x29 G r) hG)
    have hG2_eul : IsEulerian G2 :=
      (x4 (x6 (x22 G Cᶜ) e2)).mpr
        (x25 G Cᶜ (x26 G C (x29 G r)) hG)
    ⟨k, Quotient.mk _ ⟨(G1, r1), hG1_conn, hG1_eul⟩, Quotient.mk _ ⟨G2, hG2_eul⟩⟩)
    (by
        rintro ⟨⟨G, r⟩, hG⟩ ⟨⟨H, s⟩, hH⟩ ⟨e, her⟩
        dsimp only at her
        let CG := x28 G r
        let CH := x28 H s
        have hmapC : ∀ v, v ∈ CG ↔ e v ∈ CH := by
          intro v
          simp only [CG, CH, x28, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨w⟩; rw [← her]; exact ⟨w.map e.toHom⟩
          · rintro ⟨w⟩
            have hw : H.Reachable (e r) (e v) := by rw [her]; exact ⟨w⟩
            exact ⟨(hw.some.map e.symm.toHom).copy (e.symm_apply_apply r) (e.symm_apply_apply v)⟩
        have hcardC : CG.card = CH.card := by
          apply Finset.card_bij (fun v _ => e v)
          · intro v hv; exact (hmapC v).mp hv
          · intro v1 _ v2 _ h; exact e.injective h
          · intro w hw; exact ⟨e.symm w, (hmapC (e.symm w)).mpr (by simpa using hw), e.apply_symm_apply w⟩
        have hcardD : CGᶜ.card = CHᶜ.card := by
          simp only [Finset.card_compl, Fintype.card_fin, hcardC]
        have hrG : 1 ≤ CG.card := Finset.card_pos.mpr ⟨r, x30 G r⟩
        have hsH : 1 ≤ CH.card := Finset.card_pos.mpr ⟨s, x30 H s⟩
        have hleG : CG.card ≤ n := by simpa using Finset.card_le_univ CG
        have hleH : CH.card ≤ n := by simpa using Finset.card_le_univ CH
        have hk_eq : (⟨CG.card - 1, by omega⟩ : Fin n) = ⟨CH.card - 1, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        -- Equal first component `k`; show pair of quotients is equal!
        refine Sigma.ext hk_eq ?_
        -- Generalize the equal card proofs cleanly by `subst` on `k` via `heq_of_eq`?
        -- Since `CG.card = CH.card`, prove equality of the pair directly after rewriting `hcardC`!
        have hpair : ∀ (k1 k2 : Fin n) (hk : k1 = k2)
            (h1 : k1.1 + 1 = CG.card) (h2 : k2.1 + 1 = CH.card)
            (hd1 : n - (k1.1 + 1) = CGᶜ.card) (hd2 : n - (k2.1 + 1) = CHᶜ.card),
            HEq
              ((Quotient.mk (connRootedEulerIsoSetoid (k1.1 + 1))
                ⟨((x22 G CG).comap (finCongr h1),
                  (finCongr h1).symm ((CG.orderIsoOfFin rfl).symm ⟨r, x30 G r⟩)),
                 (x5 (x6 _ (finCongr h1))).mpr (x31 G r),
                 (x4 (x6 _ (finCongr h1))).mpr
                   (x25 G CG (x29 G r) hG)⟩,
                Quotient.mk (eulerIsoSetoid (n - (k1.1 + 1)))
                ⟨(x22 G CGᶜ).comap (finCongr hd1),
                 (x4 (x6 _ (finCongr hd1))).mpr
                   (x25 G CGᶜ (x26 G CG (x29 G r)) hG)⟩))
              ((Quotient.mk (connRootedEulerIsoSetoid (k2.1 + 1))
                ⟨((x22 H CH).comap (finCongr h2),
                  (finCongr h2).symm ((CH.orderIsoOfFin rfl).symm ⟨s, x30 H s⟩)),
                 (x5 (x6 _ (finCongr h2))).mpr (x31 H s),
                 (x4 (x6 _ (finCongr h2))).mpr
                   (x25 H CH (x29 H s) hH)⟩,
                Quotient.mk (eulerIsoSetoid (n - (k2.1 + 1)))
                ⟨(x22 H CHᶜ).comap (finCongr hd2),
                 (x4 (x6 _ (finCongr hd2))).mpr
                   (x25 H CHᶜ (x26 H CH (x29 H s)) hH)⟩)) := by
          intro k1 k2 hk h1 h2 hd1 hd2
          subst hk
          apply heq_of_eq
          refine Prod.ext (Quotient.sound ?_) (Quotient.sound ?_)
          · -- Iso on connected rooted component
            let eCG := CG.orderIsoOfFin rfl
            let eCH := CH.orderIsoOfFin rfl
            let τC : Fin (k1.1 + 1) ≃ Fin (k1.1 + 1) :=
              (finCongr h1).trans <| eCG.toEquiv.trans <|
              ({ toFun := fun ⟨v, hv⟩ => ⟨e v, (hmapC v).mp hv⟩
                 invFun := fun ⟨w, hw⟩ => ⟨e.symm w, (hmapC (e.symm w)).mpr (by simpa using hw)⟩
                 left_inv := fun ⟨v, _⟩ => Subtype.ext (e.symm_apply_apply v)
                 right_inv := fun ⟨w, _⟩ => Subtype.ext (e.apply_symm_apply w) } : CG ≃ CH).trans <|
              eCH.toEquiv.symm.trans (finCongr h2).symm
            refine ⟨x7 τC fun u v => ?_, ?_⟩
            · change H.Adj (eCH ((finCongr h2) (τC u))).1 (eCH ((finCongr h2) (τC v))).1 ↔
                G.Adj (eCG ((finCongr h1) u)).1 (eCG ((finCongr h1) v)).1
              have hval : ∀ x : Fin (k1.1 + 1),
                  (eCH ((finCongr h2) (τC x))).1 = e (eCG ((finCongr h1) x)).1 := by
                intro x
                dsimp only [τC, Equiv.trans_apply, Equiv.coe_fn_mk, RelIso.coe_fn_toEquiv]
                rw [Equiv.apply_symm_apply]
                exact congrArg Subtype.val (eCH.apply_symm_apply _)
              rw [hval u, hval v]
              exact e.map_rel_iff
            · change (finCongr h2).symm (eCH.symm
                ⟨e (eCG ((finCongr h1) ((finCongr h1).symm (eCG.symm ⟨r, x30 G r⟩)))).1, _⟩) =
                (finCongr h2).symm (eCH.symm ⟨s, x30 H s⟩)
              congr 1
              apply congrArg eCH.symm
              apply Subtype.ext
              dsimp only
              rw [Equiv.apply_symm_apply]
              have hr' : (eCG (eCG.symm ⟨r, x30 G r⟩)).1 = r :=
                congrArg Subtype.val (eCG.apply_symm_apply _)
              rw [hr', her]
          · -- Iso on complement
            let eDG := CGᶜ.orderIsoOfFin rfl
            let eDH := CHᶜ.orderIsoOfFin rfl
            let τD : Fin (n - (k1.1 + 1)) ≃ Fin (n - (k1.1 + 1)) :=
              (finCongr hd1).trans <| eDG.toEquiv.trans <|
              ({ toFun := fun ⟨v, hv⟩ => ⟨e v, Finset.mem_compl.mpr fun h => (Finset.mem_compl.mp hv) ((hmapC v).mpr h)⟩
                 invFun := fun ⟨w, hw⟩ => ⟨e.symm w, Finset.mem_compl.mpr fun h =>
                   (Finset.mem_compl.mp hw) (by simpa using (hmapC (e.symm w)).mp h)⟩
                 left_inv := fun ⟨v, _⟩ => Subtype.ext (e.symm_apply_apply v)
                 right_inv := fun ⟨w, _⟩ => Subtype.ext (e.apply_symm_apply w) } : ↥(CGᶜ) ≃ ↥(CHᶜ)).trans <|
              eDH.toEquiv.symm.trans (finCongr hd2).symm
            refine ⟨x7 τD fun u v => ?_⟩
            change H.Adj (eDH ((finCongr hd2) (τD u))).1 (eDH ((finCongr hd2) (τD v))).1 ↔
              G.Adj (eDG ((finCongr hd1) u)).1 (eDG ((finCongr hd1) v)).1
            have hval : ∀ x : Fin (n - (k1.1 + 1)),
                (eDH ((finCongr hd2) (τD x))).1 = e (eDG ((finCongr hd1) x)).1 := by
              intro x
              dsimp only [τD, Equiv.trans_apply, Equiv.coe_fn_mk, RelIso.coe_fn_toEquiv]
              rw [Equiv.apply_symm_apply]
              exact congrArg Subtype.val (eDH.apply_symm_apply _)
            rw [hval u, hval v]
            exact e.map_rel_iff
        exact hpair _ _ hk_eq _ _ _ _)

private noncomputable def x34 (n : ℕ) :
    (Σ k : Fin n,
        Quotient (connRootedEulerIsoSetoid (k.1 + 1)) ×
          Quotient (eulerIsoSetoid (n - (k.1 + 1)))) →
      Quotient (x18 n) :=
  fun ⟨k, q1, q2⟩ =>
    Quotient.liftOn₂ q1 q2 (fun ⟨⟨G1, r1⟩, hG1⟩ ⟨G2, hG2e⟩ =>
      have hsum : (k.1 + 1) + (n - (k.1 + 1)) = n := by omega
      let eN : Fin n ≃ Fin ((k.1 + 1) + (n - (k.1 + 1))) := finCongr hsum.symm
      let U : SimpleGraph (Fin n) := (x8 G1 G2).comap eN
      let rU : Fin n := eN.symm (finSumFinEquiv (Sum.inl r1))
      have hUe : IsEulerian U :=
        (x4 (x6 (x8 G1 G2) eN)).mpr
          ((x15 G1 G2).mpr ⟨hG1.2, hG2e⟩)
      Quotient.mk (x18 n) ⟨(U, rU), hUe⟩)
      (by
          rintro ⟨⟨G1, r1⟩, _, hG1e⟩ ⟨G2, hG2e⟩ ⟨⟨G1', r1'⟩, _, hG1e'⟩ ⟨G2', hG2e'⟩ ⟨e1, hr1⟩ ⟨e2⟩
          dsimp only at hr1
          apply Quotient.sound
          have hsum : (k.1 + 1) + (n - (k.1 + 1)) = n := by omega
          let eN : Fin n ≃ Fin ((k.1 + 1) + (n - (k.1 + 1))) := finCongr hsum.symm
          let τ : Fin n ≃ Fin n :=
            eN.trans <| finSumFinEquiv.symm.trans <|
              (Equiv.sumCongr e1.toEquiv e2.toEquiv).trans <| finSumFinEquiv.trans eN.symm
          have hτ : ∀ x : Fin n,
              eN (τ x) = finSumFinEquiv ((Equiv.sumCongr e1.toEquiv e2.toEquiv) (finSumFinEquiv.symm (eN x))) := by
            intro x
            dsimp only [τ, Equiv.trans_apply]
            exact eN.apply_symm_apply _
          refine ⟨x7 τ fun u v => ?_, ?_⟩
          · change (x8 G1' G2').Adj (eN (τ u)) (eN (τ v)) ↔ (x8 G1 G2).Adj (eN u) (eN v)
            rw [hτ u, hτ v]
            cases hu : finSumFinEquiv.symm (eN u) with
            | inl a =>
              have hu' : eN u = finSumFinEquiv (Sum.inl a) := by rw [← hu, Equiv.apply_symm_apply]
              cases hv : finSumFinEquiv.symm (eN v) with
              | inl b =>
                have hv' : eN v = finSumFinEquiv (Sum.inl b) := by rw [← hv, Equiv.apply_symm_apply]
                rw [hu', hv']
                simp only [Equiv.sumCongr_apply, Sum.map_inl, x9, RelIso.coe_fn_toEquiv]
                exact e1.map_rel_iff
              | inr b =>
                have hv' : eN v = finSumFinEquiv (Sum.inr b) := by rw [← hv, Equiv.apply_symm_apply]
                rw [hu', hv']
                simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, x11]
            | inr a =>
              have hu' : eN u = finSumFinEquiv (Sum.inr a) := by rw [← hu, Equiv.apply_symm_apply]
              cases hv : finSumFinEquiv.symm (eN v) with
              | inl b =>
                have hv' : eN v = finSumFinEquiv (Sum.inl b) := by rw [← hv, Equiv.apply_symm_apply]
                rw [hu', hv']
                simp only [Equiv.sumCongr_apply, Sum.map_inr, Sum.map_inl, x12]
              | inr b =>
                have hv' : eN v = finSumFinEquiv (Sum.inr b) := by rw [← hv, Equiv.apply_symm_apply]
                rw [hu', hv']
                simp only [Equiv.sumCongr_apply, Sum.map_inr, x10, RelIso.coe_fn_toEquiv]
                exact e2.map_rel_iff
          · change τ (eN.symm (finSumFinEquiv (Sum.inl r1))) = eN.symm (finSumFinEquiv (Sum.inl r1'))
            apply eN.injective
            rw [hτ, eN.apply_symm_apply, eN.apply_symm_apply, Equiv.symm_apply_apply]
            simp only [Equiv.sumCongr_apply, Sum.map_inl, RelIso.coe_fn_toEquiv, hr1])

/-- Bijection 2: unlabeled rooted Eulerian graphs on `n ≥ 1` vertices decompose uniquely as
`(k, connected rooted Eulerian graph on k+1 vertices, unlabeled Eulerian graph on n-(k+1) vertices)`. -/
private noncomputable def x35 (n : ℕ) :
    Quotient (x18 n) ≃
      Σ k : Fin n,
        Quotient (connRootedEulerIsoSetoid (k.1 + 1)) ×
          Quotient (eulerIsoSetoid (n - (k.1 + 1))) where
  toFun := x33 n
  invFun := x34 n
  left_inv := fun q => Quotient.inductionOn q fun ⟨⟨G, r⟩, hG⟩ => by
      change x34 n (x33 n ⟦⟨(G, r), hG⟩⟧) = ⟦⟨(G, r), hG⟩⟧
      dsimp only [x33]
      rw [Quotient.lift_mk]
      dsimp only [x34]
      rw [Quotient.liftOn₂_mk]
      dsimp only
      apply Quotient.sound
      let C := x28 G r
      have hrC : r ∈ C := x30 G r
      have hpos : 1 ≤ C.card := Finset.card_pos.mpr ⟨r, hrC⟩
      have hle : C.card ≤ n := by simpa using Finset.card_le_univ C
      let k : Fin n := ⟨C.card - 1, by omega⟩
      have hk1 : k.1 + 1 = C.card := by dsimp only [k]; omega
      have hD : n - (k.1 + 1) = Cᶜ.card := by
        rw [Finset.card_compl, Fintype.card_fin]; omega
      have hsum : (k.1 + 1) + (n - (k.1 + 1)) = n := by omega
      let eN : Fin n ≃ Fin ((k.1 + 1) + (n - (k.1 + 1))) := finCongr hsum.symm
      let e1 : Fin (k.1 + 1) ≃ Fin C.card := finCongr hk1
      let e2 : Fin (n - (k.1 + 1)) ≃ Fin Cᶜ.card := finCongr hD
      let eSum : Fin ((k.1 + 1) + (n - (k.1 + 1))) ≃ Fin (C.card + Cᶜ.card) :=
        finSumFinEquiv.symm.trans <| (Equiv.sumCongr e1 e2).trans finSumFinEquiv
      let iso1 : x8 ((x22 G C).comap e1) ((x22 G Cᶜ).comap e2) ≃g
          x8 (x22 G C) (x22 G Cᶜ) :=
        x7 eSum fun u v => by
          dsimp only [eSum, Equiv.trans_apply]
          cases hu : finSumFinEquiv.symm u with
          | inl a =>
            have hu' : u = finSumFinEquiv (Sum.inl a) := by rw [← hu, Equiv.apply_symm_apply]
            cases hv : finSumFinEquiv.symm v with
            | inl b =>
              have hv' : v = finSumFinEquiv (Sum.inl b) := by rw [← hv, Equiv.apply_symm_apply]
              rw [hu', hv']
              simp only [Equiv.sumCongr_apply, Sum.map_inl, x9, SimpleGraph.comap_adj]
            | inr b =>
              have hv' : v = finSumFinEquiv (Sum.inr b) := by rw [← hv, Equiv.apply_symm_apply]
              rw [hu', hv']
              simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, x11]
          | inr a =>
            have hu' : u = finSumFinEquiv (Sum.inr a) := by rw [← hu, Equiv.apply_symm_apply]
            cases hv : finSumFinEquiv.symm v with
            | inl b =>
              have hv' : v = finSumFinEquiv (Sum.inl b) := by rw [← hv, Equiv.apply_symm_apply]
              rw [hu', hv']
              simp only [Equiv.sumCongr_apply, Sum.map_inr, Sum.map_inl, x12]
            | inr b =>
              have hv' : v = finSumFinEquiv (Sum.inr b) := by rw [← hv, Equiv.apply_symm_apply]
              rw [hu', hv']
              simp only [Equiv.sumCongr_apply, Sum.map_inr, x10, SimpleGraph.comap_adj]
      let iso2 : G ≃g x8 (x22 G C) (x22 G Cᶜ) :=
        x32 G C (x29 G r)
      let isoFull : ((x8 ((x22 G C).comap e1) ((x22 G Cᶜ).comap e2)).comap eN) ≃g G :=
        ((x6 _ eN).trans iso1).trans iso2.symm
      refine ⟨isoFull, ?_⟩
      -- Show `isoFull` maps the root to `r`!
      apply iso2.injective
      change iso2 (isoFull (eN.symm (finSumFinEquiv (Sum.inl (e1.symm ((C.orderIsoOfFin rfl).symm ⟨r, hrC⟩)))))) = iso2 r
      dsimp only [isoFull]
      rw [RelIso.trans_apply, iso2.apply_symm_apply, RelIso.trans_apply]
      dsimp only [x6, iso1, x7, eSum, iso2, x32, RelIso.coe_fn_mk,
        Equiv.trans_apply, Equiv.coe_fn_mk]
      change finSumFinEquiv ((e1.sumCongr e2) (finSumFinEquiv.symm
        (eN (eN.symm (finSumFinEquiv (Sum.inl (e1.symm ((C.orderIsoOfFin rfl).symm ⟨r, hrC⟩)))))))) = _
      rw [eN.apply_symm_apply, Equiv.symm_apply_apply]
      simp only [Equiv.sumCongr_apply, Sum.map_inl, dif_pos hrC]
      rw [e1.apply_symm_apply]
  right_inv := fun ⟨k, q1, q2⟩ => by
      refine Quotient.inductionOn₂ q1 q2 fun ⟨⟨G1, r1⟩, hG1c, hG1e⟩ ⟨G2, hG2e⟩ => ?_
      simp only [x33, x34, Quotient.lift_mk]
      have hsum : (k.1 + 1) + (n - (k.1 + 1)) = n := by omega
      let eN : Fin n ≃ Fin ((k.1 + 1) + (n - (k.1 + 1))) := finCongr hsum.symm
      let U : SimpleGraph (Fin n) := (x8 G1 G2).comap eN
      let rU : Fin n := eN.symm (finSumFinEquiv (Sum.inl r1))
      -- Show `x28 U rU` is precisely the image of `Sum.inl`!
      have hCU : ∀ v : Fin n, v ∈ x28 U rU ↔ ∃ a : Fin (k.1 + 1), eN v = finSumFinEquiv (Sum.inl a) := by
        intro v
        simp only [x28, Finset.mem_filter, Finset.mem_univ, true_and]
        have hreach : U.Reachable rU v ↔ (x8 G1 G2).Reachable (finSumFinEquiv (Sum.inl r1)) (eN v) := by
          constructor
          · rintro ⟨w⟩; exact ⟨(w.map (x6 _ eN).toHom).copy (by dsimp [x6, rU]; exact eN.apply_symm_apply _) rfl⟩
          · rintro ⟨w⟩; exact ⟨(w.map (x6 _ eN).symm.toHom).copy rfl (by dsimp [x6]; exact eN.symm_apply_apply _)⟩
        rw [hreach, x16]
        constructor
        · rintro ⟨a, ha, _⟩; exact ⟨a, ha⟩
        · rintro ⟨a, ha⟩; exact ⟨a, ha, hG1c r1 a⟩
      have hcardC : (x28 U rU).card = k.1 + 1 := by
        symm
        rw [show k.1 + 1 = (Finset.univ : Finset (Fin (k.1 + 1))).card by simp]
        apply Finset.card_bij (fun a _ => eN.symm (finSumFinEquiv (Sum.inl a)))
        · intro a _; exact (hCU _).mpr ⟨a, by simp⟩
        · intro a1 _ a2 _ h
          exact Sum.inl.inj (finSumFinEquiv.injective (eN.symm.injective h))
        · intro v hv
          obtain ⟨a, ha⟩ := (hCU v).mp hv
          exact ⟨a, Finset.mem_univ _, by rw [← ha, Equiv.symm_apply_apply]⟩
      have hk_eq : (⟨(x28 U rU).card - 1, by omega⟩ : Fin n) = k :=
        Fin.ext (by dsimp only; omega)
      refine Sigma.ext hk_eq ?_
      -- Rewrite the dependent sigma fiber cleanly using a helper quantifying `k'`!
      have hpair : ∀ (k' : Fin n) (hk' : k' = k)
          (h1 : k'.1 + 1 = (x28 U rU).card)
          (hd : n - (k'.1 + 1) = (x28 U rU)ᶜ.card),
          HEq
            ((Quotient.mk (connRootedEulerIsoSetoid (k'.1 + 1))
              ⟨((x22 U (x28 U rU)).comap (finCongr h1),
                (finCongr h1).symm (((x28 U rU).orderIsoOfFin rfl).symm ⟨rU, x30 U rU⟩)),
               (x5 (x6 _ (finCongr h1))).mpr (x31 U rU),
               (x4 (x6 _ (finCongr h1))).mpr
                 (x25 U (x28 U rU) (x29 U rU)
                   ((x4 (x6 _ eN)).mpr ((x15 G1 G2).mpr ⟨hG1e, hG2e⟩)))⟩,
              Quotient.mk (eulerIsoSetoid (n - (k'.1 + 1)))
              ⟨(x22 U (x28 U rU)ᶜ).comap (finCongr hd),
               (x4 (x6 _ (finCongr hd))).mpr
                 (x25 U (x28 U rU)ᶜ
                   (x26 U (x28 U rU) (x29 U rU))
                   ((x4 (x6 _ eN)).mpr ((x15 G1 G2).mpr ⟨hG1e, hG2e⟩)))⟩))
            ((Quotient.mk (connRootedEulerIsoSetoid (k.1 + 1)) ⟨(G1, r1), hG1c, hG1e⟩,
              Quotient.mk (eulerIsoSetoid (n - (k.1 + 1))) ⟨G2, hG2e⟩)) := by
        intro k' hk' h1 hd
        subst hk'
        apply heq_of_eq
        refine Prod.ext (Quotient.sound ?_) (Quotient.sound ?_)
        · let eC := (x28 U rU).orderIsoOfFin rfl
          let eInl : Fin (k'.1 + 1) ≃ x28 U rU :=
            Equiv.ofBijective (fun a => ⟨eN.symm (finSumFinEquiv (Sum.inl a)), (hCU _).mpr ⟨a, by simp⟩⟩)
              ⟨fun a1 a2 h => Sum.inl.inj (finSumFinEquiv.injective (eN.symm.injective (congrArg Subtype.val h))),
               fun ⟨v, hv⟩ => by
                 obtain ⟨a, ha⟩ := (hCU v).mp hv
                 exact ⟨a, Subtype.ext (eN.injective (by dsimp only; rw [eN.apply_symm_apply, ha]))⟩⟩
          let τ1 : Fin (k'.1 + 1) ≃ Fin (k'.1 + 1) :=
            (finCongr h1).trans (eC.toEquiv.trans eInl.symm)
          refine ⟨x7 τ1 fun u v => ?_, ?_⟩
          · change G1.Adj (eInl.symm (eC ((finCongr h1) u))) (eInl.symm (eC ((finCongr h1) v))) ↔
              (x8 G1 G2).Adj (eN (eC ((finCongr h1) u)).1) (eN (eC ((finCongr h1) v)).1)
            have hinv : ∀ i : Fin (k'.1 + 1),
                eN (eC (finCongr h1 i)).1 = finSumFinEquiv (Sum.inl (eInl.symm (eC (finCongr h1 i)))) := by
              intro i
              have hval := congrArg Subtype.val (eInl.apply_symm_apply (eC (finCongr h1 i)))
              change eN.symm (finSumFinEquiv (Sum.inl (eInl.symm (eC (finCongr h1 i))))) =
                (eC (finCongr h1 i)).1 at hval
              rw [← hval, eN.apply_symm_apply]
            rw [hinv u, hinv v, x9]
          · change eInl.symm (eC ((finCongr h1) ((finCongr h1).symm (eC.symm ⟨rU, x30 U rU⟩)))) = r1
            rw [Equiv.apply_symm_apply, eC.apply_symm_apply]
            apply eInl.injective
            rw [eInl.apply_symm_apply]
            rfl
        · let eD := (x28 U rU)ᶜ.orderIsoOfFin rfl
          have hDU : ∀ v : Fin n, v ∈ (x28 U rU)ᶜ ↔ ∃ b : Fin (n - (k'.1 + 1)), eN v = finSumFinEquiv (Sum.inr b) := by
            intro v
            rw [Finset.mem_compl, hCU]
            cases hv : finSumFinEquiv.symm (eN v) with
            | inl a =>
              have heq : eN v = finSumFinEquiv (Sum.inl a) := by rw [← hv, Equiv.apply_symm_apply]
              simp only [heq]
              constructor
              · intro h; exfalso; exact h ⟨a, rfl⟩
              · rintro ⟨b, hb⟩; exact absurd (finSumFinEquiv.injective hb) (by simp)
            | inr b =>
              have heq : eN v = finSumFinEquiv (Sum.inr b) := by rw [← hv, Equiv.apply_symm_apply]
              simp only [heq]
              constructor
              · intro _; exact ⟨b, rfl⟩
              · rintro _ ⟨a, ha⟩; exact absurd (finSumFinEquiv.injective ha) (by simp)
          let eInr : Fin (n - (k'.1 + 1)) ≃ ↥((x28 U rU)ᶜ) :=
            Equiv.ofBijective (fun b => ⟨eN.symm (finSumFinEquiv (Sum.inr b)), (hDU _).mpr ⟨b, by simp⟩⟩)
              ⟨fun b1 b2 h => Sum.inr.inj (finSumFinEquiv.injective (eN.symm.injective (congrArg Subtype.val h))),
               fun ⟨v, hv⟩ => by
                 obtain ⟨b, hb⟩ := (hDU v).mp hv
                 exact ⟨b, Subtype.ext (eN.injective (by dsimp only; rw [eN.apply_symm_apply, hb]))⟩⟩
          let τ2 : Fin (n - (k'.1 + 1)) ≃ Fin (n - (k'.1 + 1)) :=
            (finCongr hd).trans (eD.toEquiv.trans eInr.symm)
          refine ⟨x7 τ2 fun u v => ?_⟩
          change G2.Adj (eInr.symm (eD ((finCongr hd) u))) (eInr.symm (eD ((finCongr hd) v))) ↔
            (x8 G1 G2).Adj (eN (eD ((finCongr hd) u)).1) (eN (eD ((finCongr hd) v)).1)
          have hinv : ∀ i : Fin (n - (k'.1 + 1)),
              eN (eD (finCongr hd i)).1 = finSumFinEquiv (Sum.inr (eInr.symm (eD (finCongr hd i)))) := by
            intro i
            have hval := congrArg Subtype.val (eInr.apply_symm_apply (eD (finCongr hd i)))
            change eN.symm (finSumFinEquiv (Sum.inr (eInr.symm (eD (finCongr hd i))))) =
              (eD (finCongr hd i)).1 at hval
            rw [← hval, eN.apply_symm_apply]
          rw [hinv u, hinv v, x10]
      exact hpair _ hk_eq _ _

/-! ## Step 4: Claims 1 & 2 (Jovovic's recurrence and O.g.f. identity `(1 + H(x)) * A(x) = x * G(x)`) -/

private lemma x36 : A000088 0 = 1 := by
  unfold A000088
  have huniq : Unique (Quotient (graphIsoSetoid 0)) :=
    { default := Quotient.mk _ ⊥
      uniq := fun q => Quotient.inductionOn q fun G => Quotient.sound
        ⟨x7 (Equiv.refl (Fin 0)) fun u => Fin.elim0 u⟩ }
  exact Nat.card_unique

private lemma x37 : A002854 0 = 1 := by
  unfold A002854
  have huniq : Unique (Quotient (eulerIsoSetoid 0)) :=
    { default := Quotient.mk _ ⟨⊥, fun v => Fin.elim0 v⟩
      uniq := fun q => Quotient.inductionOn q fun ⟨G, _⟩ => Quotient.sound
        ⟨x7 (Equiv.refl (Fin 0)) fun u => Fin.elim0 u⟩ }
  exact Nat.card_unique

private lemma x38 (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, A007126 k * A002854 (n - k) = A000088 (n - 1) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hcard1 : Nat.card (Quotient (x18 (m + 1))) = A000088 m :=
    Nat.card_congr (x21 m)
  have hcard2 : Nat.card (Quotient (x18 (m + 1))) =
      ∑ k : Fin (m + 1), A007126 (k.1 + 1) * A002854 (m + 1 - (k.1 + 1)) := by
    rw [Nat.card_congr (x35 (m + 1)), Nat.card_eq_fintype_card,
      Fintype.card_sigma]
    apply Finset.sum_congr rfl
    intro k _
    rw [Fintype.card_prod, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    rfl
  rw [show m + 1 - 1 = m by omega, ← hcard1, hcard2]
  rw [Fin.sum_univ_eq_sum_range (fun k => A007126 (k + 1) * A002854 (m + 1 - (k + 1)))]
  have hIcc : Finset.Icc 1 (m + 1) = Finset.Ico (0 + 1) ((m + 1) + 1) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [hIcc, ← Finset.sum_Ico_add' (fun k => A007126 k * A002854 (m + 1 - k)) 0 (m + 1) 1,
    Nat.Ico_zero_eq_range]

private lemma claim_one_base : A007126 1 = 1 := by
  have h := x38 1 le_rfl
  simp [x36, x37] at h
  exact h

private lemma claim_one_rec (n : ℕ) (hn : 2 ≤ n) :
    (A007126 n : ℤ) =
      (A000088 (n - 1) : ℤ) -
        ∑ k ∈ Finset.Ico 1 n, (A007126 k : ℤ) * (A002854 (n - k) : ℤ) := by
  have h := x38 n (by omega)
  have hsplit : Finset.Icc 1 n = insert n (Finset.Ico 1 n) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hsplit, Finset.sum_insert (by simp), Nat.sub_self, x37, mul_one] at h
  have hz := congrArg (Nat.cast (R := ℤ)) h
  push_cast at hz
  linarith

private lemma claim_two_ogf :
    (1 + gfA002854) * gfA007126 = PowerSeries.X * gfA000088 := by
  ext n
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i (1 + gfA002854) * PowerSeries.coeff j gfA007126)]
  cases n with
  | zero =>
    simp [gfA007126]
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul]
    simp only [gfA000088, PowerSeries.coeff_mk]
    have hcoeff1 : ∀ i : ℕ, PowerSeries.coeff i (1 + gfA002854) = (A002854 i : ℤ) := by
      intro i
      rw [map_add, PowerSeries.coeff_one, gfA002854, PowerSeries.coeff_mk]
      cases i with
      | zero => simp [x37]
      | succ i => simp
    have hsum :
        (∑ i ∈ Finset.range (n + 2),
          PowerSeries.coeff i (1 + gfA002854) * PowerSeries.coeff (n + 1 - i) gfA007126) =
        ∑ k ∈ Finset.Icc 1 (n + 1), (A007126 k : ℤ) * (A002854 (n + 1 - k) : ℤ) := by
      rw [Finset.sum_range_succ]
      simp only [Nat.sub_self, gfA007126, PowerSeries.coeff_mk, ↓reduceIte, mul_zero, add_zero]
      have hrev :
          (∑ i ∈ Finset.range (n + 1),
            PowerSeries.coeff i (1 + gfA002854) *
              (if n + 1 - i = 0 then (0 : ℤ) else (A007126 (n + 1 - i) : ℤ))) =
          ∑ k ∈ Finset.Icc 1 (n + 1), (A007126 k : ℤ) * (A002854 (n + 1 - k) : ℤ) := by
        apply Finset.sum_bij (fun i _ => n + 1 - i)
        · intro i hi
          have hile : i ≤ n := by simp only [Finset.mem_range] at hi; omega
          simp only [Finset.mem_Icc]; omega
        · intro i1 hi1 i2 hi2 heq
          have h1 : i1 ≤ n := by simp only [Finset.mem_range] at hi1; omega
          have h2 : i2 ≤ n := by simp only [Finset.mem_range] at hi2; omega
          omega
        · intro k hk
          have ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
          refine ⟨n + 1 - k, ?_, by omega⟩
          simp only [Finset.mem_range]; omega
        · intro i hi
          have hile : i ≤ n := by simp only [Finset.mem_range] at hi; omega
          rw [hcoeff1 i, if_neg (by omega), show n + 1 - (n + 1 - i) = i by omega, mul_comm]
      exact hrev
    rw [hsum]
    have h := x38 (n + 1) (by omega)
    have hz := congrArg (Nat.cast (R := ℤ)) h
    simpa using hz

private lemma x39 :
    (1 + gfA002854) * gfA007126Shift = gfA000088 := by
  have hX : gfA007126 = PowerSeries.X * gfA007126Shift := by
    ext n
    cases n with
    | zero => simp [gfA007126]
    | succ n => simp [gfA007126, gfA007126Shift, PowerSeries.coeff_succ_X_mul]
  have h := claim_two_ogf
  rw [hX, ← mul_assoc, mul_comm (1 + gfA002854) PowerSeries.X, mul_assoc] at h
  ext n
  have hn := congrArg (PowerSeries.coeff (n + 1)) h
  simpa [PowerSeries.coeff_succ_X_mul] using hn

/-! ## Step 5: General Euler transform for unlabeled graphs and Claim 3 (`A158007` → `A007126(n+1)`) -/

/-- Setoid of connected simple graphs on `Fin n` up to graph isomorphism. -/
private def x40 (n : ℕ) :
    Setoid { G : SimpleGraph (Fin n) // G.Connected } where
  r G H := Nonempty (G.1 ≃g H.1)
  iseqv :=
    ⟨fun G => ⟨SimpleGraph.Iso.refl⟩,
     fun ⟨e⟩ => ⟨e.symm⟩,
     fun ⟨e1⟩ ⟨e2⟩ => ⟨e1.trans e2⟩⟩

/-- Setoid of connected Eulerian simple graphs on `Fin n` up to graph isomorphism. -/
private def x41 (n : ℕ) :
    Setoid { G : SimpleGraph (Fin n) // G.Connected ∧ IsEulerian G } where
  r G H := Nonempty (G.1 ≃g H.1)
  iseqv :=
    ⟨fun G => ⟨SimpleGraph.Iso.refl⟩,
     fun ⟨e⟩ => ⟨e.symm⟩,
     fun ⟨e1⟩ ⟨e2⟩ => ⟨e1.trans e2⟩⟩

/-- Component-swap cancellation lemma: if `G ≃g H`, `C ⊆ Fin n` is a connected component of `G`,
`D ⊆ Fin n` is a connected component of `H`, and `x22 G C ≃g x22 H D`,
then `x22 G Cᶜ ≃g x22 H Dᶜ`. -/
private lemma x42 {n : ℕ} {G H : SimpleGraph (Fin n)} (e : G ≃g H)
    {r : Fin n} {s : Fin n}
    (hcomp : Nonempty (x22 G (x28 G r) ≃g x22 H (x28 H s))) :
    Nonempty (x22 G (x28 G r)ᶜ ≃g x22 H (x28 H s)ᶜ) := by
  classical
  let C := x28 G r
  let D := x28 H s
  let E := x28 H (e r)
  have hmapE : ∀ v, v ∈ C ↔ e v ∈ E := by
    intro v
    simp only [C, E, x28, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨w⟩; exact ⟨w.map e.toHom⟩
    · rintro ⟨w⟩; exact ⟨(w.map e.symm.toHom).copy (e.symm_apply_apply r) (e.symm_apply_apply v)⟩
  -- Build an automorphism `σ : H ≃g H` mapping `E` onto `D`!
  have hauto : ∃ σ : H ≃g H, ∀ w, w ∈ E ↔ σ w ∈ D := by
    by_cases hED : E = D
    · exact ⟨SimpleGraph.Iso.refl, fun w => by simp [hED]⟩
    · -- `E` and `D` are disjoint connected components of `H`!
      have hdisj : Disjoint E D := by
        rw [Finset.disjoint_left]
        intro w hwE hwD
        apply hED
        ext z
        simp only [E, D, x28, Finset.mem_filter, Finset.mem_univ, true_and] at hwE hwD ⊢
        exact ⟨fun h => hwD.trans (hwE.symm.trans h), fun h => hwE.trans (hwD.symm.trans h)⟩
      -- Get an isomorphism `φ : x22 H E ≃g x22 H D` via `G|_C ≃g H|_E` and `hcomp`
      obtain ⟨ψ⟩ := hcomp
      have hcardCE : C.card = E.card := by
        apply Finset.card_bij (fun v _ => e v)
        · intro v hv; exact (hmapE v).mp hv
        · intro v1 _ v2 _ h; exact e.injective h
        · intro w hw; exact ⟨e.symm w, (hmapE (e.symm w)).mpr (by simpa using hw), e.apply_symm_apply w⟩
      let eCE : C ≃ E :=
        { toFun := fun ⟨v, hv⟩ => ⟨e v, (hmapE v).mp hv⟩
          invFun := fun ⟨w, hw⟩ => ⟨e.symm w, (hmapE (e.symm w)).mpr (by simpa using hw)⟩
          left_inv := fun ⟨v, _⟩ => Subtype.ext (e.symm_apply_apply v)
          right_inv := fun ⟨w, _⟩ => Subtype.ext (e.apply_symm_apply w) }
      let eC := C.orderIsoOfFin rfl
      let eE := E.orderIsoOfFin rfl
      let eD := D.orderIsoOfFin rfl
      let isoCE : x22 G C ≃g x22 H E :=
        x7 (eC.toEquiv.trans (eCE.trans eE.toEquiv.symm)) fun u v => by
          change H.Adj (eE (eE.symm (eCE (eC u)))).1 (eE (eE.symm (eCE (eC v)))).1 ↔
            G.Adj (eC u).1 (eC v).1
          rw [x23, x23]
          exact e.map_rel_iff
      let isoED : x22 H E ≃g x22 H D := isoCE.symm.trans ψ
      let φ : E ≃ D := eE.toEquiv.symm.trans (isoED.toEquiv.trans eD.toEquiv)
      have hφ_adj : ∀ (a b : E), H.Adj (φ a).1 (φ b).1 ↔ H.Adj a.1 b.1 := by
        intro a b
        have := isoED.map_rel_iff (a := eE.symm a) (b := eE.symm b)
        change H.Adj (eD (isoED (eE.symm a))).1 (eD (isoED (eE.symm b))).1 ↔
          H.Adj (eE (eE.symm a)).1 (eE (eE.symm b)).1 at this
        rwa [x23, x23] at this
      -- Define involution `σ : Fin n ≃ Fin n` swapping `E` and `D` via `φ` and fixing everything else!
      let σfun : Fin n → Fin n := fun w =>
        if hwE : w ∈ E then (φ ⟨w, hwE⟩).1
        else if hwD : w ∈ D then (φ.symm ⟨w, hwD⟩).1
        else w
      have hσinv : Function.Involutive σfun := by
        intro w
        by_cases hwE : w ∈ E
        · have hφD : (φ ⟨w, hwE⟩).1 ∈ D := (φ ⟨w, hwE⟩).2
          have hφnE : (φ ⟨w, hwE⟩).1 ∉ E := Finset.disjoint_right.mp hdisj hφD
          simp only [σfun, dif_pos hwE, dif_neg hφnE, dif_pos hφD]
          simp
        · by_cases hwD : w ∈ D
          · have hφE : (φ.symm ⟨w, hwD⟩).1 ∈ E := (φ.symm ⟨w, hwD⟩).2
            simp only [σfun, dif_neg hwE, dif_pos hwD, dif_pos hφE]
            simp
          · simp only [σfun, dif_neg hwE, dif_neg hwD]
      let σ : Fin n ≃ Fin n := hσinv.toPerm
      refine ⟨x7 σ fun u v => ?_, fun w => ?_⟩
      · change H.Adj (σfun u) (σfun v) ↔ H.Adj u v
        dsimp only [σfun]
        have hEcl := x29 H (e r)
        have hDcl := x29 H s
        by_cases huE : u ∈ E <;> by_cases hvE : v ∈ E
        · rw [dif_pos huE, dif_pos hvE]; exact hφ_adj ⟨u, huE⟩ ⟨v, hvE⟩
        · rw [dif_pos huE, dif_neg hvE]
          have h1 : (φ ⟨u, huE⟩).1 ∈ D := (φ ⟨u, huE⟩).2
          by_cases hvD : v ∈ D
          · rw [dif_pos hvD]
            have h2 : (φ.symm ⟨v, hvD⟩).1 ∈ E := (φ.symm ⟨v, hvD⟩).2
            constructor
            · intro h; exact absurd (hDcl _ h1 _ h) (Finset.disjoint_left.mp hdisj h2)
            · intro h; exact absurd (hEcl u huE v h) hvE
          · rw [dif_neg hvD]
            constructor
            · intro h; exact absurd (hDcl _ h1 _ h) hvD
            · intro h; exact absurd (hEcl u huE v h) hvE
        · rw [dif_neg huE, dif_pos hvE]
          have h2 : (φ ⟨v, hvE⟩).1 ∈ D := (φ ⟨v, hvE⟩).2
          by_cases huD : u ∈ D
          · rw [dif_pos huD]
            have h1 : (φ.symm ⟨u, huD⟩).1 ∈ E := (φ.symm ⟨u, huD⟩).2
            constructor
            · intro h; exact absurd (hEcl _ h1 _ h) (Finset.disjoint_right.mp hdisj h2)
            · intro h; exact absurd (hEcl v hvE u ((H.adj_comm _ _).mp h)) huE
          · rw [dif_neg huD]
            constructor
            · intro h; exact absurd (hDcl _ h2 _ ((H.adj_comm _ _).mp h)) huD
            · intro h; exact absurd (hEcl v hvE u ((H.adj_comm _ _).mp h)) huE
        · rw [dif_neg huE, dif_neg hvE]
          by_cases huD : u ∈ D <;> by_cases hvD : v ∈ D
          · rw [dif_pos huD, dif_pos hvD]
            have := hφ_adj (φ.symm ⟨u, huD⟩) (φ.symm ⟨v, hvD⟩)
            simpa using this.symm
          · rw [dif_pos huD, dif_neg hvD]
            have h1 : (φ.symm ⟨u, huD⟩).1 ∈ E := (φ.symm ⟨u, huD⟩).2
            constructor
            · intro h; exact absurd (hEcl _ h1 _ h) hvE
            · intro h; exact absurd (hDcl u huD v h) hvD
          · rw [dif_neg huD, dif_pos hvD]
            have h2 : (φ.symm ⟨v, hvD⟩).1 ∈ E := (φ.symm ⟨v, hvD⟩).2
            constructor
            · intro h; exact absurd (hEcl _ h2 _ ((H.adj_comm _ _).mp h)) huE
            · intro h; exact absurd (hDcl v hvD u ((H.adj_comm _ _).mp h)) huD
          · rw [dif_neg huD, dif_neg hvD]
      · change w ∈ E ↔ σfun w ∈ D
        dsimp only [σfun]
        by_cases hwE : w ∈ E
        · rw [dif_pos hwE]; simp [hwE, (φ ⟨w, hwE⟩).2]
        · by_cases hwD : w ∈ D
          · rw [dif_neg hwE, dif_pos hwD]
            have hnotD : (φ.symm ⟨w, hwD⟩).1 ∉ D :=
              Finset.disjoint_left.mp hdisj (φ.symm ⟨w, hwD⟩).2
            simp [hwE, hnotD]
          · rw [dif_neg hwE, dif_neg hwD]; simp [hwE, hwD]
  obtain ⟨σ, hσ⟩ := hauto
  let e' : G ≃g H := e.trans σ
  have hmapD : ∀ v, v ∈ C ↔ e' v ∈ D := fun v => (hmapE v).trans (hσ (e v))
  let eCG := Cᶜ.orderIsoOfFin rfl
  let eDH := Dᶜ.orderIsoOfFin rfl
  let eCompl : ↥(Cᶜ) ≃ ↥(Dᶜ) :=
    { toFun := fun ⟨v, hv⟩ => ⟨e' v, Finset.mem_compl.mpr fun h => (Finset.mem_compl.mp hv) ((hmapD v).mpr h)⟩
      invFun := fun ⟨w, hw⟩ => ⟨e'.symm w, Finset.mem_compl.mpr fun h =>
        (Finset.mem_compl.mp hw) (by simpa using (hmapD (e'.symm w)).mp h)⟩
      left_inv := fun ⟨v, _⟩ => Subtype.ext (e'.symm_apply_apply v)
      right_inv := fun ⟨w, _⟩ => Subtype.ext (e'.apply_symm_apply w) }
  refine ⟨x7 (eCG.toEquiv.trans (eCompl.trans eDH.toEquiv.symm)) fun u v => ?_⟩
  change H.Adj (eDH (eDH.symm (eCompl (eCG u)))).1 (eDH (eDH.symm (eCompl (eCG v)))).1 ↔
    G.Adj (eCG u).1 (eCG v).1
  rw [x23, x23]
  exact e'.map_rel_iff

/-- Connected graph classes of size `1 ≤ k ≤ N` satisfying a predicate `P`. -/
private abbrev x43 (N : ℕ) : Type :=
  Σ k : Fin (N + 1), { _q : Quotient (x40 k.1) // 1 ≤ k.1 }

/-- Does the connected component of `v` in `G` have isomorphism class `c : x43 N`? -/
private def x44 {N n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) (c : x43 N) : Prop :=
  ∃ h : (x28 G v).card = c.1.1,
    Quotient.mk (x40 c.1.1)
      ⟨(x22 G (x28 G v)).comap (finCongr h.symm),
       (x5 (x6 _ (finCongr h.symm))).mpr (x31 G v)⟩ = c.2.1

private lemma x45 {N n : ℕ} {G H : SimpleGraph (Fin n)} (e : G ≃g H)
    (v : Fin n) (c : x43 N) :
    x44 G v c ↔ x44 H (e v) c := by
  classical
  have hcomp_iso : ∀ {A B : SimpleGraph (Fin n)} (f : A ≃g B) (u : Fin n),
      x44 A u c → x44 B (f u) c := by
    intro A B f u ⟨hcard, hmk⟩
    let CA := x28 A u
    let CB := x28 B (f u)
    have hmap : ∀ x, x ∈ CA ↔ f x ∈ CB := by
      intro x
      simp only [CA, CB, x28, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨w⟩; exact ⟨w.map f.toHom⟩
      · rintro ⟨w⟩; exact ⟨(w.map f.symm.toHom).copy (f.symm_apply_apply u) (f.symm_apply_apply x)⟩
    have hcard_eq : CA.card = CB.card := by
      apply Finset.card_bij (fun x _ => f x)
      · intro x hx; exact (hmap x).mp hx
      · intro x1 _ x2 _ h; exact f.injective h
      · intro y hy; exact ⟨f.symm y, (hmap (f.symm y)).mpr (by simpa using hy), f.apply_symm_apply y⟩
    refine ⟨hcard_eq.symm.trans hcard, ?_⟩
    rw [← hmk]
    apply Quotient.sound
    let eCA := CA.orderIsoOfFin rfl
    let eCB := CB.orderIsoOfFin rfl
    let eAB : CA ≃ CB :=
      { toFun := fun ⟨x, hx⟩ => ⟨f x, (hmap x).mp hx⟩
        invFun := fun ⟨y, hy⟩ => ⟨f.symm y, (hmap (f.symm y)).mpr (by simpa using hy)⟩
        left_inv := fun ⟨x, _⟩ => Subtype.ext (f.symm_apply_apply x)
        right_inv := fun ⟨y, _⟩ => Subtype.ext (f.apply_symm_apply y) }
    refine ⟨x7 ((finCongr (hcard_eq.symm.trans hcard).symm).trans
        (eCB.toEquiv.trans (eAB.symm.trans (eCA.toEquiv.symm.trans (finCongr hcard.symm).symm)))) fun a b => ?_⟩
    change A.Adj (eCA ((finCongr hcard.symm) ((finCongr hcard.symm).symm (eCA.symm (eAB.symm (eCB ((finCongr (hcard_eq.symm.trans hcard).symm) a))))))).1
        (eCA ((finCongr hcard.symm) ((finCongr hcard.symm).symm (eCA.symm (eAB.symm (eCB ((finCongr (hcard_eq.symm.trans hcard).symm) b))))))).1 ↔
      B.Adj (eCB ((finCongr (hcard_eq.symm.trans hcard).symm) a)).1 (eCB ((finCongr (hcard_eq.symm.trans hcard).symm) b)).1
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, x23, x23]
    exact f.symm.map_rel_iff
  refine ⟨hcomp_iso e v, fun h => ?_⟩
  have := hcomp_iso e.symm (e v) h
  rwa [e.symm_apply_apply] at this

/-- Unlabeled graphs on `Fin n` whose every connected component belongs to `S : Finset (x43 N)`. -/
private noncomputable def x46 {N : ℕ} (S : Finset (x43 N)) (n : ℕ) :
    Finset (Quotient (graphIsoSetoid n)) := by
  classical
  exact Finset.univ.filter (Quotient.lift (fun G => ∀ v : Fin n, ∃ c ∈ S, x44 G v c)
    (by
      intro G H ⟨e⟩
      apply propext
      constructor
      · intro hG w
        obtain ⟨c, hcS, hc⟩ := hG (e.symm w)
        exact ⟨c, hcS, by simpa using (x45 e (e.symm w) c).mp hc⟩
      · intro hH v
        obtain ⟨c, hcS, hc⟩ := hH (e v)
        exact ⟨c, hcS, (x45 e v c).mpr hc⟩))

private noncomputable def x47 {N : ℕ} (S : Finset (x43 N)) : PowerSeries ℤ :=
  PowerSeries.mk fun n => ((x46 S n).card : ℤ)

private lemma x48 {N : ℕ} (n : ℕ) :
    (x46 (∅ : Finset (x43 N)) n).card = if n = 0 then 1 else 0 := by
  classical
  cases n with
  | zero =>
    have huniv : x46 (∅ : Finset (x43 N)) 0 = Finset.univ := by
      ext q
      induction q using Quotient.inductionOn with
      | h G => simp [x46]
    rw [huniv, Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact x36
  | succ n =>
    have hempty : x46 (∅ : Finset (x43 N)) (n + 1) = ∅ := by
      ext q
      induction q using Quotient.inductionOn with
      | h G =>
        simp only [x46, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        intro h
        obtain ⟨c, hc, _⟩ := h 0
        exact hc
    rw [hempty]
    simp

private lemma x49 {N : ℕ} (S : Finset (x43 N)) (c : x43 N)
    (hcS : c ∉ S) (n : ℕ) :
    (x46 (insert c S) n).card =
      (x46 S n).card +
        if c.1.1 ≤ n then (x46 (insert c S) (n - c.1.1)).card else 0 := by
  classical
  let hasC : Quotient (graphIsoSetoid n) → Prop :=
    Quotient.lift (fun G => ∃ v : Fin n, x44 G v c)
      (by
        intro G H ⟨e⟩
        apply propext
        constructor
        · rintro ⟨v, hv⟩; exact ⟨e v, (x45 e v c).mp hv⟩
        · rintro ⟨w, hw⟩; exact ⟨e.symm w, by simpa using (x45 e (e.symm w) c).mpr (by simpa using hw)⟩)
  rw [← Finset.card_filter_add_card_filter_not (s := x46 (insert c S) n) (p := hasC),
    add_comm]
  congr 1
  · -- Graphs with no component in `c` are exactly `x46 S n`
    congr 1
    ext q
    induction q using Quotient.inductionOn with
    | h G =>
      simp only [x46, Finset.mem_filter, Finset.mem_univ, true_and, hasC]
      constructor
      · intro ⟨hall, hno⟩ v
        obtain ⟨c', hc', hcomp⟩ := hall v
        rcases Finset.mem_insert.mp hc' with rfl | hc'S
        · exact absurd ⟨v, hcomp⟩ hno
        · exact ⟨c', hc'S, hcomp⟩
      · intro hall
        refine ⟨fun v => by obtain ⟨c', hc'S, hcomp⟩ := hall v; exact ⟨c', Finset.mem_insert_of_mem hc'S, hcomp⟩, ?_⟩
        rintro ⟨v, hv⟩
        obtain ⟨c', hc'S, hcomp'⟩ := hall v
        -- Uniqueness of component class of `v` gives `c' = c`, contradicting `c ∉ S`!
        obtain ⟨h1, hm1⟩ := hv
        obtain ⟨h2, hm2⟩ := hcomp'
        have hk : c'.1 = c.1 := Fin.ext (h2.symm.trans h1)
        have hc_eq : c' = c := by
          cases c' with
          | mk k' q' =>
            cases c with
            | mk k q =>
              dsimp only at hk h1 h2 hm1 hm2
              subst hk
              refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
              rw [← hm1, ← hm2]
        exact hcS (hc_eq ▸ hc'S)
  · -- Graphs with at least one component isomorphic to `c`
    by_cases hle : c.1.1 ≤ n
    · rw [if_pos hle]
      -- Pick a representative `G_c` for `c`
      obtain ⟨Gc, hGc_conn⟩ := Quotient.exists_rep c.2.1
      have hGc_mk : Quotient.mk (x40 c.1.1) ⟨Gc.1, Gc.2⟩ = c.2.1 := hGc_conn
      -- Map `H ∈ x46 (insert c S) (n - c.1.1)` to `[x8 Gc.1 H]` (transported to `Fin n`)
      have hsum : c.1.1 + (n - c.1.1) = n := by omega
      let eN : Fin n ≃ Fin (c.1.1 + (n - c.1.1)) := finCongr hsum.symm
      let addC : Quotient (graphIsoSetoid (n - c.1.1)) → Quotient (graphIsoSetoid n) :=
        Quotient.lift (fun H => Quotient.mk (graphIsoSetoid n) ((x8 Gc.1 H).comap eN))
          (by
            intro H1 H2 ⟨eH⟩
            apply Quotient.sound
            let τ : Fin n ≃ Fin n :=
              eN.trans <| finSumFinEquiv.symm.trans <|
                (Equiv.sumCongr (Equiv.refl _) eH.toEquiv).trans <| finSumFinEquiv.trans eN.symm
            refine ⟨x7 τ fun u v => ?_⟩
            dsimp only [τ, Equiv.trans_apply]
            simp only [SimpleGraph.comap_adj, Equiv.apply_symm_apply]
            cases hu : finSumFinEquiv.symm (eN u) <;> cases hv : finSumFinEquiv.symm (eN v)
            · simp [x8, hu, hv]
            · simp [x8, hu, hv]
            · simp [x8, hu, hv]
            · simp [x8, hu, hv, eH.map_rel_iff])
      have hG0 : 0 < c.1.1 := c.2.2
      let v0 : Fin c.1.1 := ⟨0, hG0⟩
      -- Helper: for any `H`, in `U = (x8 Gc.1 H).comap eN`, the component of `eN.symm (inl v0)` is `c`
      have hU_inl : ∀ (H : SimpleGraph (Fin (n - c.1.1))) (a : Fin c.1.1),
          x44 ((x8 Gc.1 H).comap eN) (eN.symm (finSumFinEquiv (Sum.inl a))) c := by
        intro H a
        let U := (x8 Gc.1 H).comap eN
        let v := eN.symm (finSumFinEquiv (Sum.inl a))
        have hCV : ∀ x : Fin n, x ∈ x28 U v ↔ ∃ b : Fin c.1.1, eN x = finSumFinEquiv (Sum.inl b) := by
          intro x
          simp only [x28, Finset.mem_filter, Finset.mem_univ, true_and]
          have hreach : U.Reachable v x ↔ (x8 Gc.1 H).Reachable (finSumFinEquiv (Sum.inl a)) (eN x) := by
            constructor
            · rintro ⟨w⟩; exact ⟨(w.map (x6 _ eN).toHom).copy (by dsimp [x6, v]; exact eN.apply_symm_apply _) rfl⟩
            · rintro ⟨w⟩; exact ⟨(w.map (x6 _ eN).symm.toHom).copy rfl (by dsimp [x6]; exact eN.symm_apply_apply _)⟩
          rw [hreach, x16]
          exact ⟨fun ⟨b, hb, _⟩ => ⟨b, hb⟩, fun ⟨b, hb⟩ => ⟨b, hb, Gc.2 a b⟩⟩
        have hcard : (x28 U v).card = c.1.1 := by
          symm
          rw [show c.1.1 = (Finset.univ : Finset (Fin c.1.1)).card by simp]
          apply Finset.card_bij (fun b _ => eN.symm (finSumFinEquiv (Sum.inl b)))
          · intro b _; exact (hCV _).mpr ⟨b, by simp⟩
          · intro b1 _ b2 _ h; exact Sum.inl.inj (finSumFinEquiv.injective (eN.symm.injective h))
          · intro x hx
            obtain ⟨b, hb⟩ := (hCV x).mp hx
            exact ⟨b, Finset.mem_univ _, by rw [← hb, Equiv.symm_apply_apply]⟩
        refine ⟨hcard, ?_⟩
        rw [← hGc_mk]
        apply Quotient.sound
        let eC := (x28 U v).orderIsoOfFin rfl
        let eInl : Fin c.1.1 ≃ x28 U v :=
          Equiv.ofBijective (fun b => ⟨eN.symm (finSumFinEquiv (Sum.inl b)), (hCV _).mpr ⟨b, by simp⟩⟩)
            ⟨fun b1 b2 h => Sum.inl.inj (finSumFinEquiv.injective (eN.symm.injective (congrArg Subtype.val h))),
             fun ⟨x, hx⟩ => by
               obtain ⟨b, hb⟩ := (hCV x).mp hx
               exact ⟨b, Subtype.ext (eN.injective (by dsimp only; rw [eN.apply_symm_apply, hb]))⟩⟩
        refine ⟨x7 ((finCongr hcard.symm).trans (eC.toEquiv.trans eInl.symm)) fun i j => ?_⟩
        change Gc.1.Adj (eInl.symm (eC ((finCongr hcard.symm) i))) (eInl.symm (eC ((finCongr hcard.symm) j))) ↔
          (x8 Gc.1 H).Adj (eN (eC ((finCongr hcard.symm) i)).1) (eN (eC ((finCongr hcard.symm) j)).1)
        have hinv : ∀ k : Fin c.1.1,
            eN (eC (finCongr hcard.symm k)).1 = finSumFinEquiv (Sum.inl (eInl.symm (eC (finCongr hcard.symm k)))) := by
          intro k
          have h1 := congrArg Subtype.val (eInl.apply_symm_apply (eC (finCongr hcard.symm k)))
          change eN.symm (finSumFinEquiv (Sum.inl (eInl.symm (eC (finCongr hcard.symm k))))) =
            (eC (finCongr hcard.symm k)).1 at h1
          rw [← h1, eN.apply_symm_apply]
        rw [hinv i, hinv j, x9]
      have hU_inr : ∀ (H : SimpleGraph (Fin (n - c.1.1))) (b : Fin (n - c.1.1)) (c' : x43 N),
          x44 H b c' →
          x44 ((x8 Gc.1 H).comap eN) (eN.symm (finSumFinEquiv (Sum.inr b))) c' := by
        intro H b c' ⟨hcard, hmk⟩
        let U := (x8 Gc.1 H).comap eN
        let v := eN.symm (finSumFinEquiv (Sum.inr b))
        have hCV : ∀ x : Fin n, x ∈ x28 U v ↔
            ∃ b' : Fin (n - c.1.1), eN x = finSumFinEquiv (Sum.inr b') ∧ b' ∈ x28 H b := by
          intro x
          simp only [x28, Finset.mem_filter, Finset.mem_univ, true_and]
          have hreach : U.Reachable v x ↔ (x8 Gc.1 H).Reachable (finSumFinEquiv (Sum.inr b)) (eN x) := by
            constructor
            · rintro ⟨w⟩; exact ⟨(w.map (x6 _ eN).toHom).copy (by dsimp [x6, v]; exact eN.apply_symm_apply _) rfl⟩
            · rintro ⟨w⟩; exact ⟨(w.map (x6 _ eN).symm.toHom).copy rfl (by dsimp [x6]; exact eN.symm_apply_apply _)⟩
          rw [hreach, x17]
        have hcard_eq : (x28 U v).card = (x28 H b).card := by
          symm
          apply Finset.card_bij (fun b' _ => eN.symm (finSumFinEquiv (Sum.inr b')))
          · intro b' hb'; exact (hCV _).mpr ⟨b', by simp, hb'⟩
          · intro b1 _ b2 _ h; exact Sum.inr.inj (finSumFinEquiv.injective (eN.symm.injective h))
          · intro x hx
            obtain ⟨b', hb', hb'C⟩ := (hCV x).mp hx
            exact ⟨b', hb'C, by rw [← hb', Equiv.symm_apply_apply]⟩
        refine ⟨hcard_eq.trans hcard, ?_⟩
        rw [← hmk]
        apply Quotient.sound
        let eCU := (x28 U v).orderIsoOfFin rfl
        let eCH := (x28 H b).orderIsoOfFin rfl
        let eB : x28 H b ≃ x28 U v :=
          { toFun := fun ⟨b', hb'⟩ => ⟨eN.symm (finSumFinEquiv (Sum.inr b')), (hCV _).mpr ⟨b', by simp, hb'⟩⟩
            invFun := fun ⟨x, hx⟩ =>
              ⟨(Classical.choose ((hCV x).mp hx)), (Classical.choose_spec ((hCV x).mp hx)).2⟩
            left_inv := fun ⟨b', hb'⟩ => Subtype.ext (by
              have hspec := (Classical.choose_spec ((hCV (eN.symm (finSumFinEquiv (Sum.inr b')))).mp
                ((hCV _).mpr ⟨b', by simp, hb'⟩))).1
              simp only [Equiv.apply_symm_apply] at hspec
              exact Sum.inr.inj (finSumFinEquiv.injective hspec.symm))
            right_inv := fun ⟨x, hx⟩ => Subtype.ext (by
              have hspec := (Classical.choose_spec ((hCV x).mp hx)).1
              exact eN.injective (by rw [eN.apply_symm_apply, ← hspec])) }
        refine ⟨x7 ((finCongr (hcard_eq.trans hcard).symm).trans
            (eCU.toEquiv.trans (eB.symm.trans (eCH.toEquiv.symm.trans (finCongr hcard.symm).symm)))) fun i j => ?_⟩
        change H.Adj (eCH ((finCongr hcard.symm) ((finCongr hcard.symm).symm (eCH.symm (eB.symm (eCU ((finCongr (hcard_eq.trans hcard).symm) i))))))).1
            (eCH ((finCongr hcard.symm) ((finCongr hcard.symm).symm (eCH.symm (eB.symm (eCU ((finCongr (hcard_eq.trans hcard).symm) j))))))).1 ↔
          (x8 Gc.1 H).Adj (eN (eCU ((finCongr (hcard_eq.trans hcard).symm) i)).1)
            (eN (eCU ((finCongr (hcard_eq.trans hcard).symm) j)).1)
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, x23, x23]
        have hinv2 : ∀ k : Fin c'.1.1,
            eN (eCU (finCongr (hcard_eq.trans hcard).symm k)).1 =
              finSumFinEquiv (Sum.inr (eB.symm (eCU (finCongr (hcard_eq.trans hcard).symm k))).1) := by
          intro k
          have h1 := congrArg Subtype.val (eB.apply_symm_apply (eCU (finCongr (hcard_eq.trans hcard).symm k)))
          change eN.symm (finSumFinEquiv (Sum.inr (eB.symm (eCU (finCongr (hcard_eq.trans hcard).symm k))).1)) =
            (eCU (finCongr (hcard_eq.trans hcard).symm k)).1 at h1
          rw [← h1, eN.apply_symm_apply]
        rw [hinv2 i, hinv2 j, x10]
      symm
      apply Finset.card_bij (fun q _ => addC q)
      · -- Maps into `filter hasC (x46 (insert c S) n)`
        intro q hq
        induction q using Quotient.inductionOn with
        | h H =>
          simp only [x46, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
          refine ⟨fun x => ?_, ⟨eN.symm (finSumFinEquiv (Sum.inl v0)), hU_inl H v0⟩⟩
          cases hx : finSumFinEquiv.symm (eN x) with
          | inl a =>
            have hx_eq : x = eN.symm (finSumFinEquiv (Sum.inl a)) := by
              rw [← hx, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
            rw [hx_eq]
            exact ⟨c, Finset.mem_insert_self c S, hU_inl H a⟩
          | inr b =>
            have hx_eq : x = eN.symm (finSumFinEquiv (Sum.inr b)) := by
              rw [← hx, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
            rw [hx_eq]
            obtain ⟨c', hc', hcomp⟩ := hq b
            exact ⟨c', hc', hU_inr H b c' hcomp⟩
      · -- Injectivity via `x42`!
        intro q1 _ q2 _ heq
        induction q1 using Quotient.inductionOn with
        | h H1 =>
          induction q2 using Quotient.inductionOn with
          | h H2 =>
            obtain ⟨eU⟩ := Quotient.exact heq
            let U1 := (x8 Gc.1 H1).comap eN
            let U2 := (x8 Gc.1 H2).comap eN
            let r0 := eN.symm (finSumFinEquiv (Sum.inl v0))
            have hc1 := hU_inl H1 v0
            have hc2 := hU_inl H2 v0
            obtain ⟨hcard1, hmk1⟩ := hc1
            obtain ⟨hcard2, hmk2⟩ := hc2
            have hiso_c : Nonempty (x22 U1 (x28 U1 r0) ≃g x22 U2 (x28 U2 r0)) := by
              obtain ⟨iso1⟩ := Quotient.exact (hmk1.trans hmk2.symm)
              exact ⟨((x6 _ (finCongr hcard1.symm)).symm.trans iso1).trans (x6 _ (finCongr hcard2.symm))⟩
            obtain ⟨isoCompl⟩ := x42 eU hiso_c
            -- Each `x22 U_i (x28 U_i r0)ᶜ` is isomorphic to `H_i`!
            have hisoH : ∀ (H : SimpleGraph (Fin (n - c.1.1))),
                Nonempty (x22 ((x8 Gc.1 H).comap eN) (x28 ((x8 Gc.1 H).comap eN) r0)ᶜ ≃g H) := by
              intro H
              let U := (x8 Gc.1 H).comap eN
              have hDU : ∀ x : Fin n, x ∈ (x28 U r0)ᶜ ↔ ∃ b : Fin (n - c.1.1), eN x = finSumFinEquiv (Sum.inr b) := by
                intro x
                rw [Finset.mem_compl]
                have hCU : x ∈ x28 U r0 ↔ ∃ a : Fin c.1.1, eN x = finSumFinEquiv (Sum.inl a) := by
                  simp only [x28, Finset.mem_filter, Finset.mem_univ, true_and]
                  have hreach : U.Reachable r0 x ↔ (x8 Gc.1 H).Reachable (finSumFinEquiv (Sum.inl v0)) (eN x) := by
                    constructor
                    · rintro ⟨w⟩; exact ⟨(w.map (x6 _ eN).toHom).copy (by dsimp [x6, r0]; exact eN.apply_symm_apply _) rfl⟩
                    · rintro ⟨w⟩; exact ⟨(w.map (x6 _ eN).symm.toHom).copy rfl (by dsimp [x6]; exact eN.symm_apply_apply _)⟩
                  rw [hreach, x16]
                  exact ⟨fun ⟨a, ha, _⟩ => ⟨a, ha⟩, fun ⟨a, ha⟩ => ⟨a, ha, Gc.2 v0 a⟩⟩
                rw [hCU]
                cases hx : finSumFinEquiv.symm (eN x) with
                | inl a =>
                  have hx_eq : eN x = finSumFinEquiv (Sum.inl a) := by rw [← hx, Equiv.apply_symm_apply]
                  simp only [hx_eq]
                  constructor
                  · intro h; exfalso; exact h ⟨a, rfl⟩
                  · rintro ⟨b, hb⟩; exact absurd (finSumFinEquiv.injective hb) (by simp)
                | inr b =>
                  have hx_eq : eN x = finSumFinEquiv (Sum.inr b) := by rw [← hx, Equiv.apply_symm_apply]
                  simp only [hx_eq]
                  constructor
                  · intro _; exact ⟨b, rfl⟩
                  · rintro _ ⟨a, ha⟩; exact absurd (finSumFinEquiv.injective ha) (by simp)
              let eD := (x28 U r0)ᶜ.orderIsoOfFin rfl
              let eInr : Fin (n - c.1.1) ≃ ↥((x28 U r0)ᶜ) :=
                Equiv.ofBijective (fun b => ⟨eN.symm (finSumFinEquiv (Sum.inr b)), (hDU _).mpr ⟨b, by simp⟩⟩)
                  ⟨fun b1 b2 h => Sum.inr.inj (finSumFinEquiv.injective (eN.symm.injective (congrArg Subtype.val h))),
                   fun ⟨x, hx⟩ => by
                     obtain ⟨b, hb⟩ := (hDU x).mp hx
                     exact ⟨b, Subtype.ext (eN.injective (by dsimp only; rw [eN.apply_symm_apply, hb]))⟩⟩
              refine ⟨x7 (eD.toEquiv.trans eInr.symm) fun i j => ?_⟩
              change H.Adj (eInr.symm (eD i)) (eInr.symm (eD j)) ↔
                (x8 Gc.1 H).Adj (eN (eD i).1) (eN (eD j).1)
              have hinv : ∀ k, eN (eD k).1 = finSumFinEquiv (Sum.inr (eInr.symm (eD k))) := by
                intro k
                have h1 := congrArg Subtype.val (eInr.apply_symm_apply (eD k))
                change eN.symm (finSumFinEquiv (Sum.inr (eInr.symm (eD k)))) = (eD k).1 at h1
                rw [← h1, eN.apply_symm_apply]
              rw [hinv i, hinv j, x10]
            obtain ⟨i1⟩ := hisoH H1
            obtain ⟨i2⟩ := hisoH H2
            exact Quotient.sound ⟨(i1.symm.trans isoCompl).trans i2⟩
      · -- Surjectivity: decompose `G` along a component `C = x28 G v` isomorphic to `c`!
        intro q hq
        induction q using Quotient.inductionOn with
        | h G =>
          simp only [x46, Finset.mem_filter, Finset.mem_univ, true_and, hasC] at hq
          obtain ⟨hall, ⟨v, hcardC, hmkC⟩⟩ := hq
          let C := x28 G v
          have hcardD : Cᶜ.card = n - c.1.1 := by
            rw [Finset.card_compl, Fintype.card_fin, hcardC]
          let eD : Fin (n - c.1.1) ≃ Fin Cᶜ.card := finCongr hcardD.symm
          let H : SimpleGraph (Fin (n - c.1.1)) := (x22 G Cᶜ).comap eD
          refine ⟨Quotient.mk (graphIsoSetoid (n - c.1.1)) H, ?_, ?_⟩
          · -- Show every component of `H` belongs to `insert c S`
            simp only [x46, Finset.mem_filter, Finset.mem_univ, true_and]
            intro b
            let w : Fin n := (Cᶜ.orderIsoOfFin rfl (eD b)).1
            obtain ⟨c', hc', hcard', hmk'⟩ := hall w
            refine ⟨c', hc', ?_⟩
            -- `x28 H b` is isomorphic to `x28 G w` (since `Cᶜ` is `Adj`-closed!)
            have hDcl := x26 G C (x29 G v)
            have hwD : w ∈ Cᶜ := (Cᶜ.orderIsoOfFin rfl (eD b)).2
            have hmap : ∀ x : Fin (n - c.1.1), x ∈ x28 H b ↔
                (Cᶜ.orderIsoOfFin rfl (eD x)).1 ∈ x28 G w := by
              intro x
              simp only [x28, Finset.mem_filter, Finset.mem_univ, true_and]
              have h1 : H.Reachable b x ↔ (x22 G Cᶜ).Reachable (eD b) (eD x) := by
                constructor
                · rintro ⟨p⟩; exact ⟨p.map (x6 _ eD).toHom⟩
                · rintro ⟨p⟩; exact ⟨(p.map (x6 _ eD).symm.toHom).copy
                    (by dsimp [x6]; exact eD.symm_apply_apply _)
                    (by dsimp [x6]; exact eD.symm_apply_apply _)⟩
              rw [h1, x27 G Cᶜ hDcl]
            have hcard_eq : (x28 H b).card = (x28 G w).card := by
              apply Finset.card_bij (fun x _ => (Cᶜ.orderIsoOfFin rfl (eD x)).1)
              · intro x hx; exact (hmap x).mp hx
              · intro x1 _ x2 _ h; exact eD.injective ((Cᶜ.orderIsoOfFin rfl).injective (Subtype.ext h))
              · intro y hy
                have hyD : y ∈ Cᶜ := by
                  have hwy : G.Reachable w y := (Finset.mem_filter.mp hy).2
                  obtain ⟨p⟩ := hwy
                  suffices ∀ {a z : Fin n} (p : G.Walk a z), a ∈ Cᶜ → z ∈ Cᶜ from this p hwD
                  intro a z p
                  induction p with
                  | nil => exact id
                  | @cons a1 a2 a3 ha _ ih => intro haD; exact ih (hDcl a1 haD a2 ha)
                let x := eD.symm ((Cᶜ.orderIsoOfFin rfl).symm ⟨y, hyD⟩)
                have hx_val : (Cᶜ.orderIsoOfFin rfl (eD x)).1 = y := by
                  dsimp only [x]; rw [eD.apply_symm_apply, x23]
                refine ⟨x, (hmap x).mpr (by rwa [hx_val]), hx_val⟩
            refine ⟨hcard_eq.trans hcard', ?_⟩
            rw [← hmk']
            apply Quotient.sound
            let eCH := (x28 H b).orderIsoOfFin rfl
            let eCG := (x28 G w).orderIsoOfFin rfl
            let eHG : x28 H b ≃ x28 G w :=
              Equiv.ofBijective (fun ⟨x, hx⟩ => ⟨(Cᶜ.orderIsoOfFin rfl (eD x)).1, (hmap x).mp hx⟩)
                ⟨fun ⟨x1, _⟩ ⟨x2, _⟩ h => by
                   dsimp only at h
                   have hv : (Cᶜ.orderIsoOfFin rfl (eD x1)).1 = (Cᶜ.orderIsoOfFin rfl (eD x2)).1 :=
                     congrArg (Subtype.val : ↥(x28 G w) → Fin n) h
                   exact Subtype.ext (eD.injective ((Cᶜ.orderIsoOfFin rfl).injective (Subtype.ext hv))),
                 fun ⟨y, hy⟩ => by
                   have hyD : y ∈ Cᶜ := by
                     have hwy : G.Reachable w y := (Finset.mem_filter.mp hy).2
                     obtain ⟨p⟩ := hwy
                     suffices ∀ {a z : Fin n} (p : G.Walk a z), a ∈ Cᶜ → z ∈ Cᶜ from this p hwD
                     intro a z p
                     induction p with
                     | nil => exact id
                     | @cons a1 a2 a3 ha _ ih => intro haD; exact ih (hDcl a1 haD a2 ha)
                   let x := eD.symm ((Cᶜ.orderIsoOfFin rfl).symm ⟨y, hyD⟩)
                   have hx_val : (Cᶜ.orderIsoOfFin rfl (eD x)).1 = y := by
                     dsimp only [x]; rw [eD.apply_symm_apply, x23]
                   exact ⟨⟨x, (hmap x).mpr (by rwa [hx_val])⟩, Subtype.ext hx_val⟩⟩
            refine ⟨x7 ((finCongr (hcard_eq.trans hcard').symm).trans
                (eCH.toEquiv.trans (eHG.trans (eCG.toEquiv.symm.trans (finCongr hcard'.symm).symm)))) fun i j => ?_⟩
            change G.Adj (eCG ((finCongr hcard'.symm) ((finCongr hcard'.symm).symm (eCG.symm (eHG (eCH ((finCongr (hcard_eq.trans hcard').symm) i))))))).1
                (eCG ((finCongr hcard'.symm) ((finCongr hcard'.symm).symm (eCG.symm (eHG (eCH ((finCongr (hcard_eq.trans hcard').symm) j))))))).1 ↔
              G.Adj (Cᶜ.orderIsoOfFin rfl (eD (eCH ((finCongr (hcard_eq.trans hcard').symm) i)).1)).1
                (Cᶜ.orderIsoOfFin rfl (eD (eCH ((finCongr (hcard_eq.trans hcard').symm) j)).1)).1
            rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, x23, x23]
            rfl
          · -- Show `addC [H] = [G]` via `x32`!
            apply Quotient.sound
            obtain ⟨isoGc⟩ := Quotient.exact (hGc_mk.trans hmkC.symm)
            have hiso1 : Gc.1 ≃g x22 G C :=
              isoGc.trans (x6 (x22 G C) (finCongr hcardC.symm))
            have hiso2 : H ≃g x22 G Cᶜ := x6 (x22 G Cᶜ) eD
            let isoDisj : x8 Gc.1 H ≃g x8 (x22 G C) (x22 G Cᶜ) :=
              x7 (finSumFinEquiv.symm.trans ((Equiv.sumCongr hiso1.toEquiv hiso2.toEquiv).trans finSumFinEquiv)) fun u v => by
                dsimp only [Equiv.trans_apply]
                cases hu : finSumFinEquiv.symm u <;> cases hv : finSumFinEquiv.symm v
                · simp [x8, hu, hv, hiso1.map_rel_iff]
                · simp [x8, hu, hv]
                · simp [x8, hu, hv]
                · simp [x8, hu, hv, hiso2.map_rel_iff]
            exact ⟨((x6 _ eN).trans isoDisj).trans (x32 G C (x29 G v)).symm⟩
    · rw [if_neg hle, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro q _ hhas
      induction q using Quotient.inductionOn with
      | h G =>
        obtain ⟨v, hcardC, _⟩ := hhas
        have hle' : (x28 G v).card ≤ n := by simpa using Finset.card_le_univ (x28 G v)
        omega

/-- General Euler transform identity: for ANY finite set `S` of connected graph classes of size `1..N`,
`(∏ c ∈ S, (1 - X^(size c))) * x47 S = 1`. -/
private lemma x50 {N : ℕ} (S : Finset (x43 N)) :
    (∏ c ∈ S, ((1 : PowerSeries ℤ) - PowerSeries.X ^ c.1.1)) * x47 S = 1 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    ext n
    simp [x47, x48, PowerSeries.coeff_one]
  | @insert c S hcS ih =>
    rw [Finset.prod_insert hcS, mul_assoc, mul_left_comm]
    have hstep : ((1 : PowerSeries ℤ) - PowerSeries.X ^ c.1.1) * x47 (insert c S) = x47 S := by
      ext n
      rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul']
      simp only [x47, PowerSeries.coeff_mk]
      have hcard := x49 S c hcS n
      split_ifs with hle
      · rw [if_pos hle] at hcard; omega
      · rw [if_neg hle] at hcard; omega
    rw [hstep, ih]

private lemma x51 (N n : ℕ) (hn : n ≤ N) :
    PowerSeries.coeff n
      ((∏ k ∈ Finset.Icc 1 N,
          ((1 : PowerSeries ℤ) - PowerSeries.X ^ k) ^ (Nat.card (Quotient (x40 k)))) *
        gfA000088) = PowerSeries.coeff n (1 : PowerSeries ℤ) := by
  let S : Finset (x43 N) := Finset.univ
  have hprod_eq :
      (∏ c ∈ S, ((1 : PowerSeries ℤ) - PowerSeries.X ^ c.1.1)) =
      ∏ k ∈ Finset.Icc 1 N,
        ((1 : PowerSeries ℤ) - PowerSeries.X ^ k) ^ (Nat.card (Quotient (x40 k))) := by
    have hmaps : ∀ c ∈ S, c.1.1 ∈ Finset.Icc 1 N := by
      intro c _
      exact Finset.mem_Icc.mpr ⟨c.2.2, by omega⟩
    rw [← Finset.prod_fiberwise_of_maps_to hmaps]
    apply Finset.prod_congr rfl
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkN : k ≤ N := (Finset.mem_Icc.mp hk).2
    have hconst : ∀ c ∈ S.filter (fun c => c.1.1 = k),
        ((1 : PowerSeries ℤ) - PowerSeries.X ^ c.1.1) = (1 : PowerSeries ℤ) - PowerSeries.X ^ k := by
      intro c hc; rw [(Finset.mem_filter.mp hc).2]
    rw [Finset.prod_congr rfl hconst, Finset.prod_const]
    congr 1
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    apply Finset.card_bij (fun (c : x43 N) (hc : c ∈ S.filter (fun c => c.1.1 = k)) =>
      ((Finset.mem_filter.mp hc).2 ▸ c.2.1 : Quotient (x40 k)))
    · intro _ _; exact Finset.mem_univ _
    · intro c1 hc1 c2 hc2 heq
      have h1 : c1.1.1 = k := (Finset.mem_filter.mp hc1).2
      have h2 : c2.1.1 = k := (Finset.mem_filter.mp hc2).2
      cases c1 with
      | mk k1 q1 =>
        cases c2 with
        | mk k2 q2 =>
          dsimp only at h1 h2 heq
          have hk12 : k1 = k2 := Fin.ext (h1.trans h2.symm)
          subst hk12
          refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
          subst h1
          exact heq
    · intro q _
      refine ⟨⟨⟨k, by omega⟩, ⟨q, hk1⟩⟩, ?_, rfl⟩
      simp [S]
  have hgf_eq : ∀ m ≤ N, PowerSeries.coeff m (x47 S) = PowerSeries.coeff m gfA000088 := by
    intro m hm
    simp only [x47, gfA000088, PowerSeries.coeff_mk]
    congr 1
    have huniv : x46 S m = Finset.univ := by
      ext q
      induction q using Quotient.inductionOn with
      | h G =>
        simp only [x46, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        intro v
        let C := x28 G v
        have hpos : 1 ≤ C.card := Finset.card_pos.mpr ⟨v, x30 G v⟩
        have hle : C.card ≤ N := le_trans (by simpa using Finset.card_le_univ C) hm
        refine ⟨⟨⟨C.card, by omega⟩,
          ⟨Quotient.mk (x40 C.card)
            ⟨x22 G C, x31 G v⟩, hpos⟩⟩, Finset.mem_univ _, rfl, ?_⟩
        simp [finCongr, C]
    rw [huniv, Finset.card_univ, ← Nat.card_eq_fintype_card]
    rfl
  have hmul := congrArg (PowerSeries.coeff n) (x50 S)
  rw [hprod_eq] at hmul
  rw [← hmul, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => PowerSeries.coeff i (∏ k ∈ Finset.Icc 1 N, ((1 : PowerSeries ℤ) - PowerSeries.X ^ k) ^
          Nat.card (Quotient (x40 k))) * PowerSeries.coeff j gfA000088),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => PowerSeries.coeff i (∏ k ∈ Finset.Icc 1 N, ((1 : PowerSeries ℤ) - PowerSeries.X ^ k) ^
          Nat.card (Quotient (x40 k))) * PowerSeries.coeff j (x47 S))]
  apply Finset.sum_congr rfl
  intro i hi
  have hile : i ≤ n := by simp only [Finset.mem_range] at hi; omega
  rw [hgf_eq (n - i) (by omega)]

private lemma x52 (N n : ℕ) (hn : n ≤ N) :
    PowerSeries.coeff n
      ((∏ k ∈ Finset.Icc 1 N,
          ((1 : PowerSeries ℤ) - PowerSeries.X ^ k) ^ (Nat.card (Quotient (x41 k)))) *
        (1 + gfA002854)) = PowerSeries.coeff n (1 : PowerSeries ℤ) := by
  let isEulClass : x43 N → Prop := fun c =>
    Quotient.lift (s := x40 c.1.1) (fun G => IsEulerian G.1)
      (fun _ _ ⟨e⟩ => propext (x4 e)) c.2.1
  let S : Finset (x43 N) := Finset.univ.filter isEulClass
  have hprod_eq :
      (∏ c ∈ S, ((1 : PowerSeries ℤ) - PowerSeries.X ^ c.1.1)) =
      ∏ k ∈ Finset.Icc 1 N,
        ((1 : PowerSeries ℤ) - PowerSeries.X ^ k) ^ (Nat.card (Quotient (x41 k))) := by
    have hmaps : ∀ c ∈ S, c.1.1 ∈ Finset.Icc 1 N := fun c _ =>
      Finset.mem_Icc.mpr ⟨c.2.2, by omega⟩
    rw [← Finset.prod_fiberwise_of_maps_to hmaps]
    apply Finset.prod_congr rfl
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkN : k ≤ N := (Finset.mem_Icc.mp hk).2
    have hconst : ∀ c ∈ S.filter (fun c => c.1.1 = k),
        ((1 : PowerSeries ℤ) - PowerSeries.X ^ c.1.1) = (1 : PowerSeries ℤ) - PowerSeries.X ^ k :=
      fun c hc => by rw [(Finset.mem_filter.mp hc).2]
    rw [Finset.prod_congr rfl hconst, Finset.prod_const]
    congr 1
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    symm
    apply Finset.card_bij (fun q _ =>
      (⟨⟨k, by omega⟩,
       ⟨Quotient.liftOn q (fun G => Quotient.mk (x40 k) ⟨G.1, G.2.1⟩)
          (fun _ _ h => Quotient.sound h), hk1⟩⟩ : x43 N))
    · intro q _
      induction q using Quotient.inductionOn with
      | h G =>
        rw [Finset.mem_filter, Finset.mem_filter]
        exact ⟨⟨Finset.mem_univ _, G.2.2⟩, rfl⟩
    · intro q1 _ q2 _ heq
      induction q1 using Quotient.inductionOn with
      | h G1 =>
        induction q2 using Quotient.inductionOn with
        | h G2 =>
          have hq : Quotient.mk (x40 k) ⟨G1.1, G1.2.1⟩ =
              Quotient.mk (x40 k) ⟨G2.1, G2.2.1⟩ := by
            have h2 := eq_of_heq (Sigma.mk.inj heq).2
            exact congrArg Subtype.val h2
          have hiso : Nonempty (G1.1 ≃g G2.1) := Quotient.exact hq
          exact Quotient.sound hiso
    · intro c hc
      rw [Finset.mem_filter, Finset.mem_filter] at hc
      obtain ⟨⟨_, heul⟩, hk_eq⟩ := hc
      rcases c with ⟨⟨kc, hkc⟩, ⟨qval, hqpos⟩⟩
      dsimp only at heul hk_eq
      subst hk_eq
      induction qval using Quotient.inductionOn with
      | h G =>
        refine ⟨Quotient.mk (x41 kc) ⟨G.1, G.2, heul⟩, Finset.mem_univ _, rfl⟩
  have hgf_eq : ∀ m ≤ N, PowerSeries.coeff m (x47 S) = PowerSeries.coeff m (1 + gfA002854) := by
    intro m hm
    have hcoeff1 : PowerSeries.coeff m (1 + gfA002854) = (A002854 m : ℤ) := by
      rw [map_add, PowerSeries.coeff_one, gfA002854, PowerSeries.coeff_mk]
      cases m with
      | zero => simp [x37]
      | succ m => simp
    rw [hcoeff1]
    simp only [x47, PowerSeries.coeff_mk]
    congr 1
    rw [A002854, Nat.card_eq_fintype_card, ← Finset.card_univ]
    symm
    apply Finset.card_bij (fun q _ =>
      Quotient.liftOn q (fun G => Quotient.mk (graphIsoSetoid m) G.1) (fun _ _ h => Quotient.sound h))
    · intro q _
      induction q using Quotient.inductionOn with
      | h G =>
        simp only [x46, Finset.mem_filter, Finset.mem_univ, true_and]
        intro v
        let C := x28 G.1 v
        have hpos : 1 ≤ C.card := Finset.card_pos.mpr ⟨v, x30 G.1 v⟩
        have hle : C.card ≤ N := le_trans (by simpa using Finset.card_le_univ C) hm
        refine ⟨⟨⟨C.card, by omega⟩,
          ⟨Quotient.mk (x40 C.card) ⟨x22 G.1 C, x31 G.1 v⟩, hpos⟩⟩,
          ?_, rfl, by simp [finCongr, C]⟩
        dsimp only [S]
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, x25 G.1 C (x29 G.1 v) G.2⟩
    · intro q1 _ q2 _ heq
      induction q1 using Quotient.inductionOn with
      | h G1 =>
        induction q2 using Quotient.inductionOn with
        | h G2 =>
          have hiso : Nonempty (G1.1 ≃g G2.1) := Quotient.exact heq
          exact Quotient.sound hiso
    · intro q hq
      induction q using Quotient.inductionOn with
      | h G =>
        simp only [x46, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        have hGeul : IsEulerian G := by
          intro v
          obtain ⟨c, hcS, hcardC, hmkC⟩ := hq v
          have heulC : isEulClass c := (Finset.mem_filter.mp hcS).2
          dsimp only [isEulClass] at heulC
          rw [← hmkC] at heulC
          have h1 : IsEulerian (x22 G (x28 G v)) :=
            (x4 (x6 _ (finCongr hcardC.symm))).mp heulC
          have h2 := h1 ((x28 G v).orderIsoOfFin rfl |>.symm ⟨v, x30 G v⟩)
          rw [x24 G (x28 G v) (x29 G v),
            x23] at h2
          exact h2
        exact ⟨Quotient.mk (eulerIsoSetoid m) ⟨G, hGeul⟩, Finset.mem_univ _, rfl⟩
  have hmul := congrArg (PowerSeries.coeff n) (x50 S)
  rw [hprod_eq] at hmul
  rw [← hmul, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => PowerSeries.coeff i (∏ k ∈ Finset.Icc 1 N, ((1 : PowerSeries ℤ) - PowerSeries.X ^ k) ^
          Nat.card (Quotient (x41 k))) * PowerSeries.coeff j (1 + gfA002854)),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => PowerSeries.coeff i (∏ k ∈ Finset.Icc 1 N, ((1 : PowerSeries ℤ) - PowerSeries.X ^ k) ^
          Nat.card (Quotient (x41 k))) * PowerSeries.coeff j (x47 S))]
  apply Finset.sum_congr rfl
  intro i hi
  have hile : i ≤ n := by simp only [Finset.mem_range] at hi; omega
  rw [hgf_eq (n - i) (by omega)]

private lemma x53 (k : ℕ) :
    Nat.card (Quotient (x40 k)) =
      Nat.card (Quotient (x41 k)) + A158007 k := by
  unfold A158007
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  let isEulQ : Quotient (x40 k) → Prop :=
    Quotient.lift (s := x40 k) (fun G => IsEulerian G.1)
      (fun _ _ ⟨e⟩ => propext (x4 e))
  have h1 : Fintype.card (Quotient (x41 k)) =
      Fintype.card { q : Quotient (x40 k) // isEulQ q } := by
    apply Fintype.card_congr
    refine {
      toFun := Quotient.lift (fun G => ⟨Quotient.mk (x40 k) ⟨G.1, G.2.1⟩, G.2.2⟩)
        (fun _ _ h => Subtype.ext (Quotient.sound h))
      invFun := fun ⟨q, hq⟩ =>
        let G := Classical.choose (Quotient.exists_rep q)
        have hG : Quotient.mk (x40 k) G = q :=
          Classical.choose_spec (Quotient.exists_rep q)
        Quotient.mk (x41 k) ⟨G.1, G.2, by rwa [← hG] at hq⟩
      left_inv := fun q => Quotient.inductionOn q fun G => by
        apply Quotient.sound
        have hiso : Nonempty ((Classical.choose (Quotient.exists_rep
            (Quotient.mk (x40 k) ⟨G.1, G.2.1⟩))).1 ≃g G.1) :=
          Quotient.exact (Classical.choose_spec (Quotient.exists_rep
            (Quotient.mk (x40 k) ⟨G.1, G.2.1⟩)))
        exact hiso
      right_inv := fun ⟨q, hq⟩ => Subtype.ext (Classical.choose_spec (Quotient.exists_rep q))
    }
  have h2 : Fintype.card (Quotient (connNonEulerIsoSetoid k)) =
      Fintype.card { q : Quotient (x40 k) // ¬ isEulQ q } := by
    apply Fintype.card_congr
    refine {
      toFun := Quotient.lift (fun G => ⟨Quotient.mk (x40 k) ⟨G.1, G.2.1⟩, G.2.2⟩)
        (fun _ _ h => Subtype.ext (Quotient.sound h))
      invFun := fun ⟨q, hq⟩ =>
        let G := Classical.choose (Quotient.exists_rep q)
        have hG : Quotient.mk (x40 k) G = q :=
          Classical.choose_spec (Quotient.exists_rep q)
        Quotient.mk (connNonEulerIsoSetoid k) ⟨G.1, G.2, by rwa [← hG] at hq⟩
      left_inv := fun q => Quotient.inductionOn q fun G => by
        apply Quotient.sound
        have hiso : Nonempty ((Classical.choose (Quotient.exists_rep
            (Quotient.mk (x40 k) ⟨G.1, G.2.1⟩))).1 ≃g G.1) :=
          Quotient.exact (Classical.choose_spec (Quotient.exists_rep
            (Quotient.mk (x40 k) ⟨G.1, G.2.1⟩)))
        exact hiso
      right_inv := fun ⟨q, hq⟩ => Subtype.ext (Classical.choose_spec (Quotient.exists_rep q))
    }
  rw [h1, h2]
  have hcompl := Fintype.card_subtype_compl (p := isEulQ)
  have hle := Fintype.card_subtype_le (p := isEulQ)
  omega

private lemma claim_three_euler_transform (N n : ℕ) (hn : n ≤ N) :
    PowerSeries.coeff n
      ((∏ k ∈ Finset.Icc 1 N,
          ((1 - PowerSeries.X ^ k : PowerSeries ℤ) ^ A158007 k)) *
        gfA007126Shift) =
    PowerSeries.coeff n (1 : PowerSeries ℤ) := by
  let P_all : PowerSeries ℤ := ∏ k ∈ Finset.Icc 1 N,
    ((1 - PowerSeries.X ^ k : PowerSeries ℤ) ^ Nat.card (Quotient (x40 k)))
  let P_eul : PowerSeries ℤ := ∏ k ∈ Finset.Icc 1 N,
    ((1 - PowerSeries.X ^ k : PowerSeries ℤ) ^ Nat.card (Quotient (x41 k)))
  let P_non : PowerSeries ℤ := ∏ k ∈ Finset.Icc 1 N,
    ((1 - PowerSeries.X ^ k : PowerSeries ℤ) ^ A158007 k)
  have hP_split : P_all = P_eul * P_non := by
    dsimp only [P_all, P_eul, P_non]
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro k _
    rw [← pow_add, x53 k]
  -- Multiply `x39 : (1 + gfA002854) * gfA007126Shift = gfA000088` by `P_all`
  have hprod_eq : (P_eul * (1 + gfA002854)) * (P_non * gfA007126Shift) = P_all * gfA000088 := by
    rw [hP_split, ← x39]
    ring
  have hLHS : PowerSeries.coeff n ((P_eul * (1 + gfA002854)) * (P_non * gfA007126Shift)) =
      PowerSeries.coeff n (P_non * gfA007126Shift) := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => PowerSeries.coeff i (P_eul * (1 + gfA002854)) * PowerSeries.coeff j (P_non * gfA007126Shift))]
    rw [Finset.sum_range_succ']
    have h0 : PowerSeries.coeff 0 (P_eul * (1 + gfA002854)) = 1 := by
      simpa [P_eul] using x52 N 0 (Nat.zero_le N)
    have hrest :
        ∑ i ∈ Finset.range n,
          PowerSeries.coeff (i + 1) (P_eul * (1 + gfA002854)) *
            PowerSeries.coeff (n - (i + 1)) (P_non * gfA007126Shift) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hile : i + 1 ≤ N := by simp only [Finset.mem_range] at hi; omega
      have hz := x52 N (i + 1) hile
      simp only [PowerSeries.coeff_one, show i + 1 ≠ 0 by omega, ↓reduceIte] at hz
      rw [hz, zero_mul]
    rw [hrest, zero_add, h0, one_mul, Nat.sub_zero]
  rw [← hLHS, hprod_eq]
  exact x51 N n hn

end OMA.P_oeis_a007126

open OMA.S_oeis_a007126 OMA.P_oeis_a007126 in
theorem OMA.solution : type_of% @OMA.S_oeis_a007126.main :=
  ⟨claim_one_base, claim_one_rec, claim_two_ogf, claim_three_euler_transform⟩

