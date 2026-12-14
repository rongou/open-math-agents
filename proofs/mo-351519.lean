import OMAStatements.S_mo_351519

-- Problem: The exact number of directed vertex cuts in noncrossing layered graphs (MathOverflow 351519)
-- Credit: @faddat

namespace OMA.Mo351519

open OMA.S_mo_351519

def DisjointEdges (a b : Edge) : Prop :=
  a.1 ≠ b.1 ∧ a.2 ≠ b.2

lemma pairwise_mem_or {α : Type*} {R : α → α → Prop} {l : List α}
    (hl : l.Pairwise R) {x y : α} (hx : x ∈ l) (hy : y ∈ l) (hne : x ≠ y) :
    R x y ∨ R y x := by
  induction hl with
  | nil => cases hx
  | @cons a t ha _ ih =>
    rcases List.mem_cons.mp hx with rfl | hx'
    · rcases List.mem_cons.mp hy with rfl | hy'
      · exact (hne rfl).elim
      · exact Or.inl (ha y hy')
    · rcases List.mem_cons.mp hy with rfl | hy'
      · exact Or.inr (ha x hx')
      · exact ih hx' hy'

lemma scanBudget_le_aux : ∀ n : ℕ, ∀ xs : List Edge, xs.length ≤ n →
    scanBudget xs ≤ xs.length * (xs.length + 1)
  | 0, [], _ => by simp [scanBudget]
  | 0, _ :: _, h => by simp at h
  | n + 1, [], _ => by simp [scanBudget]
  | n + 1, e :: es, h => by
    simp only [scanBudget, List.length_cons]
    have hrem_len : (remainder e es).length ≤ es.length := List.length_filter_le _ _
    have hlen : es.length ≤ n := by simp at h; omega
    have ih := scanBudget_le_aux n (remainder e es) (hrem_len.trans hlen)
    have hmul : (remainder e es).length * ((remainder e es).length + 1) ≤
        es.length * (es.length + 1) := by nlinarith
    nlinarith

lemma scanBudget_le (xs : List Edge) : scanBudget xs ≤ xs.length * (xs.length + 1) :=
  scanBudget_le_aux xs.length xs le_rfl

lemma solve_spec_aux : ∀ n : ℕ, ∀ xs : List Edge, xs.length ≤ n → xs.Pairwise Precedes →
    Covers (solve xs).1 xs ∧
    (∀ e ∈ (solve xs).2, e ∈ xs) ∧
    (solve xs).2.Pairwise DisjointEdges ∧
    (solve xs).1.card ≤ (solve xs).2.length
  | 0, [], _, _ => by
    simp [solve, Covers]
  | 0, _ :: _, h, _ => by simp at h
  | n + 1, [], _, _ => by
    simp [solve, Covers]
  | n + 1, e :: es, h, hord => by
    rw [List.pairwise_cons] at hord
    obtain ⟨he, hes⟩ := hord
    have hrem_len : (remainder e es).length ≤ es.length := List.length_filter_le _ _
    have hlen : es.length ≤ n := by simp at h; omega
    have hrem_ord : (remainder e es).Pairwise Precedes := hes.filter _
    obtain ⟨hcov, hsub, hdisj, hcard⟩ := solve_spec_aux n (remainder e es) (hrem_len.trans hlen) hrem_ord
    have hsolve : solve (e :: es) =
        (insert (chosen e es) (solve (remainder e es)).1, e :: (solve (remainder e es)).2) := by
      rw [solve]
    rw [hsolve]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro f hf
      rcases List.mem_cons.mp hf with rfl | hfes
      · unfold chosen
        split_ifs
        · exact Or.inl (Finset.mem_insert_self _ _)
        · exact Or.inr (Finset.mem_insert_self _ _)
      · by_cases hne : f.1 ≠ e.1 ∧ f.2 ≠ e.2
        · have hfrem : f ∈ remainder e es := by
            simp [remainder, hfes, hne.1, hne.2]
          rcases hcov f hfrem with h1 | h2
          · exact Or.inl (Finset.mem_insert_of_mem h1)
          · exact Or.inr (Finset.mem_insert_of_mem h2)
        · unfold chosen
          split_ifs with hany
          · rw [List.any_eq_true] at hany
            obtain ⟨g, hges, hg⟩ := hany
            simp only [decide_eq_true_eq] at hg
            by_cases hfe1 : f.1 = e.1
            · rw [hfe1]
              exact Or.inl (Finset.mem_insert_self _ _)
            · exfalso
              have hfe2 : f.2 = e.2 := by tauto
              have hgf : g ≠ f := fun heq => hfe1 (heq ▸ hg.1)
              have heg := he g hges
              have hef := he f hfes
              rcases pairwise_mem_or hes hges hfes hgf with hprec | hprec
              · have := hprec.2; have := heg.2; omega
              · have := hprec.1; have := hef.1; omega
          · have hno : ∀ g ∈ es, ¬ (g.1 = e.1 ∧ g.2 ≠ e.2) := by
              intro g hges hbad
              apply hany
              rw [List.any_eq_true]
              exact ⟨g, hges, by simp [hbad.1, hbad.2]⟩
            have hfe2 : f.2 = e.2 := by
              by_cases hfe1 : f.1 = e.1
              · by_contra hne2
                exact hno f hfes ⟨hfe1, hne2⟩
              · tauto
            rw [hfe2]
            exact Or.inr (Finset.mem_insert_self _ _)
    · intro f hf
      rcases List.mem_cons.mp hf with rfl | hf2
      · exact List.mem_cons_self
      · have hrem := hsub f hf2
        simp only [remainder, List.mem_filter] at hrem
        exact List.mem_cons_of_mem _ hrem.1
    · rw [List.pairwise_cons]
      refine ⟨fun f hf => ?_, hdisj⟩
      have hrem := hsub f hf
      simp only [remainder, List.mem_filter, decide_eq_true_eq] at hrem
      exact ⟨hrem.2.1.symm, hrem.2.2.symm⟩
    · simp only [List.length_cons]
      exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right hcard 1)

lemma matching_le_cover : ∀ (M : List Edge) (cs : Finset Cut),
    M.Pairwise DisjointEdges → Covers cs M → M.length ≤ cs.card
  | [], cs, _, _ => by simp
  | e :: ms, cs, hdisj, hcov => by
    rw [List.pairwise_cons] at hdisj
    obtain ⟨he, hms⟩ := hdisj
    have hcov_e := hcov e List.mem_cons_self
    have step (c : Cut) (hc : c ∈ cs) (havoid : ∀ f ∈ ms, c ≠ Sum.inl f.1 ∧ c ≠ Sum.inr f.2) :
        (e :: ms).length ≤ cs.card := by
      have hcov' : Covers (cs.erase c) ms := by
        intro f hf
        rcases hcov f (List.mem_cons_of_mem _ hf) with h1 | h2
        · exact Or.inl (Finset.mem_erase.mpr ⟨(havoid f hf).1.symm, h1⟩)
        · exact Or.inr (Finset.mem_erase.mpr ⟨(havoid f hf).2.symm, h2⟩)
      have ih := matching_le_cover ms (cs.erase c) hms hcov'
      have hcard := Finset.card_erase_add_one hc
      simp only [List.length_cons]
      omega
    rcases hcov_e with h1 | h2
    · exact step (Sum.inl e.1) h1 fun f hf => ⟨fun h => (he f hf).1 (Sum.inl.inj h), by simp⟩
    · exact step (Sum.inr e.2) h2 fun f hf => ⟨by simp, fun h => (he f hf).2 (Sum.inr.inj h)⟩

lemma solve_min_cover {xs : List Edge} (hord : xs.Pairwise Precedes) :
    Covers (solve xs).1 xs ∧ ∀ cs : Finset Cut, Covers cs xs → (solve xs).1.card ≤ cs.card := by
  obtain ⟨hcov, hsub, hdisj, hcard⟩ := solve_spec_aux xs.length xs le_rfl hord
  refine ⟨hcov, fun cs hcs => ?_⟩
  have hcovM : Covers cs (solve xs).2 := fun e he => hcs e (hsub e he)
  exact hcard.trans (matching_le_cover (solve xs).2 cs hdisj hcovM)

lemma solve_card_le_min {xs : List Edge} (hord : xs.Pairwise Precedes) {a b : ℕ}
    (hwithin : ∀ e ∈ xs, e.1 < a ∧ e.2 < b) :
    (solve xs).1.card ≤ min a b := by
  have hmin := (solve_min_cover hord).2
  have ha : (solve xs).1.card ≤ a := by
    have hcov : Covers ((Finset.range a).image Sum.inl) xs := by
      intro e he
      exact Or.inl (Finset.mem_image.mpr ⟨e.1, Finset.mem_range.mpr (hwithin e he).1, rfl⟩)
    exact (hmin _ hcov).trans (Finset.card_image_le.trans (by simp))
  have hb : (solve xs).1.card ≤ b := by
    have hcov : Covers ((Finset.range b).image Sum.inr) xs := by
      intro e he
      exact Or.inr (Finset.mem_image.mpr ⟨e.2, Finset.mem_range.mpr (hwithin e he).2, rfl⟩)
    exact (hmin _ hcov).trans (Finset.card_image_le.trans (by simp))
  exact le_min ha hb

lemma count_cons (c : Finset Cut) (cs : Plan) : count (c :: cs) = c.card + count cs := rfl

lemma plan_spec : ∀ {p ps} (g : Diagram p ps),
    successful g (plan g) ∧ Minimum g (count (plan g))
  | p, [], .nil _ => by
    refine ⟨rfl, ⟨[], rfl, rfl⟩, ?_⟩
    rintro u ⟨cs, hcs, rfl⟩
    have : cs = [] := hcs
    subst this
    exact le_rfl
  | p, q :: ps, .cons es ordered within tail => by
    obtain ⟨ht_succ, ht_min⟩ := plan_spec tail
    obtain ⟨hcov, hmin⟩ := solve_min_cover ordered
    refine ⟨⟨hcov, ht_succ⟩, ⟨plan (.cons es ordered within tail), ⟨hcov, ht_succ⟩, rfl⟩, ?_⟩
    rintro u ⟨cs, hcs, rfl⟩
    cases cs with
    | nil => exact False.elim hcs
    | cons c cs' =>
      obtain ⟨hc_cov, hcs'_succ⟩ := hcs
      have h1 : (solve es).1.card ≤ c.card := hmin c hc_cov
      have h2 : count (plan tail) ≤ count cs' := ht_min.2 ⟨cs', hcs'_succ, rfl⟩
      rw [plan, count_cons, count_cons]
      omega

lemma score_mono_lipschitz : ∀ (bs : List ℕ) (a₁ a₂ : ℕ), a₁ ≤ a₂ →
    score a₁ bs ≤ score a₂ bs ∧ score a₂ bs ≤ score a₁ bs + (a₂ - a₁)
  | [], a₁, a₂, _ => by simp [score]
  | c :: cs, a₁, a₂, hle => by
    simp only [score]
    have h1 := score_mono_lipschitz cs (c - min a₂ c) (c - min a₁ c) (by omega)
    omega

lemma score_step_le (a b q₂ : ℕ) (bs : List ℕ) (hq : q₂ ≤ b) :
    min a q₂ + score (b - q₂) bs ≤ min a b + score (b - min a b) bs := by
  by_cases h : q₂ ≤ min a b
  · have hlip := (score_mono_lipschitz bs (b - min a b) (b - q₂) (by omega)).2
    omega
  · have hmono := (score_mono_lipschitz bs (b - q₂) (b - min a b) (by omega)).1
    omega

lemma diagram_count_le : ∀ {p ps} (g : Diagram p ps) (a : ℕ),
    p.1 ≤ a → count (plan g) ≤ score a (ps.map (fun q : Population => q.1 + q.2))
  | p, [], .nil _, a, _ => by
    simp [plan, count, score]
  | p, q :: ps, .cons es ordered within tail, a, hpa => by
    rw [plan, count_cons, List.map_cons, score]
    have h1 : (solve es).1.card ≤ min p.1 q.2 := solve_card_le_min ordered within
    have h1' : (solve es).1.card ≤ min a q.2 := h1.trans (min_le_min_right q.2 hpa)
    have h2 := diagram_count_le tail q.1 le_rfl
    have hqeq : q.1 = (q.1 + q.2) - q.2 := by omega
    rw [hqeq] at h2
    have hstep := score_step_le a (q.1 + q.2) q.2 (ps.map (fun r : Population => r.1 + r.2)) (by omega)
    omega

lemma exists_diagram_achieving : ∀ (ns : List ℕ) (a d : ℕ),
    ∃ (ps : List Population) (g : Diagram (a, d) ps),
      ps.map (fun q : Population => q.1 + q.2) = ns ∧
      count (plan g) = score a ns
  | [], a, d => ⟨[], .nil (a, d), rfl, by simp [plan, count, score]⟩
  | b :: bs, a, d => by
    let m := min a b
    obtain ⟨ps', tail, hmap, hcnt⟩ := exists_diagram_achieving bs (b - m) m
    let es : List Edge := (List.range m).map (fun i => (i, i))
    have hord : es.Pairwise Precedes := by
      refine List.pairwise_map.mpr ?_
      exact List.pairwise_lt_range.imp fun h => ⟨le_of_lt h, le_of_lt h⟩
    have hwithin : ∀ e ∈ es, e.1 < a ∧ e.2 < m := by
      intro e he
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he
      have him : i < m := List.mem_range.mp hi
      exact ⟨lt_of_lt_of_le him (min_le_left a b), him⟩
    have hdisj : es.Pairwise DisjointEdges := by
      refine List.pairwise_map.mpr ?_
      exact List.pairwise_lt_range.imp fun h => ⟨ne_of_lt h, ne_of_lt h⟩
    have hcard_le : (solve es).1.card ≤ m := by
      have h := solve_card_le_min hord hwithin
      exact h.trans (min_le_right a m)
    have hcard_ge : m ≤ (solve es).1.card := by
      have hcov := (solve_min_cover hord).1
      have h := matching_le_cover es (solve es).1 hdisj hcov
      simpa [es] using h
    have hcard_eq : (solve es).1.card = m := le_antisymm hcard_le hcard_ge
    refine ⟨(b - m, m) :: ps', .cons es hord hwithin tail, ?_, ?_⟩
    · simp only [List.map_cons, hmap, List.cons.injEq, and_true]
      omega
    · rw [plan, count_cons, hcard_eq, hcnt, score]

end OMA.Mo351519

theorem OMA.solution : type_of% @OMA.S_mo_351519.main := by
  refine ⟨?_, fun g => OMA.Mo351519.plan_spec g, OMA.Mo351519.scanBudget_le⟩
  intro n ns
  constructor
  · obtain ⟨ps, g, hmap, hcnt⟩ := OMA.Mo351519.exists_diagram_achieving ns n 0
    refine ⟨(n, 0), ps, by omega, hmap, g, ?_⟩
    rw [← hcnt]
    exact (OMA.Mo351519.plan_spec g).2
  · rintro k ⟨p, ps, hp, hmap, g, hmin⟩
    have heq : k = OMA.S_mo_351519.count (OMA.S_mo_351519.plan g) :=
      hmin.unique (OMA.Mo351519.plan_spec g).2
    rw [heq, ← hmap]
    exact OMA.Mo351519.diagram_count_le g n (by omega)
