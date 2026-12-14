import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R1_H1_R1_H1_R1_H2_R1_H3_R1
import Mathlib

open Finset SimpleGraph

namespace OMA_E151_H1

abbrev Γ := SimpleGraph
abbrev Ξ {α : Sort*} := @DecidableRel α α
abbrev ô := DecidableEq
abbrev Ü := Finset
abbrev ε := List
lemma Ă {p : Prop} [Decidable p] : decide p = true → p := of_decide_eq_true
lemma ŭ {a b : Bool} : (a && b) = true ↔ a = true ∧ b = true := Bool.and_eq_true_iff
lemma Ŝ {α} [BEq α] [LawfulBEq α] {a b : α} : (a == b) = true ↔ a = b := beq_iff_eq
lemma ß {α} {l : List α} {p : α → Bool} : l.all p = true ↔ ∀ x ∈ l, p x = true := List.all_eq_true
lemma ã {α β} {f : α → β} {l : List α} {b : β} : b ∈ l.map f ↔ ∃ a ∈ l, f a = b := List.mem_map
lemma Ī {α} {p : α → Bool} {l : List α} {a : α} : a ∈ l.filter p ↔ a ∈ l ∧ p a = true := List.mem_filter
lemma Î {α} [ô α] {l : List α} {a : α} : a ∈ l.toFinset ↔ a ∈ l := List.mem_toFinset
lemma ł {α} {a b : α} {l : List α} : a ∈ b :: l ↔ a = b ∨ a ∈ l := List.mem_cons
lemma İ {α} {R : α → α → Prop} {a : α} {l : List α} : (a :: l).Pairwise R ↔ (∀ x ∈ l, R a x) ∧ l.Pairwise R := List.pairwise_cons
lemma ı {α} [ô α] {l : List α} (h : l.Nodup) : l.toFinset.card = l.length := List.toFinset_card_of_nodup h
lemma Ĺ {α β} {l : List α} {f g : α → β} (h : ∀ a ∈ l, f a = g a) : l.map f = l.map g := List.map_congr_left h
lemma ĺ {α} {a : α} {l : List α} : (a :: l).Nodup ↔ a ∉ l ∧ l.Nodup := List.nodup_cons
lemma ŝ {α} {l₁ l₂ : List α} : (l₁ ++ l₂).Nodup ↔ l₁.Nodup ∧ l₂.Nodup ∧ ∀ a ∈ l₁, ∀ b ∈ l₂, a ≠ b := List.nodup_append
lemma À {α} {s : Finset α} {p : α → Prop} [DecidablePred p] {a : α} : a ∈ s.filter p ↔ a ∈ s ∧ p a := Finset.mem_filter
lemma Ń {α} [ô α] {a b : α} {s : Finset α} : a ∈ insert b s ↔ a = b ∨ a ∈ s := Finset.mem_insert
lemma ŏ {α} [ô α] {s t : Finset α} {a : α} : a ∈ s \ t ↔ a ∈ s ∧ a ∉ t := Finset.mem_sdiff
lemma γ17 {α} [ô α] {s t : Finset α} {a : α} : a ∈ s ∪ t ↔ a ∈ s ∨ a ∈ t := Finset.mem_union
lemma Ž {α β} {f : α ↪ β} {s : Finset α} {b : β} : b ∈ s.map f ↔ ∃ a ∈ s, f a = b := Finset.mem_map
lemma Ĳ {α} [ô α] {a : α} {s : Finset α} (h : a ∉ s) : (insert a s).card = s.card + 1 := card_insert_of_notMem h
lemma γ4 {α} [ô α] {s t : Finset α} : Disjoint s t ↔ ∀ ⦃a⦄, a ∈ s → a ∉ t := Finset.disjoint_left
lemma ĥ {α} {s : Finset α} : 0 < s.card ↔ s.Nonempty := Finset.card_pos
lemma ž {α} {s t : Finset α} (h : s ⊆ t) : s.card ≤ t.card := Finset.card_le_card h
lemma ë {α} {s : Finset α} {f g : α → ℕ} (h : ∀ i ∈ s, f i ≤ g i) : ∑ i ∈ s, f i ≤ ∑ i ∈ s, g i := Finset.sum_le_sum h
lemma ă {α β} [AddCommMonoid β] {s₁ s₂ : Finset α} {f g : α → β} (h₁ : s₁ = s₂) (h₂ : ∀ x ∈ s₂, f x = g x) : ∑ x ∈ s₁, f x = ∑ x ∈ s₂, g x := Finset.sum_congr h₁ h₂
lemma ö {α β} [AddCommMonoid β] {s : Finset α} {f g : α → β} : ∑ x ∈ s, (f x + g x) = ∑ x ∈ s, f x + ∑ x ∈ s, g x := Finset.sum_add_distrib
lemma Ő {α} {s : Finset α} {a : ℕ} {f : α → ℕ} : a * ∑ i ∈ s, f i = ∑ i ∈ s, a * f i := Finset.mul_sum s f a
lemma Ļ {V} {G : Γ V} (h : G.CliqueFree 3) (v : V) : G.IsIndepSet (G.neighborSet v) := G.isIndepSet_neighborSet_of_triangleFree h v
lemma ĝ {p : Prop} [Decidable p] : (decide p = true) = p := decide_eq_true_eq
lemma Ą {V} [Fintype V] {G : Γ V} [Ξ G.Adj] (v : V) : G.neighborFinset v = univ.filter (G.Adj v) := G.neighborFinset_eq_filter
lemma ġ {V} {G : Γ V} {s : Set V} : Gᶜ.IsClique s ↔ G.IsIndepSet s := G.isClique_compl
lemma γ12 {V} [ô V] {G : Γ V} {a b c : V} : G.IsNClique 3 {a, b, c} ↔ G.Adj a b ∧ G.Adj a c ∧ G.Adj b c := is3Clique_triple_iff



lemma ą {n k : ℕ} (G : Γ (Fin n)) :
    Gᶜ.CliqueFree k ↔ ¬ ∃ s : Ü (Fin n), G.IsNIndepSet k s := by
  constructor
  · rintro h ⟨s, hs⟩
    exact h s ⟨by rw [ġ]; exact hs.isIndepSet, hs.card_eq⟩
  · intro h s hs
    exact h ⟨s, by rw [← ġ]; exact hs.isClique, hs.card_eq⟩

lemma ι {n k : ℕ} (G : Γ (Fin n)) [Ξ G.Adj]
    (ht : G.CliqueFree 3) (hc : Gᶜ.CliqueFree k) (v : Fin n) : G.degree v < k := by
  by_contra! h
  exact hc.mono h (G.neighborFinset v)
    ⟨by rw [G.coe_neighborFinset, ġ]; exact Ļ ht v, rfl⟩

lemma Ç {n : ℕ} (G : Γ (Fin n)) [Ξ G.Adj] :
    Even (∑ x : Fin n, G.degree x) := by
  rw [G.sum_degrees_eq_twice_card_edges]
  exact ⟨G.edgeFinset.card, by ring⟩

lemma η {n : ℕ} (G : Γ (Fin n)) [Ξ G.Adj] (v : Fin n) :
    (Gᶜ.neighborFinset v).card + G.degree v + 1 = n := by
  have h : (Gᶜ.neighborFinset v).card = Gᶜ.degree v := rfl
  rw [h, G.degree_compl, Fintype.card_fin]
  have := G.degree_lt_card_verts v
  simp only [Fintype.card_fin] at this
  have := Fin.pos v
  omega

lemma ω {n : ℕ} (G : Γ (Fin n)) [Ξ G.Adj]
    (ht : G.CliqueFree 3) (v : Fin n) :
    let N := G.neighborFinset v
    let B := Gᶜ.neighborFinset v
    (∑ x ∈ B, (B.filter (G.Adj x)).card) + 2 * (∑ u ∈ N, G.degree u) =
      ∑ x : Fin n, G.degree x := by
  intro N B
  have d : Disjoint ({v} : Ü (Fin n)) N := by simp [N]
  have a : Disjoint ({v} ∪ N) B := by
    rw [γ4]; intro x hx1 hx2
    have h2 := (Gᶜ.mem_neighborFinset v x).mp hx2
    rcases γ17.1 hx1 with hv | hn
    · exact h2.1 (Finset.mem_singleton.mp hv).symm
    · exact h2.2 ((G.mem_neighborFinset v x).mp hn)
  have i : ({v} : Ü (Fin n)) ∪ N ∪ B = univ := by
    ext x; simp only [N, B, mem_union, mem_singleton, G.mem_neighborFinset, Gᶜ.mem_neighborFinset, compl_adj, mem_univ, iff_true]
    by_cases hxv : x = v
    · exact Or.inl (Or.inl hxv)
    · by_cases hadj : G.Adj v x
      · exact Or.inl (Or.inr hadj)
      · exact Or.inr ⟨Ne.symm hxv, hadj⟩
  have k : (∑ x : Fin n, G.degree x) = G.degree v + (∑ u ∈ N, G.degree u) + (∑ x ∈ B, G.degree x) := by
    rw [← i, sum_union a, sum_union d, sum_singleton]
  have c : ∀ x ∈ B, G.degree x = (B.filter (G.Adj x)).card + (N.filter (G.Adj x)).card := by
    intro x hx
    have q := (Gᶜ.mem_neighborFinset v x).mp hx
    have g : Disjoint (B.filter (G.Adj x)) (N.filter (G.Adj x)) := by
      rw [γ4]; intro y h1 h2
      exact ((Gᶜ.mem_neighborFinset v y).mp (À.1 h1).1).2 ((G.mem_neighborFinset v y).mp (À.1 h2).1)
    have f : G.neighborFinset x = B.filter (G.Adj x) ∪ N.filter (G.Adj x) := by
      ext y; simp only [B, N, mem_union, mem_filter, G.mem_neighborFinset, Gᶜ.mem_neighborFinset, compl_adj]
      constructor
      · intro hxy
        by_cases hyv : y = v
        · subst hyv; exact (q.2 hxy.symm).elim
        · by_cases hvy : G.Adj v y
          · exact Or.inr ⟨hvy, hxy⟩
          · exact Or.inl ⟨⟨Ne.symm hyv, hvy⟩, hxy⟩
      · rintro (⟨_, hxy⟩ | ⟨_, hxy⟩) <;> exact hxy
    rw [← G.card_neighborFinset_eq_degree, f, card_union_of_disjoint g]
  have l : (∑ x ∈ B, G.degree x) = (∑ x ∈ B, (B.filter (G.Adj x)).card) + (∑ x ∈ B, (N.filter (G.Adj x)).card) := by
    rw [← ö]; exact ă rfl c
  have b : ∀ u ∈ N, G.degree u = 1 + (B.filter (G.Adj u)).card := by
    intro u hu
    have j : G.Adj v u := (G.mem_neighborFinset v u).mp hu
    have e : v ∉ B.filter (G.Adj u) := fun h => ((Gᶜ.mem_neighborFinset v v).mp (À.1 h).1).1 rfl
    have f : G.neighborFinset u = insert v (B.filter (G.Adj u)) := by
      ext y; simp only [B, mem_insert, mem_filter, G.mem_neighborFinset, Gᶜ.mem_neighborFinset, compl_adj]
      constructor
      · intro huy
        by_cases hyv : y = v
        · exact Or.inl hyv
        · exact Or.inr ⟨⟨Ne.symm hyv, fun hvy => ht _ (γ12.2 ⟨j, hvy, huy⟩)⟩, huy⟩
      · rintro (rfl | ⟨_, huy⟩)
        · exact j.symm
        · exact huy
    rw [← G.card_neighborFinset_eq_degree, f, Ĳ e]; omega
  have o : (∑ x ∈ B, (N.filter (G.Adj x)).card) = ∑ u ∈ N, (B.filter (G.Adj u)).card := by
    simp only [card_filter]; rw [sum_comm]
    exact ă rfl fun u _ => ă rfl fun x _ => by simp only [G.adj_comm]
  have m : (∑ u ∈ N, G.degree u) = N.card + ∑ u ∈ N, (B.filter (G.Adj u)).card := by
    rw [ă rfl b, ö]; simp
  have p : N.card = G.degree v := G.card_neighborFinset_eq_degree v
  omega

lemma Â {n : ℕ} (G : Γ (Fin n)) [Ξ G.Adj]
    (ht : G.CliqueFree 3) :
    (∑ v : Fin n, ∑ x ∈ Gᶜ.neighborFinset v, ((Gᶜ.neighborFinset v).filter (G.Adj x)).card) +
      2 * (∑ v : Fin n, G.degree v * G.degree v) =
      n * (∑ x : Fin n, G.degree x) := by
  have a : (∑ v : Fin n, ∑ u ∈ G.neighborFinset v, G.degree u) = ∑ u : Fin n, G.degree u * G.degree u := by
    calc (∑ v : Fin n, ∑ u ∈ G.neighborFinset v, G.degree u)
        = ∑ v : Fin n, ∑ u : Fin n, if G.Adj v u then G.degree u else 0 :=
            ă rfl fun v _ => by rw [Ą, sum_filter]
      _ = ∑ u : Fin n, ∑ v : Fin n, if G.Adj u v then G.degree u else 0 := by
            rw [sum_comm]; exact ă rfl fun u _ => ă rfl fun v _ => by simp only [G.adj_comm]
      _ = ∑ u : Fin n, G.degree u * G.degree u := ă rfl fun u _ => by
            rw [← sum_filter, sum_const, smul_eq_mul, ← Ą, G.card_neighborFinset_eq_degree]
  rw [← a, Ő, ← ö]
  calc _ = ∑ _v : Fin n, (∑ x : Fin n, G.degree x) := ă rfl fun v _ => ω G ht v
    _ = n * (∑ x : Fin n, G.degree x) := by simp

lemma Å {n m k : ℕ} (G : Γ (Fin n)) [Ξ G.Adj]
    (ht : G.CliqueFree 3) (B : Ü (Fin n)) (g : B.card = m)
    (c : ∀ s : Ü (Fin n), s ⊆ B → ¬ Gᶜ.IsNClique k s) :
    ∃ (H : Γ (Fin m)) (_ : Ξ H.Adj), H.CliqueFree 3 ∧ Hᶜ.CliqueFree k ∧
      (∑ i : Fin m, H.degree i) = ∑ x ∈ B, (B.filter (G.Adj x)).card := by
  have a : Fintype.card B = m := by simpa [Fintype.card_coe] using g
  let e : Fin m ≃ B := (Fintype.equivFinOfCardEq a).symm
  let f : Fin m ↪ Fin n := ⟨fun i => (e i).val, fun i j hij => e.injective (Subtype.ext hij)⟩
  let : Ξ (G.comap f).Adj := fun i j => inferInstanceAs (Decidable (G.Adj (f i) (f j)))
  let H : Γ (Fin m) := G.comap f
  have d : H.CliqueFree 3 := CliqueFree.comap (Embedding.comap f G).isContained ht
  have b : Hᶜ.CliqueFree k := by
    intro s hs; apply c (s.map f)
    · intro x hx; obtain ⟨i, _, rfl⟩ := Ž.1 hx; exact (e i).property
    · refine ⟨?_, (card_map _).trans hs.card_eq⟩
      intro x hx y hy hxy
      obtain ⟨i, hi, rfl⟩ := Ž.1 hx; obtain ⟨j, hj, rfl⟩ := Ž.1 hy
      exact ⟨hxy, (hs.isClique hi hj (fun h => hxy (congrArg f h))).2⟩
  refine ⟨H, inferInstance, d, b, ?_⟩
  have h1 : ∀ i : Fin m, H.degree i = (B.filter (G.Adj (e i).val)).card := fun i => by
    rw [← H.card_neighborFinset_eq_degree, Ą]
    refine card_bij (fun j _ => (e j).val)
      (fun j hj => À.2 ⟨(e j).property, (À.1 hj).2⟩)
      (fun _ _ _ _ h => e.injective (Subtype.ext h))
      (fun y hy => by
        obtain ⟨hyB, hadj⟩ := À.1 hy
        refine ⟨e.symm ⟨y, hyB⟩, À.2 ⟨mem_univ _, ?_⟩, by simp⟩
        change G.Adj (e i).val (e (e.symm ⟨y, hyB⟩)).val
        simpa using hadj)
  calc (∑ i : Fin m, H.degree i)
      = ∑ i : Fin m, (B.filter (G.Adj (e i).val)).card := ă rfl fun i _ => h1 i
    _ = ∑ x : B, (B.filter (G.Adj x.val)).card := Equiv.sum_comp e (fun x : B => (B.filter (G.Adj x.val)).card)
    _ = ∑ x ∈ B, (B.filter (G.Adj x)).card := Finset.sum_coe_sort B (fun x => (B.filter (G.Adj x)).card)

lemma ø {n k : ℕ} (G : Γ (Fin n)) [Ξ G.Adj]
    (hc : Gᶜ.CliqueFree (k + 1)) (v : Fin n) :
    ∀ s : Ü (Fin n), s ⊆ Gᶜ.neighborFinset v → ¬ Gᶜ.IsNClique k s :=
  fun s hs hcl => hc (insert v s) (hcl.insert fun w hw => (Gᶜ.mem_neighborFinset v w).mp (hs hw))

lemma γ {n m k t : ℕ} (G : Γ (Fin n)) [Ξ G.Adj]
    (ht : G.CliqueFree 3) (hc : Gᶜ.CliqueFree (k + 1)) (v : Fin n)
    (b : (Gᶜ.neighborFinset v).card = m)
    (a : ∀ (H : Γ (Fin m)) [Ξ H.Adj], H.CliqueFree 3 → Hᶜ.CliqueFree k →
      t ≤ ∑ i : Fin m, H.degree i) :
    t ≤ ∑ x ∈ Gᶜ.neighborFinset v, ((Gᶜ.neighborFinset v).filter (G.Adj x)).card := by
  obtain ⟨H, inst, hHtf, hHno, hHeq⟩ := Å G ht (Gᶜ.neighborFinset v) b (ø G hc v)
  rw [← hHeq]; exact a H hHtf hHno

lemma ρ {n m k : ℕ} (G : Γ (Fin n)) [Ξ G.Adj]
    (ht : G.CliqueFree 3) (hc : Gᶜ.CliqueFree (k + 1)) (v : Fin n)
    (a : ∀ (H : Γ (Fin m)) [Ξ H.Adj], ¬ (H.CliqueFree 3 ∧ Hᶜ.CliqueFree k)) :
    (Gᶜ.neighborFinset v).card < m := by
  by_contra! hle
  obtain ⟨B, hBsub, hBc⟩ := exists_subset_card_eq hle
  obtain ⟨H, inst, hHtf, hHno, _⟩ := Å G ht B hBc (fun s hs => ø G hc v s (hs.trans hBsub))
  exact a H ⟨hHtf, hHno⟩

lemma γ5 : ∀ (G : Γ (Fin 3)) [Ξ G.Adj], ¬ (G.CliqueFree 3 ∧ Gᶜ.CliqueFree 2) := by
  intro G _ ⟨ht, hc⟩
  have hd := ι G ht hc 0
  have hB := η G 0
  obtain ⟨w, hw⟩ := ĥ.1 (show 0 < (Gᶜ.neighborFinset 0).card by omega)
  have c : Gᶜ.Adj 0 w := (Gᶜ.mem_neighborFinset 0 w).mp hw
  refine hc {0, w} ⟨?_, by simp [c.ne]⟩
  intro a ha b hb hab; simp only [mem_coe, mem_insert, mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact (hab rfl).elim
  · exact c
  · exact c.symm
  · exact (hab rfl).elim

lemma γ6 : ∀ (G : Γ (Fin 6)) [Ξ G.Adj], ¬ (G.CliqueFree 3 ∧ Gᶜ.CliqueFree 3) := by
  intro G _ ⟨ht, hc⟩
  have := ι G ht hc 0
  have := ρ G ht hc 0 γ5
  have := η G 0
  omega

lemma Ŋ {n : ℕ} (G : Γ (Fin n)) [Ξ G.Adj] (hc : Gᶜ.CliqueFree n) :
    2 ≤ ∑ x : Fin n, G.degree x := by
  by_contra! hlt
  obtain ⟨k, hk⟩ := Ç G
  have h0 : ∀ x : Fin n, G.degree x = 0 := fun x => by
    have := single_le_sum (f := fun y : Fin n => G.degree y) (fun _ _ => Nat.zero_le _) (mem_univ x); omega
  refine hc univ ⟨fun a _ b _ hab => ⟨hab, fun hadj => ?_⟩, by simp⟩
  have : 0 < G.degree a := by rw [← G.card_neighborFinset_eq_degree]; exact ĥ.2 ⟨b, (G.mem_neighborFinset a b).mpr hadj⟩
  have := h0 a; omega

lemma ő (G : Γ (Fin 4)) [Ξ G.Adj] (ht : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 3) :
    4 ≤ ∑ x : Fin 4, G.degree x :=
  (show 4 = ∑ _ : Fin 4, 1 by simp).trans_le (ë fun x _ => by
    have := ρ G ht hc x γ5; have := η G x; omega)

lemma Œ (G : Γ (Fin 5)) [Ξ G.Adj] (ht : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 3) :
    10 ≤ ∑ x : Fin 5, G.degree x :=
  (show 10 = ∑ _ : Fin 5, 2 by simp).trans_le (ë fun x _ => by
    have := ρ G ht hc x γ5; have := η G x; omega)

lemma ŋ : ∀ (G : Γ (Fin 9)) [Ξ G.Adj], ¬ (G.CliqueFree 3 ∧ Gᶜ.CliqueFree 4) := by
  intro G _ ⟨ht, hc⟩
  have h3 : ∀ x : Fin 9, G.degree x = 3 := fun x => by
    have := ι G ht hc x; have := ρ G ht hc x γ6; have := η G x; omega
  obtain ⟨k, hk⟩ := Ç G
  have : ∑ x : Fin 9, G.degree x = 27 := by simp [h3]
  omega

lemma ŵ (G : Γ (Fin 5)) [Ξ G.Adj] (ht : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 4) :
    4 ≤ ∑ x : Fin 5, G.degree x := by
  by_cases h0 : ∃ v : Fin 5, G.degree v = 0
  · obtain ⟨v, hv⟩ := h0
    have hB := γ G ht hc v (by have := η G v; omega) ő
    have := ω G ht v; omega
  · push Not at h0
    have : 5 ≤ ∑ x : Fin 5, G.degree x := (show 5 = ∑ _ : Fin 5, 1 by simp).trans_le (ë fun x _ => Nat.pos_of_ne_zero (h0 x))
    omega

lemma œ (G : Γ (Fin 6)) [Ξ G.Adj] (ht : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 4) :
    6 ≤ ∑ x : Fin 6, G.degree x := by
  by_cases h0 : ∃ v : Fin 6, G.degree v = 0
  · obtain ⟨v, hv⟩ := h0
    have hB := γ G ht hc v (by have := η G v; omega) Œ
    have := ω G ht v; omega
  · push Not at h0
    exact (show 6 = ∑ _ : Fin 6, 1 by simp).trans_le (ë fun x _ => Nat.pos_of_ne_zero (h0 x))

lemma ĉ {n : ℕ} (G : Γ (Fin n)) [Ξ G.Adj] (ht : G.CliqueFree 3) (a b : ℕ)
    (c : ∀ v : Fin n, a * G.degree v + b ≤
      (∑ x ∈ Gᶜ.neighborFinset v, ((Gᶜ.neighborFinset v).filter (G.Adj x)).card) + 2 * (G.degree v * G.degree v)) :
    a * (∑ v : Fin n, G.degree v) + n * b ≤ n * (∑ v : Fin n, G.degree v) := by
  have d := Â G ht
  have h1 : a * (∑ v : Fin n, G.degree v) + n * b ≤
      (∑ v : Fin n, ∑ x ∈ Gᶜ.neighborFinset v, ((Gᶜ.neighborFinset v).filter (G.Adj x)).card) +
      2 * (∑ v : Fin n, G.degree v * G.degree v) := by
    rw [Ő, Ő, ← ö]
    exact (show (∑ v : Fin n, a * G.degree v) + n * b = ∑ v : Fin n, (a * G.degree v + b) by simp [ö]).trans_le
      (ë fun v _ => c v)
  omega

lemma Ħ (G : Γ (Fin 7)) [Ξ G.Adj] (ht : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 4) :
    12 ≤ ∑ x : Fin 7, G.degree x := by
  have := ĉ G ht 0 12 fun v => by
    have := ι G ht hc v; have := ρ G ht hc v γ6; have := η G v
    have a : G.degree v = 1 ∨ G.degree v = 2 ∨ G.degree v = 3 := by omega
    rcases a with h | h | h
    · have := γ G ht hc v (by omega) Œ; rw [h]; omega
    · have := γ G ht hc v (by omega) ő; rw [h]; omega
    · have := γ G ht hc v (by omega) (fun H _ _ hhc => Ŋ H hhc); rw [h]; omega
  omega

lemma ĵ (G : Γ (Fin 8)) [Ξ G.Adj] (ht : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 4) :
    20 ≤ ∑ x : Fin 8, G.degree x := by
  have := ĉ G ht 4 10 fun v => by
    have := ι G ht hc v; have := ρ G ht hc v γ6; have := η G v
    have a : G.degree v = 2 ∨ G.degree v = 3 := by omega
    rcases a with h | h
    · have := γ G ht hc v (by omega) Œ; rw [h]; omega
    · have := γ G ht hc v (by omega) ő; rw [h]; omega
  omega

lemma γ7 : ∀ (G : Γ (Fin 14)) [Ξ G.Adj], ¬ (G.CliqueFree 3 ∧ Gᶜ.CliqueFree 5) := by
  intro G _ ⟨ht, hc⟩
  have := ι G ht hc 0; have := ρ G ht hc 0 ŋ; have := η G 0; omega

lemma γ13 (G : Γ (Fin 8)) [Ξ G.Adj] (ht : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 5) :
    8 ≤ ∑ x : Fin 8, G.degree x := by
  by_cases h0 : ∃ v : Fin 8, G.degree v = 0
  · obtain ⟨v, hv⟩ := h0
    have hB := γ G ht hc v (by have := η G v; omega) Ħ
    have := ω G ht v; omega
  · push Not at h0
    exact (show 8 = ∑ _ : Fin 8, 1 by simp).trans_le (ë fun x _ => Nat.pos_of_ne_zero (h0 x))

lemma Ŷ (G : Γ (Fin 9)) [Ξ G.Adj] (ht : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 5) :
    14 ≤ ∑ x : Fin 9, G.degree x := by
  have := ĉ G ht 0 14 fun v => by
    have := ι G ht hc v; have := η G v
    have a : G.degree v = 0 ∨ G.degree v = 1 ∨ G.degree v = 2 ∨ G.degree v = 3 ∨ G.degree v = 4 := by omega
    rcases a with h | h | h | h | h
    · have := γ G ht hc v (by omega) ĵ; rw [h]; omega
    · have := γ G ht hc v (by omega) Ħ; rw [h]; omega
    · have := γ G ht hc v (by omega) œ; rw [h]; omega
    · have := γ G ht hc v (by omega) ŵ; rw [h]; omega
    · have := γ G ht hc v (by omega) (fun H _ _ hhc => Ŋ H hhc); rw [h]; omega
  omega

lemma Ş (G : Γ (Fin 10)) [Ξ G.Adj] (ht : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 5) :
    20 ≤ ∑ x : Fin 10, G.degree x := by
  have := ĉ G ht 0 20 fun v => by
    have := ι G ht hc v; have := ρ G ht hc v ŋ; have := η G v
    have a : G.degree v = 1 ∨ G.degree v = 2 ∨ G.degree v = 3 ∨ G.degree v = 4 := by omega
    rcases a with h | h | h | h
    · have := γ G ht hc v (by omega) ĵ; rw [h]; omega
    · have := γ G ht hc v (by omega) Ħ; rw [h]; omega
    · have := γ G ht hc v (by omega) œ; rw [h]; omega
    · have := γ G ht hc v (by omega) ŵ; rw [h]; omega
  omega

lemma ļ (G : Γ (Fin 11)) [Ξ G.Adj] (ht : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 5) :
    30 ≤ ∑ x : Fin 11, G.degree x := by
  have := ĉ G ht 2 24 fun v => by
    have := ι G ht hc v; have := ρ G ht hc v ŋ; have := η G v
    have a : G.degree v = 2 ∨ G.degree v = 3 ∨ G.degree v = 4 := by omega
    rcases a with h | h | h
    · have := γ G ht hc v (by omega) ĵ; rw [h]; omega
    · have := γ G ht hc v (by omega) Ħ; rw [h]; omega
    · have := γ G ht hc v (by omega) œ; rw [h]; omega
  obtain ⟨k, hk⟩ := Ç G; omega

lemma ş (G : Γ (Fin 12)) [Ξ G.Adj] (ht : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 5) :
    40 ≤ ∑ x : Fin 12, G.degree x := by
  have := ĉ G ht 6 20 fun v => by
    have := ι G ht hc v; have := ρ G ht hc v ŋ; have := η G v
    have a : G.degree v = 3 ∨ G.degree v = 4 := by omega
    rcases a with h | h
    · have := γ G ht hc v (by omega) ĵ; rw [h]; omega
    · have := γ G ht hc v (by omega) Ħ; rw [h]; omega
  omega

lemma Š (G : Γ (Fin 13)) [Ξ G.Adj] (ht : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 5) :
    52 ≤ ∑ x : Fin 13, G.degree x :=
  (show 52 = ∑ _ : Fin 13, 4 by simp).trans_le (ë fun x _ => by
    have := ρ G ht hc x ŋ; have := η G x; omega)

lemma γ8 (G : Γ (Fin 14)) [Ξ G.Adj] (ht : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 6) :
    40 ≤ ∑ x : Fin 14, G.degree x := by
  by_contra! hlt
  obtain ⟨k, hk⟩ := Ç G
  have s := Â G ht
  have r : ∀ v : Fin 14, (if G.degree v = 2 ∨ G.degree v = 3 then 38 else 42) ≤
      (∑ x ∈ Gᶜ.neighborFinset v, ((Gᶜ.neighborFinset v).filter (G.Adj x)).card) + 2 * (G.degree v * G.degree v) := fun v => by
    have := ι G ht hc v; have := η G v
    have l : G.degree v = 0 ∨ G.degree v = 1 ∨ G.degree v = 2 ∨ G.degree v = 3 ∨ G.degree v = 4 ∨ G.degree v = 5 := by omega
    rcases l with h | h | h | h | h | h
    · have := γ G ht hc v (by omega) Š; simp [h]; omega
    · have := γ G ht hc v (by omega) ş; simp [h]; omega
    · have := γ G ht hc v (by omega) ļ; simp [h]; omega
    · have := γ G ht hc v (by omega) Ş; simp [h]; omega
    · have := γ G ht hc v (by omega) Ŷ; simp [h]; omega
    · have := γ G ht hc v (by omega) γ13; rw [h]; norm_num
  have B : (∑ v : Fin 14, if G.degree v = 2 ∨ G.degree v = 3 then 38 else 42) ≤ 14 * (∑ x : Fin 14, G.degree x) := by
    rw [← s, Ő, ← ö]; exact ë fun v _ => r v
  have y : 532 ≤ ∑ v : Fin 14, if G.degree v = 2 ∨ G.degree v = 3 then 38 else 42 :=
    (show 532 = ∑ _ : Fin 14, 38 by simp).trans_le (ë fun v _ => by split_ifs <;> omega)
  have j : ∑ x : Fin 14, G.degree x = 38 := by omega
  have a : ∀ v : Fin 14, G.degree v = 2 ∨ G.degree v = 3 := fun v => by
    by_contra hn
    have E : 532 < ∑ x : Fin 14, if G.degree x = 2 ∨ G.degree x = 3 then 38 else 42 :=
      (show 532 = ∑ _ : Fin 14, 38 by simp).trans_lt (sum_lt_sum (fun x _ => by split_ifs <;> omega) ⟨v, mem_univ v, by simp [hn]⟩)
    omega
  have p : ∃ v : Fin 14, G.degree v = 2 := by
    by_contra hno2; push Not at hno2
    have h3 : ∀ x : Fin 14, G.degree x = 3 := fun x => (a x).resolve_left (hno2 x)
    have : ∑ x : Fin 14, G.degree x = 42 := by simp [h3]
    omega
  have b : ∀ v u : Fin 14, G.degree v = 2 → G.Adj v u → G.degree u = 2 := fun v u hv hvu => by
    have A := γ G ht hc v (by have := η G v; omega) ļ
    have := ω G ht v
    by_contra hu2
    have z : 4 < ∑ w ∈ G.neighborFinset v, G.degree w :=
      (show 4 = ∑ _ ∈ G.neighborFinset v, 2 by simp [G.card_neighborFinset_eq_degree, hv]).trans_lt
        (sum_lt_sum (fun w _ => by rcases a w with h | h <;> omega)
          ⟨u, (G.mem_neighborFinset v u).mpr hvu, by rcases a u with h | h <;> omega⟩)
    omega
  obtain ⟨v0, hv0⟩ := p
  obtain ⟨u1, u2, hu12, hN0eq⟩ := card_eq_two.mp (by rw [G.card_neighborFinset_eq_degree, hv0])
  have c : G.Adj v0 u1 := (G.mem_neighborFinset v0 u1).mp (by rw [hN0eq]; simp)
  have d : G.Adj v0 u2 := (G.mem_neighborFinset v0 u2).mp (by rw [hN0eq]; simp)
  have i := b v0 u1 hv0 c
  have g := b v0 u2 hv0 d
  have m : ¬ G.Adj u1 u2 := fun h => ht _ (γ12.2 ⟨c, d, h⟩)
  let V2 := univ.filter (fun x : Fin 14 => G.degree x = 2)
  let V3 := univ.filter (fun x : Fin 14 => G.degree x = 3)
  have e : Disjoint V2 V3 := γ4.2 fun x h1 h2 => by
    have := (À.1 h1).2; have := (À.1 h2).2; omega
  have n : V2 ∪ V3 = univ := by ext x; simp only [V2, V3, mem_union, mem_filter, mem_univ, true_and, iff_true]; exact a x
  have C : V2.card + V3.card = 14 := by have := congrArg card n; rw [card_union_of_disjoint e] at this; simpa using this
  have D : 2 * V2.card + 3 * V3.card = 38 := by
    have h := j; rw [← n, sum_union e] at h
    have s2 : ∑ x ∈ V2, G.degree x = 2 * V2.card := by calc _ = ∑ _ ∈ V2, 2 := ă rfl fun x hx => (À.1 hx).2
      _ = _ := by simp [mul_comm]
    have s3 : ∑ x ∈ V3, G.degree x = 3 * V3.card := by calc _ = ∑ _ ∈ V3, 3 := ă rfl fun x hx => (À.1 hx).2
      _ = _ := by simp [mul_comm]
    omega
  obtain ⟨W, hWV3, hWc⟩ := exists_subset_card_eq (show 9 ≤ V3.card by omega)
  have f : ∃ I : Ü (Fin 14), I ⊆ W ∧ Gᶜ.IsNClique 4 I := by
    by_contra hno4; push Not at hno4
    obtain ⟨H, inst, hHtf, hHno, _⟩ := Å G ht W hWc hno4
    exact ŋ H ⟨hHtf, hHno⟩
  obtain ⟨I, hIW, hIcl⟩ := f
  have o : Gᶜ.IsNClique 5 (insert u1 I) := hIcl.insert fun w hw => by
    have t := (À.1 (hWV3 (hIW hw))).2
    exact ⟨fun h => by subst h; omega, fun ha => by have := b u1 w i ha; omega⟩
  have q : Gᶜ.IsNClique 6 (insert u2 (insert u1 I)) := o.insert fun w hw => by
    rcases Ń.1 hw with rfl | hw
    · exact ⟨hu12.symm, fun h => m h.symm⟩
    · have t := (À.1 (hWV3 (hIW hw))).2
      exact ⟨fun h => by subst h; omega, fun ha => by have := b u2 w g ha; omega⟩
  exact hc _ q

lemma γ9 (G : Γ (Fin 15)) [Ξ G.Adj] (ht : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 6) :
    50 ≤ ∑ x : Fin 15, G.degree x := by
  by_contra! hlt
  obtain ⟨k, hk⟩ := Ç G
  have e := Â G ht
  have c : ∀ v : Fin 15, (if G.degree v = 2 ∨ G.degree v = 3 then 48 else 52) ≤
      (∑ x ∈ Gᶜ.neighborFinset v, ((Gᶜ.neighborFinset v).filter (G.Adj x)).card) + 2 * (G.degree v * G.degree v) := fun v => by
    have := ι G ht hc v; have := ρ G ht hc v γ7; have := η G v
    have b : G.degree v = 1 ∨ G.degree v = 2 ∨ G.degree v = 3 ∨ G.degree v = 4 ∨ G.degree v = 5 := by omega
    rcases b with h | h | h | h | h
    · have := γ G ht hc v (by omega) Š; simp [h]; omega
    · have := γ G ht hc v (by omega) ş; simp [h]; omega
    · have := γ G ht hc v (by omega) ļ; simp [h]; omega
    · have := γ G ht hc v (by omega) Ş; simp [h]; omega
    · have := γ G ht hc v (by omega) Ŷ; simp [h]; omega
  have i : (∑ v : Fin 15, if G.degree v = 2 ∨ G.degree v = 3 then 48 else 52) ≤ 15 * (∑ x : Fin 15, G.degree x) := by
    rw [← e, Ő, ← ö]; exact ë fun v _ => c v
  have f : 720 ≤ ∑ v : Fin 15, if G.degree v = 2 ∨ G.degree v = 3 then 48 else 52 :=
    (show 720 = ∑ _ : Fin 15, 48 by simp).trans_le (ë fun v _ => by split_ifs <;> omega)
  have d : ∑ x : Fin 15, G.degree x = 48 := by omega
  have a : ∀ v : Fin 15, G.degree v = 2 ∨ G.degree v = 3 := fun v => by
    by_contra hn
    have j : 720 < ∑ x : Fin 15, if G.degree x = 2 ∨ G.degree x = 3 then 48 else 52 :=
      (show 720 = ∑ _ : Fin 15, 48 by simp).trans_lt (sum_lt_sum (fun x _ => by split_ifs <;> omega) ⟨v, mem_univ v, by simp [hn]⟩)
    omega
  have : ∑ x : Fin 15, G.degree x ≤ 45 :=
    (sum_le_sum (g := fun _ : Fin 15 => 3) fun x _ => by rcases a x with h | h <;> omega).trans_eq (by simp)
  omega



def κ : ε Bool → ℕ
  | [] => 0
  | b::bs => 2 * κ bs + b.toNat

lemma ſ (b : ε Bool) : κ b < 2 ^ b.length := by
  induction b with | nil => decide | cons a l ih => cases a <;> (simp [κ, pow_succ]; omega)

lemma Ğ (a b : ε Bool) : κ (a ++ b) = κ a + 2 ^ a.length * κ b := by
  induction a with | nil => simp [κ] | cons c a ih => simp [κ, ih, pow_succ]; ring

lemma à (n : ℕ) : κ (List.replicate n false) = 0 := by
  induction n with | zero => rfl | succ n ih => simp [List.replicate_succ, κ, ih]

lemma ē (n : ℕ) : κ (List.replicate n true) + 1 = 2 ^ n := by
  induction n with | zero => rfl | succ n ih => simp [List.replicate_succ, κ, pow_succ]; omega

def ζ {V : Type*} (G : Γ V) [Ξ G.Adj] : ε V → ε ℕ
  | [] => []
  | v::vs => κ (vs.map fun x => decide (G.Adj v x)) :: ζ G vs

def Δ : ε ℕ → ε ℕ
  | [] => []
  | s::ss => 2 ^ ss.length * s :: Δ ss

def υ (blocks base : ε ℕ) : ε ℕ :=
  (2 ^ blocks.length - 1) :: (Δ blocks ++ base)

lemma Ů {V : Type*} (G : Γ V) [Ξ G.Adj]
    (c d : ε V) (hi : ∀ x ∈ c, ∀ y ∈ c, ¬ G.Adj x y) :
    ζ G (c ++ d) =
      Δ (c.map fun x => κ (d.map fun y => decide (G.Adj x y))) ++ ζ G d := by
  induction c with
  | nil => rfl
  | cons a as ih =>
    have e : as.map (fun x => decide (G.Adj a x)) = List.replicate as.length false :=
      List.eq_replicate_iff.mpr ⟨by simp, fun x hx => by
        obtain ⟨b, hb, rfl⟩ := ã.1 hx; simp [hi a (by simp) b (by simp [hb])]⟩
    simp [ζ, Δ, Ğ, e, à,
      ih (fun x hx y hy => hi x (by simp [hx]) y (by simp [hy]))]

lemma Ē {V : Type*} (G : Γ V) [Ξ G.Adj]
    (r : V) (a c : ε V) (d : ∀ x ∈ a, G.Adj r x)
    (e : ∀ x ∈ c, ¬ G.Adj r x) (ht : G.CliqueFree 3) :
    ζ G (r::a++c) = υ
      (a.map fun x => κ (c.map fun y => decide (G.Adj x y))) (ζ G c) := by
  have hf : a.map (fun x => decide (G.Adj r x)) = List.replicate a.length true :=
    List.eq_replicate_iff.mpr ⟨by simp, fun x hx => by obtain ⟨b, hb, rfl⟩ := ã.1 hx; simp [d b hb]⟩
  have hb : c.map (fun x => decide (G.Adj r x)) = List.replicate c.length false :=
    List.eq_replicate_iff.mpr ⟨by simp, fun x hx => by obtain ⟨b, hb, rfl⟩ := ã.1 hx; simp [e b hb]⟩
  have hi : ∀ x ∈ a, ∀ y ∈ a, ¬ G.Adj x y := fun x hx y hy h =>
    Ļ ht r (d x hx) (d y hy) h.ne h
  simp [ζ, υ, Ğ, hf, hb, à, Ů G a c hi]
  have := ē a.length; omega

def Û {V : Type*} [ô V] (vs : ε V) (s : Ü V) : ℕ :=
  κ (vs.map fun x => decide (x ∈ s))

lemma Č (b : Bool) (n : ℕ) : Nat.bit b n = 2 * n + b.toNat := by
  cases b <;> simp [Nat.bit, Nat.two_mul]

lemma Ý {V : Type*} (vs : ε V) (f g : V → Bool) :
    κ (vs.map f) &&& κ (vs.map g) = 0 ↔ ∀ x ∈ vs, f x = true → g x = false := by
  induction vs with
  | nil => simp [κ]
  | cons a l ih =>
    simp only [List.map_cons, κ, ← Č, Nat.land_bit, List.forall_mem_cons]
    rw [Č]; cases f a <;> cases g a <;> simp [ih]

def Ŕ (p : ℕ × ℕ) : ℕ × ℕ := (2*p.1, p.2)
def ŕ (p : ℕ × ℕ) : ℕ × ℕ := (2*p.1+1, p.2+1)

def ξ : ε ℕ → ε (ℕ × ℕ)
  | [] => [(0, 0)]
  | m::rows =>
    let t := ξ rows
    t.map Ŕ ++ (t.filter fun p => m &&& p.1 == 0).map ŕ

lemma ħ {V : Type*} [ô V] (vs : ε V) (s t : Ü V)
    (h : ∀ x ∈ vs, x ∈ s ↔ x ∈ t) : Û vs s = Û vs t := by
  unfold Û; congr 1; exact Ĺ fun x hx => by simp only [h x hx]

lemma Ŗ {V : Type*} [ô V] (G : Γ V) [Ξ G.Adj]
    (vs : ε V) (hn : vs.Nodup) {p : ℕ × ℕ} (hp : p ∈ ξ (ζ G vs)) :
    ∃ S : Ü V, S ⊆ vs.toFinset ∧ Gᶜ.IsClique (S : Set V) ∧ p = (Û vs S, S.card) := by
  induction vs generalizing p with
  | nil => simp [ζ, ξ] at hp; exact ⟨∅, by simp, by simp, by simp [hp, Û, κ]⟩
  | cons a l ih =>
    have hn' := ĺ.1 hn
    simp only [ζ, ξ, List.mem_append, List.mem_map, List.mem_filter] at hp
    rcases hp with ⟨q, hq, rfl⟩ | ⟨q, ⟨hq, hd⟩, rfl⟩
    · obtain ⟨S, hS, hI, rfl⟩ := ih hn'.2 hq
      have ha : a ∉ S := fun h => hn'.1 (Î.1 (hS h))
      exact ⟨S, by simpa using hS.trans (subset_insert a _), hI, by simp [Ŕ, Û, κ, ha]⟩
    · obtain ⟨S, hS, hI, rfl⟩ := ih hn'.2 hq
      have ha : a ∉ S := fun h => hn'.1 (Î.1 (hS h))
      have hz := (Ý l (fun x => decide (G.Adj a x)) (fun x => decide (x ∈ S))).mp (Ŝ.1 hd)
      have hi : Gᶜ.IsClique (insert a S : Ü V) := by
        rw [coe_insert, isClique_insert_of_notMem ha]
        exact ⟨hI, fun x hx => ⟨fun e => ha (e ▸ hx), fun adj => (of_decide_eq_false (hz x (Î.1 (hS hx)) (by simpa using adj))) hx⟩⟩
      have hm := ħ l (insert a S) S (fun x hx => by simp [show x ≠ a from fun e => hn'.1 (e ▸ hx)])
      refine ⟨insert a S, by simpa using insert_subset_insert a hS, hi, ?_⟩
      simp [ŕ, Û, κ, Ĳ ha] at hm ⊢; omega

lemma ð {V : Type*} [ô V] (G : Γ V) [Ξ G.Adj]
    (vs : ε V) (hn : vs.Nodup) (S : Ü V) (hS : S ⊆ vs.toFinset) (hI : Gᶜ.IsClique (S : Set V)) :
    (Û vs S, S.card) ∈ ξ (ζ G vs) := by
  induction vs generalizing S with
  | nil => have e : S = ∅ := subset_empty.mp (by simpa using hS); simp [e, ζ, ξ, Û, κ]
  | cons a l ih =>
    have hn' := ĺ.1 hn
    simp only [ζ, ξ, List.mem_append, List.mem_map, List.mem_filter]
    by_cases ha : a ∈ S
    · let T := S.erase a
      have hT : T ⊆ l.toFinset := fun x hx => by
        have m := mem_erase.mp hx; exact Î.2 ((ł.1 (Î.1 (hS m.2))).resolve_left m.1)
      have hI' := hI.subset (show (T : Set V) ⊆ (S : Set V) from erase_subset ..)
      have c := ħ l S T (fun x hx => by simp [T, show x ≠ a from fun e => hn'.1 (e ▸ hx)])
      have d : T.card + 1 = S.card := card_erase_add_one ha
      right; refine ⟨(Û l T, T.card), ⟨ih hn'.2 T hT hI', Ŝ.2 ((Ý l _ _).mpr fun x _ hx => decide_eq_false fun hm => ?_)⟩, ?_⟩
      · have b := mem_erase.mp hm; exact (hI ha b.2 b.1.symm).2 (Ă hx)
      · simp [ŕ, Û, κ, ha, d] at c ⊢; omega
    · have hT : S ⊆ l.toFinset := fun x hx =>
        Î.2 ((ł.1 (Î.1 (hS hx))).resolve_left (fun e => ha (e ▸ hx)))
      exact Or.inl ⟨_, ih hn'.2 S hT hI, by simp [Ŕ, Û, κ, ha]⟩

def δ : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, x => (x % 2) + δ n (x / 2)

def Φ (m : ℕ) : ε ℕ → ε ℕ
  | [] => []
  | x::xs => (x + m % 2) :: Φ (m / 2) xs

def μ : ε ℕ → ε ℕ
  | [] => []
  | m::Ő => δ Ő.length m :: Φ m (μ Ő)

def Ô {V : Type*} (G : Γ V) [Ξ G.Adj] (vs : ε V) (x : V) :=
  (vs.filter fun y => decide (G.Adj x y)).length

lemma ì (x : ℕ) : (2*x+1)/2 = x := by omega

lemma ė {V : Type*} (vs : ε V) (f : V → Bool) :
    δ vs.length (κ (vs.map f)) = (vs.filter f).length := by
  induction vs with | nil => rfl | cons a l ih => cases ha : f a <;> simp [δ, κ, ha, ih, ì]; omega

lemma ů {V : Type*} (vs : ε V) (f : V → Bool) (d : V → ℕ) :
    Φ (κ (vs.map f)) (vs.map d) = vs.map (fun x => d x + (f x).toNat) := by
  induction vs with | nil => rfl | cons a l ih => cases ha : f a <;> simp [Φ, κ, ha, ih, ì]

lemma É {V : Type*} (G : Γ V) [Ξ G.Adj] (vs : ε V) :
    (ζ G vs).length = vs.length := by induction vs with | nil => rfl | cons _ _ ih => simp [ζ, ih]

lemma ä {V : Type*} (G : Γ V) [Ξ G.Adj] (vs : ε V) :
    μ (ζ G vs) = vs.map (Ô G vs) := by
  induction vs with
  | nil => rfl
  | cons a l ih =>
    simp only [ζ, μ, É, ė, ih, ů, List.map_cons, List.cons.injEq]
    exact ⟨by simp [Ô], Ĺ fun x _ => by by_cases h : G.Adj a x <;> simp [Ô, h, G.adj_comm x a]⟩

lemma Ψ {V : Type*} [ô V] (G : Γ V) [Ξ G.Adj]
    {vs : ε V} (hn : vs.Nodup) (x : V) :
    Ô G vs x = (vs.toFinset.filter (G.Adj x)).card := by
  have h := List.toFinset_filter vs (fun y => decide (G.Adj x y))
  simp only [ĝ] at h
  rw [← h, ı (hn.filter _)]; rfl

def Ø {V : Type*} (G : Γ V) (A : Ü V) (k : ℕ) :=
  ∀ I ⊆ A, Gᶜ.IsClique (I : Set V) → I.card < k

lemma Ģ {V : Type*} [ô V] (G : Γ V) [Ξ G.Adj]
    (a : ε V) (x : V) :
    κ (a.map fun y => decide (G.Adj x y)) = Û a (a.toFinset.filter (G.Adj x)) := by
  unfold Û; congr 1; exact Ĺ fun y hy => by simp [hy]

lemma Λ {V : Type*} [ô V] (G : Γ V) [Ξ G.Adj]
    (ht : G.CliqueFree 3) (A : Ü V) (x : V) :
    Gᶜ.IsClique ((A.filter (G.Adj x) : Ü V) : Set V) := by
  rw [ġ]; intro y hy z hz hn
  exact Ļ ht x (À.1 hy).2 (À.1 hz).2 hn

def φ (k : ℕ) (isets : ε (ℕ × ℕ)) (cs : ε ℕ) : Bool :=
  isets.all fun p => p.2 + (cs.filter fun v => v &&& p.1 == 0).length < k

lemma Ć {V : Type*} [ô V] (G : Γ V) [Ξ G.Adj]
    (A : Ü V) (k : ℕ) (hs : Ø G A k) (b a : ε V)
    (hn : (b++a).Nodup) (d : (b++a).toFinset ⊆ A)
    (hi : Gᶜ.IsClique (b.toFinset : Set V)) :
    φ k (ξ (ζ G a)) (b.map fun x => κ (a.map fun y => decide (G.Adj x y))) := by
  rw [φ, ß]; intro q hq
  obtain ⟨hh, hb, hd⟩ := ŝ.1 hn
  obtain ⟨S, hS, hI, rfl⟩ := Ŗ G a hb hq
  let f (v : V) : Bool := κ (a.map fun y => decide (G.Adj v y)) &&& Û a S == 0
  let F := b.filter f
  have hF : ∀ x ∈ F, x ∈ b := fun x hx => (Ī.1 hx).1
  have e : ∀ x ∈ F, ∀ y ∈ S, Gᶜ.Adj x y := fun x hx y hy => by
    have hx' := Ī.1 hx; have hy' := Î.1 (hS hy)
    exact ⟨hd x hx'.1 y hy', fun ha => of_decide_eq_false
      ((Ý a _ _).mp (Ŝ.1 hx'.2) y hy' (by simpa using ha)) hy⟩
  have h : F.toFinset ∪ S ⊆ A := union_subset
    (fun x hx => d (by simp [hF x (Î.1 hx)]))
    (fun x hx => d (by simp [Î.1 (hS hx)]))
  have c : Gᶜ.IsClique ((F.toFinset ∪ S : Ü V) : Set V) := by
    rw [coe_union, IsClique, Set.pairwise_union]
    exact ⟨hi.subset fun x hx => Î.2 (hF x (Î.1 hx)), hI,
      fun x hx y hy _ => ⟨e x (Î.1 hx) y hy, (e x (Î.1 hx) y hy).symm⟩⟩
  have g : Disjoint F.toFinset S := γ4.2 fun x hx hy => (e x (Î.1 hx) x hy).ne rfl
  have w := hs _ h c
  rw [card_union_of_disjoint g, ı (hh.filter _)] at w
  simp only [ĝ, List.filter_map, List.length_map]
  change S.card + F.length < k; simpa only [F, Nat.add_comm S.card] using w

lemma Ō {α : Type*} (l : ε α) (f g : α → Bool) :
    κ (l.map f) &&& κ (l.map g) = κ (l.map fun x => f x && g x) := by
  induction l with | nil => simp [κ] | cons a l ih => simp only [List.map_cons, κ, ← Č, Nat.land_bit, ih]

lemma š {α : Type*} (l : ε α) (f g : α → Bool) :
    κ (l.map f) ||| κ (l.map g) = κ (l.map fun x => f x || g x) := by
  induction l with | nil => simp [κ] | cons a l ih => simp only [List.map_cons, κ, ← Č, Nat.lor_bit, ih]

def τ (I : ε (ℕ × ℕ)) (a : ℕ) := κ (I.map fun p => a &&& p.1 == 0)
def Þ (I : ε (ℕ × ℕ)) := κ (I.map fun _ => true)
def Ë (k : ℕ) (I : ε (ℕ × ℕ)) (acc : ε ℕ) (j : ℕ) :=
  κ (I.map fun p => decide (k ≤ p.2 + (acc.filter fun a => a &&& p.1 == 0).length + j))

lemma Ţ (k : ℕ) (I : ε (ℕ × ℕ)) (a : ε ℕ) (j : ℕ) (h : k ≤ j) :
    Ë k I a j = Þ I := by
  unfold Ë Þ; congr 1
  exact Ĺ fun p _ => by simp only [ĝ]; omega

lemma ī (k : ℕ) (I : ε (ℕ × ℕ)) (a : ℕ) (b : ε ℕ) (j : ℕ) :
    Ë k I (a::b) j = Ë k I b j ||| (τ I a &&& Ë k I b (j+1)) := by
  unfold Ë τ; rw [Ō, š]; congr 1
  exact Ĺ fun p _ => Bool.eq_iff_iff.mpr (by by_cases e : a &&& p.1 = 0 <;> (simp [e]; try omega))

def ÿ (k : ℕ) (I : ε (ℕ × ℕ)) (acc : ε ℕ) : ℕ → ℕ → ε ℕ
  | 0, _ => []
  | n+1, j => Ë k I acc j :: ÿ k I acc n (j+1)

def ŗ (u m : ℕ) : ε ℕ → ε ℕ
  | [] => []
  | a::as => (a ||| (m &&& as.headD u)) :: ŗ u m as

lemma Ř (k : ℕ) (I : ε (ℕ × ℕ)) (b : ε ℕ) (a n j : ℕ) (h : k ≤ j+n) :
    ŗ (Þ I) (τ I a) (ÿ k I b n j) = ÿ k I (a::b) n j := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    simp only [ÿ, ŗ, List.cons.injEq]
    refine ⟨?_, ih (j+1) (by omega)⟩
    rw [ī]; cases n with | zero => simp [ÿ, Ţ k I b (j+1) (by omega)] | succ n => rfl

lemma γ0 (k : ℕ) (I : ε (ℕ × ℕ)) (c : ε ℕ) (a : ℕ)
    (h : φ k I (a::c)) : τ I a &&& Ë k I c 1 = 0 := by
  apply (Ý I _ _).mpr; intro p hp e
  have b := ß.1 h p hp
  simp only [List.filter_cons, e, if_true, List.length_cons, ĝ] at b
  exact decide_eq_false (by omega)

def ù (opts : ε (ℕ × ℕ)) (u : ℕ) (ending : ε (ℕ × ℕ) → Bool) :
    ℕ → ℕ → ε (ℕ × ℕ) → ε ℕ → ε (ε (ℕ × ℕ))
  | 0, _, acc, _ => if ending acc then [acc] else []
  | fuel+1, lo, acc, st => opts.flatMap fun a =>
    if lo ≤ a.1 && a.2 &&& st.headD u == 0 then
      ù opts u ending fuel a.1 (a::acc) (ŗ u a.2 st) else []

lemma ě (g : ε (ℕ × ℕ)) (I : ε (ℕ × ℕ)) (k : ℕ) (hk : 0 < k)
    (e : ε (ℕ × ℕ) → Bool) (c d : ε (ℕ × ℕ)) (lo : ℕ)
    (hc : ∀ a ∈ c, a ∈ g) (f : ∀ a ∈ c, a.2 = τ I a.1)
    (hl : ∀ a ∈ c, lo ≤ a.1) (hs : c.Pairwise (fun a b => a.1 ≤ b.1))
    (hg : ∀ u w, c = u ++ w → φ k I ((u.reverse ++ d).map Prod.fst)) (hf : e (c.reverse ++ d)) :
    c.reverse ++ d ∈ ù g (Þ I) e c.length lo d (ÿ k I (d.map Prod.fst) k 1) := by
  induction c generalizing d lo with
  | nil => simpa [ù, hf] using hf
  | cons a rest ih =>
    simp only [List.length_cons, ù, List.mem_flatMap]
    refine ⟨a, hc a (by simp), ?_⟩
    have hd : (ÿ k I (d.map Prod.fst) k 1).headD (Þ I) = Ë k I (d.map Prod.fst) 1 := by
      cases k with | zero => omega | succ k => rfl
    have an := f a (by simp)
    have i := γ0 k I (d.map Prod.fst) a.1 (by simpa using hg [a] rest rfl)
    simp only [hl a (by simp), decide_true, Bool.true_and, an, hd, i, beq_self_eq_true, if_true,
      Ř k I (d.map Prod.fst) a.1 k 1 (by omega)]
    simpa [List.append_assoc] using ih (a::d) a.1 (fun x hx => hc x (by simp [hx]))
      (fun x hx => f x (by simp [hx])) (İ.1 hs).1 (İ.1 hs).2
      (fun u w h => by simpa [List.append_assoc] using hg (a::u) w (by simp [h]))
      (by simpa [List.append_assoc] using hf)

def χ {V : Type*} (G : Γ V) [Ξ G.Adj] (base front : ε V) :=
  front.map fun x => κ (base.map fun y => decide (G.Adj x y))

def Ä (k d : ℕ) (base : ε ℕ) : ε ℕ :=
  ((ξ base).filter fun p => d ≤ p.2 + 1 && p.2 + 1 < k).map Prod.fst

def Ľ (k d : ℕ) (base : ε ℕ) :=
  (Ä k d base).map fun x => (x, τ (ξ base) x)

def Ű (k d : ℕ) (base : ε ℕ) : ε (ε ℕ) :=
  let ending := fun cs : ε (ℕ × ℕ) => (μ (υ (cs.reverse.map Prod.fst) base)).all (d ≤ ·)
  (ù (Ľ k d base) (Þ (ξ base)) ending d 0 [] (ÿ k (ξ base) [] k 1)).map
    (fun cs => υ (cs.reverse.map Prod.fst) base)

def Õ (k d : ℕ) (b cs : ε ℕ) : Prop :=
  cs.length = d ∧ (∀ x ∈ cs, x ∈ Ä k d b) ∧ φ k (ξ b) cs = true ∧
  cs.Pairwise (· ≤ ·) ∧ (μ (υ cs b)).all (d ≤ ·) = true

lemma ľ {V : Type*} [ô V] (G : Γ V) [Ξ G.Adj]
    (A : Ü V) (k d : ℕ) (ht : G.CliqueFree 3) (hs : Ø G A k)
    (r : V) (c b : ε V) (hn : (r::c++b).Nodup)
    (j : (r::c++b).toFinset = A) (hd : c.length = d)
    (ha : ∀ x ∈ c, G.Adj r x) (hb : ∀ x ∈ b, ¬ G.Adj r x)
    (l : ∀ x ∈ c, d ≤ Ô G b x + 1 ∧ Ô G b x + 1 < k)
    (B : ∀ x ∈ A, d ≤ (A.filter (G.Adj x)).card)
    (i : (χ G b c).Pairwise (· ≤ ·)) :
    let cs := χ G b c
    Õ k d (ζ G b) cs ∧ ζ G (r::c++b) = υ cs (ζ G b) ∧
    ζ G (r::c++b) ∈ Ű k d (ζ G b) := by
  intro cs
  have split := Ē G r c b ha hb ht
  change ζ G (r::c++b) = υ cs (ζ G b) at split
  have p := (ŝ.1 (ĺ.1 hn).2).2.1
  have hc : ∀ s ∈ cs, s ∈ Ä k d (ζ G b) := fun s mem => by
    obtain ⟨x, hx, rfl⟩ := ã.1 mem
    let S := b.toFinset.filter (G.Adj x)
    have D := ð G b p S (filter_subset ..) (Λ G ht _ x)
    have m := l x hx; rw [Ψ G p] at m
    change κ (b.map fun y => decide (G.Adj x y)) ∈ _
    rw [Ģ]
    exact ã.2 ⟨_, Ī.2 ⟨D, by simpa [S] using m⟩, rfl⟩
  have f : ∀ u w, cs = u ++ w → φ k (ξ (ζ G b)) u := fun u w h => by
    let sl := c.take u.length
    have hu : χ G b sl = u := by
      change (c.take u.length).map _ = u
      rw [List.map_take, show c.map _ = u ++ w from h, List.take_left]
    have q := (List.take_sublist u.length c).append (List.Sublist.refl b)
    have v : (sl ++ b).Nodup := (ĺ.1 hn).2.sublist q
    have C : (sl ++ b).toFinset ⊆ A := fun x hx => by
      rw [← j]; exact Î.2 (List.mem_cons_of_mem _ (q.subset (Î.1 hx)))
    have ha' : ∀ x ∈ sl, G.Adj r x := fun x hx => ha x ((List.take_sublist u.length c).subset hx)
    have t : Gᶜ.IsClique (sl.toFinset : Set V) := by
      rw [ġ]; intro x hx y hy hxy
      exact Ļ ht r (ha' x (Î.1 hx)) (ha' y (Î.1 hy)) hxy
    rw [← hu]; exact Ć G A k hs sl b v C t
  have g : (μ (υ cs (ζ G b))).all (d ≤ ·) = true := by
    rw [← split, ä, ß]; intro n hh
    obtain ⟨x, hx, rfl⟩ := ã.1 hh
    simpa only [ĝ, Ψ G hn, j] using B x (j ▸ Î.2 hx)
  have z : cs.length = d := by simp [cs, χ, hd]
  refine ⟨⟨z, hc, f cs [] (by simp), i, g⟩, split, ?_⟩
  let base' := ζ G b
  let e (x : ℕ) := (x, τ (ξ base') x)
  let ts := cs.map e
  have o (ss : ε ℕ) : (ss.map e).map Prod.fst = ss := by simp [e, Function.comp_def]
  have tg : ∀ a ∈ ts, a ∈ Ľ k d base' := fun a ma => by
    obtain ⟨x, hx, rfl⟩ := ã.1 ma; exact ã.2 ⟨x, hc x hx, rfl⟩
  have gg : ∀ u w, ts = u ++ w → φ k (ξ base') (u.reverse.map Prod.fst) := fun u w h => by
    let sl := cs.take u.length
    have hu : sl.map e = u := by
      change (cs.take u.length).map e = u
      rw [List.map_take, show cs.map e = u ++ w from h, List.take_left]
    rw [← hu, List.map_reverse, o]
    simpa [φ] using f sl (cs.drop u.length) (List.take_append_drop u.length cs).symm
  rw [split]; apply ã.2; refine ⟨ts.reverse, ?_, by simp [ts, o]⟩
  have hk : 0 < k := hs ∅ (by simp) (by simp)
  simpa only [List.append_nil, show ts.length = d by simp [ts, z], List.map_nil] using
    ě (Ľ k d base') (ξ base') k hk _ ts [] 0 tg
      (fun a ha => by obtain ⟨x, _, rfl⟩ := ã.1 ha; rfl) (by simp) (List.pairwise_map.mpr i)
      (by simpa using gg) (by simpa only [List.append_nil, List.reverse_reverse, ts, o, base'] using g)

def í (norm : ε ℕ → ε ℕ) : ℕ → ℕ → ℕ → ε (ε ℕ)
  | 0, _, _ => []
  | k+1, n, cap => if n = 0 then [[]] else
    ((List.range (min cap (min k (n-1)) + 1)).flatMap fun d =>
      (í norm k (n-1-d) (k-1)).flatMap fun base => (Ű (k+1) d base).map norm).eraseDups

lemma Ę {V : Type*} [ô V] (G : Γ V) [Ξ G.Adj]
    (N : Ü V) (e : ε V) :
    ∃ l : ε V, l.Nodup ∧ l.toFinset = N ∧ (χ G e l).Pairwise (· ≤ ·) := by
  let f (x : V) := κ (e.map fun y => decide (G.Adj x y))
  let d (a b : V) := decide (f a ≤ f b)
  let l := N.toList.mergeSort d
  have h := List.mergeSort_perm N.toList d
  refine ⟨l, h.nodup_iff.mpr N.nodup_toList, by ext x; simp [l], ?_⟩
  have i (a b c) : d a b → d b c → d a c := by simp only [d, ĝ]; omega
  have g (a b) : d a b || d b a := by simp [d, le_total]
  apply List.pairwise_map.mpr
  simpa only [d, ĝ] using List.pairwise_mergeSort i g N.toList

lemma ğ {V : Type*} [ô V] (G : Γ V) [Ξ G.Adj]
    (ht : G.CliqueFree 3) (k : ℕ) (A : Ü V) (v : A.Nonempty) (l : ℕ) (hs : Ø G A (k+1))
    (hu : ∃ x ∈ A, (A.filter (G.Adj x)).card ≤ l) :
    ∃ (r : V) (N B : Ü V) (d : ℕ), r ∈ A ∧ N = A.filter (G.Adj r) ∧ B = A \ insert r N ∧ d = N.card ∧
      d ≤ l ∧ d ≤ k ∧ B.card + d + 1 = A.card ∧ Ø G B k ∧
      ∀ (a : ε V), a.Nodup → a.toFinset = B →
        ∃ (vs : ε V) (cs : ε ℕ), vs.Nodup ∧ vs.toFinset = A ∧
          Õ (k+1) d (ζ G a) cs ∧ ζ G vs = υ cs (ζ G a) ∧
          ζ G vs ∈ Ű (k+1) d (ζ G a) := by
  obtain ⟨r, hr, hmin⟩ := A.exists_min_image (fun x => (A.filter (G.Adj x)).card) v
  let N := A.filter (G.Adj r); let B := A \ insert r N; let d := N.card
  have p : r ∉ N := by simp [N]
  have f : N ⊆ A := filter_subset ..; have t : B ⊆ A := sdiff_subset
  have hu' : d ≤ l := by obtain ⟨x, hx, hh⟩ := hu; exact (hmin x hx).trans hh
  have u : d ≤ k := Nat.le_of_lt_succ (hs N f (Λ G ht A r))
  have m : B.card + d + 1 = A.card := by
    have hh := card_sdiff_add_card_eq_card (insert_subset hr f); rw [Ĳ p] at hh; omega
  have rB : r ∉ B := by simp [B]
  have c : ∀ x ∈ B, ¬ G.Adj r x := fun x hx ha =>
    (ŏ.1 hx).2 (mem_insert_of_mem (À.2 ⟨(ŏ.1 hx).1, ha⟩))
  have q : Ø G B k := fun S hS hI => by
    have rn : r ∉ S := fun h => rB (hS h)
    have n : Gᶜ.IsClique (insert r S : Ü V) := by
      rw [coe_insert, isClique_insert_of_notMem rn]
      exact ⟨hI, fun x hx => ⟨fun e => rn (e ▸ hx), c x (hS hx)⟩⟩
    have hh := hs (insert r S) (insert_subset hr (hS.trans t)) n
    rw [Ĳ rn] at hh; omega
  refine ⟨r, N, B, d, hr, rfl, rfl, rfl, hu', u, m, q, fun a hbn hb => ?_⟩
  obtain ⟨front, hfn, hf, sorted_⟩ := Ę G N a
  have ha : ∀ x ∈ front, G.Adj r x := fun x hx => (À.1 (hf ▸ Î.2 hx)).2
  have i : ∀ x ∈ a, ¬ G.Adj r x := fun x hx => c x (hb ▸ Î.2 hx)
  have s : front.length = d := by rw [← ı hfn, hf]
  have b : (r::front++a).Nodup := ĺ.2
    ⟨by change r ∉ front++a; rw [List.mem_append, not_or]
        exact ⟨fun h => p (hf ▸ Î.2 h), fun h => rB (hb ▸ Î.2 h)⟩,
     ŝ.2 ⟨hfn, hbn, fun x hx y hy e => i y hy (e ▸ ha x hx)⟩⟩
  have g : (r::front++a).toFinset = A := by
    ext x; simp only [List.toFinset_cons, List.toFinset_append, hf, hb, B, mem_insert, mem_union, mem_sdiff]
    have h1 : x = r → x ∈ A := fun h => h ▸ hr
    have h2 : x ∈ N → x ∈ A := fun h => f h
    grind
  have j : ∀ x ∈ front, d ≤ Ô G a x + 1 ∧ Ô G a x + 1 < k+1 := fun x hx => by
    have xN : x ∈ N := hf ▸ Î.2 hx
    have o := ha x hx
    have eq : A.filter (G.Adj x) = insert r (B.filter (G.Adj x)) := by
      ext y; simp only [mem_filter, mem_insert, mem_sdiff, B]
      constructor
      · rintro ⟨yA, xy⟩
        by_cases yr : y = r
        · exact Or.inl yr
        · exact Or.inr ⟨⟨yA, not_or.mpr ⟨yr, fun yN => Ļ ht r o (À.1 yN).2 xy.ne xy⟩⟩, xy⟩
      · rintro (rfl | ⟨⟨yA, _⟩, xy⟩)
        · exact ⟨hr, o.symm⟩
        · exact ⟨yA, xy⟩
    have mm := hmin x (f xN); have mx := hs (A.filter (G.Adj x)) (filter_subset ..) (Λ G ht A x)
    rw [eq, Ĳ (fun h => rB (À.1 h).1)] at mm mx
    rw [Ψ G hbn, hb]; exact ⟨mm, mx⟩
  obtain ⟨hcs, enc, gr⟩ := ľ G A (k+1) d ht hs r front a b g s ha i j hmin sorted_
  exact ⟨r::front++a, χ G a front, b, g, hcs, enc, gr⟩

lemma Ā {V : Type*} [ô V] (G : Γ V) [Ξ G.Adj]
    (ht : G.CliqueFree 3) (c : ε ℕ → ε ℕ)
    (e : ∀ l : ε V, ∃ l' : ε V, l'.Perm l ∧ ζ G l' = c (ζ G l))
    (k : ℕ) (A : Ü V) (a : ℕ) (hs : Ø G A k)
    (hu : A.Nonempty → ∃ x ∈ A, (A.filter (G.Adj x)).card ≤ a) :
    ∃ vs : ε V, vs.Nodup ∧ vs.toFinset = A ∧ ζ G vs ∈ í c k A.card a := by
  induction k generalizing A a with
  | zero => have h := hs ∅ (by simp) (by simp); simp at h
  | succ k ih =>
    by_cases empty : A = ∅
    · subst A; exact ⟨[], by simp, by simp, by simp [ζ, í]⟩
    have b := nonempty_iff_ne_empty.mpr empty
    obtain ⟨_, _, B, d, _, _, _, _, hu', hdk, hBcard, noK, hmk⟩ := ğ G ht k A b a hs (hu b)
    obtain ⟨base, hbn, hb, cls⟩ := ih B (k-1) noK (fun ⟨x, hx⟩ => by
      have := noK (B.filter (G.Adj x)) (filter_subset ..) (Λ G ht B x); exact ⟨x, hx, by omega⟩)
    obtain ⟨vs, cs, nodup, cover, _, _, grown⟩ := hmk base hbn hb
    obtain ⟨l, hperm, heq⟩ := e vs
    refine ⟨l, hperm.nodup_iff.mpr nodup, by rw [← cover]; ext x; exact List.mem_toFinset.trans (hperm.mem_iff.trans List.mem_toFinset.symm), ?_⟩
    rw [heq, í, if_neg (card_ne_zero.mpr b)]
    exact List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨d, List.mem_range.mpr (by omega),
      List.mem_flatMap.mpr ⟨ζ G base, by simpa only [show A.card-1-d = B.card by omega] using cls,
        ã.2 ⟨_, grown, rfl⟩⟩⟩)

def Ò {α : Type*} : ℕ → ε α → ε α
  | 0, x::y::xs => y::x::xs
  | i+1, x::xs => x::Ò i xs
  | _, l => l

lemma ţ {α : Type*} (i : ℕ) (l : ε α) : (Ò i l).Perm l := by
  induction i generalizing l with
  | zero => cases l with | nil => rfl | cons a l => cases l with | nil => rfl | cons b l => exact List.Perm.swap a b l
  | succ i ih => cases l with | nil => rfl | cons a l => exact List.Perm.cons a (ih l)

def ú : ℕ → ℕ → ℕ
  | 0, x => 4*(x/4)+2*(x%2)+((x/2)%2)
  | i+1, x => 2*ú i (x/2)+x%2

lemma Ť (i : ℕ) (l : ε Bool) (h : i+2 ≤ l.length) :
    κ (Ò i l) = ú i (κ l) := by
  induction i generalizing l with
  | zero =>
    obtain ⟨a, b, l, rfl⟩ : ∃ a b t, l = a::b::t := by
      cases l with | nil => simp at h | cons a l => cases l with | nil => simp at h | cons b t => exact ⟨_,_,_,rfl⟩
    cases a <;> cases b <;> simp [Ò, κ, ú] <;> omega
  | succ i ih =>
    cases l with
    | nil => simp at h
    | cons a t => have e := ih t (by simp at h; omega); cases a <;> simp [Ò, κ, ú, ì, e]

lemma ű {α β : Type*} (f : α → β) (i : ℕ) (l : ε α) :
    (Ò i l).map f = Ò i (l.map f) := by
  induction i generalizing l with
  | zero => cases l with | nil => rfl | cons a l => cases l <;> rfl
  | succ i ih => cases l with | nil => rfl | cons a l => simp [Ò, ih]

def û : ℕ → ε ℕ → ε ℕ
  | 0, p::q::rs => (p%2+2*q)::(p/2)::rs
  | i+1, p::rs => ú i p :: û i rs
  | _, l => l

lemma ń {V : Type*} (G : Γ V) [Ξ G.Adj]
    (i : ℕ) (l : ε V) (h : i+2 ≤ l.length) : ζ G (Ò i l) = û i (ζ G l) := by
  induction i generalizing l with
  | zero =>
    obtain ⟨a, b, t, rfl⟩ : ∃ a b t, l = a::b::t := by
      cases l with | nil => simp at h | cons a l => cases l with | nil => simp at h | cons b t => exact ⟨_,_,_,rfl⟩
    by_cases adj : G.Adj a b <;> simp [Ò, û, ζ, κ, adj, G.adj_comm b a, Nat.add_comm]; omega
  | succ i ih =>
    cases l with
    | nil => simp at h
    | cons a t =>
      have hi : i+2 ≤ t.length := by simp at h; omega
      simp only [Ò, ζ, ű, û, List.cons.injEq]
      exact ⟨Ť i _ (by simpa using hi), ih t hi⟩

def å (swaps rows : ε ℕ) :=
  swaps.foldl (fun l i => if i+2 ≤ l.length then û i l else l) rows

lemma á {V : Type*} (G : Γ V) [Ξ G.Adj]
    (a : ε ℕ) (l : ε V) : ∃ l', l'.Perm l ∧ ζ G l' = å a (ζ G l) := by
  induction a generalizing l with
  | nil => exact ⟨l, .refl _, rfl⟩
  | cons i is ih =>
    by_cases hi : i+2 ≤ l.length
    · obtain ⟨t, ht, he⟩ := ih (Ò i l)
      exact ⟨t, ht.trans (ţ ..), by simpa [å, É, hi, ń G i l hi] using he⟩
    · simpa [å, É, hi] using ih l

lemma Ù (g : ε ℕ) : (μ g).length = g.length := by
  have b (xs : ε ℕ) (m : ℕ) : (Φ m xs).length = xs.length := by
    induction xs generalizing m with | nil => rfl | cons a xs ih => simp [Φ, ih]
  induction g with | nil => rfl | cons a g ih => simp [μ, b, ih]

lemma Ų (xs : ε ℕ) (m : ℕ) : (Φ m xs).sum = xs.sum + δ xs.length m := by
  induction xs generalizing m with | nil => rfl | cons a xs ih => simp [Φ, δ, ih]; omega

def ν : ε ℕ → ℕ
  | [] => 0
  | m::t => δ t.length m + ν t

lemma ť (a : ε ℕ) : (μ a).sum = 2 * ν a := by
  induction a with | nil => rfl | cons m t ih => simp [μ, ν, Ų, Ù, ih]; omega

lemma Ņ (n a j : ℕ) : δ (j+n) (2^j*a) = δ n a := by
  induction j with
  | zero => simp
  | succ j ih => rw [Nat.succ_add, δ, show 2^(j+1)*a = 2*(2^j*a) by rw [pow_succ]; ring]; simp [ih]

lemma ř (d n : ℕ) : δ (d+n) (2^d-1) = d := by
  induction d with
  | zero =>
    have h (t : ℕ) : δ t 0 = 0 := by induction t with | zero => rfl | succ k ih => simp [δ, ih]
    simp [h]
  | succ d ih =>
    have hp : 0 < 2^d := Nat.two_pow_pos _
    rw [Nat.succ_add, δ, show 2^(d+1)-1 = 2*(2^d-1)+1 by rw [pow_succ]; omega, ì, ih]; omega

lemma Ú (xs : ε ℕ) : (Δ xs).length = xs.length := by
  induction xs with | nil => rfl | cons a xs ih => simp [Δ, ih]

lemma Æ (xs b : ε ℕ) : ν (υ xs b) =
    xs.length + (xs.map (δ b.length)).sum + ν b := by
  have h (ls : ε ℕ) : ν (Δ ls ++ b) = (ls.map (δ b.length)).sum + ν b := by
    induction ls with
    | nil => simp [Δ]
    | cons a ls ih => simp [Δ, ν, Ú, Ņ, ih, Nat.add_assoc]
  simp [υ, ν, Ú, ř, h, Nat.add_assoc]

lemma ü (b : ε ℕ) {a : ℕ × ℕ} (ha : a ∈ ξ b) :
    δ b.length a.1 = a.2 := by
  induction b generalizing a with
  | nil => obtain rfl := List.mem_singleton.mp ha; rfl
  | cons m b ih =>
    simp only [ξ, List.mem_append, List.mem_map, List.mem_filter] at ha
    rcases ha with ⟨t, ht, rfl⟩ | ⟨t, ⟨ht, _⟩, rfl⟩
    · simp [Ŕ, δ, ih ht]
    · simp [ŕ, δ, ì, ih ht]; omega



def θ : ℕ → ℕ → ε ℕ
  | 0, _ => []
  | n+1, z => (z % 16) :: θ n (z / 16)

abbrev ñ := (ℕ × ℕ) × ℕ

def æ (base : ℕ) : ε (ℕ × ℕ) → ℕ → ε ñ
  | [], _ => []
  | p :: ps, z =>
    if base == 0 then (p, 1) :: æ base ps 0
    else
      let w := z % base
      if w == 0 then æ base ps (z / base) else (p, w) :: æ base ps (z / base)

lemma ņ (a : ℕ) (xs : ε (ℕ × ℕ)) (z : ℕ) :
    ∀ w ∈ æ a xs z, w.1 ∈ xs := by
  induction xs generalizing z with
  | nil => simp [æ]
  | cons p ps ih =>
    intro w hw; simp only [æ] at hw
    split at hw
    · rcases ł.1 hw with rfl | h
      · exact .head _
      · exact .tail _ (ih 0 w h)
    · split at hw
      · exact .tail _ (ih (z / a) w hw)
      · rcases ł.1 hw with rfl | h
        · exact .head _
        · exact .tail _ (ih (z / a) w h)

def ó (b : ε ℕ) (base minSz z : ℕ) : ε ñ :=
  æ base ((ξ b).filter (fun p => minSz ≤ p.2)) z

lemma Ω (b : ε ℕ) (base minSz z : ℕ) :
    ∀ w ∈ ó b base minSz z, w.1 ∈ ξ b := fun w hw =>
  (Ī.1 (ņ base _ z w hw)).1

def Ö (W : ε ñ) (x : ℕ) : ℕ :=
  ((W.filter (fun w => x &&& w.1.1 == 0)).map Prod.snd).sum

def é (k : ℕ) (W : ε ñ) : ℕ :=
  (W.map fun w => (k - 1 - w.1.2) * w.2).sum

def Í (f : ℕ → Bool) (x : ℕ) := (f x).toNat

def ψ (k : ℕ) (b : ε ℕ) (U : ε ℕ) (d : ℕ) (f : ℕ → Bool)
    (cap budget ew xw low : ℕ) (W : ε ñ) : Bool :=
  U.all (fun x => decide (low ≤ δ b.length x * ew + Í f x * xw + Ö W x)) &&
  decide (budget * ew + cap * xw + é k W < d * low)

lemma ĳ (w : ñ) (W : ε ñ) (cs : ε ℕ) :
    (cs.map (Ö (w::W))).sum =
    (cs.filter (fun x => x &&& w.1.1 == 0)).length * w.2 + (cs.map (Ö W)).sum := by
  induction cs with
  | nil => simp
  | cons x cs ih =>
    by_cases e : x &&& w.1.1 = 0 <;> simp [Ö, e, Nat.succ_mul] at ih ⊢ <;> omega

lemma Ň (k : ℕ) (b cs : ε ℕ) (W : ε ñ)
    (a : ∀ w ∈ W, w.1 ∈ ξ b) (c : φ k (ξ b) cs = true) :
    (cs.map (Ö W)).sum ≤ é k W := by
  induction W with
  | nil => have h : Ö [] = fun _ => 0 := rfl; simp [h, é]
  | cons w W ih =>
    have d := ih (fun t ht => a t (.tail _ ht))
    have hm := Ă (ß.1 c w.1 (a w (.head _)))
    have lh := Nat.mul_le_mul_right w.2 (show (cs.filter (fun x => x &&& w.1.1 == 0)).length ≤ k - 1 - w.1.2 by omega)
    rw [ĳ]; change _ ≤ (k - 1 - w.1.2) * w.2 + é k W; omega

lemma ň (b : ε ℕ) (f : ℕ → Bool) (ew xw low : ℕ) (W : ε ñ)
    (cs : ε ℕ) (h : ∀ x ∈ cs, low ≤ δ b.length x * ew + Í f x * xw + Ö W x) :
    cs.length * low ≤ (cs.map (δ b.length)).sum * ew +
      (cs.map (Í f)).sum * xw + (cs.map (Ö W)).sum := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    have hh := ih (fun x hx => h x (.tail _ hx)); have hc := h c (.head _)
    simp only [List.length_cons, Nat.succ_mul, List.map_cons, List.sum_cons, Nat.add_mul]; omega

lemma Ě (k : ℕ) (b cs U : ε ℕ) (d : ℕ)
    (i : cs.length = d) (h : ∀ x ∈ cs, x ∈ U) (g : φ k (ξ b) cs = true)
    (f : ℕ → Bool) (cap budget ew xw low : ℕ) (W : ε ñ)
    (a : ∀ w ∈ W, w.1 ∈ ξ b)
    (c : ψ k b U d f cap budget ew xw low W = true)
    (l : (cs.map (δ b.length)).sum * ew ≤ budget * ew)
    (j : (cs.map (Í f)).sum ≤ cap) : False := by
  obtain ⟨opts, last⟩ := ŭ.1 c
  have m := Ň k b cs W a g
  have e := ň b f ew xw low W cs (fun x hx => Ă (ß.1 opts x (h x hx)))
  have he := l
  have hf := Nat.mul_le_mul_right xw j
  have hl := Ă last
  rw [i] at e; omega

lemma Ê (b cs : ε ℕ) (d maxE : ℕ) (a : Õ 6 d b cs)
    (f : ℕ → Bool) (cap ew xw low : ℕ) (W : ε ñ) (c : ∀ w ∈ W, w.1 ∈ ξ b)
    (e : ψ 6 b (Ä 6 d b) d f cap (maxE - ν b - d) ew xw low W = true)
    (g : (cs.map (Í f)).sum ≤ cap) : maxE + 1 ≤ ν (υ cs b) := by
  by_contra! hlt
  have h : (cs.map (δ b.length)).sum ≤ maxE - ν b - d := by
    have := Æ cs b; rw [a.1] at this; omega
  exact Ě 6 b cs (Ä 6 d b) d a.1 a.2.1 a.2.2.1 f cap (maxE - ν b - d) ew xw low W c e (Nat.mul_le_mul_right ew h) g

lemma č (f : ℕ → Bool) (cs : ε ℕ) :
    (cs.map (Í f)).sum + (cs.map (Í (fun x => !(f x)))).sum = cs.length := by
  induction cs with | nil => rfl | cons c cs ih => cases eq : f c <;> simp [Í, eq] at ih ⊢ <;> omega

lemma Ì (cs : ε ℕ) : (cs.map (Í (fun _ => false))).sum ≤ 0 := by
  induction cs with | nil => exact Nat.le_refl 0 | cons _ cs ih => simpa [Í] using ih



def σ : ε ℕ := [3, 2, 6, 3, 2, 2, 1, 0]
def Ó : ε ℕ := [3, 12, 9, 3, 2, 2, 1, 0]
def Ĕ : ε ℕ := [3, 2, 2, 1, 0]
def Ŧ : ε ℕ := [3, 2, 1, 0]
def ŧ : ε ℕ := [1, 1, 1, 0]

def ų : ε (ε ℕ × ε ℕ) := [
  ([1,2,1,0],θ 1 0x2),
  (1::2::Ĕ,θ 2 0x42),
  (1::4::Ĕ,θ 4 0x4523),
  (1::8::Ĕ,θ 6 0x453234),
  (1::9::Ĕ,θ 2 0x42),
  (1::12::Ĕ,θ 8 0x45342345),
  (1::16::Ĕ,θ 8 0x45342345),
  (1::17::Ĕ,θ 4 0x4523),
  (1::18::Ĕ,θ 6 0x453234),
  (3::2::2::Ŧ,θ 18 0x453452341234501234),
  (3::2::4::Ŧ,θ 17 0x45345234123450123),
  (3::2::6::Ŧ,θ 16 0x3423451234012345),
  (3::2::10::ŧ,θ 16 0x3423451234501234),
  (3::4::8::Ŧ,θ 15 0x453452341234012),
  (3::4::9::ŧ,θ 8 0x52312012),
  (3::4::9::Ŧ,θ 14 0x34234512301234),
  (3::4::9::Ĕ,θ 2 0x53),
  (3::8::8::Ŧ,θ 14 0x45345234123012),
  (3::8::9::ŧ,θ 12 0x234512012345),
  (3::8::9::Ŧ,θ 13 0x3423451230123),
  (3::8::17::Ĕ,θ 4 0x5634),
  (3::10::8::ŧ,θ 11 0x32341230123),
  (3::10::10::ŧ,θ 12 0x545342123012),
  (3::12::8::Ŧ,θ 10 0x3234123012),
  ([3,12,9,1,0,1,0],θ 1 0x3),
  (3::12::17::Ĕ,θ 2 0x64),
  (3::16::9::ŧ,θ 5 0x23450),
  (3::16::18::Ĕ,θ 6 0x564345),
  (3::18::10::ŧ,θ 7 0x5453451),
  (3::18::18::Ĕ,θ 4 0x6453),
  (3::24::16::Ĕ,θ 9 0x564534561),
  (3::24::17::Ĕ,θ 7 0x6456341),
  (3::24::18::Ĕ,θ 9 0x654563451),
  (7::24::66::137::Ó,θ 13 0x9a78453452340),
  (7::24::130::145::Ó,θ 16 0x9a87894534523450),
  (7::24::146::145::Ó,θ 3 0x975),
  (7::24::194::129::σ,θ 3 0xa82),
  (7::24::194::129::Ó,θ 19 0x9a89789a54534523450),
  (7::24::194::137::σ,θ 3 0xa82),
  (7::24::194::137::Ó,θ 48 0xa89786756789a45678934567234567812345678901234567),
  (7::24::194::145::Ó,θ 47 0xa89786756789a4567893456782345678123456780123456),
  (7::36::132::146::σ,θ 2 0x64),
  (7::36::140::146::σ,θ 2 0x64),
  (7::36::196::130::σ,θ 5 0xa8642),
  (7::36::196::134::σ,θ 5 0xa8642),
  (7::36::196::146::σ,θ 2 0x64),
  (7::260::140::144::σ,θ 16 0x9876534567891230),
  (7::260::140::145::σ,θ 34 0x9a89789a67856784563452312345601234),
  (7::260::140::146::σ,θ 19 0x9a86789434523410123),
  (7::260::268::145::σ,θ 32 0xa8645345678923456789a10123456789),
  (7::260::268::145::Ó,θ 3 0x975),
  (7::264::146::144::σ,θ 18 0x987675345678912340),
  (7::264::146::145::σ,θ 21 0x9a8678943456234101234),
  (7::264::146::146::σ,θ 32 0x9a89789a678567845634523123450123),
  (7::264::274::146::σ,θ 32 0x9a89789a678567845634523123450123),
  (7::280::146::144::σ,θ 27 0x9a89789a678956789a456789212),
  (7::280::146::146::σ,θ 3 0x641),
  (7::280::194::129::σ,θ 30 0x9a8789678567456345212345601234),
  (7::280::194::144::σ,θ 27 0x9a89789a678956789a456789212),
  (7::280::194::145::σ,θ 27 0x9a89789a678956789a456789212),
  (7::280::194::146::σ,θ 23 0xa989a678943452345120123),
  (7::280::274::146::σ,θ 6 0xa86421),
  (7::292::196::130::σ,θ 28 0x9a87896785674563452123450123),
  (7::292::196::134::σ,θ 2 0x64),
  (7::292::196::144::σ,θ 29 0xa9a89a789a678956789a456789212),
  (7::292::196::145::σ,θ 25 0xa989a67894345234561201234),
  (7::292::196::146::σ,θ 29 0xa9a89a789a678956789a456789212),
  (7::292::268::145::σ,θ 4 0xa821),
  (7::292::268::145::Ó,θ 3 0x975),
  (7::384::258::134::σ,θ 20 0x98976543456789a12301),
  (7::384::258::134::Ó,θ 23 0x8456789a345678923456780),
  (7::384::260::137::σ,θ 22 0x989767543456789a123401),
  (7::384::260::145::Ó,θ 27 0xa89a7456789a345678923456780),
  (7::384::264::137::Ó,θ 28 0xa8978456789a3456789234567890),
  (7::384::268::137::σ,θ 27 0x9a89789a6789a56789a456789a2),
  (7::384::268::137::Ó,θ 32 0xa989a789678567456345234512340123),
  (7::384::268::145::σ,θ 27 0x9a89789a6789a56789a456789a2),
  (7::384::268::145::Ó,θ 35 0xa989a789678956745673452345123450123),
  (7::384::274::146::σ,θ 29 0xa9a89a789a6789a56789a456789a2),
  (7::384::274::148::Ó,θ 28 0xa9a89a7896789a56789a456789a2),
  (7::384::276::145::Ó,θ 26 0xa989a789a6789a56789456789a),
  (7::388::258::134::σ,θ 32 0x9a878967856745634523412345601234),
  (7::388::260::137::σ,θ 25 0x9a896789a4534562341201234),
  (7::388::260::145::Ó,θ 23 0x8789a678543456789a23401),
  (7::388::264::137::Ó,θ 22 0x878967543456789a234501),
  (7::388::268::137::σ,θ 4 0xa821),
  (7::388::268::145::σ,θ 27 0x9a89789a6789a56789a456789a2),
  (7::388::268::145::Ó,θ 3 0x975),
  (7::388::274::146::σ,θ 26 0x9a89789a6789a56789a456789a),
  (7::388::274::148::Ó,θ 29 0xa9a89a7896789a56789a456789a12),
  (7::388::276::145::Ó,θ 27 0xa989a789a6789a56789456789a1),
  (7::392::258::134::σ,θ 23 0x9a896789a45345234120123),
  (7::392::260::137::σ,θ 30 0x9a8789678567456345234123450123),
  (7::392::268::137::σ,θ 7 0xa864212),
  (7::392::268::145::σ,θ 27 0xa9a89a6789a4534523451230123),
  (7::392::274::146::σ,θ 29 0xa9a89a789a6789a56789a456789a2),
  (15::304::164::162::82::3::2::9::ŧ,θ 33 0xa9786756345623456789123456789a012),
  (15::304::196::138::73::1::6::Ĕ,θ 6 0xa82312),
  (15::584::392::268::145::σ,θ 2 0x75)
]
def Ŵ (g : ε ℕ) : ε ℕ := match ų.find? (fun p => p.1 == g) with | some p => p.2 | none => []

def Ï (g : ε ℕ) := å (Ŵ g) g

def Ð : ε ℕ := 15::560::388::274::146::σ
def Θ : ε ℕ := 7::24::130::145::σ

def Ĩ : ε (ε ℕ × ε ℕ) := [
  (3::128::146::σ,[]),
  (3::128::145::σ,θ 2 0x35),
  (3::64::140::σ,[]),
  (3::192::144::σ,[]),
  (3::192::136::σ,θ 20 0x2346789123780126715),
  (3::192::132::σ,θ 18 0x234678912378012671),
  (3::192::130::σ,[]),
  (3::192::129::σ,θ 2 0x35),
  (3::32::76::σ,θ 2 0x79),
  (3::16::50::σ,θ 24 0x456789345678456734564534),
  (3::144::144::σ,θ 17 0x2346891237801265),
  (3::8::49::σ,θ 26 0x45678934567845673456345343),
  (3::136::144::σ,θ 15 0x234689123780126),
  (3::24::48::σ,θ 33 0x456789345678456734562451340231201),
  (3::4::137::σ,θ 26 0x45678934567845673456345343),
  (3::4::73::σ,θ 28 0x3456789345678345673456345343),
  (3::132::144::σ,θ 3 0x179),
  (3::132::129::σ,[]),
  (3::68::136::σ,[]),
  (3::196::128::σ,θ 3 0x179),
  (3::36::72::σ,θ 2 0x79),
  (3::12::129::σ,θ 25 0x4234567891234567012345678),
  (3::12::65::σ,θ 27 0x423456789123456780123456789),
  (3::12::33::σ,θ 30 0x12345678901234567801234567146),
  (3::12::17::σ,θ 28 0x1234567890123456780123457146),
  (3::12::9::σ,θ 25 0x8978678956784567893456781),
  (3::2::134::σ,θ 24 0x456789345678456734564534),
  (3::2::70::σ,θ 26 0x34567893456783456734564534),
  (3::130::144::σ,θ 5 0x13579),
  (3::130::130::σ,θ 2 0x35),
  (3::66::132::σ,θ 2 0x35),
  (3::194::128::σ,θ 5 0x13579),
  (3::34::68::σ,θ 4 0x3579),
  (3::18::130::σ,θ 24 0x456789345678456734564534),
  (3::18::66::σ,θ 26 0x34567893456783456734564534),
  (3::18::34::σ,θ 32 0x1234567890123456780123456714635),
  (3::18::18::σ,θ 30 0x123456789012345678012345714635),
  (3::128::144::Ó,θ 15 0x23456783765432),
  (3::64::136::Ó,θ 14 0x2345685765432),
  (3::192::128::Ó,θ 19 0x8978678942341234012),
  (3::8::9::Ó,θ 31 0x345678934567834567345634523423),
  (3::4::17::Ó,θ 28 0x345678945678345674563453423),
  (3::2::6::Ó,θ 27 0x12345678912345678012345674)
]

def γ14 : ε (ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (14,129,801,0,0x0),
  (14,193,769,0,0x0),
  (14,513,2241,75,0xdecdbcdabc9ab89a789656789a4567893456789abcde23456789abc1234560123456789abcd),
  (14,545,2177,0,0x0),
  (97,1026,2310,15,0xdecbcd897896784),
  (97,1034,2306,15,0xdecbcd897896784),
  (97,1538,2054,16,0xdecbcd8978967842),
  (97,1546,2050,77,0xdecbcdabc9ab89a789a656789abc456789abc3456789abc23456789ab1234567890123456789a),
  (129,142,800,18,0xa987653456789a1230),
  (132,800,1169,68,0xedecdebcdeabcd9abcde89abcd789678956789456789345678923456789123401234),
  (132,804,1041,65,0xdecdbcdeabcd9abcde89abcd78967856789456789345678923456789123401234),
  (134,800,1153,37,0xecabc989abc789abc6789abc56789456789a1),
  (140,145,800,39,0xecabc989abc789abc6789abc56789456789a212),
  (146,1056,2340,48,0xdecdbcdeabc9abc89a789656789456734562345612340123),
  (146,1064,2336,34,0xdecdbcdeabc9abc89a789656789a456782),
  (146,1568,2084,33,0xdecdbcdeabc9abc89a789656789a45678),
  (146,1576,2080,34,0xdecdbcdeabc9abc89a789656789a456782),
  (196,772,1041,35,0xdecdbcdeabcd9abcde87856789abcd45212),
  (513,526,2240,79,0xedecdebcdabc9ab89a78678956789a4567893456789abcde23456789abc1234560123456789abcd),
  (516,1041,2244,33,0xdecdbcdeabcd9abcde87856789abcd451),
  (516,1553,2240,46,0xdecdabcde9abcde89789656789abcd3456789abc123450),
  (518,1537,2240,55,0xecdbcabc9abcde89abcd789abc6789abc56789abcde456789abc212),
  (524,529,2240,54,0xecdbcabc9abcde89abcd789abc6789abc56789abcde456789abc12),
  (548,1041,2180,34,0xdecdbcdeabcd9abcde87856789abcd4521),
  (1026,1121,2308,33,0xdeca989a789a678953456789abcd12340),
  (1042,1120,2308,35,0xeca89789abcd6789abcde56456789abcd12),
  (1056,1170,2308,52,0xedecdebcdeabc9abc89a78678956789456734562345612340123),
  (1057,1154,2308,35,0xeca89789abcd6789abcde56456789abcd12),
  (1544,2050,2145,78,0xdecdbcdeabcde9abcde89abcde789abcde656789abc4567834562345678123456789abcd012345),
  (1544,2066,2144,60,0xedcdebcdeabcde9abcde89abcde7896789abcde56789abcd456789abcde2),
  (1544,2080,2194,49,0xedcdebcdabc9ab89a78967895678945673456234512340123),
  (1544,2081,2178,60,0xedcdebcdeabcde9abcde89abcde7896789abcde56789abcd456789abcde2)
]

def γ15 : ε (ε ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (7::24::146::145::σ,16,2,18,131,0x5406808000082088020000580000000000000085480000352000880850800000000000000850500305800005000200808000850000000002004000000000000000500000000),
  (7::24::194::145::σ,2,4,1,7,0x2642a49b),
  (7::280::146::145::σ,2,4,1,6,0x306e23),
  (7::280::194::137::σ,2,3,3,23,0x6d1b4601f2fa1aa62a5882),
  (7::24::98::137::Ó,2,4,1,8,0xebf1bf),
  (7::132::268::137::Ó,2,4,1,8,0x3f8b5dd),
  (7::196::268::137::Ó,2,4,2,8,0x240c45),
  (7::388::258::134::Ó,0,4,1,10,0),
  (7::388::268::137::Ó,2,4,3,12,0x158c9d),
  (15::296::196::140::73::1::6::Ĕ,0,4,0,6,0),
  ([15,352,196,146,82,3,10,10,1,0,1,0],0,4,7,24,0)
]

def γ16 : ε (ε ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (7::24::146::145::σ,4,3,5,27,0x838008000030000c202006240000204c800008240000000),
  (7::24::194::145::σ,4,4,3,17,0x555500489609249),
  (7::280::146::145::σ,4,4,6,24,0x8185059a98916),
  (7::280::194::137::σ,2,4,3,12,0x5416e9d),
  (7::24::98::137::Ó,2,4,3,15,0x2bff3ff),
  (7::132::268::137::Ó,2,4,3,14,0x13ff2ff),
  (7::196::268::137::Ó,2,4,6,18,0x2d3d6d),
  (7::388::258::134::Ó,0,4,3,16,0),
  (7::388::268::137::Ó,2,4,5,15,0x12ad9d)
]


def î : ε (ε ℕ) := Θ :: γ15.map Prod.fst

set_option maxRecDepth 24000 in
set_option maxHeartbeats 30000000 in
lemma Ď : (í Ï 5 13 4).all (fun b => decide (b = Ð)) = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 30000000 in
lemma ď : (í Ï 5 12 4).all (fun b => decide (b ∈ î)) = true := by decide +kernel



lemma Ĭ {V : Type*} [ô V] (G : Γ V) [Ξ G.Adj]
    (ht : G.CliqueFree 3) (B : Ü V) (hs : Ø G B 5) (g : 14 ≤ B.card) : False := by
  obtain ⟨W, hWB, hWc⟩ := exists_subset_card_eq g
  have b : Fintype.card W = 14 := by simpa [Fintype.card_coe] using hWc
  let e : Fin 14 ≃ W := (Fintype.equivFinOfCardEq b).symm
  let f : Fin 14 ↪ V := ⟨fun i => (e i).val, fun i j hij => e.injective (Subtype.ext hij)⟩
  let : Ξ (G.comap f).Adj := fun i j => inferInstanceAs (Decidable (G.Adj (f i) (f j)))
  let H : Γ (Fin 14) := G.comap f
  refine γ7 H ⟨CliqueFree.comap (Embedding.comap f G).isContained ht, fun s a => ?_⟩
  have c : s.map f ⊆ B := fun x hx => by obtain ⟨i, _, rfl⟩ := Ž.1 hx; exact hWB (e i).property
  have hcl' : Gᶜ.IsClique (s.map f : Set V) := fun x hx y hy hxy => by
    obtain ⟨i, hi, rfl⟩ := Ž.1 hx; obtain ⟨j, hj, rfl⟩ := Ž.1 hy
    exact ⟨hxy, (a.isClique hi hj (fun h => hxy (congrArg f h))).2⟩
  have d := hs (s.map f) c hcl'
  rw [card_map, a.card_eq] at d; omega

lemma ê {n k : ℕ} (G : Γ (Fin n)) (hc : Gᶜ.CliqueFree k) : Ø G univ k :=
  fun I _ hI => by by_contra! h; exact (hc.mono h) I ⟨hI, rfl⟩

lemma ĭ {V : Type*} [ô V] (G : Γ V) [Ξ G.Adj]
    (A : Ü V) (vs : ε V) (hv : vs.Nodup) (a : vs.toFinset = A) :
    2 * ν (ζ G vs) = ∑ x ∈ A, (A.filter (G.Adj x)).card := by
  rw [← ť]
  have eq : μ (ζ G vs) = vs.map (fun x => (A.filter (G.Adj x)).card) := by
    rw [ä]; exact Ĺ fun x _ => by rw [Ψ G hv, a]
  rw [eq, ← List.sum_toFinset _ hv, a]

lemma õ {V : Type*} [ô V] (G : Γ V) [Ξ G.Adj]
    (ht : G.CliqueFree 3) (A : Ü V) (c : A.Nonempty) (a : ℕ) (hs : Ø G A 6)
    (hu : ∃ x ∈ A, (A.filter (G.Adj x)).card ≤ a) :
    ∃ (vs : ε V) (d : ℕ) (b cs : ε ℕ), vs.Nodup ∧ vs.toFinset = A ∧ d ≤ a ∧
      A.card - 1 - d ≤ 13 ∧ b ∈ í Ï 5 (A.card - 1 - d) 4 ∧
      Õ 6 d b cs ∧ ζ G vs = υ cs b ∧
      2 * ν (υ cs b) = ∑ x ∈ A, (A.filter (G.Adj x)).card := by
  obtain ⟨_, _, B, d, _, _, _, _, hu', _, hBcard, no5, hmk⟩ := ğ G ht 5 A c a hs hu
  have e : B.card ≤ 13 := by by_contra! h; exact Ĭ G ht B no5 h
  obtain ⟨base, hbn, hb, cls⟩ := Ā G ht Ï (fun l => á G _ l) 5 B 4 no5 (fun ⟨x, hx⟩ => by
    have := no5 (B.filter (G.Adj x)) (filter_subset ..) (Λ G ht B x); exact ⟨x, hx, by omega⟩)
  obtain ⟨vs, cs, nodup, cover, hcs, enc, _⟩ := hmk base hbn hb
  refine ⟨vs, d, ζ G base, cs, nodup, cover, hu', by omega,
    by simpa only [show A.card-1-d = B.card by omega] using cls, hcs, enc, ?_⟩
  rw [← enc]; exact ĭ G A _ nodup cover

set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
lemma Ũ :
    (ψ 6 Ð (Ä 6 4 Ð) 4 (fun _ => false) 0 0 0 0 11 (ó Ð 0 4 0) &&
     ψ 6 Θ (Ä 6 5 Θ) 5 (fun _ => false) 0 0 0 0 7 (ó Θ 0 4 0) &&
     î.all (fun b => decide (21 ≤ ν b ∨ b = Θ))) = true := by decide +kernel

lemma È (k d : ℕ) (b : ε ℕ) (x : ℕ) (hx : x ∈ Ä k d b) :
    d - 1 ≤ δ b.length x := by
  obtain ⟨p, hp, rfl⟩ := ã.1 hx
  obtain ⟨hi, hsz⟩ := Ī.1 hp
  have := Ă (ŭ.1 hsz).1
  rw [ü b hi]; omega

lemma γ10 : ∀ (G : Γ (Fin 18)) [Ξ G.Adj], ¬ (G.CliqueFree 3 ∧ Gᶜ.CliqueFree 6) := by
  intro G _ ⟨ht, hc⟩
  have j := ê G hc
  have c : ∀ x : Fin 18, (univ.filter (G.Adj x)).card ≤ 5 := fun x => by
    have := ι G ht hc x
    rw [← Ą, G.card_neighborFinset_eq_degree]; omega
  obtain ⟨vs, d, b, cs, _, _, hd, hle13, hb, hcs, _, hsum⟩ :=
    õ G ht univ (by simp) 5 j ⟨0, mem_univ _, c 0⟩
  simp only [card_univ, Fintype.card_fin] at hle13 hb
  obtain ⟨⟨c1, c2⟩, c3⟩ := by simpa only [Bool.and_eq_true] using Ũ
  have f : d = 4 ∨ d = 5 := by omega
  rcases f with rfl | rfl
  · have e : b = Ð := Ă (ß.1 Ď b hb)
    subst e
    exact Ě 6 Ð cs (Ä 6 4 Ð) 4 hcs.1 hcs.2.1 hcs.2.2.1
      (fun _ => false) 0 0 0 0 11 (ó Ð 0 4 0) (Ω _ _ _ _) c1 (by simp) (Ì cs)
  · have m : b ∈ î := Ă (ß.1 ď b hb)
    have n : ∑ x : Fin 18, (univ.filter (G.Adj x)).card ≤ 90 :=
      (ë fun x _ => c x).trans_eq (by simp)
    have i : 20 ≤ (cs.map (δ b.length)).sum := by
      have g : ∀ x ∈ cs, 4 ≤ δ b.length x := fun x hx => È 6 5 b x (hcs.2.1 x hx)
      have hl : ∀ l : ε ℕ, (∀ x ∈ l, 4 ≤ δ b.length x) → 4 * l.length ≤ (l.map (δ b.length)).sum := by
        intro l; induction l with | nil => simp | cons a t ih => intro h; simp only [List.length_cons, List.map_cons, List.sum_cons]; have := h a (.head _); have := ih (fun x hx => h x (.tail _ hx)); omega
      have := hl cs g; rw [hcs.1] at this; omega
    have k := Æ cs b; rw [hcs.1] at k
    have o : ν b ≤ 20 := by omega
    have e : b = Θ := (Ă (ß.1 c3 b m)).resolve_left (by omega)
    subst e
    exact Ě 6 Θ cs (Ä 6 5 Θ) 5 hcs.1 hcs.2.1 hcs.2.2.1
      (fun _ => false) 0 0 0 0 7 (ó Θ 0 4 0) (Ω _ _ _ _) c2 (by simp) (Ì cs)



set_option maxRecDepth 24000 in
set_option maxHeartbeats 30000000 in
lemma Ś :
    (ψ 6 Ð (Ä 6 3 Ð) 3 (fun _ => false) 0 (39 - ν Ð - 3) 1 0 8 (ó Ð 2 4 0x2644492151) &&
     ψ 6 Θ (Ä 6 4 Θ) 4 (fun x => x &&& 2048 == 0) 2 (39 - ν Θ - 4) 1 4 11 (ó Θ 4 4 0x16100404e104014d) &&
     ψ 6 Θ (Ä 6 4 Θ) 4 (fun x => !(x &&& 2048 == 0)) 1 (39 - ν Θ - 4) 21 13 172 (ó Θ 64 4 0x44e38734f34d34004844800e44600a44738d3c618630a4463cf) &&
     γ15.all (fun c => ψ 6 c.1 (Ä 6 4 c.1) 4 (fun _ => false) 0 (39 - ν c.1 - 4) c.2.2.2.1 0 c.2.2.2.2.1 (ó c.1 c.2.1 c.2.2.1 c.2.2.2.2.2))) = true := by decide +kernel

lemma ũ (G : Γ (Fin 17)) [Ξ G.Adj] (ht : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 6) :
    80 ≤ ∑ x : Fin 17, G.degree x := by
  by_contra! hlt
  have g := ê G hc
  have e : ∃ x ∈ (univ : Ü (Fin 17)), (univ.filter (G.Adj x)).card ≤ 4 := by
    by_contra! h
    have : 85 ≤ ∑ x : Fin 17, G.degree x :=
      (show 85 = ∑ _ : Fin 17, 5 by simp).trans_le (ë fun x _ => by
        have := h x (mem_univ x); rw [← Ą, G.card_neighborFinset_eq_degree] at this; omega)
    omega
  obtain ⟨vs, d, b, cs, _, _, hd, hle13, hb, hcs, _, hsum⟩ := õ G ht univ (by simp) 4 g e
  simp only [card_univ, Fintype.card_fin] at hle13 hb
  have f : ∑ x : Fin 17, (univ.filter (G.Adj x)).card = ∑ x : Fin 17, G.degree x :=
    ă rfl fun x _ => by rw [← Ą, G.card_neighborFinset_eq_degree]
  have k : 40 ≤ ν (υ cs b) := by
    obtain ⟨⟨⟨c0, ca⟩, cb⟩, call⟩ := by simpa only [Bool.and_eq_true] using Ś
    have a : d = 3 ∨ d = 4 := by omega
    rcases a with rfl | rfl
    · have j : b = Ð := Ă (ß.1 Ď b hb)
      subst j
      exact Ê Ð cs 3 39 hcs (fun _ => false) 0 1 0 8 _ (Ω _ _ _ _) c0 (Ì cs)
    · have i : b ∈ î := Ă (ß.1 ď b hb)
      rcases ł.1 i with rfl | hmem
      · by_cases yes : (cs.map (Í (fun x => x &&& 2048 == 0))).sum ≤ 2
        · exact Ê Θ cs 4 39 hcs _ 2 1 4 11 _ (Ω _ _ _ _) ca yes
        · exact Ê Θ cs 4 39 hcs _ 1 21 13 172 _ (Ω _ _ _ _) cb (by
            have cp := č (fun x => x &&& 2048 == 0) cs; rw [hcs.1] at cp; omega)
      · obtain ⟨c, hc_mem, rfl⟩ := ã.1 hmem
        exact Ê c.1 cs 4 39 hcs (fun _ => false) 0 c.2.2.2.1 0 c.2.2.2.2.1 _ (Ω _ _ _ _)
          (ß.1 call c hc_mem) (Ì cs)
  omega



def ō (g : ε ℕ) : Bool :=
  let I := ξ g
  let us := (I.filter (fun p => 1 ≤ p.2 && p.2 ≤ 3)).map Prod.fst
  us.all fun a => us.all fun b =>
    if a ≤ b && δ g.length a + δ g.length b ≤ 4 then !φ 6 I [a, b] else true

lemma Ŏ (g cs : ε ℕ) (c : Õ 6 2 g cs) (m : ν g = 26)
    (f : ō g = true) : 33 ≤ ν (υ cs g) := by
  by_contra! hlt
  obtain ⟨a, b, rfl⟩ : ∃ a b, cs = [a, b] := by
    have hl := c.1
    cases cs with | nil => simp at hl | cons a t => cases t with | nil => simp at hl | cons b u => cases u with | nil => exact ⟨a, b, rfl⟩ | cons _ _ => simp at hl
  have h := Æ [a, b] g
  simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h
  have j : 1 ≤ δ g.length a := È 6 2 g a (c.2.1 a (.head _))
  have k : 1 ≤ δ g.length b := È 6 2 g b (c.2.1 b (.tail _ (.head _)))
  have e : δ g.length a + δ g.length b ≤ 4 := by omega
  have i : a ≤ b := (İ.1 c.2.2.2.1).1 b (.head _)
  have d : ∀ x ∈ [a, b], δ g.length x ≤ 3 → x ∈ ((ξ g).filter (fun p => 1 ≤ p.2 && p.2 ≤ 3)).map Prod.fst := by
    intro x hx hle3
    obtain ⟨p, hp, rfl⟩ := ã.1 (c.2.1 x hx)
    obtain ⟨hi, hsz⟩ := Ī.1 hp
    have h1 := Ă (ŭ.1 hsz).1
    have l := ü g hi
    exact ã.2 ⟨p, Ī.2 ⟨hi, by simp [show 1 ≤ p.2 by omega, show p.2 ≤ 3 by omega]⟩, rfl⟩
  have h1 := ß.1 (ß.1 f a (d a (.head _) (by omega))) b (d b (.tail _ (.head _)) (by omega))
  simp only [i, e, decide_true, Bool.true_and, if_true, c.2.2.1] at h1
  contradiction

def γ11 (I : ε (ℕ × ℕ)) (sz : ℕ) :=
  let I4 := I.filter (fun p => p.2 == 4)
  let I3 := I.filter (fun p => p.2 == 3)
  (I.filter (fun p => p.2 == sz)).map fun p => (p.1, τ I4 p.1, τ I3 p.1)

def ę (I : ε (ℕ × ℕ)) (K : ε (ε ℕ)) (sa sb ă : ℕ) : Bool :=
  (γ11 I sa).all fun a => (γ11 I sb).all fun b =>
    if a.1 ≤ b.1 && a.2.1 &&& b.2.1 == 0 then
      let m4 := a.2.1 ||| b.2.1; let m3 := a.2.2 &&& b.2.2
      (γ11 I ă).all fun c =>
        if b.1 ≤ c.1 && m4 &&& c.2.1 == 0 && m3 &&& c.2.2 == 0 then
          decide ([a.1, b.1, c.1] ∈ K)
        else true
    else true

def Į (g : ε ℕ) (K : ε (ε ℕ)) : Bool :=
  let I := ξ g
  ę I K 2 3 4 && ę I K 2 4 3 && ę I K 3 2 4 && ę I K 3 4 2 &&
  ę I K 4 2 3 && ę I K 4 3 2 && ę I K 3 3 3

lemma ś (I : ε (ℕ × ℕ)) (a b c : ℕ) (e : φ 6 I [a, b, c] = true) :
    let I4 := I.filter (fun p => p.2 == 4)
    let I3 := I.filter (fun p => p.2 == 3)
    τ I4 a &&& τ I4 b = 0 ∧
    (τ I4 a ||| τ I4 b) &&& τ I4 c = 0 ∧
    (τ I3 a &&& τ I3 b) &&& τ I3 c = 0 := by
  intro I4 I3
  have d : ∀ p ∈ I, p.2 + (([a, b, c].filter fun v => v &&& p.1 == 0).length) < 6 :=
    fun p hp => Ă (ß.1 e p hp)
  refine ⟨?_, ?_, ?_⟩
  · exact (Ý I4 _ _).mpr fun p hp ha => by
      obtain ⟨hI, h4⟩ := Ī.1 hp; have h4' := Ŝ.1 h4
      have hc := d p hI
      by_contra hb; simp only [Bool.not_eq_false] at hb
      simp only [List.filter_cons, ha, hb, if_true, List.length_cons] at hc; omega
  · rw [τ, τ, τ, š]
    exact (Ý I4 _ _).mpr fun p hp hab => by
      obtain ⟨hI, h4⟩ := Ī.1 hp; have h4' := Ŝ.1 h4
      have hc := d p hI
      by_contra hcc; simp only [Bool.not_eq_false] at hcc
      rcases Bool.or_eq_true_iff.mp hab with ha | hb
      · cases hbb : (b &&& p.1 == 0) <;> simp [ha, hbb, hcc] at hc <;> omega
      · cases haa : (a &&& p.1 == 0) <;> simp [haa, hb, hcc] at hc <;> omega
  · rw [τ, τ, τ, Ō]
    exact (Ý I3 _ _).mpr fun p hp hab => by
      obtain ⟨hI, h3⟩ := Ī.1 hp; have h3' := Ŝ.1 h3
      have hc := d p hI
      by_contra hcc; simp only [Bool.not_eq_false] at hcc
      obtain ⟨ha, hb⟩ := ŭ.1 hab
      simp only [List.filter_cons, ha, hb, hcc, if_true, List.length_cons] at hc; omega

lemma γ1 (g : ε ℕ) (K : ε (ε ℕ)) (s : ν g = 20) (f : Į g K = true)
    (cs : ε ℕ) (h : Õ 6 3 g cs) (he : ν (υ cs g) = 32) : cs ∈ K := by
  obtain ⟨a, b, c, rfl⟩ : ∃ a b c, cs = [a, b, c] := ⟨_, _, _, List.eq_getElem_of_length_eq_three cs h.1⟩
  have m := Æ [a, b, c] g
  simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at m
  have r : δ g.length a + δ g.length b + δ g.length c = 9 := by omega
  have e : ∀ x ∈ [a, b, c], 2 ≤ δ g.length x ∧ δ g.length x ≤ 4 ∧
      (x, τ ((ξ g).filter (fun p => p.2 == 4)) x, τ ((ξ g).filter (fun p => p.2 == 3)) x) ∈
      ((ξ g).filter (fun p => p.2 == δ g.length x)).map (fun p =>
        (p.1, τ ((ξ g).filter (fun p => p.2 == 4)) p.1, τ ((ξ g).filter (fun p => p.2 == 3)) p.1)) := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := ã.1 (h.2.1 x hx)
    obtain ⟨hi, hsz⟩ := Ī.1 hp
    obtain ⟨h1, h2⟩ := ŭ.1 hsz
    have h1' := Ă h1; have h2' := Ă h2
    have l : δ g.length p.1 = p.2 := ü g hi
    exact ⟨by omega, by omega, ã.2 ⟨p, Ī.2 ⟨hi, Ŝ.2 l.symm⟩, rfl⟩⟩
  have ha := e a (.head _)
  have hb := e b (.tail _ (.head _))
  have hc := e c (.tail _ (.tail _ (.head _)))
  have i := İ.1 h.2.2.2.1
  have o : a ≤ b := i.1 b (.head _)
  have j : b ≤ c := (İ.1 i.2).1 c (.head _)
  obtain ⟨hm4ab, hm4c, hm3c⟩ := ś (ξ g) a b c h.2.2.1
  unfold Į at f
  simp only [Bool.and_eq_true] at f
  obtain ⟨⟨⟨⟨⟨⟨c234, c243⟩, c324⟩, c342⟩, c423⟩, c432⟩, c333⟩ := f
  have d : ∀ {sa sb ă : ℕ},
      δ g.length a = sa → δ g.length b = sb → δ g.length c = ă →
      ę (ξ g) K sa sb ă = true → [a, b, c] ∈ K := by
    intro sa sb ă hsa hsb hsc hh
    have h1 := ß.1 (ß.1 hh _ (hsa ▸ ha.2.2)) _ (hsb ▸ hb.2.2)
    simp only [o, decide_true, hm4ab, beq_self_eq_true, Bool.true_and, if_true] at h1
    have h2 := ß.1 h1 _ (hsc ▸ hc.2.2)
    simp only [j, decide_true, hm4c, hm3c, beq_self_eq_true, Bool.true_and, if_true, ĝ] at h2
    exact h2
  have k : δ g.length a = 2 ∨ δ g.length a = 3 ∨ δ g.length a = 4 := by omega
  have q : δ g.length b = 2 ∨ δ g.length b = 3 ∨ δ g.length b = 4 := by omega
  have n : δ g.length c = 2 ∨ δ g.length c = 3 ∨ δ g.length c = 4 := by omega
  rcases k with h1 | h1 | h1 <;> rcases q with h2 | h2 | h2 <;> rcases n with h3 | h3 | h3
  all_goals first | omega | exact d h1 h2 h3 c234 | exact d h1 h2 h3 c243 | exact d h1 h2 h3 c324 | exact d h1 h2 h3 c342 | exact d h1 h2 h3 c423 | exact d h1 h2 h3 c432 | exact d h1 h2 h3 c333

def Ķ : ε ℕ := 7::56::258::801::Θ
def ķ : ε ℕ := 7::56::386::769::Θ
def ĸ : ε ℕ := 7::56::1090::2177::Θ

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
lemma Đ :
    (ō Ð &&
     ψ 6 Θ (Ä 6 3 Θ) 3 (fun _ => false) 0 (31 - ν Θ - 3) 7 0 38 (ó Θ 4 4 0x9aa686a196aaaa5aa) &&
     γ16.all (fun c => ψ 6 c.1 (Ä 6 3 c.1) 3 (fun _ => false) 0 (32 - ν c.1 - 3) c.2.2.2.1 0 c.2.2.2.2.1 (ó c.1 c.2.1 c.2.2.1 c.2.2.2.2.2)) &&
     î.all (fun b => decide (b = Θ ∨ 24 ≤ ν b ∨ b ∈ γ16.map Prod.fst))) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
lemma ŉ : Į Θ (γ14.map fun m => [m.1, m.2.1, m.2.2.1]) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
lemma Ū :
    γ14.all (fun m => decide (å (θ m.2.2.2.1 m.2.2.2.2) (υ [m.1, m.2.1, m.2.2.1] Θ) ∈ [Ķ, ķ, ĸ])) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
lemma ū :
    (ψ 7 Ķ ((ξ Ķ).map Prod.fst) 4 (fun _ => false) 0 14 6 0 38 (ó Ķ 2 5 0xf1ff24e6df9f7fff9ee68ff) &&
     ψ 7 ķ ((ξ ķ).map Prod.fst) 4 (fun _ => false) 0 14 7 0 42 (ó ķ 2 5 0x63ef1de2f7deffef9ffe7f5) &&
     ψ 7 ĸ ((ξ ĸ).map Prod.fst) 4 (fun _ => false) 0 14 7 0 40 (ó ĸ 2 5 0x3afe435d0bdb3fffef9f9f)) = true := by decide +kernel

lemma ï (b cs : ε ℕ) (f : b ∈ î) (e : b ≠ Θ) (d : Õ 6 3 b cs) :
    33 ≤ ν (υ cs b) := by
  obtain ⟨⟨⟨_, _⟩, c16all⟩, rcov⟩ := by simpa only [Bool.and_eq_true] using Đ
  have h := Ă (ß.1 rcov b f)
  rcases h with rfl | h24 | hmem
  · exact (e rfl).elim
  · have g := Æ cs b; rw [d.1] at g
    have a : ∀ x ∈ cs, 2 ≤ δ b.length x := fun x hx => È 6 3 b x (d.2.1 x hx)
    have h6 : 6 ≤ (cs.map (δ b.length)).sum := by
      obtain ⟨x, y, z, rfl⟩ : ∃ x y z, cs = [x, y, z] := ⟨_, _, _, List.eq_getElem_of_length_eq_three cs d.1⟩
      have := a x (.head _); have := a y (.tail _ (.head _)); have := a z (.tail _ (.tail _ (.head _)))
      simp; omega
    omega
  · obtain ⟨c, hc_mem, rfl⟩ := ã.1 hmem
    exact Ê c.1 cs 3 32 d (fun _ => false) 0 c.2.2.2.1 0 c.2.2.2.2.1 _ (Ω _ _ _ _)
      (ß.1 c16all c hc_mem) (Ì cs)

lemma Ŭ (G : Γ (Fin 16)) [Ξ G.Adj] (ht : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 6) :
    64 ≤ ∑ x : Fin 16, G.degree x := by
  by_contra! hlt
  have g := ê G hc
  have e : ∃ x ∈ (univ : Ü (Fin 16)), (univ.filter (G.Adj x)).card ≤ 3 := by
    by_contra! h
    have : 64 ≤ ∑ x : Fin 16, G.degree x :=
      (show 64 = ∑ _ : Fin 16, 4 by simp).trans_le (ë fun x _ => by
        have := h x (mem_univ x); rw [← Ą, G.card_neighborFinset_eq_degree] at this; omega)
    omega
  obtain ⟨vs, d, b, cs, _, _, hd, hle13, hb, hcs, _, hsum⟩ := õ G ht univ (by simp) 3 g e
  simp only [card_univ, Fintype.card_fin] at hle13 hb
  have f : ∑ x : Fin 16, (univ.filter (G.Adj x)).card = ∑ x : Fin 16, G.degree x :=
    ă rfl fun x _ => by rw [← Ą, G.card_neighborFinset_eq_degree]
  obtain ⟨⟨⟨hb30, hb40⟩, _⟩, _⟩ := by simpa only [Bool.and_eq_true] using Đ
  have j : 32 ≤ ν (υ cs b) := by
    have c : d = 2 ∨ d = 3 := by omega
    rcases c with rfl | rfl
    · have a : b = Ð := Ă (ß.1 Ď b hb)
      subst a; have := Ŏ Ð cs hcs (by decide) hb30; omega
    · have i : b ∈ î := Ă (ß.1 ď b hb)
      by_cases a : b = Θ
      · subst a
        exact Ê Θ cs 3 31 hcs (fun _ => false) 0 7 0 38 _ (Ω _ _ _ _) hb40 (Ì cs)
      · have := ï b cs i a hcs; omega
  omega



def Ċ : ℕ → ε ℕ → Option (ε ℕ)
  | _, [] => some []
  | m, d :: ds =>
    if m % 2 == 1 then
      if d == 0 then none else (Ċ (m / 2) ds).map ((d - 1) :: ·)
    else (Ċ (m / 2) ds).map (d :: ·)

lemma Ŀ (m : ℕ) (ds : ε ℕ) : Ċ m (Φ m ds) = some ds := by
  induction ds generalizing m with
  | nil => rfl
  | cons d ds ih =>
    simp only [Φ, Ċ]
    by_cases h : m % 2 = 1
    · simp [h, ih]
    · have h0 : m % 2 = 0 := by omega
      simp [h0, ih]

def ý : ε ℕ → ε ℕ → Option ℕ
  | [], [] => some 0
  | b :: bs, t :: ts =>
    if t == b then (ý bs ts).map (2 * ·)
    else if t == b + 1 then (ý bs ts).map (2 * · + 1)
    else none
  | _, _ => none

lemma Ĵ (m : ℕ) (ds : ε ℕ) (hm : m < 2 ^ ds.length) :
    ý ds (Φ m ds) = some m := by
  induction ds generalizing m with
  | nil =>
    simp only [List.length_nil, pow_zero] at hm
    have a : m = 0 := by omega
    subst a; rfl
  | cons d ds ih =>
    simp only [List.length_cons, pow_succ'] at hm
    simp only [Φ, ý]
    by_cases h : m % 2 = 1
    · simp only [h, beq_iff_eq, show d + 1 ≠ d by omega, ↓reduceIte, ih (m / 2) (by omega), Option.map_some]
      congr 1; omega
    · simp only [show m % 2 = 0 by omega, Nat.add_zero, beq_self_eq_true, ↓reduceIte, ih (m / 2) (by omega), Option.map_some]
      congr 1; omega

def Á : ε ℕ → ε ℕ → ε ℕ
  | [], ds => ds
  | c :: cs, ds => Φ c (Á cs ds)

lemma Ĝ (m : ℕ) (xs ys : ε ℕ) :
    Φ (2 ^ xs.length * m) (xs ++ ys) = xs ++ Φ m ys := by
  induction xs generalizing m with
  | nil => simp
  | cons x xs ih =>
    have a : 2 ^ (xs.length + 1) * m = 2 * (2 ^ xs.length * m) := by rw [pow_succ']; ring
    simp only [List.cons_append, List.length_cons, Φ, show (2 ^ (xs.length + 1) * m) % 2 = 0 by rw [a]; omega,
      Nat.add_zero, show (2 ^ (xs.length + 1) * m) / 2 = 2 ^ xs.length * m by rw [a]; omega, ih]

lemma ć (cs b : ε ℕ) :
    (μ (Δ cs ++ b)).drop cs.length = Á cs (μ b) := by
  induction cs with
  | nil => simp [Δ, Á]
  | cons c cs ih =>
    let xs := (μ (Δ cs ++ b)).take cs.length
    let ys := (μ (Δ cs ++ b)).drop cs.length
    have e : (μ (Δ cs ++ b)).length = cs.length + b.length := by
      rw [Ù, List.length_append, Ú]
    have a : xs.length = cs.length := by simp [xs, List.length_take, e]
    have d : μ (Δ cs ++ b) = xs ++ ys := (List.take_append_drop cs.length _).symm
    change (δ (Δ cs ++ b).length (2 ^ cs.length * c) ::
      Φ (2 ^ cs.length * c) (μ (Δ cs ++ b))).drop (cs.length + 1) = Φ c (Á cs (μ b))
    rw [List.drop_succ_cons, d, ← a, Ĝ, List.drop_append_of_le_length (le_refl _)]
    simp [ys, ih]

lemma ĕ (cs b : ε ℕ) :
    (μ (υ cs b)).drop (cs.length + 1) = Á cs (μ b) := by
  have c : (μ (Δ cs ++ b)).length = cs.length + b.length := by
    rw [Ù, List.length_append, Ú]
  have a : ∀ (k : ℕ) (l1 l2 : ε ℕ), l1.length = k → (Φ (2 ^ k - 1) (l1 ++ l2)).drop k = l2 := by
    intro k; induction k with
    | zero =>
      intro l1 l2 hl1; cases l1 with
      | nil =>
        have h0 : ∀ l : ε ℕ, Φ 0 l = l := by intro l; induction l with | nil => rfl | cons _ _ ih => simp [Φ, ih]
        simp [h0]
      | cons _ _ => simp at hl1
    | succ k ih =>
      intro l1 l2 hl1; cases l1 with
      | nil => simp at hl1
      | cons x l1 =>
        have d : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        simp only [List.cons_append, Φ, List.drop_succ_cons, show (2 ^ (k + 1) - 1) / 2 = 2 ^ k - 1 by rw [pow_succ']; omega]
        exact ih l1 l2 (by simpa using hl1)
  simp only [υ, μ, List.drop_succ_cons]
  rw [← List.take_append_drop cs.length (μ (Δ cs ++ b)),
    a cs.length _ _ (by rw [List.length_take]; omega), ć]

def Ã (rem : ℕ) : ε ℕ → ε ℕ → Bool
  | [], [] => true
  | b :: bs, t :: ts => (Nat.ble b t && Nat.ble t (b + rem)) && Ã rem bs ts
  | _, _ => false

def ç (rem m : ℕ) : ε ℕ → ε ℕ → Bool
  | [], [] => true
  | b :: bs, t :: ts =>
    ((Nat.ble b t && Nat.ble t (b + rem)) && (!(t == b + rem) || m % 2 == 1)) && ç rem (m / 2) bs ts
  | _, _ => false

lemma ċ (cs ds : ε ℕ) : Ã cs.length ds (Á cs ds) = true := by
  induction cs generalizing ds with
  | nil => induction ds with | nil => rfl | cons d ds ih => simp only [List.length_nil, Á, Ã, Bool.and_eq_true, Nat.ble_eq] at ih ⊢; exact ⟨⟨le_refl d, by omega⟩, ih⟩
  | cons c cs ih =>
    have a : ∀ (rem m : ℕ) (bs ts : ε ℕ), Ã rem bs ts = true → Ã (rem + 1) bs (Φ m ts) = true := by
      intro rem m bs ts h; induction bs generalizing m ts with
      | nil => cases ts <;> simp_all [Ã, Φ]
      | cons b bs ihb => cases ts with
        | nil => simp [Ã] at h
        | cons t ts => simp only [Φ, Ã, Bool.and_eq_true, Nat.ble_eq] at h ⊢; exact ⟨⟨by omega, by omega⟩, ihb (m / 2) ts h.2⟩
    simpa [Á] using a cs.length c ds (Á cs ds) (ih ds)

lemma į (c : ℕ) (cs ds : ε ℕ) :
    ç (cs.length + 1) c ds (Φ c (Á cs ds)) = true := by
  have a : ∀ (rem m : ℕ) (bs ts : ε ℕ), Ã rem bs ts = true → ç (rem + 1) m bs (Φ m ts) = true := by
    intro rem m bs ts h; induction bs generalizing m ts with
    | nil => cases ts <;> simp_all [Ã, ç, Φ]
    | cons b bs ihb => cases ts with
      | nil => simp [Ã] at h
      | cons t ts =>
        simp only [Φ, Ã, ç, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
          beq_eq_false_iff_ne, beq_iff_eq, Nat.ble_eq] at h ⊢
        refine ⟨⟨⟨by omega, by omega⟩, ?_⟩, ihb (m / 2) ts h.2⟩
        by_cases hm : m % 2 = 1
        · exact Or.inr hm
        · exact Or.inl (by omega)
  exact a cs.length c ds (Á cs ds) (ċ cs ds)

def ò (rem : ℕ) (next : ε ℕ → ε ℕ → ε (ε ℕ))
    (base_d tgt : ε ℕ) : ε ℕ → ε (ε ℕ)
  | [] => []
  | c :: rest =>
    let take := if ç (rem + 2) c base_d tgt then
      match Ċ c tgt with | some tgt' => (next (c :: rest) tgt').map (c :: ·) | none => []
    else []
    take ++ ò rem next base_d tgt rest

def Ñ : ℕ → ε ℕ → ε ℕ → ε ℕ → ε (ε ℕ)
  | 0, _, base_d, tgt => if tgt == base_d then [[]] else []
  | 1, opts, base_d, tgt =>
    match ý base_d tgt with
    | some c => if opts.any (· == c) then [[c]] else []
    | none => []
  | rem + 2, opts, base_d, tgt =>
    if !Ã (rem + 2) base_d tgt then []
    else ò rem (fun o t => Ñ (rem + 1) o base_d t) base_d tgt opts

lemma Ė (e : ℕ) (f : ε ℕ) (a : ε ℕ)
    (cs : ε ℕ) (b : cs.length = e) (g : ∀ x ∈ cs, x ∈ f)
    (d : f.Pairwise (· ≤ ·)) (k : cs.Pairwise (· ≤ ·))
    (j : ∀ x ∈ cs, x < 2 ^ a.length) :
    cs ∈ Ñ e f a (Á cs a) := by
  induction e generalizing f cs with
  | zero => cases cs with | nil => simp [Ñ, Á] | cons _ _ => simp at b
  | succ e ih =>
    cases e with
    | zero =>
      cases cs with | nil => simp at b | cons c cs' => cases cs' with
        | nil =>
          have l : f.any (· == c) = true := List.any_eq_true.mpr ⟨c, g c (by simp), beq_self_eq_true c⟩
          simp [Ñ, Á, Ĵ c a (j c (by simp)), l]
        | cons _ _ => simp at b
    | succ e =>
      cases cs with | nil => simp at b | cons c cs' =>
        have m : Ã (e + 2) a (Á (c :: cs') a) = true := by
          have := ċ (c :: cs') a; simpa [b] using this
        simp only [Ñ, m, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        induction f with
        | nil => exact (List.not_mem_nil (g c (by simp))).elim
        | cons o rest iho =>
          have h := İ.1 d
          have i := İ.1 k
          simp only [ò, List.mem_append]
          rcases ł.1 (g c (by simp)) with rfl | hc_rest
          · left
            have n : ç (e + 2) c a (Φ c (Á cs' a)) = true := by
              have q := į c cs' a; have hl' : cs'.length + 1 = e + 2 := by simp at b; omega
              rwa [hl'] at q
            simp only [Á, n, ↓reduceIte, Ŀ, List.mem_map]
            exact ⟨cs', ih (c :: rest) cs' (by simpa using b)
              (fun x hx => g x (List.mem_cons_of_mem _ hx)) d i.2
              (fun x hx => j x (List.mem_cons_of_mem _ hx)), rfl⟩
          · right
            refine iho h.2 fun x hx => ?_
            rcases ł.1 hx with rfl | hx
            · exact hc_rest
            · rcases ł.1 (g x (List.mem_cons_of_mem _ hx)) with rfl | hxr
              · have := h.1 c hc_rest; have := i.1 x hx
                have p : x = c := by omega
                subst p; exact hc_rest
              · exact hxr

def þ (x : ℕ) : ε ℕ → ε ℕ
  | [] => [x]
  | y :: ys => if Nat.ble x y then x :: y :: ys else y :: þ x ys

def è : ε ℕ → ε ℕ
  | [] => []
  | x :: xs => þ x (è xs)

lemma Ġ (x : ℕ) (l : ε ℕ) : (þ x l).Perm (x :: l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    simp only [þ]; split
    · exact List.Perm.refl _
    · exact (List.Perm.cons y ih).trans (List.Perm.swap x y ys)

lemma ŀ (l : ε ℕ) : (è l).Perm l := by
  induction l with | nil => exact List.Perm.refl _ | cons x xs ih => exact (Ġ x (è xs)).trans (List.Perm.cons x ih)

lemma ĩ (x : ℕ) (l : ε ℕ) (hl : l.Pairwise (· ≤ ·)) : (þ x l).Pairwise (· ≤ ·) := by
  induction l with
  | nil => simp [þ]
  | cons y ys ih =>
    simp only [þ]; have hp := İ.1 hl
    by_cases h : Nat.ble x y = true
    · simp only [h, ↓reduceIte]; rw [List.pairwise_cons]
      refine ⟨fun z hz => ?_, hl⟩
      have a := Nat.ble_eq.mp h
      rcases ł.1 hz with rfl | hzs
      · exact a
      · exact a.trans (hp.1 z hzs)
    · simp only [Bool.eq_false_iff.mpr h, Bool.false_eq_true, ↓reduceIte, List.pairwise_cons]
      refine ⟨fun z hz => ?_, ih hp.2⟩
      have b : y ≤ x := by have : ¬ (x ≤ y) := fun hle => h (Nat.ble_eq.mpr hle); omega
      rcases ł.1 ((Ġ x ys).mem_iff.mp hz) with rfl | hzs
      · exact b
      · exact hp.1 z hzs

lemma ģ (l : ε ℕ) : (è l).Pairwise (· ≤ ·) := by
  induction l with | nil => simp [è] | cons x xs ih => exact ĩ x (è xs) ih

def â (b : ε ℕ) : ε ℕ :=
  è (((ξ b).filter (fun p => p.2 == 3)).map Prod.fst)

def ŷ : ε ℕ := 3::128::146::σ
def Ÿ : ε ℕ := 3::64::140::σ
def Ź : ε ℕ := 3::192::144::σ
def ź : ε ℕ := 3::192::130::σ
def Ż : ε ℕ := 3::132::129::σ
def ż : ε ℕ := 3::68::136::σ
def ā : ε (ε ℕ) := [ŷ, Ÿ, Ź, ź, Ż, ż]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
lemma Ł :
    ((í Ï 5 11 4).all (fun b => decide (ν b ≠ 16) || Ĩ.any (fun p => p.1 == b)) &&
     Ĩ.all (fun p => decide (å p.2 p.1 ∈ ā))) = true := by decide +kernel

def Ĥ : ε (ε ℕ × ε (ε ℕ)) := [
  (ŷ, [[73,266,529,1058]]),
  (Ÿ, []), (Ź, []), (ź, []), (Ż, []),
  (ż, [[14,521,560,1153],[49,518,521,1160],[138,521,548,1041]])
]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
lemma γ2 :
    Ĥ.all (fun p =>
      (Ñ 4 (â p.1) (μ p.1) (List.replicate 11 4)).all
        (fun cs => !φ 6 (ξ p.1) cs || decide (cs ∈ p.2)) &&
      p.2.all (fun cs =>
        let g := υ cs p.1
        ψ 7 g ((ξ g).map Prod.fst) 4 (fun _ => false) 0 14 5 0 38 (ó g 0 5 0))) = true := by decide +kernel

lemma đ {V : Type*} [ô V] (G : Γ V) [Ξ G.Adj]
    (ht : G.CliqueFree 3) (B : Ü V) (bc : B.card = 16) (C : Ø G B 6)
    (z : ∀ x ∈ B, (B.filter (G.Adj x)).card = 4) :
    ∃ base : ε V, base.Nodup ∧ base.toFinset = B ∧
      ψ 7 (ζ G base) ((ξ (ζ G base)).map Prod.fst) 4 (fun _ => false) 0 14 5 0 38 (ó (ζ G base) 0 5 0) = true := by
  obtain ⟨r, hr⟩ := ĥ.1 (show 0 < B.card by omega)
  let N := B.filter (G.Adj r); let a := B \ insert r N
  have v2 : r ∉ N := by simp [N]
  have v0 : N ⊆ B := filter_subset ..; have M : N.card = 4 := z r hr
  have v : a ⊆ B := sdiff_subset
  have o : a.card = 11 := by
    have hh := card_sdiff_add_card_eq_card (insert_subset hr v0)
    rw [Ĳ v2] at hh; change a.card + (N.card + 1) = B.card at hh; omega
  have f : r ∉ a := by simp [a]
  have g : ∀ x ∈ a, ¬ G.Adj r x := fun x hx ha =>
    (ŏ.1 hx).2 (mem_insert_of_mem (À.2 ⟨(ŏ.1 hx).1, ha⟩))
  have Y : Ø G a 5 := fun S hS hI => by
    have rn : r ∉ S := fun h => f (hS h)
    have T : Gᶜ.IsClique (insert r S : Ü V) := by
      rw [coe_insert, isClique_insert_of_notMem rn]
      exact ⟨hI, fun x hx => ⟨fun e => rn (e ▸ hx), g x (hS hx)⟩⟩
    have hh := C (insert r S) (insert_subset hr (hS.trans v)) T
    rw [Ĳ rn] at hh; omega
  have hn : ∀ l : ε V, ∃ l', l'.Perm l ∧ ζ G l' = Ï (ζ G l) := fun l => á G _ l
  obtain ⟨base0, hbn0, hb_set0, hblvl0⟩ := Ā G ht Ï hn 5 a 4 Y (fun ⟨x, hx⟩ => by
    have := Y (a.filter (G.Adj x)) (filter_subset ..) (Λ G ht a x); exact ⟨x, hx, by omega⟩)
  rw [o] at hblvl0
  have i : ∀ (bl : ε V), bl.Nodup → bl.toFinset = a →
      ∃ fr : ε V, fr.Nodup ∧ fr.toFinset = N ∧ (χ G bl fr).Pairwise (· ≤ ·) ∧
        (r :: fr ++ bl).Nodup ∧ (r :: fr ++ bl).toFinset = B ∧
        ζ G (r :: fr ++ bl) = υ (χ G bl fr) (ζ G bl) ∧
        μ (ζ G (r :: fr ++ bl)) = List.replicate 16 4 ∧
        (∀ x ∈ N, Ô G bl x = 3) := by
    intro bl hbnl hblset
    obtain ⟨fr, hfn, hf, hso⟩ := Ę G N bl
    have ha : ∀ x ∈ fr, G.Adj r x := fun x hx => (À.1 (hf ▸ Î.2 hx)).2
    have K : ∀ x ∈ bl, ¬ G.Adj r x := fun x hx => g x (hblset ▸ Î.2 hx)
    have Q : fr.length = 4 := by rw [← ı hfn, hf, M]
    have w3 : bl.length = 11 := by rw [← ı hbnl, hblset, o]
    have v1 : (r :: fr ++ bl).Nodup := ĺ.2
      ⟨by change r ∉ fr ++ bl; rw [List.mem_append, not_or]
          exact ⟨fun h => v2 (hf ▸ Î.2 h), fun h => f (hblset ▸ Î.2 h)⟩,
       ŝ.2 ⟨hfn, hbnl, fun x hx y hy e => K y hy (e ▸ ha x hx)⟩⟩
    have A : (r :: fr ++ bl).toFinset = B := by
      ext x; simp only [List.toFinset_cons, List.toFinset_append, hf, hblset, a, N, mem_insert, mem_union, mem_sdiff, mem_filter]
      by_cases hxr : x = r
      · subst hxr; simp [hr]
      · by_cases hxB : x ∈ B
        · by_cases D : G.Adj r x <;> simp [hxr, hxB, D]
        · simp [hxr, hxB]
    have v4 : μ (ζ G (r :: fr ++ bl)) = List.replicate 16 4 := by
      rw [ä]; apply List.eq_replicate_iff.mpr
      refine ⟨by simp [Q, w3], fun d hd => ?_⟩
      obtain ⟨x, hx, rfl⟩ := ã.1 hd
      rw [Ψ G v1, A]; exact z x (A ▸ Î.2 hx)
    have t : ∀ x ∈ N, Ô G bl x = 3 := fun x hxN => by
      have D : G.Adj r x := (À.1 hxN).2
      have P : B.filter (G.Adj x) = insert r (a.filter (G.Adj x)) := by
        ext y; simp only [mem_filter, mem_insert, a, N, mem_sdiff]
        constructor
        · intro ⟨hyB, hxy⟩
          by_cases hyr : y = r
          · exact Or.inl hyr
          · refine Or.inr ⟨⟨hyB, fun hm => ?_⟩, hxy⟩
            rcases hm with rfl | ⟨_, hry⟩
            · exact hyr rfl
            · exact ht _ (γ12.2 ⟨D, hry, hxy⟩)
        · rintro (rfl | ⟨⟨hyB, _⟩, hxy⟩)
          · exact ⟨hr, D.symm⟩
          · exact ⟨hyB, hxy⟩
      have h4 := z x (v0 hxN)
      rw [P, Ĳ (fun h => f (À.1 h).1)] at h4
      rw [Ψ G hbnl, hblset]; omega
    exact ⟨fr, hfn, hf, hso, v1, A, Ē G r fr bl ha K ht, v4, t⟩
  obtain ⟨fr0, hfn0, hf0, _, _, _, henc0, hdeg0, hcnt3_0⟩ := i base0 hbn0 hb_set0
  have W : ν (ζ G base0) = 16 := by
    let n := χ G base0 fr0
    have v6 : fr0.length = 4 := by rw [← ı hfn0, hf0, M]
    have L : ν (υ n (ζ G base0)) = 32 := by
      rw [← henc0]; have v3 := ť (ζ G (r :: fr0 ++ base0)); rw [hdeg0] at v3
      simp only [List.sum_replicate, smul_eq_mul] at v3; omega
    have v9 := Æ n (ζ G base0)
    have j : n.length = 4 := by simp [n, χ, v6]
    have U : (n.map (δ (ζ G base0).length)).sum = 12 := by
      have v5 : n.map (δ (ζ G base0).length) = List.replicate 4 3 :=
        List.eq_replicate_iff.mpr ⟨by simp [j], fun k hk => by
          obtain ⟨c, hc, rfl⟩ := ã.1 hk; obtain ⟨x, hx, rfl⟩ := ã.1 hc
          rw [É, ė]; exact hcnt3_0 x (hf0 ▸ Î.2 hx)⟩
      rw [v5]; simp
    rw [L, j, U] at v9; omega
  obtain ⟨hcov11, hval11⟩ := ŭ.1 Ł
  have Z := ß.1 hcov11 (ζ G base0) hblvl0
  simp only [Bool.or_eq_true, ĝ, W, ne_eq, not_true_eq_false, false_or] at Z
  obtain ⟨p, hp_mem, hp_eq⟩ := List.any_eq_true.mp Z
  have w0 : p.1 = ζ G base0 := Ŝ.1 hp_eq
  have w1 : å p.2 (ζ G base0) ∈ ā := by
    rw [← w0]; exact Ă (ß.1 hval11 p hp_mem)
  obtain ⟨base, hperm, hbase_enc⟩ := á G p.2 base0
  have J : base.Nodup := hperm.nodup_iff.mpr hbn0
  have R : base.toFinset = a := by rw [← hb_set0]; ext x; exact List.mem_toFinset.trans (hperm.mem_iff.trans List.mem_toFinset.symm)
  have X : ζ G base ∈ ā := by rwa [hbase_enc]
  obtain ⟨front, hfn, hf_set, hsorted, hnodup, hcover, henc, hdeg_vs, t⟩ := i base J R
  let b := ζ G base; let cs := χ G base front
  have Q : front.length = 4 := by rw [← ı hfn, hf_set, M]
  have s : cs.length = 4 := by simp [cs, χ, Q]
  have v7 : Á cs (μ b) = List.replicate 11 4 := by
    have hd := ĕ cs b; rw [← henc, hdeg_vs, s] at hd; simpa using hd.symm
  have m : ∀ c ∈ cs, c ∈ â b := fun c hc => by
    obtain ⟨x, hx, rfl⟩ := ã.1 hc
    let S := base.toFinset.filter (G.Adj x)
    have v8 := ð G base J S (filter_subset ..) (Λ G ht _ x)
    have w4 : S.card = 3 := by have := t x (hf_set ▸ Î.2 hx); rwa [Ψ G J] at this
    rw [Ģ G base x]
    exact (ŀ _).mem_iff.mpr (ã.2 ⟨(Û base S, 3), Ī.2 ⟨by simpa [w4] using v8, by simp⟩, rfl⟩)
  have u : (â b).Pairwise (· ≤ ·) := ģ _
  have w : ∀ c ∈ cs, c < 2 ^ (μ b).length := fun c hc => by
    obtain ⟨x, _, rfl⟩ := ã.1 hc; rw [Ù, É]
    simpa [List.length_map] using ſ (base.map fun y => decide (G.Adj x y))
  have F : cs ∈ Ñ 4 (â b) (μ b) (List.replicate 11 4) := by
    rw [← v7]; exact Ė 4 _ _ cs s m u hsorted w
  have ha : ∀ x ∈ front, G.Adj r x := fun x hx => (À.1 (hf_set ▸ Î.2 hx)).2
  have w2 : φ 6 (ξ b) cs = true :=
    Ć G B 6 C front base (ĺ.1 hnodup).2
      (fun x hx => by rw [← hcover]; simp only [List.cons_append, List.toFinset_cons, mem_insert]; exact Or.inr hx)
      (by rw [ġ]; intro x hx y hy hxy
          exact Ļ ht r (ha x (Î.1 hx)) (ha y (Î.1 hy)) hxy)
  have E : ∃ q ∈ Ĥ, q.1 = b :=
    ã.1 (by simpa only [Ĥ, ā, List.map_cons, List.map_nil] using X)
  obtain ⟨q, hq_mem, hq1⟩ := E
  obtain ⟨hcov_q, hcert_q⟩ := ŭ.1 (ß.1 γ2 q hq_mem)
  rw [hq1] at hcov_q hcert_q
  have H : cs ∈ q.2 := by
    have h := ß.1 hcov_q cs F
    simpa only [w2, Bool.not_true, Bool.false_or, ĝ] using h
  exact ⟨r :: front ++ base, hnodup, hcover, by rw [henc]; exact ß.1 hcert_q cs H⟩

lemma Ĉ (G : Γ (Fin 21)) [Ξ G.Adj]
    (ht : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 7) (v : Fin 21) (V : G.degree v = 4)
    (q : (∑ u ∈ G.neighborFinset v, G.degree u) ≤ 18)
    (s : (∑ x ∈ Gᶜ.neighborFinset v, ((Gᶜ.neighborFinset v).filter (G.Adj x)).card) = 64) : False := by
  let N := G.neighborFinset v; let B := Gᶜ.neighborFinset v
  have F : N.card = 4 := by rw [G.card_neighborFinset_eq_degree, V]
  have C : B.card = 16 := by have := η G v; change B.card + G.degree v + 1 = 21 at this; omega
  have o : Ø G univ 7 := ê G hc
  have j : Ø G B 6 := fun S hS hI => by
    have i : v ∉ S := fun hvS => ((Gᶜ.mem_neighborFinset v v).mp (hS hvS)).1 rfl
    have p : Gᶜ.IsClique (insert v S : Ü (Fin 21)) := by
      rw [coe_insert, isClique_insert_of_notMem i]
      exact ⟨hI, fun x hx => (Gᶜ.mem_neighborFinset v x).mp (hS hx)⟩
    have h7 := o (insert v S) (subset_univ _) p
    rw [Ĳ i] at h7; omega
  have hB64' : (∑ x ∈ B, (B.filter (G.Adj x)).card) = 64 := s
  have hNsum' : (∑ u ∈ N, G.degree u) ≤ 18 := q
  have E : ∃ (base : ε (Fin 21)) (W : ε ñ) (ew lo : ℕ),
      base.Nodup ∧ base.toFinset = B ∧ (∀ w ∈ W, w.1 ∈ ξ (ζ G base)) ∧
      ψ 7 (ζ G base) ((ξ (ζ G base)).map Prod.fst) 4 (fun _ => false) 0 14 ew 0 lo W = true := by
    by_cases hlow : ∃ x ∈ B, (B.filter (G.Adj x)).card ≤ 3
    · obtain ⟨vs, d, b, cs, hvn, hvc, hd, hle13, hb, hcs, henc, hsum⟩ :=
        õ G ht B (ĥ.1 (by omega)) 3 j hlow
      rw [C] at hle13 hb
      obtain ⟨⟨⟨hb30, _⟩, _⟩, _⟩ := by simpa only [Bool.and_eq_true] using Đ
      have Q : ν (υ cs b) = 32 := by omega
      have v0 : d = 3 := by
        have : d = 2 ∨ d = 3 := by omega
        rcases this with rfl | rfl
        · have D : b = Ð := Ă (ß.1 Ď b hb)
          subst D; have := Ŏ Ð cs hcs (by decide) hb30; omega
        · rfl
      subst v0
      have U : b ∈ î := Ă (ß.1 ď b hb)
      have D : b = Θ := by
        by_contra hne; have := ï b cs U hne hcs; omega
      subst D
      have z := γ1 Θ _ (by decide) ŉ cs hcs Q
      obtain ⟨m, hm_mem, hm_eq⟩ := ã.1 z
      have l := Ă (ß.1 Ū m hm_mem)
      rw [hm_eq] at l
      obtain ⟨base, hperm, hbase_enc⟩ := á G (θ m.2.2.2.1 m.2.2.2.2) vs
      rw [henc] at hbase_enc
      have f : base.Nodup := hperm.nodup_iff.mpr hvn
      have g : base.toFinset = B := by rw [← hvc]; ext x; exact List.mem_toFinset.trans (hperm.mem_iff.trans List.mem_toFinset.symm)
      rw [← hbase_enc] at l
      obtain ⟨⟨ca2, ca4⟩, ca8⟩ := by simpa only [Bool.and_eq_true] using ū
      simp only [List.mem_cons, List.not_mem_nil, or_false] at l
      rcases l with h | h | h
      · exact ⟨base, _, 6, 38, f, g, Ω _ _ _ _, by rw [h]; exact ca2⟩
      · exact ⟨base, _, 7, 42, f, g, Ω _ _ _ _, by rw [h]; exact ca4⟩
      · exact ⟨base, _, 7, 40, f, g, Ω _ _ _ _, by rw [h]; exact ca8⟩
    · push Not at hlow
      have H : ∀ x ∈ B, (B.filter (G.Adj x)).card = 4 := fun x hx => by
        by_contra hne
        have v1 : 64 < ∑ y ∈ B, (B.filter (G.Adj y)).card :=
          (show 64 = ∑ _ ∈ B, 4 by simp [C]).trans_lt (sum_lt_sum (fun y hy => by have := hlow y hy; omega) ⟨x, hx, by have := hlow x hx; omega⟩)
        omega
      obtain ⟨base, f, g, hchk⟩ := đ G ht B C j H
      exact ⟨base, _, 5, 38, f, g, Ω _ _ _ _, hchk⟩
  obtain ⟨base, W, ew, lo, f, hb, hvalid, cert⟩ := E
  let c := N.toList
  have t : c.Nodup := nodup_toList N
  have hf : c.toFinset = N := by ext x; simp [c]
  have X : c.length = 4 := by rw [← ı t, hf, F]
  have ha : ∀ x ∈ c, G.Adj v x := fun x hx => (G.mem_neighborFinset v x).mp (show x ∈ N from hf ▸ Î.2 hx)
  have L : ∀ x ∈ base, ¬ G.Adj v x := fun x hx => ((Gᶜ.mem_neighborFinset v x).mp (show x ∈ B from hb ▸ Î.2 hx)).2
  have n : (c ++ base).Nodup := ŝ.2 ⟨t, f, fun x hx y hy e => L y hy (e ▸ ha x hx)⟩
  let cs := χ G base c
  have P : cs.length = 4 := by simp [cs, χ, X]
  have R : ∀ a ∈ cs, a ∈ (ξ (ζ G base)).map Prod.fst := fun a ha' => by
    obtain ⟨x, _, rfl⟩ := ã.1 ha'
    let S := base.toFinset.filter (G.Adj x)
    have p := ð G base f S (filter_subset ..) (Λ G ht _ x)
    exact ã.2 ⟨_, by rwa [← Ģ G base x] at p, rfl⟩
  have A : Gᶜ.IsClique (c.toFinset : Set (Fin 21)) := by
    rw [ġ]; intro x hx y hy hxy
    exact Ļ ht v (ha x (Î.1 hx)) (ha y (Î.1 hy)) hxy
  have Y : φ 7 (ξ (ζ G base)) cs = true := Ć G univ 7 o c base n (subset_univ _) A
  have J : (cs.map (δ (ζ G base).length)).sum ≤ 14 := by
    have K : cs.map (δ (ζ G base).length) = c.map (fun x => (B.filter (G.Adj x)).card) := by
      simp only [cs, χ, List.map_map]
      exact Ĺ fun x _ => by
        simp only [Function.comp_def, É, ė]
        change Ô G base x = (B.filter (G.Adj x)).card; rw [Ψ G f, hb]
    rw [K, ← List.sum_toFinset _ t, hf]
    have T : ∀ u ∈ N, (B.filter (G.Adj u)).card + 1 ≤ G.degree u := fun u hu => by
      have Z : G.Adj v u := (G.mem_neighborFinset v u).mp hu
      have r : v ∉ B.filter (G.Adj u) := fun h => ((Gᶜ.mem_neighborFinset v v).mp (À.1 h).1).1 rfl
      have M : insert v (B.filter (G.Adj u)) ⊆ G.neighborFinset u := fun y hy => by
        rw [G.mem_neighborFinset]; rcases Ń.1 hy with rfl | h
        · exact Z.symm
        · exact (À.1 h).2
      have hc' := ž M; rw [Ĳ r, G.card_neighborFinset_eq_degree] at hc'; omega
    have k := ë T; rw [ö] at k; simp [F] at k; omega
  exact Ě 7 (ζ G base) cs ((ξ (ζ G base)).map Prod.fst) 4 P R Y
    (fun _ => false) 0 14 ew 0 lo W hvalid cert (Nat.mul_le_mul_right ew J) (Ì cs)



lemma γ3 (Q : Γ (Fin 21)) [Ξ Q.Adj] (hQ : Q.CliqueFree 3)
    (D : (∑ x : Fin 21, (univ.filter (Q.Adj x)).card) < 102) :
    ∃ s, Q.IsNIndepSet 7 s := by
  by_contra hc
  rw [← ą] at hc
  have G : ∀ x : Fin 21, (univ.filter (Q.Adj x)).card = Q.degree x := fun x => by
    rw [← Ą, Q.card_neighborFinset_eq_degree]
  simp only [G] at D
  obtain ⟨k, hk⟩ := Ç Q
  have a : ∀ v : Fin 21, 3 ≤ Q.degree v ∧ Q.degree v ≤ 6 := fun v => by
    have := ι Q hQ hc v; have := ρ Q hQ hc v γ10; have := η Q v; omega
  let T3 := univ.filter (fun v : Fin 21 => Q.degree v = 3)
  let T4 := univ.filter (fun v : Fin 21 => Q.degree v = 4)
  let T5 := univ.filter (fun v : Fin 21 => Q.degree v = 5)
  let T6 := univ.filter (fun v : Fin 21 => Q.degree v = 6)
  have v7 : T3.card + T4.card + T5.card + T6.card = 21 := by
    have h2 := sum_congr (s₁ := univ) (s₂ := univ) rfl (fun v _ => show
      (if Q.degree v = 3 then 1 else 0) + (if Q.degree v = 4 then 1 else 0) +
      (if Q.degree v = 5 then 1 else 0) + (if Q.degree v = 6 then 1 else 0) = 1 by have := a v; split_ifs <;> omega)
    simpa only [ö, ← card_filter, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] using h2
  have v9 : 3 * T3.card + 4 * T4.card + 5 * T5.card + 6 * T6.card = ∑ v : Fin 21, Q.degree v := by
    have h2 := sum_congr (s₁ := univ) (s₂ := univ) rfl (fun v _ => show
      (if Q.degree v = 3 then 3 else 0) + (if Q.degree v = 4 then 4 else 0) +
      (if Q.degree v = 5 then 5 else 0) + (if Q.degree v = 6 then 6 else 0) = Q.degree v by have := a v; split_ifs <;> omega)
    simp only [ö, ← sum_filter, sum_const, smul_eq_mul] at h2
    have : T3.card * 3 + T4.card * 4 + T5.card * 5 + T6.card * 6 = ∑ v : Fin 21, Q.degree v := h2
    omega
  have w9 : 98 * T3.card + 96 * T4.card + 100 * T5.card + 112 * T6.card ≤ 21 * (∑ v : Fin 21, Q.degree v) := by
    have w4 := Â Q hQ
    rw [← w4, Ő, ← ö]
    have w2 : ∀ v : Fin 21,
        ((if Q.degree v = 3 then 98 else 0) + (if Q.degree v = 4 then 96 else 0) +
         (if Q.degree v = 5 then 100 else 0) + (if Q.degree v = 6 then 112 else 0)) ≤
        (∑ x ∈ Qᶜ.neighborFinset v, ((Qᶜ.neighborFinset v).filter (Q.Adj x)).card) + 2 * (Q.degree v * Q.degree v) := fun v => by
      have := a v; have := η Q v
      have w3 : Q.degree v = 3 ∨ Q.degree v = 4 ∨ Q.degree v = 5 ∨ Q.degree v = 6 := by omega
      rcases w3 with h | h | h | h
      · have := γ Q hQ hc v (by omega) ũ; simp [h]; omega
      · have := γ Q hQ hc v (by omega) Ŭ; simp [h]; omega
      · have := γ Q hQ hc v (by omega) γ9; simp [h]; omega
      · have := γ Q hQ hc v (by omega) γ8; simp [h]; omega
    have A := ë (fun v (_ : v ∈ univ) => w2 v)
    simp only [ö, ← sum_filter, sum_const, smul_eq_mul] at A
    change T3.card * 98 + T4.card * 96 + T5.card * 100 + T6.card * 112 ≤ _ at A
    rw [ö]; linarith
  have v4 : T3.card = 0 := by
    by_contra hne
    obtain ⟨v, hv⟩ := ĥ.1 (Nat.pos_of_ne_zero hne)
    have L : Q.degree v = 3 := (À.1 hv).2
    have v2 := γ Q hQ hc v (by have := η Q v; omega) ũ
    have v3 := ω Q hQ v
    let N3 := (Q.neighborFinset v).filter (fun u => Q.degree u = 3)
    have h2 := sum_le_sum (s := Q.neighborFinset v) fun u _ => show 4 ≤ Q.degree u + if Q.degree u = 3 then 1 else 0 by have := a u; split_ifs <;> omega
    simp only [ö, ← card_filter, sum_const, smul_eq_mul, Q.card_neighborFinset_eq_degree, L] at h2
    change 3 * 4 ≤ (∑ u ∈ Q.neighborFinset v, Q.degree u) + N3.card at h2
    have M : v ∉ N3 := fun h => Q.irrefl ((Q.mem_neighborFinset v v).mp (À.1 h).1)
    have q : insert v N3 ⊆ T3 := fun x hx => by
      rcases Ń.1 hx with rfl | hx
      · exact hv
      · exact À.2 ⟨mem_univ _, (À.1 hx).2⟩
    have := ž q; rw [Ĳ M] at this; omega
  have w0 : ∑ v : Fin 21, Q.degree v = 100 := by omega
  have v6 : 5 ≤ T4.card ∧ T4.card ≤ 7 := by omega
  have p : ∀ v : Fin 21, 4 ≤ Q.degree v := fun v => by
    by_contra hlt4
    have L : Q.degree v = 3 := by have := a v; omega
    have v1 : v ∈ T3 := À.2 ⟨mem_univ _, L⟩
    have := ĥ.2 ⟨v, v1⟩; omega
  have b : ∀ v ∈ T4, 3 ≤ (T4.filter (Q.Adj v)).card := fun v hv => by
    have v0 : Q.degree v = 4 := (À.1 hv).2
    have v2 := γ Q hQ hc v (by have := η Q v; omega) Ŭ
    have v3 := ω Q hQ v
    have U : ∑ u ∈ Q.neighborFinset v, Q.degree u ≤ 17 := by
      by_contra hge18
      exact Ĉ Q hQ hc v v0 (by omega) (by omega)
    have h2 := sum_le_sum (s := Q.neighborFinset v) fun u _ => show 5 ≤ Q.degree u + if Q.degree u = 4 then 1 else 0 by have := p u; split_ifs <;> omega
    simp only [ö, ← card_filter, sum_const, smul_eq_mul, Q.card_neighborFinset_eq_degree, v0] at h2
    have V : (Q.neighborFinset v).filter (fun u => Q.degree u = 4) = T4.filter (Q.Adj v) := by
      ext u; simp only [T4, mem_filter, Q.mem_neighborFinset, mem_univ, true_and]; exact and_comm
    rw [V] at h2; omega
  have c : ∀ x ∈ T4, ∀ y ∈ T4, x ≠ y → ¬ Q.Adj x y → (T4.filter (fun u => Q.Adj x u ∧ Q.Adj y u)).card ≤ 2 := by
    intro x hx y hy K t; by_contra! hge3
    have z1 : Q.degree x = 4 := (À.1 hx).2; have w1 : Q.degree y = 4 := (À.1 hy).2
    let Bx := Qᶜ.neighborFinset x
    have z0 : Bx.card = 16 := by have := η Q x; change Bx.card + Q.degree x + 1 = 21 at this; omega
    let C := T4.filter (fun u => Q.Adj x u ∧ Q.Adj y u); let Dy := Bx.filter (Q.Adj y)
    have Z : Disjoint C Dy := γ4.2 fun u huC huD =>
      ((Qᶜ.mem_neighborFinset x u).mp (À.1 huD).1).2 (À.1 huC).2.1
    have q : C ∪ Dy ⊆ Q.neighborFinset y := fun u hu => by
      rw [Q.mem_neighborFinset]; rcases γ17.1 hu with h | h
      · exact (À.1 h).2.2
      · exact (À.1 h).2
    have v5 : Dy.card ≤ 1 := by
      have A := ž q; rw [card_union_of_disjoint Z, Q.card_neighborFinset_eq_degree, w1] at A
      change 3 ≤ C.card at hge3; omega
    let R := Bx \ insert y Dy
    have w6 : 14 ≤ R.card := by
      have h1 := card_sdiff_add_card_inter Bx (insert y Dy)
      change R.card + (Bx ∩ insert y Dy).card = Bx.card at h1
      have h2 : (Bx ∩ insert y Dy).card ≤ (insert y Dy).card := ž inter_subset_right
      have h3 := card_insert_le y Dy; omega
    obtain ⟨W, hWR, hWc⟩ := exists_subset_card_eq w6
    have B : ∃ I : Ü (Fin 21), I ⊆ W ∧ Qᶜ.IsNClique 5 I := by
      by_contra hno5; push Not at hno5
      obtain ⟨H, inst, hHtf, hHno, _⟩ := Å Q hQ W hWc hno5
      exact γ7 H ⟨hHtf, hHno⟩
    obtain ⟨I, hIW, hIcl⟩ := B
    have X : ∀ w ∈ I, Qᶜ.Adj x w := fun w hw => (Qᶜ.mem_neighborFinset x w).mp (ŏ.1 (hWR (hIW hw))).1
    have T : ∀ w ∈ I, Qᶜ.Adj y w := fun w hw => by
      have N := ŏ.1 (hWR (hIW hw))
      exact ⟨fun h => N.2 (Ń.2 (Or.inl h.symm)), fun h => N.2 (Ń.2 (Or.inr (À.2 ⟨N.1, h⟩)))⟩
    refine hc (insert x (insert y I)) ((hIcl.insert T).insert fun w hw => ?_)
    rcases Ń.1 hw with rfl | hw
    · exact ⟨K, t⟩
    · exact X w hw
  have Y : ∃ x ∈ T4, T4.card ≤ (T4.filter (Q.Adj x)).card + 3 := by
    by_cases hle6 : T4.card ≤ 6
    · obtain ⟨x, hx⟩ := ĥ.1 (show 0 < T4.card by omega); exact ⟨x, hx, by have := b x hx; omega⟩
    · have P : T4.card = 7 := by omega
      have z : Even (∑ x ∈ T4, (T4.filter (Q.Adj x)).card) := by
        let e : Fin 7 ≃ T4 := (Fintype.equivFinOfCardEq (by simpa [Fintype.card_coe] using P)).symm
        let f : Fin 7 ↪ Fin 21 := ⟨fun i => (e i).val, fun _ _ h => e.injective (Subtype.ext h)⟩
        let : Ξ (Q.comap f).Adj := fun i j => inferInstanceAs (Decidable (Q.Adj (f i) (f j)))
        let H : Γ (Fin 7) := Q.comap f
        have J : (∑ i : Fin 7, H.degree i) = ∑ x ∈ T4, (T4.filter (Q.Adj x)).card := by
          have h1 : ∀ i : Fin 7, H.degree i = (T4.filter (Q.Adj (e i).val)).card := fun i => by
            rw [← H.card_neighborFinset_eq_degree, Ą]
            refine card_bij (fun j _ => (e j).val)
              (fun j hj => À.2 ⟨(e j).property, (À.1 hj).2⟩)
              (fun _ _ _ _ h => e.injective (Subtype.ext h))
              (fun y hy => by
                obtain ⟨hyS, ha⟩ := À.1 hy
                refine ⟨e.symm ⟨y, hyS⟩, À.2 ⟨mem_univ _, ?_⟩, by simp⟩
                change Q.Adj (e i).val (e (e.symm ⟨y, hyS⟩)).val
                simpa using ha)
          calc (∑ i : Fin 7, H.degree i) = ∑ i : Fin 7, (T4.filter (Q.Adj (e i).val)).card := ă rfl fun i _ => h1 i
            _ = ∑ x : T4, (T4.filter (Q.Adj x.val)).card := Equiv.sum_comp e (fun x : T4 => (T4.filter (Q.Adj x.val)).card)
            _ = ∑ x ∈ T4, (T4.filter (Q.Adj x)).card := Finset.sum_coe_sort T4 (fun x => (T4.filter (Q.Adj x)).card)
        rw [← J]; exact Ç H
      have w8 : 21 ≤ ∑ x ∈ T4, (T4.filter (Q.Adj x)).card := (show 21 = ∑ _ ∈ T4, 3 by simp [P]).trans_le (ë b)
      obtain ⟨m, hm⟩ := z
      by_contra! hall
      have w7 : ∑ x ∈ T4, (T4.filter (Q.Adj x)).card ≤ 21 :=
        (sum_le_sum (g := fun _ => 3) fun x hx => by have := hall x hx; omega).trans_eq (by simp [P])
      omega
  obtain ⟨x, hx, hxd⟩ := Y
  let Nx := T4.filter (Q.Adj x); let R := T4 \ insert x Nx
  have r : insert x Nx ⊆ T4 := fun u hu => by
    rcases Ń.1 hu with rfl | hu
    · exact hx
    · exact (À.1 hu).1
  have v8 : R.card ≤ 2 := by
    have := card_sdiff_of_subset r
    rw [Ĳ (fun h => Q.irrefl (À.1 h).2)] at this
    change R.card = T4.card - (Nx.card + 1) at this
    change T4.card ≤ Nx.card + 3 at hxd; omega
  have E : 3 ≤ Nx.card := b x hx
  have d : ∀ u ∈ Nx, (T4.filter (Q.Adj u)).erase x ⊆ R := fun u hu w hw => by
    obtain ⟨hwx, hw'⟩ := mem_erase.mp hw; obtain ⟨hwS4, huw⟩ := À.1 hw'
    refine ŏ.2 ⟨hwS4, fun hm => ?_⟩
    rcases Ń.1 hm with rfl | hwNx
    · exact hwx rfl
    · exact hQ _ (γ12.2 ⟨(À.1 hu).2, (À.1 hwNx).2, huw⟩)
  have l : ∀ u ∈ Nx, 2 ≤ ((T4.filter (Q.Adj u)).erase x).card := fun u hu => by
    have := b u (À.1 hu).1
    rw [card_erase_of_mem (À.2 ⟨hx, (À.1 hu).2.symm⟩)]; omega
  have o : ∀ u ∈ Nx, R ⊆ T4.filter (Q.Adj u) := fun u hu => by
    have w5 : (T4.filter (Q.Adj u)).erase x = R := eq_of_subset_of_card_le (d u hu) (by have := l u hu; omega)
    rw [← w5]; exact erase_subset x _
  obtain ⟨u0, hu0⟩ := ĥ.1 (show 0 < Nx.card by omega)
  obtain ⟨y, hyR⟩ := ĥ.1 (lt_of_lt_of_le (by have := l u0 hu0; omega) (ž (d u0 hu0)))
  have S : y ∈ T4 := (ŏ.1 hyR).1; have n := (ŏ.1 hyR).2
  have K : x ≠ y := fun h => n (Ń.2 (Or.inl h.symm))
  have t : ¬ Q.Adj x y := fun h => n (Ń.2 (Or.inr (À.2 ⟨S, h⟩)))
  have F : Nx ⊆ T4.filter (fun u => Q.Adj x u ∧ Q.Adj y u) := fun u hu =>
    À.2 ⟨(À.1 hu).1, (À.1 hu).2, (À.1 (o u hu hyR)).2.symm⟩
  have := le_trans E (ž F)
  have := c x hx y S K t; omega

section Final
open scoped Classical
theorem sol :
    ∀ Q : SimpleGraph (Fin 21), Q.CliqueFree 3 →
      (∑ x : Fin 21, (univ.filter (Q.Adj x)).card) < 102 →
      ∃ s, Q.IsNIndepSet 7 s :=
  fun Q hQ hlt => γ3 Q hQ hlt
end Final

end OMA_E151_H1

theorem OMA.solution : OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 :=
  OMA_E151_H1.sol
