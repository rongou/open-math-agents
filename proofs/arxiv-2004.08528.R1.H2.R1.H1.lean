import OMAReductions.R_arxiv_2004_08528_R1_H2_R1

/-!
# Pelikán's Subdivision Theorem (`arxiv-2004.08528.R1.H2.R1.H1`)

Every finite nonempty simple graph `G` with minimum degree at least `4` contains a
subdivision of `K_5^-` (`(⊤ : SimpleGraph (Fin 5)).deleteEdges {s(0, 1)}`).

We formalize the elementary ordered-clique reduction proof of Diwan (arXiv:2004.08528,
Sections 3–4, following Mader's method) specialized to `d = 4`.
-/

namespace PelikanProof

open SimpleGraph OMA.S_arxiv_2004_08528 OMA.R_arxiv_2004_08528_R1_H2_R1

section WalkHelpers

variable {V : Type}

/-- Delete all edges incident to vertices in `S`. -/
def deleteVerts [DecidableEq V] (G : SimpleGraph V) (S : Finset V) : SimpleGraph V where
  Adj x y := x ∉ S ∧ y ∉ S ∧ G.Adj x y
  symm := ⟨fun _ _ h => ⟨h.2.1, h.1, h.2.2.symm⟩⟩
  loopless := ⟨fun x h => G.loopless.irrefl x h.2.2⟩

lemma deleteVerts_adj [DecidableEq V] {G : SimpleGraph V} {S : Finset V} {x y : V} :
    (deleteVerts G S).Adj x y ↔ x ∉ S ∧ y ∉ S ∧ G.Adj x y := Iff.rfl

lemma le_sub_ite_one {a b : ℕ} {P : Prop} [Decidable P] (h : a + 1 ≤ b) :
    a ≤ b - (if P then 1 else 0) := by
  split_ifs <;> omega

/-- Cast endpoints of a walk without changing its support. -/
def walkCast {G : SimpleGraph V} {a₁ a₂ b₁ b₂ : V} (ha : a₁ = a₂) (hb : b₁ = b₂)
    (p : G.Walk a₁ b₁) : G.Walk a₂ b₂ := ha ▸ hb ▸ p

@[simp]
lemma walkCast_support {G : SimpleGraph V} {a₁ a₂ b₁ b₂ : V} (ha : a₁ = a₂) (hb : b₁ = b₂)
    (p : G.Walk a₁ b₁) : (walkCast ha hb p).support = p.support := by
  subst ha; subst hb; rfl

/-- Map a walk along an adjacency-preserving predicate on its support. -/
def mapWalkOn {G G' : SimpleGraph V} {P : V → Prop} :
    ∀ {a b : V} (p : G.Walk a b), (∀ v ∈ p.support, P v) →
      (∀ x y, P x → P y → G.Adj x y → G'.Adj x y) → G'.Walk a b
  | _, _, Walk.nil, _, _ => Walk.nil
  | _, _, Walk.cons h q, hP, hadj =>
    Walk.cons (hadj _ _ (hP _ (by simp)) (hP _ (by simp [Walk.start_mem_support])) h)
      (mapWalkOn q (fun v hv => hP v (by simp [hv])) hadj)

@[simp]
lemma mapWalkOn_support {G G' : SimpleGraph V} {P : V → Prop} {a b : V}
    (p : G.Walk a b) (hP : ∀ v ∈ p.support, P v)
    (hadj : ∀ x y, P x → P y → G.Adj x y → G'.Adj x y) :
    (mapWalkOn p hP hadj).support = p.support := by
  induction p with
  | nil => rfl
  | cons h q ih =>
    simp only [mapWalkOn, Walk.support_cons]
    exact congrArg (List.cons _) (ih _)

lemma mapWalkOn_isPath {G G' : SimpleGraph V} {P : V → Prop} {a b : V}
    {p : G.Walk a b} (hp : p.IsPath) (hP : ∀ v ∈ p.support, P v)
    (hadj : ∀ x y, P x → P y → G.Adj x y → G'.Adj x y) :
    (mapWalkOn p hP hadj).IsPath := by
  rw [Walk.isPath_def, mapWalkOn_support]
  exact hp.support_nodup

lemma deleteVerts_walk_not_mem [DecidableEq V] {G : SimpleGraph V} {S : Finset V} {a b : V}
    (p : (deleteVerts G S).Walk a b) (ha : a ∉ S) : ∀ v ∈ p.support, v ∉ S := by
  induction p with
  | nil =>
    intro v hv
    simp only [Walk.support_nil, List.mem_singleton] at hv
    exact hv ▸ ha
  | cons h q ih =>
    intro v hv
    simp only [Walk.support_cons, List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact h.1
    · exact ih h.2.1 v hv

lemma deleteVerts_walk_not_mem_of_ne [DecidableEq V] {G : SimpleGraph V} {S : Finset V} {a b : V}
    (p : (deleteVerts G S).Walk a b) (hab : a ≠ b) : ∀ v ∈ p.support, v ∉ S := by
  cases p with
  | nil => exact absurd rfl hab
  | cons h q => exact deleteVerts_walk_not_mem (Walk.cons h q) h.1

/-- Lift a walk from `deleteVerts G S` to `G` with identical support. -/
def liftWalk [DecidableEq V] {G : SimpleGraph V} {S : Finset V} {a b : V}
    (p : (deleteVerts G S).Walk a b) : G.Walk a b :=
  mapWalkOn p (fun _ _ => True.intro) (fun _ _ _ _ h => h.2.2)

@[simp]
lemma liftWalk_support [DecidableEq V] {G : SimpleGraph V} {S : Finset V} {a b : V}
    (p : (deleteVerts G S).Walk a b) : (liftWalk p).support = p.support :=
  mapWalkOn_support p _ _

lemma liftWalk_isPath [DecidableEq V] {G : SimpleGraph V} {S : Finset V} {a b : V}
    {p : (deleteVerts G S).Walk a b} (hp : p.IsPath) : (liftWalk p).IsPath :=
  mapWalkOn_isPath hp _ _

/-- Restrict a walk in `G` whose support avoids `S` to `deleteVerts G S`. -/
def restrictWalk [DecidableEq V] {G : SimpleGraph V} {S : Finset V} {a b : V}
    (p : G.Walk a b) (hS : ∀ v ∈ p.support, v ∉ S) : (deleteVerts G S).Walk a b :=
  mapWalkOn p hS (fun _ _ hx hy h => ⟨hx, hy, h⟩)

@[simp]
lemma restrictWalk_support [DecidableEq V] {G : SimpleGraph V} {S : Finset V} {a b : V}
    (p : G.Walk a b) (hS : ∀ v ∈ p.support, v ∉ S) :
    (restrictWalk p hS).support = p.support :=
  mapWalkOn_support p hS _

lemma restrictWalk_isPath [DecidableEq V] {G : SimpleGraph V} {S : Finset V} {a b : V}
    {p : G.Walk a b} (hp : p.IsPath) (hS : ∀ v ∈ p.support, v ∉ S) :
    (restrictWalk p hS).IsPath :=
  mapWalkOn_isPath hp hS _

lemma walk_support_cons_head {G : SimpleGraph V} {a b : V} (q : G.Walk a b) :
    ∃ zs : List V, q.support = a :: zs := by
  cases q with
  | nil => exact ⟨[], rfl⟩
  | cons _ rest => exact ⟨rest.support, rfl⟩

lemma path_append_isPath {G : SimpleGraph V} {a w b : V}
    {p : G.Walk a w} {q : G.Walk w b}
    (hp : p.IsPath) (hq : q.IsPath)
    (hdisj : ∀ v, v ∈ p.support → v ∈ q.support → v = w) :
    (p.append q).IsPath := by
  rw [Walk.isPath_def, Walk.support_append]
  have hq_nodup : q.support.Nodup := hq.support_nodup
  have htail_nodup : q.support.tail.Nodup := hq_nodup.tail
  rw [List.nodup_append]
  refine ⟨hp.support_nodup, htail_nodup, ?_⟩
  intro x hx y hy hxy
  subst hxy
  have hx_q : x ∈ q.support := List.mem_of_mem_tail hy
  have hxw : x = w := hdisj x hx hx_q
  subst hxw
  obtain ⟨zs, hq_eq⟩ := walk_support_cons_head q
  rw [hq_eq] at hq_nodup hy
  exact (List.nodup_cons.mp hq_nodup).1 hy

lemma mem_support_append_iff {G : SimpleGraph V} {a w b : V}
    (p : G.Walk a w) (q : G.Walk w b) (v : V) :
    v ∈ (p.append q).support ↔ v ∈ p.support ∨ v ∈ q.support := by
  rw [Walk.support_append, List.mem_append]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (List.mem_of_mem_tail h)
  · rintro (h | h)
    · exact Or.inl h
    · obtain ⟨zs, hq⟩ := walk_support_cons_head q
      rw [hq, List.mem_cons] at h
      rcases h with rfl | hzs
      · exact Or.inl (Walk.end_mem_support p)
      · exact Or.inr (by simpa [hq] using hzs)

lemma path_concat_isPath {G : SimpleGraph V} {a w b : V}
    {p : G.Walk a w} (hp : p.IsPath) (hadj : G.Adj w b) (hb : b ∉ p.support) :
    (p.concat hadj).IsPath := by
  rw [Walk.concat_eq_append]
  apply path_append_isPath hp
  · exact Walk.IsPath.cons Walk.IsPath.nil (by simpa using hadj.ne)
  · intro v hvp hvq
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hvq
    rcases hvq with rfl | rfl
    · rfl
    · exact absurd hvp hb

lemma mem_support_concat_iff {G : SimpleGraph V} {a w b : V}
    (p : G.Walk a w) (hadj : G.Adj w b) (v : V) :
    v ∈ (p.concat hadj).support ↔ v ∈ p.support ∨ v = b := by
  rw [Walk.support_concat, List.mem_append, List.mem_singleton]

lemma path_split_last {G : SimpleGraph V} :
    ∀ {a b : V} (p : G.Walk a b), p.IsPath → a ≠ b →
      ∃ (w : V) (q : G.Walk a w), G.Adj w b ∧ q.IsPath ∧
        p.support = q.support ++ [b] ∧ b ∉ q.support
  | _, _, Walk.nil, _, hab => absurd rfl hab
  | a, b, Walk.cons h Walk.nil, _, hab =>
    ⟨a, Walk.nil, h, Walk.IsPath.nil, rfl, by simpa using hab.symm⟩
  | a, b, Walk.cons (v := c) h (Walk.cons h2 rest), hp, _ => by
    rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons] at hp
    have hrest_path : (Walk.cons h2 rest).IsPath := by rw [Walk.isPath_def]; exact hp.2
    have hcb : c ≠ b := by
      intro hcb
      subst hcb
      have hsub := hp.2
      rw [Walk.support_cons, List.nodup_cons] at hsub
      exact hsub.1 (Walk.end_mem_support rest)
    obtain ⟨w, q, hwb, hq, hsupp, hbq⟩ := path_split_last (Walk.cons h2 rest) hrest_path hcb
    have ha_not_q : a ∉ q.support := fun haq =>
      hp.1 (by rw [hsupp]; exact List.mem_append_left _ haq)
    have hab' : a ≠ b := fun h' => by
      subst h'
      exact hp.1 (Walk.end_mem_support (Walk.cons h2 rest))
    refine ⟨w, Walk.cons h q, hwb, Walk.IsPath.cons hq ha_not_q, ?_, ?_⟩
    · change a :: (Walk.cons h2 rest).support = (a :: q.support) ++ [b]
      rw [hsupp]
      rfl
    · simp only [Walk.support_cons, List.mem_cons, not_or]
      exact ⟨hab'.symm, hbq⟩

lemma edge_isPath {G : SimpleGraph V} {a b : V} (h : G.Adj a b) :
    (Walk.cons h Walk.nil).IsPath :=
  Walk.IsPath.cons Walk.IsPath.nil (by simpa using h.ne)

lemma mem_support_reverse_iff {G : SimpleGraph V} {a b : V} (p : G.Walk a b) (v : V) :
    v ∈ p.reverse.support ↔ v ∈ p.support := by
  rw [Walk.support_reverse, List.mem_reverse]

end WalkHelpers

section Reduction

variable {V : Type} [Fintype V] [DecidableEq V]

/-- A reduction state: active vertices `A`, graph `G` supported on `A`, ordered clique `K`. -/
structure State (V : Type) where
  A : Finset V
  G : SimpleGraph V
  K : List V

def Valid (s : State V) : Prop :=
  s.K.Nodup ∧
  (∀ v ∈ s.K, v ∈ s.A) ∧
  (∀ x y, s.G.Adj x y → x ∈ s.A ∧ y ∈ s.A) ∧
  (∀ x ∈ s.K, ∀ y ∈ s.K, x ≠ y → s.G.Adj x y)

/-- The first vertex in `L` not adjacent to `u` in `G`. -/
noncomputable def firstNonNbr (G : SimpleGraph V) (u : V) : List V → Option V
  | [] => none
  | v :: vs =>
    letI := Classical.dec (G.Adj u v)
    if G.Adj u v then firstNonNbr G u vs else some v

omit [Fintype V] [DecidableEq V] in
lemma firstNonNbr_mem {G : SimpleGraph V} {u v : V} {L : List V}
    (h : firstNonNbr G u L = some v) : v ∈ L ∧ ¬ G.Adj u v := by
  induction L with
  | nil => simp [firstNonNbr] at h
  | cons x xs ih =>
    simp only [firstNonNbr] at h
    by_cases hux : G.Adj u x
    · rw [if_pos hux] at h
      obtain ⟨hmem, hna⟩ := ih h
      exact ⟨List.mem_cons_of_mem x hmem, hna⟩
    · rw [if_neg hux] at h
      injection h with hxv
      subst hxv
      exact ⟨List.mem_cons_self, hux⟩

omit [Fintype V] [DecidableEq V] in
lemma firstNonNbr_exists {G : SimpleGraph V} {u : V} {L : List V}
    (h : ∃ v ∈ L, ¬ G.Adj u v) : ∃ v, firstNonNbr G u L = some v := by
  induction L with
  | nil => obtain ⟨_, hm, _⟩ := h; cases hm
  | cons x xs ih =>
    simp only [firstNonNbr]
    by_cases hux : G.Adj u x
    · rw [if_pos hux]
      apply ih
      obtain ⟨v, hv, hna⟩ := h
      rcases List.mem_cons.mp hv with rfl | hvs
      · exact absurd hux hna
      · exact ⟨v, hvs, hna⟩
    · rw [if_neg hux]
      exact ⟨x, rfl⟩

omit [Fintype V] [DecidableEq V] in
lemma firstNonNbr_adj_before {G : SimpleGraph V} {u v : V} {L : List V}
    (hnodup : L.Nodup) (h : firstNonNbr G u L = some v) :
    ∀ {i j : ℕ} (hi : i < L.length) (hj : j < L.length),
      L[j] = v → i < j → G.Adj u L[i] := by
  induction L with
  | nil => simp [firstNonNbr] at h
  | cons x xs ih =>
    intro i j hi hj hget hij
    obtain ⟨hx_not, hxs_nodup⟩ := List.nodup_cons.mp hnodup
    simp only [firstNonNbr] at h
    by_cases hux : G.Adj u x
    · rw [if_pos hux] at h
      cases i with
      | zero => simpa using hux
      | succ i' =>
        cases j with
        | zero => omega
        | succ j' =>
          exact ih hxs_nodup h (by simp at hi; omega) (by simp at hj; omega)
            (by simpa using hget) (by omega)
    · rw [if_neg hux] at h
      injection h with hxv
      subst hxv
      cases j with
      | zero => omega
      | succ j' =>
        exfalso
        have hmem : xs[j']'(by simp at hj; omega) ∈ xs := List.getElem_mem _
        have heq : xs[j']'(by simp at hj; omega) = x := by simpa using hget
        exact hx_not (heq ▸ hmem)

omit [Fintype V] in
lemma firstNonNbr_deleteVerts {G : SimpleGraph V} {S : Finset V} {u : V} {L : List V}
    (hu : u ∉ S) (hL : ∀ v ∈ L, v ∉ S) :
    firstNonNbr (deleteVerts G S) u L = firstNonNbr G u L := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [firstNonNbr]
    have hx : x ∉ S := hL x List.mem_cons_self
    have hadj : (deleteVerts G S).Adj u x ↔ G.Adj u x := by
      simp [deleteVerts, hu, hx]
    by_cases hux : G.Adj u x
    · rw [if_pos (hadj.mpr hux), if_pos hux]
      exact ih (fun v hv => hL v (List.mem_cons_of_mem x hv))
    · rw [if_neg (fun h => hux (hadj.mp h)), if_neg hux]

/-- Graph obtained by deleting `v₁` and rewiring its outside neighbors to their first
non-neighbor in `K'`. -/
noncomputable def delGraph (A : Finset V) (G : SimpleGraph V) (v₁ : V) (K' : List V) :
    SimpleGraph V where
  Adj x y :=
    x ∈ A.erase v₁ ∧ y ∈ A.erase v₁ ∧
    (G.Adj x y ∨
      (x ∉ K' ∧ G.Adj x v₁ ∧ firstNonNbr G x K' = some y) ∨
      (y ∉ K' ∧ G.Adj y v₁ ∧ firstNonNbr G y K' = some x))
  symm := ⟨fun x y h => by
    refine ⟨h.2.1, h.1, ?_⟩
    rcases h.2.2 with h1 | h2 | h3
    · exact Or.inl h1.symm
    · exact Or.inr (Or.inr h2)
    · exact Or.inr (Or.inl h3)⟩
  loopless := ⟨fun x h => by
    rcases h.2.2 with h1 | h2 | h3
    · exact G.loopless.irrefl x h1
    · exact h2.1 (firstNonNbr_mem h2.2.2).1
    · exact h3.1 (firstNonNbr_mem h3.2.2).1⟩

omit [Fintype V] in
lemma delGraph_adj_outside {A : Finset V} {G : SimpleGraph V} {v₁ : V} {K' : List V}
    {x y : V} (hxA : x ∈ A.erase v₁) (hyA : y ∈ A.erase v₁) (hxK : x ∉ K') (hyK : y ∉ K') :
    (delGraph A G v₁ K').Adj x y ↔ G.Adj x y := by
  constructor
  · intro h
    rcases h.2.2 with h1 | h2 | h3
    · exact h1
    · exact absurd (firstNonNbr_mem h2.2.2).1 hyK
    · exact absurd (firstNonNbr_mem h3.2.2).1 hxK
  · intro h
    exact ⟨hxA, hyA, Or.inl h⟩

omit [Fintype V] in
lemma delGraph_adj {A : Finset V} {G : SimpleGraph V} {v₁ : V} {K' : List V} {x y : V} :
    (delGraph A G v₁ K').Adj x y ↔
      x ∈ A.erase v₁ ∧ y ∈ A.erase v₁ ∧
      (G.Adj x y ∨
        (x ∉ K' ∧ G.Adj x v₁ ∧ firstNonNbr G x K' = some y) ∨
        (y ∉ K' ∧ G.Adj y v₁ ∧ firstNonNbr G y K' = some x)) := Iff.rfl

omit [Fintype V] in
lemma delGraph_deleteVerts {A : Finset V} {G : SimpleGraph V} {v₁ : V} {K' : List V}
    {S : Finset V} (hv₁ : v₁ ∉ S) (hK' : ∀ v ∈ K', v ∉ S) :
    delGraph (A \ S) (deleteVerts G S) v₁ K' = deleteVerts (delGraph A G v₁ K') S := by
  ext x y
  simp only [delGraph_adj, deleteVerts_adj, Finset.mem_erase, Finset.mem_sdiff]
  constructor
  · rintro ⟨⟨hx1, hxA, hxS⟩, ⟨hy1, hyA, hyS⟩, h⟩
    refine ⟨hxS, hyS, ⟨hx1, hxA⟩, ⟨hy1, hyA⟩, ?_⟩
    rcases h with h1 | ⟨hxK, hxv, hf⟩ | ⟨hyK, hyv, hf⟩
    · exact Or.inl h1.2.2
    · rw [firstNonNbr_deleteVerts hxS hK'] at hf
      exact Or.inr (Or.inl ⟨hxK, hxv.2.2, hf⟩)
    · rw [firstNonNbr_deleteVerts hyS hK'] at hf
      exact Or.inr (Or.inr ⟨hyK, hyv.2.2, hf⟩)
  · rintro ⟨hxS, hyS, ⟨hx1, hxA⟩, ⟨hy1, hyA⟩, h⟩
    refine ⟨⟨hx1, hxA, hxS⟩, ⟨hy1, hyA, hyS⟩, ?_⟩
    rcases h with h1 | ⟨hxK, hxv, hf⟩ | ⟨hyK, hyv, hf⟩
    · exact Or.inl ⟨hxS, hyS, h1⟩
    · refine Or.inr (Or.inl ⟨hxK, ⟨hxS, hv₁, hxv⟩, ?_⟩)
      rwa [firstNonNbr_deleteVerts hxS hK']
    · refine Or.inr (Or.inr ⟨hyK, ⟨hyS, hv₁, hyv⟩, ?_⟩)
      rwa [firstNonNbr_deleteVerts hyS hK']

/-- Single Mader–Diwan ordered-clique reduction step. -/
inductive Step : State V → State V → Prop
  | add (A : Finset V) (G : SimpleGraph V) (K : List V) (w : V)
      (hwA : w ∈ A) (hwK : w ∉ K) (hadj : ∀ v ∈ K, G.Adj w v) :
      Step ⟨A, G, K⟩ ⟨A, G, w :: K⟩
  | del (A : Finset V) (G : SimpleGraph V) (v₁ : V) (K' : List V)
      (hno : ∀ u ∈ A, u ∉ v₁ :: K' → ∃ v ∈ v₁ :: K', ¬ G.Adj u v) :
      Step ⟨A, G, v₁ :: K'⟩ ⟨A.erase v₁, delGraph A G v₁ K', K'⟩

omit [Fintype V] in
lemma step_add_inv {A : Finset V} {G : SimpleGraph V} {K : List V} {w : V}
    (hstep : Step ⟨A, G, K⟩ ⟨A, G, w :: K⟩) :
    w ∈ A ∧ w ∉ K ∧ ∀ v ∈ K, G.Adj w v := by
  generalize h1 : (⟨A, G, K⟩ : State V) = s1 at hstep
  generalize h2 : (⟨A, G, w :: K⟩ : State V) = s2 at hstep
  cases hstep with
  | add A' G' K' w' hwA hwK hadj =>
    cases h1; cases h2
    exact ⟨hwA, hwK, hadj⟩
  | del A' G' v₁ K' _ =>
    injection h1 with _ _ hK1
    injection h2 with _ _ hK2
    exfalso
    have hl1 := congrArg List.length hK1
    have hl2 := congrArg List.length hK2
    simp only [List.length_cons] at hl1 hl2
    omega

/-- Sequence of `l` reduction steps. -/
inductive Derives : ℕ → State V → State V → Prop
  | refl (s : State V) : Derives 0 s s
  | snoc {l : ℕ} {s₀ s s' : State V} : Derives l s₀ s → Step s s' → Derives (l + 1) s₀ s'

omit [Fintype V] in
lemma step_valid {s s' : State V} (hs : Valid s) (h : Step s s') : Valid s' := by
  cases h with
  | add A G K w hwA hwK hadj =>
    obtain ⟨hnodup, hKA, hGA, hclique⟩ := hs
    refine ⟨List.nodup_cons.mpr ⟨hwK, hnodup⟩, ?_, hGA, ?_⟩
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hvK
      · exact hwA
      · exact hKA v hvK
    · intro x hx y hy hxy
      rcases List.mem_cons.mp hx with rfl | hxK <;> rcases List.mem_cons.mp hy with rfl | hyK
      · exact absurd rfl hxy
      · exact hadj y hyK
      · exact (hadj x hxK).symm
      · exact hclique x hxK y hyK hxy
  | del A G v₁ K' hno =>
    obtain ⟨hnodup, hKA, hGA, hclique⟩ := hs
    obtain ⟨hv₁_not, hK'_nodup⟩ := List.nodup_cons.mp hnodup
    refine ⟨hK'_nodup, ?_, ?_, ?_⟩
    · intro v hv
      refine Finset.mem_erase.mpr ⟨?_, hKA v (List.mem_cons_of_mem v₁ hv)⟩
      rintro rfl
      exact hv₁_not hv
    · intro x y hxy
      exact ⟨hxy.1, hxy.2.1⟩
    · intro x hx y hy hxy
      have hxA : x ∈ A.erase v₁ := Finset.mem_erase.mpr
        ⟨fun h' => hv₁_not (h' ▸ hx), hKA x (List.mem_cons_of_mem v₁ hx)⟩
      have hyA : y ∈ A.erase v₁ := Finset.mem_erase.mpr
        ⟨fun h' => hv₁_not (h' ▸ hy), hKA y (List.mem_cons_of_mem v₁ hy)⟩
      exact ⟨hxA, hyA, Or.inl (hclique x (List.mem_cons_of_mem v₁ hx)
        y (List.mem_cons_of_mem v₁ hy) hxy)⟩

omit [Fintype V] in
lemma derives_valid {l : ℕ} {s₀ s : State V} (h₀ : Valid s₀) (h : Derives l s₀ s) : Valid s := by
  induction h with
  | refl => exact h₀
  | snoc _ hstep ih => exact step_valid (ih h₀) hstep

omit [Fintype V] in
lemma step_outside_sub {s s' : State V} (h : Step s s') {u : V}
    (hu : u ∈ s'.A ∧ u ∉ s'.K) : u ∈ s.A ∧ u ∉ s.K := by
  cases h with
  | add A G K w _ _ _ =>
    exact ⟨hu.1, fun hK => hu.2 (List.mem_cons_of_mem w hK)⟩
  | del A G v₁ K' _ =>
    obtain ⟨hu1, huA⟩ := Finset.mem_erase.mp hu.1
    refine ⟨huA, ?_⟩
    intro hmem
    rcases List.mem_cons.mp hmem with rfl | hK'
    · exact hu1 rfl
    · exact hu.2 hK'

omit [Fintype V] in
lemma derives_outside_sub {l : ℕ} {s₀ s : State V} (h : Derives l s₀ s) {u : V}
    (hu : u ∈ s.A ∧ u ∉ s.K) : u ∈ s₀.A ∧ u ∉ s₀.K := by
  induction h with
  | refl => exact hu
  | snoc _ hstep ih => exact ih (step_outside_sub hstep hu)

omit [Fintype V] in
lemma step_adj_outside {s s' : State V} (h : Step s s') {x y : V}
    (hx : x ∈ s'.A ∧ x ∉ s'.K) (hy : y ∈ s'.A ∧ y ∉ s'.K) :
    s'.G.Adj x y ↔ s.G.Adj x y := by
  cases h with
  | add _ _ _ _ _ _ _ => exact Iff.rfl
  | del A G v₁ K' _ => exact delGraph_adj_outside hx.1 hy.1 hx.2 hy.2

omit [Fintype V] in
lemma derives_adj_outside {l : ℕ} {s₀ s : State V} (h : Derives l s₀ s) {x y : V}
    (hx : x ∈ s.A ∧ x ∉ s.K) (hy : y ∈ s.A ∧ y ∉ s.K) :
    s.G.Adj x y ↔ s₀.G.Adj x y := by
  induction h with
  | refl => exact Iff.rfl
  | snoc hder hstep ih =>
    rw [step_adj_outside hstep hx hy]
    exact ih (step_outside_sub hstep hx) (step_outside_sub hstep hy)

lemma step_deg_outside {s s' : State V} (hs : Valid s) (h : Step s s') {u : V}
    (hu : u ∈ s'.A ∧ u ∉ s'.K) :
    (s'.G.neighborSet u).ncard = (s.G.neighborSet u).ncard := by
  cases h with
  | add _ _ _ _ _ _ _ => rfl
  | del A G v₁ K' hno =>
    obtain ⟨hnodup, hKA, hGA, _⟩ := hs
    obtain ⟨hv₁_not, _⟩ := List.nodup_cons.mp hnodup
    obtain ⟨hu1, huA⟩ := Finset.mem_erase.mp hu.1
    have huK : u ∉ v₁ :: K' := by
      intro hm
      rcases List.mem_cons.mp hm with rfl | hm'
      · exact hu1 rfl
      · exact hu.2 hm'
    by_cases huv₁ : G.Adj u v₁
    · obtain ⟨v, hvK, hna⟩ := hno u huA huK
      have hvK' : v ∈ K' := by
        rcases List.mem_cons.mp hvK with rfl | hm'
        · exact absurd huv₁ hna
        · exact hm'
      obtain ⟨y₀, hy₀⟩ := firstNonNbr_exists (G := G) (u := u) (L := K') ⟨v, hvK', hna⟩
      obtain ⟨hy₀_K', hy₀_na⟩ := firstNonNbr_mem hy₀
      have hy₀A : y₀ ∈ A.erase v₁ := Finset.mem_erase.mpr
        ⟨fun h' => hv₁_not (h' ▸ hy₀_K'), hKA y₀ (List.mem_cons_of_mem v₁ hy₀_K')⟩
      have hset : (delGraph A G v₁ K').neighborSet u =
          insert y₀ (G.neighborSet u \ {v₁}) := by
        ext y
        simp only [mem_neighborSet, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
        constructor
        · intro hadj
          rcases hadj.2.2 with h1 | h2 | h3
          · exact Or.inr ⟨h1, (Finset.mem_erase.mp hadj.2.1).1⟩
          · rw [hy₀] at h2
            injection h2.2.2 with heq
            exact Or.inl heq.symm
          · exact absurd (firstNonNbr_mem h3.2.2).1 hu.2
        · rintro (rfl | ⟨huy, hyv₁⟩)
          · exact ⟨hu.1, hy₀A, Or.inr (Or.inl ⟨hu.2, huv₁, hy₀⟩)⟩
          · exact ⟨hu.1, Finset.mem_erase.mpr ⟨hyv₁, (hGA u y huy).2⟩, Or.inl huy⟩
      rw [hset]
      have hy₀_not : y₀ ∉ G.neighborSet u \ {v₁} := fun hm => hy₀_na hm.1
      rw [Set.ncard_insert_of_notMem hy₀_not (Set.toFinite _)]
      have hsub := Set.ncard_insert_of_notMem (a := v₁) (s := G.neighborSet u \ {v₁})
        (by simp) (Set.toFinite _)
      rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem (show v₁ ∈ G.neighborSet u from huv₁)] at hsub
      exact hsub.symm
    · have hset : (delGraph A G v₁ K').neighborSet u = G.neighborSet u := by
        ext y
        simp only [mem_neighborSet]
        constructor
        · intro hadj
          rcases hadj.2.2 with h1 | h2 | h3
          · exact h1
          · exact absurd h2.2.1 huv₁
          · exact absurd (firstNonNbr_mem h3.2.2).1 hu.2
        · intro huy
          have hyv₁ : y ≠ v₁ := fun h' => huv₁ (h' ▸ huy)
          exact ⟨hu.1, Finset.mem_erase.mpr ⟨hyv₁, (hGA u y huy).2⟩, Or.inl huy⟩
      rw [hset]

lemma derives_deg_outside {l : ℕ} {s₀ s : State V} (h₀ : Valid s₀) (h : Derives l s₀ s) {u : V}
    (hu : u ∈ s.A ∧ u ∉ s.K) :
    (s.G.neighborSet u).ncard = (s₀.G.neighborSet u).ncard := by
  induction h with
  | refl => rfl
  | snoc hder hstep ih =>
    rw [step_deg_outside (derives_valid h₀ hder) hstep hu]
    exact ih h₀ (step_outside_sub hstep hu)

omit [Fintype V] in
lemma step_deleteVerts {s s' : State V} (h : Step s s') {S : Finset V}
    (hS : ∀ x ∈ S, x ∈ s'.A ∧ x ∉ s'.K) :
    Step ⟨s.A \ S, deleteVerts s.G S, s.K⟩ ⟨s'.A \ S, deleteVerts s'.G S, s'.K⟩ := by
  cases h with
  | add A G K w hwA hwK hadj =>
    have hwS : w ∉ S := fun hw => (hS w hw).2 List.mem_cons_self
    have hKS : ∀ v ∈ K, v ∉ S := fun v hv hvS =>
      (hS v hvS).2 (List.mem_cons_of_mem w hv)
    exact Step.add (A \ S) (deleteVerts G S) K w
      (Finset.mem_sdiff.mpr ⟨hwA, hwS⟩) hwK
      (fun v hv => ⟨hwS, hKS v hv, hadj v hv⟩)
  | del A G v₁ K' hno =>
    have hv₁S : v₁ ∉ S := fun hv => (Finset.mem_erase.mp (hS v₁ hv).1).1 rfl
    have hK'S : ∀ v ∈ K', v ∉ S := fun v hv hvS => (hS v hvS).2 hv
    have herase : (A \ S).erase v₁ = A.erase v₁ \ S := by
      ext x; simp only [Finset.mem_erase, Finset.mem_sdiff]; tauto
    rw [← herase, ← delGraph_deleteVerts hv₁S hK'S]
    apply Step.del
    intro u huAS huK
    obtain ⟨huA, _⟩ := Finset.mem_sdiff.mp huAS
    obtain ⟨v, hvK, hna⟩ := hno u huA huK
    exact ⟨v, hvK, fun hadj => hna hadj.2.2⟩

omit [Fintype V] in
lemma derives_deleteVerts {l : ℕ} {s₀ s : State V} (h : Derives l s₀ s) {S : Finset V}
    (hS : ∀ x ∈ S, x ∈ s.A ∧ x ∉ s.K) :
    Derives l ⟨s₀.A \ S, deleteVerts s₀.G S, s₀.K⟩ ⟨s.A \ S, deleteVerts s.G S, s.K⟩ := by
  induction h with
  | refl => exact Derives.refl _
  | snoc hder hstep ih =>
    have hS_prev : ∀ x ∈ S, x ∈ _ ∧ x ∉ _ := fun x hx => step_outside_sub hstep (hS x hx)
    exact Derives.snoc (ih hS_prev) (step_deleteVerts hstep hS)

/-- Measure strictly decreased by every reduction step. -/
def measure (s : State V) : ℕ := 2 * s.A.card - s.K.length

omit [Fintype V] in
lemma card_K_le_A {s : State V} (hs : Valid s) : s.K.length ≤ s.A.card := by
  have hsub : s.K.toFinset ⊆ s.A := by
    intro v hv
    exact hs.2.1 v (List.mem_toFinset.mp hv)
  calc s.K.length = s.K.toFinset.card := (List.toFinset_card_of_nodup hs.1).symm
    _ ≤ s.A.card := Finset.card_le_card hsub

omit [Fintype V] in
lemma exists_next_step {s : State V} (hs : Valid s) (hex : ∃ u ∈ s.A, u ∉ s.K) :
    ∃ s', Step s s' ∧ measure s' < measure s := by
  cases s with
  | mk A G K =>
    have hle : K.length ≤ A.card := card_K_le_A hs
    obtain ⟨u₀, hu₀A, hu₀K⟩ := hex
    have hlt_KA : K.length < A.card := by
      have hsub : K.toFinset ⊂ A := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨fun v hv => hs.2.1 v (List.mem_toFinset.mp hv), ?_⟩
        intro heq
        have : u₀ ∈ K.toFinset := heq.symm ▸ hu₀A
        exact hu₀K (List.mem_toFinset.mp this)
      calc K.length = K.toFinset.card := (List.toFinset_card_of_nodup hs.1).symm
        _ < A.card := Finset.card_lt_card hsub
    by_cases hadd : ∃ w ∈ A, w ∉ K ∧ ∀ v ∈ K, G.Adj w v
    · obtain ⟨w, hwA, hwK, hadj⟩ := hadd
      refine ⟨⟨A, G, w :: K⟩, Step.add A G K w hwA hwK hadj, ?_⟩
      simp only [measure, List.length_cons]
      omega
    · push Not at hadd
      cases K with
      | nil =>
        obtain ⟨v, hv, _⟩ := hadd u₀ hu₀A (by simp)
        cases hv
      | cons v₁ K' =>
        have hv₁A : v₁ ∈ A := hs.2.1 v₁ List.mem_cons_self
        refine ⟨⟨A.erase v₁, delGraph A G v₁ K', K'⟩, Step.del A G v₁ K' hadd, ?_⟩
        simp only [measure, Finset.card_erase_of_mem hv₁A, List.length_cons] at hlt_KA ⊢
        omega

end Reduction

section JoinedSection

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Tuple `u : Fin t → V` is `n`-joined to `s.K` in `s`. -/
structure Joined (s : State V) {t : ℕ} (u : Fin t → V) (n : Fin t → ℕ) where
  u_inj : Function.Injective u
  u_out : ∀ i, u i ∈ s.A ∧ u i ∉ s.K
  tgt : ∀ i : Fin t, Fin (n i) → V
  tgt_mem : ∀ i r, tgt i r ∈ s.K
  tgt_inj : ∀ i, Function.Injective (tgt i)
  path : ∀ i r, s.G.Walk (u i) (tgt i r)
  isPath : ∀ i r, (path i r).IsPath
  int_not_K : ∀ i r v, v ∈ (path i r).support → v ≠ u i → v ≠ tgt i r → v ∉ s.K
  int_not_u : ∀ i r v, v ∈ (path i r).support → v ≠ u i → v ≠ tgt i r → ∀ j, v ≠ u j
  int_disj : ∀ a b : (i : Fin t) × Fin (n i), a ≠ b →
    ∀ v, v ∈ (path a.1 a.2).support → v ≠ u a.1 → v ≠ tgt a.1 a.2 →
      v ∉ (path b.1 b.2).support

omit [Fintype V] [DecidableEq V] in
lemma joined_ne_tgt {s : State V} {t : ℕ} {u : Fin t → V} {n : Fin t → ℕ}
    (J : Joined s u n) (i : Fin t) (r : Fin (n i)) : u i ≠ J.tgt i r :=
  fun h => (J.u_out i).2 (h ▸ J.tgt_mem i r)

omit [Fintype V] in
lemma joined_length_ge {s : State V} {t : ℕ} {u : Fin t → V} {n : Fin t → ℕ}
    (hs : Valid s) (J : Joined s u n) (i : Fin t) : n i ≤ s.K.length := by
  have hsub : (Finset.univ.image (J.tgt i)) ⊆ s.K.toFinset := by
    intro v hv
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hv
    exact List.mem_toFinset.mpr (J.tgt_mem i r)
  calc n i = (Finset.univ : Finset (Fin (n i))).card := by simp
    _ = (Finset.univ.image (J.tgt i)).card :=
        (Finset.card_image_of_injective _ (J.tgt_inj i)).symm
    _ ≤ s.K.toFinset.card := Finset.card_le_card hsub
    _ = s.K.length := List.toFinset_card_of_nodup hs.1

omit [Fintype V] in
/-- Lemma `del` (Diwan Lemma 2): deleting `v₁` preserves being `n`-joined. -/
lemma joined_of_step_del {A : Finset V} {G : SimpleGraph V} {v₁ : V} {K' : List V}
    (hs : Valid ⟨A, G, v₁ :: K'⟩)
    (hstep : Step ⟨A, G, v₁ :: K'⟩ ⟨A.erase v₁, delGraph A G v₁ K', K'⟩)
    {t : ℕ} {u : Fin t → V} {n : Fin t → ℕ}
    (J : Joined ⟨A.erase v₁, delGraph A G v₁ K', K'⟩ u n) :
    Nonempty (Joined ⟨A, G, v₁ :: K'⟩ u n) := by
  classical
  let s : State V := ⟨A, G, v₁ :: K'⟩
  let s' : State V := ⟨A.erase v₁, delGraph A G v₁ K', K'⟩
  have hs' : Valid s' := step_valid hs hstep
  obtain ⟨hv₁_not, hK'_nodup⟩ := List.nodup_cons.mp hs.1
  -- Split each path at its last edge (the only possible bad edge).
  have hsplit : ∀ (i : Fin t) (r : Fin (n i)),
      ∃ (w : V) (q : G.Walk (u i) w),
        (delGraph A G v₁ K').Adj w (J.tgt i r) ∧
        q.IsPath ∧
        (J.path i r).support = q.support ++ [J.tgt i r] ∧
        (∀ v ∈ q.support, v ∈ A.erase v₁ ∧ v ∉ K') := by
    intro i r
    obtain ⟨w, q', hwb, hq'_path, hsupp, hnot⟩ :=
      path_split_last (J.path i r) (J.isPath i r) (joined_ne_tgt J i r)
    have hq'_out : ∀ v ∈ q'.support, v ∈ A.erase v₁ ∧ v ∉ K' := by
      intro v hv
      have hv_supp : v ∈ (J.path i r).support := by
        rw [hsupp]; exact List.mem_append_left _ hv
      have hv_ne_tgt : v ≠ J.tgt i r := fun h' => hnot (h' ▸ hv)
      by_cases hvu : v = u i
      · exact hvu ▸ J.u_out i
      · have hv_notK : v ∉ K' := J.int_not_K i r v hv_supp hvu hv_ne_tgt
        have hvA : v ∈ A.erase v₁ := by
          cases hq'_cases : q' with
          | nil =>
            rw [hq'_cases] at hv
            simp only [Walk.support_nil, List.mem_singleton] at hv
            exact hv ▸ (J.u_out i).1
          | cons he rest =>
            rw [hq'_cases, Walk.support_cons, List.mem_cons] at hv
            rcases hv with rfl | hv_rest
            · exact (hs'.2.2.1 _ _ he).1
            · -- Every vertex of a non-trivial walk has an incident edge in s'.G
              cases rest with
              | nil =>
                simp only [Walk.support_nil, List.mem_singleton] at hv_rest
                exact hv_rest ▸ (hs'.2.2.1 _ _ he).2
              | cons he2 rest2 =>
                -- Use support of walk in s'.G: every vertex of a length >= 1 walk lies in A.erase v₁
                have hwalk_A : ∀ {x y : V} (p : s'.G.Walk x y), x ∈ A.erase v₁ →
                    ∀ z ∈ p.support, z ∈ A.erase v₁ := by
                  intro x y p hx
                  induction p with
                  | nil =>
                    intro z hz
                    simp only [Walk.support_nil, List.mem_singleton] at hz
                    exact hz ▸ hx
                  | cons e p' ihp =>
                    intro z hz
                    simp only [Walk.support_cons, List.mem_cons] at hz
                    rcases hz with rfl | hz'
                    · exact hx
                    · exact ihp (hs'.2.2.1 _ _ e).2 z hz'
                exact hwalk_A (Walk.cons he2 rest2) (hs'.2.2.1 _ _ he).2 v hv_rest
        exact ⟨hvA, hv_notK⟩
    let q : G.Walk (u i) w := mapWalkOn q' hq'_out
      (fun x y hx hy h => (delGraph_adj_outside hx.1 hy.1 hx.2 hy.2).mp h)
    refine ⟨w, q, hwb, mapWalkOn_isPath hq'_path hq'_out _, ?_, ?_⟩
    · rw [mapWalkOn_support]; exact hsupp
    · intro v hv; rw [mapWalkOn_support] at hv; exact hq'_out v hv
  choose w q hwb hq_path hsupp hq_out using hsplit
  -- For each i and r, determine if the final edge is bad; if bad, rewire via max-smaller-index.
  let isBad (i : Fin t) (r : Fin (n i)) : Prop := ¬ G.Adj (w i r) (J.tgt i r)
  have hbad_spec : ∀ i r, isBad i r →
      G.Adj (w i r) v₁ ∧ firstNonNbr G (w i r) K' = some (J.tgt i r) := by
    intro i r hbad
    have hw_out : w i r ∈ A.erase v₁ ∧ w i r ∉ K' :=
      hq_out i r (w i r) (Walk.end_mem_support (q i r))
    rcases (hwb i r).2.2 with h1 | h2 | h3
    · exact absurd h1 hbad
    · exact ⟨h2.2.1, h2.2.2⟩
    · exact absurd (J.tgt_mem i r) h3.1
  let idx (i : Fin t) (r : Fin (n i)) : ℕ := K'.idxOf (J.tgt i r)
  have hidx_lt : ∀ i r, idx i r < K'.length := fun i r =>
    List.idxOf_lt_length_of_mem (J.tgt_mem i r)
  have hidx_get : ∀ i r, K'[idx i r]'(hidx_lt i r) = J.tgt i r := fun i r =>
    List.getElem_idxOf (hidx_lt i r)
  have hidx_inj : ∀ i, Function.Injective (idx i) := by
    intro i r₁ r₂ heq
    apply J.tgt_inj i
    rw [← hidx_get i r₁, ← hidx_get i r₂]
    congr 1
  let Blt (i : Fin t) (r : Fin (n i)) : Finset (Fin (n i)) :=
    Finset.univ.filter (fun r' => isBad i r' ∧ idx i r' < idx i r)
  -- Pick the new target and adjacency edge for each (i, r)
  have hrewire : ∀ i r,
      ∃ (t' : V), t' ∈ v₁ :: K' ∧ G.Adj (w i r) t' ∧
        (¬ isBad i r → t' = J.tgt i r) ∧
        (isBad i r → (Blt i r = ∅ → t' = v₁) ∧
          (∀ hne : (Blt i r).Nonempty,
            ∃ r_p ∈ Blt i r, t' = J.tgt i r_p ∧ ∀ r'' ∈ Blt i r, idx i r'' ≤ idx i r_p)) := by
    intro i r
    by_cases hbad : isBad i r
    · by_cases hemp : (Blt i r).Nonempty
      · obtain ⟨r_p, hr_p_mem, hr_p_max⟩ := Finset.exists_max_image (Blt i r) (idx i) hemp
        have hr_p_lt : idx i r_p < idx i r := (Finset.mem_filter.mp hr_p_mem).2.2
        have hadj' : G.Adj (w i r) (J.tgt i r_p) := by
          have := firstNonNbr_adj_before hK'_nodup (hbad_spec i r hbad).2
            (hidx_lt i r_p) (hidx_lt i r) (hidx_get i r) hr_p_lt
          rwa [hidx_get i r_p] at this
        refine ⟨J.tgt i r_p, List.mem_cons_of_mem v₁ (J.tgt_mem i r_p), hadj',
          fun hnb => absurd hbad hnb, fun _ => ⟨fun he => absurd (he ▸ hemp) Finset.not_nonempty_empty,
            fun _ => ⟨r_p, hr_p_mem, rfl, hr_p_max⟩⟩⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hemp
        refine ⟨v₁, List.mem_cons_self, (hbad_spec i r hbad).1,
          fun hnb => absurd hbad hnb, fun _ => ⟨fun _ => rfl,
            fun hne => absurd (hemp ▸ hne) Finset.not_nonempty_empty⟩⟩
    · have hadj : G.Adj (w i r) (J.tgt i r) := by
        simpa [isBad] using hbad
      refine ⟨J.tgt i r, List.mem_cons_of_mem v₁ (J.tgt_mem i r), hadj,
        fun _ => rfl, fun hb => absurd hb hbad⟩
  choose tgt' htgt'_mem hadj' htgt'_good htgt'_bad using hrewire
  -- Verify tgt' i is injective
  have htgt'_inj : ∀ i, Function.Injective (tgt' i) := by
    intro i r₁ r₂ heq
    by_contra hne
    by_cases hb1 : isBad i r₁ <;> by_cases hb2 : isBad i r₂
    · -- Both bad: WLOG idx r₁ < idx r₂
      have hidx_ne : idx i r₁ ≠ idx i r₂ := fun h => hne (hidx_inj i h)
      have hcase : ∀ a b : Fin (n i), isBad i a → isBad i b → idx i a < idx i b →
          tgt' i a ≠ tgt' i b := by
        intro a b hba hbb hlt hsame
        have ha_in : a ∈ Blt i b := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hba, hlt⟩
        have hb_ne : (Blt i b).Nonempty := ⟨a, ha_in⟩
        obtain ⟨rb, hrb_mem, htb, hrb_max⟩ := (htgt'_bad i b hbb).2 hb_ne
        by_cases ha_ne : (Blt i a).Nonempty
        · obtain ⟨ra, hra_mem, hta, _⟩ := (htgt'_bad i a hba).2 ha_ne
          have hra_lt : idx i ra < idx i a := (Finset.mem_filter.mp hra_mem).2.2
          have ha_le : idx i a ≤ idx i rb := hrb_max a ha_in
          have hrab : ra = rb := J.tgt_inj i (hta.symm.trans (hsame.trans htb))
          subst hrab
          omega
        · rw [Finset.not_nonempty_iff_eq_empty] at ha_ne
          have hta : tgt' i a = v₁ := (htgt'_bad i a hba).1 ha_ne
          have hmem : v₁ ∈ K' := by rw [← hta, hsame, htb]; exact J.tgt_mem i rb
          exact hv₁_not hmem
      rcases lt_or_gt_of_ne hidx_ne with hlt | hgt
      · exact hcase r₁ r₂ hb1 hb2 hlt heq
      · exact hcase r₂ r₁ hb2 hb1 hgt heq.symm
    · -- r₁ bad, r₂ good
      have ht2 : tgt' i r₂ = J.tgt i r₂ := htgt'_good i r₂ hb2
      by_cases hne1 : (Blt i r₁).Nonempty
      · obtain ⟨rp, hrp_mem, ht1, _⟩ := (htgt'_bad i r₁ hb1).2 hne1
        have hrp_bad : isBad i rp := (Finset.mem_filter.mp hrp_mem).2.1
        have heq_r : rp = r₂ := J.tgt_inj i (ht1.symm.trans (heq.trans ht2))
        exact hb2 (heq_r ▸ hrp_bad)
      · rw [Finset.not_nonempty_iff_eq_empty] at hne1
        have ht1 : tgt' i r₁ = v₁ := (htgt'_bad i r₁ hb1).1 hne1
        have : v₁ ∈ K' := by rw [← ht1, heq, ht2]; exact J.tgt_mem i r₂
        exact hv₁_not this
    · -- r₁ good, r₂ bad
      have ht1 : tgt' i r₁ = J.tgt i r₁ := htgt'_good i r₁ hb1
      by_cases hne2 : (Blt i r₂).Nonempty
      · obtain ⟨rp, hrp_mem, ht2, _⟩ := (htgt'_bad i r₂ hb2).2 hne2
        have hrp_bad : isBad i rp := (Finset.mem_filter.mp hrp_mem).2.1
        have heq_r : rp = r₁ := J.tgt_inj i (ht2.symm.trans (heq.symm.trans ht1))
        exact hb1 (heq_r ▸ hrp_bad)
      · rw [Finset.not_nonempty_iff_eq_empty] at hne2
        have ht2 : tgt' i r₂ = v₁ := (htgt'_bad i r₂ hb2).1 hne2
        have : v₁ ∈ K' := by rw [← ht2, ← heq, ht1]; exact J.tgt_mem i r₁
        exact hv₁_not this
    · -- Both good
      exact hne (J.tgt_inj i ((htgt'_good i r₁ hb1).symm.trans (heq.trans (htgt'_good i r₂ hb2))))
  -- Assemble the new paths in G: (q i r).concat (hadj' i r)
  have htgt'_not_q : ∀ i r, tgt' i r ∉ (q i r).support := by
    intro i r hmem
    have hout := hq_out i r (tgt' i r) hmem
    rcases List.mem_cons.mp (htgt'_mem i r) with h1 | h2
    · exact (Finset.mem_erase.mp hout.1).1 h1
    · exact hout.2 h2
  refine ⟨⟨J.u_inj, fun i => step_outside_sub hstep (J.u_out i),
    tgt', htgt'_mem, htgt'_inj,
    fun i r => (q i r).concat (hadj' i r),
    fun i r => path_concat_isPath (hq_path i r) (hadj' i r) (htgt'_not_q i r),
    ?_, ?_, ?_⟩⟩
  · -- int_not_K
    intro i r v hv hvu hvt
    rw [mem_support_concat_iff] at hv
    have hvq : v ∈ (q i r).support := hv.resolve_right hvt
    have hout := hq_out i r v hvq
    intro hmem
    rcases List.mem_cons.mp hmem with rfl | hK'
    · exact (Finset.mem_erase.mp hout.1).1 rfl
    · exact hout.2 hK'
  · -- int_not_u
    intro i r v hv hvu hvt j
    rw [mem_support_concat_iff] at hv
    have hvq : v ∈ (q i r).support := hv.resolve_right hvt
    have hv_old : v ∈ (J.path i r).support := by
      rw [hsupp i r]; exact List.mem_append_left _ hvq
    have hv_ne_old : v ≠ J.tgt i r := fun h' => (hq_out i r v hvq).2 (h' ▸ J.tgt_mem i r)
    exact J.int_not_u i r v hv_old hvu hv_ne_old j
  · -- int_disj
    intro a b hab v hv hvu hvt hv_b
    rw [mem_support_concat_iff] at hv
    have hvq : v ∈ (q a.1 a.2).support := hv.resolve_right hvt
    have hv_old : v ∈ (J.path a.1 a.2).support := by
      rw [hsupp a.1 a.2]; exact List.mem_append_left _ hvq
    have hv_ne_old : v ≠ J.tgt a.1 a.2 :=
      fun h' => (hq_out a.1 a.2 v hvq).2 (h' ▸ J.tgt_mem a.1 a.2)
    rw [mem_support_concat_iff] at hv_b
    rcases hv_b with hv_qb | rfl
    · have hv_old_b : v ∈ (J.path b.1 b.2).support := by
        rw [hsupp b.1 b.2]; exact List.mem_append_left _ hv_qb
      exact J.int_disj a b hab v hv_old hvu hv_ne_old hv_old_b
    · -- v = tgt' b.1 b.2 ∈ v₁ :: K', contradicting hq_out
      have hout := hq_out a.1 a.2 (tgt' b.1 b.2) hvq
      rcases List.mem_cons.mp (htgt'_mem b.1 b.2) with h1 | h2
      · exact (Finset.mem_erase.mp hout.1).1 h1
      · exact hout.2 h2

omit [Fintype V] in
/-- Lemma `joinone` (Diwan Lemma 3): if `n` has no unique maximum and at most one path
terminates at `w`, then `u` is still `n`-joined to `K`. -/
lemma joined_of_step_add_le_one {A : Finset V} {G : SimpleGraph V} {K : List V} {w : V}
    (_hs : Valid ⟨A, G, K⟩)
    (hstep : Step ⟨A, G, K⟩ ⟨A, G, w :: K⟩)
    {t : ℕ} {u : Fin t → V} {n : Fin t → ℕ}
    (hnomax : ∀ i : Fin t, ∃ j : Fin t, j ≠ i ∧ n i ≤ n j)
    (J : Joined ⟨A, G, w :: K⟩ u n)
    (hle1 : ∀ i₁ r₁ i₂ r₂, J.tgt i₁ r₁ = w → J.tgt i₂ r₂ = w → i₁ = i₂) :
    Nonempty (Joined ⟨A, G, K⟩ u n) := by
  classical
  obtain ⟨_, hwK, hadj_w⟩ := step_add_inv hstep
  by_cases hex : ∃ i r, J.tgt i r = w
  · obtain ⟨i₀, r₀, hr₀⟩ := hex
    have huniq : ∀ i r, J.tgt i r = w → (⟨i, r⟩ : (i : Fin t) × Fin (n i)) = ⟨i₀, r₀⟩ := by
      intro i r hr
      have hi : i = i₀ := hle1 i r i₀ r₀ hr hr₀
      subst hi
      have hrr : r = r₀ := J.tgt_inj i (hr.trans hr₀.symm)
      subst hrr; rfl
    obtain ⟨j₀, hj₀_ne, hj₀_le⟩ := hnomax i₀
    -- All targets of j₀ lie in K
    have hj₀_K : Finset.univ.image (J.tgt j₀) ⊆ K.toFinset := by
      intro v hv
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hv
      have hne_w : J.tgt j₀ r ≠ w := fun h => hj₀_ne (hle1 j₀ r i₀ r₀ h hr₀)
      have hmem := J.tgt_mem j₀ r
      exact List.mem_toFinset.mpr ((List.mem_cons.mp hmem).resolve_left hne_w)
    have hK_ge : n i₀ ≤ K.toFinset.card := by
      calc n i₀ ≤ n j₀ := hj₀_le
        _ = (Finset.univ.image (J.tgt j₀)).card := by
            rw [Finset.card_image_of_injective _ (J.tgt_inj j₀), Finset.card_fin]
        _ ≤ K.toFinset.card := Finset.card_le_card hj₀_K
    -- Other targets of i₀ (r ≠ r₀) have cardinality n i₀ - 1 < K.toFinset.card
    let others : Finset V := (Finset.univ.erase r₀).image (J.tgt i₀)
    have hothers_card : others.card < K.toFinset.card := by
      have h1 : others.card = (Finset.univ.erase r₀).card :=
        Finset.card_image_of_injective _ (J.tgt_inj i₀)
      rw [h1, Finset.card_erase_of_mem (Finset.mem_univ r₀), Finset.card_fin]
      have hpos : 0 < n i₀ := Fin.pos r₀
      omega
    obtain ⟨v₀, hv₀_K, hv₀_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hothers_card
    have hv₀_memK : v₀ ∈ K := List.mem_toFinset.mp hv₀_K
    have hv₀_ne_w : v₀ ≠ w := fun h => hwK (h ▸ hv₀_memK)
    have hv₀_not_i₀ : ∀ r, r ≠ r₀ → J.tgt i₀ r ≠ v₀ := by
      intro r hr heq
      exact hv₀_not (Finset.mem_image.mpr ⟨r, Finset.mem_erase.mpr ⟨hr, Finset.mem_univ r⟩, heq⟩)
    -- Replace only (i₀, r₀): extend J.path i₀ r₀ by edge w - v₀
    let tgt' : ∀ i : Fin t, Fin (n i) → V := fun i r =>
      if (⟨i, r⟩ : (i : Fin t) × Fin (n i)) = ⟨i₀, r₀⟩ then v₀ else J.tgt i r
    have htgt'_r₀ : tgt' i₀ r₀ = v₀ := if_pos rfl
    have htgt'_ne : ∀ i r, (⟨i, r⟩ : (i : Fin t) × Fin (n i)) ≠ ⟨i₀, r₀⟩ →
        tgt' i r = J.tgt i r := fun i r h => if_neg h
    have hv₀_not_supp : v₀ ∉ (J.path i₀ r₀).support := by
      intro hmem
      by_cases h1 : v₀ = u i₀
      · exact (J.u_out i₀).2 (List.mem_cons_of_mem w (h1 ▸ hv₀_memK))
      · by_cases h2 : v₀ = J.tgt i₀ r₀
        · exact hv₀_ne_w (h2.trans hr₀)
        · exact J.int_not_K i₀ r₀ v₀ hmem h1 h2 (List.mem_cons_of_mem w hv₀_memK)
    let p₀ : G.Walk (u i₀) v₀ :=
      (J.path i₀ r₀).concat (hr₀.symm ▸ hadj_w v₀ hv₀_memK)
    have hp₀_path : p₀.IsPath :=
      path_concat_isPath (J.isPath i₀ r₀) (hr₀.symm ▸ hadj_w v₀ hv₀_memK) hv₀_not_supp
    let path' : ∀ i r, G.Walk (u i) (tgt' i r) := fun i r =>
      if h : (⟨i, r⟩ : (i : Fin t) × Fin (n i)) = ⟨i₀, r₀⟩ then
        walkCast (congrArg (fun p : (i : Fin t) × Fin (n i) => u p.1) h.symm)
          (if_pos h).symm p₀
      else
        walkCast rfl (if_neg h).symm (J.path i r)
    have hpath'_r₀ : ∀ v, v ∈ (path' i₀ r₀).support ↔ v ∈ (J.path i₀ r₀).support ∨ v = v₀ := by
      intro v
      have heq : (path' i₀ r₀).support = p₀.support := by
        simp only [path', dif_pos rfl, walkCast_support]
      rw [heq, mem_support_concat_iff]
    have hpath'_other : ∀ i r, (⟨i, r⟩ : (i : Fin t) × Fin (n i)) ≠ ⟨i₀, r₀⟩ →
        (path' i r).support = (J.path i r).support := by
      intro i r hnot
      simp only [path', dif_neg hnot, walkCast_support]
    have hpath'_isPath : ∀ i r, (path' i r).IsPath := by
      intro i r
      by_cases h : (⟨i, r⟩ : (i : Fin t) × Fin (n i)) = ⟨i₀, r₀⟩
      · rw [Walk.isPath_def]
        simp only [path', dif_pos h, walkCast_support]
        exact hp₀_path.support_nodup
      · rw [Walk.isPath_def, hpath'_other i r h]
        exact (J.isPath i r).support_nodup
    refine ⟨⟨J.u_inj, fun i => step_outside_sub hstep (J.u_out i),
      tgt', ?_, ?_, path', hpath'_isPath, ?_, ?_, ?_⟩⟩
    · -- tgt_mem
      intro i r
      by_cases hc : (⟨i, r⟩ : (i : Fin t) × Fin (n i)) = ⟨i₀, r₀⟩
      · dsimp only [tgt']; rw [if_pos hc]; exact hv₀_memK
      · rw [htgt'_ne i r hc]
        have hne_w : J.tgt i r ≠ w := fun h => hc (huniq i r h)
        exact (List.mem_cons.mp (J.tgt_mem i r)).resolve_left hne_w
    · -- tgt_inj
      intro i r₁ r₂ heq
      by_cases hi : i = i₀
      · subst hi
        by_cases h1 : r₁ = r₀ <;> by_cases h2 : r₂ = r₀
        · exact h1.trans h2.symm
        · subst h1
          rw [htgt'_r₀, htgt'_ne i r₂ (by simp [h2])] at heq
          exact absurd heq.symm (hv₀_not_i₀ r₂ h2)
        · subst h2
          rw [htgt'_ne i r₁ (by simp [h1]), htgt'_r₀] at heq
          exact absurd heq (hv₀_not_i₀ r₁ h1)
        · rw [htgt'_ne i r₁ (by simp [h1]), htgt'_ne i r₂ (by simp [h2])] at heq
          exact J.tgt_inj i heq
      · rw [htgt'_ne i r₁ (by simp [hi]), htgt'_ne i r₂ (by simp [hi])] at heq
        exact J.tgt_inj i heq
    · -- int_not_K
      intro i r v hv hvu hvt
      by_cases hc : (⟨i, r⟩ : (i : Fin t) × Fin (n i)) = ⟨i₀, r₀⟩
      · have hi : i = i₀ := congrArg Sigma.fst hc
        subst hi
        have hr : r = r₀ := eq_of_heq (Sigma.mk.inj_iff.mp hc).2
        subst hr
        rw [htgt'_r₀] at hvt
        rw [hpath'_r₀] at hv
        have hv1 := hv.resolve_right hvt
        by_cases hvw : v = w
        · exact hvw ▸ hwK
        · exact fun hvK => J.int_not_K i r v hv1 hvu (hr₀.symm ▸ hvw)
            (List.mem_cons_of_mem w hvK)
      · rw [hpath'_other i r hc] at hv
        rw [htgt'_ne i r hc] at hvt
        exact fun hvK => J.int_not_K i r v hv hvu hvt (List.mem_cons_of_mem w hvK)
    · -- int_not_u
      intro i r v hv hvu hvt j
      by_cases hc : (⟨i, r⟩ : (i : Fin t) × Fin (n i)) = ⟨i₀, r₀⟩
      · have hi : i = i₀ := congrArg Sigma.fst hc
        subst hi
        have hr : r = r₀ := eq_of_heq (Sigma.mk.inj_iff.mp hc).2
        subst hr
        rw [htgt'_r₀] at hvt
        rw [hpath'_r₀] at hv
        have hv1 := hv.resolve_right hvt
        by_cases hvw : v = w
        · subst hvw
          exact fun hwu => (J.u_out j).2 (hwu ▸ List.mem_cons_self)
        · exact J.int_not_u i r v hv1 hvu (hr₀.symm ▸ hvw) j
      · rw [hpath'_other i r hc] at hv
        rw [htgt'_ne i r hc] at hvt
        exact J.int_not_u i r v hv hvu hvt j
    · -- int_disj
      intro a b hab v hv hvu hvt hvb
      by_cases hca : a = ⟨i₀, r₀⟩
      · subst hca
        have hcb : b ≠ ⟨i₀, r₀⟩ := hab.symm
        rw [htgt'_r₀] at hvt
        rw [hpath'_r₀] at hv
        have hv1 := hv.resolve_right hvt
        rw [hpath'_other b.1 b.2 hcb] at hvb
        by_cases hvw : v = w
        · have hne_wb : v ≠ J.tgt b.1 b.2 := fun h => hcb (huniq b.1 b.2 (hvw ▸ h.symm))
          have hne_ub : v ≠ u b.1 := fun h => (J.u_out b.1).2 (hvw ▸ h ▸ List.mem_cons_self)
          exact J.int_not_K b.1 b.2 v hvb hne_ub hne_wb (hvw ▸ List.mem_cons_self)
        · exact J.int_disj ⟨i₀, r₀⟩ b hab v hv1 hvu (hr₀.symm ▸ hvw) hvb
      · rw [hpath'_other a.1 a.2 hca] at hv
        rw [htgt'_ne a.1 a.2 hca] at hvt
        by_cases hcb : b = ⟨i₀, r₀⟩
        · subst hcb
          rw [hpath'_r₀] at hvb
          rcases hvb with hvb1 | hvv0
          · exact J.int_disj a ⟨i₀, r₀⟩ hab v hv hvu hvt hvb1
          · exact J.int_not_K a.1 a.2 v hv hvu hvt (hvv0 ▸ List.mem_cons_of_mem w hv₀_memK)
        · rw [hpath'_other b.1 b.2 hcb] at hvb
          exact J.int_disj a b hab v hv hvu hvt hvb
  · -- No path hits w at all!
    push Not at hex
    refine ⟨⟨J.u_inj, fun i => step_outside_sub hstep (J.u_out i),
      J.tgt, fun i r => (List.mem_cons.mp (J.tgt_mem i r)).resolve_left (hex i r),
      J.tgt_inj, J.path, J.isPath,
      fun i r v hv hvu hvt hvK => J.int_not_K i r v hv hvu hvt (List.mem_cons_of_mem w hvK),
      J.int_not_u, J.int_disj⟩⟩

/-- Set of strictly internal vertices of all paths in `J` terminating at `w`. -/
noncomputable def intHitW {A : Finset V} {G : SimpleGraph V} {K : List V} {w : V}
    {t : ℕ} {u : Fin t → V} {n : Fin t → ℕ}
    (J : Joined ⟨A, G, w :: K⟩ u n) : Finset V :=
  letI := Classical.decEq V
  Finset.univ.biUnion fun a : (i : Fin t) × Fin (n i) =>
    if J.tgt a.1 a.2 = w then
      ((J.path a.1 a.2).support.toFinset.erase (u a.1)).erase w
    else ∅

omit [Fintype V] in
lemma mem_intHitW_iff {A : Finset V} {G : SimpleGraph V} {K : List V} {w : V}
    {t : ℕ} {u : Fin t → V} {n : Fin t → ℕ}
    (J : Joined ⟨A, G, w :: K⟩ u n) (v : V) :
    v ∈ intHitW J ↔
      ∃ i r, J.tgt i r = w ∧ v ∈ (J.path i r).support ∧ v ≠ u i ∧ v ≠ w := by
  simp only [intHitW, Finset.mem_biUnion, Finset.mem_univ, true_and, Sigma.exists]
  constructor
  · rintro ⟨i, r, h⟩
    split_ifs at h with hw
    · simp only [Finset.mem_erase, List.mem_toFinset] at h
      exact ⟨i, r, hw, h.2.2, h.2.1, h.1⟩
    · simp at h
  · rintro ⟨i, r, hw, hsupp, hvu, hvw⟩
    refine ⟨i, r, ?_⟩
    rw [if_pos hw]
    simp only [Finset.mem_erase, List.mem_toFinset]
    exact ⟨hvw, hvu, hsupp⟩

omit [Fintype V] in
lemma intHitW_outside {A : Finset V} {G : SimpleGraph V} {K : List V} {w : V}
    (hs : Valid ⟨A, G, K⟩) (hstep : Step ⟨A, G, K⟩ ⟨A, G, w :: K⟩)
    {t : ℕ} {u : Fin t → V} {n : Fin t → ℕ}
    (J : Joined ⟨A, G, w :: K⟩ u n) {v : V} (hv : v ∈ intHitW J) :
    (v ∈ A ∧ v ∉ K) ∧ v ≠ w ∧ ∀ j, v ≠ u j := by
  obtain ⟨i, r, hw, hsupp, hvu, hvw⟩ := (mem_intHitW_iff J v).mp hv
  have hv_notwK : v ∉ w :: K := J.int_not_K i r v hsupp hvu (hw.symm ▸ hvw)
  have hv_notK : v ∉ K := fun hK => hv_notwK (List.mem_cons_of_mem w hK)
  have hv_notu : ∀ j, v ≠ u j := J.int_not_u i r v hsupp hvu (hw.symm ▸ hvw)
  have hvA : v ∈ A := by
    have hs' := step_valid hs hstep
    have hwalk : ∀ {x y : V} (p : G.Walk x y), x ∈ A → ∀ z ∈ p.support, z ∈ A := by
      intro x y p hx
      induction p with
      | nil => intro z hz; simp only [Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ hx
      | cons e q ih =>
        intro z hz
        simp only [Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz'
        · exact hx
        · exact ih (hs'.2.2.1 _ _ e).2 z hz'
    exact hwalk (J.path i r) (J.u_out i).1 v hsupp
  exact ⟨⟨hvA, hv_notK⟩, hvw, hv_notu⟩

omit [Fintype V] in
lemma hitW_path_support_outside {A : Finset V} {G : SimpleGraph V} {K : List V} {w : V}
    (hs : Valid ⟨A, G, K⟩) (hstep : Step ⟨A, G, K⟩ ⟨A, G, w :: K⟩)
    {t : ℕ} {u : Fin t → V} {n : Fin t → ℕ}
    (J : Joined ⟨A, G, w :: K⟩ u n) {i : Fin t} {r : Fin (n i)} (hw : J.tgt i r = w) :
    ∀ v ∈ (J.path i r).support, v ∈ A ∧ v ∉ K := by
  obtain ⟨hwA, hwK, _⟩ := step_add_inv hstep
  intro v hv
  by_cases h1 : v = u i
  · exact h1 ▸ step_outside_sub hstep (J.u_out i)
  · by_cases h2 : v = w
    · exact h2 ▸ ⟨hwA, hwK⟩
    · exact (intHitW_outside hs hstep J ((mem_intHitW_iff J v).mpr ⟨i, r, hw, hv, h1, h2⟩)).1

/-- Lift a path in `J` that ends at `w` back to the original graph `G₀`. -/
def hitWPathInOrig {l : ℕ} {s₀ : State V} {A : Finset V} {G : SimpleGraph V}
    {K : List V} {w : V}
    (h₀ : Valid s₀) (hder : Derives l s₀ ⟨A, G, K⟩)
    (hstep : Step ⟨A, G, K⟩ ⟨A, G, w :: K⟩)
    {t : ℕ} {u : Fin t → V} {n : Fin t → ℕ}
    (J : Joined ⟨A, G, w :: K⟩ u n) {i : Fin t} {r : Fin (n i)} (hw : J.tgt i r = w) :
    s₀.G.Walk (u i) w :=
  mapWalkOn (walkCast rfl hw (J.path i r))
    (fun v hv => by
      rw [walkCast_support] at hv
      exact hitW_path_support_outside (derives_valid h₀ hder) hstep J hw v hv)
    (fun x y hx hy h => (derives_adj_outside hder hx hy).mp h)

omit [Fintype V] in
lemma hitWPathInOrig_support {l : ℕ} {s₀ : State V} {A : Finset V} {G : SimpleGraph V}
    {K : List V} {w : V}
    (h₀ : Valid s₀) (hder : Derives l s₀ ⟨A, G, K⟩)
    (hstep : Step ⟨A, G, K⟩ ⟨A, G, w :: K⟩)
    {t : ℕ} {u : Fin t → V} {n : Fin t → ℕ}
    (J : Joined ⟨A, G, w :: K⟩ u n) {i : Fin t} {r : Fin (n i)} (hw : J.tgt i r = w) :
    (hitWPathInOrig h₀ hder hstep J hw).support = (J.path i r).support := by
  simp only [hitWPathInOrig, mapWalkOn_support, walkCast_support]

omit [Fintype V] in
lemma hitWPathInOrig_isPath {l : ℕ} {s₀ : State V} {A : Finset V} {G : SimpleGraph V}
    {K : List V} {w : V}
    (h₀ : Valid s₀) (hder : Derives l s₀ ⟨A, G, K⟩)
    (hstep : Step ⟨A, G, K⟩ ⟨A, G, w :: K⟩)
    {t : ℕ} {u : Fin t → V} {n : Fin t → ℕ}
    (J : Joined ⟨A, G, w :: K⟩ u n) {i : Fin t} {r : Fin (n i)} (hw : J.tgt i r = w) :
    (hitWPathInOrig h₀ hder hstep J hw).IsPath := by
  rw [Walk.isPath_def, hitWPathInOrig_support]
  exact (J.isPath i r).support_nodup

omit [Fintype V] in
lemma hitWPathInOrig_int_mem {l : ℕ} {s₀ : State V} {A : Finset V} {G : SimpleGraph V}
    {K : List V} {w : V}
    (h₀ : Valid s₀) (hder : Derives l s₀ ⟨A, G, K⟩)
    (hstep : Step ⟨A, G, K⟩ ⟨A, G, w :: K⟩)
    {t : ℕ} {u : Fin t → V} {n : Fin t → ℕ}
    (J : Joined ⟨A, G, w :: K⟩ u n) {i : Fin t} {r : Fin (n i)} (hw : J.tgt i r = w)
    {v : V} (hv : v ∈ (hitWPathInOrig h₀ hder hstep J hw).support)
    (hvu : v ≠ u i) (hvw : v ≠ w) : v ∈ intHitW J := by
  rw [hitWPathInOrig_support] at hv
  exact (mem_intHitW_iff J v).mpr ⟨i, r, hw, hv, hvu, hvw⟩

omit [Fintype V] in
/-- Pick `k` surviving path indices (not hitting `w`) for terminal `i`. -/
lemma exists_surviving_paths {A : Finset V} {G : SimpleGraph V} {K : List V} {w : V}
    {t : ℕ} {u : Fin t → V} {n : Fin t → ℕ}
    (J : Joined ⟨A, G, w :: K⟩ u n) (i : Fin t) (k : ℕ)
    (hk : k ≤ n i - (if ∃ r, J.tgt i r = w then 1 else 0)) :
    ∃ g : Fin k → Fin (n i), Function.Injective g ∧ ∀ r, J.tgt i (g r) ≠ w := by
  classical
  let S : Finset (Fin (n i)) := Finset.univ.filter (fun r => J.tgt i r ≠ w)
  have hcard : k ≤ S.card := by
    by_cases hw : ∃ r, J.tgt i r = w
    · obtain ⟨r₀, hr₀⟩ := hw
      have hSeq : S = Finset.univ.erase r₀ := by
        ext r
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
        constructor
        · intro hne hr; exact hne (hr ▸ hr₀)
        · intro hne h; exact hne (J.tgt_inj i (h.trans hr₀.symm))
      rw [hSeq, Finset.card_erase_of_mem (Finset.mem_univ r₀), Finset.card_fin]
      have hw_ex : ∃ r, J.tgt i r = w := ⟨r₀, hr₀⟩
      rw [if_pos hw_ex] at hk
      exact hk
    · have hSeq : S = Finset.univ := by
        ext r
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        intro h; exact hw ⟨r, h⟩
      rw [hSeq, Finset.card_fin]
      simpa [hw] using hk
  let e := S.equivFin
  refine ⟨fun r => (e.symm ⟨r.val, lt_of_lt_of_le r.isLt hcard⟩).val, ?_, ?_⟩
  · intro r₁ r₂ heq
    have h1 : e.symm ⟨r₁.val, lt_of_lt_of_le r₁.isLt hcard⟩ =
        e.symm ⟨r₂.val, lt_of_lt_of_le r₂.isLt hcard⟩ := Subtype.ext heq
    have h2 := e.symm.injective h1
    exact Fin.ext (by simpa using congrArg Fin.val h2)
  · intro r
    exact (Finset.mem_filter.mp (e.symm ⟨r.val, lt_of_lt_of_le r.isLt hcard⟩).2).2

omit [Fintype V] in
/-- Restrict `J` after `Step.add w` to a subset of terminals `f : Fin t' → Fin t` with
reduced weights `n'`, deleting any vertex set `S ⊆ intHitW J ∪ {w} ∪ {u k | k ∉ range f}`.
Also records that `w` avoids every path support of the resulting `Joined`. -/
lemma joined_restrict_surviving {A : Finset V} {G : SimpleGraph V} {K : List V} {w : V}
    (hs : Valid ⟨A, G, K⟩) (hstep : Step ⟨A, G, K⟩ ⟨A, G, w :: K⟩)
    {t t' : ℕ} {u : Fin t → V} {n : Fin t → ℕ}
    (J : Joined ⟨A, G, w :: K⟩ u n)
    (f : Fin t' → Fin t) (hf : Function.Injective f)
    (n' : Fin t' → ℕ)
    (hn' : ∀ j, n' j ≤ n (f j) - (if ∃ r, J.tgt (f j) r = w then 1 else 0))
    (S : Finset V)
    (hS_sub : ∀ x ∈ S, x ∈ intHitW J ∨ x = w ∨ ∃ k, (∀ j, f j ≠ k) ∧ x = u k) :
    ∃ J' : Joined ⟨A \ S, deleteVerts G S, K⟩ (u ∘ f) n',
      ∀ j r, w ∉ (J'.path j r).support := by
  classical
  have hsurv : ∀ j, ∃ g : Fin (n' j) → Fin (n (f j)),
      Function.Injective g ∧ ∀ r, J.tgt (f j) (g r) ≠ w :=
    fun j => exists_surviving_paths J (f j) (n' j) (hn' j)
  choose g hg_inj hg_ne using hsurv
  have hS_not_K : ∀ v ∈ K, v ∉ S := by
    intro v hv hvS
    have hwK : w ∉ K := (step_add_inv hstep).2.1
    rcases hS_sub v hvS with h1 | rfl | ⟨k, _, rfl⟩
    · exact (intHitW_outside hs hstep J h1).1.2 hv
    · exact hwK hv
    · exact (J.u_out k).2 (List.mem_cons_of_mem w hv)
  have hS_not_uf : ∀ j, u (f j) ∉ S := by
    intro j hjS
    rcases hS_sub (u (f j)) hjS with h1 | h2 | ⟨k, hk, h3⟩
    · exact (intHitW_outside hs hstep J h1).2.2 (f j) rfl
    · exact (J.u_out (f j)).2 (h2 ▸ List.mem_cons_self)
    · exact hk j (J.u_inj h3)
  have hsupp_not_S : ∀ j r v, v ∈ (J.path (f j) (g j r)).support → v ∉ S := by
    intro j r v hv hvS
    by_cases h1 : v = u (f j)
    · exact hS_not_uf j (h1 ▸ hvS)
    · by_cases h2 : v = J.tgt (f j) (g j r)
      · have hK : J.tgt (f j) (g j r) ∈ K :=
          (List.mem_cons.mp (J.tgt_mem (f j) (g j r))).resolve_left (hg_ne j r)
        exact hS_not_K _ hK (h2 ▸ hvS)
      · rcases hS_sub v hvS with hI | hvw | ⟨k, _, rfl⟩
        · obtain ⟨i₀, r₀, hw₀, hsupp₀, hvu₀, hvw₀⟩ := (mem_intHitW_iff J v).mp hI
          have hne_pair : (⟨i₀, r₀⟩ : (i : Fin t) × Fin (n i)) ≠ ⟨f j, g j r⟩ := by
            intro heq
            have h1' : i₀ = f j := congrArg Sigma.fst heq
            subst h1'
            have h2' : r₀ = g j r := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
            subst h2'
            exact hg_ne j r hw₀
          exact J.int_disj ⟨i₀, r₀⟩ ⟨f j, g j r⟩ hne_pair v hsupp₀ hvu₀ (hw₀.symm ▸ hvw₀) hv
        · exact J.int_not_K (f j) (g j r) v hv h1 h2 (hvw ▸ List.mem_cons_self)
        · exact J.int_not_u (f j) (g j r) (u k) hv h1 h2 k rfl
  refine ⟨⟨J.u_inj.comp hf,
    fun j => ⟨Finset.mem_sdiff.mpr ⟨(J.u_out (f j)).1, hS_not_uf j⟩,
      fun hK => (J.u_out (f j)).2 (List.mem_cons_of_mem w hK)⟩,
    fun j r => J.tgt (f j) (g j r),
    fun j r => (List.mem_cons.mp (J.tgt_mem (f j) (g j r))).resolve_left (hg_ne j r),
    fun j => (J.tgt_inj (f j)).comp (hg_inj j),
    fun j r => restrictWalk (J.path (f j) (g j r)) (hsupp_not_S j r),
    fun j r => restrictWalk_isPath (J.isPath (f j) (g j r)) (hsupp_not_S j r),
    ?_, ?_, ?_⟩, ?_⟩
  · intro j r v hv hvu hvt hvK
    rw [restrictWalk_support] at hv
    exact J.int_not_K (f j) (g j r) v hv hvu hvt (List.mem_cons_of_mem w hvK)
  · intro j r v hv hvu hvt j'
    rw [restrictWalk_support] at hv
    exact J.int_not_u (f j) (g j r) v hv hvu hvt (f j')
  · intro a b hab v hv hvu hvt hvb
    rw [restrictWalk_support] at hv hvb
    have hne : (⟨f a.1, g a.1 a.2⟩ : (i : Fin t) × Fin (n i)) ≠ ⟨f b.1, g b.1 b.2⟩ := by
      intro heq
      have h1 : f a.1 = f b.1 := congrArg Sigma.fst heq
      have h1' : a.1 = b.1 := hf h1
      rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
      simp only at h1'
      subst h1'
      have h2 : g a1 a2 = g a1 b2 := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
      exact hab (congrArg (Sigma.mk a1) (hg_inj a1 h2))
    exact J.int_disj ⟨f a.1, g a.1 a.2⟩ ⟨f b.1, g b.1 b.2⟩ hne v hv hvu hvt hvb
  · intro j r hw_mem
    rw [restrictWalk_support] at hw_mem
    have h1 : w ≠ u (f j) := fun h => (J.u_out (f j)).2 (h ▸ List.mem_cons_self)
    have h2 : w ≠ J.tgt (f j) (g j r) := (hg_ne j r).symm
    exact J.int_not_K (f j) (g j r) w hw_mem h1 h2 List.mem_cons_self

omit [Fintype V] [DecidableEq V] in
/-- Append a hub vertex `w` adjacent to all of `K` with `m ≤ K.length` direct edges. -/
lemma joined_append_hub {A : Finset V} {G : SimpleGraph V} {K : List V}
    (hs : Valid ⟨A, G, K⟩)
    {t : ℕ} {u : Fin t → V} {n : Fin t → ℕ}
    (J : Joined ⟨A, G, K⟩ u n)
    {w : V} (hwA : w ∈ A) (hwK : w ∉ K) (hwu : ∀ i, w ≠ u i)
    (hw_not_supp : ∀ i r, w ∉ (J.path i r).support)
    (hadj : ∀ v ∈ K, G.Adj w v)
    (m : ℕ) (hm : m ≤ K.length) :
    Nonempty (Joined ⟨A, G, K⟩ (Fin.snoc u w) (Fin.snoc n m)) := by
  have hu_inj : Function.Injective (Fin.snoc u w) := by
    intro a b
    refine Fin.lastCases ?_ (fun a' => ?_) a <;> refine Fin.lastCases ?_ (fun b' => ?_) b <;> intro hab
    · rfl
    · simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab
      exact absurd hab (hwu b')
    · simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab
      exact absurd hab.symm (hwu a')
    · simp only [Fin.snoc_castSucc] at hab
      exact congrArg Fin.castSucc (J.u_inj hab)
  have hu_out : ∀ i : Fin (t + 1),
      (Fin.snoc u w : Fin (t + 1) → V) i ∈ A ∧ (Fin.snoc u w : Fin (t + 1) → V) i ∉ K := by
    intro i
    cases i using Fin.lastCases with
    | last => rw [Fin.snoc_last]; exact ⟨hwA, hwK⟩
    | cast i' => rw [Fin.snoc_castSucc]; exact J.u_out i'
  let n' : Fin (t + 1) → ℕ := Fin.snoc n m
  have hncast : ∀ i' : Fin t, n' i'.castSucc = n i' := fun i' => by
    simp only [n', Fin.snoc_castSucc]
  let tgt' : ∀ i : Fin (t + 1), Fin (n' i) → V :=
    Fin.lastCases
      (fun r => K[r.val]'(lt_of_lt_of_le (by simpa only [n', Fin.snoc_last] using r.isLt) hm))
      (fun i' r => J.tgt i' (Fin.cast (hncast i') r))
  have htgt'_mem : ∀ i r, tgt' i r ∈ K := by
    intro i
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · intro r; simp only [tgt', Fin.lastCases_last]; exact List.getElem_mem _
    · intro r; simp only [tgt', Fin.lastCases_castSucc]; exact J.tgt_mem i' _
  have htgt'_inj : ∀ i, Function.Injective (tgt' i) := by
    intro i
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · intro r₁ r₂ heq
      simp only [tgt', Fin.lastCases_last] at heq
      exact Fin.ext ((List.Nodup.getElem_inj_iff hs.1).mp heq)
    · intro r₁ r₂ heq
      simp only [tgt', Fin.lastCases_castSucc] at heq
      have h := J.tgt_inj i' heq
      exact Fin.ext (by simpa using congrArg Fin.val h)
  let u' : Fin (t + 1) → V := Fin.snoc u w
  let path' : ∀ i (r : Fin (n' i)), G.Walk (u' i) (tgt' i r) :=
    Fin.lastCases
      (fun r =>
        Walk.cons
          (show G.Adj (u' (Fin.last t)) (tgt' (Fin.last t) r) by
            simp only [u', Fin.snoc_last, tgt', Fin.lastCases_last]
            exact hadj _ (List.getElem_mem _))
          Walk.nil)
      (fun i' r =>
        walkCast (show u i' = u' i'.castSucc by simp only [u', Fin.snoc_castSucc])
          (show J.tgt i' (Fin.cast (hncast i') r) = tgt' i'.castSucc r by
            simp only [tgt', Fin.lastCases_castSucc])
          (J.path i' (Fin.cast (hncast i') r)))
  have hpath'_last_supp : ∀ r, (path' (Fin.last t) r).support = [w, tgt' (Fin.last t) r] := by
    intro r
    simp [path', u', Fin.snoc_last, tgt']
  have hpath'_cast_supp : ∀ i' r,
      (path' i'.castSucc r).support = (J.path i' (Fin.cast (hncast i') r)).support := by
    intro i' r
    simp only [path', Fin.lastCases_castSucc, walkCast_support]
  have hpath'_isPath : ∀ i r, (path' i r).IsPath := by
    intro i
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · intro r
      simp only [path', Fin.lastCases_last]
      exact edge_isPath _
    · intro r
      rw [Walk.isPath_def, hpath'_cast_supp]
      exact (J.isPath i' _).support_nodup
  refine ⟨⟨hu_inj, hu_out, tgt', htgt'_mem, htgt'_inj, path', hpath'_isPath, ?_, ?_, ?_⟩⟩
  · -- int_not_K
    intro i r v hv hvu hvt
    refine Fin.lastCases ?_ (fun i' => ?_) i r hv hvu hvt
    · intro r hv hvu hvt
      rw [hpath'_last_supp] at hv
      simp only [Fin.snoc_last] at hvu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl <;> contradiction
    · intro r hv hvu hvt
      rw [hpath'_cast_supp] at hv
      simp only [Fin.snoc_castSucc] at hvu
      simp only [tgt', Fin.lastCases_castSucc] at hvt
      exact J.int_not_K i' _ v hv hvu hvt
  · -- int_not_u
    intro i r v hv hvu hvt j
    refine Fin.lastCases ?_ (fun i' => ?_) i r hv hvu hvt
    · intro r hv hvu hvt
      rw [hpath'_last_supp] at hv
      simp only [Fin.snoc_last] at hvu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl <;> contradiction
    · intro r hv hvu hvt
      rw [hpath'_cast_supp] at hv
      simp only [Fin.snoc_castSucc] at hvu
      simp only [tgt', Fin.lastCases_castSucc] at hvt
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · simp only [Fin.snoc_last]
        intro hvw
        exact hw_not_supp i' _ (hvw ▸ hv)
      · simp only [Fin.snoc_castSucc]
        exact J.int_not_u i' _ v hv hvu hvt j'
  · -- int_disj
    intro a b hab v hv hvu hvt hvb
    rcases a with ⟨ai, ar⟩; rcases b with ⟨bi, br⟩
    dsimp only at hab hv hvu hvt hvb
    cases ai using Fin.lastCases with
    | last =>
      rw [hpath'_last_supp] at hv
      simp only [Fin.snoc_last] at hvu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl <;> contradiction
    | cast ai' =>
      rw [hpath'_cast_supp] at hv
      simp only [Fin.snoc_castSucc] at hvu
      simp only [tgt', Fin.lastCases_castSucc] at hvt
      cases bi using Fin.lastCases with
      | last =>
        rw [hpath'_last_supp] at hvb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hvb
        rcases hvb with rfl | rfl
        · exact hw_not_supp ai' _ hv
        · exact J.int_not_K ai' _ _ hv hvu hvt (htgt'_mem (Fin.last t) br)
      | cast bi' =>
        rw [hpath'_cast_supp] at hvb
        have hne : (⟨ai', Fin.cast (hncast ai') ar⟩ : (i : Fin t) × Fin (n i)) ≠
            ⟨bi', Fin.cast (hncast bi') br⟩ := by
          intro heq
          have h1 : ai' = bi' := congrArg Sigma.fst heq
          subst h1
          have h2 := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
          have h3 : ar = br := Fin.ext (by simpa using congrArg Fin.val h2)
          exact hab (by subst h3; rfl)
        exact J.int_disj _ _ hne v hv hvu hvt hvb

end JoinedSection

section EdgeStart

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Diwan Lemma 5 (`d = 4`): every graph with `δ(G₀) ≥ 4` reduces to a state with an
outside edge `u₁u₂` such that `(u₁, u₂)` is `(3, 3)`-joined to `K`. -/
lemma exists_edge_joined_33 (G₀ : SimpleGraph V) [Nonempty V]
    (hmin : ∀ v : V, 4 ≤ (G₀.neighborSet v).ncard) :
    ∃ (l : ℕ) (s : State V) (u₁ u₂ : V),
      Derives l ⟨Finset.univ, G₀, []⟩ s ∧
      u₁ ∈ s.A ∧ u₁ ∉ s.K ∧ u₂ ∈ s.A ∧ u₂ ∉ s.K ∧
      G₀.Adj u₁ u₂ ∧
      Nonempty (Joined s ![u₁, u₂] ![3, 3]) := by
  classical
  let s₀ : State V := ⟨Finset.univ, G₀, []⟩
  have h₀ : Valid s₀ := ⟨List.nodup_nil, by simp [s₀], by simp [s₀], by simp [s₀]⟩
  -- Starting state has an outside edge
  have hstart : ∃ u₁ u₂, u₁ ∈ s₀.A ∧ u₁ ∉ s₀.K ∧ u₂ ∈ s₀.A ∧ u₂ ∉ s₀.K ∧ s₀.G.Adj u₁ u₂ := by
    let u₁ : V := Classical.arbitrary V
    have hpos : 0 < (G₀.neighborSet u₁).ncard := by have := hmin u₁; omega
    obtain ⟨u₂, hu₂⟩ := (Set.ncard_pos (Set.toFinite _)).mp hpos
    exact ⟨u₁, u₂, Finset.mem_univ _, by simp [s₀], Finset.mem_univ _, by simp [s₀], hu₂⟩
  -- Strong induction on measure s to find a state with an outside edge whose next step has none.
  have hmax : ∀ m : ℕ, ∀ (l : ℕ) (s : State V),
      measure s = m → Derives l s₀ s →
      (∃ u₁ u₂, u₁ ∈ s.A ∧ u₁ ∉ s.K ∧ u₂ ∈ s.A ∧ u₂ ∉ s.K ∧ s.G.Adj u₁ u₂) →
      ∃ (l' : ℕ) (s' s'' : State V) (u₁ u₂ : V),
        Derives l' s₀ s' ∧ Step s' s'' ∧
        u₁ ∈ s'.A ∧ u₁ ∉ s'.K ∧ u₂ ∈ s'.A ∧ u₂ ∉ s'.K ∧ s'.G.Adj u₁ u₂ ∧
        ¬ ∃ x y, x ∈ s''.A ∧ x ∉ s''.K ∧ y ∈ s''.A ∧ y ∉ s''.K ∧ s''.G.Adj x y := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro l s hm hder ⟨u₁, u₂, hu₁A, hu₁K, hu₂A, hu₂K, hadj⟩
      obtain ⟨s', hstep, hmeas⟩ := exists_next_step (derives_valid h₀ hder) ⟨u₁, hu₁A, hu₁K⟩
      by_cases hex' : ∃ x y, x ∈ s'.A ∧ x ∉ s'.K ∧ y ∈ s'.A ∧ y ∉ s'.K ∧ s'.G.Adj x y
      · exact ih (measure s') (hm ▸ hmeas) (l + 1) s' rfl (Derives.snoc hder hstep) hex'
      · exact ⟨l, s, s', u₁, u₂, hder, hstep, hu₁A, hu₁K, hu₂A, hu₂K, hadj, hex'⟩
  obtain ⟨l, s, s', u₁, u₂, hder, hstep, hu₁A, hu₁K, hu₂A, hu₂K, hadj, hno⟩ :=
    hmax (measure s₀) 0 s₀ rfl (Derives.refl s₀) hstart
  have hs : Valid s := derives_valid h₀ hder
  cases hstep with
  | del A G v₁ K' hno_del =>
    -- Contradiction: u₁, u₂ are still outside K' and adjacent in delGraph!
    exfalso
    have hu₁1 : u₁ ≠ v₁ := fun h => hu₁K (h ▸ List.mem_cons_self)
    have hu₂1 : u₂ ≠ v₁ := fun h => hu₂K (h ▸ List.mem_cons_self)
    have hu₁K' : u₁ ∉ K' := fun h => hu₁K (List.mem_cons_of_mem v₁ h)
    have hu₂K' : u₂ ∉ K' := fun h => hu₂K (List.mem_cons_of_mem v₁ h)
    have hu₁A' : u₁ ∈ A.erase v₁ := Finset.mem_erase.mpr ⟨hu₁1, hu₁A⟩
    have hu₂A' : u₂ ∈ A.erase v₁ := Finset.mem_erase.mpr ⟨hu₂1, hu₂A⟩
    exact hno ⟨u₁, u₂, hu₁A', hu₁K', hu₂A', hu₂K',
      (delGraph_adj_outside hu₁A' hu₂A' hu₁K' hu₂K').mpr hadj⟩
  | add A G K w hwA hwK hadj_w =>
    -- Either w = u₁ or w = u₂ (otherwise u₁u₂ remains an edge outside w :: K)
    have hw_eq : w = u₁ ∨ w = u₂ := by
      by_contra hne
      push Not at hne
      exact hno ⟨u₁, u₂, hu₁A, by simp [hu₁K, Ne.symm hne.1], hu₂A,
        by simp [hu₂K, Ne.symm hne.2], hadj⟩
    -- WLOG w = u₁ (by swapping u₁, u₂ if needed)
    have hbuild : ∀ (a b : V), a ∈ A → a ∉ K → b ∈ A → b ∉ K → G.Adj a b →
        (∀ v ∈ K, G.Adj a v) →
        (¬ ∃ x y, x ∈ A ∧ x ∉ a :: K ∧ y ∈ A ∧ y ∉ a :: K ∧ G.Adj x y) →
        ∃ (l' : ℕ) (s_out : State V) (x₁ x₂ : V),
          Derives l' s₀ s_out ∧
          x₁ ∈ s_out.A ∧ x₁ ∉ s_out.K ∧ x₂ ∈ s_out.A ∧ x₂ ∉ s_out.K ∧
          G₀.Adj x₁ x₂ ∧
          Nonempty (Joined s_out ![x₁, x₂] ![3, 3]) := by
      intro a b haA haK hbA hbK hab hadj_a hno_a
      have hdeg_b : 4 ≤ (G.neighborSet b).ncard := by
        rw [derives_deg_outside h₀ hder ⟨hbA, hbK⟩]
        exact hmin b
      -- Every neighbor of b other than a must lie in K
      have hsub_b : G.neighborSet b ⊆ insert a (K.toFinset : Set V) := by
        intro y hy
        simp only [Set.mem_insert_iff, Finset.mem_coe, List.mem_toFinset]
        by_cases hya : y = a
        · exact Or.inl hya
        · right
          by_contra hyK
          have hyA : y ∈ A := (hs.2.2.1 b y hy).2
          have hb_not : b ∉ a :: K := by simp [hbK, hab.ne.symm]
          have hy_not : y ∉ a :: K := by simp [hyK, hya]
          exact hno_a ⟨b, y, hbA, hb_not, hyA, hy_not, hy⟩
      let NbK : Finset V := K.toFinset.filter (fun v => G.Adj b v)
      have hNbK_card : 3 ≤ NbK.card := by
        have hsub2 : G.neighborSet b ⊆ insert a (NbK : Set V) := by
          intro y hy
          simp only [Set.mem_insert_iff, Finset.mem_coe, NbK, Finset.mem_filter, List.mem_toFinset]
          rcases hsub_b hy with rfl | hyK
          · exact Or.inl rfl
          · exact Or.inr ⟨List.mem_toFinset.mp hyK, hy⟩
        have hle := Set.ncard_le_ncard hsub2 (Set.toFinite _)
        have hins := Set.ncard_insert_le a (NbK : Set V)
        rw [Set.ncard_coe_finset] at hins
        omega
      have hK_len : 3 ≤ K.length := by
        calc 3 ≤ NbK.card := hNbK_card
          _ ≤ K.toFinset.card := Finset.card_le_card (Finset.filter_subset _ _)
          _ = K.length := List.toFinset_card_of_nodup hs.1
      let eB := NbK.equivFin
      let tgtB : Fin 3 → V := fun r => (eB.symm ⟨r.val, lt_of_lt_of_le r.isLt hNbK_card⟩).val
      let tgtA : Fin 3 → V := fun r => K[r.val]'(lt_of_lt_of_le r.isLt hK_len)
      have htgtA_mem : ∀ r, tgtA r ∈ K := fun r => List.getElem_mem _
      have htgtB_mem : ∀ r, tgtB r ∈ K := fun r =>
        List.mem_toFinset.mp (Finset.mem_filter.mp (eB.symm _).2).1
      have htgtB_adj : ∀ r, G.Adj b (tgtB r) := fun r =>
        (Finset.mem_filter.mp (eB.symm _).2).2
      have htgtA_inj : Function.Injective tgtA := by
        intro r₁ r₂ heq
        exact Fin.ext ((List.Nodup.getElem_inj_iff hs.1).mp heq)
      have htgtB_inj : Function.Injective tgtB := by
        intro r₁ r₂ heq
        have h1 : eB.symm ⟨r₁.val, lt_of_lt_of_le r₁.isLt hNbK_card⟩ =
            eB.symm ⟨r₂.val, lt_of_lt_of_le r₂.isLt hNbK_card⟩ := Subtype.ext heq
        exact Fin.ext (by simpa using congrArg Fin.val (eB.symm.injective h1))
      have hab₀ : G₀.Adj a b := (derives_adj_outside hder ⟨haA, haK⟩ ⟨hbA, hbK⟩).mp hab
      refine ⟨l, ⟨A, G, K⟩, a, b, hder, haA, haK, hbA, hbK, hab₀, ⟨?_⟩⟩
      let tgt : ∀ i : Fin 2, Fin (![3, 3] i) → V := fun i =>
        match i with
        | ⟨0, _⟩ => tgtA
        | ⟨1, _⟩ => tgtB
      let path : ∀ i r, G.Walk (![a, b] i) (tgt i r) := fun i =>
        match i with
        | ⟨0, _⟩ => fun r => Walk.cons (hadj_a _ (htgtA_mem r)) Walk.nil
        | ⟨1, _⟩ => fun r => Walk.cons (htgtB_adj r) Walk.nil
      have hedge_mem : ∀ {x y : V} (e : G.Adj x y) (v : V),
          v ∈ (Walk.cons e Walk.nil).support → v = x ∨ v = y := fun e v h => by
        simpa only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] using h
      refine ⟨?_, ?_, tgt, ?_, ?_, path, ?_, ?_, ?_, ?_⟩
      · intro i j hij
        fin_cases i <;> fin_cases j <;> simp_all [hab.ne, hab.ne.symm]
      · intro i; fin_cases i <;> simp [haA, haK, hbA, hbK]
      · intro i r; fin_cases i
        · exact htgtA_mem r
        · exact htgtB_mem r
      · intro i; fin_cases i
        · exact htgtA_inj
        · exact htgtB_inj
      · intro i r; fin_cases i <;> exact edge_isPath _
      · intro i r v hv hvu hvt
        fin_cases i
        · rcases hedge_mem _ v hv with rfl | rfl <;> contradiction
        · rcases hedge_mem _ v hv with rfl | rfl <;> contradiction
      · intro i r v hv hvu hvt j
        fin_cases i
        · rcases hedge_mem _ v hv with rfl | rfl <;> contradiction
        · rcases hedge_mem _ v hv with rfl | rfl <;> contradiction
      · intro p q _ v hv hvu hvt
        rcases p with ⟨i, r⟩
        fin_cases i
        · rcases hedge_mem _ v hv with rfl | rfl <;> contradiction
        · rcases hedge_mem _ v hv with rfl | rfl <;> contradiction
    rcases hw_eq with rfl | rfl
    · exact hbuild w u₂ hu₁A hu₁K hu₂A hu₂K hadj hadj_w hno
    · exact hbuild w u₁ hu₂A hu₂K hu₁A hu₁K hadj.symm hadj_w hno

end EdgeStart

section UnavoidableConfigs

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Helper: `HasSubdivAt G H branch` is `ContainsSubdivision G H` with fixed branch map. -/
def HasSubdivAt {d : ℕ} (G : SimpleGraph V) (H : SimpleGraph (Fin (d + 1)))
    (branch : Fin (d + 1) ↪ V) : Prop :=
  ∃ (path : ∀ a b : Fin (d + 1), a < b → H.Adj a b → G.Walk (branch a) (branch b)),
    (∀ a b hlt hadj, (path a b hlt hadj).IsPath) ∧
    (∀ a b hlt hadj i, branch i ∈ (path a b hlt hadj).support → i = a ∨ i = b) ∧
    ∀ a b c e hab hce hadj hcedge, (a ≠ c ∨ b ≠ e) →
      ∀ v ∈ (path a b hab hadj).support, v ≠ branch a → v ≠ branch b →
        v ∉ (path c e hce hcedge).support

omit [Fintype V] [DecidableEq V] in
lemma relabel_hasSubdivAt {d : ℕ} {G : SimpleGraph V}
    {H K : SimpleGraph (Fin (d + 1))} {branch : Fin (d + 1) ↪ V}
    (e : Fin (d + 1) ≃ Fin (d + 1))
    (he : ∀ x y, H.Adj x y → K.Adj (e x) (e y))
    (hc : HasSubdivAt G K branch) :
    HasSubdivAt G H (e.toEmbedding.trans branch) := by
  classical
  obtain ⟨paths, hp, hbranch, hsep⟩ := hc
  have hlt (a b : Fin (d + 1)) (h : H.Adj a b) (hn : ¬ e a < e b) : e b < e a :=
    lt_of_le_of_ne (le_of_not_gt hn) (e.injective.ne h.ne.symm)
  let path (a b : Fin (d + 1)) (_ : a < b) (h : H.Adj a b) :
      G.Walk (branch (e a)) (branch (e b)) :=
    if hab : e a < e b then paths (e a) (e b) hab (he a b h)
    else (paths (e b) (e a) (hlt a b h hab) (he b a h.symm)).reverse
  have hsupp_eq : ∀ a b (hab : a < b) (h : H.Adj a b) (v : V),
      v ∈ (path a b hab h).support ↔
      (if h' : e a < e b then v ∈ (paths (e a) (e b) h' (he a b h)).support
       else v ∈ (paths (e b) (e a) (hlt a b h h') (he b a h.symm)).support) := by
    intro a b hab h v
    simp only [path]
    split_ifs with h'
    · rfl
    · exact mem_support_reverse_iff _ v
  refine ⟨path, ?_, ?_, ?_⟩
  · intro a b hab h
    simp only [path]
    split_ifs with h'
    · exact hp _ _ h' (he a b h)
    · exact (hp _ _ (hlt a b h h') (he b a h.symm)).reverse
  · intro a b hab h i hi
    change branch (e i) ∈ (path a b hab h).support at hi
    rw [hsupp_eq a b hab h] at hi
    by_cases h' : e a < e b
    · rw [dif_pos h'] at hi
      rcases hbranch _ _ h' (he a b h) (e i) hi with h1 | h2
      · exact Or.inl (e.injective h1)
      · exact Or.inr (e.injective h2)
    · rw [dif_neg h'] at hi
      rcases hbranch _ _ (hlt a b h h') (he b a h.symm) (e i) hi with h1 | h2
      · exact Or.inr (e.injective h1)
      · exact Or.inl (e.injective h2)
  · intro a b c z hab hcz h1 h2 hne v hv hva hvb hvz
    change v ∈ (path a b hab h1).support at hv
    change v ∈ (path c z hcz h2).support at hvz
    rw [hsupp_eq a b hab h1] at hv
    rw [hsupp_eq c z hcz h2] at hvz
    have hsym_ne : s(e a, e b) ≠ s(e c, e z) := by
      intro heq
      have h1' : s(a, b) = s(c, z) := Sym2.map.injective e.injective (by simpa using heq)
      rcases Sym2.eq_iff.mp h1' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hne.elim (fun h => h rfl) (fun h => h rfl)
      · exact absurd (lt_trans hab hcz) (lt_irrefl _)
    have hpair : ∀ x₁ y₁ x₂ y₂ : Fin (d + 1), s(x₁, y₁) ≠ s(x₂, y₂) → x₁ ≠ x₂ ∨ y₁ ≠ y₂ := by
      intro x₁ y₁ x₂ y₂ hs
      by_contra h; push Not at h; exact hs (by rw [h.1, h.2])
    by_cases h' : e a < e b <;> by_cases h'' : e c < e z
    · rw [dif_pos h'] at hv; rw [dif_pos h''] at hvz
      exact hsep _ _ _ _ h' h'' _ _ (hpair _ _ _ _ hsym_ne) v hv hva hvb hvz
    · rw [dif_pos h'] at hv; rw [dif_neg h''] at hvz
      exact hsep _ _ _ _ h' (hlt c z h2 h'') _ _
        (hpair _ _ _ _ (by rwa [Sym2.eq_swap (a := e z) (b := e c)])) v hv hva hvb hvz
    · rw [dif_neg h'] at hv; rw [dif_pos h''] at hvz
      exact hsep _ _ _ _ (hlt a b h1 h') h'' _ _
        (hpair _ _ _ _ (by rwa [Sym2.eq_swap (a := e b) (b := e a)])) v hv hvb hva hvz
    · rw [dif_neg h'] at hv; rw [dif_neg h''] at hvz
      exact hsep _ _ _ _ (hlt a b h1 h') (hlt c z h2 h'') _ _
        (hpair _ _ _ _ (by rwa [Sym2.eq_swap (a := e b) (b := e a), Sym2.eq_swap (a := e z) (b := e c)])) v hv hvb hva hvz

omit [Fintype V] in
/-- Config 1 (`Base 1`): `(1, 1)`-joined implies a `u₀—u₁` path in `s₀.G`. -/
lemma unavoidable_11 :
    ∀ (l : ℕ) (s₀ s : State V), Valid s₀ → s₀.K = [] → Derives l s₀ s →
      ∀ (u₀ u₁ : V), Joined s ![u₀, u₁] ![1, 1] →
        ∃ p : s₀.G.Walk u₀ u₁, p.IsPath := by
  intro l
  induction l with
  | zero =>
    intro s₀ s _ hK₀ hder u₀ u₁ J
    cases hder
    have hmem := J.tgt_mem 0 ⟨0, by decide⟩
    rw [hK₀] at hmem
    cases hmem
  | succ l ih =>
    intro s₀ s' h₀ hK₀ hder u₀ u₁ J
    cases hder with
    | snoc hder hstep =>
      cases hstep with
      | del A G v₁ K' hno =>
        obtain ⟨J'⟩ := joined_of_step_del (derives_valid h₀ hder) (Step.del A G v₁ K' hno) J
        exact ih s₀ _ h₀ hK₀ hder u₀ u₁ J'
      | add A G K w hwA hwK hadj =>
        have hstep := Step.add A G K w hwA hwK hadj
        by_cases hboth : (∃ r, J.tgt 0 r = w) ∧ (∃ r, J.tgt 1 r = w)
        · obtain ⟨⟨r₀, hr₀⟩, ⟨r₁, hr₁⟩⟩ := hboth
          let q₀ : s₀.G.Walk u₀ w := hitWPathInOrig h₀ hder hstep J hr₀
          have hq₀s : q₀.support = (J.path 0 r₀).support := hitWPathInOrig_support h₀ hder hstep J hr₀
          let q₁ : s₀.G.Walk u₁ w := hitWPathInOrig h₀ hder hstep J hr₁
          have hq₁s : q₁.support = (J.path 1 r₁).support := hitWPathInOrig_support h₀ hder hstep J hr₁
          refine ⟨q₀.append q₁.reverse, path_append_isPath
            (hitWPathInOrig_isPath h₀ hder hstep J hr₀)
            (hitWPathInOrig_isPath h₀ hder hstep J hr₁).reverse ?_⟩
          intro v hv0 hv1
          rw [mem_support_reverse_iff] at hv1
          rw [hq₀s] at hv0; rw [hq₁s] at hv1
          by_contra hvw
          by_cases hv0' : v = u₀
          · rw [hv0'] at hv1 hvw
            by_cases h1 : u₀ = u₁
            · exact absurd (J.u_inj (show ![u₀, u₁] 0 = ![u₀, u₁] 1 from h1)) (by decide : (0 : Fin 2) ≠ 1)
            · exact J.int_not_u 1 r₁ u₀ hv1 h1 (hr₁.symm ▸ hvw) 0 rfl
          · exact J.int_disj ⟨0, r₀⟩ ⟨1, r₁⟩ (by simp) v hv0 hv0' (hr₀.symm ▸ hvw) hv1
        · have hle1 : ∀ i₁ r₁ i₂ r₂, J.tgt i₁ r₁ = w → J.tgt i₂ r₂ = w → i₁ = i₂ := by
            intro i₁ r₁ i₂ r₂ h1 h2
            fin_cases i₁ <;> fin_cases i₂
            · rfl
            · exact absurd ⟨⟨r₁, h1⟩, ⟨r₂, h2⟩⟩ hboth
            · exact absurd ⟨⟨r₂, h2⟩, ⟨r₁, h1⟩⟩ hboth
            · rfl
          have hnomax : ∀ i : Fin 2, ∃ j : Fin 2, j ≠ i ∧ (![1, 1] i) ≤ (![1, 1] j) := by
            intro i; fin_cases i
            · exact ⟨1, by decide, le_rfl⟩
            · exact ⟨0, by decide, le_rfl⟩
          obtain ⟨J'⟩ := joined_of_step_add_le_one (derives_valid h₀ hder) hstep hnomax J hle1
          exact ih s₀ _ h₀ hK₀ hder u₀ u₁ J'

omit [Fintype V] in
/-- Config 2 (`C_4(0, 3)`): `(2, 1, 2)`-joined implies a `u₀—{u₁, u₂}` 2-fan in `s₀.G`. -/
lemma unavoidable_212 :
    ∀ (l : ℕ) (s₀ s : State V), Valid s₀ → s₀.K = [] → Derives l s₀ s →
      ∀ (u₀ u₁ u₂ : V), Joined s ![u₀, u₁, u₂] ![2, 1, 2] →
        ∃ (p₁ : s₀.G.Walk u₀ u₁) (p₂ : s₀.G.Walk u₀ u₂),
          p₁.IsPath ∧ p₂.IsPath ∧ u₂ ∉ p₁.support ∧ u₁ ∉ p₂.support ∧
          ∀ v, v ∈ p₁.support → v ∈ p₂.support → v = u₀ := by
  intro l
  induction l with
  | zero =>
    intro s₀ s _ hK₀ hder u₀ u₁ u₂ J
    cases hder
    have hmem := J.tgt_mem 0 ⟨0, by decide⟩
    rw [hK₀] at hmem; cases hmem
  | succ l ih =>
    intro s₀ s' h₀ hK₀ hder u₀ u₁ u₂ J
    cases hder with
    | snoc hder hstep =>
      cases hstep with
      | del A G v₁ K' hno =>
        obtain ⟨J'⟩ := joined_of_step_del (derives_valid h₀ hder) (Step.del A G v₁ K' hno) J
        exact ih s₀ _ h₀ hK₀ hder u₀ u₁ u₂ J'
      | add A G K w hwA hwK hadj =>
        have hstep := Step.add A G K w hwA hwK hadj
        have hs := derives_valid h₀ hder
        have hu_ne01 : u₀ ≠ u₁ := J.u_inj.ne (by decide : (0 : Fin 3) ≠ 1)
        have hu_ne02 : u₀ ≠ u₂ := J.u_inj.ne (by decide : (0 : Fin 3) ≠ 2)
        have hu_ne12 : u₁ ≠ u₂ := J.u_inj.ne (by decide : (1 : Fin 3) ≠ 2)
        have hw_ne : ∀ i : Fin 3, w ≠ ![u₀, u₁, u₂] i := fun i h =>
          (J.u_out i).2 (h ▸ List.mem_cons_self)
        by_cases h01 : (∃ r, J.tgt 0 r = w) ∧ (∃ r, J.tgt 1 r = w)
        · -- Case u₀, u₁ ∈ U': form p₁ = u₀—w—u₁, then (u₀, u₂) is (1,1)-joined in G - (intHitW ∪ {w, u₁})
          obtain ⟨⟨r₀, hr₀⟩, ⟨r₁, hr₁⟩⟩ := h01
          let q₀ : s₀.G.Walk u₀ w := hitWPathInOrig h₀ hder hstep J hr₀
          have hq₀s : q₀.support = (J.path 0 r₀).support := hitWPathInOrig_support h₀ hder hstep J hr₀
          let q₁ : s₀.G.Walk u₁ w := hitWPathInOrig h₀ hder hstep J hr₁
          have hq₁s : q₁.support = (J.path 1 r₁).support := hitWPathInOrig_support h₀ hder hstep J hr₁
          let p₁ : s₀.G.Walk u₀ u₁ := q₀.append q₁.reverse
          have hp₁_path : p₁.IsPath := by
            refine path_append_isPath (hitWPathInOrig_isPath h₀ hder hstep J hr₀)
              (hitWPathInOrig_isPath h₀ hder hstep J hr₁).reverse ?_
            intro v hv0 hv1
            rw [mem_support_reverse_iff] at hv1
            rw [hq₀s] at hv0; rw [hq₁s] at hv1
            by_contra hvw
            by_cases hvu : v = u₀
            · rw [hvu] at hv1 hvw
              exact J.int_not_u 1 r₁ u₀ hv1 hu_ne01 (hr₁.symm ▸ hvw) 0 rfl
            · exact J.int_disj ⟨0, r₀⟩ ⟨1, r₁⟩ (by simp) v hv0 hvu (hr₀.symm ▸ hvw) hv1
          have hp₁_mem_S : ∀ v ∈ p₁.support, v = u₀ ∨ v = u₁ ∨ v = w ∨ v ∈ intHitW J := by
            intro v hv
            dsimp only [p₁] at hv
            rw [mem_support_append_iff, mem_support_reverse_iff] at hv
            rcases hv with h | h
            · by_cases h1 : v = u₀
              · exact Or.inl h1
              · by_cases h2 : v = w
                · exact Or.inr (Or.inr (Or.inl h2))
                · exact Or.inr (Or.inr (Or.inr (hitWPathInOrig_int_mem h₀ hder hstep J hr₀ h h1 h2)))
            · by_cases h1 : v = u₁
              · exact Or.inr (Or.inl h1)
              · by_cases h2 : v = w
                · exact Or.inr (Or.inr (Or.inl h2))
                · exact Or.inr (Or.inr (Or.inr (hitWPathInOrig_int_mem h₀ hder hstep J hr₁ h h1 h2)))
          let S : Finset V := insert w (insert u₁ (intHitW J))
          have hS_out : ∀ x ∈ S, x ∈ A ∧ x ∉ K := by
            intro x hx
            simp only [S, Finset.mem_insert] at hx
            rcases hx with rfl | rfl | hx
            · exact ⟨hwA, hwK⟩
            · exact step_outside_sub hstep (J.u_out 1)
            · exact (intHitW_outside hs hstep J hx).1
          have hderS := derives_deleteVerts hder hS_out
          have h₀S : Valid ⟨s₀.A \ S, deleteVerts s₀.G S, s₀.K⟩ := by
            refine ⟨h₀.1, fun v hv => (by rw [hK₀] at hv; cases hv),
              fun x y hxy => ⟨Finset.mem_sdiff.mpr ⟨(h₀.2.2.1 x y hxy.2.2).1, hxy.1⟩,
                Finset.mem_sdiff.mpr ⟨(h₀.2.2.1 x y hxy.2.2).2, hxy.2.1⟩⟩,
              fun x hx => (by rw [hK₀] at hx; cases hx)⟩
          obtain ⟨J', _⟩ := joined_restrict_surviving hs hstep J ![0, 2]
            (by intro a b h; fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h (by decide))
            ![1, 1]
            (by intro j; fin_cases j <;> exact le_sub_ite_one (by decide))
            S
            (by
              intro x hx
              simp only [S, Finset.mem_insert] at hx
              rcases hx with rfl | rfl | hx
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr ⟨1, fun j => by fin_cases j <;> decide, rfl⟩)
              · exact Or.inl hx)
          have huf : (![u₀, u₁, u₂] ∘ ![0, 2]) = ![u₀, u₂] := by
            ext j; fin_cases j <;> rfl
          rw [huf] at J'
          obtain ⟨p₂', hp₂'_path⟩ := ih |> fun _ =>
            unavoidable_11 l _ _ h₀S hK₀ hderS u₀ u₂ J'
          have hu₀_notS : u₀ ∉ S := by
            simp only [S, Finset.mem_insert, not_or]
            refine ⟨(hw_ne 0).symm, hu_ne01, fun hI =>
              (intHitW_outside hs hstep J hI).2.2 0 rfl⟩
          have hp₂'_notS := deleteVerts_walk_not_mem p₂' hu₀_notS
          refine ⟨p₁, liftWalk p₂', hp₁_path, liftWalk_isPath hp₂'_path, ?_, ?_, ?_⟩
          · intro hu₂
            rcases hp₁_mem_S u₂ hu₂ with h | h | h | h
            · exact hu_ne02 h.symm
            · exact hu_ne12 h.symm
            · exact hw_ne 2 h.symm
            · exact (intHitW_outside hs hstep J h).2.2 2 rfl
          · intro hu₁
            rw [liftWalk_support] at hu₁
            exact hp₂'_notS u₁ hu₁ (by simp [S])
          · intro v hv1 hv2
            rw [liftWalk_support] at hv2
            rcases hp₁_mem_S v hv1 with rfl | hvu1 | hvw | hvI
            · rfl
            · exact absurd (by simp [S, hvu1]) (hp₂'_notS v hv2)
            · exact absurd (by simp [S, hvw]) (hp₂'_notS v hv2)
            · exact absurd (by simp [S, hvI]) (hp₂'_notS v hv2)
        · by_cases h02 : (∃ r, J.tgt 0 r = w) ∧ (∃ r, J.tgt 2 r = w)
          · -- Case u₀, u₂ ∈ U': form p₂ = u₀—w—u₂, then (u₀, u₁) is (1,1)-joined in G - (intHitW ∪ {w, u₂})
            obtain ⟨⟨r₀, hr₀⟩, ⟨r₂, hr₂⟩⟩ := h02
            have h1_not : ¬ ∃ r, J.tgt 1 r = w := fun h1 => h01 ⟨⟨r₀, hr₀⟩, h1⟩
            let q₀ : s₀.G.Walk u₀ w := hitWPathInOrig h₀ hder hstep J hr₀
            have hq₀s : q₀.support = (J.path 0 r₀).support := hitWPathInOrig_support h₀ hder hstep J hr₀
            let q₂ : s₀.G.Walk u₂ w := hitWPathInOrig h₀ hder hstep J hr₂
            have hq₂s : q₂.support = (J.path 2 r₂).support := hitWPathInOrig_support h₀ hder hstep J hr₂
            let p₂ : s₀.G.Walk u₀ u₂ := q₀.append q₂.reverse
            have hp₂_path : p₂.IsPath := by
              refine path_append_isPath (hitWPathInOrig_isPath h₀ hder hstep J hr₀)
                (hitWPathInOrig_isPath h₀ hder hstep J hr₂).reverse ?_
              intro v hv0 hv2
              rw [mem_support_reverse_iff] at hv2
              rw [hq₀s] at hv0; rw [hq₂s] at hv2
              by_contra hvw
              by_cases hvu : v = u₀
              · rw [hvu] at hv2 hvw
                exact J.int_not_u 2 r₂ u₀ hv2 hu_ne02 (hr₂.symm ▸ hvw) 0 rfl
              · exact J.int_disj ⟨0, r₀⟩ ⟨2, r₂⟩ (by simp) v hv0 hvu (hr₀.symm ▸ hvw) hv2
            have hp₂_mem_S : ∀ v ∈ p₂.support, v = u₀ ∨ v = u₂ ∨ v = w ∨ v ∈ intHitW J := by
              intro v hv
              dsimp only [p₂] at hv
              rw [mem_support_append_iff, mem_support_reverse_iff] at hv
              rcases hv with h | h
              · by_cases h1 : v = u₀
                · exact Or.inl h1
                · by_cases h2 : v = w
                  · exact Or.inr (Or.inr (Or.inl h2))
                  · exact Or.inr (Or.inr (Or.inr (hitWPathInOrig_int_mem h₀ hder hstep J hr₀ h h1 h2)))
              · by_cases h1 : v = u₂
                · exact Or.inr (Or.inl h1)
                · by_cases h2 : v = w
                  · exact Or.inr (Or.inr (Or.inl h2))
                  · exact Or.inr (Or.inr (Or.inr (hitWPathInOrig_int_mem h₀ hder hstep J hr₂ h h1 h2)))
            let S : Finset V := insert w (insert u₂ (intHitW J))
            have hS_out : ∀ x ∈ S, x ∈ A ∧ x ∉ K := by
              intro x hx
              simp only [S, Finset.mem_insert] at hx
              rcases hx with rfl | rfl | hx
              · exact ⟨hwA, hwK⟩
              · exact step_outside_sub hstep (J.u_out 2)
              · exact (intHitW_outside hs hstep J hx).1
            have hderS := derives_deleteVerts hder hS_out
            have h₀S : Valid ⟨s₀.A \ S, deleteVerts s₀.G S, s₀.K⟩ := by
              refine ⟨h₀.1, fun v hv => (by rw [hK₀] at hv; cases hv),
                fun x y hxy => ⟨Finset.mem_sdiff.mpr ⟨(h₀.2.2.1 x y hxy.2.2).1, hxy.1⟩,
                  Finset.mem_sdiff.mpr ⟨(h₀.2.2.1 x y hxy.2.2).2, hxy.2.1⟩⟩,
                fun x hx => (by rw [hK₀] at hx; cases hx)⟩
            obtain ⟨J', _⟩ := joined_restrict_surviving hs hstep J ![0, 1]
              (by intro a b h; fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h (by decide))
              ![1, 1]
              (by
                intro j; fin_cases j
                · exact le_sub_ite_one (by decide)
                · change 1 ≤ 1 - (if ∃ r, J.tgt 1 r = w then 1 else 0); rw [if_neg h1_not])
              S
              (by
                intro x hx
                simp only [S, Finset.mem_insert] at hx
                rcases hx with rfl | rfl | hx
                · exact Or.inr (Or.inl rfl)
                · exact Or.inr (Or.inr ⟨2, fun j => by fin_cases j <;> decide, rfl⟩)
                · exact Or.inl hx)
            have huf : (![u₀, u₁, u₂] ∘ ![0, 1]) = ![u₀, u₁] := by
              ext j; fin_cases j <;> rfl
            rw [huf] at J'
            obtain ⟨p₁', hp₁'_path⟩ := unavoidable_11 l _ _ h₀S hK₀ hderS u₀ u₁ J'
            have hu₀_notS : u₀ ∉ S := by
              simp only [S, Finset.mem_insert, not_or]
              refine ⟨(hw_ne 0).symm, hu_ne02, fun hI =>
                (intHitW_outside hs hstep J hI).2.2 0 rfl⟩
            have hp₁'_notS := deleteVerts_walk_not_mem p₁' hu₀_notS
            refine ⟨liftWalk p₁', p₂, liftWalk_isPath hp₁'_path, hp₂_path, ?_, ?_, ?_⟩
            · intro hu₂
              rw [liftWalk_support] at hu₂
              exact hp₁'_notS u₂ hu₂ (by simp [S])
            · intro hu₁
              rcases hp₂_mem_S u₁ hu₁ with h | h | h | h
              · exact hu_ne01 h.symm
              · exact hu_ne12 h
              · exact hw_ne 1 h.symm
              · exact (intHitW_outside hs hstep J h).2.2 1 rfl
            · intro v hv1 hv2
              rw [liftWalk_support] at hv1
              rcases hp₂_mem_S v hv2 with rfl | hvu2 | hvw | hvI
              · rfl
              · exact absurd (by simp [S, hvu2]) (hp₁'_notS v hv1)
              · exact absurd (by simp [S, hvw]) (hp₁'_notS v hv1)
              · exact absurd (by simp [S, hvI]) (hp₁'_notS v hv1)
          · by_cases h12 : (∃ r, J.tgt 1 r = w) ∧ (∃ r, J.tgt 2 r = w)
            · -- Case U' = {u₁, u₂}, u₀ ∉ U': (u₀, u₂, w) is (2, 1, 2)-joined in G - (intHitW ∪ {u₁})
              obtain ⟨⟨r₁, hr₁⟩, ⟨r₂, hr₂⟩⟩ := h12
              have h0_not : ¬ ∃ r, J.tgt 0 r = w := fun h0 => h01 ⟨h0, ⟨r₁, hr₁⟩⟩
              let S : Finset V := insert u₁ (intHitW J)
              have hS_out : ∀ x ∈ S, x ∈ A ∧ x ∉ K := by
                intro x hx
                simp only [S, Finset.mem_insert] at hx
                rcases hx with rfl | hx
                · exact step_outside_sub hstep (J.u_out 1)
                · exact (intHitW_outside hs hstep J hx).1
              have hderS := derives_deleteVerts hder hS_out
              have h₀S : Valid ⟨s₀.A \ S, deleteVerts s₀.G S, s₀.K⟩ := by
                refine ⟨h₀.1, fun v hv => (by rw [hK₀] at hv; cases hv),
                  fun x y hxy => ⟨Finset.mem_sdiff.mpr ⟨(h₀.2.2.1 x y hxy.2.2).1, hxy.1⟩,
                    Finset.mem_sdiff.mpr ⟨(h₀.2.2.1 x y hxy.2.2).2, hxy.2.1⟩⟩,
                  fun x hx => (by rw [hK₀] at hx; cases hx)⟩
              obtain ⟨J_sub, hw_not_supp⟩ := joined_restrict_surviving hs hstep J ![0, 2]
                (by intro a b h; fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h (by decide))
                ![2, 1]
                (by
                  intro j; fin_cases j
                  · change 2 ≤ 2 - (if ∃ r, J.tgt 0 r = w then 1 else 0); rw [if_neg h0_not]
                  · exact le_sub_ite_one (by decide))
                S
                (by
                  intro x hx
                  simp only [S, Finset.mem_insert] at hx
                  rcases hx with rfl | hx
                  · exact Or.inr (Or.inr ⟨1, fun j => by fin_cases j <;> decide, rfl⟩)
                  · exact Or.inl hx)
              have hsS : Valid ⟨A \ S, deleteVerts G S, K⟩ := derives_valid h₀S hderS
              have hK_ge2 : 2 ≤ K.length := joined_length_ge hsS J_sub 0
              have hw_notS : w ∉ S := by
                simp only [S, Finset.mem_insert, not_or]
                exact ⟨hw_ne 1, fun hI => (intHitW_outside hs hstep J hI).2.1 rfl⟩
              have hK_notS : ∀ v ∈ K, v ∉ S := by
                intro v hv hvS
                simp only [S, Finset.mem_insert] at hvS
                rcases hvS with rfl | hI
                · exact (J.u_out 1).2 (List.mem_cons_of_mem w hv)
                · exact (intHitW_outside hs hstep J hI).1.2 hv
              obtain ⟨J_hub⟩ := joined_append_hub hsS J_sub
                (Finset.mem_sdiff.mpr ⟨hwA, hw_notS⟩) hwK
                (fun i => by fin_cases i; exact hw_ne 0; exact hw_ne 2)
                hw_not_supp
                (fun v hv => ⟨hw_notS, hK_notS v hv, hadj v hv⟩)
                2 hK_ge2
              have huf : Fin.snoc (![u₀, u₁, u₂] ∘ ![0, 2]) w = ![u₀, u₂, w] := by
                ext j; fin_cases j <;> rfl
              have hnf : Fin.snoc ![2, 1] 2 = ![2, 1, 2] := by
                ext j; fin_cases j <;> rfl
              rw [huf, hnf] at J_hub
              obtain ⟨p₂', pw', hp₂'_path, hpw'_path, hw_not_p₂, hu₂_not_pw, hdisj'⟩ :=
                ih _ _ h₀S hK₀ hderS u₀ u₂ w J_hub
              have hu₀_notS : u₀ ∉ S := by
                simp only [S, Finset.mem_insert, not_or]
                exact ⟨hu_ne01, fun hI => (intHitW_outside hs hstep J hI).2.2 0 rfl⟩
              have hp₂'_notS := deleteVerts_walk_not_mem p₂' hu₀_notS
              have hpw'_notS := deleteVerts_walk_not_mem pw' hu₀_notS
              let q₁ : s₀.G.Walk u₁ w := hitWPathInOrig h₀ hder hstep J hr₁
              have hq₁s : q₁.support = (J.path 1 r₁).support := hitWPathInOrig_support h₀ hder hstep J hr₁
              let p₁ : s₀.G.Walk u₀ u₁ := (liftWalk pw').append q₁.reverse
              have hp₁_path : p₁.IsPath := by
                refine path_append_isPath (liftWalk_isPath hpw'_path)
                  (hitWPathInOrig_isPath h₀ hder hstep J hr₁).reverse ?_
                intro v hv1 hv2
                rw [liftWalk_support] at hv1
                rw [mem_support_reverse_iff] at hv2
                by_contra hvw
                by_cases hvu : v = u₁
                · exact hpw'_notS u₁ (hvu ▸ hv1) (by simp [S])
                · have hI := hitWPathInOrig_int_mem h₀ hder hstep J hr₁ hv2 hvu hvw
                  exact hpw'_notS v hv1 (by simp [S, hI])
              refine ⟨p₁, liftWalk p₂', hp₁_path, liftWalk_isPath hp₂'_path, ?_, ?_, ?_⟩
              · intro hu₂
                dsimp only [p₁] at hu₂
                rw [mem_support_append_iff, liftWalk_support, mem_support_reverse_iff] at hu₂
                rcases hu₂ with h | h
                · exact hu₂_not_pw h
                · have hI := hitWPathInOrig_int_mem h₀ hder hstep J hr₁ h hu_ne12.symm (hw_ne 2).symm
                  exact (intHitW_outside hs hstep J hI).2.2 2 rfl
              · intro hu₁
                rw [liftWalk_support] at hu₁
                exact hp₂'_notS u₁ hu₁ (by simp [S])
              · intro v hv1 hv2
                rw [liftWalk_support] at hv2
                dsimp only [p₁] at hv1
                rw [mem_support_append_iff, liftWalk_support, mem_support_reverse_iff] at hv1
                rcases hv1 with hpw | hq
                · exact hdisj' v hv2 hpw
                · by_cases hvu : v = u₁
                  · exact absurd (by simp [S]) (hp₂'_notS u₁ (hvu ▸ hv2))
                  · by_cases hvw : v = w
                    · exact absurd (hvw ▸ hv2) hw_not_p₂
                    · have hI := hitWPathInOrig_int_mem h₀ hder hstep J hr₁ hq hvu hvw
                      exact absurd (by simp [S, hI]) (hp₂'_notS v hv2)
            · -- At most one terminal hits w: use Lemma joinone!
              have hle1 : ∀ i₁ r₁ i₂ r₂, J.tgt i₁ r₁ = w → J.tgt i₂ r₂ = w → i₁ = i₂ := by
                intro i₁ r₁ i₂ r₂ h1 h2
                fin_cases i₁ <;> fin_cases i₂
                · rfl
                · exact absurd ⟨⟨r₁, h1⟩, ⟨r₂, h2⟩⟩ h01
                · exact absurd ⟨⟨r₁, h1⟩, ⟨r₂, h2⟩⟩ h02
                · exact absurd ⟨⟨r₂, h2⟩, ⟨r₁, h1⟩⟩ h01
                · rfl
                · exact absurd ⟨⟨r₁, h1⟩, ⟨r₂, h2⟩⟩ h12
                · exact absurd ⟨⟨r₂, h2⟩, ⟨r₁, h1⟩⟩ h02
                · exact absurd ⟨⟨r₂, h2⟩, ⟨r₁, h1⟩⟩ h12
                · rfl
              have hnomax : ∀ i : Fin 3, ∃ j : Fin 3, j ≠ i ∧ (![2, 1, 2] i) ≤ (![2, 1, 2] j) := by
                intro i; fin_cases i
                · exact ⟨2, by decide, le_rfl⟩
                · exact ⟨0, by decide, by decide⟩
                · exact ⟨0, by decide, le_rfl⟩
              obtain ⟨J'⟩ := joined_of_step_add_le_one hs hstep hnomax J hle1
              exact ih s₀ _ h₀ hK₀ hder u₀ u₁ u₂ J'

omit [Fintype V] in
lemma valid_deleteVerts_empty {s₀ : State V} (h₀ : Valid s₀) (hK₀ : s₀.K = []) (S : Finset V) :
    Valid ⟨s₀.A \ S, deleteVerts s₀.G S, s₀.K⟩ :=
  ⟨h₀.1, fun v hv => (by rw [hK₀] at hv; cases hv),
    fun x y hxy => ⟨Finset.mem_sdiff.mpr ⟨(h₀.2.2.1 x y hxy.2.2).1, hxy.1⟩,
      Finset.mem_sdiff.mpr ⟨(h₀.2.2.1 x y hxy.2.2).2, hxy.2.1⟩⟩,
    fun x hx => (by rw [hK₀] at hx; cases hx)⟩

/-- Star3 predicate: a vertex `b ∉ {u₀, u₁, u₂}` with 3 internally disjoint paths to `u₀, u₁, u₂`. -/
def HasStar3 (G : SimpleGraph V) (u₀ u₁ u₂ : V) : Prop :=
  ∃ (b : V) (p₀ : G.Walk b u₀) (p₁ : G.Walk b u₁) (p₂ : G.Walk b u₂),
    b ≠ u₀ ∧ b ≠ u₁ ∧ b ≠ u₂ ∧
    p₀.IsPath ∧ p₁.IsPath ∧ p₂.IsPath ∧
    u₁ ∉ p₀.support ∧ u₂ ∉ p₀.support ∧
    u₀ ∉ p₁.support ∧ u₂ ∉ p₁.support ∧
    u₀ ∉ p₂.support ∧ u₁ ∉ p₂.support ∧
    (∀ v, v ∈ p₀.support → v ∈ p₁.support → v = b) ∧
    (∀ v, v ∈ p₀.support → v ∈ p₂.support → v = b) ∧
    (∀ v, v ∈ p₁.support → v ∈ p₂.support → v = b)

omit [Fintype V] [DecidableEq V] in
lemma hasStar3_swap01 {G : SimpleGraph V} {u₀ u₁ u₂ : V}
    (h : HasStar3 G u₀ u₁ u₂) : HasStar3 G u₁ u₀ u₂ := by
  obtain ⟨b, p₀, p₁, p₂, hb0, hb1, hb2, hp0, hp1, hp2, h01, h02, h10, h12, h20, h21, d01, d02, d12⟩ := h
  exact ⟨b, p₁, p₀, p₂, hb1, hb0, hb2, hp1, hp0, hp2, h10, h12, h01, h02, h21, h20,
    fun v h1 h0 => d01 v h0 h1, d12, d02⟩

omit [Fintype V] [DecidableEq V] in
lemma hasStar3_swap12 {G : SimpleGraph V} {u₀ u₁ u₂ : V}
    (h : HasStar3 G u₀ u₁ u₂) : HasStar3 G u₀ u₂ u₁ := by
  obtain ⟨b, p₀, p₁, p₂, hb0, hb1, hb2, hp0, hp1, hp2, h01, h02, h10, h12, h20, h21, d01, d02, d12⟩ := h
  exact ⟨b, p₀, p₂, p₁, hb0, hb2, hb1, hp0, hp2, hp1, h02, h01, h20, h21, h10, h12,
    d02, d01, fun v h2 h1 => d12 v h1 h2⟩

/-- Permute the 3 terminals of a `Joined` witness (transparent `def`). -/
def joinedPerm3 {s : State V} {u : Fin 3 → V} {n : Fin 3 → ℕ}
    (J : Joined s u n) (e : Fin 3 ≃ Fin 3) :
    Joined s (u ∘ e) (n ∘ e) where
  u_inj := J.u_inj.comp e.injective
  u_out i := J.u_out (e i)
  tgt i r := J.tgt (e i) r
  tgt_mem i r := J.tgt_mem (e i) r
  tgt_inj i := J.tgt_inj (e i)
  path i r := J.path (e i) r
  isPath i r := J.isPath (e i) r
  int_not_K i r v hv hvu hvt := J.int_not_K (e i) r v hv hvu hvt
  int_not_u i r v hv hvu hvt j := J.int_not_u (e i) r v hv hvu hvt (e j)
  int_disj a b hab v hv hvu hvt hvb := by
    have hne : (⟨e a.1, a.2⟩ : (i : Fin 3) × Fin (n i)) ≠ ⟨e b.1, b.2⟩ := by
      intro heq
      have h1 : a.1 = b.1 := e.injective (congrArg Sigma.fst heq)
      rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
      simp only at h1
      subst h1
      have h2 : a2 = b2 := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
      subst h2
      exact hab rfl
    exact J.int_disj _ _ hne v hv hvu hvt hvb

omit [Fintype V] [DecidableEq V] in
lemma joined_cast_tgt_exists {s : State V} {t : ℕ} {u u' : Fin t → V} {n n' : Fin t → ℕ}
    (hu : u = u') (hn : n = n') (J : Joined s u n) (i : Fin t) (w : V) :
    (∃ r, (hu ▸ hn ▸ J : Joined s u' n').tgt i r = w) ↔ (∃ r, J.tgt i r = w) := by
  subst hu; subst hn; rfl

/-- Build a `Fin 5 ↪ V` from 5 pairwise distinct vertices without `simp_all`. -/
def mkEmb5 (v₀ v₁ v₂ v₃ v₄ : V)
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃) (h04 : v₀ ≠ v₄)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄)
    (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄) (h34 : v₃ ≠ v₄) : Fin 5 ↪ V :=
  ⟨![v₀, v₁, v₂, v₃, v₄], by
    intro x y hxy
    fin_cases x <;> fin_cases y
    all_goals first
      | rfl
      | exact absurd hxy h01 | exact absurd hxy h01.symm
      | exact absurd hxy h02 | exact absurd hxy h02.symm
      | exact absurd hxy h03 | exact absurd hxy h03.symm
      | exact absurd hxy h04 | exact absurd hxy h04.symm
      | exact absurd hxy h12 | exact absurd hxy h12.symm
      | exact absurd hxy h13 | exact absurd hxy h13.symm
      | exact absurd hxy h14 | exact absurd hxy h14.symm
      | exact absurd hxy h23 | exact absurd hxy h23.symm
      | exact absurd hxy h24 | exact absurd hxy h24.symm
      | exact absurd hxy h34 | exact absurd hxy h34.symm⟩

lemma fin5_tri_lt {x y : Fin 5} (hlt : x < y) (htri : x.val < 3 ∧ y.val < 3) :
    (x = 0 ∧ y = 1) ∨ (x = 0 ∧ y = 2) ∨ (x = 1 ∧ y = 2) := by
  fin_cases x <;> fin_cases y <;> simp_all

lemma fin5_C22B_lt {x y : Fin 5} (hlt : x < y)
    (hadj : ((⊤ : SimpleGraph (Fin 5)).deleteEdges {s(0, 1), s(0, 2), s(1, 2), s(1, 4)}).Adj x y) :
    (x = 0 ∧ y = 3) ∨ (x = 0 ∧ y = 4) ∨ (x = 1 ∧ y = 3) ∨
    (x = 2 ∧ y = 3) ∨ (x = 2 ∧ y = 4) ∨ (x = 3 ∧ y = 4) := by
  fin_cases x <;> fin_cases y <;> simp_all

lemma fin5_K23_lt {x y : Fin 5} (hlt : x < y)
    (hadj : ((⊤ : SimpleGraph (Fin 5)).deleteEdges {s(0, 1), s(0, 2), s(1, 2), s(3, 4)}).Adj x y) :
    (x = 0 ∧ y = 3) ∨ (x = 0 ∧ y = 4) ∨ (x = 1 ∧ y = 3) ∨
    (x = 1 ∧ y = 4) ∨ (x = 2 ∧ y = 3) ∨ (x = 2 ∧ y = 4) := by
  fin_cases x <;> fin_cases y <;> simp_all

omit [Fintype V] [DecidableEq V] in
lemma hle1_of_not_two_3 {A : Finset V} {G : SimpleGraph V} {K : List V} {w : V}
    {u : Fin 3 → V} {n : Fin 3 → ℕ} (J : Joined ⟨A, G, w :: K⟩ u n)
    (h01 : ¬ ((∃ r, J.tgt 0 r = w) ∧ (∃ r, J.tgt 1 r = w)))
    (h02 : ¬ ((∃ r, J.tgt 0 r = w) ∧ (∃ r, J.tgt 2 r = w)))
    (h12 : ¬ ((∃ r, J.tgt 1 r = w) ∧ (∃ r, J.tgt 2 r = w))) :
    ∀ i₁ r₁ i₂ r₂, J.tgt i₁ r₁ = w → J.tgt i₂ r₂ = w → i₁ = i₂ := by
  intro i₁ r₁ i₂ r₂ ha hb
  match i₁, i₂ with
  | ⟨0, _⟩, ⟨0, _⟩ => rfl
  | ⟨0, _⟩, ⟨1, _⟩ => exact absurd ⟨⟨r₁, ha⟩, ⟨r₂, hb⟩⟩ h01
  | ⟨0, _⟩, ⟨2, _⟩ => exact absurd ⟨⟨r₁, ha⟩, ⟨r₂, hb⟩⟩ h02
  | ⟨1, _⟩, ⟨0, _⟩ => exact absurd ⟨⟨r₂, hb⟩, ⟨r₁, ha⟩⟩ h01
  | ⟨1, _⟩, ⟨1, _⟩ => rfl
  | ⟨1, _⟩, ⟨2, _⟩ => exact absurd ⟨⟨r₁, ha⟩, ⟨r₂, hb⟩⟩ h12
  | ⟨2, _⟩, ⟨0, _⟩ => exact absurd ⟨⟨r₂, hb⟩, ⟨r₁, ha⟩⟩ h02
  | ⟨2, _⟩, ⟨1, _⟩ => exact absurd ⟨⟨r₂, hb⟩, ⟨r₁, ha⟩⟩ h12
  | ⟨2, _⟩, ⟨2, _⟩ => rfl

omit [Fintype V] in
/-- Config 3 (`C_2(1)`): `(1, 1, 1)`-joined implies `HasStar3 s₀.G u₀ u₁ u₂`. -/
lemma unavoidable_111 :
    ∀ (l : ℕ) (s₀ s : State V), Valid s₀ → s₀.K = [] → Derives l s₀ s →
      ∀ (u₀ u₁ u₂ : V), Joined s ![u₀, u₁, u₂] ![1, 1, 1] →
        HasStar3 s₀.G u₀ u₁ u₂ := by
  intro l
  induction l with
  | zero =>
    intro s₀ s _ hK₀ hder u₀ u₁ u₂ J
    cases hder
    have hmem := J.tgt_mem 0 ⟨0, by decide⟩
    rw [hK₀] at hmem; cases hmem
  | succ l ih =>
    intro s₀ s' h₀ hK₀ hder u₀ u₁ u₂ J
    cases hder with
    | snoc hder hstep =>
      cases hstep with
      | del A G v₁ K' hno =>
        obtain ⟨J'⟩ := joined_of_step_del (derives_valid h₀ hder) (Step.del A G v₁ K' hno) J
        exact ih s₀ _ h₀ hK₀ hder u₀ u₁ u₂ J'
      | add A G K w hwA hwK hadj =>
        have hstep := Step.add A G K w hwA hwK hadj
        have hs := derives_valid h₀ hder
        -- Helper for the case U' = {0, 1} (and 2 ∉ U')
        have hpair01 : ∀ (a₀ a₁ a₂ : V) (J3 : Joined ⟨A, G, w :: K⟩ ![a₀, a₁, a₂] ![1, 1, 1]),
            (∃ r, J3.tgt 0 r = w) → (∃ r, J3.tgt 1 r = w) → (¬ ∃ r, J3.tgt 2 r = w) →
            HasStar3 s₀.G a₀ a₁ a₂ := by
          intro a₀ a₁ a₂ J3 ⟨r₀, hr₀⟩ ⟨r₁, hr₁⟩ h2_not
          have ha01 : a₀ ≠ a₁ := J3.u_inj.ne (by decide : (0 : Fin 3) ≠ 1)
          have ha02 : a₀ ≠ a₂ := J3.u_inj.ne (by decide : (0 : Fin 3) ≠ 2)
          have ha12 : a₁ ≠ a₂ := J3.u_inj.ne (by decide : (1 : Fin 3) ≠ 2)
          have hw_ne : ∀ i : Fin 3, w ≠ ![a₀, a₁, a₂] i := fun i h =>
            (J3.u_out i).2 (h ▸ List.mem_cons_self)
          let S : Finset V := insert a₀ (insert a₁ (intHitW J3))
          have hS_out : ∀ x ∈ S, x ∈ A ∧ x ∉ K := by
            intro x hx
            simp only [S, Finset.mem_insert] at hx
            rcases hx with rfl | rfl | hx
            · exact step_outside_sub hstep (J3.u_out 0)
            · exact step_outside_sub hstep (J3.u_out 1)
            · exact (intHitW_outside hs hstep J3 hx).1
          have hderS := derives_deleteVerts hder hS_out
          have h₀S := valid_deleteVerts_empty h₀ hK₀ S
          obtain ⟨J_sub, hw_not_supp⟩ := joined_restrict_surviving hs hstep J3 ![2]
            (by intro a b _; exact Subsingleton.elim a b)
            ![1]
            (by intro j; fin_cases j; change 1 ≤ 1 - (if ∃ r, J3.tgt 2 r = w then 1 else 0); rw [if_neg h2_not])
            S
            (by
              intro x hx
              simp only [S, Finset.mem_insert] at hx
              rcases hx with rfl | rfl | hx
              · exact Or.inr (Or.inr ⟨0, fun j => by fin_cases j; decide, rfl⟩)
              · exact Or.inr (Or.inr ⟨1, fun j => by fin_cases j; decide, rfl⟩)
              · exact Or.inl hx)
          have hsS : Valid ⟨A \ S, deleteVerts G S, K⟩ := derives_valid h₀S hderS
          have hK_ge1 : 1 ≤ K.length := joined_length_ge hsS J_sub 0
          have hw_notS : w ∉ S := by
            simp only [S, Finset.mem_insert, not_or]
            exact ⟨hw_ne 0, hw_ne 1, fun hI => (intHitW_outside hs hstep J3 hI).2.1 rfl⟩
          have hK_notS : ∀ v ∈ K, v ∉ S := by
            intro v hv hvS
            simp only [S, Finset.mem_insert] at hvS
            rcases hvS with rfl | rfl | hI
            · exact (J3.u_out 0).2 (List.mem_cons_of_mem w hv)
            · exact (J3.u_out 1).2 (List.mem_cons_of_mem w hv)
            · exact (intHitW_outside hs hstep J3 hI).1.2 hv
          obtain ⟨J_hub⟩ := joined_append_hub hsS J_sub
            (Finset.mem_sdiff.mpr ⟨hwA, hw_notS⟩) hwK
            (fun i => by fin_cases i; exact hw_ne 2)
            hw_not_supp
            (fun v hv => ⟨hw_notS, hK_notS v hv, hadj v hv⟩)
            1 hK_ge1
          have huf : Fin.snoc (![a₀, a₁, a₂] ∘ ![2]) w = ![a₂, w] := by
            ext j; fin_cases j <;> rfl
          have hnf : Fin.snoc ![1] 1 = ![1, 1] := by
            ext j; fin_cases j <;> rfl
          rw [huf, hnf] at J_hub
          obtain ⟨p₂', hp₂'_path⟩ := unavoidable_11 l _ _ h₀S hK₀ hderS a₂ w J_hub
          have ha₂_notS : a₂ ∉ S := by
            simp only [S, Finset.mem_insert, not_or]
            exact ⟨ha02.symm, ha12.symm, fun hI => (intHitW_outside hs hstep J3 hI).2.2 2 rfl⟩
          have hp₂'_notS := deleteVerts_walk_not_mem p₂' ha₂_notS
          let q₀ : s₀.G.Walk a₀ w := hitWPathInOrig h₀ hder hstep J3 hr₀
          have hq₀s : q₀.support = (J3.path 0 r₀).support := hitWPathInOrig_support h₀ hder hstep J3 hr₀
          let q₁ : s₀.G.Walk a₁ w := hitWPathInOrig h₀ hder hstep J3 hr₁
          have hq₁s : q₁.support = (J3.path 1 r₁).support := hitWPathInOrig_support h₀ hder hstep J3 hr₁
          refine ⟨w, q₀.reverse, q₁.reverse, (liftWalk p₂').reverse,
            hw_ne 0, hw_ne 1, hw_ne 2,
            (hitWPathInOrig_isPath h₀ hder hstep J3 hr₀).reverse,
            (hitWPathInOrig_isPath h₀ hder hstep J3 hr₁).reverse,
            (liftWalk_isPath hp₂'_path).reverse,
            ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro h; rw [mem_support_reverse_iff] at h
            have hI := hitWPathInOrig_int_mem h₀ hder hstep J3 hr₀ h ha01.symm (hw_ne 1).symm
            exact (intHitW_outside hs hstep J3 hI).2.2 1 rfl
          · intro h; rw [mem_support_reverse_iff] at h
            have hI := hitWPathInOrig_int_mem h₀ hder hstep J3 hr₀ h ha02.symm (hw_ne 2).symm
            exact (intHitW_outside hs hstep J3 hI).2.2 2 rfl
          · intro h; rw [mem_support_reverse_iff] at h
            have hI := hitWPathInOrig_int_mem h₀ hder hstep J3 hr₁ h ha01 (hw_ne 0).symm
            exact (intHitW_outside hs hstep J3 hI).2.2 0 rfl
          · intro h; rw [mem_support_reverse_iff] at h
            have hI := hitWPathInOrig_int_mem h₀ hder hstep J3 hr₁ h ha12.symm (hw_ne 2).symm
            exact (intHitW_outside hs hstep J3 hI).2.2 2 rfl
          · intro h; rw [mem_support_reverse_iff, liftWalk_support] at h
            exact hp₂'_notS a₀ h (by simp [S])
          · intro h; rw [mem_support_reverse_iff, liftWalk_support] at h
            exact hp₂'_notS a₁ h (by simp [S])
          · intro v hv0 hv1
            rw [mem_support_reverse_iff, hq₀s] at hv0; rw [mem_support_reverse_iff, hq₁s] at hv1
            by_contra hvw
            by_cases hvu : v = a₀
            · rw [hvu] at hv1 hvw; exact J3.int_not_u 1 r₁ a₀ hv1 ha01 (hr₁.symm ▸ hvw) 0 rfl
            · exact J3.int_disj ⟨0, r₀⟩ ⟨1, r₁⟩ (by simp) v hv0 hvu (hr₀.symm ▸ hvw) hv1
          · intro v hv0 hv2
            rw [mem_support_reverse_iff] at hv0 hv2
            rw [liftWalk_support] at hv2
            by_contra hvw
            by_cases hvu : v = a₀
            · exact hp₂'_notS a₀ (hvu ▸ hv2) (by simp [S])
            · exact hp₂'_notS v hv2 (by simp [S, hitWPathInOrig_int_mem h₀ hder hstep J3 hr₀ hv0 hvu hvw])
          · intro v hv1 hv2
            rw [mem_support_reverse_iff] at hv1 hv2
            rw [liftWalk_support] at hv2
            by_contra hvw
            by_cases hvu : v = a₁
            · exact hp₂'_notS a₁ (hvu ▸ hv2) (by simp [S])
            · exact hp₂'_notS v hv2 (by simp [S, hitWPathInOrig_int_mem h₀ hder hstep J3 hr₁ hv1 hvu hvw])
        by_cases h0 : ∃ r, J.tgt 0 r = w <;>
        by_cases h1 : ∃ r, J.tgt 1 r = w <;>
        by_cases h2 : ∃ r, J.tgt 2 r = w
        · -- All 3 hit w!
          obtain ⟨r₀, hr₀⟩ := h0; obtain ⟨r₁, hr₁⟩ := h1; obtain ⟨r₂, hr₂⟩ := h2
          have hu01 : u₀ ≠ u₁ := J.u_inj.ne (by decide : (0 : Fin 3) ≠ 1)
          have hu02 : u₀ ≠ u₂ := J.u_inj.ne (by decide : (0 : Fin 3) ≠ 2)
          have hu12 : u₁ ≠ u₂ := J.u_inj.ne (by decide : (1 : Fin 3) ≠ 2)
          have hw_ne : ∀ i : Fin 3, w ≠ ![u₀, u₁, u₂] i := fun i h =>
            (J.u_out i).2 (h ▸ List.mem_cons_self)
          let q₀ : s₀.G.Walk u₀ w := hitWPathInOrig h₀ hder hstep J hr₀
          have hq₀s : q₀.support = (J.path 0 r₀).support := hitWPathInOrig_support h₀ hder hstep J hr₀
          let q₁ : s₀.G.Walk u₁ w := hitWPathInOrig h₀ hder hstep J hr₁
          have hq₁s : q₁.support = (J.path 1 r₁).support := hitWPathInOrig_support h₀ hder hstep J hr₁
          let q₂ : s₀.G.Walk u₂ w := hitWPathInOrig h₀ hder hstep J hr₂
          have hq₂s : q₂.support = (J.path 2 r₂).support := hitWPathInOrig_support h₀ hder hstep J hr₂
          refine ⟨w, q₀.reverse, q₁.reverse, q₂.reverse,
            hw_ne 0, hw_ne 1, hw_ne 2,
            (hitWPathInOrig_isPath h₀ hder hstep J hr₀).reverse,
            (hitWPathInOrig_isPath h₀ hder hstep J hr₁).reverse,
            (hitWPathInOrig_isPath h₀ hder hstep J hr₂).reverse,
            ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro h; rw [mem_support_reverse_iff] at h
            exact (intHitW_outside hs hstep J (hitWPathInOrig_int_mem h₀ hder hstep J hr₀ h hu01.symm (hw_ne 1).symm)).2.2 1 rfl
          · intro h; rw [mem_support_reverse_iff] at h
            exact (intHitW_outside hs hstep J (hitWPathInOrig_int_mem h₀ hder hstep J hr₀ h hu02.symm (hw_ne 2).symm)).2.2 2 rfl
          · intro h; rw [mem_support_reverse_iff] at h
            exact (intHitW_outside hs hstep J (hitWPathInOrig_int_mem h₀ hder hstep J hr₁ h hu01 (hw_ne 0).symm)).2.2 0 rfl
          · intro h; rw [mem_support_reverse_iff] at h
            exact (intHitW_outside hs hstep J (hitWPathInOrig_int_mem h₀ hder hstep J hr₁ h hu12.symm (hw_ne 2).symm)).2.2 2 rfl
          · intro h; rw [mem_support_reverse_iff] at h
            exact (intHitW_outside hs hstep J (hitWPathInOrig_int_mem h₀ hder hstep J hr₂ h hu02 (hw_ne 0).symm)).2.2 0 rfl
          · intro h; rw [mem_support_reverse_iff] at h
            exact (intHitW_outside hs hstep J (hitWPathInOrig_int_mem h₀ hder hstep J hr₂ h hu12 (hw_ne 1).symm)).2.2 1 rfl
          · intro v hv0 hv1; rw [mem_support_reverse_iff, hq₀s] at hv0; rw [mem_support_reverse_iff, hq₁s] at hv1
            by_contra hvw
            by_cases hvu : v = u₀
            · rw [hvu] at hv1 hvw; exact J.int_not_u 1 r₁ u₀ hv1 hu01 (hr₁.symm ▸ hvw) 0 rfl
            · exact J.int_disj ⟨0, r₀⟩ ⟨1, r₁⟩ (by simp) v hv0 hvu (hr₀.symm ▸ hvw) hv1
          · intro v hv0 hv2; rw [mem_support_reverse_iff, hq₀s] at hv0; rw [mem_support_reverse_iff, hq₂s] at hv2
            by_contra hvw
            by_cases hvu : v = u₀
            · rw [hvu] at hv2 hvw; exact J.int_not_u 2 r₂ u₀ hv2 hu02 (hr₂.symm ▸ hvw) 0 rfl
            · exact J.int_disj ⟨0, r₀⟩ ⟨2, r₂⟩ (by simp) v hv0 hvu (hr₀.symm ▸ hvw) hv2
          · intro v hv1 hv2; rw [mem_support_reverse_iff, hq₁s] at hv1; rw [mem_support_reverse_iff, hq₂s] at hv2
            by_contra hvw
            by_cases hvu : v = u₁
            · rw [hvu] at hv2 hvw; exact J.int_not_u 2 r₂ u₁ hv2 hu12 (hr₂.symm ▸ hvw) 1 rfl
            · exact J.int_disj ⟨1, r₁⟩ ⟨2, r₂⟩ (by simp) v hv1 hvu (hr₁.symm ▸ hvw) hv2
        · -- {0, 1} hit w
          exact hpair01 u₀ u₁ u₂ J h0 h1 h2
        · -- {0, 2} hit w: swap 1 and 2
          let Jp := joinedPerm3 J (Equiv.swap (1 : Fin 3) 2)
          have huf : (![u₀, u₁, u₂] ∘ Equiv.swap (1 : Fin 3) 2) = ![u₀, u₂, u₁] := by
            ext j; fin_cases j <;> rfl
          have hnf : (![1, 1, 1] ∘ Equiv.swap (1 : Fin 3) 2) = ![1, 1, 1] := by
            ext j; fin_cases j <;> rfl
          let Jp' : Joined ⟨A, G, w :: K⟩ ![u₀, u₂, u₁] ![1, 1, 1] := huf ▸ hnf ▸ Jp
          have h0' : ∃ r, Jp'.tgt 0 r = w := (joined_cast_tgt_exists huf hnf Jp 0 w).mpr h0
          have h1' : ∃ r, Jp'.tgt 1 r = w := (joined_cast_tgt_exists huf hnf Jp 1 w).mpr h2
          have h2' : ¬ ∃ r, Jp'.tgt 2 r = w := fun h => h1 ((joined_cast_tgt_exists huf hnf Jp 2 w).mp h)
          exact hasStar3_swap12 (hpair01 u₀ u₂ u₁ Jp' h0' h1' h2')
        · -- Only 0 hits w
          have hle1 := hle1_of_not_two_3 J (fun h => h1 h.2) (fun h => h2 h.2) (fun h => h1 h.1)
          obtain ⟨J'⟩ := joined_of_step_add_le_one hs hstep
            (fun i => by fin_cases i; exact ⟨1, by decide, le_rfl⟩; exact ⟨0, by decide, le_rfl⟩; exact ⟨0, by decide, le_rfl⟩)
            J hle1
          exact ih s₀ _ h₀ hK₀ hder u₀ u₁ u₂ J'
        · -- {1, 2} hit w: permute (1, 2, 0) via swap 0 2 then swap 0 1
          let e : Fin 3 ≃ Fin 3 := (Equiv.swap (1 : Fin 3) 2).trans (Equiv.swap 0 1)
          let Jp := joinedPerm3 J e
          have huf : (![u₀, u₁, u₂] ∘ e) = ![u₁, u₂, u₀] := by
            ext j; fin_cases j <;> rfl
          have hnf : (![1, 1, 1] ∘ e) = ![1, 1, 1] := by
            ext j; fin_cases j <;> rfl
          let Jp' : Joined ⟨A, G, w :: K⟩ ![u₁, u₂, u₀] ![1, 1, 1] := huf ▸ hnf ▸ Jp
          have h0' : ∃ r, Jp'.tgt 0 r = w := (joined_cast_tgt_exists huf hnf Jp 0 w).mpr h1
          have h1' : ∃ r, Jp'.tgt 1 r = w := (joined_cast_tgt_exists huf hnf Jp 1 w).mpr h2
          have h2' : ¬ ∃ r, Jp'.tgt 2 r = w := fun h => h0 ((joined_cast_tgt_exists huf hnf Jp 2 w).mp h)
          exact hasStar3_swap01 (hasStar3_swap12 (hpair01 u₁ u₂ u₀ Jp' h0' h1' h2'))
        · -- Only 1 hits w
          have hle1 := hle1_of_not_two_3 J (fun h => h0 h.1) (fun h => h0 h.1) (fun h => h2 h.2)
          obtain ⟨J'⟩ := joined_of_step_add_le_one hs hstep
            (fun i => by fin_cases i; exact ⟨1, by decide, le_rfl⟩; exact ⟨0, by decide, le_rfl⟩; exact ⟨0, by decide, le_rfl⟩)
            J hle1
          exact ih s₀ _ h₀ hK₀ hder u₀ u₁ u₂ J'
        · -- Only 2 hits w
          have hle1 := hle1_of_not_two_3 J (fun h => h0 h.1) (fun h => h0 h.1) (fun h => h1 h.1)
          obtain ⟨J'⟩ := joined_of_step_add_le_one hs hstep
            (fun i => by fin_cases i; exact ⟨1, by decide, le_rfl⟩; exact ⟨0, by decide, le_rfl⟩; exact ⟨0, by decide, le_rfl⟩)
            J hle1
          exact ih s₀ _ h₀ hK₀ hder u₀ u₁ u₂ J'
        · -- None hits w
          have hle1 := hle1_of_not_two_3 J (fun h => h0 h.1) (fun h => h0 h.1) (fun h => h1 h.1)
          obtain ⟨J'⟩ := joined_of_step_add_le_one hs hstep
            (fun i => by fin_cases i; exact ⟨1, by decide, le_rfl⟩; exact ⟨0, by decide, le_rfl⟩; exact ⟨0, by decide, le_rfl⟩)
            J hle1
          exact ih s₀ _ h₀ hK₀ hder u₀ u₁ u₂ J'

/-- TriTail (`C_3(1)`) predicate: `b ∉ {u₀, u₁, u₂}` with 4 internally disjoint paths
`u₀—u₁`, `b—u₀`, `b—u₁`, `b—u₂`. -/
def HasTriTail (G : SimpleGraph V) (u₀ u₁ u₂ : V) : Prop :=
  ∃ (b : V) (p01 : G.Walk u₀ u₁)
    (pb0 : G.Walk b u₀) (pb1 : G.Walk b u₁) (pb2 : G.Walk b u₂),
    b ≠ u₀ ∧ b ≠ u₁ ∧ b ≠ u₂ ∧
    p01.IsPath ∧ pb0.IsPath ∧ pb1.IsPath ∧ pb2.IsPath ∧
    b ∉ p01.support ∧ u₂ ∉ p01.support ∧
    u₁ ∉ pb0.support ∧ u₂ ∉ pb0.support ∧
    u₀ ∉ pb1.support ∧ u₂ ∉ pb1.support ∧
    u₀ ∉ pb2.support ∧ u₁ ∉ pb2.support ∧
    (∀ v, v ∈ p01.support → v ∈ pb0.support → v = u₀) ∧
    (∀ v, v ∈ p01.support → v ∈ pb1.support → v = u₁) ∧
    (∀ v, v ∈ p01.support → v ∉ pb2.support) ∧
    (∀ v, v ∈ pb0.support → v ∈ pb1.support → v = b) ∧
    (∀ v, v ∈ pb0.support → v ∈ pb2.support → v = b) ∧
    (∀ v, v ∈ pb1.support → v ∈ pb2.support → v = b)

omit [Fintype V] [DecidableEq V] in
lemma hasTriTail_swap01 {G : SimpleGraph V} {u₀ u₁ u₂ : V}
    (h : HasTriTail G u₀ u₁ u₂) : HasTriTail G u₁ u₀ u₂ := by
  obtain ⟨b, p01, pb0, pb1, pb2, hb0, hb1, hb2, hp01, hpb0, hpb1, hpb2,
    hbp01, h2p01, h1b0, h2b0, h0b1, h2b1, h0b2, h1b2,
    d01_0, d01_1, d01_2, d0_1, d0_2, d1_2⟩ := h
  refine ⟨b, p01.reverse, pb1, pb0, pb2, hb1, hb0, hb2,
    hp01.reverse, hpb1, hpb0, hpb2,
    by rwa [mem_support_reverse_iff], by rwa [mem_support_reverse_iff],
    h0b1, h2b1, h1b0, h2b0, h1b2, h0b2,
    fun v h1 h2 => d01_1 v ((mem_support_reverse_iff p01 v).mp h1) h2,
    fun v h1 h2 => d01_0 v ((mem_support_reverse_iff p01 v).mp h1) h2,
    fun v h1 => d01_2 v ((mem_support_reverse_iff p01 v).mp h1),
    fun v h1 h2 => d0_1 v h2 h1, d1_2, d0_2⟩

omit [Fintype V] in
/-- Config 4 (`C_3(1)`): `(2, 2, 1)`-joined implies `HasTriTail s₀.G u₀ u₁ u₂`. -/
lemma unavoidable_221 :
    ∀ (l : ℕ) (s₀ s : State V), Valid s₀ → s₀.K = [] → Derives l s₀ s →
      ∀ (u₀ u₁ u₂ : V), Joined s ![u₀, u₁, u₂] ![2, 2, 1] →
        HasTriTail s₀.G u₀ u₁ u₂ := by
  intro l
  induction l with
  | zero =>
    intro s₀ s _ hK₀ hder u₀ u₁ u₂ J
    cases hder
    have hmem := J.tgt_mem 0 ⟨0, by decide⟩
    rw [hK₀] at hmem; cases hmem
  | succ l ih =>
    intro s₀ s' h₀ hK₀ hder u₀ u₁ u₂ J
    cases hder with
    | snoc hder hstep =>
      cases hstep with
      | del A G v₁ K' hno =>
        obtain ⟨J'⟩ := joined_of_step_del (derives_valid h₀ hder) (Step.del A G v₁ K' hno) J
        exact ih s₀ _ h₀ hK₀ hder u₀ u₁ u₂ J'
      | add A G K w hwA hwK hadj =>
        have hstep := Step.add A G K w hwA hwK hadj
        have hs := derives_valid h₀ hder
        have hu01 : u₀ ≠ u₁ := J.u_inj.ne (by decide : (0 : Fin 3) ≠ 1)
        have hu02 : u₀ ≠ u₂ := J.u_inj.ne (by decide : (0 : Fin 3) ≠ 2)
        have hu12 : u₁ ≠ u₂ := J.u_inj.ne (by decide : (1 : Fin 3) ≠ 2)
        have hw_ne : ∀ i : Fin 3, w ≠ ![u₀, u₁, u₂] i := fun i h =>
          (J.u_out i).2 (h ▸ List.mem_cons_self)
        -- Helper for U' = {1, 2} (0 ∉ U')
        have hpair12 : ∀ (a₀ a₁ a₂ : V) (J3 : Joined ⟨A, G, w :: K⟩ ![a₀, a₁, a₂] ![2, 2, 1]),
            (¬ ∃ r, J3.tgt 0 r = w) → (∃ r, J3.tgt 1 r = w) → (∃ r, J3.tgt 2 r = w) →
            HasTriTail s₀.G a₀ a₁ a₂ := by
          intro a₀ a₁ a₂ J3 h0_not ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩
          have ha01 : a₀ ≠ a₁ := J3.u_inj.ne (by decide : (0 : Fin 3) ≠ 1)
          have ha02 : a₀ ≠ a₂ := J3.u_inj.ne (by decide : (0 : Fin 3) ≠ 2)
          have ha12 : a₁ ≠ a₂ := J3.u_inj.ne (by decide : (1 : Fin 3) ≠ 2)
          have hwa : ∀ i : Fin 3, w ≠ ![a₀, a₁, a₂] i := fun i h =>
            (J3.u_out i).2 (h ▸ List.mem_cons_self)
          let S : Finset V := insert a₂ (intHitW J3)
          have hS_out : ∀ x ∈ S, x ∈ A ∧ x ∉ K := by
            intro x hx
            simp only [S, Finset.mem_insert] at hx
            rcases hx with rfl | hx
            · exact step_outside_sub hstep (J3.u_out 2)
            · exact (intHitW_outside hs hstep J3 hx).1
          have hderS := derives_deleteVerts hder hS_out
          have h₀S := valid_deleteVerts_empty h₀ hK₀ S
          obtain ⟨J_sub, hw_not_supp⟩ := joined_restrict_surviving hs hstep J3 ![0, 1]
            (by intro a b h; fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h (by decide))
            ![2, 1]
            (by
              intro j; fin_cases j
              · change 2 ≤ 2 - (if ∃ r, J3.tgt 0 r = w then 1 else 0); rw [if_neg h0_not]
              · exact le_sub_ite_one (by decide))
            S
            (by
              intro x hx
              simp only [S, Finset.mem_insert] at hx
              rcases hx with rfl | hx
              · exact Or.inr (Or.inr ⟨2, fun j => by fin_cases j <;> decide, rfl⟩)
              · exact Or.inl hx)
          have hsS : Valid ⟨A \ S, deleteVerts G S, K⟩ := derives_valid h₀S hderS
          have hK_ge2 : 2 ≤ K.length := joined_length_ge hsS J_sub 0
          have hw_notS : w ∉ S := by
            simp only [S, Finset.mem_insert, not_or]
            exact ⟨hwa 2, fun hI => (intHitW_outside hs hstep J3 hI).2.1 rfl⟩
          have hK_notS : ∀ v ∈ K, v ∉ S := by
            intro v hv hvS
            simp only [S, Finset.mem_insert] at hvS
            rcases hvS with rfl | hI
            · exact (J3.u_out 2).2 (List.mem_cons_of_mem w hv)
            · exact (intHitW_outside hs hstep J3 hI).1.2 hv
          obtain ⟨J_hub⟩ := joined_append_hub hsS J_sub
            (Finset.mem_sdiff.mpr ⟨hwA, hw_notS⟩) hwK
            (fun i => by fin_cases i; exact hwa 0; exact hwa 1)
            hw_not_supp
            (fun v hv => ⟨hw_notS, hK_notS v hv, hadj v hv⟩)
            2 hK_ge2
          have huf : Fin.snoc (![a₀, a₁, a₂] ∘ ![0, 1]) w = ![a₀, a₁, w] := by
            ext j; fin_cases j <;> rfl
          have hnf : Fin.snoc ![2, 1] 2 = ![2, 1, 2] := by
            ext j; fin_cases j <;> rfl
          rw [huf, hnf] at J_hub
          obtain ⟨p01', p0w', hp01', hp0w', hw_not01, ha1_not0w, hdisj'⟩ :=
            unavoidable_212 l _ _ h₀S hK₀ hderS a₀ a₁ w J_hub
          have ha₀_notS : a₀ ∉ S := by
            simp only [S, Finset.mem_insert, not_or]
            exact ⟨ha02, fun hI => (intHitW_outside hs hstep J3 hI).2.2 0 rfl⟩
          have hp01'_notS := deleteVerts_walk_not_mem p01' ha₀_notS
          have hp0w'_notS := deleteVerts_walk_not_mem p0w' ha₀_notS
          let q₁ : s₀.G.Walk a₁ w := hitWPathInOrig h₀ hder hstep J3 hr₁
          have hq₁s : q₁.support = (J3.path 1 r₁).support := hitWPathInOrig_support h₀ hder hstep J3 hr₁
          let q₂ : s₀.G.Walk a₂ w := hitWPathInOrig h₀ hder hstep J3 hr₂
          have hq₂s : q₂.support = (J3.path 2 r₂).support := hitWPathInOrig_support h₀ hder hstep J3 hr₂
          refine ⟨w, liftWalk p01', (liftWalk p0w').reverse, q₁.reverse, q₂.reverse,
            hwa 0, hwa 1, hwa 2,
            liftWalk_isPath hp01', (liftWalk_isPath hp0w').reverse,
            (hitWPathInOrig_isPath h₀ hder hstep J3 hr₁).reverse,
            (hitWPathInOrig_isPath h₀ hder hstep J3 hr₂).reverse,
            ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [liftWalk_support]; exact hw_not01
          · rw [liftWalk_support]; exact fun h => hp01'_notS a₂ h (by simp [S])
          · rw [mem_support_reverse_iff, liftWalk_support]; exact ha1_not0w
          · rw [mem_support_reverse_iff, liftWalk_support]; exact fun h => hp0w'_notS a₂ h (by simp [S])
          · intro h; rw [mem_support_reverse_iff] at h
            exact (intHitW_outside hs hstep J3 (hitWPathInOrig_int_mem h₀ hder hstep J3 hr₁ h ha01 (hwa 0).symm)).2.2 0 rfl
          · intro h; rw [mem_support_reverse_iff] at h
            exact (intHitW_outside hs hstep J3 (hitWPathInOrig_int_mem h₀ hder hstep J3 hr₁ h ha12.symm (hwa 2).symm)).2.2 2 rfl
          · intro h; rw [mem_support_reverse_iff] at h
            exact (intHitW_outside hs hstep J3 (hitWPathInOrig_int_mem h₀ hder hstep J3 hr₂ h ha02 (hwa 0).symm)).2.2 0 rfl
          · intro h; rw [mem_support_reverse_iff] at h
            exact (intHitW_outside hs hstep J3 (hitWPathInOrig_int_mem h₀ hder hstep J3 hr₂ h ha12 (hwa 1).symm)).2.2 1 rfl
          · intro v h1 h2; rw [liftWalk_support] at h1; rw [mem_support_reverse_iff, liftWalk_support] at h2
            exact hdisj' v h1 h2
          · intro v h1 h2; rw [liftWalk_support] at h1; rw [mem_support_reverse_iff] at h2
            by_contra hne1
            by_cases hvw : v = w
            · exact hw_not01 (hvw ▸ h1)
            · exact hp01'_notS v h1 (by simp [S, hitWPathInOrig_int_mem h₀ hder hstep J3 hr₁ h2 hne1 hvw])
          · intro v h1 h2; rw [liftWalk_support] at h1; rw [mem_support_reverse_iff] at h2
            by_cases hva2 : v = a₂
            · exact hp01'_notS a₂ (hva2 ▸ h1) (by simp [S])
            · by_cases hvw : v = w
              · exact hw_not01 (hvw ▸ h1)
              · exact hp01'_notS v h1 (by simp [S, hitWPathInOrig_int_mem h₀ hder hstep J3 hr₂ h2 hva2 hvw])
          · intro v h1 h2; rw [mem_support_reverse_iff, liftWalk_support] at h1; rw [mem_support_reverse_iff] at h2
            by_contra hvw
            by_cases hva1 : v = a₁
            · exact ha1_not0w (hva1 ▸ h1)
            · exact hp0w'_notS v h1 (by simp [S, hitWPathInOrig_int_mem h₀ hder hstep J3 hr₁ h2 hva1 hvw])
          · intro v h1 h2; rw [mem_support_reverse_iff, liftWalk_support] at h1; rw [mem_support_reverse_iff] at h2
            by_contra hvw
            by_cases hva2 : v = a₂
            · exact hp0w'_notS a₂ (hva2 ▸ h1) (by simp [S])
            · exact hp0w'_notS v h1 (by simp [S, hitWPathInOrig_int_mem h₀ hder hstep J3 hr₂ h2 hva2 hvw])
          · intro v h1 h2; rw [mem_support_reverse_iff, hq₁s] at h1; rw [mem_support_reverse_iff, hq₂s] at h2
            by_contra hvw
            by_cases hva1 : v = a₁
            · rw [hva1] at h2 hvw; exact J3.int_not_u 2 r₂ a₁ h2 ha12 (hr₂.symm ▸ hvw) 1 rfl
            · exact J3.int_disj ⟨1, r₁⟩ ⟨2, r₂⟩ (by simp) v h1 hva1 (hr₁.symm ▸ hvw) h2
        by_cases h0 : ∃ r, J.tgt 0 r = w <;>
        by_cases h1 : ∃ r, J.tgt 1 r = w <;>
        by_cases h2 : ∃ r, J.tgt 2 r = w
        · -- All 3 hit w: (u₀, u₁) is (1,1)-joined in G - (intHitW ∪ {w, u₂})
          obtain ⟨r₀, hr₀⟩ := h0; obtain ⟨r₁, hr₁⟩ := h1; obtain ⟨r₂, hr₂⟩ := h2
          let S : Finset V := insert w (insert u₂ (intHitW J))
          have hS_out : ∀ x ∈ S, x ∈ A ∧ x ∉ K := by
            intro x hx
            simp only [S, Finset.mem_insert] at hx
            rcases hx with rfl | rfl | hx
            · exact ⟨hwA, hwK⟩
            · exact step_outside_sub hstep (J.u_out 2)
            · exact (intHitW_outside hs hstep J hx).1
          have hderS := derives_deleteVerts hder hS_out
          have h₀S := valid_deleteVerts_empty h₀ hK₀ S
          obtain ⟨J', _⟩ := joined_restrict_surviving hs hstep J ![0, 1]
            (by intro a b h; fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h (by decide))
            ![1, 1]
            (by intro j; fin_cases j <;> exact le_sub_ite_one (by decide))
            S
            (by
              intro x hx
              simp only [S, Finset.mem_insert] at hx
              rcases hx with rfl | rfl | hx
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr ⟨2, fun j => by fin_cases j <;> decide, rfl⟩)
              · exact Or.inl hx)
          have huf : (![u₀, u₁, u₂] ∘ ![0, 1]) = ![u₀, u₁] := by ext j; fin_cases j <;> rfl
          rw [huf] at J'
          obtain ⟨p01', hp01'⟩ := unavoidable_11 l _ _ h₀S hK₀ hderS u₀ u₁ J'
          have hu₀_notS : u₀ ∉ S := by
            simp only [S, Finset.mem_insert, not_or]
            exact ⟨(hw_ne 0).symm, hu02, fun hI => (intHitW_outside hs hstep J hI).2.2 0 rfl⟩
          have hp01'_notS := deleteVerts_walk_not_mem p01' hu₀_notS
          let q₀ : s₀.G.Walk u₀ w := hitWPathInOrig h₀ hder hstep J hr₀
          have hq₀s : q₀.support = (J.path 0 r₀).support := hitWPathInOrig_support h₀ hder hstep J hr₀
          let q₁ : s₀.G.Walk u₁ w := hitWPathInOrig h₀ hder hstep J hr₁
          have hq₁s : q₁.support = (J.path 1 r₁).support := hitWPathInOrig_support h₀ hder hstep J hr₁
          let q₂ : s₀.G.Walk u₂ w := hitWPathInOrig h₀ hder hstep J hr₂
          have hq₂s : q₂.support = (J.path 2 r₂).support := hitWPathInOrig_support h₀ hder hstep J hr₂
          refine ⟨w, liftWalk p01', q₀.reverse, q₁.reverse, q₂.reverse,
            hw_ne 0, hw_ne 1, hw_ne 2,
            liftWalk_isPath hp01',
            (hitWPathInOrig_isPath h₀ hder hstep J hr₀).reverse,
            (hitWPathInOrig_isPath h₀ hder hstep J hr₁).reverse,
            (hitWPathInOrig_isPath h₀ hder hstep J hr₂).reverse,
            ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [liftWalk_support]; exact fun h => hp01'_notS w h (by simp [S])
          · rw [liftWalk_support]; exact fun h => hp01'_notS u₂ h (by simp [S])
          · intro h; rw [mem_support_reverse_iff] at h
            exact (intHitW_outside hs hstep J (hitWPathInOrig_int_mem h₀ hder hstep J hr₀ h hu01.symm (hw_ne 1).symm)).2.2 1 rfl
          · intro h; rw [mem_support_reverse_iff] at h
            exact (intHitW_outside hs hstep J (hitWPathInOrig_int_mem h₀ hder hstep J hr₀ h hu02.symm (hw_ne 2).symm)).2.2 2 rfl
          · intro h; rw [mem_support_reverse_iff] at h
            exact (intHitW_outside hs hstep J (hitWPathInOrig_int_mem h₀ hder hstep J hr₁ h hu01 (hw_ne 0).symm)).2.2 0 rfl
          · intro h; rw [mem_support_reverse_iff] at h
            exact (intHitW_outside hs hstep J (hitWPathInOrig_int_mem h₀ hder hstep J hr₁ h hu12.symm (hw_ne 2).symm)).2.2 2 rfl
          · intro h; rw [mem_support_reverse_iff] at h
            exact (intHitW_outside hs hstep J (hitWPathInOrig_int_mem h₀ hder hstep J hr₂ h hu02 (hw_ne 0).symm)).2.2 0 rfl
          · intro h; rw [mem_support_reverse_iff] at h
            exact (intHitW_outside hs hstep J (hitWPathInOrig_int_mem h₀ hder hstep J hr₂ h hu12 (hw_ne 1).symm)).2.2 1 rfl
          · intro v h1 h2; rw [liftWalk_support] at h1; rw [mem_support_reverse_iff] at h2
            by_contra hne0
            by_cases hvw : v = w
            · exact hp01'_notS w (hvw ▸ h1) (by simp [S])
            · exact hp01'_notS v h1 (by simp [S, hitWPathInOrig_int_mem h₀ hder hstep J hr₀ h2 hne0 hvw])
          · intro v h1 h2; rw [liftWalk_support] at h1; rw [mem_support_reverse_iff] at h2
            by_contra hne1
            by_cases hvw : v = w
            · exact hp01'_notS w (hvw ▸ h1) (by simp [S])
            · exact hp01'_notS v h1 (by simp [S, hitWPathInOrig_int_mem h₀ hder hstep J hr₁ h2 hne1 hvw])
          · intro v h1 h2; rw [liftWalk_support] at h1; rw [mem_support_reverse_iff] at h2
            by_cases hvu2 : v = u₂
            · exact hp01'_notS u₂ (hvu2 ▸ h1) (by simp [S])
            · by_cases hvw : v = w
              · exact hp01'_notS w (hvw ▸ h1) (by simp [S])
              · exact hp01'_notS v h1 (by simp [S, hitWPathInOrig_int_mem h₀ hder hstep J hr₂ h2 hvu2 hvw])
          · intro v h1 h2; rw [mem_support_reverse_iff, hq₀s] at h1; rw [mem_support_reverse_iff, hq₁s] at h2
            by_contra hvw
            by_cases hvu : v = u₀
            · rw [hvu] at h2 hvw; exact J.int_not_u 1 r₁ u₀ h2 hu01 (hr₁.symm ▸ hvw) 0 rfl
            · exact J.int_disj ⟨0, r₀⟩ ⟨1, r₁⟩ (by simp) v h1 hvu (hr₀.symm ▸ hvw) h2
          · intro v h1 h2; rw [mem_support_reverse_iff, hq₀s] at h1; rw [mem_support_reverse_iff, hq₂s] at h2
            by_contra hvw
            by_cases hvu : v = u₀
            · rw [hvu] at h2 hvw; exact J.int_not_u 2 r₂ u₀ h2 hu02 (hr₂.symm ▸ hvw) 0 rfl
            · exact J.int_disj ⟨0, r₀⟩ ⟨2, r₂⟩ (by simp) v h1 hvu (hr₀.symm ▸ hvw) h2
          · intro v h1 h2; rw [mem_support_reverse_iff, hq₁s] at h1; rw [mem_support_reverse_iff, hq₂s] at h2
            by_contra hvw
            by_cases hvu : v = u₁
            · rw [hvu] at h2 hvw; exact J.int_not_u 2 r₂ u₁ h2 hu12 (hr₂.symm ▸ hvw) 1 rfl
            · exact J.int_disj ⟨1, r₁⟩ ⟨2, r₂⟩ (by simp) v h1 hvu (hr₁.symm ▸ hvw) h2
        · -- U' = {0, 1}: form p01 = q₀ ++ q₁.reverse, then (u₀, u₁, u₂) is (1,1,1)-joined in G - (intHitW ∪ {w})
          obtain ⟨r₀, hr₀⟩ := h0; obtain ⟨r₁, hr₁⟩ := h1
          let q₀ : s₀.G.Walk u₀ w := hitWPathInOrig h₀ hder hstep J hr₀
          have hq₀s : q₀.support = (J.path 0 r₀).support := hitWPathInOrig_support h₀ hder hstep J hr₀
          let q₁ : s₀.G.Walk u₁ w := hitWPathInOrig h₀ hder hstep J hr₁
          have hq₁s : q₁.support = (J.path 1 r₁).support := hitWPathInOrig_support h₀ hder hstep J hr₁
          let p01 : s₀.G.Walk u₀ u₁ := q₀.append q₁.reverse
          have hp01_path : p01.IsPath := by
            refine path_append_isPath (hitWPathInOrig_isPath h₀ hder hstep J hr₀)
              (hitWPathInOrig_isPath h₀ hder hstep J hr₁).reverse ?_
            intro v hv0 hv1
            rw [mem_support_reverse_iff, hq₁s] at hv1
            rw [hq₀s] at hv0
            by_contra hvw
            by_cases hvu : v = u₀
            · rw [hvu] at hv1 hvw; exact J.int_not_u 1 r₁ u₀ hv1 hu01 (hr₁.symm ▸ hvw) 0 rfl
            · exact J.int_disj ⟨0, r₀⟩ ⟨1, r₁⟩ (by simp) v hv0 hvu (hr₀.symm ▸ hvw) hv1
          have hp01_mem : ∀ v ∈ p01.support, v = u₀ ∨ v = u₁ ∨ v = w ∨ v ∈ intHitW J := by
            intro v hv
            dsimp only [p01] at hv
            rw [mem_support_append_iff, mem_support_reverse_iff] at hv
            rcases hv with h | h
            · by_cases ha : v = u₀; · exact Or.inl ha
              by_cases hb : v = w; · exact Or.inr (Or.inr (Or.inl hb))
              exact Or.inr (Or.inr (Or.inr (hitWPathInOrig_int_mem h₀ hder hstep J hr₀ h ha hb)))
            · by_cases ha : v = u₁; · exact Or.inr (Or.inl ha)
              by_cases hb : v = w; · exact Or.inr (Or.inr (Or.inl hb))
              exact Or.inr (Or.inr (Or.inr (hitWPathInOrig_int_mem h₀ hder hstep J hr₁ h ha hb)))
          let S : Finset V := insert w (intHitW J)
          have hS_out : ∀ x ∈ S, x ∈ A ∧ x ∉ K := by
            intro x hx
            simp only [S, Finset.mem_insert] at hx
            rcases hx with rfl | hx
            · exact ⟨hwA, hwK⟩
            · exact (intHitW_outside hs hstep J hx).1
          have hderS := derives_deleteVerts hder hS_out
          have h₀S := valid_deleteVerts_empty h₀ hK₀ S
          obtain ⟨J', _⟩ := joined_restrict_surviving hs hstep J id Function.injective_id
            ![1, 1, 1]
            (by
              intro j; fin_cases j
              · exact le_sub_ite_one (by decide)
              · exact le_sub_ite_one (by decide)
              · change 1 ≤ 1 - (if ∃ r, J.tgt 2 r = w then 1 else 0); rw [if_neg h2])
            S
            (by
              intro x hx
              simp only [S, Finset.mem_insert] at hx
              rcases hx with rfl | hx
              · exact Or.inr (Or.inl rfl)
              · exact Or.inl hx)
          obtain ⟨b, pb0', pb1', pb2', hb0, hb1, hb2, hpb0', hpb1', hpb2',
            h1b0, h2b0, h0b1, h2b1, h0b2, h1b2, d01, d02, d12⟩ :=
            unavoidable_111 l _ _ h₀S hK₀ hderS u₀ u₁ u₂ J'
          have hpb0'_notS := deleteVerts_walk_not_mem_of_ne pb0' hb0
          have hpb1'_notS := deleteVerts_walk_not_mem_of_ne pb1' hb1
          have hpb2'_notS := deleteVerts_walk_not_mem_of_ne pb2' hb2
          have hb_notS : b ∉ S := hpb0'_notS b (Walk.start_mem_support pb0')
          refine ⟨b, p01, liftWalk pb0', liftWalk pb1', liftWalk pb2',
            hb0, hb1, hb2,
            hp01_path, liftWalk_isPath hpb0', liftWalk_isPath hpb1', liftWalk_isPath hpb2',
            ?_, ?_,
            by rwa [liftWalk_support], by rwa [liftWalk_support],
            by rwa [liftWalk_support], by rwa [liftWalk_support],
            by rwa [liftWalk_support], by rwa [liftWalk_support],
            ?_, ?_, ?_,
            fun v ha hb => d01 v (by rwa [liftWalk_support] at ha) (by rwa [liftWalk_support] at hb),
            fun v ha hb => d02 v (by rwa [liftWalk_support] at ha) (by rwa [liftWalk_support] at hb),
            fun v ha hb => d12 v (by rwa [liftWalk_support] at ha) (by rwa [liftWalk_support] at hb)⟩
          · intro hb_p
            rcases hp01_mem b hb_p with h | h | h | h
            · exact hb0 h
            · exact hb1 h
            · exact hb_notS (by simp [S, h])
            · exact hb_notS (by simp [S, h])
          · intro h2_p
            rcases hp01_mem u₂ h2_p with h | h | h | h
            · exact hu02 h.symm
            · exact hu12 h.symm
            · exact hw_ne 2 h.symm
            · exact (intHitW_outside hs hstep J h).2.2 2 rfl
          · intro v h1' h2'; rw [liftWalk_support] at h2'
            rcases hp01_mem v h1' with rfl | hvu1 | hvw | hvI
            · rfl
            · exact absurd (hvu1 ▸ h2') h1b0
            · exact absurd (by simp [S, hvw]) (hpb0'_notS v h2')
            · exact absurd (by simp [S, hvI]) (hpb0'_notS v h2')
          · intro v h1' h2'; rw [liftWalk_support] at h2'
            rcases hp01_mem v h1' with hvu0 | rfl | hvw | hvI
            · exact absurd (hvu0 ▸ h2') h0b1
            · rfl
            · exact absurd (by simp [S, hvw]) (hpb1'_notS v h2')
            · exact absurd (by simp [S, hvI]) (hpb1'_notS v h2')
          · intro v h1' h2'; rw [liftWalk_support] at h2'
            rcases hp01_mem v h1' with hvu0 | hvu1 | hvw | hvI
            · exact h0b2 (hvu0 ▸ h2')
            · exact h1b2 (hvu1 ▸ h2')
            · exact hpb2'_notS v h2' (by simp [S, hvw])
            · exact hpb2'_notS v h2' (by simp [S, hvI])
        · -- U' = {0, 2}: swap 0 and 1, then apply hpair12
          let Jp := joinedPerm3 J (Equiv.swap (0 : Fin 3) 1)
          have huf : (![u₀, u₁, u₂] ∘ Equiv.swap (0 : Fin 3) 1) = ![u₁, u₀, u₂] := by
            ext j; fin_cases j <;> rfl
          have hnf : (![2, 2, 1] ∘ Equiv.swap (0 : Fin 3) 1) = ![2, 2, 1] := by
            ext j; fin_cases j <;> rfl
          let Jp' : Joined ⟨A, G, w :: K⟩ ![u₁, u₀, u₂] ![2, 2, 1] := huf ▸ hnf ▸ Jp
          have h0' : ¬ ∃ r, Jp'.tgt 0 r = w := fun h => h1 ((joined_cast_tgt_exists huf hnf Jp 0 w).mp h)
          have h1' : ∃ r, Jp'.tgt 1 r = w := (joined_cast_tgt_exists huf hnf Jp 1 w).mpr h0
          have h2' : ∃ r, Jp'.tgt 2 r = w := (joined_cast_tgt_exists huf hnf Jp 2 w).mpr h2
          exact hasTriTail_swap01 (hpair12 u₁ u₀ u₂ Jp' h0' h1' h2')
        · -- Only 0 hits w
          have hle1 := hle1_of_not_two_3 J (fun h => h1 h.2) (fun h => h2 h.2) (fun h => h1 h.1)
          obtain ⟨J'⟩ := joined_of_step_add_le_one hs hstep
            (fun i => by fin_cases i; exact ⟨1, by decide, le_rfl⟩; exact ⟨0, by decide, le_rfl⟩; exact ⟨0, by decide, by decide⟩)
            J hle1
          exact ih s₀ _ h₀ hK₀ hder u₀ u₁ u₂ J'
        · -- U' = {1, 2}
          exact hpair12 u₀ u₁ u₂ J h0 h1 h2
        · -- Only 1 hits w
          have hle1 := hle1_of_not_two_3 J (fun h => h0 h.1) (fun h => h0 h.1) (fun h => h2 h.2)
          obtain ⟨J'⟩ := joined_of_step_add_le_one hs hstep
            (fun i => by fin_cases i; exact ⟨1, by decide, le_rfl⟩; exact ⟨0, by decide, le_rfl⟩; exact ⟨0, by decide, by decide⟩)
            J hle1
          exact ih s₀ _ h₀ hK₀ hder u₀ u₁ u₂ J'
        · -- Only 2 hits w
          have hle1 := hle1_of_not_two_3 J (fun h => h0 h.1) (fun h => h0 h.1) (fun h => h1 h.1)
          obtain ⟨J'⟩ := joined_of_step_add_le_one hs hstep
            (fun i => by fin_cases i; exact ⟨1, by decide, le_rfl⟩; exact ⟨0, by decide, le_rfl⟩; exact ⟨0, by decide, by decide⟩)
            J hle1
          exact ih s₀ _ h₀ hK₀ hder u₀ u₁ u₂ J'
        · -- None hits w
          have hle1 := hle1_of_not_two_3 J (fun h => h0 h.1) (fun h => h0 h.1) (fun h => h1 h.1)
          obtain ⟨J'⟩ := joined_of_step_add_le_one hs hstep
            (fun i => by fin_cases i; exact ⟨1, by decide, le_rfl⟩; exact ⟨0, by decide, le_rfl⟩; exact ⟨0, by decide, by decide⟩)
            J hle1
          exact ih s₀ _ h₀ hK₀ hder u₀ u₁ u₂ J'

/-- Unified output predicate for `C_2(2)`: a subdivision on 5 vertices with `branch 0,1,2 = u₀,u₁,u₂`
of `K_5` minus the triangle `{0, 1, 2}` and one other edge `s(a, b)`. -/
def HasC22 (G : SimpleGraph V) (u₀ u₁ u₂ : V) : Prop :=
  ∃ (branch : Fin 5 ↪ V) (a b : Fin 5),
    a ≠ b ∧ ¬ (a.val < 3 ∧ b.val < 3) ∧
    branch 0 = u₀ ∧ branch 1 = u₁ ∧ branch 2 = u₂ ∧
    HasSubdivAt G
      ((⊤ : SimpleGraph (Fin 5)).deleteEdges {s(0, 1), s(0, 2), s(1, 2), s(a, b)})
      branch

omit [Fintype V] [DecidableEq V] in
lemma hasC22_perm {G : SimpleGraph V} {u₀ u₁ u₂ : V} (e : Fin 5 ≃ Fin 5)
    (he3 : ∀ i : Fin 5, (e i).val < 3 ↔ i.val < 3)
    (h : HasC22 G u₀ u₁ u₂) :
    HasC22 G (![u₀, u₁, u₂] ⟨(e 0).val, (he3 0).mpr (by decide)⟩)
             (![u₀, u₁, u₂] ⟨(e 1).val, (he3 1).mpr (by decide)⟩)
             (![u₀, u₁, u₂] ⟨(e 2).val, (he3 2).mpr (by decide)⟩) := by
  obtain ⟨branch, a, b, hab, hnot3, hb0, hb1, hb2, hsub⟩ := h
  have hbr_val : ∀ (x : Fin 5) (hx : x.val < 3), branch x = ![u₀, u₁, u₂] ⟨x.val, hx⟩ := by
    intro x hx
    rcases x with ⟨xv, hxv⟩
    simp only at hx
    interval_cases xv
    · exact hb0
    · exact hb1
    · exact hb2
  refine ⟨e.toEmbedding.trans branch, e.symm a, e.symm b, e.symm.injective.ne hab, ?_, ?_, ?_, ?_, ?_⟩
  · intro ⟨h1, h2⟩
    have ha : a.val < 3 := by simpa using (he3 (e.symm a)).mpr h1
    have hb : b.val < 3 := by simpa using (he3 (e.symm b)).mpr h2
    exact hnot3 ⟨ha, hb⟩
  · exact hbr_val (e 0) ((he3 0).mpr (by decide))
  · exact hbr_val (e 1) ((he3 1).mpr (by decide))
  · exact hbr_val (e 2) ((he3 2).mpr (by decide))
  · apply relabel_hasSubdivAt e _ hsub
    intro x y hxy
    obtain ⟨hne, hnot⟩ := deleteEdges_adj.mp hxy
    refine deleteEdges_adj.mpr ⟨e.injective.ne hne, ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hnot ⊢
    push Not at hnot ⊢
    have htri : ∀ p q : Fin 5, s(e x, e y) = s(p, q) → p.val < 3 → q.val < 3 → False := by
      intro p q heq hp hq
      have hxy3 : x.val < 3 ∧ y.val < 3 := by
        rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨(he3 x).mp (h1 ▸ hp), (he3 y).mp (h2 ▸ hq)⟩
        · exact ⟨(he3 x).mp (h1 ▸ hq), (he3 y).mp (h2 ▸ hp)⟩
      rcases x with ⟨xv, hxv⟩; rcases y with ⟨yv, hyv⟩
      simp only at hxy3
      interval_cases xv <;> interval_cases yv <;> simp_all [Sym2.eq_swap]
    refine ⟨fun h => htri 0 1 h (by decide) (by decide),
      fun h => htri 0 2 h (by decide) (by decide),
      fun h => htri 1 2 h (by decide) (by decide), ?_⟩
    intro heq
    apply hnot.2.2.2
    have := congrArg (Sym2.map e.symm) heq
    simpa [Sym2.map_map] using this

omit [Fintype V] in
private lemma unavoidable_222_pair01 {l : ℕ} {s₀ : State V} {A : Finset V}
    {G : SimpleGraph V} {K : List V} {w : V}
    (h₀ : Valid s₀) (hK₀ : s₀.K = []) (hder : Derives l s₀ ⟨A, G, K⟩)
    (hwA : w ∈ A) (hwK : w ∉ K) (hadj : ∀ v ∈ K, G.Adj w v)
    (a₀ a₁ a₂ : V) (J3 : Joined ⟨A, G, w :: K⟩ ![a₀, a₁, a₂] ![2, 2, 2])
    (h0 : ∃ r, J3.tgt 0 r = w) (h1 : ∃ r, J3.tgt 1 r = w) (h2_not : ¬ ∃ r, J3.tgt 2 r = w) :
    HasC22 s₀.G a₀ a₁ a₂ := by
  have hstep := Step.add A G K w hwA hwK hadj
  have hs := derives_valid h₀ hder
  obtain ⟨r₀, hr₀⟩ := h0
  obtain ⟨r₁, hr₁⟩ := h1
  have ha01 : a₀ ≠ a₁ := J3.u_inj.ne (by decide : (0 : Fin 3) ≠ 1)
  have ha02 : a₀ ≠ a₂ := J3.u_inj.ne (by decide : (0 : Fin 3) ≠ 2)
  have ha12 : a₁ ≠ a₂ := J3.u_inj.ne (by decide : (1 : Fin 3) ≠ 2)
  have hwa : ∀ i : Fin 3, w ≠ ![a₀, a₁, a₂] i := fun i h =>
    (J3.u_out i).2 (h ▸ List.mem_cons_self)
  -- (a₂, w, a₀) is (2, 2, 1)-joined in G - (intHitW ∪ {a₁})
  let S : Finset V := insert a₁ (intHitW J3)
  have hS_out : ∀ x ∈ S, x ∈ A ∧ x ∉ K := by
    intro x hx
    simp only [S, Finset.mem_insert] at hx
    rcases hx with rfl | hx
    · exact step_outside_sub hstep (J3.u_out 1)
    · exact (intHitW_outside hs hstep J3 hx).1
  have hderS := derives_deleteVerts hder hS_out
  have h₀S := valid_deleteVerts_empty h₀ hK₀ S
  obtain ⟨J_sub, hw_not_supp⟩ := joined_restrict_surviving hs hstep J3 ![2, 0]
    (by intro a b h; fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h (by decide))
    ![2, 1]
    (by
      intro j; fin_cases j
      · change 2 ≤ 2 - (if ∃ r, J3.tgt 2 r = w then 1 else 0); rw [if_neg h2_not]
      · exact le_sub_ite_one (by decide))
    S
    (by
      intro x hx
      simp only [S, Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · exact Or.inr (Or.inr ⟨1, fun j => by fin_cases j <;> decide, rfl⟩)
      · exact Or.inl hx)
  have hsS : Valid ⟨A \ S, deleteVerts G S, K⟩ := derives_valid h₀S hderS
  have hK_ge2 : 2 ≤ K.length := joined_length_ge hsS J_sub 0
  have hw_notS : w ∉ S := by
    simp only [S, Finset.mem_insert, not_or]
    exact ⟨hwa 1, fun hI => (intHitW_outside hs hstep J3 hI).2.1 rfl⟩
  have hK_notS : ∀ v ∈ K, v ∉ S := by
    intro v hv hvS
    simp only [S, Finset.mem_insert] at hvS
    rcases hvS with rfl | hI
    · exact (J3.u_out 1).2 (List.mem_cons_of_mem w hv)
    · exact (intHitW_outside hs hstep J3 hI).1.2 hv
  obtain ⟨J_hub⟩ := joined_append_hub hsS J_sub
    (Finset.mem_sdiff.mpr ⟨hwA, hw_notS⟩) hwK
    (fun i => by fin_cases i; exact hwa 2; exact hwa 0)
    hw_not_supp
    (fun v hv => ⟨hw_notS, hK_notS v hv, hadj v hv⟩)
    2 hK_ge2
  -- Permute (a₂, a₀, w) with weights (2, 1, 2) to (a₂, w, a₀) with weights (2, 2, 1)
  let J_perm := joinedPerm3 J_hub (Equiv.swap (1 : Fin 3) 2)
  have huf : (Fin.snoc (![a₀, a₁, a₂] ∘ ![2, 0]) w ∘ Equiv.swap (1 : Fin 3) 2) = ![a₂, w, a₀] := by
    ext j; fin_cases j <;> rfl
  have hnf : (Fin.snoc ![2, 1] 2 ∘ Equiv.swap (1 : Fin 3) 2) = ![2, 2, 1] := by
    ext j; fin_cases j <;> rfl
  rw [huf, hnf] at J_perm
  obtain ⟨b, p2w', pb2', pbw', pb0', hb2, hbw, hb0, hp2w', hpb2', hpbw', hpb0',
    hb_not2w, ha0_not2w, hw_notb2, ha0_notb2, ha2_notbw, ha0_notbw, ha2_notb0, hw_notb0,
    d2w_b2, d2w_bw, d2w_b0, db2_bw, db2_b0, dbw_b0⟩ :=
    unavoidable_221 l _ _ h₀S hK₀ hderS a₂ w a₀ J_perm
  have ha₂_notS : a₂ ∉ S := by
    simp only [S, Finset.mem_insert, not_or]
    exact ⟨ha12.symm, fun hI => (intHitW_outside hs hstep J3 hI).2.2 2 rfl⟩
  have hp2w'_notS := deleteVerts_walk_not_mem p2w' ha₂_notS
  have hpb2'_notS := deleteVerts_walk_not_mem_of_ne pb2' hb2
  have hpbw'_notS := deleteVerts_walk_not_mem_of_ne pbw' hbw
  have hpb0'_notS := deleteVerts_walk_not_mem_of_ne pb0' hb0
  have hb_notS : b ∉ S := hpb2'_notS b (Walk.start_mem_support pb2')
  have hb1 : b ≠ a₁ := fun h => hb_notS (by simp [S, h])
  let q₀ : s₀.G.Walk a₀ w := hitWPathInOrig h₀ hder hstep J3 hr₀
  have hq₀s : q₀.support = (J3.path 0 r₀).support := hitWPathInOrig_support h₀ hder hstep J3 hr₀
  let q₁ : s₀.G.Walk a₁ w := hitWPathInOrig h₀ hder hstep J3 hr₁
  have hq₁s : q₁.support = (J3.path 1 r₁).support := hitWPathInOrig_support h₀ hder hstep J3 hr₁
  let branch : Fin 5 ↪ V := mkEmb5 a₀ a₁ a₂ w b
    ha01 ha02 (hwa 0).symm hb0.symm
    ha12 (hwa 1).symm hb1.symm
    (hwa 2).symm hb2.symm hbw.symm
  -- Edges of H = ⊤ \ {01, 02, 12, 14}: 03, 13, 23, 04, 24, 34
  let H : SimpleGraph (Fin 5) :=
    (⊤ : SimpleGraph (Fin 5)).deleteEdges {s(0, 1), s(0, 2), s(1, 2), s(1, 4)}
  let p03 : s₀.G.Walk (branch 0) (branch 3) := q₀
  let p13 : s₀.G.Walk (branch 1) (branch 3) := q₁
  let p23 : s₀.G.Walk (branch 2) (branch 3) := liftWalk p2w'
  let p04 : s₀.G.Walk (branch 0) (branch 4) := (liftWalk pb0').reverse
  let p24 : s₀.G.Walk (branch 2) (branch 4) := (liftWalk pb2').reverse
  let p34 : s₀.G.Walk (branch 3) (branch 4) := (liftWalk pbw').reverse
  let path : ∀ x y : Fin 5, x < y → H.Adj x y → s₀.G.Walk (branch x) (branch y) :=
    fun x y hlt hadjH =>
      if h : x = 0 ∧ y = 3 then walkCast (by rw [h.1]) (by rw [h.2]) p03
      else if h : x = 0 ∧ y = 4 then walkCast (by rw [h.1]) (by rw [h.2]) p04
      else if h : x = 1 ∧ y = 3 then walkCast (by rw [h.1]) (by rw [h.2]) p13
      else if h : x = 2 ∧ y = 3 then walkCast (by rw [h.1]) (by rw [h.2]) p23
      else if h : x = 2 ∧ y = 4 then walkCast (by rw [h.1]) (by rw [h.2]) p24
      else if h : x = 3 ∧ y = 4 then walkCast (by rw [h.1]) (by rw [h.2]) p34
      else absurd (fin5_C22B_lt hlt hadjH) (by rintro (h | h | h | h | h | h) <;> contradiction)
  have hp_03 : ∀ hlt h, path 0 3 hlt h = p03 := fun _ _ => by dsimp only [path]; rw [dif_pos ⟨rfl, rfl⟩]; rfl
  have hp_04 : ∀ hlt h, path 0 4 hlt h = p04 := fun _ _ => by dsimp only [path]; rw [dif_neg (by decide), dif_pos ⟨rfl, rfl⟩]; rfl
  have hp_13 : ∀ hlt h, path 1 3 hlt h = p13 := fun _ _ => by dsimp only [path]; rw [dif_neg (by decide), dif_neg (by decide), dif_pos ⟨rfl, rfl⟩]; rfl
  have hp_23 : ∀ hlt h, path 2 3 hlt h = p23 := fun _ _ => by dsimp only [path]; rw [dif_neg (by decide), dif_neg (by decide), dif_neg (by decide), dif_pos ⟨rfl, rfl⟩]; rfl
  have hp_24 : ∀ hlt h, path 2 4 hlt h = p24 := fun _ _ => by dsimp only [path]; rw [dif_neg (by decide), dif_neg (by decide), dif_neg (by decide), dif_neg (by decide), dif_pos ⟨rfl, rfl⟩]; rfl
  have hp_34 : ∀ hlt h, path 3 4 hlt h = p34 := fun _ _ => by dsimp only [path]; rw [dif_neg (by decide), dif_neg (by decide), dif_neg (by decide), dif_neg (by decide), dif_neg (by decide), dif_pos ⟨rfl, rfl⟩]; rfl
  -- Helper for internal vertices of q₀, q₁
  have hq0_int : ∀ v ∈ q₀.support, v ≠ a₀ → v ≠ w → v ∈ intHitW J3 :=
    fun v hv h1 h2 => hitWPathInOrig_int_mem h₀ hder hstep J3 hr₀ hv h1 h2
  have hq1_int : ∀ v ∈ q₁.support, v ≠ a₁ → v ≠ w → v ∈ intHitW J3 :=
    fun v hv h1 h2 => hitWPathInOrig_int_mem h₀ hder hstep J3 hr₁ hv h1 h2
  refine ⟨branch, 1, 4, by decide, by decide, rfl, rfl, rfl, path, ?_, ?_, ?_⟩
  · intro x y hlt hadjH
    rcases fin5_C22B_lt hlt hadjH with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [hp_03, hp_04, hp_13, hp_23, hp_24, hp_34] at *
    · exact hitWPathInOrig_isPath h₀ hder hstep J3 hr₀
    · exact (liftWalk_isPath hpb0').reverse
    · exact hitWPathInOrig_isPath h₀ hder hstep J3 hr₁
    · exact liftWalk_isPath hp2w'
    · exact (liftWalk_isPath hpb2').reverse
    · exact (liftWalk_isPath hpbw').reverse
  · intro x y hlt hadjH i hi
    rcases fin5_C22B_lt hlt hadjH with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [hp_03, hp_04, hp_13, hp_23, hp_24, hp_34] at *
    · -- p03 = q₀
      change branch i ∈ q₀.support at hi
      fin_cases i
      · exact Or.inl rfl
      · exact absurd (hq0_int a₁ hi ha01.symm (hwa 1).symm) (fun hI => (intHitW_outside hs hstep J3 hI).2.2 1 rfl)
      · exact absurd (hq0_int a₂ hi ha02.symm (hwa 2).symm) (fun hI => (intHitW_outside hs hstep J3 hI).2.2 2 rfl)
      · exact Or.inr rfl
      · exact absurd (by simp [S, hq0_int b hi hb0 hbw]) hb_notS
    · -- p04 = pb0'.reverse
      change branch i ∈ (liftWalk pb0').reverse.support at hi
      rw [mem_support_reverse_iff, liftWalk_support] at hi
      fin_cases i
      · exact Or.inl rfl
      · exact absurd (by simp [S]) (hpb0'_notS a₁ hi)
      · exact absurd hi ha2_notb0
      · exact absurd hi hw_notb0
      · exact Or.inr rfl
    · -- p13 = q₁
      change branch i ∈ q₁.support at hi
      fin_cases i
      · exact absurd (hq1_int a₀ hi ha01 (hwa 0).symm) (fun hI => (intHitW_outside hs hstep J3 hI).2.2 0 rfl)
      · exact Or.inl rfl
      · exact absurd (hq1_int a₂ hi ha12.symm (hwa 2).symm) (fun hI => (intHitW_outside hs hstep J3 hI).2.2 2 rfl)
      · exact Or.inr rfl
      · exact absurd (by simp [S, hq1_int b hi hb1 hbw]) hb_notS
    · -- p23 = p2w'
      change branch i ∈ (liftWalk p2w').support at hi
      rw [liftWalk_support] at hi
      fin_cases i
      · exact absurd hi ha0_not2w
      · exact absurd (by simp [S]) (hp2w'_notS a₁ hi)
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd hi hb_not2w
    · -- p24 = pb2'.reverse
      change branch i ∈ (liftWalk pb2').reverse.support at hi
      rw [mem_support_reverse_iff, liftWalk_support] at hi
      fin_cases i
      · exact absurd hi ha0_notb2
      · exact absurd (by simp [S]) (hpb2'_notS a₁ hi)
      · exact Or.inl rfl
      · exact absurd hi hw_notb2
      · exact Or.inr rfl
    · -- p34 = pbw'.reverse
      change branch i ∈ (liftWalk pbw').reverse.support at hi
      rw [mem_support_reverse_iff, liftWalk_support] at hi
      fin_cases i
      · exact absurd hi ha0_notbw
      · exact absurd (by simp [S]) (hpbw'_notS a₁ hi)
      · exact absurd hi ha2_notbw
      · exact Or.inl rfl
      · exact Or.inr rfl
  · intro x y c e hxy hce h1 h2 hne v hv hvx hvy hvce
    rcases fin5_C22B_lt hxy h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [hp_03, hp_04, hp_13, hp_23, hp_24, hp_34] at hv
    · -- x=0, y=3 (q₀)
      change v ∈ q₀.support at hv
      have hvI : v ∈ intHitW J3 := hq0_int v hv hvx hvy
      rcases fin5_C22B_lt hce h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [hp_03, hp_04, hp_13, hp_23, hp_24, hp_34] at hvce
      · exact hne.elim (fun h => h rfl) (fun h => h rfl)
      · change v ∈ (liftWalk pb0').reverse.support at hvce
        rw [mem_support_reverse_iff, liftWalk_support] at hvce
        exact hpb0'_notS v hvce (by simp [S, hvI])
      · change v ∈ q₁.support at hvce
        rw [hq₀s] at hv; rw [hq₁s] at hvce
        exact J3.int_disj ⟨0, r₀⟩ ⟨1, r₁⟩ (by simp) v hv hvx (hr₀.symm ▸ hvy) hvce
      · change v ∈ (liftWalk p2w').support at hvce
        rw [liftWalk_support] at hvce; exact hp2w'_notS v hvce (by simp [S, hvI])
      · change v ∈ (liftWalk pb2').reverse.support at hvce
        rw [mem_support_reverse_iff, liftWalk_support] at hvce; exact hpb2'_notS v hvce (by simp [S, hvI])
      · change v ∈ (liftWalk pbw').reverse.support at hvce
        rw [mem_support_reverse_iff, liftWalk_support] at hvce; exact hpbw'_notS v hvce (by simp [S, hvI])
    · -- x=0, y=4 (pb0'.reverse)
      change v ∈ (liftWalk pb0').reverse.support at hv
      rw [mem_support_reverse_iff, liftWalk_support] at hv
      rcases fin5_C22B_lt hce h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [hp_03, hp_04, hp_13, hp_23, hp_24, hp_34] at hvce
      · change v ∈ q₀.support at hvce
        by_cases hvw : v = w
        · exact hw_notb0 (hvw ▸ hv)
        · exact hpb0'_notS v hv (by simp [S, hq0_int v hvce hvx hvw])
      · exact hne.elim (fun h => h rfl) (fun h => h rfl)
      · change v ∈ q₁.support at hvce
        by_cases hva1 : v = a₁
        · exact hpb0'_notS a₁ (hva1 ▸ hv) (by simp [S])
        · by_cases hvw : v = w
          · exact hw_notb0 (hvw ▸ hv)
          · exact hpb0'_notS v hv (by simp [S, hq1_int v hvce hva1 hvw])
      · change v ∈ (liftWalk p2w').support at hvce; rw [liftWalk_support] at hvce
        exact d2w_b0 v hvce hv
      · change v ∈ (liftWalk pb2').reverse.support at hvce
        rw [mem_support_reverse_iff, liftWalk_support] at hvce
        exact hvy (db2_b0 v hvce hv)
      · change v ∈ (liftWalk pbw').reverse.support at hvce
        rw [mem_support_reverse_iff, liftWalk_support] at hvce
        exact hvy (dbw_b0 v hvce hv)
    · -- x=1, y=3 (q₁)
      change v ∈ q₁.support at hv
      have hvI : v ∈ intHitW J3 := hq1_int v hv hvx hvy
      rcases fin5_C22B_lt hce h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [hp_03, hp_04, hp_13, hp_23, hp_24, hp_34] at hvce
      · change v ∈ q₀.support at hvce
        rw [hq₁s] at hv; rw [hq₀s] at hvce
        exact J3.int_disj ⟨1, r₁⟩ ⟨0, r₀⟩ (by simp) v hv hvx (hr₁.symm ▸ hvy) hvce
      · change v ∈ (liftWalk pb0').reverse.support at hvce
        rw [mem_support_reverse_iff, liftWalk_support] at hvce; exact hpb0'_notS v hvce (by simp [S, hvI])
      · exact hne.elim (fun h => h rfl) (fun h => h rfl)
      · change v ∈ (liftWalk p2w').support at hvce; rw [liftWalk_support] at hvce
        exact hp2w'_notS v hvce (by simp [S, hvI])
      · change v ∈ (liftWalk pb2').reverse.support at hvce
        rw [mem_support_reverse_iff, liftWalk_support] at hvce; exact hpb2'_notS v hvce (by simp [S, hvI])
      · change v ∈ (liftWalk pbw').reverse.support at hvce
        rw [mem_support_reverse_iff, liftWalk_support] at hvce; exact hpbw'_notS v hvce (by simp [S, hvI])
    · -- x=2, y=3 (p2w')
      change v ∈ (liftWalk p2w').support at hv; rw [liftWalk_support] at hv
      rcases fin5_C22B_lt hce h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [hp_03, hp_04, hp_13, hp_23, hp_24, hp_34] at hvce
      · change v ∈ q₀.support at hvce
        by_cases hva0 : v = a₀
        · exact ha0_not2w (hva0 ▸ hv)
        · exact hp2w'_notS v hv (by simp [S, hq0_int v hvce hva0 hvy])
      · change v ∈ (liftWalk pb0').reverse.support at hvce
        rw [mem_support_reverse_iff, liftWalk_support] at hvce
        exact d2w_b0 v hv hvce
      · change v ∈ q₁.support at hvce
        by_cases hva1 : v = a₁
        · exact hp2w'_notS a₁ (hva1 ▸ hv) (by simp [S])
        · exact hp2w'_notS v hv (by simp [S, hq1_int v hvce hva1 hvy])
      · exact hne.elim (fun h => h rfl) (fun h => h rfl)
      · change v ∈ (liftWalk pb2').reverse.support at hvce
        rw [mem_support_reverse_iff, liftWalk_support] at hvce
        exact hvx (d2w_b2 v hv hvce)
      · change v ∈ (liftWalk pbw').reverse.support at hvce
        rw [mem_support_reverse_iff, liftWalk_support] at hvce
        exact hvy (d2w_bw v hv hvce)
    · -- x=2, y=4 (pb2'.reverse)
      change v ∈ (liftWalk pb2').reverse.support at hv
      rw [mem_support_reverse_iff, liftWalk_support] at hv
      rcases fin5_C22B_lt hce h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [hp_03, hp_04, hp_13, hp_23, hp_24, hp_34] at hvce
      · change v ∈ q₀.support at hvce
        by_cases hva0 : v = a₀
        · exact ha0_notb2 (hva0 ▸ hv)
        · by_cases hvw : v = w
          · exact hw_notb2 (hvw ▸ hv)
          · exact hpb2'_notS v hv (by simp [S, hq0_int v hvce hva0 hvw])
      · change v ∈ (liftWalk pb0').reverse.support at hvce
        rw [mem_support_reverse_iff, liftWalk_support] at hvce
        exact hvy (db2_b0 v hv hvce)
      · change v ∈ q₁.support at hvce
        by_cases hva1 : v = a₁
        · exact hpb2'_notS a₁ (hva1 ▸ hv) (by simp [S])
        · by_cases hvw : v = w
          · exact hw_notb2 (hvw ▸ hv)
          · exact hpb2'_notS v hv (by simp [S, hq1_int v hvce hva1 hvw])
      · change v ∈ (liftWalk p2w').support at hvce; rw [liftWalk_support] at hvce
        exact hvx (d2w_b2 v hvce hv)
      · exact hne.elim (fun h => h rfl) (fun h => h rfl)
      · change v ∈ (liftWalk pbw').reverse.support at hvce
        rw [mem_support_reverse_iff, liftWalk_support] at hvce
        exact hvy (db2_bw v hv hvce)
    · -- x=3, y=4 (pbw'.reverse)
      change v ∈ (liftWalk pbw').reverse.support at hv
      rw [mem_support_reverse_iff, liftWalk_support] at hv
      rcases fin5_C22B_lt hce h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [hp_03, hp_04, hp_13, hp_23, hp_24, hp_34] at hvce
      · change v ∈ q₀.support at hvce
        by_cases hva0 : v = a₀
        · exact ha0_notbw (hva0 ▸ hv)
        · exact hpbw'_notS v hv (by simp [S, hq0_int v hvce hva0 hvx])
      · change v ∈ (liftWalk pb0').reverse.support at hvce
        rw [mem_support_reverse_iff, liftWalk_support] at hvce
        exact hvy (dbw_b0 v hv hvce)
      · change v ∈ q₁.support at hvce
        by_cases hva1 : v = a₁
        · exact hpbw'_notS a₁ (hva1 ▸ hv) (by simp [S])
        · exact hpbw'_notS v hv (by simp [S, hq1_int v hvce hva1 hvx])
      · change v ∈ (liftWalk p2w').support at hvce; rw [liftWalk_support] at hvce
        exact hvx (d2w_bw v hvce hv)
      · change v ∈ (liftWalk pb2').reverse.support at hvce
        rw [mem_support_reverse_iff, liftWalk_support] at hvce
        exact hvy (db2_bw v hvce hv)
      · exact hne.elim (fun h => h rfl) (fun h => h rfl)

omit [Fintype V] in
private lemma unavoidable_222_all3 {l : ℕ} {s₀ : State V} {A : Finset V}
    {G : SimpleGraph V} {K : List V} {w : V}
    (h₀ : Valid s₀) (hK₀ : s₀.K = []) (hder : Derives l s₀ ⟨A, G, K⟩)
    (hwA : w ∈ A) (hwK : w ∉ K) (hadj : ∀ v ∈ K, G.Adj w v)
    (u₀ u₁ u₂ : V) (J : Joined ⟨A, G, w :: K⟩ ![u₀, u₁, u₂] ![2, 2, 2])
    (h0 : ∃ r, J.tgt 0 r = w) (h1 : ∃ r, J.tgt 1 r = w) (h2 : ∃ r, J.tgt 2 r = w) :
    HasC22 s₀.G u₀ u₁ u₂ := by
  have hstep := Step.add A G K w hwA hwK hadj
  have hs := derives_valid h₀ hder
  obtain ⟨r₀, hr₀⟩ := h0; obtain ⟨r₁, hr₁⟩ := h1; obtain ⟨r₂, hr₂⟩ := h2
  have hu01 : u₀ ≠ u₁ := J.u_inj.ne (by decide : (0 : Fin 3) ≠ 1)
  have hu02 : u₀ ≠ u₂ := J.u_inj.ne (by decide : (0 : Fin 3) ≠ 2)
  have hu12 : u₁ ≠ u₂ := J.u_inj.ne (by decide : (1 : Fin 3) ≠ 2)
  have hw_ne : ∀ i : Fin 3, w ≠ ![u₀, u₁, u₂] i := fun i h =>
    (J.u_out i).2 (h ▸ List.mem_cons_self)
  let S : Finset V := insert w (intHitW J)
  have hS_out : ∀ x ∈ S, x ∈ A ∧ x ∉ K := by
    intro x hx
    simp only [S, Finset.mem_insert] at hx
    rcases hx with rfl | hx
    · exact ⟨hwA, hwK⟩
    · exact (intHitW_outside hs hstep J hx).1
  have hderS := derives_deleteVerts hder hS_out
  have h₀S := valid_deleteVerts_empty h₀ hK₀ S
  obtain ⟨J', _⟩ := joined_restrict_surviving hs hstep J id Function.injective_id
    ![1, 1, 1]
    (by intro j; fin_cases j <;> exact le_sub_ite_one (by decide))
    S
    (by
      intro x hx
      simp only [S, Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl hx)
  obtain ⟨b, pb0', pb1', pb2', hb0, hb1, hb2, hpb0', hpb1', hpb2',
    h1b0, h2b0, h0b1, h2b1, h0b2, h1b2, d01, d02, d12⟩ :=
    unavoidable_111 l _ _ h₀S hK₀ hderS u₀ u₁ u₂ J'
  have hpb0'_notS := deleteVerts_walk_not_mem_of_ne pb0' hb0
  have hpb1'_notS := deleteVerts_walk_not_mem_of_ne pb1' hb1
  have hpb2'_notS := deleteVerts_walk_not_mem_of_ne pb2' hb2
  have hb_notS : b ∉ S := hpb0'_notS b (Walk.start_mem_support pb0')
  have hbw : b ≠ w := fun h => hb_notS (by simp [S, h])
  let q₀ : s₀.G.Walk u₀ w := hitWPathInOrig h₀ hder hstep J hr₀
  have hq₀s : q₀.support = (J.path 0 r₀).support := hitWPathInOrig_support h₀ hder hstep J hr₀
  let q₁ : s₀.G.Walk u₁ w := hitWPathInOrig h₀ hder hstep J hr₁
  have hq₁s : q₁.support = (J.path 1 r₁).support := hitWPathInOrig_support h₀ hder hstep J hr₁
  let q₂ : s₀.G.Walk u₂ w := hitWPathInOrig h₀ hder hstep J hr₂
  have hq₂s : q₂.support = (J.path 2 r₂).support := hitWPathInOrig_support h₀ hder hstep J hr₂
  let branch : Fin 5 ↪ V := mkEmb5 u₀ u₁ u₂ b w
    hu01 hu02 hb0.symm (hw_ne 0).symm
    hu12 hb1.symm (hw_ne 1).symm
    hb2.symm (hw_ne 2).symm hbw
  let H : SimpleGraph (Fin 5) :=
    (⊤ : SimpleGraph (Fin 5)).deleteEdges {s(0, 1), s(0, 2), s(1, 2), s(3, 4)}
  let p03 : s₀.G.Walk (branch 0) (branch 3) := (liftWalk pb0').reverse
  let p13 : s₀.G.Walk (branch 1) (branch 3) := (liftWalk pb1').reverse
  let p23 : s₀.G.Walk (branch 2) (branch 3) := (liftWalk pb2').reverse
  let p04 : s₀.G.Walk (branch 0) (branch 4) := q₀
  let p14 : s₀.G.Walk (branch 1) (branch 4) := q₁
  let p24 : s₀.G.Walk (branch 2) (branch 4) := q₂
  let path : ∀ x y : Fin 5, x < y → H.Adj x y → s₀.G.Walk (branch x) (branch y) :=
    fun x y hlt hadjH =>
      if h : x = 0 ∧ y = 3 then walkCast (by rw [h.1]) (by rw [h.2]) p03
      else if h : x = 0 ∧ y = 4 then walkCast (by rw [h.1]) (by rw [h.2]) p04
      else if h : x = 1 ∧ y = 3 then walkCast (by rw [h.1]) (by rw [h.2]) p13
      else if h : x = 1 ∧ y = 4 then walkCast (by rw [h.1]) (by rw [h.2]) p14
      else if h : x = 2 ∧ y = 3 then walkCast (by rw [h.1]) (by rw [h.2]) p23
      else if h : x = 2 ∧ y = 4 then walkCast (by rw [h.1]) (by rw [h.2]) p24
      else absurd (fin5_K23_lt hlt hadjH) (by rintro (h | h | h | h | h | h) <;> contradiction)
  have hp_03 : ∀ hlt h, path 0 3 hlt h = p03 := fun _ _ => by dsimp only [path]; rw [dif_pos ⟨rfl, rfl⟩]; rfl
  have hp_04 : ∀ hlt h, path 0 4 hlt h = p04 := fun _ _ => by dsimp only [path]; rw [dif_neg (by decide), dif_pos ⟨rfl, rfl⟩]; rfl
  have hp_13 : ∀ hlt h, path 1 3 hlt h = p13 := fun _ _ => by dsimp only [path]; rw [dif_neg (by decide), dif_neg (by decide), dif_pos ⟨rfl, rfl⟩]; rfl
  have hp_14 : ∀ hlt h, path 1 4 hlt h = p14 := fun _ _ => by dsimp only [path]; rw [dif_neg (by decide), dif_neg (by decide), dif_neg (by decide), dif_pos ⟨rfl, rfl⟩]; rfl
  have hp_23 : ∀ hlt h, path 2 3 hlt h = p23 := fun _ _ => by dsimp only [path]; rw [dif_neg (by decide), dif_neg (by decide), dif_neg (by decide), dif_neg (by decide), dif_pos ⟨rfl, rfl⟩]; rfl
  have hp_24 : ∀ hlt h, path 2 4 hlt h = p24 := fun _ _ => by dsimp only [path]; rw [dif_neg (by decide), dif_neg (by decide), dif_neg (by decide), dif_neg (by decide), dif_neg (by decide), dif_pos ⟨rfl, rfl⟩]; rfl
  have hq0_int : ∀ v ∈ q₀.support, v ≠ u₀ → v ≠ w → v ∈ intHitW J :=
    fun v hv h1 h2 => hitWPathInOrig_int_mem h₀ hder hstep J hr₀ hv h1 h2
  have hq1_int : ∀ v ∈ q₁.support, v ≠ u₁ → v ≠ w → v ∈ intHitW J :=
    fun v hv h1 h2 => hitWPathInOrig_int_mem h₀ hder hstep J hr₁ hv h1 h2
  have hq2_int : ∀ v ∈ q₂.support, v ≠ u₂ → v ≠ w → v ∈ intHitW J :=
    fun v hv h1 h2 => hitWPathInOrig_int_mem h₀ hder hstep J hr₂ hv h1 h2
  refine ⟨branch, 3, 4, by decide, by decide, rfl, rfl, rfl, path, ?_, ?_, ?_⟩
  · intro x y hlt hadjH
    rcases fin5_K23_lt hlt hadjH with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [hp_03, hp_04, hp_13, hp_14, hp_23, hp_24] at *
    · exact (liftWalk_isPath hpb0').reverse
    · exact hitWPathInOrig_isPath h₀ hder hstep J hr₀
    · exact (liftWalk_isPath hpb1').reverse
    · exact hitWPathInOrig_isPath h₀ hder hstep J hr₁
    · exact (liftWalk_isPath hpb2').reverse
    · exact hitWPathInOrig_isPath h₀ hder hstep J hr₂
  · intro x y hlt hadjH i hi
    rcases fin5_K23_lt hlt hadjH with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [hp_03, hp_04, hp_13, hp_14, hp_23, hp_24] at *
    · change branch i ∈ (liftWalk pb0').reverse.support at hi
      rw [mem_support_reverse_iff, liftWalk_support] at hi
      fin_cases i
      · exact Or.inl rfl
      · exact absurd hi h1b0
      · exact absurd hi h2b0
      · exact Or.inr rfl
      · exact absurd (by simp [S]) (hpb0'_notS w hi)
    · change branch i ∈ q₀.support at hi
      fin_cases i
      · exact Or.inl rfl
      · exact absurd (hq0_int u₁ hi hu01.symm (hw_ne 1).symm) (fun hI => (intHitW_outside hs hstep J hI).2.2 1 rfl)
      · exact absurd (hq0_int u₂ hi hu02.symm (hw_ne 2).symm) (fun hI => (intHitW_outside hs hstep J hI).2.2 2 rfl)
      · exact absurd (by simp [S, hq0_int b hi hb0 hbw]) hb_notS
      · exact Or.inr rfl
    · change branch i ∈ (liftWalk pb1').reverse.support at hi
      rw [mem_support_reverse_iff, liftWalk_support] at hi
      fin_cases i
      · exact absurd hi h0b1
      · exact Or.inl rfl
      · exact absurd hi h2b1
      · exact Or.inr rfl
      · exact absurd (by simp [S]) (hpb1'_notS w hi)
    · change branch i ∈ q₁.support at hi
      fin_cases i
      · exact absurd (hq1_int u₀ hi hu01 (hw_ne 0).symm) (fun hI => (intHitW_outside hs hstep J hI).2.2 0 rfl)
      · exact Or.inl rfl
      · exact absurd (hq1_int u₂ hi hu12.symm (hw_ne 2).symm) (fun hI => (intHitW_outside hs hstep J hI).2.2 2 rfl)
      · exact absurd (by simp [S, hq1_int b hi hb1 hbw]) hb_notS
      · exact Or.inr rfl
    · change branch i ∈ (liftWalk pb2').reverse.support at hi
      rw [mem_support_reverse_iff, liftWalk_support] at hi
      fin_cases i
      · exact absurd hi h0b2
      · exact absurd hi h1b2
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd (by simp [S]) (hpb2'_notS w hi)
    · change branch i ∈ q₂.support at hi
      fin_cases i
      · exact absurd (hq2_int u₀ hi hu02 (hw_ne 0).symm) (fun hI => (intHitW_outside hs hstep J hI).2.2 0 rfl)
      · exact absurd (hq2_int u₁ hi hu12 (hw_ne 1).symm) (fun hI => (intHitW_outside hs hstep J hI).2.2 1 rfl)
      · exact Or.inl rfl
      · exact absurd (by simp [S, hq2_int b hi hb2 hbw]) hb_notS
      · exact Or.inr rfl
  · intro x y c e hxy hce h1 h2 hne v hv hvx hvy hvce
    rcases fin5_K23_lt hxy h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [hp_03, hp_04, hp_13, hp_14, hp_23, hp_24] at hv
    · -- x=0, y=3 (pb0')
      change v ∈ (liftWalk pb0').reverse.support at hv
      rw [mem_support_reverse_iff, liftWalk_support] at hv
      rcases fin5_K23_lt hce h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [hp_03, hp_04, hp_13, hp_14, hp_23, hp_24] at hvce
      · exact hne.elim (fun h => h rfl) (fun h => h rfl)
      · change v ∈ q₀.support at hvce
        by_cases hvw : v = w
        · exact hpb0'_notS w (hvw ▸ hv) (by simp [S])
        · exact hpb0'_notS v hv (by simp [S, hq0_int v hvce hvx hvw])
      · change v ∈ (liftWalk pb1').reverse.support at hvce
        rw [mem_support_reverse_iff, liftWalk_support] at hvce
        exact hvy (d01 v hv hvce)
      · change v ∈ q₁.support at hvce
        by_cases hvu1 : v = u₁
        · exact h1b0 (hvu1 ▸ hv)
        · by_cases hvw : v = w
          · exact hpb0'_notS w (hvw ▸ hv) (by simp [S])
          · exact hpb0'_notS v hv (by simp [S, hq1_int v hvce hvu1 hvw])
      · change v ∈ (liftWalk pb2').reverse.support at hvce
        rw [mem_support_reverse_iff, liftWalk_support] at hvce
        exact hvy (d02 v hv hvce)
      · change v ∈ q₂.support at hvce
        by_cases hvu2 : v = u₂
        · exact h2b0 (hvu2 ▸ hv)
        · by_cases hvw : v = w
          · exact hpb0'_notS w (hvw ▸ hv) (by simp [S])
          · exact hpb0'_notS v hv (by simp [S, hq2_int v hvce hvu2 hvw])
    · -- x=0, y=4 (q₀)
      change v ∈ q₀.support at hv
      have hvI : v ∈ intHitW J := hq0_int v hv hvx hvy
      rcases fin5_K23_lt hce h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [hp_03, hp_04, hp_13, hp_14, hp_23, hp_24] at hvce
      · change v ∈ (liftWalk pb0').reverse.support at hvce
        rw [mem_support_reverse_iff, liftWalk_support] at hvce; exact hpb0'_notS v hvce (by simp [S, hvI])
      · exact hne.elim (fun h => h rfl) (fun h => h rfl)
      · change v ∈ (liftWalk pb1').reverse.support at hvce
        rw [mem_support_reverse_iff, liftWalk_support] at hvce; exact hpb1'_notS v hvce (by simp [S, hvI])
      · change v ∈ q₁.support at hvce
        rw [hq₀s] at hv; rw [hq₁s] at hvce
        exact J.int_disj ⟨0, r₀⟩ ⟨1, r₁⟩ (by simp) v hv hvx (hr₀.symm ▸ hvy) hvce
      · change v ∈ (liftWalk pb2').reverse.support at hvce
        rw [mem_support_reverse_iff, liftWalk_support] at hvce; exact hpb2'_notS v hvce (by simp [S, hvI])
      · change v ∈ q₂.support at hvce
        rw [hq₀s] at hv; rw [hq₂s] at hvce
        exact J.int_disj ⟨0, r₀⟩ ⟨2, r₂⟩ (by simp) v hv hvx (hr₀.symm ▸ hvy) hvce
    · -- x=1, y=3 (pb1')
      change v ∈ (liftWalk pb1').reverse.support at hv
      rw [mem_support_reverse_iff, liftWalk_support] at hv
      rcases fin5_K23_lt hce h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [hp_03, hp_04, hp_13, hp_14, hp_23, hp_24] at hvce
      · change v ∈ (liftWalk pb0').reverse.support at hvce
        rw [mem_support_reverse_iff, liftWalk_support] at hvce
        exact hvy (d01 v hvce hv)
      · change v ∈ q₀.support at hvce
        by_cases hvu0 : v = u₀
        · exact h0b1 (hvu0 ▸ hv)
        · by_cases hvw : v = w
          · exact hpb1'_notS w (hvw ▸ hv) (by simp [S])
          · exact hpb1'_notS v hv (by simp [S, hq0_int v hvce hvu0 hvw])
      · exact hne.elim (fun h => h rfl) (fun h => h rfl)
      · change v ∈ q₁.support at hvce
        by_cases hvw : v = w
        · exact hpb1'_notS w (hvw ▸ hv) (by simp [S])
        · exact hpb1'_notS v hv (by simp [S, hq1_int v hvce hvx hvw])
      · change v ∈ (liftWalk pb2').reverse.support at hvce
        rw [mem_support_reverse_iff, liftWalk_support] at hvce
        exact hvy (d12 v hv hvce)
      · change v ∈ q₂.support at hvce
        by_cases hvu2 : v = u₂
        · exact h2b1 (hvu2 ▸ hv)
        · by_cases hvw : v = w
          · exact hpb1'_notS w (hvw ▸ hv) (by simp [S])
          · exact hpb1'_notS v hv (by simp [S, hq2_int v hvce hvu2 hvw])
    · -- x=1, y=4 (q₁)
      change v ∈ q₁.support at hv
      have hvI : v ∈ intHitW J := hq1_int v hv hvx hvy
      rcases fin5_K23_lt hce h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [hp_03, hp_04, hp_13, hp_14, hp_23, hp_24] at hvce
      · change v ∈ (liftWalk pb0').reverse.support at hvce
        rw [mem_support_reverse_iff, liftWalk_support] at hvce; exact hpb0'_notS v hvce (by simp [S, hvI])
      · change v ∈ q₀.support at hvce
        rw [hq₁s] at hv; rw [hq₀s] at hvce
        exact J.int_disj ⟨1, r₁⟩ ⟨0, r₀⟩ (by simp) v hv hvx (hr₁.symm ▸ hvy) hvce
      · change v ∈ (liftWalk pb1').reverse.support at hvce
        rw [mem_support_reverse_iff, liftWalk_support] at hvce; exact hpb1'_notS v hvce (by simp [S, hvI])
      · exact hne.elim (fun h => h rfl) (fun h => h rfl)
      · change v ∈ (liftWalk pb2').reverse.support at hvce
        rw [mem_support_reverse_iff, liftWalk_support] at hvce; exact hpb2'_notS v hvce (by simp [S, hvI])
      · change v ∈ q₂.support at hvce
        rw [hq₁s] at hv; rw [hq₂s] at hvce
        exact J.int_disj ⟨1, r₁⟩ ⟨2, r₂⟩ (by simp) v hv hvx (hr₁.symm ▸ hvy) hvce
    · -- x=2, y=3 (pb2')
      change v ∈ (liftWalk pb2').reverse.support at hv
      rw [mem_support_reverse_iff, liftWalk_support] at hv
      rcases fin5_K23_lt hce h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [hp_03, hp_04, hp_13, hp_14, hp_23, hp_24] at hvce
      · change v ∈ (liftWalk pb0').reverse.support at hvce
        rw [mem_support_reverse_iff, liftWalk_support] at hvce
        exact hvy (d02 v hvce hv)
      · change v ∈ q₀.support at hvce
        by_cases hvu0 : v = u₀
        · exact h0b2 (hvu0 ▸ hv)
        · by_cases hvw : v = w
          · exact hpb2'_notS w (hvw ▸ hv) (by simp [S])
          · exact hpb2'_notS v hv (by simp [S, hq0_int v hvce hvu0 hvw])
      · change v ∈ (liftWalk pb1').reverse.support at hvce
        rw [mem_support_reverse_iff, liftWalk_support] at hvce
        exact hvy (d12 v hvce hv)
      · change v ∈ q₁.support at hvce
        by_cases hvu1 : v = u₁
        · exact h1b2 (hvu1 ▸ hv)
        · by_cases hvw : v = w
          · exact hpb2'_notS w (hvw ▸ hv) (by simp [S])
          · exact hpb2'_notS v hv (by simp [S, hq1_int v hvce hvu1 hvw])
      · exact hne.elim (fun h => h rfl) (fun h => h rfl)
      · change v ∈ q₂.support at hvce
        by_cases hvw : v = w
        · exact hpb2'_notS w (hvw ▸ hv) (by simp [S])
        · exact hpb2'_notS v hv (by simp [S, hq2_int v hvce hvx hvw])
    · -- x=2, y=4 (q₂)
      change v ∈ q₂.support at hv
      have hvI : v ∈ intHitW J := hq2_int v hv hvx hvy
      rcases fin5_K23_lt hce h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [hp_03, hp_04, hp_13, hp_14, hp_23, hp_24] at hvce
      · change v ∈ (liftWalk pb0').reverse.support at hvce
        rw [mem_support_reverse_iff, liftWalk_support] at hvce; exact hpb0'_notS v hvce (by simp [S, hvI])
      · change v ∈ q₀.support at hvce
        rw [hq₂s] at hv; rw [hq₀s] at hvce
        exact J.int_disj ⟨2, r₂⟩ ⟨0, r₀⟩ (by simp) v hv hvx (hr₂.symm ▸ hvy) hvce
      · change v ∈ (liftWalk pb1').reverse.support at hvce
        rw [mem_support_reverse_iff, liftWalk_support] at hvce; exact hpb1'_notS v hvce (by simp [S, hvI])
      · change v ∈ q₁.support at hvce
        rw [hq₂s] at hv; rw [hq₁s] at hvce
        exact J.int_disj ⟨2, r₂⟩ ⟨1, r₁⟩ (by simp) v hv hvx (hr₂.symm ▸ hvy) hvce
      · change v ∈ (liftWalk pb2').reverse.support at hvce
        rw [mem_support_reverse_iff, liftWalk_support] at hvce; exact hpb2'_notS v hvce (by simp [S, hvI])
      · exact hne.elim (fun h => h rfl) (fun h => h rfl)

omit [Fintype V] in
/-- Config 5 (`C_2(2)`): `(2, 2, 2)`-joined implies `HasC22 s₀.G u₀ u₁ u₂`. -/
lemma unavoidable_222 :
    ∀ (l : ℕ) (s₀ s : State V), Valid s₀ → s₀.K = [] → Derives l s₀ s →
      ∀ (u₀ u₁ u₂ : V), Joined s ![u₀, u₁, u₂] ![2, 2, 2] →
        HasC22 s₀.G u₀ u₁ u₂ := by
  intro l
  induction l with
  | zero =>
    intro s₀ s _ hK₀ hder u₀ u₁ u₂ J
    cases hder
    have hmem := J.tgt_mem 0 ⟨0, by decide⟩
    rw [hK₀] at hmem; cases hmem
  | succ l ih =>
    intro s₀ s' h₀ hK₀ hder u₀ u₁ u₂ J
    cases hder with
    | snoc hder hstep =>
      cases hstep with
      | del A G v₁ K' hno =>
        obtain ⟨J'⟩ := joined_of_step_del (derives_valid h₀ hder) (Step.del A G v₁ K' hno) J
        exact ih s₀ _ h₀ hK₀ hder u₀ u₁ u₂ J'
      | add A G K w hwA hwK hadj =>
        have hstep := Step.add A G K w hwA hwK hadj
        have hs := derives_valid h₀ hder
        by_cases h0 : ∃ r, J.tgt 0 r = w <;>
        by_cases h1 : ∃ r, J.tgt 1 r = w <;>
        by_cases h2 : ∃ r, J.tgt 2 r = w
        · exact unavoidable_222_all3 h₀ hK₀ hder hwA hwK hadj u₀ u₁ u₂ J h0 h1 h2
        · -- U' = {0, 1}
          exact unavoidable_222_pair01 h₀ hK₀ hder hwA hwK hadj u₀ u₁ u₂ J h0 h1 h2
        · -- U' = {0, 2}: swap 1 and 2
          let Jp := joinedPerm3 J (Equiv.swap (1 : Fin 3) 2)
          have huf : (![u₀, u₁, u₂] ∘ Equiv.swap (1 : Fin 3) 2) = ![u₀, u₂, u₁] := by
            ext j; fin_cases j <;> rfl
          have hnf : (![2, 2, 2] ∘ Equiv.swap (1 : Fin 3) 2) = ![2, 2, 2] := by
            ext j; fin_cases j <;> rfl
          let Jp' : Joined ⟨A, G, w :: K⟩ ![u₀, u₂, u₁] ![2, 2, 2] := huf ▸ hnf ▸ Jp
          have h0' : ∃ r, Jp'.tgt 0 r = w := (joined_cast_tgt_exists huf hnf Jp 0 w).mpr h0
          have h1' : ∃ r, Jp'.tgt 1 r = w := (joined_cast_tgt_exists huf hnf Jp 1 w).mpr h2
          have h2' : ¬ ∃ r, Jp'.tgt 2 r = w := fun h => h1 ((joined_cast_tgt_exists huf hnf Jp 2 w).mp h)
          have hc := unavoidable_222_pair01 h₀ hK₀ hder hwA hwK hadj u₀ u₂ u₁ Jp' h0' h1' h2'
          have hp := hasC22_perm (Equiv.swap (1 : Fin 5) 2) (fun i => by fin_cases i <;> decide) hc
          simpa [show (Equiv.swap (1 : Fin 5) 2) 0 = 0 by decide] using hp
        · -- Only 0 hits w
          have hle1 := hle1_of_not_two_3 J (fun h => h1 h.2) (fun h => h2 h.2) (fun h => h1 h.1)
          obtain ⟨J'⟩ := joined_of_step_add_le_one hs hstep
            (fun i => by fin_cases i; exact ⟨1, by decide, le_rfl⟩; exact ⟨0, by decide, le_rfl⟩; exact ⟨0, by decide, le_rfl⟩)
            J hle1
          exact ih s₀ _ h₀ hK₀ hder u₀ u₁ u₂ J'
        · -- U' = {1, 2}: swap 0 and 2
          let Jp := joinedPerm3 J (Equiv.swap (0 : Fin 3) 2)
          have huf : (![u₀, u₁, u₂] ∘ Equiv.swap (0 : Fin 3) 2) = ![u₂, u₁, u₀] := by
            ext j; fin_cases j <;> rfl
          have hnf : (![2, 2, 2] ∘ Equiv.swap (0 : Fin 3) 2) = ![2, 2, 2] := by
            ext j; fin_cases j <;> rfl
          let Jp' : Joined ⟨A, G, w :: K⟩ ![u₂, u₁, u₀] ![2, 2, 2] := huf ▸ hnf ▸ Jp
          have h0' : ∃ r, Jp'.tgt 0 r = w := (joined_cast_tgt_exists huf hnf Jp 0 w).mpr h2
          have h1' : ∃ r, Jp'.tgt 1 r = w := (joined_cast_tgt_exists huf hnf Jp 1 w).mpr h1
          have h2' : ¬ ∃ r, Jp'.tgt 2 r = w := fun h => h0 ((joined_cast_tgt_exists huf hnf Jp 2 w).mp h)
          have hc := unavoidable_222_pair01 h₀ hK₀ hder hwA hwK hadj u₂ u₁ u₀ Jp' h0' h1' h2'
          have hp := hasC22_perm (Equiv.swap (0 : Fin 5) 2) (fun i => by fin_cases i <;> decide) hc
          simpa [show (Equiv.swap (0 : Fin 5) 2) 1 = 1 by decide] using hp
        · -- Only 1 hits w
          have hle1 := hle1_of_not_two_3 J (fun h => h0 h.1) (fun h => h0 h.1) (fun h => h2 h.2)
          obtain ⟨J'⟩ := joined_of_step_add_le_one hs hstep
            (fun i => by fin_cases i; exact ⟨1, by decide, le_rfl⟩; exact ⟨0, by decide, le_rfl⟩; exact ⟨0, by decide, le_rfl⟩)
            J hle1
          exact ih s₀ _ h₀ hK₀ hder u₀ u₁ u₂ J'
        · -- Only 2 hits w
          have hle1 := hle1_of_not_two_3 J (fun h => h0 h.1) (fun h => h0 h.1) (fun h => h1 h.1)
          obtain ⟨J'⟩ := joined_of_step_add_le_one hs hstep
            (fun i => by fin_cases i; exact ⟨1, by decide, le_rfl⟩; exact ⟨0, by decide, le_rfl⟩; exact ⟨0, by decide, le_rfl⟩)
            J hle1
          exact ih s₀ _ h₀ hK₀ hder u₀ u₁ u₂ J'
        · -- None hits w
          have hle1 := hle1_of_not_two_3 J (fun h => h0 h.1) (fun h => h0 h.1) (fun h => h1 h.1)
          obtain ⟨J'⟩ := joined_of_step_add_le_one hs hstep
            (fun i => by fin_cases i; exact ⟨1, by decide, le_rfl⟩; exact ⟨0, by decide, le_rfl⟩; exact ⟨0, by decide, le_rfl⟩)
            J hle1
          exact ih s₀ _ h₀ hK₀ hder u₀ u₁ u₂ J'

omit [Fintype V] in
/-- Config 6 (`C_1(3)` + edge `u₀u₁`): `(3, 3)`-joined with `s₀.G.Adj u₀ u₁` yields `TK_5^-`. -/
lemma unavoidable_33 :
    ∀ (l : ℕ) (s₀ s : State V), Valid s₀ → s₀.K = [] → Derives l s₀ s →
      ∀ (u₀ u₁ : V), s₀.G.Adj u₀ u₁ → Joined s ![u₀, u₁] ![3, 3] →
        ContainsSubdivision s₀.G ((⊤ : SimpleGraph (Fin 5)).deleteEdges {s(0, 1)}) := by
  intro l
  induction l with
  | zero =>
    intro s₀ s _ hK₀ hder u₀ u₁ _ J
    cases hder
    have hmem := J.tgt_mem 0 ⟨0, by decide⟩
    rw [hK₀] at hmem; cases hmem
  | succ l ih =>
    intro s₀ s' h₀ hK₀ hder u₀ u₁ hadj01 J
    cases hder with
    | snoc hder hstep =>
      cases hstep with
      | del A G v₁ K' hno =>
        obtain ⟨J'⟩ := joined_of_step_del (derives_valid h₀ hder) (Step.del A G v₁ K' hno) J
        exact ih s₀ _ h₀ hK₀ hder u₀ u₁ hadj01 J'
      | add A G K w hwA hwK hadj =>
        have hstep := Step.add A G K w hwA hwK hadj
        have hs := derives_valid h₀ hder
        by_cases hboth : (∃ r, J.tgt 0 r = w) ∧ (∃ r, J.tgt 1 r = w)
        · obtain ⟨⟨r₀, hr₀⟩, ⟨r₁, hr₁⟩⟩ := hboth
          have hu01 : u₀ ≠ u₁ := hadj01.ne
          have hw_ne : ∀ i : Fin 2, w ≠ ![u₀, u₁] i := fun i h =>
            (J.u_out i).2 (h ▸ List.mem_cons_self)
          let S : Finset V := intHitW J
          have hS_out : ∀ x ∈ S, x ∈ A ∧ x ∉ K := fun x hx =>
            (intHitW_outside hs hstep J hx).1
          have hderS := derives_deleteVerts hder hS_out
          have h₀S := valid_deleteVerts_empty h₀ hK₀ S
          obtain ⟨J_sub, hw_not_supp⟩ := joined_restrict_surviving hs hstep J id Function.injective_id
            ![2, 2]
            (by intro j; fin_cases j <;> exact le_sub_ite_one (by decide))
            S
            (fun x hx => Or.inl hx)
          have hsS : Valid ⟨A \ S, deleteVerts G S, K⟩ := derives_valid h₀S hderS
          have hK_ge2 : 2 ≤ K.length := joined_length_ge hsS J_sub 0
          have hw_notS : w ∉ S := fun hI => (intHitW_outside hs hstep J hI).2.1 rfl
          have hK_notS : ∀ v ∈ K, v ∉ S := fun v hv hI => (intHitW_outside hs hstep J hI).1.2 hv
          obtain ⟨J_hub⟩ := joined_append_hub hsS J_sub
            (Finset.mem_sdiff.mpr ⟨hwA, hw_notS⟩) hwK
            (fun i => by fin_cases i; exact hw_ne 0; exact hw_ne 1)
            hw_not_supp
            (fun v hv => ⟨hw_notS, hK_notS v hv, hadj v hv⟩)
            2 hK_ge2
          have huf : Fin.snoc (![u₀, u₁] ∘ id) w = ![u₀, u₁, w] := by ext j; fin_cases j <;> rfl
          have hnf : Fin.snoc ![2, 2] 2 = ![2, 2, 2] := by ext j; fin_cases j <;> rfl
          rw [huf, hnf] at J_hub
          obtain ⟨branch, a, b, hab, hnot3, hb0, hb1, hb2, paths, hp, hbr, hsep⟩ :=
            unavoidable_222 l _ _ h₀S hK₀ hderS u₀ u₁ w J_hub
          let H0 : SimpleGraph (Fin 5) :=
            (⊤ : SimpleGraph (Fin 5)).deleteEdges {s(0, 1), s(0, 2), s(1, 2), s(a, b)}
          let H1 : SimpleGraph (Fin 5) :=
            (⊤ : SimpleGraph (Fin 5)).deleteEdges {s(a, b)}
          -- Every vertex of branch avoids S = intHitW J (3 and 4 have incident edges in H0)
          have hbr_notS : ∀ i : Fin 5, branch i ∉ S := by
            intro i
            fin_cases i
            · change branch 0 ∉ S; rw [hb0]; exact fun hI => (intHitW_outside hs hstep J hI).2.2 0 rfl
            · change branch 1 ∉ S; rw [hb1]; exact fun hI => (intHitW_outside hs hstep J hI).2.2 1 rfl
            · change branch 2 ∉ S; rw [hb2]; exact hw_notS
            · -- i = 3: pick j ∈ {0, 1, 2} such that s(j, 3) ≠ s(a, b)
              have hex : ∃ j : Fin 5, j < 3 ∧ H0.Adj j 3 := by
                by_cases h0 : s((0 : Fin 5), 3) ≠ s(a, b)
                · exact ⟨0, by decide, deleteEdges_adj.mpr ⟨by decide, by simp [h0]⟩⟩
                · refine ⟨1, by decide, deleteEdges_adj.mpr ⟨by decide, ?_⟩⟩
                  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
                  refine ⟨by decide, by decide, by decide, ?_⟩
                  intro h1
                  have heq : s((0 : Fin 5), 3) = s(1, 3) := (not_not.mp h0).trans h1.symm
                  exact absurd heq (by decide)
              obtain ⟨j, hlt, hj⟩ := hex
              have hnot := deleteVerts_walk_not_mem_of_ne (paths j 3 hlt hj)
                (branch.injective.ne hlt.ne)
              exact hnot (branch 3) (Walk.end_mem_support _)
            · -- i = 4: pick j ∈ {0, 1, 2} such that s(j, 4) ≠ s(a, b)
              have hex : ∃ j : Fin 5, j < 4 ∧ H0.Adj j 4 := by
                by_cases h0 : s((0 : Fin 5), 4) ≠ s(a, b)
                · exact ⟨0, by decide, deleteEdges_adj.mpr ⟨by decide, by simp [h0]⟩⟩
                · refine ⟨1, by decide, deleteEdges_adj.mpr ⟨by decide, ?_⟩⟩
                  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
                  refine ⟨by decide, by decide, by decide, ?_⟩
                  intro h1
                  have heq : s((0 : Fin 5), 4) = s(1, 4) := (not_not.mp h0).trans h1.symm
                  exact absurd heq (by decide)
              obtain ⟨j, hlt, hj⟩ := hex
              have hnot := deleteVerts_walk_not_mem_of_ne (paths j 4 hlt hj)
                (branch.injective.ne hlt.ne)
              exact hnot (branch 4) (Walk.end_mem_support _)
          let q₀ : s₀.G.Walk u₀ w := hitWPathInOrig h₀ hder hstep J hr₀
          have hq₀s : q₀.support = (J.path 0 r₀).support := hitWPathInOrig_support h₀ hder hstep J hr₀
          let q₁ : s₀.G.Walk u₁ w := hitWPathInOrig h₀ hder hstep J hr₁
          have hq₁s : q₁.support = (J.path 1 r₁).support := hitWPathInOrig_support h₀ hder hstep J hr₁
          have hq0_int : ∀ v ∈ q₀.support, v ≠ u₀ → v ≠ w → v ∈ S :=
            fun v hv h1 h2 => hitWPathInOrig_int_mem h₀ hder hstep J hr₀ hv h1 h2
          have hq1_int : ∀ v ∈ q₁.support, v ≠ u₁ → v ≠ w → v ∈ S :=
            fun v hv h1 h2 => hitWPathInOrig_int_mem h₀ hder hstep J hr₁ hv h1 h2
          let p01 : s₀.G.Walk (branch 0) (branch 1) :=
            Walk.cons (show s₀.G.Adj (branch 0) (branch 1) by rw [hb0, hb1]; exact hadj01) Walk.nil
          let p02 : s₀.G.Walk (branch 0) (branch 2) := hb0.symm ▸ hb2.symm ▸ q₀
          let p12 : s₀.G.Walk (branch 1) (branch 2) := hb1.symm ▸ hb2.symm ▸ q₁
          have hp02_supp : p02.support = q₀.support := by
            dsimp only [p02]; cases hb0; cases hb2; rfl
          have hp12_supp : p12.support = q₁.support := by
            dsimp only [p12]; cases hb1; cases hb2; rfl
          have hH0_of_H1 : ∀ x y : Fin 5, H1.Adj x y → ¬ (x.val < 3 ∧ y.val < 3) → H0.Adj x y := by
            intro x y hxy hnot
            obtain ⟨hne, hnab⟩ := deleteEdges_adj.mp hxy
            refine deleteEdges_adj.mpr ⟨hne, ?_⟩
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
            refine ⟨?_, ?_, ?_, hnab⟩
            · intro h; rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hnot ⟨by decide, by decide⟩
            · intro h; rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hnot ⟨by decide, by decide⟩
            · intro h; rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hnot ⟨by decide, by decide⟩
          let fullPath : ∀ x y : Fin 5, x < y → H1.Adj x y → s₀.G.Walk (branch x) (branch y) :=
            fun x y hlt hxy =>
              if h01 : x = 0 ∧ y = 1 then walkCast (by rw [h01.1]) (by rw [h01.2]) p01
              else if h02 : x = 0 ∧ y = 2 then walkCast (by rw [h02.1]) (by rw [h02.2]) p02
              else if h12 : x = 1 ∧ y = 2 then walkCast (by rw [h12.1]) (by rw [h12.2]) p12
              else liftWalk (paths x y hlt (hH0_of_H1 x y hxy (fun htri => by
                rcases fin5_tri_lt hlt htri with h | h | h <;> contradiction)))
          have hf_01 : ∀ hlt h, fullPath 0 1 hlt h = p01 := fun _ _ => by dsimp only [fullPath]; rw [dif_pos ⟨rfl, rfl⟩]; rfl
          have hf_02 : ∀ hlt h, fullPath 0 2 hlt h = p02 := fun _ _ => by dsimp only [fullPath]; rw [dif_neg (by decide), dif_pos ⟨rfl, rfl⟩]; rfl
          have hf_12 : ∀ hlt h, fullPath 1 2 hlt h = p12 := fun _ _ => by dsimp only [fullPath]; rw [dif_neg (by decide), dif_neg (by decide), dif_pos ⟨rfl, rfl⟩]; rfl
          have hf_out : ∀ x y hlt hxy (hnot : ¬ (x.val < 3 ∧ y.val < 3)),
              fullPath x y hlt hxy = liftWalk (paths x y hlt (hH0_of_H1 x y hxy hnot)) := by
            intro x y hlt hxy hnot
            have hn01 : ¬ (x = 0 ∧ y = 1) := by rintro ⟨rfl, rfl⟩; exact hnot ⟨by decide, by decide⟩
            have hn02 : ¬ (x = 0 ∧ y = 2) := by rintro ⟨rfl, rfl⟩; exact hnot ⟨by decide, by decide⟩
            have hn12 : ¬ (x = 1 ∧ y = 2) := by rintro ⟨rfl, rfl⟩; exact hnot ⟨by decide, by decide⟩
            dsimp only [fullPath]
            rw [dif_neg hn01, dif_neg hn02, dif_neg hn12]
          -- Build ContainsSubdivision s₀.G H1, then relabel s(a,b) -> s(0,1)
          have hsub1 : ContainsSubdivision s₀.G H1 := by
            refine ⟨branch, fullPath, ?_, ?_, ?_⟩
            · intro x y hlt hxy
              by_cases htri : x.val < 3 ∧ y.val < 3
              · rcases fin5_tri_lt hlt htri with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · rw [hf_01 hlt hxy]; exact edge_isPath _
                · rw [hf_02 hlt hxy, Walk.isPath_def, hp02_supp]
                  exact (hitWPathInOrig_isPath h₀ hder hstep J hr₀).support_nodup
                · rw [hf_12 hlt hxy, Walk.isPath_def, hp12_supp]
                  exact (hitWPathInOrig_isPath h₀ hder hstep J hr₁).support_nodup
              · rw [hf_out x y hlt hxy htri]
                exact liftWalk_isPath (hp x y hlt _)
            · intro x y hlt hxy i hi
              by_cases htri : x.val < 3 ∧ y.val < 3
              · rcases fin5_tri_lt hlt htri with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · rw [hf_01 hlt hxy] at hi
                  simp only [p01, Walk.support_cons, Walk.support_nil,
                    List.mem_cons, List.not_mem_nil, or_false] at hi
                  rcases hi with h | h
                  · exact Or.inl (branch.injective h)
                  · exact Or.inr (branch.injective h)
                · rw [hf_02 hlt hxy, hp02_supp] at hi
                  by_cases h1 : branch i = u₀
                  · exact Or.inl (branch.injective (h1.trans hb0.symm))
                  · by_cases h2 : branch i = w
                    · exact Or.inr (branch.injective (h2.trans hb2.symm))
                    · exact absurd (hq0_int (branch i) hi h1 h2) (hbr_notS i)
                · rw [hf_12 hlt hxy, hp12_supp] at hi
                  by_cases h1 : branch i = u₁
                  · exact Or.inl (branch.injective (h1.trans hb1.symm))
                  · by_cases h2 : branch i = w
                    · exact Or.inr (branch.injective (h2.trans hb2.symm))
                    · exact absurd (hq1_int (branch i) hi h1 h2) (hbr_notS i)
              · rw [hf_out x y hlt hxy htri, liftWalk_support] at hi
                exact hbr x y hlt _ i hi
            · intro x y c e hxy hce h1 h2 hne v hv hvx hvy hvce
              by_cases ht1 : x.val < 3 ∧ y.val < 3
              · rcases fin5_tri_lt hxy ht1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · rw [hf_01 hxy h1] at hv
                  simp only [p01, Walk.support_cons, Walk.support_nil,
                    List.mem_cons, List.not_mem_nil, or_false] at hv
                  rcases hv with hv0 | hv1
                  · exact hvx hv0
                  · exact hvy hv1
                · -- x=0, y=2 (q₀)
                  rw [hf_02 hxy h1, hp02_supp] at hv
                  have hvS : v ∈ S := hq0_int v hv (hb0 ▸ hvx) (hb2 ▸ hvy)
                  by_cases ht2 : c.val < 3 ∧ e.val < 3
                  · rcases fin5_tri_lt hce ht2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                    · rw [hf_01 hce h2] at hvce
                      simp only [p01, Walk.support_cons, Walk.support_nil,
                        List.mem_cons, List.not_mem_nil, or_false] at hvce
                      rcases hvce with hv0 | hv1
                      · exact hbr_notS 0 (hv0 ▸ hvS)
                      · exact hbr_notS 1 (hv1 ▸ hvS)
                    · exact hne.elim (fun h => h rfl) (fun h => h rfl)
                    · rw [hf_12 hce h2, hp12_supp] at hvce
                      rw [hq₀s] at hv; rw [hq₁s] at hvce
                      exact J.int_disj ⟨0, r₀⟩ ⟨1, r₁⟩ (by simp) v hv (hb0 ▸ hvx) (hr₀.symm ▸ (hb2 ▸ hvy)) hvce
                  · rw [hf_out c e hce h2 ht2, liftWalk_support] at hvce
                    exact deleteVerts_walk_not_mem_of_ne (paths c e hce _)
                      (branch.injective.ne hce.ne) v hvce hvS
                · -- x=1, y=2 (q₁)
                  rw [hf_12 hxy h1, hp12_supp] at hv
                  have hvS : v ∈ S := hq1_int v hv (hb1 ▸ hvx) (hb2 ▸ hvy)
                  by_cases ht2 : c.val < 3 ∧ e.val < 3
                  · rcases fin5_tri_lt hce ht2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                    · rw [hf_01 hce h2] at hvce
                      simp only [p01, Walk.support_cons, Walk.support_nil,
                        List.mem_cons, List.not_mem_nil, or_false] at hvce
                      rcases hvce with hv0 | hv1
                      · exact hbr_notS 0 (hv0 ▸ hvS)
                      · exact hbr_notS 1 (hv1 ▸ hvS)
                    · rw [hf_02 hce h2, hp02_supp] at hvce
                      rw [hq₁s] at hv; rw [hq₀s] at hvce
                      exact J.int_disj ⟨1, r₁⟩ ⟨0, r₀⟩ (by simp) v hv (hb1 ▸ hvx) (hr₁.symm ▸ (hb2 ▸ hvy)) hvce
                    · exact hne.elim (fun h => h rfl) (fun h => h rfl)
                  · rw [hf_out c e hce h2 ht2, liftWalk_support] at hvce
                    exact deleteVerts_walk_not_mem_of_ne (paths c e hce _)
                      (branch.injective.ne hce.ne) v hvce hvS
              · -- (x, y) is an H0 edge (support avoids S!)
                rw [hf_out x y hxy h1 ht1, liftWalk_support] at hv
                have hv_notS : v ∉ S := deleteVerts_walk_not_mem_of_ne (paths x y hxy _)
                  (branch.injective.ne hxy.ne) v hv
                by_cases ht2 : c.val < 3 ∧ e.val < 3
                · rcases fin5_tri_lt hce ht2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · rw [hf_01 hce h2] at hvce
                    simp only [p01, Walk.support_cons, Walk.support_nil,
                      List.mem_cons, List.not_mem_nil, or_false] at hvce
                    rcases hvce with hv0 | hv1
                    · rcases hbr x y hxy _ 0 (hv0 ▸ hv) with rfl | rfl
                      · exact hvx hv0
                      · exact hvy hv0
                    · rcases hbr x y hxy _ 1 (hv1 ▸ hv) with rfl | rfl
                      · exact hvx hv1
                      · exact hvy hv1
                  · rw [hf_02 hce h2, hp02_supp] at hvce
                    by_cases h0' : v = u₀
                    · rcases hbr x y hxy _ 0 (hb0.symm ▸ h0' ▸ hv) with rfl | rfl
                      · exact hvx (h0'.trans hb0.symm)
                      · exact hvy (h0'.trans hb0.symm)
                    · by_cases h2' : v = w
                      · rcases hbr x y hxy _ 2 (hb2.symm ▸ h2' ▸ hv) with rfl | rfl
                        · exact hvx (h2'.trans hb2.symm)
                        · exact hvy (h2'.trans hb2.symm)
                      · exact hv_notS (hq0_int v hvce h0' h2')
                  · rw [hf_12 hce h2, hp12_supp] at hvce
                    by_cases h1' : v = u₁
                    · rcases hbr x y hxy _ 1 (hb1.symm ▸ h1' ▸ hv) with rfl | rfl
                      · exact hvx (h1'.trans hb1.symm)
                      · exact hvy (h1'.trans hb1.symm)
                    · by_cases h2' : v = w
                      · rcases hbr x y hxy _ 2 (hb2.symm ▸ h2' ▸ hv) with rfl | rfl
                        · exact hvx (h2'.trans hb2.symm)
                        · exact hvy (h2'.trans hb2.symm)
                      · exact hv_notS (hq1_int v hvce h1' h2')
                · rw [hf_out c e hce h2 ht2, liftWalk_support] at hvce
                  exact hsep x y c e hxy hce _ _ hne v hv hvx hvy hvce
          -- Relabel H1 = ⊤ \ {s(a,b)} to ⊤ \ {s(0,1)} using equivalence_two_points
          obtain ⟨e, hea, heb⟩ := equivalence_two_points a b hab
          apply relabel_contains e.symm _ hsub1
          intro x y hxy
          obtain ⟨hne, hnot01⟩ := deleteEdges_adj.mp hxy
          refine deleteEdges_adj.mpr ⟨e.symm.injective.ne hne, ?_⟩
          intro hm
          have h1 := Set.mem_singleton_iff.mp hm
          apply hnot01
          apply Set.mem_singleton_iff.mpr
          have := congrArg (Sym2.map e) h1
          simpa [Sym2.map_map, hea, heb] using this
        · -- At most one of u₀, u₁ hits w
          have hle1 : ∀ i₁ r₁ i₂ r₂, J.tgt i₁ r₁ = w → J.tgt i₂ r₂ = w → i₁ = i₂ := by
            intro i₁ r₁ i₂ r₂ ha hb
            fin_cases i₁ <;> fin_cases i₂
            · rfl
            · exact absurd ⟨⟨r₁, ha⟩, ⟨r₂, hb⟩⟩ hboth
            · exact absurd ⟨⟨r₂, hb⟩, ⟨r₁, ha⟩⟩ hboth
            · rfl
          have hnomax : ∀ i : Fin 2, ∃ j : Fin 2, j ≠ i ∧ (![3, 3] i) ≤ (![3, 3] j) := by
            intro i; fin_cases i
            · exact ⟨1, by decide, le_rfl⟩
            · exact ⟨0, by decide, le_rfl⟩
          obtain ⟨J'⟩ := joined_of_step_add_le_one hs hstep hnomax J hle1
          exact ih s₀ _ h₀ hK₀ hder u₀ u₁ hadj01 J'

end UnavoidableConfigs

end PelikanProof

/-- Pelikán's subdivision theorem (`arxiv-2004.08528.R1.H2.R1.H1`): every finite nonempty
simple graph with minimum degree at least `4` contains a subdivision of `K_5^-`. -/
theorem OMA.solution : OMA.R_arxiv_2004_08528_R1_H2_R1.H1 := by
  intro V _ _ G hmin
  classical
  obtain ⟨l, s, u₁, u₂, hder, _, _, _, _, hadj, ⟨J⟩⟩ :=
    PelikanProof.exists_edge_joined_33 G hmin
  have h₀ : PelikanProof.Valid ⟨Finset.univ, G, []⟩ :=
    ⟨List.nodup_nil, by simp, by simp, by simp⟩
  exact PelikanProof.unavoidable_33 l ⟨Finset.univ, G, []⟩ s h₀ rfl hder u₁ u₂ hadj J

