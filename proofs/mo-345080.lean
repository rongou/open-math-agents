import OMAStatements.S_mo_345080

namespace OMA
namespace S_mo_345080_Proof

open OMA.S_mo_345080
open SimpleGraph

section TreeHelpers

variable {V : Type*} {G : SimpleGraph V}

/-- Take the first `m` steps of a walk `p`, landing at `p.getVert m`. -/
def walkTake : {u v : V} → (p : G.Walk u v) → (m : ℕ) → G.Walk u (p.getVert m)
  | _, _, .nil, _ => .nil
  | _, _, .cons _ _, 0 => .nil
  | _, _, .cons h p, m + 1 => .cons h (walkTake p m)

lemma mem_support_walkTake {u v : V} (p : G.Walk u v) (m : ℕ) {x : V}
    (hx : x ∈ (walkTake p m).support) : ∃ i ≤ m, p.getVert i = x := by
  induction p generalizing m with
  | nil =>
    simp [walkTake] at hx
    exact ⟨0, Nat.zero_le _, by simp [hx]⟩
  | cons h p ih =>
    cases m with
    | zero =>
      change x ∈ (Walk.nil : G.Walk _ _).support at hx
      rw [Walk.support_nil, List.mem_singleton] at hx
      exact ⟨0, le_rfl, hx.symm⟩
    | succ m =>
      simp [walkTake] at hx
      rcases hx with rfl | hx
      · exact ⟨0, Nat.zero_le _, rfl⟩
      · obtain ⟨i, hi, rfl⟩ := ih m hx
        exact ⟨i + 1, Nat.succ_le_succ hi, rfl⟩

lemma getVert_concat_length {u v w : V} (p : G.Walk u v) (h : G.Adj v w) :
    (p.concat h).getVert p.length = v := by
  induction p with
  | nil => rfl
  | cons h' p ih =>
    change (Walk.cons h' (p.concat h)).getVert (p.length + 1) = _
    exact ih h

end TreeHelpers

section WalkData

variable {k d : ℕ}

noncomputable def pos (w : TreeWalk k d) (i : ℕ) : Fin w.n.val :=
  w.walk.getVert i

lemma pos_zero (w : TreeWalk k d) : pos w 0 = w.root :=
  w.walk.getVert_zero

lemma pos_end (w : TreeWalk k d) : pos w (2 * k) = w.root := by
  have h := w.walk.getVert_length
  rw [w.length_eq] at h
  exact h

lemma adj_pos_succ (w : TreeWalk k d) {i : ℕ} (hi : i < 2 * k) :
    w.T.Adj (pos w i) (pos w (i + 1)) := by
  apply w.walk.adj_getVert_succ
  rw [w.length_eq]
  exact hi

noncomputable def pathOf (w : TreeWalk k d) (v : Fin w.n.val) : w.T.Walk w.root v :=
  (w.isTree.existsUnique_path w.root v).choose

lemma pathOf_isPath (w : TreeWalk k d) (v : Fin w.n.val) : (pathOf w v).IsPath :=
  (w.isTree.existsUnique_path w.root v).choose_spec.1

lemma pathOf_unique (w : TreeWalk k d) {v : Fin w.n.val} (p : w.T.Walk w.root v)
    (hp : p.IsPath) : p = pathOf w v :=
  (w.isTree.existsUnique_path w.root v).choose_spec.2 p hp

noncomputable def depth (w : TreeWalk k d) (v : Fin w.n.val) : ℕ :=
  (pathOf w v).length

lemma depth_root (w : TreeWalk k d) : depth w w.root = 0 := by
  unfold depth
  rw [← pathOf_unique w Walk.nil Walk.IsPath.nil]
  rfl

lemma pathOf_adj_cases (w : TreeWalk k d) {u v : Fin w.n.val} (h : w.T.Adj u v) :
    (pathOf w v = (pathOf w u).concat h ∧ depth w v = depth w u + 1) ∨
    (pathOf w u = (pathOf w v).concat h.symm ∧ depth w u = depth w v + 1) := by
  by_cases hv : v ∈ (pathOf w u).support
  · right
    have hp_take : ((pathOf w u).takeUntil v hv).IsPath := (pathOf_isPath w u).takeUntil hv
    have hp_drop : ((pathOf w u).dropUntil v hv).IsPath := (pathOf_isPath w u).dropUntil hv
    have htake : (pathOf w u).takeUntil v hv = pathOf w v := pathOf_unique w _ hp_take
    have hcons_path : (Walk.cons h.symm Walk.nil).IsPath :=
      Walk.IsPath.cons Walk.IsPath.nil (by simp [h.symm.ne])
    have hdrop : (pathOf w u).dropUntil v hv = Walk.cons h.symm Walk.nil :=
      (w.isTree.existsUnique_path v u).unique hp_drop hcons_path
    have hspec : ((pathOf w u).takeUntil v hv).append ((pathOf w u).dropUntil v hv) =
        pathOf w u := Walk.take_spec _ hv
    rw [htake, hdrop, ← Walk.concat_eq_append] at hspec
    refine ⟨hspec.symm, ?_⟩
    unfold depth
    rw [← hspec, Walk.length_concat]
  · left
    have hcat : ((pathOf w u).concat h).IsPath :=
      (Walk.concat_isPath_iff h).2 ⟨pathOf_isPath w u, hv⟩
    have huniq : (pathOf w u).concat h = pathOf w v := pathOf_unique w _ hcat
    refine ⟨huniq.symm, ?_⟩
    unfold depth
    rw [← huniq, Walk.length_concat]

lemma depth_adj_cases (w : TreeWalk k d) {u v : Fin w.n.val} (h : w.T.Adj u v) :
    depth w v = depth w u + 1 ∨ depth w u = depth w v + 1 := by
  rcases pathOf_adj_cases w h with ⟨_, h1⟩ | ⟨_, h2⟩
  · exact Or.inl h1
  · exact Or.inr h2

lemma parent_unique (w : TreeWalk k d) {u₁ u₂ v : Fin w.n.val}
    (h₁ : w.T.Adj u₁ v) (h₂ : w.T.Adj u₂ v)
    (d₁ : depth w v = depth w u₁ + 1) (d₂ : depth w v = depth w u₂ + 1) :
    u₁ = u₂ := by
  have hp₁ : pathOf w v = (pathOf w u₁).concat h₁ := by
    rcases pathOf_adj_cases w h₁ with ⟨hp, _⟩ | ⟨_, hd⟩
    · exact hp
    · omega
  have hp₂ : pathOf w v = (pathOf w u₂).concat h₂ := by
    rcases pathOf_adj_cases w h₂ with ⟨hp, _⟩ | ⟨_, hd⟩
    · exact hp
    · omega
  have hlen : (pathOf w u₁).length = (pathOf w u₂).length := by
    unfold depth at d₁ d₂
    omega
  have hgv₁ : (pathOf w v).getVert (pathOf w u₁).length = u₁ := by
    rw [hp₁]
    exact getVert_concat_length (pathOf w u₁) h₁
  have hgv₂ : (pathOf w v).getVert (pathOf w u₂).length = u₂ := by
    rw [hp₂]
    exact getVert_concat_length (pathOf w u₂) h₂
  rw [← hgv₁, hlen, hgv₂]

lemma firstVisit_parent (w : TreeWalk k d) {s₀ : ℕ} (hs₀_pos : 0 < s₀) (hs₀_le : s₀ ≤ 2 * k)
    (hmin : ∀ s < s₀, pos w s ≠ pos w s₀) :
    w.T.Adj (pos w (s₀ - 1)) (pos w s₀) ∧
      depth w (pos w s₀) = depth w (pos w (s₀ - 1)) + 1 := by
  have hlt : s₀ - 1 < 2 * k := by omega
  have hadj : w.T.Adj (pos w (s₀ - 1)) (pos w s₀) := by
    have := adj_pos_succ w hlt
    rwa [show s₀ - 1 + 1 = s₀ by omega] at this
  refine ⟨hadj, ?_⟩
  let q := walkTake w.walk (s₀ - 1)
  have hp : pathOf w (pos w (s₀ - 1)) = q.toPath.1 :=
    (pathOf_unique w q.toPath.1 q.toPath.2).symm
  have hnotmem : pos w s₀ ∉ (pathOf w (pos w (s₀ - 1))).support := by
    rw [hp]
    intro hmem
    have hmem' : pos w s₀ ∈ q.support := Walk.support_toPath_subset_support q hmem
    obtain ⟨i, hi, heq⟩ := mem_support_walkTake w.walk (s₀ - 1) hmem'
    exact hmin i (by omega) heq
  rcases pathOf_adj_cases w hadj with ⟨_, hd⟩ | ⟨hpeq, _⟩
  · exact hd
  · exfalso
    have hmem : pos w s₀ ∈ (pathOf w (pos w (s₀ - 1))).support := by
      rw [hpeq]
      simp [Walk.support_concat]
    exact hnotmem hmem

noncomputable def upSet (w : TreeWalk k d) : Finset (Fin (2 * k)) := by
  classical
  exact Finset.univ.filter (fun t : Fin (2 * k) =>
    depth w (pos w (t.val + 1)) = depth w (pos w t.val) + 1)

lemma card_upSet (w : TreeWalk k d) : (upSet w).card = k := by
  classical
  have hstep : ∀ t : Fin (2 * k),
      ((depth w (pos w (t.val + 1)) : ℤ) - (depth w (pos w t.val) : ℤ)) =
        if t ∈ upSet w then 1 else -1 := by
    intro t
    have hadj := adj_pos_succ w t.isLt
    by_cases ht : t ∈ upSet w
    · simp only [ht, ite_true]
      have hup : depth w (pos w (t.val + 1)) = depth w (pos w t.val) + 1 := by
        simpa [upSet] using ht
      omega
    · simp only [ht, ite_false]
      have hnot : depth w (pos w (t.val + 1)) ≠ depth w (pos w t.val) + 1 := by
        simpa [upSet] using ht
      rcases depth_adj_cases w hadj with h1 | h2
      · exact absurd h1 hnot
      · omega
  have hsum_zero :
      ∑ t : Fin (2 * k), ((depth w (pos w (t.val + 1)) : ℤ) - (depth w (pos w t.val) : ℤ)) = 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => (depth w (pos w (i + 1)) : ℤ) - (depth w (pos w i) : ℤ))]
    rw [Finset.sum_range_sub (fun i => (depth w (pos w i) : ℤ))]
    rw [pos_end, pos_zero, sub_self]
  have hsum_count :
      ∑ t : Fin (2 * k), (if t ∈ upSet w then (1 : ℤ) else -1) =
        2 * ((upSet w).card : ℤ) - (2 * k : ℤ) := by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const]
    have h1 : (Finset.univ.filter (fun t : Fin (2 * k) => t ∈ upSet w)) = upSet w := by
      ext t; simp
    have h2 : (Finset.univ.filter (fun t : Fin (2 * k) => t ∉ upSet w)).card + (upSet w).card =
        2 * k := by
      have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2 * k))))
        (p := fun t => t ∈ upSet w)
      rw [h1, Finset.card_univ, Fintype.card_fin] at this
      omega
    rw [h1]
    simp only [nsmul_eq_mul, mul_one, mul_neg]
    omega
  have hcomb : 2 * ((upSet w).card : ℤ) - (2 * k : ℤ) = 0 := by
    rw [← hsum_count]
    convert hsum_zero using 1
    exact Finset.sum_congr rfl (fun t _ => (hstep t).symm)
  omega

noncomputable def children (w : TreeWalk k d) (u : Fin w.n.val) : Finset (Fin w.n.val) := by
  classical
  exact Finset.univ.filter (fun v => w.T.Adj u v ∧ depth w v = depth w u + 1)

lemma card_children_le (w : TreeWalk k d) (u : Fin w.n.val) : (children w u).card ≤ d := by
  classical
  have hsub : (children w u : Set (Fin w.n.val)) ⊆ w.T.neighborSet u := by
    intro v hv
    simp only [Finset.mem_coe, children, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    exact hv.1
  calc (children w u).card
      = (children w u : Set (Fin w.n.val)).ncard := (Set.ncard_coe_finset _).symm
    _ ≤ (w.T.neighborSet u).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ d := w.max_deg u

noncomputable def childRank (w : TreeWalk k d) (u v : Fin w.n.val)
    (hv : v ∈ children w u) : Fin d :=
  Fin.castLE (card_children_le w u) ((children w u).equivFin ⟨v, hv⟩)

lemma childRank_injective (w : TreeWalk k d) (u v₁ v₂ : Fin w.n.val)
    (hv₁ : v₁ ∈ children w u) (hv₂ : v₂ ∈ children w u)
    (heq : childRank w u v₁ hv₁ = childRank w u v₂ hv₂) : v₁ = v₂ := by
  unfold childRank at heq
  have h1 : (children w u).equivFin ⟨v₁, hv₁⟩ = (children w u).equivFin ⟨v₂, hv₂⟩ :=
    Fin.castLE_injective (card_children_le w u) heq
  have h2 : (⟨v₁, hv₁⟩ : children w u) = ⟨v₂, hv₂⟩ :=
    (children w u).equivFin.injective h1
  exact congrArg Subtype.val h2

abbrev Code (k d : ℕ) :=
  {S : Finset (Fin (2 * k)) // S.card = k} × (Fin k → Fin d)

noncomputable def encode (w : TreeWalk k d) : Code k d :=
  (⟨upSet w, card_upSet w⟩, fun m =>
    let t := ((upSet w).orderIsoOfFin (card_upSet w) m).1
    have ht : t ∈ upSet w := ((upSet w).orderIsoOfFin (card_upSet w) m).2
    have hv : pos w (t.val + 1) ∈ children w (pos w t.val) := by
      classical
      simp only [children, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨adj_pos_succ w t.isLt, ?_⟩
      simpa [upSet] using ht
    childRank w (pos w t.val) (pos w (t.val + 1)) hv)

lemma encode_eq_upSet {w₁ w₂ : TreeWalk k d} (h : encode w₁ = encode w₂) :
    upSet w₁ = upSet w₂ := by
  exact congrArg (fun c => c.1.1) h

lemma orderIsoOfFin_val_congr {α : Type*} [LinearOrder α] {s t : Finset α} {k : ℕ}
    (hs : s.card = k) (ht : t.card = k) (hst : s = t) (m : Fin k) :
    (s.orderIsoOfFin hs m).1 = (t.orderIsoOfFin ht m).1 := by
  subst hst; rfl

lemma childRank_congr {w : TreeWalk k d} {i j : ℕ} (hij : i = j)
    (hv₁ : pos w (i + 1) ∈ children w (pos w i))
    (hv₂ : pos w (j + 1) ∈ children w (pos w j)) :
    childRank w (pos w i) (pos w (i + 1)) hv₁ = childRank w (pos w j) (pos w (j + 1)) hv₂ := by
  subst hij; rfl

lemma encode_eq_rank {w₁ w₂ : TreeWalk k d} (h : encode w₁ = encode w₂)
    (t : Fin (2 * k)) (ht₁ : t ∈ upSet w₁) (_ht₂ : t ∈ upSet w₂)
    (hv₁ : pos w₁ (t.val + 1) ∈ children w₁ (pos w₁ t.val))
    (hv₂ : pos w₂ (t.val + 1) ∈ children w₂ (pos w₂ t.val)) :
    childRank w₁ (pos w₁ t.val) (pos w₁ (t.val + 1)) hv₁ =
    childRank w₂ (pos w₂ t.val) (pos w₂ (t.val + 1)) hv₂ := by
  have hup : upSet w₁ = upSet w₂ := encode_eq_upSet h
  have hfn : (encode w₁).2 = (encode w₂).2 := congrArg Prod.snd h
  let iso₁ := (upSet w₁).orderIsoOfFin (card_upSet w₁)
  let m : Fin k := iso₁.symm ⟨t, ht₁⟩
  have hm₁ : (iso₁ m).1 = t := by simp [m]
  have hm₂ : (((upSet w₂).orderIsoOfFin (card_upSet w₂)) m).1 = t := by
    rw [← orderIsoOfFin_val_congr (card_upSet w₁) (card_upSet w₂) hup m]
    exact hm₁
  have hval := congrFun hfn m
  dsimp only [encode] at hval
  exact (childRank_congr (congrArg Fin.val hm₁) _ hv₁).symm.trans
    (hval.trans (childRank_congr (congrArg Fin.val hm₂) _ hv₂))

lemma depth_pos_eq_of_upSet_eq {w₁ w₂ : TreeWalk k d} (hup : upSet w₁ = upSet w₂) :
    ∀ t ≤ 2 * k, depth w₁ (pos w₁ t) = depth w₂ (pos w₂ t) := by
  intro t ht
  induction t with
  | zero =>
    rw [pos_zero, pos_zero, depth_root, depth_root]
  | succ t ih =>
    have hlt : t < 2 * k := by omega
    have ih' := ih (by omega)
    let tf : Fin (2 * k) := ⟨t, hlt⟩
    have hadj₁ := adj_pos_succ w₁ hlt
    have hadj₂ := adj_pos_succ w₂ hlt
    by_cases hmem : tf ∈ upSet w₁
    · have hmem₂ : tf ∈ upSet w₂ := hup ▸ hmem
      have h1 : depth w₁ (pos w₁ (t + 1)) = depth w₁ (pos w₁ t) + 1 := by
        simpa [upSet, tf] using hmem
      have h2 : depth w₂ (pos w₂ (t + 1)) = depth w₂ (pos w₂ t) + 1 := by
        simpa [upSet, tf] using hmem₂
      omega
    · have hmem₂ : tf ∉ upSet w₂ := hup ▸ hmem
      have h1 : depth w₁ (pos w₁ t) = depth w₁ (pos w₁ (t + 1)) + 1 := by
        rcases depth_adj_cases w₁ hadj₁ with ha | hb
        · exact absurd (by simpa [upSet, tf] using ha) hmem
        · exact hb
      have h2 : depth w₂ (pos w₂ t) = depth w₂ (pos w₂ (t + 1)) + 1 := by
        rcases depth_adj_cases w₂ hadj₂ with ha | hb
        · exact absurd (by simpa [upSet, tf] using ha) hmem₂
        · exact hb
      omega

lemma pos_eq_iff_step_up {w₁ w₂ : TreeWalk k d} (henc : encode w₁ = encode w₂)
    {t : ℕ} (hlt : t < 2 * k)
    (ht₁ : (⟨t, hlt⟩ : Fin (2 * k)) ∈ upSet w₁)
    (ih : ∀ s ≤ t, ∀ s' ≤ t, pos w₁ s = pos w₁ s' ↔ pos w₂ s = pos w₂ s')
    (hex : ∃ s ≤ t, pos w₁ s = pos w₁ (t + 1)) :
    ∃ r₀ < t, pos w₁ (r₀ + 1) = pos w₁ (t + 1) ∧ pos w₂ (r₀ + 1) = pos w₂ (t + 1) := by
  classical
  have hup : upSet w₁ = upSet w₂ := encode_eq_upSet henc
  have ht₂ : (⟨t, hlt⟩ : Fin (2 * k)) ∈ upSet w₂ := hup ▸ ht₁
  have hex_nat : ∃ s : ℕ, pos w₁ s = pos w₁ (t + 1) := by
    obtain ⟨s, _, hs⟩ := hex; exact ⟨s, hs⟩
  let s₀ := Nat.find hex_nat
  have hs₀_eq : pos w₁ s₀ = pos w₁ (t + 1) := Nat.find_spec hex_nat
  have hs₀_le : s₀ ≤ t := by
    obtain ⟨s, hs_le, hs_eq⟩ := hex
    exact le_trans (Nat.find_min' hex_nat hs_eq) hs_le
  have hs₀_min : ∀ s < s₀, pos w₁ s ≠ pos w₁ s₀ := by
    intro s hs heq
    rw [hs₀_eq] at heq
    exact Nat.find_min hex_nat hs heq
  have hdep_t1 : depth w₁ (pos w₁ (t + 1)) = depth w₁ (pos w₁ t) + 1 := by
    simpa [upSet] using ht₁
  have hs₀_pos : 0 < s₀ := by
    by_contra h0
    have hs0 : s₀ = 0 := by omega
    rw [hs0, pos_zero] at hs₀_eq
    have h0' := depth_root w₁
    rw [hs₀_eq] at h0'
    omega
  obtain ⟨hadj_r, hdep_r⟩ := firstVisit_parent w₁ hs₀_pos (by omega) hs₀_min
  let r₀ := s₀ - 1
  have hr₀_lt : r₀ < t := by omega
  have hr₀_succ : r₀ + 1 = s₀ := by omega
  have hpos_r1 : pos w₁ (r₀ + 1) = pos w₁ (t + 1) := by rw [hr₀_succ, hs₀_eq]
  have hadj_t := adj_pos_succ w₁ hlt
  have hpar_eq : pos w₁ r₀ = pos w₁ t := by
    apply parent_unique w₁ (v := pos w₁ (t + 1))
    · rw [← hs₀_eq]; exact hadj_r
    · exact hadj_t
    · rw [← hs₀_eq]; exact hdep_r
    · exact hdep_t1
  have hpar_eq₂ : pos w₂ r₀ = pos w₂ t := (ih r₀ (by omega) t le_rfl).1 hpar_eq
  have hr₀_up₁ : (⟨r₀, by omega⟩ : Fin (2 * k)) ∈ upSet w₁ := by
    simp only [upSet, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hr₀_succ]
    exact hdep_r
  have hr₀_up₂ : (⟨r₀, by omega⟩ : Fin (2 * k)) ∈ upSet w₂ := hup ▸ hr₀_up₁
  have hv₁_r : pos w₁ (r₀ + 1) ∈ children w₁ (pos w₁ r₀) := by
    simp only [children, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨adj_pos_succ w₁ (by omega), by simpa [upSet] using hr₀_up₁⟩
  have hv₂_r : pos w₂ (r₀ + 1) ∈ children w₂ (pos w₂ r₀) := by
    simp only [children, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨adj_pos_succ w₂ (by omega), by simpa [upSet] using hr₀_up₂⟩
  have hv₁_t : pos w₁ (t + 1) ∈ children w₁ (pos w₁ t) := by
    simp only [children, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hadj_t, hdep_t1⟩
  have hv₂_t : pos w₂ (t + 1) ∈ children w₂ (pos w₂ t) := by
    simp only [children, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨adj_pos_succ w₂ hlt, by simpa [upSet] using ht₂⟩
  have hrank_r := encode_eq_rank henc ⟨r₀, by omega⟩ hr₀_up₁ hr₀_up₂ hv₁_r hv₂_r
  have hrank_t := encode_eq_rank henc ⟨t, hlt⟩ ht₁ ht₂ hv₁_t hv₂_t
  have hrank_same₁ :
      childRank w₁ (pos w₁ r₀) (pos w₁ (r₀ + 1)) hv₁_r =
      childRank w₁ (pos w₁ t) (pos w₁ (t + 1)) hv₁_t := by
    congr 1
  have hv₂_r' : pos w₂ (r₀ + 1) ∈ children w₂ (pos w₂ t) := hpar_eq₂ ▸ hv₂_r
  have hrank_same₂ :
      childRank w₂ (pos w₂ t) (pos w₂ (r₀ + 1)) hv₂_r' =
      childRank w₂ (pos w₂ t) (pos w₂ (t + 1)) hv₂_t := by
    have hrew : childRank w₂ (pos w₂ t) (pos w₂ (r₀ + 1)) hv₂_r' =
        childRank w₂ (pos w₂ r₀) (pos w₂ (r₀ + 1)) hv₂_r := by
      congr 1
      exact hpar_eq₂.symm
    rw [hrew, ← hrank_r, hrank_same₁, hrank_t]
  have hpos_r2 : pos w₂ (r₀ + 1) = pos w₂ (t + 1) :=
    childRank_injective w₂ (pos w₂ t) _ _ hv₂_r' hv₂_t hrank_same₂
  exact ⟨r₀, hr₀_lt, hpos_r1, hpos_r2⟩

lemma pos_eq_iff_of_encode_eq {w₁ w₂ : TreeWalk k d} (henc : encode w₁ = encode w₂) :
    ∀ t ≤ 2 * k, ∀ s ≤ t, ∀ s' ≤ t, pos w₁ s = pos w₁ s' ↔ pos w₂ s = pos w₂ s' := by
  classical
  have hup : upSet w₁ = upSet w₂ := encode_eq_upSet henc
  intro t ht
  induction t with
  | zero =>
    intro s hs s' hs'
    have h1 : s = 0 := by omega
    have h2 : s' = 0 := by omega
    subst h1; subst h2
    simp
  | succ t ih =>
    have hlt : t < 2 * k := by omega
    have ih' := ih (by omega)
    have hnew : ∀ s ≤ t, pos w₁ (t + 1) = pos w₁ s ↔ pos w₂ (t + 1) = pos w₂ s := by
      let tf : Fin (2 * k) := ⟨t, hlt⟩
      by_cases hmem : tf ∈ upSet w₁
      · by_cases hex₁ : ∃ s ≤ t, pos w₁ s = pos w₁ (t + 1)
        · obtain ⟨r₀, hr₀, hr₁, hr₂⟩ := pos_eq_iff_step_up henc hlt hmem ih' hex₁
          intro s hs
          rw [← hr₁, ← hr₂]
          exact ih' (r₀ + 1) (by omega) s hs
        · have hex₂ : ¬ ∃ s ≤ t, pos w₂ s = pos w₂ (t + 1) := by
            intro hex₂
            have ih_symm : ∀ s ≤ t, ∀ s' ≤ t, pos w₂ s = pos w₂ s' ↔ pos w₁ s = pos w₁ s' :=
              fun s hs s' hs' => (ih' s hs s' hs').symm
            obtain ⟨r₀, hr₀, _, hr₁⟩ :=
              pos_eq_iff_step_up henc.symm hlt (hup ▸ hmem) ih_symm hex₂
            exact hex₁ ⟨r₀ + 1, by omega, hr₁⟩
          intro s hs
          have h1 : pos w₁ (t + 1) ≠ pos w₁ s := fun heq => hex₁ ⟨s, hs, heq.symm⟩
          have h2 : pos w₂ (t + 1) ≠ pos w₂ s := fun heq => hex₂ ⟨s, hs, heq.symm⟩
          simp [h1, h2]
      · -- Down-step in both w₁ and w₂
        have hmem₂ : tf ∉ upSet w₂ := hup ▸ hmem
        have hdown₁ : depth w₁ (pos w₁ t) = depth w₁ (pos w₁ (t + 1)) + 1 := by
          rcases depth_adj_cases w₁ (adj_pos_succ w₁ hlt) with ha | hb
          · exact absurd (by simpa [upSet, tf] using ha) hmem
          · exact hb
        have hdown₂ : depth w₂ (pos w₂ t) = depth w₂ (pos w₂ (t + 1)) + 1 := by
          rcases depth_adj_cases w₂ (adj_pos_succ w₂ hlt) with ha | hb
          · exact absurd (by simpa [upSet, tf] using ha) hmem₂
          · exact hb
        have hex_t : ∃ s : ℕ, pos w₁ s = pos w₁ t := ⟨t, rfl⟩
        let s₀ := Nat.find hex_t
        have hs₀_eq₁ : pos w₁ s₀ = pos w₁ t := Nat.find_spec hex_t
        have hs₀_le : s₀ ≤ t := Nat.find_min' hex_t rfl
        have hs₀_min₁ : ∀ s < s₀, pos w₁ s ≠ pos w₁ s₀ := by
          intro s hs heq
          rw [hs₀_eq₁] at heq
          exact Nat.find_min hex_t hs heq
        have hs₀_pos : 0 < s₀ := by
          by_contra h0
          have hs0 : s₀ = 0 := by omega
          rw [hs0, pos_zero] at hs₀_eq₁
          have h0' := depth_root w₁
          rw [hs₀_eq₁] at h0'
          omega
        have hs₀_eq₂ : pos w₂ s₀ = pos w₂ t := (ih' s₀ hs₀_le t le_rfl).1 hs₀_eq₁
        have hs₀_min₂ : ∀ s < s₀, pos w₂ s ≠ pos w₂ s₀ := by
          intro s hs heq
          exact hs₀_min₁ s hs ((ih' s (by omega) s₀ hs₀_le).2 heq)
        obtain ⟨hadj₁, hdep₁⟩ := firstVisit_parent w₁ hs₀_pos (by omega) hs₀_min₁
        obtain ⟨hadj₂, hdep₂⟩ := firstVisit_parent w₂ hs₀_pos (by omega) hs₀_min₂
        have hpar₁ : pos w₁ (t + 1) = pos w₁ (s₀ - 1) := by
          apply parent_unique w₁ (adj_pos_succ w₁ hlt).symm
          · rw [← hs₀_eq₁]; exact hadj₁
          · exact hdown₁
          · rw [← hs₀_eq₁]; exact hdep₁
        have hpar₂ : pos w₂ (t + 1) = pos w₂ (s₀ - 1) := by
          apply parent_unique w₂ (adj_pos_succ w₂ hlt).symm
          · rw [← hs₀_eq₂]; exact hadj₂
          · exact hdown₂
          · rw [← hs₀_eq₂]; exact hdep₂
        intro s hs
        rw [hpar₁, hpar₂]
        exact ih' (s₀ - 1) (by omega) s hs
    intro s hs s' hs'
    rcases Nat.eq_or_lt_of_le hs with rfl | hs_lt <;>
    rcases Nat.eq_or_lt_of_le hs' with rfl | hs'_lt
    · simp
    · exact hnew s' (by omega)
    · rw [eq_comm, eq_comm (a := pos w₂ s)]
      exact hnew s (by omega)
    · exact ih' s (by omega) s' (by omega)

lemma exists_pos_eq (w : TreeWalk k d) (v : Fin w.n.val) :
    ∃ i ≤ 2 * k, pos w i = v := by
  have hmem : v ∈ w.walk.support := w.support_surj v
  obtain ⟨i, hi_eq, hi_le⟩ := Walk.mem_support_iff_exists_getVert.1 hmem
  exact ⟨i, w.length_eq ▸ hi_le, hi_eq⟩

lemma adj_appears_in_walk (w : TreeWalk k d) {a b : Fin w.n.val} (h : w.T.Adj a b) :
    ∃ i < 2 * k, (pos w i = a ∧ pos w (i + 1) = b) ∨ (pos w i = b ∧ pos w (i + 1) = a) := by
  classical
  have aux : ∀ {u v : Fin w.n.val}, w.T.Adj u v → depth w v = depth w u + 1 →
      ∃ i < 2 * k, pos w i = u ∧ pos w (i + 1) = v := by
    intro u v huv hd
    have hex : ∃ i : ℕ, pos w i = v := by
      obtain ⟨i, _, hi⟩ := exists_pos_eq w v
      exact ⟨i, hi⟩
    let s₀ := Nat.find hex
    have hs₀_eq : pos w s₀ = v := Nat.find_spec hex
    have hs₀_le : s₀ ≤ 2 * k := by
      obtain ⟨i, hi_le, hi_eq⟩ := exists_pos_eq w v
      exact le_trans (Nat.find_min' hex hi_eq) hi_le
    have hs₀_min : ∀ s < s₀, pos w s ≠ pos w s₀ := by
      intro s hs heq
      rw [hs₀_eq] at heq
      exact Nat.find_min hex hs heq
    have hs₀_pos : 0 < s₀ := by
      by_contra h0
      have hs0 : s₀ = 0 := by omega
      rw [hs0, pos_zero] at hs₀_eq
      have h0' := depth_root w
      rw [hs₀_eq] at h0'
      omega
    obtain ⟨hadj, hdep⟩ := firstVisit_parent w hs₀_pos hs₀_le hs₀_min
    have hpar : pos w (s₀ - 1) = u := by
      apply parent_unique w (by rw [← hs₀_eq]; exact hadj) huv
      · rw [← hs₀_eq]; exact hdep
      · exact hd
    exact ⟨s₀ - 1, by omega, hpar, by rw [show s₀ - 1 + 1 = s₀ by omega]; exact hs₀_eq⟩
  rcases depth_adj_cases w h with h1 | h2
  · obtain ⟨i, hi, ha, hb⟩ := aux h h1
    exact ⟨i, hi, Or.inl ⟨ha, hb⟩⟩
  · obtain ⟨i, hi, hb, ha⟩ := aux h.symm h2
    exact ⟨i, hi, Or.inr ⟨hb, ha⟩⟩

lemma equiv_of_encode_eq {w₁ w₂ : TreeWalk k d} (henc : encode w₁ = encode w₂) :
    TreeWalkEquiv w₁ w₂ := by
  classical
  have hiff := pos_eq_iff_of_encode_eq henc (2 * k) le_rfl
  let idx₁ : Fin w₁.n.val → ℕ := fun v => (exists_pos_eq w₁ v).choose
  have hidx₁_le : ∀ v, idx₁ v ≤ 2 * k := fun v => (exists_pos_eq w₁ v).choose_spec.1
  have hidx₁_eq : ∀ v, pos w₁ (idx₁ v) = v := fun v => (exists_pos_eq w₁ v).choose_spec.2
  let idx₂ : Fin w₂.n.val → ℕ := fun u => (exists_pos_eq w₂ u).choose
  have hidx₂_le : ∀ u, idx₂ u ≤ 2 * k := fun u => (exists_pos_eq w₂ u).choose_spec.1
  have hidx₂_eq : ∀ u, pos w₂ (idx₂ u) = u := fun u => (exists_pos_eq w₂ u).choose_spec.2
  let toF : Fin w₁.n.val → Fin w₂.n.val := fun v => pos w₂ (idx₁ v)
  let invF : Fin w₂.n.val → Fin w₁.n.val := fun u => pos w₁ (idx₂ u)
  have hto_pos : ∀ i ≤ 2 * k, toF (pos w₁ i) = pos w₂ i := by
    intro i hi
    exact (hiff (idx₁ (pos w₁ i)) (hidx₁_le _) i hi).1 (hidx₁_eq _)
  have hinv_pos : ∀ i ≤ 2 * k, invF (pos w₂ i) = pos w₁ i := by
    intro i hi
    exact (hiff (idx₂ (pos w₂ i)) (hidx₂_le _) i hi).2 (hidx₂_eq _)
  have hleft : Function.LeftInverse invF toF := by
    intro v
    calc invF (toF v) = invF (pos w₂ (idx₁ v)) := rfl
      _ = pos w₁ (idx₁ v) := hinv_pos _ (hidx₁_le v)
      _ = v := hidx₁_eq v
  have hright : Function.RightInverse invF toF := by
    intro u
    calc toF (invF u) = toF (pos w₁ (idx₂ u)) := rfl
      _ = pos w₂ (idx₂ u) := hto_pos _ (hidx₂_le u)
      _ = u := hidx₂_eq u
  let e : w₁.T ≃g w₂.T :=
    { toFun := toF
      invFun := invF
      left_inv := hleft
      right_inv := hright
      map_rel_iff' := by
        intro a b
        dsimp only [Equiv.coe_fn_mk]
        constructor
        · intro hadj₂
          obtain ⟨i, hi, hcase⟩ := adj_appears_in_walk w₂ hadj₂
          rcases hcase with ⟨ha, hb⟩ | ⟨hb, ha⟩
          · have ha' : pos w₁ i = a := by
              rw [← hleft a, ← ha]; exact (hinv_pos i (by omega)).symm
            have hb' : pos w₁ (i + 1) = b := by
              rw [← hleft b, ← hb]; exact (hinv_pos (i + 1) (by omega)).symm
            rw [← ha', ← hb']
            exact adj_pos_succ w₁ hi
          · have hb' : pos w₁ i = b := by
              rw [← hleft b, ← hb]; exact (hinv_pos i (by omega)).symm
            have ha' : pos w₁ (i + 1) = a := by
              rw [← hleft a, ← ha]; exact (hinv_pos (i + 1) (by omega)).symm
            rw [← ha', ← hb']
            exact (adj_pos_succ w₁ hi).symm
        · intro hadj₁
          obtain ⟨i, hi, hcase⟩ := adj_appears_in_walk w₁ hadj₁
          rcases hcase with ⟨ha, hb⟩ | ⟨hb, ha⟩
          · have ha' : toF a = pos w₂ i := by rw [← ha]; exact hto_pos i (by omega)
            have hb' : toF b = pos w₂ (i + 1) := by rw [← hb]; exact hto_pos (i + 1) (by omega)
            rw [ha', hb']
            exact adj_pos_succ w₂ hi
          · have hb' : toF b = pos w₂ i := by rw [← hb]; exact hto_pos i (by omega)
            have ha' : toF a = pos w₂ (i + 1) := by rw [← ha]; exact hto_pos (i + 1) (by omega)
            rw [ha', hb']
            exact (adj_pos_succ w₂ hi).symm }
  refine ⟨e, ?_⟩
  apply List.ext_getElem
  · simp [Walk.length_support, w₁.length_eq, w₂.length_eq]
  · intro i h₁ h₂
    have hi_le : i ≤ 2 * k := by
      simp only [List.length_map, Walk.length_support, w₁.length_eq] at h₁
      omega
    rw [List.getElem_map]
    have hg₁ : w₁.walk.support[i]'(by simp [Walk.length_support, w₁.length_eq]; omega) = pos w₁ i :=
      (w₁.walk.getVert_eq_support_getElem (by rw [w₁.length_eq]; exact hi_le)).symm
    have hg₂ : w₂.walk.support[i]'(by simp [Walk.length_support, w₂.length_eq]; omega) = pos w₂ i :=
      (w₂.walk.getVert_eq_support_getElem (by rw [w₂.length_eq]; exact hi_le)).symm
    rw [hg₁, hg₂]
    exact hto_pos i hi_le

lemma card_code (k d : ℕ) : Fintype.card (Code k d) = Nat.choose (2 * k) k * d ^ k := by
  classical
  have h1 : Fintype.card {S : Finset (Fin (2 * k)) // S.card = k} = Nat.choose (2 * k) k := by
    have heq : Fintype.card {S : Finset (Fin (2 * k)) // S.card = k} =
        ((Finset.univ : Finset (Fin (2 * k))).powersetCard k).card := by
      rw [← Fintype.card_coe]
      apply Fintype.card_congr
      exact
        { toFun := fun ⟨S, hS⟩ => ⟨S, Finset.mem_powersetCard.2 ⟨Finset.subset_univ S, hS⟩⟩
          invFun := fun ⟨S, hS⟩ => ⟨S, (Finset.mem_powersetCard.1 hS).2⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun ⟨_, _⟩ => rfl }
    rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [Fintype.card_prod, h1, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

lemma choose_two_mul_le_four_pow (k : ℕ) : Nat.choose (2 * k) k ≤ 4 ^ k := by
  have h1 : Nat.choose (2 * k) k ≤ ∑ i ∈ Finset.range (2 * k + 1), Nat.choose (2 * k) i := by
    apply Finset.single_le_sum (fun _ _ => Nat.zero_le _)
    exact Finset.mem_range.2 (by omega)
  rw [Nat.sum_range_choose] at h1
  calc Nat.choose (2 * k) k ≤ 2 ^ (2 * k) := h1
    _ = (2 ^ 2) ^ k := by rw [pow_mul]
    _ = 4 ^ k := by norm_num

end WalkData

end S_mo_345080_Proof
end OMA

theorem OMA.solution : type_of% @OMA.S_mo_345080.main := by
  intro k d
  open OMA.S_mo_345080_Proof in
  let f : Quotient (OMA.S_mo_345080.treeWalkSetoid k d) → Code k d := fun q => encode q.out
  have hf : Function.Injective f := by
    intro q₁ q₂ hq
    have heq : OMA.S_mo_345080.TreeWalkEquiv q₁.out q₂.out := equiv_of_encode_eq hq
    have hq' : (⟦q₁.out⟧ : Quotient (OMA.S_mo_345080.treeWalkSetoid k d)) = ⟦q₂.out⟧ :=
      Quotient.sound heq
    rwa [Quotient.out_eq, Quotient.out_eq] at hq'
  have hfin : Finite (Quotient (OMA.S_mo_345080.treeWalkSetoid k d)) := Finite.of_injective f hf
  have hcard₁ : Nat.card (Quotient (OMA.S_mo_345080.treeWalkSetoid k d)) ≤
      Nat.choose (2 * k) k * d ^ k := by
    calc Nat.card (Quotient (OMA.S_mo_345080.treeWalkSetoid k d))
        ≤ Nat.card (Code k d) := Nat.card_le_card_of_injective f hf
      _ = Fintype.card (Code k d) := Nat.card_eq_fintype_card
      _ = Nat.choose (2 * k) k * d ^ k := card_code k d
  have hcard₂ : Nat.card (Quotient (OMA.S_mo_345080.treeWalkSetoid k d)) ≤ (4 * d) ^ k := by
    calc Nat.card (Quotient (OMA.S_mo_345080.treeWalkSetoid k d))
        ≤ Nat.choose (2 * k) k * d ^ k := hcard₁
      _ ≤ 4 ^ k * d ^ k := Nat.mul_le_mul_right _ (choose_two_mul_le_four_pow k)
      _ = (4 * d) ^ k := (Nat.mul_pow 4 d k).symm
  have hcard₃ : (Nat.card (Quotient (OMA.S_mo_345080.treeWalkSetoid k d)) : ℝ) ≤
      (4 * max (d : ℝ) (Real.log k)) ^ k := by
    have hcast : (Nat.card (Quotient (OMA.S_mo_345080.treeWalkSetoid k d)) : ℝ) ≤
        ((4 * d : ℕ) : ℝ) ^ k := by
      exact_mod_cast hcard₂
    calc (Nat.card (Quotient (OMA.S_mo_345080.treeWalkSetoid k d)) : ℝ)
        ≤ ((4 * d : ℕ) : ℝ) ^ k := hcast
      _ = (4 * (d : ℝ)) ^ k := by push_cast; rfl
      _ ≤ (4 * max (d : ℝ) (Real.log k)) ^ k := by
          apply pow_le_pow_left₀ (by positivity)
          exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)
  exact ⟨hfin, hcard₁, hcard₂, hcard₃⟩
