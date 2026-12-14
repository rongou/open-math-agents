import OMAStatements.S_mo_457629

open OMA.S_mo_457629
open scoped Sym2
namespace OMA

lemma s457629_edges {m : ℕ} (p q t : Edge m) (r : Multiset (Edge m))
    (hp : ¬p.IsDiag) (hq : ¬q.IsDiag) (ht : ¬t.IsDiag)
    (hpq : p ≠ q) (hpt : p ≠ t) (hqt : q ≠ t) :
    SimpleEdges (p ::ₘ q ::ₘ t ::ₘ r) ↔
      SimpleEdges r ∧ p ∉ r ∧ q ∉ r ∧ t ∉ r := by
  have hdiag : (∀ e ∈ p ::ₘ q ::ₘ t ::ₘ r, ¬e.IsDiag) ↔
      (∀ e ∈ r, ¬e.IsDiag) := by
    constructor
    · intro h e he
      exact h e (by simp [he])
    · intro h e he
      simp only [Multiset.mem_cons] at he
      rcases he with rfl | rfl | rfl | he
      · exact hp
      · exact hq
      · exact ht
      · exact h e he
  unfold SimpleEdges
  rw [hdiag]
  simp only [Multiset.nodup_cons, Multiset.mem_cons, not_or, hpq, hpt, hqt]
  tauto

lemma s457629_triangle {m : ℕ} {a b c : Vertex m} {r : Multiset (Edge m)}
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    SimpleEdges (triangle a b c r) ↔
      SimpleEdges r ∧ s(a,b) ∉ r ∧ s(b,c) ∉ r ∧ s(c,a) ∉ r := by
  apply s457629_edges <;> simp [hab, hbc, hca, hab.symm, hca.symm]

lemma s457629_star {m : ℕ} {x a b c : Vertex m} {r : Rest m}
    (h : Allowed x a b c r) : SimpleEdges (S_mo_457629.star x a b c r.val) ↔ SimpleEdges r.val := by
  obtain ⟨hab,hbc,hca,hxa,hxb,hxc,hr⟩ := h
  have hn (u : Vertex m) : s(x,u) ∉ r.val := fun he => hr _ he (by simp)
  change SimpleEdges (s(x,a) ::ₘ s(x,b) ::ₘ s(x,c) ::ₘ r.val) ↔ _
  rw [s457629_edges]
  · exact ⟨And.left, fun hh => ⟨hh, hn a, hn b, hn c⟩⟩
  all_goals simp [hab, hbc, hca.symm, hxa, hxb, hxc]

lemma s457629_step {m : ℕ} {G H : Graph m} (hs : Simple G) (ho : ¬Obstruction G)
    (hm : Move G H) : Simple H := by
  rcases hm with ⟨x,a,b,c,r,ha,hG,hH⟩ | ⟨x,a,b,c,r,ha,hH,hG⟩
  · change SimpleEdges G.val at hs
    change SimpleEdges H.val
    rw [hG, s457629_triangle ha.1 ha.2.1 ha.2.2.1] at hs
    exact hH ▸ (s457629_star ha).2 hs.1
  · change SimpleEdges G.val at hs
    have hr := (s457629_star ha).1 (hG ▸ hs)
    have hn : ¬ (s(a,b) ∈ r.val ∨ s(b,c) ∈ r.val ∨ s(c,a) ∈ r.val) :=
      fun hh => ho ⟨x,a,b,c,r,ha,hG,hh⟩
    change SimpleEdges H.val
    rw [hH, s457629_triangle ha.1 ha.2.1 ha.2.2.1]
    tauto

lemma s457629_obstruct {m : ℕ} {G : Graph m} (ho : Obstruction G) :
    ∃ H : Graph m, Move G H ∧ ¬Simple H := by
  obtain ⟨x,a,b,c,r,ha,hG,hm⟩ := ho
  have hc : (triangle a b c r.val).card = (S_mo_457629.star x a b c r.val).card := by
    simp [triangle, S_mo_457629.star]
  let H : Graph m := ⟨_, hc.trans ((congrArg Multiset.card hG).symm.trans G.property)⟩
  refine ⟨H, Or.inr ⟨x,a,b,c,r,ha,rfl,hG⟩, ?_⟩
  change ¬SimpleEdges (triangle a b c r.val)
  rw [s457629_triangle ha.1 ha.2.1 ha.2.2.1]
  tauto

lemma s457629_reach {m : ℕ} (A B : SimpleState m) :
    (simpleMoves m).Reachable A B → Relation.ReflTransGen Move A.val B.val := by
  intro h
  exact ((SimpleGraph.reachable_iff_reflTransGen A B).1 h).lift Subtype.val
    (fun a b hab => hab.2)

lemma s457629_passes {m : ℕ} {G : Graph m} (hs : Simple G) :
    passes G = true ↔ ∀ B : SimpleState m,
      (simpleMoves m).Reachable ⟨G, hs⟩ B → ¬Obstruction B.val := by
  unfold passes
  rw [dif_pos hs, decide_eq_true_eq]
  constructor
  · intro h B hb
    obtain ⟨k,hk⟩ := ((simpleMoves m).reachable_iff_exists_finsetWalkLength_nonempty _ _).1 hb
    exact h B k hk
  · intro h B k hk
    exact h B (((simpleMoves m).reachable_iff_exists_finsetWalkLength_nonempty _ _).2 ⟨k,hk⟩)

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_457629.main := by
  intro m G
  by_cases hs : Simple G
  · rw [OMA.s457629_passes hs]
    constructor
    · intro h H hp
      have hr : ∃ hH : Simple H, (simpleMoves m).Reachable ⟨G, hs⟩ ⟨H, hH⟩ := by
        induction hp with
        | refl => exact ⟨hs, SimpleGraph.Reachable.rfl⟩
        | @tail J K _ hm ih =>
          obtain ⟨hj,hjR⟩ := ih
          have hk := OMA.s457629_step hj (h ⟨J,hj⟩ hjR) hm
          let A : SimpleState m := ⟨J,hj⟩
          let B : SimpleState m := ⟨K,hk⟩
          change (simpleMoves m).Reachable ⟨G, hs⟩ A at hjR
          refine ⟨hk, ?_⟩
          change (simpleMoves m).Reachable ⟨G, hs⟩ B
          by_cases he : A = B
          · rwa [← he]
          · exact hjR.trans (SimpleGraph.Adj.reachable (G := simpleMoves m) ⟨he,hm⟩)
      exact hr.choose
    · intro h B hb ho
      obtain ⟨H,hm,hn⟩ := OMA.s457629_obstruct ho
      exact hn (h H ((OMA.s457629_reach _ _ hb).tail hm))
  · simp only [passes, dif_neg hs, Bool.false_eq_true, false_iff]
    exact fun h => hs (h G .refl)
