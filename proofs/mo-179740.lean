import OMAStatements.S_mo_179740
import Mathlib.Order.Irreducible
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic

open OMA.S_mo_179740

namespace OMA.P_mo_179740

variable {L : Type} [DistribLattice L] [BoundedOrder L]

lemma split_sum {k : ℕ} {c : Fin k → L} (h : IsOrthogonalDecomp c) (x : L) :
    Finset.univ.sup (fun i => x ⊓ c i) = x := by
  rw [← Finset.sup_inf_distrib_left, h.1, inf_top_eq]

lemma complement_piece {k : ℕ} {c : Fin k → L} (h : IsOrthogonalDecomp c) (i : Fin k) :
    OMA.S_mo_179740.IsComplemented (c i) := by
  let d := (Finset.univ.erase i).sup c
  refine ⟨d, ?_, ?_⟩
  · dsimp [d]
    rw [Finset.sup_inf_distrib_left]
    exact (Finset.sup_eq_bot_iff _ _).2 fun j hj => h.2 i j (Finset.ne_of_mem_erase hj).symm
  · dsimp [d]
    rw [← Finset.sup_insert, Finset.insert_erase (Finset.mem_univ i), h.1]

lemma factors_exist [Fintype L] (x : L) :
    ∃ S : Finset L, S.sup id = x ∧ (∀ a ∈ S, IsFactorIndecomposable a) ∧
      (∀ a ∈ S, ∀ b ∈ S, a ≠ b → Disjoint a b) := by
  classical
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    by_cases hx : x = ⊥
    · subst x
      exact ⟨∅, by simp⟩
    by_cases h : IsFactorIndecomposable x
    · exact ⟨{x}, by simp [h]⟩
    have hs : ∃ b c : L, b ⊔ c = x ∧ b ⊓ c = ⊥ ∧ b ≠ ⊥ ∧ c ≠ ⊥ := by
      unfold IsFactorIndecomposable at h
      push_neg at h
      exact h hx
    obtain ⟨b,c,hbc,hd,hb,hc⟩ := hs
    have hdis : Disjoint b c := disjoint_iff.mpr hd
    have hb' : b < x := lt_of_le_of_ne (hbc ▸ le_sup_left) fun he =>
      hc (hdis.eq_bot_of_ge (he ▸ (hbc ▸ le_sup_right)))
    have hc' : c < x := lt_of_le_of_ne (hbc ▸ le_sup_right) fun he =>
      hb (hdis.eq_bot_of_le (he ▸ (hbc ▸ le_sup_left)))
    obtain ⟨S,hS,hiS,hdS⟩ := ih b hb'
    obtain ⟨T,hT,hiT,hdT⟩ := ih c hc'
    have cross : ∀ a ∈ S, ∀ z ∈ T, Disjoint a z := fun a ha z hz =>
      hdis.mono (hS ▸ Finset.le_sup (f := id) ha) (hT ▸ Finset.le_sup (f := id) hz)
    refine ⟨S ∪ T, by rw [Finset.sup_union, hS, hT, hbc], ?_, ?_⟩
    · intro a ha
      exact (Finset.mem_union.1 ha).elim (hiS a) (hiT a)
    · intro a ha z hz hn
      rcases Finset.mem_union.1 ha with ha | ha <;> rcases Finset.mem_union.1 hz with hz | hz
      · exact hdS a ha z hz hn
      · exact cross a ha z hz
      · exact (cross z hz a ha).symm
      · exact hdT a ha z hz hn

lemma indecomp_le {a b : L} (ha : IsFactorIndecomposable a)
    (hb : OMA.S_mo_179740.IsComplemented b) (hn : a ⊓ b ≠ ⊥) : a ≤ b := by
  obtain ⟨c,hbc,ht⟩ := hb
  have hj : (a ⊓ b) ⊔ (a ⊓ c) = a := by rw [← inf_sup_left, ht, inf_top_eq]
  have hd : (a ⊓ b) ⊓ (a ⊓ c) = ⊥ :=
    (Disjoint.mono inf_le_right inf_le_right (disjoint_iff.mpr hbc)).eq_bot
  have he := (ha.2 _ _ hj hd).resolve_left hn
  exact inf_eq_left.mp (by simpa [he] using hj)

lemma match_piece {k m : ℕ} {a : Fin k → L} {b : Fin m → L}
    (ha : IsOrthogonalDecomp a) (hia : ∀ i, IsFactorIndecomposable (a i))
    (hb : IsOrthogonalDecomp b) (hib : ∀ j, IsFactorIndecomposable (b j)) (i : Fin k) :
    ∃ j, b j = a i := by
  classical
  obtain ⟨j,hj⟩ : ∃ j, a i ⊓ b j ≠ ⊥ := by
    by_contra! hn
    exact (hia i).1 ((split_sum hb (a i)).symm.trans ((Finset.sup_eq_bot_iff _ _).2 fun j _ => hn j))
  have h1 := indecomp_le (hia i) (complement_piece hb j) hj
  have h2 := indecomp_le (hib j) (complement_piece ha i) (by rwa [inf_comm])
  exact ⟨j, le_antisymm h2 h1⟩

lemma piece_inj {k : ℕ} {a : Fin k → L} (ha : IsOrthogonalDecomp a)
    (hia : ∀ i, IsFactorIndecomposable (a i)) : Function.Injective a := by
  intro i j h
  by_contra hn
  have hb := ha.2 i j hn
  rw [h, inf_idem] at hb
  exact (hia j).1 hb

lemma irred_iff {a : L} : IsJoinIrred a ↔ SupIrred a := by
  simp only [IsJoinIrred, SupIrred, isMin_iff_eq_bot]
  exact and_congr_right fun _ => ⟨fun h _ _ he => (h _ _ he).imp Eq.symm Eq.symm,
    fun h _ _ he => (h he).imp Eq.symm Eq.symm⟩

lemma reduce_decomp [DecidableEq L] (S : Finset L) :
    (∀ a ∈ S, IsJoinIrred a) → ∃ T : Finset L, IsIrredJoinDecomp (S.sup id) T := by
  apply Finset.eraseInduction (p := fun S => (∀ a ∈ S, IsJoinIrred a) →
    ∃ T : Finset L, IsIrredJoinDecomp (S.sup id) T) _ S
  intro S ih hS
  by_cases h : ∀ a ∈ S, (S.erase a).sup id ≠ S.sup id
  · exact ⟨S,hS,rfl,h⟩
  · push_neg at h
    obtain ⟨a,ha,he⟩ := h
    obtain ⟨T,hT⟩ := ih a ha (fun z hz => hS z (Finset.mem_of_mem_erase hz))
    exact ⟨T,he ▸ hT⟩

lemma antichain_decomp [DecidableEq L] {x : L} {S : Finset L}
    (h : IsIrredJoinDecomp x S) {a b : L} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≤ b) : a = b := by
  by_contra hn
  apply h.2.2 a ha
  rw [← h.2.1]
  refine le_antisymm (Finset.sup_mono (Finset.erase_subset _ _)) (Finset.sup_le fun z hz => ?_)
  by_cases hz' : z = a
  · subst z
    exact hab.trans (Finset.le_sup (f := id) (Finset.mem_erase.2 ⟨Ne.symm hn,hb⟩))
  · exact Finset.le_sup (f := id) (Finset.mem_erase.2 ⟨hz',hz⟩)

lemma decomp_subset [DecidableEq L] {x : L} {S T : Finset L}
    (hS : IsIrredJoinDecomp x S) (hT : IsIrredJoinDecomp x T) : S ⊆ T := by
  intro a ha
  have h1 : a ≤ T.sup (id : L → L) := by rw [hT.2.1, ← hS.2.1]; exact Finset.le_sup (f := id) ha
  obtain ⟨b,hb,hab⟩ := (irred_iff.1 (hS.1 a ha)).supPrime.le_finset_sup.1 h1
  have h2 : b ≤ S.sup (id : L → L) := by rw [hS.2.1, ← hT.2.1]; exact Finset.le_sup (f := id) hb
  obtain ⟨c,hc,hbc⟩ := (irred_iff.1 (hT.1 b hb)).supPrime.le_finset_sup.1 h2
  have h := antichain_decomp hS ha hc (hab.trans hbc)
  have he : a = b := le_antisymm hab (h ▸ hbc)
  exact he ▸ hb

lemma diamond_atom (a : DiamondM3)
    (h : a = DiamondM3.e1 ∨ a = DiamondM3.e2 ∨ a = DiamondM3.e3) :
    OMA.S_mo_179740.IsComplemented a ∧ IsFactorIndecomposable a := by
  rcases h with rfl | rfl | rfl
  · refine ⟨⟨DiamondM3.e2,rfl,rfl⟩,by decide,?_⟩
    intro b c h hd
    change DiamondM3.inf b c = DiamondM3.bot at hd
    change DiamondM3.sup b c = DiamondM3.e1 at h
    change b = DiamondM3.bot ∨ c = DiamondM3.bot
    cases b <;> cases c <;> simp [DiamondM3.sup, DiamondM3.inf] at h hd ⊢
  · refine ⟨⟨DiamondM3.e1,rfl,rfl⟩,by decide,?_⟩
    intro b c h hd
    change DiamondM3.inf b c = DiamondM3.bot at hd
    change DiamondM3.sup b c = DiamondM3.e2 at h
    change b = DiamondM3.bot ∨ c = DiamondM3.bot
    cases b <;> cases c <;> simp [DiamondM3.sup, DiamondM3.inf] at h hd ⊢
  · refine ⟨⟨DiamondM3.e1,rfl,rfl⟩,by decide,?_⟩
    intro b c h hd
    change DiamondM3.inf b c = DiamondM3.bot at hd
    change DiamondM3.sup b c = DiamondM3.e3 at h
    change b = DiamondM3.bot ∨ c = DiamondM3.bot
    cases b <;> cases c <;> simp [DiamondM3.sup, DiamondM3.inf] at h hd ⊢

end OMA.P_mo_179740

open OMA.P_mo_179740

theorem OMA.solution : type_of% @OMA.S_mo_179740.main := by
  classical
  refine ⟨?_,?_,?_,?_⟩
  · intro L _ _ k c h
    refine ⟨split_sum h,?_⟩
    intro y hy j
    refine le_antisymm ?_ (le_inf (Finset.le_sup (Finset.mem_univ j)) (hy j))
    rw [Finset.sup_inf_distrib_right]
    apply Finset.sup_le
    intro i _
    by_cases hij : i = j
    · subst i
      exact inf_le_left
    · exact bot_le.trans' ((Disjoint.mono_left (hy i) (disjoint_iff.mpr (h.2 i j hij))).eq_bot.le)
  · intro L _ _ _ _
    constructor
    · obtain ⟨S,hS,hi,hd⟩ := factors_exist (⊤ : L)
      let e := S.equivFin.symm
      let a : Fin S.card → L := fun i => (e i).val
      have ho : IsOrthogonalDecomp a := by
        constructor
        · refine le_antisymm le_top ?_
          rw [← hS]
          apply Finset.sup_le
          intro z hz
          have he : a (e.symm ⟨z,hz⟩) = z := by simp [a]
          rw [← he]
          exact Finset.le_sup (f := a) (Finset.mem_univ (e.symm ⟨z,hz⟩))
        · intro i j hn
          exact (hd _ (e i).property _ (e j).property
            (fun h => hn (e.injective (Subtype.ext h)))).eq_bot
      exact ⟨S.card,a,ho,fun i => ⟨complement_piece ho i,hi _ (e i).property⟩⟩
    · intro k m a b ha hia hb hib
      choose f hf using match_piece ha hia hb hib
      choose g hg using match_piece hb hib ha hia
      have hf' : Function.Bijective f := by
        refine ⟨?_,?_⟩
        · intro i j h
          apply piece_inj ha hia
          rw [← hf i, ← hf j, h]
        · intro j
          exact ⟨g j, piece_inj hb hib ((hf (g j)).trans (hg j))⟩
      exact ⟨Equiv.ofBijective f hf',hf⟩
  · intro L _ _ _ _ x
    constructor
    · obtain ⟨S,hS,hi⟩ := exists_supIrred_decomposition x
      rw [← hS]
      exact reduce_decomp S (fun a ha => irred_iff.2 (hi ha))
    · intro S T hS hT
      exact Finset.Subset.antisymm (decomp_subset hS hT) (decomp_subset hT hS)
  · refine ⟨?_,?_,?_⟩
    · intro a b c h
      change DiamondM3.le a c at h
      change DiamondM3.sup a (DiamondM3.inf b c) = DiamondM3.inf (DiamondM3.sup a b) c
      cases a <;> cases b <;> cases c <;> simp [DiamondM3.le, DiamondM3.inf, DiamondM3.sup] at *
    · decide
    · let a : Fin 2 → DiamondM3 := fun i => if i = 0 then DiamondM3.e1 else DiamondM3.e2
      let b : Fin 2 → DiamondM3 := fun i => if i = 0 then DiamondM3.e1 else DiamondM3.e3
      have hu : (Finset.univ : Finset (Fin 2)) = {0,1} := by decide
      have oa : IsOrthogonalDecomp a := by
        constructor
        · rw [hu, Finset.sup_insert, Finset.sup_singleton]
          rfl
        · intro i j h
          fin_cases i <;> fin_cases j <;> first | contradiction | rfl
      have ob : IsOrthogonalDecomp b := by
        constructor
        · rw [hu, Finset.sup_insert, Finset.sup_singleton]
          rfl
        · intro i j h
          fin_cases i <;> fin_cases j <;> first | contradiction | rfl
      refine ⟨a,b,oa,?_,ob,?_,?_⟩
      · intro i
        apply diamond_atom
        fin_cases i <;> simp [a]
      · intro i
        apply diamond_atom
        fin_cases i <;> simp [b]
      · rintro ⟨e,he⟩
        have h := he 1
        generalize e 1 = j at h
        fin_cases j <;> simp [a,b] at h
