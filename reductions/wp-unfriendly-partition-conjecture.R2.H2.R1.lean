import OMAReductions.R_wp_unfriendly_partition_conjecture_R2

namespace OMA.R_wp_unfriendly_partition_conjecture_R2_H2_R1

open SimpleGraph

/-!
Every infinite-degree vertex gets infinitely many reserved opposite-color neighbors.
A reserved finite-degree neighbor is already unfriendly because its degree is at
most two. Subject to the reserved colors, a compactness argument extends the
coloring to the other finite-degree vertices.
-/

private def HasWitnessDegree {V : Type} (G : SimpleGraph V) (w : V) : Prop :=
  (G.neighborSet w).Infinite ∨ (G.neighborSet w).ncard ≤ 2

private theorem reserve_opposites {V : Type} [Countable V] (G : SimpleGraph V)
    (cover : ∀ v, (G.neighborSet v).Infinite →
      {w | G.Adj v w ∧ HasWitnessDegree G w}.Infinite) :
    ∃ (P : Set V) (c : V → Bool),
      (∀ v, (G.neighborSet v).Infinite →
        v ∈ P ∧ {w | w ∈ P ∧ G.Adj v w ∧ c w ≠ c v}.Infinite) ∧
      (∀ w ∈ P, (G.neighborSet w).Finite →
        (G.neighborSet w).ncard ≤ 2 ∧ ∃ v ∈ P, G.Adj w v ∧ c v ≠ c w) := by
  classical
  let High := {v : V // (G.neighborSet v).Infinite}
  let : Encodable High := Encodable.ofCountable High
  let request := Encodable.decode (α := High × ℕ)
  let State := Finset V × (V → Bool)
  have fresh (v : High) (S : Finset V) :
      ∃ w, G.Adj v.1 w ∧ HasWitnessDegree G w ∧ w ∉ S := by
    obtain ⟨w, hw, hs⟩ := (cover v.1 v.2).exists_notMem_finset S
    exact ⟨w, hw.1, hw.2, hs⟩
  let choose (v : High) (S : Finset V) := (fresh v S).choose
  have picked (v : High) (S : Finset V) :
      G.Adj v.1 (choose v S) ∧ HasWitnessDegree G (choose v S) ∧ choose v S ∉ S :=
    (fresh v S).choose_spec
  let grow (s : State) (v : High) : State :=
    let w := choose v (insert v.1 s.1)
    (insert w (insert v.1 s.1), Function.update s.2 w (!s.2 v.1))
  let step (n : ℕ) (s : State) : State :=
    match request n with
    | none => s
    | some (v, _) => grow s v
  let stage (n : ℕ) : State := Nat.rec (∅, fun _ => false) step n
  have advance (n : ℕ) : (stage n).1 ⊆ (stage (n + 1)).1 ∧
      ∀ x ∈ (stage n).1, (stage (n + 1)).2 x = (stage n).2 x := by
    change _ ⊆ (step n (stage n)).1 ∧ ∀ x ∈ _, (step n (stage n)).2 x = _
    cases hr : request n with
    | none => simp [step, hr]
    | some p =>
      obtain ⟨v, j⟩ := p
      simp only [step, hr]
      change (stage n).1 ⊆ insert (choose v (insert v.1 (stage n).1))
        (insert v.1 (stage n).1) ∧ _
      refine ⟨fun x hx => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx), ?_⟩
      intro x hx
      have hne : x ≠ choose v (insert v.1 (stage n).1) := by
        intro e
        apply (picked v (insert v.1 (stage n).1)).2.2
        rw [← e]
        exact Finset.mem_insert_of_mem hx
      exact Function.update_of_ne hne _ _
  have mono : Monotone fun n => (stage n).1 :=
    monotone_nat_of_le_succ fun n => (advance n).1
  have stable (n m : ℕ) (hnm : n ≤ m) (x : V) (hx : x ∈ (stage n).1) :
      (stage m).2 x = (stage n).2 x := by
    induction m, hnm using Nat.le_induction with
    | base => rfl
    | succ m hnm ih => exact ((advance m).2 x (mono hnm hx)).trans ih
  let P : Set V := {x | ∃ n, x ∈ (stage n).1}
  let c : V → Bool := fun x => decide (∃ n, x ∈ (stage n).1 ∧ (stage n).2 x = true)
  have agrees (n : ℕ) (x : V) (hx : x ∈ (stage n).1) : c x = (stage n).2 x := by
    have aux (m : ℕ) (hm : x ∈ (stage m).1) : (stage m).2 x = (stage n).2 x := by
      rcases le_total n m with h | h
      · exact stable n m h x hx
      · exact (stable m n h x hm).symm
    have hc : (∃ m, x ∈ (stage m).1 ∧ (stage m).2 x = true) ↔
        (stage n).2 x = true := by
      constructor
      · rintro ⟨m, hm, ht⟩
        exact (aux m hm).symm.trans ht
      · exact fun h => ⟨n, hx, h⟩
    simp [c, hc]
  have grows (n : ℕ) (v : High) (j : ℕ) (hr : request n = some (v, j)) :
      stage (n + 1) = grow (stage n) v := by
    change step n (stage n) = _
    simp [step, hr]
  have witness (n : ℕ) (v : High) (j : ℕ) (hr : request n = some (v, j)) :
      let w := choose v (insert v.1 (stage n).1)
      v.1 ∈ P ∧ w ∈ P ∧ G.Adj v.1 w ∧ c w ≠ c v.1 := by
    dsimp
    let w := choose v (insert v.1 (stage n).1)
    have hpick := picked v (insert v.1 (stage n).1)
    have hv : v.1 ∈ (stage (n+1)).1 := by rw [grows n v j hr]; simp [grow]
    have hw : w ∈ (stage (n+1)).1 := by rw [grows n v j hr]; simp [grow, w]
    have hne : v.1 ≠ w := fun h => hpick.2.2 (by change w ∈ insert v.1 (stage n).1; rw [← h]; exact Finset.mem_insert_self _ _)
    refine ⟨⟨n+1, hv⟩, ⟨n+1, hw⟩, hpick.1, ?_⟩
    change c w ≠ c v.1
    rw [agrees (n + 1) w hw, agrees (n + 1) v.1 hv, grows n v j hr]
    change Function.update (stage n).2 w (!(stage n).2 v.1) w ≠
      Function.update (stage n).2 w (!(stage n).2 v.1) v.1
    rw [Function.update_self, Function.update_of_ne hne]
    cases (stage n).2 v.1 <;> decide
  refine ⟨P, c, ?_, ?_⟩
  · intro x hx
    let v : High := ⟨x, hx⟩
    let n (j : ℕ) := Encodable.encode ((v, j) : High × ℕ)
    let w (j : ℕ) := choose v (insert x (stage (n j)).1)
    have hr (j : ℕ) : request (n j) = some (v, j) := Encodable.encodek _
    have hw (j : ℕ) : x ∈ P ∧ w j ∈ P ∧ G.Adj x (w j) ∧ c (w j) ≠ c x :=
      witness (n j) v j (hr j)
    have hprev (j k : ℕ) (hjk : n j < n k) : w j ∈ (stage (n k)).1 := by
      apply mono (Nat.succ_le_of_lt hjk)
      change w j ∈ (stage (n j + 1)).1
      rw [grows (n j) v j (hr j)]
      simp [grow, w, v]
    have hinj : Function.Injective w := by
      intro j k he
      rcases lt_trichotomy (n j) (n k) with h | h | h
      · exact False.elim ((picked v (insert x (stage (n k)).1)).2.2
          (by change w k ∈ _; exact he ▸ Finset.mem_insert_of_mem (hprev j k h)))
      · exact congrArg Prod.snd (Encodable.encode_injective h)
      · exact False.elim ((picked v (insert x (stage (n j)).1)).2.2
          (by change w j ∈ _; exact he.symm ▸ Finset.mem_insert_of_mem (hprev k j h)))
    exact ⟨(hw 0).1, (Set.infinite_range_of_injective hinj).mono
      (by rintro _ ⟨j, rfl⟩; exact (hw j).2)⟩
  · intro w hw hfin
    obtain ⟨m, hm, hmin⟩ := Nat.findX hw
    cases m with
    | zero => exact False.elim (Finset.notMem_empty _ hm)
    | succ n =>
      have hbefore : w ∉ (stage n).1 := hmin n (Nat.lt_succ_self n)
      cases hr : request n with
      | none =>
        exact False.elim (hbefore (by simpa [stage, step, hr] using hm))
      | some p =>
        obtain ⟨v, j⟩ := p
        have hg := grows n v j hr
        rw [hg] at hm
        change w ∈ insert (choose v (insert v.1 (stage n).1))
          (insert v.1 (stage n).1) at hm
        rcases Finset.mem_insert.mp hm with hw' | hm
        · subst w
          have h := witness n v j hr
          exact ⟨(picked v (insert v.1 (stage n).1)).2.1.resolve_left hfin.not_infinite,
            v.1, h.1, h.2.2.1.symm, Ne.symm h.2.2.2⟩
        · rcases Finset.mem_insert.mp hm with h | h
          · exact False.elim (hfin.not_infinite (h ▸ v.2))
          · exact False.elim (hbefore h)

private lemma closed_at {V : Type} (G : SimpleGraph V) (v : V)
    (hvfin : (G.neighborSet v).Finite) :
    IsClosed {f : V → Bool | (hvfin.toFinset.filter fun w => f w = f v).card ≤
        (hvfin.toFinset.filter fun w => f w ≠ f v).card} := by
  classical
  let T : Finset V := insert v hvfin.toFinset
  let r : (V → Bool) → (T → Bool) := fun f i => f i
  have hr : Continuous r := continuous_pi fun i => continuous_apply _
  have heq : {f : V → Bool | (hvfin.toFinset.filter fun w => f w = f v).card ≤
        (hvfin.toFinset.filter fun w => f w ≠ f v).card} =
      r ⁻¹' (r '' {f : V → Bool | (hvfin.toFinset.filter fun w => f w = f v).card ≤
        (hvfin.toFinset.filter fun w => f w ≠ f v).card}) := by
    ext g
    constructor
    · intro hg
      exact ⟨g, hg, rfl⟩
    · rintro ⟨f, hf, hfg⟩
      have hag : ∀ w ∈ T, f w = g w := fun w hw => congrFun hfg ⟨w, hw⟩
      have hv : f v = g v := hag v (Finset.mem_insert_self _ _)
      have e1 : (hvfin.toFinset.filter fun w => g w = g v) =
          hvfin.toFinset.filter fun w => f w = f v :=
        Finset.filter_congr (fun w hw => by rw [hag w (Finset.mem_insert_of_mem hw), hv])
      have e2 : (hvfin.toFinset.filter fun w => g w ≠ g v) =
          hvfin.toFinset.filter fun w => f w ≠ f v :=
        Finset.filter_congr (fun w hw => by rw [hag w (Finset.mem_insert_of_mem hw), hv])
      show (hvfin.toFinset.filter fun w => g w = g v).card ≤
        (hvfin.toFinset.filter fun w => g w ≠ g v).card
      rw [e1, e2]
      exact hf
  rw [heq]
  exact (isClosed_discrete _).preimage hr

private theorem finite_at_unpinned {V : Type} (G : SimpleGraph V) (P : Set V)
    (c : V → Bool) (hlf : ∀ v : {x // x ∉ P}, (G.neighborSet v.val).Finite)
    (u : Finset {x // x ∉ P}) :
    ∃ f : V → Bool, (∀ x ∈ P, f x = c x) ∧ ∀ v ∈ u,
      ((hlf v).toFinset.filter fun w => f w = f v.val).card ≤
        ((hlf v).toFinset.filter fun w => f w ≠ f v.val).card := by
  classical
  let S : Finset V := u.image Subtype.val ∪ u.biUnion (fun v => (hlf v).toFinset)
  let Φ : (V → Bool) → ℕ := fun f =>
    ∑ x ∈ S, ∑ y ∈ S, if G.Adj x y ∧ f x = f y then 1 else 0
  obtain ⟨f, hfp, hf⟩ : ∃ f, (∀ x ∈ P, f x = c x) ∧
      ∀ g, (∀ x ∈ P, g x = c x) → Φ f ≤ Φ g := by
    let I := {n | ∃ f : V → Bool, (∀ x ∈ P, f x = c x) ∧ Φ f = n}
    obtain ⟨f, hfp, heq⟩ := Nat.sInf_mem (s := I) ⟨Φ c, c, fun x _ => rfl, rfl⟩
    exact ⟨f, hfp, fun g hg => heq ▸ Nat.sInf_le ⟨g, hg, rfl⟩⟩
  refine ⟨f, hfp, ?_⟩
  rintro ⟨v, hvP⟩ hvu
  have hvS : v ∈ S := Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨v, hvP⟩, hvu, rfl⟩)
  have hNS : (hlf ⟨v, hvP⟩).toFinset ⊆ S := fun w hw =>
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨⟨v, hvP⟩, hvu, hw⟩)
  obtain ⟨g, hg⟩ : ∃ g : V → Bool, g = Function.update f v (!f v) := ⟨_, rfl⟩
  have hgv : g v = !f v := by rw [hg, Function.update_self]
  have hgo : ∀ x, x ≠ v → g x = f x := fun x hx => by rw [hg, Function.update_of_ne hx]
  have key : ∀ h : V → Bool, Φ h =
      2 * (∑ y ∈ S, if G.Adj v y ∧ h v = h y then 1 else 0) +
        ∑ x ∈ S.erase v, ∑ y ∈ S.erase v, if G.Adj x y ∧ h x = h y then 1 else 0 :=
    fun h => OMA.R_wp_unfriendly_partition_conjecture_R2.split_sum S (fun x y => if G.Adj x y ∧ h x = h y then 1 else 0) v hvS
      (fun x y => by simp only [G.adj_comm x y, @eq_comm _ (h x) (h y)]) (by simp)
  have hR : (∑ x ∈ S.erase v, ∑ y ∈ S.erase v, if G.Adj x y ∧ g x = g y then 1 else 0) =
      ∑ x ∈ S.erase v, ∑ y ∈ S.erase v, if G.Adj x y ∧ f x = f y then 1 else 0 := by
    apply Finset.sum_congr rfl
    intro x hx
    apply Finset.sum_congr rfl
    intro y hy
    rw [hgo x (Finset.ne_of_mem_erase hx), hgo y (Finset.ne_of_mem_erase hy)]
  have hA : ∀ h : V → Bool, (∑ y ∈ S, if G.Adj v y ∧ h v = h y then 1 else 0) =
      ((hlf ⟨v, hvP⟩).toFinset.filter fun w => h w = h v).card := by
    intro h
    rw [← Finset.card_filter]
    congr 1
    ext y
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, mem_neighborSet]
    constructor
    · rintro ⟨_, ha, he⟩
      exact ⟨ha, he.symm⟩
    · rintro ⟨ha, he⟩
      exact ⟨hNS (by simpa using ha), ha, he.symm⟩
  have hB : ((hlf ⟨v, hvP⟩).toFinset.filter fun w => g w = g v) =
      (hlf ⟨v, hvP⟩).toFinset.filter fun w => f w ≠ f v := by
    apply Finset.filter_congr
    intro w hw
    have hwv : w ≠ v := (G.ne_of_adj (by simpa using hw)).symm
    rw [hgo w hwv, hgv]
    cases f w <;> cases f v <;> simp
  have hgP : ∀ x ∈ P, g x = c x := by
    intro x hx
    rw [hgo x (fun h => hvP (h ▸ hx)), hfp x hx]
  have hmin := hf g hgP
  rw [key f, key g, hR, hA f, hA g, hB] at hmin
  change ((hlf ⟨v, hvP⟩).toFinset.filter fun w => f w = f v).card ≤
    ((hlf ⟨v, hvP⟩).toFinset.filter fun w => f w ≠ f v).card
  omega


private theorem extend_at_unpinned {V : Type} (G : SimpleGraph V) (P : Set V)
    (c : V → Bool) (hlf : ∀ v : {x // x ∉ P}, (G.neighborSet v.val).Finite) :
    ∃ f : V → Bool, (∀ x ∈ P, f x = c x) ∧ ∀ v : {x // x ∉ P},
      ((hlf v).toFinset.filter fun w => f w = f v.val).card ≤
        ((hlf v).toFinset.filter fun w => f w ≠ f v.val).card := by
  classical
  let fixed : Set (V → Bool) := {f | ∀ x ∈ P, f x = c x}
  have hfcl : IsClosed fixed := by
    change IsClosed {f : V → Bool | ∀ x ∈ P, f x = c x}
    simpa only [Set.ofPred_forall] using
      isClosed_iInter (fun x : V => isClosed_iInter (fun _ : x ∈ P =>
        isClosed_eq (continuous_apply x) continuous_const))
  obtain ⟨f, hf, hg⟩ := (isCompact_univ (X := V → Bool)).of_isClosed_subset hfcl
    (Set.subset_univ fixed) |>.inter_iInter_nonempty
    (fun v : {x // x ∉ P} => {f : V → Bool |
      ((hlf v).toFinset.filter fun w => f w = f v.val).card ≤
        ((hlf v).toFinset.filter fun w => f w ≠ f v.val).card})
    (fun v => closed_at G v.val (hlf v))
    (fun u => by
      obtain ⟨f, hf, hg⟩ := finite_at_unpinned G P c hlf u
      exact ⟨f, hf, Set.mem_iInter₂.mpr hg⟩)
  exact ⟨f, hf, Set.mem_iInter.mp hg⟩

private theorem count_le_of_filter {V : Type} (G : SimpleGraph V) (f : V → Bool)
    (v : V) (hv : (G.neighborSet v).Finite)
    (h : (hv.toFinset.filter fun w => f w = f v).card ≤
      (hv.toFinset.filter fun w => f w ≠ f v).card) :
    Cardinal.mk {w // G.Adj v w ∧ f w = f v} ≤
      Cardinal.mk {w // G.Adj v w ∧ f w ≠ f v} := by
  classical
  have card (p : V → Prop) [DecidablePred p] :
      Cardinal.mk {w // G.Adj v w ∧ p w} = ((hv.toFinset.filter p).card : Cardinal) := by
    rw [← Cardinal.mk_coe_finset]
    exact Cardinal.mk_congr (Equiv.subtypeEquivRight (fun w => by simp))
  rw [card (fun w => f w = f v), card (fun w => f w ≠ f v)]
  exact Nat.cast_le.mpr h

/-- A countable graph has an unfriendly partition if every infinite-degree vertex has infinitely
many neighbors which either have infinite degree themselves or have degree at most two. -/
theorem unfriendly_of_infinite_witness_neighbors {V : Type} [Countable V] (G : SimpleGraph V)
    (cover : ∀ v, (G.neighborSet v).Infinite →
      {w | G.Adj v w ∧ HasWitnessDegree G w}.Infinite) :
    ∃ f : V → Bool, ∀ v : V,
      Cardinal.mk {w // G.Adj v w ∧ f w = f v} ≤ Cardinal.mk {w // G.Adj v w ∧ f w ≠ f v} := by
  classical
  obtain ⟨P, c, hhigh, hlow⟩ := reserve_opposites G cover
  have hlf (v : {x // x ∉ P}) : (G.neighborSet v.val).Finite :=
    Set.not_infinite.mp (fun h => v.2 (hhigh v.val h).1)
  obtain ⟨f, hf, hfree⟩ := extend_at_unpinned G P c hlf
  refine ⟨f, fun v => ?_⟩
  by_cases hinf : (G.neighborSet v).Infinite
  · obtain ⟨hv, hw⟩ := hhigh v hinf
    have hInf : {w | G.Adj v w ∧ f w ≠ f v}.Infinite := hw.mono (by
      intro w hw
      rcases hw with ⟨hP, ha, hn⟩
      exact ⟨ha, by simpa only [hf w hP, hf v hv] using hn⟩)
    exact Cardinal.mk_le_aleph0.trans (Cardinal.aleph0_le_mk_iff.mpr hInf.to_subtype)
  · by_cases hvP : v ∈ P
    · have hfin := Set.not_infinite.mp hinf
      obtain ⟨hsmall, w, hwP, hwA, hwC⟩ := hlow v hvP hfin
      apply count_le_of_filter G f v hfin
      have hpos : 0 < (hfin.toFinset.filter fun w => f w ≠ f v).card := by
        apply Finset.card_pos.mpr
        refine ⟨w, Finset.mem_filter.mpr ⟨by simpa using hwA, ?_⟩⟩
        simpa only [hf w hwP, hf v hvP] using hwC
      have htotal := Finset.card_filter_add_card_filter_not
        (s := hfin.toFinset) (fun w => f w = f v)
      change (hfin.toFinset.filter fun w => f w = f v).card +
        (hfin.toFinset.filter fun w => f w ≠ f v).card = hfin.toFinset.card at htotal
      rw [Set.ncard_eq_toFinset_card _ hfin] at hsmall
      omega
    · exact count_le_of_filter G f v (hlf ⟨v, hvP⟩) (hfree ⟨v, hvP⟩)

/-- The case where every infinite-degree vertex has infinitely many neighbors of infinite
degree or degree at most two. -/
def H1 : Prop :=
  ∀ (V : Type) [Countable V] (G : SimpleGraph V),
    (∀ v, (G.neighborSet v).Infinite →
      {w | G.Adj v w ∧ HasWitnessDegree G w}.Infinite) →
    ∃ f : V → Bool, ∀ v : V,
      Cardinal.mk {w // G.Adj v w ∧ f w = f v} ≤ Cardinal.mk {w // G.Adj v w ∧ f w ≠ f v}

/-- The remaining case has an infinite-degree vertex with only finitely many neighbors of
infinite degree or degree at most two. -/
def H2 : Prop :=
  ∀ (V : Type) [Countable V] (G : SimpleGraph V),
    {v | (G.neighborSet v).Infinite}.Infinite →
    (∃ v, (G.neighborSet v).Infinite ∧ {w | G.Adj v w ∧ HasWitnessDegree G w}.Finite) →
    ∃ f : V → Bool, ∀ v : V,
      Cardinal.mk {w // G.Adj v w ∧ f w = f v} ≤ Cardinal.mk {w // G.Adj v w ∧ f w ≠ f v}

theorem main : H1 → H2 → OMA.R_wp_unfriendly_partition_conjecture_R2.H2 := by
  intro h1 h2 V inst G hInf
  by_cases h : ∀ v, (G.neighborSet v).Infinite →
    {w | G.Adj v w ∧ HasWitnessDegree G w}.Infinite
  · exact h1 V G h
  · push Not at h
    obtain ⟨v, hv, hw⟩ := h
    exact h2 V G hInf ⟨v, hv, hw⟩

end OMA.R_wp_unfriendly_partition_conjecture_R2_H2_R1
