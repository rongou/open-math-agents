import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H3_R1

namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R1_H2_R1

private theorem insert_apex_iff {N : ℕ} [NeZero N]
    {g : Fin N → Fin N → Fin N → Bool}
    (apex : ∀ b c, 0 < b → b < c → g 0 b c = true)
    (S : Finset (Fin N)) (away : 0 ∉ S) :
  let C := Fin N → Fin N → Fin N → Bool
  let polygon (g : C) (S : Finset _) : Prop :=
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a < b → b < c → c < d →
      g a b c = g a b d ∧ g a c d = g b c d
  let positive (g : C) (S : Finset _) : Prop :=
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → g a b c = true
  polygon g (insert 0 S) ↔ positive g S := by
  intro C polygon positive
  constructor
  · intro poly a ha b hb c hc ab bc
    have oa : 0 < a := Fin.pos_iff_ne_zero.mpr fun h => away (h ▸ ha)
    have eq := (poly 0 (Finset.mem_insert_self _ _) a (Finset.mem_insert_of_mem ha)
      b (Finset.mem_insert_of_mem hb) c (Finset.mem_insert_of_mem hc) oa ab bc).2
    exact eq.symm.trans (apex b c (oa.trans ab) bc)
  · intro chain a ha b hb c hc d hd ab bc cd
    have ob : 0 < b := lt_of_le_of_lt (Fin.zero_le _) ab
    have oc : 0 < c := ob.trans bc
    have od : 0 < d := oc.trans cd
    have inside (i : Fin N) (hi : i ∈ insert 0 S) (oi : 0 < i) : i ∈ S :=
      (Finset.mem_insert.mp hi).resolve_left oi.ne'
    have hb' := inside b hb ob
    have hc' := inside c hc oc
    have hd' := inside d hd od
    rcases Finset.mem_insert.mp ha with rfl | ha'
    · exact ⟨(apex b c ob bc).trans (apex b d ob (bc.trans cd)).symm,
        (apex c d oc cd).trans (chain b hb' c hc' d hd' bc cd).symm⟩
    · exact ⟨(chain a ha' b hb' c hc' ab bc).trans
        (chain a ha' b hb' d hd' ab (bc.trans cd)).symm,
        (chain a ha' c hc' d hd' (ab.trans bc) cd).trans
          (chain b hb' c hc' d hd' bc cd).symm⟩

private theorem chart_dichotomy {N : ℕ} [NeZero N]
    {g : Fin N → Fin N → Fin N → Bool}
    (apex : ∀ b c, 0 < b → b < c → g 0 b c = true)
    (S : Finset (Fin N)) (away : 0 ∉ S) (k : ℕ) :
  let C := Fin N → Fin N → Fin N → Bool
  let polygon (g : C) (S : Finset _) : Prop :=
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a < b → b < c → c < d →
      g a b c = g a b d ∧ g a c d = g b c d
  let positive (g : C) (S : Finset _) : Prop :=
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → g a b c = true
  (∃ T ⊆ insert 0 S, T.card = k+1 ∧ polygon g T) ↔
    (∃ T ⊆ S, T.card = k+1 ∧ polygon g T) ∨
    (∃ T ⊆ S, T.card = k ∧ positive g T) := by
  intro C polygon positive
  constructor
  · rintro ⟨T, sub, card, poly⟩
    by_cases zero : 0 ∈ T
    · let U := T.erase 0
      have awayU : 0 ∉ U := Finset.notMem_erase _ _
      have recover : insert 0 U = T := Finset.insert_erase zero
      have subU : U ⊆ S := by
        intro i hi
        obtain ⟨ne, mem⟩ := Finset.mem_erase.mp hi
        exact (Finset.mem_insert.mp (sub mem)).resolve_left ne
      have cardU : U.card = k := by
        have step := Finset.card_insert_of_notMem awayU
        rw [recover, card] at step
        omega
      exact Or.inr ⟨U, subU, cardU, (insert_apex_iff apex U awayU).mp (recover ▸ poly)⟩
    · apply Or.inl
      refine ⟨T, ?_, card, poly⟩
      intro i hi
      rcases Finset.mem_insert.mp (sub hi) with rfl | mem
      · exact False.elim (zero hi)
      · exact mem
  · rintro (⟨T, sub, card, poly⟩ | ⟨T, sub, card, chain⟩)
    · exact ⟨T, fun _ hi => Finset.mem_insert_of_mem (sub hi), card, poly⟩
    · have awayT : 0 ∉ T := fun h => away (sub h)
      refine ⟨insert 0 T, ?_, ?_, (insert_apex_iff apex T awayT).mpr chain⟩
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl | mem
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (sub mem)
      · rw [Finset.card_insert_of_notMem awayT, card]

private theorem exterior_witness {N : ℕ} [NeZero N]
    (g : Fin N → Fin N → Fin N → Bool) (m k : ℕ)
    (A : Finset (Fin N)) (q : Fin N) :
    let poly (S : Finset (Fin N)) : Prop :=
      ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a < b → b < c → c < d →
        g a b c = g a b d ∧ g a c d = g b c d
    0 ∉ A → A.card = m → q ≠ 0 → q ∉ A →
    (¬ ∃ T ⊆ A, T.card = k + 1 ∧ poly T) →
    (∀ S : Finset (Fin N), 0 ∉ S → S.card = m + 1 →
      ∃ T ⊆ S, T.card = k + 1 ∧ poly T) →
    ∃ P ⊆ A, P.card = k ∧ poly (insert q P) := by
  dsimp only
  intro noZero sizeA qNeZero qNotA deficient hereditary
  have insertNoZero : 0 ∉ insert q A := by
    intro h
    rcases Finset.mem_insert.mp h with eq | hA
    · exact qNeZero eq.symm
    · exact noZero hA
  have insertSize : (insert q A).card = m + 1 := by
    rw [Finset.card_insert_of_notMem qNotA, sizeA]
  obtain ⟨T, subT, sizeT, polygonT⟩ := hereditary (insert q A) insertNoZero insertSize
  have qInT : q ∈ T := by
    by_contra absent
    apply deficient
    refine ⟨T, ?_, sizeT, polygonT⟩
    intro p hp
    exact (Finset.mem_insert.mp (subT hp)).resolve_left (fun eq => absent (eq ▸ hp))
  refine ⟨T.erase q, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨ne, hpT⟩ := Finset.mem_erase.mp hp
    exact (Finset.mem_insert.mp (subT hpT)).resolve_left ne
  · simp [Finset.card_erase_of_mem qInT, sizeT]
  · rw [Finset.insert_erase qInT]
    exact polygonT

/-- Heredity forces a larger polygon across two separated blocks with
uniform colors for all mixed triples and for the right block. -/
private theorem uniform_block_forces {N : ℕ} [NeZero N]
    (g : Fin N → Fin N → Fin N → Bool) (m k : ℕ)
    (A B : Finset (Fin N)) (s t : Bool) :
    let poly (S : Finset (Fin N)) : Prop :=
      ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a < b → b < c → c < d →
        g a b c = g a b d ∧ g a c d = g b c d
    0 ∉ A → 0 ∉ B → A.card ≤ m → m + 2 ≤ A.card + B.card →
    (∀ a ∈ A, ∀ b ∈ B, a < b) →
    (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ B, a < b → g a b c = s) →
    (∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ B, b < c → g a b c = t) →
    (∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, a < b → b < c → g a b c = t) →
    (¬ ∃ T ⊆ A, T.card = k ∧ poly T) →
    (∀ S : Finset (Fin N), 0 ∉ S → S.card = m + 1 → ∃ T ⊆ S, T.card = k ∧ poly T) →
    ∃ T : Finset (Fin N), 0 ∉ T ∧ T.card = k + 1 ∧ poly T := by
  classical
  intro poly zeroA zeroB small large separated twoA twoB allB deficient heredity
  have enough : m + 1 - A.card < B.card := by omega
  obtain ⟨U,subU,sizeU⟩ := Finset.exists_subset_card_eq enough.le
  have disjoint : Disjoint A U := Finset.disjoint_left.mpr (fun {i} ha hu =>
    (lt_irrefl i) (separated i ha i (subU hu)))
  have threshold : (A ∪ U).card = m + 1 := by
    rw [Finset.card_union_of_disjoint disjoint,sizeU]
    omega
  have zeroAU : 0 ∉ A ∪ U := fun h =>
    (Finset.mem_union.mp h).elim zeroA (fun hu => zeroB (subU hu))
  obtain ⟨T,subT,sizeT,oldPoly⟩ := heredity (A ∪ U) zeroAU threshold
  obtain ⟨q,hq,hqB⟩ : ∃ q ∈ T, q ∈ B := by
    by_contra! absent
    apply deficient
    refine ⟨T,fun i hi => (Finset.mem_union.mp (subT hi)).resolve_right
      (fun hu => absent i hi (subU hu)),sizeT,oldPoly⟩
  have oldColor (a b c : Fin N) (ha : a ∈ T ∩ A) (hb : b ∈ T ∩ A)
      (hc : c ∈ T ∩ A) (ab : a < b) (bc : b < c) : g a b c = s := by
    obtain ⟨haT,haA⟩ := Finset.mem_inter.mp ha
    obtain ⟨hbT,hbA⟩ := Finset.mem_inter.mp hb
    obtain ⟨hcT,hcA⟩ := Finset.mem_inter.mp hc
    exact (oldPoly a haT b hbT c hcT q hq ab bc (separated c hcA q hqB)).1.trans
      (twoA a haA b hbA q hqB ab)
  have enlarged : poly ((T ∩ A) ∪ B) := by
    let E := (T ∩ A) ∪ B
    have earlier {a b : Fin N} (ha : a ∈ E) (hb : b ∈ T ∩ A) (ab : a < b) :
        a ∈ T ∩ A :=
      (Finset.mem_union.mp ha).resolve_right
        (fun h => ab.asymm (separated b (Finset.mem_inter.mp hb).2 a h))
    have later {a b : Fin N} (ha : a ∈ B) (hb : b ∈ E) (ab : a < b) : b ∈ B :=
      (Finset.mem_union.mp hb).resolve_left
        (fun h => ab.asymm (separated b (Finset.mem_inter.mp h).2 a ha))
    intro a ha b hb c hc d hd ab bc cd
    rcases Finset.mem_union.mp hc with hcA | hcB
    · have hbA := earlier hb hcA bc
      have haA := earlier ha hbA ab
      rcases Finset.mem_union.mp hd with hdA | hdB
      · exact oldPoly a (Finset.mem_inter.mp haA).1 b (Finset.mem_inter.mp hbA).1
          c (Finset.mem_inter.mp hcA).1 d (Finset.mem_inter.mp hdA).1 ab bc cd
      · have aa := (Finset.mem_inter.mp haA).2
        have ba := (Finset.mem_inter.mp hbA).2
        have ca := (Finset.mem_inter.mp hcA).2
        exact ⟨(oldColor a b c haA hbA hcA ab bc).trans (twoA a aa b ba d hdB ab).symm,
          (twoA a aa c ca d hdB (ab.trans bc)).trans (twoA b ba c ca d hdB bc).symm⟩
    · have hdB := later hcB hd cd
      rcases Finset.mem_union.mp hb with hbA | hbB
      · have aa := (Finset.mem_inter.mp (earlier ha hbA ab)).2
        have ba := (Finset.mem_inter.mp hbA).2
        exact ⟨(twoA a aa b ba c hcB ab).trans (twoA a aa b ba d hdB ab).symm,
          (twoB a aa c hcB d hdB cd).trans (twoB b ba c hcB d hdB cd).symm⟩
      · rcases Finset.mem_union.mp ha with haA | haB
        · have aa := (Finset.mem_inter.mp haA).2
          exact ⟨(twoB a aa b hbB c hcB bc).trans (twoB a aa b hbB d hdB (bc.trans cd)).symm,
            (twoB a aa c hcB d hdB cd).trans (allB b hbB c hcB d hdB bc cd).symm⟩
        · exact ⟨(allB a haB b hbB c hcB ab bc).trans
              (allB a haB b hbB d hdB ab (bc.trans cd)).symm,
            (allB a haB c hcB d hdB (ab.trans bc) cd).trans (allB b hbB c hcB d hdB bc cd).symm⟩
  obtain ⟨b,hb,outside⟩ := Finset.exists_mem_notMem_of_card_lt_card (sizeU.trans_lt enough)
  have fresh : b ∉ T := by
    intro h
    have ha := (Finset.mem_union.mp (subT h)).resolve_right outside
    exact (lt_irrefl b) (separated b ha b hb)
  have sub : insert b T ⊆ (T ∩ A) ∪ B := by
    apply Finset.insert_subset (Finset.mem_union_right _ hb)
    intro i hi
    rcases Finset.mem_union.mp (subT hi) with ha | hu
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hi,ha⟩)
    · exact Finset.mem_union_right _ (subU hu)
  have zeroT : 0 ∉ insert b T := by
    intro h
    exact (Finset.mem_union.mp (sub h)).elim
      (fun ha => zeroA (Finset.mem_inter.mp ha).2) zeroB
  refine ⟨insert b T,zeroT,by rw [Finset.card_insert_of_notMem fresh,sizeT],?_⟩
  intro a ha b hb c hc d hd ab bc cd
  exact enlarged a (sub ha) b (sub hb) c (sub hc) d (sub hd) ab bc cd

/-- Every finite m-set already contains a predecessor polygon. -/
def H1 : Prop :=
  ∀ r : ℕ, 6 ≤ r →
  let N := 2^r + 1
  let m := 2^(r-1)
  let C := Fin N → Fin N → Fin N → Bool
  let polygon (g : C) (S : Finset (Fin N)) : Prop :=
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a < b → b < c → c < d →
      g a b c = g a b d ∧ g a c d = g b c d
  let cup (g : C) (S : Finset (Fin N)) : Prop :=
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → g a b c = true
  ∀ g : C,
    (∃ X Y : Fin N → ℝ,
      (∀ i j, 0 < i → i < j → X i < X j) ∧
      ∀ a b c, 0 < a → a < b → b < c →
        let delta := (X b-X a)*(Y c-Y a)-(Y b-Y a)*(X c-X a)
        delta ≠ 0 ∧ g a b c = decide (0 < delta)) →
    (∀ S : Finset (Fin N), 0 ∉ S → S.card = m →
      ∃ T ⊆ S, T.card = r+1 ∧ polygon g T) →
    (∃ T : Finset (Fin N), 0 ∉ T ∧ T.card = r+2 ∧ polygon g T) ∨
    (∃ T : Finset (Fin N), 0 ∉ T ∧ T.card = r+1 ∧ cup g T)

/-- A deficient m-set supplies a cup and an extension through each outside point.
Every deficient block followed by a compatible chain satisfies the stated size bound. -/
def H2 : Prop :=
  ∀ r : ℕ, 6 ≤ r →
  let N := 2^r + 1
  let m := 2^(r-1)
  let C := Fin N → Fin N → Fin N → Bool
  let polygon (g : C) (S : Finset (Fin N)) : Prop :=
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a < b → b < c → c < d →
      g a b c = g a b d ∧ g a c d = g b c d
  let cup (g : C) (S : Finset (Fin N)) : Prop :=
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → g a b c = true
  ∀ g : C,
    (∃ X Y : Fin N → ℝ,
      (∀ i j, 0 < i → i < j → X i < X j) ∧
      ∀ a b c, 0 < a → a < b → b < c →
        let delta := (X b-X a)*(Y c-Y a)-(Y b-Y a)*(X c-X a)
        delta ≠ 0 ∧ g a b c = decide (0 < delta)) →
    (∀ S : Finset (Fin N), 0 ∉ S → S.card = m+1 →
      ∃ T ⊆ S, T.card = r+1 ∧ polygon g T) →
    (∃ A : Finset (Fin N), 0 ∉ A ∧ A.card = m ∧
      (¬ ∃ T ⊆ A, T.card = r+1 ∧ polygon g T) ∧
      (∃ P ⊆ A, P.card = r ∧ cup g P) ∧
      ∀ q, q ≠ 0 → q ∉ A → ∃ P ⊆ A, P.card = r ∧ polygon g (insert q P)) →
    (∀ (A B : Finset (Fin N)) (s t : Bool), 0 ∉ A → 0 ∉ B → A.card ≤ m →
      (∀ a ∈ A, ∀ b ∈ B, a < b) →
      (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ B, a < b → g a b c = s) →
      (∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ B, b < c → g a b c = t) →
      (∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, a < b → b < c → g a b c = t) →
      (¬ ∃ T ⊆ A, T.card = r+1 ∧ polygon g T) → A.card + B.card ≤ m+1) →
    (∃ T : Finset (Fin N), 0 ∉ T ∧ T.card = r+2 ∧ polygon g T) ∨
    (∃ T : Finset (Fin N), 0 ∉ T ∧ T.card = r+1 ∧ cup g T)

theorem main : H1 → H2 → OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R1.H2 := by
  classical
  intro rich deficient n hn
  obtain ⟨r,rfl⟩ : ∃ r : ℕ, n = r+2 := ⟨n-2,by omega⟩
  let N := 2^r + 1
  let m := 2^(r-1)
  let C := Fin N → Fin N → Fin N → Bool
  let polygon (g : C) (S : Finset (Fin N)) : Prop :=
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a < b → b < c → c < d →
      g a b c = g a b d ∧ g a c d = g b c d
  let cup (g : C) (S : Finset (Fin N)) : Prop :=
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → g a b c = true
  intro _parentN _parentC _parentPacket _parentPolygon g _packet apex chart near
  have hr : 6 ≤ r := by omega
  have finiteNear (S : Finset (Fin N)) (_away : 0 ∉ S) (card : S.card = m+1) :
      ∃ T ⊆ S, T.card = r+1 ∧ polygon g T := near S card
  have found :
      (∃ T : Finset (Fin N), 0 ∉ T ∧ T.card = r+2 ∧ polygon g T) ∨
      (∃ T : Finset (Fin N), 0 ∉ T ∧ T.card = r+1 ∧ cup g T) := by
    by_cases doneFinite : ∃ T : Finset (Fin N), 0 ∉ T ∧ T.card = r+2 ∧ polygon g T
    · exact Or.inl doneFinite
    by_cases deficientSet : ∃ A : Finset (Fin N), 0 ∉ A ∧ A.card = m ∧
        ¬ ∃ T ⊆ A, T.card = r+1 ∧ polygon g T
    · obtain ⟨A,away,sizeA,none⟩ := deficientSet
      apply deficient r hr g chart finiteNear
      · have withApex : ∃ T ⊆ insert 0 A, T.card = r+1 ∧ polygon g T := by
          apply near (insert 0 A)
          change (insert 0 A).card = m+1
          rw [Finset.card_insert_of_notMem away,sizeA]
        have chain := ((chart_dichotomy apex A away r).mp withApex).resolve_left none
        exact ⟨A,away,sizeA,none,chain,fun q hq outside =>
          exterior_witness g m r A q away sizeA hq outside none finiteNear⟩
      · intro L B s t awayL awayB small ordered left right chain missingL
        by_contra! large
        exact doneFinite (uniform_block_forces g m (r+1) L B s t awayL awayB small
          (by omega) ordered left right chain missingL finiteNear)
    · apply rich r hr g chart
      intro A away card
      by_contra absent
      exact deficientSet ⟨A,away,card,absent⟩
  rcases found with ⟨T,_,card,poly⟩ | ⟨T,away,card,chain⟩
  · exact ⟨T,card,poly⟩
  · exact ⟨insert 0 T,by rw [Finset.card_insert_of_notMem away,card],
      (insert_apex_iff apex T away).mpr chain⟩

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R1_H2_R1
