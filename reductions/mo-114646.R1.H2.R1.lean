import OMAReductions.R_mo_114646_R1

/-!
For four through eight vertices the ordinary intersecting-family bound follows from explicit
finite certificates. A row is either a list of classes of pairwise diagonal-disjoint
triangulations, or a split on one pivot. In the latter case the positive child retains only
triangulations intersecting the pivot. Each certified upper bound is checked in the kernel.

In a family meeting the parent's overlap threshold there are two members separated by two
or three rotations. Every diagonal they share has cyclic length at most the shift, since
a longer diagonal crosses its own shifted copy. Fix a common ear if possible. Otherwise
the shift is three and every common chord has length three. In each case keep only the
members outside the star of the marked chord. An outsider forbids every disjoint member
of that star. The open inequalities compare the outsiders with the forbidden completions
and the available Catalan slack. No conjectural triangulation count is used by the reduction.

Credit: @Venkat-RJ for the parent's quantitative rotation-overlap condition,
and @Dugongue for the noncrossing chord encoding.
-/
namespace OMA.R_mo_114646_R1_H2_R1
open OMA.S_mo_114646

def H1 : Prop :=
  ∀ n : ℕ, 9 ≤ n → ∀ T : Finset (ℕ × ℕ), IsTriangulation n T → ∀ k : ℕ, k=2 ∨ k=3 →
    let r (d : ℕ × ℕ) := if d.1 < d.2 ∧ d.2 < n then
      if d.2+1 = n then (0,d.1+1) else (d.1+1,d.2+1) else d
    let U := T.image (r^[k])
    ∀ e ∈ T ∩ U, min (e.2-e.1) (n-(e.2-e.1)) = 2 →
    ∀ X C : Finset (Finset (ℕ × ℕ)),
    (∀ V, V ∈ C ↔ IsTriangulation n V ∧ e ∈ V) →
    (∀ V ∈ X, IsTriangulation n V ∧ e ∉ V ∧ (V ∩ T).Nonempty ∧ (V ∩ U).Nonempty) →
    (∀ V ∈ X, ∀ Z ∈ X, (V ∩ Z).Nonempty) →
    X.card + C.card ≤ catalan (n-3) + (C.filter (fun V => ∃ Z ∈ X, Disjoint Z V)).card

def H2 : Prop :=
  ∀ n : ℕ, 9 ≤ n → ∀ T : Finset (ℕ × ℕ), IsTriangulation n T →
    let r (d : ℕ × ℕ) := if d.1 < d.2 ∧ d.2 < n then
      if d.2+1 = n then (0,d.1+1) else (d.1+1,d.2+1) else d
    let U := T.image (r^[3])
    (∀ d ∈ T ∩ U, min (d.2-d.1) (n-(d.2-d.1)) = 3) →
    ∀ e ∈ T ∩ U,
    ∀ X C : Finset (Finset (ℕ × ℕ)),
    (∀ V, V ∈ C ↔ IsTriangulation n V ∧ e ∈ V) →
    (∀ V ∈ X, IsTriangulation n V ∧ e ∉ V ∧ (V ∩ T).Nonempty ∧ (V ∩ U).Nonempty) →
    (∀ V ∈ X, ∀ Z ∈ X, (V ∩ Z).Nonempty) →
    X.card + C.card ≤ catalan (n-3) + (C.filter (fun V => ∃ Z ∈ X, Disjoint Z V)).card

lemma bits_of_list (L : List ℕ) (j : ℕ) :
    (L.foldr (fun i a => 2^i ||| a) 0).testBit j = true ↔ j ∈ L := by
  induction L with
  | nil => simp
  | cons i l ih =>
    simp only [List.foldr_cons,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,
      ih,List.mem_cons]
    tauto

lemma palette (w : ℕ → ℕ) (groups : List (List ℕ))
    (ok : ∀ g ∈ groups, ∀ i ∈ g, ∀ j ∈ g, i ≠ j → w i &&& w j = 0)
    (S : Finset ℕ) (hS : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → w i &&& w j ≠ 0)
    (cover : ∀ i ∈ S, i ∈ groups.flatten) : S.card ≤ groups.length := by
  induction groups generalizing S with
  | nil =>
    have : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun i hi => by simpa using cover i hi)
    simp [this]
  | cons g gs ih =>
    let A := S ∩ g.toFinset
    have single : A.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro i hi j hj
      by_contra h
      obtain ⟨is,ig⟩ := Finset.mem_inter.mp hi
      obtain ⟨js,jg⟩ := Finset.mem_inter.mp hj
      exact hS i is j js h (ok g (.head _) i (List.mem_toFinset.mp ig) j (List.mem_toFinset.mp jg) h)
    have rest := ih (fun c hc => ok c (.tail _ hc)) (S \ A)
      (fun i hi j hj => hS i (Finset.mem_sdiff.mp hi).1 j (Finset.mem_sdiff.mp hj).1)
      (by
        intro i hi
        obtain ⟨his,hia⟩ := Finset.mem_sdiff.mp hi
        have h := cover i his
        simp only [List.flatten_cons,List.mem_append] at h
        exact h.resolve_left (fun h => hia (Finset.mem_inter.mpr ⟨his, List.mem_toFinset.mpr h⟩)))
    have eq := Finset.card_sdiff_of_subset (show A ⊆ S from Finset.inter_subset_left)
    have le := Finset.card_le_card (show A ⊆ S from Finset.inter_subset_left)
    simp only [List.length_cons]; omega

/-- Each row gives its vertex mask and clique bound. A terminal row partitions the vertices
into disjoint-word classes. An internal row splits on whether the clique uses its pivot. -/
lemma checked_tree (w : ℕ → ℕ) (N length : ℕ)
    (row : ℕ → ℕ × ℕ × Sum (List (List ℕ)) (ℕ × ℕ × ℕ))
    (hc : ∀ r ∈ List.range length,
      let D := row r
      (match D.2.2 with
      | .inl gs => decide (gs.length ≤ D.2.1 ∧ gs.flatten.foldr (fun i a => 2^i ||| a) 0 = D.1 ∧
          ∀ g ∈ gs, ∀ i ∈ g, ∀ j ∈ g, i ≠ j → w i &&& w j = 0)
      | .inr (p,l,h) => decide (l < r ∧ h < r ∧ (row l).2.1 ≤ D.2.1 ∧ (row h).2.1+1 ≤ D.2.1 ∧
          ∀ i ∈ List.range N, D.1.testBit i = true → i ≠ p →
            (row l).1.testBit i = true ∧ (w p &&& w i ≠ 0 → (row h).1.testBit i = true))) = true) :
    ∀ r < length, ∀ S : Finset ℕ, (∀ i ∈ S, i < N ∧ (row r).1.testBit i = true) →
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → w i &&& w j ≠ 0) → S.card ≤ (row r).2.1 := by
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro hr S hS hit
    have ck := hc r (List.mem_range.mpr hr)
    dsimp only at ck
    cases how : (row r).2.2 with
    | inl gs =>
      rw [how] at ck
      obtain ⟨len,mask,valid⟩ := of_decide_eq_true ck
      apply (palette w gs valid S hit _).trans len
      intro i hi
      exact (bits_of_list _ _).mp (mask.symm ▸ (hS i hi).2)
    | inr triple =>
      obtain ⟨p,l,h⟩ := triple
      rw [how] at ck
      obtain ⟨hl,hh,bl,bh,bits⟩ := of_decide_eq_true ck
      by_cases hp : p ∈ S
      · have result := ih h hh (by omega) (S.erase p) (by
          intro i hi
          obtain ⟨hne,his⟩ := Finset.mem_erase.mp hi
          obtain ⟨inN,bi⟩ := hS i his
          exact ⟨inN,(bits i (List.mem_range.mpr inN) bi hne).2 (hit p hp i his hne.symm)⟩)
          (fun i hi j hj => hit i (Finset.mem_erase.mp hi).2 j (Finset.mem_erase.mp hj).2)
        have eq := Finset.card_erase_add_one hp
        omega
      · apply (ih l hl (by omega) S _ hit).trans bl
        intro i hi
        obtain ⟨inN,bi⟩ := hS i hi
        exact ⟨inN,(bits i (List.mem_range.mpr inN) bi (fun e => hp (e ▸ hi))).1⟩

lemma catalogue (E : List (ℕ × ℕ)) (idx : ℕ × ℕ → ℕ)
    (inj : ∀ a ∈ E, ∀ b ∈ E, idx a = idx b → a = b) :
    let step (e : ℕ × ℕ) (L : List (Finset (ℕ × ℕ) × ℕ)) :=
      L ++ (L.filter (fun t => decide (∀ f ∈ t.1, ¬ ((e.1 < f.1 ∧ f.1 < e.2 ∧ e.2 < f.2) ∨
         (f.1 < e.1 ∧ e.1 < f.2 ∧ f.2 < e.2))))).map (fun t => (insert e t.1, 2^(idx e) ||| t.2))
    ∀ T : Finset (ℕ × ℕ), (∀ e ∈ T, e ∈ E) → (∀ e ∈ T, ∀ f ∈ T, ¬ Cross e f) →
      ∃ m, (T,m) ∈ E.foldr step [(∅,0)] ∧ ∀ d ∈ E, m.testBit (idx d) = true ↔ d ∈ T := by
  intro step
  have aux : ∀ L : List (ℕ × ℕ), (∀ d ∈ L, d ∈ E) → ∀ T : Finset (ℕ × ℕ),
      (∀ d ∈ T, d ∈ L) → (∀ d ∈ T, ∀ f ∈ T, ¬ Cross d f) →
      ∃ m, (T,m) ∈ L.foldr step [(∅,0)] ∧ ∀ d ∈ E, m.testBit (idx d) = true ↔ d ∈ T := by
    intro L
    induction L with
    | nil =>
      intro _ T sub _
      have e : T = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun x hx => by simpa using sub x hx)
      subst T
      exact ⟨0,by simp,by simp⟩
    | cons e l ih =>
      intro inc T sub nc
      have el := inc e (.head _)
      have il (d) (hd : d ∈ l) := inc d (.tail _ hd)
      by_cases he : e ∈ T
      · obtain ⟨m,hm,hmemb⟩ := ih il (T.erase e) (by
          intro d hd
          obtain ⟨hne,hd⟩ := Finset.mem_erase.mp hd
          exact (List.mem_cons.mp (sub d hd)).resolve_left hne)
          (fun d hd f hf => nc d (Finset.mem_erase.mp hd).2 f (Finset.mem_erase.mp hf).2)
        refine ⟨2^(idx e) ||| m,?_,?_⟩
        · apply List.mem_append_right
          apply List.mem_map.mpr
          refine ⟨(T.erase e,m),List.mem_filter.mpr ⟨hm,?_⟩,?_⟩
          · apply decide_eq_true
            intro f hf
            exact nc e he f (Finset.mem_erase.mp hf).2
          · simp [he]
        · intro d hd
          by_cases h : d = e
          · subst d; simp [Nat.testBit_or,he]
          · have h' : idx e ≠ idx d := fun v => h (inj e el d hd v).symm
            simp [Nat.testBit_or,h',hmemb d hd,h]
      · obtain ⟨m,hm,ok⟩ := ih il T (fun d hd =>
          (List.mem_cons.mp (sub d hd)).resolve_left (fun h => he (h ▸ hd))) nc
        exact ⟨m,List.mem_append_left _ hm,ok⟩
  exact aux E (fun _ h => h)

lemma transfer {n : ℕ} (E : List (ℕ × ℕ)) (idx : ℕ × ℕ → ℕ) (W : Array ℕ) (bound : ℕ)
    (incl : ∀ d, IsDiagonal n d → d ∈ E)
    (inj : ∀ a ∈ E, ∀ b ∈ E, idx a = idx b → a = b)
    (listed :
      let step (e : ℕ × ℕ) (L : List (Finset (ℕ × ℕ) × ℕ)) :=
        L ++ (L.filter (fun t => decide (∀ f ∈ t.1, ¬ ((e.1 < f.1 ∧ f.1 < e.2 ∧ e.2 < f.2) ∨
          (f.1 < e.1 ∧ e.1 < f.2 ∧ f.2 < e.2))))).map (fun t => (insert e t.1, 2^(idx e) ||| t.2))
      ∀ p ∈ E.foldr step [(∅,0)], p.1.card = n-3 → p.2 ∈ W.toList)
    (size : ∀ A : Finset ℕ, (∀ i ∈ A, i < W.size) →
      (∀ i ∈ A, ∀ j ∈ A, i ≠ j → W[i]?.getD 0 &&& W[j]?.getD 0 ≠ 0) → A.card ≤ bound)
    (S : Finset (Finset (ℕ × ℕ))) (hT : ∀ T ∈ S, IsTriangulation n T)
    (meet : ∀ T ∈ S, ∀ U ∈ S, (T ∩ U).Nonempty) : S.card ≤ bound := by
  classical
  have emb (T : Finset (ℕ × ℕ)) (ht : T ∈ S) :
      ∃ i : ℕ, i < W.size ∧ ∀ e ∈ E, (W[i]?.getD 0).testBit (idx e) = true ↔ e ∈ T := by
    obtain ⟨m,hm,info⟩ := catalogue E idx inj T (fun e he => incl e ((hT T ht).2.1 e he)) (hT T ht).2.2
    have inW := listed _ hm (hT T ht).1
    obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp inW
    refine ⟨i,by simpa using hi,?_⟩
    have wm : W[i]?.getD 0 = m := by
      have hi' : i < W.size := by simpa using hi
      simpa [hi'] using e
    simpa [wm] using info
  choose f hf using emb
  let code (T : Finset (ℕ × ℕ)) := if h : T ∈ S then f T h else 0
  have val (T) (ht : T ∈ S) := hf T ht
  have injS : Set.InjOn code S := by
    intro T ht U hu same
    change T ∈ S at ht
    change U ∈ S at hu
    have ecode : f T ht = f U hu := by simpa [code,ht,hu] using same
    ext d
    by_cases hd : d ∈ E
    · exact ((val T ht).2 d hd).symm.trans (ecode ▸ (val U hu).2 d hd)
    · exact iff_of_false (fun h => hd (incl d ((hT T ht).2.1 d h))) (fun h => hd (incl d ((hT U hu).2.1 d h)))
  rw [← Finset.card_image_of_injOn injS]
  apply size (S.image code)
  · intro i hi
    obtain ⟨T,ht,rfl⟩ := Finset.mem_image.mp hi
    simpa [code,ht] using (val T ht).1
  · intro i hi j hj _
    obtain ⟨T,ht,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨U,hu,rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨d,hd⟩ := meet T ht U hu
    obtain ⟨dt,du⟩ := Finset.mem_inter.mp hd
    have de := incl d ((hT T ht).2.1 d dt)
    have a := ((val T ht).2 d de).mpr dt
    have b := ((val U hu).2 d de).mpr du
    intro h
    have v := congrArg (fun z : ℕ => z.testBit (idx d)) h
    simp [code,ht,hu,Nat.testBit_and,a,b] at v

set_option maxHeartbeats 600000 in
lemma cyclic_short {n : ℕ} (hn : 7 ≤ n) (r : ℕ × ℕ → ℕ × ℕ)
    (hr : ∀ e, r e = if e.1 < e.2 ∧ e.2 < n then
      if e.2+1 = n then (0,e.1+1) else (e.1+1,e.2+1) else e)
    (T : Finset (ℕ × ℕ)) (ht : IsTriangulation n T) (k : ℕ) (hk : k=2 ∨ k=3)
    {d : ℕ × ℕ} (hd : d ∈ T) (hd' : d ∈ T.image (r^[k])) :
    min (d.2-d.1) (n-(d.2-d.1)) ≤ k := by
  obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hd'
  obtain ⟨a,b⟩ := c
  obtain ⟨hab,hbn,_,_⟩ := ht.2.1 (a,b) hc
  change a < b at hab
  change b < n at hbn
  let shift (s : ℕ) : ℕ × ℕ := if b+s < n then (a+s,b+s) else
    if a+s < n then (b+s-n,a+s) else (a+s-n,b+s-n)
  have succ (s : ℕ) (hs : s < n) : r (shift s) = shift (s+1) := by
    rw [hr]
    simp only [shift]
    split_ifs <;> simp_all only [Prod.mk.injEq, and_true] <;> omega
  have move : ∀ s ≤ n, (r^[s]) (a,b) = shift s := by
    intro s
    induction s with
    | zero => intro _; simp [shift,hbn]
    | succ s ih =>
      intro hs
      rw [Function.iterate_succ_apply', ih (by omega)]
      exact succ s (by omega)
  have kn : k ≤ n := by omega
  have no := ht.2.2 (a,b) hc _ hd
  rw [move k kn] at no ⊢
  simp only [Cross,shift] at no ⊢
  split_ifs at no ⊢ <;> simp_all only [min_le_iff] <;> omega

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8000 in
lemma finite4 (S : Finset (Finset (ℕ × ℕ))) (hT : ∀ T ∈ S, IsTriangulation 4 T)
    (meet : ∀ T ∈ S, ∀ U ∈ S, (T ∩ U).Nonempty) : S.card ≤ 1 := by
  let E := ((List.range 4).product (List.range 4)).filter (fun d => decide (
    d.1 < d.2 ∧ d.1+1 ≠ d.2 ∧ ¬(d.1=0 ∧ d.2=4-1)))
  let idx (d : ℕ × ℕ) := d.1*4+d.2
  let W : Array ℕ := #[4,128]
  let decode (data : ℕ × ℕ) : List (List ℕ) := (List.range data.1).foldl (fun gs j =>
    let x := (data.2 >>> (9*j)) % 512
    if x=0 then [] :: gs else
      match gs with
      | [] => [[x-1]]
      | g :: rest => ((x-1) :: g) :: rest) []
  let table : Array (ℕ × ℕ × Sum (ℕ × ℕ) (ℕ × ℕ × ℕ)) := #[(3,1,Sum.inl (3,0x80200))]
  let row (i : ℕ) :=
    let v := table[i]?.getD (0,0,Sum.inl (0,0))
    (v.1,v.2.1,Sum.map decode id v.2.2)
  apply transfer E idx W 1 _ (by decide +kernel) (by decide +kernel) _ S hT meet
  · intro d hd
    obtain ⟨hl,hu,diag,wrap⟩ := hd
    apply List.mem_filter.mpr
    exact ⟨List.mem_product.mpr ⟨List.mem_range.mpr (by omega),List.mem_range.mpr hu⟩,
      decide_eq_true ⟨hl,diag,wrap⟩⟩
  · intro A hA hpair
    have result := checked_tree (fun i => W[i]?.getD 0) W.size table.size row (by decide +kernel)
      0 (by decide) A (by
        intro i hi
        have h := hA i hi
        have bits : ∀ j ∈ List.range W.size, (row 0).1.testBit j = true := by decide +kernel
        exact ⟨h,bits i (List.mem_range.mpr h)⟩) hpair
    exact result

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8000 in
lemma finite5 (S : Finset (Finset (ℕ × ℕ))) (hT : ∀ T ∈ S, IsTriangulation 5 T)
    (meet : ∀ T ∈ S, ∀ U ∈ S, (T ∩ U).Nonempty) : S.card ≤ 2 := by
  let E := ((List.range 5).product (List.range 5)).filter (fun d => decide (
    d.1 < d.2 ∧ d.1+1 ≠ d.2 ∧ ¬(d.1=0 ∧ d.2=5-1)))
  let idx (d : ℕ × ℕ) := d.1*5+d.2
  let W : Array ℕ := #[12,264,768,16388,16896]
  let decode (data : ℕ × ℕ) : List (List ℕ) := (List.range data.1).foldl (fun gs j =>
    let x := (data.2 >>> (9*j)) % 512
    if x=0 then [] :: gs else
      match gs with
      | [] => [[x-1]]
      | g :: rest => ((x-1) :: g) :: rest) []
  let table : Array (ℕ × ℕ × Sum (ℕ × ℕ) (ℕ × ℕ × ℕ)) := #[(15,2,Sum.inl (6,0x8020000c0200)),
    (12,1,Sum.inl (3,0x100600)),
    (31,2,Sum.inr (4,0,1))]
  let row (i : ℕ) :=
    let v := table[i]?.getD (0,0,Sum.inl (0,0))
    (v.1,v.2.1,Sum.map decode id v.2.2)
  apply transfer E idx W 2 _ (by decide +kernel) (by decide +kernel) _ S hT meet
  · intro d hd
    obtain ⟨hl,hu,diag,wrap⟩ := hd
    apply List.mem_filter.mpr
    exact ⟨List.mem_product.mpr ⟨List.mem_range.mpr (by omega),List.mem_range.mpr hu⟩,
      decide_eq_true ⟨hl,diag,wrap⟩⟩
  · intro A hA hpair
    have result := checked_tree (fun i => W[i]?.getD 0) W.size table.size row (by decide +kernel)
      2 (by decide) A (by
        intro i hi
        have h := hA i hi
        have bits : ∀ j ∈ List.range W.size, (row 2).1.testBit j = true := by decide +kernel
        exact ⟨h,bits i (List.mem_range.mpr h)⟩) hpair
    exact result

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8000 in
lemma finite6 (S : Finset (Finset (ℕ × ℕ))) (hT : ∀ T ∈ S, IsTriangulation 6 T)
    (meet : ∀ T ∈ S, ∀ U ∈ S, (T ∩ U).Nonempty) : S.card ≤ 5 := by
  let E := ((List.range 6).product (List.range 6)).filter (fun d => decide (
    d.1 < d.2 ∧ d.1+1 ≠ d.2 ∧ ¬(d.1=0 ∧ d.2=6-1)))
  let idx (d : ℕ × ℕ) := d.1*6+d.2
  let W : Array ℕ := #[28,536,1552,3584,65556,66576,68608,196612,198656,8388620,8389128,8391168,8519684,8521728]
  let decode (data : ℕ × ℕ) : List (List ℕ) := (List.range data.1).foldl (fun gs j =>
    let x := (data.2 >>> (9*j)) % 512
    if x=0 then [] :: gs else
      match gs with
      | [] => [[x-1]]
      | g :: rest => ((x-1) :: g) :: rest) []
  let table : Array (ℕ × ℕ × Sum (ℕ × ℕ) (ℕ × ℕ × ℕ)) := #[(7423,5,Sum.inl (16,0x6018000b028001a07010000801000200600)),
    (7368,4,Sum.inl (9,0xb038001a04000201800)),
    (15615,5,Sum.inr (13,0,1)),
    (15507,4,Sum.inl (12,0x70140008058001801000081a00)),
    (16127,5,Sum.inr (9,2,3)),
    (14584,4,Sum.inl (12,0x30300005070000808000340e00)),
    (16383,5,Sum.inr (8,4,5))]
  let row (i : ℕ) :=
    let v := table[i]?.getD (0,0,Sum.inl (0,0))
    (v.1,v.2.1,Sum.map decode id v.2.2)
  apply transfer E idx W 5 _ (by decide +kernel) (by decide +kernel) _ S hT meet
  · intro d hd
    obtain ⟨hl,hu,diag,wrap⟩ := hd
    apply List.mem_filter.mpr
    exact ⟨List.mem_product.mpr ⟨List.mem_range.mpr (by omega),List.mem_range.mpr hu⟩,
      decide_eq_true ⟨hl,diag,wrap⟩⟩
  · intro A hA hpair
    have result := checked_tree (fun i => W[i]?.getD 0) W.size table.size row (by decide +kernel)
      6 (by decide) A (by
        intro i hi
        have h := hA i hi
        have bits : ∀ j ∈ List.range W.size, (row 6).1.testBit j = true := by decide +kernel
        exact ⟨h,bits i (List.mem_range.mpr h)⟩) hpair
    exact result

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8000 in
lemma finite7 (S : Finset (Finset (ℕ × ℕ))) (hT : ∀ T ∈ S, IsTriangulation 7 T)
    (meet : ∀ T ∈ S, ∀ U ∈ S, (T ∩ U).Nonempty) : S.card ≤ 14 := by
  let E := ((List.range 7).product (List.range 7)).filter (fun d => decide (
    d.1 < d.2 ∧ d.1+1 ≠ d.2 ∧ ¬(d.1=0 ∧ d.2=7-1)))
  let idx (d : ℕ × ℕ) := d.1*7+d.2
  let W : Array ℕ := #[60,1080,3120,7200,15360,262196,264240,268320,276480,786468,790560,798720,1835012,1843200,67108908,67109928,67114016,67122176,67633188,67637280,67645440,68681732,68689920,201326604,201327624,201335808,202375172,202383360,17179869212,17179870232,17179872272,17179880448,17180131348,17180133392,17180141568,17181179908,17181188096,17314086924,17314087944,17314096128,17315135492,17315143680]
  let decode (data : ℕ × ℕ) : List (List ℕ) := (List.range data.1).foldl (fun gs j =>
    let x := (data.2 >>> (9*j)) % 512
    if x=0 then [] :: gs else
      match gs with
      | [] => [[x-1]]
      | g :: rest => ((x-1) :: g) :: rest) []
  let table : Array (ℕ × ℕ × Sum (ℕ × ℕ) (ℕ × ℕ × ℕ)) := #[(1235805526015,14,Sum.inl (47,0x9428001201000230b008001c0080044110008420001006016000e8681000148540e000680c00090f04c0019050002406000141e00)),
    (1235804623120,13,Sum.inl (29,0x24000840a000e84800220a8001a1a0002452000f0700018118002c20000644a00)),
    (3434828781567,14,Sum.inr (41,0,1)),
    (3421138573072,13,Sum.inl (35,0x6400250800046180009028000484c002a08800400f0002c340002858000d09000141c000a42a00)),
    (3434832975871,14,Sum.inr (22,2,3)),
    (3434827010595,13,Sum.inl (35,0x4c002006800340a0009402000f05800230780054060006448000808400220c0000429000703a00)),
    (3572271929343,14,Sum.inr (37,4,5)),
    (3572269023518,13,Sum.inl (36,0x1200c2a00130102e00148081200080940021090003a050004454000c88c001c0f000441a000604000)),
    (4122027743231,14,Sum.inr (39,6,7)),
    (1922853732863,13,Sum.inl (37,0x240c8004c1200084220014840120003014001d0200034220008c0400038a00025018000220000203c00)),
    (1922853634320,12,Sum.inl (27,0x900021000740012148000a26000684400128003223000243c00140004000)),
    (4121876988415,13,Sum.inr (41,9,10)),
    (4123101485055,14,Sum.inr (30,8,11)),
    (3983758202864,13,Sum.inl (37,0x1c038003406000484400140581000150280020058002a24000842e000283400141180052090004c4a00)),
    (4123101493247,14,Sum.inr (13,12,13)),
    (4093573591585,13,Sum.inl (39,0x6842000a80400140e80024060004448000c834001014800141c000982e001503c0025098001c18000a02c00)),
    (4123168602111,14,Sum.inr (26,14,15)),
    (2884246124536,13,Sum.inl (39,0x1c3400050a8000614000441c00084240006814001704000481500080160009894001111800080e000581200)),
    (175585272,12,Sum.inl (28,0xe00024000385c0004068000a0a00058100003054001107000340b0004c1200)),
    (2884246648824,13,Sum.inr (19,17,18)),
    (4123168604159,14,Sum.inr (11,16,19)),
    (4123160461343,13,Sum.inl (40,0x148100025088004805000a8060010840001b118080012130003a1a0008832000c080000f0f8000228000703c00)),
    (4398046511103,14,Sum.inr (38,20,21))]
  let row (i : ℕ) :=
    let v := table[i]?.getD (0,0,Sum.inl (0,0))
    (v.1,v.2.1,Sum.map decode id v.2.2)
  apply transfer E idx W 14 _ (by decide +kernel) (by decide +kernel) _ S hT meet
  · intro d hd
    obtain ⟨hl,hu,diag,wrap⟩ := hd
    apply List.mem_filter.mpr
    exact ⟨List.mem_product.mpr ⟨List.mem_range.mpr (by omega),List.mem_range.mpr hu⟩,
      decide_eq_true ⟨hl,diag,wrap⟩⟩
  · intro A hA hpair
    have result := checked_tree (fun i => W[i]?.getD 0) W.size table.size row (by decide +kernel)
      22 (by decide) A (by
        intro i hi
        have h := hA i hi
        have bits : ∀ j ∈ List.range W.size, (row 22).1.testBit j = true := by decide +kernel
        exact ⟨h,bits i (List.mem_range.mpr h)⟩) hpair
    exact result

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8000 in
lemma finite8 (S : Finset (Finset (ℕ × ℕ))) (hT : ∀ T ∈ S, IsTriangulation 8 T)
    (meet : ∀ T ∈ S, ∀ U ∈ S, (T ∩ U).Nonempty) : S.card ≤ 42 := by
  let E := ((List.range 8).product (List.range 8)).filter (fun d => decide (
    d.1 < d.2 ∧ d.1+1 ≠ d.2 ∧ ¬(d.1=0 ∧ d.2=8-1)))
  let idx (d : ℕ × ℕ) := d.1*8+d.2
  let W : Array ℕ := #[124,2168,6256,14432,30784,63488,1048692,1052784,1060960,1077312,1110016,3145828,3154016,3170368,3203072,7340100,7356480,7389184,15728644,15761408,536871020,536873064,536881248,536897600,536930304,538968164,538976352,538992704,539025408,543162436,543178816,543211520,551550980,551583744,1610612812,1610614856,1610631232,1610663936,1614807108,1614823488,1614856192,1623195652,1623228416,3758096396,3758098440,3758131200,3766484996,3766517760,274877907036,274877909080,274877913168,274877929536,274877962240,274878955604,274878959696,274878976064,274879008768,274883149892,274883166272,274883198976,274891538436,274891571200,275951648844,275951650888,275951667264,275951699968,275955843140,275955859520,275955892224,275964231684,275964264448,278099132428,278099134472,278099167232,278107521028,278107553792,824633720860,824633722904,824633726992,824633759744,824634769428,824634773520,824634806272,824643158020,824643190784,826781204492,826781206536,826781239296,826789593092,826789625856,140737488355388,140737488357432,140737488361520,140737488369696,140737488402432,140737489403956,140737489408048,140737489416224,140737489448960,140737491501092,140737491509280,140737491542016,140737499889668,140737499922432,140738025226284,140738025228328,140738025236512,140738025269248,140738027323428,140738027331616,140738027364352,140738035712004,140738035744768,140740172709900,140740172711944,140740172744704,140740181098500,140740181131264,141287244169244,141287244171288,141287244175376,141287244208128,141287245217812,141287245221904,141287245254656,141287253606404,141287253639168,141289391652876,141289391654920,141289391687680,141289400041476,141289400074240]
  let decode (data : ℕ × ℕ) : List (List ℕ) := (List.range data.1).foldl (fun gs j =>
    let x := (data.2 >>> (9*j)) % 512
    if x=0 then [] :: gs else
      match gs with
      | [] => [[x-1]]
      | g :: rest => ((x-1) :: g) :: rest) []
  let table : Array (ℕ × ℕ × Sum (ℕ × ℕ) (ℕ × ℕ × ℕ)) := #[(1791872028795554667497200792435943260159,42,Sum.inl (138,0xd001001540a00228080067220008c08000f808001015006001e86c00701b800f6240020c24170014c2c0037900001d18800a228001fc901c0004c30003a04400712b824006c03800e6430002c7e002f8ec006e198005e6219000c82500128c01f001482a00261ac2000268b81a0016828006d1a000585d07000286920800323a001a87000130d800662788c00811c87800060d000840c000d44e00)),
    (1791872028795550662676280969879634183200,41,Sum.inl (97,0x240005c0016000b40018001fc2a002a8a0007b12800a62c000504600418e436001f07000540f800c44c0f000be1a00128dc00091ac000b350006a690009cd000229cc000636800cc2f000f4ba1d0019c3200211c00060130010220001905c00241bc00463600026740015ce200)),
    (1792038182295027781981313768318478303231,42,Sum.inr (117,0,1)),
    (1791861950181001227930815446512380674303,41,Sum.inl (97,0x741e800e654001b0a40035944003e0b800aa18001180a0026058004802000d444000b876002f8e8002d1b8003236001344a0029890005d218010238001140600418e40400038d40026188000242000187e000a92800691a000f6410008c9e0030100002c198001057001fc6400)),
    (1792038182295027933097041220147125141503,42,Sum.inr (77,2,3)),
    (1792038182295027932279124195103222662206,41,Sum.inl (100,0x280008003f808006801800ce40000506600418486400380d0002027800cc24001545a002a05c003e0b000f62500190981800138e2002b9bc00413b0005e060014cd600059a800452e8007273001b46a0037108005113000c019001a49400269885c000ea04002c2f800906c00148e800)),
    (2472602916136904860023790435010661564415,42,Sum.inr (129,4,5)),
    (2472602916136904859769648084966739674144,41,Sum.inl (85,0x60011400540e801061200119020b00120ba2000180320039850006a1c800d235001ec4c0036908006717000a26f001c0a60032130006225000dc3e00134cc001797c006b2a8007a6c00148e8002b9c4004f161a0004e3b0002682000b4fe00)),
    (5194861851504412567730787294464807256063,42,Sum.inr (131,6,7)),
    (5194861851504412557778760368878648278977,41,Sum.inl (104,0x58002200398ec002f09000580e001d89a0a001a47000368dc00231c800900d001d08c0900054a4001f8500001330010410000c4c4002e878aa00358e80053380004e6800204343e001a86c000420c006c09800be0c002100e00219fc006f1e800e251001b8a80027990004e33800ae6000130f600)),
    (5237397147369529875663709120393778282495,42,Sum.inr (125,8,9)),
    (5237397147369505649422880958003874666959,41,Sum.inl (104,0x4100102003a000e646001b02600358f4005f21800de5400010a200370e8005d080002e480006c9a00018bc00661f800122c0003506003b0c40008380000467002104e00168300071038002c7e000d8d4002b9883c003f80400682788c004e0d000646d000ccc8002905400243d8006e6900100c000)),
    (5237397147370767815702994500668677406719,42,Sum.inr (90,10,11)),
    (5237393551480531922005350930167615849534,41,Sum.inl (107,0x4808002300c0014241ac00202a008003d39800866a00074745d001442e0029058004d360005a3e000dc32001b018003f3a000885f00014aa0037900006619800d032002048a00161fc68001d8b800252980106241c8006226000e104003b13c007127000304c0021082000595c002f1a800f642001f89400)),
    (5237397147370922558207905173203039797247,42,Sum.inr (87,12,13)),
    (5237394913587349830253463455323198883905,41,Sum.inl (108,0x38000da00348d4001e2c0003452000549e003395c00760613800282d94c00731c8002634000b47600388e000831b800c84400180840008128000122800fc41001ec8000198b00055138000e4c000f84600190bc002e28800e83a002046c00420c4002626800d043000947a001215000141f800fe48002088c00)),
    (5237397147370922577097371104681620652031,42,Sum.inr (74,14,15)),
    (5237397147370922555002782448267297800188,41,Sum.inl (113,0x1100038000d000dc000c000249a0029000a2001d0b8000739914003613000145b2500010830c800d206000ecec00081d00038388000684000d0de002119c003d41000266c00160c8004085000353f0009860001a824000e9ec00542f8000a6d1f0009c2031000ba550015ce00b001ac7200199a0006e298009e6600010fe00)),
    (5258664795303481231063832017646106165247,42,Sum.inr (124,16,17)),
    (5258664795303249047656171939507810058239,41,Sum.inl (110,0x28004084c007309000d63e000087a00350ec00042a8000654001a422003a0e8006c080002c520005c7200370e0005b05800de51002086e000a9a0006d29801060a00004fe002f8d80005338000c7e000c8cc0007174004e060010807001d89e0d001c49a09001c010000d1f4001b1a9ec0033320006262000d0c000)),
    (5258664795382709393578096355239650115583,42,Sum.inr (96,18,19)),
    (5258664795382682494477819784276074596419,41,Sum.inl (115,0x15c005400144004e001343a001f880004b0f8008c1c0010cc2190020450003f09800830c000f62e0021036001b1bc0031370000e6c000b4c000241fc2e0033858003a3b0007a7400004e200099ac002432000ba2700188b01e00094b600061cc0010261a8008211800be1a001a02a003e8c85e00330b0000238000806d00128d200)),
    (5258675179976426463233353416232308555775,42,Sum.inr (113,20,21)),
    (3557232130737086503713200520181287206904,41,Sum.inl (112,0x3d8005c5200098a200141f80025300003854000800e00030f40018308008a08000646e00378d8007409800946700108c80036040003506000087f0007c986200014aa0041024001b29800e23b000e83a00380e00076068002e7d001b87c002f8440058368280044340003c3900104280042038003433000340b001ac2400)),
    (5258675179976426463233353416232308572159,42,Sum.inr (14,22,23)),
    (5253358267075969074948266860919486563360,41,Sum.inl (108,0xd8010823001fc2a003e89c00550e000a6280015c3e001f0680039370006a690012c1616001502e003406000480a1ac008309090000f168003c8200114e60036960005f16000cc25001a898003812800722100102460e8007a6f001f83200030bc0043360007e2000110e800201c400671300082760004c5c00)),
    (5258675179976426463233353556969796927487,42,Sum.inr (47,24,25)),
    (5258675179976426393583059346895448047615,41,Sum.inl (112,0x980028001d8002400088001e0040840007307000d43d001c87c00358e800692a800b638001381400410dc008305800dc36002101a003b13c18003a13412003602000573881c0003340000a6700150ba0037948005f2880004701c8000266001b4a6001999000043f800687e000c8c4000318000353d800627d00160c200)),
    (5269309003942705790216584013452039684095,42,Sum.inr (123,26,27)),
    (5269309003942628170195948843027779289084,41,Sum.inl (121,0x52000f40037001d0100039950002e28800ec07001a876004087474001304c001908000d611000c01400031f800203d801040e002101a00049c4004a33800b06000070ba3e000d4c80037154007202850003637800706c001302e7c00011061200108c2000c16ca600368e4000c2f800d24f07800067f00114c4003802c003334000367d000d0cc00)),
    (5269309004259618440273641363826215485439,42,Sum.inr (98,28,29)),
    (5269309004259385727960926337830074974207,41,Sum.inl (118,0xa4002a0007a002a80038510006c7c000b94c00731d800d637001c87200350e800691c001020b001d026000c16c28002e848006c08800de0800058fe000f9f80071038006c6e0020820000120c1e000e9f000193d800146d001d81c000d1f4007004800be0c00010d0000199c000530001080d00054c600101840001330000c6400078c400)),
    (5269309005527269040501870765322918690815,42,Sum.inr (100,30,31)),
    (5269307887809776670321301262080389563424,41,Sum.inl (107,0xc4007620000e233001f84032001988800340fc000f21800c648000506800418746e00378ec006c1b000e83a0017c8c0003134001929000e41227800604e000b8a2001c210000b2b800967d000f50400209fc00262a000e045000bc6a0033908002c1c800e653001f09400408f8002d2a8002658001ec9800)),
    (5269309005527888010521513455460368252927,42,Sum.inr (89,32,33)),
    (3509411131853001626203712945954456856112,41,Sum.inl (119,0x9c00240008c001e0006c001a420002e7d00058a600169fc00152d000585500100c60034850004133000da051f0008882001a81600390e4004303000e646078007e6b090005e350016038002606000103b000941f000ece8001a1bc003836000dc45001a04a0024028e2002f8a00070210002230000385c001d064003d0e80026260012c4000)),
    (5269309005527888010521513456559879880703,42,Sum.inr (40,34,35)),
    (4216560428483687079451851494573547161665,41,Sum.inl (117,0x5500130004a0e0007c1800094a2001316c0020268003a7b00064a8000ba0c002e3f0004860001142c670006c90003a004006f03800d831000b46c00388e8006e1e800d6130012c3e003b0fc001018000182900168c828001cc8c003510c001434800241500104da00221c800420d000222c001fc4600201c000840f000d027000ec5e00)),
    (5269309005527888010521513458758903136255,42,Sum.inr (41,36,37)),
    (5269309005527887988453001222633265186750,41,Sum.inl (124,0x3e000120032800c4003211400040a0002e5a001ec2c4c0009024000c1540072028f8005b1294c0067018a4007e01080003338800648400100ec00271a0006117000da42001804c00079cc004f37800166a001a49400040750200169fc00393580068660020c6e19001b8b0002a01800302e800e0350015cc600209f4004d051d0005236000708200144be00)),
    (5271967461519457842267321072879463825407,42,Sum.inr (121,38,39)),
    (5271967461518808513399426301988044832767,41,Sum.inl (121,0x7e0d8001a0038000da003895c006925000de4f001a09c003390800642c000cc41001803a40000306a003b0d00084198000e2d000245c00418204c003f8080032370004865000681681000540c002d814007c0c800c2180002904001b9cc000f3900c0016318004a62001f42e001c1d0007b020001c7a000e4d400291b0005335800025f00070ba00)),
    (5271967461529361362581604115078656819199,42,Sum.inr (93,40,41)),
    (5271967461529361362080813967755072276547,41,Sum.inl (117,0x5e00174008213800f4430017c3c00290a80057098010810001f08c002718c34003a030006c03800ec3a001ac7a0037944007d1f800cc010018862002c194460037120007f0a800c22f0013cd02c001c49a00259a80054398006c81000b8c800251b4002d33800a60238000b42430000647e00100f600261a400302d8002c8300154e400)),
    (5442108644989830594313291418794540924927,42,Sum.inr (127,42,43)),
    (5442094663396683355760689979627345168318,41,Sum.inl (129,0x29001bc0068001d800662580c000f2300800202a010003d3580060362f000a216000e8d4000a13430002905c001241900007c218640073228003a7e19000622e000dce80024020d80002968005d26000c2260002cae0031938007d20800483e0021066001f81800252a8007082000ecbe003f8d0007127800887a0020472001694c0080049080062250001458001ec6a00)),
    (5442108644989831198776201226109128278015,42,Sum.inr (79,44,45)),
    (5442108644989822886903483138091519871041,41,Sum.inl (128,0x2c000b46100130c4003187c004d0e000be5414000ba480e800a225001f09619001f48c18000f448002f0fc40004209c008211800527b000c4dc00099ac0026300005c5b001fc3c00169f8003636000f415001a058004086800433a000026f000e8d4001819000661500036830005d0000081cc00163380018760015c0e71001945e001f1b4001434800aa7200128e000)),
    (5442191721739567756018257714050395799551,42,Sum.inr (116,46,47)),
    (4081062254055813844385557433762238693631,41,Sum.inl (123,0x1f8007b0019c007520800c825001c80c0042014007f1a000e042001804c002d864007c0c000da35001a0660028810005401800c22d001d8800033090004d17000c44a001b864003493c0071010002e800001cb000041bcae00328b0a0003e858006327000026c00154d6002417c00523a000625e000fd04000a9e8003639800a66a00168465d000dd0200)),
    (4081062254055813844320967370615894835265,40,Sum.inl (98,0xdc0032800de0031000e20034000cc002f800d60031800bc00269d8006d000fcd8002b98400483d000627400138c800009fc002c3e800467c0013ce000291a4002d338006c84000550400289cc005a35000b06000150ba002816c00533a800aa7200128fc00171ec0007408010000)),
    (5442191721739567698239055863489311539455,41,Sum.inr (130,49,50)),
    (5442856335737460213954709617580535971839,42,Sum.inr (119,48,51)),
    (5442848938406948423536310871606202501187,41,Sum.inl (119,0x1603400281b4004f09800941e00108200026030003538001042a00168c8003c0e44e001a1d4003333801024503800828300110d2002980400520a800aa5b000e0e4003d0ec58001f08c002f27000fc3200100f6003015c0037400010843000b87a00168e8007d0111800731b000d451001d062001215000761f800f81625800604d001fc9000)),
    (5442856335737498899580937285714126569471,42,Sum.inr (85,52,53)),
    (4915817435115267751709222415390069488672,41,Sum.inl (124,0x3f800fa2d0018c2a002a858003e16000a628000e448004208c005a0b800f4270015030001a8bc004c350001673001402269001c81e004191436002f8680058370000c1e000f5041c001f8941f000ecda00091d4002a33000ca2e001ac280023038e800129a000130c800847000040d80033898000d3b000183000110de00320a4003a0e80086710012c4000)),
    (5442856335737498899580937285722716504063,42,Sum.inr (33,54,55)),
    (5442856335737498688320321133448928430079,41,Sum.inl (125,0x4000104003433800067e000ccca0002990002d3d800705b0009106001902ce000010e4ea0040098006017000107221000127100010ec001b9bc0057340003084001b40c000b1fc00691a800946200160c200291cc006627800327c000d8e800269ac00252b18c006e280002e7d00144d800299a80031410000e8100150be002d178000a3c000027a00154ba00)),
    (5442597025289172326742479643028324614399,40,Sum.inl (105,0x2600094001900060002d000b80017000900006001f80a002a058005135800f642001f08200418100056360009a7400148e6002a9a800602500100350016c68003f80c005301000c2400001cbe001b17800374100002580021066001c204007228000fa32000c4f4002d17400082b8007278001a49e00)),
    (5442856335737498839436048585277575268351,41,Sum.inr (77,57,58)),
    (5444185563733283815453841092782996848639,42,Sum.inr (120,56,59)),
    (5444185563733283767729405081130926115015,41,Sum.inl (126,0xfa003d000c62a001884e002f90c005e1f800cc4f17800ca5016000a423000210446001fc3c0034120006e25801081a001ac2600360400003378f400731b000e831001c40200061e400153e000c2560001d02002e950004e38000d451001d89a001d1e0003236800b0670014c04750015cc8002020c003339000aa6900090fc0016980005a2d8006e8000058f600)),
    (5444517870732230044422067044548066934783,42,Sum.inr (118,60,61)),
    (5444515635274962383353791193114824443969,41,Sum.inl (124,0x1716c0072001a488003a8d400701d800da38000b06800301140064208005e390019c84000d128001319800281527800545000078a4003b0309c000816000681395c0001298009877000f90000039680084218006e8300100f6001195400223c8fc00303c0e8008218800647e001e86c003f920007c23001023d000b4a2003a134007d25800e256001cca800)),
    (5444517870732539529431888389616791715839,42,Sum.inr (88,62,63)),
    (3570520761446506418713787072048253632496,41,Sum.inl (131,0x188002730800ac263280060080015c4407001003a60000b82600268801200190a4c800231d01a000c99c000c2c000204a0016822003b148000628800980a0010cd0001f99800711b0009c28318001c50001f88400221fc006c2a000de37001203e7d002087400150cc1e003e114005f1e800f635000d028001882c007a1d80108380013c24000c154001c298000a3e000787200)),
    (683264890488327337353531242957328613360,40,Sum.inl (105,0x4d001580057001380048000748c000693c000e2d000525200070a200100c400092c000be1f2a000144c000607a00360d8001128000184a000647e00030e800261b800e8430002c6400141540027298001042001e87600080d4000f150cc002e1c0000e450020888000910000051f0003c39000c06800)),
    (3570520761446506418732233816121963184112,41,Sum.inr (64,65,66)),
    (683437534358178412483025723838974656496,40,Sum.inl (96,0x38800ec0041020007403800d836000c0620019874004c08800b00e0012814001f880003214800860f000300c001b86400571382c004e0f800a01c001e87600170e0003a1300080120017c8800278a00022240140009210002035000a8680006914006f208003c39001183000)),
    (3570520761446506418732233816190682660848,41,Sum.inr (36,67,68)),
    (3535959368845251164203359656374348580928,40,Sum.inl (101,0x570013c004e000d00033000c80052001040040000c4007126800c8440019c6a00099600060280004437001d8a20006128007e21000523600040b400340fc002a1c0002856000c0740003930007b228010843001d0760017150002829800fe48000987a0013954001e1c8010446000947c00)),
    (3570520761446506437621699747669263515632,41,Sum.inr (74,69,70)),
    (3570519296735658995788324569564792522816,40,Sum.inl (102,0x88002080080001a000ae00278009c0019000c833000c4003f0019c6a0009928007e21000c05800040a00021800e252001d87000110dc00841b000d04d0003098003f920007b22800603b00208740003968007428800fa4600050ac003d0f4002a29800f84b00078720013954002e2a0007c00)),
    (3570520761446815922631521092737988296688,41,Sum.inr (88,71,72)),
    (5444517870732539529432464850369095139327,42,Sum.inr (59,64,73)),
    (4083388397977220911933857258510266407423,41,Sum.inl (126,0x1842001c0820036818007725000367e1a800f634001800a003213c006e2c0001a72280001280130006265170007e7c0c800c225001885a003a90000682b800cc4e001c464003b010007f12000906f018000e8200134be000c16c00840b800027a00020e8001b1b0003334800c602001f42c001ba0400153c800a27300158d60011978001a3c000585d00148d400)),
    (4083388397976987730857094019644512016833,40,Sum.inl (98,0x1080041000be003d000ec003a000e20036000de003180102003f800fa001f9e4000739800626e000d8d600009a0001533000905e00068f800269940023310010000061e0007500034e4002b184002c2e800107000144d400049dc003736800a469001f8001b3d800c80030000b600)),
    (4083388403047823312846774864497079228927,41,Sum.inr (102,75,76)),
    (4083388403047823312782184801350668257345,40,Sum.inl (103,0x194006e0017c0071001bc006800198006300188007a001d8006c00184003f42000628200120fe00009f400233e0009a7400158bc001b1ac00670019000153c800e000271b40057300000e730013cd20016174000c40800a47500160b600169f8004a3d800a07200144d4000d1e0002e3b8010000)),
    (5444517870731577166700273294224152074751,41,Sum.inr (130,77,78)),
    (5444517870735015409511035610918893387775,42,Sum.inr (91,74,79)),
    (4387116999496139059205838347482605549633,41,Sum.inl (126,0x4c4d00080ee000e96c001f2b000385100064020009120000f40000de310005cf600358507e000c18000301b000d8430006cb2001420c002e2a000cc4b001b88c003a0f400163f000d02c0001c440035040003a388002269001302a003984c0076060007c7200090c8003296846001699c000d229d4003c17800886d001fc4e002a868000e15001081e000ece000)),
    (2807661826491423324149911791347504766976,40,Sum.inl (102,0xd60035000e6000b0005a000b800dc003480048000c000aa15001b0003e16000781b001d000143900024230016838001e9bc00460c800767600044ea00229b4004c0d0001e2f0004c5c003f89c004b0f800741d0010ce200340a0000e18001081e00110e000080980066150009020000fc4400)),
    (4387116999496139059205838348582117177409,41,Sum.inr (40,81,82)),
    (332286716536685458571266124061866049,40,Sum.inl (100,0x39800d6003a000d80035000ec0037000de00168007419000d86000188b8000738800861d001d40072001a4001013000222f00038580000880001700058000c148007e220006c003b368002a00221c000460e00096180003454001e090001211800901f0011434000789c004c0f0005000)),
    (4387116999496139059205838348650836654145,41,Sum.inr (36,83,84)),
    (5444517870735015409511035610923188355071,42,Sum.inr (32,80,85)),
    (5279683518939726907647895002444161089599,41,Sum.inl (128,0x2c978005603000a2040012cd60023014003e2e800aa03000b0be002d05c002f1e1e4003d0c800981800134d8001d20800432e000766a00150520200110f0001b1cc002a1c20400450b000a4260014c4a003d12000801a800622e000dc5a003a93c00741f80060771a0010639120004650001c866002d9080069208002a580009c9c00420c80001250005057001d88000)),
    (5444517870735015414233402093792833568767,42,Sum.inr (72,86,87)),
    (4915817433214101343493107645412387308576,41,Sum.inl (129,0x540b000b46e0020c781b000e42a002a9ac00533500096120b8002873000f83400059a4003539000a06d0003cea003e87800580e000fe2d0021048000308c006316000f428001a04e002c9984a00381140018260003e4a0008484001d97c5e001e9bc0011241b00082150008c190010c3a001f9d000403b0008871000e85c0009898007e248800067148008222000406000)),
    (5444517870735015414233402098190880079871,42,Sum.inr (42,88,89)),
    (4915702087150805589004661864000113329184,41,Sum.inl (129,0x7627800e24e001bc620014948006626800d0320003cae00090cc00632b000443700080a2000e8d8002c0a0d0006c1d800e00b24800323f0021080003f92000282f964000621800e84400084fa4100098a8000f9e896001d0c0002f280010446000b87a001c0ac002a298003c3500044b000138e400232d0005a550019c9400099080083120f000251f000204c001f88a00)),
    (4915702087150797277131367315230201511936,40,Sum.inl (96,0x1d0006c001897c00103d000a26c0010c320037950002609800407e000747a002b0a0d000119fc001f31964002542000481400120e2003312c007423000ce2e000a50600161540049110010421000fcec00139680058150009a300015c5600168f8007d178009470000789800)),
    (4915785163900542146246718351941380850720,41,Sum.inr (116,91,92)),
    (5444517870735015415413993718908291383295,42,Sum.inr (70,90,93))]
  let row (i : ℕ) :=
    let v := table[i]?.getD (0,0,Sum.inl (0,0))
    (v.1,v.2.1,Sum.map decode id v.2.2)
  apply transfer E idx W 42 _ (by decide +kernel) (by decide +kernel) _ S hT meet
  · intro d hd
    obtain ⟨hl,hu,diag,wrap⟩ := hd
    apply List.mem_filter.mpr
    exact ⟨List.mem_product.mpr ⟨List.mem_range.mpr (by omega),List.mem_range.mpr hu⟩,
      decide_eq_true ⟨hl,diag,wrap⟩⟩
  · intro A hA hpair
    have result := checked_tree (fun i => W[i]?.getD 0) W.size table.size row (by decide +kernel)
      94 (by decide) A (by
        intro i hi
        have h := hA i hi
        have bits : ∀ j ∈ List.range W.size, (row 94).1.testBit j = true := by decide +kernel
        exact ⟨h,bits i (List.mem_range.mpr h)⟩) hpair
    exact result

theorem main : H1 → H2 → OMA.R_mo_114646_R1.H2 := by
  intro ears thirds n hn S tris meet high
  by_cases small : n ≤ 8
  · interval_cases n
    · rw [catalan_eq_centralBinom_div]
      exact (finite4 S tris meet).trans (by decide)
    · rw [catalan_eq_centralBinom_div]
      exact (finite5 S tris meet).trans (by decide)
    · rw [catalan_eq_centralBinom_div]
      exact (finite6 S tris meet).trans (by decide)
    · rw [catalan_eq_centralBinom_div]
      exact (finite7 S tris meet).trans (by decide)
    · rw [catalan_eq_centralBinom_div]
      exact (finite8 S tris meet).trans (by decide)
  classical
  have large : 9 ≤ n := by omega
  let r (d : ℕ × ℕ) := if d.1 < d.2 ∧ d.2 < n then
    if d.2+1=n then (0,d.1+1) else (d.1+1,d.2+1) else d
  let R := Finset.image r
  let S₂ := (S.image R).image R
  change 6*catalan (n-3)+4*(n-1) ≤ (n-1)*(2*(S ∩ S₂).card + (S ∩ S₂.image R).card) at high
  have both : (S ∩ S₂).Nonempty ∨ (S ∩ S₂.image R).Nonempty := by
    by_contra! h
    obtain ⟨h₁,h₂⟩ := h
    rw [h₁, h₂] at high
    simp only [Finset.card_empty,Nat.mul_zero,Nat.add_zero] at high
    omega
  have anchor : ∃ k : ℕ, (k=2 ∨ k=3) ∧ ∃ T ∈ S, T.image (r^[k]) ∈ S := by
    rcases both with ⟨V,hv⟩ | ⟨V,hv⟩
    · obtain ⟨vs,v2⟩ := Finset.mem_inter.mp hv
      obtain ⟨A,ha,rfl⟩ := Finset.mem_image.mp v2
      obtain ⟨T,ht,rfl⟩ := Finset.mem_image.mp ha
      refine ⟨2, Or.inl rfl,T,ht,?_⟩
      simpa only [R,Finset.image_image,Function.iterate_succ,Function.iterate_zero,Function.id_comp,Function.comp_assoc] using vs
    · obtain ⟨vs,v3⟩ := Finset.mem_inter.mp hv
      obtain ⟨B,hb,rfl⟩ := Finset.mem_image.mp v3
      obtain ⟨A,ha,rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨T,ht,rfl⟩ := Finset.mem_image.mp ha
      refine ⟨3,Or.inr rfl,T,ht,?_⟩
      simpa only [R,Finset.image_image,Function.iterate_succ,Function.iterate_zero,Function.id_comp,Function.comp_assoc] using vs
  obtain ⟨k,hk,T,ht,hu⟩ := anchor
  let U := T.image (r^[k])
  have short (e : ℕ × ℕ) (he : e ∈ T ∩ U) :
      2 ≤ min (e.2-e.1) (n-(e.2-e.1)) ∧ min (e.2-e.1) (n-(e.2-e.1)) ≤ k := by
    obtain ⟨et,eu⟩ := Finset.mem_inter.mp he
    have d := (tris T ht).2.1 e et
    unfold IsDiagonal at d
    exact ⟨by rw [le_min_iff]; omega,cyclic_short (by omega) r (fun _ => rfl) T (tris T ht) k hk et eu⟩
  have finish (e : ℕ × ℕ) (obstruct : ∀ X C : Finset (Finset (ℕ × ℕ)),
      (∀ V, V ∈ C ↔ IsTriangulation n V ∧ e ∈ V) →
      (∀ V ∈ X, IsTriangulation n V ∧ e ∉ V ∧ (V ∩ T).Nonempty ∧ (V ∩ U).Nonempty) →
      (∀ V ∈ X, ∀ Z ∈ X, (V ∩ Z).Nonempty) →
      X.card + C.card ≤ catalan (n-3) + (C.filter (fun V => ∃ Z ∈ X, Disjoint Z V)).card) :
      S.card ≤ catalan (n-3) := by
    let edges := (Finset.range n).product (Finset.range n)
    let C := edges.powerset.filter (fun V => IsTriangulation n V ∧ e ∈ V)
    let X := S.filter (fun V => e ∉ V)
    let blocked := C.filter (fun V => ∃ Z ∈ X, Disjoint Z V)
    have cfull (V : Finset (ℕ × ℕ)) : V ∈ C ↔ IsTriangulation n V ∧ e ∈ V := by
      refine ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr ⟨?_,h⟩⟩
      apply Finset.mem_powerset.mpr
      intro f hf
      obtain ⟨fab,fb,_,_⟩ := h.1.2.1 f hf
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),Finset.mem_range.mpr fb⟩
    have sub : X ⊆ S := Finset.filter_subset _ _
    have bound := obstruct X C cfull (fun V hv =>
      ⟨tris V (sub hv),(Finset.mem_filter.mp hv).2,meet V (sub hv) T ht,meet V (sub hv) U hu⟩)
      (fun V hv Z hz => meet V (sub hv) Z (sub hz))
    change X.card+C.card ≤ catalan (n-3)+blocked.card at bound
    have inner : S \ X ⊆ C \ blocked := by
      intro V hv
      obtain ⟨vs,vx⟩ := Finset.mem_sdiff.mp hv
      have ev : e ∈ V := by
        by_contra h
        exact vx (Finset.mem_filter.mpr ⟨vs,h⟩)
      refine Finset.mem_sdiff.mpr ⟨(cfull V).mpr ⟨tris V vs,ev⟩,?_⟩
      intro hb
      obtain ⟨Z,hz,dis⟩ := (Finset.mem_filter.mp hb).2
      obtain ⟨c,hc⟩ := meet Z (sub hz) V vs
      obtain ⟨cz,cv⟩ := Finset.mem_inter.mp hc
      exact Finset.disjoint_left.mp dis cz cv
    have card := Finset.card_le_card inner
    have bs : blocked ⊆ C := Finset.filter_subset _ _
    rw [Finset.card_sdiff_of_subset sub, Finset.card_sdiff_of_subset bs] at card
    have h₁ := Finset.card_le_card sub
    have h₂ := Finset.card_le_card bs
    omega
  by_cases hasEar : ∃ e ∈ T ∩ U, min (e.2-e.1) (n-(e.2-e.1)) = 2
  · obtain ⟨e,he,len⟩ := hasEar
    exact finish e (ears n large T (tris T ht) k hk e he len)
  · obtain ⟨e,he⟩ := meet T ht U hu
    have three (d : ℕ × ℕ) (hd : d ∈ T ∩ U) : min (d.2-d.1) (n-(d.2-d.1)) = 3 := by
      have h := short d hd
      have ne : min (d.2-d.1) (n-(d.2-d.1)) ≠ 2 := fun eq => hasEar ⟨d,hd,eq⟩
      omega
    have eq : k = 3 := by have := three e he; have := short e he; omega
    subst k
    exact finish e (thirds n large T (tris T ht) three e he)

end OMA.R_mo_114646_R1_H2_R1
