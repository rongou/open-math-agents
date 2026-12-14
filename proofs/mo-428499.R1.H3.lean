import OMAReductions.R_mo_428499_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-428499.lean (author @shubhamphal, PR #230150)
-- The declarations below are copied verbatim from that merged proof (all of it except its final OMA.solution).


namespace Mo428499

open OMA.S_mo_428499

/-! ### Section 1: Discrete 4-cube vertices, edges, faces, and ternary words -/

def vtxOfNat (v : ℕ) : Vertex := fun i => v.testBit i.val

def natOfVtx (u : Vertex) : ℕ :=
  (if u 0 then 1 else 0) + (if u 1 then 2 else 0) +
  (if u 2 then 4 else 0) + (if u 3 then 8 else 0)

lemma natOfVtx_lt (u : Vertex) : natOfVtx u < 16 := by
  unfold natOfVtx
  cases u 0 <;> cases u 1 <;> cases u 2 <;> cases u 3 <;> simp

lemma testBit_small (v i : ℕ) : v.testBit i = ((v / 2 ^ i) % 2 == 1) := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  rcases (by omega : v / 2 ^ i % 2 = 0 ∨ v / 2 ^ i % 2 = 1) with h | h <;> simp [h]

lemma vtxOfNat_natOfVtx (u : Vertex) : vtxOfNat (natOfVtx u) = u := by
  funext i
  fin_cases i <;>
  · dsimp [vtxOfNat, natOfVtx]
    rw [testBit_small]
    cases h0 : u 0 <;> cases h1 : u 1 <;> cases h2 : u 2 <;> cases h3 : u 3 <;> rfl

lemma natOfVtx_vtxOfNat {v : ℕ} (hv : v < 16) : natOfVtx (vtxOfNat v) = v := by
  dsimp [natOfVtx, vtxOfNat]
  simp only [testBit_small]
  interval_cases v <;> rfl

lemma vtxOfNat_injOn {v w : ℕ} (hv : v < 16) (hw : w < 16)
    (h : vtxOfNat v = vtxOfNat w) : v = w := by
  rw [← natOfVtx_vtxOfNat hv, ← natOfVtx_vtxOfNat hw, h]

lemma fin4_univ_list :
    (Finset.univ : Finset (Fin 4)).val = ↑([0, 1, 2, 3] : List (Fin 4)) := rfl

lemma fin4_filter_card (P : Fin 4 → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card =
      (if P 0 then 1 else 0) + (if P 1 then 1 else 0) +
      (if P 2 then 1 else 0) + (if P 3 then 1 else 0) := by
  have h : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by
    ext i; fin_cases i <;> simp
  rw [h]
  simp only [Finset.filter_insert, Finset.filter_singleton]
  by_cases h0 : P 0 <;> by_cases h1 : P 1 <;> by_cases h2 : P 2 <;> by_cases h3 : P 3 <;>
    simp [h0, h1, h2, h3]

lemma cubeStep_iff (v w : ℕ) :
    cubeStep v w = true ↔ cubeAdjacent (vtxOfNat v) (vtxOfNat w) := by
  unfold cubeStep cubeAdjacent vtxOfNat
  rw [fin4_filter_card]
  have hr : List.range 4 = [0, 1, 2, 3] := rfl
  rw [hr]
  simp only [List.countP_cons, List.countP_nil, bne_iff_ne, ne_eq, beq_iff_eq]
  have h2 : ((2 : Fin 4) : ℕ) = 2 := rfl
  have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  simp only [Fin.val_zero, Fin.val_one, h2, h3]
  by_cases b0 : v.testBit 0 = w.testBit 0 <;>
  by_cases b1 : v.testBit 1 = w.testBit 1 <;>
  by_cases b2 : v.testBit 2 = w.testBit 2 <;>
  by_cases b3 : v.testBit 3 = w.testBit 3 <;>
    simp only [b0, b1, b2, b3, not_true_eq_false, not_false_eq_true, ↓reduceIte,
      Nat.reduceAdd, Nat.reduceEqDiff]

lemma cubeAdjacent_symm {u w : Vertex} (h : cubeAdjacent u w) : cubeAdjacent w u := by
  unfold cubeAdjacent at h ⊢
  convert h using 2
  ext i; simp [ne_comm]

lemma cubeAdjacent_irrefl (u : Vertex) : ¬ cubeAdjacent u u := by
  simp [cubeAdjacent]

def optCode : Option Bool → ℕ
  | none => 0
  | some false => 1
  | some true => 2

def codeOpt (d : ℕ) : Option Bool :=
  if d = 0 then none else if d = 1 then some false else some true

lemma codeOpt_optCode (o : Option Bool) : codeOpt (optCode o) = o := by
  cases o with
  | none => rfl
  | some b => cases b <;> rfl

lemma optCode_codeOpt {d : ℕ} (hd : d < 3) : optCode (codeOpt d) = d := by
  interval_cases d <;> rfl

lemma optCode_lt (o : Option Bool) : optCode o < 3 := by
  cases o with
  | none => simp [optCode]
  | some b => cases b <;> simp [optCode]

def cellOfWord (w : ℕ) : Cell := fun i => codeOpt (digit w i.val)

def wordOfCell (c : Cell) : ℕ :=
  optCode (c 0) + 3 * optCode (c 1) + 9 * optCode (c 2) + 27 * optCode (c 3)

lemma wordOfCell_lt (c : Cell) : wordOfCell c < 81 := by
  have h0 := optCode_lt (c 0); have h1 := optCode_lt (c 1)
  have h2 := optCode_lt (c 2); have h3 := optCode_lt (c 3)
  unfold wordOfCell; omega

lemma digit_wordOfCell (c : Cell) (i : Fin 4) :
    digit (wordOfCell c) i.val = optCode (c i) := by
  have h0 := optCode_lt (c 0); have h1 := optCode_lt (c 1)
  have h2 := optCode_lt (c 2); have h3 := optCode_lt (c 3)
  fin_cases i <;> (dsimp [digit, wordOfCell]; omega)

lemma cellOfWord_wordOfCell (c : Cell) : cellOfWord (wordOfCell c) = c := by
  funext i; simp [cellOfWord, digit_wordOfCell, codeOpt_optCode]

lemma wordOfCell_cellOfWord {w : ℕ} (hw : w < 81) : wordOfCell (cellOfWord w) = w := by
  dsimp [wordOfCell, cellOfWord]
  have d0 : digit w 0 < 3 := by unfold digit; omega
  have d1 : digit w 1 < 3 := by unfold digit; omega
  have d2 : digit w 2 < 3 := by unfold digit; omega
  have d3 : digit w 3 < 3 := by unfold digit; omega
  rw [optCode_codeOpt d0, optCode_codeOpt d1, optCode_codeOpt d2, optCode_codeOpt d3]
  unfold digit; omega

lemma noneCount_eq (w : ℕ) :
    (Finset.univ.filter fun i : Fin 4 => cellOfWord w i = none).card =
      (List.range 4).countP (fun i => digit w i == 0) := by
  rw [fin4_filter_card]
  have hr : List.range 4 = [0, 1, 2, 3] := rfl
  rw [hr]
  have hiff : ∀ k : ℕ, (codeOpt (digit w k) = none) ↔ (digit w k == 0) = true := by
    intro k
    have hk : digit w k < 3 := by unfold digit; omega
    interval_cases (digit w k) <;> simp [codeOpt]
  change (if codeOpt (digit w 0) = none then 1 else 0) +
    (if codeOpt (digit w 1) = none then 1 else 0) +
    (if codeOpt (digit w 2) = none then 1 else 0) +
    (if codeOpt (digit w 3) = none then 1 else 0) = _
  simp only [List.countP_cons, List.countP_nil, hiff]
  cases (digit w 0 == 0) <;> cases (digit w 1 == 0) <;>
  cases (digit w 2 == 0) <;> cases (digit w 3 == 0) <;> simp

lemma mem_cellsOf_iff (dim w : ℕ) :
    w ∈ cellsOf dim ↔
      w < 81 ∧ (Finset.univ.filter fun i : Fin 4 => cellOfWord w i = none).card = dim := by
  simp [cellsOf, noneCount_eq]

lemma nodup_cellsOf (dim : ℕ) : (cellsOf dim).Nodup :=
  List.nodup_range.filter _

lemma cellsOf2_length : (cellsOf 2).length = 24 := rfl

lemma cellsOf1_length : (cellsOf 1).length = 32 := rfl

lemma mem36_cellsOf2 : 36 ∈ cellsOf 2 := by
  rw [mem_cellsOf_iff]
  refine ⟨by omega, ?_⟩
  rw [noneCount_eq]; rfl

def faceWord (f : Face) : ℕ := wordOfCell f.val

lemma faceWord_mem (f : Face) : faceWord f ∈ cellsOf 2 := by
  rw [mem_cellsOf_iff]
  exact ⟨wordOfCell_lt f.val, by simpa [faceWord, cellOfWord_wordOfCell] using f.property⟩

lemma faceWord_lt (f : Face) : faceWord f < 81 := wordOfCell_lt f.val

lemma faceWord_injective : Function.Injective faceWord := by
  intro f h heq
  apply Subtype.ext
  rw [← cellOfWord_wordOfCell f.val, ← cellOfWord_wordOfCell h.val]
  exact congrArg cellOfWord heq

def faceOfWord (w : ℕ) (hw : w ∈ cellsOf 2) : Face :=
  ⟨cellOfWord w, ((mem_cellsOf_iff 2 w).mp hw).2⟩

lemma faceWord_faceOfWord (w : ℕ) (hw : w ∈ cellsOf 2) :
    faceWord (faceOfWord w hw) = w :=
  wordOfCell_cellOfWord ((mem_cellsOf_iff 2 w).mp hw).1

lemma faceOfWord_faceWord (f : Face) :
    faceOfWord (faceWord f) (faceWord_mem f) = f := by
  apply faceWord_injective
  exact faceWord_faceOfWord _ _

def faceEquiv : Face ≃ {w : ℕ // w ∈ cellsOf 2} where
  toFun f := ⟨faceWord f, faceWord_mem f⟩
  invFun w := faceOfWord w.1 w.2
  left_inv f := faceOfWord_faceWord f
  right_inv w := Subtype.ext (faceWord_faceOfWord w.1 w.2)

lemma card_face : Fintype.card Face = 24 := by
  have h1 : Fintype.card Face = Fintype.card {w : ℕ // w ∈ (cellsOf 2).toFinset} :=
    Fintype.card_congr (faceEquiv.trans (Equiv.subtypeEquivRight fun _ => List.mem_toFinset.symm))
  rw [h1, Fintype.card_coe, List.toFinset_card_of_nodup (nodup_cellsOf 2), cellsOf2_length]

def rootFace : Face := faceOfWord 36 mem36_cellsOf2

lemma faceWord_rootFace : faceWord rootFace = 36 :=
  faceWord_faceOfWord 36 mem36_cellsOf2

lemma containsCorner_iff (f : Face) (v : ℕ) :
    containsCorner (faceWord f) v = true ↔ onFace (vtxOfNat v) f := by
  unfold containsCorner onFace vtxOfNat
  have hr : List.range 4 = [0, 1, 2, 3] := rfl
  rw [hr]
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.or_eq_true,
    beq_iff_eq]
  have hcoord : ∀ i : Fin 4,
      (digit (faceWord f) i.val = 0 ∨
        digit (faceWord f) i.val = (if v.testBit i.val = true then 2 else 1)) ↔
      (∀ b : Bool, f.val i = some b → v.testBit i.val = b) := by
    intro i
    rw [faceWord, digit_wordOfCell]
    cases hf : f.val i with
    | none => simp [optCode]
    | some b =>
        cases b <;> cases hv : v.testBit i.val <;> simp [optCode]
  exact ⟨fun ⟨h0, h1, h2, h3⟩ i => by
      fin_cases i
      · exact (hcoord 0).mp h0
      · exact (hcoord 1).mp h1
      · exact (hcoord 2).mp h2
      · exact (hcoord 3).mp h3,
    fun h => ⟨(hcoord 0).mpr (h 0), (hcoord 1).mpr (h 1), (hcoord 2).mpr (h 2), (hcoord 3).mpr (h 3)⟩⟩

lemma containsWord_iff (w e : ℕ) :
    containsWord w e = true ↔
      ∀ i : Fin 4, ∀ b : Bool, cellOfWord w i = some b → cellOfWord e i = some b := by
  unfold containsWord
  have hr : List.range 4 = [0, 1, 2, 3] := rfl
  rw [hr]
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.or_eq_true,
    beq_iff_eq]
  have hc : ∀ i : Fin 4,
      (digit w i.val = 0 ∨ digit w i.val = digit e i.val) ↔
      (∀ b : Bool, cellOfWord w i = some b → cellOfWord e i = some b) := by
    intro i
    dsimp [cellOfWord]
    have dw : digit w i.val < 3 := by unfold digit; omega
    have de : digit e i.val < 3 := by unfold digit; omega
    interval_cases (digit w i.val) <;> interval_cases (digit e i.val) <;> simp [codeOpt]
  exact ⟨fun ⟨h0, h1, h2, h3⟩ i => by
      fin_cases i
      · exact (hc 0).mp h0
      · exact (hc 1).mp h1
      · exact (hc 2).mp h2
      · exact (hc 3).mp h3,
    fun h => ⟨(hc 0).mpr (h 0), (hc 1).mpr (h 1), (hc 2).mpr (h 2), (hc 3).mpr (h 3)⟩⟩

/-- Every face contains exactly 4 vertices, forming a 4-cycle under `cubeAdjacent`. -/
lemma face_free_coords (f : Face) :
    ∃ i j : Fin 4, i < j ∧ f.val i = none ∧ f.val j = none ∧
      ∀ k : Fin 4, k ≠ i → k ≠ j → ∃ b : Bool, f.val k = some b := by
  obtain ⟨s, hs⟩ : ∃ s : Finset (Fin 4), s = Finset.univ.filter (fun i => f.val i = none) :=
    ⟨_, rfl⟩
  have hcard : s.card = 2 := hs ▸ f.property
  rw [Finset.card_eq_two] at hcard
  rcases hcard with ⟨a, b, hab, rfl⟩
  have hmem : ∀ k : Fin 4, k ∈ ({a, b} : Finset (Fin 4)) ↔ f.val k = none := by
    intro k; rw [hs]; simp
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · refine ⟨a, b, hlt, (hmem a).mp (by simp), (hmem b).mp (by simp), fun k hka hkb => ?_⟩
    cases hfk : f.val k with
    | none => exfalso; have := (hmem k).mpr hfk; simp [hka, hkb] at this
    | some v => exact ⟨v, rfl⟩
  · refine ⟨b, a, hgt, (hmem b).mp (by simp), (hmem a).mp (by simp), fun k hkb hka => ?_⟩
    cases hfk : f.val k with
    | none => exfalso; have := (hmem k).mpr hfk; simp [hka, hkb] at this
    | some v => exact ⟨v, rfl⟩

def mkFaceVtx (f : Face) (i j : Fin 4) (bi bj : Bool) : Vertex :=
  fun k => if k = i then bi else if k = j then bj else (f.val k).getD false

lemma onFace_mkFaceVtx {f : Face} {i j : Fin 4} (hi : f.val i = none) (hj : f.val j = none)
    (bi bj : Bool) : onFace (mkFaceVtx f i j bi bj) f := by
  intro k b hfk
  have hki : k ≠ i := fun h => by rw [h, hi] at hfk; cases hfk
  have hkj : k ≠ j := fun h => by rw [h, hj] at hfk; cases hfk
  simp [mkFaceVtx, hki, hkj, hfk]

lemma eq_mkFaceVtx_of_onFace {f : Face} {i j : Fin 4}
    (hrest : ∀ k : Fin 4, k ≠ i → k ≠ j → ∃ b, f.val k = some b)
    {v : Vertex} (hv : onFace v f) : v = mkFaceVtx f i j (v i) (v j) := by
  funext k
  by_cases hki : k = i
  · subst hki; simp [mkFaceVtx]
  · by_cases hkj : k = j
    · subst hkj; simp [mkFaceVtx, hki]
    · obtain ⟨b, hb⟩ := hrest k hki hkj
      simp [mkFaceVtx, hki, hkj, hb, hv k b hb]

lemma cubeAdjacent_mkFaceVtx {f : Face} {i j : Fin 4} (hij : i ≠ j)
    (bi₁ bj₁ bi₂ bj₂ : Bool) :
    cubeAdjacent (mkFaceVtx f i j bi₁ bj₁) (mkFaceVtx f i j bi₂ bj₂) ↔
      (bi₁ ≠ bi₂ ∧ bj₁ = bj₂) ∨ (bi₁ = bi₂ ∧ bj₁ ≠ bj₂) := by
  unfold cubeAdjacent
  have hsub : (Finset.univ.filter fun k : Fin 4 =>
      mkFaceVtx f i j bi₁ bj₁ k ≠ mkFaceVtx f i j bi₂ bj₂ k) =
      (if bi₁ ≠ bi₂ then {i} else ∅) ∪ (if bj₁ ≠ bj₂ then {j} else ∅) := by
    ext k
    rw [Finset.mem_filter, Finset.mem_union]
    dsimp only [mkFaceVtx]
    by_cases hki : k = i
    · subst hki
      by_cases h1 : bi₁ = bi₂ <;> by_cases h2 : bj₁ = bj₂ <;> simp [h1, h2, hij]
    · by_cases hkj : k = j
      · subst hkj
        by_cases h1 : bi₁ = bi₂ <;> by_cases h2 : bj₁ = bj₂ <;> simp [h1, h2, hki]
      · by_cases h1 : bi₁ = bi₂ <;> by_cases h2 : bj₁ = bj₂ <;> simp [h1, h2, hki, hkj]
  rw [hsub]
  by_cases h1 : bi₁ = bi₂ <;> by_cases h2 : bj₁ = bj₂
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2, Finset.card_pair hij]

/-- Construct the unique 1-cell word spanned by two `cubeAdjacent` vertices `u, w`. -/
def edgeCellOf (u w : Vertex) : Cell :=
  fun i => if u i = w i then some (u i) else none

lemma edgeWordOf_mem {u w : Vertex} (hadj : cubeAdjacent u w) :
    wordOfCell (edgeCellOf u w) ∈ cellsOf 1 := by
  rw [mem_cellsOf_iff]
  refine ⟨wordOfCell_lt _, ?_⟩
  rw [cellOfWord_wordOfCell]
  unfold cubeAdjacent at hadj
  convert hadj using 2
  ext i; simp [edgeCellOf]

lemma containsWord_edgeCellOf {f : Face} {u w : Vertex} :
    containsWord (faceWord f) (wordOfCell (edgeCellOf u w)) = true ↔
      onFace u f ∧ onFace w f := by
  rw [containsWord_iff]
  simp only [faceWord, cellOfWord_wordOfCell, onFace, edgeCellOf]
  constructor
  · intro h
    refine ⟨fun i b hfi => ?_, fun i b hfi => ?_⟩
    · specialize h i b hfi
      split_ifs at h with heq
      exact Option.some.inj h
    · specialize h i b hfi
      split_ifs at h with heq
      exact heq.symm.trans (Option.some.inj h)
  · rintro ⟨hu, hw⟩ i b hfi
    have h1 := hu i b hfi; have h2 := hw i b hfi
    simp [h1, h2]

lemma edge_unique_none {e : ℕ} (he : e ∈ cellsOf 1) :
    ∃ i₀ : Fin 4, cellOfWord e i₀ = none ∧
      ∀ k : Fin 4, k ≠ i₀ → ∃ b : Bool, cellOfWord e k = some b := by
  obtain ⟨_, hcard⟩ := (mem_cellsOf_iff 1 e).mp he
  obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hcard
  have hm : ∀ k : Fin 4, k = i₀ ↔ cellOfWord e k = none := fun k => by
    rw [← Finset.mem_singleton, ← hi₀, Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ k, h⟩⟩
  refine ⟨i₀, (hm i₀).mp rfl, fun k hk => ?_⟩
  cases hc : cellOfWord e k with
  | none => exact False.elim (hk ((hm k).mpr hc))
  | some b => exact ⟨b, rfl⟩

lemma edge_eq_join {e f h : ℕ} (he : e ∈ cellsOf 1) (hf : f ∈ cellsOf 2) (hh : h ∈ cellsOf 2)
    (hne : f ≠ h) (hfe : containsWord f e = true) (hhe : containsWord h e = true) :
    ∀ k : Fin 4, cellOfWord e k = match cellOfWord f k with | some b => some b | none => cellOfWord h k := by
  obtain ⟨hflt, hfc⟩ := (mem_cellsOf_iff 2 f).mp hf
  obtain ⟨hhlt, _⟩ := (mem_cellsOf_iff 2 h).mp hh
  obtain ⟨_, hec⟩ := (mem_cellsOf_iff 1 e).mp he
  have cf := (containsWord_iff _ _).mp hfe
  have ch := (containsWord_iff _ _).mp hhe
  let join : Fin 4 → Option Bool := fun k =>
    match cellOfWord f k with | some b => some b | none => cellOfWord h k
  have hagree : ∀ k : Fin 4, ∀ b : Bool, join k = some b → cellOfWord e k = some b := by
    intro k b hk; dsimp only [join] at hk
    cases hfk : cellOfWord f k with
    | some bf => rw [hfk] at hk; cases hk; exact cf k b hfk
    | none => rw [hfk] at hk; exact ch k b hk
  have hsub : (Finset.univ.filter fun k : Fin 4 => cellOfWord e k = none) ⊆
      (Finset.univ.filter fun k : Fin 4 => join k = none) := by
    intro k hk; rw [Finset.mem_filter] at hk ⊢
    refine ⟨hk.1, ?_⟩
    cases hjk : join k with
    | none => rfl
    | some b => rw [hagree k b hjk] at hk; cases hk.2
  have hstrict : (Finset.univ.filter fun k : Fin 4 => join k = none) ⊂
      (Finset.univ.filter fun k : Fin 4 => cellOfWord f k = none) := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun k hk => ?_, fun heq => hne ?_⟩
    · rw [Finset.mem_filter] at hk ⊢
      refine ⟨hk.1, ?_⟩
      cases hfk : cellOfWord f k with
      | none => rfl
      | some b => dsimp only [join] at hk; rw [hfk] at hk; cases hk.2
    · have hcell : cellOfWord f = cellOfWord h := by
        funext k
        cases hfk : cellOfWord f k with
        | none =>
            have hk : k ∈ Finset.univ.filter (fun j : Fin 4 => join j = none) := by
              rw [heq, Finset.mem_filter]; exact ⟨Finset.mem_univ k, hfk⟩
            rw [Finset.mem_filter] at hk; dsimp only [join] at hk; rw [hfk] at hk; exact hk.2.symm
        | some bf =>
            cases hhk : cellOfWord h k with
            | some bh => exact (cf k bf hfk).symm.trans (ch k bh hhk)
            | none =>
                exfalso
                have hsub2 : (Finset.univ.filter fun j : Fin 4 => cellOfWord f j = none) ⊆
                    (Finset.univ.filter fun j : Fin 4 => cellOfWord h j = none) := by
                  intro j hj
                  have hj' : j ∈ Finset.univ.filter (fun t : Fin 4 => join t = none) := heq ▸ hj
                  rw [Finset.mem_filter] at hj hj' ⊢
                  dsimp only [join] at hj'; rw [hj.2] at hj'; exact ⟨hj.1, hj'.2⟩
                have hss : (Finset.univ.filter fun j : Fin 4 => cellOfWord f j = none) ⊂
                    (Finset.univ.filter fun j : Fin 4 => cellOfWord h j = none) :=
                  Finset.ssubset_iff_subset_ne.mpr ⟨hsub2, fun e2 => by
                    have : k ∈ Finset.univ.filter (fun j : Fin 4 => cellOfWord f j = none) := by
                      rw [e2, Finset.mem_filter]; exact ⟨Finset.mem_univ k, hhk⟩
                    rw [Finset.mem_filter] at this; rw [hfk] at this; cases this.2⟩
                have hc1 := Finset.card_lt_card hss
                obtain ⟨_, hhc⟩ := (mem_cellsOf_iff 2 h).mp hh
                rw [hfc, hhc] at hc1; exact Nat.lt_irrefl 2 hc1
      rw [← wordOfCell_cellOfWord hflt, ← wordOfCell_cellOfWord hhlt, hcell]
  have hlt2 : (Finset.univ.filter fun k : Fin 4 => join k = none).card < 2 :=
    hfc ▸ Finset.card_lt_card hstrict
  have heq_set : (Finset.univ.filter fun k : Fin 4 => cellOfWord e k = none) =
      (Finset.univ.filter fun k : Fin 4 => join k = none) :=
    Finset.eq_of_subset_of_card_le hsub (by
      rw [hec]
      cases hc : (Finset.univ.filter fun k : Fin 4 => join k = none).card with
      | zero =>
          have h1 : 1 ≤ (Finset.univ.filter fun k : Fin 4 => join k = none).card :=
            hec ▸ Finset.card_le_card hsub
          rw [hc] at h1; cases h1
      | succ m =>
          rw [hc] at hlt2
          cases m with
          | zero => exact le_rfl
          | succ m' => omega)
  intro k
  change cellOfWord e k = join k
  cases hjk : join k with
  | some b => exact hagree k b hjk
  | none =>
      have : k ∈ Finset.univ.filter (fun j : Fin 4 => cellOfWord e j = none) := by
        rw [heq_set, Finset.mem_filter]; exact ⟨Finset.mem_univ k, hjk⟩
      exact (Finset.mem_filter.mp this).2

lemma edgeTriple_spec {e : ℕ} (he : e ∈ cellsOf 1) :
    ∃ a b c : ℕ, (cellsOf 2).filter (fun f => containsWord f e) = [a, b, c] ∧
      a ∈ cellsOf 2 ∧ b ∈ cellsOf 2 ∧ c ∈ cellsOf 2 ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  obtain ⟨i₀, hi₀, hsome⟩ := edge_unique_none he
  let mkF : Fin 4 → ℕ := fun j => wordOfCell (fun k => if k = j then none else cellOfWord e k)
  have hmk_mem : ∀ {j : Fin 4}, j ≠ i₀ → mkF j ∈ cellsOf 2 ∧ containsWord (mkF j) e = true := by
    intro j hj
    have hset : (Finset.univ.filter fun k : Fin 4 => (if k = j then none else cellOfWord e k) = none) =
        {j, i₀} := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      by_cases hkj : k = j
      · subst hkj; simp
      · by_cases hki : k = i₀
        · subst hki; simp [hkj, hi₀]
        · obtain ⟨b, hb⟩ := hsome k hki; simp [hkj, hki, hb]
    have hm : mkF j ∈ cellsOf 2 := by
      rw [mem_cellsOf_iff]; refine ⟨wordOfCell_lt _, ?_⟩
      rw [cellOfWord_wordOfCell, hset, Finset.card_pair hj]
    have hc : containsWord (mkF j) e = true := by
      rw [containsWord_iff]; intro k b hk
      rw [cellOfWord_wordOfCell] at hk
      by_cases hkj : k = j
      · simp [hkj] at hk
      · simpa [hkj] using hk
    exact ⟨hm, hc⟩
  have hmk_inj : ∀ {j₁ j₂ : Fin 4}, j₁ ≠ i₀ → j₂ ≠ i₀ → mkF j₁ = mkF j₂ → j₁ = j₂ := by
    intro j₁ j₂ h1 _ heq
    have := congrFun (congrArg cellOfWord heq) j₁
    simp only [mkF, cellOfWord_wordOfCell, ↓reduceIte] at this
    by_cases h12 : j₁ = j₂
    · exact h12
    · obtain ⟨b, hb⟩ := hsome j₁ h1; simp [h12, hb] at this
  have hiff : ∀ f : ℕ, f ∈ (cellsOf 2).filter (fun x => containsWord x e) ↔
      ∃ j : Fin 4, j ≠ i₀ ∧ f = mkF j := by
    intro f; rw [List.mem_filter]
    constructor
    · rintro ⟨hf, hfe⟩
      obtain ⟨hflt, hfc⟩ := (mem_cellsOf_iff 2 f).mp hf
      have cf := (containsWord_iff _ _).mp hfe
      have hne_sub : ({i₀} : Finset (Fin 4)) ⊂
          (Finset.univ.filter fun k : Fin 4 => cellOfWord f k = none) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun k hk => ?_, fun heq => ?_⟩
        · rw [Finset.mem_singleton.mp hk, Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
          cases hfk : cellOfWord f i₀ with
          | none => rfl
          | some b => have := cf i₀ b hfk; rw [hi₀] at this; cases this
        · have := congrArg Finset.card heq; rw [Finset.card_singleton, hfc] at this; cases this
      obtain ⟨j, hjf, hji⟩ := Finset.exists_of_ssubset hne_sub
      rw [Finset.mem_singleton] at hji
      have hset : (Finset.univ.filter fun k : Fin 4 => cellOfWord f k = none) = {j, i₀} :=
        (Finset.eq_of_subset_of_card_le
          (fun k hk => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hk
            rcases hk with rfl | hki
            · exact hjf
            · rw [hki, Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
              cases hfk : cellOfWord f i₀ with
              | none => rfl
              | some b => have := cf i₀ b hfk; rw [hi₀] at this; cases this)
          (by rw [hfc, Finset.card_pair hji])).symm
      refine ⟨j, hji, ?_⟩
      rw [← wordOfCell_cellOfWord hflt]; congr 1; funext k
      by_cases hkj : k = j
      · subst hkj; simp [(Finset.mem_filter.mp hjf).2]
      · simp only [hkj, ↓reduceIte]
        cases hfk : cellOfWord f k with
        | some b => exact (cf k b hfk).symm
        | none =>
            have : k ∈ ({j, i₀} : Finset (Fin 4)) := by
              rw [← hset, Finset.mem_filter]; exact ⟨Finset.mem_univ k, hfk⟩
            simp only [Finset.mem_insert, Finset.mem_singleton, hkj, false_or] at this
            rw [this, hi₀]
    · rintro ⟨j, hj, rfl⟩; exact hmk_mem hj
  set fs := (cellsOf 2).filter (fun f => containsWord f e)
  have hnd : fs.Nodup := (nodup_cellsOf 2).filter _
  have hfs_card : fs.toFinset.card = 3 := by
    have heq : fs.toFinset = (Finset.univ.erase i₀).image mkF := by
      ext f; simp only [List.mem_toFinset, hiff, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun ⟨j, hj, hf⟩ => ⟨j, hj, hf.symm⟩, fun ⟨j, hj, hf⟩ => ⟨j, hj, hf.symm⟩⟩
    rw [heq, Finset.card_image_of_injOn (fun j₁ h1 j₂ h2 =>
      hmk_inj (Finset.mem_erase.mp h1).1 (Finset.mem_erase.mp h2).1),
      Finset.card_erase_of_mem (Finset.mem_univ i₀)]
    rfl
  rw [List.toFinset_card_of_nodup hnd] at hfs_card
  rcases hfl : fs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩
  · rw [hfl] at hfs_card; cases hfs_card
  · rw [hfl] at hfs_card; cases hfs_card
  · rw [hfl] at hfs_card; cases hfs_card
  · rw [hfl] at hnd
    have ma : a ∈ fs := by rw [hfl]; exact List.mem_cons_self
    have mb : b ∈ fs := by rw [hfl]; exact List.mem_cons_of_mem _ List.mem_cons_self
    have mc : c ∈ fs := by rw [hfl]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    exact ⟨a, b, c, rfl, (List.mem_filter.mp ma).1, (List.mem_filter.mp mb).1,
      (List.mem_filter.mp mc).1, hnd.1.1, hnd.1.2, hnd.2.1⟩
  · rw [hfl] at hfs_card; cases hfs_card

lemma sharedCorners_of_edge {e f h : ℕ} (he : e ∈ cellsOf 1)
    (hf : f ∈ (cellsOf 2).filter (fun x => containsWord x e))
    (hh : h ∈ (cellsOf 2).filter (fun x => containsWord x e)) (hne : f ≠ h) :
    ∃ a b : ℕ,
      (List.range 16).filter (fun v => containsCorner f v && containsCorner h v) = [a, b] ∧
      a < 16 ∧ b < 16 ∧ a ≠ b ∧ cubeStep a b = true ∧
      containsCorner f a = true ∧ containsCorner h a = true ∧
      containsCorner f b = true ∧ containsCorner h b = true := by
  obtain ⟨hf2, hfe⟩ := List.mem_filter.mp hf
  obtain ⟨hh2, hhe⟩ := List.mem_filter.mp hh
  have hjoin := edge_eq_join he hf2 hh2 hne hfe hhe
  obtain ⟨i₀, hi₀, hsome⟩ := edge_unique_none he
  let u₀ : Vertex := fun k => if k = i₀ then false else (cellOfWord e k).getD false
  let u₁ : Vertex := fun k => if k = i₀ then true else (cellOfWord e k).getD false
  have hcc_iff : ∀ v : ℕ, v < 16 →
      ((containsCorner f v && containsCorner h v) = true ↔ v = natOfVtx u₀ ∨ v = natOfVtx u₁) := by
    intro v hv
    have hck : ∀ {w : ℕ}, w ∈ cellsOf 2 →
        (containsCorner w v = true ↔ ∀ k b, cellOfWord w k = some b → vtxOfNat v k = b) := by
      intro w hw
      have h1 := containsCorner_iff (faceOfWord w hw) v
      rw [faceWord_faceOfWord] at h1
      exact h1
    rw [Bool.and_eq_true, hck hf2, hck hh2]
    constructor
    · rintro ⟨cf, ch⟩
      have hag : ∀ k : Fin 4, k ≠ i₀ → vtxOfNat v k = (cellOfWord e k).getD false := by
        intro k hk; obtain ⟨b, hb⟩ := hsome k hk; rw [hb, Option.getD_some]
        have hj := (hjoin k).symm.trans hb
        cases hfk : cellOfWord f k with
        | some bf => rw [hfk] at hj; cases hj; exact cf k b hfk
        | none => rw [hfk] at hj; exact ch k b hj
      cases hvi : vtxOfNat v i₀
      · left; rw [← natOfVtx_vtxOfNat hv]; congr 1; funext k
        by_cases hk : k = i₀
        · subst hk; simp [u₀, hvi]
        · simp [u₀, hk, hag k hk]
      · right; rw [← natOfVtx_vtxOfNat hv]; congr 1; funext k
        by_cases hk : k = i₀
        · subst hk; simp [u₁, hvi]
        · simp [u₁, hk, hag k hk]
    · have cf := (containsWord_iff _ _).mp hfe; have ch := (containsWord_iff _ _).mp hhe
      have hok : ∀ u : Vertex, (∀ k, k ≠ i₀ → u k = (cellOfWord e k).getD false) →
          (∀ k b, cellOfWord f k = some b → u k = b) ∧ (∀ k b, cellOfWord h k = some b → u k = b) := by
        intro u hu
        refine ⟨fun k b hk => ?_, fun k b hk => ?_⟩
        · have hek := cf k b hk
          have hki : k ≠ i₀ := fun he => by rw [he, hi₀] at hek; cases hek
          rw [hu k hki, hek]; rfl
        · have hek := ch k b hk
          have hki : k ≠ i₀ := fun he => by rw [he, hi₀] at hek; cases hek
          rw [hu k hki, hek]; rfl
      rintro (rfl | rfl) <;> rw [vtxOfNat_natOfVtx]
      · exact hok u₀ (fun k hk => by simp [u₀, hk])
      · exact hok u₁ (fun k hk => by simp [u₁, hk])
  have hu_adj : cubeAdjacent u₀ u₁ := by
    unfold cubeAdjacent
    have hset : (Finset.univ.filter fun k : Fin 4 => u₀ k ≠ u₁ k) = {i₀} := by
      ext k; by_cases hk : k = i₀ <;> simp [u₀, u₁, hk]
    rw [hset, Finset.card_singleton]
  have hne01 : natOfVtx u₀ ≠ natOfVtx u₁ := fun heq => by
    have := congrFun (show u₀ = u₁ by rw [← vtxOfNat_natOfVtx u₀, ← vtxOfNat_natOfVtx u₁, heq]) i₀
    simp [u₀, u₁] at this
  set vs := (List.range 16).filter (fun v => containsCorner f v && containsCorner h v)
  have hnd : vs.Nodup := List.nodup_range.filter _
  have hmem_vs : ∀ v : ℕ, v ∈ vs ↔ v = natOfVtx u₀ ∨ v = natOfVtx u₁ := fun v => by
    simp only [vs, List.mem_filter, List.mem_range]
    exact ⟨fun ⟨hv, hc⟩ => (hcc_iff v hv).mp hc,
           fun h => by
             have hv : v < 16 := by rcases h with rfl | rfl <;> exact natOfVtx_lt _
             exact ⟨hv, (hcc_iff v hv).mpr h⟩⟩
  have hlen : vs.length = 2 := by
    rw [← List.toFinset_card_of_nodup hnd]
    have : vs.toFinset = {natOfVtx u₀, natOfVtx u₁} := by
      ext v; simp [List.mem_toFinset, hmem_vs]
    rw [this, Finset.card_pair hne01]
  rcases hvl : vs with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
  · rw [hvl] at hlen; cases hlen
  · rw [hvl] at hlen; cases hlen
  · rw [hvl] at hnd
    have ma : a ∈ vs := by rw [hvl]; exact List.mem_cons_self
    have mb : b ∈ vs := by rw [hvl]; exact List.mem_cons_of_mem _ List.mem_cons_self
    have hab : a ≠ b := (List.nodup_cons.mp hnd).1 ∘ fun h => List.mem_singleton.mpr h
    obtain ⟨ha16, hac⟩ := List.mem_filter.mp ma
    obtain ⟨hb16, hbc⟩ := List.mem_filter.mp mb
    rw [List.mem_range] at ha16 hb16
    rw [Bool.and_eq_true] at hac hbc
    have hstep : cubeStep a b = true := by
      rw [cubeStep_iff]
      rcases (hmem_vs a).mp ma with rfl | rfl <;> rcases (hmem_vs b).mp mb with rfl | rfl
      · exact absurd rfl hab
      · simp only [vtxOfNat_natOfVtx]; exact hu_adj
      · simp only [vtxOfNat_natOfVtx]; exact cubeAdjacent_symm hu_adj
      · exact absurd rfl hab
    exact ⟨a, b, rfl, ha16, hb16, hab, hstep, hac.1, hac.2, hbc.1, hbc.2⟩
  · rw [hvl] at hlen; cases hlen

lemma unique_edge_of_shared {f h : Face} (hne : f ≠ h) {e₁ e₂ : ℕ}
    (he₁ : e₁ ∈ cellsOf 1) (he₂ : e₂ ∈ cellsOf 1)
    (hf₁ : containsWord (faceWord f) e₁ = true) (hh₁ : containsWord (faceWord h) e₁ = true)
    (hf₂ : containsWord (faceWord f) e₂ = true) (hh₂ : containsWord (faceWord h) e₂ = true) :
    e₁ = e₂ := by
  have hwne : faceWord f ≠ faceWord h := fun he => hne (faceWord_injective he)
  have j1 := edge_eq_join he₁ (faceWord_mem f) (faceWord_mem h) hwne hf₁ hh₁
  have j2 := edge_eq_join he₂ (faceWord_mem f) (faceWord_mem h) hwne hf₂ hh₂
  have hcell : cellOfWord e₁ = cellOfWord e₂ := funext fun k => (j1 k).trans (j2 k).symm
  rw [← wordOfCell_cellOfWord ((mem_cellsOf_iff 1 e₁).mp he₁).1,
      ← wordOfCell_cellOfWord ((mem_cellsOf_iff 1 e₂).mp he₂).1, hcell]

lemma shared_symm {f h : Face} {v w : Vertex} (hs : shared f h v w) :
    shared h f v w :=
  ⟨hs.1, hs.2.2.2.1, hs.2.2.2.2, hs.2.1, hs.2.2.1⟩

lemma shared_corners_eq {f h : Face} (hne : f ≠ h) {u w : Vertex} (hs : shared f h u w) :
    ∃ a b : ℕ,
      (List.range 16).filter (fun v =>
        containsCorner (faceWord f) v && containsCorner (faceWord h) v) = [a, b] ∧
      a < 16 ∧ b < 16 ∧ a ≠ b ∧
      ((a = natOfVtx u ∧ b = natOfVtx w) ∨ (a = natOfVtx w ∧ b = natOfVtx u)) := by
  let e := wordOfCell (edgeCellOf u w)
  have he : e ∈ cellsOf 1 := edgeWordOf_mem hs.1
  have hfe : containsWord (faceWord f) e = true :=
    containsWord_edgeCellOf.mpr ⟨hs.2.1, hs.2.2.1⟩
  have hhe : containsWord (faceWord h) e = true :=
    containsWord_edgeCellOf.mpr ⟨hs.2.2.2.1, hs.2.2.2.2⟩
  obtain ⟨a, b, hlist, ha, hb, hab, _, _, _, _, _⟩ :=
    sharedCorners_of_edge he
      (List.mem_filter.mpr ⟨faceWord_mem f, hfe⟩)
      (List.mem_filter.mpr ⟨faceWord_mem h, hhe⟩)
      (fun heq => hne (faceWord_injective heq))
  have hmu : natOfVtx u ∈ [a, b] := by
    rw [← hlist, List.mem_filter, List.mem_range, Bool.and_eq_true]
    refine ⟨natOfVtx_lt u, ?_, ?_⟩
    · rw [containsCorner_iff, vtxOfNat_natOfVtx]; exact hs.2.1
    · rw [containsCorner_iff, vtxOfNat_natOfVtx]; exact hs.2.2.2.1
  have hmw : natOfVtx w ∈ [a, b] := by
    rw [← hlist, List.mem_filter, List.mem_range, Bool.and_eq_true]
    refine ⟨natOfVtx_lt w, ?_, ?_⟩
    · rw [containsCorner_iff, vtxOfNat_natOfVtx]; exact hs.2.2.1
    · rw [containsCorner_iff, vtxOfNat_natOfVtx]; exact hs.2.2.2.2
  have huw : natOfVtx u ≠ natOfVtx w := fun heq =>
    cubeAdjacent_irrefl u (by
      have : u = w := by rw [← vtxOfNat_natOfVtx u, ← vtxOfNat_natOfVtx w, heq]
      exact this ▸ hs.1)
  refine ⟨a, b, hlist, ha, hb, hab, ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmu hmw
  rcases hmu with rfl | rfl <;> rcases hmw with h1 | h1
  · exact absurd h1.symm huw
  · exact Or.inl ⟨rfl, h1.symm⟩
  · exact Or.inr ⟨h1.symm, rfl⟩
  · exact absurd h1.symm huw

/-! ### Section 2: Unit squares in `ℤ × ℤ`, automatic `allowed`, and `attach` rigidity -/

def twiceC (p : Point) : Point := (2 * p.1 + 1, 2 * p.2 + 1)

def origOf (tc : Point) : Point := ((tc.1 - 1) / 2, (tc.2 - 1) / 2)

lemma origOf_twiceC (p : Point) : origOf (twiceC p) = p := by
  ext <;> dsimp [origOf, twiceC] <;> omega

lemma twiceC_injective : Function.Injective twiceC := by
  intro p q h
  have := congrArg origOf h
  rwa [origOf_twiceC, origOf_twiceC] at this

lemma abs_add_abs_eq_one (a b : ℤ) :
    |a| + |b| = 1 ↔ (a = 1 ∧ b = 0) ∨ (a = -1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = -1) := by
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · rw [abs_of_nonneg ha, abs_of_nonneg hb]; omega
  · rw [abs_of_nonneg ha, abs_of_nonpos hb]; omega
  · rw [abs_of_nonpos ha, abs_of_nonneg hb]; omega
  · rw [abs_of_nonpos ha, abs_of_nonpos hb]; omega

lemma neighbors_iff (p q : Point) :
    neighbors p q ↔
      (q.1 = p.1 + 1 ∧ q.2 = p.2) ∨ (q.1 = p.1 - 1 ∧ q.2 = p.2) ∨
      (q.1 = p.1 ∧ q.2 = p.2 + 1) ∨ (q.1 = p.1 ∧ q.2 = p.2 - 1) := by
  unfold neighbors; rw [abs_add_abs_eq_one]; omega

lemma neighbors_symm {p q : Point} (h : neighbors p q) : neighbors q p := by
  unfold neighbors at h ⊢
  rwa [← neg_sub p.1 q.1, abs_neg, ← neg_sub p.2 q.2, abs_neg]

lemma neighbors_add_right (p q o : Point) : neighbors (p + o) (q + o) ↔ neighbors p q := by
  unfold neighbors
  simp only [Prod.fst_add, Prod.snd_add, add_sub_add_right_eq_sub]

lemma neighbors_sub_right (p q o : Point) : neighbors (p - o) (q - o) ↔ neighbors p q := by
  unfold neighbors
  simp only [Prod.fst_sub, Prod.snd_sub, sub_sub_sub_cancel_right]

lemma neighbors_irrefl (p : Point) : ¬ neighbors p p := by
  simp [neighbors]

lemma bit01_add_eq {a b p : ℤ} (ha : a = p ∨ a = p + 1) (hb : b = p ∨ b = p + 1) (h : b = a + 1) :
    a = p ∧ b = p + 1 := by
  rcases ha with rfl | rfl
  · exact ⟨rfl, h⟩
  · rcases hb with hb | hb <;> omega

lemma square_edge_dir {p u v : Point}
    (hu : u ∈ square p) (hv : v ∈ square p) (huv : neighbors u v) :
    let d : Point := u + v - twiceC p
    (d = (-1, 0) ∧ u.1 = p.1 ∧ v.1 = p.1 ∧
      ((u.2 = p.2 ∧ v.2 = p.2 + 1) ∨ (u.2 = p.2 + 1 ∧ v.2 = p.2))) ∨
    (d = (1, 0) ∧ u.1 = p.1 + 1 ∧ v.1 = p.1 + 1 ∧
      ((u.2 = p.2 ∧ v.2 = p.2 + 1) ∨ (u.2 = p.2 + 1 ∧ v.2 = p.2))) ∨
    (d = (0, -1) ∧ u.2 = p.2 ∧ v.2 = p.2 ∧
      ((u.1 = p.1 ∧ v.1 = p.1 + 1) ∨ (u.1 = p.1 + 1 ∧ v.1 = p.1))) ∨
    (d = (0, 1) ∧ u.2 = p.2 + 1 ∧ v.2 = p.2 + 1 ∧
      ((u.1 = p.1 ∧ v.1 = p.1 + 1) ∨ (u.1 = p.1 + 1 ∧ v.1 = p.1))) := by
  rcases hu with ⟨ux, uy⟩; rcases hv with ⟨vx, vy⟩
  have mkD : ∀ {dx dy : ℤ}, u.1 + v.1 - (2 * p.1 + 1) = dx → u.2 + v.2 - (2 * p.2 + 1) = dy →
      u + v - twiceC p = (dx, dy) := fun e1 e2 => Prod.ext e1 e2
  rcases (neighbors_iff u v).mp huv with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨ax, bx⟩ := bit01_add_eq ux vx h1
    rcases uy with ay | ay
    · exact Or.inr (Or.inr (Or.inl ⟨mkD (by omega) (by omega), ay, h2.trans ay, Or.inl ⟨ax, bx⟩⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨mkD (by omega) (by omega), ay, h2.trans ay, Or.inl ⟨ax, bx⟩⟩))
  · obtain ⟨bx, ax⟩ := bit01_add_eq vx ux (by omega)
    rcases uy with ay | ay
    · exact Or.inr (Or.inr (Or.inl ⟨mkD (by omega) (by omega), ay, h2.trans ay, Or.inr ⟨ax, bx⟩⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨mkD (by omega) (by omega), ay, h2.trans ay, Or.inr ⟨ax, bx⟩⟩))
  · obtain ⟨ay, by_⟩ := bit01_add_eq uy vy h2
    rcases ux with ax | ax
    · exact Or.inl ⟨mkD (by omega) (by omega), ax, h1.trans ax, Or.inl ⟨ay, by_⟩⟩
    · exact Or.inr (Or.inl ⟨mkD (by omega) (by omega), ax, h1.trans ax, Or.inl ⟨ay, by_⟩⟩)
  · obtain ⟨by_, ay⟩ := bit01_add_eq vy uy (by omega)
    rcases ux with ax | ax
    · exact Or.inl ⟨mkD (by omega) (by omega), ax, h1.trans ax, Or.inr ⟨ay, by_⟩⟩
    · exact Or.inr (Or.inl ⟨mkD (by omega) (by omega), ax, h1.trans ax, Or.inr ⟨ay, by_⟩⟩)

lemma square_set_eq (p : Point) :
    square p = {(p.1, p.2), (p.1, p.2 + 1), (p.1 + 1, p.2), (p.1 + 1, p.2 + 1)} := by
  ext ⟨x, y⟩
  change ((x = p.1 ∨ x = p.1 + 1) ∧ (y = p.2 ∨ y = p.2 + 1)) ↔ _
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨rfl | rfl, rfl | rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨Or.inl rfl, Or.inl rfl⟩
    · exact ⟨Or.inl rfl, Or.inr rfl⟩
    · exact ⟨Or.inr rfl, Or.inl rfl⟩
    · exact ⟨Or.inr rfl, Or.inr rfl⟩

lemma neighbors_unit_right (a : Point) {d : Point}
    (hd : d = (-1, 0) ∨ d = (1, 0) ∨ d = (0, -1) ∨ d = (0, 1)) :
    neighbors a (a + d) := by
  unfold neighbors
  rcases hd with rfl | rfl | rfl | rfl <;>
    simp only [Prod.fst_add, Prod.snd_add, add_zero, sub_self, abs_zero, zero_add, add_zero,
      sub_add_cancel_left] <;> rfl

lemma not_neighbors_diag (a : Point) {d e : Point}
    (hd : d = (-1, 0) ∨ d = (1, 0)) (he : e = (0, -1) ∨ e = (0, 1)) :
    ¬ neighbors a (a + d + e) := by
  unfold neighbors
  rcases hd with rfl | rfl <;> rcases he with rfl | rfl <;>
    (simp only [Prod.fst_add, Prod.snd_add, add_zero]
     have h1 : a.1 - (a.1 + -1) = 1 := by omega
     have h1' : a.1 - (a.1 + 1) = -1 := by omega
     have h2 : a.2 - (a.2 + -1) = 1 := by omega
     have h2' : a.2 - (a.2 + 1) = -1 := by omega
     try rw [h1]
     try rw [h1']
     try rw [h2]
     try rw [h2']
     intro hc; cases hc)

/-- Constructive consequence of `square_shared_edge`: reflecting `p₁` across edge `{u, v}` produces
a valid neighboring unit square. -/
lemma square_reflect {p₁ u v : Point}
    (hu₁ : u ∈ square p₁) (hv₁ : v ∈ square p₁) (huv : neighbors u v) :
    let d : Point := u + v - twiceC p₁
    let p₂ : Point := (p₁.1 + d.1, p₁.2 + d.2)
    twiceC p₂ = twiceC p₁ + d + d ∧
      neighbors p₁ p₂ ∧
      u ∈ square p₂ ∧ v ∈ square p₂ ∧ u + d ∈ square p₂ ∧ v + d ∈ square p₂ ∧
      neighbors u (u + d) ∧ neighbors v (v + d) ∧ neighbors (u + d) (v + d) ∧
      ¬ neighbors u (v + d) ∧ ¬ neighbors v (u + d) ∧
      u ≠ v ∧ u ≠ u + d ∧ u ≠ v + d ∧ v ≠ u + d ∧ v ≠ v + d ∧ u + d ≠ v + d ∧
      square p₂ = {u, v, u + d, v + d} := by
  have hdir := square_edge_dir hu₁ hv₁ huv
  dsimp only at hdir ⊢
  set d : Point := u + v - twiceC p₁
  have htc : twiceC (p₁.1 + d.1, p₁.2 + d.2) = twiceC p₁ + d + d :=
    Prod.ext (by show 2 * (p₁.1 + d.1) + 1 = 2 * p₁.1 + 1 + d.1 + d.1; omega)
             (by show 2 * (p₁.2 + d.2) + 1 = 2 * p₁.2 + 1 + d.2 + d.2; omega)
  have hd4 : d = (-1, 0) ∨ d = (1, 0) ∨ d = (0, -1) ∨ d = (0, 1) := by
    rcases hdir with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  have hp2 : (p₁.1 + d.1, p₁.2 + d.2) = p₁ + d := rfl
  have hnu := neighbors_unit_right u hd4
  have hnv := neighbors_unit_right v hd4
  have hnuv : neighbors (u + d) (v + d) := (neighbors_add_right u v d).mpr huv
  have ne_of_nb : ∀ {a b : Point}, neighbors a b → a ≠ b :=
    fun h he => neighbors_irrefl _ (he ▸ h)
  have hset_all :
      u ∈ square (p₁ + d) ∧ v ∈ square (p₁ + d) ∧
      u + d ∈ square (p₁ + d) ∧ v + d ∈ square (p₁ + d) ∧
      ¬ neighbors u (v + d) ∧ ¬ neighbors v (u + d) ∧
      u ≠ v + d ∧ v ≠ u + d ∧
      square (p₁ + d) = {u, v, u + d, v + d} := by
    have h4 : ∀ {a b c e : Point} {s : Set Point},
        s = {a, b, c, e} → a ∈ s ∧ b ∈ s ∧ c ∈ s ∧ e ∈ s := by
      rintro a b c e _ rfl
      exact ⟨by simp, by simp, by simp, by simp⟩
    have perm1 : ∀ a b c e : Point, ({c, e, a, b} : Set Point) = {a, b, c, e} := fun a b c e => by
      ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨fun h => by rcases h with h|h|h|h; exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inr (Or.inr h)); exact Or.inl h; exact Or.inr (Or.inl h),
             fun h => by rcases h with h|h|h|h; exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inr (Or.inr h)); exact Or.inl h; exact Or.inr (Or.inl h)⟩
    have perm2 : ∀ a b c e : Point, ({b, a, e, c} : Set Point) = {a, b, c, e} := fun a b c e => by
      ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨fun h => by rcases h with h|h|h|h; exact Or.inr (Or.inl h); exact Or.inl h; exact Or.inr (Or.inr (Or.inr h)); exact Or.inr (Or.inr (Or.inl h)),
             fun h => by rcases h with h|h|h|h; exact Or.inr (Or.inl h); exact Or.inl h; exact Or.inr (Or.inr (Or.inr h)); exact Or.inr (Or.inr (Or.inl h))⟩
    have perm3 : ∀ a b c e : Point, ({a, c, b, e} : Set Point) = {a, b, c, e} := fun a b c e => by
      ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨fun h => by rcases h with h|h|h|h; exact Or.inl h; exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inr h)),
             fun h => by rcases h with h|h|h|h; exact Or.inl h; exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inr h))⟩
    have diag_ok : ∀ (a : Point) (dx dy : Point),
        (dx = (-1, 0) ∨ dx = (1, 0)) → (dy = (0, -1) ∨ dy = (0, 1)) →
        ¬ neighbors a (a + dx + dy) ∧ a ≠ a + dx + dy := by
      intro a dx dy hdx hdy
      refine ⟨not_neighbors_diag a hdx hdy, fun h => ?_⟩
      have := congrArg Prod.fst h
      rcases hdx with rfl | rfl <;> rcases hdy with rfl | rfl <;> (dsimp at this; omega)
    have finish : ∀ (hsq : square (p₁ + d) = {u, v, u + d, v + d})
        (hn1 : ¬ neighbors u (v + d) ∧ u ≠ v + d) (hn2 : ¬ neighbors v (u + d) ∧ v ≠ u + d),
        u ∈ square (p₁ + d) ∧ v ∈ square (p₁ + d) ∧
        u + d ∈ square (p₁ + d) ∧ v + d ∈ square (p₁ + d) ∧
        ¬ neighbors u (v + d) ∧ ¬ neighbors v (u + d) ∧
        u ≠ v + d ∧ v ≠ u + d ∧ square (p₁ + d) = {u, v, u + d, v + d} := fun hsq hn1 hn2 =>
      let ⟨m1, m2, m3, m4⟩ := h4 hsq
      ⟨m1, m2, m3, m4, hn1.1, hn2.1, hn1.2, hn2.2, hsq⟩
    have eq_pt : ∀ {q : Point} {x y : ℤ}, q.1 = x → q.2 = y → q = (x, y) :=
      fun hx hy => Prod.ext hx hy
    have hV : ∀ (hd : d = (-1, 0) ∨ d = (1, 0)) (x : ℤ)
        (hux : u.1 = x) (hvx : v.1 = x)
        (hy : (u.2 = p₁.2 ∧ v.2 = p₁.2 + 1) ∨ (u.2 = p₁.2 + 1 ∧ v.2 = p₁.2)),
        ¬ neighbors u (v + d) ∧ u ≠ v + d ∧ ¬ neighbors v (u + d) ∧ v ≠ u + d := by
      intro hd x hux hvx hy
      rcases hy with ⟨uy, vy⟩ | ⟨uy, vy⟩
      · have ev : v + d = u + d + (0, 1) := Prod.ext (by dsimp; omega) (by dsimp; omega)
        have eu : u + d = v + d + (0, -1) := Prod.ext (by dsimp; omega) (by dsimp; omega)
        have d1 := diag_ok u d (0, 1) hd (Or.inr rfl)
        have d2 := diag_ok v d (0, -1) hd (Or.inl rfl)
        rw [← ev] at d1; rw [← eu] at d2; exact ⟨d1.1, d1.2, d2.1, d2.2⟩
      · have ev : v + d = u + d + (0, -1) := Prod.ext (by dsimp; omega) (by dsimp; omega)
        have eu : u + d = v + d + (0, 1) := Prod.ext (by dsimp; omega) (by dsimp; omega)
        have d1 := diag_ok u d (0, -1) hd (Or.inl rfl)
        have d2 := diag_ok v d (0, 1) hd (Or.inr rfl)
        rw [← ev] at d1; rw [← eu] at d2; exact ⟨d1.1, d1.2, d2.1, d2.2⟩
    have hH : ∀ (hd : d = (0, -1) ∨ d = (0, 1)) (y : ℤ)
        (huy : u.2 = y) (hvy : v.2 = y)
        (hx : (u.1 = p₁.1 ∧ v.1 = p₁.1 + 1) ∨ (u.1 = p₁.1 + 1 ∧ v.1 = p₁.1)),
        ¬ neighbors u (v + d) ∧ u ≠ v + d ∧ ¬ neighbors v (u + d) ∧ v ≠ u + d := by
      intro hd y huy hvy hx
      rcases hx with ⟨ux, vx⟩ | ⟨ux, vx⟩
      · have ev : v + d = u + (1, 0) + d := Prod.ext (by dsimp; omega) (by dsimp; omega)
        have eu : u + d = v + (-1, 0) + d := Prod.ext (by dsimp; omega) (by dsimp; omega)
        have d1 := diag_ok u (1, 0) d (Or.inr rfl) hd
        have d2 := diag_ok v (-1, 0) d (Or.inl rfl) hd
        rw [← ev] at d1; rw [← eu] at d2; exact ⟨d1.1, d1.2, d2.1, d2.2⟩
      · have ev : v + d = u + (-1, 0) + d := Prod.ext (by dsimp; omega) (by dsimp; omega)
        have eu : u + d = v + (1, 0) + d := Prod.ext (by dsimp; omega) (by dsimp; omega)
        have d1 := diag_ok u (-1, 0) d (Or.inl rfl) hd
        have d2 := diag_ok v (1, 0) d (Or.inr rfl) hd
        rw [← ev] at d1; rw [← eu] at d2; exact ⟨d1.1, d1.2, d2.1, d2.2⟩
    have add0R : ∀ (x y dx : ℤ), (x, y) + (dx, (0 : ℤ)) = (x + dx, y) :=
      fun x y dx => Prod.ext rfl (add_zero y)
    have add0L : ∀ (x y dy : ℤ), (x, y) + ((0 : ℤ), dy) = (x, y + dy) :=
      fun x y dy => Prod.ext (add_zero x) rfl
    rcases hdir with ⟨hd, ux, vx, hy⟩ | ⟨hd, ux, vx, hy⟩ | ⟨hd, uy, vy, hx⟩ | ⟨hd, uy, vy, hx⟩
    · obtain ⟨n1, e1, n2, e2⟩ := hV (Or.inl hd) p₁.1 ux vx hy
      refine finish ?_ ⟨n1, e1⟩ ⟨n2, e2⟩
      rw [square_set_eq (p₁ + d), hd]
      have s1 : (p₁ + (-1, 0)).1 + 1 = p₁.1 := by show p₁.1 + -1 + 1 = p₁.1; omega
      have s2 : (p₁ + (-1, 0)).2 = p₁.2 := add_zero p₁.2
      have s0 : (p₁ + (-1, 0)).1 = p₁.1 + -1 := rfl
      rw [s1, s2, s0]
      rcases hy with ⟨uy, vy⟩ | ⟨uy, vy⟩
      · rw [eq_pt ux uy, eq_pt vx vy, add0R, add0R]; exact (perm1 _ _ _ _).symm
      · rw [eq_pt ux uy, eq_pt vx vy, add0R, add0R]; exact ((perm1 _ _ _ _).trans (perm2 _ _ _ _)).symm
    · obtain ⟨n1, e1, n2, e2⟩ := hV (Or.inr hd) (p₁.1 + 1) ux vx hy
      refine finish ?_ ⟨n1, e1⟩ ⟨n2, e2⟩
      rw [square_set_eq (p₁ + d), hd]
      have s0 : (p₁ + (1, 0)).1 = p₁.1 + 1 := rfl
      have s2 : (p₁ + (1, 0)).2 = p₁.2 := add_zero p₁.2
      rw [s0, s2]
      rcases hy with ⟨uy, vy⟩ | ⟨uy, vy⟩
      · rw [eq_pt ux uy, eq_pt vx vy, add0R, add0R]
      · rw [eq_pt ux uy, eq_pt vx vy, add0R, add0R]; exact (perm2 _ _ _ _).symm
    · obtain ⟨n1, e1, n2, e2⟩ := hH (Or.inl hd) p₁.2 uy vy hx
      refine finish ?_ ⟨n1, e1⟩ ⟨n2, e2⟩
      rw [square_set_eq (p₁ + d), hd]
      have s0 : (p₁ + (0, -1)).1 = p₁.1 := add_zero p₁.1
      have s1 : (p₁ + (0, -1)).2 + 1 = p₁.2 := by show p₁.2 + -1 + 1 = p₁.2; omega
      have s2 : (p₁ + (0, -1)).2 = p₁.2 + -1 := rfl
      rw [s0, s1, s2]
      rcases hx with ⟨ux, vx⟩ | ⟨ux, vx⟩
      · rw [eq_pt ux uy, eq_pt vx vy, add0L, add0L]; exact (perm3 _ _ _ _).trans (perm1 _ _ _ _).symm
      · rw [eq_pt ux uy, eq_pt vx vy, add0L, add0L]
        exact (perm3 _ _ _ _).trans ((perm1 _ _ _ _).symm.trans (perm2 _ _ _ _).symm)
    · obtain ⟨n1, e1, n2, e2⟩ := hH (Or.inr hd) (p₁.2 + 1) uy vy hx
      refine finish ?_ ⟨n1, e1⟩ ⟨n2, e2⟩
      rw [square_set_eq (p₁ + d), hd]
      have s0 : (p₁ + (0, 1)).1 = p₁.1 := add_zero p₁.1
      have s2 : (p₁ + (0, 1)).2 = p₁.2 + 1 := rfl
      rw [s0, s2]
      rcases hx with ⟨ux, vx⟩ | ⟨ux, vx⟩
      · rw [eq_pt ux uy, eq_pt vx vy, add0L, add0L]; exact perm3 _ _ _ _
      · rw [eq_pt ux uy, eq_pt vx vy, add0L, add0L]; exact (perm3 _ _ _ _).trans (perm2 _ _ _ _).symm
  rw [hp2] at htc ⊢
  exact ⟨htc, neighbors_unit_right p₁ hd4, hset_all.1, hset_all.2.1, hset_all.2.2.1,
    hset_all.2.2.2.1, hnu, hnv, hnuv, hset_all.2.2.2.2.1, hset_all.2.2.2.2.2.1,
    ne_of_nb huv, ne_of_nb hnu, hset_all.2.2.2.2.2.2.1, hset_all.2.2.2.2.2.2.2.1,
    ne_of_nb hnv, ne_of_nb hnuv, hset_all.2.2.2.2.2.2.2.2⟩

/-- Two distinct unit squares sharing an edge `{u, v}` determine the second square uniquely. -/
lemma square_shared_edge {p₁ p₂ u v : Point}
    (hu₁ : u ∈ square p₁) (hv₁ : v ∈ square p₁)
    (hu₂ : u ∈ square p₂) (hv₂ : v ∈ square p₂)
    (huv : neighbors u v) (hne : p₁ ≠ p₂) :
    let d : Point := u + v - twiceC p₁
    twiceC p₂ = twiceC p₁ + d + d ∧
      neighbors p₁ p₂ ∧
      u + d ∈ square p₂ ∧ v + d ∈ square p₂ ∧
      neighbors u (u + d) ∧ neighbors v (v + d) ∧
      ¬ neighbors u (v + d) ∧ ¬ neighbors v (u + d) ∧
      square p₂ = {u, v, u + d, v + d} := by
  have hp2_eq : p₂ = p₁ + (u + v - twiceC p₁) := by
    have same_bit : ∀ {a p q : ℤ}, (a = p ∨ a = p + 1) → (a = q ∨ a = q + 1) →
        ((a = p ∧ (q = p ∨ q = p - 1)) ∨ (a = p + 1 ∧ (q = p ∨ q = p + 1))) := by
      rintro a p q (rfl | rfl) (h | h)
      · exact Or.inl ⟨rfl, Or.inl h.symm⟩
      · exact Or.inl ⟨rfl, Or.inr (by omega)⟩
      · exact Or.inr ⟨rfl, Or.inr h.symm⟩
      · exact Or.inr ⟨rfl, Or.inl (by omega)⟩
    have two_bits : ∀ {a b p q : ℤ}, ((a = p ∧ b = p + 1) ∨ (a = p + 1 ∧ b = p)) →
        (a = q ∨ a = q + 1) → (b = q ∨ b = q + 1) → q = p := by
      rintro a b p q (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (h1 | h1) (h2 | h2) <;> omega
    rcases square_edge_dir hu₁ hv₁ huv with
      ⟨hd, ux, vx, hy⟩ | ⟨hd, ux, vx, hy⟩ | ⟨hd, uy, vy, hx⟩ | ⟨hd, uy, vy, hx⟩
    · have ey : p₂.2 = p₁.2 := two_bits hy hu₂.2 hv₂.2
      rw [hd]; rcases hu₂.1 with h | h
      · exact False.elim (hne (Prod.ext (h.symm.trans ux).symm ey.symm))
      · exact Prod.ext (by show p₂.1 = p₁.1 + -1; omega) (by show p₂.2 = p₁.2 + 0; omega)
    · have ey : p₂.2 = p₁.2 := two_bits hy hu₂.2 hv₂.2
      rw [hd]; rcases hu₂.1 with h | h
      · exact Prod.ext (by show p₂.1 = p₁.1 + 1; omega) (by show p₂.2 = p₁.2 + 0; omega)
      · exact False.elim (hne (Prod.ext (by omega) ey.symm))
    · have ex : p₂.1 = p₁.1 := two_bits hx hu₂.1 hv₂.1
      rw [hd]; rcases hu₂.2 with h | h
      · exact False.elim (hne (Prod.ext ex.symm (h.symm.trans uy).symm))
      · exact Prod.ext (by show p₂.1 = p₁.1 + 0; omega) (by show p₂.2 = p₁.2 + -1; omega)
    · have ex : p₂.1 = p₁.1 := two_bits hx hu₂.1 hv₂.1
      rw [hd]; rcases hu₂.2 with h | h
      · exact Prod.ext (by show p₂.1 = p₁.1 + 0; omega) (by show p₂.2 = p₁.2 + 1; omega)
      · exact False.elim (hne (Prod.ext ex.symm (by omega)))
  have hr := square_reflect hu₁ hv₁ huv
  dsimp only at hr ⊢
  rw [hp2_eq]
  exact ⟨hr.1, hr.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2.1, hr.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.1,
    hr.2.2.2.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.2.2.2.1,
    hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-- Every realized spanning tree is automatically `allowed`: no original tesseract edge can be
used by two distinct hinges without two distinct faces occupying the same grid square! -/
lemma realizesWith_allowed {g : SimpleGraph Face} {bonds : Bonds}
    (hr : realizesWith g bonds) : allowed g := by
  rcases hr with ⟨pos, corner, htree, hinj, hbij, hadj_c, hhinge, _⟩
  refine ⟨htree, ?_, ?_⟩
  · intro f h hfh
    obtain ⟨_, v, w, hvw, hvf, hvh, hwf, hwh, _, _⟩ := hhinge f h hfh
    exact ⟨v, w, hvw, hvf, hwf, hvh, hwh⟩
  · intro f h a b v w hfh hab hsfh hsab
    have hne_fh : f ≠ h := g.ne_of_adj hfh
    have hne_ab : a ≠ b := g.ne_of_adj hab
    -- All four of `f, h, a, b` lie in the 3-element `edgeTriple` of `edgeCellOf v w`!
    let e := wordOfCell (edgeCellOf v w)
    have he : e ∈ cellsOf 1 := edgeWordOf_mem hsfh.1
    obtain ⟨x, y, z, htr, _, _, _, _, _, _⟩ := edgeTriple_spec he
    have mem3 : ∀ q : Face, onFace v q → onFace w q → faceWord q ∈ [x, y, z] := by
      intro q hvq hwq
      rw [← htr, List.mem_filter]
      exact ⟨faceWord_mem q, containsWord_edgeCellOf.mpr ⟨hvq, hwq⟩⟩
    have mf := mem3 f hsfh.2.1 hsfh.2.2.1
    have mh := mem3 h hsfh.2.2.2.1 hsfh.2.2.2.2
    have ma := mem3 a hsab.2.1 hsab.2.2.1
    have mb := mem3 b hsab.2.2.2.1 hsab.2.2.2.2
    -- If two hinges `{p, q₁}` and `{p, q₂}` share `{v, w}` and are both in `g`, then `q₁ = q₂`!
    have same_nb : ∀ {p q₁ q₂ : Face}, g.Adj p q₁ → g.Adj p q₂ →
        shared p q₁ v w → shared p q₂ v w → q₁ = q₂ := by
      intro p q₁ q₂ hp1 hp2 hs1 hs2
      have hshare : ∀ {q : Face}, g.Adj p q → shared p q v w →
          corner p v = corner q v ∧ corner p w = corner q w := by
        intro q hpq hspq
        obtain ⟨_, v', w', hvw', hv'p, hv'q, hw'p, hw'q, hcv', hcw'⟩ := hhinge p q hpq
        have hs' : shared p q v' w' := ⟨hvw', hv'p, hw'p, hv'q, hw'q⟩
        have hpne : p ≠ q := g.ne_of_adj hpq
        obtain ⟨c₁, c₂, hl1, _, _, _, hpair1⟩ := shared_corners_eq hpne hspq
        obtain ⟨c₁', c₂', hl2, _, _, _, hpair2⟩ := shared_corners_eq hpne hs'
        have hcc : c₁ = c₁' ∧ c₂ = c₂' := by
          have := hl1.symm.trans hl2; simp at this; exact this
        rcases hcc with ⟨rfl, rfl⟩
        have heq_v : ∀ {s t : Vertex}, natOfVtx s = natOfVtx t → s = t := by
          intro s t h; rw [← vtxOfNat_natOfVtx s, ← vtxOfNat_natOfVtx t, h]
        rcases hpair1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;>
        rcases hpair2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
        · rw [heq_v (h1a.symm.trans h2a), heq_v (h1b.symm.trans h2b)]; exact ⟨hcv', hcw'⟩
        · rw [heq_v (h1a.symm.trans h2a), heq_v (h1b.symm.trans h2b)]; exact ⟨hcw', hcv'⟩
        · rw [heq_v (h1b.symm.trans h2b), heq_v (h1a.symm.trans h2a)]; exact ⟨hcw', hcv'⟩
        · rw [heq_v (h1a.symm.trans h2a), heq_v (h1b.symm.trans h2b)]; exact ⟨hcv', hcw'⟩
      obtain ⟨h1v, h1w⟩ := hshare hp1 hs1
      obtain ⟨h2v, h2w⟩ := hshare hp2 hs2
      have hnb : neighbors (corner p v) (corner p w) :=
        (hadj_c p v w hs1.2.1 hs1.2.2.1).mp hs1.1
      have t1 := (square_shared_edge
        ((hbij p).mapsTo hs1.2.1) ((hbij p).mapsTo hs1.2.2.1)
        (h1v.symm ▸ (hbij q₁).mapsTo hs1.2.2.2.1) (h1w.symm ▸ (hbij q₁).mapsTo hs1.2.2.2.2)
        hnb (fun he => g.ne_of_adj hp1 (hinj he))).1
      have t2 := (square_shared_edge
        ((hbij p).mapsTo hs2.2.1) ((hbij p).mapsTo hs2.2.2.1)
        (h2v.symm ▸ (hbij q₂).mapsTo hs2.2.2.2.1) (h2w.symm ▸ (hbij q₂).mapsTo hs2.2.2.2.2)
        hnb (fun he => g.ne_of_adj hp2 (hinj he))).1
      exact hinj (twiceC_injective (t1.trans t2.symm))
    -- Pigeonhole on `{f, h}, {a, b} ⊆ {x, y, z}`: they must share an element!
    have hoverlap : f = a ∨ f = b ∨ h = a ∨ h = b := by
      by_contra hno
      push Not at hno
      have wne : ∀ {p q : Face}, p ≠ q → faceWord p ≠ faceWord q :=
        fun h he => h (faceWord_injective he)
      have nfh := wne hne_fh; have nab := wne hne_ab
      have nfa := wne hno.1; have nfb := wne hno.2.1
      have nha := wne hno.2.2.1; have nhb := wne hno.2.2.2
      let S : Finset ℕ := {faceWord f, faceWord h, faceWord a, faceWord b}
      have hS4 : S.card = 4 := by
        simp only [S]
        rw [Finset.card_insert_of_notMem (by simp [nfh, nfa, nfb]),
            Finset.card_insert_of_notMem (by simp [nha, nhb]),
            Finset.card_pair nab]
      have hsub : S ⊆ ([x, y, z] : List ℕ).toFinset := by
        intro t ht; simp only [S, Finset.mem_insert, Finset.mem_singleton] at ht
        rw [List.mem_toFinset]
        rcases ht with rfl | rfl | rfl | rfl <;> assumption
      have hle : S.card ≤ 3 :=
        le_trans (Finset.card_le_card hsub) (List.toFinset_card_le [x, y, z])
      omega
    rcases hoverlap with rfl | rfl | rfl | rfl
    · exact Or.inl ⟨rfl, same_nb hfh hab hsfh hsab⟩
    · exact Or.inr ⟨rfl, same_nb hfh (g.adj_symm hab) hsfh (shared_symm hsab)⟩
    · exact Or.inr ⟨same_nb (g.adj_symm hfh) hab (shared_symm hsfh) hsab, rfl⟩
    · exact Or.inl ⟨same_nb (g.adj_symm hfh) (g.adj_symm hab) (shared_symm hsfh) (shared_symm hsab), rfl⟩

/-- A `Placed` value is geometrically valid if its face is in `cellsOf 2`, its `twiceCenter` is
`twiceC o` for an origin `o`, and `corner ∘ natOfVtx` maps the 4 corners of the face bijectively
and adjacency-preservingly to `square o`. -/
def ValidPlaced (p : Placed) : Prop :=
  ∃ (f : Face) (o : Point),
    p.face = faceWord f ∧
    p.twiceCenter = twiceC o ∧
    Set.BijOn (fun u => p.corner (natOfVtx u)) {u | onFace u f} (square o) ∧
    ∀ u w, onFace u f → onFace w f →
      (cubeAdjacent u w ↔ neighbors (p.corner (natOfVtx u)) (p.corner (natOfVtx w)))

lemma validPlaced_rootSquare : ValidPlaced rootSquare := by
  refine ⟨rootFace, (0, 0), faceWord_rootFace.symm, rfl, ?_, ?_⟩
  · have hon : ∀ u : Vertex, onFace u rootFace ↔ u 2 = false ∧ u 3 = false := by
      intro u
      refine ⟨fun h => ⟨h 2 false rfl, h 3 false rfl⟩, fun ⟨h2, h3⟩ i b hfi => ?_⟩
      fin_cases i
      · cases hfi
      · cases hfi
      · cases hfi; exact h2
      · cases hfi; exact h3
    refine ⟨?_, ?_, ?_⟩
    · intro u _
      dsimp [rootSquare, square]
      cases (natOfVtx u).testBit 0 <;> cases (natOfVtx u).testBit 1 <;> simp
    · intro u hu w hw heq
      change onFace u rootFace at hu; change onFace w rootFace at hw; rw [hon] at hu hw
      dsimp [rootSquare] at heq
      have hbit : ∀ i : Fin 4, (natOfVtx u).testBit i.val = u i :=
        fun i => congrFun (vtxOfNat_natOfVtx u) i
      have hbitw : ∀ i : Fin 4, (natOfVtx w).testBit i.val = w i :=
        fun i => congrFun (vtxOfNat_natOfVtx w) i
      rw [Prod.ext_iff] at heq; dsimp at heq
      have h0 : u 0 = w 0 := by
        rw [← hbit 0, ← hbitw 0]
        have hq1 := heq.1; cases hbu : (natOfVtx u).testBit 0 <;> cases hbw : (natOfVtx w).testBit 0 <;> simp_all
      have h1 : u 1 = w 1 := by
        rw [← hbit 1, ← hbitw 1]
        have hq2 := heq.2; cases hbu : (natOfVtx u).testBit 1 <;> cases hbw : (natOfVtx w).testBit 1 <;> simp_all
      funext i; fin_cases i
      · exact h0
      · exact h1
      · exact hu.1.trans hw.1.symm
      · exact hu.2.trans hw.2.symm
    · intro q hq
      simp only [square, Set.mem_ofPred] at hq
      let u : Vertex := fun i =>
        if i = 0 then (q.1 == 1) else if i = 1 then (q.2 == 1) else false
      refine ⟨u, (hon u).mpr ⟨rfl, rfl⟩, ?_⟩
      have h0 : (natOfVtx u).testBit 0 = u 0 := congrFun (vtxOfNat_natOfVtx u) 0
      have h1 : (natOfVtx u).testBit 1 = u 1 := congrFun (vtxOfNat_natOfVtx u) 1
      dsimp [rootSquare]; rw [h0, h1]; dsimp [u]
      rcases hq with ⟨h1' | h1', h2' | h2'⟩ <;> (ext <;> dsimp <;> simp_all)
  · intro u w hu hw
    have hon : ∀ z : Vertex, onFace z rootFace → z 2 = false ∧ z 3 = false := by
      intro z hz
      have h2 : rootFace.val 2 = some false := rfl
      have h3 : rootFace.val 3 = some false := rfl
      exact ⟨hz 2 false h2, hz 3 false h3⟩
    obtain ⟨u2, u3⟩ := hon u hu; obtain ⟨w2, w3⟩ := hon w hw
    have hu0 : (natOfVtx u).testBit 0 = u 0 := congrFun (vtxOfNat_natOfVtx u) 0
    have hu1 : (natOfVtx u).testBit 1 = u 1 := congrFun (vtxOfNat_natOfVtx u) 1
    have hw0 : (natOfVtx w).testBit 0 = w 0 := congrFun (vtxOfNat_natOfVtx w) 0
    have hw1 : (natOfVtx w).testBit 1 = w 1 := congrFun (vtxOfNat_natOfVtx w) 1
    dsimp [rootSquare, neighbors]; rw [hu0, hu1, hw0, hw1]
    unfold cubeAdjacent; rw [fin4_filter_card]
    simp only [u2, u3, w2, w3]
    cases u 0 <;> cases u 1 <;> cases w 0 <;> cases w 1 <;> simp

/-- Remaining two corners of a face `h` containing a cube-adjacent pair `{ua, ub}`. -/
lemma face_other_corners {h : Face} {ua ub : Vertex}
    (hab : cubeAdjacent ua ub) (ha : onFace ua h) (hb : onFace ub h) :
    ∃ uc ud : Vertex,
      onFace uc h ∧ onFace ud h ∧
      cubeAdjacent ua uc ∧ cubeAdjacent ub ud ∧ cubeAdjacent uc ud ∧
      ¬ cubeAdjacent ua ud ∧ ¬ cubeAdjacent ub uc ∧
      ua ≠ ub ∧ ua ≠ uc ∧ ua ≠ ud ∧ ub ≠ uc ∧ ub ≠ ud ∧ uc ≠ ud ∧
      ∀ z : Vertex, onFace z h → z = ua ∨ z = ub ∨ z = uc ∨ z = ud := by
  obtain ⟨i, j, hij, hi, hj, hrest⟩ := face_free_coords h
  have hne : i ≠ j := ne_of_lt hij
  have hua := eq_mkFaceVtx_of_onFace hrest ha
  have hub := eq_mkFaceVtx_of_onFace hrest hb
  have hadj : (ua i ≠ ub i ∧ ua j = ub j) ∨ (ua i = ub i ∧ ua j ≠ ub j) := by
    have h' : cubeAdjacent (mkFaceVtx h i j (ua i) (ua j)) (mkFaceVtx h i j (ub i) (ub j)) := by
      rwa [← hua, ← hub]
    exact (cubeAdjacent_mkFaceVtx hne _ _ _ _).mp h'
  have bool_ne : ∀ {x y : Bool}, x ≠ y → y = !x := by intro x y h; cases x <;> cases y <;> first | rfl | exact absurd rfl h
  rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · let uc := mkFaceVtx h i j (ua i) (!ua j)
    let ud := mkFaceVtx h i j (ub i) (!ub j)
    have hbi := bool_ne h1
    refine ⟨uc, ud, onFace_mkFaceVtx hi hj _ _, onFace_mkFaceVtx hi hj _ _, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hua]; exact (cubeAdjacent_mkFaceVtx hne _ _ _ _).mpr (Or.inr ⟨rfl, by simp⟩)
    · rw [hub]; exact (cubeAdjacent_mkFaceVtx hne _ _ _ _).mpr (Or.inr ⟨rfl, by simp⟩)
    · exact (cubeAdjacent_mkFaceVtx hne _ _ _ _).mpr (Or.inl ⟨h1, by simp [h2]⟩)
    · rw [hua]; simp [ud, cubeAdjacent_mkFaceVtx hne, h1, ← h2]
    · rw [hub]; simp [uc, cubeAdjacent_mkFaceVtx hne, Ne.symm h1, h2]
    · intro he; exact cubeAdjacent_irrefl ua (he ▸ hab)
    · intro he; have := congrFun he j; simp [uc, mkFaceVtx, hne.symm] at this
    · intro he; have := congrFun he j; simp [ud, mkFaceVtx, hne.symm, ← h2] at this
    · intro he; have := congrFun he j; simp [uc, mkFaceVtx, hne.symm, h2] at this
    · intro he; have := congrFun he j; simp [ud, mkFaceVtx, hne.symm] at this
    · intro he; have := congrFun he i; simp [uc, ud, mkFaceVtx, h1] at this
    · intro z hz
      have hze := eq_mkFaceVtx_of_onFace hrest hz
      rw [hze, hua, hub]; dsimp [uc, ud]; rw [hbi, ← h2]
      cases ua i <;> cases ua j <;> cases z i <;> cases z j <;> simp
  · let uc := mkFaceVtx h i j (!ua i) (ua j)
    let ud := mkFaceVtx h i j (!ub i) (ub j)
    have hbj := bool_ne h2
    refine ⟨uc, ud, onFace_mkFaceVtx hi hj _ _, onFace_mkFaceVtx hi hj _ _, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hua]; exact (cubeAdjacent_mkFaceVtx hne _ _ _ _).mpr (Or.inl ⟨by simp, rfl⟩)
    · rw [hub]; exact (cubeAdjacent_mkFaceVtx hne _ _ _ _).mpr (Or.inl ⟨by simp, rfl⟩)
    · exact (cubeAdjacent_mkFaceVtx hne _ _ _ _).mpr (Or.inr ⟨by simp [h1], h2⟩)
    · rw [hua]; simp [ud, cubeAdjacent_mkFaceVtx hne, ← h1, h2]
    · rw [hub]; simp [uc, cubeAdjacent_mkFaceVtx hne, h1, Ne.symm h2]
    · intro he; exact cubeAdjacent_irrefl ua (he ▸ hab)
    · intro he; have := congrFun he i; simp [uc, mkFaceVtx] at this
    · intro he; have := congrFun he i; simp [ud, mkFaceVtx, ← h1] at this
    · intro he; have := congrFun he i; simp [uc, mkFaceVtx, h1] at this
    · intro he; have := congrFun he i; simp [ud, mkFaceVtx] at this
    · intro he; have := congrFun he j; simp [uc, ud, mkFaceVtx, hne.symm, h2] at this
    · intro z hz
      have hze := eq_mkFaceVtx_of_onFace hrest hz
      rw [hze, hua, hub]; dsimp [uc, ud]; rw [hbj, ← h1]
      cases ua i <;> cases ua j <;> cases z i <;> cases z j <;> simp

/-- Soundness of `attach`: attaching an adjacent face `h` to a `ValidPlaced` face `p` always
succeeds and yields a `ValidPlaced` neighboring square agreeing on both shared corners. -/
lemma attach_sound {p : Placed} (hp : ValidPlaced p) {e : ℕ} (he : e ∈ cellsOf 1)
    (hpf : p.face ∈ (cellsOf 2).filter (fun x => containsWord x e))
    {hw : ℕ} (hhw : hw ∈ (cellsOf 2).filter (fun x => containsWord x e)) (hne : p.face ≠ hw) :
    ∃ q : Placed, attach p hw = some q ∧ q.face = hw ∧ ValidPlaced q ∧
      neighbors (origOf p.twiceCenter) (origOf q.twiceCenter) ∧
      ∃ ua ub : Vertex,
        shared (faceOfWord p.face (List.mem_filter.mp hpf).1)
               (faceOfWord hw (List.mem_filter.mp hhw).1) ua ub ∧
        p.corner (natOfVtx ua) = q.corner (natOfVtx ua) ∧
        p.corner (natOfVtx ub) = q.corner (natOfVtx ub) := by
  rcases hp with ⟨f, o, hpf_eq, hptc, hbij, hadj⟩
  have hf_eq : faceOfWord p.face (List.mem_filter.mp hpf).1 = f := by
    apply faceWord_injective; rw [faceWord_faceOfWord, hpf_eq]
  let h : Face := faceOfWord hw (List.mem_filter.mp hhw).1
  have hhw_eq : faceWord h = hw := faceWord_faceOfWord hw (List.mem_filter.mp hhw).1
  obtain ⟨a, b, hlist, ha, hb, hab, hstep, hcfa, hcha, hcfb, hchb⟩ :=
    sharedCorners_of_edge he hpf hhw hne
  let ua := vtxOfNat a; let ub := vtxOfNat b
  have hna : natOfVtx ua = a := natOfVtx_vtxOfNat ha
  have hnb : natOfVtx ub = b := natOfVtx_vtxOfNat hb
  have huaf : onFace ua f := (containsCorner_iff f a).mp (hpf_eq ▸ hcfa)
  have hubf : onFace ub f := (containsCorner_iff f b).mp (hpf_eq ▸ hcfb)
  have huah : onFace ua h := (containsCorner_iff h a).mp (hhw_eq ▸ hcha)
  have hubh : onFace ub h := (containsCorner_iff h b).mp (hhw_eq ▸ hchb)
  have hadj_ab : cubeAdjacent ua ub := (cubeStep_iff a b).mp hstep
  have hu_sq : p.corner a ∈ square o := hna ▸ hbij.mapsTo huaf
  have hv_sq : p.corner b ∈ square o := hnb ▸ hbij.mapsTo hubf
  have huv_nb : neighbors (p.corner a) (p.corner b) := by
    have := (hadj ua ub huaf hubf).mp hadj_ab; rwa [hna, hnb] at this
  have hrefl := square_reflect hu_sq hv_sq huv_nb
  dsimp only at hrefl
  rcases hrefl with ⟨htc₂, hnb_o, hu₂, hv₂, hud₂, hvd₂, hnu_ud, hnv_vd, hnud_vd,
    hnnu_vd, hnnv_ud, pne1, pne2, pne3, pne4, pne5, pne6, hsq₂⟩
  set d : Point := p.corner a + p.corner b - twiceC o
  set o₂ : Point := (o.1 + d.1, o.2 + d.2)
  obtain ⟨uc, ud, huch, hudh, hac, hbd, hcd, hnad, hnbc,
    vne1, vne2, vne3, vne4, vne5, vne6, hall4⟩ := face_other_corners hadj_ab huah hubh
  -- Unfold `attach p hw` using `hlist`:
  have hatt : ∃ q : Placed, attach p hw = some q ∧ q.face = hw ∧
      q.twiceCenter = twiceC o₂ ∧
      q.corner = (fun w =>
        if w == a then p.corner a else if w == b then p.corner b else
        if cubeStep w a then p.corner a + d else p.corner b + d) := by
    unfold attach
    simp only [hlist, hptc]
    exact ⟨_, rfl, rfl, htc₂.symm, rfl⟩
  rcases hatt with ⟨q, hq, hqf, hqtc, hqc⟩
  have hqa : q.corner (natOfVtx ua) = p.corner a := by simp [hqc, hna]
  have hqb : q.corner (natOfVtx ub) = p.corner b := by simp [hqc, hnb, hab.symm]
  have hqc_v : q.corner (natOfVtx uc) = p.corner a + d := by
    have n1 : natOfVtx uc ≠ a := fun e => vne2 (by rw [← vtxOfNat_natOfVtx uc, e])
    have n2 : natOfVtx uc ≠ b := fun e => vne4 (by rw [← vtxOfNat_natOfVtx uc, e])
    have hs : cubeStep (natOfVtx uc) a = true := by
      rw [cubeStep_iff, vtxOfNat_natOfVtx]; exact cubeAdjacent_symm hac
    simp [hqc, n1, n2, hs]
  have hqd_v : q.corner (natOfVtx ud) = p.corner b + d := by
    have n1 : natOfVtx ud ≠ a := fun e => vne3 (by rw [← vtxOfNat_natOfVtx ud, e])
    have n2 : natOfVtx ud ≠ b := fun e => vne5 (by rw [← vtxOfNat_natOfVtx ud, e])
    have hs : cubeStep (natOfVtx ud) a = false := by
      apply Bool.eq_false_iff.mpr; intro hc
      rw [cubeStep_iff, vtxOfNat_natOfVtx] at hc
      exact hnad (cubeAdjacent_symm hc)
    simp [hqc, n1, n2, hs]
  refine ⟨q, hq, hqf, ⟨h, o₂, hqf.trans hhw_eq.symm, hqtc, ?_, ?_⟩, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro z hz
      change q.corner (natOfVtx z) ∈ square o₂
      rcases hall4 z hz with rfl | rfl | rfl | rfl
      · rwa [hqa]
      · rwa [hqb]
      · rwa [hqc_v]
      · rwa [hqd_v]
    · intro z₁ hz₁ z₂ hz₂ heq
      rcases hall4 z₁ hz₁ with rfl | rfl | rfl | rfl <;>
      rcases hall4 z₂ hz₂ with rfl | rfl | rfl | rfl <;>
      simp only [hqa, hqb, hqc_v, hqd_v] at heq <;>
      first | rfl | exact absurd heq pne1 | exact absurd heq pne1.symm
            | exact absurd heq pne2 | exact absurd heq pne2.symm
            | exact absurd heq pne3 | exact absurd heq pne3.symm
            | exact absurd heq pne4 | exact absurd heq pne4.symm
            | exact absurd heq pne5 | exact absurd heq pne5.symm
            | exact absurd heq pne6 | exact absurd heq pne6.symm
    · intro pt hpt
      rw [hsq₂] at hpt
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hpt
      rcases hpt with rfl | rfl | rfl | rfl
      · exact ⟨ua, huah, hqa⟩
      · exact ⟨ub, hubh, hqb⟩
      · exact ⟨uc, huch, hqc_v⟩
      · exact ⟨ud, hudh, hqd_v⟩
  · intro z₁ z₂ hz₁ hz₂
    rcases hall4 z₁ hz₁ with rfl | rfl | rfl | rfl <;>
    rcases hall4 z₂ hz₂ with rfl | rfl | rfl | rfl <;>
    simp only [hqa, hqb, hqc_v, hqd_v, cubeAdjacent_irrefl, neighbors_irrefl]
    · exact ⟨fun _ => huv_nb, fun _ => hadj_ab⟩
    · exact ⟨fun _ => hnu_ud, fun _ => hac⟩
    · exact ⟨fun h => absurd h hnad, fun h => absurd h hnnu_vd⟩
    · exact ⟨fun _ => neighbors_symm huv_nb, fun _ => cubeAdjacent_symm hadj_ab⟩
    · exact ⟨fun h => absurd h hnbc, fun h => absurd h hnnv_ud⟩
    · exact ⟨fun _ => hnv_vd, fun _ => hbd⟩
    · exact ⟨fun _ => neighbors_symm hnu_ud, fun _ => cubeAdjacent_symm hac⟩
    · exact ⟨fun h => absurd (cubeAdjacent_symm h) hnbc, fun h => absurd (neighbors_symm h) hnnv_ud⟩
    · exact ⟨fun _ => hnud_vd, fun _ => hcd⟩
    · exact ⟨fun h => absurd (cubeAdjacent_symm h) hnad, fun h => absurd (neighbors_symm h) hnnu_vd⟩
    · exact ⟨fun _ => neighbors_symm hnv_vd, fun _ => cubeAdjacent_symm hbd⟩
    · exact ⟨fun _ => neighbors_symm hnud_vd, fun _ => cubeAdjacent_symm hcd⟩
  · rwa [hptc, hqtc, origOf_twiceC, origOf_twiceC]
  · refine ⟨ua, ub, ?_, by rw [hqa, hna], by rw [hqb, hnb]⟩
    rw [hf_eq]; exact ⟨hadj_ab, huaf, hubf, huah, hubh⟩

/-- Completeness of `attach`: in any realizing `(pos, corner)`, attaching along an edge of `g`
reproduces the exact `twiceC (pos h)` and corner positions of `h`. -/
lemma attach_complete {pos : Face → Point} {corner : Face → Vertex → Point}
    (hinj : Function.Injective pos)
    (hbij : ∀ f, Set.BijOn (corner f) {v | onFace v f} (square (pos f)))
    (hadj : ∀ f v w, onFace v f → onFace w f →
      (cubeAdjacent v w ↔ neighbors (corner f v) (corner f w)))
    {f h : Face} (hfne : f ≠ h) {u w : Vertex} (hsh : shared f h u w)
    (hcu : corner f u = corner h u) (hcw : corner f w = corner h w)
    {p : Placed} (hpf : p.face = faceWord f) (hptc : p.twiceCenter = twiceC (pos f))
    (hpc : ∀ z, onFace z f → p.corner (natOfVtx z) = corner f z) :
    ∃ q : Placed, attach p (faceWord h) = some q ∧
      q.face = faceWord h ∧ q.twiceCenter = twiceC (pos h) ∧
      ∀ z, onFace z h → q.corner (natOfVtx z) = corner h z := by
  obtain ⟨a, b, hlist, ha, hb, hab, hpair⟩ := shared_corners_eq hfne hsh
  -- WLOG `ua = vtxOfNat a`, `ub = vtxOfNat b`:
  let ua := vtxOfNat a; let ub := vtxOfNat b
  have hna : natOfVtx ua = a := natOfVtx_vtxOfNat ha
  have hnb : natOfVtx ub = b := natOfVtx_vtxOfNat hb
  have hdata : shared f h ua ub ∧ corner f ua = corner h ua ∧ corner f ub = corner h ub := by
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [ua, ub, vtxOfNat_natOfVtx]; exact ⟨hsh, hcu, hcw⟩
    · simp only [ua, ub, vtxOfNat_natOfVtx]
      exact ⟨⟨cubeAdjacent_symm hsh.1, hsh.2.2.1, hsh.2.1, hsh.2.2.2.2, hsh.2.2.2.1⟩, hcw, hcu⟩
  rcases hdata with ⟨hsh', hcua, hcub⟩
  have hpa : p.corner a = corner f ua := by rw [← hna, hpc ua hsh'.2.1]
  have hpb : p.corner b = corner f ub := by rw [← hnb, hpc ub hsh'.2.2.1]
  have hnb_ab : neighbors (corner f ua) (corner f ub) :=
    (hadj f ua ub hsh'.2.1 hsh'.2.2.1).mp hsh'.1
  have hse := square_shared_edge
    ((hbij f).mapsTo hsh'.2.1) ((hbij f).mapsTo hsh'.2.2.1)
    (hcua.symm ▸ (hbij h).mapsTo hsh'.2.2.2.1) (hcub.symm ▸ (hbij h).mapsTo hsh'.2.2.2.2)
    hnb_ab (fun he => hfne (hinj he))
  dsimp only at hse
  rcases hse with ⟨htc₂, _, _, _, _, _, hnnu_vd, hnnv_ud, hsq₂⟩
  set d : Point := corner f ua + corner f ub - twiceC (pos f)
  unfold attach
  rw [hpf, hlist]
  refine ⟨_, rfl, rfl, by dsimp; rw [hpa, hpb, hptc, htc₂], ?_⟩
  obtain ⟨uc, ud, huch, hudh, hac, hbd, _, hnad, _,
    _, vne2, vne3, vne4, vne5, _, hall4⟩ :=
    face_other_corners hsh'.1 hsh'.2.2.2.1 hsh'.2.2.2.2
  have hcuc : corner h uc = corner f ua + d := by
    have hm := (hbij h).mapsTo huch
    rw [hsq₂] at hm
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    rcases hm with he | he | he | he
    · exfalso; exact vne2 ((hbij h).injOn hsh'.2.2.2.1 huch (hcua.symm.trans he.symm))
    · exfalso; exact vne4 ((hbij h).injOn hsh'.2.2.2.2 huch (hcub.symm.trans he.symm))
    · exact he
    · exfalso
      have hnb' := (hadj h ua uc hsh'.2.2.2.1 huch).mp hac
      rw [← hcua, he] at hnb'; exact hnnu_vd hnb'
  have hcud : corner h ud = corner f ub + d := by
    have hm := (hbij h).mapsTo hudh
    rw [hsq₂] at hm
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    rcases hm with he | he | he | he
    · exfalso; exact vne3 ((hbij h).injOn hsh'.2.2.2.1 hudh (hcua.symm.trans he.symm))
    · exfalso; exact vne5 ((hbij h).injOn hsh'.2.2.2.2 hudh (hcub.symm.trans he.symm))
    · exfalso
      have hnb' := (hadj h ub ud hsh'.2.2.2.2 hudh).mp hbd
      rw [← hcub, he] at hnb'; exact hnnv_ud hnb'
    · exact he
  intro z hz
  dsimp only
  rw [hpa, hpb, hptc]
  rcases hall4 z hz with rfl | rfl | rfl | rfl
  · simp [hna, hcua]
  · simp [hnb, hab.symm, hcub]
  · have n1 : natOfVtx z ≠ a := fun e => vne2 (by rw [← vtxOfNat_natOfVtx z, e])
    have n2 : natOfVtx z ≠ b := fun e => vne4 (by rw [← vtxOfNat_natOfVtx z, e])
    have hs : cubeStep (natOfVtx z) a = true := by
      rw [cubeStep_iff, vtxOfNat_natOfVtx]; exact cubeAdjacent_symm hac
    simp [n1, n2, hs, hcuc, d]
  · have n1 : natOfVtx z ≠ a := fun e => vne3 (by rw [← vtxOfNat_natOfVtx z, e])
    have n2 : natOfVtx z ≠ b := fun e => vne5 (by rw [← vtxOfNat_natOfVtx z, e])
    have hs : cubeStep (natOfVtx z) a = false := by
      apply Bool.eq_false_iff.mpr; intro hc
      rw [cubeStep_iff, vtxOfNat_natOfVtx] at hc
      exact hnad (cubeAdjacent_symm hc)
    simp [n1, n2, hs, hcud, d]

/-! ### Section 3: Grid isometries of `ℤ × ℤ`, `turn`, and `canonical ↔ congruent` -/

lemma turn_explicit {i : ℕ} (hi : i < 8) (p : Point) :
    turn i p =
      match i with
      | 0 => (p.1, p.2)
      | 1 => (p.2, p.1)
      | 2 => (-p.1, p.2)
      | 3 => (-p.2, p.1)
      | 4 => (p.1, -p.2)
      | 5 => (p.2, -p.1)
      | 6 => (-p.1, -p.2)
      | _ => (-p.2, -p.1) := by
  interval_cases i <;> rfl

lemma turn_def (i : ℕ) (p : Point) :
    turn i p =
      let q := if i % 2 = 0 then p else (p.2, p.1)
      (if i.testBit 1 then -q.1 else q.1, if i.testBit 2 then -q.2 else q.2) := by
  unfold turn
  by_cases hs : i % 2 = 0 <;> simp [hs]

lemma turn_add {i : ℕ} (_ : i < 8) (p q : Point) :
    turn i (p + q) = turn i p + turn i q := by
  simp only [turn_def]
  by_cases hs : i % 2 = 0 <;> cases i.testBit 1 <;> cases i.testBit 2 <;>
    (ext <;> simp [hs] <;> omega)

lemma turn_sub {i : ℕ} (_ : i < 8) (p q : Point) :
    turn i (p - q) = turn i p - turn i q := by
  simp only [turn_def]
  by_cases hs : i % 2 = 0 <;> cases i.testBit 1 <;> cases i.testBit 2 <;>
    (ext <;> simp [hs] <;> omega)

lemma turn_neighbors {i : ℕ} (_ : i < 8) (p q : Point) :
    neighbors (turn i p) (turn i q) ↔ neighbors p q := by
  unfold neighbors
  rw [turn_def i p, turn_def i q]
  have hneg : ∀ a b : ℤ, |-a - -b| = |a - b| := fun a b => by
    rw [show -a - -b = -(a - b) by omega, abs_neg]
  by_cases hs : i % 2 = 0 <;> cases i.testBit 1 <;> cases i.testBit 2 <;>
    simp only [hs, ↓reduceIte, Bool.false_eq_true, hneg, add_comm]

def compTurn (i j : ℕ) : ℕ :=
  let s := (i + j) % 2
  let flipX := if i % 2 = 0 then j.testBit 1 else j.testBit 2
  let flipY := if i % 2 = 0 then j.testBit 2 else j.testBit 1
  s + (if xor (i.testBit 1) flipX then 2 else 0) + (if xor (i.testBit 2) flipY then 4 else 0)

lemma nat_testBit_eq (k m : ℕ) : k.testBit m = (k / 2 ^ m % 2 != 0) := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]

lemma turn_comp {i j : ℕ} (_ : i < 8) (_ : j < 8) :
    ∃ k < 8, ∀ p : Point, turn i (turn j p) = turn k p := by
  refine ⟨compTurn i j, ?_, fun p => ?_⟩
  · dsimp only [compTurn]
    have hs : (i + j) % 2 < 2 := Nat.mod_lt _ (by omega)
    split_ifs <;> omega
  · let s := (i + j) % 2
    let b1 := xor (i.testBit 1) (if i % 2 = 0 then j.testBit 1 else j.testBit 2)
    let b2 := xor (i.testBit 2) (if i % 2 = 0 then j.testBit 2 else j.testBit 1)
    let k := s + (if b1 then 2 else 0) + (if b2 then 4 else 0)
    have hks : (k % 2 = 0) ↔ ((i % 2 = 0) ↔ (j % 2 = 0)) := by
      have hkmod : k % 2 = s := by
        show (s + (if b1 = true then 2 else 0) + (if b2 = true then 4 else 0)) % 2 = s
        split_ifs <;> omega
      rw [hkmod]; show (i + j) % 2 = 0 ↔ _; omega
    have hk1 : k.testBit 1 = b1 := by
      have hs2 : s < 2 := Nat.mod_lt _ (by omega)
      have hdiv : k / 2 % 2 = if b1 = true then 1 else 0 := by
        show (s + (if b1 = true then 2 else 0) + (if b2 = true then 4 else 0)) / 2 % 2 = _
        split_ifs <;> omega
      rw [nat_testBit_eq, pow_one, hdiv]
      cases hb1 : b1 <;> simp
    have hk2 : k.testBit 2 = b2 := by
      have hs2 : s < 2 := Nat.mod_lt _ (by omega)
      have hdiv : k / 4 % 2 = if b2 = true then 1 else 0 := by
        show (s + (if b1 = true then 2 else 0) + (if b2 = true then 4 else 0)) / 4 % 2 = _
        split_ifs <;> omega
      rw [nat_testBit_eq, show 2 ^ 2 = 4 from rfl, hdiv]
      cases hb2 : b2 <;> simp
    change turn i (turn j p) = turn k p
    rw [turn_def i, turn_def k, hk1, hk2]
    dsimp only [b1, b2]
    have hneg : ∀ (a b : Bool) (z : ℤ),
        (if a = true then -(if b = true then -z else z) else if b = true then -z else z) =
        (if (xor a b) = true then -z else z) := by
      intro a b z; cases a <;> cases b <;> simp
    by_cases hi0 : i % 2 = 0 <;> by_cases hj0 : j % 2 = 0
    · have hk0 : k % 2 = 0 := hks.mpr (by simp [hi0, hj0])
      simp [turn_def, hi0, hj0, hk0, hneg]
    · have hk0 : ¬ k % 2 = 0 := fun h => by have := hks.mp h; simp [hi0, hj0] at this
      simp [turn_def, hi0, hj0, hk0, hneg]
    · have hk0 : ¬ k % 2 = 0 := fun h => by have := hks.mp h; simp [hi0, hj0] at this
      simp [turn_def, hi0, hj0, hk0, hneg]
    · have hk0 : k % 2 = 0 := hks.mpr (by simp [hi0, hj0])
      simp [turn_def, hi0, hj0, hk0, hneg]

def invTurn (i : ℕ) : ℕ :=
  if i = 3 then 5 else if i = 5 then 3 else i

lemma invTurn_lt {i : ℕ} (hi : i < 8) : invTurn i < 8 := by
  unfold invTurn; split_ifs <;> omega

lemma turn_zero_pt (i : ℕ) : turn i (0, 0) = (0, 0) := by
  rw [turn_def]
  by_cases hs : i % 2 = 0 <;> cases i.testBit 1 <;> cases i.testBit 2 <;> simp [hs]

lemma lt8_cases {i : ℕ} (hi : i < 8) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by
  omega

lemma turn_invTurn {i : ℕ} (hi : i < 8) (p : Point) :
    turn (invTurn i) (turn i p) = p := by
  have nn : ∀ z : ℤ, - -z = z := neg_neg
  rcases lt8_cases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · rfl
  · exact Prod.ext (nn p.1) rfl
  · exact Prod.ext rfl (nn p.2)
  · exact Prod.ext rfl (nn p.2)
  · exact Prod.ext (nn p.1) rfl
  · exact Prod.ext (nn p.1) (nn p.2)
  · exact Prod.ext (nn p.1) (nn p.2)

lemma invTurn_turn {i : ℕ} (hi : i < 8) (p : Point) :
    turn i (turn (invTurn i) p) = p := by
  have nn : ∀ z : ℤ, - -z = z := neg_neg
  rcases lt8_cases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · rfl
  · exact Prod.ext (nn p.1) rfl
  · exact Prod.ext (nn p.1) rfl
  · exact Prod.ext rfl (nn p.2)
  · exact Prod.ext rfl (nn p.2)
  · exact Prod.ext (nn p.1) (nn p.2)
  · exact Prod.ext (nn p.1) (nn p.2)

def affineIsom (i : ℕ) (hi : i < 8) (o : Point) : Point ≃ Point where
  toFun p := turn i p + o
  invFun q := turn (invTurn i) (q - o)
  left_inv p := by dsimp only; rw [add_sub_cancel_right, turn_invTurn hi]
  right_inv q := by dsimp only; rw [invTurn_turn hi, sub_add_cancel]

lemma affineIsom_neighbors {i : ℕ} (hi : i < 8) (o p q : Point) :
    neighbors p q ↔ neighbors (affineIsom i hi o p) (affineIsom i hi o q) :=
  (turn_neighbors hi p q).symm.trans (neighbors_add_right _ _ o).symm

lemma ladder_1d (a₁ a₂ b₂ c₁ p₁ p₂ q₁ q₂ : ℤ)
    (hb : b₂ = a₂ + 1 ∨ b₂ = a₂ - 1) (hc : c₁ = a₁ + 1 ∨ c₁ = a₁ - 1)
    (hn0 : (p₁ = a₁ + 1 ∧ p₂ = a₂) ∨ (p₁ = a₁ - 1 ∧ p₂ = a₂) ∨
           (p₁ = a₁ ∧ p₂ = a₂ + 1) ∨ (p₁ = a₁ ∧ p₂ = a₂ - 1))
    (hn1 : (q₁ = a₁ + 1 ∧ q₂ = b₂) ∨ (q₁ = a₁ - 1 ∧ q₂ = b₂) ∨
           (q₁ = a₁ ∧ q₂ = b₂ + 1) ∨ (q₁ = a₁ ∧ q₂ = b₂ - 1))
    (hnm : (q₁ = p₁ + 1 ∧ q₂ = p₂) ∨ (q₁ = p₁ - 1 ∧ q₂ = p₂) ∨
           (q₁ = p₁ ∧ q₂ = p₂ + 1) ∨ (q₁ = p₁ ∧ q₂ = p₂ - 1))
    (he0 : ¬ (p₁ = a₁ ∧ p₂ = b₂)) (he1 : ¬ (q₁ = a₁ ∧ q₂ = a₂))
    (hnc : ¬ (p₁ = c₁ ∧ p₂ = a₂)) :
    (p₁ = 2 * a₁ - c₁ ∧ p₂ = a₂) ∧ (q₁ = 2 * a₁ - c₁ ∧ q₂ = b₂) := by
  have flip : ∀ {u x v : ℤ}, (u = x + 1 ∨ u = x - 1) →
      (v = x + 1 ∨ v = x - 1) → v ≠ u → v = 2 * x - u := by
    rintro u x v (rfl | rfl) (rfl | rfl) hne <;> omega
  have no_vert : ∀ (s : ℤ), (s = 1 ∨ s = -1) → p₂ = a₂ + s → b₂ = a₂ - s → False := by
    intro s hs hp2 hb2
    have hqa : q₂ = a₂ := by
      rcases hs with rfl | rfl
      · rcases hnm with ⟨_, m2⟩ | ⟨_, m2⟩ | ⟨_, m2⟩ | ⟨_, m2⟩ <;>
          rcases hn1 with ⟨_, k2⟩ | ⟨_, k2⟩ | ⟨_, k2⟩ | ⟨_, k2⟩ <;> omega
      · rcases hnm with ⟨_, m2⟩ | ⟨_, m2⟩ | ⟨_, m2⟩ | ⟨_, m2⟩ <;>
          rcases hn1 with ⟨_, k2⟩ | ⟨_, k2⟩ | ⟨_, k2⟩ | ⟨_, k2⟩ <;> omega
    have hq1 : q₁ = a₁ := by
      rcases hs with rfl | rfl
      · rcases hn1 with ⟨k1, k2⟩ | ⟨k1, k2⟩ | ⟨k1, k2⟩ | ⟨k1, k2⟩ <;> omega
      · rcases hn1 with ⟨k1, k2⟩ | ⟨k1, k2⟩ | ⟨k1, k2⟩ | ⟨k1, k2⟩ <;> omega
    exact he1 ⟨hq1, hqa⟩
  have hpa : p₂ = a₂ ∧ p₁ = 2 * a₁ - c₁ ∧ (p₁ = a₁ + 1 ∨ p₁ = a₁ - 1) := by
    rcases hn0 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h2, flip hc (Or.inl h1) (fun e => hnc ⟨e, h2⟩), Or.inl h1⟩
    · exact ⟨h2, flip hc (Or.inr h1) (fun e => hnc ⟨e, h2⟩), Or.inr h1⟩
    · exfalso
      rcases hb with hb | hb
      · exact he0 ⟨h1, h2.trans hb.symm⟩
      · exact no_vert 1 (Or.inl rfl) h2 hb
    · exfalso
      rcases hb with hb | hb
      · exact no_vert (-1) (Or.inr rfl) h2 (by omega)
      · exact he0 ⟨h1, h2.trans hb.symm⟩
  rcases hpa with ⟨hp2, hp1, hps⟩
  have hqb : q₂ = b₂ ∧ q₁ = p₁ := by
    rcases hn1 with ⟨k1, k2⟩ | ⟨k1, k2⟩ | ⟨k1, k2⟩ | ⟨k1, k2⟩
    · refine ⟨k2, ?_⟩
      rcases hps with h1 | h1
      · exact k1.trans h1.symm
      · exfalso; rcases hnm with ⟨m1, m2⟩ | ⟨m1, m2⟩ | ⟨m1, m2⟩ | ⟨m1, m2⟩ <;>
          (rcases hb with hb | hb <;> omega)
    · refine ⟨k2, ?_⟩
      rcases hps with h1 | h1
      · exfalso; rcases hnm with ⟨m1, m2⟩ | ⟨m1, m2⟩ | ⟨m1, m2⟩ | ⟨m1, m2⟩ <;>
          (rcases hb with hb | hb <;> omega)
      · exact k1.trans h1.symm
    · exfalso
      rcases hps with h1 | h1 <;> rcases hb with hb | hb <;>
        rcases hnm with ⟨m1, m2⟩ | ⟨m1, m2⟩ | ⟨m1, m2⟩ | ⟨m1, m2⟩ <;> omega
    · exfalso
      rcases hps with h1 | h1 <;> rcases hb with hb | hb <;>
        rcases hnm with ⟨m1, m2⟩ | ⟨m1, m2⟩ | ⟨m1, m2⟩ | ⟨m1, m2⟩ <;> omega
  exact ⟨⟨hp1, hp2⟩, ⟨hqb.2.trans hp1, hqb.1⟩⟩

lemma ladder_step {a b c0 p q : Point}
    (horth : (b.1 = a.1 ∧ (b.2 = a.2 + 1 ∨ b.2 = a.2 - 1) ∧
              c0.2 = a.2 ∧ (c0.1 = a.1 + 1 ∨ c0.1 = a.1 - 1)) ∨
             (b.2 = a.2 ∧ (b.1 = a.1 + 1 ∨ b.1 = a.1 - 1) ∧
              c0.1 = a.1 ∧ (c0.2 = a.2 + 1 ∨ c0.2 = a.2 - 1)))
    (n0 : neighbors a p) (n1 : neighbors b q) (nm : neighbors p q)
    (e0 : p ≠ b) (e1 : q ≠ a) (hnc : p ≠ c0) :
    p = (2 * a.1 - c0.1, 2 * a.2 - c0.2) ∧
    q = (2 * a.1 - c0.1 + b.1 - a.1, 2 * a.2 - c0.2 + b.2 - a.2) := by
  rw [neighbors_iff] at n0 n1 nm
  have np : ∀ {u v : Point}, u ≠ v → ¬ (u.1 = v.1 ∧ u.2 = v.2) :=
    fun h ⟨h1, h2⟩ => h (Prod.ext h1 h2)
  have e0' := np e0; have e1' := np e1; have hnc' := np hnc
  rcases horth with ⟨hb1, hb2, hc2, hc1⟩ | ⟨hb2, hb1, hc1, hc2⟩
  · rw [hb1] at n1 e0'; rw [hc2] at hnc'
    obtain ⟨⟨r1, r2⟩, ⟨s1, s2⟩⟩ := ladder_1d a.1 a.2 b.2 c0.1 p.1 p.2 q.1 q.2 hb2 hc1 n0 n1 nm e0' e1' hnc'
    exact ⟨Prod.ext r1 (by omega), Prod.ext (by omega) (by omega)⟩
  · have sw : ∀ {x y : Point},
        ((y.1 = x.1 + 1 ∧ y.2 = x.2) ∨ (y.1 = x.1 - 1 ∧ y.2 = x.2) ∨
         (y.1 = x.1 ∧ y.2 = x.2 + 1) ∨ (y.1 = x.1 ∧ y.2 = x.2 - 1)) →
        ((y.2 = x.2 + 1 ∧ y.1 = x.1) ∨ (y.2 = x.2 - 1 ∧ y.1 = x.1) ∨
         (y.2 = x.2 ∧ y.1 = x.1 + 1) ∨ (y.2 = x.2 ∧ y.1 = x.1 - 1)) := by
      rintro x y (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h2, h1⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨h2, h1⟩))
      · exact Or.inl ⟨h2, h1⟩
      · exact Or.inr (Or.inl ⟨h2, h1⟩)
    have n0' := sw n0; have n1' := sw n1; have nm' := sw nm
    rw [hb2] at n1' e0'; rw [hc1] at hnc'
    obtain ⟨⟨r2, r1⟩, ⟨s2, s1⟩⟩ := ladder_1d a.2 a.1 b.1 c0.2 p.2 p.1 q.2 q.1 hb1 hc2 n0' n1' nm'
      (fun h => e0' ⟨h.2, h.1⟩) (fun h => e1' ⟨h.2, h.1⟩) (fun h => hnc' ⟨h.2, h.1⟩)
    exact ⟨Prod.ext (by omega) r2, Prod.ext (by omega) (by omega)⟩

/-- Classification of all `neighbors`-preserving bijections `Point ≃ Point` as `D_4 ⋉ ℤ²`. -/
lemma grid_isom_classify (t : Point ≃ Point)
    (ht : ∀ p q, neighbors p q ↔ neighbors (t p) (t q)) :
    ∃ i < 8, ∃ o : Point, ∀ p : Point, t p = turn i p + o := by
  let o := t (0, 0)
  let s : Point → Point := fun p => t p - o
  have hsinj : Function.Injective s := fun p q h =>
    t.injective (by have := congrArg (· + o) h; simpa [s] using this)
  have hsnb : ∀ p q, neighbors p q ↔ neighbors (s p) (s q) := fun p q =>
    (ht p q).trans (neighbors_sub_right (t p) (t q) o).symm
  have hs0 : s (0, 0) = (0, 0) := sub_self o
  have rigid : ∀ (f : Point → Point), Function.Injective f →
      (∀ p q, neighbors p q ↔ neighbors (f p) (f q)) →
      f (0, 0) = (0, 0) → f (1, 0) = (1, 0) → f (0, 1) = (0, 1) →
      ∀ p : Point, f p = p := by
    intro f hfinj hfnb h00 h10 h01
    have mk_step : ∀ (a b c0 d0 d1 : Point),
        ((b.1 = a.1 ∧ (b.2 = a.2 + 1 ∨ b.2 = a.2 - 1) ∧
          c0.2 = a.2 ∧ (c0.1 = a.1 + 1 ∨ c0.1 = a.1 - 1)) ∨
         (b.2 = a.2 ∧ (b.1 = a.1 + 1 ∨ b.1 = a.1 - 1) ∧
          c0.1 = a.1 ∧ (c0.2 = a.2 + 1 ∨ c0.2 = a.2 - 1))) →
        d0 = (2 * a.1 - c0.1, 2 * a.2 - c0.2) →
        d1 = (2 * a.1 - c0.1 + b.1 - a.1, 2 * a.2 - c0.2 + b.2 - a.2) →
        f a = a → f b = b → f c0 = c0 → f d0 = d0 ∧ f d1 = d1 := by
      intro a b c0 d0 d1 horth hd0 hd1 fa fb fc
      have nb_mk : ∀ (u v : Point),
          (v.1 = u.1 + 1 ∧ v.2 = u.2) ∨ (v.1 = u.1 - 1 ∧ v.2 = u.2) ∨
          (v.1 = u.1 ∧ v.2 = u.2 + 1) ∨ (v.1 = u.1 ∧ v.2 = u.2 - 1) → neighbors u v :=
        fun u v h => (neighbors_iff u v).mpr h
      have n0 : neighbors a (f d0) := by
        have hd0_nb : neighbors a d0 := by
          rw [hd0]
          rcases horth with ⟨_, _, hc2, hc1 | hc1⟩ | ⟨_, _, hc1, hc2 | hc2⟩
          · exact nb_mk _ _ (Or.inr (Or.inl ⟨by dsimp; omega, by dsimp; omega⟩))
          · exact nb_mk _ _ (Or.inl ⟨by dsimp; omega, by dsimp; omega⟩)
          · exact nb_mk _ _ (Or.inr (Or.inr (Or.inr ⟨by dsimp; omega, by dsimp; omega⟩)))
          · exact nb_mk _ _ (Or.inr (Or.inr (Or.inl ⟨by dsimp; omega, by dsimp; omega⟩)))
        have h := (hfnb a d0).mp hd0_nb; rwa [fa] at h
      have n1 : neighbors b (f d1) := by
        have hd1_nb : neighbors b d1 := by
          rw [hd1]
          rcases horth with ⟨hb1, _, hc2, hc1 | hc1⟩ | ⟨hb2, _, hc1, hc2 | hc2⟩
          · exact nb_mk _ _ (Or.inr (Or.inl ⟨by dsimp; omega, by dsimp; omega⟩))
          · exact nb_mk _ _ (Or.inl ⟨by dsimp; omega, by dsimp; omega⟩)
          · exact nb_mk _ _ (Or.inr (Or.inr (Or.inr ⟨by dsimp; omega, by dsimp; omega⟩)))
          · exact nb_mk _ _ (Or.inr (Or.inr (Or.inl ⟨by dsimp; omega, by dsimp; omega⟩)))
        have h := (hfnb b d1).mp hd1_nb; rwa [fb] at h
      have nm : neighbors (f d0) (f d1) := by
        refine (hfnb d0 d1).mp ?_
        rw [hd0, hd1]
        rcases horth with ⟨hb1, hb2 | hb2, _, _⟩ | ⟨hb2, hb1 | hb1, _, _⟩
        · exact nb_mk _ _ (Or.inr (Or.inr (Or.inl ⟨by dsimp; omega, by dsimp; omega⟩)))
        · exact nb_mk _ _ (Or.inr (Or.inr (Or.inr ⟨by dsimp; omega, by dsimp; omega⟩)))
        · exact nb_mk _ _ (Or.inl ⟨by dsimp; omega, by dsimp; omega⟩)
        · exact nb_mk _ _ (Or.inr (Or.inl ⟨by dsimp; omega, by dsimp; omega⟩))
      have e0 : f d0 ≠ b := fun h => by
        obtain ⟨k1, k2⟩ := Prod.ext_iff.mp (hd0.symm.trans (hfinj (h.trans fb.symm)))
        dsimp only at k1 k2
        rcases horth with ⟨_, hb2 | hb2, _, _⟩ | ⟨_, hb1 | hb1, _, _⟩ <;> omega
      have e1 : f d1 ≠ a := fun h => by
        obtain ⟨k1, k2⟩ := Prod.ext_iff.mp (hd1.symm.trans (hfinj (h.trans fa.symm)))
        dsimp only at k1 k2
        rcases horth with ⟨_, hb2 | hb2, _, _⟩ | ⟨_, hb1 | hb1, _, _⟩ <;> omega
      have ec : f d0 ≠ c0 := fun h => by
        obtain ⟨k1, k2⟩ := Prod.ext_iff.mp (hd0.symm.trans (hfinj (h.trans fc.symm)))
        dsimp only at k1 k2
        rcases horth with ⟨_, _, _, hc1 | hc1⟩ | ⟨_, _, _, hc2 | hc2⟩ <;> omega
      have hres := ladder_step horth n0 n1 nm e0 e1 ec
      exact ⟨hres.1.trans hd0.symm, hres.2.trans hd1.symm⟩
    have hstep : ∀ x y : ℤ,
        f (x, y) = (x, y) → f (x, y + 1) = (x, y + 1) →
        f (x + 1, y) = (x + 1, y) → f (x + 1, y + 1) = (x + 1, y + 1) →
        f (x + 2, y) = (x + 2, y) ∧ f (x + 2, y + 1) = (x + 2, y + 1) := fun x y ha0 _ hb0 hb1 =>
      mk_step (x + 1, y) (x + 1, y + 1) (x, y) (x + 2, y) (x + 2, y + 1)
        (Or.inl (by dsimp; omega)) (by ext <;> dsimp <;> omega) (by ext <;> dsimp <;> omega)
        hb0 hb1 ha0
    have hstepL : ∀ x y : ℤ,
        f (x, y) = (x, y) → f (x, y + 1) = (x, y + 1) →
        f (x + 1, y) = (x + 1, y) → f (x + 1, y + 1) = (x + 1, y + 1) →
        f (x - 1, y) = (x - 1, y) ∧ f (x - 1, y + 1) = (x - 1, y + 1) := fun x y ha0 ha1 hb0 _ =>
      mk_step (x, y) (x, y + 1) (x + 1, y) (x - 1, y) (x - 1, y + 1)
        (Or.inl (by dsimp; omega)) (by ext <;> dsimp <;> omega) (by ext <;> dsimp <;> omega)
        ha0 ha1 hb0
    have hstepU : ∀ x y : ℤ,
        f (x, y) = (x, y) → f (x + 1, y) = (x + 1, y) →
        f (x, y + 1) = (x, y + 1) → f (x + 1, y + 1) = (x + 1, y + 1) →
        f (x, y + 2) = (x, y + 2) := fun x y ha0 _ ha1 hb1 =>
      (mk_step (x, y + 1) (x + 1, y + 1) (x, y) (x, y + 2) (x + 1, y + 2)
        (Or.inr (by dsimp; omega)) (by ext <;> dsimp <;> omega) (by ext <;> dsimp <;> omega)
        ha1 hb1 ha0).1
    have hstepD : ∀ x y : ℤ,
        f (x, y) = (x, y) → f (x + 1, y) = (x + 1, y) →
        f (x, y + 1) = (x, y + 1) → f (x + 1, y + 1) = (x + 1, y + 1) →
        f (x, y - 1) = (x, y - 1) := fun x y ha0 hb0 ha1 _ =>
      (mk_step (x, y) (x + 1, y) (x, y + 1) (x, y - 1) (x + 1, y - 1)
        (Or.inr (by dsimp; omega)) (by ext <;> dsimp <;> omega) (by ext <;> dsimp <;> omega)
        ha0 hb0 ha1).1
    have h11 : f (1, 1) = (1, 1) := by
      have n1 : neighbors (1, 0) (f (1, 1)) := h10 ▸ (hfnb (1, 0) (1, 1)).mp rfl
      have n2 : neighbors (0, 1) (f (1, 1)) := h01 ▸ (hfnb (0, 1) (1, 1)).mp rfl
      have e0 : f (1, 1) ≠ (0, 0) := h00 ▸ fun h => by
        have := congrArg Prod.fst (hfinj h); cases this
      rw [neighbors_iff] at n1 n2
      rcases n1 with ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
        rcases n2 with ⟨b1, b2⟩ | ⟨b1, b2⟩ | ⟨b1, b2⟩ | ⟨b1, b2⟩
      all_goals (dsimp only at a1 a2 b1 b2; try omega)
      · exact False.elim (e0 (Prod.ext (by omega) (by omega)))
      · exact Prod.ext (by omega) (by omega)
    have hpair_pos : ∀ n : ℕ,
        f ((n : ℤ), 0) = ((n : ℤ), 0) ∧ f ((n : ℤ), 1) = ((n : ℤ), 1) ∧
        f ((n : ℤ) + 1, 0) = ((n : ℤ) + 1, 0) ∧ f ((n : ℤ) + 1, 1) = ((n : ℤ) + 1, 1) := by
      intro n; induction n with
      | zero => exact ⟨h00, h01, h10, h11⟩
      | succ n ih =>
          obtain ⟨c0, c1⟩ := hstep (n : ℤ) 0 ih.1 ih.2.1 ih.2.2.1 ih.2.2.2
          have e : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by omega
          have e2 : ((n + 1 : ℕ) : ℤ) + 1 = (n : ℤ) + 2 := by omega
          rw [e2]; rw [e]; exact ⟨ih.2.2.1, ih.2.2.2, c0, c1⟩
    have hpair_neg : ∀ n : ℕ,
        f (-(n : ℤ), 0) = (-(n : ℤ), 0) ∧ f (-(n : ℤ), 1) = (-(n : ℤ), 1) ∧
        f (-(n : ℤ) + 1, 0) = (-(n : ℤ) + 1, 0) ∧ f (-(n : ℤ) + 1, 1) = (-(n : ℤ) + 1, 1) := by
      intro n; induction n with
      | zero => exact ⟨h00, h01, h10, h11⟩
      | succ n ih =>
          obtain ⟨c0, c1⟩ := hstepL (-(n : ℤ)) 0 ih.1 ih.2.1 ih.2.2.1 ih.2.2.2
          have e1 : -((n + 1 : ℕ) : ℤ) = -(n : ℤ) - 1 := by omega
          have e2 : -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) := by omega
          rw [e2, e1]; exact ⟨c0, c1, ih.1, ih.2.1⟩
    have hrow01 : ∀ x : ℤ, f (x, 0) = (x, 0) ∧ f (x, 1) = (x, 1) := by
      intro x
      by_cases hx : 0 ≤ x
      · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hx
        exact ⟨(hpair_pos n).1, (hpair_pos n).2.1⟩
      · have hn : x = -((-x).toNat : ℤ) := by omega
        rw [hn]; exact ⟨(hpair_neg (-x).toNat).1, (hpair_neg (-x).toNat).2.1⟩
    have hup : ∀ n : ℕ, ∀ x : ℤ,
        f (x, (n : ℤ)) = (x, (n : ℤ)) ∧ f (x, (n : ℤ) + 1) = (x, (n : ℤ) + 1) := by
      intro n; induction n with
      | zero => intro x; exact hrow01 x
      | succ n ih =>
          intro x
          have hc := hstepU x (n : ℤ) (ih x).1 (ih (x + 1)).1 (ih x).2 (ih (x + 1)).2
          have e1 : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by omega
          have e2 : ((n + 1 : ℕ) : ℤ) + 1 = (n : ℤ) + 2 := by omega
          rw [e2, e1]; exact ⟨(ih x).2, hc⟩
    have hdown : ∀ n : ℕ, ∀ x : ℤ,
        f (x, -(n : ℤ)) = (x, -(n : ℤ)) ∧ f (x, -(n : ℤ) + 1) = (x, -(n : ℤ) + 1) := by
      intro n; induction n with
      | zero => intro x; exact hrow01 x
      | succ n ih =>
          intro x
          have hc := hstepD x (-(n : ℤ)) (ih x).1 (ih (x + 1)).1 (ih x).2 (ih (x + 1)).2
          have e1 : -((n + 1 : ℕ) : ℤ) = -(n : ℤ) - 1 := by omega
          have e2 : -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) := by omega
          rw [e2, e1]; exact ⟨hc, (ih x).1⟩
    rintro ⟨x, y⟩
    by_cases hy : 0 ≤ y
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hy; exact (hup n x).1
    · have hn : y = -((-y).toNat : ℤ) := by omega
      rw [hn]; exact (hdown (-y).toNat x).1
  have he1 : neighbors (0, 0) (s (1, 0)) :=
    hs0 ▸ (hsnb (0, 0) (1, 0)).mp (by rw [neighbors_iff]; omega)
  have he2 : neighbors (0, 0) (s (0, 1)) :=
    hs0 ▸ (hsnb (0, 0) (0, 1)).mp (by rw [neighbors_iff]; omega)
  have h12 : s (1, 0) ≠ s (0, 1) := fun h => by
    have := Prod.ext_iff.mp (hsinj h); dsimp at this; omega
  have hnotopp : s (1, 0) + s (0, 1) ≠ (0, 0) := by
    intro hopp
    have hc1 : neighbors (s (1, 0)) (s (1, 1)) :=
      (hsnb (1, 0) (1, 1)).mp (by rw [neighbors_iff]; omega)
    have hc2 : neighbors (s (0, 1)) (s (1, 1)) :=
      (hsnb (0, 1) (1, 1)).mp (by rw [neighbors_iff]; omega)
    have hc0 : s (1, 1) ≠ (0, 0) := hs0 ▸ fun h => by
      have := Prod.ext_iff.mp (hsinj h); dsimp at this; omega
    simp only [neighbors_iff] at he1 hc1 hc2
    simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, ne_eq] at hopp hc0
    rcases he1 with ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩
    · have hb : (s (0, 1)).1 = -1 ∧ (s (0, 1)).2 = 0 := by omega
      have h1 : (s (1, 1)).1 = 2 ∨ (s (1, 1)).1 = 0 ∨ (s (1, 1)).1 = 1 := by omega
      have h2 : (s (1, 1)).1 = -2 ∨ (s (1, 1)).1 = 0 ∨ (s (1, 1)).1 = -1 := by omega
      have hx0 : (s (1, 1)).1 = 0 := by omega
      have hy0 : (s (1, 1)).2 = 0 := by omega
      exact hc0 ⟨hx0, hy0⟩
    · have hb : (s (0, 1)).1 = 1 ∧ (s (0, 1)).2 = 0 := by omega
      have hx0 : (s (1, 1)).1 = 0 := by rcases hc1 with _ | _ | _ | _ <;> omega
      have hy0 : (s (1, 1)).2 = 0 := by omega
      exact hc0 ⟨hx0, hy0⟩
    · have hb : (s (0, 1)).1 = 0 ∧ (s (0, 1)).2 = -1 := by omega
      have hy0 : (s (1, 1)).2 = 0 := by rcases hc1 with _ | _ | _ | _ <;> omega
      have hx0 : (s (1, 1)).1 = 0 := by omega
      exact hc0 ⟨hx0, hy0⟩
    · have hb : (s (0, 1)).1 = 0 ∧ (s (0, 1)).2 = 1 := by omega
      have hy0 : (s (1, 1)).2 = 0 := by rcases hc1 with _ | _ | _ | _ <;> omega
      have hx0 : (s (1, 1)).1 = 0 := by omega
      exact hc0 ⟨hx0, hy0⟩
  obtain ⟨i, hi, hi1, hi2⟩ : ∃ i < 8, turn i (1, 0) = s (1, 0) ∧ turn i (0, 1) = s (0, 1) := by
    have l8 : ∀ {k : ℕ}, 8 - k = (7 - k) + 1 → k < 8 := fun h => Nat.lt_of_sub_eq_succ h
    have mk_t : ∀ (k : ℕ) (hk : k < 8) (p q : Point),
        turn k (1, 0) = p → p.1 = (s (1, 0)).1 ∧ p.2 = (s (1, 0)).2 →
        turn k (0, 1) = q → q.1 = (s (0, 1)).1 ∧ q.2 = (s (0, 1)).2 →
        ∃ i < 8, turn i (1, 0) = s (1, 0) ∧ turn i (0, 1) = s (0, 1) :=
      fun k hk _ _ e1 h1 e2 h2 =>
        ⟨k, hk, e1.trans (Prod.ext h1.1 h1.2), e2.trans (Prod.ext h2.1 h2.2)⟩
    have bad_eq : ∀ {x1 x2 y1 y2 : ℤ}, (s (1, 0)).1 = x1 → (s (1, 0)).2 = x2 →
        (s (0, 1)).1 = y1 → (s (0, 1)).2 = y2 → x1 = y1 → x2 = y2 → False :=
      fun a1 a2 b1 b2 e1 e2 => h12 (Prod.ext (a1.trans (e1.trans b1.symm)) (a2.trans (e2.trans b2.symm)))
    have bad_op : ∀ {x1 x2 y1 y2 : ℤ}, (s (1, 0)).1 = x1 → (s (1, 0)).2 = x2 →
        (s (0, 1)).1 = y1 → (s (0, 1)).2 = y2 → x1 + y1 = 0 → x2 + y2 = 0 → False :=
      fun a1 a2 b1 b2 e1 e2 => hnotopp (Prod.ext
        (show (s (1, 0)).1 + (s (0, 1)).1 = 0 by rw [a1, b1]; exact e1)
        (show (s (1, 0)).2 + (s (0, 1)).2 = 0 by rw [a2, b2]; exact e2))
    rw [neighbors_iff] at he1 he2
    dsimp only at he1 he2
    rcases he1 with ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
    rcases he2 with ⟨b1, b2⟩ | ⟨b1, b2⟩ | ⟨b1, b2⟩ | ⟨b1, b2⟩
    · exact False.elim (bad_eq a1 a2 b1 b2 rfl rfl)
    · exact False.elim (bad_op a1 a2 b1 b2 rfl rfl)
    · exact mk_t 0 (l8 rfl) (1, 0) (0, 1) rfl ⟨a1.symm, a2.symm⟩ rfl ⟨b1.symm, b2.symm⟩
    · exact mk_t 4 (l8 rfl) (1, 0) (0, -1) rfl ⟨a1.symm, a2.symm⟩ rfl ⟨b1.symm, b2.symm⟩
    · exact False.elim (bad_op a1 a2 b1 b2 rfl rfl)
    · exact False.elim (bad_eq a1 a2 b1 b2 rfl rfl)
    · exact mk_t 2 (l8 rfl) (-1, 0) (0, 1) rfl ⟨a1.symm, a2.symm⟩ rfl ⟨b1.symm, b2.symm⟩
    · exact mk_t 6 (l8 rfl) (-1, 0) (0, -1) rfl ⟨a1.symm, a2.symm⟩ rfl ⟨b1.symm, b2.symm⟩
    · exact mk_t 1 (l8 rfl) (0, 1) (1, 0) rfl ⟨a1.symm, a2.symm⟩ rfl ⟨b1.symm, b2.symm⟩
    · exact mk_t 3 (l8 rfl) (0, 1) (-1, 0) rfl ⟨a1.symm, a2.symm⟩ rfl ⟨b1.symm, b2.symm⟩
    · exact False.elim (bad_eq a1 a2 b1 b2 rfl rfl)
    · exact False.elim (bad_op a1 a2 b1 b2 rfl rfl)
    · exact mk_t 5 (l8 rfl) (0, -1) (1, 0) rfl ⟨a1.symm, a2.symm⟩ rfl ⟨b1.symm, b2.symm⟩
    · exact mk_t 7 (l8 rfl) (0, -1) (-1, 0) rfl ⟨a1.symm, a2.symm⟩ rfl ⟨b1.symm, b2.symm⟩
    · exact False.elim (bad_op a1 a2 b1 b2 rfl rfl)
    · exact False.elim (bad_eq a1 a2 b1 b2 rfl rfl)
  refine ⟨i, hi, o, fun p => ?_⟩
  let f : Point → Point := fun q => turn (invTurn i) (s q)
  have hfinj : Function.Injective f := fun a b h => hsinj (by
    have := congrArg (turn i) h; rwa [invTurn_turn hi, invTurn_turn hi] at this)
  have hfnb : ∀ a b, neighbors a b ↔ neighbors (f a) (f b) := fun a b =>
    (hsnb a b).trans (turn_neighbors (invTurn_lt hi) _ _).symm
  have hf00 : f (0, 0) = (0, 0) := by dsimp [f]; rw [hs0, turn_zero_pt]
  have hf10 : f (1, 0) = (1, 0) := by dsimp [f]; rw [← hi1, turn_invTurn hi]
  have hf01 : f (0, 1) = (0, 1) := by dsimp [f]; rw [← hi2, turn_invTurn hi]
  have hfp : turn (invTurn i) (s p) = p := rigid f hfinj hfnb hf00 hf10 hf01 p
  have hsp : s p = turn i p := by conv_rhs => rw [← hfp]; rw [invTurn_turn hi]
  ext <;> (have := Prod.ext_iff.mp hsp; simp only [s, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] at this ⊢; omega)

lemma image_square_affine (i : ℕ) (hi : i < 8) (sh : Point) :
    ∃ δ : Point,
      (∀ p q : Point, q ∈ square p ↔ affineIsom i hi sh q ∈ square (affineIsom i hi sh p + δ)) ∧
      (∀ p q : Point, neighbors p q ↔
        neighbors (affineIsom i hi sh p + δ) (affineIsom i hi sh q + δ)) ∧
      Function.Injective (fun p : Point => affineIsom i hi sh p + δ) := by
  have hδ : ∃ δ : Point, ∀ p q : Point,
      q ∈ square p ↔ turn i q ∈ square (turn i p + δ) := by
    have msq : ∀ a b : Point, (b ∈ square a) ↔
        ((b.1 = a.1 ∨ b.1 = a.1 + 1) ∧ (b.2 = a.2 ∨ b.2 = a.2 + 1)) := fun _ _ => Iff.rfl
    have hpos : ∀ z a : ℤ, (z = a ∨ z = a + 1) ↔ (z = a + 0 ∨ z = a + 0 + 1) := fun z a => by
      simp only [add_zero]
    have hneg : ∀ z a : ℤ, (z = a ∨ z = a + 1) ↔ (-z = -a + -1 ∨ -z = -a + -1 + 1) := fun z a =>
      ⟨fun h => by rcases h with rfl | rfl; exact Or.inr (by omega); exact Or.inl (by omega),
       fun h => by rcases h with h | h; exact Or.inr (by omega); exact Or.inl (by omega)⟩
    simp only [msq, turn_def, Prod.fst_add, Prod.snd_add]
    by_cases hs : i % 2 = 0 <;> cases i.testBit 1 <;> cases i.testBit 2
    · exact ⟨(0, 0), fun p q => by simp only [hs, ↓reduceIte, Bool.false_eq_true, ← hpos]⟩
    · exact ⟨(0, -1), fun p q => by simp only [hs, ↓reduceIte, Bool.false_eq_true, ← hpos, ← hneg]⟩
    · exact ⟨(-1, 0), fun p q => by simp only [hs, ↓reduceIte, Bool.false_eq_true, ← hpos, ← hneg]⟩
    · exact ⟨(-1, -1), fun p q => by simp only [hs, ↓reduceIte, ← hneg]⟩
    · exact ⟨(0, 0), fun p q => by simp only [hs, ↓reduceIte, Bool.false_eq_true, ← hpos]; exact and_comm⟩
    · exact ⟨(0, -1), fun p q => by simp only [hs, ↓reduceIte, Bool.false_eq_true, ← hpos, ← hneg]; exact and_comm⟩
    · exact ⟨(-1, 0), fun p q => by simp only [hs, ↓reduceIte, Bool.false_eq_true, ← hpos, ← hneg]; exact and_comm⟩
    · exact ⟨(-1, -1), fun p q => by simp only [hs, ↓reduceIte, ← hneg]; exact and_comm⟩
  rcases hδ with ⟨δ, hδ⟩
  refine ⟨δ, fun p q => ?_, fun p q => ?_, fun p q h => ?_⟩
  · rw [hδ]
    have sh1 : ∀ z a s : ℤ, (z = a ∨ z = a + 1) ↔ (z + s = a + s ∨ z + s = a + s + 1) :=
      fun z a s => by rw [add_right_comm a s 1, add_left_inj, add_left_inj]
    exact and_congr
      ((sh1 _ _ sh.1).trans (by simp only [affineIsom, Equiv.coe_fn_mk, Prod.fst_add, add_right_comm _ δ.1 sh.1]))
      ((sh1 _ _ sh.2).trans (by simp only [affineIsom, Equiv.coe_fn_mk, Prod.snd_add, add_right_comm _ δ.2 sh.2]))
  · exact (affineIsom_neighbors hi sh p q).trans (neighbors_add_right _ _ δ).symm
  · apply (affineIsom i hi sh).injective; exact add_right_cancel h

/-- Normalize any valid placement of `rootFace` to `rootSquare` via a grid isometry! -/
lemma normalize_root {o : Point} {c : Vertex → Point}
    (hbij : Set.BijOn c {u | onFace u rootFace} (square o))
    (hadj : ∀ u w, onFace u rootFace → onFace w rootFace →
      (cubeAdjacent u w ↔ neighbors (c u) (c w))) :
    ∃ (t : Point ≃ Point) (tSq : Point ≃ Point),
      (∀ p q, neighbors p q ↔ neighbors (t p) (t q)) ∧
      (∀ p q, neighbors p q ↔ neighbors (tSq p) (tSq q)) ∧
      (∀ p q, q ∈ square p ↔ t q ∈ square (tSq p)) ∧
      tSq o = (0, 0) ∧
      ∀ u, onFace u rootFace → t (c u) = rootSquare.corner (natOfVtx u) := by
  let v00 : Vertex := vtxOfNat 0
  let v10 : Vertex := vtxOfNat 1
  let v01 : Vertex := vtxOfNat 2
  let v11 : Vertex := vtxOfNat 3
  have on00 : onFace v00 rootFace := (containsCorner_iff rootFace 0).mp (by rw [faceWord_rootFace]; rfl)
  have on10 : onFace v10 rootFace := (containsCorner_iff rootFace 1).mp (by rw [faceWord_rootFace]; rfl)
  have on01 : onFace v01 rootFace := (containsCorner_iff rootFace 2).mp (by rw [faceWord_rootFace]; rfl)
  have on11 : onFace v11 rootFace := (containsCorner_iff rootFace 3).mp (by rw [faceWord_rootFace]; rfl)
  have h00 := hbij.mapsTo on00; have h10 := hbij.mapsTo on10
  have h01 := hbij.mapsTo on01; have h11 := hbij.mapsTo on11
  have nb10 : neighbors (c v00) (c v10) := (hadj v00 v10 on00 on10).mp ((cubeStep_iff 0 1).mp rfl)
  have nb01 : neighbors (c v00) (c v01) := (hadj v00 v01 on00 on01).mp ((cubeStep_iff 0 2).mp rfl)
  have ne10_01 : c v10 ≠ c v01 := fun h => by
    have := hbij.injOn on10 on01 h
    have := congrFun this 0; dsimp [v10, v01, vtxOfNat] at this; cases this
  have ne11_00 : c v11 ≠ c v00 := fun h => by
    have := hbij.injOn on11 on00 h
    have := congrFun this 0; dsimp [v11, v00, vtxOfNat] at this; cases this
  -- Choose `i < 8` mapping `c v10 - c v00 ↦ (1, 0)` and `c v01 - c v00 ↦ (0, 1)`!
  obtain ⟨i, hi, hi10, hi01, hi11⟩ :
      ∃ i < 8,
        turn i (c v10 - c v00) = (1, 0) ∧
        turn i (c v01 - c v00) = (0, 1) ∧
        turn i (c v11 - c v00) = (1, 1) := by
    have sq_nb : ∀ {p : Point}, p ∈ square o → neighbors (c v00) p →
        (p.1 = (c v00).1 ∧ p.2 = 2 * o.2 + 1 - (c v00).2) ∨
        (p.2 = (c v00).2 ∧ p.1 = 2 * o.1 + 1 - (c v00).1) := by
      intro p hp hnb
      rcases square_edge_dir h00 hp hnb with
        ⟨_, ux, vx, ⟨uy, vy⟩ | ⟨uy, vy⟩⟩ | ⟨_, ux, vx, ⟨uy, vy⟩ | ⟨uy, vy⟩⟩ |
        ⟨_, uy, vy, ⟨ux, vx⟩ | ⟨ux, vx⟩⟩ | ⟨_, uy, vy, ⟨ux, vx⟩ | ⟨ux, vx⟩⟩
      · exact Or.inl ⟨vx.trans ux.symm, by omega⟩
      · exact Or.inl ⟨vx.trans ux.symm, by omega⟩
      · exact Or.inl ⟨vx.trans ux.symm, by omega⟩
      · exact Or.inl ⟨vx.trans ux.symm, by omega⟩
      · exact Or.inr ⟨vy.trans uy.symm, by omega⟩
      · exact Or.inr ⟨vy.trans uy.symm, by omega⟩
      · exact Or.inr ⟨vy.trans uy.symm, by omega⟩
      · exact Or.inr ⟨vy.trans uy.symm, by omega⟩
    have c10 := sq_nb h10 nb10
    have c01 := sq_nb h01 nb01
    have h11_eq : c v11 = (2 * o.1 + 1 - (c v00).1, 2 * o.2 + 1 - (c v00).2) := by
      have h10_ne : c v11 ≠ c v10 := fun h => by
        have := congrFun (hbij.injOn on11 on10 h) 1
        dsimp [v11, v10, vtxOfNat] at this; cases this
      have h01_ne : c v11 ≠ c v01 := fun h => by
        have := congrFun (hbij.injOn on11 on01 h) 0
        dsimp [v11, v01, vtxOfNat] at this; cases this
      have fourth : ∀ {x0 y0 x1 y1 : ℤ},
          (x0 = o.1 ∨ x0 = o.1 + 1) → (y0 = o.2 ∨ y0 = o.2 + 1) →
          (x1 = o.1 ∨ x1 = o.1 + 1) → (y1 = o.2 ∨ y1 = o.2 + 1) →
          ¬ (x1 = x0 ∧ y1 = y0) →
          ¬ (x1 = x0 ∧ y1 = 2 * o.2 + 1 - y0) →
          ¬ (x1 = 2 * o.1 + 1 - x0 ∧ y1 = y0) →
          x1 = 2 * o.1 + 1 - x0 ∧ y1 = 2 * o.2 + 1 - y0 := by
        rintro x0 y0 x1 y1 (rfl | rfl) (rfl | rfl) (rfl | rfl) (rfl | rfl) e0 e1 e2 <;> omega
      rcases c10 with ⟨x1, y1⟩ | ⟨y1, x1⟩
      · rcases c01 with ⟨u1, u2⟩ | ⟨u2, u1⟩
        · exact False.elim (ne10_01 (Prod.ext (x1.trans u1.symm) (y1.trans u2.symm)))
        · obtain ⟨r1, r2⟩ := fourth h00.1 h00.2 h11.1 h11.2
            (fun ⟨a, b⟩ => ne11_00 (Prod.ext a b))
            (fun ⟨a, b⟩ => h10_ne (Prod.ext (a.trans x1.symm) (b.trans y1.symm)))
            (fun ⟨a, b⟩ => h01_ne (Prod.ext (a.trans u1.symm) (b.trans u2.symm)))
          exact Prod.ext r1 r2
      · rcases c01 with ⟨u1, u2⟩ | ⟨u2, u1⟩
        · obtain ⟨r1, r2⟩ := fourth h00.1 h00.2 h11.1 h11.2
            (fun ⟨a, b⟩ => ne11_00 (Prod.ext a b))
            (fun ⟨a, b⟩ => h01_ne (Prod.ext (a.trans u1.symm) (b.trans u2.symm)))
            (fun ⟨a, b⟩ => h10_ne (Prod.ext (a.trans x1.symm) (b.trans y1.symm)))
          exact Prod.ext r1 r2
        · exact False.elim (ne10_01 (Prod.ext (x1.trans u1.symm) (y1.trans u2.symm)))
    have h01_d : ∀ {dx dy : ℤ}, c v10 - c v00 = (dx, dy) →
        ((c v01).1 = (c v00).1 ∧ (c v01).2 = 2 * o.2 + 1 - (c v00).2 → c v01 - c v00 = (0, 2 * o.2 + 1 - 2 * (c v00).2)) ∧
        ((c v01).2 = (c v00).2 ∧ (c v01).1 = 2 * o.1 + 1 - (c v00).1 → c v01 - c v00 = (2 * o.1 + 1 - 2 * (c v00).1, 0)) :=
      fun _ => ⟨fun ⟨u1, u2⟩ => Prod.ext (by show (c v01).1 - (c v00).1 = 0; omega)
                  (by show (c v01).2 - (c v00).2 = _; omega),
                fun ⟨u2, u1⟩ => Prod.ext (by show (c v01).1 - (c v00).1 = _; omega)
                  (by show (c v01).2 - (c v00).2 = 0; omega)⟩
    have d11 : c v11 - c v00 = (2 * o.1 + 1 - 2 * (c v00).1, 2 * o.2 + 1 - 2 * (c v00).2) :=
      Prod.ext (by show (c v11).1 - (c v00).1 = _; rw [h11_eq]; dsimp; omega)
               (by show (c v11).2 - (c v00).2 = _; rw [h11_eq]; dsimp; omega)
    have d10_d01 :
        (c v10 - c v00 = (0, 2 * o.2 + 1 - 2 * (c v00).2) ∧
         c v01 - c v00 = (2 * o.1 + 1 - 2 * (c v00).1, 0)) ∨
        (c v10 - c v00 = (2 * o.1 + 1 - 2 * (c v00).1, 0) ∧
         c v01 - c v00 = (0, 2 * o.2 + 1 - 2 * (c v00).2)) := by
      rcases c10 with ⟨x1, y1⟩ | ⟨y1, x1⟩
      · have e10 : c v10 - c v00 = (0, 2 * o.2 + 1 - 2 * (c v00).2) :=
          Prod.ext (by show (c v10).1 - (c v00).1 = 0; omega) (by show (c v10).2 - (c v00).2 = _; omega)
        rcases c01 with ⟨u1, u2⟩ | ⟨u2, u1⟩
        · exact False.elim (ne10_01 (Prod.ext (x1.trans u1.symm) (y1.trans u2.symm)))
        · exact Or.inl ⟨e10, (h01_d e10).2 ⟨u2, u1⟩⟩
      · have e10 : c v10 - c v00 = (2 * o.1 + 1 - 2 * (c v00).1, 0) :=
          Prod.ext (by show (c v10).1 - (c v00).1 = _; omega) (by show (c v10).2 - (c v00).2 = 0; omega)
        rcases c01 with ⟨u1, u2⟩ | ⟨u2, u1⟩
        · exact Or.inr ⟨e10, (h01_d e10).1 ⟨u1, u2⟩⟩
        · exact False.elim (ne10_01 (Prod.ext (x1.trans u1.symm) (y1.trans u2.symm)))
    have sx : 2 * o.1 + 1 - 2 * (c v00).1 = 1 ∨ 2 * o.1 + 1 - 2 * (c v00).1 = -1 := by
      change ((c v00).1 = o.1 ∨ (c v00).1 = o.1 + 1) ∧ _ at h00
      rcases h00.1 with h | h <;> rw [h] <;> [exact Or.inl (by omega); exact Or.inr (by omega)]
    have sy : 2 * o.2 + 1 - 2 * (c v00).2 = 1 ∨ 2 * o.2 + 1 - 2 * (c v00).2 = -1 := by
      change _ ∧ ((c v00).2 = o.2 ∨ (c v00).2 = o.2 + 1) at h00
      rcases h00.2 with h | h <;> rw [h] <;> [exact Or.inl (by omega); exact Or.inr (by omega)]
    have l8 : ∀ {k : ℕ}, 8 - k = (7 - k) + 1 → k < 8 := fun h => Nat.lt_of_sub_eq_succ h
    rcases sx with ex | ex <;> rcases sy with ey | ey <;>
      rcases d10_d01 with ⟨e10, e01⟩ | ⟨e10, e01⟩ <;>
      rw [e10, e01, d11, ex, ey]
    · exact ⟨1, l8 rfl, rfl, rfl, rfl⟩
    · exact ⟨0, l8 rfl, rfl, rfl, rfl⟩
    · exact ⟨3, l8 rfl, rfl, rfl, rfl⟩
    · exact ⟨4, l8 rfl, rfl, rfl, rfl⟩
    · exact ⟨5, l8 rfl, rfl, rfl, rfl⟩
    · exact ⟨2, l8 rfl, rfl, rfl, rfl⟩
    · exact ⟨7, l8 rfl, rfl, rfl, rfl⟩
    · exact ⟨6, l8 rfl, rfl, rfl, rfl⟩
  let t := affineIsom i hi (-turn i (c v00))
  have ht_apply : ∀ p : Point, t p = turn i (p - c v00) := by
    intro p; ext <;> simp only [t, affineIsom, Equiv.coe_fn_mk, turn_sub hi,
      Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg] <;> omega
  obtain ⟨δ, hsq, _hnbSq, _⟩ := image_square_affine i hi (-turn i (c v00))
  let tSq : Point ≃ Point := affineIsom i hi (-turn i (c v00) + δ)
  have htSq_eq : ∀ p, tSq p = t p + δ := fun p => by
    ext <;> simp only [tSq, t, affineIsom, Equiv.coe_fn_mk, Prod.fst_add, Prod.snd_add] <;> omega
  have hsq' : ∀ p q, q ∈ square p ↔ t q ∈ square (tSq p) := fun p q => by rw [htSq_eq]; exact hsq p q
  refine ⟨t, tSq, affineIsom_neighbors hi _, affineIsom_neighbors hi _, hsq', ?_, ?_⟩
  · have m00 : ((0 : ℤ), (0 : ℤ)) ∈ square (tSq o) := by
      have h1 := (hsq' o (c v00)).mp h00
      have h2 : t (c v00) = (0, 0) := by rw [ht_apply, sub_self]; exact turn_zero_pt i
      rwa [h2] at h1
    have m11 : ((1 : ℤ), (1 : ℤ)) ∈ square (tSq o) := by
      have h1 := (hsq' o (c v11)).mp h11
      have h2 : t (c v11) = (1, 1) := by rw [ht_apply, hi11]
      rwa [h2] at h1
    simp only [square, Set.mem_ofPred] at m00 m11
    ext <;> omega
  · intro u hu
    have hon : u 2 = false ∧ u 3 = false :=
      ⟨hu 2 false rfl, hu 3 false rfl⟩
    have hcases : u = v00 ∨ u = v10 ∨ u = v01 ∨ u = v11 := by
      rcases h0 : u 0 <;> rcases h1 : u 1
      · exact Or.inl (by funext k; fin_cases k <;> simp [v00, vtxOfNat, nat_testBit_eq, h0, h1, hon.1, hon.2])
      · exact Or.inr (Or.inr (Or.inl (by funext k; fin_cases k <;> simp [v01, vtxOfNat, nat_testBit_eq, h0, h1, hon.1, hon.2])))
      · exact Or.inr (Or.inl (by funext k; fin_cases k <;> simp [v10, vtxOfNat, nat_testBit_eq, h0, h1, hon.1, hon.2]))
      · exact Or.inr (Or.inr (Or.inr (by funext k; fin_cases k <;> simp [v11, vtxOfNat, nat_testBit_eq, h0, h1, hon.1, hon.2])))
    rcases hcases with rfl | rfl | rfl | rfl
    · rw [ht_apply, sub_self, natOfVtx_vtxOfNat (by omega : 0 < 16)]; exact turn_zero_pt i
    · rw [ht_apply, hi10, natOfVtx_vtxOfNat (by omega : 1 < 16)]; rfl
    · rw [ht_apply, hi01, natOfVtx_vtxOfNat (by omega : 2 < 16)]; rfl
    · rw [ht_apply, hi11, natOfVtx_vtxOfNat (by omega : 3 < 16)]; rfl

lemma nodup_eraseDups_aux : ∀ (n : ℕ) (l : List ℕ), l.length ≤ n → l.eraseDups.Nodup
  | 0, l, hl => by cases l with | nil => exact List.nodup_nil | cons _ _ => simp at hl
  | n + 1, [], _ => List.nodup_nil
  | n + 1, a :: t, hl => by
      simp only [List.length_cons] at hl
      rw [List.eraseDups_cons, List.nodup_cons]
      have hlen : (t.filter (fun b => !b == a)).length ≤ n :=
        le_trans (List.length_filter_le _ _) (by omega)
      refine ⟨fun h => ?_, nodup_eraseDups_aux n _ hlen⟩
      have hsub : ∀ {x : ℕ} {xs : List ℕ}, x ∈ xs.eraseDups → x ∈ xs := fun h =>
        List.mem_eraseDups.mp h
      have := (List.mem_filter.mp (hsub h)).2
      simp at this

lemma nodup_eraseDups_nat (l : List ℕ) : l.eraseDups.Nodup :=
  nodup_eraseDups_aux l.length l le_rfl

lemma exists_min?_of_ne_nil {α : Type*} [LinearOrder α] {l : List α} (hl : l ≠ []) :
    ∃ m : α, l.min? = some m := by
  cases l with
  | nil => contradiction
  | cons a t => exact ⟨t.foldl min a, List.min?_cons'⟩

lemma min?_le_of_mem_gen {α : Type*} [LinearOrder α] {l : List α} {m x : α}
    (hm : l.min? = some m) (hx : x ∈ l) : m ≤ x := by
  have hfold : ∀ (ts : List α) (a : α),
      ts.foldl min a ≤ a ∧ ∀ y ∈ ts, ts.foldl min a ≤ y := by
    intro ts; induction ts with
    | nil => intro a; exact ⟨le_rfl, fun _ h => by cases h⟩
    | cons b rest ih =>
        intro a; simp only [List.foldl_cons, List.mem_cons]
        obtain ⟨h1, h2⟩ := ih (min a b)
        refine ⟨le_trans h1 (min_le_left a b), fun y hy => ?_⟩
        rcases hy with rfl | hy
        · exact le_trans h1 (min_le_right a y)
        · exact h2 y hy
  rcases l with _ | ⟨a, t⟩
  · cases hx
  · rw [List.min?_cons', Option.some.injEq] at hm
    rcases List.mem_cons.mp hx with hxa | hxt
    · rw [← hm, hxa]; exact (hfold t a).1
    · rw [← hm]; exact (hfold t a).2 x hxt

/-- Characterization of `eraseDups.mergeSort` equality on `List ℕ` by membership! -/
lemma eraseDups_mergeSort_eq_iff (l₁ l₂ : List ℕ) :
    l₁.eraseDups.mergeSort = l₂.eraseDups.mergeSort ↔ ∀ x : ℕ, x ∈ l₁ ↔ x ∈ l₂ := by
  have hmem : ∀ (l : List ℕ) (x : ℕ), x ∈ l.eraseDups.mergeSort ↔ x ∈ l := fun l x =>
    (List.mem_mergeSort).trans List.mem_eraseDups
  constructor
  · intro heq x
    rw [← hmem l₁ x, heq, hmem l₂ x]
  · intro h
    have hnd₁ : l₁.eraseDups.mergeSort.Nodup :=
      (List.mergeSort_perm l₁.eraseDups _).nodup_iff.mpr (nodup_eraseDups_nat l₁)
    have hnd₂ : l₂.eraseDups.mergeSort.Nodup :=
      (List.mergeSort_perm l₂.eraseDups _).nodup_iff.mpr (nodup_eraseDups_nat l₂)
    have hperm : l₁.eraseDups.mergeSort.Perm l₂.eraseDups.mergeSort :=
      (List.perm_ext_iff_of_nodup hnd₁ hnd₂).mpr fun x => by rw [hmem, hmem, h]
    have hpw : ∀ l : List ℕ, l.mergeSort.Pairwise (· ≤ ·) := fun l => by
      have hp := List.pairwise_mergeSort (le := fun a b : ℕ => a ≤ b)
        (fun a b c hab hbc => decide_eq_true (le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
        (fun a b => by
          rw [Bool.or_eq_true]
          exact (le_total a b).imp decide_eq_true decide_eq_true) l
      exact hp.imp fun h => of_decide_eq_true h
    exact hperm.eq_of_pairwise (fun _ _ _ _ => le_antisymm) (hpw _) (hpw _)

lemma list_min?_shift (l : List ℤ) (hl : l ≠ []) (c : ℤ) :
    (l.map (· + c)).min?.getD 0 = l.min?.getD 0 + c := by
  cases l with
  | nil => contradiction
  | cons a t =>
      have hfold : ∀ (ts : List ℤ) (x : ℤ),
          (ts.map (· + c)).foldl min (x + c) = ts.foldl min x + c := by
        intro ts; induction ts with
        | nil => intro x; rfl
        | cons b rest ih =>
            intro x; simp only [List.map_cons, List.foldl_cons]
            have : min (x + c) (b + c) = min x b + c := by omega
            rw [this, ih]
      simp only [List.map_cons, List.min?_cons', Option.getD_some, hfold]

lemma list_min?_le_of_mem {l : List ℤ} {x : ℤ} (hx : x ∈ l) :
    l.min?.getD 0 ≤ x := by
  obtain ⟨m, hm⟩ := exists_min?_of_ne_nil (List.ne_nil_of_mem hx)
  rw [hm]; exact min?_le_of_mem_gen hm hx

def segCode (segs : List Segment) (i : ℕ) (p : Point) : ℕ :=
  let pts := (segs.map fun ⟨a, b⟩ => (turn i a, turn i b)).flatMap fun ⟨a, b⟩ => [a, b]
  let ox := (pts.map Prod.fst).min?.getD 0
  let oy := (pts.map Prod.snd).min?.getD 0
  Nat.pair (p.1 - ox).toNat (p.2 - oy).toNat

lemma normalizedKey_mem_iff (segs : List Segment) (i : ℕ) (k : ℕ) :
    k ∈ normalizedKey segs i ↔
      ∃ p q : Point, ((p, q) ∈ segs ∨ (q, p) ∈ segs) ∧
        k = Nat.pair (min (segCode segs i (turn i p)) (segCode segs i (turn i q)))
                     (max (segCode segs i (turn i p)) (segCode segs i (turn i q))) := by
  change k ∈ (List.map _ (segs.map fun ⟨p, q⟩ => (turn i p, turn i q))).eraseDups.mergeSort ↔ _
  rw [List.mem_mergeSort, List.mem_eraseDups, List.mem_map]
  constructor
  · rintro ⟨⟨a, b⟩, hab, rfl⟩
    rw [List.mem_map] at hab
    rcases hab with ⟨⟨p, q⟩, hpq, heq⟩
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    exact ⟨p, q, Or.inl hpq, rfl⟩
  · rintro ⟨p, q, hpq | hqp, rfl⟩
    · exact ⟨(turn i p, turn i q), List.mem_map_of_mem hpq, rfl⟩
    · refine ⟨(turn i q, turn i p), List.mem_map_of_mem hqp, ?_⟩
      dsimp only [segCode]; rw [min_comm, max_comm]

lemma normalizedKey_congr_sym {s₁ s₂ : List Segment}
    (hsym : ∀ p q : Point, (p, q) ∈ s₁ ∨ (q, p) ∈ s₁ ↔ (p, q) ∈ s₂ ∨ (q, p) ∈ s₂) (i : ℕ) :
    normalizedKey s₁ i = normalizedKey s₂ i := by
  have hpts : ∀ r : Point,
      (r ∈ (s₁.map fun ⟨p, q⟩ => (turn i p, turn i q)).flatMap fun ⟨a, b⟩ => [a, b]) ↔
      (r ∈ (s₂.map fun ⟨p, q⟩ => (turn i p, turn i q)).flatMap fun ⟨a, b⟩ => [a, b]) := by
    intro r
    have hm : ∀ s : List Segment,
        (r ∈ (s.map fun ⟨p, q⟩ => (turn i p, turn i q)).flatMap fun ⟨a, b⟩ => [a, b]) ↔
        ∃ p q, ((p, q) ∈ s ∨ (q, p) ∈ s) ∧ r = turn i p := by
      intro s
      simp only [List.mem_flatMap, List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro ⟨⟨a, b⟩, ⟨⟨p, q⟩, hpq, heq⟩, hr⟩
        simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
        rcases hr with rfl | rfl
        · exact ⟨p, q, Or.inl hpq, rfl⟩
        · exact ⟨q, p, Or.inr hpq, rfl⟩
      · rintro ⟨p, q, hpq | hqp, rfl⟩
        · exact ⟨(turn i p, turn i q), ⟨(p, q), hpq, rfl⟩, Or.inl rfl⟩
        · exact ⟨(turn i q, turn i p), ⟨(q, p), hqp, rfl⟩, Or.inr rfl⟩
    rw [hm s₁, hm s₂]
    exact exists_congr fun p => exists_congr fun q => and_congr_left fun _ => hsym p q
  have hmin_eq : ∀ (l₁ l₂ : List ℤ), (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁.min? = l₂.min? := by
    intro l₁ l₂ h
    by_cases h1 : l₁ = []
    · have h2 : l₂ = [] := List.eq_nil_iff_forall_not_mem.mpr fun x hx =>
        by have := (h x).mpr hx; simp [h1] at this
      simp [h1, h2]
    · have h2 : l₂ ≠ [] := fun he => h1 (List.eq_nil_iff_forall_not_mem.mpr fun x hx =>
        by have := (h x).mp hx; simp [he] at this)
      obtain ⟨m₁, hm₁⟩ := exists_min?_of_ne_nil h1
      obtain ⟨m₂, hm₂⟩ := exists_min?_of_ne_nil h2
      rw [hm₁, hm₂]; congr 1
      have m1_in : m₁ ∈ l₁ := List.min?_mem hm₁
      have m2_in : m₂ ∈ l₂ := List.min?_mem hm₂
      have hle1 : m₁ ≤ m₂ := min?_le_of_mem_gen hm₁ ((h m₂).mpr m2_in)
      have hle2 : m₂ ≤ m₁ := min?_le_of_mem_gen hm₂ ((h m₁).mp m1_in)
      omega
  have hcode : segCode s₁ i = segCode s₂ i := by
    funext r; unfold segCode
    have hox : ((s₁.map fun ⟨p, q⟩ => (turn i p, turn i q)).flatMap (fun ⟨a, b⟩ => [a, b])
        |>.map Prod.fst).min? =
        ((s₂.map fun ⟨p, q⟩ => (turn i p, turn i q)).flatMap (fun ⟨a, b⟩ => [a, b])
        |>.map Prod.fst).min? :=
      hmin_eq _ _ fun x => by simp only [List.mem_map]; exact exists_congr fun r => and_congr_left fun _ => hpts r
    have hoy : ((s₁.map fun ⟨p, q⟩ => (turn i p, turn i q)).flatMap (fun ⟨a, b⟩ => [a, b])
        |>.map Prod.snd).min? =
        ((s₂.map fun ⟨p, q⟩ => (turn i p, turn i q)).flatMap (fun ⟨a, b⟩ => [a, b])
        |>.map Prod.snd).min? :=
      hmin_eq _ _ fun y => by simp only [List.mem_map]; exact exists_congr fun r => and_congr_left fun _ => hpts r
    dsimp only; rw [hox, hoy]
  have hmk : ∀ k, k ∈ normalizedKey s₁ i ↔ k ∈ normalizedKey s₂ i := by
    intro k
    rw [normalizedKey_mem_iff s₁ i k, normalizedKey_mem_iff s₂ i k, hcode]
    exact exists_congr fun p => exists_congr fun q => and_congr_left fun _ => hsym p q
  unfold normalizedKey
  dsimp only
  apply (eraseDups_mergeSort_eq_iff _ _).mpr
  intro k
  have hk := hmk k
  unfold normalizedKey at hk; dsimp only at hk
  simpa only [List.mem_mergeSort, List.mem_eraseDups] using hk

lemma normalizedKey_translate {segs : List Segment} (hne : segs ≠ [])
    (i : ℕ) (hi : i < 8) (o : Point) :
    normalizedKey (segs.map fun ⟨p, q⟩ => (p + o, q + o)) i = normalizedKey segs i := by
  let c := turn i o
  let rot1 := segs.map fun ⟨p, q⟩ => (turn i p, turn i q)
  let rot2 := (segs.map fun ⟨p, q⟩ => (p + o, q + o)).map fun ⟨p, q⟩ => (turn i p, turn i q)
  have hrot : rot2 = rot1.map fun ⟨a, b⟩ => (a + c, b + c) := by
    simp [rot1, rot2, c, List.map_map, Function.comp, turn_add hi]
  let pts1 := rot1.flatMap fun ⟨a, b⟩ => [a, b]
  let pts2 := rot2.flatMap fun ⟨a, b⟩ => [a, b]
  have hpts_ne : pts1 ≠ [] := by
    rcases segs with _ | ⟨⟨p, q⟩, _⟩
    · contradiction
    · simp [pts1, rot1]
  have hpts2 : pts2 = pts1.map (· + c) := by
    dsimp [pts1, pts2]; rw [hrot]
    induction rot1 with
    | nil => rfl
    | cons ab rest ih => rcases ab with ⟨a, b⟩; simp [ih]
  have hox : (pts2.map Prod.fst).min?.getD 0 = (pts1.map Prod.fst).min?.getD 0 + c.1 := by
    have : pts2.map Prod.fst = (pts1.map Prod.fst).map (· + c.1) := by
      rw [hpts2, List.map_map, List.map_map]; rfl
    rw [this]; exact list_min?_shift _ (by simpa using hpts_ne) c.1
  have hoy : (pts2.map Prod.snd).min?.getD 0 = (pts1.map Prod.snd).min?.getD 0 + c.2 := by
    have : pts2.map Prod.snd = (pts1.map Prod.snd).map (· + c.2) := by
      rw [hpts2, List.map_map, List.map_map]; rfl
    rw [this]; exact list_min?_shift _ (by simpa using hpts_ne) c.2
  have hedges_eq :
      let ox1 := (pts1.map Prod.fst).min?.getD 0
      let oy1 := (pts1.map Prod.snd).min?.getD 0
      let ox2 := (pts2.map Prod.fst).min?.getD 0
      let oy2 := (pts2.map Prod.snd).min?.getD 0
      let c1 := fun p : Point => Nat.pair (p.1 - ox1).toNat (p.2 - oy1).toNat
      let c2 := fun p : Point => Nat.pair (p.1 - ox2).toNat (p.2 - oy2).toNat
      (rot2.map fun ⟨p, q⟩ => Nat.pair (min (c2 p) (c2 q)) (max (c2 p) (c2 q))) =
      (rot1.map fun ⟨p, q⟩ => Nat.pair (min (c1 p) (c1 q)) (max (c1 p) (c1 q))) := by
    dsimp only; rw [hox, hoy, hrot, List.map_map]
    congr 1; funext ⟨a, b⟩; dsimp only
    dsimp only [Function.comp]
    have h1 : (a + c).1 - ((pts1.map Prod.fst).min?.getD 0 + c.1) =
        a.1 - (pts1.map Prod.fst).min?.getD 0 := by dsimp; omega
    have h2 : (a + c).2 - ((pts1.map Prod.snd).min?.getD 0 + c.2) =
        a.2 - (pts1.map Prod.snd).min?.getD 0 := by dsimp; omega
    have h3 : (b + c).1 - ((pts1.map Prod.fst).min?.getD 0 + c.1) =
        b.1 - (pts1.map Prod.fst).min?.getD 0 := by dsimp; omega
    have h4 : (b + c).2 - ((pts1.map Prod.snd).min?.getD 0 + c.2) =
        b.2 - (pts1.map Prod.snd).min?.getD 0 := by dsimp; omega
    rw [h1, h2, h3, h4]
  unfold normalizedKey; dsimp only
  exact congrArg (fun l : List ℕ => l.eraseDups.mergeSort) hedges_eq

lemma normalizedKey_turn (segs : List Segment) {i j k : ℕ}
    (hijk : ∀ p, turn i (turn j p) = turn k p) :
    normalizedKey (segs.map fun ⟨p, q⟩ => (turn j p, turn j q)) i = normalizedKey segs k := by
  unfold normalizedKey; dsimp only
  have hrot : ((segs.map fun ⟨p, q⟩ => (turn j p, turn j q)).map
      fun ⟨p, q⟩ => (turn i p, turn i q)) =
      segs.map fun ⟨p, q⟩ => (turn k p, turn k q) := by
    simp [List.map_map, Function.comp, hijk]
  simp only [hrot]

/-- `canonical` is a complete invariant of `congruent` on nonempty edge lists! -/
lemma canonical_eq_iff_congruent {b₁ b₂ : Bonds} {e₁ e₂ : List Segment}
    (hne₁ : e₁ ≠ []) (_hne₂ : e₂ ≠ [])
    (hb₁ : ∀ p q, (p, q) ∈ b₁ ↔ (p, q) ∈ e₁ ∨ (q, p) ∈ e₁)
    (hb₂ : ∀ p q, (p, q) ∈ b₂ ↔ (p, q) ∈ e₂ ∨ (q, p) ∈ e₂) :
    canonical e₁ = canonical e₂ ↔ congruent b₁ b₂ := by
  have min_eq_of_mem : ∀ (l₁ l₂ : List Key),
      l₁ ≠ [] → (∀ k, k ∈ l₁ ↔ k ∈ l₂) → l₁.min?.getD [] = l₂.min?.getD [] := by
    intro l₁ l₂ h1 h
    have h2 : l₂ ≠ [] := fun he => h1 (List.eq_nil_iff_forall_not_mem.mpr fun k hk =>
      by have := (h k).mp hk; simp [he] at this)
    obtain ⟨m₁, hm₁⟩ := exists_min?_of_ne_nil h1
    obtain ⟨m₂, hm₂⟩ := exists_min?_of_ne_nil h2
    rw [hm₁, hm₂]; dsimp
    have le1 : m₁ ≤ m₂ := min?_le_of_mem_gen hm₁ ((h m₂).mpr (List.min?_mem hm₂))
    have le2 : m₂ ≤ m₁ := min?_le_of_mem_gen hm₂ ((h m₁).mp (List.min?_mem hm₁))
    exact le_antisymm le1 le2
  constructor
  · intro hcan
    have hneL : ∀ s : List Segment, (List.range 8).map (normalizedKey s) ≠ [] := by simp
    obtain ⟨m₁, hm₁⟩ := exists_min?_of_ne_nil (hneL e₁)
    obtain ⟨m₂, hm₂⟩ := exists_min?_of_ne_nil (hneL e₂)
    unfold canonical at hcan
    rw [hm₁, hm₂] at hcan; dsimp at hcan
    have mem₁ := List.min?_mem hm₁; have mem₂ := List.min?_mem hm₂
    rw [List.mem_map] at mem₁ mem₂
    rcases mem₁ with ⟨i₁, hi₁, hki₁⟩
    rcases mem₂ with ⟨i₂, hi₂, hki₂⟩
    rw [List.mem_range] at hi₁ hi₂
    have hnkeq : normalizedKey e₁ i₁ = normalizedKey e₂ i₂ := hki₁.trans (hcan.trans hki₂.symm)
    -- Extract the shifts `(ox₁, oy₁)` and `(ox₂, oy₂)` and construct the explicit `affineIsom`!
    let pts₁ := (e₁.map fun ⟨p, q⟩ => (turn i₁ p, turn i₁ q)).flatMap fun ⟨a, b⟩ => [a, b]
    let pts₂ := (e₂.map fun ⟨p, q⟩ => (turn i₂ p, turn i₂ q)).flatMap fun ⟨a, b⟩ => [a, b]
    let o₁ : Point := ((pts₁.map Prod.fst).min?.getD 0, (pts₁.map Prod.snd).min?.getD 0)
    let o₂ : Point := ((pts₂.map Prod.fst).min?.getD 0, (pts₂.map Prod.snd).min?.getD 0)
    let code₁ : Point → ℕ := fun p => Nat.pair (p.1 - o₁.1).toNat (p.2 - o₁.2).toNat
    let code₂ : Point → ℕ := fun p => Nat.pair (p.1 - o₂.1).toNat (p.2 - o₂.2).toNat
    have hi₂' := invTurn_lt hi₂
    obtain ⟨j, hj, hj_eq⟩ := turn_comp hi₂' hi₁
    let sh : Point := turn (invTurn i₂) (o₂ - o₁)
    let t : Point ≃ Point := affineIsom j hj sh
    have ht_rot : ∀ p : Point, turn i₂ (t p) - o₂ = turn i₁ p - o₁ := by
      intro p
      dsimp [t, affineIsom, sh]
      rw [turn_add hi₂, ← hj_eq, invTurn_turn hi₂, invTurn_turn hi₂]
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] <;> omega
    have hge₁ : ∀ {p q : Point}, (p, q) ∈ e₁ ∨ (q, p) ∈ e₁ →
        o₁.1 ≤ (turn i₁ p).1 ∧ o₁.2 ≤ (turn i₁ p).2 := by
      intro p q hpq
      have hmp : turn i₁ p ∈ pts₁ := by
        dsimp [pts₁]; rw [List.mem_flatMap]
        rcases hpq with h | h
        · exact ⟨(turn i₁ p, turn i₁ q), List.mem_map_of_mem h, by simp⟩
        · exact ⟨(turn i₁ q, turn i₁ p), List.mem_map_of_mem h, by simp⟩
      exact ⟨list_min?_le_of_mem (List.mem_map_of_mem (f := Prod.fst) hmp),
             list_min?_le_of_mem (List.mem_map_of_mem (f := Prod.snd) hmp)⟩
    have hge₂ : ∀ {p q : Point}, (p, q) ∈ e₂ ∨ (q, p) ∈ e₂ →
        o₂.1 ≤ (turn i₂ p).1 ∧ o₂.2 ≤ (turn i₂ p).2 := by
      intro p q hpq
      have hmp : turn i₂ p ∈ pts₂ := by
        dsimp [pts₂]; rw [List.mem_flatMap]
        rcases hpq with h | h
        · exact ⟨(turn i₂ p, turn i₂ q), List.mem_map_of_mem h, by simp⟩
        · exact ⟨(turn i₂ q, turn i₂ p), List.mem_map_of_mem h, by simp⟩
      exact ⟨list_min?_le_of_mem (List.mem_map_of_mem (f := Prod.fst) hmp),
             list_min?_le_of_mem (List.mem_map_of_mem (f := Prod.snd) hmp)⟩
    have minmax_eq : ∀ {a b c d : ℕ},
        Nat.pair (min a b) (max a b) = Nat.pair (min c d) (max c d) →
        (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
      intro a b c d h
      have h1 := (Nat.pair_eq_pair.mp h).1; have h2 := (Nat.pair_eq_pair.mp h).2
      omega
    have code_eq : ∀ {p r : Point},
        o₁.1 ≤ (turn i₁ p).1 → o₁.2 ≤ (turn i₁ p).2 →
        o₂.1 ≤ (turn i₂ r).1 → o₂.2 ≤ (turn i₂ r).2 →
        code₁ (turn i₁ p) = code₂ (turn i₂ r) → t p = r := by
      intro p r x1 y1 x2 y2 hc
      obtain ⟨hx, hy⟩ := Nat.pair_eq_pair.mp hc
      have hsub : turn i₁ p - o₁ = turn i₂ r - o₂ := by ext <;> simp only [Prod.fst_sub, Prod.snd_sub] <;> omega
      have htr : turn i₂ (t p) = turn i₂ r := by
        have := (ht_rot p).trans hsub
        ext <;> (rw [Prod.ext_iff] at this; dsimp at this; omega)
      have := congrArg (turn (invTurn i₂)) htr
      rwa [turn_invTurn hi₂, turn_invTurn hi₂] at this
    refine ⟨t, affineIsom_neighbors hj sh, fun p q => ?_⟩
    rw [hb₁, hb₂]
    constructor
    · intro hpq
      let k := Nat.pair (min (code₁ (turn i₁ p)) (code₁ (turn i₁ q)))
                        (max (code₁ (turn i₁ p)) (code₁ (turn i₁ q)))
      have hk1 : k ∈ normalizedKey e₁ i₁ :=
        (normalizedKey_mem_iff e₁ i₁ k).mpr ⟨p, q, hpq, rfl⟩
      rw [hnkeq, normalizedKey_mem_iff e₂ i₂ k] at hk1
      rcases hk1 with ⟨r, s, hrs, hk2⟩
      have gp := hge₁ hpq; have gq := hge₁ hpq.symm
      have gr := hge₂ hrs; have gs := hge₂ hrs.symm
      rcases minmax_eq hk2 with ⟨eA, eB⟩ | ⟨eA, eB⟩
      · rw [code_eq gp.1 gp.2 gr.1 gr.2 eA, code_eq gq.1 gq.2 gs.1 gs.2 eB]; exact hrs
      · rw [code_eq gp.1 gp.2 gs.1 gs.2 eA, code_eq gq.1 gq.2 gr.1 gr.2 eB]; exact hrs.symm
    · intro htpq
      let k := Nat.pair (min (code₂ (turn i₂ (t p))) (code₂ (turn i₂ (t q))))
                        (max (code₂ (turn i₂ (t p))) (code₂ (turn i₂ (t q))))
      have hk2 : k ∈ normalizedKey e₂ i₂ :=
        (normalizedKey_mem_iff e₂ i₂ k).mpr ⟨t p, t q, htpq, rfl⟩
      rw [← hnkeq, normalizedKey_mem_iff e₁ i₁ k] at hk2
      rcases hk2 with ⟨r, s, hrs, hk1⟩
      have gp := hge₂ htpq; have gq := hge₂ htpq.symm
      have gr := hge₁ hrs; have gs := hge₁ hrs.symm
      rcases minmax_eq hk1.symm with ⟨eA, eB⟩ | ⟨eA, eB⟩
      · have er := t.injective (code_eq gr.1 gr.2 gp.1 gp.2 eA)
        have es := t.injective (code_eq gs.1 gs.2 gq.1 gq.2 eB)
        subst er; subst es; exact hrs
      · have er := t.injective (code_eq gr.1 gr.2 gq.1 gq.2 eA)
        have es := t.injective (code_eq gs.1 gs.2 gp.1 gp.2 eB)
        subst er; subst es; exact hrs.symm
  · rintro ⟨t, htnb, htb⟩
    obtain ⟨j, hj, o, hto⟩ := grid_isom_classify t htnb
    let e₁' := (e₁.map fun ⟨p, q⟩ => (turn j p, turn j q)).map fun ⟨p, q⟩ => (p + o, q + o)
    have hsym : ∀ p q, (p, q) ∈ e₁' ∨ (q, p) ∈ e₁' ↔ (p, q) ∈ e₂ ∨ (q, p) ∈ e₂ := by
      intro p q
      rw [← hb₂]
      have hmem : ∀ a b, (a, b) ∈ e₁' ↔ (t.symm a, t.symm b) ∈ e₁ := by
        intro a b
        simp only [e₁', List.mem_map]
        constructor
        · rintro ⟨⟨x, y⟩, ⟨⟨u, v⟩, huv, he1⟩, he2⟩
          simp only [Prod.mk.injEq] at he1 he2
          have hu : u = t.symm a := t.injective (by rw [t.apply_symm_apply, hto, he1.1, he2.1])
          have hv : v = t.symm b := t.injective (by rw [t.apply_symm_apply, hto, he1.2, he2.2])
          rwa [← hu, ← hv]
        · intro h
          refine ⟨(turn j (t.symm a), turn j (t.symm b)),
            ⟨(t.symm a, t.symm b), h, rfl⟩, ?_⟩
          have ea : turn j (t.symm a) + o = a := by rw [← hto, t.apply_symm_apply]
          have eb : turn j (t.symm b) + o = b := by rw [← hto, t.apply_symm_apply]
          exact Prod.ext ea eb
      rw [hmem p q, hmem q p, ← hb₁, htb]; simp
    have hkey : ∀ i < 8, normalizedKey e₂ i = normalizedKey e₁' i :=
      fun i _ => (normalizedKey_congr_sym hsym i).symm
    unfold canonical
    refine min_eq_of_mem _ _ (by simp) fun k => ?_
    simp only [List.mem_map, List.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨r', hr', hr'_eq⟩ : ∃ r' < 8, ∀ p, turn r' (turn j p) = turn i p := by
        obtain ⟨m, hm, hm_eq⟩ := turn_comp hi (invTurn_lt hj)
        exact ⟨m, hm, fun p => by rw [← hm_eq, turn_invTurn hj]⟩
      refine ⟨r', hr', ?_⟩
      rw [hkey r' hr', normalizedKey_translate (by simpa using hne₁) r' hr' o,
        normalizedKey_turn e₁ hr'_eq]
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨r, hr, hr_eq⟩ := turn_comp hi hj
      refine ⟨r, hr, ?_⟩
      rw [hkey i hi, normalizedKey_translate (by simpa using hne₁) i hi o,
        normalizedKey_turn e₁ hr_eq]

open OMA.S_mo_428499

/-! ### Section 4: Hinge codes, soundness & completeness of `develop`, and `Mesh ≃ computedKeys` -/

def hingePairAt (e d : ℕ) : Option Pairing :=
  match (cellsOf 2).filter (fun f => containsWord f e) with
  | [a, b, c] =>
      match d with
      | 1 => some (a, b)
      | 2 => some (a, c)
      | 3 => some (b, c)
      | _ => none
  | _ => none

lemma hinges_eq (n : ℕ) :
    hinges n = (List.range (cellsOf 1).length).filterMap fun i =>
      hingePairAt ((cellsOf 1).getD i 0) (n / 4 ^ i % 4) := by
  unfold hinges hingePairAt
  have haux : ∀ (l : List ℕ) (k : ℕ),
      (l.zipIdx k).filterMap (fun ⟨e, i⟩ => hingePairAt e (n / 4 ^ i % 4)) =
      (List.range' k l.length).filterMap (fun i =>
        hingePairAt (l.getD (i - k) 0) (n / 4 ^ i % 4)) := by
    intro l; induction l with
    | nil => intro _; rfl
    | cons x xs ih =>
        intro k
        simp only [List.zipIdx_cons, List.filterMap_cons, List.length_cons, List.range'_succ,
          Nat.sub_self, List.getD_cons_zero, ih (k + 1)]
        have hfm : List.filterMap (fun i => hingePairAt (xs.getD (i - (k + 1)) 0) (n / 4 ^ i % 4))
            (List.range' (k + 1) xs.length) =
            List.filterMap (fun i => hingePairAt ((x :: xs).getD (i - k) 0) (n / 4 ^ i % 4))
            (List.range' (k + 1) xs.length) := by
          refine List.filterMap_congr fun i hi => ?_
          rw [List.mem_range'] at hi
          rw [show i - k = (i - (k + 1)) + 1 by omega, List.getD_cons_succ]
        rw [hfm]
  have h := haux (cellsOf 1) 0
  simp only [List.range'_eq_map_range, zero_add, List.map_id', Nat.sub_zero] at h
  exact h

lemma hingePairAt_mem {e d : ℕ} (he : e ∈ cellsOf 1) {pr : Pairing}
    (h : hingePairAt e d = some pr) :
    pr.1 ∈ (cellsOf 2).filter (fun f => containsWord f e) ∧
    pr.2 ∈ (cellsOf 2).filter (fun f => containsWord f e) ∧
    pr.1 ≠ pr.2 := by
  obtain ⟨a, b, c, htr, _, _, _, hab, hac, hbc⟩ := edgeTriple_spec he
  unfold hingePairAt at h
  rw [htr] at h
  match d with
  | 1 => cases h; exact ⟨by rw [htr]; simp, by rw [htr]; simp, hab⟩
  | 2 => cases h; exact ⟨by rw [htr]; simp, by rw [htr]; simp, hac⟩
  | 3 => cases h; exact ⟨by rw [htr]; simp, by rw [htr]; simp, hbc⟩
  | 0 => cases h
  | _ + 4 => cases h

lemma mem_hinges_edge {n : ℕ} {pr : Pairing} (hpr : pr ∈ hinges n) :
    ∃ i < (cellsOf 1).length,
      let e := (cellsOf 1).getD i 0
      e ∈ cellsOf 1 ∧
      hingePairAt e (n / 4 ^ i % 4) = some pr ∧
      pr.1 ∈ (cellsOf 2).filter (fun f => containsWord f e) ∧
      pr.2 ∈ (cellsOf 2).filter (fun f => containsWord f e) ∧
      pr.1 ≠ pr.2 := by
  rw [hinges_eq, List.mem_filterMap] at hpr
  rcases hpr with ⟨i, hi, hpa⟩
  rw [List.mem_range] at hi
  have he : (cellsOf 1).getD i 0 ∈ cellsOf 1 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact List.getElem_mem hi
  obtain ⟨h1, h2, hne⟩ := hingePairAt_mem he hpa
  exact ⟨i, hi, he, hpa, h1, h2, hne⟩

lemma hinges_nodup (n : ℕ) : (hinges n).Nodup := by
  rw [hinges_eq]
  have aux : ∀ {l : List ℕ}, l.Nodup →
      (∀ i ∈ l, i < (cellsOf 1).length) →
      (l.filterMap fun i => hingePairAt ((cellsOf 1).getD i 0) (n / 4 ^ i % 4)).Nodup := by
    intro l hl hlt
    induction l with
    | nil => exact List.nodup_nil
    | cons i xs ih =>
        rw [List.nodup_cons] at hl
        have hi : i < (cellsOf 1).length := hlt i List.mem_cons_self
        have hxs : ∀ j ∈ xs, j < (cellsOf 1).length := fun j hj => hlt j (List.mem_cons_of_mem _ hj)
        rw [List.filterMap_cons]
        cases hfi : hingePairAt ((cellsOf 1).getD i 0) (n / 4 ^ i % 4) with
        | none => exact ih hl.2 hxs
        | some pr =>
            rw [List.nodup_cons]
            refine ⟨?_, ih hl.2 hxs⟩
            rw [List.mem_filterMap]
            rintro ⟨j, hj, hfj⟩
            have hjl := hxs j hj
            have hei : (cellsOf 1).getD i 0 ∈ cellsOf 1 := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
            have hej : (cellsOf 1).getD j 0 ∈ cellsOf 1 := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjl]; exact List.getElem_mem hjl
            obtain ⟨p1, p2, pne⟩ := hingePairAt_mem hei hfi
            obtain ⟨q1, q2, _⟩ := hingePairAt_mem hej hfj
            rw [List.mem_filter] at p1 p2 q1 q2
            let f := faceOfWord pr.1 p1.1; let h := faceOfWord pr.2 p2.1
            have hfw : faceWord f = pr.1 := faceWord_faceOfWord _ _
            have hhw : faceWord h = pr.2 := faceWord_faceOfWord _ _
            have hfne : f ≠ h := fun e => pne (by rw [← hfw, ← hhw, e])
            have heeq := unique_edge_of_shared hfne hei hej
              (hfw.symm ▸ p1.2) (hhw.symm ▸ p2.2) (hfw.symm ▸ q1.2) (hhw.symm ▸ q2.2)
            simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
              List.getElem?_eq_getElem hjl, Option.getD_some] at heeq
            have hij : i = j := (nodup_cellsOf 1).getElem_inj_iff.mp heeq
            exact hl.1 (hij ▸ hj)
  exact aux List.nodup_range (fun _ h => List.mem_range.mp h)

lemma hinges_asym (n : ℕ) {a b : ℕ} (h : (a, b) ∈ hinges n) : (b, a) ∉ hinges n := by
  intro hba
  obtain ⟨i, hi, hei, hpi, p1, p2, pne⟩ := mem_hinges_edge h
  obtain ⟨j, hj, hej, hqj, q1, q2, _⟩ := mem_hinges_edge hba
  rw [List.mem_filter] at p1 p2 q1 q2
  let f := faceOfWord a p1.1; let fh := faceOfWord b p2.1
  have hfw : faceWord f = a := faceWord_faceOfWord _ _
  have hhw : faceWord fh = b := faceWord_faceOfWord _ _
  have hfne : f ≠ fh := fun e => pne (by rw [← hfw, ← hhw, e])
  have heeq := unique_edge_of_shared hfne hei hej
    (hfw.symm ▸ p1.2) (hhw.symm ▸ p2.2) (hfw.symm ▸ q2.2) (hhw.symm ▸ q1.2)
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem hj, Option.getD_some] at heeq
  have hij : i = j := (nodup_cellsOf 1).getElem_inj_iff.mp heeq
  subst hij
  rw [hpi] at hqj; simp only [Option.some.injEq, Prod.mk.injEq] at hqj
  exact pne hqj.1

lemma mem_hinges_faces {n : ℕ} {pr : Pairing} (h : pr ∈ hinges n) :
    pr.1 ∈ cellsOf 2 ∧ pr.2 ∈ cellsOf 2 ∧ pr.1 ≠ pr.2 := by
  obtain ⟨_, _, _, _, h1, h2, hne⟩ := mem_hinges_edge h
  exact ⟨(List.mem_filter.mp h1).1, (List.mem_filter.mp h2).1, hne⟩

def graphOfHinges (n : ℕ) : SimpleGraph Face where
  Adj f h := (faceWord f, faceWord h) ∈ hinges n ∨ (faceWord h, faceWord f) ∈ hinges n
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun _ h => by
    rcases h with hm | hm <;> exact (mem_hinges_faces hm).2.2 rfl⟩

lemma card_edgeFinset_graphOfHinges (n : ℕ) [Fintype (graphOfHinges n).edgeSet] :
    (graphOfHinges n).edgeFinset.card = (hinges n).length := by
  let toEdge : {pr : Pairing // pr ∈ hinges n} → (graphOfHinges n).edgeFinset := fun ⟨pr, hpr⟩ => by
    have hf := mem_hinges_faces hpr
    have h1 : pr.1 ∈ cellsOf 2 := hf.1
    have h2 : pr.2 ∈ cellsOf 2 := hf.2.1
    refine ⟨s(faceOfWord pr.1 h1, faceOfWord pr.2 h2), ?_⟩
    rw [SimpleGraph.mem_edgeFinset]; change (graphOfHinges n).Adj _ _
    dsimp [graphOfHinges]
    rw [faceWord_faceOfWord, faceWord_faceOfWord]
    exact Or.inl hpr
  have hinj : Function.Injective toEdge := by
    rintro ⟨⟨a₁, b₁⟩, h₁⟩ ⟨⟨a₂, b₂⟩, h₂⟩ heq
    apply Subtype.ext
    have hs := Subtype.ext_iff.mp heq
    dsimp [toEdge] at hs
    rw [Sym2.eq_iff] at hs
    rcases hs with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · have ea := congrArg faceWord e1; have eb := congrArg faceWord e2
      simp only [faceWord_faceOfWord] at ea eb; exact Prod.ext ea eb
    · have ea := congrArg faceWord e1; have eb := congrArg faceWord e2
      simp only [faceWord_faceOfWord] at ea eb
      subst ea; subst eb
      exact absurd h₂ (hinges_asym n h₁)
  have hsurj : Function.Surjective toEdge := by
    rintro ⟨e, he⟩
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ f h =>
        rcases he with hm | hm
        · refine ⟨⟨(faceWord f, faceWord h), hm⟩, Subtype.ext ?_⟩
          dsimp [toEdge]; simp only [faceOfWord_faceWord]
        · refine ⟨⟨(faceWord h, faceWord f), hm⟩, Subtype.ext ?_⟩
          dsimp [toEdge]; simp only [faceOfWord_faceWord]; exact Sym2.eq_swap
  have hcard := Fintype.card_of_bijective ⟨hinj, hsurj⟩
  rw [Fintype.card_coe] at hcard
  have hl : Fintype.card {pr : Pairing // pr ∈ hinges n} = (hinges n).length := by
    have h1 : Fintype.card {pr : Pairing // pr ∈ hinges n} =
        Fintype.card {pr : Pairing // pr ∈ (hinges n).toFinset} :=
      Fintype.card_congr (Equiv.subtypeEquivRight fun _ => List.mem_toFinset.symm)
    rw [h1, Fintype.card_coe, List.toFinset_card_of_nodup (hinges_nodup n)]
  exact hcard.symm.trans hl

/-- Encode any `allowed` graph `g` as a base-4 number `n < 4 ^ 32` with `graphOfHinges n = g`. -/
noncomputable def codeDigit (g : SimpleGraph Face) (e : ℕ) : ℕ := by
  classical
  exact match (cellsOf 2).filter (fun f => containsWord f e) with
    | [a, b, c] =>
        if ha : a ∈ cellsOf 2 then
          if hb : b ∈ cellsOf 2 then
            if hc : c ∈ cellsOf 2 then
              if g.Adj (faceOfWord a ha) (faceOfWord b hb) then 1
              else if g.Adj (faceOfWord a ha) (faceOfWord c hc) then 2
              else if g.Adj (faceOfWord b hb) (faceOfWord c hc) then 3
              else 0
            else 0
          else 0
        else 0
    | _ => 0

lemma codeDigit_lt (g : SimpleGraph Face) (e : ℕ) : codeDigit g e < 4 := by
  unfold codeDigit
  split
  · split_ifs <;> omega
  · omega

noncomputable def packBase4 : List ℕ → ℕ
  | [] => 0
  | d :: ds => d + 4 * packBase4 ds

lemma packBase4_lt : ∀ {l : List ℕ}, (∀ d ∈ l, d < 4) → packBase4 l < 4 ^ l.length
  | [], _ => by simp [packBase4]
  | d :: ds, h => by
      have hd := h d List.mem_cons_self
      have hds := packBase4_lt (fun x hx => h x (List.mem_cons_of_mem _ hx))
      simp only [packBase4, List.length_cons, Nat.pow_succ]; omega

lemma packBase4_digit : ∀ (l : List ℕ) (i : ℕ),
    (∀ d ∈ l, d < 4) → i < l.length → packBase4 l / 4 ^ i % 4 = l.getD i 0
  | [], _, _, hi => by simp at hi
  | d :: ds, 0, h, _ => by
      have hd := h d List.mem_cons_self
      simp only [packBase4, pow_zero, Nat.div_one, List.getD_cons_zero]; omega
  | d :: ds, i + 1, h, hi => by
      have hd := h d List.mem_cons_self
      simp only [packBase4, List.length_cons] at hi ⊢
      have hdiv : (d + 4 * packBase4 ds) / 4 ^ (i + 1) = packBase4 ds / 4 ^ i := by
        rw [show 4 ^ (i + 1) = 4 * 4 ^ i by ring, ← Nat.div_div_eq_div_mul]
        have : (d + 4 * packBase4 ds) / 4 = packBase4 ds := by omega
        rw [this]
      rw [hdiv, List.getD_cons_succ]
      exact packBase4_digit ds i (fun x hx => h x (List.mem_cons_of_mem _ hx)) (by omega)

noncomputable def codeOfAllowed (g : SimpleGraph Face) : ℕ :=
  packBase4 ((cellsOf 1).map (codeDigit g))

lemma codeOfAllowed_lt (g : SimpleGraph Face) : codeOfAllowed g < 4 ^ 32 := by
  have h := packBase4_lt (l := (cellsOf 1).map (codeDigit g)) (by
    intro d hd; rw [List.mem_map] at hd; rcases hd with ⟨e, _, rfl⟩; exact codeDigit_lt g e)
  simpa [codeOfAllowed, cellsOf1_length] using h

lemma codeOfAllowed_digit (g : SimpleGraph Face) {i : ℕ} (hi : i < (cellsOf 1).length) :
    codeOfAllowed g / 4 ^ i % 4 = codeDigit g ((cellsOf 1).getD i 0) := by
  unfold codeOfAllowed
  rw [packBase4_digit _ i (by
    intro d hd; rw [List.mem_map] at hd; rcases hd with ⟨e, _, rfl⟩; exact codeDigit_lt g e)
    (by simpa using hi)]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

lemma graphOfHinges_codeOfAllowed {g : SimpleGraph Face} (hg : allowed g) :
    graphOfHinges (codeOfAllowed g) = g := by
  classical
  have edge_shared : ∀ {e a b : ℕ} (he : e ∈ cellsOf 1)
      (ha : a ∈ (cellsOf 2).filter (fun x => containsWord x e))
      (hb : b ∈ (cellsOf 2).filter (fun x => containsWord x e)) (hne : a ≠ b),
      ∃ u w : Vertex,
        shared (faceOfWord a (List.mem_filter.mp ha).1)
               (faceOfWord b (List.mem_filter.mp hb).1) u w := by
    intro e a b he ha hb hne
    obtain ⟨v₁, v₂, _, _, _, _, hst, c1a, c1b, c2a, c2b⟩ := sharedCorners_of_edge he ha hb hne
    refine ⟨vtxOfNat v₁, vtxOfNat v₂, (cubeStep_iff v₁ v₂).mp hst, ?_, ?_, ?_, ?_⟩ <;>
      (rw [← containsCorner_iff, faceWord_faceOfWord]; assumption)
  have common_shared : ∀ {e : ℕ} (he : e ∈ cellsOf 1) {a b c : ℕ}
      (htr : (cellsOf 2).filter (fun x => containsWord x e) = [a, b, c])
      (ha : a ∈ cellsOf 2) (hb : b ∈ cellsOf 2) (hc : c ∈ cellsOf 2)
      (hab : a ≠ b),
      ∃ u w : Vertex,
        shared (faceOfWord a ha) (faceOfWord b hb) u w ∧
        shared (faceOfWord a ha) (faceOfWord c hc) u w ∧
        shared (faceOfWord b hb) (faceOfWord c hc) u w := by
    intro e he a b c htr ha hb hc hab
    have ma : a ∈ (cellsOf 2).filter (fun x => containsWord x e) := by rw [htr]; simp
    have mb : b ∈ (cellsOf 2).filter (fun x => containsWord x e) := by rw [htr]; simp
    have mc : c ∈ (cellsOf 2).filter (fun x => containsWord x e) := by rw [htr]; simp
    obtain ⟨u, w, hsh⟩ := edge_shared he ma mb hab
    -- Show `u, w` also lie on `faceOfWord c hc` via `containsWord_iff`!
    have honc : ∀ z : Vertex, onFace z (faceOfWord a ha) → onFace z (faceOfWord b hb) →
        onFace z (faceOfWord c hc) := by
      intro z hza hzb i bv hci
      have hcw_c := (containsWord_iff c e).mp (List.mem_filter.mp mc).2 i bv hci
      -- Since `cellOfWord e` has only 1 `none` and `a ≠ b`, either `a` or `b` has `some bv` at `i`!
      by_cases hai : (faceOfWord a ha).val i = some bv
      · exact hza i bv hai
      · have hbi : (faceOfWord b hb).val i = some bv := by
          cases hfb : (faceOfWord b hb).val i with
          | some bv' =>
              have := (containsWord_iff b e).mp (List.mem_filter.mp mb).2 i bv' hfb
              rw [hcw_c] at this; exact this.symm
          | none =>
              have hfa : (faceOfWord a ha).val i = none := by
                cases hfa' : (faceOfWord a ha).val i with
                | none => rfl
                | some bv' =>
                    have := (containsWord_iff a e).mp (List.mem_filter.mp ma).2 i bv' hfa'
                    rw [hcw_c] at this; exact absurd (hfa'.trans this.symm) hai
              -- Then `e` has `none` at some `j ≠ i`, where both `a` and `b` also have `none`, forcing `a = b`!
              obtain ⟨j, hje⟩ : ∃ j : Fin 4, cellOfWord e j = none := by
                have hcard := ((mem_cellsOf_iff 1 e).mp he).2
                obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun j => cellOfWord e j = none).card)
                exact ⟨j, (Finset.mem_filter.mp hj).2⟩
              have hij : j ≠ i := fun h => by rw [h, hcw_c] at hje; cases hje
              have haj : cellOfWord a j = none := by
                cases h' : cellOfWord a j with
                | none => rfl
                | some v => have := (containsWord_iff a e).mp (List.mem_filter.mp ma).2 j v h'; rw [hje] at this; cases this
              have hbj : cellOfWord b j = none := by
                cases h' : cellOfWord b j with
                | none => rfl
                | some v => have := (containsWord_iff b e).mp (List.mem_filter.mp mb).2 j v h'; rw [hje] at this; cases this
              exfalso; apply hab
              have heq_cell : cellOfWord a = cellOfWord b := by
                funext k
                by_cases hki : k = i
                · subst hki; exact hfa.trans hfb.symm
                · by_cases hkj : k = j
                  · subst hkj; exact haj.trans hbj.symm
                  · have hka : cellOfWord a k ≠ none := by
                      intro hkn
                      have hsub : ({i, j, k} : Finset (Fin 4)) ⊆
                          Finset.univ.filter (fun r => cellOfWord a r = none) := by
                        intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
                        rw [Finset.mem_filter]
                        rcases hr with rfl | rfl | rfl
                        · exact ⟨Finset.mem_univ _, hfa⟩
                        · exact ⟨Finset.mem_univ _, haj⟩
                        · exact ⟨Finset.mem_univ _, hkn⟩
                      have hc3 : ({i, j, k} : Finset (Fin 4)).card = 3 := by
                        rw [Finset.card_insert_of_notMem (by simp [hij.symm, Ne.symm hki]),
                          Finset.card_insert_of_notMem (by simp [Ne.symm hkj]), Finset.card_singleton]
                      have hle := Finset.card_le_card hsub
                      rw [hc3, ((mem_cellsOf_iff 2 a).mp ha).2] at hle; omega
                    have hkb : cellOfWord b k ≠ none := by
                      intro hkn
                      have hsub : ({i, j, k} : Finset (Fin 4)) ⊆
                          Finset.univ.filter (fun r => cellOfWord b r = none) := by
                        intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
                        rw [Finset.mem_filter]
                        rcases hr with rfl | rfl | rfl
                        · exact ⟨Finset.mem_univ _, hfb⟩
                        · exact ⟨Finset.mem_univ _, hbj⟩
                        · exact ⟨Finset.mem_univ _, hkn⟩
                      have hc3 : ({i, j, k} : Finset (Fin 4)).card = 3 := by
                        rw [Finset.card_insert_of_notMem (by simp [hij.symm, Ne.symm hki]),
                          Finset.card_insert_of_notMem (by simp [Ne.symm hkj]), Finset.card_singleton]
                      have hle := Finset.card_le_card hsub
                      rw [hc3, ((mem_cellsOf_iff 2 b).mp hb).2] at hle; omega
                    obtain ⟨va, hva⟩ := Option.ne_none_iff_exists'.mp hka
                    obtain ⟨vb, hvb⟩ := Option.ne_none_iff_exists'.mp hkb
                    have ea := (containsWord_iff a e).mp (List.mem_filter.mp ma).2 k va hva
                    have eb := (containsWord_iff b e).mp (List.mem_filter.mp mb).2 k vb hvb
                    rw [hva, hvb, ea.symm.trans eb]
              rw [← wordOfCell_cellOfWord ((mem_cellsOf_iff 2 a).mp ha).1,
                  ← wordOfCell_cellOfWord ((mem_cellsOf_iff 2 b).mp hb).1, heq_cell]
        exact hzb i bv hbi
    have uc := honc u hsh.2.1 hsh.2.2.2.1
    have wc := honc w hsh.2.2.1 hsh.2.2.2.2
    exact ⟨u, w, hsh, ⟨hsh.1, hsh.2.1, hsh.2.2.1, uc, wc⟩,
      ⟨hsh.1, hsh.2.2.2.1, hsh.2.2.2.2, uc, wc⟩⟩
  ext f h
  dsimp [graphOfHinges]
  constructor
  · intro hor
    have check : ∀ {x y : Face}, (faceWord x, faceWord y) ∈ hinges (codeOfAllowed g) → g.Adj x y := by
      intro x y hm
      obtain ⟨i, hi, hei, hpa, _, _, _⟩ := mem_hinges_edge hm
      rw [codeOfAllowed_digit g hi] at hpa
      obtain ⟨a, b, c, htr, ha, hb, hc, _, _, _⟩ := edgeTriple_spec hei
      unfold hingePairAt codeDigit at hpa
      simp only [htr, ha, hb, hc, ↓reduceDIte] at hpa
      split_ifs at hpa with h1 h2 h3
      · simp only [Option.some.injEq, Prod.mk.injEq] at hpa
        have hx : x = faceOfWord a ha := faceWord_injective (hpa.1.symm.trans (faceWord_faceOfWord a ha).symm)
        have hy : y = faceOfWord b hb := faceWord_injective (hpa.2.symm.trans (faceWord_faceOfWord b hb).symm)
        rwa [hx, hy]
      · simp only [Option.some.injEq, Prod.mk.injEq] at hpa
        have hx : x = faceOfWord a ha := faceWord_injective (hpa.1.symm.trans (faceWord_faceOfWord a ha).symm)
        have hy : y = faceOfWord c hc := faceWord_injective (hpa.2.symm.trans (faceWord_faceOfWord c hc).symm)
        rwa [hx, hy]
      · simp only [Option.some.injEq, Prod.mk.injEq] at hpa
        have hx : x = faceOfWord b hb := faceWord_injective (hpa.1.symm.trans (faceWord_faceOfWord b hb).symm)
        have hy : y = faceOfWord c hc := faceWord_injective (hpa.2.symm.trans (faceWord_faceOfWord c hc).symm)
        rwa [hx, hy]
    rcases hor with hm | hm
    · exact check hm
    · exact g.adj_symm (check hm)
  · intro hadj
    obtain ⟨u, w, hsh⟩ := hg.2.1 f h hadj
    let e := wordOfCell (edgeCellOf u w)
    have he : e ∈ cellsOf 1 := edgeWordOf_mem hsh.1
    obtain ⟨i, hi, hgi⟩ := List.getElem_of_mem he
    have hgd : (cellsOf 1).getD i 0 = e := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, hgi]
    obtain ⟨a, b, c, htr, ha, hb, hc, hab, hac, hbc⟩ := edgeTriple_spec he
    obtain ⟨u', w', sab, sac, sbc⟩ := common_shared he htr ha hb hc hab
    have mf : faceWord f ∈ [a, b, c] := by
      rw [← htr, List.mem_filter]; exact ⟨faceWord_mem f, containsWord_edgeCellOf.mpr ⟨hsh.2.1, hsh.2.2.1⟩⟩
    have mh : faceWord h ∈ [a, b, c] := by
      rw [← htr, List.mem_filter]; exact ⟨faceWord_mem h, containsWord_edgeCellOf.mpr ⟨hsh.2.2.2.1, hsh.2.2.2.2⟩⟩
    have hne : faceWord f ≠ faceWord h := fun eq => g.ne_of_adj hadj (faceWord_injective eq)
    have mk_mem : ∀ pr, hingePairAt e (codeDigit g e) = some pr → pr ∈ hinges (codeOfAllowed g) := by
      intro pr hpr
      rw [hinges_eq, List.mem_filterMap]
      exact ⟨i, List.mem_range.mpr hi, by rwa [codeOfAllowed_digit g hi, hgd]⟩
    let fa := faceOfWord a ha; let fb := faceOfWord b hb; let fc := faceOfWord c hc
    have fa_ne_fc : fa ≠ fc := fun eq => hac (by have := congrArg faceWord eq; simpa [fa, fc, faceWord_faceOfWord] using this)
    have fb_ne_fc : fb ≠ fc := fun eq => hbc (by have := congrArg faceWord eq; simpa [fb, fc, faceWord_faceOfWord] using this)
    have fa_ne_fb : fa ≠ fb := fun eq => hab (by have := congrArg faceWord eq; simpa [fa, fb, faceWord_faceOfWord] using this)
    have not_ab_of_ac : g.Adj fa fc → ¬ g.Adj fa fb := fun h1 h2 => by
      rcases hg.2.2 fa fc fa fb u' w' h1 h2 sac sab with ⟨_, eq⟩ | ⟨eq, _⟩
      · exact fb_ne_fc eq.symm
      · exact fa_ne_fb eq
    have not_ab_of_bc : g.Adj fb fc → ¬ g.Adj fa fb := fun h1 h2 => by
      rcases hg.2.2 fb fc fa fb u' w' h1 h2 sbc sab with ⟨eq, _⟩ | ⟨_, eq⟩
      · exact fa_ne_fb eq.symm
      · exact fa_ne_fc eq.symm
    have not_ac_of_bc : g.Adj fb fc → ¬ g.Adj fa fc := fun h1 h2 => by
      rcases hg.2.2 fb fc fa fc u' w' h1 h2 sbc sac with ⟨eq, _⟩ | ⟨_, eq⟩
      · exact fa_ne_fb eq.symm
      · exact fa_ne_fc eq.symm
    have hp_ab : g.Adj fa fb → (a, b) ∈ hinges (codeOfAllowed g) := fun h1 =>
      mk_mem (a, b) (by
        have h1' : g.Adj (faceOfWord a ha) (faceOfWord b hb) := h1
        unfold hingePairAt codeDigit; simp [htr, ha, hb, hc, h1'])
    have hp_ac : g.Adj fa fc → (a, c) ∈ hinges (codeOfAllowed g) := fun h1 =>
      mk_mem (a, c) (by
        have h0' : ¬ g.Adj (faceOfWord a ha) (faceOfWord b hb) := not_ab_of_ac h1
        have h1' : g.Adj (faceOfWord a ha) (faceOfWord c hc) := h1
        unfold hingePairAt codeDigit; simp [htr, ha, hb, hc, h0', h1'])
    have hp_bc : g.Adj fb fc → (b, c) ∈ hinges (codeOfAllowed g) := fun h1 =>
      mk_mem (b, c) (by
        have h0' : ¬ g.Adj (faceOfWord a ha) (faceOfWord b hb) := not_ab_of_bc h1
        have h0'' : ¬ g.Adj (faceOfWord a ha) (faceOfWord c hc) := not_ac_of_bc h1
        have h1' : g.Adj (faceOfWord b hb) (faceOfWord c hc) := h1
        unfold hingePairAt codeDigit; simp [htr, ha, hb, hc, h0', h0'', h1'])
    have eqf : ∀ {x : Face} {w : ℕ} (hw : w ∈ cellsOf 2), faceWord x = w → x = faceOfWord w hw :=
      fun hw hx => faceWord_injective (hx.trans (faceWord_faceOfWord _ hw).symm)
    have cadj : ∀ {w₁ w₂ : ℕ} (h1 : w₁ ∈ cellsOf 2) (h2 : w₂ ∈ cellsOf 2),
        faceWord f = w₁ → faceWord h = w₂ → g.Adj (faceOfWord w₁ h1) (faceOfWord w₂ h2) := by
      intro w₁ w₂ h1 h2 e1 e2
      have hf' := eqf h1 e1; have hh' := eqf h2 e2
      rwa [← hf', ← hh']
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mf mh
    rcases mf with ef | ef | ef <;> rcases mh with eh | eh | eh
    · exact absurd (ef.trans eh.symm) hne
    · rw [ef, eh]; exact Or.inl (hp_ab (cadj ha hb ef eh))
    · rw [ef, eh]; exact Or.inl (hp_ac (cadj ha hc ef eh))
    · rw [ef, eh]; exact Or.inr (hp_ab (g.adj_symm (cadj hb ha ef eh)))
    · exact absurd (ef.trans eh.symm) hne
    · rw [ef, eh]; exact Or.inl (hp_bc (cadj hb hc ef eh))
    · rw [ef, eh]; exact Or.inr (hp_ac (g.adj_symm (cadj hc ha ef eh)))
    · rw [ef, eh]; exact Or.inr (hp_bc (g.adj_symm (cadj hc hb ef eh)))
    · exact absurd (ef.trans eh.symm) hne

lemma hinges_length_codeOfAllowed {g : SimpleGraph Face} (hg : allowed g) :
    (hinges (codeOfAllowed g)).length = 23 := by
  classical
  have hge := graphOfHinges_codeOfAllowed hg
  have hc := card_edgeFinset_graphOfHinges (codeOfAllowed g)
  have htree : (graphOfHinges (codeOfAllowed g)).IsTree := hge.symm ▸ hg.1
  have hcard := htree.card_edgeFinset
  rw [card_face] at hcard
  omega

/-! ### Completeness of `develop` -/

lemma find?_face_eq {l : List Placed} {p : Placed} {w : ℕ}
    (h : l.find? (fun r => r.face == w) = some p) : p.face = w := by
  have hs := List.find?_some h; exact beq_iff_eq.mp hs

lemma find?_face_of_mem {acc : List Placed} (hnd : (acc.map Placed.face).Nodup)
    {p : Placed} (hp : p ∈ acc) :
    acc.find? (fun q => q.face == p.face) = some p := by
  obtain ⟨q, hq⟩ : ∃ q, acc.find? (fun q => q.face == p.face) = some q :=
    Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨p, hp, by simp⟩)
  rw [hq]; congr 1
  have hqm : q ∈ acc := List.mem_of_find?_eq_some hq
  have hqf : q.face = p.face := find?_face_eq hq
  have hinj : ∀ {l : List Placed}, (l.map Placed.face).Nodup →
      ∀ {a b : Placed}, a ∈ l → b ∈ l → a.face = b.face → a = b := by
    intro l hnd' a b ha hb he
    induction l with
    | nil => cases ha
    | cons _ _ ih =>
        rw [List.map_cons, List.nodup_cons] at hnd'
        rcases List.mem_cons.mp ha with rfl | ma <;> rcases List.mem_cons.mp hb with rfl | mb
        · rfl
        · exact absurd (he ▸ List.mem_map_of_mem mb) hnd'.1
        · exact absurd (he.symm ▸ List.mem_map_of_mem ma) hnd'.1
        · exact ih hnd'.2 ma mb
  exact hinj hnd hqm hp hqf

lemma extend_subset (acc : List Placed) (pr : Pairing) :
    ∀ p ∈ acc, p ∈ extend acc pr := by
  intro p hp
  unfold extend; dsimp only
  split
  · exact List.mem_append_right _ hp
  · exact List.mem_append_right _ hp
  · exact hp

lemma foldl_extend_subset (es : List Pairing) :
    ∀ (acc : List Placed) {p : Placed}, p ∈ acc → p ∈ es.foldl extend acc
  | acc, _, hp => by
      induction es generalizing acc with
      | nil => exact hp
      | cons pr rest ih => exact ih (extend acc pr) (extend_subset acc pr _ hp)

lemma list_mapM_eq_some {α β : Type} (l : List α) (f : α → Option β) (g : α → β)
    (h : ∀ x ∈ l, f x = some (g x)) : l.mapM f = some (l.map g) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      have hx := h x List.mem_cons_self
      have hxs := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
      simp [List.mapM_cons, hx, hxs]

lemma eraseDups_length_of_nodup {α : Type} [BEq α] [LawfulBEq α] {l : List α} (h : l.Nodup) :
    l.eraseDups.length = l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      rw [List.nodup_cons] at h
      rw [List.eraseDups_cons, List.length_cons, List.length_cons]
      have hfilt : xs.filter (fun b => !b == x) = xs :=
        List.filter_eq_self.mpr fun y hy => by
          have : (y == x) = false := beq_eq_false_iff_ne.mpr fun e => h.1 (e ▸ hy)
          simp [this]
      rw [hfilt, ih h.2]

lemma eraseDups_len_le {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (n : ℕ) (l : List α), l.length ≤ n → l.eraseDups.length ≤ l.length
  | 0, l, hl => by cases l with | nil => simp | cons _ _ => simp at hl
  | n + 1, [], _ => by simp
  | n + 1, x :: xs, hl => by
      simp only [List.length_cons] at hl
      rw [List.eraseDups_cons, List.length_cons]
      have hfl : (xs.filter (fun b => !b == x)).length ≤ xs.length := List.length_filter_le _ _
      exact Nat.succ_le_succ (le_trans (eraseDups_len_le n _ (by omega)) hfl)

lemma nodup_aux_of_eraseDups {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (n : ℕ) {l : List α}, l.length ≤ n → l.eraseDups.length = l.length → l.Nodup
  | 0, l, hl, _ => by cases l with | nil => exact List.nodup_nil | cons _ _ => simp at hl
  | n + 1, [], _, _ => List.nodup_nil
  | n + 1, x :: xs, hl, h => by
      simp only [List.length_cons] at hl
      rw [List.eraseDups_cons, List.length_cons, List.length_cons] at h
      have hle1 : (xs.filter (fun b => !b == x)).eraseDups.length ≤
          (xs.filter (fun b => !b == x)).length := eraseDups_len_le _ _ le_rfl
      have hle2 : (xs.filter (fun b => !b == x)).length ≤ xs.length := List.length_filter_le _ _
      have hnot : x ∉ xs := fun hx => by
        have hlt : (xs.filter (fun b => !b == x)).length < xs.length :=
          List.length_filter_lt_length_iff_exists.mpr ⟨x, hx, by simp⟩
        omega
      have hfilt : xs.filter (fun b => !b == x) = xs :=
        List.filter_eq_self.mpr fun y hy => by
          have : (y == x) = false := beq_eq_false_iff_ne.mpr fun e => hnot (e ▸ hy)
          simp [this]
      rw [hfilt] at h
      exact List.nodup_cons.mpr ⟨hnot, nodup_aux_of_eraseDups n (by omega) (by omega)⟩

lemma nodup_of_eraseDups_length {α : Type} [BEq α] [LawfulBEq α]
    {l : List α} (h : l.eraseDups.length = l.length) : l.Nodup :=
  nodup_aux_of_eraseDups l.length le_rfl h

theorem develop_complete {b : Bonds} (hb : realizes b) :
    ∃ (n : Fin (4 ^ 32)) (k : Key),
      develop n.val = some k ∧
      encodes ⟨Quot.mk congruent b, b, hb, rfl⟩ k := by
  rcases hb with ⟨g, hgb⟩
  have hg : allowed g := realizesWith_allowed hgb
  rcases hgb with ⟨pos₀, corner₀, htree, hinj₀, hbij₀, hadj₀, hhinge₀, hbonds₀⟩
  obtain ⟨t, tSq, htnb, htSqnb, hsq, htSq0, htroot⟩ :=
    normalize_root (hbij₀ rootFace) (hadj₀ rootFace)
  let pos : Face → Point := fun f => tSq (pos₀ f)
  let corner : Face → Vertex → Point := fun f u => t (corner₀ f u)
  let b' : Bonds := {pq | ∃ f h, g.Adj f h ∧ pos f = pq.1 ∧ pos h = pq.2}
  have hinj : Function.Injective pos := tSq.injective.comp hinj₀
  have hbij : ∀ f, Set.BijOn (corner f) {u | onFace u f} (square (pos f)) := by
    intro f
    refine ⟨fun u hu => (hsq _ _).mp ((hbij₀ f).mapsTo hu),
      fun u hu w hw he => (hbij₀ f).injOn hu hw (t.injective he),
      fun q hq => ?_⟩
    have hq' : t.symm q ∈ square (pos₀ f) := (hsq _ _).mpr (by simpa using hq)
    obtain ⟨u, hu, hcu⟩ := (hbij₀ f).surjOn hq'
    exact ⟨u, hu, by dsimp [corner]; rw [hcu]; simp⟩
  have hadj : ∀ f u w, onFace u f → onFace w f →
      (cubeAdjacent u w ↔ neighbors (corner f u) (corner f w)) :=
    fun f u w hu hw => (hadj₀ f u w hu hw).trans (htnb _ _)
  have hhinge : ∀ f h, g.Adj f h → neighbors (pos f) (pos h) ∧
      ∃ u w, cubeAdjacent u w ∧ onFace u f ∧ onFace u h ∧ onFace w f ∧ onFace w h ∧
        corner f u = corner h u ∧ corner f w = corner h w := by
    intro f h hfh
    obtain ⟨hnb, u, w, h1, h2, h3, h4, h5, c1, c2⟩ := hhinge₀ f h hfh
    exact ⟨(htSqnb _ _).mp hnb, u, w, h1, h2, h3, h4, h5, congrArg t c1, congrArg t c2⟩
  have hreal' : realizesWith g b' :=
    ⟨pos, corner, htree, hinj, hbij, hadj, hhinge, fun _ _ => Iff.rfl⟩
  have hcong : congruent b b' := by
    refine ⟨tSq, htSqnb, fun p q => ?_⟩
    rw [hbonds₀]; change _ ↔ (∃ f h, g.Adj f h ∧ tSq (pos₀ f) = tSq p ∧ tSq (pos₀ h) = tSq q)
    simp [tSq.injective.eq_iff]
  let nval := codeOfAllowed g
  let n : Fin (4 ^ 32) := ⟨nval, codeOfAllowed_lt g⟩
  let es := hinges nval
  have hlen : es.length = 23 := hinges_length_codeOfAllowed hg
  have hges : graphOfHinges nval = g := graphOfHinges_codeOfAllowed hg
  let Agree : List Placed → Prop := fun acc =>
    (acc.map Placed.face).Nodup ∧
    ∀ p ∈ acc, ∃ f : Face, p.face = faceWord f ∧ p.twiceCenter = twiceC (pos f) ∧
      ∀ u, onFace u f → p.corner (natOfVtx u) = corner f u
  have hagree0 : Agree [rootSquare] := by
    refine ⟨by simp, fun p hp => ?_⟩
    rw [List.mem_singleton] at hp; subst hp
    exact ⟨rootFace, faceWord_rootFace.symm, by dsimp [pos]; rw [htSq0]; rfl,
      fun u hu => (htroot u hu).symm⟩
  have hagree_ext : ∀ {acc : List Placed} {pr : Pairing},
      Agree acc → pr ∈ es → Agree (extend acc pr) ∧
      ((∃ p ∈ acc, p.face = pr.1) → ∃ q ∈ extend acc pr, q.face = pr.2) ∧
      ((∃ p ∈ acc, p.face = pr.2) → ∃ q ∈ extend acc pr, q.face = pr.1) := by
    intro acc ⟨w₁, w₂⟩ hacc hpr
    have hm := mem_hinges_edge hpr
    have hw₁ : w₁ ∈ cellsOf 2 := (mem_hinges_faces hpr).1
    have hw₂ : w₂ ∈ cellsOf 2 := (mem_hinges_faces hpr).2.1
    let f₁ := faceOfWord w₁ hw₁; let f₂ := faceOfWord w₂ hw₂
    have hfw₁ : faceWord f₁ = w₁ := faceWord_faceOfWord w₁ hw₁
    have hfw₂ : faceWord f₂ = w₂ := faceWord_faceOfWord w₂ hw₂
    have hadj12 : g.Adj f₁ f₂ := by
      rw [← hges]; change (faceWord f₁, faceWord f₂) ∈ es ∨ _
      rw [hfw₁, hfw₂]; exact Or.inl hpr
    have step : ∀ (x y : Face) (p : Placed),
        g.Adj x y → p ∈ acc → p.face = faceWord x →
        acc.find? (fun r => r.face == faceWord y) = none →
        Agree ((attach p (faceWord y)).toList ++ acc) ∧
          ∃ q ∈ (attach p (faceWord y)).toList ++ acc, q.face = faceWord y := by
      intro x y p hxy hpin hpf hnone
      obtain ⟨x', hpx', htc, hpc⟩ := hacc.2 p hpin
      have hxx' : x' = x := faceWord_injective (hpx'.symm.trans hpf)
      rw [hxx'] at htc hpc
      obtain ⟨_, u, w, huw, hux, huy, hwx, hwy, hcu, hcw⟩ := hhinge x y hxy
      obtain ⟨q, hq, hqf, hqtc, hqc⟩ :=
        attach_complete hinj hbij hadj (g.ne_of_adj hxy) ⟨huw, hux, hwx, huy, hwy⟩
          hcu hcw hpf htc hpc
      rw [hq]; dsimp only [Option.toList]
      have hnotin : faceWord y ∉ acc.map Placed.face := by
        rw [List.mem_map]; rintro ⟨r, hr, hrf⟩
        have := List.find?_eq_none.mp hnone r hr; simp [hrf] at this
      refine ⟨⟨List.nodup_cons.mpr ⟨hqf ▸ hnotin, hacc.1⟩, fun r hr => ?_⟩,
        q, List.mem_cons_self, hqf⟩
      rcases List.mem_cons.mp hr with rfl | mr
      · exact ⟨y, hqf, hqtc, hqc⟩
      · exact hacc.2 r mr
    unfold extend; dsimp only
    cases hf1 : acc.find? (fun r => r.face == w₁) with
    | some p =>
        have hpm := List.mem_of_find?_eq_some hf1
        have hpf : p.face = w₁ := find?_face_eq hf1
        cases hf2 : acc.find? (fun r => r.face == w₂) with
        | none =>
            have hpf' : p.face = faceWord f₁ := hpf.trans hfw₁.symm
            have hf2' : acc.find? (fun r => r.face == faceWord f₂) = none := by rwa [hfw₂]
            obtain ⟨hag, hq2⟩ := step f₁ f₂ p hadj12 hpm hpf' hf2'
            have hattach : (attach p w₂).toList ++ acc = (attach p (faceWord f₂)).toList ++ acc := by
              rw [hfw₂]
            dsimp only; rw [hattach]
            exact ⟨hag, fun _ => by simpa [hfw₂] using hq2, fun ⟨r, hr, hrf⟩ => by
              have := List.find?_eq_none.mp hf2 r hr; simp [hrf] at this⟩
        | some q =>
            have hqm := List.mem_of_find?_eq_some hf2
            have hqf : q.face = w₂ := find?_face_eq hf2
            exact ⟨hacc, fun _ => ⟨q, hqm, hqf⟩, fun _ => ⟨p, hpm, hpf⟩⟩
    | none =>
        cases hf2 : acc.find? (fun r => r.face == w₂) with
        | some p =>
            have hpm := List.mem_of_find?_eq_some hf2
            have hpf : p.face = w₂ := find?_face_eq hf2
            have hpf' : p.face = faceWord f₂ := hpf.trans hfw₂.symm
            have hf1' : acc.find? (fun r => r.face == faceWord f₁) = none := by rwa [hfw₁]
            obtain ⟨hag, hq1⟩ := step f₂ f₁ p (g.adj_symm hadj12) hpm hpf' hf1'
            have hattach : (attach p w₁).toList ++ acc = (attach p (faceWord f₁)).toList ++ acc := by
              rw [hfw₁]
            dsimp only; rw [hattach]
            exact ⟨hag, fun ⟨r, hr, hrf⟩ => by
              have := List.find?_eq_none.mp hf1 r hr; simp [hrf] at this,
              fun _ => by simpa [hfw₁] using hq1⟩
        | none =>
            refine ⟨hacc, fun ⟨r, hr, hrf⟩ => ?_, fun ⟨r, hr, hrf⟩ => ?_⟩
            · have := List.find?_eq_none.mp hf1 r hr; simp [hrf] at this
            · have := List.find?_eq_none.mp hf2 r hr; simp [hrf] at this
  have hpass : ∀ (acc : List Placed), Agree acc →
      Agree (es.foldl extend acc) ∧
      ∀ f h : Face, g.Adj f h → (∃ p ∈ acc, p.face = faceWord f) →
        ∃ q ∈ es.foldl extend acc, q.face = faceWord h := by
    intro acc hacc
    have haux : ∀ (l : List Pairing) (cur : List Placed),
        (∀ pr ∈ l, pr ∈ es) → Agree cur →
        Agree (l.foldl extend cur) ∧
        ∀ pr ∈ l,
          ((∃ p ∈ cur, p.face = pr.1) → ∃ q ∈ l.foldl extend cur, q.face = pr.2) ∧
          ((∃ p ∈ cur, p.face = pr.2) → ∃ q ∈ l.foldl extend cur, q.face = pr.1) := by
      intro l; induction l with
      | nil => intro cur _ hc; exact ⟨hc, fun _ h => by cases h⟩
      | cons pr ls ih =>
          intro cur hsub hc
          obtain ⟨hc', s1, s2⟩ := hagree_ext hc (hsub pr List.mem_cons_self)
          obtain ⟨hfin, srest⟩ := ih (extend cur pr) (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) hc'
          refine ⟨hfin, fun x hx => ?_⟩
          rcases List.mem_cons.mp hx with rfl | mx
          · exact ⟨fun h => let ⟨q, hq, hqf⟩ := s1 h; ⟨q, foldl_extend_subset ls _ hq, hqf⟩,
                   fun h => let ⟨q, hq, hqf⟩ := s2 h; ⟨q, foldl_extend_subset ls _ hq, hqf⟩⟩
          · exact ⟨fun ⟨p, hp, hpf⟩ => (srest x mx).1 ⟨p, extend_subset cur pr p hp, hpf⟩,
                   fun ⟨p, hp, hpf⟩ => (srest x mx).2 ⟨p, extend_subset cur pr p hp, hpf⟩⟩
    obtain ⟨hfin, hall⟩ := haux es acc (fun _ h => h) hacc
    refine ⟨hfin, fun f h hfh hf => ?_⟩
    rw [← hges] at hfh
    rcases hfh with hm | hm
    · exact (hall _ hm).1 hf
    · exact (hall _ hm).2 hf
  let round : List Placed → List Placed := fun acc => es.foldl extend acc
  let ps := (List.range 23).foldl (fun acc _ => round acc) [rootSquare]
  have hiter : ∀ d : ℕ,
      let cur := (List.range d).foldl (fun acc _ => round acc) [rootSquare]
      Agree cur ∧ ∀ (f : Face) (w : g.Walk rootFace f), w.length ≤ d →
        ∃ p ∈ cur, p.face = faceWord f := by
    intro d; induction d with
    | zero =>
        refine ⟨hagree0, fun f w hw => ?_⟩
        cases w with
        | nil => exact ⟨rootSquare, List.mem_singleton_self _, faceWord_rootFace.symm⟩
        | cons _ _ => simp at hw
    | succ d ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        obtain ⟨hag, hstep⟩ := hpass _ ih.1
        refine ⟨hag, fun f w hw => ?_⟩
        rcases eq_or_lt_of_le hw with hlen_eq | hlt
        · -- Split off the last edge of `w`!
          have hlast : ∀ {a x : Face} (u : g.Walk a x) (m : ℕ), u.length = m + 1 →
              ∃ y : Face, ∃ u' : g.Walk a y, u'.length = m ∧ g.Adj y x := by
            intro a x u; induction u with
            | nil => intro _ h; cases h
            | @cons a b c hab rest ihr =>
                cases rest with
                | nil =>
                    intro m h; simp at h; subst h
                    exact ⟨a, .nil, rfl, hab⟩
                | cons hbc rest' =>
                    intro m h
                    have h' : (SimpleGraph.Walk.cons hbc rest').length = m := by simpa using h
                    cases m with
                    | zero => simp at h'
                    | succ d' =>
                        obtain ⟨y, u', hu', hyx⟩ := ihr d' h'
                        exact ⟨y, .cons hab u', by simp [hu'], hyx⟩
          obtain ⟨y, w', hw', hyf⟩ := hlast w d hlen_eq
          exact hstep y f hyf (ih.2 y w' (le_of_eq hw'))
        · obtain ⟨p, hp, hpf⟩ := ih.2 f w (by omega)
          exact ⟨p, foldl_extend_subset es _ hp, hpf⟩
  obtain ⟨hps_ag, hps_reach⟩ := hiter 23
  have hps_all : ∀ f : Face, ∃ p ∈ ps, p.face = faceWord f := by
    intro f
    obtain ⟨w⟩ := htree.1 rootFace f
    classical
    let wp := w.bypass
    have hbp : wp.IsPath := w.bypass_isPath
    have hlt : wp.support.length ≤ Fintype.card Face :=
      List.Nodup.length_le_card hbp.support_nodup
    rw [SimpleGraph.Walk.length_support, card_face] at hlt
    exact hps_reach f wp (by omega)
  have hps_len : ps.length = 24 := by
    have hperm : (ps.map Placed.face).Perm (cellsOf 2) := by
      refine (List.perm_ext_iff_of_nodup hps_ag.1 (nodup_cellsOf 2)).mpr fun w => ?_
      rw [List.mem_map]
      constructor
      · rintro ⟨p, hp, rfl⟩
        obtain ⟨f, hpf, _, _⟩ := hps_ag.2 p hp
        rw [hpf]; exact faceWord_mem f
      · intro hw
        obtain ⟨p, hp, hpf⟩ := hps_all (faceOfWord w hw)
        rw [faceWord_faceOfWord] at hpf
        exact ⟨p, hp, hpf⟩
    have := hperm.length_eq; rwa [List.length_map, cellsOf2_length] at this
  have htc_nd : (ps.map Placed.twiceCenter).Nodup := by
    rw [List.nodup_map_iff_inj_on (List.Nodup.of_map Placed.face hps_ag.1)]
    intro p₁ hp₁ p₂ hp₂ heq
    obtain ⟨f₁, hf₁, htc₁, _⟩ := hps_ag.2 p₁ hp₁
    obtain ⟨f₂, hf₂, htc₂, _⟩ := hps_ag.2 p₂ hp₂
    have hff : f₁ = f₂ := hinj (twiceC_injective (htc₁.symm.trans (heq.trans htc₂)))
    subst hff
    have h1 := find?_face_of_mem hps_ag.1 hp₁
    have h2 := find?_face_of_mem hps_ag.1 hp₂
    rw [hf₁] at h1; rw [hf₂] at h2
    exact Option.some.inj (h1.symm.trans h2)
  have htc_len : (ps.map Placed.twiceCenter).eraseDups.length = 24 := by
    rw [eraseDups_length_of_nodup htc_nd, List.length_map, hps_len]
  have horig : ∀ f : Face,
      (ps.find? (fun p => p.face == faceWord f)).map
        (fun p => ((p.twiceCenter.1 - 1) / 2, (p.twiceCenter.2 - 1) / 2)) = some (pos f) := by
    intro f
    obtain ⟨p, hp, hpf⟩ := hps_all f
    have hfind := find?_face_of_mem hps_ag.1 hp
    rw [hpf] at hfind; rw [hfind]
    obtain ⟨f', hf', htc', _⟩ := hps_ag.2 p hp
    have hff' : f' = f := faceWord_injective (hf'.symm.trans hpf)
    rw [hff'] at htc'
    change some (origOf p.twiceCenter) = some (pos f)
    rw [htc', origOf_twiceC]
  let segOf : Pairing → Segment := fun pr =>
    if h1 : pr.1 ∈ cellsOf 2 then
      if h2 : pr.2 ∈ cellsOf 2 then (pos (faceOfWord pr.1 h1), pos (faceOfWord pr.2 h2))
      else ((0, 0), (0, 0))
    else ((0, 0), (0, 0))
  have hmapM : (es.mapM fun ⟨w₁, w₂⟩ => do
      let a ← (ps.find? (fun p => p.face == w₁)).map
        (fun p => ((p.twiceCenter.1 - 1) / 2, (p.twiceCenter.2 - 1) / 2))
      let b ← (ps.find? (fun p => p.face == w₂)).map
        (fun p => ((p.twiceCenter.1 - 1) / 2, (p.twiceCenter.2 - 1) / 2))
      pure (a, b)) = some (es.map segOf) := by
    refine list_mapM_eq_some es _ segOf fun ⟨w₁, w₂⟩ hpr => ?_
    have hm := mem_hinges_edge hpr
    have h1 : w₁ ∈ cellsOf 2 := (mem_hinges_faces hpr).1
    have h2 : w₂ ∈ cellsOf 2 := (mem_hinges_faces hpr).2.1
    have o1 := horig (faceOfWord w₁ h1); rw [faceWord_faceOfWord] at o1
    have o2 := horig (faceOfWord w₂ h2); rw [faceWord_faceOfWord] at o2
    simp [segOf, h1, h2, o1, o2]
  let segs := es.map segOf
  have hdev : develop n.val = some (canonical segs) := by
    unfold develop
    change (do
      guard (es.length == 23)
      guard (ps.length == 24)
      guard ((ps.map Placed.twiceCenter).eraseDups.length == 24)
      let s ← es.mapM _
      pure (canonical s)) = some (canonical segs)
    simp only [hlen, hps_len, htc_len, beq_self_eq_true, guard_true, pure_bind]
    rw [hmapM]; rfl
  refine ⟨n, canonical segs, hdev, b', segs, (Quot.sound hcong).symm, ⟨g, hreal'⟩, ?_, rfl⟩
  intro p q
  change (∃ f h, g.Adj f h ∧ pos f = p ∧ pos h = q) ↔ (p, q) ∈ segs ∨ (q, p) ∈ segs
  constructor
  · rintro ⟨f, h, hfh, rfl, rfl⟩
    rw [← hges] at hfh
    rcases hfh with hm | hm
    · left
      refine List.mem_map.mpr ⟨(faceWord f, faceWord h), hm, ?_⟩
      simp [segOf, faceWord_mem f, faceWord_mem h, faceOfWord_faceWord]
    · right
      refine List.mem_map.mpr ⟨(faceWord h, faceWord f), hm, ?_⟩
      simp [segOf, faceWord_mem f, faceWord_mem h, faceOfWord_faceWord]
  · have unpack : ∀ {a b : Point}, (a, b) ∈ segs → ∃ f h, g.Adj f h ∧ pos f = a ∧ pos h = b := by
      intro a b hab
      rw [List.mem_map] at hab
      rcases hab with ⟨⟨w₁, w₂⟩, hpr, heq⟩
      have hm := mem_hinges_edge hpr
      have h1 : w₁ ∈ cellsOf 2 := (mem_hinges_faces hpr).1
      have h2 : w₂ ∈ cellsOf 2 := (mem_hinges_faces hpr).2.1
      simp only [segOf, h1, h2, ↓reduceDIte, Prod.mk.injEq] at heq
      refine ⟨faceOfWord w₁ h1, faceOfWord w₂ h2, ?_, heq.1, heq.2⟩
      rw [← hges]; change _ ∈ es ∨ _; simp [faceWord_faceOfWord, hpr]
    rintro (hpq | hqp)
    · exact unpack hpq
    · obtain ⟨h, f, hhf, hq, hp⟩ := unpack hqp
      exact ⟨f, h, g.adj_symm hhf, hp, hq⟩

/-! ### Soundness of `develop` -/

theorem develop_sound (n : ℕ) {k : Key} (hdev : develop n = some k) :
    ∃ (b : Bonds) (segs : List Segment),
      segs ≠ [] ∧ realizes b ∧
      (∀ p q, (p, q) ∈ b ↔ (p, q) ∈ segs ∨ (q, p) ∈ segs) ∧
      canonical segs = k := by
  let es := hinges n
  let ps := (List.range 23).foldl (fun acc _ => es.foldl extend acc) [rootSquare]
  unfold develop at hdev
  change (do
    guard (es.length == 23)
    guard (ps.length == 24)
    guard ((ps.map Placed.twiceCenter).eraseDups.length == 24)
    let s ← es.mapM _
    pure (canonical s)) = some k at hdev
  have hlen : es.length = 23 := by
    by_contra hne
    have : (es.length == 23) = false := beq_eq_false_iff_ne.mpr hne
    simp [this] at hdev
  simp only [hlen, beq_self_eq_true, guard_true, pure_bind] at hdev
  have hps_len : ps.length = 24 := by
    by_contra hne
    have : (ps.length == 24) = false := beq_eq_false_iff_ne.mpr hne
    simp [this] at hdev
  simp only [hps_len, beq_self_eq_true, guard_true, pure_bind] at hdev
  have htc_len : (ps.map Placed.twiceCenter).eraseDups.length = 24 := by
    by_contra hne
    have : ((ps.map Placed.twiceCenter).eraseDups.length == 24) = false :=
      beq_eq_false_iff_ne.mpr hne
    simp [this] at hdev
  simp only [htc_len, beq_self_eq_true, guard_true, pure_bind] at hdev
  -- Track the exact list of fired hinges `fired ⊆ es` alongside `acc`!
  let G := graphOfHinges n
  let GoodEdge : List Placed → Pairing → Prop := fun acc pr =>
    ∃ p ∈ acc, ∃ q ∈ acc, p.face = pr.1 ∧ q.face = pr.2 ∧
      neighbors (origOf p.twiceCenter) (origOf q.twiceCenter) ∧
      ∃ (h1 : pr.1 ∈ cellsOf 2) (h2 : pr.2 ∈ cellsOf 2) (u w : Vertex),
        shared (faceOfWord pr.1 h1) (faceOfWord pr.2 h2) u w ∧
        p.corner (natOfVtx u) = q.corner (natOfVtx u) ∧
        p.corner (natOfVtx w) = q.corner (natOfVtx w)
  let Inv : List Placed → Prop := fun acc =>
    (acc.map Placed.face).Nodup ∧
    (∀ p ∈ acc, p.face ∈ cellsOf 2 ∧ ValidPlaced p ∧
      ∀ h : p.face ∈ cellsOf 2, G.Reachable rootFace (faceOfWord p.face h)) ∧
    ∃ fired : List Pairing, fired.Nodup ∧ (∀ pr ∈ fired, pr ∈ es ∧ GoodEdge acc pr) ∧
      acc.length = fired.length + 1
  have hinv0 : Inv [rootSquare] := by
    refine ⟨by simp, fun p hp => ?_, [], List.nodup_nil, by simp, rfl⟩
    rw [List.mem_singleton] at hp; subst hp
    refine ⟨mem36_cellsOf2, validPlaced_rootSquare, fun _ => SimpleGraph.Reachable.refl _⟩
  have hgood_mono : ∀ {a₁ a₂ : List Placed} {pr : Pairing},
      (∀ p ∈ a₁, p ∈ a₂) → GoodEdge a₁ pr → GoodEdge a₂ pr := by
    rintro a₁ a₂ pr hsub ⟨p, hp, q, hq, rest⟩
    exact ⟨p, hsub p hp, q, hsub q hq, rest⟩
  have hinv_ext : ∀ {acc : List Placed} {pr : Pairing},
      Inv acc → pr ∈ es → Inv (extend acc pr) := by
    rintro acc ⟨w₁, w₂⟩ ⟨hnd, hvp, fired, hfnd, hfired, haflen⟩ hpr
    obtain ⟨_, _, he, _, hw₁f, hw₂f, hne⟩ := mem_hinges_edge hpr
    have hw₁ : w₁ ∈ cellsOf 2 := (List.mem_filter.mp hw₁f).1
    have hw₂ : w₂ ∈ cellsOf 2 := (List.mem_filter.mp hw₂f).1
    have hnot_fired : (acc.find? (fun r => r.face == w₁) = none ∨
        acc.find? (fun r => r.face == w₂) = none) → (w₁, w₂) ∉ fired := by
      intro hnone hmf
      obtain ⟨_, p, hp, q, hq, hpf, hqf, _⟩ := hfired _ hmf
      rcases hnone with hn | hn
      · have := List.find?_eq_none.mp hn p hp; simp [hpf] at this
      · have := List.find?_eq_none.mp hn q hq; simp [hqf] at this
    unfold extend; dsimp only
    cases hf1 : acc.find? (fun r => r.face == w₁) with
    | some p =>
        cases hf2 : acc.find? (fun r => r.face == w₂) with
        | none =>
            have hpm := List.mem_of_find?_eq_some hf1
            have hpf : p.face = w₁ := find?_face_eq hf1
            obtain ⟨_, hpv, hpr_reach⟩ := hvp p hpm
            obtain ⟨q, hq, hqf, hqv, hnb, u, w, hsh, hcu, hcw⟩ :=
              attach_sound hpv he (hpf.symm ▸ hw₁f) hw₂f (hpf.symm ▸ hne)
            dsimp only; rw [hq]; dsimp only [Option.toList]
            have hnotin : q.face ∉ acc.map Placed.face := by
              rw [hqf, List.mem_map]; rintro ⟨r, hr, hrf⟩
              have := List.find?_eq_none.mp hf2 r hr; simp [hrf] at this
            have hadj : G.Adj (faceOfWord w₁ hw₁) (faceOfWord w₂ hw₂) := by
              change _ ∈ es ∨ _; simp [faceWord_faceOfWord, hpr]
            refine ⟨List.nodup_cons.mpr ⟨hnotin, hnd⟩, fun r hr => ?_,
              (w₁, w₂) :: fired, List.nodup_cons.mpr ⟨hnot_fired (Or.inr hf2), hfnd⟩,
              fun x hx => ?_, by simp [haflen]⟩
            · rcases List.mem_cons.mp hr with rfl | mr
              · refine ⟨hqf.symm ▸ hw₂, hqv, fun h => ?_⟩
                have hr1 := hpr_reach (hpf.symm ▸ hw₁)
                have heq1 : faceOfWord p.face (hpf.symm ▸ hw₁) = faceOfWord w₁ hw₁ := by
                  apply faceWord_injective; simp [faceWord_faceOfWord, hpf]
                have heq2 : faceOfWord r.face h = faceOfWord w₂ hw₂ := by
                  apply faceWord_injective; simp [faceWord_faceOfWord, hqf]
                rw [heq1] at hr1; rw [heq2]
                exact hr1.trans hadj.reachable
              · exact hvp r mr
            · rcases List.mem_cons.mp hx with rfl | mx
              · refine ⟨hpr, p, List.mem_cons_of_mem _ hpm, q, List.mem_cons_self,
                  hpf, hqf, hnb, hw₁, hw₂, u, w, ?_, hcu, hcw⟩
                have heq1 : faceOfWord p.face (hpf.symm ▸ hw₁) = faceOfWord w₁ hw₁ := by
                  apply faceWord_injective; simp [faceWord_faceOfWord, hpf]
                rwa [← heq1]
              · exact ⟨(hfired x mx).1, hgood_mono (fun y hy => List.mem_cons_of_mem _ hy) (hfired x mx).2⟩
        | some _ => exact ⟨hnd, hvp, fired, hfnd, hfired, haflen⟩
    | none =>
        cases hf2 : acc.find? (fun r => r.face == w₂) with
        | some p =>
            have hpm := List.mem_of_find?_eq_some hf2
            have hpf : p.face = w₂ := find?_face_eq hf2
            obtain ⟨_, hpv, hpr_reach⟩ := hvp p hpm
            obtain ⟨q, hq, hqf, hqv, hnb, u, w, hsh, hcu, hcw⟩ :=
              attach_sound hpv he (hpf.symm ▸ hw₂f) hw₁f (hpf.symm ▸ hne.symm)
            dsimp only; rw [hq]; dsimp only [Option.toList]
            have hnotin : q.face ∉ acc.map Placed.face := by
              rw [hqf, List.mem_map]; rintro ⟨r, hr, hrf⟩
              have := List.find?_eq_none.mp hf1 r hr; simp [hrf] at this
            have hadj : G.Adj (faceOfWord w₂ hw₂) (faceOfWord w₁ hw₁) := by
              change _ ∈ es ∨ _; right; simpa [faceWord_faceOfWord] using hpr
            refine ⟨List.nodup_cons.mpr ⟨hnotin, hnd⟩, fun r hr => ?_,
              (w₁, w₂) :: fired, List.nodup_cons.mpr ⟨hnot_fired (Or.inl hf1), hfnd⟩,
              fun x hx => ?_, by simp [haflen]⟩
            · rcases List.mem_cons.mp hr with rfl | mr
              · refine ⟨hqf.symm ▸ hw₁, hqv, fun h => ?_⟩
                have hr2 := hpr_reach (hpf.symm ▸ hw₂)
                have heq2 : faceOfWord p.face (hpf.symm ▸ hw₂) = faceOfWord w₂ hw₂ := by
                  apply faceWord_injective; simp [faceWord_faceOfWord, hpf]
                have heq1 : faceOfWord r.face h = faceOfWord w₁ hw₁ := by
                  apply faceWord_injective; simp [faceWord_faceOfWord, hqf]
                rw [heq2] at hr2; rw [heq1]
                exact hr2.trans hadj.reachable
              · exact hvp r mr
            · rcases List.mem_cons.mp hx with rfl | mx
              · refine ⟨hpr, q, List.mem_cons_self, p, List.mem_cons_of_mem _ hpm,
                  hqf, hpf, neighbors_symm hnb, hw₁, hw₂, u, w, ?_, hcu.symm, hcw.symm⟩
                have heq2 : faceOfWord p.face (hpf.symm ▸ hw₂) = faceOfWord w₂ hw₂ := by
                  apply faceWord_injective; simp [faceWord_faceOfWord, hpf]
                rw [← heq2]; exact shared_symm hsh
              · exact ⟨(hfired x mx).1, hgood_mono (fun y hy => List.mem_cons_of_mem _ hy) (hfired x mx).2⟩
        | none => exact ⟨hnd, hvp, fired, hfnd, hfired, haflen⟩
  have hinv_pass : ∀ {acc : List Placed}, Inv acc → Inv (es.foldl extend acc) := by
    intro acc hacc
    have : ∀ l : List Pairing, (∀ pr ∈ l, pr ∈ es) → ∀ cur, Inv cur → Inv (l.foldl extend cur) := by
      intro l; induction l with
      | nil => intro _ _ hc; exact hc
      | cons pr ls ih =>
          intro hs cur hc
          exact ih (fun x hx => hs x (List.mem_cons_of_mem _ hx)) _
            (hinv_ext hc (hs pr List.mem_cons_self))
    exact this es (fun _ h => h) acc hacc
  have hinv_ps : Inv ps := by
    have : ∀ l : List ℕ, ∀ cur, Inv cur →
        Inv (l.foldl (fun acc _ => es.foldl extend acc) cur) := by
      intro l; induction l with
      | nil => intro _ hc; exact hc
      | cons _ ls ih => intro cur hc; exact ih _ (hinv_pass hc)
    exact this (List.range 23) [rootSquare] hinv0
  rcases hinv_ps with ⟨hnd, hvp, fired, hfnd, hfired, haflen⟩
  -- Since `ps.length = 24`, `fired.length = 23 = es.length`, and `fired ⊆ es` both `Nodup`,
  -- EVERY `pr ∈ es` is in `fired`, hence satisfies `GoodEdge ps pr`!
  have hfired_len : fired.length = 23 := by omega
  have hall_good : ∀ pr ∈ es, GoodEdge ps pr := by
    have hperm : fired.Perm es := by
      have hsub : fired.toFinset ⊆ es.toFinset := fun x hx =>
        List.mem_toFinset.mpr (hfired x (List.mem_toFinset.mp hx)).1
      have heq_fs : fired.toFinset = es.toFinset := Finset.eq_of_subset_of_card_le hsub (by
        rw [List.toFinset_card_of_nodup hfnd, List.toFinset_card_of_nodup (hinges_nodup n),
          hfired_len, hlen])
      exact (List.perm_ext_iff_of_nodup hfnd (hinges_nodup n)).mpr fun x => by
        rw [← List.mem_toFinset, ← List.mem_toFinset, heq_fs]
    exact fun pr hpr => (hfired pr (hperm.mem_iff.mpr hpr)).2
  -- Every `f : Face` appears uniquely in `ps`!
  have hps_all : ∀ f : Face, ∃ p ∈ ps, p.face = faceWord f := by
    have hsub : (ps.map Placed.face).toFinset ⊆ (cellsOf 2).toFinset := fun w hw => by
      rw [List.mem_toFinset, List.mem_map] at hw
      rcases hw with ⟨p, hp, rfl⟩
      exact List.mem_toFinset.mpr (hvp p hp).1
    have heq : (ps.map Placed.face).toFinset = (cellsOf 2).toFinset :=
      Finset.eq_of_subset_of_card_le hsub (by
        rw [List.toFinset_card_of_nodup hnd, List.toFinset_card_of_nodup (nodup_cellsOf 2),
          List.length_map, hps_len, cellsOf2_length])
    intro f
    have : faceWord f ∈ ps.map Placed.face :=
      List.mem_toFinset.mp (heq.symm ▸ List.mem_toFinset.mpr (faceWord_mem f))
    exact List.mem_map.mp this
  -- `G` is connected and has `23 = 24 - 1` edges, hence `G.IsTree`!
  have hconn : G.Connected :=
    { preconnected := fun f h => by
        obtain ⟨pf, hpf, hff⟩ := hps_all f
        obtain ⟨ph, hph, hfh⟩ := hps_all h
        have rf := (hvp pf hpf).2.2 (hff.symm ▸ faceWord_mem f)
        have rh := (hvp ph hph).2.2 (hfh.symm ▸ faceWord_mem h)
        have ef : faceOfWord pf.face (hff.symm ▸ faceWord_mem f) = f :=
          faceWord_injective (by simp [faceWord_faceOfWord, hff])
        have eh : faceOfWord ph.face (hfh.symm ▸ faceWord_mem h) = h :=
          faceWord_injective (by simp [faceWord_faceOfWord, hfh])
        rw [ef] at rf; rw [eh] at rh
        exact rf.symm.trans rh
      nonempty := ⟨rootFace⟩ }
  have htree : G.IsTree := by
    classical
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨hconn, ?_⟩
    have hge : Nat.card G.edgeSet = G.edgeFinset.card := by
      let e : G.edgeSet ≃ G.edgeFinset :=
        ⟨fun x => ⟨x.1, G.mem_edgeFinset.mpr x.2⟩,
         fun x => ⟨x.1, G.mem_edgeFinset.mp x.2⟩,
         fun _ => rfl, fun _ => rfl⟩
      rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
    rw [hge, card_edgeFinset_graphOfHinges, hlen, Nat.card_eq_fintype_card, card_face]
  -- Define `placedOf f`, `pos f`, `corner f`!
  let placedOf : Face → Placed := fun f =>
    (ps.find? (fun p => p.face == faceWord f)).getD rootSquare
  have hplaced_spec : ∀ f : Face,
      placedOf f ∈ ps ∧ (placedOf f).face = faceWord f ∧
      ps.find? (fun p => p.face == faceWord f) = some (placedOf f) := by
    intro f
    obtain ⟨p, hp, hpf⟩ := hps_all f
    have hf := find?_face_of_mem hnd hp
    rw [hpf] at hf
    have heq : placedOf f = p := by dsimp [placedOf]; rw [hf]; rfl
    rw [heq]; exact ⟨hp, hpf, hf⟩
  let pos : Face → Point := fun f => origOf (placedOf f).twiceCenter
  let corner : Face → Vertex → Point := fun f u => (placedOf f).corner (natOfVtx u)
  have htc_nd : (ps.map Placed.twiceCenter).Nodup :=
    nodup_of_eraseDups_length (by rw [htc_len, List.length_map, hps_len])
  have hinj : Function.Injective pos := by
    intro f h heq
    obtain ⟨f', o₁, hff', htc₁, _, _⟩ := (hvp _ (hplaced_spec f).1).2.1
    obtain ⟨h', o₂, hhh', htc₂, _, _⟩ := (hvp _ (hplaced_spec h).1).2.1
    have ho : o₁ = o₂ := by
      dsimp [pos] at heq; rwa [htc₁, htc₂, origOf_twiceC, origOf_twiceC] at heq
    have htceq : (placedOf f).twiceCenter = (placedOf h).twiceCenter := by rw [htc₁, htc₂, ho]
    have hpeq : placedOf f = placedOf h :=
      (List.nodup_map_iff_inj_on (List.Nodup.of_map Placed.face hnd)).mp htc_nd
        _ (hplaced_spec f).1 _ (hplaced_spec h).1 htceq
    exact faceWord_injective ((hplaced_spec f).2.1.symm.trans (congrArg Placed.face hpeq |>.trans (hplaced_spec h).2.1))
  have hbij_adj : ∀ f : Face,
      Set.BijOn (corner f) {u | onFace u f} (square (pos f)) ∧
      ∀ u w, onFace u f → onFace w f →
        (cubeAdjacent u w ↔ neighbors (corner f u) (corner f w)) := by
    intro f
    obtain ⟨f', o, hff', htc, hb, ha⟩ := (hvp _ (hplaced_spec f).1).2.1
    have heqf : f' = f := faceWord_injective (hff'.symm.trans (hplaced_spec f).2.1)
    rw [heqf] at hb ha
    have heqo : pos f = o := by dsimp [pos]; rw [htc, origOf_twiceC]
    rw [heqo]; exact ⟨hb, ha⟩
  have hhinge : ∀ f h, G.Adj f h → neighbors (pos f) (pos h) ∧
      ∃ u w, cubeAdjacent u w ∧ onFace u f ∧ onFace u h ∧ onFace w f ∧ onFace w h ∧
        corner f u = corner h u ∧ corner f w = corner h w := by
    intro f h hfh
    have uniq_p : ∀ {p : Placed} {x : Face}, p ∈ ps → p.face = faceWord x → p = placedOf x := by
      intro p x hp hpx
      have h1 := find?_face_of_mem hnd hp; rw [hpx] at h1
      rw [(hplaced_spec x).2.2] at h1; exact Option.some.inj h1.symm
    rcases hfh with hm | hm
    · obtain ⟨p, hp, q, hq, hpf, hqf, hnb, h1, h2, u, w, hsh, hcu, hcw⟩ := hall_good _ hm
      have ep := uniq_p hp hpf; have eq := uniq_p hq hqf
      subst ep; subst eq
      simp only [faceOfWord_faceWord] at hsh
      exact ⟨hnb, u, w, hsh.1, hsh.2.1, hsh.2.2.2.1, hsh.2.2.1, hsh.2.2.2.2, hcu, hcw⟩
    · obtain ⟨q, hq, p, hp, hqf, hpf, hnb, h2, h1, u, w, hsh, hcu, hcw⟩ := hall_good _ hm
      have ep := uniq_p hp hpf; have eq := uniq_p hq hqf
      subst ep; subst eq
      simp only [faceOfWord_faceWord] at hsh
      exact ⟨neighbors_symm hnb, u, w, hsh.1, hsh.2.2.2.1, hsh.2.1, hsh.2.2.2.2, hsh.2.2.1,
        hcu.symm, hcw.symm⟩
  let segOf : Pairing → Segment := fun pr =>
    if h1 : pr.1 ∈ cellsOf 2 then
      if h2 : pr.2 ∈ cellsOf 2 then (pos (faceOfWord pr.1 h1), pos (faceOfWord pr.2 h2))
      else ((0, 0), (0, 0))
    else ((0, 0), (0, 0))
  let segs := es.map segOf
  have hmapM : (es.mapM fun ⟨w₁, w₂⟩ => do
      let a ← (ps.find? (fun p => p.face == w₁)).map
        (fun p => ((p.twiceCenter.1 - 1) / 2, (p.twiceCenter.2 - 1) / 2))
      let b ← (ps.find? (fun p => p.face == w₂)).map
        (fun p => ((p.twiceCenter.1 - 1) / 2, (p.twiceCenter.2 - 1) / 2))
      pure (a, b)) = some segs := by
    refine list_mapM_eq_some es _ segOf fun ⟨w₁, w₂⟩ hpr => ?_
    have hm := mem_hinges_edge hpr
    have h1 : w₁ ∈ cellsOf 2 := (mem_hinges_faces hpr).1
    have h2 : w₂ ∈ cellsOf 2 := (mem_hinges_faces hpr).2.1
    have f1 := (hplaced_spec (faceOfWord w₁ h1)).2.2; rw [faceWord_faceOfWord] at f1
    have f2 := (hplaced_spec (faceOfWord w₂ h2)).2.2; rw [faceWord_faceOfWord] at f2
    simp [segOf, h1, h2, f1, f2, pos, origOf]
  rw [hmapM] at hdev
  have hcan_eq : canonical segs = k := Option.some.inj hdev
  let b : Bonds := {pq | (pq.1, pq.2) ∈ segs ∨ (pq.2, pq.1) ∈ segs}
  have hbonds : ∀ p q, (p, q) ∈ b ↔ ∃ f h, G.Adj f h ∧ pos f = p ∧ pos h = q := by
    intro p q
    change (p, q) ∈ segs ∨ (q, p) ∈ segs ↔ _
    constructor
    · have unpack : ∀ {x y}, (x, y) ∈ segs → ∃ f h, G.Adj f h ∧ pos f = x ∧ pos h = y := by
        intro x y hxy
        rw [List.mem_map] at hxy
        rcases hxy with ⟨⟨w₁, w₂⟩, hpr, heq⟩
        have hm := mem_hinges_edge hpr
        have h1 : w₁ ∈ cellsOf 2 := (mem_hinges_faces hpr).1
        have h2 : w₂ ∈ cellsOf 2 := (mem_hinges_faces hpr).2.1
        simp only [segOf, h1, h2, ↓reduceDIte, Prod.mk.injEq] at heq
        refine ⟨faceOfWord w₁ h1, faceOfWord w₂ h2, ?_, heq.1, heq.2⟩
        change _ ∈ es ∨ _; simp [faceWord_faceOfWord, hpr]
      rintro (hpq | hqp)
      · exact unpack hpq
      · obtain ⟨h, f, hhf, hq, hp⟩ := unpack hqp; exact ⟨f, h, G.adj_symm hhf, hp, hq⟩
    · rintro ⟨f, h, hm | hm, rfl, rfl⟩
      · left; refine List.mem_map.mpr ⟨(faceWord f, faceWord h), hm, ?_⟩
        simp [segOf, faceWord_mem f, faceWord_mem h, faceOfWord_faceWord]
      · right; refine List.mem_map.mpr ⟨(faceWord h, faceWord f), hm, ?_⟩
        simp [segOf, faceWord_mem f, faceWord_mem h, faceOfWord_faceWord]
  have hsegs_ne : segs ≠ [] := by
    intro he; have := congrArg List.length he; simp [segs, hlen] at this
  exact ⟨b, segs, hsegs_ne,
    ⟨G, pos, corner, htree, hinj, fun f => (hbij_adj f).1, fun f => (hbij_adj f).2, hhinge, hbonds⟩,
    fun _ _ => Iff.rfl, hcan_eq⟩

/-! ### Exact equivalence `Mesh ≃ computedKeys` -/

lemma realizes_edges_nonempty {b : Bonds} {segs : List Segment}
    (hb : realizes b) (hiff : ∀ p q, (p, q) ∈ b ↔ (p, q) ∈ segs ∨ (q, p) ∈ segs) :
    segs ≠ [] := by
  rcases hb with ⟨g, pos, _, htree, _, _, _, _, hbonds⟩
  let f12 : Face := faceOfWord 12 (by rw [mem_cellsOf_iff]; exact ⟨by omega, by rw [noneCount_eq]; rfl⟩)
  have hne_f : rootFace ≠ f12 := by
    intro h; have := congrArg faceWord h; rw [faceWord_rootFace, faceWord_faceOfWord] at this; omega
  obtain ⟨w⟩ := htree.1 rootFace f12
  have hex : ∀ {a c : Face}, g.Walk a c → a ≠ c → ∃ x y, g.Adj x y := by
    intro a c u hne; cases u with
    | nil => exact absurd rfl hne
    | cons hxy _ => exact ⟨a, _, hxy⟩
  obtain ⟨x, y, hxy⟩ := hex w hne_f
  have hm : (pos x, pos y) ∈ b := (hbonds _ _).mpr ⟨x, y, hxy, rfl, rfl⟩
  rw [hiff] at hm
  rcases hm with h | h <;> exact List.ne_nil_of_mem h

lemma congruent_equiv : Equivalence congruent := by
  refine ⟨?_, ?_, ?_⟩
  · intro b; exact ⟨Equiv.refl Point, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩
  · rintro a b ⟨t, hnb, hb⟩
    refine ⟨t.symm, fun p q => by simpa using (hnb (t.symm p) (t.symm q)).symm,
      fun p q => by simpa using (hb (t.symm p) (t.symm q)).symm⟩
  · rintro a b c ⟨t₁, hnb₁, hb₁⟩ ⟨t₂, hnb₂, hb₂⟩
    exact ⟨t₁.trans t₂, fun p q => (hnb₁ p q).trans (hnb₂ _ _),
      fun p q => (hb₁ p q).trans (hb₂ _ _)⟩

lemma quot_congruent_exact {a b : Bonds} (h : Quot.mk congruent a = Quot.mk congruent b) :
    congruent a b := by
  let s : Setoid Bonds := ⟨congruent, congruent_equiv⟩
  have h' : Quotient.mk s a = Quotient.mk s b := h
  exact Quotient.exact h'

lemma encodes_unique {m : Mesh} {k₁ k₂ : Key}
    (h₁ : encodes m k₁) (h₂ : encodes m k₂) : k₁ = k₂ := by
  rcases h₁ with ⟨b₁, e₁, hq₁, hr₁, hb₁, rfl⟩
  rcases h₂ with ⟨b₂, e₂, hq₂, hr₂, hb₂, rfl⟩
  have hcong : congruent b₁ b₂ := quot_congruent_exact (hq₁.trans hq₂.symm)
  exact (canonical_eq_iff_congruent
    (realizes_edges_nonempty hr₁ hb₁) (realizes_edges_nonempty hr₂ hb₂) hb₁ hb₂).mpr hcong

def IsComputedKey (k : Key) : Prop :=
  ∃ n : ℕ, n < 4 ^ 32 ∧ develop n = some k

lemma mem_computedKeys_iff (k : Key) : k ∈ computedKeys ↔ IsComputedKey k := by
  unfold computedKeys IsComputedKey
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨n, _, hk⟩
    exact ⟨n.val, n.isLt, Option.mem_def.mp (Option.mem_toFinset.mp hk)⟩
  · rintro ⟨n, hn, hk⟩
    exact ⟨⟨n, hn⟩, Finset.mem_univ _, Option.mem_toFinset.mpr (Option.mem_def.mpr hk)⟩

lemma encodes_exists_key (m : Mesh) : ∃ k : Key, IsComputedKey k ∧ encodes m k := by
  rcases m with ⟨q, b, hb, rfl⟩
  obtain ⟨n, k, hdev, henc⟩ := develop_complete hb
  exact ⟨k, ⟨n.val, n.isLt, hdev⟩, henc⟩

lemma encodes_inj {m₁ m₂ : Mesh} {k : Key}
    (h₁ : encodes m₁ k) (h₂ : encodes m₂ k) : m₁ = m₂ := by
  rcases h₁ with ⟨b₁, e₁, hq₁, hr₁, hb₁, hk₁⟩
  rcases h₂ with ⟨b₂, e₂, hq₂, hr₂, hb₂, hk₂⟩
  have hcong : congruent b₁ b₂ :=
    (canonical_eq_iff_congruent
      (realizes_edges_nonempty hr₁ hb₁) (realizes_edges_nonempty hr₂ hb₂) hb₁ hb₂).mp
      (hk₁.trans hk₂.symm)
  exact Subtype.ext (hq₁.symm.trans ((Quot.sound hcong).trans hq₂))

noncomputable def meshEquivIsComputed : Mesh ≃ {k : Key // IsComputedKey k} :=
  Equiv.ofBijective
    (fun m => ⟨Classical.choose (encodes_exists_key m),
               (Classical.choose_spec (encodes_exists_key m)).1⟩)
    ⟨fun m₁ m₂ heq => by
      have h1 := (Classical.choose_spec (encodes_exists_key m₁)).2
      have h2 := (Classical.choose_spec (encodes_exists_key m₂)).2
      have hk : Classical.choose (encodes_exists_key m₁) =
          Classical.choose (encodes_exists_key m₂) := congrArg Subtype.val heq
      rw [hk] at h1
      exact encodes_inj h1 h2,
    fun ⟨k, n, _, hkn⟩ => by
      obtain ⟨b, segs, _, hrb, hb, hcan⟩ := develop_sound n hkn
      let m : Mesh := ⟨Quot.mk congruent b, b, hrb, rfl⟩
      have hm : encodes m k := ⟨b, segs, rfl, hrb, hb, hcan⟩
      exact ⟨m, Subtype.ext (encodes_unique (Classical.choose_spec (encodes_exists_key m)).2 hm)⟩⟩

noncomputable def isComputedEquivFinset (S : Finset Key)
    (hS : ∀ k, k ∈ S ↔ IsComputedKey k) : {k : Key // IsComputedKey k} ≃ {k : Key // k ∈ S} where
  toFun x := ⟨x.1, (hS x.1).mpr x.2⟩
  invFun x := ⟨x.1, (hS x.1).mp x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma finite_and_card_of_finset (S : Finset Key) (hS : ∀ k, k ∈ S ↔ IsComputedKey k) :
    Finite Mesh ∧ Nat.card Mesh = S.card := by
  let e : Mesh ≃ {k : Key // k ∈ S} := meshEquivIsComputed.trans (isComputedEquivFinset S hS)
  refine ⟨Finite.of_equiv {k : Key // k ∈ S} e.symm, ?_⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

private noncomputable instance instFintypeMesh : Fintype Mesh := by
  have hf : Finite Mesh := (finite_and_card_of_finset computedKeys mem_computedKeys_iff).1
  exact Fintype.ofFinite Mesh

theorem finite_mesh : Finite Mesh :=
  (finite_and_card_of_finset computedKeys mem_computedKeys_iff).1

theorem card_mesh_eq : Nat.card Mesh = computedKeys.card :=
  (finite_and_card_of_finset computedKeys mem_computedKeys_iff).2

open OMA.S_mo_428499

/-! ### Section 5: Upper bound `Nat.card Mesh ≤ 66487028062294` -/

lemma list_nodup_of_toFinset_card {α : Type*} [DecidableEq α] {l : List α}
    (h : l.toFinset.card = l.length) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
      simp only [List.toFinset_cons, List.length_cons] at h
      by_cases hat : a ∈ t.toFinset
      · rw [Finset.insert_eq_of_mem hat] at h
        have := List.toFinset_card_le t; omega
      · rw [Finset.card_insert_of_notMem hat] at h
        exact List.nodup_cons.mpr ⟨fun m => hat (List.mem_toFinset.mpr m), ih (by omega)⟩

lemma toFinset_filter_card {α : Type*} [DecidableEq α] {l : List α} (hnd : l.Nodup)
    (p : α → Bool) :
    (l.toFinset.filter fun x => p x = true).card = l.countP p := by
  induction l with
  | nil => simp
  | cons a t ih =>
      obtain ⟨hat, hndt⟩ := List.nodup_cons.mp hnd
      rw [List.toFinset_cons, Finset.filter_insert, List.countP_cons]
      have hnot : a ∉ t.toFinset.filter (fun x => p x = true) :=
        fun h => hat (List.mem_toFinset.mp (Finset.mem_filter.mp h).1)
      cases hp : p a
      · simp [ih hndt]
      · simp [Finset.card_insert_of_notMem hnot, ih hndt]

lemma finset_sum_range_eq_list (n : ℕ) (f : ℕ → ℕ) :
    (∑ i ∈ Finset.range n, f i) = ((List.range n).map f).sum := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append, ih]; simp

lemma list_toFinset_sum {α : Type*} [DecidableEq α] {l : List α} (hnd : l.Nodup) (f : α → ℕ) :
    (∑ x ∈ l.toFinset, f x) = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
      obtain ⟨hat, hndt⟩ := List.nodup_cons.mp hnd
      rw [List.toFinset_cons, Finset.sum_insert (fun m => hat (List.mem_toFinset.mp m)),
          List.map_cons, List.sum_cons, ih hndt]

/-! #### 5.1 Hyperoctahedral group `B_4` (order 384) and action on realizing trees -/

abbrev B4 := (Fin 4 → Bool) × Equiv.Perm (Fin 4)

private noncomputable instance (priority := 2000) instFintypeB4 : Fintype B4 :=
  Fintype.ofFinite B4

lemma card_b4 : Fintype.card B4 = 384 := by
  let ip : Fintype ((Fin 4 → Bool) × Equiv.Perm (Fin 4)) :=
    @instFintypeProd (Fin 4 → Bool) (Equiv.Perm (Fin 4)) inferInstance inferInstance
  have h2 : @Fintype.card ((Fin 4 → Bool) × Equiv.Perm (Fin 4)) ip = 384 := by
    rw [@Fintype.card_prod _ _ inferInstance inferInstance, Fintype.card_fun, Fintype.card_perm]
    simp [Nat.factorial]
  exact (@Fintype.card_congr B4 B4 instFintypeB4 ip (Equiv.refl B4)).trans h2

def b4One : B4 := (fun _ => false, 1)

def b4Mul (σ τ : B4) : B4 :=
  (fun i => xor (σ.1 i) (τ.1 (σ.2.symm i)), σ.2 * τ.2)

def b4Inv (σ : B4) : B4 :=
  (fun i => σ.1 (σ.2 i), σ.2⁻¹)

lemma b4One_mul (σ : B4) : b4Mul b4One σ = σ := by
  refine Prod.ext (funext fun i => ?_) (one_mul σ.2)
  change xor false (σ.1 i) = σ.1 i; cases σ.1 i <;> rfl

lemma b4Mul_one (σ : B4) : b4Mul σ b4One = σ := by
  refine Prod.ext (funext fun i => ?_) (mul_one σ.2)
  change xor (σ.1 i) false = σ.1 i; cases σ.1 i <;> rfl

lemma b4Mul_assoc (σ τ ρ : B4) : b4Mul (b4Mul σ τ) ρ = b4Mul σ (b4Mul τ ρ) := by
  refine Prod.ext (funext fun i => ?_) (Equiv.Perm.ext fun _ => rfl)
  change xor (xor (σ.1 i) (τ.1 (σ.2.symm i))) (ρ.1 (τ.2.symm (σ.2.symm i))) =
    xor (σ.1 i) (xor (τ.1 (σ.2.symm i)) (ρ.1 (τ.2.symm (σ.2.symm i))))
  exact Bool.xor_assoc _ _ _

lemma b4Inv_mul (σ : B4) : b4Mul (b4Inv σ) σ = b4One := by
  refine Prod.ext (funext fun i => ?_) (inv_mul_cancel σ.2)
  change xor (σ.1 (σ.2 i)) (σ.1 (σ.2 i)) = false; exact Bool.xor_self _

lemma b4Mul_inv (σ : B4) : b4Mul σ (b4Inv σ) = b4One := by
  refine Prod.ext (funext fun i => ?_) (mul_inv_cancel σ.2)
  change xor (σ.1 i) (σ.1 (σ.2 (σ.2.symm i))) = false
  rw [Equiv.apply_symm_apply]; exact Bool.xor_self _

lemma b4Inv_inv (σ : B4) : b4Inv (b4Inv σ) = σ := by
  calc b4Inv (b4Inv σ) = b4Mul (b4Inv (b4Inv σ)) (b4Mul (b4Inv σ) σ) := by
        rw [b4Inv_mul, b4Mul_one]
    _ = σ := by rw [← b4Mul_assoc, b4Inv_mul, b4One_mul]

lemma b4Inv_one : b4Inv b4One = b4One := by
  calc b4Inv b4One = b4Mul (b4Inv b4One) b4One := (b4Mul_one _).symm
    _ = b4One := b4Inv_mul b4One

def actV (σ : B4) (u : Vertex) : Vertex :=
  fun i => xor (σ.1 i) (u (σ.2.symm i))

def actC (σ : B4) (c : Cell) : Cell :=
  fun i => (c (σ.2.symm i)).map (xor (σ.1 i))

lemma actV_one (u : Vertex) : actV b4One u = u := by
  funext i; change xor false (u i) = u i; exact Bool.false_xor _

lemma actV_mul (σ τ : B4) (u : Vertex) : actV (b4Mul σ τ) u = actV σ (actV τ u) := by
  funext i
  change xor (xor (σ.1 i) (τ.1 (σ.2.symm i))) (u (τ.2.symm (σ.2.symm i))) =
    xor (σ.1 i) (xor (τ.1 (σ.2.symm i)) (u (τ.2.symm (σ.2.symm i))))
  exact Bool.xor_assoc _ _ _

lemma actC_one (c : Cell) : actC b4One c = c := by
  funext i; change (c i).map (xor false) = c i
  cases c i with | none => rfl | some b => exact congrArg some (Bool.false_xor b)

lemma actC_mul (σ τ : B4) (c : Cell) : actC (b4Mul σ τ) c = actC σ (actC τ c) := by
  funext i
  change (c (τ.2.symm (σ.2.symm i))).map (xor (xor (σ.1 i) (τ.1 (σ.2.symm i)))) =
    ((c (τ.2.symm (σ.2.symm i))).map (xor (τ.1 (σ.2.symm i)))).map (xor (σ.1 i))
  cases c (τ.2.symm (σ.2.symm i)) with
  | none => rfl
  | some b => exact congrArg some (Bool.xor_assoc _ _ _)

lemma actC_none_card (σ : B4) (c : Cell) :
    (Finset.univ.filter fun i : Fin 4 => actC σ c i = none).card =
      (Finset.univ.filter fun j : Fin 4 => c j = none).card := by
  refine Finset.card_bij (fun i _ => σ.2.symm i)
    (fun i hi => ?_) (fun i₁ _ i₂ _ h => σ.2.symm.injective h) (fun j hj => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, actC, Option.map_eq_none_iff] at hi ⊢
    exact hi
  · refine ⟨σ.2 j, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, actC, Option.map_eq_none_iff,
      Equiv.symm_apply_apply] at hj ⊢
    exact hj

def actF (σ : B4) (f : Face) : Face :=
  ⟨actC σ f.val, (actC_none_card σ f.val).trans f.property⟩

lemma actF_one (f : Face) : actF b4One f = f := Subtype.ext (actC_one f.val)

lemma actF_mul (σ τ : B4) (f : Face) : actF (b4Mul σ τ) f = actF σ (actF τ f) :=
  Subtype.ext (actC_mul σ τ f.val)

def actFEquiv (σ : B4) : Face ≃ Face where
  toFun := actF σ
  invFun := actF (b4Inv σ)
  left_inv f := by rw [← actF_mul, b4Inv_mul, actF_one]
  right_inv f := by rw [← actF_mul, b4Mul_inv, actF_one]

def actVEquiv (σ : B4) : Vertex ≃ Vertex where
  toFun := actV σ
  invFun := actV (b4Inv σ)
  left_inv u := by rw [← actV_mul, b4Inv_mul, actV_one]
  right_inv u := by rw [← actV_mul, b4Mul_inv, actV_one]

lemma onFace_act (σ : B4) (u : Vertex) (f : Face) :
    onFace (actV σ u) (actF σ f) ↔ onFace u f := by
  unfold onFace actV actF actC
  constructor
  · intro h j b hfj
    have h1 := h (σ.2 j) (xor (σ.1 (σ.2 j)) b) (by simp [hfj])
    simpa [← Bool.xor_assoc] using congrArg (xor (σ.1 (σ.2 j))) h1
  · intro h i b hfi
    simp only [Option.map_eq_some_iff] at hfi
    rcases hfi with ⟨b₀, hfb, rfl⟩
    rw [h (σ.2.symm i) b₀ hfb]

lemma cubeAdjacent_act (σ : B4) (u w : Vertex) :
    cubeAdjacent (actV σ u) (actV σ w) ↔ cubeAdjacent u w := by
  unfold cubeAdjacent actV
  have hcard : (Finset.univ.filter fun i : Fin 4 =>
      xor (σ.1 i) (u (σ.2.symm i)) ≠ xor (σ.1 i) (w (σ.2.symm i))).card =
      (Finset.univ.filter fun j : Fin 4 => u j ≠ w j).card := by
    refine Finset.card_bij (fun i _ => σ.2.symm i)
      (fun i hi => ?_) (fun i₁ _ i₂ _ h => σ.2.symm.injective h) (fun j hj => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact fun he => hi (by rw [he])
    · refine ⟨σ.2 j, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply] at hj ⊢
      intro he
      exact hj (by simpa [← Bool.xor_assoc] using congrArg (xor (σ.1 (σ.2 j))) he)
  rw [hcard]

def actG (σ : B4) (g : SimpleGraph Face) : SimpleGraph Face where
  Adj f h := g.Adj (actF (b4Inv σ) f) (actF (b4Inv σ) h)
  symm := ⟨fun _ _ h => g.adj_symm h⟩
  loopless := ⟨fun _ h => g.loopless.irrefl _ h⟩

lemma actG_one (g : SimpleGraph Face) : actG b4One g = g := by
  ext f h; change g.Adj (actF (b4Inv b4One) f) (actF (b4Inv b4One) h) ↔ g.Adj f h
  rw [b4Inv_one, actF_one, actF_one]

lemma actG_mul (σ τ : B4) (g : SimpleGraph Face) :
    actG (b4Mul σ τ) g = actG σ (actG τ g) := by
  have hinv : b4Inv (b4Mul σ τ) = b4Mul (b4Inv τ) (b4Inv σ) := by
    calc b4Inv (b4Mul σ τ) =
          b4Mul (b4Inv (b4Mul σ τ)) (b4Mul (b4Mul σ τ) (b4Mul (b4Inv τ) (b4Inv σ))) := by
          rw [b4Mul_assoc σ τ, ← b4Mul_assoc τ (b4Inv τ), b4Mul_inv, b4One_mul,
              b4Mul_inv, b4Mul_one]
      _ = b4Mul (b4Inv τ) (b4Inv σ) := by rw [← b4Mul_assoc, b4Inv_mul, b4One_mul]
  ext f h
  change g.Adj (actF (b4Inv (b4Mul σ τ)) f) (actF (b4Inv (b4Mul σ τ)) h) ↔
    g.Adj (actF (b4Inv τ) (actF (b4Inv σ) f)) (actF (b4Inv τ) (actF (b4Inv σ) h))
  rw [hinv, actF_mul, actF_mul]

def actGIso (σ : B4) (g : SimpleGraph Face) : g ≃g actG σ g where
  toEquiv := actFEquiv σ
  map_rel_iff' := by
    intro f h
    change g.Adj (actF (b4Inv σ) (actF σ f)) (actF (b4Inv σ) (actF σ h)) ↔ g.Adj f h
    rw [← actF_mul, ← actF_mul, b4Inv_mul, actF_one, actF_one]

lemma actG_isTree (σ : B4) {g : SimpleGraph Face} (hg : g.IsTree) : (actG σ g).IsTree :=
  (actGIso σ g).isTree_iff.mp hg

lemma actG_realizesWith (σ : B4) {g : SimpleGraph Face} {b : Bonds}
    (hr : realizesWith g b) : realizesWith (actG σ g) b := by
  rcases hr with ⟨pos, corner, htree, hinj, hbij, hadj, hhinge, hbonds⟩
  let τ := b4Inv σ
  refine ⟨fun f => pos (actF τ f), fun f u => corner (actF τ f) (actV τ u),
    actG_isTree σ htree, hinj.comp (actFEquiv τ).injective,
    fun f => ?_, fun f u w hu hw => ?_, fun f h hfh => ?_, fun p q => ?_⟩
  · have hb := hbij (actF τ f)
    have hon : ∀ u : Vertex, onFace (actV τ u) (actF τ f) ↔ onFace u f := fun u => by
      simpa [τ, ← actV_mul, ← actF_mul, b4Mul_inv, actV_one, actF_one] using
        (onFace_act σ (actV τ u) (actF τ f)).symm
    refine ⟨fun u hu => hb.mapsTo ((hon u).mpr hu),
      fun u₁ hu₁ u₂ hu₂ heq => (actVEquiv τ).injective
        (hb.injOn ((hon u₁).mpr hu₁) ((hon u₂).mpr hu₂) heq),
      fun pt hpt => ?_⟩
    obtain ⟨u₀, hu₀, rfl⟩ := hb.surjOn hpt
    refine ⟨actV σ u₀, ?_, ?_⟩
    · have : actV τ (actV σ u₀) = u₀ := by rw [← actV_mul, b4Inv_mul, actV_one]
      exact (hon _).mp (by rwa [this])
    · simp [τ, ← actV_mul, b4Inv_mul, actV_one]
  · have hon : ∀ x : Vertex, onFace x f → onFace (actV τ x) (actF τ f) := fun x hx => by
      have := (onFace_act τ x f).mpr hx; exact this
    rw [← cubeAdjacent_act τ u w]
    exact hadj (actF τ f) (actV τ u) (actV τ w) (hon u hu) (hon w hw)
  · obtain ⟨hnb, u₀, w₀, huv, huf, huh, hwf, hwh, hcu, hcw⟩ := hhinge _ _ hfh
    refine ⟨hnb, actV σ u₀, actV σ w₀, (cubeAdjacent_act σ u₀ w₀).mpr huv, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [τ, ← actF_mul, b4Mul_inv, actF_one] using (onFace_act σ u₀ (actF τ f)).mpr huf
    · simpa [τ, ← actF_mul, b4Mul_inv, actF_one] using (onFace_act σ u₀ (actF τ h)).mpr huh
    · simpa [τ, ← actF_mul, b4Mul_inv, actF_one] using (onFace_act σ w₀ (actF τ f)).mpr hwf
    · simpa [τ, ← actF_mul, b4Mul_inv, actF_one] using (onFace_act σ w₀ (actF τ h)).mpr hwh
    · simpa [τ, ← actV_mul, b4Inv_mul, actV_one] using hcu
    · simpa [τ, ← actV_mul, b4Inv_mul, actV_one] using hcw
  · rw [hbonds p q]
    constructor
    · rintro ⟨f₀, h₀, h₀adj, rfl, rfl⟩
      refine ⟨actF σ f₀, actF σ h₀, ?_, ?_, ?_⟩
      · change g.Adj (actF τ (actF σ f₀)) (actF τ (actF σ h₀))
        simpa [τ, ← actF_mul, b4Inv_mul, actF_one] using h₀adj
      · simp [τ, ← actF_mul, b4Inv_mul, actF_one]
      · simp [τ, ← actF_mul, b4Inv_mul, actF_one]
    · rintro ⟨f, h, hfh, rfl, rfl⟩
      exact ⟨actF τ f, actF τ h, hfh, rfl, rfl⟩

abbrev RealTree := {g : SimpleGraph Face // ∃ b : Bonds, realizesWith g b}

private noncomputable instance (priority := 2000) instFintypeRealTree : Fintype RealTree := by
  have : Finite (SimpleGraph Face) :=
    Finite.of_injective (fun g : SimpleGraph Face => g.Adj) (fun _ _ h => SimpleGraph.ext h)
  exact Fintype.ofFinite RealTree

def actRT (σ : B4) (r : RealTree) : RealTree :=
  ⟨actG σ r.1, let ⟨b, hb⟩ := r.2; ⟨b, actG_realizesWith σ hb⟩⟩

lemma actRT_one (r : RealTree) : actRT b4One r = r := Subtype.ext (actG_one r.1)

lemma actRT_mul (σ τ : B4) (r : RealTree) : actRT (b4Mul σ τ) r = actRT σ (actRT τ r) :=
  Subtype.ext (actG_mul σ τ r.1)

lemma realizesWith_bonds_eq {g : SimpleGraph Face} {b₁ b₂ : Bonds}
    (h₁ : realizesWith g b₁) (h₂ : realizesWith g b₂) : congruent b₁ b₂ := by
  let m₁ : Mesh := ⟨Quot.mk congruent b₁, b₁, ⟨g, h₁⟩, rfl⟩
  let m₂ : Mesh := ⟨Quot.mk congruent b₂, b₂, ⟨g, h₂⟩, rfl⟩
  -- In fact we choose the SAME witness `b` via `actG_realizesWith`!
  rcases h₁ with ⟨p₁, c₁, ht, hi₁, hb₁, ha₁, hh₁, hbd₁⟩
  rcases h₂ with ⟨p₂, c₂, _, hi₂, hb₂, ha₂, hh₂, hbd₂⟩
  obtain ⟨t₁, s₁, hnt₁, hns₁, hsq₁, ho₁, hr₁⟩ := normalize_root (hb₁ rootFace) (ha₁ rootFace)
  obtain ⟨t₂, s₂, hnt₂, hns₂, hsq₂, ho₂, hr₂⟩ := normalize_root (hb₂ rootFace) (ha₂ rootFace)
  have hsame : ∀ f : Face, s₁ (p₁ f) = s₂ (p₂ f) ∧
      ∀ u, onFace u f → t₁ (c₁ f u) = t₂ (c₂ f u) := by
    have hwalk : ∀ {x f : Face} (w : g.Walk x f),
        (s₁ (p₁ x) = s₂ (p₂ x) ∧ ∀ u, onFace u x → t₁ (c₁ x u) = t₂ (c₂ x u)) →
        s₁ (p₁ f) = s₂ (p₂ f) ∧ ∀ u, onFace u f → t₁ (c₁ f u) = t₂ (c₂ f u) := by
      intro x f w; induction w with
      | nil => exact fun hx => hx
      | @cons x y z hxy _ ih =>
        have hrec : ∀ {a b : Face}, g.Adj a b →
            s₁ (p₁ a) = s₂ (p₂ a) → (∀ u, onFace u a → t₁ (c₁ a u) = t₂ (c₂ a u)) →
            s₁ (p₁ b) = s₂ (p₂ b) ∧ ∀ u, onFace u b → t₁ (c₁ b u) = t₂ (c₂ b u) := by
          intro a b hab hp hc
          obtain ⟨_, u₁, w₁, huv₁, ua₁, ub₁, wa₁, wb₁, cu₁, cw₁⟩ := hh₁ a b hab
          obtain ⟨_, u₂, w₂, huv₂, ua₂, ub₂, wa₂, wb₂, cu₂, cw₂⟩ := hh₂ a b hab
          have hne : a ≠ b := g.ne_of_adj hab
          have hcw₂_eq : c₂ a u₁ = c₂ b u₁ ∧ c₂ a w₁ = c₂ b w₁ := by
            obtain ⟨x₀, y₀, hlist, _, _, _, _⟩ :=
              shared_corners_eq hne ⟨huv₁, ua₁, wa₁, ub₁, wb₁⟩
            have mem2 : ∀ z : Vertex, onFace z a → onFace z b → natOfVtx z ∈ [x₀, y₀] := by
              intro z za zb; rw [← hlist, List.mem_filter, List.mem_range, Bool.and_eq_true]
              exact ⟨natOfVtx_lt z,
                (containsCorner_iff a _).mpr (by rwa [vtxOfNat_natOfVtx]),
                (containsCorner_iff b _).mpr (by rwa [vtxOfNat_natOfVtx])⟩
            have m_u1 := mem2 u₁ ua₁ ub₁; have m_w1 := mem2 w₁ wa₁ wb₁
            have m_u2 := mem2 u₂ ua₂ ub₂; have m_w2 := mem2 w₂ wa₂ wb₂
            have ne2 : natOfVtx u₂ ≠ natOfVtx w₂ := fun e => cubeAdjacent_irrefl u₂ (by
              have : u₂ = w₂ := by rw [← vtxOfNat_natOfVtx u₂, ← vtxOfNat_natOfVtx w₂, e]
              exact this ▸ huv₂)
            simp only [List.mem_cons, List.not_mem_nil, or_false] at m_u1 m_w1 m_u2 m_w2
            have eq_or : ∀ z : Vertex, natOfVtx z = x₀ ∨ natOfVtx z = y₀ → z = u₂ ∨ z = w₂ := by
              intro z hz
              have : natOfVtx z = natOfVtx u₂ ∨ natOfVtx z = natOfVtx w₂ := by omega
              rcases this with e | e
              · left; rw [← vtxOfNat_natOfVtx z, ← vtxOfNat_natOfVtx u₂, e]
              · right; rw [← vtxOfNat_natOfVtx z, ← vtxOfNat_natOfVtx w₂, e]
            exact ⟨by rcases eq_or u₁ m_u1 with rfl | rfl; exact cu₂; exact cw₂,
                   by rcases eq_or w₁ m_w1 with rfl | rfl; exact cu₂; exact cw₂⟩
          have eqU : t₁ (c₁ b u₁) = t₂ (c₂ b u₁) := by
            rw [← cu₁, ← hcw₂_eq.1]; exact hc u₁ ua₁
          have eqW : t₁ (c₁ b w₁) = t₂ (c₂ b w₁) := by
            rw [← cw₁, ← hcw₂_eq.2]; exact hc w₁ wa₁
          let U := t₁ (c₁ b u₁)
          let W := t₁ (c₁ b w₁)
          have hnbUW : neighbors U W :=
            (hnt₁ _ _).mp ((ha₁ b u₁ w₁ ub₁ wb₁).mp huv₁)
          have s1U_a : U ∈ square (s₁ (p₁ a)) := (hsq₁ _ _).mp (cu₁ ▸ (hb₁ a).mapsTo ua₁)
          have s1W_a : W ∈ square (s₁ (p₁ a)) := (hsq₁ _ _).mp (cw₁ ▸ (hb₁ a).mapsTo wa₁)
          have s1U_b : U ∈ square (s₁ (p₁ b)) := (hsq₁ _ _).mp ((hb₁ b).mapsTo ub₁)
          have s1W_b : W ∈ square (s₁ (p₁ b)) := (hsq₁ _ _).mp ((hb₁ b).mapsTo wb₁)
          have s2U_b : U ∈ square (s₂ (p₂ b)) := by
            have := (hsq₂ _ _).mp ((hb₂ b).mapsTo ub₁); rwa [← eqU] at this
          have s2W_b : W ∈ square (s₂ (p₂ b)) := by
            have := (hsq₂ _ _).mp ((hb₂ b).mapsTo wb₁); rwa [← eqW] at this
          have ne1 : s₁ (p₁ a) ≠ s₁ (p₁ b) := fun e => hne (hi₁ (s₁.injective e))
          have ne2 : s₁ (p₁ a) ≠ s₂ (p₂ b) := hp ▸ fun e => hne (hi₂ (s₂.injective e))
          have sq1 := square_shared_edge s1U_a s1W_a s1U_b s1W_b hnbUW ne1
          have sq2 := square_shared_edge s1U_a s1W_a s2U_b s2W_b hnbUW ne2
          have htc : twiceC (s₁ (p₁ b)) = twiceC (s₂ (p₂ b)) := sq1.1.trans sq2.1.symm
          have hpb : s₁ (p₁ b) = s₂ (p₂ b) := by
            have := Prod.ext_iff.mp htc; dsimp [twiceC] at this; ext <;> omega
          refine ⟨hpb, fun z hzb => ?_⟩
          by_cases hzu : z = u₁
          · subst hzu; exact eqU
          · by_cases hzw : z = w₁
            · subst hzw; exact eqW
            · let d := U + W - twiceC (s₁ (p₁ a))
              have hz1 : t₁ (c₁ b z) ∈ ({U, W, U + d, W + d} : Set Point) :=
                sq1.2.2.2.2.2.2.2.2 ▸ (hsq₁ _ _).mp ((hb₁ b).mapsTo hzb)
              have hz2 : t₂ (c₂ b z) ∈ ({U, W, U + d, W + d} : Set Point) :=
                sq2.2.2.2.2.2.2.2.2 ▸ (hsq₂ _ _).mp ((hb₂ b).mapsTo hzb)
              have ne1u : t₁ (c₁ b z) ≠ U := fun e => hzu ((hb₁ b).injOn hzb ub₁ (t₁.injective e))
              have ne1w : t₁ (c₁ b z) ≠ W := fun e => hzw ((hb₁ b).injOn hzb wb₁ (t₁.injective e))
              have ne2u : t₂ (c₂ b z) ≠ U := fun e =>
                hzu ((hb₂ b).injOn hzb ub₁ (t₂.injective (e.trans eqU)))
              have ne2w : t₂ (c₂ b z) ≠ W := fun e =>
                hzw ((hb₂ b).injOn hzb wb₁ (t₂.injective (e.trans eqW)))
              by_cases hcadj : cubeAdjacent u₁ z
              · have nb1 : neighbors U (t₁ (c₁ b z)) := (hnt₁ _ _).mp ((ha₁ b u₁ z ub₁ hzb).mp hcadj)
                have nb2 : neighbors U (t₂ (c₂ b z)) := by
                  have := (hnt₂ _ _).mp ((ha₂ b u₁ z ub₁ hzb).mp hcadj); rwa [← eqU] at this
                rcases hz1 with h | h | h | h
                · exact absurd h ne1u
                · exact absurd h ne1w
                · rcases hz2 with k | k | k | k
                  · exact absurd k ne2u
                  · exact absurd k ne2w
                  · exact h.trans k.symm
                  · exact absurd (k ▸ nb2) sq1.2.2.2.2.2.2.1
                · exact absurd (h ▸ nb1) sq1.2.2.2.2.2.2.1
              · have nn1 : ¬ neighbors U (t₁ (c₁ b z)) := fun h => hcadj ((ha₁ b u₁ z ub₁ hzb).mpr ((hnt₁ _ _).mpr h))
                have nn2 : ¬ neighbors U (t₂ (c₂ b z)) := fun h => hcadj ((ha₂ b u₁ z ub₁ hzb).mpr ((hnt₂ _ _).mpr (eqU ▸ h)))
                rcases hz1 with h | h | h | h
                · exact absurd h ne1u
                · exact absurd h ne1w
                · exact absurd (h ▸ sq1.2.2.2.2.1) nn1
                · rcases hz2 with k | k | k | k
                  · exact absurd k ne2u
                  · exact absurd k ne2w
                  · exact absurd (k ▸ sq1.2.2.2.2.1) nn2
                  · exact h.trans k.symm
        exact fun hx => ih (hrec hxy hx.1 hx.2)
    intro f; obtain ⟨w⟩ := ht.1 rootFace f
    exact hwalk w ⟨ho₁.trans ho₂.symm, fun u hu => (hr₁ u hu).trans (hr₂ u hu).symm⟩
  let _ := (m₁, m₂)
  refine ⟨s₁.trans s₂.symm, fun p q => (hns₁ p q).trans (by
      simpa using (hns₂ (s₂.symm (s₁ p)) (s₂.symm (s₁ q))).symm),
    fun p q => ?_⟩
  rw [hbd₁, hbd₂]
  refine ⟨?_, ?_⟩
  · rintro ⟨f, h, hfh, rfl, rfl⟩
    refine ⟨f, h, hfh, ?_, ?_⟩
    · apply s₂.injective; simp [(hsame f).1]
    · apply s₂.injective; simp [(hsame h).1]
  · rintro ⟨f, h, hfh, hp, hq⟩
    refine ⟨f, h, hfh, ?_, ?_⟩
    · apply s₁.injective; rw [(hsame f).1, hp]; simp
    · apply s₁.injective; rw [(hsame h).1, hq]; simp

noncomputable def meshOfReal (r : RealTree) : Mesh :=
  ⟨Quot.mk congruent r.2.choose, r.2.choose, ⟨r.1, r.2.choose_spec⟩, rfl⟩

lemma meshOfReal_surj : Function.Surjective meshOfReal := by
  rintro ⟨q, b, ⟨g, hgb⟩, rfl⟩
  let r : RealTree := ⟨g, b, hgb⟩
  refine ⟨r, Subtype.ext ?_⟩
  exact Quot.sound (realizesWith_bonds_eq r.2.choose_spec hgb)

lemma meshOfReal_actRT (σ : B4) (r : RealTree) :
    meshOfReal (actRT σ r) = meshOfReal r := by
  apply Subtype.ext
  apply Quot.sound
  exact realizesWith_bonds_eq (actRT σ r).2.choose_spec (actG_realizesWith σ r.2.choose_spec)

/-! #### 5.2 Transitivity of `B_4` on faces and `#{σ | σ • f = rootFace} = 16` -/

def perms4 : List (List ℕ) :=
  [[0,1,2,3],[0,1,3,2],[0,2,1,3],[0,2,3,1],[0,3,1,2],[0,3,2,1],
   [1,0,2,3],[1,0,3,2],[1,2,0,3],[1,2,3,0],[1,3,0,2],[1,3,2,0],
   [2,0,1,3],[2,0,3,1],[2,1,0,3],[2,1,3,0],[2,3,0,1],[2,3,1,0],
   [3,0,1,2],[3,0,2,1],[3,1,0,2],[3,1,2,0],[3,2,0,1],[3,2,1,0]]

def permOf (π : Equiv.Perm (Fin 4)) : List ℕ :=
  [(π 0).val, (π 1).val, (π 2).val, (π 3).val]

def signOf (s : Fin 4 → Bool) : ℕ :=
  (if s 0 then 1 else 0) + (if s 1 then 2 else 0) +
  (if s 2 then 4 else 0) + (if s 3 then 8 else 0)

lemma signOf_lt (s : Fin 4 → Bool) : signOf s < 16 := by
  unfold signOf
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> exact Nat.lt_of_sub_eq_succ rfl

lemma signOf_testBit (s : Fin 4 → Bool) (i : Fin 4) :
    (signOf s).testBit i.val = s i := by
  rw [nat_testBit_eq]
  have hdiv : (signOf s) / 2 ^ i.val % 2 = if s i = true then 1 else 0 := by
    have hk : ∀ (b0 b1 b2 b3 : Bool),
        let n := (if b0 then 1 else 0) + (if b1 then 2 else 0) +
                 (if b2 then 4 else 0) + (if b3 then 8 else 0)
        n / 1 % 2 = (if b0 then 1 else 0) ∧ n / 2 % 2 = (if b1 then 1 else 0) ∧
        n / 4 % 2 = (if b2 then 1 else 0) ∧ n / 8 % 2 = (if b3 then 1 else 0) := by
      intro b0 b1 b2 b3; cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> exact ⟨rfl, rfl, rfl, rfl⟩
    obtain ⟨h0, h1, h2, h3⟩ := hk (s 0) (s 1) (s 2) (s 3)
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  rw [hdiv]; cases s i <;> rfl

lemma signOf_inj : Function.Injective signOf := by
  intro s₁ s₂ h; funext i
  rw [← signOf_testBit s₁ i, ← signOf_testBit s₂ i, h]

lemma permOf_inj : Function.Injective permOf := by
  intro π₁ π₂ h
  simp only [permOf, List.cons.injEq, and_true] at h
  ext i; fin_cases i
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2

lemma permOf_mem (π : Equiv.Perm (Fin 4)) : permOf π ∈ perms4 := by
  have hb : ((List.range 4).all fun a => (List.range 4).all fun b =>
      (List.range 4).all fun c => (List.range 4).all fun d =>
        !(a != b && a != c && a != d && b != c && b != d && c != d) ||
        perms4.contains [a, b, c, d]) = true := rfl
  have ne_ij : ∀ {i j : Fin 4}, i ≠ j → (π i).val ≠ (π j).val :=
    fun hij h => hij (π.injective (Fin.ext h))
  have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hb
    (π 0).val (List.mem_range.mpr (π 0).isLt))
    (π 1).val (List.mem_range.mpr (π 1).isLt))
    (π 2).val (List.mem_range.mpr (π 2).isLt))
    (π 3).val (List.mem_range.mpr (π 3).isLt)
  have hne : ((π 0).val != (π 1).val && (π 0).val != (π 2).val && (π 0).val != (π 3).val &&
      (π 1).val != (π 2).val && (π 1).val != (π 3).val && (π 2).val != (π 3).val) = true := by
    have n01 : (π 0).val ≠ (π 1).val := ne_ij (by omega)
    have n02 : (π 0).val ≠ (π 2).val := ne_ij (by omega)
    have n03 : (π 0).val ≠ (π 3).val := ne_ij (by omega)
    have n12 : (π 1).val ≠ (π 2).val := ne_ij (by omega)
    have n13 : (π 1).val ≠ (π 3).val := ne_ij (by omega)
    have n23 : (π 2).val ≠ (π 3).val := ne_ij (by omega)
    simp [n01, n02, n03, n12, n13, n23]
  rw [hne] at h; exact List.contains_iff_mem.mp h

lemma b4_to_code_bij :
    Finset.univ.image (fun σ : B4 => (signOf σ.1, permOf σ.2)) =
      (Finset.range 16) ×ˢ perms4.toFinset := by
  have hinj : Function.Injective (fun σ : B4 => (signOf σ.1, permOf σ.2)) := by
    rintro ⟨s₁, π₁⟩ ⟨s₂, π₂⟩ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (signOf_inj h.1) (permOf_inj h.2)
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    rw [Finset.mem_image] at hx
    rcases hx with ⟨σ, _, rfl⟩
    rw [Finset.mem_product, Finset.mem_range, List.mem_toFinset]
    exact ⟨signOf_lt σ.1, permOf_mem σ.2⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, card_b4,
        Finset.card_product, Finset.card_range]
    have hle : perms4.toFinset.card ≤ 24 :=
      le_trans (List.toFinset_card_le perms4) (le_of_eq (rfl : perms4.length = 24))
    omega

def flipDig (b : Bool) (d : ℕ) : ℕ :=
  if d == 0 then 0 else if b then 3 - d else d

def actWord (s : ℕ) (p : List ℕ) (w : ℕ) : ℕ :=
  let step (j : ℕ) : ℕ :=
    let i := p.getD j 0
    flipDig ((s / 2 ^ i) % 2 != 0) (digit w j) * 3 ^ i
  step 0 + step 1 + step 2 + step 3

lemma actWord_eq (σ : B4) (c : Cell) :
    actWord (signOf σ.1) (permOf σ.2) (wordOfCell c) = wordOfCell (actC σ c) := by
  have hflip : ∀ (b : Bool) (o : Option Bool),
      optCode (o.map (xor b)) = flipDig b (optCode o) := by
    intro b o; cases o with
    | none => rfl
    | some x => cases b <;> cases x <;> rfl
  have hsum : ∀ d : Cell, wordOfCell d = ∑ i : Fin 4, optCode (d i) * 3 ^ i.val := by
    intro d
    have h : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by ext i; fin_cases i <;> simp
    rw [h]; simp [wordOfCell]; ring
  rw [hsum (actC σ c), ← Equiv.sum_comp σ.2 (fun i => optCode (actC σ c i) * 3 ^ i.val)]
  have hterm : ∀ j : Fin 4,
      optCode (actC σ c (σ.2 j)) * 3 ^ (σ.2 j).val =
        flipDig (((signOf σ.1) / 2 ^ (σ.2 j).val) % 2 != 0) (digit (wordOfCell c) j.val) *
          3 ^ (σ.2 j).val := by
    intro j
    rw [← nat_testBit_eq, digit_wordOfCell, signOf_testBit, ← hflip]
    simp [actC]
  have h4 : (∑ j : Fin 4, optCode (actC σ c (σ.2 j)) * 3 ^ (σ.2 j).val) =
      ∑ j : Fin 4, flipDig (((signOf σ.1) / 2 ^ (σ.2 j).val) % 2 != 0)
        (digit (wordOfCell c) j.val) * 3 ^ (σ.2 j).val :=
    Finset.sum_congr rfl fun j _ => hterm j
  rw [h4]
  have hu : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by ext i; fin_cases i <;> simp
  rw [hu]
  have h2 : ((2 : Fin 4) : ℕ) = 2 := rfl
  have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  simp only [Finset.sum_insert, Finset.sum_singleton, Fin.isValue, Fin.reduceEq, not_false_eq_true,
    or_self, Finset.mem_insert, Finset.mem_singleton]
  simp only [actWord, permOf, List.getD_cons_zero, List.getD_cons_succ,
    Fin.val_zero, Fin.val_one, h2, h3]
  ring

lemma faceWord_actF (σ : B4) (f : Face) :
    faceWord (actF σ f) = actWord (signOf σ.1) (permOf σ.2) (faceWord f) :=
  (actWord_eq σ f.val).symm

def c1List : List ℕ :=
  [13, 14, 16, 17, 22, 23, 25, 26, 31, 32, 34, 35, 37, 38, 39, 42,
   46, 47, 48, 51, 58, 59, 61, 62, 64, 65, 66, 69, 73, 74, 75, 78]

def c2List : List ℕ :=
  [4, 5, 7, 8, 10, 11, 12, 15, 19, 20, 21, 24,
   28, 29, 30, 33, 36, 45, 55, 56, 57, 60, 63, 72]

lemma cellsOf1_eq : cellsOf 1 = c1List := rfl
lemma cellsOf2_eq : cellsOf 2 = c2List := rfl

lemma card_actF_eq_root_all :
    (c2List.all fun w =>
      (((List.range 16).map fun s =>
        perms4.countP fun p => actWord s p w == 36).sum == 16)) = true := rfl

lemma card_actF_eq_rootFace (f : Face) :
    (Finset.univ.filter fun σ : B4 => actF σ f = rootFace).card = 16 := by
  have hinj : Function.Injective (fun σ : B4 => (signOf σ.1, permOf σ.2)) := by
    rintro ⟨s₁, π₁⟩ ⟨s₂, π₂⟩ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (signOf_inj h.1) (permOf_inj h.2)
  have hiff : ∀ σ : B4, actF σ f = rootFace ↔
      actWord (signOf σ.1) (permOf σ.2) (faceWord f) = 36 := by
    intro σ
    rw [← faceWord_injective.eq_iff, faceWord_actF, faceWord_rootFace]
  have himg : (Finset.univ.filter fun σ : B4 => actF σ f = rootFace).card =
      (((Finset.range 16) ×ˢ perms4.toFinset).filter
        fun sp : ℕ × List ℕ => actWord sp.1 sp.2 (faceWord f) = 36).card := by
    rw [← b4_to_code_bij, Finset.filter_image, Finset.card_image_of_injective _ hinj]
    congr 1; ext σ; simp [hiff]
  rw [himg]
  have hnd : perms4.Nodup := by
    have hcard_eq : (Finset.range 16 ×ˢ perms4.toFinset).card = 384 := by
      rw [← b4_to_code_bij, Finset.card_image_of_injective _ hinj, Finset.card_univ, card_b4]
    rw [Finset.card_product, Finset.card_range] at hcard_eq
    have h24 : perms4.toFinset.card = 24 := by omega
    exact list_nodup_of_toFinset_card (h24.trans (rfl : 24 = perms4.length))
  have hprod : (((Finset.range 16) ×ˢ perms4.toFinset).filter
      fun sp : ℕ × List ℕ => actWord sp.1 sp.2 (faceWord f) = 36).card =
      ∑ s ∈ Finset.range 16,
        (perms4.toFinset.filter fun p => actWord s p (faceWord f) = 36).card := by
    rw [Finset.card_filter, Finset.sum_product]
    simp_rw [Finset.card_filter]
  rw [hprod]
  have hp_eq : ∀ s : ℕ,
      (perms4.toFinset.filter fun p => actWord s p (faceWord f) = 36).card =
        perms4.countP (fun p => actWord s p (faceWord f) == 36) := by
    intro s
    simpa only [beq_iff_eq] using toFinset_filter_card hnd (fun p => actWord s p (faceWord f) == 36)
  simp_rw [hp_eq]
  rw [finset_sum_range_eq_list]
  have hw : faceWord f ∈ c2List := cellsOf2_eq ▸ faceWord_mem f
  have hall := List.all_eq_true.mp card_actF_eq_root_all (faceWord f) hw
  exact beq_iff_eq.mp hall

lemma card_actF_inv_rootFace (f : Face) :
    (Finset.univ.filter fun σ : B4 => actF (b4Inv σ) rootFace = f).card = 16 := by
  rw [← card_actF_eq_rootFace f]
  refine Finset.card_bij (fun σ _ => σ) (fun σ hσ => ?_) (fun _ _ _ _ h => h) (fun σ hσ => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    rw [← hσ, ← actF_mul, b4Mul_inv, actF_one]
  · refine ⟨σ, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    rw [← hσ, ← actF_mul, b4Inv_mul, actF_one]

/-! #### 5.3 Partition `Mesh = S_free ⊔ S_sym` and symmetric bound `S_sym.card ≤ 101001693930` -/

noncomputable def sFree : Finset Mesh := by
  classical
  exact Finset.univ.filter fun m : Mesh =>
    ∃ r : RealTree, meshOfReal r = m ∧ ∀ σ : B4, actRT σ r = r → σ = b4One

noncomputable def sSym : Finset Mesh := by
  classical exact Finset.univ \ sFree

lemma card_mesh_split : Fintype.card Mesh = sFree.card + sSym.card := by
  classical
  have hdisj : Disjoint sFree sSym := disjoint_sdiff_self_right
  have hunion : sFree ∪ sSym = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
  rw [← Finset.card_univ, ← hunion, Finset.card_union_of_disjoint hdisj]

def iterAct : ℕ → ℕ → List ℕ → ℕ → ℕ
  | 0, _, _, w => w
  | k + 1, s, p, w => iterAct k s p (actWord s p w)

lemma iterAct_add (a b s : ℕ) (p : List ℕ) (w : ℕ) :
    iterAct (a + b) s p w = iterAct b s p (iterAct a s p w) := by
  induction a generalizing w with
  | zero => simp [iterAct]
  | succ a ih => simp only [Nat.succ_add, iterAct]; exact ih (actWord s p w)

lemma actWord_mem_cellsOf1 (σ : B4) {e : ℕ} (he : e ∈ cellsOf 1) :
    actWord (signOf σ.1) (permOf σ.2) e ∈ cellsOf 1 := by
  rw [mem_cellsOf_iff] at he ⊢
  have hcw : e = wordOfCell (cellOfWord e) := (wordOfCell_cellOfWord he.1).symm
  rw [hcw, actWord_eq]
  refine ⟨wordOfCell_lt _, ?_⟩
  rw [cellOfWord_wordOfCell, actC_none_card]
  exact he.2

lemma actWord_containsWord (σ : B4) (f : Face) {e : ℕ} (he : e < 81) :
    containsWord (faceWord (actF σ f)) (actWord (signOf σ.1) (permOf σ.2) e) = true ↔
      containsWord (faceWord f) e = true := by
  have hew : e = wordOfCell (cellOfWord e) := (wordOfCell_cellOfWord he).symm
  rw [hew, actWord_eq, containsWord_iff, containsWord_iff]
  simp only [faceWord, cellOfWord_wordOfCell, actF, actC]
  constructor
  · intro h j b hfj
    have h1 := h (σ.2 j) (xor (σ.1 (σ.2 j)) b) (by simp [hfj])
    simp only [Equiv.symm_apply_apply, Option.map_eq_some_iff] at h1
    rcases h1 with ⟨b', hcb, hxb⟩
    have : b' = b := by simpa [← Bool.xor_assoc] using congrArg (xor (σ.1 (σ.2 j))) hxb
    exact this ▸ hcb
  · intro h i b hfi
    simp only [Option.map_eq_some_iff] at hfi ⊢
    rcases hfi with ⟨b₀, hfb, rfl⟩
    exact ⟨b₀, h (σ.2.symm i) b₀ hfb, rfl⟩

lemma codeDigit_eq_iff_adj {g₁ g₂ : SimpleGraph Face} (hg₁ : allowed g₁) (hg₂ : allowed g₂)
    {e : ℕ} (he : e ∈ cellsOf 1) :
    codeDigit g₁ e = codeDigit g₂ e ↔
      ∀ f h : Face, containsWord (faceWord f) e = true → containsWord (faceWord h) e = true →
        (g₁.Adj f h ↔ g₂.Adj f h) := by
  classical
  obtain ⟨a, b, c, hfilt, ha, hb, hc, hab, hac, hbc⟩ := edgeTriple_spec he
  have pair_sh : ∀ {x y : ℕ} (hx : x ∈ cellsOf 2) (hy : y ∈ cellsOf 2), x ≠ y →
      containsWord x e = true → containsWord y e = true →
      ∃ u w, shared (faceOfWord x hx) (faceOfWord y hy) u w := by
    intro x y hx hy hxy hcx hcy
    obtain ⟨u, w, _, _, _, _, hstep, hux, huy, hwx, hwy⟩ :=
      sharedCorners_of_edge he (List.mem_filter.mpr ⟨hx, hcx⟩) (List.mem_filter.mpr ⟨hy, hcy⟩) hxy
    refine ⟨vtxOfNat u, vtxOfNat w, (cubeStep_iff u w).mp hstep, ?_, ?_, ?_, ?_⟩
    · rw [← containsCorner_iff, faceWord_faceOfWord]; exact hux
    · rw [← containsCorner_iff, faceWord_faceOfWord]; exact hwx
    · rw [← containsCorner_iff, faceWord_faceOfWord]; exact huy
    · rw [← containsCorner_iff, faceWord_faceOfWord]; exact hwy
  have at_most_one : ∀ {g : SimpleGraph Face}, allowed g →
      ¬ (g.Adj (faceOfWord a ha) (faceOfWord b hb) ∧ g.Adj (faceOfWord a ha) (faceOfWord c hc)) ∧
      ¬ (g.Adj (faceOfWord a ha) (faceOfWord b hb) ∧ g.Adj (faceOfWord b hb) (faceOfWord c hc)) ∧
      ¬ (g.Adj (faceOfWord a ha) (faceOfWord c hc) ∧ g.Adj (faceOfWord b hb) (faceOfWord c hc)) := by
    intro g hg
    have ca : containsWord a e = true := by
      have : a ∈ (cellsOf 2).filter (containsWord · e) := by rw [hfilt]; simp
      exact (List.mem_filter.mp this).2
    have cb : containsWord b e = true := by
      have : b ∈ (cellsOf 2).filter (containsWord · e) := by rw [hfilt]; simp
      exact (List.mem_filter.mp this).2
    have cc : containsWord c e = true := by
      have : c ∈ (cellsOf 2).filter (containsWord · e) := by rw [hfilt]; simp
      exact (List.mem_filter.mp this).2
    have ne_f : ∀ {x y : ℕ} (hx : x ∈ cellsOf 2) (hy : y ∈ cellsOf 2), x ≠ y →
        faceOfWord x hx ≠ faceOfWord y hy := fun hx hy hne h => by
      apply hne; have := congrArg faceWord h; rwa [faceWord_faceOfWord, faceWord_faceOfWord] at this
    -- All three pairs share the SAME original edge `e` (hence the same two corners)!
    have same_sh : ∀ {x y z t : ℕ} (hx : x ∈ cellsOf 2) (hy : y ∈ cellsOf 2)
        (hz : z ∈ cellsOf 2) (ht : t ∈ cellsOf 2),
        x ≠ y → z ≠ t →
        containsWord x e = true → containsWord y e = true →
        containsWord z e = true → containsWord t e = true →
        g.Adj (faceOfWord x hx) (faceOfWord y hy) →
        g.Adj (faceOfWord z hz) (faceOfWord t ht) →
        (x = z ∧ y = t) ∨ (x = t ∧ y = z) := by
      intro x y z t hx hy hz ht hxy hzt hcx hcy hcz hct h1 h2
      obtain ⟨u, w, hs1⟩ := pair_sh hx hy hxy hcx hcy
      -- `u, w` also lie on `e`, hence on `z` and `t`!
      have he_eq : wordOfCell (edgeCellOf u w) = e :=
        unique_edge_of_shared (ne_f hx hy hxy) (edgeWordOf_mem hs1.1) he
          (containsWord_edgeCellOf.mpr ⟨hs1.2.1, hs1.2.2.1⟩)
          (containsWord_edgeCellOf.mpr ⟨hs1.2.2.2.1, hs1.2.2.2.2⟩)
          (by rwa [faceWord_faceOfWord]) (by rwa [faceWord_faceOfWord])
      have hsz : onFace u (faceOfWord z hz) ∧ onFace w (faceOfWord z hz) :=
        containsWord_edgeCellOf.mp (by rwa [he_eq, faceWord_faceOfWord])
      have hst : onFace u (faceOfWord t ht) ∧ onFace w (faceOfWord t ht) :=
        containsWord_edgeCellOf.mp (by rwa [he_eq, faceWord_faceOfWord])
      rcases hg.2.2 _ _ _ _ u w h1 h2 hs1 ⟨hs1.1, hsz.1, hsz.2, hst.1, hst.2⟩ with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · left; exact ⟨by simpa [faceWord_faceOfWord] using congrArg faceWord e1,
                     by simpa [faceWord_faceOfWord] using congrArg faceWord e2⟩
      · right; exact ⟨by simpa [faceWord_faceOfWord] using congrArg faceWord e1,
                      by simpa [faceWord_faceOfWord] using congrArg faceWord e2⟩
    refine ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨h1, h2⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩
    · rcases same_sh ha hb ha hc hab hac ca cb ca cc h1 h2 with ⟨_, e⟩ | ⟨e, _⟩
      · exact hbc e
      · exact hac e
    · rcases same_sh ha hb hb hc hab hbc ca cb cb cc h1 h2 with ⟨e, _⟩ | ⟨e, _⟩
      · exact hab e
      · exact hac e
    · rcases same_sh ha hc hb hc hac hbc ca cc cb cc h1 h2 with ⟨e, _⟩ | ⟨e, _⟩
      · exact hab e
      · exact hac e
  let fa := faceOfWord a ha; let fb := faceOfWord b hb; let fc := faceOfWord c hc
  have hmem3 : ∀ f : Face, containsWord (faceWord f) e = true → f = fa ∨ f = fb ∨ f = fc := by
    intro f hcf
    have hm : faceWord f ∈ (cellsOf 2).filter (containsWord · e) :=
      List.mem_filter.mpr ⟨faceWord_mem f, hcf⟩
    rw [hfilt] at hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with hm | hm | hm
    · left; apply faceWord_injective; rw [hm, faceWord_faceOfWord]
    · right; left; apply faceWord_injective; rw [hm, faceWord_faceOfWord]
    · right; right; apply faceWord_injective; rw [hm, faceWord_faceOfWord]
  have ca : containsWord (faceWord fa) e = true := by
    rw [faceWord_faceOfWord]
    exact (List.mem_filter.mp (by rw [hfilt]; simp : a ∈ (cellsOf 2).filter (containsWord · e))).2
  have cb : containsWord (faceWord fb) e = true := by
    rw [faceWord_faceOfWord]
    exact (List.mem_filter.mp (by rw [hfilt]; simp : b ∈ (cellsOf 2).filter (containsWord · e))).2
  have cc : containsWord (faceWord fc) e = true := by
    rw [faceWord_faceOfWord]
    exact (List.mem_filter.mp (by rw [hfilt]; simp : c ∈ (cellsOf 2).filter (containsWord · e))).2
  have m1 := at_most_one hg₁; have m2 := at_most_one hg₂
  constructor
  · intro hcd f h hcf hch
    unfold codeDigit at hcd
    simp only [hfilt, ha, hb, hc, ↓reduceDIte] at hcd
    change (if g₁.Adj fa fb then 1 else if g₁.Adj fa fc then 2 else if g₁.Adj fb fc then 3 else 0) =
      (if g₂.Adj fa fb then 1 else if g₂.Adj fa fc then 2 else if g₂.Adj fb fc then 3 else 0) at hcd
    have eq_ab : g₁.Adj fa fb ↔ g₂.Adj fa fb := by split_ifs at hcd <;> simp_all
    have eq_ac : g₁.Adj fa fc ↔ g₂.Adj fa fc := by
      constructor <;> intro hq
      · have hnp : ¬ g₁.Adj fa fb := fun hp => m1.1 ⟨hp, hq⟩
        rw [if_neg hnp, if_pos hq] at hcd
        by_cases hp₂ : g₂.Adj fa fb
        · rw [if_pos hp₂] at hcd; omega
        · rw [if_neg hp₂] at hcd
          by_cases hq₂ : g₂.Adj fa fc
          · exact hq₂
          · rw [if_neg hq₂] at hcd
            by_cases hr₂ : g₂.Adj fb fc <;> simp [hr₂] at hcd
      · have hnp : ¬ g₂.Adj fa fb := fun hp => m2.1 ⟨hp, hq⟩
        rw [if_neg hnp, if_pos hq] at hcd
        by_cases hp₁ : g₁.Adj fa fb
        · rw [if_pos hp₁] at hcd; omega
        · rw [if_neg hp₁] at hcd
          by_cases hq₁ : g₁.Adj fa fc
          · exact hq₁
          · rw [if_neg hq₁] at hcd
            by_cases hr₁ : g₁.Adj fb fc <;> simp [hr₁] at hcd
    have eq_bc : g₁.Adj fb fc ↔ g₂.Adj fb fc := by
      constructor <;> intro hr
      · have hnp : ¬ g₁.Adj fa fb := fun hp => m1.2.1 ⟨hp, hr⟩
        have hnq : ¬ g₁.Adj fa fc := fun hq => m1.2.2 ⟨hq, hr⟩
        rw [if_neg hnp, if_neg hnq, if_pos hr] at hcd
        by_cases hp₂ : g₂.Adj fa fb
        · rw [if_pos hp₂] at hcd; omega
        · rw [if_neg hp₂] at hcd
          by_cases hq₂ : g₂.Adj fa fc
          · rw [if_pos hq₂] at hcd; omega
          · rw [if_neg hq₂] at hcd
            by_cases hr₂ : g₂.Adj fb fc
            · exact hr₂
            · rw [if_neg hr₂] at hcd; omega
      · have hnp : ¬ g₂.Adj fa fb := fun hp => m2.2.1 ⟨hp, hr⟩
        have hnq : ¬ g₂.Adj fa fc := fun hq => m2.2.2 ⟨hq, hr⟩
        rw [if_neg hnp, if_neg hnq, if_pos hr] at hcd
        by_cases hp₁ : g₁.Adj fa fb
        · rw [if_pos hp₁] at hcd; omega
        · rw [if_neg hp₁] at hcd
          by_cases hq₁ : g₁.Adj fa fc
          · rw [if_pos hq₁] at hcd; omega
          · rw [if_neg hq₁] at hcd
            by_cases hr₁ : g₁.Adj fb fc
            · exact hr₁
            · rw [if_neg hr₁] at hcd; omega
    rcases hmem3 f hcf with rfl | rfl | rfl <;> rcases hmem3 h hch with rfl | rfl | rfl
    · simp
    · exact eq_ab
    · exact eq_ac
    · exact ⟨fun x => g₂.adj_symm (eq_ab.mp (g₁.adj_symm x)),
             fun x => g₁.adj_symm (eq_ab.mpr (g₂.adj_symm x))⟩
    · simp
    · exact eq_bc
    · exact ⟨fun x => g₂.adj_symm (eq_ac.mp (g₁.adj_symm x)),
             fun x => g₁.adj_symm (eq_ac.mpr (g₂.adj_symm x))⟩
    · exact ⟨fun x => g₂.adj_symm (eq_bc.mp (g₁.adj_symm x)),
             fun x => g₁.adj_symm (eq_bc.mpr (g₂.adj_symm x))⟩
    · simp
  · intro hall
    unfold codeDigit
    simp only [hfilt, ha, hb, hc, ↓reduceDIte]
    rw [hall fa fb ca cb, hall fa fc ca cc, hall fb fc cb cc]

lemma codeDigit_step_fix {σ : B4} {r₁ r₂ : RealTree}
    (hf₁ : actRT σ r₁ = r₁) (hf₂ : actRT σ r₂ = r₂)
    {e : ℕ} (he : e ∈ cellsOf 1) (hcd : codeDigit r₁.1 e = codeDigit r₂.1 e) :
    codeDigit r₁.1 (actWord (signOf σ.1) (permOf σ.2) e) =
      codeDigit r₂.1 (actWord (signOf σ.1) (permOf σ.2) e) := by
  have ha₁ : allowed r₁.1 := let ⟨_, hb⟩ := r₁.2; realizesWith_allowed hb
  have ha₂ : allowed r₂.1 := let ⟨_, hb⟩ := r₂.2; realizesWith_allowed hb
  have he' : actWord (signOf σ.1) (permOf σ.2) e ∈ cellsOf 1 := actWord_mem_cellsOf1 σ he
  have hlt : e < 81 := ((mem_cellsOf_iff 1 e).mp he).1
  rw [codeDigit_eq_iff_adj ha₁ ha₂ he']
  have hall := (codeDigit_eq_iff_adj ha₁ ha₂ he).mp hcd
  intro f h hcf hch
  have e1 : f = actF σ (actF (b4Inv σ) f) := by rw [← actF_mul, b4Mul_inv, actF_one]
  have e2 : h = actF σ (actF (b4Inv σ) h) := by rw [← actF_mul, b4Mul_inv, actF_one]
  have cf0 : containsWord (faceWord (actF (b4Inv σ) f)) e = true :=
    (actWord_containsWord σ (actF (b4Inv σ) f) hlt).mp (e1 ▸ hcf)
  have ch0 : containsWord (faceWord (actF (b4Inv σ) h)) e = true :=
    (actWord_containsWord σ (actF (b4Inv σ) h) hlt).mp (e2 ▸ hch)
  have adj1 : r₁.1.Adj f h ↔ r₁.1.Adj (actF (b4Inv σ) f) (actF (b4Inv σ) h) := by
    have hg : actG σ r₁.1 = r₁.1 := congrArg Subtype.val hf₁
    conv_lhs => rw [← hg]
    rfl
  have adj2 : r₂.1.Adj f h ↔ r₂.1.Adj (actF (b4Inv σ) f) (actF (b4Inv σ) h) := by
    have hg : actG σ r₂.1 = r₂.1 := congrArg Subtype.val hf₂
    conv_lhs => rw [← hg]
    rfl
  rw [adj1, adj2]
  exact hall _ _ cf0 ch0

def isOrbMinAux : ℕ → ℕ → List ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => true
  | k + 1, s, p, e, cur =>
      if Nat.blt cur e then false
      else if cur == e then true
      else isOrbMinAux k s p e (actWord s p cur)

def isOrbMin (s : ℕ) (p : List ℕ) (e : ℕ) : Bool :=
  isOrbMinAux 7 s p e (actWord s p e)

lemma isOrbMinAux_of_all (s : ℕ) (p : List ℕ) (e : ℕ)
    (h : ∀ m : ℕ, e ≤ iterAct m s p e) :
    ∀ (k j : ℕ), isOrbMinAux k s p e (iterAct j s p e) = true
  | 0, _ => rfl
  | k + 1, j => by
      unfold isOrbMinAux
      have hnot : Nat.blt (iterAct j s p e) e = false := by
        have hle := h j
        cases hb : Nat.blt (iterAct j s p e) e
        · rfl
        · have := Nat.blt_eq.mp hb; omega
      rw [hnot, if_neg Bool.false_ne_true]
      by_cases heq : (iterAct j s p e == e) = true
      · rw [if_pos heq]
      · rw [if_neg heq]
        have hstep : ∀ (m x : ℕ), actWord s p (iterAct m s p x) = iterAct (m + 1) s p x := by
          intro m; induction m with
          | zero => intro _; rfl
          | succ m ihm => intro x; exact ihm (actWord s p x)
        rw [hstep]; exact isOrbMinAux_of_all s p e h k (j + 1)

lemma fix_card_le (σ : B4) : by
    classical exact
      (Finset.univ.filter fun r : RealTree => actRT σ r = r).card ≤
        4 ^ (c1List.countP (isOrbMin (signOf (b4Inv σ).1) (permOf (b4Inv σ).2))) := by
  classical
  let τ := b4Inv σ
  obtain ⟨reps, hreps⟩ : ∃ reps : Finset ℕ,
      ∀ e, e ∈ reps ↔ e ∈ cellsOf 1 ∧ isOrbMin (signOf τ.1) (permOf τ.2) e = true :=
    ⟨(cellsOf 1).toFinset.filter (fun e => isOrbMin (signOf τ.1) (permOf τ.2) e = true),
     fun e => by rw [Finset.mem_filter, List.mem_toFinset]⟩
  obtain ⟨fixS, hfixS⟩ : ∃ fixS : Finset RealTree, ∀ r, r ∈ fixS ↔ actRT σ r = r :=
    ⟨Finset.univ.filter fun r => actRT σ r = r, fun r => by simp⟩
  have hfixS_eq : fixS = Finset.univ.filter (fun r : RealTree => actRT σ r = r) := by
    ext r; simp [hfixS]
  rw [← hfixS_eq]
  have hinj : Set.InjOn
      (fun (r : RealTree) (e : {x // x ∈ reps}) =>
        (⟨codeDigit r.1 e.1, codeDigit_lt r.1 e.1⟩ : Fin 4)) (fixS : Set RealTree) := by
    intro r₁ hr₁ r₂ hr₂ heq
    have hr₁' : actRT σ r₁ = r₁ := (hfixS r₁).mp hr₁
    have hr₂' : actRT σ r₂ = r₂ := (hfixS r₂).mp hr₂
    have hiter : ∀ k : ℕ, ∀ {e : ℕ}, e ∈ cellsOf 1 →
        codeDigit r₁.1 e = codeDigit r₂.1 e →
        codeDigit r₁.1 (iterAct k (signOf σ.1) (permOf σ.2) e) =
          codeDigit r₂.1 (iterAct k (signOf σ.1) (permOf σ.2) e) := by
      intro k; induction k with
      | zero => intro _ _ h; exact h
      | succ k ih =>
          intro e he h
          exact ih (actWord_mem_cellsOf1 σ he) (codeDigit_step_fix hr₁' hr₂' he h)
    have hall_e : ∀ e ∈ cellsOf 1, codeDigit r₁.1 e = codeDigit r₂.1 e := by
      intro e he
      obtain ⟨back, hback⟩ : ∃ back : Finset ℕ,
          ∀ e', e' ∈ back ↔ e' ∈ cellsOf 1 ∧ ∃ n : ℕ, iterAct n (signOf σ.1) (permOf σ.2) e' = e :=
        ⟨(cellsOf 1).toFinset.filter fun e' => ∃ n : ℕ, iterAct n (signOf σ.1) (permOf σ.2) e' = e,
         fun e' => by rw [Finset.mem_filter, List.mem_toFinset]⟩
      have hne : back.Nonempty := ⟨e, (hback e).mpr ⟨he, 0, rfl⟩⟩
      obtain ⟨e₀, he₀_in, he₀_le⟩ : ∃ e₀ ∈ back, ∀ x ∈ back, e₀ ≤ x :=
        ⟨back.min' hne, Finset.min'_mem back hne, fun x hx => Finset.min'_le back x hx⟩
      rcases (hback e₀).mp he₀_in with ⟨he₀_c1, n, hn⟩
      have hback_step : ∀ e' ∈ back, actWord (signOf τ.1) (permOf τ.2) e' ∈ back := by
        intro e' he'
        rcases (hback e').mp he' with ⟨hc1, m, hm⟩
        refine (hback _).mpr ⟨actWord_mem_cellsOf1 τ hc1, m + 1, ?_⟩
        have hlt : e' < 81 := ((mem_cellsOf_iff 1 e').mp hc1).1
        have hinv_e : actWord (signOf σ.1) (permOf σ.2)
            (actWord (signOf τ.1) (permOf τ.2) e') = e' := by
          conv_lhs => rw [← wordOfCell_cellOfWord hlt]
          rw [actWord_eq, actWord_eq, ← actC_mul, b4Mul_inv, actC_one, wordOfCell_cellOfWord hlt]
        change iterAct m (signOf σ.1) (permOf σ.2)
          (actWord (signOf σ.1) (permOf σ.2) (actWord (signOf τ.1) (permOf τ.2) e')) = e
        rw [hinv_e]; exact hm
      have hiter_mem : ∀ k : ℕ, iterAct k (signOf τ.1) (permOf τ.2) e₀ ∈ back := by
        intro k
        have hgen : ∀ m : ℕ, ∀ x ∈ back, iterAct m (signOf τ.1) (permOf τ.2) x ∈ back := by
          intro m; induction m with
          | zero => intro x hx; exact hx
          | succ m ihm => intro x hx; exact ihm _ (hback_step x hx)
        exact hgen k e₀ he₀_in
      have hmin : isOrbMin (signOf τ.1) (permOf τ.2) e₀ = true :=
        isOrbMinAux_of_all _ _ e₀ (fun m => he₀_le _ (hiter_mem m)) 7 1
      have hrep : e₀ ∈ reps := (hreps e₀).mpr ⟨he₀_c1, hmin⟩
      have hcd0 : codeDigit r₁.1 e₀ = codeDigit r₂.1 e₀ :=
        congrArg Fin.val (congrFun heq ⟨e₀, hrep⟩)
      rw [← hn]
      exact hiter n he₀_c1 hcd0
    have hmap : (cellsOf 1).map (codeDigit r₁.1) = (cellsOf 1).map (codeDigit r₂.1) :=
      List.map_congr_left hall_e
    have hcode : codeOfAllowed r₁.1 = codeOfAllowed r₂.1 := by
      unfold codeOfAllowed; rw [hmap]
    have ha₁ : allowed r₁.1 := let ⟨_, hb⟩ := r₁.2; realizesWith_allowed hb
    have ha₂ : allowed r₂.1 := let ⟨_, hb⟩ := r₂.2; realizesWith_allowed hb
    apply Subtype.ext
    rw [← graphOfHinges_codeOfAllowed ha₁, ← graphOfHinges_codeOfAllowed ha₂, hcode]
  have hle : fixS.card ≤ Fintype.card ({x // x ∈ reps} → Fin 4) := by
    rw [← Fintype.card_coe]
    exact Fintype.card_le_of_injective
      (fun r : {x // x ∈ fixS} => fun e : {x // x ∈ reps} =>
        (⟨codeDigit r.1.1 e.1, codeDigit_lt r.1.1 e.1⟩ : Fin 4))
      (fun a b h => Subtype.ext (hinj a.2 b.2 h))
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] at hle
  have hrcard : reps.card = c1List.countP (isOrbMin (signOf τ.1) (permOf τ.2)) := by
    have heq_r : reps = c1List.toFinset.filter (fun e => isOrbMin (signOf τ.1) (permOf τ.2) e = true) := by
      ext e; rw [hreps, Finset.mem_filter, List.mem_toFinset, cellsOf1_eq]
    rw [heq_r, toFinset_filter_card (cellsOf1_eq ▸ nodup_cellsOf 1)]
  rwa [hrcard] at hle

def symTerm (s : ℕ) (p : List ℕ) : ℕ :=
  if s == 0 && p == [0, 1, 2, 3] then 0
  else 4 ^ (c1List.countP (isOrbMin s p))

def symRow (s : ℕ) : ℕ := (perms4.map (symTerm s)).sum

lemma symR_0 : symRow 0 = 6610089279488 := rfl
lemma symR_1 : symRow 1 = 1305670608384 := rfl
lemma symR_2 : symRow 2 = 1305670608384 := rfl
lemma symR_3 : symRow 3 = 1112464441344 := rfl
lemma symR_4 : symRow 4 = 1305670608384 := rfl
lemma symR_5 : symRow 5 = 1112464441344 := rfl
lemma symR_6 : symRow 6 = 1112464441344 := rfl
lemma symR_7 : symRow 7 = 210454193664 := rfl
lemma symR_8 : symRow 8 = 1305670608384 := rfl
lemma symR_9 : symRow 9 = 1112464441344 := rfl
lemma symR_10 : symRow 10 = 1112464441344 := rfl
lemma symR_11 : symRow 11 = 210454193664 := rfl
lemma symR_12 : symRow 12 = 1112464441344 := rfl
lemma symR_13 : symRow 13 = 210454193664 := rfl
lemma symR_14 : symRow 14 = 210454193664 := rfl
lemma symR_15 : symRow 15 = 42950098944 := rfl

lemma sum16_of_eq (f : ℕ → ℕ)
    {n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14 n15 tot : ℕ}
    (h0 : f 0 = n0) (h1 : f 1 = n1) (h2 : f 2 = n2) (h3 : f 3 = n3)
    (h4 : f 4 = n4) (h5 : f 5 = n5) (h6 : f 6 = n6) (h7 : f 7 = n7)
    (h8 : f 8 = n8) (h9 : f 9 = n9) (h10 : f 10 = n10) (h11 : f 11 = n11)
    (h12 : f 12 = n12) (h13 : f 13 = n13) (h14 : f 14 = n14) (h15 : f 15 = n15)
    (ht : n0 + (n1 + (n2 + (n3 + (n4 + (n5 + (n6 + (n7 +
      (n8 + (n9 + (n10 + (n11 + (n12 + (n13 + (n14 + (n15 + 0))))))))))))))) = tot) :
    (∑ s ∈ Finset.range 16, f s) = tot := by
  have hr : List.range 16 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] := rfl
  rw [finset_sum_range_eq_list, hr]
  simp only [List.map, List.sum_cons, List.sum_nil]
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, ht]

lemma symRow_sum : (∑ s ∈ Finset.range 16, symRow s) = 19392325234688 :=
  sum16_of_eq symRow symR_0 symR_1 symR_2 symR_3 symR_4 symR_5 symR_6 symR_7
    symR_8 symR_9 symR_10 symR_11 symR_12 symR_13 symR_14 symR_15 rfl

lemma le_of_le_of_eq_nat {a b c : ℕ} (h1 : a ≤ b) (h2 : b = c) : a ≤ c := h2 ▸ h1

lemma sym_b4_sum_eq :
    (∑ σ : B4, symTerm (signOf (b4Inv σ).1) (permOf (b4Inv σ).2)) = 19392325234688 := by
  have hinv_sum : (∑ σ : B4, symTerm (signOf (b4Inv σ).1) (permOf (b4Inv σ).2)) =
      ∑ σ : B4, symTerm (signOf σ.1) (permOf σ.2) :=
    Equiv.sum_comp ⟨b4Inv, b4Inv, b4Inv_inv, b4Inv_inv⟩
      (fun σ => symTerm (signOf σ.1) (permOf σ.2))
  have hinj : Function.Injective (fun σ : B4 => (signOf σ.1, permOf σ.2)) := by
    rintro ⟨s₁, π₁⟩ ⟨s₂, π₂⟩ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (signOf_inj h.1) (permOf_inj h.2)
  have hcode_sum : (∑ σ : B4, symTerm (signOf σ.1) (permOf σ.2)) =
      ∑ sp ∈ Finset.range 16 ×ˢ perms4.toFinset, symTerm sp.1 sp.2 := by
    rw [← b4_to_code_bij, Finset.sum_image (fun a _ b _ h => hinj h)]
  have hnd : perms4.Nodup := by
    have hcard_eq : (Finset.range 16 ×ˢ perms4.toFinset).card = 384 := by
      rw [← b4_to_code_bij, Finset.card_image_of_injective _ hinj, Finset.card_univ, card_b4]
    rw [Finset.card_product, Finset.card_range] at hcard_eq
    have hc24 : perms4.toFinset.card = 24 := by omega
    have hlen : perms4.length = 24 := rfl
    exact list_nodup_of_toFinset_card (hc24.trans hlen.symm)
  have hlist_sum : (∑ sp ∈ Finset.range 16 ×ˢ perms4.toFinset, symTerm sp.1 sp.2) =
      ∑ s ∈ Finset.range 16, symRow s := by
    rw [Finset.sum_product]
    exact Finset.sum_congr rfl fun s _ => list_toFinset_sum hnd (symTerm s)
  exact hinv_sum.trans (hcode_sum.trans (hlist_sum.trans symRow_sum))

lemma sym_pairs_le : by
    classical exact
      (∑ σ ∈ (Finset.univ : Finset B4).filter (· ≠ b4One),
        (Finset.univ.filter fun r : RealTree => actRT σ r = r).card) ≤ 19392325234688 := by
  classical
  refine le_of_le_of_eq_nat ?_ sym_b4_sum_eq
  refine le_trans (Finset.sum_le_sum fun σ hσ => ?_)
    (Finset.sum_le_sum_of_subset (Finset.subset_univ _))
  rw [Finset.mem_filter] at hσ
  have hne_inv : b4Inv σ ≠ b4One := fun h =>
    hσ.2 (by rw [← b4Inv_inv σ, h, b4Inv_one])
  have hcond : (signOf (b4Inv σ).1 == 0 && permOf (b4Inv σ).2 == [0, 1, 2, 3]) = false := by
    cases hc : (signOf (b4Inv σ).1 == 0 && permOf (b4Inv σ).2 == [0, 1, 2, 3])
    · rfl
    · exfalso
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      have e0 : 0 = signOf b4One.1 := rfl
      have ep : [0, 1, 2, 3] = permOf b4One.2 := rfl
      exact hne_inv (Prod.ext (signOf_inj (hc.1.trans e0)) (permOf_inj (hc.2.trans ep)))
  unfold symTerm; rw [hcond]; exact fix_card_le σ
lemma card_sSym_le : sSym.card ≤ 101001693930 := by
  classical
  let P : Finset (B4 × RealTree) :=
    Finset.univ.filter fun p => p.1 ≠ b4One ∧ actRT p.1 p.2 = p.2
  let block (m : Mesh) : Finset (B4 × RealTree) :=
    P.filter fun p => meshOfReal p.2 = m
  have hblock_ge : ∀ m ∈ sSym, 192 ≤ (block m).card := by
    intro m hm
    have hnot : m ∉ sFree := (Finset.mem_sdiff.mp hm).2
    obtain ⟨r, hrm⟩ := meshOfReal_surj m
    have hstab_ge : 2 ≤ (Finset.univ.filter fun σ : B4 => actRT σ r = r).card := by
      have hne_exists : ∃ σ : B4, actRT σ r = r ∧ σ ≠ b4One := by
        by_contra hall; push Not at hall
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ m, r, hrm, hall⟩)
      rcases hne_exists with ⟨σ₀, hσ₀, hne₀⟩
      have hsub : ({b4One, σ₀} : Finset B4) ⊆ Finset.univ.filter fun σ => actRT σ r = r := by
        intro τ hτ
        simp only [Finset.mem_insert, Finset.mem_singleton] at hτ
        rw [Finset.mem_filter]
        rcases hτ with rfl | rfl
        · exact ⟨Finset.mem_univ _, actRT_one r⟩
        · exact ⟨Finset.mem_univ _, hσ₀⟩
      exact le_trans (by rw [Finset.card_pair hne₀.symm]) (Finset.card_le_card hsub)
    let stab := Finset.univ.filter fun σ : B4 => actRT σ r = r
    let orb := Finset.univ.image fun σ : B4 => actRT σ r
    have hfiber : ∀ r' ∈ orb,
        (Finset.univ.filter fun σ : B4 => actRT σ r = r').card = stab.card := by
      intro r' hr'
      rw [Finset.mem_image] at hr'
      rcases hr' with ⟨σ₀, _, rfl⟩
      refine Finset.card_bij (fun σ _ => b4Mul (b4Inv σ₀) σ)
        (fun σ hσ => ?_)
        (fun a _ b _ h => by
          simpa [← b4Mul_assoc, b4Mul_inv, b4One_mul] using congrArg (b4Mul σ₀) h)
        (fun τ hτ => ⟨b4Mul σ₀ τ, ?_, by rw [← b4Mul_assoc, b4Inv_mul, b4One_mul]⟩)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, stab] at hσ ⊢
        rw [actRT_mul, hσ, ← actRT_mul, b4Inv_mul, actRT_one]
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, stab] at hτ ⊢
        rw [actRT_mul, hτ]
    have horb_stab : orb.card * stab.card = 384 := by
      have hpart : (∑ r' ∈ orb, (Finset.univ.filter fun σ : B4 => actRT σ r = r').card) =
          (Finset.univ : Finset B4).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext σ; simp [orb]
        · intro r₁ _ r₂ _ hne
          exact Finset.disjoint_left.mpr fun σ h1 h2 =>
            hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, Finset.card_univ, card_b4]
        at hpart
      exact hpart
    have hconj : ∀ r' ∈ orb,
        (Finset.univ.filter fun σ : B4 => σ ≠ b4One ∧ actRT σ r' = r').card = stab.card - 1 := by
      intro r' hr'
      rw [Finset.mem_image] at hr'
      rcases hr' with ⟨σ₀, _, rfl⟩
      have hsc : (Finset.univ.filter fun σ : B4 => actRT σ (actRT σ₀ r) = actRT σ₀ r).card =
          stab.card := by
        refine Finset.card_bij (fun σ _ => b4Mul (b4Mul (b4Inv σ₀) σ) σ₀)
          (fun σ hσ => ?_)
          (fun a _ b _ h => by
            have h1 := congrArg (fun x => b4Mul (b4Mul σ₀ x) (b4Inv σ₀)) h
            have hsimp : ∀ x : B4,
                b4Mul (b4Mul σ₀ (b4Mul (b4Mul (b4Inv σ₀) x) σ₀)) (b4Inv σ₀) = x := fun x => by
              rw [b4Mul_assoc σ₀, b4Mul_assoc (b4Mul (b4Inv σ₀) x), b4Mul_inv, b4Mul_one,
                  ← b4Mul_assoc, b4Mul_inv, b4One_mul]
            rwa [hsimp a, hsimp b] at h1)
          (fun τ hτ => ⟨b4Mul (b4Mul σ₀ τ) (b4Inv σ₀), ?_, by
            rw [b4Mul_assoc (b4Inv σ₀), b4Mul_assoc (b4Mul σ₀ τ), b4Inv_mul, b4Mul_one,
                ← b4Mul_assoc, b4Inv_mul, b4One_mul]⟩)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, stab] at hσ ⊢
          rw [actRT_mul, actRT_mul, hσ, ← actRT_mul, b4Inv_mul, actRT_one]
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, stab] at hτ ⊢
          rw [actRT_mul, actRT_mul, ← actRT_mul (b4Inv σ₀), b4Inv_mul, actRT_one, hτ]
      have herase : (Finset.univ.filter fun σ : B4 => σ ≠ b4One ∧
          actRT σ (actRT σ₀ r) = actRT σ₀ r) =
          (Finset.univ.filter fun σ : B4 => actRT σ (actRT σ₀ r) = actRT σ₀ r).erase b4One := by
        ext σ; simp
      rw [herase, Finset.card_erase_of_mem (by simp [actRT_one]), hsc]
    let sub : Finset (B4 × RealTree) :=
      orb.biUnion fun r' =>
        (Finset.univ.filter fun σ : B4 => σ ≠ b4One ∧ actRT σ r' = r').image (fun σ => (σ, r'))
    have hsub_block : sub ⊆ block m := by
      intro p hp
      rw [Finset.mem_biUnion] at hp
      rcases hp with ⟨r', hr', hp⟩
      rw [Finset.mem_image] at hr' hp
      rcases hr' with ⟨σ₀, _, rfl⟩
      rcases hp with ⟨σ, hσ, rfl⟩
      rw [Finset.mem_filter] at hσ
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ.2⟩, (meshOfReal_actRT σ₀ r).trans hrm⟩
    have hsub_card : sub.card = orb.card * (stab.card - 1) := by
      rw [Finset.card_biUnion]
      · have hterm : ∀ r' ∈ orb,
            ((Finset.univ.filter fun σ : B4 => σ ≠ b4One ∧ actRT σ r' = r').image
              (fun σ => (σ, r'))).card = stab.card - 1 := by
          intro r' hr'
          rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), hconj r' hr']
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
      · intro r₁ _ r₂ _ hne
        refine Finset.disjoint_left.mpr fun p hp₁ hp₂ => ?_
        simp only [Finset.mem_image] at hp₁ hp₂
        rcases hp₁ with ⟨_, _, rfl⟩; rcases hp₂ with ⟨_, _, heq⟩
        exact hne (Prod.mk.inj heq).2.symm
    have h192 : 192 ≤ orb.card * (stab.card - 1) := by
      have hs : 2 ≤ stab.card := hstab_ge
      have ho : orb.card ≤ 192 := by
        have h2m : orb.card * 2 ≤ orb.card * stab.card := Nat.mul_le_mul_left orb.card hs
        omega
      have hexp : orb.card * (stab.card - 1) + orb.card = 384 := by
        have : stab.card - 1 + 1 = stab.card := by omega
        calc orb.card * (stab.card - 1) + orb.card = orb.card * (stab.card - 1 + 1) := by ring
          _ = 384 := by rw [this, horb_stab]
      omega
    exact le_trans h192 (hsub_card ▸ Finset.card_le_card hsub_block)
  have hdisj : (sSym : Set Mesh).PairwiseDisjoint block := by
    intro m₁ _ m₂ _ hne
    exact Finset.disjoint_left.mpr fun p hp₁ hp₂ =>
      hne ((Finset.mem_filter.mp hp₁).2.symm.trans (Finset.mem_filter.mp hp₂).2)
  have h192_mul : 192 * sSym.card ≤ P.card := by
    calc 192 * sSym.card = ∑ _m ∈ sSym, 192 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ m ∈ sSym, (block m).card := Finset.sum_le_sum hblock_ge
      _ = (sSym.biUnion block).card := (Finset.card_biUnion hdisj).symm
      _ ≤ P.card := Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ _)
  have hP_eq : P.card = ∑ σ ∈ (Finset.univ : Finset B4).filter (· ≠ b4One),
      (Finset.univ.filter fun r : RealTree => actRT σ r = r).card := by
    have : P = ((Finset.univ : Finset B4).filter (· ≠ b4One)).biUnion fun σ =>
        (Finset.univ.filter fun r : RealTree => actRT σ r = r).image (fun r => (σ, r)) := by
      ext ⟨σ, r⟩; simp [P]
    rw [this, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun σ _ =>
        Finset.card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).2
    · intro σ₁ _ σ₂ _ hne
      refine Finset.disjoint_left.mpr fun p hp₁ hp₂ => ?_
      simp only [Finset.mem_image] at hp₁ hp₂
      rcases hp₁ with ⟨_, _, rfl⟩; rcases hp₂ with ⟨_, _, h⟩
      exact hne (Prod.mk.inj h).1.symm
  have hP_le : P.card ≤ 19392325234688 := hP_eq ▸ sym_pairs_le
  omega

/-! #### 5.4 Root-degree weight `352` on `sFree` and 8-even-star Corner-4 decomposition -/

lemma realTree_card_edges (r : RealTree) : by
    classical exact r.1.edgeFinset.card = 23 := by
  classical
  have ha : allowed r.1 := let ⟨_, hb⟩ := r.2; realizesWith_allowed hb
  have hlen : (hinges (codeOfAllowed r.1)).length = 23 := hinges_length_codeOfAllowed ha
  have hcard := card_edgeFinset_graphOfHinges (codeOfAllowed r.1)
  have heq : graphOfHinges (codeOfAllowed r.1) = r.1 := graphOfHinges_codeOfAllowed ha
  have hcongr : ∀ (g₁ g₂ : SimpleGraph Face) [Fintype g₁.edgeSet] [Fintype g₂.edgeSet],
      g₁ = g₂ → g₁.edgeFinset.card = g₂.edgeFinset.card := by
    rintro g₁ _ _ _ rfl; convert rfl
  exact (hcongr _ _ heq).symm.trans (hcard.trans hlen)

lemma realTree_deg_pos (r : RealTree) (f : Face) : by
    classical exact 1 ≤ r.1.degree f := by
  classical
  have htree : r.1.IsTree := let ⟨_, _, _, ht, _⟩ := r.2; ht
  obtain ⟨h, hne⟩ : ∃ h : Face, f ≠ h := by
    have hc : 1 < Fintype.card Face := by rw [card_face]; omega
    have : Nontrivial Face := Fintype.one_lt_card_iff_nontrivial.mp hc
    exact (exists_ne f).imp fun _ h => h.symm
  obtain ⟨w⟩ := htree.1 f h
  cases w with
  | nil => exact absurd rfl hne
  | @cons _ y _ hfy _ =>
      rw [← r.1.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨y, (r.1.mem_neighborFinset f y).mpr hfy⟩

lemma sum_sub_one_eq {α : Type*} (s : Finset α) (f : α → ℕ) (h : ∀ x ∈ s, 1 ≤ f x) :
    (∑ x ∈ s, (f x - 1)) = (∑ x ∈ s, f x) - s.card := by
  classical
  have hadd : (∑ x ∈ s, (f x - 1)) + s.card = ∑ x ∈ s, f x := by
    have hc : s.card = ∑ _x ∈ s, 1 := by simp
    rw [hc, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x hx => Nat.sub_add_cancel (h x hx)
  omega

lemma orbit_rootDeg_sum (r : RealTree) : by
    classical exact (∑ σ : B4, ((actRT σ r).1.degree rootFace - 1)) = 352 := by
  classical
  have hdeg_act : ∀ σ : B4,
      (actRT σ r).1.degree rootFace = r.1.degree (actF (b4Inv σ) rootFace) := by
    intro σ
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun h _ => actF (b4Inv σ) h)
      (fun h hh => (r.1.mem_neighborFinset _ _).mpr (((actRT σ r).1.mem_neighborFinset _ _).mp hh))
      (fun a _ b _ he => (actFEquiv (b4Inv σ)).injective he)
      (fun h₀ hh₀ => ⟨actF σ h₀, ?_, by rw [← actF_mul, b4Inv_mul, actF_one]⟩)
    rw [(actRT σ r).1.mem_neighborFinset]
    rw [r.1.mem_neighborFinset] at hh₀
    change r.1.Adj (actF (b4Inv σ) rootFace) (actF (b4Inv σ) (actF σ h₀))
    rwa [← actF_mul, b4Inv_mul, actF_one]
  simp_rw [hdeg_act]
  have hfib : (∑ σ : B4, (r.1.degree (actF (b4Inv σ) rootFace) - 1)) =
      ∑ f : Face, (Finset.univ.filter fun σ : B4 => actF (b4Inv σ) rootFace = f).card *
        (r.1.degree f - 1) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun σ : B4 => actF (b4Inv σ) rootFace)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun f _ => ?_
    have : ∀ σ ∈ Finset.univ.filter (fun σ : B4 => actF (b4Inv σ) rootFace = f),
        r.1.degree (actF (b4Inv σ) rootFace) - 1 = r.1.degree f - 1 := by
      intro σ hσ; rw [(Finset.mem_filter.mp hσ).2]
    rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul]
  rw [hfib]
  simp_rw [card_actF_inv_rootFace, ← Finset.mul_sum]
  rw [sum_sub_one_eq Finset.univ _ (fun f _ => realTree_deg_pos r f),
      SimpleGraph.sum_degrees_eq_twice_card_edges, realTree_card_edges r,
      Finset.card_univ, card_face]
  omega

lemma mul_sFree_le_rootDeg_sum : by
    classical exact 352 * sFree.card ≤ ∑ r : RealTree, (r.1.degree rootFace - 1) := by
  classical
  let orbOf (m : Mesh) : Finset RealTree :=
    if hm : m ∈ sFree then
      Finset.univ.image (fun σ : B4 => actRT σ ((Finset.mem_filter.mp hm).2.choose))
    else ∅
  have horb_sum : ∀ m ∈ sFree,
      (∑ r ∈ orbOf m, (r.1.degree rootFace - 1)) = 352 := by
    intro m hm
    have hspec := (Finset.mem_filter.mp hm).2.choose_spec
    set r₀ := (Finset.mem_filter.mp hm).2.choose
    have hinj : Function.Injective (fun σ : B4 => actRT σ r₀) := by
      intro σ₁ σ₂ h
      dsimp only at h
      have h1 : actRT (b4Mul (b4Inv σ₂) σ₁) r₀ = r₀ := by
        rw [actRT_mul, h, ← actRT_mul, b4Inv_mul, actRT_one]
      have h2 := hspec.2 _ h1
      simpa [← b4Mul_assoc, b4Mul_inv, b4One_mul, b4Mul_one] using congrArg (b4Mul σ₂) h2
    have ho : orbOf m = Finset.univ.image (fun σ : B4 => actRT σ r₀) := dif_pos hm
    rw [ho, Finset.sum_image (fun a _ b _ h => hinj h)]
    exact orbit_rootDeg_sum r₀
  have hdisj : (sFree : Set Mesh).PairwiseDisjoint orbOf := by
    intro m₁ hm₁ m₂ hm₂ hne
    refine Finset.disjoint_left.mpr fun r hr₁ hr₂ => ?_
    have h1 : orbOf m₁ = _ := dif_pos hm₁
    have h2 : orbOf m₂ = _ := dif_pos hm₂
    rw [h1, Finset.mem_image] at hr₁
    rw [h2, Finset.mem_image] at hr₂
    rcases hr₁ with ⟨σ₁, _, rfl⟩
    rcases hr₂ with ⟨σ₂, _, heq⟩
    have em₁ : meshOfReal (actRT σ₁ _) = m₁ :=
      (meshOfReal_actRT σ₁ _).trans (Finset.mem_filter.mp hm₁).2.choose_spec.1
    have em₂ : meshOfReal (actRT σ₂ _) = m₂ :=
      (meshOfReal_actRT σ₂ _).trans (Finset.mem_filter.mp hm₂).2.choose_spec.1
    exact hne (em₁.symm.trans (heq ▸ em₂))
  calc 352 * sFree.card = ∑ _m ∈ sFree, 352 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ = ∑ m ∈ sFree, ∑ r ∈ orbOf m, (r.1.degree rootFace - 1) :=
        Finset.sum_congr rfl fun m hm => (horb_sum m hm).symm
    _ = ∑ r ∈ sFree.biUnion orbOf, (r.1.degree rootFace - 1) := (Finset.sum_biUnion hdisj).symm
    _ ≤ ∑ r : RealTree, (r.1.degree rootFace - 1) :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-! #### 5.5 Orientation toward `rootFace` and the 8 even-vertex stars -/

noncomputable def rPath (r : RealTree) (u : Face) : r.1.Walk u rootFace :=
  ((show r.1.IsTree from let ⟨_, _, _, ht, _⟩ := r.2; ht).existsUnique_path u rootFace).choose

lemma rPath_isPath (r : RealTree) (u : Face) : (rPath r u).IsPath :=
  ((show r.1.IsTree from let ⟨_, _, _, ht, _⟩ := r.2; ht).existsUnique_path u rootFace).choose_spec.1

lemma rPath_unique (r : RealTree) {u : Face} (p : r.1.Walk u rootFace) (hp : p.IsPath) :
    p = rPath r u :=
  ((show r.1.IsTree from let ⟨_, _, _, ht, _⟩ := r.2; ht).existsUnique_path u rootFace).choose_spec.2 p hp

noncomputable def rDist (r : RealTree) (u : Face) : ℕ := (rPath r u).length

def walkNext {g : SimpleGraph Face} : ∀ {u v : Face}, g.Walk u v → u ≠ v → Face
  | _, _, .nil, h => absurd rfl h
  | _, _, .cons (v := w) _ _, _ => w

noncomputable def rParent (r : RealTree) (u : Face) (hu : u ≠ rootFace) : Face :=
  walkNext (rPath r u) hu

lemma rParent_spec (r : RealTree) (u : Face) (hu : u ≠ rootFace) :
    r.1.Adj u (rParent r u hu) ∧ rDist r u = rDist r (rParent r u hu) + 1 := by
  unfold rParent rDist
  have hp := rPath_isPath r u
  generalize hw : rPath r u = w at hp ⊢
  cases w with
  | nil => exact absurd rfl hu
  | @cons _ v _ huv rest =>
      have hrest : rest = rPath r v := rPath_unique r rest hp.of_cons
      dsimp only [walkNext, SimpleGraph.Walk.length]
      rw [← hrest]
      exact ⟨huv, rfl⟩

lemma rParent_eq_root_iff (r : RealTree) (u : Face) (hu : u ≠ rootFace) :
    rParent r u hu = rootFace ↔ r.1.Adj u rootFace := by
  refine ⟨fun h => h ▸ (rParent_spec r u hu).1, fun hadj => ?_⟩
  let p : r.1.Walk u rootFace := .cons hadj .nil
  have hp : p.IsPath := SimpleGraph.Walk.IsPath.cons (by simp) (by simp [hu])
  have heq : rPath r u = p := (rPath_unique r p hp).symm
  unfold rParent; rw [heq]; rfl

noncomputable def pEdge (r : RealTree) (u : Face) (hu : u ≠ rootFace) : ℕ := by
  classical
  have ha : allowed r.1 := let ⟨_, hb⟩ := r.2; realizesWith_allowed hb
  have hsh := ha.2.1 u (rParent r u hu) (rParent_spec r u hu).1
  exact wordOfCell (edgeCellOf hsh.choose hsh.choose_spec.choose)

lemma pEdge_spec (r : RealTree) (u : Face) (hu : u ≠ rootFace) :
    pEdge r u hu ∈ cellsOf 1 ∧
      containsWord (faceWord u) (pEdge r u hu) = true ∧
      containsWord (faceWord (rParent r u hu)) (pEdge r u hu) = true := by
  classical
  have ha : allowed r.1 := let ⟨_, hb⟩ := r.2; realizesWith_allowed hb
  have hsh := ha.2.1 u (rParent r u hu) (rParent_spec r u hu).1
  have hs := hsh.choose_spec.choose_spec
  exact ⟨edgeWordOf_mem hs.1,
    containsWord_edgeCellOf.mpr ⟨hs.2.1, hs.2.2.1⟩,
    containsWord_edgeCellOf.mpr ⟨hs.2.2.2.1, hs.2.2.2.2⟩⟩

lemma pEdge_inj (r : RealTree) {u₁ u₂ : Face} (h₁ : u₁ ≠ rootFace) (h₂ : u₂ ≠ rootFace)
    (he : pEdge r u₁ h₁ = pEdge r u₂ h₂) : u₁ = u₂ := by
  have ha : allowed r.1 := let ⟨_, hb⟩ := r.2; realizesWith_allowed hb
  have hsh₁ := ha.2.1 u₁ (rParent r u₁ h₁) (rParent_spec r u₁ h₁).1
  have hs₁ := hsh₁.choose_spec.choose_spec
  set x := hsh₁.choose; set y := hsh₁.choose_spec.choose
  have hpe : wordOfCell (edgeCellOf x y) = pEdge r u₂ h₂ := he
  obtain ⟨_, cu₂, cp₂⟩ := pEdge_spec r u₂ h₂
  have on_u₂ := containsWord_edgeCellOf.mp (hpe.symm ▸ cu₂)
  have on_p₂ := containsWord_edgeCellOf.mp (hpe.symm ▸ cp₂)
  have hs₂ : shared u₂ (rParent r u₂ h₂) x y := ⟨hs₁.1, on_u₂.1, on_u₂.2, on_p₂.1, on_p₂.2⟩
  rcases ha.2.2 _ _ _ _ x y (rParent_spec r u₁ h₁).1 (rParent_spec r u₂ h₂).1 hs₁ hs₂ with
    ⟨eu, _⟩ | ⟨e1, e2⟩
  · exact eu
  · have d1 := (rParent_spec r u₁ h₁).2
    have d2 := (rParent_spec r u₂ h₂).2
    rw [e2] at d1; rw [← e1] at d2; omega

def evList : List ℕ := [0, 15, 3, 12, 5, 10, 6, 9]

def evVtx (j : ℕ) : ℕ := evList.getD j 0

def slotA (s : ℕ) : ℕ := [0, 2, 0, 1, 0, 1].getD s 0
def slotB (s : ℕ) : ℕ := [1, 3, 2, 3, 3, 2].getD s 0

def starEdge (j k : ℕ) : ℕ :=
  let v := evVtx j
  let d (i : ℕ) : ℕ := if i == k then 0 else if (v / 2 ^ i) % 2 == 1 then 2 else 1
  d 0 + 3 * d 1 + 9 * d 2 + 27 * d 3

def starFace (j s : ℕ) : ℕ :=
  let v := evVtx j
  let a := slotA s; let b := slotB s
  let d (i : ℕ) : ℕ := if i == a || i == b then 0 else if (v / 2 ^ i) % 2 == 1 then 2 else 1
  d 0 + 3 * d 1 + 9 * d 2 + 27 * d 3

def edgeSlotTriple (k : ℕ) : ℕ × ℕ × ℕ :=
  match k with
  | 0 => (0, 2, 4)
  | 1 => (0, 3, 5)
  | 2 => (1, 2, 5)
  | _ => (1, 3, 4)

def arcOf (k c : ℕ) : Option (ℕ × ℕ) :=
  let (a, b, d) := edgeSlotTriple k
  match c with
  | 1 => some (a, b)
  | 2 => some (b, a)
  | 3 => some (a, d)
  | 4 => some (d, a)
  | 5 => some (b, d)
  | 6 => some (d, b)
  | _ => none

lemma starEdge_cover (e : ℕ) (he : e ∈ cellsOf 1) :
    ∃ j < 8, ∃ k < 4, starEdge j k = e := by
  have hb : (c1List.all fun e =>
      (((List.range 8).map fun j =>
        (List.range 4).countP fun k => starEdge j k == e).sum == 1)) = true := rfl
  have hc := beq_iff_eq.mp (List.all_eq_true.mp hb e (cellsOf1_eq ▸ he))
  by_contra hno; push Not at hno
  have hz : ∀ j ∈ List.range 8, ((List.range 4).countP fun k => starEdge j k == e) = 0 := by
    intro j hj; rw [List.mem_range] at hj
    rw [List.countP_eq_zero]
    intro k hk; rw [List.mem_range] at hk
    simp [hno j hj k hk]
  have : (((List.range 8).map fun j =>
      (List.range 4).countP fun k => starEdge j k == e).sum) = 0 :=
    List.sum_eq_zero (by intro x hx; rw [List.mem_map] at hx; rcases hx with ⟨j, hj, rfl⟩; exact hz j hj)
  omega

lemma starEdge_inj :
    ∀ {j₁ k₁ j₂ k₂ : ℕ}, j₁ < 8 → k₁ < 4 → j₂ < 8 → k₂ < 4 →
      starEdge j₁ k₁ = starEdge j₂ k₂ → j₁ = j₂ ∧ k₁ = k₂ := by
  have hinj_b :
      ((List.range 8).all fun j₁ => (List.range 4).all fun k₁ =>
        (List.range 8).all fun j₂ => (List.range 4).all fun k₂ =>
          !(starEdge j₁ k₁ == starEdge j₂ k₂) || (j₁ == j₂ && k₁ == k₂)) = true := rfl
  intro j₁ k₁ j₂ k₂ hj₁ hk₁ hj₂ hk₂ heq
  have h := List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hinj_b
      j₁ (List.mem_range.mpr hj₁)) k₁ (List.mem_range.mpr hk₁))
      j₂ (List.mem_range.mpr hj₂)) k₂ (List.mem_range.mpr hk₂)
  simp [heq] at h; exact h

lemma starFace_mem {j s : ℕ} (hj : j < 8) (hs : s < 6) : starFace j s ∈ cellsOf 2 := by
  have h1 : ((List.range 8).all fun j => (List.range 6).all fun s =>
      c2List.contains (starFace j s)) = true := rfl
  have h2 := List.all_eq_true.mp (List.all_eq_true.mp h1 j (List.mem_range.mpr hj))
    s (List.mem_range.mpr hs)
  rw [cellsOf2_eq]; exact List.contains_iff_mem.mp h2

def starFaceF (j : Fin 8) (s : Fin 6) : Face :=
  faceOfWord (starFace j.val s.val) (starFace_mem j.isLt s.isLt)

lemma starFaceF_inj (j : Fin 8) : Function.Injective (starFaceF j) := by
  have hb : ((List.range 8).all fun j => (List.range 6).all fun s₁ => (List.range 6).all fun s₂ =>
      !(starFace j s₁ == starFace j s₂) || (s₁ == s₂)) = true := rfl
  intro s₁ s₂ h
  have hw : starFace j.val s₁.val = starFace j.val s₂.val := by
    have := congrArg faceWord h; simpa [starFaceF, faceWord_faceOfWord] using this
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hb
    j.val (List.mem_range.mpr j.isLt)) s₁.val (List.mem_range.mpr s₁.isLt))
    s₂.val (List.mem_range.mpr s₂.isLt)
  simp [hw] at h1; exact Fin.ext h1

lemma onFace_evVtx (j : Fin 8) (s : Fin 6) :
    onFace (vtxOfNat (evVtx j.val)) (starFaceF j s) := by
  have hb : ((List.range 8).all fun j => (List.range 6).all fun s =>
      containsCorner (starFace j s) (evVtx j)) = true := rfl
  have h := List.all_eq_true.mp (List.all_eq_true.mp hb
    j.val (List.mem_range.mpr j.isLt)) s.val (List.mem_range.mpr s.isLt)
  rw [← containsCorner_iff]; simpa [starFaceF, faceWord_faceOfWord] using h

lemma arcOf_spec {j k c t q : ℕ} (hj : j < 8) (hk : k < 4) (hc : c < 7)
    (ha : arcOf k c = some (t, q)) :
    t < 6 ∧ q < 6 ∧ t ≠ q ∧
      containsWord (starFace j t) (starEdge j k) = true ∧
      containsWord (starFace j q) (starEdge j k) = true := by
  have hb : ((List.range 8).all fun j => (List.range 4).all fun k => (List.range 7).all fun c =>
      match arcOf k c with
      | some (t, q) =>
          Nat.blt t 6 && Nat.blt q 6 && (t != q) &&
          containsWord (starFace j t) (starEdge j k) &&
          containsWord (starFace j q) (starEdge j k)
      | none => true) = true := rfl
  have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hb
    j (List.mem_range.mpr hj)) k (List.mem_range.mpr hk)) c (List.mem_range.mpr hc)
  rw [ha] at h
  simp only [Bool.and_eq_true, Nat.blt_eq, bne_iff_ne, ne_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

lemma arcOf_exists {j k f h : ℕ} (hj : j < 8) (hk : k < 4)
    (hf : f ∈ cellsOf 2) (hh : h ∈ cellsOf 2) (hne : f ≠ h)
    (hcf : containsWord f (starEdge j k) = true) (hch : containsWord h (starEdge j k) = true) :
    ∃ c : Fin 7, ∃ t q : Fin 6, arcOf k c.val = some (t.val, q.val) ∧
      starFace j t.val = f ∧ starFace j q.val = h := by
  have hb : ((List.range 8).all fun j => (List.range 4).all fun k =>
      c2List.all fun f => c2List.all fun h =>
        !(f != h && containsWord f (starEdge j k) && containsWord h (starEdge j k)) ||
        ((List.range 7).any fun c =>
          match arcOf k c with
          | some (t, q) => starFace j t == f && starFace j q == h
          | none => false)) = true := rfl
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hb
    j (List.mem_range.mpr hj)) k (List.mem_range.mpr hk))
    f (cellsOf2_eq ▸ hf)) h (cellsOf2_eq ▸ hh)
  have hcond : (f != h && containsWord f (starEdge j k) && containsWord h (starEdge j k)) = true := by
    simp [hne, hcf, hch]
  rw [hcond] at h1
  simp only [Bool.not_true, Bool.false_or, List.any_eq_true, List.mem_range] at h1
  rcases h1 with ⟨c, hc, hm⟩
  cases ha : arcOf k c with
  | none => rw [ha] at hm; cases hm
  | some tq =>
      rcases tq with ⟨t, q⟩
      rw [ha] at hm; simp only [Bool.and_eq_true, beq_iff_eq] at hm
      have sp := arcOf_spec hj hk hc ha
      exact ⟨⟨c, hc⟩, ⟨t, sp.1⟩, ⟨q, sp.2.1⟩, ha, hm.1, hm.2⟩

lemma starFace_eq_root_iff (j : Fin 8) (s : Fin 6) :
    starFaceF j s = rootFace ↔ (j.val = 0 ∨ j.val = 2) ∧ s.val = 0 := by
  have hb : ((List.range 8).all fun j => (List.range 6).all fun s =>
      (starFace j s == 36) == ((j == 0 || j == 2) && s == 0)) = true := rfl
  have h := List.all_eq_true.mp (List.all_eq_true.mp hb
    j.val (List.mem_range.mpr j.isLt)) s.val (List.mem_range.mpr s.isLt)
  rw [← faceWord_injective.eq_iff, faceWord_rootFace]
  unfold starFaceF; rw [faceWord_faceOfWord]
  rw [beq_iff_eq] at h
  have := congrArg (· = true) h
  simpa [beq_iff_eq] using this

abbrev StarCfg := Fin 4 → Fin 7

noncomputable def starCfg (r : RealTree) (j : Fin 8) (k : Fin 4) : Fin 7 := by
  classical
  exact if hex : ∃ u : {x : Face // x ≠ rootFace}, pEdge r u.1 u.2 = starEdge j.val k.val then
    let u := hex.choose
    let hu := hex.choose_spec
    let sp := pEdge_spec r u.1 u.2
    (arcOf_exists j.isLt k.isLt (faceWord_mem u.1) (faceWord_mem (rParent r u.1 u.2))
      (fun e => (r.1.ne_of_adj (rParent_spec r u.1 u.2).1) (faceWord_injective e))
      (hu ▸ sp.2.1) (hu ▸ sp.2.2)).choose
  else 0

lemma starCfg_arc (r : RealTree) (j : Fin 8) (k : Fin 4) :
    (∀ u (hu : u ≠ rootFace), pEdge r u hu = starEdge j.val k.val →
      ∃ t q : Fin 6, arcOf k.val (starCfg r j k).val = some (t.val, q.val) ∧
        starFaceF j t = u ∧ starFaceF j q = rParent r u hu) ∧
    (∀ t q : ℕ, arcOf k.val (starCfg r j k).val = some (t, q) →
      ∃ (ht : t < 6) (hq : q < 6) (hu : starFaceF j ⟨t, ht⟩ ≠ rootFace),
        pEdge r (starFaceF j ⟨t, ht⟩) hu = starEdge j.val k.val ∧
        rParent r (starFaceF j ⟨t, ht⟩) hu = starFaceF j ⟨q, hq⟩) := by
  classical
  constructor
  · intro u hu hpe
    have hex : ∃ x : {x : Face // x ≠ rootFace}, pEdge r x.1 x.2 = starEdge j.val k.val :=
      ⟨⟨u, hu⟩, hpe⟩
    unfold starCfg; rw [dif_pos hex]
    set u₀ := hex.choose
    have heq_u : u₀.1 = u := pEdge_inj r u₀.2 hu (hex.choose_spec.trans hpe.symm)
    have hch := (arcOf_exists j.isLt k.isLt (faceWord_mem u₀.1) (faceWord_mem (rParent r u₀.1 u₀.2))
      (fun e => (r.1.ne_of_adj (rParent_spec r u₀.1 u₀.2).1) (faceWord_injective e))
      (hex.choose_spec ▸ (pEdge_spec r u₀.1 u₀.2).2.1)
      (hex.choose_spec ▸ (pEdge_spec r u₀.1 u₀.2).2.2)).choose_spec
    rcases hch with ⟨t, q, ha, htf, hqf⟩
    refine ⟨t, q, ha, ?_, ?_⟩
    · apply faceWord_injective; simpa [starFaceF, faceWord_faceOfWord, heq_u] using htf
    · apply faceWord_injective
      have hp_eq : rParent r u₀.1 u₀.2 = rParent r u hu := by
        have : ∀ {x y : Face} (hx : x ≠ rootFace) (hy : y ≠ rootFace),
            x = y → rParent r x hx = rParent r y hy := by rintro x _ _ _ rfl; rfl
        exact this u₀.2 hu heq_u
      simpa [starFaceF, faceWord_faceOfWord, hp_eq] using hqf
  · intro t q ha
    unfold starCfg at ha
    split_ifs at ha with hex
    · set u₀ := hex.choose
      have hch := (arcOf_exists j.isLt k.isLt (faceWord_mem u₀.1) (faceWord_mem (rParent r u₀.1 u₀.2))
        (fun e => (r.1.ne_of_adj (rParent_spec r u₀.1 u₀.2).1) (faceWord_injective e))
        (hex.choose_spec ▸ (pEdge_spec r u₀.1 u₀.2).2.1)
        (hex.choose_spec ▸ (pEdge_spec r u₀.1 u₀.2).2.2)).choose_spec
      rcases hch with ⟨t₀, q₀, ha₀, htf, hqf⟩
      rw [ha₀] at ha; simp only [Option.some.injEq, Prod.mk.injEq] at ha
      rcases ha with ⟨rfl, rfl⟩
      have eu : starFaceF j t₀ = u₀.1 :=
        faceWord_injective (by simpa [starFaceF, faceWord_faceOfWord] using htf)
      have ep : starFaceF j q₀ = rParent r u₀.1 u₀.2 :=
        faceWord_injective (by simpa [starFaceF, faceWord_faceOfWord] using hqf)
      refine ⟨t₀.isLt, q₀.isLt, eu.symm ▸ u₀.2, ?_, ?_⟩
      · have : ∀ {x y : Face} (hx : x ≠ rootFace) (hy : y ≠ rootFace),
            x = y → pEdge r x hx = pEdge r y hy := by rintro x _ _ _ rfl; rfl
        exact (this _ u₀.2 eu).trans hex.choose_spec
      · have : ∀ {x y : Face} (hx : x ≠ rootFace) (hy : y ≠ rootFace),
            x = y → rParent r x hx = rParent r y hy := by rintro x _ _ _ rfl; rfl
        exact (this _ u₀.2 eu).trans ep.symm
    · simp [arcOf] at ha

lemma starCfg_inj : Function.Injective starCfg := by
  classical
  intro r₁ r₂ heq
  -- Every edge of `r₁.1` is of the form `s(u, rParent r₁ u hu)`, which is also an edge of `r₂.1`!
  have hsub : r₁.1 ≤ r₂.1 := by
    -- First show the 23 parent edges of `r₁` are all in `r₂.1`, and exhaust `r₁.1.edgeFinset`!
    let nr : Finset {u : Face // u ≠ rootFace} := Finset.univ
    let pe (u : {x : Face // x ≠ rootFace}) : Sym2 Face := s(u.1, rParent r₁ u.1 u.2)
    have hpe_inj : Function.Injective pe := by
      intro a b h
      simp only [pe, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
      rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact Subtype.ext h1
      · have d1 := (rParent_spec r₁ a.1 a.2).2
        have d2 := (rParent_spec r₁ b.1 b.2).2
        rw [h2] at d1; rw [← h1] at d2; omega
    have hpe_mem : ∀ u, pe u ∈ r₁.1.edgeFinset := fun u =>
      SimpleGraph.mem_edgeFinset.mpr (rParent_spec r₁ u.1 u.2).1
    have hnr_card : nr.card = 23 := by
      have : nr.card = (Finset.univ.erase rootFace).card :=
        Finset.card_bij (fun u _ => u.1) (fun u _ => Finset.mem_erase.mpr ⟨u.2, Finset.mem_univ _⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun f hf => ⟨⟨f, (Finset.mem_erase.mp hf).1⟩, Finset.mem_univ _, rfl⟩)
      rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, card_face]
    have hall_edges : nr.image pe = r₁.1.edgeFinset := by
      apply Finset.eq_of_subset_of_card_le
      · intro e he; rw [Finset.mem_image] at he; rcases he with ⟨u, _, rfl⟩; exact hpe_mem u
      · rw [Finset.card_image_of_injective _ hpe_inj, hnr_card, realTree_card_edges r₁]
    have hpe_r2 : ∀ u : {x : Face // x ≠ rootFace}, r₂.1.Adj u.1 (rParent r₁ u.1 u.2) := by
      intro u
      obtain ⟨j, hj, k, hk, hjk⟩ := starEdge_cover (pEdge r₁ u.1 u.2) (pEdge_spec r₁ u.1 u.2).1
      obtain ⟨t, q, ha, htu, hqp⟩ := (starCfg_arc r₁ ⟨j, hj⟩ ⟨k, hk⟩).1 u.1 u.2 hjk.symm
      have ha₂ : arcOf k (starCfg r₂ ⟨j, hj⟩ ⟨k, hk⟩).val = some (t.val, q.val) := by
        rw [← heq]; exact ha
      obtain ⟨ht, hq, hu₂, _, hp₂⟩ := (starCfg_arc r₂ ⟨j, hj⟩ ⟨k, hk⟩).2 t.val q.val ha₂
      have hadj₂ := (rParent_spec r₂ (starFaceF ⟨j, hj⟩ ⟨t.val, ht⟩) hu₂).1
      rw [hp₂] at hadj₂
      rwa [htu, hqp] at hadj₂
    intro f h hfh
    have hm : s(f, h) ∈ nr.image pe := by
      rw [hall_edges]; exact SimpleGraph.mem_edgeFinset.mpr hfh
    rw [Finset.mem_image] at hm
    rcases hm with ⟨u, _, hu_eq⟩
    simp only [pe, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hu_eq
    rcases hu_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hpe_r2 u
    · exact r₂.1.adj_symm (hpe_r2 u)
  have heq_ef : r₁.1.edgeFinset = r₂.1.edgeFinset := by
    apply Finset.eq_of_subset_of_card_le
    · intro e he
      rw [SimpleGraph.mem_edgeFinset] at he ⊢
      exact SimpleGraph.edgeSet_mono hsub he
    · rw [realTree_card_edges r₁, realTree_card_edges r₂]
  apply Subtype.ext; ext f h
  rw [← SimpleGraph.mem_edgeSet, ← SimpleGraph.mem_edgeSet,
      ← SimpleGraph.mem_edgeFinset, ← SimpleGraph.mem_edgeFinset, heq_ef]

/-! #### 5.6 Functional-forest `starCheck` predicate, Corner-4 Lemma, and exact `bm` / `bmi` counts -/

def pow2s (t : ℕ) : ℕ :=
  match t with | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | 4 => 16 | 5 => 32 | _ => 0

lemma pow2s_eq {t : ℕ} (ht : t < 6) : pow2s t = 2 ^ t := by
  interval_cases t <;> rfl

def findNext : List (ℕ × ℕ) → ℕ → Option ℕ
  | [], _ => none
  | (t, q) :: rest, s => if t == s then some q else findNext rest s

lemma findNext_mem : ∀ {arcs : List (ℕ × ℕ)} {s q : ℕ},
    findNext arcs s = some q → (s, q) ∈ arcs
  | [], _, _, h => by cases h
  | (t, q₀) :: rest, s, q, h => by
      unfold findNext at h
      by_cases hts : t = s
      · subst hts; simp at h; subst h; exact List.mem_cons_self
      · have hf : (t == s) = false := beq_eq_false_iff_ne.mpr hts
        rw [hf] at h; exact List.mem_cons_of_mem _ (findNext_mem h)

def reachesNone : ℕ → List (ℕ × ℕ) → ℕ → Bool
  | 0, _, _ => false
  | k + 1, arcs, s =>
      match findNext arcs s with
      | none => true
      | some q => reachesNone k arcs q

lemma step_of_reachesNone_false {k : ℕ} {arcs : List (ℕ × ℕ)} {s : ℕ}
    (h : reachesNone (k + 1) arcs s = false) :
    ∃ q : ℕ, (s, q) ∈ arcs ∧ reachesNone k arcs q = false := by
  unfold reachesNone at h
  cases hfn : findNext arcs s with
  | none => rw [hfn] at h; cases h
  | some q => rw [hfn] at h; exact ⟨q, findNext_mem hfn, h⟩

lemma reachesNone_of_dist (arcs : List (ℕ × ℕ)) (dist : ℕ → ℕ)
    (hdec : ∀ {t q : ℕ}, (t, q) ∈ arcs → dist q < dist t) (hlen : arcs.length ≤ 4)
    (s₀ : ℕ) : reachesNone 5 arcs s₀ = true := by
  cases hr : reachesNone 5 arcs s₀
  · exfalso
    obtain ⟨s₁, m₀, r₁⟩ := step_of_reachesNone_false hr
    obtain ⟨s₂, m₁, r₂⟩ := step_of_reachesNone_false r₁
    obtain ⟨s₃, m₂, r₃⟩ := step_of_reachesNone_false r₂
    obtain ⟨s₄, m₃, r₄⟩ := step_of_reachesNone_false r₃
    obtain ⟨s₅, m₄, _⟩ := step_of_reachesNone_false r₄
    have d₀ := hdec m₀; have d₁ := hdec m₁; have d₂ := hdec m₂
    have d₃ := hdec m₃; have d₄ := hdec m₄
    let L : List (ℕ × ℕ) := [(s₀, s₁), (s₁, s₂), (s₂, s₃), (s₃, s₄), (s₄, s₅)]
    have hnd : L.Nodup := by
      have ne_fst : ∀ {a b : ℕ × ℕ}, dist a.1 ≠ dist b.1 → a ≠ b :=
        fun hne he => hne (congrArg (fun p => dist p.1) he)
      refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr
        ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_singleton _⟩⟩⟩⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro (h | h | h | h) <;> exact ne_fst (by dsimp only; omega) h
      · simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro (h | h | h) <;> exact ne_fst (by dsimp only; omega) h
      · simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro (h | h) <;> exact ne_fst (by dsimp only; omega) h
      · simp only [List.mem_cons, List.not_mem_nil, or_false]
        exact fun h => ne_fst (by dsimp only; omega) h
    have hsub : L.toFinset ⊆ arcs.toFinset := by
      intro x hx; rw [List.mem_toFinset] at hx ⊢
      simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact m₀
      · exact m₁
      · exact m₂
      · exact m₃
      · exact m₄
    have h5 : L.toFinset.card = 5 := (List.toFinset_card_of_nodup hnd).trans rfl
    have hle : L.toFinset.card ≤ arcs.length :=
      le_trans (Finset.card_le_card hsub) (List.toFinset_card_le arcs)
    omega
  · rfl

def collectArcs : List (ℕ × ℕ) → ℕ → ℕ → List (ℕ × ℕ) → Option (ℕ × ℕ × List (ℕ × ℕ))
  | [], tm, i0, acc => some (tm, i0, acc)
  | (k, c) :: rest, tm, i0, acc =>
      match arcOf k c with
      | none => collectArcs rest tm i0 acc
      | some (t, q) =>
          if acc.any (fun p => p.1 == t) then none
          else collectArcs rest (tm + pow2s t) (if q == 0 then i0 + 1 else i0) ((t, q) :: acc)

def starCheck (c0 c1 c2 c3 : ℕ) : Option (ℕ × ℕ) :=
  match collectArcs [(0, c0), (1, c1), (2, c2), (3, c3)] 0 0 [] with
  | none => none
  | some (tm, i0, arcs) =>
      if (arcs.all fun p => reachesNone 5 arcs p.1) &&
         (arcs.length != 4 ||
          (List.range 6).all fun s => arcs.any fun p => p.1 == s || p.2 == s)
      then some (tm, i0)
      else none

noncomputable def starTailMask (cfg : StarCfg) : ℕ := by
  classical exact
    (Finset.univ.filter fun s : Fin 6 =>
      ∃ k : Fin 4, ∃ q : ℕ, arcOf k.val (cfg k).val = some (s.val, q)).sum (fun s => 2 ^ s.val)

noncomputable def starIndeg0 (cfg : StarCfg) : ℕ := by
  classical exact
    (Finset.univ.filter fun k : Fin 4 =>
      ∃ t : ℕ, arcOf k.val (cfg k).val = some (t, 0)).card

lemma starCheck_of_realTree (r : RealTree) (j : Fin 8) :
    starCheck (starCfg r j 0).val (starCfg r j 1).val (starCfg r j 2).val (starCfg r j 3).val =
      some (starTailMask (starCfg r j), starIndeg0 (starCfg r j)) := by
  classical
  let cfg := starCfg r j
  have htail_inj : ∀ (k₁ k₂ : Fin 4) (t q₁ q₂ : ℕ),
      arcOf k₁.val (cfg k₁).val = some (t, q₁) →
      arcOf k₂.val (cfg k₂).val = some (t, q₂) → k₁ = k₂ := by
    intro k₁ k₂ t q₁ q₂ h1 h2
    obtain ⟨_, _, _, hp₁, _⟩ := (starCfg_arc r j k₁).2 t q₁ h1
    obtain ⟨_, _, _, hp₂, _⟩ := (starCfg_arc r j k₂).2 t q₂ h2
    exact Fin.ext (starEdge_inj j.isLt k₁.isLt j.isLt k₂.isLt (hp₁.symm.trans hp₂)).2
  have hcoll : ∀ (ks : List (Fin 4)), ks.Nodup →
      ∀ (seen : Finset (Fin 4)), (∀ k ∈ ks, k ∉ seen) →
      ∀ (tm i0 : ℕ) (acc : List (ℕ × ℕ)),
      tm = (Finset.univ.filter fun s : Fin 6 =>
          ∃ k ∈ seen, ∃ q : ℕ, arcOf k.val (cfg k).val = some (s.val, q)).sum
          (fun s => 2 ^ s.val) →
      i0 = (seen.filter fun k : Fin 4 => ∃ t : ℕ, arcOf k.val (cfg k).val = some (t, 0)).card →
      (∀ tq, tq ∈ acc ↔ ∃ k ∈ seen, arcOf k.val (cfg k).val = some tq) →
      acc.length = (seen.filter fun k : Fin 4 => (arcOf k.val (cfg k).val).isSome).card →
      ∃ tm' i0' acc',
        collectArcs (ks.map fun k => (k.val, (cfg k).val)) tm i0 acc = some (tm', i0', acc') ∧
        tm' = (Finset.univ.filter fun s : Fin 6 =>
            ∃ k ∈ seen ∪ ks.toFinset, ∃ q : ℕ, arcOf k.val (cfg k).val = some (s.val, q)).sum
            (fun s => 2 ^ s.val) ∧
        i0' = ((seen ∪ ks.toFinset).filter fun k : Fin 4 =>
            ∃ t : ℕ, arcOf k.val (cfg k).val = some (t, 0)).card ∧
        (∀ tq, tq ∈ acc' ↔ ∃ k ∈ seen ∪ ks.toFinset, arcOf k.val (cfg k).val = some tq) ∧
        acc'.length = ((seen ∪ ks.toFinset).filter fun k : Fin 4 =>
            (arcOf k.val (cfg k).val).isSome).card := by
    intro ks; induction ks with
    | nil =>
        intro _ seen _ tm i0 acc htm hi0 hacc hlen
        exact ⟨tm, i0, acc, rfl, by simpa using htm, by simpa using hi0,
          by simpa using hacc, by simpa using hlen⟩
    | cons k rest ih =>
        intro hnd seen hdisj tm i0 acc htm hi0 hacc hlen
        have hk_not : k ∉ seen := hdisj k List.mem_cons_self
        have hnd_r := (List.nodup_cons.mp hnd).2
        have hk_rest := (List.nodup_cons.mp hnd).1
        have hdisj' : ∀ x ∈ rest, x ∉ insert k seen := by
          intro x hx hmem
          rcases Finset.mem_insert.mp hmem with rfl | hs
          · exact hk_rest hx
          · exact hdisj x (List.mem_cons_of_mem _ hx) hs
        have hunion_eq : insert k seen ∪ rest.toFinset = seen ∪ (k :: rest).toFinset := by
          ext x; simp
        simp only [List.map_cons, collectArcs]
        cases ha : arcOf k.val (cfg k).val with
        | none =>
            obtain ⟨tm', i0', acc', hc, h1, h2, h3, h4⟩ :=
              ih hnd_r (insert k seen) hdisj' tm i0 acc
                (by
                  rw [htm]; congr 1; ext s; simp only [Finset.mem_filter, Finset.mem_univ,
                    true_and, Finset.mem_insert]
                  exact ⟨fun ⟨x, hx, q, hq⟩ => ⟨x, Or.inr hx, q, hq⟩,
                    fun ⟨x, hx, q, hq⟩ => hx.elim (fun e => by subst e; simp [ha] at hq)
                      (fun hx => ⟨x, hx, q, hq⟩)⟩)
                (by
                  rw [hi0]; congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_insert]
                  exact ⟨fun ⟨hx, h⟩ => ⟨Or.inr hx, h⟩,
                    fun ⟨hx, h⟩ => ⟨hx.resolve_left (fun e => by
                      rcases h with ⟨_, h⟩; subst e; simp [ha] at h), h⟩⟩)
                (by
                  intro tq; rw [hacc]; simp only [Finset.mem_insert]
                  exact ⟨fun ⟨x, hx, h⟩ => ⟨x, Or.inr hx, h⟩,
                    fun ⟨x, hx, h⟩ => ⟨x, hx.resolve_left (fun e => by subst e; simp [ha] at h), h⟩⟩)
                (by
                  rw [hlen]; congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_insert]
                  exact ⟨fun ⟨hx, h⟩ => ⟨Or.inr hx, h⟩,
                    fun ⟨hx, h⟩ => ⟨hx.resolve_left (fun e => by subst e; simp [ha] at h), h⟩⟩)
            exact ⟨tm', i0', acc', hc, hunion_eq ▸ h1, hunion_eq ▸ h2, hunion_eq ▸ h3, hunion_eq ▸ h4⟩
        | some tq =>
            rcases tq with ⟨t, q⟩
            have sp := arcOf_spec j.isLt k.isLt (cfg k).isLt ha
            let st : Fin 6 := ⟨t, sp.1⟩
            have hany_f : (acc.any fun p => p.1 == t) = false := by
              cases hb : acc.any fun p => p.1 == t
              · rfl
              · exfalso
                simp only [List.any_eq_true, beq_iff_eq] at hb
                rcases hb with ⟨⟨t', q'⟩, hm, he⟩
                dsimp only at he; subst he
                obtain ⟨k', hk', ha'⟩ := (hacc (t', q')).mp hm
                exact hk_not (htail_inj k k' t' q q' ha ha' ▸ hk')
            simp only [hany_f, Bool.false_eq_true, ↓reduceIte]
            obtain ⟨tm', i0', acc', hc, h1, h2, h3, h4⟩ :=
              ih hnd_r (insert k seen) hdisj'
                (tm + pow2s t) (if q == 0 then i0 + 1 else i0) ((t, q) :: acc)
                (by
                  have hset : (Finset.univ.filter fun s : Fin 6 =>
                      ∃ x ∈ insert k seen, ∃ q' : ℕ, arcOf x.val (cfg x).val = some (s.val, q')) =
                      insert st (Finset.univ.filter fun s : Fin 6 =>
                        ∃ x ∈ seen, ∃ q' : ℕ, arcOf x.val (cfg x).val = some (s.val, q')) := by
                    ext s
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
                    constructor
                    · rintro ⟨x, rfl | hx, q', hq'⟩
                      · rw [ha] at hq'; cases hq'; exact Or.inl (Fin.ext rfl)
                      · exact Or.inr ⟨x, hx, q', hq'⟩
                    · rintro (rfl | ⟨x, hx, q', hq'⟩)
                      · exact ⟨k, Or.inl rfl, q, ha⟩
                      · exact ⟨x, Or.inr hx, q', hq'⟩
                  have hst : st ∉ Finset.univ.filter (fun s : Fin 6 =>
                      ∃ x ∈ seen, ∃ q' : ℕ, arcOf x.val (cfg x).val = some (s.val, q')) := by
                    intro hst
                    rcases (Finset.mem_filter.mp hst).2 with ⟨k', hk', q', ha'⟩
                    exact hk_not (htail_inj k k' t q q' ha ha' ▸ hk')
                  rw [hset, Finset.sum_insert hst, htm, pow2s_eq sp.1, add_comm])
                (by
                  rw [Finset.filter_insert]
                  by_cases hq0 : q = 0
                  · subst hq0
                    have hex : ∃ t' : ℕ, arcOf k.val (cfg k).val = some (t', 0) := ⟨t, ha⟩
                    simp [hex, Finset.card_insert_of_notMem
                      (fun h => hk_not (Finset.mem_filter.mp h).1), hi0]
                  · have hnex : ¬ ∃ t' : ℕ, arcOf k.val (cfg k).val = some (t', 0) := by
                      rintro ⟨_, h⟩; rw [ha] at h; cases h; exact hq0 rfl
                    simp [hq0, hnex, hi0])
                (by
                  intro p; rw [List.mem_cons, hacc]
                  constructor
                  · rintro (rfl | ⟨x, hx, h⟩)
                    · exact ⟨k, Finset.mem_insert_self _ _, ha⟩
                    · exact ⟨x, Finset.mem_insert_of_mem hx, h⟩
                  · rintro ⟨x, hx, h⟩
                    rcases Finset.mem_insert.mp hx with rfl | hx
                    · rw [ha] at h; cases h; exact Or.inl rfl
                    · exact Or.inr ⟨x, hx, h⟩)
                (by
                  rw [List.length_cons, hlen, Finset.filter_insert, ha]
                  simp [Finset.card_insert_of_notMem (fun h => hk_not (Finset.mem_filter.mp h).1)])
            exact ⟨tm', i0', acc', hc, hunion_eq ▸ h1, hunion_eq ▸ h2, hunion_eq ▸ h3, hunion_eq ▸ h4⟩
  have hks_nd : ([0, 1, 2, 3] : List (Fin 4)).Nodup := by simp [List.nodup_cons]
  have hks_univ : (∅ : Finset (Fin 4)) ∪ ([0, 1, 2, 3] : List (Fin 4)).toFinset = Finset.univ := by
    ext k; fin_cases k <;> simp
  obtain ⟨tm, i0, arcs, hca, htm, hi0, harcs, hlen⟩ :=
    hcoll [0, 1, 2, 3] hks_nd ∅ (by simp) 0 0 [] (by simp) (by simp) (by simp) (by simp)
  rw [hks_univ] at htm hi0 harcs hlen
  unfold starCheck
  change (match collectArcs (([0, 1, 2, 3] : List (Fin 4)).map fun k => (k.val, (cfg k).val)) 0 0 [] with
    | none => none | some (tm, i0, arcs) => _) = _
  rw [hca]
  have htm_eq : tm = starTailMask cfg := by
    unfold starTailMask; rw [htm]; congr 1; ext s; simp
  have hi0_eq : i0 = starIndeg0 cfg := by unfold starIndeg0; exact hi0
  rcases r.2 with ⟨_, pos, corner, _, hpos_inj, hbij, _, hhinge, _⟩
  let v := vtxOfNat (evVtx j.val)
  have harc_corner : ∀ {t q : ℕ}, (t, q) ∈ arcs →
      ∃ (ht : t < 6) (hq : q < 6),
        corner (starFaceF j ⟨t, ht⟩) v = corner (starFaceF j ⟨q, hq⟩) v ∧
        rDist r (starFaceF j ⟨t, ht⟩) = rDist r (starFaceF j ⟨q, hq⟩) + 1 := by
    intro t q htq
    obtain ⟨k, _, hka⟩ := (harcs (t, q)).mp htq
    obtain ⟨ht, hq, hu, _, hpar⟩ := (starCfg_arc r j k).2 t q hka
    let ft := starFaceF j ⟨t, ht⟩
    let fq := starFaceF j ⟨q, hq⟩
    have hadj : r.1.Adj ft fq := by
      have h1 := (rParent_spec r ft hu).1; rwa [hpar] at h1
    have hdist : rDist r ft = rDist r fq + 1 := by
      have h1 := (rParent_spec r ft hu).2; rwa [hpar] at h1
    obtain ⟨_, u₁, w₁, huv₁, ut₁, uq₁, wt₁, wq₁, cu₁, cw₁⟩ := hhinge ft fq hadj
    have on_t : onFace v ft := onFace_evVtx j ⟨t, ht⟩
    have on_q : onFace v fq := onFace_evVtx j ⟨q, hq⟩
    have hv_lt : evVtx j.val < 16 := by
      have hb : ((List.range 8).all fun j => Nat.blt (evVtx j) 16) = true := rfl
      exact Nat.blt_eq.mp (List.all_eq_true.mp hb j.val (List.mem_range.mpr j.isLt))
    obtain ⟨a, b, hlist, _, _, _, _⟩ :=
      shared_corners_eq (r.1.ne_of_adj hadj) ⟨huv₁, ut₁, wt₁, uq₁, wq₁⟩
    have hvm : evVtx j.val ∈ [a, b] := by
      rw [← hlist, List.mem_filter, List.mem_range, Bool.and_eq_true]
      exact ⟨hv_lt, (containsCorner_iff ft _).mpr on_t, (containsCorner_iff fq _).mpr on_q⟩
    have hu₁m : natOfVtx u₁ ∈ [a, b] := by
      rw [← hlist, List.mem_filter, List.mem_range, Bool.and_eq_true]
      exact ⟨natOfVtx_lt u₁,
        (containsCorner_iff ft _).mpr (by rwa [vtxOfNat_natOfVtx]),
        (containsCorner_iff fq _).mpr (by rwa [vtxOfNat_natOfVtx])⟩
    have hw₁m : natOfVtx w₁ ∈ [a, b] := by
      rw [← hlist, List.mem_filter, List.mem_range, Bool.and_eq_true]
      exact ⟨natOfVtx_lt w₁,
        (containsCorner_iff ft _).mpr (by rwa [vtxOfNat_natOfVtx]),
        (containsCorner_iff fq _).mpr (by rwa [vtxOfNat_natOfVtx])⟩
    have hne_uw : natOfVtx u₁ ≠ natOfVtx w₁ := fun e =>
      cubeAdjacent_irrefl u₁ (by
        have : u₁ = w₁ := by rw [← vtxOfNat_natOfVtx u₁, ← vtxOfNat_natOfVtx w₁, e]
        exact this ▸ huv₁)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hvm hu₁m hw₁m
    have hveq : v = u₁ ∨ v = w₁ := by
      have : evVtx j.val = natOfVtx u₁ ∨ evVtx j.val = natOfVtx w₁ := by omega
      rcases this with h | h
      · left; change vtxOfNat (evVtx j.val) = u₁; rw [h, vtxOfNat_natOfVtx]
      · right; change vtxOfNat (evVtx j.val) = w₁; rw [h, vtxOfNat_natOfVtx]
    exact ⟨ht, hq, by rcases hveq with rfl | rfl; exact cu₁; exact cw₁, hdist⟩
  -- (1) Acyclicity: `rDist` strictly decreases along every arc in `arcs`, and `arcs.length ≤ 4`!
  have hlen_le4 : arcs.length ≤ 4 := by
    rw [hlen]
    exact le_trans (Finset.card_filter_le _ _) (by simp)
  let dist (s : ℕ) : ℕ := if hs : s < 6 then rDist r (starFaceF j ⟨s, hs⟩) else 0
  have hacyc : (arcs.all fun p => reachesNone 5 arcs p.1) = true := by
    rw [List.all_eq_true]
    refine fun p _ => reachesNone_of_dist arcs dist (fun {t q} hm => ?_) hlen_le4 p.1
    obtain ⟨ht, hq, _, hd⟩ := harc_corner hm
    simp only [dist, ht, hq, ↓reduceDIte]; omega
  -- (2) Corner-4 no-isolated-vertex bound when `arcs.length = 4`!
  have hno_iso : (arcs.length != 4 ||
      (List.range 6).all fun s => arcs.any fun p => p.1 == s || p.2 == s) = true := by
    by_cases hl4 : arcs.length = 4
    · rw [Bool.or_eq_true]; right
      rw [List.all_eq_true]
      intro s₀ hs₀; rw [List.mem_range] at hs₀
      by_contra hiso
      simp only [Bool.not_eq_true, List.any_eq_false, Bool.or_eq_true, beq_iff_eq, not_or] at hiso
      -- All 4 edges `k : Fin 4` are active!
      have hall_act : ∀ k : Fin 4, (arcOf k.val (cfg k).val).isSome = true := by
        have hfilt_eq : (Finset.univ.filter fun k : Fin 4 => (arcOf k.val (cfg k).val).isSome) =
            Finset.univ :=
          Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp [← hlen, hl4])
        intro k
        have hkm : k ∈ Finset.univ.filter (fun k : Fin 4 => (arcOf k.val (cfg k).val).isSome) := by
          rw [hfilt_eq]; exact Finset.mem_univ k
        exact (Finset.mem_filter.mp hkm).2
      let u₀ : Fin 6 := ⟨s₀, hs₀⟩
      let V : Finset (Fin 6) := Finset.univ.erase u₀
      have hV_card : V.card = 5 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ u₀), Finset.card_univ, Fintype.card_fin]
      let T : Finset (Fin 6) := Finset.univ.filter fun u => ∃ q : ℕ, (u.val, q) ∈ arcs
      have hT_sub : T ⊆ V := by
        intro u hu
        rcases (Finset.mem_filter.mp hu).2 with ⟨q, hm⟩
        exact Finset.mem_erase.mpr ⟨fun e => (hiso (u.val, q) hm).1 (congrArg Fin.val e),
          Finset.mem_univ u⟩
      have h4_le_T : 4 ≤ T.card := by
        let tailOf (k : Fin 4) : Fin 6 :=
          match arcOf k.val (cfg k).val with
          | some (t, _) => if ht : t < 6 then ⟨t, ht⟩ else 0
          | none => 0
        have htf_mem : ∀ k : Fin 4, tailOf k ∈ T := by
          intro k
          obtain ⟨⟨t, q⟩, ha⟩ := Option.isSome_iff_exists.mp (hall_act k)
          have ht : t < 6 := (arcOf_spec j.isLt k.isLt (cfg k).isLt ha).1
          have htk : tailOf k = ⟨t, ht⟩ := by simp [tailOf, ha, ht]
          rw [htk, Finset.mem_filter]
          exact ⟨Finset.mem_univ _, q, (harcs (t, q)).mpr ⟨k, Finset.mem_univ k, ha⟩⟩
        have htf_inj : Function.Injective tailOf := by
          intro k₁ k₂ he
          obtain ⟨⟨t₁, q₁⟩, ha₁⟩ := Option.isSome_iff_exists.mp (hall_act k₁)
          obtain ⟨⟨t₂, q₂⟩, ha₂⟩ := Option.isSome_iff_exists.mp (hall_act k₂)
          have ht₁ : t₁ < 6 := (arcOf_spec j.isLt k₁.isLt (cfg k₁).isLt ha₁).1
          have ht₂ : t₂ < 6 := (arcOf_spec j.isLt k₂.isLt (cfg k₂).isLt ha₂).1
          have e1 : (tailOf k₁).val = t₁ := by simp [tailOf, ha₁, ht₁]
          have e2 : (tailOf k₂).val = t₂ := by simp [tailOf, ha₂, ht₂]
          have ht : t₁ = t₂ := e1.symm.trans ((congrArg Fin.val he).trans e2)
          exact htail_inj k₁ k₂ t₁ q₁ q₂ ha₁ (ht ▸ ha₂)
        have hle := Finset.card_le_card
          (Finset.image_subset_iff.mpr fun k (_ : k ∈ (Finset.univ : Finset (Fin 4))) => htf_mem k)
        rwa [Finset.card_image_of_injective _ htf_inj, Finset.card_univ, Fintype.card_fin] at hle
      have hR_le1 : (V \ T).card ≤ 1 := by
        rw [Finset.card_sdiff_of_subset hT_sub]; omega
      -- Unique root `r₀ ∈ V \ T`: pick `r₀ ∈ V` minimizing `rDist`!
      have hV_ne : V.Nonempty := Finset.card_pos.mp (by omega)
      have himg_ne : (V.image fun u => rDist r (starFaceF j u)).Nonempty := hV_ne.image _
      obtain ⟨r₀, hr₀V, hr₀d⟩ := Finset.mem_image.mp (Finset.min'_mem _ himg_ne)
      have hr₀R : r₀ ∈ V \ T := by
        refine Finset.mem_sdiff.mpr ⟨hr₀V, fun hr₀T => ?_⟩
        rcases (Finset.mem_filter.mp hr₀T).2 with ⟨q, hm⟩
        obtain ⟨_, hq, _, hd⟩ := harc_corner hm
        have hqV : (⟨q, hq⟩ : Fin 6) ∈ V := Finset.mem_erase.mpr
          ⟨fun e => (hiso (r₀.val, q) hm).2 (congrArg Fin.val e), Finset.mem_univ _⟩
        have hle := Finset.min'_le _ _ (Finset.mem_image_of_mem (fun u => rDist r (starFaceF j u)) hqV)
        rw [← hr₀d, hd] at hle; omega
      let p₀ : Point := corner (starFaceF j r₀) v
      have hall_p0 : ∀ d : ℕ, ∀ u ∈ V, rDist r (starFaceF j u) ≤ d →
          corner (starFaceF j u) v = p₀ := by
        intro d; induction d with
        | zero =>
            intro u hu hd0
            by_cases huT : u ∈ T
            · rcases (Finset.mem_filter.mp huT).2 with ⟨q, hm⟩
              obtain ⟨ht, _, _, hd⟩ := harc_corner hm
              have hut : (⟨u.val, ht⟩ : Fin 6) = u := rfl
              rw [hut] at hd; omega
            · have huR : u ∈ V \ T := Finset.mem_sdiff.mpr ⟨hu, huT⟩
              have : u = r₀ := Finset.card_le_one_iff.mp hR_le1 huR hr₀R
              rw [this]
        | succ d ihd =>
            intro u hu hle
            by_cases huT : u ∈ T
            · rcases (Finset.mem_filter.mp huT).2 with ⟨q, hm⟩
              obtain ⟨ht, hq, hce, hd⟩ := harc_corner hm
              have hut : (⟨u.val, ht⟩ : Fin 6) = u := rfl
              rw [hut] at hce hd
              have hqV : (⟨q, hq⟩ : Fin 6) ∈ V := Finset.mem_erase.mpr
                ⟨fun e => (hiso (u.val, q) hm).2 (congrArg Fin.val e), Finset.mem_univ _⟩
              exact hce.trans (ihd ⟨q, hq⟩ hqV (by omega))
            · have huR : u ∈ V \ T := Finset.mem_sdiff.mpr ⟨hu, huT⟩
              have : u = r₀ := Finset.card_le_one_iff.mp hR_le1 huR hr₀R
              rw [this]
      -- All 5 faces in `V` contain `p₀` as a corner, contradicting Corner-4 (`box.card ≤ 4`)!
      let box : Finset Point := {p₀, (p₀.1 - 1, p₀.2), (p₀.1, p₀.2 - 1), (p₀.1 - 1, p₀.2 - 1)}
      have hbox_le : box.card ≤ 4 := by
        refine le_trans (Finset.card_insert_le _ _) ?_
        refine Nat.add_le_add_right (le_trans (Finset.card_insert_le _ _) ?_) 1
        refine Nat.add_le_add_right (le_trans (Finset.card_insert_le _ _) ?_) 1
        simp
      have hmaps : ∀ u ∈ V, (pos ∘ starFaceF j) u ∈ box := by
        intro u hu
        have hsq : p₀ ∈ square (pos (starFaceF j u)) :=
          (hall_p0 _ u hu le_rfl) ▸ (hbij (starFaceF j u)).mapsTo (onFace_evVtx j u)
        change (p₀.1 = _ ∨ p₀.1 = _ + 1) ∧ (p₀.2 = _ ∨ p₀.2 = _ + 1) at hsq
        simp only [Function.comp_apply, box, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
        omega
      have h5_le : V.card ≤ box.card := by
        have := Finset.card_le_card (Finset.image_subset_iff.mpr hmaps)
        rwa [Finset.card_image_of_injective _ (hpos_inj.comp (starFaceF_inj j))] at this
      omega
    · rw [Bool.or_eq_true]; left; exact bne_iff_ne.mpr hl4
  have hcond : ((arcs.all fun p => reachesNone 5 arcs p.1) &&
      (arcs.length != 4 ||
       (List.range 6).all fun s => arcs.any fun p => p.1 == s || p.2 == s)) = true := by
    rw [hacyc, hno_iso]; rfl
  dsimp only
  rw [if_pos hcond, htm_eq, hi0_eq]

def bmList : List ℕ :=
  [1, 4, 4, 16, 4, 12, 12, 32, 4, 12, 12, 32, 16, 32, 32, 18,
   4, 12, 12, 32, 12, 32, 14, 16, 12, 14, 32, 16, 32, 16, 16, 0,
   4, 12, 12, 32, 12, 14, 32, 16, 12, 32, 14, 16, 32, 16, 16, 0,
   16, 32, 32, 18, 32, 16, 16, 0, 32, 16, 16, 0, 18, 0, 0, 0]

def bmi0List : List ℕ :=
  [1, 4, 3, 8, 3, 8, 9, 12, 3, 8, 8, 6, 5, 12, 12, 0,
   3, 8, 5, 12, 8, 6, 12, 0, 9, 12, 12, 0, 12, 0, 0, 0]

def bmi1List : List ℕ :=
  [0, 0, 1, 4, 1, 4, 6, 16, 1, 4, 4, 8, 6, 16, 16, 12,
   1, 4, 6, 16, 4, 8, 16, 12, 6, 16, 16, 12, 16, 12, 12, 0]

def bmi2List : List ℕ :=
  [0, 0, 0, 0, 0, 0, 1, 4, 0, 0, 0, 0, 1, 4, 4, 4,
   0, 0, 1, 4, 0, 0, 4, 4, 1, 4, 4, 4, 4, 4, 6, 0]

def bm (m : ℕ) : ℕ := bmList.getD m 0

def bmi (i h : ℕ) : ℕ :=
  match i with
  | 0 => bmi0List.getD h 0
  | 1 => bmi1List.getD h 0
  | 2 => bmi2List.getD h 0
  | _ => 0

def addAt : List ℕ → ℕ → List ℕ
  | [], _ => []
  | x :: xs, 0 => (x + 1) :: xs
  | x :: xs, n + 1 => x :: addAt xs n

lemma getD_addAt : ∀ (l : List ℕ) (idx j : ℕ),
    j < l.length → (addAt l idx).getD j 0 = l.getD j 0 + (if idx = j then 1 else 0)
  | [], _, _, hj => by simp at hj
  | _ :: _, 0, 0, _ => by simp [addAt]
  | _ :: _, 0, _ + 1, _ => by simp [addAt]
  | _ :: _, _ + 1, 0, _ => by simp [addAt]
  | _ :: xs, n + 1, j + 1, hj => by
      simp only [List.length_cons] at hj
      simpa [addAt] using getD_addAt xs n j (by omega)

lemma length_addAt : ∀ (l : List ℕ) (idx : ℕ), (addAt l idx).length = l.length
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, n + 1 => by simp [addAt, length_addAt xs n]

def vecAdd : List ℕ → List ℕ → List ℕ
  | a :: as, b :: bs => (a + b) :: vecAdd as bs
  | _, _ => []

lemma length_vecAdd : ∀ (a b : List ℕ), a.length = b.length → (vecAdd a b).length = a.length
  | [], [], _ => rfl
  | _ :: as, _ :: bs, h => by
      simp only [List.length_cons] at h
      simp [vecAdd, length_vecAdd as bs (by omega)]

lemma getD_vecAdd : ∀ (a b : List ℕ) (j : ℕ),
    a.length = b.length → j < a.length → (vecAdd a b).getD j 0 = a.getD j 0 + b.getD j 0
  | [], [], _, _, hj => by simp at hj
  | x :: _, y :: _, 0, _, _ => by simp [vecAdd]
  | _ :: as, _ :: bs, j + 1, hl, hj => by
      simp only [List.length_cons] at hl hj
      simpa [vecAdd] using getD_vecAdd as bs j (by omega) (by omega)

lemma foldl_vecAdd_spec {len j : ℕ} (hj : j < len) (f : ℕ → List ℕ)
    (hf : ∀ x, (f x).length = len) (l : List ℕ) :
    (l.foldl (fun acc x => vecAdd acc (f x)) (List.replicate len 0)).length = len ∧
    (l.foldl (fun acc x => vecAdd acc (f x)) (List.replicate len 0)).getD j 0 =
      (l.map fun x => (f x).getD j 0).sum := by
  have hgen : ∀ (xs : List ℕ) (acc : List ℕ), acc.length = len →
      (xs.foldl (fun a x => vecAdd a (f x)) acc).length = len ∧
      (xs.foldl (fun a x => vecAdd a (f x)) acc).getD j 0 =
        acc.getD j 0 + (xs.map fun x => (f x).getD j 0).sum := by
    intro xs; induction xs with
    | nil => intro acc hl; exact ⟨hl, by simp⟩
    | cons x rest ih =>
        intro acc hl
        have hlen' : (vecAdd acc (f x)).length = len :=
          (length_vecAdd acc (f x) (hl.trans (hf x).symm)).trans hl
        obtain ⟨r1, r2⟩ := ih _ hlen'
        refine ⟨r1, ?_⟩
        rw [List.foldl_cons, r2, getD_vecAdd acc (f x) j (hl.trans (hf x).symm) (hl.symm ▸ hj),
            List.map_cons, List.sum_cons, add_assoc]
  obtain ⟨r1, r2⟩ := hgen l (List.replicate len 0) (List.length_replicate)
  have hz : (List.replicate len 0).getD j 0 = 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate, if_pos hj]; rfl
  exact ⟨r1, by rw [r2, hz, zero_add]⟩

def r7 : List ℕ := [0, 1, 2, 3, 4, 5, 6]

def histBmC01 (c0 c1 : ℕ) : List ℕ :=
  r7.foldl (fun a2 c2 =>
    r7.foldl (fun a3 c3 =>
      match starCheck c0 c1 c2 c3 with
      | some p => addAt a3 p.1
      | none => a3) a2) (List.replicate 64 0)

def histBmFast : List ℕ :=
  r7.foldl (fun a0 c0 =>
    vecAdd a0 (r7.foldl (fun a1 c1 => vecAdd a1 (histBmC01 c0 c1)) (List.replicate 64 0)))
    (List.replicate 64 0)

def histBmiC01 (i c0 c1 : ℕ) : List ℕ :=
  r7.foldl (fun a2 c2 =>
    r7.foldl (fun a3 c3 =>
      match starCheck c0 c1 c2 c3 with
      | some p => if p.1 % 2 == 0 && p.2 == i then addAt a3 (p.1 / 2) else a3
      | none => a3) a2) (List.replicate 32 0)

def histBmiFast (i : ℕ) : List ℕ :=
  r7.foldl (fun a0 c0 =>
    vecAdd a0 (r7.foldl (fun a1 c1 => vecAdd a1 (histBmiC01 i c0 c1)) (List.replicate 32 0)))
    (List.replicate 32 0)

lemma histBm_eq : histBmFast = bmList := rfl
lemma histBmi0_eq : histBmiFast 0 = bmi0List := rfl
lemma histBmi1_eq : histBmiFast 1 = bmi1List := rfl
lemma histBmi2_eq : histBmiFast 2 = bmi2List := rfl
lemma allStar_indeg0_le2 :
    (r7.all fun c0 => r7.all fun c1 => r7.all fun c2 => r7.all fun c3 =>
      match starCheck c0 c1 c2 c3 with
      | some p => (p.1 % 2 != 0) || Nat.blt p.2 3
      | none => true) = true := rfl

lemma sum_r7_eq (g : ℕ → ℕ) : (r7.map g).sum = ∑ x : Fin 7, g x.val := by
  have hr : r7 = List.range 7 := rfl
  rw [hr, ← finset_sum_range_eq_list, Fin.sum_univ_eq_sum_range g 7]

lemma foldl_step_opt {len j : ℕ} (hj : j < len) (g : ℕ → Option ℕ) :
    ∀ (xs : List ℕ) (acc : List ℕ), acc.length = len →
      (xs.foldl (fun a x => match g x with | some idx => addAt a idx | none => a) acc).length = len ∧
      (xs.foldl (fun a x => match g x with | some idx => addAt a idx | none => a) acc).getD j 0 =
        acc.getD j 0 + (xs.map fun x => match g x with | some idx => if idx = j then 1 else 0 | none => 0).sum
  | [], acc, hl => ⟨hl, by simp⟩
  | x :: rest, acc, hl => by
      cases hgx : g x with
      | none =>
          obtain ⟨r1, r2⟩ := foldl_step_opt hj g rest acc hl
          exact ⟨by simpa [hgx] using r1, by simpa [hgx] using r2⟩
      | some idx =>
          have hl' : (addAt acc idx).length = len := (length_addAt acc idx).trans hl
          obtain ⟨r1, r2⟩ := foldl_step_opt hj g rest (addAt acc idx) hl'
          refine ⟨by simpa [hgx] using r1, ?_⟩
          simp only [List.foldl_cons, hgx, r2, getD_addAt acc idx j (hl.symm ▸ hj),
            List.map_cons, List.sum_cons, add_assoc]

def starCfgEquiv : StarCfg ≃ Fin 7 × Fin 7 × Fin 7 × Fin 7 where
  toFun c := (c 0, c 1, c 2, c 3)
  invFun p k := match k with | 0 => p.1 | 1 => p.2.1 | 2 => p.2.2.1 | 3 => p.2.2.2
  left_inv c := by funext k; fin_cases k <;> rfl
  right_inv := fun ⟨_, _, _, _⟩ => rfl

noncomputable def starMaskSet (m : ℕ) : Finset StarCfg := by
  classical exact Finset.univ.filter fun cfg : StarCfg =>
    ∃ i, starCheck (cfg 0).val (cfg 1).val (cfg 2).val (cfg 3).val = some (m, i)

lemma card_starCheck_mask {m : ℕ} (hm : m < 64) : (starMaskSet m).card = bm m := by
  classical
  have hc01 : ∀ c0 c1 : ℕ, (histBmC01 c0 c1).length = 64 ∧
      (histBmC01 c0 c1).getD m 0 =
        ∑ c2 : Fin 7, ∑ c3 : Fin 7,
          match starCheck c0 c1 c2.val c3.val with
          | some p => if p.1 = m then 1 else 0
          | none => 0 := by
    intro c0 c1
    have hstep3 : ∀ (c2 : ℕ) (acc : List ℕ), acc.length = 64 →
        (r7.foldl (fun a3 c3 => match starCheck c0 c1 c2 c3 with
          | some p => addAt a3 p.1 | none => a3) acc).length = 64 ∧
        (r7.foldl (fun a3 c3 => match starCheck c0 c1 c2 c3 with
          | some p => addAt a3 p.1 | none => a3) acc).getD m 0 =
          acc.getD m 0 + ∑ c3 : Fin 7, match starCheck c0 c1 c2 c3.val with
            | some p => if p.1 = m then 1 else 0 | none => 0 := by
      intro c2 acc hl
      obtain ⟨r1, r2⟩ := foldl_step_opt hm (fun c3 => (starCheck c0 c1 c2 c3).map Prod.fst) r7 acc hl
      have hf : (fun (a3 : List ℕ) (c3 : ℕ) => match (starCheck c0 c1 c2 c3).map Prod.fst with
          | some idx => addAt a3 idx | none => a3) =
          (fun a3 c3 => match starCheck c0 c1 c2 c3 with | some p => addAt a3 p.1 | none => a3) := by
        funext a3 c3; cases starCheck c0 c1 c2 c3 <;> rfl
      have hg : (fun (c3 : ℕ) => match (starCheck c0 c1 c2 c3).map Prod.fst with
          | some idx => if idx = m then 1 else 0 | none => 0) =
          (fun c3 => match starCheck c0 c1 c2 c3 with
          | some p => if p.1 = m then 1 else 0 | none => 0) := by
        funext c3; cases starCheck c0 c1 c2 c3 <;> rfl
      rw [hf] at r1 r2; rw [hg, sum_r7_eq] at r2
      exact ⟨r1, r2⟩
    have hgen2 : ∀ (xs : List ℕ) (acc : List ℕ), acc.length = 64 →
        (xs.foldl (fun a2 c2 => r7.foldl (fun a3 c3 => match starCheck c0 c1 c2 c3 with
          | some p => addAt a3 p.1 | none => a3) a2) acc).length = 64 ∧
        (xs.foldl (fun a2 c2 => r7.foldl (fun a3 c3 => match starCheck c0 c1 c2 c3 with
          | some p => addAt a3 p.1 | none => a3) a2) acc).getD m 0 =
          acc.getD m 0 + (xs.map fun c2 => ∑ c3 : Fin 7, match starCheck c0 c1 c2 c3.val with
            | some p => if p.1 = m then 1 else 0 | none => 0).sum := by
      intro xs; induction xs with
      | nil => intro acc hl; exact ⟨hl, by simp⟩
      | cons c2 rest ih =>
          intro acc hl
          obtain ⟨l1, v1⟩ := hstep3 c2 acc hl
          obtain ⟨l2, v2⟩ := ih _ l1
          exact ⟨l2, by rw [List.foldl_cons, v2, v1, List.map_cons, List.sum_cons, add_assoc]⟩
    obtain ⟨l2, v2⟩ := hgen2 r7 (List.replicate 64 0) List.length_replicate
    have hz : (List.replicate 64 0).getD m 0 = 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_replicate, if_pos hm]; rfl
    exact ⟨l2, by rw [histBmC01, v2, hz, zero_add, sum_r7_eq]⟩
  have hbm : bm m = ∑ c0 : Fin 7, ∑ c1 : Fin 7, ∑ c2 : Fin 7, ∑ c3 : Fin 7,
      match starCheck c0.val c1.val c2.val c3.val with
      | some p => if p.1 = m then 1 else 0 | none => 0 := by
    unfold bm; rw [← histBm_eq, histBmFast]
    have hc0 : ∀ c0, (r7.foldl (fun a1 c1 => vecAdd a1 (histBmC01 c0 c1)) (List.replicate 64 0)).length = 64 :=
      fun c0 => (foldl_vecAdd_spec hm (histBmC01 c0) (fun c1 => (hc01 c0 c1).1) r7).1
    rw [(foldl_vecAdd_spec hm _ hc0 r7).2, sum_r7_eq]
    refine Finset.sum_congr rfl fun c0 _ => ?_
    rw [(foldl_vecAdd_spec hm (histBmC01 c0.val) (fun c1 => (hc01 c0.val c1).1) r7).2, sum_r7_eq]
    exact Finset.sum_congr rfl fun c1 _ => (hc01 c0.val c1.val).2
  unfold starMaskSet
  rw [hbm, Finset.card_filter, ← Equiv.sum_comp starCfgEquiv.symm]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  have h0 : starCfgEquiv.symm (a, b, c, d) 0 = a := rfl
  have h1 : starCfgEquiv.symm (a, b, c, d) 1 = b := rfl
  have h2 : starCfgEquiv.symm (a, b, c, d) 2 = c := rfl
  have h3 : starCfgEquiv.symm (a, b, c, d) 3 = d := rfl
  rw [h0, h1, h2, h3]
  cases starCheck a.val b.val c.val d.val with
  | none => simp
  | some p => rcases p with ⟨pm, pi⟩; by_cases hpm : pm = m <;> simp [hpm]

lemma card_starCheck_bmi {i h : ℕ} (hi : i < 3) (hh : h < 32) :
    (Finset.univ.filter fun cfg : StarCfg =>
      starCheck (cfg 0).val (cfg 1).val (cfg 2).val (cfg 3).val = some (2 * h, i)).card =
      bmi i h := by
  let sel (p : ℕ × ℕ) : Option ℕ := if p.1 % 2 == 0 && p.2 == i then some (p.1 / 2) else none
  have hsel_val : ∀ p : ℕ × ℕ,
      (match sel p with | some idx => if idx = h then 1 else 0 | none => 0) =
        if p = (2 * h, i) then 1 else 0 := by
    rintro ⟨pm, pi⟩; dsimp only [sel]
    by_cases hc : (pm % 2 == 0 && pi == i) = true
    · rw [if_pos hc]
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      by_cases hd : pm / 2 = h
      · have hpm : pm = 2 * h := by omega
        simp [hpm, hc.2]
      · have hpm : pm ≠ 2 * h := by omega
        simp [hd, hpm]
    · rw [if_neg hc]
      have hne : (pm, pi) ≠ (2 * h, i) := by
        rintro he; cases he; apply hc; simp
      simp [hne]
  have hc01 : ∀ c0 c1 : ℕ, (histBmiC01 i c0 c1).length = 32 ∧
      (histBmiC01 i c0 c1).getD h 0 =
        ∑ c2 : Fin 7, ∑ c3 : Fin 7,
          match starCheck c0 c1 c2.val c3.val with
          | some p => if p = (2 * h, i) then 1 else 0 | none => 0 := by
    intro c0 c1
    have hstep3 : ∀ (c2 : ℕ) (acc : List ℕ), acc.length = 32 →
        (r7.foldl (fun a3 c3 => match starCheck c0 c1 c2 c3 with
          | some p => if p.1 % 2 == 0 && p.2 == i then addAt a3 (p.1 / 2) else a3
          | none => a3) acc).length = 32 ∧
        (r7.foldl (fun a3 c3 => match starCheck c0 c1 c2 c3 with
          | some p => if p.1 % 2 == 0 && p.2 == i then addAt a3 (p.1 / 2) else a3
          | none => a3) acc).getD h 0 =
          acc.getD h 0 + ∑ c3 : Fin 7, match starCheck c0 c1 c2 c3.val with
            | some p => if p = (2 * h, i) then 1 else 0 | none => 0 := by
      intro c2 acc hl
      obtain ⟨r1, r2⟩ := foldl_step_opt hh (fun c3 => (starCheck c0 c1 c2 c3).bind sel) r7 acc hl
      have hf : (fun (a3 : List ℕ) (c3 : ℕ) => match (starCheck c0 c1 c2 c3).bind sel with
          | some idx => addAt a3 idx | none => a3) =
          (fun a3 c3 => match starCheck c0 c1 c2 c3 with
          | some p => if p.1 % 2 == 0 && p.2 == i then addAt a3 (p.1 / 2) else a3
          | none => a3) := by
        funext a3 c3; cases sc : starCheck c0 c1 c2 c3 with
        | none => rfl
        | some p => dsimp [Option.bind, sel]; split_ifs <;> rfl
      have hg : (fun (c3 : ℕ) => match (starCheck c0 c1 c2 c3).bind sel with
          | some idx => if idx = h then 1 else 0 | none => 0) =
          (fun c3 => match starCheck c0 c1 c2 c3 with
          | some p => if p = (2 * h, i) then 1 else 0 | none => 0) := by
        funext c3; cases sc : starCheck c0 c1 c2 c3 with
        | none => rfl
        | some p => exact hsel_val p
      rw [hf] at r1 r2; rw [hg, sum_r7_eq] at r2
      exact ⟨r1, r2⟩
    have hgen2 : ∀ (xs : List ℕ) (acc : List ℕ), acc.length = 32 →
        (xs.foldl (fun a2 c2 => r7.foldl (fun a3 c3 => match starCheck c0 c1 c2 c3 with
          | some p => if p.1 % 2 == 0 && p.2 == i then addAt a3 (p.1 / 2) else a3
          | none => a3) a2) acc).length = 32 ∧
        (xs.foldl (fun a2 c2 => r7.foldl (fun a3 c3 => match starCheck c0 c1 c2 c3 with
          | some p => if p.1 % 2 == 0 && p.2 == i then addAt a3 (p.1 / 2) else a3
          | none => a3) a2) acc).getD h 0 =
          acc.getD h 0 + (xs.map fun c2 => ∑ c3 : Fin 7, match starCheck c0 c1 c2 c3.val with
            | some p => if p = (2 * h, i) then 1 else 0 | none => 0).sum := by
      intro xs; induction xs with
      | nil => intro acc hl; exact ⟨hl, by simp⟩
      | cons c2 rest ih =>
          intro acc hl
          obtain ⟨l1, v1⟩ := hstep3 c2 acc hl
          obtain ⟨l2, v2⟩ := ih _ l1
          exact ⟨l2, by rw [List.foldl_cons, v2, v1, List.map_cons, List.sum_cons, add_assoc]⟩
    obtain ⟨l2, v2⟩ := hgen2 r7 (List.replicate 32 0) List.length_replicate
    have hz : (List.replicate 32 0).getD h 0 = 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_replicate, if_pos hh]; rfl
    exact ⟨l2, by rw [histBmiC01, v2, hz, zero_add, sum_r7_eq]⟩
  have hbmi_hist : bmi i h = (histBmiFast i).getD h 0 := by
    interval_cases i
    · change bmi0List.getD h 0 = _; rw [histBmi0_eq]
    · change bmi1List.getD h 0 = _; rw [histBmi1_eq]
    · change bmi2List.getD h 0 = _; rw [histBmi2_eq]
  have hbmi : bmi i h = ∑ c0 : Fin 7, ∑ c1 : Fin 7, ∑ c2 : Fin 7, ∑ c3 : Fin 7,
      match starCheck c0.val c1.val c2.val c3.val with
      | some p => if p = (2 * h, i) then 1 else 0 | none => 0 := by
    rw [hbmi_hist, histBmiFast]
    have hc0 : ∀ c0, (r7.foldl (fun a1 c1 => vecAdd a1 (histBmiC01 i c0 c1))
        (List.replicate 32 0)).length = 32 :=
      fun c0 => (foldl_vecAdd_spec hh (histBmiC01 i c0) (fun c1 => (hc01 c0 c1).1) r7).1
    rw [(foldl_vecAdd_spec hh _ hc0 r7).2, sum_r7_eq]
    refine Finset.sum_congr rfl fun c0 _ => ?_
    rw [(foldl_vecAdd_spec hh (histBmiC01 i c0.val) (fun c1 => (hc01 c0.val c1).1) r7).2, sum_r7_eq]
    exact Finset.sum_congr rfl fun c1 _ => (hc01 c0.val c1.val).2
  rw [hbmi, Finset.card_filter, ← Equiv.sum_comp starCfgEquiv.symm]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  have h0 : starCfgEquiv.symm (a, b, c, d) 0 = a := rfl
  have h1 : starCfgEquiv.symm (a, b, c, d) 1 = b := rfl
  have h2 : starCfgEquiv.symm (a, b, c, d) 2 = c := rfl
  have h3 : starCfgEquiv.symm (a, b, c, d) 3 = d := rfl
  rw [h0, h1, h2, h3]
  cases starCheck a.val b.val c.val d.val with
  | none => simp
  | some p => by_cases hp : p = (2 * h, i) <;> simp [hp]

lemma starCheck_even_indeg_lt3 {cfg : StarCfg} {h i : ℕ}
    (hsc : starCheck (cfg 0).val (cfg 1).val (cfg 2).val (cfg 3).val = some (2 * h, i)) :
    i < 3 := by
  have mem_r7 : ∀ x : Fin 7, x.val ∈ r7 := by
    have hr : r7 = List.range 7 := rfl; intro x; rw [hr]; exact List.mem_range.mpr x.isLt
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp allStar_indeg0_le2
      (cfg 0).val (mem_r7 (cfg 0)))
      (cfg 1).val (mem_r7 (cfg 1)))
      (cfg 2).val (mem_r7 (cfg 2)))
      (cfg 3).val (mem_r7 (cfg 3))
  rw [hsc] at h1
  have hm0 : 2 * h % 2 = 0 := by omega
  simpa [hm0, Nat.blt_eq] using h1

/-! #### 5.7 `K_{2,2}` face-direction assignment and matrix-trace evaluation of `W_TRUE` -/

def bAt (m k : ℕ) : ℕ := (m / 2 ^ k) % 2

lemma bAt_le1 (m k : ℕ) : bAt m k ≤ 1 := by
  unfold bAt; omega

def ku0 (m : ℕ) : ℕ := (1 - bAt m 0) + 2 * (1 - bAt m 1)
def ku1 (m : ℕ) : ℕ := (1 - bAt m 3) + 2 * (1 - bAt m 2)
def kv0 (m : ℕ) : ℕ := bAt m 0 + 2 * bAt m 2
def kv1 (m : ℕ) : ℕ := bAt m 3 + 2 * bAt m 1

def ru0h (m : ℕ) : ℕ := 1 - bAt m 0
def ru1 (m : ℕ) : ℕ := (1 - bAt m 2) + 2 * (1 - bAt m 1)
def rv0h (m : ℕ) : ℕ := bAt m 1
def rv1 (m : ℕ) : ℕ := bAt m 2 + 2 * bAt m 0

lemma ku0_lt (m : ℕ) : ku0 m < 4 := by have := bAt_le1 m 0; have := bAt_le1 m 1; unfold ku0; omega
lemma ku1_lt (m : ℕ) : ku1 m < 4 := by have := bAt_le1 m 3; have := bAt_le1 m 2; unfold ku1; omega
lemma kv0_lt (m : ℕ) : kv0 m < 4 := by have := bAt_le1 m 0; have := bAt_le1 m 2; unfold kv0; omega
lemma kv1_lt (m : ℕ) : kv1 m < 4 := by have := bAt_le1 m 3; have := bAt_le1 m 1; unfold kv1; omega
lemma ru0h_lt (m : ℕ) : ru0h m < 2 := by have := bAt_le1 m 0; unfold ru0h; omega
lemma ru1_lt (m : ℕ) : ru1 m < 4 := by have := bAt_le1 m 2; have := bAt_le1 m 1; unfold ru1; omega
lemma rv0h_lt (m : ℕ) : rv0h m < 2 := by have := bAt_le1 m 1; unfold rv0h; omega
lemma rv1_lt (m : ℕ) : rv1 m < 4 := by have := bAt_le1 m 2; have := bAt_le1 m 0; unfold rv1; omega

abbrev FaceDir := Fin 8 × Fin 16 × Fin 16 × Fin 16 × Fin 16 × Fin 16

def reqMask (d : FaceDir) (j : Fin 8) : ℕ :=
  let (m01, m02, m03, m12, m13, m23) := d
  match j.val with
  | 0 => 2 * (ru0h m01.val + 2 * ku0 m02.val + 8 * ku0 m03.val)
  | 1 => ru1 m01.val + 4 * ku1 m02.val + 16 * ku1 m03.val
  | 2 => 2 * (rv0h m01.val + 2 * ku0 m13.val + 8 * ku0 m12.val)
  | 3 => rv1 m01.val + 4 * ku1 m13.val + 16 * ku1 m12.val
  | 4 => ku0 m23.val + 4 * kv0 m02.val + 16 * kv1 m12.val
  | 5 => ku1 m23.val + 4 * kv1 m02.val + 16 * kv0 m12.val
  | 6 => kv0 m23.val + 4 * kv0 m13.val + 16 * kv1 m03.val
  | _ => kv1 m23.val + 4 * kv1 m13.val + 16 * kv0 m03.val

noncomputable def rightBit (r : RealTree) (w jR : ℕ) : ℕ := by
  classical
  exact if hw : w ∈ cellsOf 2 then
    if hne : faceOfWord w hw ≠ rootFace then
      if (List.range 4).any (fun k => starEdge jR k == pEdge r (faceOfWord w hw) hne)
      then 1 else 0
    else 0
  else 0

lemma rightBit_le1 (r : RealTree) (w jR : ℕ) : rightBit r w jR ≤ 1 := by
  unfold rightBit; split_ifs <;> omega

noncomputable def pack3 (a b c : ℕ) : Fin 8 :=
  ⟨(a % 2) + 2 * (b % 2) + 4 * (c % 2), by omega⟩

noncomputable def pack4 (a b c d : ℕ) : Fin 16 :=
  ⟨(a % 2) + 2 * (b % 2) + 4 * (c % 2) + 8 * (d % 2), by omega⟩

lemma bAt_pack3 (a b c : ℕ) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1) :
    bAt (pack3 a b c).val 0 = a ∧ bAt (pack3 a b c).val 1 = b ∧ bAt (pack3 a b c).val 2 = c := by
  simp only [pack3, bAt]; omega

lemma bAt_pack4 (a b c d : ℕ) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1) (hd : d ≤ 1) :
    bAt (pack4 a b c d).val 0 = a ∧ bAt (pack4 a b c d).val 1 = b ∧
    bAt (pack4 a b c d).val 2 = c ∧ bAt (pack4 a b c d).val 3 = d := by
  simp only [pack4, bAt]; omega

noncomputable def dirOf (r : RealTree) : FaceDir :=
  (pack3 (rightBit r 4 3) (rightBit r 8 2) (rightBit r 72 3),
   pack4 (rightBit r 30 4) (rightBit r 10 5) (rightBit r 20 4) (rightBit r 60 5),
   pack4 (rightBit r 12 7) (rightBit r 28 6) (rightBit r 56 7) (rightBit r 24 6),
   pack4 (rightBit r 15 5) (rightBit r 29 4) (rightBit r 55 5) (rightBit r 21 4),
   pack4 (rightBit r 33 6) (rightBit r 11 7) (rightBit r 19 6) (rightBit r 57 7),
   pack4 (rightBit r 45 6) (rightBit r 5 7) (rightBit r 7 6) (rightBit r 63 7))

noncomputable def slotBit (r : RealTree) (j : Fin 8) (s : Fin 6) : ℕ := by
  classical exact
    if ∃ k : Fin 4, ∃ q : ℕ, arcOf k.val (starCfg r j k).val = some (s.val, q) then 1 else 0

lemma face_two_stars (w jL jR s : ℕ)
    (hok : (c2List.contains w && (w != 36) && Nat.blt jL 8 && Nat.blt jR 8 &&
      Nat.blt s 6 && (jL != jR) &&
      (starFace jL s == w) && (starFace jR s == w) &&
      (c1List.all fun e => !containsWord w e ||
        ((List.range 4).any (fun k => starEdge jL k == e) ||
         (List.range 4).any (fun k => starEdge jR k == e)))) = true)
    (r : RealTree) (hjL : jL < 8) (hjR : jR < 8) (hs : s < 6) :
    slotBit r ⟨jL, hjL⟩ ⟨s, hs⟩ = 1 - rightBit r w jR ∧
    slotBit r ⟨jR, hjR⟩ ⟨s, hs⟩ = rightBit r w jR := by
  classical
  simp only [Bool.and_eq_true, List.contains_iff_mem, bne_iff_ne, ne_eq, Nat.blt_eq,
    beq_iff_eq] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨hwc, hwne⟩, _⟩, _⟩, _⟩, hjne⟩, hfL⟩, hfR⟩, hall_e⟩
  have hw : w ∈ cellsOf 2 := cellsOf2_eq ▸ hwc
  let f := faceOfWord w hw
  have hne : f ≠ rootFace := fun e => hwne (by
    have := congrArg faceWord e; simpa [f, faceWord_faceOfWord, faceWord_rootFace] using this)
  have hmem_iff : ∀ (j : Fin 8), starFace j.val s = w →
      ((∃ k : Fin 4, ∃ q : ℕ, arcOf k.val (starCfg r j k).val = some (s, q)) ↔
        ((List.range 4).any fun k => starEdge j.val k == pEdge r f hne) = true) := by
    intro j hfj
    have hsf : starFaceF j ⟨s, hs⟩ = f :=
      faceWord_injective (by simpa [starFaceF, f, faceWord_faceOfWord] using hfj)
    simp only [List.any_eq_true, List.mem_range, beq_iff_eq]
    constructor
    · rintro ⟨k, q, ha⟩
      obtain ⟨_, _, hu, hpe, _⟩ := (starCfg_arc r j k).2 s q ha
      refine ⟨k.val, k.isLt, ?_⟩
      have pcongr : ∀ {a b : Face} (ha : a ≠ rootFace) (hb : b ≠ rootFace),
          a = b → pEdge r a ha = pEdge r b hb := by rintro a _ _ _ rfl; rfl
      exact hpe.symm.trans (pcongr hu hne hsf)
    · rintro ⟨k, hk, hpe⟩
      obtain ⟨t, q, ha, htf, _⟩ := (starCfg_arc r j ⟨k, hk⟩).1 f hne hpe.symm
      have hts : t.val = s := congrArg Fin.val (starFaceF_inj j (htf.trans hsf.symm))
      rw [hts] at ha
      exact ⟨⟨k, hk⟩, q.val, ha⟩
  have hpe_c1 : pEdge r f hne ∈ c1List := cellsOf1_eq ▸ (pEdge_spec r f hne).1
  have hcw : containsWord w (pEdge r f hne) = true := by
    simpa [f, faceWord_faceOfWord] using (pEdge_spec r f hne).2.1
  have hor := List.all_eq_true.mp hall_e _ hpe_c1
  simp only [hcw, Bool.not_true, Bool.false_or, Bool.or_eq_true] at hor
  set bL := (List.range 4).any fun k => starEdge jL k == pEdge r f hne
  set bR := (List.range 4).any fun k => starEdge jR k == pEdge r f hne
  have hnot_both : ¬ (bL = true ∧ bR = true) := by
    rintro ⟨h1, h2⟩
    simp only [bL, bR, List.any_eq_true, List.mem_range, beq_iff_eq] at h1 h2
    rcases h1 with ⟨k₁, hk₁, e₁⟩; rcases h2 with ⟨k₂, hk₂, e₂⟩
    exact hjne (starEdge_inj hjL hk₁ hjR hk₂ (e₁.trans e₂.symm)).1
  have hrb : rightBit r w jR = if bR = true then 1 else 0 := by
    unfold rightBit; simp [hw, hne, f, bR]
  have hsL : slotBit r ⟨jL, hjL⟩ ⟨s, hs⟩ = if bL = true then 1 else 0 := by
    unfold slotBit; simp only [hmem_iff ⟨jL, hjL⟩ hfL]; rfl
  have hsR : slotBit r ⟨jR, hjR⟩ ⟨s, hs⟩ = if bR = true then 1 else 0 := by
    unfold slotBit; simp only [hmem_iff ⟨jR, hjR⟩ hfR]; rfl
  rw [hsL, hsR, hrb]
  cases hbL : bL <;> cases hbR : bR
  · simp [hbL, hbR] at hor
  · simp
  · simp
  · exfalso; exact hnot_both ⟨hbL, hbR⟩

lemma starTailMask_eq_reqMask (r : RealTree) (j : Fin 8) :
    starTailMask (starCfg r j) = reqMask (dirOf r) j := by
  classical
  have hexp : ∀ j₀ : Fin 8,
      starTailMask (starCfg r j₀) =
        slotBit r j₀ 0 + 2 * slotBit r j₀ 1 + 4 * slotBit r j₀ 2 +
        8 * slotBit r j₀ 3 + 16 * slotBit r j₀ 4 + 32 * slotBit r j₀ 5 := by
    intro j₀
    unfold starTailMask slotBit
    have hu : (Finset.univ : Finset (Fin 6)) = {0, 1, 2, 3, 4, 5} := by
      ext s; fin_cases s <;> simp
    rw [Finset.sum_filter, hu]
    simp only [Finset.sum_insert, Finset.sum_singleton, Fin.isValue, Fin.reduceEq,
      Finset.mem_insert, Finset.mem_singleton, or_self, not_false_eq_true, mul_ite, mul_one, mul_zero]
    have v0 : 2 ^ ((0 : Fin 6) : ℕ) = 1 := rfl
    have v1 : 2 ^ ((1 : Fin 6) : ℕ) = 2 := rfl
    have v2 : 2 ^ ((2 : Fin 6) : ℕ) = 4 := rfl
    have v3 : 2 ^ ((3 : Fin 6) : ℕ) = 8 := rfl
    have v4 : 2 ^ ((4 : Fin 6) : ℕ) = 16 := rfl
    have v5 : 2 ^ ((5 : Fin 6) : ℕ) = 32 := rfl
    rw [v0, v1, v2, v3, v4, v5]; ring
  have hroot0 : ∀ (j₀ : Fin 8), j₀.val = 0 ∨ j₀.val = 2 → slotBit r j₀ ⟨0, by omega⟩ = 0 := by
    intro j₀ hj₀; unfold slotBit; apply if_neg
    rintro ⟨k, q, ha⟩
    obtain ⟨ht, _, hu, _, _⟩ := (starCfg_arc r j₀ k).2 0 q ha
    exact hu ((starFace_eq_root_iff j₀ ⟨0, ht⟩).mpr ⟨hj₀, rfl⟩)
  have ltN : ∀ {a b : ℕ}, b - a = (b - 1 - a) + 1 → a < b := fun h => Nat.lt_of_sub_eq_succ h
  have f01_0 := face_two_stars 4 0 3 1 rfl r (ltN rfl) (ltN rfl) (ltN rfl)
  have f01_1 := face_two_stars 8 1 2 1 rfl r (ltN rfl) (ltN rfl) (ltN rfl)
  have f01_2 := face_two_stars 72 1 3 0 rfl r (ltN rfl) (ltN rfl) (ltN rfl)
  have f02_0 := face_two_stars 30 0 4 2 rfl r (ltN rfl) (ltN rfl) (ltN rfl)
  have f02_1 := face_two_stars 10 0 5 3 rfl r (ltN rfl) (ltN rfl) (ltN rfl)
  have f02_2 := face_two_stars 20 1 4 3 rfl r (ltN rfl) (ltN rfl) (ltN rfl)
  have f02_3 := face_two_stars 60 1 5 2 rfl r (ltN rfl) (ltN rfl) (ltN rfl)
  have f03_0 := face_two_stars 12 0 7 4 rfl r (ltN rfl) (ltN rfl) (ltN rfl)
  have f03_1 := face_two_stars 28 0 6 5 rfl r (ltN rfl) (ltN rfl) (ltN rfl)
  have f03_2 := face_two_stars 56 1 7 5 rfl r (ltN rfl) (ltN rfl) (ltN rfl)
  have f03_3 := face_two_stars 24 1 6 4 rfl r (ltN rfl) (ltN rfl) (ltN rfl)
  have f12_0 := face_two_stars 15 2 5 4 rfl r (ltN rfl) (ltN rfl) (ltN rfl)
  have f12_1 := face_two_stars 29 2 4 5 rfl r (ltN rfl) (ltN rfl) (ltN rfl)
  have f12_2 := face_two_stars 55 3 5 5 rfl r (ltN rfl) (ltN rfl) (ltN rfl)
  have f12_3 := face_two_stars 21 3 4 4 rfl r (ltN rfl) (ltN rfl) (ltN rfl)
  have f13_0 := face_two_stars 33 2 6 2 rfl r (ltN rfl) (ltN rfl) (ltN rfl)
  have f13_1 := face_two_stars 11 2 7 3 rfl r (ltN rfl) (ltN rfl) (ltN rfl)
  have f13_2 := face_two_stars 19 3 6 3 rfl r (ltN rfl) (ltN rfl) (ltN rfl)
  have f13_3 := face_two_stars 57 3 7 2 rfl r (ltN rfl) (ltN rfl) (ltN rfl)
  have f23_0 := face_two_stars 45 4 6 0 rfl r (ltN rfl) (ltN rfl) (ltN rfl)
  have f23_1 := face_two_stars 5 4 7 1 rfl r (ltN rfl) (ltN rfl) (ltN rfl)
  have f23_2 := face_two_stars 7 5 6 1 rfl r (ltN rfl) (ltN rfl) (ltN rfl)
  have f23_3 := face_two_stars 63 5 7 0 rfl r (ltN rfl) (ltN rfl) (ltN rfl)
  have p01 := bAt_pack3 _ _ _ (rightBit_le1 r 4 3) (rightBit_le1 r 8 2) (rightBit_le1 r 72 3)
  have p02 := bAt_pack4 _ _ _ _ (rightBit_le1 r 30 4) (rightBit_le1 r 10 5) (rightBit_le1 r 20 4) (rightBit_le1 r 60 5)
  have p03 := bAt_pack4 _ _ _ _ (rightBit_le1 r 12 7) (rightBit_le1 r 28 6) (rightBit_le1 r 56 7) (rightBit_le1 r 24 6)
  have p12 := bAt_pack4 _ _ _ _ (rightBit_le1 r 15 5) (rightBit_le1 r 29 4) (rightBit_le1 r 55 5) (rightBit_le1 r 21 4)
  have p13 := bAt_pack4 _ _ _ _ (rightBit_le1 r 33 6) (rightBit_le1 r 11 7) (rightBit_le1 r 19 6) (rightBit_le1 r 57 7)
  have p23 := bAt_pack4 _ _ _ _ (rightBit_le1 r 45 6) (rightBit_le1 r 5 7) (rightBit_le1 r 7 6) (rightBit_le1 r 63 7)
  rw [hexp j]
  have s0 : (0 : Fin 6) = ⟨0, by omega⟩ := rfl
  have s1 : (1 : Fin 6) = ⟨1, by omega⟩ := rfl
  have s2 : (2 : Fin 6) = ⟨2, by omega⟩ := rfl
  have s3 : (3 : Fin 6) = ⟨3, by omega⟩ := rfl
  have s4 : (4 : Fin 6) = ⟨4, by omega⟩ := rfl
  have s5 : (5 : Fin 6) = ⟨5, by omega⟩ := rfl
  rw [s0, s1, s2, s3, s4, s5]
  cases j with
  | mk jv hj =>
      have rm : ∀ (k : ℕ) (hk : k < 8), reqMask (dirOf r) ⟨k, hk⟩ =
          (let (m01, m02, m03, m12, m13, m23) := dirOf r
           if k = 0 then 2 * (ru0h m01.val + 2 * ku0 m02.val + 8 * ku0 m03.val)
           else if k = 1 then ru1 m01.val + 4 * ku1 m02.val + 16 * ku1 m03.val
           else if k = 2 then 2 * (rv0h m01.val + 2 * ku0 m13.val + 8 * ku0 m12.val)
           else if k = 3 then rv1 m01.val + 4 * ku1 m13.val + 16 * ku1 m12.val
           else if k = 4 then ku0 m23.val + 4 * kv0 m02.val + 16 * kv1 m12.val
           else if k = 5 then ku1 m23.val + 4 * kv1 m02.val + 16 * kv0 m12.val
           else if k = 6 then kv0 m23.val + 4 * kv0 m13.val + 16 * kv1 m03.val
           else kv1 m23.val + 4 * kv1 m13.val + 16 * kv0 m03.val) := by
        intro k hk; interval_cases k <;> rfl
      interval_cases jv
      · rw [rm 0 hj]; simp only [↓reduceIte, dirOf, ru0h, ku0]
        rw [hroot0 ⟨0, hj⟩ (Or.inl rfl), f01_0.1, f02_0.1, f02_1.1, f03_0.1, f03_1.1,
            p01.1, p02.1, p02.2.1, p03.1, p03.2.1]; omega
      · rw [rm 1 hj]; simp only [one_ne_zero, ↓reduceIte, dirOf, ru1, ku1]
        rw [f01_2.1, f01_1.1, f02_3.1, f02_2.1, f03_3.1, f03_2.1,
            p01.2.2, p01.2.1, p02.2.2.2, p02.2.2.1, p03.2.2.2, p03.2.2.1]; omega
      · rw [rm 2 hj]; simp only [Nat.reduceEqDiff, ↓reduceIte, dirOf, rv0h, ku0]
        rw [hroot0 ⟨2, hj⟩ (Or.inr rfl), f01_1.2, f13_0.1, f13_1.1, f12_0.1, f12_1.1,
            p01.2.1, p13.1, p13.2.1, p12.1, p12.2.1]; omega
      · rw [rm 3 hj]; simp only [Nat.reduceEqDiff, ↓reduceIte, dirOf, rv1, ku1]
        rw [f01_2.2, f01_0.2, f13_3.1, f13_2.1, f12_3.1, f12_2.1,
            p01.2.2, p01.1, p13.2.2.2, p13.2.2.1, p12.2.2.2, p12.2.2.1]; omega
      · rw [rm 4 hj]; simp only [Nat.reduceEqDiff, ↓reduceIte, dirOf, ku0, kv0, kv1]
        rw [f23_0.1, f23_1.1, f02_0.2, f02_2.2, f12_3.2, f12_1.2,
            p23.1, p23.2.1, p02.1, p02.2.2.1, p12.2.2.2, p12.2.1]; omega
      · rw [rm 5 hj]; simp only [Nat.reduceEqDiff, ↓reduceIte, dirOf, ku1, kv1, kv0]
        rw [f23_3.1, f23_2.1, f02_3.2, f02_1.2, f12_0.2, f12_2.2,
            p23.2.2.2, p23.2.2.1, p02.2.2.2, p02.2.1, p12.1, p12.2.2.1]; omega
      · rw [rm 6 hj]; simp only [Nat.reduceEqDiff, ↓reduceIte, dirOf, kv0, kv1]
        rw [f23_0.2, f23_2.2, f13_0.2, f13_2.2, f03_3.2, f03_1.2,
            p23.1, p23.2.2.1, p13.1, p13.2.2.1, p03.2.2.2, p03.2.1]; omega
      · rw [rm 7 hj]; simp only [Nat.reduceEqDiff, ↓reduceIte, dirOf, kv1, kv0]
        rw [f23_3.2, f23_1.2, f13_3.2, f13_1.2, f03_0.2, f03_2.2,
            p23.2.2.2, p23.2.1, p13.2.2.2, p13.2.1, p03.1, p03.2.2.1]; omega

lemma rootDeg_eq_indeg0 (r : RealTree) : by
    classical exact r.1.degree rootFace = starIndeg0 (starCfg r 0) + starIndeg0 (starCfg r 2) := by
  classical
  rw [← r.1.card_neighborFinset_eq_degree]
  let S0 := Finset.univ.filter fun k : Fin 4 => ∃ t : ℕ, arcOf k.val (starCfg r 0 k).val = some (t, 0)
  let S2 := Finset.univ.filter fun k : Fin 4 => ∃ t : ℕ, arcOf k.val (starCfg r 2 k).val = some (t, 0)
  have hsi0 : starIndeg0 (starCfg r 0) = S0.card := by unfold starIndeg0; congr 1
  have hsi2 : starIndeg0 (starCfg r 2) = S2.card := by unfold starIndeg0; congr 1
  rw [hsi0, hsi2]
  have hsum_card : (Finset.univ : Finset ({k // k ∈ S0} ⊕ {k // k ∈ S2})).card = S0.card + S2.card := by
    rw [Finset.card_univ, Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
  rw [← hsum_card]; symm
  let toNb (x : {k // k ∈ S0} ⊕ {k // k ∈ S2}) : Face :=
    match x with
    | Sum.inl k =>
        match arcOf k.1.val (starCfg r 0 k.1).val with
        | some (t, _) => if ht : t < 6 then starFaceF 0 ⟨t, ht⟩ else rootFace
        | none => rootFace
    | Sum.inr k =>
        match arcOf k.1.val (starCfg r 2 k.1).val with
        | some (t, _) => if ht : t < 6 then starFaceF 2 ⟨t, ht⟩ else rootFace
        | none => rootFace
  have hroot_edges : (c1List.all fun e => !containsWord 36 e ||
      ((List.range 4).any (fun k => starEdge 0 k == e) ||
       (List.range 4).any (fun k => starEdge 2 k == e))) = true := rfl
  have pcongr : ∀ {a b : Face} (ha : a ≠ rootFace) (hb : b ≠ rootFace),
      a = b → pEdge r a ha = pEdge r b hb := by rintro a _ _ _ rfl; rfl
  refine Finset.card_bij (fun x _ => toNb x) (fun x _ => ?_) (fun x₁ _ x₂ _ he => ?_) (fun u hu => ?_)
  · rcases x with ⟨k, hk⟩ | ⟨k, hk⟩
    · obtain ⟨t, ha⟩ := (Finset.mem_filter.mp hk).2
      obtain ⟨ht, hq, hne, _, hp⟩ := (starCfg_arc r 0 k).2 t 0 ha
      have hrf : starFaceF 0 ⟨0, hq⟩ = rootFace := (starFace_eq_root_iff 0 ⟨0, hq⟩).mpr ⟨Or.inl rfl, rfl⟩
      have hadj := (rParent_spec r (starFaceF 0 ⟨t, ht⟩) hne).1
      rw [hp, hrf] at hadj
      rw [r.1.mem_neighborFinset]; simpa [toNb, ha, ht] using r.1.adj_symm hadj
    · obtain ⟨t, ha⟩ := (Finset.mem_filter.mp hk).2
      obtain ⟨ht, hq, hne, _, hp⟩ := (starCfg_arc r 2 k).2 t 0 ha
      have hrf : starFaceF 2 ⟨0, hq⟩ = rootFace := (starFace_eq_root_iff 2 ⟨0, hq⟩).mpr ⟨Or.inr rfl, rfl⟩
      have hadj := (rParent_spec r (starFaceF 2 ⟨t, ht⟩) hne).1
      rw [hp, hrf] at hadj
      rw [r.1.mem_neighborFinset]; simpa [toNb, ha, ht] using r.1.adj_symm hadj
  · have get_pe : ∀ x : {k // k ∈ S0} ⊕ {k // k ∈ S2},
        ∃ hne : toNb x ≠ rootFace, pEdge r (toNb x) hne =
          match x with | Sum.inl k => starEdge 0 k.1.val | Sum.inr k => starEdge 2 k.1.val := by
      rintro (⟨k, hk⟩ | ⟨k, hk⟩)
      · obtain ⟨t, ha⟩ := (Finset.mem_filter.mp hk).2
        obtain ⟨ht, _, hne, hpe, _⟩ := (starCfg_arc r 0 k).2 t 0 ha
        have heq : toNb (Sum.inl ⟨k, hk⟩) = starFaceF 0 ⟨t, ht⟩ := by simp [toNb, ha, ht]
        exact ⟨heq.symm ▸ hne, (pcongr _ hne heq).trans hpe⟩
      · obtain ⟨t, ha⟩ := (Finset.mem_filter.mp hk).2
        obtain ⟨ht, _, hne, hpe, _⟩ := (starCfg_arc r 2 k).2 t 0 ha
        have heq : toNb (Sum.inr ⟨k, hk⟩) = starFaceF 2 ⟨t, ht⟩ := by simp [toNb, ha, ht]
        exact ⟨heq.symm ▸ hne, (pcongr _ hne heq).trans hpe⟩
    obtain ⟨h1, pe1⟩ := get_pe x₁
    obtain ⟨h2, pe2⟩ := get_pe x₂
    have hpe_eq : pEdge r (toNb x₁) h1 = pEdge r (toNb x₂) h2 := pcongr h1 h2 he
    rw [pe1, pe2] at hpe_eq
    rcases x₁ with k₁ | k₁ <;> rcases x₂ with k₂ | k₂
    · have := starEdge_inj (by omega) k₁.1.isLt (by omega) k₂.1.isLt hpe_eq
      exact congrArg Sum.inl (Subtype.ext (Fin.ext this.2))
    · have := starEdge_inj (by omega) k₁.1.isLt (by omega) k₂.1.isLt hpe_eq; omega
    · have := starEdge_inj (by omega) k₁.1.isLt (by omega) k₂.1.isLt hpe_eq; omega
    · have := starEdge_inj (by omega) k₁.1.isLt (by omega) k₂.1.isLt hpe_eq
      exact congrArg Sum.inr (Subtype.ext (Fin.ext this.2))
  · rw [r.1.mem_neighborFinset] at hu
    have hne : u ≠ rootFace := (r.1.ne_of_adj hu).symm
    have hpar : rParent r u hne = rootFace := (rParent_eq_root_iff r u hne).mpr (r.1.adj_symm hu)
    have sp := pEdge_spec r u hne
    have hcw36 : containsWord 36 (pEdge r u hne) = true := by
      rw [← faceWord_rootFace, ← hpar]; exact sp.2.2
    have hor := List.all_eq_true.mp hroot_edges _ (cellsOf1_eq ▸ sp.1)
    simp only [hcw36, Bool.not_true, Bool.false_or, Bool.or_eq_true, List.any_eq_true,
      List.mem_range, beq_iff_eq] at hor
    rcases hor with ⟨k, hk, he⟩ | ⟨k, hk, he⟩
    · obtain ⟨t, q, ha, htu, hqr⟩ := (starCfg_arc r 0 ⟨k, hk⟩).1 u hne he.symm
      have hq0 : q.val = 0 := ((starFace_eq_root_iff 0 q).mp (hqr.trans hpar)).2
      have hm : (⟨k, hk⟩ : Fin 4) ∈ S0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.val, hq0 ▸ ha⟩
      exact ⟨Sum.inl ⟨⟨k, hk⟩, hm⟩, Finset.mem_univ _, by simp [toNb, ha, t.isLt, htu]⟩
    · obtain ⟨t, q, ha, htu, hqr⟩ := (starCfg_arc r 2 ⟨k, hk⟩).1 u hne he.symm
      have hq0 : q.val = 0 := ((starFace_eq_root_iff 2 q).mp (hqr.trans hpar)).2
      have hm : (⟨k, hk⟩ : Fin 4) ∈ S2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.val, hq0 ▸ ha⟩
      exact ⟨Sum.inr ⟨⟨k, hk⟩, hm⟩, Finset.mem_univ _, by simp [toNb, ha, t.isLt, htu]⟩

def rootWt (h0 h2 : ℕ) : ℕ :=
  bmi 2 h0 * (bmi 0 h2 + 2 * bmi 1 h2 + 3 * bmi 2 h2) +
  bmi 1 h0 * (bmi 1 h2 + 2 * bmi 2 h2) +
  bmi 0 h0 * bmi 2 h2

def dirWeight (d : FaceDir) : ℕ :=
  let (m01, m02, m03, m12, m13, _) := d
  let h0 := ru0h m01.val + 2 * ku0 m02.val + 8 * ku0 m03.val
  let h2 := rv0h m01.val + 2 * ku0 m13.val + 8 * ku0 m12.val
  rootWt h0 h2 *
    bm (reqMask d 1) * bm (reqMask d 3) *
    bm (reqMask d 4) * bm (reqMask d 5) *
    bm (reqMask d 6) * bm (reqMask d 7)

lemma reqMask_lt64 (d : FaceDir) (j : Fin 8) : reqMask d j < 64 := by
  rcases d with ⟨m01, m02, m03, m12, m13, m23⟩
  have := ru0h_lt m01.val; have := ru1_lt m01.val
  have := rv0h_lt m01.val; have := rv1_lt m01.val
  have := ku0_lt m02.val; have := ku1_lt m02.val; have := kv0_lt m02.val; have := kv1_lt m02.val
  have := ku0_lt m03.val; have := ku1_lt m03.val; have := kv0_lt m03.val; have := kv1_lt m03.val
  have := ku0_lt m12.val; have := ku1_lt m12.val; have := kv0_lt m12.val; have := kv1_lt m12.val
  have := ku0_lt m13.val; have := ku1_lt m13.val; have := kv0_lt m13.val; have := kv1_lt m13.val
  have := ku0_lt m23.val; have := ku1_lt m23.val; have := kv0_lt m23.val; have := kv1_lt m23.val
  cases j with
  | mk jv hj =>
      interval_cases jv
      · change 2 * (ru0h _ + 2 * ku0 _ + 8 * ku0 _) < 64; omega
      · change ru1 _ + 4 * ku1 _ + 16 * ku1 _ < 64; omega
      · change 2 * (rv0h _ + 2 * ku0 _ + 8 * ku0 _) < 64; omega
      · change rv1 _ + 4 * ku1 _ + 16 * ku1 _ < 64; omega
      · change ku0 _ + 4 * kv0 _ + 16 * kv1 _ < 64; omega
      · change ku1 _ + 4 * kv1 _ + 16 * kv0 _ < 64; omega
      · change kv0 _ + 4 * kv0 _ + 16 * kv1 _ < 64; omega
      · change kv1 _ + 4 * kv1 _ + 16 * kv0 _ < 64; omega

lemma rootDeg_sum_le_dirWeight : by
    classical exact (∑ r : RealTree, (r.1.degree rootFace - 1)) ≤
      ∑ m01 : Fin 8, ∑ m02 : Fin 16, ∑ m03 : Fin 16,
        ∑ m12 : Fin 16, ∑ m13 : Fin 16, ∑ m23 : Fin 16,
          dirWeight (m01, m02, m03, m12, m13, m23) := by
  classical
  have hnest : ∀ G : FaceDir → ℕ,
      (∑ d : FaceDir, G d) =
        ∑ m01 : Fin 8, ∑ m02 : Fin 16, ∑ m03 : Fin 16,
          ∑ m12 : Fin 16, ∑ m13 : Fin 16, ∑ m23 : Fin 16,
            G (m01, m02, m03, m12, m13, m23) := by
    intro G
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun m01 _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun m02 _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun m03 _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun m12 _ => ?_
    exact Fintype.sum_prod_type _
  rw [← Finset.sum_fiberwise_of_maps_to (g := dirOf) (fun _ _ => Finset.mem_univ _), hnest]
  refine Finset.sum_le_sum fun m01 _ => Finset.sum_le_sum fun m02 _ =>
    Finset.sum_le_sum fun m03 _ => Finset.sum_le_sum fun m12 _ =>
    Finset.sum_le_sum fun m13 _ => Finset.sum_le_sum fun m23 _ => ?_
  set d : FaceDir := (m01, m02, m03, m12, m13, m23)
  let h0 := ru0h m01.val + 2 * ku0 m02.val + 8 * ku0 m03.val
  let h2 := rv0h m01.val + 2 * ku0 m13.val + 8 * ku0 m12.val
  have hh0 : h0 < 32 := by
    have := ru0h_lt m01.val; have := ku0_lt m02.val; have := ku0_lt m03.val; dsimp [h0]; omega
  have hh2 : h2 < 32 := by
    have := rv0h_lt m01.val; have := ku0_lt m13.val; have := ku0_lt m12.val; dsimp [h2]; omega
  let S0 (i : Fin 3) : Finset StarCfg := Finset.univ.filter fun c =>
    starCheck (c 0).val (c 1).val (c 2).val (c 3).val = some (2 * h0, i.val)
  let S2 (i : Fin 3) : Finset StarCfg := Finset.univ.filter fun c =>
    starCheck (c 0).val (c 1).val (c 2).val (c 3).val = some (2 * h2, i.val)
  let Sj (j : Fin 8) : Finset StarCfg := Finset.univ.filter fun c =>
    ∃ i, starCheck (c 0).val (c 1).val (c 2).val (c 3).val = some (reqMask d j, i)
  let box (i0 i2 : Fin 3) :=
    S0 i0 ×ˢ S2 i2 ×ˢ Sj 1 ×ˢ Sj 3 ×ˢ Sj 4 ×ˢ Sj 5 ×ˢ Sj 6 ×ˢ Sj 7
  have hbox_card : ∀ i0 i2 : Fin 3,
      (box i0 i2).card =
        bmi i0.val h0 * bmi i2.val h2 *
          bm (reqMask d 1) * bm (reqMask d 3) *
          bm (reqMask d 4) * bm (reqMask d 5) *
          bm (reqMask d 6) * bm (reqMask d 7) := by
    intro i0 i2
    have cs0 : (S0 i0).card = bmi i0.val h0 := by
      convert card_starCheck_bmi i0.isLt hh0
    have cs2 : (S2 i2).card = bmi i2.val h2 := by
      convert card_starCheck_bmi i2.isLt hh2
    have csj : ∀ j : Fin 8, (Sj j).card = bm (reqMask d j) := fun j => by
      have heq_s : Sj j = starMaskSet (reqMask d j) := by unfold starMaskSet; congr 1
      rw [heq_s, card_starCheck_mask (reqMask_lt64 d j)]
    simp only [box, Finset.card_product, cs0, cs2, csj]
    ring
  let fib (i0 i2 : Fin 3) : Finset RealTree :=
    Finset.univ.filter fun r =>
      dirOf r = d ∧ starIndeg0 (starCfg r 0) = i0.val ∧ starIndeg0 (starCfg r 2) = i2.val
  have hfib_le : ∀ i0 i2 : Fin 3, (fib i0 i2).card ≤ (box i0 i2).card := by
    intro i0 i2
    let pack (r : RealTree) :=
      (starCfg r 0, starCfg r 2, starCfg r 1, starCfg r 3,
       starCfg r 4, starCfg r 5, starCfg r 6, starCfg r 7)
    have hpack_inj : Function.Injective pack := by
      intro r₁ r₂ he
      apply starCfg_inj; funext j
      simp only [pack, Prod.mk.injEq] at he
      fin_cases j
      · exact he.1
      · exact he.2.2.1
      · exact he.2.1
      · exact he.2.2.2.1
      · exact he.2.2.2.2.1
      · exact he.2.2.2.2.2.1
      · exact he.2.2.2.2.2.2.1
      · exact he.2.2.2.2.2.2.2
    have hmaps : ∀ r ∈ fib i0 i2, pack r ∈ box i0 i2 := by
      intro r hr
      simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      rcases hr with ⟨hdr, hi0, hi2⟩
      have hsc := fun j : Fin 8 => starCheck_of_realTree r j
      have hm := fun j : Fin 8 => (starTailMask_eq_reqMask r j).trans (by rw [hdr])
      simp only [pack, box, Finset.mem_product, S0, S2, Sj, Finset.mem_filter,
        Finset.mem_univ, true_and]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hsc 0, hm 0, hi0]; rfl
      · rw [hsc 2, hm 2, hi2]; rfl
      · exact ⟨_, by rw [hsc 1, hm 1]⟩
      · exact ⟨_, by rw [hsc 3, hm 3]⟩
      · exact ⟨_, by rw [hsc 4, hm 4]⟩
      · exact ⟨_, by rw [hsc 5, hm 5]⟩
      · exact ⟨_, by rw [hsc 6, hm 6]⟩
      · exact ⟨_, by rw [hsc 7, hm 7]⟩
    have := Finset.card_le_card (Finset.image_subset_iff.mpr hmaps)
    rwa [Finset.card_image_of_injective _ hpack_inj] at this
  -- Split `Finset.univ.filter (dirOf · = d)` by `(i0, i2) : Fin 3 × Fin 3`!
  have hsplit : (∑ r ∈ Finset.univ.filter (fun r : RealTree => dirOf r = d),
      (r.1.degree rootFace - 1)) =
      ∑ p : Fin 3 × Fin 3, (p.1.val + p.2.val - 1) * (fib p.1 p.2).card := by
    have hpart : Finset.univ.filter (fun r : RealTree => dirOf r = d) =
        (Finset.univ : Finset (Fin 3 × Fin 3)).biUnion (fun p => fib p.1 p.2) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, fib,
        Prod.exists]
      refine ⟨fun hdr => ?_, fun ⟨_, _, h, _, _⟩ => h⟩
      have hsc0 := starCheck_of_realTree r 0
      rw [starTailMask_eq_reqMask, hdr] at hsc0
      have lt0 : starIndeg0 (starCfg r 0) < 3 := starCheck_even_indeg_lt3 (h := h0) hsc0
      have hsc2 := starCheck_of_realTree r 2
      rw [starTailMask_eq_reqMask, hdr] at hsc2
      have lt2 : starIndeg0 (starCfg r 2) < 3 := starCheck_even_indeg_lt3 (h := h2) hsc2
      exact ⟨⟨_, lt0⟩, ⟨_, lt2⟩, hdr, rfl, rfl⟩
    have hdisj : (((Finset.univ : Finset (Fin 3 × Fin 3)) : Set (Fin 3 × Fin 3))).PairwiseDisjoint
        (fun p => fib p.1 p.2) := by
      rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ hne
      refine Finset.disjoint_left.mpr fun r h1 h2 => ?_
      simp only [fib, Finset.mem_filter] at h1 h2
      exact hne (Prod.ext (Fin.ext (h1.2.2.1.symm.trans h2.2.2.1))
                          (Fin.ext (h1.2.2.2.symm.trans h2.2.2.2)))
    rw [hpart, Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun ⟨i0, i2⟩ _ => ?_
    have hval : ∀ r ∈ fib i0 i2, r.1.degree rootFace - 1 = i0.val + i2.val - 1 := by
      intro r hr
      simp only [fib, Finset.mem_filter] at hr
      rw [rootDeg_eq_indeg0 r, hr.2.2.1, hr.2.2.2]
    rw [Finset.sum_congr rfl hval, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [hsplit]
  calc (∑ p : Fin 3 × Fin 3, (p.1.val + p.2.val - 1) * (fib p.1 p.2).card)
      ≤ ∑ p : Fin 3 × Fin 3, (p.1.val + p.2.val - 1) * (box p.1 p.2).card :=
        Finset.sum_le_sum fun p _ => Nat.mul_le_mul_left _ (hfib_le p.1 p.2)
    _ = dirWeight d := by
        simp_rw [hbox_card]
        rw [Fintype.sum_prod_type]
        have hu3 : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by ext i; fin_cases i <;> simp
        rw [hu3]
        have h2v : ((2 : Fin 3) : ℕ) = 2 := rfl
        simp only [Finset.sum_insert, Finset.sum_singleton, Fin.isValue, Fin.reduceEq,
          Finset.mem_insert, Finset.mem_singleton, or_self, not_false_eq_true,
          Fin.val_zero, Fin.val_one, h2v]
        dsimp only [dirWeight, rootWt, h0, h2]
        ring

/-! #### 5.8 Exact evaluation `∑ d : FaceDir, dirWeight d = 22886151739571712` -/

def cellSum (m01 : Fin 8) (m23 : Fin 16) : ℕ :=
  ∑ m02 : Fin 16, ∑ m03 : Fin 16, ∑ m12 : Fin 16, ∑ m13 : Fin 16,
    dirWeight (m01, m02, m03, m12, m13, m23)

def sym1 (m : Fin 8) : Fin 8 :=
  ⟨(1 - bAt m.val 1) + 2 * (1 - bAt m.val 0) + 4 * (1 - bAt m.val 2), by
    have := bAt_le1 m.val 0; have := bAt_le1 m.val 1; have := bAt_le1 m.val 2; omega⟩

def sym2 (m : Fin 16) : Fin 16 :=
  ⟨(1 - bAt m.val 0) + 2 * (1 - bAt m.val 2) + 4 * (1 - bAt m.val 1) + 8 * (1 - bAt m.val 3), by
    have := bAt_le1 m.val 0; have := bAt_le1 m.val 1
    have := bAt_le1 m.val 2; have := bAt_le1 m.val 3; omega⟩

def sym3 (m : Fin 16) : Fin 16 :=
  ⟨bAt m.val 3 + 2 * bAt m.val 2 + 4 * bAt m.val 1 + 8 * bAt m.val 0, by
    have := bAt_le1 m.val 0; have := bAt_le1 m.val 1
    have := bAt_le1 m.val 2; have := bAt_le1 m.val 3; omega⟩

def swv (m : Fin 16) : Fin 16 :=
  ⟨bAt m.val 1 + 2 * bAt m.val 0 + 4 * bAt m.val 3 + 8 * bAt m.val 2, by
    have := bAt_le1 m.val 0; have := bAt_le1 m.val 1
    have := bAt_le1 m.val 2; have := bAt_le1 m.val 3; omega⟩

def swvEquiv : Fin 16 ≃ Fin 16 where
  toFun := swv
  invFun := swv
  left_inv m := by fin_cases m <;> rfl
  right_inv m := by fin_cases m <;> rfl

def fl2 (x : ℕ) : ℕ := 2 * (x % 2) + (x / 2) % 2

lemma fl2_ku0 (m : Fin 16) : ku0 (swv m).val = fl2 (ku0 m.val) := by fin_cases m <;> rfl
lemma fl2_ku1 (m : Fin 16) : ku1 (swv m).val = fl2 (ku1 m.val) := by fin_cases m <;> rfl
lemma kv0_swv (m : Fin 16) : kv0 (swv m).val = fl2 (kv1 m.val) := by fin_cases m <;> rfl
lemma kv1_swv (m : Fin 16) : kv1 (swv m).val = fl2 (kv0 m.val) := by fin_cases m <;> rfl

lemma bm_fl12 {a b c : ℕ} (ha : a < 4) (hb : b < 4) (hc : c < 4) :
    bm (a + 4 * fl2 b + 16 * fl2 c) = bm (a + 4 * b + 16 * c) := by
  have h : ((List.range 4).all fun a => (List.range 4).all fun b => (List.range 4).all fun c =>
      bm (a + 4 * fl2 b + 16 * fl2 c) == bm (a + 4 * b + 16 * c)) = true := rfl
  exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h
    a (List.mem_range.mpr ha)) b (List.mem_range.mpr hb)) c (List.mem_range.mpr hc))

lemma bm_sw12 {a b c : ℕ} (ha : a < 4) (hb : b < 4) (hc : c < 4) :
    bm (a + 4 * c + 16 * b) = bm (a + 4 * b + 16 * c) := by
  have h : ((List.range 4).all fun a => (List.range 4).all fun b => (List.range 4).all fun c =>
      bm (a + 4 * c + 16 * b) == bm (a + 4 * b + 16 * c)) = true := rfl
  exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h
    a (List.mem_range.mpr ha)) b (List.mem_range.mpr hb)) c (List.mem_range.mpr hc))

lemma bmi_fl12 (i : ℕ) (hi : i < 3) {a b c : ℕ} (ha : a < 2) (hb : b < 4) (hc : c < 4) :
    bmi i (a + 2 * fl2 b + 8 * fl2 c) = bmi i (a + 2 * b + 8 * c) := by
  have h : ((List.range 3).all fun i => (List.range 2).all fun a =>
      (List.range 4).all fun b => (List.range 4).all fun c =>
        bmi i (a + 2 * fl2 b + 8 * fl2 c) == bmi i (a + 2 * b + 8 * c)) = true := rfl
  exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp h i (List.mem_range.mpr hi))
    a (List.mem_range.mpr ha)) b (List.mem_range.mpr hb)) c (List.mem_range.mpr hc))

lemma bmi_sw12 (i : ℕ) (hi : i < 3) {a b c : ℕ} (ha : a < 2) (hb : b < 4) (hc : c < 4) :
    bmi i (a + 2 * c + 8 * b) = bmi i (a + 2 * b + 8 * c) := by
  have h : ((List.range 3).all fun i => (List.range 2).all fun a =>
      (List.range 4).all fun b => (List.range 4).all fun c =>
        bmi i (a + 2 * c + 8 * b) == bmi i (a + 2 * b + 8 * c)) = true := rfl
  exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp h i (List.mem_range.mpr hi))
    a (List.mem_range.mpr ha)) b (List.mem_range.mpr hb)) c (List.mem_range.mpr hc))

lemma rootWt_comm (a b : ℕ) : rootWt a b = rootWt b a := by
  unfold rootWt; ring

lemma rootWt_fl12 {a b c : ℕ} (ha : a < 2) (hb : b < 4) (hc : c < 4) (y : ℕ) :
    rootWt (a + 2 * fl2 b + 8 * fl2 c) y = rootWt (a + 2 * b + 8 * c) y := by
  unfold rootWt
  rw [bmi_fl12 0 (by omega) ha hb hc, bmi_fl12 1 (by omega) ha hb hc, bmi_fl12 2 (by omega) ha hb hc]

lemma rootWt_sw12 {a b c : ℕ} (ha : a < 2) (hb : b < 4) (hc : c < 4) (y : ℕ) :
    rootWt (a + 2 * c + 8 * b) y = rootWt (a + 2 * b + 8 * c) y := by
  unfold rootWt
  rw [bmi_sw12 0 (by omega) ha hb hc, bmi_sw12 1 (by omega) ha hb hc, bmi_sw12 2 (by omega) ha hb hc]

lemma fl2_lt {b : ℕ} (_ : b < 4) : fl2 b < 4 := by unfold fl2; omega

lemma cellSum_sym1 (m01 : Fin 8) (m23 : Fin 16) :
    cellSum (sym1 m01) m23 = cellSum m01 m23 := by
  have hr0 : ru0h (sym1 m01).val = rv0h m01.val := by fin_cases m01 <;> rfl
  have hr1 : ru1 (sym1 m01).val = rv1 m01.val := by fin_cases m01 <;> rfl
  have hs0 : rv0h (sym1 m01).val = ru0h m01.val := by fin_cases m01 <;> rfl
  have hs1 : rv1 (sym1 m01).val = ru1 m01.val := by fin_cases m01 <;> rfl
  unfold cellSum
  -- Re-index `(m02, m03, m12, m13) ↦ (swv m12, swv m13, swv m02, swv m03)`!
  conv_lhs =>
    rw [← Equiv.sum_comp swvEquiv]
    arg 2; ext m12; rw [← Equiv.sum_comp swvEquiv]
    arg 2; ext m13; rw [← Equiv.sum_comp swvEquiv]
    arg 2; ext m02; rw [← Equiv.sum_comp swvEquiv]
  -- Reorder sums `(m12, m13, m02, m03)` to `(m02, m03, m12, m13)`!
  have hswap : ∀ F : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℕ,
      (∑ a, ∑ b, ∑ c, ∑ d, F a b c d) = ∑ c, ∑ d, ∑ a, ∑ b, F a b c d := by
    intro F
    conv_lhs => rw [Finset.sum_comm]; arg 2; ext b; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun d _ => Finset.sum_comm
  rw [hswap]
  have hswv : ∀ x : Fin 16, swvEquiv x = swv x := fun _ => rfl
  have j1 : ((1 : Fin 8) : ℕ) = 1 := rfl
  have j3 : ((3 : Fin 8) : ℕ) = 3 := rfl
  have j4 : ((4 : Fin 8) : ℕ) = 4 := rfl
  have j5 : ((5 : Fin 8) : ℕ) = 5 := rfl
  have j6 : ((6 : Fin 8) : ℕ) = 6 := rfl
  have j7 : ((7 : Fin 8) : ℕ) = 7 := rfl
  refine Finset.sum_congr rfl fun m02 _ => Finset.sum_congr rfl fun m03 _ =>
    Finset.sum_congr rfl fun m12 _ => Finset.sum_congr rfl fun m13 _ => ?_
  simp only [hswv, dirWeight, reqMask, j1, j3, j4, j5, j6, j7]
  rw [hr0, hr1, hs0, hs1,
      fl2_ku0, fl2_ku0, fl2_ku0, fl2_ku0, fl2_ku1, fl2_ku1, fl2_ku1, fl2_ku1,
      kv0_swv, kv1_swv, kv1_swv, kv0_swv, kv0_swv, kv1_swv, kv1_swv, kv0_swv]
  rw [rootWt_fl12 (rv0h_lt _) (ku0_lt _) (ku0_lt _),
      rootWt_sw12 (rv0h_lt _) (ku0_lt _) (ku0_lt _),
      rootWt_comm,
      rootWt_fl12 (ru0h_lt _) (ku0_lt _) (ku0_lt _),
      rootWt_sw12 (ru0h_lt _) (ku0_lt _) (ku0_lt _),
      bm_fl12 (rv1_lt _) (ku1_lt _) (ku1_lt _), bm_sw12 (rv1_lt _) (ku1_lt _) (ku1_lt _),
      bm_fl12 (ru1_lt _) (ku1_lt _) (ku1_lt _), bm_sw12 (ru1_lt _) (ku1_lt _) (ku1_lt _),
      bm_fl12 (ku0_lt _) (kv1_lt _) (kv0_lt _), bm_sw12 (ku0_lt _) (kv1_lt _) (kv0_lt _),
      bm_fl12 (ku1_lt _) (kv0_lt _) (kv1_lt _), bm_sw12 (ku1_lt _) (kv0_lt _) (kv1_lt _),
      bm_fl12 (kv0_lt _) (kv1_lt _) (kv0_lt _), bm_sw12 (kv0_lt _) (kv1_lt _) (kv0_lt _),
      bm_fl12 (kv1_lt _) (kv0_lt _) (kv1_lt _), bm_sw12 (kv1_lt _) (kv0_lt _) (kv1_lt _)]
  ring

lemma cellSum_sym2 (m01 : Fin 8) (m23 : Fin 16) :
    cellSum m01 (sym2 m23) = cellSum m01 m23 := by
  have hu0 : ku0 (sym2 m23).val = kv0 m23.val := by fin_cases m23 <;> rfl
  have hu1 : ku1 (sym2 m23).val = kv1 m23.val := by fin_cases m23 <;> rfl
  have hv0 : kv0 (sym2 m23).val = ku0 m23.val := by fin_cases m23 <;> rfl
  have hv1 : kv1 (sym2 m23).val = ku1 m23.val := by fin_cases m23 <;> rfl
  unfold cellSum
  conv_lhs =>
    rw [← Equiv.sum_comp swvEquiv]
    arg 2; ext m03; rw [← Equiv.sum_comp swvEquiv]
    arg 2; ext m02; rw [← Equiv.sum_comp swvEquiv]
    arg 2; ext m13; rw [← Equiv.sum_comp swvEquiv]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m02 _ => Finset.sum_congr rfl fun m03 _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m12 _ => Finset.sum_congr rfl fun m13 _ => ?_
  have hswv : ∀ x : Fin 16, swvEquiv x = swv x := fun _ => rfl
  have j1 : ((1 : Fin 8) : ℕ) = 1 := rfl
  have j3 : ((3 : Fin 8) : ℕ) = 3 := rfl
  have j4 : ((4 : Fin 8) : ℕ) = 4 := rfl
  have j5 : ((5 : Fin 8) : ℕ) = 5 := rfl
  have j6 : ((6 : Fin 8) : ℕ) = 6 := rfl
  have j7 : ((7 : Fin 8) : ℕ) = 7 := rfl
  simp only [hswv, dirWeight, reqMask, j1, j3, j4, j5, j6, j7]
  rw [hu0, hu1, hv0, hv1,
      fl2_ku0, fl2_ku0, fl2_ku0, fl2_ku0, fl2_ku1, fl2_ku1, fl2_ku1, fl2_ku1,
      kv0_swv, kv1_swv, kv1_swv, kv0_swv, kv0_swv, kv1_swv, kv1_swv, kv0_swv]
  rw [rootWt_fl12 (ru0h_lt _) (ku0_lt _) (ku0_lt _),
      rootWt_sw12 (ru0h_lt _) (ku0_lt _) (ku0_lt _),
      rootWt_comm,
      rootWt_fl12 (rv0h_lt _) (ku0_lt _) (ku0_lt _),
      rootWt_sw12 (rv0h_lt _) (ku0_lt _) (ku0_lt _),
      rootWt_comm,
      bm_fl12 (ru1_lt _) (ku1_lt _) (ku1_lt _), bm_sw12 (ru1_lt _) (ku1_lt _) (ku1_lt _),
      bm_fl12 (rv1_lt _) (ku1_lt _) (ku1_lt _), bm_sw12 (rv1_lt _) (ku1_lt _) (ku1_lt _),
      bm_fl12 (kv0_lt _) (kv1_lt _) (kv0_lt _), bm_sw12 (kv0_lt _) (kv1_lt _) (kv0_lt _),
      bm_fl12 (kv1_lt _) (kv0_lt _) (kv1_lt _), bm_sw12 (kv1_lt _) (kv0_lt _) (kv1_lt _),
      bm_fl12 (ku0_lt _) (kv1_lt _) (kv0_lt _), bm_sw12 (ku0_lt _) (kv1_lt _) (kv0_lt _),
      bm_fl12 (ku1_lt _) (kv0_lt _) (kv1_lt _), bm_sw12 (ku1_lt _) (kv0_lt _) (kv1_lt _)]
  ring

lemma cellSum_sym3 (m01 : Fin 8) (m23 : Fin 16) :
    cellSum m01 (sym3 m23) = cellSum m01 m23 := by
  have hu0 : ku0 (sym3 m23).val = ku1 m23.val := by fin_cases m23 <;> rfl
  have hu1 : ku1 (sym3 m23).val = ku0 m23.val := by fin_cases m23 <;> rfl
  have hv0 : kv0 (sym3 m23).val = kv1 m23.val := by fin_cases m23 <;> rfl
  have hv1 : kv1 (sym3 m23).val = kv0 m23.val := by fin_cases m23 <;> rfl
  unfold cellSum
  conv_lhs =>
    rw [← Equiv.sum_comp swvEquiv]
    arg 2; ext m02; rw [← Equiv.sum_comp swvEquiv]
    arg 2; ext m03; rw [← Equiv.sum_comp swvEquiv]
    arg 2; ext m12; rw [← Equiv.sum_comp swvEquiv]
  refine Finset.sum_congr rfl fun m02 _ => Finset.sum_congr rfl fun m03 _ =>
    Finset.sum_congr rfl fun m12 _ => Finset.sum_congr rfl fun m13 _ => ?_
  have hswv : ∀ x : Fin 16, swvEquiv x = swv x := fun _ => rfl
  have j1 : ((1 : Fin 8) : ℕ) = 1 := rfl
  have j3 : ((3 : Fin 8) : ℕ) = 3 := rfl
  have j4 : ((4 : Fin 8) : ℕ) = 4 := rfl
  have j5 : ((5 : Fin 8) : ℕ) = 5 := rfl
  have j6 : ((6 : Fin 8) : ℕ) = 6 := rfl
  have j7 : ((7 : Fin 8) : ℕ) = 7 := rfl
  simp only [hswv, dirWeight, reqMask, j1, j3, j4, j5, j6, j7]
  rw [hu0, hu1, hv0, hv1,
      fl2_ku0, fl2_ku0, fl2_ku0, fl2_ku0, fl2_ku1, fl2_ku1, fl2_ku1, fl2_ku1,
      kv0_swv, kv1_swv, kv1_swv, kv0_swv, kv0_swv, kv1_swv, kv1_swv, kv0_swv]
  rw [rootWt_fl12 (ru0h_lt _) (ku0_lt _) (ku0_lt _),
      rootWt_comm,
      rootWt_fl12 (rv0h_lt _) (ku0_lt _) (ku0_lt _),
      rootWt_comm,
      bm_fl12 (ru1_lt _) (ku1_lt _) (ku1_lt _),
      bm_fl12 (rv1_lt _) (ku1_lt _) (ku1_lt _),
      bm_fl12 (ku1_lt _) (kv1_lt _) (kv0_lt _),
      bm_fl12 (ku0_lt _) (kv0_lt _) (kv1_lt _),
      bm_fl12 (kv1_lt _) (kv1_lt _) (kv0_lt _),
      bm_fl12 (kv0_lt _) (kv0_lt _) (kv1_lt _)]
  ring

-- Fast pure-`List ℕ` `16 × 16` matrix-trace evaluator for `cellSum m01 m23`!
def dotL : List ℕ → List ℕ → ℕ
  | a :: as, b :: bs => if a == 0 || b == 0 then dotL as bs else a * b + dotL as bs
  | _, _ => 0

def frobL : List (List ℕ) → List (List ℕ) → ℕ
  | r :: rs, c :: cs => dotL r c + frobL rs cs
  | _, _ => 0

def r16 : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]

def matT (M : List (List ℕ)) : List (List ℕ) :=
  r16.map fun j => M.map fun row => row.getD j 0

def mulT (A BT : List (List ℕ)) : List (List ℕ) :=
  A.map fun r => BT.map (dotL r)

lemma dotL_map_r16 (f g : ℕ → ℕ) :
    dotL (r16.map f) (r16.map g) = ∑ k : Fin 16, f k.val * g k.val := by
  have h16 : List.range 16 = r16 := rfl
  rw [Fin.sum_univ_eq_sum_range (fun k => f k * g k) 16, finset_sum_range_eq_list, h16]
  have hgen : ∀ l : List ℕ, dotL (l.map f) (l.map g) = (l.map fun k => f k * g k).sum := by
    intro l; induction l with
    | nil => rfl
    | cons a t ih =>
        by_cases ha : f a = 0
        · simp [dotL, ha, ih]
        · by_cases hb : g a = 0 <;> simp [dotL, ha, hb, ih]
  exact hgen r16

lemma frobL_map_r16 (F G : ℕ → ℕ → ℕ) :
    frobL (r16.map fun i => r16.map (F i)) (r16.map fun i => r16.map (G i)) =
      ∑ i : Fin 16, ∑ j : Fin 16, F i.val j.val * G i.val j.val := by
  have h16 : List.range 16 = r16 := rfl
  have hgen : ∀ l : List ℕ,
      frobL (l.map fun i => r16.map (F i)) (l.map fun i => r16.map (G i)) =
        (l.map fun i => ∑ j : Fin 16, F i j * G i j).sum := by
    intro l; induction l with
    | nil => rfl
    | cons a t ih => simp [frobL, dotL_map_r16, ih]
  rw [hgen, ← h16, ← finset_sum_range_eq_list, ← Fin.sum_univ_eq_sum_range]

lemma getD_map_r16 (f : ℕ → ℕ) {j : ℕ} (hj : j < 16) :
    (r16.map f).getD j 0 = f j := by
  have h16 : r16 = List.range 16 := rfl
  rw [h16, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]
  rfl

lemma matT_map (F : ℕ → ℕ → ℕ) :
    matT (r16.map fun i => r16.map (F i)) = r16.map fun j => r16.map fun i => F i j := by
  unfold matT
  have hr : ∀ j ∈ r16, j < 16 := by
    have : r16 = List.range 16 := rfl; rw [this]; intro j hj; exact List.mem_range.mp hj
  apply List.map_congr_left
  intro j hj
  rw [List.map_map]
  apply List.map_congr_left
  intro i _
  exact getD_map_r16 (F i) (hr j hj)

lemma trace4_eq (F0 D3 F1 D2 : ℕ → ℕ → ℕ) :
    let mF0 := r16.map fun a => r16.map (F0 a)
    let mD3T := r16.map fun bp => r16.map fun b => D3 b bp
    let mF1 := r16.map fun bp => r16.map (F1 bp)
    let mD2 := r16.map fun a => r16.map (D2 a)
    frobL (mulT mF0 mD3T) (matT (mulT mF1 mD2)) =
      ∑ a : Fin 16, ∑ b : Fin 16, ∑ c : Fin 16, ∑ bp : Fin 16,
        F0 a.val b.val * F1 bp.val c.val * D2 a.val c.val * D3 b.val bp.val := by
  dsimp only
  have hL : mulT (r16.map fun a => r16.map (F0 a)) (r16.map fun bp => r16.map fun b => D3 b bp) =
      r16.map fun a => r16.map fun bp => ∑ b : Fin 16, F0 a b.val * D3 b.val bp := by
    unfold mulT; simp only [List.map_map]
    refine List.map_congr_left fun a _ => List.map_congr_left fun bp _ => dotL_map_r16 _ _
  have hR : mulT (r16.map fun bp => r16.map (F1 bp)) (r16.map fun a => r16.map (D2 a)) =
      r16.map fun bp => r16.map fun a => ∑ c : Fin 16, F1 bp c.val * D2 a c.val := by
    unfold mulT; simp only [List.map_map]
    refine List.map_congr_left fun bp _ => List.map_congr_left fun a _ => dotL_map_r16 _ _
  rw [hL, hR, matT_map, frobL_map_r16]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  -- Reorder `(bp, b, c)` to `(b, c, bp)`!
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun bp _ => by ring

def invA (a : ℕ) : ℕ := bAt a 0 + 2 * bAt a 3 + 4 * bAt a 1 + 8 * bAt a 2
def invB (b : ℕ) : ℕ := bAt b 2 + 2 * bAt b 1 + 4 * bAt b 3 + 8 * bAt b 0

def invAEquiv : Fin 16 ≃ Fin 16 where
  toFun a := ⟨invA a.val, by
    have := bAt_le1 a.val 0; have := bAt_le1 a.val 1
    have := bAt_le1 a.val 2; have := bAt_le1 a.val 3; unfold invA; omega⟩
  invFun m := ⟨kv0 m.val + 4 * kv1 m.val, by
    have := kv0_lt m.val; have := kv1_lt m.val; omega⟩
  left_inv a := by fin_cases a <;> rfl
  right_inv m := by fin_cases m <;> rfl

def invBEquiv : Fin 16 ≃ Fin 16 where
  toFun b := ⟨invB b.val, by
    have := bAt_le1 b.val 0; have := bAt_le1 b.val 1
    have := bAt_le1 b.val 2; have := bAt_le1 b.val 3; unfold invB; omega⟩
  invFun m := ⟨kv1 m.val + 4 * kv0 m.val, by
    have := kv0_lt m.val; have := kv1_lt m.val; omega⟩
  left_inv b := by fin_cases b <;> rfl
  right_inv m := by fin_cases m <;> rfl

def r4 : List ℕ := [0, 1, 2, 3]

def chunks4 : List ℕ → List (List ℕ)
  | a :: b :: c :: d :: rest => [a, b, c, d] :: chunks4 rest
  | _ => []

def kronFinish (B1 mid : List (List ℕ)) : List ℕ :=
  B1.flatMap fun b1 => mid.map (dotL b1)

def kronMul (F B0 B1 : List (List ℕ)) : List (List ℕ) :=
  F.map fun row =>
    let cs := chunks4 row
    kronFinish B1 (B0.map fun b0 => cs.map (dotL b0))

def mkB4 (t : ℕ) : List (List ℕ) :=
  r4.map fun y => r4.map fun x => bm (t + 4 * x + 16 * y)

lemma dotL_eq_raw : ∀ (xs ys : List ℕ),
    dotL xs ys = (List.zipWith (· * ·) xs ys).sum
  | [], _ => rfl
  | _ :: _, [] => rfl
  | a :: as, b :: bs => by
      by_cases ha : a = 0
      · simp [dotL, ha, dotL_eq_raw as bs]
      · by_cases hb : b = 0 <;> simp [dotL, ha, hb, dotL_eq_raw as bs]

def frobT : List (List ℕ) → List (List ℕ) → ℕ
  | [], _ => 0
  | r :: rs, M => dotL r (M.map fun row => row.headD 0) + frobT rs (M.map List.tail)

lemma frobT_eq_frobL_matT (A B : List (List ℕ))
    (hA : A.length = 16) (hB : ∀ row ∈ B, row.length = 16) :
    frobT A B = frobL A (matT B) := by
  have hgen : ∀ (k : ℕ) (xs : List (List ℕ)), xs.length = k →
      ∀ (M : List (List ℕ)), (∀ row ∈ M, row.length = k) →
        frobT xs M = frobL xs ((List.range k).map fun j => M.map fun row => row.getD j 0) := by
    intro k; induction k with
    | zero => intro xs hxs _ _; cases xs with | nil => rfl | cons _ _ => cases hxs
    | succ k ih =>
        intro xs hxs M hM
        cases xs with
        | nil => cases hxs
        | cons r rs =>
            simp only [List.length_cons] at hxs
            have hhead : (M.map fun row => row.headD 0) = M.map fun row => row.getD 0 0 :=
              List.map_congr_left fun row hrow => by
                cases row with | nil => cases hM [] hrow | cons _ _ => rfl
            have htail_len : ∀ t ∈ M.map List.tail, t.length = k := by
              intro t ht; rw [List.mem_map] at ht; rcases ht with ⟨row, hrow, rfl⟩
              have := hM row hrow; simp; omega
            rw [List.range_succ_eq_map]
            simp only [frobT, List.map_cons, List.map_map, frobL, hhead,
              ih rs (by omega) (M.map List.tail) htail_len]
            congr 2
            refine List.map_congr_left fun j _ => ?_
            dsimp only [Function.comp_def]
            exact List.map_congr_left fun row hrow => by
              cases row with | nil => cases hM [] hrow | cons _ _ => rfl
  have h16 : r16 = List.range 16 := rfl
  unfold matT; rw [h16]
  exact hgen 16 A hA B hB

lemma dotL_map_r4 (f g : ℕ → ℕ) :
    dotL (r4.map f) (r4.map g) = ∑ k : Fin 4, f k.val * g k.val := by
  have h4 : List.range 4 = r4 := rfl
  rw [Fin.sum_univ_eq_sum_range (fun k => f k * g k) 4, finset_sum_range_eq_list, h4]
  simp only [r4, List.map_cons, List.map_nil, dotL_eq_raw,
    List.zipWith_cons_cons, List.zipWith_nil_right]

lemma kronMul_eq_mulT (F g0 g1 : ℕ → ℕ → ℕ) :
    kronMul (r16.map fun i => r16.map (F i))
      (r4.map fun y0 => r4.map (g0 y0)) (r4.map fun y1 => r4.map (g1 y1)) =
    mulT (r16.map fun i => r16.map (F i))
      (r16.map fun y => r16.map fun x => g0 (y % 4) (x % 4) * g1 (y / 4) (x / 4)) := by
  have hrow : ∀ f : ℕ → ℕ,
      (let cs := chunks4 (r16.map f)
       let mid := (r4.map fun y0 => r4.map (g0 y0)).map fun b0 => cs.map (dotL b0)
       (r4.map fun y1 => r4.map (g1 y1)).flatMap fun b1 => mid.map (dotL b1)) =
      (r16.map fun y => r16.map fun x => g0 (y % 4) (x % 4) * g1 (y / 4) (x / 4)).map
        (dotL (r16.map f)) := by
    intro f
    have hcs : chunks4 (r16.map f) = r4.map fun x1 => r4.map fun x0 => f (x0 + 4 * x1) := rfl
    have hmid : ((r4.map fun y0 => r4.map (g0 y0)).map fun b0 =>
        (chunks4 (r16.map f)).map (dotL b0)) =
        r4.map fun y0 => r4.map fun x1 => ∑ x0 : Fin 4, g0 y0 x0.val * f (x0.val + 4 * x1) := by
      rw [hcs]; simp only [List.map_map]
      exact List.map_congr_left fun y0 _ => List.map_congr_left fun x1 _ => dotL_map_r4 _ _
    have hfm : ∀ q : ℕ → ℕ → ℕ,
        (r4.flatMap fun y1 => r4.map fun y0 => q y0 y1) = r16.map fun y => q (y % 4) (y / 4) :=
      fun _ => rfl
    have hlhs : (let cs := chunks4 (r16.map f)
        let mid := (r4.map fun y0 => r4.map (g0 y0)).map fun b0 => cs.map (dotL b0)
        (r4.map fun y1 => r4.map (g1 y1)).flatMap fun b1 => mid.map (dotL b1)) =
        r16.map fun y => ∑ x1 : Fin 4, g1 (y / 4) x1.val *
          (∑ x0 : Fin 4, g0 (y % 4) x0.val * f (x0.val + 4 * x1.val)) := by
      dsimp only; rw [hmid, List.flatMap_map]
      have h1 : ∀ y1 : ℕ, ((r4.map fun y0 => r4.map fun x1 =>
          ∑ x0 : Fin 4, g0 y0 x0.val * f (x0.val + 4 * x1)).map (dotL (r4.map (g1 y1)))) =
          r4.map fun y0 => ∑ x1 : Fin 4, g1 y1 x1.val *
            (∑ x0 : Fin 4, g0 y0 x0.val * f (x0.val + 4 * x1.val)) := fun y1 => by
        rw [List.map_map]; exact List.map_congr_left fun y0 _ => dotL_map_r4 _ _
      simp_rw [h1]; exact hfm _
    rw [hlhs, List.map_map]
    refine List.map_congr_left fun y _ => ?_
    dsimp only [Function.comp_def]; rw [dotL_map_r16]
    let e44 : Fin 4 × Fin 4 ≃ Fin 16 :=
      { toFun := fun p => ⟨p.2.val + 4 * p.1.val, by omega⟩
        invFun := fun x => (⟨x.val / 4, by omega⟩, ⟨x.val % 4, by omega⟩)
        left_inv := fun ⟨a, b⟩ => by ext <;> (dsimp; omega)
        right_inv := fun x => by ext; dsimp; omega }
    rw [← Equiv.sum_comp e44, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x1 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x0 _ => ?_
    have he : (e44 (x1, x0)).val = x0.val + 4 * x1.val := rfl
    have hm : (x0.val + 4 * x1.val) % 4 = x0.val := by omega
    have hd : (x0.val + 4 * x1.val) / 4 = x1.val := by omega
    rw [he, hm, hd]; ring
  unfold kronMul kronFinish mulT
  rw [List.map_map, List.map_map]
  exact List.map_congr_left fun i _ => hrow (F i)

def mkFMat (rh r1 : ℕ) (wt : ℕ → ℕ) : List (List ℕ) :=
  r16.map fun a =>
    let ma := invA a
    let u0a := ku0 ma; let u1a := ku1 ma
    r16.map fun b =>
      let mb := invB b
      wt (rh + 2 * u0a + 8 * ku0 mb) * bm (r1 + 4 * u1a + 16 * ku1 mb)

def w0A (h : ℕ) : ℕ := bmi 2 h
def w2A (h : ℕ) : ℕ := bmi 0 h + 2 * bmi 1 h + 3 * bmi 2 h
def w0B (h : ℕ) : ℕ := bmi 1 h
def w2B (h : ℕ) : ℕ := bmi 1 h + 2 * bmi 2 h
def w0C (h : ℕ) : ℕ := bmi 0 h
def w2C (h : ℕ) : ℕ := bmi 2 h

def rowFast (r : ℕ) : ℕ :=
  let rh0 := ru0h r; let r1 := ru1 r
  let sh0 := rv0h r; let s1 := rv1 r
  let f0A := mkFMat rh0 r1 w0A; let f2A := mkFMat sh0 s1 w2A
  let f0B := mkFMat rh0 r1 w0B; let f2B := mkFMat sh0 s1 w2B
  let f0C := mkFMat rh0 r1 w0C; let f2C := mkFMat sh0 s1 w2C
  ([(0, 2), (1, 4), (2, 4), (3, 4), (6, 2)].map fun sm =>
    let b20 := mkB4 (ku0 sm.1); let b21 := mkB4 (ku1 sm.1)
    let b30 := mkB4 (kv0 sm.1); let b31 := mkB4 (kv1 sm.1)
    sm.2 * (frobT (kronMul f0A b30 b31) (kronMul f2A b20 b21) +
            frobT (kronMul f0B b30 b31) (kronMul f2B b20 b21) +
            frobT (kronMul f0C b30 b31) (kronMul f2C b20 b21))).sum

def cellFast (m01 m23 : ℕ) : ℕ :=
  let rh0 := ru0h m01; let r1 := ru1 m01
  let sh0 := rv0h m01; let s1 := rv1 m01
  let b20 := mkB4 (ku0 m23); let b21 := mkB4 (ku1 m23)
  let b30 := mkB4 (kv0 m23); let b31 := mkB4 (kv1 m23)
  frobT (kronMul (mkFMat rh0 r1 w0A) b30 b31) (kronMul (mkFMat sh0 s1 w2A) b20 b21) +
  frobT (kronMul (mkFMat rh0 r1 w0B) b30 b31) (kronMul (mkFMat sh0 s1 w2B) b20 b21) +
  frobT (kronMul (mkFMat rh0 r1 w0C) b30 b31) (kronMul (mkFMat sh0 s1 w2C) b20 b21)

lemma cellSum_eq_cellFast (m01 : Fin 8) (m23 : Fin 16) :
    cellSum m01 m23 = cellFast m01.val m23.val := by
  have hlen1 : ∀ f : ℕ → ℕ → ℕ, (r16.map fun i => r16.map (f i)).length = 16 :=
    fun _ => rfl
  have hmulL : ∀ A B : List (List ℕ), A.length = 16 → (mulT A B).length = 16 :=
    fun A B h => by unfold mulT; rw [List.length_map, h]
  have hmulR : ∀ A B : List (List ℕ), B.length = 16 → ∀ row ∈ mulT A B, row.length = 16 :=
    fun A B h row hr => by
      unfold mulT at hr; rw [List.mem_map] at hr
      rcases hr with ⟨_, _, rfl⟩; rw [List.length_map, h]
  unfold cellFast mkFMat mkB4
  simp only [kronMul_eq_mulT]
  rw [frobT_eq_frobL_matT _ _ (hmulL _ _ (hlen1 _)) (hmulR _ _ (hlen1 _)),
      frobT_eq_frobL_matT _ _ (hmulL _ _ (hlen1 _)) (hmulR _ _ (hlen1 _)),
      frobT_eq_frobL_matT _ _ (hmulL _ _ (hlen1 _)) (hmulR _ _ (hlen1 _)),
      trace4_eq, trace4_eq, trace4_eq,
      ← Finset.sum_add_distrib]
  simp_rw [← Finset.sum_add_distrib]
  unfold cellSum
  rw [← Equiv.sum_comp invAEquiv]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Equiv.sum_comp invBEquiv]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Equiv.sum_comp invBEquiv]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Equiv.sum_comp invAEquiv]
  refine Finset.sum_congr rfl fun bp _ => ?_
  have ha0 : kv0 (invAEquiv a).val = a.val % 4 := by fin_cases a <;> rfl
  have ha1 : kv1 (invAEquiv a).val = a.val / 4 := by fin_cases a <;> rfl
  have hb1 : kv1 (invBEquiv b).val = b.val % 4 := by fin_cases b <;> rfl
  have hb0 : kv0 (invBEquiv b).val = b.val / 4 := by fin_cases b <;> rfl
  have hc1 : kv1 (invBEquiv c).val = c.val % 4 := by fin_cases c <;> rfl
  have hc0 : kv0 (invBEquiv c).val = c.val / 4 := by fin_cases c <;> rfl
  have hp0 : kv0 (invAEquiv bp).val = bp.val % 4 := by fin_cases bp <;> rfl
  have hp1 : kv1 (invAEquiv bp).val = bp.val / 4 := by fin_cases bp <;> rfl
  have j1 : ((1 : Fin 8) : ℕ) = 1 := rfl
  have j3 : ((3 : Fin 8) : ℕ) = 3 := rfl
  have j4 : ((4 : Fin 8) : ℕ) = 4 := rfl
  have j5 : ((5 : Fin 8) : ℕ) = 5 := rfl
  have j6 : ((6 : Fin 8) : ℕ) = 6 := rfl
  have j7 : ((7 : Fin 8) : ℕ) = 7 := rfl
  have ia : ∀ x : Fin 16, (invAEquiv x).val = invA x.val := fun _ => rfl
  have ib : ∀ x : Fin 16, (invBEquiv x).val = invB x.val := fun _ => rfl
  simp only [dirWeight, reqMask, j1, j3, j4, j5, j6, j7,
    rootWt, w0A, w2A, w0B, w2B, w0C, w2C]
  rw [ha0, ha1, hb1, hb0, hc1, hc0, hp0, hp1]
  simp only [ia, ib]
  have hd2a : bm (ku0 m23.val + 4 * (a.val % 4) + 16 * (c.val % 4)) =
      bm (ku0 m23.val + 4 * (c.val % 4) + 16 * (a.val % 4)) :=
    bm_sw12 (ku0_lt _) (by omega) (by omega)
  have hd2b : bm (ku1 m23.val + 4 * (a.val / 4) + 16 * (c.val / 4)) =
      bm (ku1 m23.val + 4 * (c.val / 4) + 16 * (a.val / 4)) :=
    bm_sw12 (ku1_lt _) (by omega) (by omega)
  have hd3a : bm (kv0 m23.val + 4 * (bp.val % 4) + 16 * (b.val % 4)) =
      bm (kv0 m23.val + 4 * (b.val % 4) + 16 * (bp.val % 4)) :=
    bm_sw12 (kv0_lt _) (by omega) (by omega)
  have hd3b : bm (kv1 m23.val + 4 * (bp.val / 4) + 16 * (b.val / 4)) =
      bm (kv1 m23.val + 4 * (b.val / 4) + 16 * (bp.val / 4)) :=
    bm_sw12 (kv1_lt _) (by omega) (by omega)
  rw [hd2a, hd2b, hd3a, hd3b]
  ring

-- The 4 canonical `rowFast` orbit sums (covering all 20 `(m01, m23)` orbits), by pure kernel `rfl`!
def d4Fast : List ℕ → List ℕ → ℕ
  | [a0, a1, a2, a3], [b0, b1, b2, b3] => a0 * b0 + a1 * b1 + a2 * b2 + a3 * b3
  | _, _ => 0

lemma d4Fast_eq (a0 a1 a2 a3 b0 b1 b2 b3 : ℕ) :
    d4Fast [a0, a1, a2, a3] [b0, b1, b2, b3] = dotL [a0, a1, a2, a3] [b0, b1, b2, b3] := by
  simp only [d4Fast, dotL_eq_raw, List.zipWith_cons_cons, List.zipWith_nil_right,
    List.sum_cons, List.sum_nil, add_zero]; ring

def kRowFast (B0 B1 : List (List ℕ)) : List ℕ → List ℕ
  | [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] =>
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | [a0, a1, a2, a3, b0, b1, b2, b3, c0, c1, c2, c3, d0, d1, d2, d3] =>
      let mid := B0.map fun r =>
        [d4Fast r [a0, a1, a2, a3], d4Fast r [b0, b1, b2, b3],
         d4Fast r [c0, c1, c2, c3], d4Fast r [d0, d1, d2, d3]]
      B1.flatMap fun r1 => mid.map (d4Fast r1)
  | _ => []

def kronFast (F B0 B1 : List (List ℕ)) : List (List ℕ) := F.map (kRowFast B0 B1)

def isMat4 (B : List (List ℕ)) : Prop :=
  B.length = 4 ∧ ∀ r ∈ B, r.length = 4

lemma d4Fast_of_len4 {r : List ℕ} (hr : r.length = 4) (x0 x1 x2 x3 : ℕ) :
    d4Fast r [x0, x1, x2, x3] = dotL r [x0, x1, x2, x3] := by
  rcases r with _ | ⟨r0, _ | ⟨r1, _ | ⟨r2, _ | ⟨r3, _ | _⟩⟩⟩⟩ <;> try cases hr
  exact d4Fast_eq r0 r1 r2 r3 x0 x1 x2 x3

lemma kronFast_eq (F B0 B1 : List (List ℕ))
    (hF : ∀ row ∈ F, row.length = 16) (h0 : isMat4 B0) (h1 : isMat4 B1) :
    kronFast F B0 B1 = kronMul F B0 B1 := by
  unfold kronFast kronMul
  refine List.map_congr_left fun row hrow => ?_
  have hgen : ∀ (a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 d0 d1 d2 d3 : ℕ),
      (let mid := B0.map fun r =>
        [d4Fast r [a0, a1, a2, a3], d4Fast r [b0, b1, b2, b3],
         d4Fast r [c0, c1, c2, c3], d4Fast r [d0, d1, d2, d3]]
       B1.flatMap fun r1 => mid.map (d4Fast r1)) =
      kronFinish B1 (B0.map fun r =>
        (chunks4 [a0, a1, a2, a3, b0, b1, b2, b3, c0, c1, c2, c3, d0, d1, d2, d3]).map (dotL r)) := by
    intro a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 d0 d1 d2 d3
    have hm : (B0.map fun r =>
        [d4Fast r [a0, a1, a2, a3], d4Fast r [b0, b1, b2, b3],
         d4Fast r [c0, c1, c2, c3], d4Fast r [d0, d1, d2, d3]]) =
        B0.map fun r => [dotL r [a0, a1, a2, a3], dotL r [b0, b1, b2, b3],
          dotL r [c0, c1, c2, c3], dotL r [d0, d1, d2, d3]] :=
      List.map_congr_left fun r hr => by
        have l := h0.2 r hr
        rw [d4Fast_of_len4 l, d4Fast_of_len4 l, d4Fast_of_len4 l, d4Fast_of_len4 l]
    dsimp only [chunks4, List.map, kronFinish]
    rw [hm]
    refine List.flatMap_congr fun r1 hr1 => List.map_congr_left fun m hm' => ?_
    rw [List.mem_map] at hm'; rcases hm' with ⟨r0, _, rfl⟩
    exact d4Fast_of_len4 (h1.2 r1 hr1) _ _ _ _
  have hz : kronFinish B1 (B0.map fun r =>
      (chunks4 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).map (dotL r)) =
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
    have dz : ∀ r : List ℕ, r.length = 4 → dotL r [0, 0, 0, 0] = 0 := fun r hr => by
      rw [← d4Fast_of_len4 hr]
      rcases r with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩ <;> try cases hr
      simp [d4Fast]
    have hm0 : (B0.map fun r => [dotL r [0, 0, 0, 0], dotL r [0, 0, 0, 0],
        dotL r [0, 0, 0, 0], dotL r [0, 0, 0, 0]]) =
        [[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]] := by
      have hl := h0.1; have ha := h0.2
      rcases B0 with _ | ⟨u0, _ | ⟨u1, _ | ⟨u2, _ | ⟨u3, _ | _⟩⟩⟩⟩ <;> try cases hl
      simp only [List.map, dz u0 (ha u0 (by simp)), dz u1 (ha u1 (by simp)),
        dz u2 (ha u2 (by simp)), dz u3 (ha u3 (by simp))]
    dsimp only [chunks4, List.map, kronFinish]; rw [hm0]
    have hl1 := h1.1; have ha1 := h1.2
    rcases B1 with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | _⟩⟩⟩⟩ <;> try cases hl1
    simp only [List.flatMap_cons, List.flatMap_nil, List.map,
      dz v0 (ha1 v0 (by simp)), dz v1 (ha1 v1 (by simp)),
      dz v2 (ha1 v2 (by simp)), dz v3 (ha1 v3 (by simp))]; rfl
  have hl := hF row hrow
  rcases row with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3,
    _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _ | ⟨d0, _ | ⟨d1, _ | ⟨d2, _ | ⟨d3, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try cases hl
  by_cases hall : a0 = 0 ∧ a1 = 0 ∧ a2 = 0 ∧ a3 = 0 ∧ b0 = 0 ∧ b1 = 0 ∧ b2 = 0 ∧ b3 = 0 ∧
      c0 = 0 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0 ∧ d0 = 0 ∧ d1 = 0 ∧ d2 = 0 ∧ d3 = 0
  · rcases hall with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact hz.symm
  · have hkr : kRowFast B0 B1 [a0, a1, a2, a3, b0, b1, b2, b3, c0, c1, c2, c3, d0, d1, d2, d3] =
        (let mid := B0.map fun r =>
          [d4Fast r [a0, a1, a2, a3], d4Fast r [b0, b1, b2, b3],
           d4Fast r [c0, c1, c2, c3], d4Fast r [d0, d1, d2, d3]]
         B1.flatMap fun r1 => mid.map (d4Fast r1)) := by
      cases a0 <;> try rfl
      cases a1 <;> try rfl
      cases a2 <;> try rfl
      cases a3 <;> try rfl
      cases b0 <;> try rfl
      cases b1 <;> try rfl
      cases b2 <;> try rfl
      cases b3 <;> try rfl
      cases c0 <;> try rfl
      cases c1 <;> try rfl
      cases c2 <;> try rfl
      cases c3 <;> try rfl
      cases d0 <;> try rfl
      cases d1 <;> try rfl
      cases d2 <;> try rfl
      cases d3 <;> try rfl
      exact False.elim (hall ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    rw [hkr]; exact hgen a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 d0 d1 d2 d3

lemma mkB4_isMat4 (t : ℕ) : isMat4 (mkB4 t) :=
  ⟨rfl, fun r hr => by
    unfold mkB4 at hr; rw [List.mem_map] at hr; rcases hr with ⟨_, _, rfl⟩; rfl⟩

lemma mkFMat_rows16 (rh r1 : ℕ) (wt : ℕ → ℕ) : ∀ row ∈ mkFMat rh r1 wt, row.length = 16 :=
  fun row hr => by
    unfold mkFMat at hr; rw [List.mem_map] at hr; rcases hr with ⟨_, _, rfl⟩; rfl

def ftFast (F0 B30 B31 F2 B20 B21 : List (List ℕ)) : ℕ :=
  frobT (kronFast F0 B30 B31) (kronFast F2 B20 B21)

lemma frobT_mk_eq (rh0 r1 sh0 s1 t30 t31 t20 t21 : ℕ) (wa wb : ℕ → ℕ)
    {F0 F2 B30 B31 B20 B21 : List (List ℕ)}
    (eF0 : mkFMat rh0 r1 wa = F0) (eB30 : mkB4 t30 = B30) (eB31 : mkB4 t31 = B31)
    (eF2 : mkFMat sh0 s1 wb = F2) (eB20 : mkB4 t20 = B20) (eB21 : mkB4 t21 = B21) :
    frobT (kronMul (mkFMat rh0 r1 wa) (mkB4 t30) (mkB4 t31))
          (kronMul (mkFMat sh0 s1 wb) (mkB4 t20) (mkB4 t21)) =
    ftFast F0 B30 B31 F2 B20 B21 := by
  rw [← kronFast_eq _ _ _ (mkFMat_rows16 rh0 r1 wa) (mkB4_isMat4 t30) (mkB4_isMat4 t31),
      ← kronFast_eq _ _ _ (mkFMat_rows16 sh0 s1 wb) (mkB4_isMat4 t20) (mkB4_isMat4 t21),
      eF0, eB30, eB31, eF2, eB20, eB21]; rfl
def lB0 : List (List ℕ) :=
  [[1, 4, 4, 16],
   [4, 12, 12, 32],
   [4, 12, 12, 32],
   [16, 32, 32, 18]]
lemma eB0 : mkB4 0 = lB0 := rfl
def lB1 : List (List ℕ) :=
  [[4, 12, 12, 32],
   [12, 32, 14, 16],
   [12, 14, 32, 16],
   [32, 16, 16, 0]]
lemma eB1 : mkB4 1 = lB1 := rfl
def lB2 : List (List ℕ) :=
  [[4, 12, 12, 32],
   [12, 14, 32, 16],
   [12, 32, 14, 16],
   [32, 16, 16, 0]]
lemma eB2 : mkB4 2 = lB2 := rfl
def lB3 : List (List ℕ) :=
  [[16, 32, 32, 18],
   [32, 16, 16, 0],
   [32, 16, 16, 0],
   [18, 0, 0, 0]]
lemma eB3 : mkB4 3 = lB3 := rfl
def lF0A0 : List (List ℕ) :=
  [[108, 192, 72, 128, 72, 128, 18, 32, 192, 96, 128, 64, 128, 64, 32, 16],
   [72, 128, 18, 32, 0, 0, 0, 0, 128, 64, 32, 16, 0, 0, 0, 0],
   [192, 72, 128, 48, 128, 48, 32, 12, 72, 24, 48, 16, 48, 16, 12, 4],
   [128, 48, 32, 12, 0, 0, 0, 0, 48, 16, 12, 4, 0, 0, 0, 0],
   [192, 72, 128, 48, 128, 48, 32, 12, 72, 24, 48, 16, 48, 16, 12, 4],
   [128, 48, 32, 12, 0, 0, 0, 0, 48, 16, 12, 4, 0, 0, 0, 0],
   [96, 24, 64, 16, 64, 16, 16, 4, 24, 6, 16, 4, 16, 4, 4, 1],
   [64, 16, 16, 4, 0, 0, 0, 0, 16, 4, 4, 1, 0, 0, 0, 0],
   [72, 128, 0, 0, 18, 32, 0, 0, 128, 64, 0, 0, 32, 16, 0, 0],
   [18, 32, 0, 0, 0, 0, 0, 0, 32, 16, 0, 0, 0, 0, 0, 0],
   [128, 48, 0, 0, 32, 12, 0, 0, 48, 16, 0, 0, 12, 4, 0, 0],
   [32, 12, 0, 0, 0, 0, 0, 0, 12, 4, 0, 0, 0, 0, 0, 0],
   [128, 48, 0, 0, 32, 12, 0, 0, 48, 16, 0, 0, 12, 4, 0, 0],
   [32, 12, 0, 0, 0, 0, 0, 0, 12, 4, 0, 0, 0, 0, 0, 0],
   [64, 16, 0, 0, 16, 4, 0, 0, 16, 4, 0, 0, 4, 1, 0, 0],
   [16, 4, 0, 0, 0, 0, 0, 0, 4, 1, 0, 0, 0, 0, 0, 0]]
lemma eF0A0 : mkFMat 0 0 w0A = lF0A0 := rfl
def lF0A2 : List (List ℕ) :=
  [[756, 1344, 1008, 1792, 1008, 1792, 432, 768, 1344, 672, 1792, 896, 1792, 896, 768, 384],
   [1008, 1792, 360, 640, 288, 512, 90, 160, 1792, 896, 640, 320, 512, 256, 160, 80],
   [1344, 504, 1792, 672, 1792, 672, 768, 288, 504, 168, 672, 224, 672, 224, 288, 96],
   [1792, 672, 640, 240, 512, 192, 160, 60, 672, 224, 240, 80, 192, 64, 60, 20],
   [1344, 504, 1792, 672, 1792, 672, 768, 288, 504, 168, 672, 224, 672, 224, 288, 96],
   [1792, 672, 640, 240, 512, 192, 160, 60, 672, 224, 240, 80, 192, 64, 60, 20],
   [672, 168, 896, 224, 896, 224, 384, 96, 168, 42, 224, 56, 224, 56, 96, 24],
   [896, 224, 320, 80, 256, 64, 80, 20, 224, 56, 80, 20, 64, 16, 20, 5],
   [1008, 1792, 288, 512, 360, 640, 90, 160, 1792, 896, 512, 256, 640, 320, 160, 80],
   [432, 768, 90, 160, 90, 160, 18, 32, 768, 384, 160, 80, 160, 80, 32, 16],
   [1792, 672, 512, 192, 640, 240, 160, 60, 672, 224, 192, 64, 240, 80, 60, 20],
   [768, 288, 160, 60, 160, 60, 32, 12, 288, 96, 60, 20, 60, 20, 12, 4],
   [1792, 672, 512, 192, 640, 240, 160, 60, 672, 224, 192, 64, 240, 80, 60, 20],
   [768, 288, 160, 60, 160, 60, 32, 12, 288, 96, 60, 20, 60, 20, 12, 4],
   [896, 224, 256, 64, 320, 80, 80, 20, 224, 56, 64, 16, 80, 20, 20, 5],
   [384, 96, 80, 20, 80, 20, 16, 4, 96, 24, 20, 5, 20, 5, 4, 1]]
lemma eF0A2 : mkFMat 0 0 w2A = lF0A2 := rfl
def lF0B2 : List (List ℕ) :=
  [[432, 768, 432, 768, 432, 768, 144, 256, 768, 384, 768, 384, 768, 384, 256, 128],
   [432, 768, 144, 256, 72, 128, 18, 32, 768, 384, 256, 128, 128, 64, 32, 16],
   [768, 288, 768, 288, 768, 288, 256, 96, 288, 96, 288, 96, 288, 96, 96, 32],
   [768, 288, 256, 96, 128, 48, 32, 12, 288, 96, 96, 32, 48, 16, 12, 4],
   [768, 288, 768, 288, 768, 288, 256, 96, 288, 96, 288, 96, 288, 96, 96, 32],
   [768, 288, 256, 96, 128, 48, 32, 12, 288, 96, 96, 32, 48, 16, 12, 4],
   [384, 96, 384, 96, 384, 96, 128, 32, 96, 24, 96, 24, 96, 24, 32, 8],
   [384, 96, 128, 32, 64, 16, 16, 4, 96, 24, 32, 8, 16, 4, 4, 1],
   [432, 768, 72, 128, 144, 256, 18, 32, 768, 384, 128, 64, 256, 128, 32, 16],
   [144, 256, 18, 32, 18, 32, 0, 0, 256, 128, 32, 16, 32, 16, 0, 0],
   [768, 288, 128, 48, 256, 96, 32, 12, 288, 96, 48, 16, 96, 32, 12, 4],
   [256, 96, 32, 12, 32, 12, 0, 0, 96, 32, 12, 4, 12, 4, 0, 0],
   [768, 288, 128, 48, 256, 96, 32, 12, 288, 96, 48, 16, 96, 32, 12, 4],
   [256, 96, 32, 12, 32, 12, 0, 0, 96, 32, 12, 4, 12, 4, 0, 0],
   [384, 96, 64, 16, 128, 32, 16, 4, 96, 24, 16, 4, 32, 8, 4, 1],
   [128, 32, 16, 4, 16, 4, 0, 0, 32, 8, 4, 1, 4, 1, 0, 0]]
lemma eF0B2 : mkFMat 0 0 w2B = lF0B2 := rfl
def lF1A0 : List (List ℕ) :=
  [[0, 96, 0, 64, 0, 64, 0, 16, 96, 192, 64, 128, 64, 128, 16, 32],
   [0, 64, 0, 16, 0, 0, 0, 0, 64, 128, 16, 32, 0, 0, 0, 0],
   [96, 84, 64, 56, 64, 56, 16, 14, 192, 72, 128, 48, 128, 48, 32, 12],
   [64, 56, 16, 14, 0, 0, 0, 0, 128, 48, 32, 12, 0, 0, 0, 0],
   [96, 192, 64, 128, 64, 128, 16, 32, 84, 72, 56, 48, 56, 48, 14, 12],
   [64, 128, 16, 32, 0, 0, 0, 0, 56, 48, 14, 12, 0, 0, 0, 0],
   [192, 72, 128, 48, 128, 48, 32, 12, 72, 24, 48, 16, 48, 16, 12, 4],
   [128, 48, 32, 12, 0, 0, 0, 0, 48, 16, 12, 4, 0, 0, 0, 0],
   [0, 64, 0, 0, 0, 16, 0, 0, 64, 128, 0, 0, 16, 32, 0, 0],
   [0, 16, 0, 0, 0, 0, 0, 0, 16, 32, 0, 0, 0, 0, 0, 0],
   [64, 56, 0, 0, 16, 14, 0, 0, 128, 48, 0, 0, 32, 12, 0, 0],
   [16, 14, 0, 0, 0, 0, 0, 0, 32, 12, 0, 0, 0, 0, 0, 0],
   [64, 128, 0, 0, 16, 32, 0, 0, 56, 48, 0, 0, 14, 12, 0, 0],
   [16, 32, 0, 0, 0, 0, 0, 0, 14, 12, 0, 0, 0, 0, 0, 0],
   [128, 48, 0, 0, 32, 12, 0, 0, 48, 16, 0, 0, 12, 4, 0, 0],
   [32, 12, 0, 0, 0, 0, 0, 0, 12, 4, 0, 0, 0, 0, 0, 0]]
lemma eF1A0 : mkFMat 0 1 w0A = lF1A0 := rfl
def lF1B0 : List (List ℕ) :=
  [[0, 192, 0, 256, 0, 256, 0, 96, 192, 384, 256, 512, 256, 512, 96, 192],
   [0, 256, 0, 96, 0, 64, 0, 16, 256, 512, 96, 192, 64, 128, 16, 32],
   [192, 168, 256, 224, 256, 224, 96, 84, 384, 144, 512, 192, 512, 192, 192, 72],
   [256, 224, 96, 84, 64, 56, 16, 14, 512, 192, 192, 72, 128, 48, 32, 12],
   [192, 384, 256, 512, 256, 512, 96, 192, 168, 144, 224, 192, 224, 192, 84, 72],
   [256, 512, 96, 192, 64, 128, 16, 32, 224, 192, 84, 72, 56, 48, 14, 12],
   [384, 144, 512, 192, 512, 192, 192, 72, 144, 48, 192, 64, 192, 64, 72, 24],
   [512, 192, 192, 72, 128, 48, 32, 12, 192, 64, 72, 24, 48, 16, 12, 4],
   [0, 256, 0, 64, 0, 96, 0, 16, 256, 512, 64, 128, 96, 192, 16, 32],
   [0, 96, 0, 16, 0, 16, 0, 0, 96, 192, 16, 32, 16, 32, 0, 0],
   [256, 224, 64, 56, 96, 84, 16, 14, 512, 192, 128, 48, 192, 72, 32, 12],
   [96, 84, 16, 14, 16, 14, 0, 0, 192, 72, 32, 12, 32, 12, 0, 0],
   [256, 512, 64, 128, 96, 192, 16, 32, 224, 192, 56, 48, 84, 72, 14, 12],
   [96, 192, 16, 32, 16, 32, 0, 0, 84, 72, 14, 12, 14, 12, 0, 0],
   [512, 192, 128, 48, 192, 72, 32, 12, 192, 64, 48, 16, 72, 24, 12, 4],
   [192, 72, 32, 12, 32, 12, 0, 0, 72, 24, 12, 4, 12, 4, 0, 0]]
lemma eF1B0 : mkFMat 0 1 w0B = lF1B0 := rfl
def lF1C0 : List (List ℕ) :=
  [[0, 0, 0, 192, 0, 192, 0, 144, 0, 0, 192, 384, 192, 384, 144, 288],
   [0, 192, 0, 80, 0, 128, 0, 48, 192, 384, 80, 160, 128, 256, 48, 96],
   [0, 0, 192, 168, 192, 168, 144, 126, 0, 0, 384, 144, 384, 144, 288, 108],
   [192, 168, 80, 70, 128, 112, 48, 42, 384, 144, 160, 60, 256, 96, 96, 36],
   [0, 0, 192, 384, 192, 384, 144, 288, 0, 0, 168, 144, 168, 144, 126, 108],
   [192, 384, 80, 160, 128, 256, 48, 96, 168, 144, 70, 60, 112, 96, 42, 36],
   [0, 0, 384, 144, 384, 144, 288, 108, 0, 0, 144, 48, 144, 48, 108, 36],
   [384, 144, 160, 60, 256, 96, 96, 36, 144, 48, 60, 20, 96, 32, 36, 12],
   [0, 192, 0, 128, 0, 80, 0, 48, 192, 384, 128, 256, 80, 160, 48, 96],
   [0, 144, 0, 48, 0, 48, 0, 16, 144, 288, 48, 96, 48, 96, 16, 32],
   [192, 168, 128, 112, 80, 70, 48, 42, 384, 144, 256, 96, 160, 60, 96, 36],
   [144, 126, 48, 42, 48, 42, 16, 14, 288, 108, 96, 36, 96, 36, 32, 12],
   [192, 384, 128, 256, 80, 160, 48, 96, 168, 144, 112, 96, 70, 60, 42, 36],
   [144, 288, 48, 96, 48, 96, 16, 32, 126, 108, 42, 36, 42, 36, 14, 12],
   [384, 144, 256, 96, 160, 60, 96, 36, 144, 48, 96, 32, 60, 20, 36, 12],
   [288, 108, 96, 36, 96, 36, 32, 12, 108, 36, 36, 12, 36, 12, 12, 4]]
lemma eF1C0 : mkFMat 0 1 w0C = lF1C0 := rfl
def lF2A0 : List (List ℕ) :=
  [[0, 96, 0, 64, 0, 64, 0, 16, 96, 192, 64, 128, 64, 128, 16, 32],
   [0, 64, 0, 16, 0, 0, 0, 0, 64, 128, 16, 32, 0, 0, 0, 0],
   [96, 192, 64, 128, 64, 128, 16, 32, 84, 72, 56, 48, 56, 48, 14, 12],
   [64, 128, 16, 32, 0, 0, 0, 0, 56, 48, 14, 12, 0, 0, 0, 0],
   [96, 84, 64, 56, 64, 56, 16, 14, 192, 72, 128, 48, 128, 48, 32, 12],
   [64, 56, 16, 14, 0, 0, 0, 0, 128, 48, 32, 12, 0, 0, 0, 0],
   [192, 72, 128, 48, 128, 48, 32, 12, 72, 24, 48, 16, 48, 16, 12, 4],
   [128, 48, 32, 12, 0, 0, 0, 0, 48, 16, 12, 4, 0, 0, 0, 0],
   [0, 64, 0, 0, 0, 16, 0, 0, 64, 128, 0, 0, 16, 32, 0, 0],
   [0, 16, 0, 0, 0, 0, 0, 0, 16, 32, 0, 0, 0, 0, 0, 0],
   [64, 128, 0, 0, 16, 32, 0, 0, 56, 48, 0, 0, 14, 12, 0, 0],
   [16, 32, 0, 0, 0, 0, 0, 0, 14, 12, 0, 0, 0, 0, 0, 0],
   [64, 56, 0, 0, 16, 14, 0, 0, 128, 48, 0, 0, 32, 12, 0, 0],
   [16, 14, 0, 0, 0, 0, 0, 0, 32, 12, 0, 0, 0, 0, 0, 0],
   [128, 48, 0, 0, 32, 12, 0, 0, 48, 16, 0, 0, 12, 4, 0, 0],
   [32, 12, 0, 0, 0, 0, 0, 0, 12, 4, 0, 0, 0, 0, 0, 0]]
lemma eF2A0 : mkFMat 0 2 w0A = lF2A0 := rfl
def lF2A2 : List (List ℕ) :=
  [[0, 672, 0, 896, 0, 896, 0, 384, 672, 1344, 896, 1792, 896, 1792, 384, 768],
   [0, 896, 0, 320, 0, 256, 0, 80, 896, 1792, 320, 640, 256, 512, 80, 160],
   [672, 1344, 896, 1792, 896, 1792, 384, 768, 588, 504, 784, 672, 784, 672, 336, 288],
   [896, 1792, 320, 640, 256, 512, 80, 160, 784, 672, 280, 240, 224, 192, 70, 60],
   [672, 588, 896, 784, 896, 784, 384, 336, 1344, 504, 1792, 672, 1792, 672, 768, 288],
   [896, 784, 320, 280, 256, 224, 80, 70, 1792, 672, 640, 240, 512, 192, 160, 60],
   [1344, 504, 1792, 672, 1792, 672, 768, 288, 504, 168, 672, 224, 672, 224, 288, 96],
   [1792, 672, 640, 240, 512, 192, 160, 60, 672, 224, 240, 80, 192, 64, 60, 20],
   [0, 896, 0, 256, 0, 320, 0, 80, 896, 1792, 256, 512, 320, 640, 80, 160],
   [0, 384, 0, 80, 0, 80, 0, 16, 384, 768, 80, 160, 80, 160, 16, 32],
   [896, 1792, 256, 512, 320, 640, 80, 160, 784, 672, 224, 192, 280, 240, 70, 60],
   [384, 768, 80, 160, 80, 160, 16, 32, 336, 288, 70, 60, 70, 60, 14, 12],
   [896, 784, 256, 224, 320, 280, 80, 70, 1792, 672, 512, 192, 640, 240, 160, 60],
   [384, 336, 80, 70, 80, 70, 16, 14, 768, 288, 160, 60, 160, 60, 32, 12],
   [1792, 672, 512, 192, 640, 240, 160, 60, 672, 224, 192, 64, 240, 80, 60, 20],
   [768, 288, 160, 60, 160, 60, 32, 12, 288, 96, 60, 20, 60, 20, 12, 4]]
lemma eF2A2 : mkFMat 0 2 w2A = lF2A2 := rfl
def lF2B2 : List (List ℕ) :=
  [[0, 384, 0, 384, 0, 384, 0, 128, 384, 768, 384, 768, 384, 768, 128, 256],
   [0, 384, 0, 128, 0, 64, 0, 16, 384, 768, 128, 256, 64, 128, 16, 32],
   [384, 768, 384, 768, 384, 768, 128, 256, 336, 288, 336, 288, 336, 288, 112, 96],
   [384, 768, 128, 256, 64, 128, 16, 32, 336, 288, 112, 96, 56, 48, 14, 12],
   [384, 336, 384, 336, 384, 336, 128, 112, 768, 288, 768, 288, 768, 288, 256, 96],
   [384, 336, 128, 112, 64, 56, 16, 14, 768, 288, 256, 96, 128, 48, 32, 12],
   [768, 288, 768, 288, 768, 288, 256, 96, 288, 96, 288, 96, 288, 96, 96, 32],
   [768, 288, 256, 96, 128, 48, 32, 12, 288, 96, 96, 32, 48, 16, 12, 4],
   [0, 384, 0, 64, 0, 128, 0, 16, 384, 768, 64, 128, 128, 256, 16, 32],
   [0, 128, 0, 16, 0, 16, 0, 0, 128, 256, 16, 32, 16, 32, 0, 0],
   [384, 768, 64, 128, 128, 256, 16, 32, 336, 288, 56, 48, 112, 96, 14, 12],
   [128, 256, 16, 32, 16, 32, 0, 0, 112, 96, 14, 12, 14, 12, 0, 0],
   [384, 336, 64, 56, 128, 112, 16, 14, 768, 288, 128, 48, 256, 96, 32, 12],
   [128, 112, 16, 14, 16, 14, 0, 0, 256, 96, 32, 12, 32, 12, 0, 0],
   [768, 288, 128, 48, 256, 96, 32, 12, 288, 96, 48, 16, 96, 32, 12, 4],
   [256, 96, 32, 12, 32, 12, 0, 0, 96, 32, 12, 4, 12, 4, 0, 0]]
lemma eF2B2 : mkFMat 0 2 w2B = lF2B2 := rfl
def lF3A0 : List (List ℕ) :=
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 108, 0, 72, 0, 72, 0, 18],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 72, 0, 18, 0, 0, 0, 0],
   [0, 96, 0, 64, 0, 64, 0, 16, 96, 192, 64, 128, 64, 128, 16, 32],
   [0, 64, 0, 16, 0, 0, 0, 0, 64, 128, 16, 32, 0, 0, 0, 0],
   [0, 96, 0, 64, 0, 64, 0, 16, 96, 192, 64, 128, 64, 128, 16, 32],
   [0, 64, 0, 16, 0, 0, 0, 0, 64, 128, 16, 32, 0, 0, 0, 0],
   [108, 192, 72, 128, 72, 128, 18, 32, 192, 96, 128, 64, 128, 64, 32, 16],
   [72, 128, 18, 32, 0, 0, 0, 0, 128, 64, 32, 16, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 72, 0, 0, 0, 18, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0],
   [0, 64, 0, 0, 0, 16, 0, 0, 64, 128, 0, 0, 16, 32, 0, 0],
   [0, 16, 0, 0, 0, 0, 0, 0, 16, 32, 0, 0, 0, 0, 0, 0],
   [0, 64, 0, 0, 0, 16, 0, 0, 64, 128, 0, 0, 16, 32, 0, 0],
   [0, 16, 0, 0, 0, 0, 0, 0, 16, 32, 0, 0, 0, 0, 0, 0],
   [72, 128, 0, 0, 18, 32, 0, 0, 128, 64, 0, 0, 32, 16, 0, 0],
   [18, 32, 0, 0, 0, 0, 0, 0, 32, 16, 0, 0, 0, 0, 0, 0]]
lemma eF3A0 : mkFMat 0 3 w0A = lF3A0 := rfl
def lF3B0 : List (List ℕ) :=
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 216, 0, 288, 0, 288, 0, 108],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 288, 0, 108, 0, 72, 0, 18],
   [0, 192, 0, 256, 0, 256, 0, 96, 192, 384, 256, 512, 256, 512, 96, 192],
   [0, 256, 0, 96, 0, 64, 0, 16, 256, 512, 96, 192, 64, 128, 16, 32],
   [0, 192, 0, 256, 0, 256, 0, 96, 192, 384, 256, 512, 256, 512, 96, 192],
   [0, 256, 0, 96, 0, 64, 0, 16, 256, 512, 96, 192, 64, 128, 16, 32],
   [216, 384, 288, 512, 288, 512, 108, 192, 384, 192, 512, 256, 512, 256, 192, 96],
   [288, 512, 108, 192, 72, 128, 18, 32, 512, 256, 192, 96, 128, 64, 32, 16],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 288, 0, 72, 0, 108, 0, 18],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 108, 0, 18, 0, 18, 0, 0],
   [0, 256, 0, 64, 0, 96, 0, 16, 256, 512, 64, 128, 96, 192, 16, 32],
   [0, 96, 0, 16, 0, 16, 0, 0, 96, 192, 16, 32, 16, 32, 0, 0],
   [0, 256, 0, 64, 0, 96, 0, 16, 256, 512, 64, 128, 96, 192, 16, 32],
   [0, 96, 0, 16, 0, 16, 0, 0, 96, 192, 16, 32, 16, 32, 0, 0],
   [288, 512, 72, 128, 108, 192, 18, 32, 512, 256, 128, 64, 192, 96, 32, 16],
   [108, 192, 18, 32, 18, 32, 0, 0, 192, 96, 32, 16, 32, 16, 0, 0]]
lemma eF3B0 : mkFMat 0 3 w0B = lF3B0 := rfl
def lF3C0 : List (List ℕ) :=
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 216, 0, 216, 0, 162],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 216, 0, 90, 0, 144, 0, 54],
   [0, 0, 0, 192, 0, 192, 0, 144, 0, 0, 192, 384, 192, 384, 144, 288],
   [0, 192, 0, 80, 0, 128, 0, 48, 192, 384, 80, 160, 128, 256, 48, 96],
   [0, 0, 0, 192, 0, 192, 0, 144, 0, 0, 192, 384, 192, 384, 144, 288],
   [0, 192, 0, 80, 0, 128, 0, 48, 192, 384, 80, 160, 128, 256, 48, 96],
   [0, 0, 216, 384, 216, 384, 162, 288, 0, 0, 384, 192, 384, 192, 288, 144],
   [216, 384, 90, 160, 144, 256, 54, 96, 384, 192, 160, 80, 256, 128, 96, 48],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 216, 0, 144, 0, 90, 0, 54],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 162, 0, 54, 0, 54, 0, 18],
   [0, 192, 0, 128, 0, 80, 0, 48, 192, 384, 128, 256, 80, 160, 48, 96],
   [0, 144, 0, 48, 0, 48, 0, 16, 144, 288, 48, 96, 48, 96, 16, 32],
   [0, 192, 0, 128, 0, 80, 0, 48, 192, 384, 128, 256, 80, 160, 48, 96],
   [0, 144, 0, 48, 0, 48, 0, 16, 144, 288, 48, 96, 48, 96, 16, 32],
   [216, 384, 144, 256, 90, 160, 54, 96, 384, 192, 256, 128, 160, 80, 96, 48],
   [162, 288, 54, 96, 54, 96, 18, 32, 288, 144, 96, 48, 96, 48, 32, 16]]
lemma eF3C0 : mkFMat 0 3 w0C = lF3C0 := rfl
def lF4A0 : List (List ℕ) :=
  [[0, 0, 72, 128, 72, 128, 72, 128, 0, 0, 128, 64, 128, 64, 128, 64],
   [72, 128, 72, 128, 0, 0, 0, 0, 128, 64, 128, 64, 0, 0, 0, 0],
   [0, 0, 128, 48, 128, 48, 128, 48, 0, 0, 48, 16, 48, 16, 48, 16],
   [128, 48, 128, 48, 0, 0, 0, 0, 48, 16, 48, 16, 0, 0, 0, 0],
   [0, 0, 128, 48, 128, 48, 128, 48, 0, 0, 48, 16, 48, 16, 48, 16],
   [128, 48, 128, 48, 0, 0, 0, 0, 48, 16, 48, 16, 0, 0, 0, 0],
   [0, 0, 64, 16, 64, 16, 64, 16, 0, 0, 16, 4, 16, 4, 16, 4],
   [64, 16, 64, 16, 0, 0, 0, 0, 16, 4, 16, 4, 0, 0, 0, 0],
   [72, 128, 0, 0, 72, 128, 0, 0, 128, 64, 0, 0, 128, 64, 0, 0],
   [72, 128, 0, 0, 0, 0, 0, 0, 128, 64, 0, 0, 0, 0, 0, 0],
   [128, 48, 0, 0, 128, 48, 0, 0, 48, 16, 0, 0, 48, 16, 0, 0],
   [128, 48, 0, 0, 0, 0, 0, 0, 48, 16, 0, 0, 0, 0, 0, 0],
   [128, 48, 0, 0, 128, 48, 0, 0, 48, 16, 0, 0, 48, 16, 0, 0],
   [128, 48, 0, 0, 0, 0, 0, 0, 48, 16, 0, 0, 0, 0, 0, 0],
   [64, 16, 0, 0, 64, 16, 0, 0, 16, 4, 0, 0, 16, 4, 0, 0],
   [64, 16, 0, 0, 0, 0, 0, 0, 16, 4, 0, 0, 0, 0, 0, 0]]
lemma eF4A0 : mkFMat 1 0 w0A = lF4A0 := rfl
def lF4A2 : List (List ℕ) :=
  [[0, 0, 648, 1152, 648, 1152, 1008, 1792, 0, 0, 1152, 576, 1152, 576, 1792, 896],
   [648, 1152, 1008, 1792, 396, 704, 288, 512, 1152, 576, 1792, 896, 704, 352, 512, 256],
   [0, 0, 1152, 432, 1152, 432, 1792, 672, 0, 0, 432, 144, 432, 144, 672, 224],
   [1152, 432, 1792, 672, 704, 264, 512, 192, 432, 144, 672, 224, 264, 88, 192, 64],
   [0, 0, 1152, 432, 1152, 432, 1792, 672, 0, 0, 432, 144, 432, 144, 672, 224],
   [1152, 432, 1792, 672, 704, 264, 512, 192, 432, 144, 672, 224, 264, 88, 192, 64],
   [0, 0, 576, 144, 576, 144, 896, 224, 0, 0, 144, 36, 144, 36, 224, 56],
   [576, 144, 896, 224, 352, 88, 256, 64, 144, 36, 224, 56, 88, 22, 64, 16],
   [648, 1152, 396, 704, 1008, 1792, 288, 512, 1152, 576, 704, 352, 1792, 896, 512, 256],
   [1008, 1792, 288, 512, 288, 512, 72, 128, 1792, 896, 512, 256, 512, 256, 128, 64],
   [1152, 432, 704, 264, 1792, 672, 512, 192, 432, 144, 264, 88, 672, 224, 192, 64],
   [1792, 672, 512, 192, 512, 192, 128, 48, 672, 224, 192, 64, 192, 64, 48, 16],
   [1152, 432, 704, 264, 1792, 672, 512, 192, 432, 144, 264, 88, 672, 224, 192, 64],
   [1792, 672, 512, 192, 512, 192, 128, 48, 672, 224, 192, 64, 192, 64, 48, 16],
   [576, 144, 352, 88, 896, 224, 256, 64, 144, 36, 88, 22, 224, 56, 64, 16],
   [896, 224, 256, 64, 256, 64, 64, 16, 224, 56, 64, 16, 64, 16, 16, 4]]
lemma eF4A2 : mkFMat 1 0 w2A = lF4A2 := rfl
def lF4B2 : List (List ℕ) :=
  [[0, 0, 360, 640, 360, 640, 432, 768, 0, 0, 640, 320, 640, 320, 768, 384],
   [360, 640, 432, 768, 144, 256, 72, 128, 640, 320, 768, 384, 256, 128, 128, 64],
   [0, 0, 640, 240, 640, 240, 768, 288, 0, 0, 240, 80, 240, 80, 288, 96],
   [640, 240, 768, 288, 256, 96, 128, 48, 240, 80, 288, 96, 96, 32, 48, 16],
   [0, 0, 640, 240, 640, 240, 768, 288, 0, 0, 240, 80, 240, 80, 288, 96],
   [640, 240, 768, 288, 256, 96, 128, 48, 240, 80, 288, 96, 96, 32, 48, 16],
   [0, 0, 320, 80, 320, 80, 384, 96, 0, 0, 80, 20, 80, 20, 96, 24],
   [320, 80, 384, 96, 128, 32, 64, 16, 80, 20, 96, 24, 32, 8, 16, 4],
   [360, 640, 144, 256, 432, 768, 72, 128, 640, 320, 256, 128, 768, 384, 128, 64],
   [432, 768, 72, 128, 72, 128, 0, 0, 768, 384, 128, 64, 128, 64, 0, 0],
   [640, 240, 256, 96, 768, 288, 128, 48, 240, 80, 96, 32, 288, 96, 48, 16],
   [768, 288, 128, 48, 128, 48, 0, 0, 288, 96, 48, 16, 48, 16, 0, 0],
   [640, 240, 256, 96, 768, 288, 128, 48, 240, 80, 96, 32, 288, 96, 48, 16],
   [768, 288, 128, 48, 128, 48, 0, 0, 288, 96, 48, 16, 48, 16, 0, 0],
   [320, 80, 128, 32, 384, 96, 64, 16, 80, 20, 32, 8, 96, 24, 16, 4],
   [384, 96, 64, 16, 64, 16, 0, 0, 96, 24, 16, 4, 16, 4, 0, 0]]
lemma eF4B2 : mkFMat 1 0 w2B = lF4B2 := rfl
def lF5A0 : List (List ℕ) :=
  [[0, 0, 0, 64, 0, 64, 0, 64, 0, 0, 64, 128, 64, 128, 64, 128],
   [0, 64, 0, 64, 0, 0, 0, 0, 64, 128, 64, 128, 0, 0, 0, 0],
   [0, 0, 64, 56, 64, 56, 64, 56, 0, 0, 128, 48, 128, 48, 128, 48],
   [64, 56, 64, 56, 0, 0, 0, 0, 128, 48, 128, 48, 0, 0, 0, 0],
   [0, 0, 64, 128, 64, 128, 64, 128, 0, 0, 56, 48, 56, 48, 56, 48],
   [64, 128, 64, 128, 0, 0, 0, 0, 56, 48, 56, 48, 0, 0, 0, 0],
   [0, 0, 128, 48, 128, 48, 128, 48, 0, 0, 48, 16, 48, 16, 48, 16],
   [128, 48, 128, 48, 0, 0, 0, 0, 48, 16, 48, 16, 0, 0, 0, 0],
   [0, 64, 0, 0, 0, 64, 0, 0, 64, 128, 0, 0, 64, 128, 0, 0],
   [0, 64, 0, 0, 0, 0, 0, 0, 64, 128, 0, 0, 0, 0, 0, 0],
   [64, 56, 0, 0, 64, 56, 0, 0, 128, 48, 0, 0, 128, 48, 0, 0],
   [64, 56, 0, 0, 0, 0, 0, 0, 128, 48, 0, 0, 0, 0, 0, 0],
   [64, 128, 0, 0, 64, 128, 0, 0, 56, 48, 0, 0, 56, 48, 0, 0],
   [64, 128, 0, 0, 0, 0, 0, 0, 56, 48, 0, 0, 0, 0, 0, 0],
   [128, 48, 0, 0, 128, 48, 0, 0, 48, 16, 0, 0, 48, 16, 0, 0],
   [128, 48, 0, 0, 0, 0, 0, 0, 48, 16, 0, 0, 0, 0, 0, 0]]
lemma eF5A0 : mkFMat 1 1 w0A = lF5A0 := rfl
def lF5B0 : List (List ℕ) :=
  [[0, 0, 0, 192, 0, 192, 0, 256, 0, 0, 192, 384, 192, 384, 256, 512],
   [0, 192, 0, 256, 0, 128, 0, 64, 192, 384, 256, 512, 128, 256, 64, 128],
   [0, 0, 192, 168, 192, 168, 256, 224, 0, 0, 384, 144, 384, 144, 512, 192],
   [192, 168, 256, 224, 128, 112, 64, 56, 384, 144, 512, 192, 256, 96, 128, 48],
   [0, 0, 192, 384, 192, 384, 256, 512, 0, 0, 168, 144, 168, 144, 224, 192],
   [192, 384, 256, 512, 128, 256, 64, 128, 168, 144, 224, 192, 112, 96, 56, 48],
   [0, 0, 384, 144, 384, 144, 512, 192, 0, 0, 144, 48, 144, 48, 192, 64],
   [384, 144, 512, 192, 256, 96, 128, 48, 144, 48, 192, 64, 96, 32, 48, 16],
   [0, 192, 0, 128, 0, 256, 0, 64, 192, 384, 128, 256, 256, 512, 64, 128],
   [0, 256, 0, 64, 0, 64, 0, 0, 256, 512, 64, 128, 64, 128, 0, 0],
   [192, 168, 128, 112, 256, 224, 64, 56, 384, 144, 256, 96, 512, 192, 128, 48],
   [256, 224, 64, 56, 64, 56, 0, 0, 512, 192, 128, 48, 128, 48, 0, 0],
   [192, 384, 128, 256, 256, 512, 64, 128, 168, 144, 112, 96, 224, 192, 56, 48],
   [256, 512, 64, 128, 64, 128, 0, 0, 224, 192, 56, 48, 56, 48, 0, 0],
   [384, 144, 256, 96, 512, 192, 128, 48, 144, 48, 96, 32, 192, 64, 48, 16],
   [512, 192, 128, 48, 128, 48, 0, 0, 192, 64, 48, 16, 48, 16, 0, 0]]
lemma eF5B0 : mkFMat 1 1 w0B = lF5B0 := rfl
def lF5C0 : List (List ℕ) :=
  [[0, 0, 0, 0, 0, 0, 0, 192, 0, 0, 0, 0, 0, 0, 192, 384],
   [0, 0, 0, 192, 0, 96, 0, 128, 0, 0, 192, 384, 96, 192, 128, 256],
   [0, 0, 0, 0, 0, 0, 192, 168, 0, 0, 0, 0, 0, 0, 384, 144],
   [0, 0, 192, 168, 96, 84, 128, 112, 0, 0, 384, 144, 192, 72, 256, 96],
   [0, 0, 0, 0, 0, 0, 192, 384, 0, 0, 0, 0, 0, 0, 168, 144],
   [0, 0, 192, 384, 96, 192, 128, 256, 0, 0, 168, 144, 84, 72, 112, 96],
   [0, 0, 0, 0, 0, 0, 384, 144, 0, 0, 0, 0, 0, 0, 144, 48],
   [0, 0, 384, 144, 192, 72, 256, 96, 0, 0, 144, 48, 72, 24, 96, 32],
   [0, 0, 0, 96, 0, 192, 0, 128, 0, 0, 96, 192, 192, 384, 128, 256],
   [0, 192, 0, 128, 0, 128, 0, 64, 192, 384, 128, 256, 128, 256, 64, 128],
   [0, 0, 96, 84, 192, 168, 128, 112, 0, 0, 192, 72, 384, 144, 256, 96],
   [192, 168, 128, 112, 128, 112, 64, 56, 384, 144, 256, 96, 256, 96, 128, 48],
   [0, 0, 96, 192, 192, 384, 128, 256, 0, 0, 84, 72, 168, 144, 112, 96],
   [192, 384, 128, 256, 128, 256, 64, 128, 168, 144, 112, 96, 112, 96, 56, 48],
   [0, 0, 192, 72, 384, 144, 256, 96, 0, 0, 72, 24, 144, 48, 96, 32],
   [384, 144, 256, 96, 256, 96, 128, 48, 144, 48, 96, 32, 96, 32, 48, 16]]
lemma eF5C0 : mkFMat 1 1 w0C = lF5C0 := rfl
def lF6A0 : List (List ℕ) :=
  [[0, 0, 0, 64, 0, 64, 0, 64, 0, 0, 64, 128, 64, 128, 64, 128],
   [0, 64, 0, 64, 0, 0, 0, 0, 64, 128, 64, 128, 0, 0, 0, 0],
   [0, 0, 64, 128, 64, 128, 64, 128, 0, 0, 56, 48, 56, 48, 56, 48],
   [64, 128, 64, 128, 0, 0, 0, 0, 56, 48, 56, 48, 0, 0, 0, 0],
   [0, 0, 64, 56, 64, 56, 64, 56, 0, 0, 128, 48, 128, 48, 128, 48],
   [64, 56, 64, 56, 0, 0, 0, 0, 128, 48, 128, 48, 0, 0, 0, 0],
   [0, 0, 128, 48, 128, 48, 128, 48, 0, 0, 48, 16, 48, 16, 48, 16],
   [128, 48, 128, 48, 0, 0, 0, 0, 48, 16, 48, 16, 0, 0, 0, 0],
   [0, 64, 0, 0, 0, 64, 0, 0, 64, 128, 0, 0, 64, 128, 0, 0],
   [0, 64, 0, 0, 0, 0, 0, 0, 64, 128, 0, 0, 0, 0, 0, 0],
   [64, 128, 0, 0, 64, 128, 0, 0, 56, 48, 0, 0, 56, 48, 0, 0],
   [64, 128, 0, 0, 0, 0, 0, 0, 56, 48, 0, 0, 0, 0, 0, 0],
   [64, 56, 0, 0, 64, 56, 0, 0, 128, 48, 0, 0, 128, 48, 0, 0],
   [64, 56, 0, 0, 0, 0, 0, 0, 128, 48, 0, 0, 0, 0, 0, 0],
   [128, 48, 0, 0, 128, 48, 0, 0, 48, 16, 0, 0, 48, 16, 0, 0],
   [128, 48, 0, 0, 0, 0, 0, 0, 48, 16, 0, 0, 0, 0, 0, 0]]
lemma eF6A0 : mkFMat 1 2 w0A = lF6A0 := rfl
def lF6A2 : List (List ℕ) :=
  [[0, 0, 0, 576, 0, 576, 0, 896, 0, 0, 576, 1152, 576, 1152, 896, 1792],
   [0, 576, 0, 896, 0, 352, 0, 256, 576, 1152, 896, 1792, 352, 704, 256, 512],
   [0, 0, 576, 1152, 576, 1152, 896, 1792, 0, 0, 504, 432, 504, 432, 784, 672],
   [576, 1152, 896, 1792, 352, 704, 256, 512, 504, 432, 784, 672, 308, 264, 224, 192],
   [0, 0, 576, 504, 576, 504, 896, 784, 0, 0, 1152, 432, 1152, 432, 1792, 672],
   [576, 504, 896, 784, 352, 308, 256, 224, 1152, 432, 1792, 672, 704, 264, 512, 192],
   [0, 0, 1152, 432, 1152, 432, 1792, 672, 0, 0, 432, 144, 432, 144, 672, 224],
   [1152, 432, 1792, 672, 704, 264, 512, 192, 432, 144, 672, 224, 264, 88, 192, 64],
   [0, 576, 0, 352, 0, 896, 0, 256, 576, 1152, 352, 704, 896, 1792, 256, 512],
   [0, 896, 0, 256, 0, 256, 0, 64, 896, 1792, 256, 512, 256, 512, 64, 128],
   [576, 1152, 352, 704, 896, 1792, 256, 512, 504, 432, 308, 264, 784, 672, 224, 192],
   [896, 1792, 256, 512, 256, 512, 64, 128, 784, 672, 224, 192, 224, 192, 56, 48],
   [576, 504, 352, 308, 896, 784, 256, 224, 1152, 432, 704, 264, 1792, 672, 512, 192],
   [896, 784, 256, 224, 256, 224, 64, 56, 1792, 672, 512, 192, 512, 192, 128, 48],
   [1152, 432, 704, 264, 1792, 672, 512, 192, 432, 144, 264, 88, 672, 224, 192, 64],
   [1792, 672, 512, 192, 512, 192, 128, 48, 672, 224, 192, 64, 192, 64, 48, 16]]
lemma eF6A2 : mkFMat 1 2 w2A = lF6A2 := rfl
def lF6B2 : List (List ℕ) :=
  [[0, 0, 0, 320, 0, 320, 0, 384, 0, 0, 320, 640, 320, 640, 384, 768],
   [0, 320, 0, 384, 0, 128, 0, 64, 320, 640, 384, 768, 128, 256, 64, 128],
   [0, 0, 320, 640, 320, 640, 384, 768, 0, 0, 280, 240, 280, 240, 336, 288],
   [320, 640, 384, 768, 128, 256, 64, 128, 280, 240, 336, 288, 112, 96, 56, 48],
   [0, 0, 320, 280, 320, 280, 384, 336, 0, 0, 640, 240, 640, 240, 768, 288],
   [320, 280, 384, 336, 128, 112, 64, 56, 640, 240, 768, 288, 256, 96, 128, 48],
   [0, 0, 640, 240, 640, 240, 768, 288, 0, 0, 240, 80, 240, 80, 288, 96],
   [640, 240, 768, 288, 256, 96, 128, 48, 240, 80, 288, 96, 96, 32, 48, 16],
   [0, 320, 0, 128, 0, 384, 0, 64, 320, 640, 128, 256, 384, 768, 64, 128],
   [0, 384, 0, 64, 0, 64, 0, 0, 384, 768, 64, 128, 64, 128, 0, 0],
   [320, 640, 128, 256, 384, 768, 64, 128, 280, 240, 112, 96, 336, 288, 56, 48],
   [384, 768, 64, 128, 64, 128, 0, 0, 336, 288, 56, 48, 56, 48, 0, 0],
   [320, 280, 128, 112, 384, 336, 64, 56, 640, 240, 256, 96, 768, 288, 128, 48],
   [384, 336, 64, 56, 64, 56, 0, 0, 768, 288, 128, 48, 128, 48, 0, 0],
   [640, 240, 256, 96, 768, 288, 128, 48, 240, 80, 96, 32, 288, 96, 48, 16],
   [768, 288, 128, 48, 128, 48, 0, 0, 288, 96, 48, 16, 48, 16, 0, 0]]
lemma eF6B2 : mkFMat 1 2 w2B = lF6B2 := rfl
def lF7A0 : List (List ℕ) :=
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 72, 0, 72, 0, 72],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 72, 0, 72, 0, 0, 0, 0],
   [0, 0, 0, 64, 0, 64, 0, 64, 0, 0, 64, 128, 64, 128, 64, 128],
   [0, 64, 0, 64, 0, 0, 0, 0, 64, 128, 64, 128, 0, 0, 0, 0],
   [0, 0, 0, 64, 0, 64, 0, 64, 0, 0, 64, 128, 64, 128, 64, 128],
   [0, 64, 0, 64, 0, 0, 0, 0, 64, 128, 64, 128, 0, 0, 0, 0],
   [0, 0, 72, 128, 72, 128, 72, 128, 0, 0, 128, 64, 128, 64, 128, 64],
   [72, 128, 72, 128, 0, 0, 0, 0, 128, 64, 128, 64, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 72, 0, 0, 0, 72, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 72, 0, 0, 0, 0, 0, 0],
   [0, 64, 0, 0, 0, 64, 0, 0, 64, 128, 0, 0, 64, 128, 0, 0],
   [0, 64, 0, 0, 0, 0, 0, 0, 64, 128, 0, 0, 0, 0, 0, 0],
   [0, 64, 0, 0, 0, 64, 0, 0, 64, 128, 0, 0, 64, 128, 0, 0],
   [0, 64, 0, 0, 0, 0, 0, 0, 64, 128, 0, 0, 0, 0, 0, 0],
   [72, 128, 0, 0, 72, 128, 0, 0, 128, 64, 0, 0, 128, 64, 0, 0],
   [72, 128, 0, 0, 0, 0, 0, 0, 128, 64, 0, 0, 0, 0, 0, 0]]
lemma eF7A0 : mkFMat 1 3 w0A = lF7A0 := rfl
def lF7B0 : List (List ℕ) :=
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 216, 0, 216, 0, 288],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 216, 0, 288, 0, 144, 0, 72],
   [0, 0, 0, 192, 0, 192, 0, 256, 0, 0, 192, 384, 192, 384, 256, 512],
   [0, 192, 0, 256, 0, 128, 0, 64, 192, 384, 256, 512, 128, 256, 64, 128],
   [0, 0, 0, 192, 0, 192, 0, 256, 0, 0, 192, 384, 192, 384, 256, 512],
   [0, 192, 0, 256, 0, 128, 0, 64, 192, 384, 256, 512, 128, 256, 64, 128],
   [0, 0, 216, 384, 216, 384, 288, 512, 0, 0, 384, 192, 384, 192, 512, 256],
   [216, 384, 288, 512, 144, 256, 72, 128, 384, 192, 512, 256, 256, 128, 128, 64],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 216, 0, 144, 0, 288, 0, 72],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 288, 0, 72, 0, 72, 0, 0],
   [0, 192, 0, 128, 0, 256, 0, 64, 192, 384, 128, 256, 256, 512, 64, 128],
   [0, 256, 0, 64, 0, 64, 0, 0, 256, 512, 64, 128, 64, 128, 0, 0],
   [0, 192, 0, 128, 0, 256, 0, 64, 192, 384, 128, 256, 256, 512, 64, 128],
   [0, 256, 0, 64, 0, 64, 0, 0, 256, 512, 64, 128, 64, 128, 0, 0],
   [216, 384, 144, 256, 288, 512, 72, 128, 384, 192, 256, 128, 512, 256, 128, 64],
   [288, 512, 72, 128, 72, 128, 0, 0, 512, 256, 128, 64, 128, 64, 0, 0]]
lemma eF7B0 : mkFMat 1 3 w0B = lF7B0 := rfl
def lF7C0 : List (List ℕ) :=
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 216],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 216, 0, 108, 0, 144],
   [0, 0, 0, 0, 0, 0, 0, 192, 0, 0, 0, 0, 0, 0, 192, 384],
   [0, 0, 0, 192, 0, 96, 0, 128, 0, 0, 192, 384, 96, 192, 128, 256],
   [0, 0, 0, 0, 0, 0, 0, 192, 0, 0, 0, 0, 0, 0, 192, 384],
   [0, 0, 0, 192, 0, 96, 0, 128, 0, 0, 192, 384, 96, 192, 128, 256],
   [0, 0, 0, 0, 0, 0, 216, 384, 0, 0, 0, 0, 0, 0, 384, 192],
   [0, 0, 216, 384, 108, 192, 144, 256, 0, 0, 384, 192, 192, 96, 256, 128],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 108, 0, 216, 0, 144],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 216, 0, 144, 0, 144, 0, 72],
   [0, 0, 0, 96, 0, 192, 0, 128, 0, 0, 96, 192, 192, 384, 128, 256],
   [0, 192, 0, 128, 0, 128, 0, 64, 192, 384, 128, 256, 128, 256, 64, 128],
   [0, 0, 0, 96, 0, 192, 0, 128, 0, 0, 96, 192, 192, 384, 128, 256],
   [0, 192, 0, 128, 0, 128, 0, 64, 192, 384, 128, 256, 128, 256, 64, 128],
   [0, 0, 108, 192, 216, 384, 144, 256, 0, 0, 192, 96, 384, 192, 256, 128],
   [216, 384, 144, 256, 144, 256, 72, 128, 384, 192, 256, 128, 256, 128, 128, 64]]
lemma eF7C0 : mkFMat 1 3 w0C = lF7C0 := rfl
lemma cA_0_0 : ftFast lF7A0 lB0 lB0 lF0A2 lB3 lB3 = 49716594507008 := rfl
lemma cB_0_0 : ftFast lF7B0 lB0 lB0 lF0B2 lB3 lB3 = 89968887343616 := rfl
lemma cC_0_0 : ftFast lF7C0 lB0 lB0 lF0A0 lB3 lB3 = 10656947045504 := rfl
lemma cA_0_1 : ftFast lF7A0 lB1 lB0 lF0A2 lB2 lB3 = 51961567400960 := rfl
lemma cB_0_1 : ftFast lF7B0 lB1 lB0 lF0B2 lB2 lB3 = 100571366372864 := rfl
lemma cC_0_1 : ftFast lF7C0 lB1 lB0 lF0A0 lB2 lB3 = 12557548292480 := rfl
lemma cA_0_2 : ftFast lF7A0 lB0 lB2 lF0A2 lB1 lB3 = 54688221480960 := rfl
lemma cB_0_2 : ftFast lF7B0 lB0 lB2 lF0B2 lB1 lB3 = 103484144182272 := rfl
lemma cC_0_2 : ftFast lF7C0 lB0 lB2 lF0A0 lB1 lB3 = 12929726230016 := rfl
lemma cA_0_3 : ftFast lF7A0 lB1 lB2 lF0A2 lB0 lB3 = 51529719647232 := rfl
lemma cB_0_3 : ftFast lF7B0 lB1 lB2 lF0B2 lB0 lB3 = 100100226722816 := rfl
lemma cC_0_3 : ftFast lF7C0 lB1 lB2 lF0A0 lB0 lB3 = 12480634279424 := rfl
lemma cA_0_6 : ftFast lF7A0 lB2 lB2 lF0A2 lB1 lB1 = 61032472838656 := rfl
lemma cB_0_6 : ftFast lF7B0 lB2 lB2 lF0B2 lB1 lB1 = 119491792493568 := rfl
lemma cC_0_6 : ftFast lF7C0 lB2 lB2 lF0A0 lB1 lB1 = 15704354857216 := rfl
lemma cA_1_0 : ftFast lF3A0 lB0 lB0 lF2A2 lB3 lB3 = 42682631892096 := rfl
lemma cB_1_0 : ftFast lF3B0 lB0 lB0 lF2B2 lB3 lB3 = 75819412590592 := rfl
lemma cC_1_0 : ftFast lF3C0 lB0 lB0 lF2A0 lB3 lB3 = 12087285475328 := rfl
lemma cA_1_1 : ftFast lF3A0 lB1 lB0 lF2A2 lB2 lB3 = 45598954662400 := rfl
lemma cB_1_1 : ftFast lF3B0 lB1 lB0 lF2B2 lB2 lB3 = 82678604201984 := rfl
lemma cC_1_1 : ftFast lF3C0 lB1 lB0 lF2A0 lB2 lB3 = 13323095154176 := rfl
lemma cA_1_2 : ftFast lF3A0 lB0 lB2 lF2A2 lB1 lB3 = 47968900927360 := rfl
lemma cB_1_2 : ftFast lF3B0 lB0 lB2 lF2B2 lB1 lB3 = 86669615042048 := rfl
lemma cC_1_2 : ftFast lF3C0 lB0 lB2 lF2A0 lB1 lB3 = 13621572097344 := rfl
lemma cA_1_3 : ftFast lF3A0 lB1 lB2 lF2A2 lB0 lB3 = 45224375821312 := rfl
lemma cB_1_3 : ftFast lF3B0 lB1 lB2 lF2B2 lB0 lB3 = 82592388185088 := rfl
lemma cC_1_3 : ftFast lF3C0 lB1 lB2 lF2A0 lB0 lB3 = 13047562576832 := rfl
lemma cA_1_6 : ftFast lF3A0 lB2 lB2 lF2A2 lB1 lB1 = 54654424992000 := rfl
lemma cB_1_6 : ftFast lF3B0 lB2 lB2 lF2B2 lB1 lB1 = 99006565451776 := rfl
lemma cC_1_6 : ftFast lF3C0 lB2 lB2 lF2A0 lB1 lB1 = 15975183265536 := rfl
lemma cA_2_0 : ftFast lF5A0 lB0 lB0 lF4A2 lB3 lB3 = 63467062463488 := rfl
lemma cB_2_0 : ftFast lF5B0 lB0 lB0 lF4B2 lB3 lB3 = 123694343426048 := rfl
lemma cC_2_0 : ftFast lF5C0 lB0 lB0 lF4A0 lB3 lB3 = 14407338921984 := rfl
lemma cA_2_1 : ftFast lF5A0 lB1 lB0 lF4A2 lB2 lB3 = 62919053445120 := rfl
lemma cB_2_1 : ftFast lF5B0 lB1 lB0 lF4B2 lB2 lB3 = 128352655693824 := rfl
lemma cC_2_1 : ftFast lF5C0 lB1 lB0 lF4A0 lB2 lB3 = 14883499718656 := rfl
lemma cA_2_2 : ftFast lF5A0 lB0 lB2 lF4A2 lB1 lB3 = 66058994841088 := rfl
lemma cB_2_2 : ftFast lF5B0 lB0 lB2 lF4B2 lB1 lB3 = 131135155867648 := rfl
lemma cC_2_2 : ftFast lF5C0 lB0 lB2 lF4A0 lB1 lB3 = 15522752425984 := rfl
lemma cA_2_3 : ftFast lF5A0 lB1 lB2 lF4A2 lB0 lB3 = 61484366094336 := rfl
lemma cB_2_3 : ftFast lF5B0 lB1 lB2 lF4B2 lB0 lB3 = 125469273817088 := rfl
lemma cC_2_3 : ftFast lF5C0 lB1 lB2 lF4A0 lB0 lB3 = 14544814763520 := rfl
lemma cA_2_6 : ftFast lF5A0 lB2 lB2 lF4A2 lB1 lB1 = 71995773450240 := rfl
lemma cB_2_6 : ftFast lF5B0 lB2 lB2 lF4B2 lB1 lB1 = 145654380437504 := rfl
lemma cC_2_6 : ftFast lF5C0 lB2 lB2 lF4A0 lB1 lB1 = 17540603527168 := rfl
lemma cA_3_0 : ftFast lF1A0 lB0 lB0 lF6A2 lB3 lB3 = 56903002200448 := rfl
lemma cB_3_0 : ftFast lF1B0 lB0 lB0 lF6B2 lB3 lB3 = 108071184848896 := rfl
lemma cC_3_0 : ftFast lF1C0 lB0 lB0 lF6A0 lB3 lB3 = 16715219619840 := rfl
lemma cA_3_1 : ftFast lF1A0 lB1 lB0 lF6A2 lB2 lB3 = 58966922098688 := rfl
lemma cB_3_1 : ftFast lF1B0 lB1 lB0 lF6B2 lB2 lB3 = 112286802775040 := rfl
lemma cC_3_1 : ftFast lF1C0 lB1 lB0 lF6A0 lB2 lB3 = 16955405360896 := rfl
lemma cA_3_2 : ftFast lF1A0 lB0 lB2 lF6A2 lB1 lB3 = 61423004797696 := rfl
lemma cB_3_2 : ftFast lF1B0 lB0 lB2 lF6B2 lB1 lB3 = 116117786891264 := rfl
lemma cC_3_2 : ftFast lF1C0 lB0 lB2 lF6A0 lB1 lB3 = 17482682791936 := rfl
lemma cA_3_3 : ftFast lF1A0 lB1 lB2 lF6A2 lB0 lB3 = 58127313569792 := rfl
lemma cB_3_3 : ftFast lF1B0 lB1 lB2 lF6B2 lB0 lB3 = 110864335026176 := rfl
lemma cC_3_3 : ftFast lF1C0 lB1 lB2 lF6A0 lB0 lB3 = 16579871979520 := rfl
lemma cA_3_6 : ftFast lF1A0 lB2 lB2 lF6A2 lB1 lB1 = 68351595510528 := rfl
lemma cB_3_6 : ftFast lF1B0 lB2 lB2 lF6B2 lB1 lB1 = 128310240610304 := rfl
lemma cC_3_6 : ftFast lF1C0 lB2 lB2 lF6A0 lB1 lB1 = 19224806651904 := rfl

lemma cellFast_of_eq (r s : ℕ)
    {rh0 r1 sh0 s1 u0 u1 v0 v1 nA nB nC : ℕ}
    {FA0 FA2 FB0 FB2 FC0 FC2 Bu0 Bu1 Bv0 Bv1 : List (List ℕ)}
    (hr0 : ru0h r = rh0) (hr1 : ru1 r = r1) (hs0 : rv0h r = sh0) (hs1 : rv1 r = s1)
    (hu0 : ku0 s = u0) (hu1 : ku1 s = u1) (hv0 : kv0 s = v0) (hv1 : kv1 s = v1)
    (eFA0 : mkFMat rh0 r1 w0A = FA0) (eFA2 : mkFMat sh0 s1 w2A = FA2)
    (eFB0 : mkFMat rh0 r1 w0B = FB0) (eFB2 : mkFMat sh0 s1 w2B = FB2)
    (eFC0 : mkFMat rh0 r1 w0C = FC0) (eFC2 : mkFMat sh0 s1 w0A = FC2)
    (eBu0 : mkB4 u0 = Bu0) (eBu1 : mkB4 u1 = Bu1) (eBv0 : mkB4 v0 = Bv0) (eBv1 : mkB4 v1 = Bv1)
    (hA : ftFast FA0 Bv0 Bv1 FA2 Bu0 Bu1 = nA)
    (hB : ftFast FB0 Bv0 Bv1 FB2 Bu0 Bu1 = nB)
    (hC : ftFast FC0 Bv0 Bv1 FC2 Bu0 Bu1 = nC) :
    cellFast r s = nA + nB + nC := by
  have ew : w2C = w0A := rfl
  unfold cellFast; dsimp only
  rw [hr0, hr1, hs0, hs1, hu0, hu1, hv0, hv1, ew,
      (frobT_mk_eq _ _ _ _ _ _ _ _ _ _ eFA0 eBv0 eBv1 eFA2 eBu0 eBu1).trans hA,
      (frobT_mk_eq _ _ _ _ _ _ _ _ _ _ eFB0 eBv0 eBv1 eFB2 eBu0 eBu1).trans hB,
      (frobT_mk_eq _ _ _ _ _ _ _ _ _ _ eFC0 eBv0 eBv1 eFC2 eBu0 eBu1).trans hC]

lemma rowFast_of_cells (r : ℕ) {n0 n1 n2 n3 n6 tot : ℕ}
    (h0 : cellFast r 0 = n0) (h1 : cellFast r 1 = n1) (h2 : cellFast r 2 = n2)
    (h3 : cellFast r 3 = n3) (h6 : cellFast r 6 = n6)
    (ht : 2 * n0 + (4 * n1 + (4 * n2 + (4 * n3 + (2 * n6 + 0)))) = tot) :
    rowFast r = tot := by
  have hrf : rowFast r = 2 * cellFast r 0 + (4 * cellFast r 1 +
      (4 * cellFast r 2 + (4 * cellFast r 3 + (2 * cellFast r 6 + 0)))) := rfl
  rw [hrf, h0, h1, h2, h3, h6, ht]

lemma cf_0_0 : cellFast 0 0 = 150342428896128 :=
  (cellFast_of_eq 0 0 rfl rfl rfl rfl rfl rfl rfl rfl eF7A0 eF0A2 eF7B0 eF0B2 eF7C0 eF0A0 eB3 eB3 eB0 eB0 cA_0_0 cB_0_0 cC_0_0).trans rfl
lemma cf_0_1 : cellFast 0 1 = 165090482066304 :=
  (cellFast_of_eq 0 1 rfl rfl rfl rfl rfl rfl rfl rfl eF7A0 eF0A2 eF7B0 eF0B2 eF7C0 eF0A0 eB2 eB3 eB1 eB0 cA_0_1 cB_0_1 cC_0_1).trans rfl
lemma cf_0_2 : cellFast 0 2 = 171102091893248 :=
  (cellFast_of_eq 0 2 rfl rfl rfl rfl rfl rfl rfl rfl eF7A0 eF0A2 eF7B0 eF0B2 eF7C0 eF0A0 eB1 eB3 eB0 eB2 cA_0_2 cB_0_2 cC_0_2).trans rfl
lemma cf_0_3 : cellFast 0 3 = 164110580649472 :=
  (cellFast_of_eq 0 3 rfl rfl rfl rfl rfl rfl rfl rfl eF7A0 eF0A2 eF7B0 eF0B2 eF7C0 eF0A0 eB0 eB3 eB1 eB2 cA_0_3 cB_0_3 cC_0_3).trans rfl
lemma cf_0_6 : cellFast 0 6 = 196228620189440 :=
  (cellFast_of_eq 0 6 rfl rfl rfl rfl rfl rfl rfl rfl eF7A0 eF0A2 eF7B0 eF0B2 eF7C0 eF0A0 eB1 eB1 eB2 eB2 cA_0_6 cB_0_6 cC_0_6).trans rfl
lemma rf_0 : rowFast 0 = 2694354716607232 :=
  rowFast_of_cells 0 cf_0_0 cf_0_1 cf_0_2 cf_0_3 cf_0_6 rfl
lemma cf_1_0 : cellFast 1 0 = 130589329958016 :=
  (cellFast_of_eq 1 0 rfl rfl rfl rfl rfl rfl rfl rfl eF3A0 eF2A2 eF3B0 eF2B2 eF3C0 eF2A0 eB3 eB3 eB0 eB0 cA_1_0 cB_1_0 cC_1_0).trans rfl
lemma cf_1_1 : cellFast 1 1 = 141600654018560 :=
  (cellFast_of_eq 1 1 rfl rfl rfl rfl rfl rfl rfl rfl eF3A0 eF2A2 eF3B0 eF2B2 eF3C0 eF2A0 eB2 eB3 eB1 eB0 cA_1_1 cB_1_1 cC_1_1).trans rfl
lemma cf_1_2 : cellFast 1 2 = 148260088066752 :=
  (cellFast_of_eq 1 2 rfl rfl rfl rfl rfl rfl rfl rfl eF3A0 eF2A2 eF3B0 eF2B2 eF3C0 eF2A0 eB1 eB3 eB0 eB2 cA_1_2 cB_1_2 cC_1_2).trans rfl
lemma cf_1_3 : cellFast 1 3 = 140864326583232 :=
  (cellFast_of_eq 1 3 rfl rfl rfl rfl rfl rfl rfl rfl eF3A0 eF2A2 eF3B0 eF2B2 eF3C0 eF2A0 eB0 eB3 eB1 eB2 cA_1_3 cB_1_3 cC_1_3).trans rfl
lemma cf_1_6 : cellFast 1 6 = 169636173709312 :=
  (cellFast_of_eq 1 6 rfl rfl rfl rfl rfl rfl rfl rfl eF3A0 eF2A2 eF3B0 eF2B2 eF3C0 eF2A0 eB1 eB1 eB2 eB2 cA_1_6 cB_1_6 cC_1_6).trans rfl
lemma rf_1 : rowFast 1 = 2323351282008832 :=
  rowFast_of_cells 1 cf_1_0 cf_1_1 cf_1_2 cf_1_3 cf_1_6 rfl
lemma cf_2_0 : cellFast 2 0 = 201568744811520 :=
  (cellFast_of_eq 2 0 rfl rfl rfl rfl rfl rfl rfl rfl eF5A0 eF4A2 eF5B0 eF4B2 eF5C0 eF4A0 eB3 eB3 eB0 eB0 cA_2_0 cB_2_0 cC_2_0).trans rfl
lemma cf_2_1 : cellFast 2 1 = 206155208857600 :=
  (cellFast_of_eq 2 1 rfl rfl rfl rfl rfl rfl rfl rfl eF5A0 eF4A2 eF5B0 eF4B2 eF5C0 eF4A0 eB2 eB3 eB1 eB0 cA_2_1 cB_2_1 cC_2_1).trans rfl
lemma cf_2_2 : cellFast 2 2 = 212716903134720 :=
  (cellFast_of_eq 2 2 rfl rfl rfl rfl rfl rfl rfl rfl eF5A0 eF4A2 eF5B0 eF4B2 eF5C0 eF4A0 eB1 eB3 eB0 eB2 cA_2_2 cB_2_2 cC_2_2).trans rfl
lemma cf_2_3 : cellFast 2 3 = 201498454674944 :=
  (cellFast_of_eq 2 3 rfl rfl rfl rfl rfl rfl rfl rfl eF5A0 eF4A2 eF5B0 eF4B2 eF5C0 eF4A0 eB0 eB3 eB1 eB2 cA_2_3 cB_2_3 cC_2_3).trans rfl
lemma cf_2_6 : cellFast 2 6 = 235190757414912 :=
  (cellFast_of_eq 2 6 rfl rfl rfl rfl rfl rfl rfl rfl eF5A0 eF4A2 eF5B0 eF4B2 eF5C0 eF4A0 eB1 eB1 eB2 eB2 cA_2_6 cB_2_6 cC_2_6).trans rfl
lemma rf_2 : rowFast 2 = 3355001271121920 :=
  rowFast_of_cells 2 cf_2_0 cf_2_1 cf_2_2 cf_2_3 cf_2_6 rfl
lemma cf_3_0 : cellFast 3 0 = 181689406669184 :=
  (cellFast_of_eq 3 0 rfl rfl rfl rfl rfl rfl rfl rfl eF1A0 eF6A2 eF1B0 eF6B2 eF1C0 eF6A0 eB3 eB3 eB0 eB0 cA_3_0 cB_3_0 cC_3_0).trans rfl
lemma cf_3_1 : cellFast 3 1 = 188209130234624 :=
  (cellFast_of_eq 3 1 rfl rfl rfl rfl rfl rfl rfl rfl eF1A0 eF6A2 eF1B0 eF6B2 eF1C0 eF6A0 eB2 eB3 eB1 eB0 cA_3_1 cB_3_1 cC_3_1).trans rfl
lemma cf_3_2 : cellFast 3 2 = 195023474480896 :=
  (cellFast_of_eq 3 2 rfl rfl rfl rfl rfl rfl rfl rfl eF1A0 eF6A2 eF1B0 eF6B2 eF1C0 eF6A0 eB1 eB3 eB0 eB2 cA_3_2 cB_3_2 cC_3_2).trans rfl
lemma cf_3_3 : cellFast 3 3 = 185571520575488 :=
  (cellFast_of_eq 3 3 rfl rfl rfl rfl rfl rfl rfl rfl eF1A0 eF6A2 eF1B0 eF6B2 eF1C0 eF6A0 eB0 eB3 eB1 eB2 cA_3_3 cB_3_3 cC_3_3).trans rfl
lemma cf_3_6 : cellFast 3 6 = 215886642772736 :=
  (cellFast_of_eq 3 6 rfl rfl rfl rfl rfl rfl rfl rfl eF1A0 eF6A2 eF1B0 eF6B2 eF1C0 eF6A0 eB1 eB1 eB2 eB2 cA_3_6 cB_3_6 cC_3_6).trans rfl
lemma rf_3 : rowFast 3 = 3070368600047872 :=
  rowFast_of_cells 3 cf_3_0 cf_3_1 cf_3_2 cf_3_3 cf_3_6 rfl
lemma sum_fin16_eq (f : Fin 16 → ℕ) :
    (∑ x : Fin 16, f x) =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 +
      f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 := by
  have heq : (∑ x : Fin 16, f x) = ∑ x : Fin 16, f (Fin.ofNat 16 x.val) :=
    Finset.sum_congr rfl fun x _ => congrArg f (Fin.ext (Nat.mod_eq_of_lt x.isLt).symm)
  rw [heq, Fin.sum_univ_eq_sum_range (fun k => f (Fin.ofNat 16 k)) 16, finset_sum_range_eq_list]
  have h16 : List.range 16 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] := rfl
  rw [h16]; simp only [List.map, List.sum_cons, List.sum_nil, add_zero]
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 +
    (f 8 + (f 9 + (f 10 + (f 11 + (f 12 + (f 13 + (f 14 + f 15)))))))))))))) = _
  ring

lemma sum_fin16_orbit (f : Fin 16 → ℕ) {n0 n1 n2 n3 n6 : ℕ}
    (e4 : f 4 = f 2) (e5 : f 5 = f 3) (e7 : f 7 = f 1) (e8 : f 8 = f 1)
    (e9 : f 9 = f 6) (e10 : f 10 = f 3) (e11 : f 11 = f 2) (e12 : f 12 = f 3)
    (e13 : f 13 = f 2) (e14 : f 14 = f 1) (e15 : f 15 = f 0)
    (h0 : f 0 = n0) (h1 : f 1 = n1) (h2 : f 2 = n2) (h3 : f 3 = n3) (h6 : f 6 = n6) :
    (∑ x : Fin 16, f x) =
      2 * n0 + (4 * n1 + (4 * n2 + (4 * n3 + (2 * n6 + 0)))) := by
  rw [sum_fin16_eq f, e4, e5, e7, e8, e9, e10, e11, e12, e13, e14, e15, h0, h1, h2, h3, h6]
  ring

lemma rowFast_expand (k : ℕ) :
    rowFast k = 2 * cellFast k 0 + (4 * cellFast k 1 +
      (4 * cellFast k 2 + (4 * cellFast k 3 + (2 * cellFast k 6 + 0)))) := rfl

lemma rowSum_eq (r : Fin 8) :
    (∑ m23 : Fin 16, cellSum r m23) = rowFast r.val := by
  have c2 : ∀ (a b : Fin 16), sym2 a = b → cellSum r b = cellSum r a :=
    fun a _ h => h ▸ cellSum_sym2 r a
  have c3 : ∀ (a b : Fin 16), sym3 a = b → cellSum r b = cellSum r a :=
    fun a _ h => h ▸ cellSum_sym3 r a
  have e8 := c3 1 8 rfl
  have e4 := c3 2 4 rfl
  have e12 := c3 3 12 rfl
  exact (sum_fin16_orbit (cellSum r)
    e4 ((c2 12 5 rfl).trans e12) ((c2 8 7 rfl).trans e8) e8
    (c2 6 9 rfl) (c2 3 10 rfl) (c2 2 11 rfl) e12
    ((c2 4 13 rfl).trans e4) (c2 1 14 rfl) (c2 0 15 rfl)
    (cellSum_eq_cellFast r 0) (cellSum_eq_cellFast r 1) (cellSum_eq_cellFast r 2)
    (cellSum_eq_cellFast r 3) (cellSum_eq_cellFast r 6)).trans (rowFast_expand r.val).symm

lemma sum_swap5 {α : Type} (s : Finset α) (F : α → α → α → α → α → ℕ) :
    (∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s, ∑ d ∈ s, ∑ e ∈ s, F a b c d e) =
    ∑ e ∈ s, ∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s, ∑ d ∈ s, F a b c d e := by
  have s4 : ∀ a b c, (∑ d ∈ s, ∑ e ∈ s, F a b c d e) = ∑ e ∈ s, ∑ d ∈ s, F a b c d e :=
    fun _ _ _ => Finset.sum_comm
  have s3 : ∀ a b, (∑ c ∈ s, ∑ e ∈ s, ∑ d ∈ s, F a b c d e) =
      ∑ e ∈ s, ∑ c ∈ s, ∑ d ∈ s, F a b c d e := fun _ _ => Finset.sum_comm
  have s2 : ∀ a, (∑ b ∈ s, ∑ e ∈ s, ∑ c ∈ s, ∑ d ∈ s, F a b c d e) =
      ∑ e ∈ s, ∑ b ∈ s, ∑ c ∈ s, ∑ d ∈ s, F a b c d e := fun _ => Finset.sum_comm
  simp_rw [s4, s3, s2]
  exact Finset.sum_comm

lemma sum_fin8_of_eq (g : Fin 8 → ℕ) {n0 n1 n2 n3 n4 n5 n6 n7 tot : ℕ}
    (h0 : g 0 = n0) (h1 : g 1 = n1) (h2 : g 2 = n2) (h3 : g 3 = n3)
    (h4 : g 4 = n4) (h5 : g 5 = n5) (h6 : g 6 = n6) (h7 : g 7 = n7)
    (ht : n0 + (n1 + (n2 + (n3 + (n4 + (n5 + (n6 + (n7 + 0))))))) = tot) :
    (∑ x : Fin 8, g x) = tot := by
  have heq : (∑ x : Fin 8, g x) = ∑ x : Fin 8, g (Fin.ofNat 8 x.val) :=
    Finset.sum_congr rfl fun x _ => congrArg g (Fin.ext (Nat.mod_eq_of_lt x.isLt).symm)
  rw [heq, Fin.sum_univ_eq_sum_range (fun k => g (Fin.ofNat 8 k)) 8, finset_sum_range_eq_list]
  have h8 : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := rfl
  rw [h8]; simp only [List.map, List.sum_cons, List.sum_nil]
  change g 0 + (g 1 + (g 2 + (g 3 + (g 4 + (g 5 + (g 6 + (g 7 + 0))))))) = tot
  rw [h0, h1, h2, h3, h4, h5, h6, h7, ht]

lemma rowSum_0 : (∑ m23 : Fin 16, cellSum 0 m23) = 2694354716607232 := (rowSum_eq 0).trans rf_0
lemma rowSum_1 : (∑ m23 : Fin 16, cellSum 1 m23) = 2323351282008832 := (rowSum_eq 1).trans rf_1
lemma rowSum_2 : (∑ m23 : Fin 16, cellSum 2 m23) = 3355001271121920 := (rowSum_eq 2).trans rf_2
lemma rowSum_3 : (∑ m23 : Fin 16, cellSum 3 m23) = 3070368600047872 := (rowSum_eq 3).trans rf_3
lemma rowSum_4 : (∑ m23 : Fin 16, cellSum 4 m23) = 3070368600047872 := by
  have hs : sym1 3 = 4 := rfl
  exact (hs ▸ Finset.sum_congr rfl fun m _ => cellSum_sym1 3 m).trans rowSum_3
lemma rowSum_5 : (∑ m23 : Fin 16, cellSum 5 m23) = 2323351282008832 := by
  have hs : sym1 1 = 5 := rfl
  exact (hs ▸ Finset.sum_congr rfl fun m _ => cellSum_sym1 1 m).trans rowSum_1
lemma rowSum_6 : (∑ m23 : Fin 16, cellSum 6 m23) = 3355001271121920 := by
  have hs : sym1 2 = 6 := rfl
  exact (hs ▸ Finset.sum_congr rfl fun m _ => cellSum_sym1 2 m).trans rowSum_2
lemma rowSum_7 : (∑ m23 : Fin 16, cellSum 7 m23) = 2694354716607232 := by
  have hs : sym1 0 = 7 := rfl
  exact (hs ▸ Finset.sum_congr rfl fun m _ => cellSum_sym1 0 m).trans rowSum_0

lemma total_dirWeight_eq :
    (∑ m01 : Fin 8, ∑ m02 : Fin 16, ∑ m03 : Fin 16,
      ∑ m12 : Fin 16, ∑ m13 : Fin 16, ∑ m23 : Fin 16,
        dirWeight (m01, m02, m03, m12, m13, m23)) = 22886151739571712 :=
  (Finset.sum_congr rfl fun m01 _ =>
    sum_swap5 Finset.univ (fun a b c d e => dirWeight (m01, a, b, c, d, e))).trans
    (sum_fin8_of_eq (fun m01 => ∑ m23 : Fin 16, cellSum m01 m23)
      rowSum_0 rowSum_1 rowSum_2 rowSum_3 rowSum_4 rowSum_5 rowSum_6 rowSum_7 rfl)

lemma card_sFree_le : sFree.card ≤ 65017476532874 := by
  classical
  have h1 : 352 * sFree.card ≤ 22886151739571712 :=
    le_trans mul_sFree_le_rootDeg_sum (total_dirWeight_eq ▸ rootDeg_sum_le_dirWeight)
  omega

theorem card_mesh_le : Nat.card Mesh ≤ 66487028062294 := by
  rw [Nat.card_eq_fintype_card, card_mesh_split]
  have hf := card_sFree_le
  have hs := card_sSym_le
  omega

end Mo428499

-- Step proof (proverF2r for @YevhenDiachenko0): a consequence of the copied lemmas.
open OMA.S_mo_428499 in
theorem OMA.solution : OMA.R_mo_428499_R1.H3 := by
  unfold OMA.R_mo_428499_R1.H3
  have hiff := Mo428499.mem_computedKeys_iff
  have hsurj := Mo428499.meshEquivIsComputed.surjective
  revert hiff
  generalize computedKeys = K
  intro hiff
  refine ⟨fun m => ?_, fun k => ?_⟩
  · obtain ⟨k, hk, henc⟩ := Mo428499.encodes_exists_key m
    refine ⟨⟨k, (hiff k).mpr hk⟩, henc, ?_⟩
    rintro ⟨k', hk'⟩ henc'
    exact Subtype.ext (Mo428499.encodes_unique henc' henc)
  · obtain ⟨k, hk⟩ := k
    have hc : Mo428499.IsComputedKey k := (hiff k).mp hk
    obtain ⟨m, hm⟩ := hsurj ⟨k, hc⟩
    have hv : Classical.choose (Mo428499.encodes_exists_key m) = k := congrArg Subtype.val hm
    have henc : encodes m k := by
      have h := (Classical.choose_spec (Mo428499.encodes_exists_key m)).2
      rwa [hv] at h
    exact ⟨m, henc, fun m' h' => Mo428499.encodes_inj h' henc⟩
