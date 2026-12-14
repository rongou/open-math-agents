import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1
import Mathlib

-- Step RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3: hypothesis H3 of reduction RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H4.R1 (the statement of
-- RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H2, verbatim; proof copied from its merged proof, r45-a1)
-- Credit: @Pampasgras

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H3.R1.H4.R1.H2.R1.H1.R1.H1.lean (resolution checker, copied from upstream main)
namespace OMA.R45
def g16Mask : Nat := 0xcb94e332f53ae143a3b6933356490b
def edgeBit (mask i j : Nat) : Bool :=
  mask.testBit (j * (j - 1) / 2 + i)
def symEdge (mask i j : Nat) : Bool :=
  if i < j then edgeBit mask i j else edgeBit mask j i
def bit (v : Nat) : Nat := Nat.shiftLeft 1 v
def sat (a : Nat → Bool) (p n : Nat) : Prop :=
  ∃ v, (p.testBit v = true ∧ a v = true) ∨ (n.testBit v = true ∧ a v = false)
def validCl (a : Nat → Bool) (c : Nat × Nat) : Prop :=
  (c.1 &&& c.2 = 0) ∧ sat a c.1 c.2
def allBitsBelow (nv : Nat) (c : Nat × Nat) : Prop :=
  ∀ v, (c.1.testBit v = true ∨ c.2.testBit v = true) → v < nv
private lemma testBit_bit (v w : Nat) : (bit v).testBit w = decide (v = w) := by
  change (1 <<< v).testBit w = decide (v = w)
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
private lemma testBit_lor (x y w : Nat) :
    (Nat.lor x y).testBit w = (x.testBit w || y.testBit w) :=
  Nat.testBit_or x y w
private lemma land_comm_local (x y : Nat) : x &&& y = y &&& x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_and, Bool.and_comm]
private lemma lor_comm_local (x y : Nat) : x ||| y = y ||| x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_or, Bool.or_comm]
private lemma testBit_eq_false_of_land_zero {x y : Nat} (h : x &&& y = 0) {v : Nat}
    (hx : x.testBit v = true) : y.testBit v = false := by
  have h0 : (x &&& y).testBit v = false := by rw [h]; simp
  rw [Nat.testBit_and, hx, Bool.true_and] at h0
  exact h0
private lemma exists_pow_two_of_land_pred_zero :
    ∀ d : Nat, d ≠ 0 → d &&& (d - 1) = 0 → ∃ v : Nat, d = 2 ^ v := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd hland
    by_cases h1 : d = 1
    · exact ⟨0, h1⟩
    have hmod : d % 2 = 0 := by
      by_contra hodd
      let k := d / 2
      have hdk : d = 2 * k + 1 := by omega
      have hkp : 1 ≤ k := by omega
      have hpred : d - 1 = 2 * k := by omega
      have heq : d &&& (d - 1) = 2 * k := by
        apply Nat.eq_of_testBit_eq
        intro i
        cases i with
        | zero =>
          rw [Nat.testBit_and, hpred]
          simp [Nat.testBit_zero]
        | succ j =>
          rw [Nat.testBit_and, hpred, hdk, Nat.testBit_succ, Nat.testBit_succ]
          have h1' : (2 * k + 1) / 2 = k := by omega
          have h2' : (2 * k) / 2 = k := by omega
          rw [h1', h2', Bool.and_self]
      rw [hland] at heq
      omega
    let k := d / 2
    have hdk : d = 2 * k := by omega
    have hknz : k ≠ 0 := by omega
    have hkland : k &&& (k - 1) = 0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      have hi : (d &&& (d - 1)).testBit (i + 1) = false := by rw [hland]; simp
      rw [Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ] at hi
      have hd1 : d / 2 = k := by omega
      have hd2 : (d - 1) / 2 = k - 1 := by omega
      rw [hd1, hd2] at hi
      rw [Nat.testBit_and, Nat.zero_testBit]
      exact hi
    obtain ⟨v, hv⟩ := ih k (by omega) hknz hkland
    refine ⟨v + 1, ?_⟩
    rw [hdk, hv, pow_succ']
def resStep : Nat × Nat → Nat × Nat → Option (Nat × Nat)
  | (p1, n1), (p2, n2) =>
    let d1 := Nat.land p1 n2
    let d2 := Nat.land n1 p2
    match Nat.beq d2 0 with
    | true =>
      match Nat.beq d1 0 with
      | false =>
        match Nat.beq (Nat.land d1 (Nat.sub d1 1)) 0 with
        | true => some (Nat.xor (Nat.lor p1 p2) d1, Nat.xor (Nat.lor n1 n2) d1)
        | false => none
      | true => none
    | false =>
      match Nat.beq d1 0 with
      | true =>
        match Nat.beq (Nat.land d2 (Nat.sub d2 1)) 0 with
        | true => some (Nat.xor (Nat.lor p1 p2) d2, Nat.xor (Nat.lor n1 n2) d2)
        | false => none
      | false => none
private lemma resDir_sound {a : Nat → Bool} {c1 c2 : Nat × Nat}
    (h1 : validCl a c1) (h2 : validCl a c2)
    (hd2 : c1.2 &&& c2.1 = 0) (hd1ne : c1.1 &&& c2.2 ≠ 0)
    (hpow : (c1.1 &&& c2.2) &&& ((c1.1 &&& c2.2) - 1) = 0) :
    validCl a ((c1.1 ||| c2.1) ^^^ (c1.1 &&& c2.2), (c1.2 ||| c2.2) ^^^ (c1.1 &&& c2.2)) := by
  set d1 := c1.1 &&& c2.2 with hd1def
  obtain ⟨v, hv⟩ := exists_pow_two_of_land_pred_zero d1 hd1ne hpow
  have hdv : ∀ w, d1.testBit w = decide (v = w) := by
    intro w; rw [hv, Nat.testBit_two_pow]
  have hp1v : c1.1.testBit v = true := by
    have h : d1.testBit v = true := by rw [hdv]; simp
    rw [hd1def, Nat.testBit_and, Bool.and_eq_true] at h
    exact h.1
  have hn2v : c2.2.testBit v = true := by
    have h : d1.testBit v = true := by rw [hdv]; simp
    rw [hd1def, Nat.testBit_and, Bool.and_eq_true] at h
    exact h.2
  have hn1v : c1.2.testBit v = false := testBit_eq_false_of_land_zero h1.1 hp1v
  have hp2v : c2.1.testBit v = false := by
    have h0 : (c2.1 &&& c2.2).testBit v = false := by rw [h2.1]; simp
    rw [Nat.testBit_and, hn2v, Bool.and_true] at h0; exact h0
  constructor
  · apply Nat.eq_of_testBit_eq
    intro w
    rw [Nat.zero_testBit, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_xor,
        Nat.testBit_or, Nat.testBit_or, hdv]
    by_cases hvw : v = w
    · subst hvw
      simp [hp1v, hn2v, hn1v, hp2v]
    · simp only [decide_eq_false hvw, Bool.xor_false]
      have h12 : (c1.1 &&& c1.2).testBit w = false := by rw [h1.1]; simp
      have h22 : (c2.1 &&& c2.2).testBit w = false := by rw [h2.1]; simp
      have h12' : (c1.1 &&& c2.2).testBit w = false := by rw [← hd1def, hdv]; simp [hvw]
      have h21' : (c1.2 &&& c2.1).testBit w = false := by rw [hd2]; simp
      rw [Nat.testBit_and] at h12 h22 h12' h21'
      revert h12 h22 h12' h21'
      cases c1.1.testBit w <;> cases c2.1.testBit w <;>
        cases c1.2.testBit w <;> cases c2.2.testBit w <;> simp
  · cases hav : a v
    · obtain ⟨w, hw⟩ := h1.2
      have hne : v ≠ w := by
        rintro rfl
        rcases hw with ⟨_, ha⟩ | ⟨hn, _⟩
        · rw [hav] at ha; cases ha
        · rw [hn1v] at hn; cases hn
      refine ⟨w, ?_⟩
      rcases hw with ⟨hp, ha⟩ | ⟨hn, ha⟩
      · left; refine ⟨?_, ha⟩
        rw [Nat.testBit_xor, Nat.testBit_or, hdv, decide_eq_false hne, hp]; simp
      · right; refine ⟨?_, ha⟩
        rw [Nat.testBit_xor, Nat.testBit_or, hdv, decide_eq_false hne, hn]; simp
    · obtain ⟨w, hw⟩ := h2.2
      have hne : v ≠ w := by
        rintro rfl
        rcases hw with ⟨hp, _⟩ | ⟨_, ha⟩
        · rw [hp2v] at hp; cases hp
        · rw [hav] at ha; cases ha
      refine ⟨w, ?_⟩
      rcases hw with ⟨hp, ha⟩ | ⟨hn, ha⟩
      · left; refine ⟨?_, ha⟩
        rw [Nat.testBit_xor, Nat.testBit_or, hdv, decide_eq_false hne, hp]; simp
      · right; refine ⟨?_, ha⟩
        rw [Nat.testBit_xor, Nat.testBit_or, hdv, decide_eq_false hne, hn]; simp
theorem resStep_sound {a : Nat → Bool} {c1 c2 c3 : Nat × Nat}
    (h1 : validCl a c1) (h2 : validCl a c2) (hres : resStep c1 c2 = some c3) :
    validCl a c3 := by
  rcases c1 with ⟨p1, n1⟩
  rcases c2 with ⟨p2, n2⟩
  unfold resStep at hres
  dsimp only at hres
  cases he1 : Nat.beq (Nat.land n1 p2) 0 with
  | true =>
    rw [he1] at hres; dsimp only at hres
    cases he2 : Nat.beq (Nat.land p1 n2) 0 with
    | true => rw [he2] at hres; cases hres
    | false =>
      rw [he2] at hres; dsimp only at hres
      cases he3 : Nat.beq (Nat.land (Nat.land p1 n2) (Nat.sub (Nat.land p1 n2) 1)) 0 with
      | false => rw [he3] at hres; cases hres
      | true =>
        rw [he3] at hres; dsimp only at hres
        injection hres with h3; subst h3
        exact resDir_sound h1 h2 (Nat.eq_of_beq_eq_true he1)
          (Nat.ne_of_beq_eq_false he2) (Nat.eq_of_beq_eq_true he3)
  | false =>
    rw [he1] at hres; dsimp only at hres
    cases he2 : Nat.beq (Nat.land p1 n2) 0 with
    | false => rw [he2] at hres; cases hres
    | true =>
      rw [he2] at hres; dsimp only at hres
      cases he3 : Nat.beq (Nat.land (Nat.land n1 p2) (Nat.sub (Nat.land n1 p2) 1)) 0 with
      | false => rw [he3] at hres; cases hres
      | true =>
        rw [he3] at hres; dsimp only at hres
        injection hres with h3; subst h3
        have hcomm : p2 &&& n1 = n1 &&& p2 := land_comm_local _ _
        have hsym := resDir_sound h2 h1
          (by rw [land_comm_local]; exact Nat.eq_of_beq_eq_true he2)
          (by rw [hcomm]; exact Nat.ne_of_beq_eq_false he1)
          (by rw [hcomm]; exact Nat.eq_of_beq_eq_true he3)
        rw [lor_comm_local p2 p1, lor_comm_local n2 n1, hcomm] at hsym
        exact hsym
inductive BTree (α : Type) where
  | leaf (v : α)
  | node (l r : BTree α)
def BTree.mkD {α : Type} (a : α) : Nat → BTree α
  | 0 => .leaf a
  | d + 1 => let sub := BTree.mkD a d; .node sub sub
def BTree.get {α : Type} : BTree α → Nat → α
  | .leaf v, _ => v
  | .node l r, k =>
    match Nat.beq (Nat.land k 1) 0 with
    | true => l.get (Nat.shiftRight k 1)
    | false => r.get (Nat.shiftRight k 1)
def BTree.set {α : Type} : BTree α → Nat → α → BTree α
  | .leaf _, _, x => .leaf x
  | .node l r, k, x =>
    match Nat.beq (Nat.land k 1) 0 with
    | true => .node (l.set (Nat.shiftRight k 1) x) r
    | false => .node l (r.set (Nat.shiftRight k 1) x)
def BTree.All {α : Type} (P : α → Prop) : BTree α → Prop
  | .leaf v => P v
  | .node l r => l.All P ∧ r.All P
private lemma BTree.all_mkD {α : Type} {P : α → Prop} {a : α} (ha : P a) :
    ∀ d, (BTree.mkD a d).All P
  | 0 => ha
  | d + 1 => ⟨BTree.all_mkD ha d, BTree.all_mkD ha d⟩
private lemma BTree.get_all {α : Type} {P : α → Prop} :
    ∀ (t : BTree α), t.All P → ∀ k, P (t.get k)
  | .leaf v, hv, _ => hv
  | .node l r, ⟨hl, hr⟩, k => by
    unfold BTree.get
    cases Nat.beq (Nat.land k 1) 0
    · exact r.get_all hr _
    · exact l.get_all hl _
private lemma BTree.set_all {α : Type} {P : α → Prop} :
    ∀ (t : BTree α), t.All P → ∀ k x, P x → (t.set k x).All P
  | .leaf _, _, _, _, hx => hx
  | .node l r, ⟨hl, hr⟩, k, x, hx => by
    unfold BTree.set
    cases Nat.beq (Nat.land k 1) 0
    · exact ⟨hl, r.set_all hr _ _ hx⟩
    · exact ⟨l.set_all hl _ _ hx, hr⟩
def filterMaskAux {α : Type} : Nat → List α → List α → List α
  | _, [], acc => acc.reverse
  | m, c :: cs, acc =>
    match Nat.beq (Nat.land m 1) 0 with
    | true => filterMaskAux (Nat.shiftRight m 1) cs acc
    | false => filterMaskAux (Nat.shiftRight m 1) cs (c :: acc)
def filterMask {α : Type} (m : Nat) (cs : List α) : List α :=
  filterMaskAux m cs []
private lemma mem_filterMaskAux {α : Type} :
    ∀ (cs acc : List α) (m : Nat) (x : α),
      x ∈ filterMaskAux m cs acc → x ∈ cs ∨ x ∈ acc
  | [], acc, _, x, hx => by
    simp [filterMaskAux] at hx
    exact Or.inr hx
  | c :: cs, acc, m, x, hx => by
    unfold filterMaskAux at hx
    cases h : Nat.beq (Nat.land m 1) 0
    · rw [h] at hx
      rcases mem_filterMaskAux cs (c :: acc) _ x hx with h1 | h2
      · exact Or.inl (List.mem_cons_of_mem c h1)
      · rcases List.mem_cons.mp h2 with rfl | h3
        · exact Or.inl List.mem_cons_self
        · exact Or.inr h3
    · rw [h] at hx
      rcases mem_filterMaskAux cs acc _ x hx with h1 | h2
      · exact Or.inl (List.mem_cons_of_mem c h1)
      · exact Or.inr h2
private lemma mem_filterMask {α : Type} {m : Nat} {cs : List α} {x : α}
    (hx : x ∈ filterMask m cs) : x ∈ cs := by
  rcases mem_filterMaskAux cs [] m x hx with h | h
  · exact h
  · cases h
def loadTreeAux {α : Type} : BTree α → Nat → List α → BTree α
  | t, _, [] => t
  | t, idx, c :: cs => loadTreeAux (t.set idx c) (idx + 1) cs
private lemma loadTreeAux_all {α : Type} {P : α → Prop} :
    ∀ (cs : List α) (t : BTree α) (idx : Nat),
      t.All P → (∀ c ∈ cs, P c) → (loadTreeAux t idx cs).All P
  | [], _t, _, ht, _ => ht
  | c :: cs, t, idx, ht, hcs =>
    loadTreeAux_all cs (t.set idx c) (idx + 1)
      (t.set_all ht idx c (hcs c List.mem_cons_self))
      (fun x hx => hcs x (List.mem_cons_of_mem c hx))
def loadTree (depth : Nat) (cs : List (Nat × Nat)) : Option (BTree (Nat × Nat)) :=
  match cs with
  | [] => none
  | c0 :: _ => some (loadTreeAux (BTree.mkD c0 depth) 0 cs)
private lemma loadTree_all {P : (Nat × Nat) → Prop} {depth : Nat} {cs : List (Nat × Nat)}
    {t : BTree (Nat × Nat)} (hcs : ∀ c ∈ cs, P c) (hload : loadTree depth cs = some t) :
    t.All P := by
  cases cs with
  | nil => simp [loadTree] at hload
  | cons c0 rest =>
    simp only [loadTree, Option.some.injEq] at hload
    subst hload
    exact loadTreeAux_all (c0 :: rest) (BTree.mkD c0 depth) 0
      (BTree.all_mkD (hcs c0 List.mem_cons_self) depth) hcs
inductive BitStream where
  | mk (cur rem : Nat) (chunks : List Nat)
def BitStream.next (bits mask perChunkM1 : Nat) : BitStream → Option (Nat × BitStream)
  | .mk cur rem chunks =>
    match rem with
    | 0 =>
      match chunks with
      | [] => none
      | w :: ws => some (Nat.land w mask, .mk (Nat.shiftRight w bits) perChunkM1 ws)
    | r + 1 =>
      some (Nat.land cur mask, .mk (Nat.shiftRight cur bits) r chunks)
def runChain (bits mask perChunkM1 : Nat) (t : BTree (Nat × Nat)) (st : BitStream)
    (acc : Nat × Nat) (fuel : Nat) : Option ((Nat × Nat) × BitStream) :=
  match fuel with
  | 0 => none
  | f + 1 =>
    match st.next bits mask perChunkM1 with
    | none => none
    | some (tok, st1) =>
      match tok with
      | 0 => some (acc, st1)
      | sl + 1 =>
        match resStep acc (t.get sl) with
        | none => none
        | some acc' => runChain bits mask perChunkM1 t st1 acc' f
private lemma runChain_sound {a : Nat → Bool} {bits mask perChunkM1 : Nat}
    {t : BTree (Nat × Nat)} (ht : t.All (validCl a)) :
    ∀ fuel st acc res st', validCl a acc →
      runChain bits mask perChunkM1 t st acc fuel = some (res, st') → validCl a res
  | 0, _, _, _, _, _, h => by simp [runChain] at h
  | f + 1, st, acc, res, st', hacc, h => by
    unfold runChain at h
    cases hnext : st.next bits mask perChunkM1 with
    | none => rw [hnext] at h; cases h
    | some p =>
      rcases p with ⟨tok, st1⟩
      rw [hnext] at h
      cases tok with
      | zero =>
        simp only at h
        injection h with hEq
        have : acc = res := congrArg Prod.fst hEq
        exact this ▸ hacc
      | succ sl =>
        dsimp only at h
        cases hres : resStep acc (t.get sl) with
        | none => rw [hres] at h; cases h
        | some acc' =>
          rw [hres] at h
          have hacc' : validCl a acc' := resStep_sound hacc (t.get_all ht sl) hres
          exact runChain_sound ht f st1 acc' res st' hacc' h
def runSteps (bits mask perChunkM1 : Nat) (t : BTree (Nat × Nat)) (st : BitStream)
    (steps : Nat) (chainFuel : Nat) : Bool :=
  match steps with
  | 0 => false
  | s + 1 =>
    match st.next bits mask perChunkM1 with
    | none => false
    | some (dstTok, st1) =>
      match dstTok with
      | 0 => false
      | dst + 1 =>
        match st1.next bits mask perChunkM1 with
        | none => false
        | some (firstTok, st2) =>
          match firstTok with
          | 0 => false
          | h0 + 1 =>
            match runChain bits mask perChunkM1 t st2 (t.get h0) chainFuel with
            | none => false
            | some ((p, n), st3) =>
              match Nat.beq p 0, Nat.beq n 0 with
              | true, true => true
              | _, _ => runSteps bits mask perChunkM1 (t.set dst (p, n)) st3 s chainFuel
theorem runSteps_sound {a : Nat → Bool} {bits mask perChunkM1 : Nat} :
    ∀ steps t st cf, t.All (validCl a) →
      runSteps bits mask perChunkM1 t st steps cf = true → False
  | 0, _, _, _, _, h => by simp [runSteps] at h
  | s + 1, t, st, cf, ht, h => by
    unfold runSteps at h
    cases h1 : st.next bits mask perChunkM1 with
    | none => rw [h1] at h; cases h
    | some p1 =>
      rcases p1 with ⟨dstTok, st1⟩
      rw [h1] at h
      cases dstTok with
      | zero => cases h
      | succ dst =>
        dsimp only at h
        cases h2 : st1.next bits mask perChunkM1 with
        | none => rw [h2] at h; cases h
        | some p2 =>
          rcases p2 with ⟨firstTok, st2⟩
          rw [h2] at h
          cases firstTok with
          | zero => cases h
          | succ h0 =>
            dsimp only at h
            cases h3 : runChain bits mask perChunkM1 t st2 (t.get h0) cf with
            | none => rw [h3] at h; cases h
            | some p3 =>
              rcases p3 with ⟨⟨p, n⟩, st3⟩
              rw [h3] at h
              dsimp only at h
              have hcl : validCl a (p, n) := runChain_sound ht cf st2 (t.get h0) (p, n) st3 (t.get_all ht h0) h3
              cases hb1 : Nat.beq p 0 <;> cases hb2 : Nat.beq n 0
              · rw [hb1, hb2] at h; exact runSteps_sound s _ st3 cf (t.set_all ht dst (p, n) hcl) h
              · rw [hb1, hb2] at h; exact runSteps_sound s _ st3 cf (t.set_all ht dst (p, n) hcl) h
              · rw [hb1, hb2] at h; exact runSteps_sound s _ st3 cf (t.set_all ht dst (p, n) hcl) h
              · have hc1 : p = 0 := Nat.eq_of_beq_eq_true hb1
                have hc2 : n = 0 := Nat.eq_of_beq_eq_true hb2
                obtain ⟨v, hv⟩ := hcl.2
                rw [hc1, hc2] at hv
                simp at hv

def eqCl : List (Nat × Nat) → List (Nat × Nat) → Bool
  | [], [] => true
  | (p1, n1) :: r1, (p2, n2) :: r2 =>
    match Nat.beq p1 p2 with
    | false => false
    | true =>
      match Nat.beq n1 n2 with
      | false => false
      | true => eqCl r1 r2
  | _, _ => false
theorem eqCl_sound : ∀ (l1 l2 : List (Nat × Nat)), eqCl l1 l2 = true → l1 = l2
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [eqCl] at h
  | _ :: _, [], h => by simp [eqCl] at h
  | (p1, n1) :: r1, (p2, n2) :: r2, h => by
    unfold eqCl at h
    cases hp : Nat.beq p1 p2 with
    | false => rw [hp] at h; cases h
    | true =>
      rw [hp] at h
      dsimp only at h
      cases hn : Nat.beq n1 n2 with
      | false => rw [hn] at h; cases h
      | true =>
        rw [hn] at h
        dsimp only at h
        have e1 : p1 = p2 := Nat.eq_of_beq_eq_true hp
        have e2 : n1 = n2 := Nat.eq_of_beq_eq_true hn
        rw [e1, e2, eqCl_sound r1 r2 h]
def runSeg (bits mask perChunkM1 : Nat) (t : BTree (Nat × Nat)) (st : BitStream)
    (steps : Nat) (chainFuel : Nat) : Option (BTree (Nat × Nat)) :=
  match steps with
  | 0 => some t
  | s + 1 =>
    match st.next bits mask perChunkM1 with
    | none => none
    | some (dstTok, st1) =>
      match dstTok with
      | 0 => none
      | dst + 1 =>
        match st1.next bits mask perChunkM1 with
        | none => none
        | some (firstTok, st2) =>
          match firstTok with
          | 0 => none
          | h0 + 1 =>
            match runChain bits mask perChunkM1 t st2 (t.get h0) chainFuel with
            | none => none
            | some (cl, st3) => runSeg bits mask perChunkM1 (t.set dst cl) st3 s chainFuel
theorem runSeg_sound {a : Nat → Bool} {bits mask perChunkM1 : Nat} :
    ∀ steps t st cf t', t.All (validCl a) →
      runSeg bits mask perChunkM1 t st steps cf = some t' → t'.All (validCl a)
  | 0, t, _, _, t', ht, h => by
    simp only [runSeg, Option.some.injEq] at h
    exact h ▸ ht
  | s + 1, t, st, cf, t', ht, h => by
    unfold runSeg at h
    cases h1 : st.next bits mask perChunkM1 with
    | none => rw [h1] at h; cases h
    | some p1 =>
      rcases p1 with ⟨dstTok, st1⟩
      rw [h1] at h
      cases dstTok with
      | zero => cases h
      | succ dst =>
        dsimp only at h
        cases h2 : st1.next bits mask perChunkM1 with
        | none => rw [h2] at h; cases h
        | some p2 =>
          rcases p2 with ⟨firstTok, st2⟩
          rw [h2] at h
          cases firstTok with
          | zero => cases h
          | succ h0 =>
            dsimp only at h
            cases h3 : runChain bits mask perChunkM1 t st2 (t.get h0) cf with
            | none => rw [h3] at h; cases h
            | some p3 =>
              rcases p3 with ⟨cl, st3⟩
              rw [h3] at h
              dsimp only at h
              have hcl : validCl a cl :=
                runChain_sound ht cf st2 (t.get h0) cl st3 (t.get_all ht h0) h3
              exact runSeg_sound s _ st3 cf t' (t.set_all ht dst cl hcl) h
def checkSeg (depth tokBits tokMask perChunkM1 steps chainFuel fMask : Nat)
    (F Lin Lout : List (Nat × Nat)) (outSlots : List Nat) (chunks : List Nat) : Bool :=
  match loadTree depth (filterMask fMask F ++ Lin) with
  | none => false
  | some t =>
    match runSeg tokBits tokMask perChunkM1 t (.mk 0 0 chunks) steps chainFuel with
    | none => false
    | some t' => eqCl (outSlots.map t'.get) Lout
theorem seg_sound (depth tokBits tokMask perChunkM1 steps chainFuel fMask : Nat)
    (F Lin Lout : List (Nat × Nat)) (outSlots : List Nat) (chunks : List Nat)
    (h : checkSeg depth tokBits tokMask perChunkM1 steps chainFuel fMask F Lin Lout outSlots chunks = true)
    (a : Nat → Bool)
    (hF : ∀ cl ∈ F, cl.1 &&& cl.2 = 0 ∧ ∃ v, (cl.1.testBit v = true ∧ a v = true) ∨ (cl.2.testBit v = true ∧ a v = false))
    (hL : ∀ cl ∈ Lin, cl.1 &&& cl.2 = 0 ∧ ∃ v, (cl.1.testBit v = true ∧ a v = true) ∨ (cl.2.testBit v = true ∧ a v = false)) :
    ∀ cl ∈ Lout, cl.1 &&& cl.2 = 0 ∧ ∃ v, (cl.1.testBit v = true ∧ a v = true) ∨ (cl.2.testBit v = true ∧ a v = false) := by
  unfold checkSeg at h
  have hAll : ∀ cl ∈ filterMask fMask F ++ Lin, validCl a cl := by
    intro cl hcl
    rw [List.mem_append] at hcl
    rcases hcl with h' | h'
    · exact hF cl (mem_filterMask h')
    · exact hL cl h'
  cases hload : loadTree depth (filterMask fMask F ++ Lin) with
  | none => rw [hload] at h; cases h
  | some t =>
    rw [hload] at h
    dsimp only at h
    cases hrun : runSeg tokBits tokMask perChunkM1 t (.mk 0 0 chunks) steps chainFuel with
    | none => rw [hrun] at h; cases h
    | some t' =>
      rw [hrun] at h
      dsimp only at h
      have ht' := runSeg_sound steps t _ chainFuel t' (loadTree_all hAll hload) hrun
      have heq := eqCl_sound _ _ h
      intro cl hcl
      rw [← heq] at hcl
      rcases List.mem_map.mp hcl with ⟨s, _, rfl⟩
      exact t'.get_all ht' s

-- 8 + 8 rooted clause generator (adapted from reductions/RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H3.R1.H4.R1.H2.R1.H1.R1.lean)
def cliquesAux (mask : Nat) (c : Bool) : Nat → Nat → Nat → List Nat → List (List Nat)
  | 0, _, _, acc => [acc.reverse]
  | _ + 1, 0, _, _ => []
  | k + 1, rem + 1, start, acc =>
    let withStart :=
      if acc.all (fun prev => edgeBit mask prev start == c) then
        cliquesAux mask c k rem (start + 1) (start :: acc)
      else []
    withStart ++ cliquesAux mask c (k + 1) rem (start + 1) acc
def rowBits8 (i : Nat) : List Nat → Nat
  | [] => 0
  | j :: js => Nat.lor (bit (i * 8 + j)) (rowBits8 i js)
def crossBits8 : List Nat → List Nat → Nat
  | [], _ => 0
  | i :: is, T => Nat.lor (rowBits8 i T) (crossBits8 is T)
def colorClauses8 (lmask rmask : Nat) (c : Bool) (sizes : List (Nat × Nat)) : List (Nat × Nat) :=
  sizes.flatMap fun (sl, tl) =>
    let ss := cliquesAux lmask c sl 8 0 []
    let ts := cliquesAux rmask c tl 8 0 []
    ss.flatMap fun S =>
      ts.map fun T =>
        let bits := crossBits8 S T
        if c then (0, bits) else (bits, 0)
def clauses8 (lmask rmask : Nat) : List (Nat × Nat) :=
  colorClauses8 lmask rmask true [(1, 3), (2, 2), (3, 1)] ++
  colorClauses8 lmask rmask false [(1, 3), (2, 2), (3, 1)]
def atlas8 : List Nat := [153315680, 206327905, 60117131]
/-- right block G-mask from the complement word b (28 edge bits). -/
def rmaskOf (b : Nat) : Nat := Nat.xor b (2 ^ 28 - 1)
def checkRef (depth tokBits tokMask perChunkM1 steps chainFuel fMask : Nat)
    (F : List (Nat × Nat)) (chunks : List Nat) : Bool :=
  match loadTree depth (filterMask fMask F) with
  | none => false
  | some t => runSteps tokBits tokMask perChunkM1 t (.mk 0 0 chunks) steps chainFuel

end OMA.R45

namespace OMA.R45

theorem checkRef_sound {depth tokBits tokMask perChunkM1 steps chainFuel fMask : Nat}
    {F : List (Nat × Nat)} {chunks : List Nat}
    (h : checkRef depth tokBits tokMask perChunkM1 steps chainFuel fMask F chunks = true)
    (a : Nat → Bool) (hF : ∀ cl ∈ F, validCl a cl) : False := by
  unfold checkRef at h
  cases hload : loadTree depth (filterMask fMask F) with
  | none => rw [hload] at h; cases h
  | some t =>
    rw [hload] at h
    exact runSteps_sound steps t _ chainFuel
      (loadTree_all (fun cl hcl => hF cl (mem_filterMask hcl)) hload) h

private lemma cliquesAux_spec (mask : Nat) (c : Bool) :
    ∀ (rem k start : Nat) (acc : List Nat),
      (∀ x ∈ acc, x < start) →
      acc.Pairwise (· > ·) →
      (∀ a ∈ acc, ∀ b ∈ acc, a < b → edgeBit mask a b = c) →
      ∀ L ∈ cliquesAux mask c k rem start acc,
        L.length = acc.length + k ∧
        L.Pairwise (· < ·) ∧
        (∀ x ∈ L, x < start + rem) ∧
        (∀ a ∈ L, ∀ b ∈ L, a < b → edgeBit mask a b = c)
  | rem, 0, start, acc, hlt, hpw, hedge, L, hL => by
    simp only [cliquesAux, List.mem_singleton] at hL
    subst hL
    refine ⟨by simp, ?_, ?_, ?_⟩
    · exact List.pairwise_reverse.mpr (hpw.imp (fun h => h))
    · intro x hx
      rw [List.mem_reverse] at hx
      exact Nat.lt_of_lt_of_le (hlt x hx) (Nat.le_add_right _ _)
    · intro a ha b hb hab
      rw [List.mem_reverse] at ha hb
      exact hedge a ha b hb hab
  | 0, k + 1, start, acc, _, _, _, L, hL => by
    simp [cliquesAux] at hL
  | rem + 1, k + 1, start, acc, hlt, hpw, hedge, L, hL => by
    unfold cliquesAux at hL
    rw [List.mem_append] at hL
    rcases hL with hL1 | hL2
    · split at hL1
      · rename_i hall
        have hall' : ∀ prev ∈ acc, edgeBit mask prev start = c := by
          intro prev hp
          exact beq_iff_eq.mp (List.all_eq_true.mp hall prev hp)
        have hlt' : ∀ x ∈ start :: acc, x < start + 1 := by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · omega
          · exact Nat.lt_trans (hlt x hx') (Nat.lt_succ_self _)
        have hpw' : (start :: acc).Pairwise (· > ·) :=
          List.pairwise_cons.mpr ⟨fun x hx => hlt x hx, hpw⟩
        have hedge' : ∀ a ∈ start :: acc, ∀ b ∈ start :: acc, a < b → edgeBit mask a b = c := by
          intro a ha b hb hab
          rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
          · omega
          · have := hlt b hb'; omega
          · exact hall' a ha'
          · exact hedge a ha' b hb' hab
        have hres := cliquesAux_spec mask c rem k (start + 1) (start :: acc) hlt' hpw' hedge' L hL1
        refine ⟨by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hres.1,
                hres.2.1, ?_, hres.2.2.2⟩
        intro x hx
        have := hres.2.2.1 x hx
        omega
      · cases hL1
    · have hlt' : ∀ x ∈ acc, x < start + 1 := fun x hx => Nat.lt_trans (hlt x hx) (Nat.lt_succ_self _)
      have hres := cliquesAux_spec mask c rem (k + 1) (start + 1) acc hlt' hpw hedge L hL2
      refine ⟨hres.1, hres.2.1, ?_, hres.2.2.2⟩
      intro x hx
      have := hres.2.2.1 x hx
      omega

private lemma testBit_rowBits8 (i : Nat) (T : List Nat) (w : Nat) :
    (rowBits8 i T).testBit w = true ↔ ∃ j ∈ T, i * 8 + j = w := by
  induction T with
  | nil => simp [rowBits8]
  | cons j js ih =>
    simp [rowBits8, Nat.testBit_or, testBit_bit, ih]

private lemma testBit_crossBits8 (S T : List Nat) (w : Nat) :
    (crossBits8 S T).testBit w = true ↔ ∃ i ∈ S, ∃ j ∈ T, i * 8 + j = w := by
  induction S with
  | nil => simp [crossBits8]
  | cons i is ih =>
    simp [crossBits8, Nat.testBit_or, testBit_rowBits8, ih]

private lemma list_to_finset_fin {n : Nat} {L : List Nat}
    (hpw : L.Pairwise (· < ·)) (hlt : ∀ x ∈ L, x < n) :
    ∃ s : Finset (Fin n), s.card = L.length ∧ ∀ x : Fin n, x ∈ s ↔ x.val ∈ L := by
  let Lf : List (Fin n) := L.pmap (fun x hx => ⟨x, hx⟩) hlt
  have hnodupL : L.Nodup := hpw.imp (fun h => Nat.ne_of_lt h)
  have hnodupF : Lf.Nodup := by
    refine List.Nodup.pmap (fun a _ b _ h => congrArg Fin.val h) hnodupL
  refine ⟨Lf.toFinset, ?_, ?_⟩
  · rw [List.toFinset_card_of_nodup hnodupF, List.length_pmap]
  · intro x
    simp only [List.mem_toFinset, Lf, List.mem_pmap]
    constructor
    · rintro ⟨a, ha, hax⟩
      have : a = x.val := congrArg Fin.val hax
      exact this ▸ ha
    · intro hx
      exact ⟨x.val, hx, Fin.ext rfl⟩

/-- A colour-`c` clique of size four made of a clique `s` on the left block and `t` on the right block. -/
def HasClique8 (lmask rmask : Nat) (rows : Fin 8 → Fin 8 → Bool) : Prop :=
  ∃ (c : Bool) (s t : Finset (Fin 8)), s.card + t.card = 4 ∧
    (∀ i ∈ s, ∀ j ∈ s, i < j → edgeBit lmask i.val j.val = c) ∧
    (∀ i ∈ t, ∀ j ∈ t, i < j → edgeBit rmask i.val j.val = c) ∧
    ∀ i ∈ s, ∀ j ∈ t, rows i j = c

private lemma colorClauses8_sound {lmask rmask : Nat} {rows : Fin 8 → Fin 8 → Bool}
    {a : Nat → Bool} (ha : ∀ (i j : Fin 8), a (i.val * 8 + j.val) = rows i j)
    (hNo : ¬ HasClique8 lmask rmask rows) (c : Bool) (sizes : List (Nat × Nat))
    (hsizes : ∀ p ∈ sizes, p.1 + p.2 = 4) :
    ∀ cl ∈ colorClauses8 lmask rmask c sizes, validCl a cl := by
  intro cl hcl
  unfold colorClauses8 at hcl
  rw [List.mem_flatMap] at hcl
  rcases hcl with ⟨⟨sl, tl⟩, hst, hcl1⟩
  rw [List.mem_flatMap] at hcl1
  rcases hcl1 with ⟨S, hS, hcl2⟩
  rw [List.mem_map] at hcl2
  rcases hcl2 with ⟨T, hT, rfl⟩
  have hSspec := cliquesAux_spec lmask c 8 sl 0 [] (by simp) (by simp) (by simp) S hS
  have hTspec := cliquesAux_spec rmask c 8 tl 0 [] (by simp) (by simp) (by simp) T hT
  have hSlt : ∀ x ∈ S, x < 8 := by simpa using hSspec.2.2.1
  have hTlt : ∀ x ∈ T, x < 8 := by simpa using hTspec.2.2.1
  obtain ⟨s, hscard, hsmem⟩ := list_to_finset_fin hSspec.2.1 hSlt
  obtain ⟨t, htcard, htmem⟩ := list_to_finset_fin hTspec.2.1 hTlt
  have hcard : s.card + t.card = 4 := by
    rw [hscard, htcard, hSspec.1, hTspec.1]
    simpa using hsizes (sl, tl) hst
  have hsEdge : ∀ i ∈ s, ∀ j ∈ s, i < j → edgeBit lmask i.val j.val = c := by
    intro i hi j hj hij
    exact hSspec.2.2.2 i.val ((hsmem i).mp hi) j.val ((hsmem j).mp hj) hij
  have htEdge : ∀ i ∈ t, ∀ j ∈ t, i < j → edgeBit rmask i.val j.val = c := by
    intro i hi j hj hij
    exact hTspec.2.2.2 i.val ((htmem i).mp hi) j.val ((htmem j).mp hj) hij
  have hNotAll : ¬ (∀ i ∈ s, ∀ j ∈ t, rows i j = c) := fun hcross =>
    hNo ⟨c, s, t, hcard, hsEdge, htEdge, hcross⟩
  push Not at hNotAll
  obtain ⟨i, hi, j, hj, hne⟩ := hNotAll
  have hbit : (crossBits8 S T).testBit (i.val * 8 + j.val) = true :=
    (testBit_crossBits8 S T _).mpr ⟨i.val, (hsmem i).mp hi, j.val, (htmem j).mp hj, rfl⟩
  cases c
  · refine ⟨by simp, ⟨i.val * 8 + j.val, Or.inl ⟨hbit, ?_⟩⟩⟩
    rw [ha i j]
    cases h : rows i j
    · exact (hne h).elim
    · rfl
  · refine ⟨by simp, ⟨i.val * 8 + j.val, Or.inr ⟨hbit, ?_⟩⟩⟩
    rw [ha i j]
    cases h : rows i j
    · rfl
    · exact (hne h).elim

theorem clauses8_sound {lmask rmask : Nat} {rows : Fin 8 → Fin 8 → Bool}
    {a : Nat → Bool} (ha : ∀ (i j : Fin 8), a (i.val * 8 + j.val) = rows i j)
    (hNo : ¬ HasClique8 lmask rmask rows) :
    ∀ cl ∈ clauses8 lmask rmask, validCl a cl := by
  intro cl hcl
  unfold clauses8 at hcl
  rw [List.mem_append] at hcl
  rcases hcl with h1 | h2
  · exact colorClauses8_sound ha hNo true _ (by decide) cl h1
  · exact colorClauses8_sound ha hNo false _ (by decide) cl h2

end OMA.R45


namespace P17Glue
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H1.R1.H1.lean (column lemmas, adapted from upstream main)
def column (j : Nat) : Nat := j*(j-1)/2
theorem column_succ (j : Nat) : column (j+1) = column j + j := by
  cases j with
  | zero => decide
  | succ j =>
    change (j+1+1)*(j+1)/2 = (j+1)*j/2+(j+1)
    have h : (j+1+1)*(j+1) = (j+1)*j+2*(j+1) := by ring
    rw [h]
    omega
theorem column_mono : Monotone column := by
  apply monotone_nat_of_le_succ
  intro j
  rw [column_succ]
  omega
end P17Glue

namespace P17Glue

open Finset SimpleGraph OMA.R45

/-- All `k`-subsets of `[start, start + rem)` made of allowed vertices (bitmask), as increasing lists. -/
def subs (allowed : Nat) : Nat → Nat → Nat → List Nat → List (List Nat)
  | 0, _, _, acc => [acc.reverse]
  | _ + 1, 0, _, _ => []
  | k + 1, rem + 1, start, acc =>
    (if allowed.testBit start then subs allowed k rem (start + 1) (start :: acc) else []) ++
    subs allowed (k + 1) rem (start + 1) acc

theorem subs_spec (allowed : Nat) :
    ∀ (rem k start : Nat) (acc : List Nat),
      (∀ x ∈ acc, x < start) → acc.Pairwise (· > ·) → (∀ x ∈ acc, allowed.testBit x = true) →
      ∀ L ∈ subs allowed k rem start acc,
        L.length = acc.length + k ∧ L.Pairwise (· < ·) ∧ (∀ x ∈ L, x < start + rem) ∧
        (∀ x ∈ L, allowed.testBit x = true)
  | rem, 0, start, acc, hlt, hpw, hal, L, hL => by
    simp only [subs, List.mem_singleton] at hL
    subst hL
    refine ⟨by simp, List.pairwise_reverse.mpr (hpw.imp (fun h => h)), ?_, ?_⟩
    · intro x hx
      rw [List.mem_reverse] at hx
      exact Nat.lt_of_lt_of_le (hlt x hx) (Nat.le_add_right _ _)
    · intro x hx
      rw [List.mem_reverse] at hx
      exact hal x hx
  | 0, k + 1, start, acc, _, _, _, L, hL => by
    simp [subs] at hL
  | rem + 1, k + 1, start, acc, hlt, hpw, hal, L, hL => by
    unfold subs at hL
    rw [List.mem_append] at hL
    rcases hL with hL1 | hL2
    · split at hL1
      · rename_i hst
        have hlt' : ∀ x ∈ start :: acc, x < start + 1 := by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · omega
          · exact Nat.lt_trans (hlt x hx') (Nat.lt_succ_self _)
        have hpw' : (start :: acc).Pairwise (· > ·) :=
          List.pairwise_cons.mpr ⟨fun x hx => hlt x hx, hpw⟩
        have hal' : ∀ x ∈ start :: acc, allowed.testBit x = true := by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hst
          · exact hal x hx'
        have hres := subs_spec allowed rem k (start + 1) (start :: acc) hlt' hpw' hal' L hL1
        refine ⟨by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hres.1,
                hres.2.1, ?_, hres.2.2.2⟩
        intro x hx
        have := hres.2.2.1 x hx
        omega
      · cases hL1
    · have hlt' : ∀ x ∈ acc, x < start + 1 := fun x hx => Nat.lt_trans (hlt x hx) (Nat.lt_succ_self _)
      have hres := subs_spec allowed rem (k + 1) (start + 1) acc hlt' hpw hal L hL2
      refine ⟨hres.1, hres.2.1, ?_, hres.2.2.2⟩
      intro x hx
      have := hres.2.2.1 x hx
      omega

/-- Variable of the edge `{i, j}` with `i < j` (graph6 column order). -/
def ev (i j : Nat) : Nat := j * (j - 1) / 2 + i

def pairBitsAux (x : Nat) : List Nat → Nat
  | [] => 0
  | y :: ys => Nat.lor (bit (ev x y)) (pairBitsAux x ys)

/-- Bits of all pairs of an increasing list. -/
def pairBits : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.lor (pairBitsAux x xs) (pairBits xs)

theorem testBit_pairBitsAux (x : Nat) (ys : List Nat) (w : Nat) :
    (pairBitsAux x ys).testBit w = true ↔ ∃ y ∈ ys, ev x y = w := by
  induction ys with
  | nil => simp [pairBitsAux]
  | cons y ys ih => simp [pairBitsAux, Nat.testBit_or, testBit_bit, ih]


theorem pairBits_of_mem : ∀ (L : List Nat), L.Pairwise (· < ·) →
    ∀ x ∈ L, ∀ y ∈ L, x < y → (pairBits L).testBit (ev x y) = true
  | [], _, x, hx, _, _, _ => absurd hx List.not_mem_nil
  | z :: zs, hpw, x, hx, y, hy, hxy => by
    rw [List.pairwise_cons] at hpw
    unfold pairBits
    rw [testBit_lor]
    rcases List.mem_cons.mp hx with rfl | hx'
    · rcases List.mem_cons.mp hy with rfl | hy'
      · omega
      · simp [(testBit_pairBitsAux x zs _).mpr ⟨y, hy', rfl⟩]
    · have hzx := hpw.1 x hx'
      rcases List.mem_cons.mp hy with rfl | hy'
      · omega
      · simp [pairBits_of_mem zs hpw.2 x hx' y hy' hxy]

theorem ev_lt_of_lt {i j j' : Nat} (hij : i < j) (hjj : j < j') (i' : Nat) : ev i j < ev i' j' := by
  unfold ev
  have h1 : j * (j - 1) / 2 + j ≤ j' * (j' - 1) / 2 := by
    have hm := P17Glue.column_mono (show j + 1 ≤ j' by omega)
    have hs := P17Glue.column_succ j
    unfold P17Glue.column at hm hs
    simp only [Nat.add_sub_cancel] at hm hs
    omega
  omega

theorem ev_inj {i j i' j' : Nat} (hij : i < j) (hij' : i' < j') (h : ev i j = ev i' j') : i = i' ∧ j = j' := by
  rcases lt_trichotomy j j' with hj | rfl | hj
  · exact absurd h (ne_of_lt (ev_lt_of_lt hij hj i'))
  · unfold ev at h; exact ⟨by omega, rfl⟩
  · exact absurd h.symm (ne_of_lt (ev_lt_of_lt hij' hj i))

/-- The edge assignment of a graph on `Fin 24`. -/
noncomputable def asg (G : SimpleGraph (Fin 24)) (k : Nat) : Bool := by
  classical
  exact decide (∃ i j : Fin 24, i < j ∧ ev i.val j.val = k ∧ G.Adj i j)

theorem asg_ev (G : SimpleGraph (Fin 24)) {i j : Fin 24} (hij : i < j) :
    asg G (ev i.val j.val) = true ↔ G.Adj i j := by
  unfold asg
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨i', j', hlt, he, hadj⟩
    obtain ⟨e1, e2⟩ := ev_inj (Fin.lt_def.mp hlt) (Fin.lt_def.mp hij) he
    have : i' = i := Fin.ext e1
    have : j' = j := Fin.ext e2
    subst_vars
    exact hadj
  · intro h; exact ⟨i, j, hij, rfl, h⟩

/-- Clause family: for every allowed `k`-set given by `subs`, the clause saying that its pairs are not all
of colour `c` (`true` = adjacent). -/
def family (allowed k : Nat) (c : Bool) : List (Nat × Nat) :=
  (subs allowed k 24 0 []).map (fun L => if c then (0, pairBits L) else (pairBits L, 0))

theorem family_sound (G : SimpleGraph (Fin 24)) (allowed k : Nat) (c : Bool)
    (hP : ∀ S : Finset (Fin 24), S.card = k → (∀ v ∈ S, allowed.testBit v.val = true) →
      (∀ x ∈ S, ∀ y ∈ S, x < y → (G.Adj x y ↔ c = true)) → False) :
    ∀ cl ∈ family allowed k c, validCl (asg G) cl := by
  intro cl hcl
  unfold family at hcl
  obtain ⟨L, hL, rfl⟩ := List.mem_map.mp hcl
  have hspec := subs_spec allowed 24 k 0 [] (by simp) (by simp) (by simp) L hL
  have hlt : ∀ x ∈ L, x < 24 := by simpa using hspec.2.2.1
  obtain ⟨S, hScard, hSmem⟩ := list_to_finset_fin hspec.2.1 hlt
  have hcard : S.card = k := by rw [hScard, hspec.1]; simp
  have hall : ∀ v ∈ S, allowed.testBit v.val = true := fun v hv => hspec.2.2.2 v.val ((hSmem v).mp hv)
  have hnot : ¬ (∀ x ∈ S, ∀ y ∈ S, x < y → (G.Adj x y ↔ c = true)) := fun h => hP S hcard hall h
  push Not at hnot
  obtain ⟨x, hx, y, hy, hxy, hne⟩ := hnot
  have hbit : (pairBits L).testBit (ev x.val y.val) = true :=
    pairBits_of_mem L hspec.2.1 x.val ((hSmem x).mp hx) y.val ((hSmem y).mp hy) (Fin.lt_def.mp hxy)
  have ha := asg_ev G hxy
  cases c
  · -- clause (bits, 0): some pair adjacent
    have hadj : G.Adj x y := by
      rcases hne with ⟨h, _⟩ | ⟨_, h⟩
      · exact h
      · cases h
    show validCl (asg G) (pairBits L, 0)
    refine ⟨by simp, ⟨ev x.val y.val, Or.inl ⟨hbit, ha.mpr hadj⟩⟩⟩
  · have hnadj : ¬ G.Adj x y := by
      rcases hne with ⟨_, h⟩ | ⟨h, _⟩
      · exact absurd rfl h
      · exact h
    show validCl (asg G) (0, pairBits L)
    refine ⟨by simp, ⟨ev x.val y.val, Or.inr ⟨hbit, ?_⟩⟩⟩
    cases hv : asg G (ev x.val y.val)
    · rfl
    · exact absurd (ha.mp hv) hnadj

end P17Glue

namespace P17Glue

open Finset SimpleGraph OMA.R45

def p17w : Nat := 0xd18bd18ba3168c74634668da3d1d1a6b77

def blockUnits : List (Nat × Nat) :=
  (List.range 17).flatMap (fun j => (List.range j).map (fun i =>
    if p17w.testBit (ev i j) then (bit (ev (7 + i) (7 + j)), 0) else (0, bit (ev (7 + i) (7 + j)))))

def pUnits : List (Nat × Nat) :=
  [(bit (ev 0 1), 0)] ++ (List.range 5).map (fun k => (bit (ev 0 (2 + k)), 0)) ++
    (List.range 17).map (fun k => (0, bit (ev 0 (7 + k))))

def Tmask (m : Nat) : Nat := 3 ||| (m <<< 7)
def Rmask (m : Nat) : Nat := 124 ||| ((m ^^^ (2 ^ 17 - 1)) <<< 7)

def F (m : Nat) : List (Nat × Nat) :=
  blockUnits ++ pUnits ++ family (Tmask m) 3 true ++ family (Rmask m) 4 false ++
    family (2 ^ 24 - 1) 4 true ++ family (2 ^ 24 - 1) 5 false

theorem unit_pos (G : SimpleGraph (Fin 24)) {i j : Fin 24} (hij : i < j) (h : G.Adj i j) :
    validCl (asg G) (bit (ev i.val j.val), 0) :=
  ⟨by simp, ⟨ev i.val j.val, Or.inl ⟨by rw [testBit_bit]; simp, (asg_ev G hij).mpr h⟩⟩⟩

theorem unit_neg (G : SimpleGraph (Fin 24)) {i j : Fin 24} (hij : i < j) (h : ¬ G.Adj i j) :
    validCl (asg G) (0, bit (ev i.val j.val)) := by
  refine ⟨by simp, ⟨ev i.val j.val, Or.inr ⟨by rw [testBit_bit]; simp, ?_⟩⟩⟩
  cases hv : asg G (ev i.val j.val)
  · rfl
  · exact absurd ((asg_ev G hij).mp hv) h

theorem isClique_of_pairs {G : SimpleGraph (Fin 24)} {S : Finset (Fin 24)}
    (h : ∀ x ∈ S, ∀ y ∈ S, x < y → G.Adj x y) : G.IsClique (S : Set (Fin 24)) := by
  intro x hx y hy hxy
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · exact h x hx y hy hlt
  · exact (h y hy x hx hgt).symm

theorem fam_true {G : SimpleGraph (Fin 24)} {k : Nat} {allowed : Nat}
    (hno : ∀ S : Finset (Fin 24), (∀ v ∈ S, allowed.testBit v.val = true) → ¬ G.IsNClique k S) :
    ∀ cl ∈ family allowed k true, validCl (asg G) cl := by
  apply family_sound G allowed k true
  intro S hcard hall hpairs
  exact hno S hall ⟨isClique_of_pairs (fun x hx y hy hxy => (hpairs x hx y hy hxy).mpr rfl), hcard⟩

theorem fam_false {G : SimpleGraph (Fin 24)} {k : Nat} {allowed : Nat}
    (hno : ∀ S : Finset (Fin 24), (∀ v ∈ S, allowed.testBit v.val = true) → ¬ Gᶜ.IsNClique k S) :
    ∀ cl ∈ family allowed k false, validCl (asg G) cl := by
  apply family_sound G allowed k false
  intro S hcard hall hpairs
  refine hno S hall ⟨isClique_of_pairs (fun x hx y hy hxy => ?_), hcard⟩
  rw [SimpleGraph.compl_adj]
  refine ⟨ne_of_lt hxy, fun h => ?_⟩
  have := (hpairs x hx y hy hxy).mp h
  cases this

theorem blockUnits_sound (G : SimpleGraph (Fin 24))
    (hblock : ∀ i j : Fin 24, 7 ≤ i.val → i < j →
      (G.Adj i j ↔ p17w.testBit ((j.val - 7) * (j.val - 7 - 1) / 2 + (i.val - 7)) = true)) :
    ∀ cl ∈ blockUnits, validCl (asg G) cl := by
  intro cl hcl
  unfold blockUnits at hcl
  obtain ⟨j, hj, hcl⟩ := List.mem_flatMap.mp hcl
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hcl
  rw [List.mem_range] at hj hi
  let a : Fin 24 := ⟨7 + i, by omega⟩
  let b : Fin 24 := ⟨7 + j, by omega⟩
  have hab : a < b := by rw [Fin.lt_def]; simp [a, b]; omega
  have hb := hblock a b (by simp [a]) hab
  have e1 : (b.val - 7) * (b.val - 7 - 1) / 2 + (a.val - 7) = ev i j := by
    simp [a, b, ev]
  rw [e1] at hb
  split_ifs with ht
  · exact unit_pos G hab (hb.mpr ht)
  · exact unit_neg G hab (fun h => ht (hb.mp h))

theorem pUnits_sound (G : SimpleGraph (Fin 24)) (h01 : G.Adj 0 1)
    (hA : ∀ y : Fin 24, 2 ≤ y.val → y.val < 7 → G.Adj 0 y)
    (hX : ∀ y : Fin 24, 7 ≤ y.val → ¬ G.Adj 0 y) :
    ∀ cl ∈ pUnits, validCl (asg G) cl := by
  intro cl hcl
  unfold pUnits at hcl
  rcases List.mem_append.mp hcl with hcl | hcl
  · rcases List.mem_append.mp hcl with hcl | hcl
    · rw [List.mem_singleton] at hcl
      subst hcl
      exact unit_pos G (i := 0) (j := 1) (by decide) h01
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hcl
      rw [List.mem_range] at hk
      exact unit_pos G (i := 0) (j := ⟨2 + k, by omega⟩) (by rw [Fin.lt_def]; simp)
        (hA _ (by simp) (by simp; omega))
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hcl
    rw [List.mem_range] at hk
    exact unit_neg G (i := 0) (j := ⟨7 + k, by omega⟩) (by rw [Fin.lt_def]; simp)
      (hX _ (by simp))

end P17Glue

namespace P17Glue

open Finset SimpleGraph OMA.R45

/-- Clause of a record: 0 block unit, 1 vertex-0 unit, 2/4 not all adjacent, 3/5 not all non-adjacent. -/
def clauseOf (k : Nat) (L : List Nat) : Nat × Nat :=
  match k with
  | 0 => if p17w.testBit (ev (L.getD 0 0) (L.getD 1 0)) then (bit (ev (7 + L.getD 0 0) (7 + L.getD 1 0)), 0)
         else (0, bit (ev (7 + L.getD 0 0) (7 + L.getD 1 0)))
  | 1 => if L.getD 0 0 < 7 then (bit (ev 0 (L.getD 0 0)), 0) else (0, bit (ev 0 (L.getD 0 0)))
  | 2 => (0, pairBits L)
  | 3 => (pairBits L, 0)
  | 4 => (0, pairBits L)
  | _ => (pairBits L, 0)

def sortedB : List Nat → Bool
  | a :: b :: t => a < b && sortedB (b :: t)
  | _ => true

theorem sortedB_pairwise : ∀ L : List Nat, sortedB L = true → L.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [a], _ => List.pairwise_singleton _ a
  | a :: b :: t, h => by
    simp only [sortedB, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := sortedB_pairwise (b :: t) h.2
    refine List.Pairwise.cons ?_ ih
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact Nat.lt_trans h.1 (List.rel_of_pairwise_cons ih hx)

def wf (m : Nat) (r : Nat × List Nat) : Bool :=
  match r.1 with
  | 0 => r.2.length == 2 && sortedB r.2 && r.2.all (· < 17)
  | 1 => r.2.length == 1 && r.2.all (fun y => 1 ≤ y && y < 24)
  | 2 => r.2.length == 3 && sortedB r.2 && r.2.all (fun v => v < 24 && (Tmask m).testBit v)
  | 3 => r.2.length == 4 && sortedB r.2 && r.2.all (fun v => v < 24 && (Rmask m).testBit v)
  | 4 => r.2.length == 4 && sortedB r.2 && r.2.all (· < 24)
  | _ => r.2.length == 5 && sortedB r.2 && r.2.all (· < 24)

/-- One clause of colour `c` over a sorted list of distinct vertices is valid unless the list is a clique of
that colour. -/
theorem list_clause_sound (G : SimpleGraph (Fin 24)) (L : List Nat) (k : Nat) (c : Bool)
    (hpw : L.Pairwise (· < ·)) (hlt : ∀ x ∈ L, x < 24) (hlen : L.length = k)
    (hP : ∀ S : Finset (Fin 24), S.card = k → (∀ v ∈ S, v.val ∈ L) →
      (∀ x ∈ S, ∀ y ∈ S, x < y → (G.Adj x y ↔ c = true)) → False) :
    validCl (asg G) (if c then (0, pairBits L) else (pairBits L, 0)) := by
  obtain ⟨S, hScard, hSmem⟩ := list_to_finset_fin hpw hlt
  have hcard : S.card = k := by rw [hScard, hlen]
  have hnot : ¬ (∀ x ∈ S, ∀ y ∈ S, x < y → (G.Adj x y ↔ c = true)) :=
    fun h => hP S hcard (fun v hv => (hSmem v).mp hv) h
  push Not at hnot
  obtain ⟨x, hx, y, hy, hxy, hne⟩ := hnot
  have hbit : (pairBits L).testBit (ev x.val y.val) = true :=
    pairBits_of_mem L hpw x.val ((hSmem x).mp hx) y.val ((hSmem y).mp hy) (Fin.lt_def.mp hxy)
  have ha := asg_ev G hxy
  cases c
  · have hadj : G.Adj x y := by
      rcases hne with ⟨h, _⟩ | ⟨_, h⟩
      · exact h
      · cases h
    show validCl (asg G) (pairBits L, 0)
    exact ⟨by simp, ⟨ev x.val y.val, Or.inl ⟨hbit, ha.mpr hadj⟩⟩⟩
  · have hnadj : ¬ G.Adj x y := by
      rcases hne with ⟨_, h⟩ | ⟨h, _⟩
      · exact absurd rfl h
      · exact h
    show validCl (asg G) (0, pairBits L)
    refine ⟨by simp, ⟨ev x.val y.val, Or.inr ⟨hbit, ?_⟩⟩⟩
    cases hv : asg G (ev x.val y.val)
    · rfl
    · exact absurd (ha.mp hv) hnadj

end P17Glue

namespace P17Glue

open Finset SimpleGraph OMA.R45

theorem pairs_clique {G : SimpleGraph (Fin 24)} {S : Finset (Fin 24)} {k : Nat} (hcard : S.card = k)
    (h : ∀ x ∈ S, ∀ y ∈ S, x < y → (G.Adj x y ↔ true = true)) : G.IsNClique k S :=
  ⟨isClique_of_pairs (fun x hx y hy hxy => (h x hx y hy hxy).mpr rfl), hcard⟩

theorem pairs_indep {G : SimpleGraph (Fin 24)} {S : Finset (Fin 24)} {k : Nat} (hcard : S.card = k)
    (h : ∀ x ∈ S, ∀ y ∈ S, x < y → (G.Adj x y ↔ false = true)) : Gᶜ.IsNClique k S := by
  refine ⟨isClique_of_pairs (fun x hx y hy hxy => ?_), hcard⟩
  rw [SimpleGraph.compl_adj]
  refine ⟨ne_of_lt hxy, fun hadj => ?_⟩
  have := (h x hx y hy hxy).mp hadj
  cases this

theorem rec_sound (G : SimpleGraph (Fin 24)) (m : Nat) (hK : G.CliqueFree 4) (hI : Gᶜ.CliqueFree 5)
    (hblock : ∀ i j : Fin 24, 7 ≤ i.val → i < j →
      (G.Adj i j ↔ p17w.testBit ((j.val - 7) * (j.val - 7 - 1) / 2 + (i.val - 7)) = true))
    (h01 : G.Adj 0 1) (hA : ∀ y : Fin 24, 2 ≤ y.val → y.val < 7 → G.Adj 0 y)
    (hX : ∀ y : Fin 24, 7 ≤ y.val → ¬ G.Adj 0 y)
    (hT : ∀ S : Finset (Fin 24), (∀ v ∈ S, (Tmask m).testBit v.val = true) → ¬ G.IsNClique 3 S)
    (hR : ∀ S : Finset (Fin 24), (∀ v ∈ S, (Rmask m).testBit v.val = true) → ¬ Gᶜ.IsNClique 4 S) :
    ∀ r : Nat × List Nat, wf m r = true → validCl (asg G) (clauseOf r.1 r.2) := by
  rintro ⟨k, L⟩ hw
  rcases k with _ | _ | _ | _ | _ | k
  · -- block unit
    rcases L with _ | ⟨i, _ | ⟨j, _ | ⟨_, _⟩⟩⟩ <;> simp [wf, sortedB] at hw
    obtain ⟨hij, hi, hj⟩ := hw
    let a : Fin 24 := ⟨7 + i, by omega⟩
    let b : Fin 24 := ⟨7 + j, by omega⟩
    have hab : a < b := by rw [Fin.lt_def]; simp [a, b]; omega
    have hb := hblock a b (by simp [a]) hab
    have e1 : (b.val - 7) * (b.val - 7 - 1) / 2 + (a.val - 7) = ev i j := by simp [a, b, ev]
    rw [e1] at hb
    show validCl (asg G) (if p17w.testBit (ev i j) then (bit (ev (7 + i) (7 + j)), 0)
      else (0, bit (ev (7 + i) (7 + j))))
    split_ifs with ht
    · exact unit_pos G hab (hb.mpr ht)
    · exact unit_neg G hab (fun h => ht (hb.mp h))
  · -- vertex-0 unit
    rcases L with _ | ⟨y, _ | ⟨_, _⟩⟩ <;> simp [wf] at hw
    obtain ⟨hy1, hy24⟩ := hw
    show validCl (asg G) (if y < 7 then (bit (ev 0 y), 0) else (0, bit (ev 0 y)))
    have h0y : (0 : Fin 24) < ⟨y, hy24⟩ := by rw [Fin.lt_def]; simp; omega
    split_ifs with h7
    · by_cases hy : y = 1
      · subst hy; exact unit_pos G (i := 0) (j := ⟨1, hy24⟩) h0y h01
      · exact unit_pos G (i := 0) (j := ⟨y, hy24⟩) h0y (hA _ (by simp; omega) (by simpa using h7))
    · exact unit_neg G (i := 0) (j := ⟨y, hy24⟩) h0y (hX _ (by simp; omega))
  · -- triangle in T
    simp only [wf, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hw
    obtain ⟨⟨hlen, hs⟩, hal⟩ := hw
    exact list_clause_sound G L 3 true (sortedB_pairwise L hs) (fun x hx => (hal x hx).1) hlen
      (fun S hc hm hp => hT S (fun v hv => (hal v.val (hm v hv)).2) (pairs_clique hc hp))
  · -- independent 4-set in R
    simp only [wf, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hw
    obtain ⟨⟨hlen, hs⟩, hal⟩ := hw
    exact list_clause_sound G L 4 false (sortedB_pairwise L hs) (fun x hx => (hal x hx).1) hlen
      (fun S hc hm hp => hR S (fun v hv => (hal v.val (hm v hv)).2) (pairs_indep hc hp))
  · -- K4
    simp only [wf, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hw
    obtain ⟨⟨hlen, hs⟩, hal⟩ := hw
    exact list_clause_sound G L 4 true (sortedB_pairwise L hs) hal hlen
      (fun S hc _ hp => hK S (pairs_clique hc hp))
  · -- independent 5-set
    simp only [wf, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hw
    obtain ⟨⟨hlen, hs⟩, hal⟩ := hw
    exact list_clause_sound G L 5 false (sortedB_pairwise L hs) hal hlen
      (fun S hc _ hp => hI S (pairs_indep hc hp))

end P17Glue

namespace P17Glue
open OMA.R45
def h2_0x8c5b_chunks : List Nat := [
0x10600005505202504c04502901e02402300304b04601f05a1a90f50f40f107a04500003001602c00603b03402d03703301512912112a07f03000005305000800900603503400a05a1a70f60fd0790fd00000600300d00b05c05a00505d05b00c0f00f20f307405a00004901504b04601f02102001708108412e08400002c02403102903b03a03203903301f12513213308312500005d00c06001f06205b03d04203f02009109609715915900005d00c06001f06205b03d04203f02008808d08e14708d00002d00603202c0240550520250f70fb1a91d30000240090550530260670660691381371c71b209f1d200001301100700200a00900601200f00412211b1201b81d100005202505505302600a0090061be1bf1201d000001301100700200a00900601200f0040f80ea0f61a307300005202500a0060050030550260530500080091be14013e1bf1a70d507500005d05b00c04901504b04601f02102001707407607a10010000003600c03701503903301f021020017073075079100079,
0x5d05b01c01a00c06105f03807407210507200003903304b04601f04e04d04408b08c14a08c00005703c06405905104f00206205b03d0ee0ef0eb07b05900003e03c0070ed0ea03e00000900201b01900704103d01a0ea0ec0770ea00006406305404805805704e06205b03d02f02a00f05104f00210a10210907b1ad0eb05800004e04703f04101a04001506205b03d05f05e01d08412f08208008513008500003f00e04403e03503603300c15909415715809009000001100700200600d00a03f03e01401300e01200f00400904101a04001506205b03d05f05e01d15214c15012d12712c12b11d1c011608208008513012700000900201b01900704103d01a11b11d08211d00001301100700200901200f00412812d12211b1161c012d00001c01a03603300c03803501b07c07d12d12d00004101a04003d01505f05e01d09409315b09400002e02b05305000805605102c17d17e0cc02800000900603503400a03603300c12012807d12800004d04c03a03802804a04601a106104078,
0x3301f06306104d0400ce0cd07107006f0d007100005d05b01c01a00c05f05e01d06b06a0ce0ce00004003d01506d04404000003703304904601504e04d04406c06e0cf04400004901504a04601a05f05e01d07907207b07607810010310000004e04703f06306104d06205b03d10110807b07b00002a00f02f02b01000202402300305105505202506105c03406205b03d04e04703f1ad1b00da11414f07907210608e1191b10fe10007b10105c0000530500080670660681bc19a09e08e00005305002e02b00805605102c1bc1bb12604100005602c04f00205405101102f02a00f14613d1441ca1ca00007910610600006205b04001504103d01a05f05e01d08e08908a1481480000500080550530260240230031a71aa13f0ff00002f02a00f01801701404904601505903b0790430721ad0580ff07601800005401105605102c02f02a00f0fa0fc1ad03b00001301100a00600900700201200f00414214013c1c810500004404303b06205b04103d01a06105f03807910707b077105043,
0x11f13100000a00900610005305000805a0f616a07000001301108501200f00400300100705104f00207105200a00900610005305000807d12012211b17a0c10c20c315e05a0f616a07d00000500108504f00205605102c02200402402300307105302605505202500a00900610007d11e11f11a0700c30cc17b0c507c19d19c0f607d00003202c02701102402300310002f02b0100fb0f90f116b07c00005000800200110005505302602502200402701108503202c02402300307102f02b01005d05b07e19a0f10e919d1671251230cb0c517f07d00001301100910001200f00403e0f816607e00000300100900705104f0020710530500080c10c20c317e05b00000a00900610005305000805a0f619a05d00000500305200a00902d02c00610008511e15e05a0f60f707007000001c01a03603305d05b00c06105f03808507c07d07e13108500000600505202505505302603202c02300307102702401110002f02b01011e11f18019d0cb0c50f916b07000002102001706005b04b046039,
0x1102402310000300200107101200f0040530500080ca0c90c815e16c17b1240f90f10c119616a03e15e00002f01002e02b00801301100908517f17d12201f00004f00205401105605102c08507d11c1241260ce04b04d02100002d02c10000a00600708505405102702401301100905000805505302600300200107102502200405a0f60f704012012211b0390cd0ca0c90c816a16d0c10ce17b1250cd00005605102c0850cd07d1260cd00000500300a00902d02c00607102e02b0080c40c60c716903900002d02c00607113104b0c70cd00002e02b00805605102c08505d19912604000003202c02701102402300310002f02b0100fb0f90f119b0ce00002a00f02f02b01000300200107117c17f0c104b00005605103202c0240710550520250cc0cb16c04d00003202c02402300310002e02b0080fb0f119906f00000f00705104f01201300902701105502605305000803202c07100200110002f02b01002502200402402300308517a0c10c20c307015d0f80f916d16a0cb0e917f197,
0x200108512612512106a03d1800cb0c504407c16805a15d19712211a05b15d00004f00205605102c07102f02a00f0c30cc16803d00003202c02402300307102f02b0100cb0c516b0440000540510270240110710550520250ca0c918006a00000500a00902d00605505202503202c02300310005405102702401107101200f0040c40c60c715e19c0fb0f90f107c0390ca0c903e01719606b00000500a00902d02c00605505202502200405401108500300110002f02a00f05305000805104f0020710d00c40c60c715e06007c19c1971240e903e17c16a0c30600000540510270240110710250220040550530260ca0c901706319716d03e06000003202c02701102402300310002f02a00f0fb0f90f119803903e06300005405101301100908505505302612412218101700000a00902d02c00610005a0f60f703915e0000540510270240130110090250220040030020010710d00ca0c90c815e17b0700c10d000005405101108513107d1240d0000013009055052025022054051085027,
0x250220040c40c60c715e07c15d01f11e11f11a19706005915d00002d00605505205602c05405101110002502200402f02a00f00900700300200108512612512119c0590fc0fa19716811b11a05b15d00005405102702401301107102a00f00900700300200108502f02b01002502200415d0cf06e0ca0c90c815f19811b11a0ce19b05b05a16706e00002702401108512301715f00002702401301108501200f00400300100900700207103d15f12312206e1660c10c206d06e00000a00910002e02b00805505202500600500308505a0f604419918011e06e00002a00f00900700300200108503202c02407102f02b01002502200419815f11b11a0cb0ce19b05b16705a15f00004f00205405101108502f02a00f11c1241980cf00002f02a00f00900700300200108506d19811b11a05b06d00002701301100903202c02407100600500300200108502502200412312201705b0cb11e11a07c19706d00005605102d00605505203202c02402307102f02a00f012025022004013011009003,
0xa00902d02c00600500302e02b00814014113e1860cd00001300905405102702401105505302614214414318a06b00005402702402d02c07105104f00205505302601301110001200f00400a00900600500308502e02b0080210ca0c90c815f0cd0c40c715e06b16011c0630d016d03e0f819612011e17d16000000900700300200108507116011b11a02816000005505302602402300301301110002e02b00801200f00400a0090060850630d016016d11f03e0f817d19612016000005602c05405101110002f02a00f0590fc0fa1980d000005602d02c00605505302600900700208505405101110001200f00412612512118111b06b0590fa19606b00005605102d02c00608506e0cd12612512106a0cd0000550520250d00cd0ce16c0cd00000600502402300300200108511e11f11a0d00d000004f00205401105605102c00600500308515d06e07d11c12412613111e0cd02102100005602c0540510111000590fc0fa06e06e00000a00902d02c071006005024023003002001085,
0x5505202500600500308505305002e02b00805605102c12412312219c11e1c41c315605f00002402300200100600500302502200414f14b14e1ac03700003202405605102c0550520251551561b115b00002f02a00f05104f00200600500308505305000809206115b01d0371c203314d11e1af03803300005405101301100908505505302612412219d01d00002f02b0100371c503300002300302702401108502f02b01011f1231c503715b0000540510270240110550530261541531b206100002402300300200105505302602f02a00f05405101114f14b1b21c215403700000300200110002502200405a0e919703800003202405605102c0550530261551561b209200008502402300200100600500302502200411414f14b14e1c111400006103805f05e01d03703301515915c15b09201500000300200108713b10c10c00000908709013709000000600502402300308708502502200413e13f10c1b910c00004203f02001c01a03603300c06105f03808d14808c147086087149087,
0x4f00215615414d13a13a0000530080500091000871cc19f0dd19f00006900608707106706506805209d0b409b1b51b500006706606802c00910008702e09e0e00dd17417400002502200402702401107107e1670c90200000510871ca13a13a00000500300a00902d02c00607102e02b0080c40c60c70bb18e08d00000300100900705104f0020710530500080c10c20c316a1490000060050240230030020010870250220041051ca14813e13f13b1c914700005305000808e1a714800005405102702401115415304205f00010003202405605102c00900700300200108505305000803705f0fc0cf08c1551560420d011b11a1c408c0000270240130110090850550530261231221c704200002502200402702401108515c0860d019712308c00000900700300200108502e02b00811b11a1c308600001200f00400900700300200108502e02b00805f05e15c19611b11a1c305f00000a00900600500308502e02b00812011e1c315c00002d02c00615115b05e000054027024013011009,
0x110070020091000710c80c20a507e0a500004f00205602c05405101107102f02a00f0660650670c30cc0ca03d17c09807900005401105602c05104f00208702f02a00f06706606814414613d1a51ba09e04900005305000806d1cc06306c00000600502402300300200108702200405505202506706506813e13f13b1b918909b06d00019f06306000001301100a0090060871421400dd0dd0000850020010240230030710250220040ab0c10c517b15d00005401105602c05104f00208714414613d11211200001200f00406606506707e17a09807d00004f00205602c05401105108507102f02a00f0c30cc0ca0b117c13100005305000806806506918f18709d06300000700200910008701200f00413c0dd1a30dd00006606506701200f02502200402702401107102009817a17b0c903600000300100900705104f0020710530500080c10c20c30b918f0b90000850240230031000530500080d30f11c403703700004f00205108708502f02a00f11c1121ba11200005602c054011051,
0x2e00802f02b0100670660681010621a61bd09e10100003202402d02c00608705505202514514118906200006606506802c08707102f02b0100990b71a810100005505302606806506919210309d10300001301100a00600900700201200406706806606902f02a00f02e02b00802c08714214013c1a309e0a01ba1ae13910800005305001301100a00900700201200f06706606802410008702200405505202500500308502d02c00602e02b0081cc14214013c1a309e0df1d11b91ce11e1151511c307200000a00600900700205505202501200f00402410008706b10314013c1891a30df10300005505302603202c02410008702e02b00818a1450df1a610300005000806806506905505302603202c02410008702f02b0100dd0a519207b1cc09d18a06b1450df1a807600000600502402300308705202505505302606806506913e13f1891cf09d07b00003202c02701102410002f02b0101551530e71b00780001000270240110710a70c90440a70000530500081cc063063000013,
0x19207909a0c110309d0721a81451ce1b315109b15c17b07200006706606802410008702209e0df1b30720000550250520241000871891630df10300001301100700200907108701200f0040c80c20b51830b50000530500080680660691a71cc0a010800000502402300300700200907108705505202502202d02c00613e13f1890b30790c20b507b19117615106d15c17600005502605305000806606506919216a09a07900000600502402300200105505202500301301100901200406706606506802f02a00f02e02b00802c08707107907610313e13f13b1890b310807b1420b51a309e0991ba1690b707600005302605505201301100900700207102d02c00601200f02e02b0080650670660690250220041921910c80c21511661ae09809f17b15c10800001300700201206702502200402f02a00f00a00900600500308502702401106606506802c08707102e02b0080721081030c80c216609817b17c12011e1011430fe0990b71a610300005505202500608708506218904110d0fe,
0x1200f00405305002e02b00806706606802408702d02c00605505202505401105110007114214013c1031a31af1ae09e0df1511ce1be1760ca0a903d17600005505202506806506907218919109d17600000a0090060710850550530260c60ac18107200000500300a00902d02c0060710670660650690550260530500080510851000720c40c60c707c19207610e10303909809a1811af0d907c00003e0dd10300002402300308705505302606806506906313f1cf18a09d07600004f00205405101107102f02a00f0660650670c30ca17c07c09807c00005006910004f05602c05405101102f02a00f05505302606606506700908502e02b00800600502402300200100307108702502200407603e0591af09f0e20720c30cc0ca13117c1c70980ad16910e10813e13f13b0b318407200001301100a00600700200908708514214013c10e1d110e00001301100a00900705302606600300200107106902f02b01003202408705505202d02c00606706506802502200417610814214013c0b5,
0xbd13e18304900000500a0090060550260240230030850530500080710670650690c40c619217611f1c402809c1060000550530260670650691811c709c17600003202702302405401105602c05104f00208700500300a0060710091000850550530260670650690fb0f90f10d70a707817614414613d1120b80e10da0c40c61920340d51c718109c0da0000530500081af07903400005000806900a00705202500908502d02c00210006606706506805505302602a02f02b01001107100600500308701200f0041011af09f1c712011b1801c60491ba0980ad1510e209e09b1491921c21a80bd13e1830da00005108710002f02a00f0590e11a50e10000091000850550530260670650690d50a51c718119209c10100004f00205602c05401105107108702f02a00f0c30cc0ca0b81850b800000900705104f00100210000600502402300308708505505302606806706907c11b11c11a0d21c70d11761b313e13f1d01cf0a11760000530500080870851cc1bc10b1b300001300a009007002,
0x3202c02701102408502f02b0101551531171c51a000000a02d02c05502606505305001000900700208501107110002f02a00f06606806706901202e02b0080060050030870c40c60c718f16d0bb09809a1af06115b0d31c502817f11b10e0a61ba09e0a11a01cb13e0bb00005602c0540510111000fc0fa0e10e100001301110008503202400500300a00902d02c00607105502606905305002f02a00f02e02b00806706506803e0f80d50dd04915510108a0890c40c60c707218f18109c1c408610c1ba18609b08a0000520250550530260660650670a516c18109808900005605102c1000fc0e108a00002300302408505305000811f1171c410100002402300305502606706506905305005605102c10002e00802f02b0100870851061010a511f1921c40d109c05b17e0200490fc05e0bd1cb1bd10b04900000600502402300307108702502200413e13f0b31840bd00000208506706606506802f02a02e02b00801107100600500308701200f0040e10491a505e11309e0991ad1bb,
0xe60cd1620bb00000700200908507102f02a00f0c20ad17c15b00002300302408507102f02b01011f0af17f0af0000500080550530260240230030851c41c711f08a00003202c02701102407102f02b0101551530be19004900008501301110002e02b00800a0090060710d105e04903e0f80dd0bb18e0c60a50bb00007106505505202501000602402300300200108502f02a00f02e02b0080680670690be09c1b117f11511f11a10c1ba1cb0a10bb00005505302602407102f02b0101b20610be19004900006606506702605505201301100908505305000800200102c07102f02b01000600502402300308710002502200408a0bb16c0980490141811800c811e1c40d11151af15b0e90a317f0a81a21bd13e13f0db1a41a200006600608708506806706902e09e10d0a10b51a21a200002402300305000805505302608510011f1011c41b20d101400000a00605202502402300308506606506905505302601301100900700207101200f00412011b18011f1a01b209a1920c80c217a049,
0x250670680660690260090070020871631451411a909e0a01b613c0b516300002f02a00f0010090070020870030851001631ba03b13b13c0d310816300006606706506802f02b01005200600500308709e09b18816313e16300006905305008510002e00802d02c00606606706506802f02b01002402300300200108702502200418f09a16a0d30e91c317f1511a216203b09e09b1880cd13f13b1a404300002a00f02f02b0100030020010871ba1bd13b03b0000130090270240110550530260030871001421430631aa0db16200003202402d00602c0870550520251451411391ce1a200000700200908505502606606506900600502402305305000800308710011b0d510e15b1b218f06309a13e13f16a0450db04500005405605104f03202702402307100a00700200902a00f02605505202502d02c00606606905305000800308502f02b01006706506801110008701214414613d1120e11a20cb0c90c50bb04908a12011b0d51ba1b209e0af1c615108d15b18f09a16a0d317f1c509b,
0x80060050240230030870671000550530260680650690cb0c90c50490af1630d10430451b203e0f80dd0a506318f10313e13f09c1d31cf17409d17400005602c05405101110000700a00900607101200406606506702b01002f02a00f0030020010850590fc0fa1030c20c616609817f17c11a04300005305006706506901000500200100308510002f02a00f02502200402e02b00802d02c00618f09c17f11e11a0d310c17c0630b91031ac1ae15110300005110000a0090070850060050240230030020010870220040550520250670660681630590d908a12011b10e15b06313e13f13b1a41be09e16300005104f0850130110091000060050240230030020010870520550530260670680660690250220040451c711c16303e0f80dd0a506313e13f13b1a91cf09e0a01b905e15c16300000a0090060710c60a50a500000700200a00607102f02a00f0650670130090270240110870550530260680660691b20430c20c617c0981631421431aa1cf0a016300003202402d02c006055052,
0x1a310109e18109c15c0861b816200000600500200108702502200406806706606902f02b01002402300308506313e13f13b0db1a41b009e09f1d01c511f16200003202701301100910000500200108705302606506805505202502d02c00607106706606902e02b00802402300308504315515316203e0f80d50dd06313e13f13b0db18a1a909d09e09916c0c708d1b709f1c315c08611f10c1b700002f01001200f02c10008706706506902400202e02b0080250220040060050030851b01ab0e01b709c11711317d1b911e1b700002606706606506905305000300110000a00900702e00802d00607105104f00208505505202503202c02408702f02b01016d09809a1af0d30e91620db06314013c10e17d0280c711c1031a91451381cd16200006706606506802f02a00f09e0991ba06210300000600502402300200100308710002502200413e13f13b0db1a40db0000550530260660650690760dd1b216d09a04300001301100910003e0f80dd0dd00003202c027071085013011009050,
0x108502502200411e11f11a17b04500001005002702401105104f00208505505202501200f00402d02c00617817915311c19117a15115c17800005305000800308510002f02b0101af05e0610d31c51630000030010850530500080870021000670650680660690e90590d21af0ff09f09a0e209e0990a016e16e00002200405505202516716c05904300002f02b01002c07101200f00417f0bf15c08617a07600005505302605401105110006606506700500308700a00600900700208501200f0040d11b20590fa0d91660981b713e1b312011b17a1b700001200f0250220040270240110871721a31a41431b700006706606506805002502200402402300308709e09917218413f17200001301100a00600900700208714214013c0b50b500005305000805602c05401105110002402300308506706506907118f1b70590fc0fa0d916207610e17608a11f09c02816200003202c02702401301100a00600900700208706606805505302606706506901200f00415515316214214013c10e,
0x520250660650681b30410d91451410621a909906b00005305005605110002e02b00803202402d02c00a00608505505202502f02a01200f0040680650690870130110090711af0fc0d91ae1b31551511391201911ba17a09d06b0c81ba00001300a00600900700208705305000805405101110001200f00414214013c0dd1031af0590fa1a310300000900704f00208505005505302605605110002e02b00802502200402d02c00611b11c0d21131b30dd0b51af1810fc1011ae1ac15110100000300200108713b0bd07600001301100a06606506702f02b01002c07100900705104f0851000060050240230030020010870250220041620c80c20c60a50b504309804517f0a80760d10b716e11b11c0d21b313e13f13b1721a416e00001200f00400a00900600300200105305000808708517a12016e13b1cc04110b16e00002c0870710b70620b700003202e02b05305000802408502202c08707116e1b71551171ae0db1cc10b13804116f0b716e000076178076000006005024023003002,
0x705104f00208505305000811b11c1c41ba00005401105110007101200f0040590fa0a916610300000100500305605110003202402d00600900708505505202505305002e02b00806506902c07100208706706606802a0bb17416e0c10c40430980a304507606b1031771631ba0fc0d91ae1c41551511a211b10e1911cc1a609d0bf13409e17017700006606506902e02b00805505302603202c02409a17710e0b51c319215517700006806606905605110002e02b05305000803202402d00602c00900708502502200402a0020871cc1080a00590fc0d91a61c41451411390b711b1a417713417700000902e02b05000803202c0240510851000550530260660650690d50a51c31c41550d919205e09a10300005605110002e02b00803202402d02c0060250220041630590fc1ae1551511ac1ba00000a00908505305005605110000208702e02b00802502200402d02c0060d11011031cc10b06b1200d517b1af1ba1a00590fc1341ae1ac15106b00005108510003202402d02c006087055,
0x1551531c51700000520250550530260680660691c603b1aa1cf0a002000003202c02701102408708514514311003b03b00000600500300200108505505202511e11a1c613107d00002d02c00615108d1740000240230710060050020010030851000530500081031740c50490af16e11e11a0d310c07d1311af10808a10e16e00006500a00908505505202d02c02f02b01001101200f1000060050240230030020010870670660680250220041ba17f13109808a07e12010e1631c61511c50e61660e91080ff13e13f13b09e1b916e00006606506717416e09803e02017400005401105602c05104f00208714414613d0b80b800004504b1ba17400000502402300100308510001301100a00600900700208701200f00406706506816316e11e11f11a0d304510c10814214013c1b818309b16e00002f02a00f05000806500a0090851000060050240230030020010870670680660690250220040550530261ba13117c1c409812010e1670e91080ff13e13f13b09e0a01b91cf1a016e000009,
0x7102e02b00800300200105602c05405101110002f02a00f09809c0200c40c618e16505e0e90fc0fa16802000005305000802f02b01000200110002402300307102502200410307e0920611af1900e90c516702000000200110002f02a00f06606706506900308500a00900607105305000811a0d317c09809c0ab1650c60a51031af0ab00002e00801301100902f02b01005605102c10016518e0f805e16b0fc16500000a07100600502300200100308502a00f03206606506701301100902f01005305002e02b00805605102402c08710016e0c40c617402011e11f11a0d310c07d13117c15509818e1b50cd1630f80dd16b1cc1860fc1380e01d316300005605110001301100900700201200f00402f02b01006706606803202c0240870550520250390fc16310814213c1b818809e1451a916300002b01006606506700607105305000800908505602c05405101110002f02a00f1ba17f1310980ac1c40d510e1700200590fc0fa16802000016302002000003202c02702401102f02b010,
0x220040660650670c906a1670980ab00000900700208502f02a00f02702401107110002502200411b1131ad19e1ca0c90a61671ca0000020850710aa05b19e00005401105602c05104f00208702f02a00f06806506919e18d14414613d1ca18509d1ca00000910008503202c02402300307105305002e02b0080670650690d50a50890cb0c517e18e09c02000004f05602c05405107101200400700100201300910002f02a00f0270110060050240230030530260550520250870850c30cc0ca0b802017a11b11a0d211319e0f80dd1ad1b315313e13f1cf1be10b0d200005000805302602f07101301100a00600900700202201200f00406606806506905505202502a03202c0240871af1b20610db18d1b30be14214013c16718309909d1a919e14519e00005602c05401102f02b01000900705104f0020850060050240230250220040030711000530500080da1770c30cc0ca0b81630d10ab02004b17f11b11c0d20c40c50761b31031670dd0a31af0da00006606706506900500a009006,
0x2501200f00402402307100900700300200108505305002e02b0080b01650ab16809818017a0c511b11a17e0a50b51ae1b30db16500000300100700207106706506905305000910008502e02b0080c10c207d09c16b17e0d510e1ae0630db16500000200100308510002e02b00811a0d310c1ae0630dd16b00005401105602c05104f00208714414613d0e10e100000707106706905505302601300900100308510005401105602c05104f00208702b01002f02a00f0660650680d20b01650c10c207d09c0be06a1b203e0f80dd02011a0d310c06016b14414613d1881a509906000000200100308510005305000816511a0d31af03e0361650000530500080030020011000201af0610e916516500008503202c0240710550520250b00cb1800b00001ca1651650000030010090070020710530500080c10c218f07d0000240710670650690550520250be09c1800be00001200f00406606706506905505202502f02b0100240230030710ab17a09809c16c1900c5165000027024011071025,
0x19f0c410b18e1bf09d14518619f00005505302617619217600000500300a00902d02c00602e02b0670650690500080530260270240110710550520251650c40c60c717418e09c1a117117e18116b0c90490e11b11a100000908500300200110005605102c08702e02b0080680650690d510e1ae0e90db0631461cb18609d17100005405107100308502e00801300910002f02b0100550520250270240110ca0b81a10d31ae03e0f80601b01b11531a100001300910008505505202502702401102f02b0101a103e0f80d50dd0601b31b10db1531b01a100002e02b0030020011000550520250530500080240680650690850871ae0e90db0600611b11711a11cc13810b09d1d00cd1a100001301100a00600900700208701200f00406606806706905214214013c1b809e0a11a11a100000700201301100908708506806506901011b1131b310514210b09d1711710000540110511000710fa0a903d0600000540110511000710600590fa0e11650ca03d0a916500002f02a066065067055052,
0x2402d02c0060550520251551511c602000002701110000600502402300300200108705505202502201200f0040670650681640f90f10e70a71081c613e13f13b08d1be18417a09b16400000300200110005000806806905302603202c05505201200f06606506700908502502200402e0240710870ab0e90db1cc0a01aa1451381c608d17a0980ad1671640b61640000060050240230030870670660680851080ff13e13f09e1d00ab00005906016500000908500200110005000808705302606805505201200f0660650670250220040240230030711ba1c40d510e1af0f10e90db1b21cc1381aa09e1be0b417a0981670c50491a100000500300a0090060710870c40c60b40cd0b400002702e02b00800910008504f00205602c0540510110710660650240230030870550530260680670690d11181a10f90f10a70781ae03e0d50a50dd1760c30cc0ca0b803d06009819f1b313f1bf1cf0a119f00000200100600500307108505505302606806506903202c02408702e02b00811a10c045,
0x16d0ab0980a309a0d31791790000230030241000f10e716e1b510807907616400002410010e03608a0e70360000110850710ae0170ae00005305000800308501301100a00900602f02b01003202402c1000870550520250d21640d80da08612205f1c40d310c0ab1421400bb1cd1450e01a90bb0000680660690871000a01d21d30bb00001301100905305000200100308510002e02b0080660650691641221c411a0d30ab1b50b515d18e16909a16400000500300a00900607102e02b0080660650690c40c603918e09a1b500006606506907d14909a16e00008510005305000800300100900705104f0020710da0360ab0d30e90db1ba1c41640c10c20c306316400001300a00600900705305000800300200102701101200f00406706606802c08505505202502f02b01002408714214013c10e1c408a11a10c1531b809e1111a91cd13803600003202c02701102300302410005505202500900708505104f0020710fb0f90f10e70a704208a1c611b10e08d1641080c307d07b0d2000032,
0xd80bb0f90f10e70a716e0d21b508a0761800790ad0ae00001301100905305008510002e00802a00f06806506902f02b0100060050030710da08612205f1c40d310c16e1cb0ae18509d1900c415d0ae0000270240130110090710c90c80ae0ae0000060050230030870500080250220040850270240130110090710550530260660650670bb16e1b50d213e13f1011ba1c41b91221720c90c806a16d0980bb00002f02a01200f00406706506818517a09b17200000300200108511a10c10100000700200908507101200f00411b0ad17a0e000002e02b0080680660691cb1a60a00d200000300200102e00806602a00f01110002f02b0100680650690e90db1cb0a01a50e60a60a319018809d0bb0000020010060050240230030711000250220040c10c40c50a31670a300002e02b00806806506918e18609d0360000270240130090110711000550530260c90c80a616d0a600005405102702401301100902c0550530260670710660650690030851000500bb0ca0c90c80ae0da0d8036164,
0xd217200005305000300200108502e02b0080660650691b517210e0b51c411a15d18e16909a17200005405602c05104f00600502402300308705305000802502201301100908506706606801200400210002f02a00f0ab14414613d0b80d216e13e13f1011ba1c41b912209e1c01720e20a61a517200000905305000200108502410005605102c08702e02b0080060050030710bb0ae0d50a50dd1c408a11a10c0e71791461cb0360c415d17900005305000806806606902405505202502d02c0060871cc0a01381a91410b403615d17900005605102d00603202c0710660650670550520250241000cc0c70cb0b01800da09804216c0e70bb00005405602c05104f00a00605000800100308502f02b01006806908702502200400210002702401301100907105505302606606506717914414613d0b80ae14010e1c408a11a0d310c1530e716e1cd0a01381a40e20bb0c90c818116d0980ae00002f02a00f06806506918518d09d0bb00002c0270110230030241000550520250090850710ae,
0x300200108705505202502200406706506808a1c610e08d1701640c30b817b10813e13f13b1be18409b16400005505202500908507109505605102c08716e1800ad0341640761460d216400005605102c0710550520250950cc0b018017017000001c00c04a04601a04e04703f15901509408f09515a09500003202c0270110240230031000090850710530500080200860330fb0f90f107804208a0ad1701af07917215d0ce17000000910008502f02a00f03e0d519817000001301100a00900610005505202506606506717003303e0f80f608c16c0980330000530500080660650670550520251af03305a09816c03300000a00902d00610005302605505202505605102c08717219c0380f60f70e401d19d1c617010e10c1080d214617000000a00900600500308505305000812011e1c417900000a02701110002d00603202405202506606506705502600908507105305000805605102c08702017905a0f60f70e41c61530e71720cc0c70cb0b018008609816d0b50ad0ab1c414610c,
0x1301100900700208702a00f05305000806606506802f02b01014213c10e18519a09910c1a80e200004f05602c05405107106706902502200400209510002a00f08505305000801301100908702f02b0100660650680460201181700c30cc0ca0b817b1a209c18c0e219816812219a10c15d1081421a818809919800005505202506706506919118009c17000005401105605102c08502f02a00f0550520020951000670650690250220041241261311980ce16e1910e204509c1c104600005401105605102c0851b51641241261121310ce10c15d1080790b516400016404616400002d02c0060710c71b51b500005605102c0710460cc17004600005202506706506905502600908507105305000805605102c08718009c1920b50ad19a10c1080d214604600004f00205405101107102502200406706506905305002e02b0080c30ca0b817b09c17019a10c15d10818e0b517000001301100908502e02b00800300200108712210e0e010818e13b0bd17000009505104f071006005024023,
0x2606606506919216d09a0460000061000950130110090710140da10e0e407c0b816e1640c80e003400005104f00208505505302606606506911c11203b13107c0b519216d09a03b00003202c0270110240230030710cb0c90c50af0af00005202505505302606606506919116d09a1640000870550530260680660690ff1cf0a007c00003202c09505305000802300302701102408510002f02b0100fb0f90f10a70781af0e212511f1230d719b0e200006904f05405605102c08509502502201301100a00600900700208701200f00406506706606802f02b0100e209f17211c12412611207c13116e19817b06d10814214013c1b809b09e0621a80e20000061000710390a419800000900705104f0030020010850530500080e211b11c11a19a0e200000500300a00902d00604f00207109505401105605102c0851641511980c40c60c70b40390340c30ca0b81a20e21241261310e20000950240230030020010870250220040550530260680670690200e210813f13b1b91cf0a10e2000,
0x16e0c60b517b06d1080b100004f00205401105605102c08509505a03411c12412613103817717700005505202509506706606919c17209f03400002302702405302600300110001300900700207106606506905505202505401105605102d02c00602f01002e02b00809508708512511f1231a01b20af1100b105a0e90db03403b04616c0c80c20b50e009a0791911441461121511bd08a1cb10b03b00005104f07100a0060090070020870220040550520250660650680c30b816707914013c1841a909903b0000550530260680660691aa1cf0a007900002f02b0100670650681bd18809b01400000a00902d02c0060710950550520250680660690c60c71740b40460b81ce1a90a003400000500300a00902d02c00605401102f02b0100510850710530500080950340c40c60c70790ca0b817f07c0b110e19a0140b100003b03403400002300303202c02701102408708502f02b01013f1451431101bd11000005305000801301100907103419a10e07c0b816e0460c80e0034000055053,
0x19d11b08f00005505302606606506710e0b519d16d09815900004f05405605102c08501301100a00600900700201200f06706506802502200402408709502f02b01011c12412611217b06d10814214013c1b809b1840621381cd03f00003202c0270110240230030710950cb0c90c504904900000500300a0090060710530500080660650690c40c616a18f09a0b100003202702402300304f05405605102c08501301100700208702f02a06706801200f00400a0090060710530500080660650690b10cb0c90c509411c12412611213101516e14214013c17c1b809b1830c616a18f09a09400002d02c00605202509510005502600900700208501200f0040530500080670650690340f70e41981c60d101d19d11b10e0150b816e0e017a18f09c09400002402300308707c10813f01500002d02c0060520250950851000550530260240230030870b10340f70e41981c60d117019d0b810e07c10813f0b100004f00205401105605102c08500a00900607102502200411c124126112131046,
0x2a00f05505202503202c0240870c60c70b418e17219c0d31710c30ca0b81a11220d603709c1b302814213c0d81a303d09909e1851be1450d600002c1000850950da1a10d819f1a100006606506705505302609502c10008516d09815f1810da1710d817100004f00205401105605102c08502502200409511c12412611219713116217200003202702409502d00610004f00205401105605102c0851770941551530491721b50b10f703411c12412613117700007104f00205401105605102c0851d10c30cc0ca0b817211c12412613117200002d02c0061000550530260670660690950340f70ab10e19d09f17217200000600502402300300200108705505302602502200406606506802e02b0081080ff0ab13e13f13b0bd01d19d1840e00991690ab00005202d05401105602c05104f00200600502402300308706706506802502200405505302609508510016e03f0341800f715908f14414613d0d213e13f10118409b1b91d11ba19d0d11d10000550530260090070020851080ab06d,
0x61000710a415e15e00000900700300200108505505302606706506911b11a1ba18109c0d600002e02b0080e21ae05a0db0a319e0be0381a100003202402d02c0060951551510201700e200000308510005a0db0a30d30be19e19e0000540510110710ca1651650000550520250660090070020710670650690530500081800980430c207d06c09c10e1c419e00000900700300200108502502200405110007105305000809511b11a1ba19e1b31670b50a917618f0be0be00005602c0510851001260d90cf0cf00005000805505302600300110004f00205401105605102c0850250220040950e203b1770921af1b206105a0e90db0a30490d61a111c1241261970da03b00000308510005505202506606506719c0d31a116c1800981a100004f00205605405107106606506701301100902502200409502c1000850c30cc0ca0b81671a109812217b0371ca1b30d80b501f1a100000a02d00602e02b00800304f05405106909507101301100900700210008501200406506706606802f,
0x9508708505209b10b18218200003202402d02c0060870850670650680d21451410621d009b0d200006906606506702200410005505202502701301100902f02b01005305000802409502d00602c08708509f19e0980b91670e41c615306c06d16815d1c412210e1c51cc0d21381411111d01c500000300200108511a1ba06c00001301100907102f02a00f06d06c0c80b51680d20b716800002e00801301100900700208702a00f02f02b01006806606906c16914213c0b71a51cd0a006c00000300109508507102e00801301100900700208702f02b01006706806606902a0c10c20b90aa16906c06d0b00b714213c1a809e0a01b40b900000500a00902d02c00607106502502200402e02b0670660690030851000530500080c40c60c715e18f0d609a19716909f0db0d31c406310e0d600000500300a0090060710500080250220040950550530260670650691a10c40c618f0d615e1971620db06310e03718109c03700002e02b00802c0850660650670951ae03902011809816215f162,
0x6506915b13e13f13b1011be17a1cf10e0b508a18f17e09c15b0000680660690870850220040550520250061000950a010b1a41c60e417a00006505305006806606902e00803202402d00605505202502f02b01002c08708509517a04409a18f0b51cc0a01a61451411391be19011110b05f08608a15b15b00000900700300200108505305000809505a1c517a11b11a1ba17e1b30b517a00002502206706606900308510005305000801200f00400900700207119709f0d31c404210e17a0630c217a0000250220040670660690031000530500080090850710be19709f0d31c410e0ad0631c500000900700300200108509506706506905305000811b11a1ba1b309c0b518f0be0000550520250370d61800e21c519e0b905a0a30380be03700000600502402300308705505202506706506813e13f1891be09b19e00001300a0090060870270240110950550520250670650680d214214010e0b51761531681891be09b0b900003202c02408709502f02b0101451381cd168000067065068,
0x16b1881a216b00002e00802d00602c09500300108501301100900700208702a00f02f02b01006606506815b0860aa1ae0441510201181a21661c511a17c14213c1a518809917c00005002e00800700207109506606506802a00f02f02b0100130090850270240110870550530260631cc1a60c210b09917c1881221431bf17c00006706905305002e00809508500610006606506805505202502f02b01002702401108716609c18f0b51cc1a610b0dc0991be18814316600000908507105a0d30d616608a10e0ad0630aa0000090070020711391c506308a0420c20e00d600000200100308510002502200411a0d31970d30000950070020710130110090851390631b30c21220e01c500005305000810e0b517e13900006902502206606506701200f0040be09c19707d09816616600000600502402300308705505202502e02b00813e13f1be05f1ae05a0db08600002d02c0060950550520250680670691510201ce0a105f000006005024023003002001087052025055026053050008067,
0x10e0b518908a19209d1ce1511b805a0f10a30be00002f01002e02b00809508510019b1ae0d11b80000530500080130110090710951cc0ad0c80e008a1b30be00005505302606806506919218a09d0ad0000130110090710ad0d61390c80630d60000090850710950be1b80630ad08a1b30ad00001301100a00600900700208701200f00405505202506706506814214013c1b818909b1b800000500300a0090060710c40c610606310e05f00002402310009500500300a00900607116b0f10a707805f0b90c40c606317610e0b900005505202502e02b0081800e21ae0b90b900000600502402300308702e02b00805505202513e13f1be05f1ae1b518019e05f00003202c02701100a0090060710950530500080670650690240230030020010870550520250370cb0c90c504917c0c61740b415e18f1c609c16b13f13b0861be1ce17a16b00001301100900708701200f05305000800300200108502502200406706906606506802f02b01009506314213c10e1a317e11a0d319704409f099,
0x30710240870950530260550520250670650681730631cc0c10c51bd1381a018a1bf18009b1bd00001301100700200910008501200f00412211b0d51960d500005302606806706506903202c02702401108705505202502f02b0101920420ad0a109c14514318015f0451251bd1bd00000600508702402300307105000805505302606806706506905213e13f0b30c504918f1cf09d0420a109c17317300000910008501200f00406c08a0420d519604200002600307108705305000805505202518a0b318f07b1a018019e0b300002300302702401108509512511f1231a01a000005605405102302702401108500502f01000307108705505202502d02c00610009502e02b00803b0590fc0fa0e10cf1650b912511f1231a00af1100be13e0d619b0da1981890b313907b1911510e41ae19b00002402300310005a0f10db0d600005505302606706506910e0b513908a19209c13900000200107100a00908705302606806506905505202502d02c00609502402300310005f0d60c10be140,
0x690530500081011c41a309c07d18f0761a30000710670650690530500080240230030020010850421a30a715f0c518f09c17e11f11a10c0a700005505302602402300308506706506907117619212511f09c05b02807615f00005505302602300302702401106708708502e02b0080660650690950a717619212511f12309c1bb0da10b1600ce1cb09a05e0a700002701107102f01006806706506902e02b05305000802d00609508503202c0240230031000cb0c90c518818f09d09c1cb17e15111f1bd0fb0f10a70a70000550520251b10341bd00003202c0241000fb0a702100000502d02c00601200f06905002300300200108505505302602701102e02b0080240710870650250220040670660680c40c70b418f1a309c17e11f11a1811010c91860b60991b902109e1a300000502d02c0060710500080240230030870550260680670650690531bd0c40c70b418f06313f1731cf04209d0a109c1751730000550530260850670650680491a018a1811d009b173000050008002001023,
0x10008702f02b0100fb0f10df1a813400002f02b01007106906802d00608502502200406606506700208709503202c02410002a07e10315d1880360b609d09915111804518c1bd0981340fb1931030000550530260680670691bf1cf0a11ba00003202702401105505206606506702502200400209502f02a00f02c1000850711551530491a007816116710319c03409817b0451ba1131b31ad0760d802803400000600502e02b0240230030020010870260220040530500080660680670650690550520250511000710c40b418e16113f13b1011bf1a41c409e09c16019c0a916100002406506902602c0530500080220040950670660680110870850550520250100511000711cc13803609d1bf11110b06c1c41970d316309e10f1a91610a916100005401105605104f00208703202409505505302602e02b00800500302d02c00607117314414613d0e10a71550491a01811a31cb0780890c40c703608900003202c0240230031000950fb0f107807800005505202508919c089000067065,
0x13f1cf1a90a00630000020010060050240230030710550520250660650690c10c40c519104309a1cc00001300a00900602302701108705305008500300200110006806706902e02b00803202402c0950710550520250c80c61150a513f1451430151cc0410e90a30a11c30140cb0bf19111500004b01401400000a00902d02c00608510002e02b00805a0f60f70d41991960000950550530260da0a50ce0d00791b211500002d02c00608509515111515c15100001300a00900610004f00205401105605102c08501200f00409519b03e0f80f60a50dd0d511811c1241261960da11800004f05602c0540510710060050020010530260870230030270240110850690550520950250220040660650680890c30cc0ca0b803404211810313e13f13b1cf1ba10b12511f1230af0da0ce1950a005e1b108d07e18409911800005000802300300200108505505302603202c0270240110870951cc1b310b11f11a1bf1451431341031bd17410300005605102c1000fc06011800003202c023003024,
0x2401108509505605102c1000631790bf0ca0b81b313e13f1ba1cf1230da0ce1600590fc0600bf0000550520250680660691a91b10a016000009505405605104f00202e00800608708505505206903202c02701102402300310002f02b0100250220040670660650680bf1b314414613d0e11bb10d01510619109c05b0430fb0f90f11341a818409e0991600bf0000520250550530260670660691150210af0a51b119d09f01500002402300308700700200a00900607105202505505302606706606913f15f0c20c60a50bf0210af1ba0e11b119d09f0bf0000270240110851230af0af0000270110240230031000f90f102102100005505202502402300305305000809508510019107b0e10430f106f1af0d10bf0000550520250660650690431b109a04300011510615f15f00003202c02402300307102e02b0530500080670650690cb0c517d18f09c11500004f00205405101108509500600502402300308705302605505202506806606911c1241121310da0ce0d01b11151cc06313e,
0x1891a409e09b09906e1d000005502606905305002502200406606506702e02b0080dd01518109c07d18f1670a309819918f00001300a00900608705602c05405110005505302600300200107106706506902702401108502502200402e02b0080950bf1421400dd19b0da0150140590fc0fa0e10cf17915f11505f1391921760c10a309c12316719906b15f00005505202503202c02707104f00205405101108502e02b0080950240230030871b11cc0461060cb0c911511c1241121c31601a213f01401400000a0090060710c60b501500017901510613910600002410009505405101108502106f0d70da1241761060b50da0000710240230030530500081000950540510110850ca0b806019b0f106f1af0d10da17912419b0000550520251000950540510110851b116006301d0d10da17912419b00005505302605104f00208519d01d11c13101d0000270240110851231100630000550520251ce16016000005605102c1000590fc060060000054071006005023003087055053026027,
0x1000f90780780000550520250540510110851d016c07212411206e07d0d606e00002300302702401108713f14316816800002d02c00500300608708514113e10d04107d00000500300a00902d02c00607108502e02b0080c40c60c70ac17d0ac00001301100a00908705505302600500302d02c00607108502e02b0081421400dd01516d0730d60c40c70ac17d06e00002402300308713f1680730000550520250660650681891a90990d600005202505505302607216c0d60dd01515918107200005401105602c05104f00600502402308705502609508505305000800300200110006e14414613d18f13e13f07319d0d11af0e90d60d60001000550530260660680670650690250220040a507318109909c18407d07300002e02b0080680670691bb1cb0a118f0000950060050240230030870550520250660650681b313e13f1891a909906e00005602c0540510111000950060050240230030020010870850550520250220040670660650680590fc0fa0e10cf07218f1b313e13f13b1d0,
0xd115c00005505302606706606818f0af0c01bf0a51aa19d09e1af00000500300a00902d02c00607102e02b0080670650690c40c60c717d18e09c06300005505202502d02c00600500308716c0631180d614113e18f18f00002300303202c02408713f14518f11800000a0090060871400dd0150630630000510951000e801801800003202c02701102402300307102f01002e02b0080670650690cb0c90c519017d09c0c000005202505505302616c0d606318115906300004f00205602c05401105109507102f02a00f0c30cc0ca0c018d18d00000503202c02702404f05405107101301100a00600900708701200f05205502606606506809508502502200405305000800300200110011803012011e15119615f1551530491a015c0ac16807806e0c30ca0b806013107e14214013c0dd1831a919d0990d11671af0e915100005302609505505206700300200108702502200406606506807d1bf1b31a909e13b01d18407e09907e00004f00205405101108511c124131131000027024011,
0x240870550520251421400dd1a913f1450b61801591c300002701102300302407108702f02b0100c90c50b61880b600000500a00902d00602e05000805202506606702300303202c08706806506905505302602f02b0100270240110710c40c60c70b418e17e1c319c0981a913f14514315c1cd0dd09d16d1880c915c0000550520250670660681be1a909e1a900002300303202c02408702e02b00813f1451cb03615c0000520250550530260670650681be18a09b1af00003202c02701102402300310002f02b0100520250550530260670650680fb0f90f10211b01b50dd1341be18a09b1c300002300303202c02702401108713f14514313413400002e00805103202c02701102402300302f02b0100950851001c311906315c1af0dd0150c018f0fb0f90f106f1b00d106f00003202c02300310002f02b0100660690270240110850550530260670650681181af0fb0f90f10211b009f0ce06f1230a51bf01718a09b1af00000a00902d02c00602e02b00809508510005a0f60f70401ae,
0x608705505302602e02b00819c1a909e1411aa1cb0a50360b000000a00900608705505202514001518f1a919c06f00000a00902d02c00610002e02b00806606506905a0f60f70701ae09a18f00005605108500a00902d02c02e00610009502701102402300307102f02b01006506806606905000805505302606f12612512118f05a0f60f71980401ae0b00e41110c90c50490210b619014709a0a016a1aa0b511100005505202501300906806606902702401110002f02b01002c08708518019e1481421051590a00f91340751a811111100002701102402300310000a00900608705505202506706506815c0b01c30f90f102113418019e18f1401be18909b18f0000670650680550530261481bf0a509b18a18f00005202502402307102c08506706606800600500308702e02b00805505302619c1c30630c50b61bf1a911109e13e1cb1aa0360a51c300002300303202c02702401108713f1451430b60b600005505202506606506718016c09806300001301100a00900602300303202c,
0x5505202519c06306300000500300a00902d02c0060710c40c60c703615900005602c05109508502f02a00f1261191c211100000600502402300300200105401105602c05109508502f02a00f11111e11f11a10c1741241261191c217400005200500300a00902d02c00607109505505302602e02b0080670650690270240110870250220040b00b715919c0630c40c60c71740b418118e1a909c1430731c117400003202c02701102402300310002f02b0100550530260670650680fb0f90f11341b01591bf0d20a518118a09b1590000550520251b51800d20d200000a0090060870530260670650680550520251400150dd1be1811b509b18915900000a02d02c05505202500609501300908706806606902702401110002e00802f02b01005a0f60f71981ae15d1800e40d21051420151590a018f0f918e1a80b70b700003202c02701102402300307102f02b01000a0090061000550530260670660680cb0c90c50210b619006f1bf0b00f60fd19d09e0b000005202506706606802d02c,
0x5302602d02c00500302e02b00800608709516c0d61aa14113e1cb1361b813600001301100910003e0f80d50d50000690660650680250220040550530260021000130110090710a00991ac18a0a20c80e01b800000a00902d02c02e02b00802702409500606901110005202501200f00406606506800208707105505302605a0f60f71981b81ae0f90a60e40ff0dc0a00de1891c80990b216d0e00b200000a00902d02c00610002e02b0080550520251b505a0f60f71981ae18f0d218006d06d00003202c02701102402300302f02b0100090070020710cb0c90c519018f0c20e018f00003202701102402305505202502d02c00600500308702e02b0080090070020711b50cb0c90c50210b619c1a914113e0b41cb0360c20e01b500005505202502d02c0060711591b519c0631a90c70b41b500003202c02701102402300310002f02b0100550520250fb0f90f11b00b71b50d218006d1b500003e0d50b700002300303202c08702e02b00802702401110013f1451cb1590630f9134159000,
0x2c00607104f00205405101108501200f0040730630c40c70b41af11c1241191c01cd1cd00016406311906300002300302702401108512511f12311011000004f00205401105109508501200f00411c1241191c01190000550520251641b11640000550530261aa19419400001301100700200a00600907109501200f0040c80c20c60bc18b19000005505302606606506816d18a09919400001301100909510001200f00403e0f80e51ab0f800002300303202c02702401108705305000805505202506500909510006706806606902f02b01001213f1451430731871cd1b109d0a10e509f0a01900a61941cd00005206606506702702401108705505302600909510002502200418119c1af09814307316d03e0e51ac1af00005602c05405104f09501301100700202402300308502f02a00f00a00900607105505302606606506815115615414d13a18d01817412012211b10e11106d12511f1a01100af1c20b20d50d71aa1360c618a16d0991360000240851000d70ce0d7000052025055,
0x490b60af0e81aa1cd11c1241191c01b116009f0cd03809916a1cd0000530260550520250670660681bf19c09e1cd00005602c0540110510951000260660690550520250220040870030020010850670650680530500080590fc0fa1ac0cf0e81bf1c60a109f1ce1970cd11a09b17e0e80001250af0af00005602c05401101200f0510951000260240230850670650530500080060050030020010870220040550520250680660691cd0590fc0fa1ab0cf0e814318a0d311f1a01cc17e09b1bc13e13b1a41ce0a01430000550530260670650681811bf09b0d300002300303202c02702401108705302605505202513f1451431101810d30e20731701c61430000060050710530500080680030020010850250220040660650670c418709b04111a0d31970390980d300002302701103202409502d00607105006608700300200110006706506805505302602e02b00805605102c08516d19413f1451431101cd15515605e0631cc0c71870990ff0e90d304109b18117d1261cd00000500302d,
0x500302d02c00607102e02b0660650680530500080c40c703917d09910c1a710c00006906705505202d02c00607102502200406606506800300200108705305000809c09b1910c70b40391b909913b1a71cd0000550530261810d30e10d70d700005505302618a0d30d300005401105104f05505202d02c00607101200f06606506709508705305000802502200400300200108514413d13a1c61700c70b40391c809810b19a1b911a0d700002300302702401108512511f1230d712300005401105104f08709502402308505205502602d02c00607101200f0650670680660690530500080250220040030020011001cd14413d13a0e111214312511f1a01100af1b116d1641cc0c70b40281c80980a019a1a40e914300005202505505302606606506719c0e804918116d0981430000550520250950851001b11c60d10e800005401105605102c08512412611211200003202c02402300307102604f00205405101108501200f0040550520250670690870660650680530500081430cb0c5,
0x180cf1ce1bf1c60a117500005000800300108706506706606805302502200405104f0020850ff09918713b10104009809e1751b911c17500004f00205405101108501200f0040530260550520250680650690e218011c1241191c015d18a1940781911ce09d18000002d02c00500300608710002e02b00814113e0dc1a60dc00002303202c00602410008705502606606805305000800300200107102502200408506706506913f1451a70dc0df16d0991870c115d17b04109c18215d00005505202500300200108505305000806606506818019e1481a711a15d0701870991800000540510111000590fa0180cf0e20d30e20000f810c1cd0001430e21680e200005605102c0951560180180000550520251c617014300008709010509000003202702402300304f00205401105602c01200f0040550530260510851001430fb0f90f10210781341230d711c1241261191121c018a10c0d90d010c00005505202502200210007106606506901200f0041cd10c19117b1490a209a1ab10c000,
0x1960ac1bc04d0590fc0fa1650181341ab1cc18717e09b04d00002402300300200110005505302607106606706506802e02b0081480f10e90a319d02809809b04d18604d00004f00205602c0540510110711750c30cc0ca06018d04504500000a0090061000f60f80f800008705202502402300310005505302618013f0b61681c604505a0f119d0e804500005000802408705505302602d02c00610001200f0040670650691a708e0df19d0e80f719818b04509c04500003202c02409515516816800005505302603202c0240230031001bf1aa0fb0f102107818018000005605102c09515618d18d00009508505505202502d02c00600500308702e02b00801200f0040670650691c610b1ce14113e0b41a608e18b04509c1800000550530261aa1801aa00005605102c0851261311310000550530260670660681bf19d09e18000000a00902d00603202c02402300307102e02b0080540510111000530260550520250680670691cd05a0f60f71980dc1800cb0c50490210b61691750590fa,
0xdb1bb18609b0db00005505302606606506718116d09807800003202c02701102402310005502600600500308506505305002e00802f02b0100670660680fb0f90f10210780d718103011e0ac19909816a1490761bb1a809e07600005505302600500608502402310000300108704f00205405101107101200f0250220040680650690451bf1aa03011e0ac10d0f10210781480d313b0c30ca1c918b18409d1aa00004f00205401105605102c00600500308505505202506806506911c12412611213111117511e1960ac07d0d90d00210781891911ce09d0d00001601940490d00000510851000d90d00d900002303202408704f00205401105602c00600500305108510013f1451680b613404d11c12412611213117511e1960ac1111640d90d004d00005605102c09515611111100005505302606606506704d0b80e118119d16d09804d0000270240111000f913413400003202c0240710cb0b60b600000600500308505602c05405101110001200f00405305000806706506804503011e,
0x250220041b116013e0b414818b0e909a16719600019607d16007d00005505302605401105104f00208709519416d14413d13a11205d1cd1640ac1cd00002d02c00610005505201200f06606706806506902502200405a0f71980dc05d1911c809809d05b18405d00005605102c1000530260550520250680650690fc0e116501818a10d10c05a1980dc1911ce09d10c0000550520250680650690ac07d1911ce09d10d00005602c05405101110002600500608502402307101200f05505206706506806606905305000802502200400300200108704d0d00700590fc0fa0e11650180451bf0d303011e19610d0c504902117e1ab1ce09b0a01871a413b0d300005401105605104f08709502603202402307105505202d02c00610001200f0660650680670690530500080250220040030020010851aa14414613d13a0b807619d0780cb0c50490db10c1c605a0f70dc0701c80980a117e1b911a07000000600508506605305000300200110002e02b00806706506803011e19617d09816a0e9,
0x7914119004118709b1a200003202702401110006702e02b00802d02c00605505202f02a00f06806606914b0870e309508502502200411a14f14e07c0fb0f91230ce09e1bb1411a21ce1c20a005c1b90ac0fe10d1c200014b14e0e305505302614f19419007c1b207c00005405101109514b15411111100000600500200100309508715002502200414f14e14b13e13b1351c913e00002402300200100309510015002502200414f14e14b05a0f10e90e31ac0e300014f11a14e14b00309508715014814713514700000600502402300300200108515009511e11f11a11411a00000600500309515014e14e00000300200109515014b14b00002402300309515014f14f00000700a01300909502402308504f05605405101107102d02c00610001200f05505200300200108706806506902502200413612714c1501521900900f80d312511f1a01100af12310c1cd0c30cc0ca0b813118d19605a0f71980dc14818b1ce13b09d18415000005505200600508701200f003002001100066065069,
0x14909d0c818305d00005505202514f14e0e305305000811a0660650671b11cc1c016a17e0981c000001301100700200a00900607101200f00414b14f14e0c80c20c618b0431c000001306901109505505302602e00811a06706606800700200a00907102f02b0100e302502200414b02d02c00610014f14e15204b06109f0e61c71250af1bb04609e0c20c61a818c0f70430e600003202702401110002f0100e306706606800a00907102e02b00811a14e14f02d02c0060850fb0f90211231a817609e0c61bb14312104b0000500e304f05405605102c08501301105505302609506706600700200a00900607102e02b00811a02502200414f14e14b0680650691481a711c12412613111104b1521cf0a00610210ce0ad09e0c20c61bb18c06209d06200003202701102402300307114f06902d02c00610011a01200f00414e14b0660650670e31c20cb0c90c502104b07d1c009c1a20f719804018b09814904b00005505202514f02d02c00608714b14e08511a0530500080670650681b1160,
0x60851200d50d500005401105605108702f01005005302614f06706506809510002e02b00811a05505202502d02c00608514414611218817e1c709b0d11bb19c12104b00005302606606905505202502d00607114f14e05605102c08711a02e02b00806706506819218b09a12516c0c70b417d1601461bb18609b18b00005505302614f02112313418b0b81311c71ba0e600005505302614f1761121cf0ad18b00005401105605104f00208709505305003202c02410006706606814f0e314e14b02e02b00811a06214414613d13a0b811219a0e618b0fb02112304b1a619009e0d71bb0300d700003202c02701102402300307102f02b01005202506706606905505302614f14b14e05d0cb0c90c50af18818b1b10e809f0db1c719018b00002d02c00610002e02b00802502214f0660680650690e301200f00414e14b0f71980dc1a61c909909d14918b18b00002d02c00610011a05202502214f14e14b0550530260e306806506901301100907101200f0041c00f71980dc05d1911c916d,
0xd700005502614f0130110090950e30240230030870660650680530500081921521c011207c0ff13f0991871c00000530500080e311a1c019a1c000000a00910004f00205605108505302606605505202d02c00607102e02b00811a06706506902502200414f14e14b03e0f60a50d50f80e61ac0281cc18b11c12611219719209a16c0c70b40ac17d16009c1101c116c00011a14f14e14b0250220040950851000af0b607d1c11970d119700003202c02702401107105505302614f18b0cb0c90af0b61c713e1ba04b18b00014f17611013e18b18b00013102802800014f14e1cc18b18b00004f00205605102c0710c30cc0b802802800001301100909514e14b1520f80f800002502200414e14b00909510005505302614f1ac0e50281670af0b61c71ba02800000514e02300303202408702e02b00805302614f06706506809510011a07105505202502d02c0060850c40b416013f1451100411861c709b0d102819c12102800014f14e14b02502200406606506918c16709a16700000a009,
0x2f0100e302e02b0080660650681441461a818609914400000a00601301100900700205302602200414e14b14f0950851000550520250d412012211b1271b209a0e80c80460af0b61c10790d111219c07900001301100700200a0090060710c80c20c60e00c800005505202514e14f0b813107911019c0e80e800002d00610004f00205605102c02502200414f14e14b00315007109506606506902e02b0080e30f71981c01880460c30cc18c0ba09a16909a00003202702402300307114f05401105605102c08702f01002e02b0080e30660650680cb0c90c50b616913e0791441461881a60991880000130110090070020710c80c20e01c000002300303202408702d0e306706606800610002e02b00811a14e14f05605102c0850d713f1451100b61481c00f71980401a609e0d41bb1431260d400005505202514f14e1b11c01c00000e311a0b813114814800000700200a00900607102502200414f14e14b1cc1c00c20c604318c1c000005505302606606506916d09a1c01c000013e0d7,
0x13117f1601d316a0980400400000500080e311a05505302614f09508510019a1c70d10d100014f0460b819804600001301100909514b14e15209009000004f0020540510110710c30ca13119819800000a0090061000f60dd0dd0000500080e311a14e14b08701301100905505302614f09508510019a1981101d21051520611c70d119800005505202d02c0061000e302502214f14e14b01200f0040680650691ce1600f719818c18309d19800000905302609508708505505211a02502214f14e14b01200f0040680650690211231341ce1371c710b1be0300ac18c18309d13700003202702410000a00601301100900704f00205605102c07105302609508708505505202502200414f14e14b06706506916c0790fb0f902112313413e0d712012211b1270c81c11700c30cc0b81311cf10b1be0b417b18c09c09c0000031500710950500080e314e05505302614f1920ba16a1441701121cf0ad17000002d02c00607105505202514e14f0c70b41441ce0ad14400005401105605102c087,
0x870660650680530500081940ff13f09918719400000200100600500315007109502502200414f14e14b0c10c40ba18c0c10000e305502606606506705305000811a00600500315007109502502200414f14e14b19a14701518116d09817e05b0c40ba18c18100003202c0241000fb12314918118100004f00205405101108511c1241111110000500080e311a05505302606606506719a1810981810000530500080e300315007109502502200414f14e14b16a0391490ba18c14900001300a00600900708702502200414f14e14b04f00205405101107109c14214013c10e0150dd0900400211231341c90ce0c30ca0b813113713c00002614f0540110560510850031500950680690530500e305505202506606506702d02c00607102e02b00811a1761921241261120ba09d0ce16a1890980c717d0ce00005502603202702402300307102502200414b06806905401105605102c08502f02b01014f14e1000530500080660650670e311a1b20460cb0c90c50af0b61c90a00d1124126112,
0xfc0e30550520250e116517e18a1400dd0901921761251101991ce09809d03918912500005405101109514b0ff15401815400002402300308711a0cf0530500081650e106706506818a13f1bc18709b18a0000fa0fc0ff0590cf0cf0000fc0ff1651650000ff0e10e10000540510111000ff0fa0fa00005605102c1000ff0fc0fc0000ff05905900005602c05405101109514b00a00900610002402300308711a05305000806706506813c15615413a18d1110ff0f60a50d50dd1bf0c117e18a13f1bc18709b0ff00005502605305000811a06706506813e18a1bc09b18a00002402300307111a0550260530500080670650680c50af0b617e13e1bf18709b1bf0000240230030710e305305000811a0660650671a70c50210b613e0ff19a14701516a17e0980ff00000a0060130110090850870e305305000806606506812012210e0c80ff16a1870990ff00000a0060130110090850550260530500080e306606506818112012210e0c80c116a19413413e18a1a70991a70000e3024023003,
0x690270660650680550520250e10b60af0cf02e02b00813e0fc0e302d02c00608712012212710e0c80f61c61cf1870a10991be1a61410a10000b613e13e0000270fc0e30fa0c10440270000c10b60b60000c10af0af0000240230030710c10c50c50000270240110710c10c902700000a00601301100908509505505302614f0e11541650c107b12012212710e0c80f61431cf0ad0c100002300303202c0240870530500e102e02b00814e14f0cf1651540660650680fc0e313f1451101871a614309903914300000a0090061000f60d50f600000700202502200414e14b07109516515414f05305000811a0e10cf00a0090061001250c20c60b518c0bc07b1bc09e0f60a507b00003202c02408714e14f0cf16515406706606802e02b00811a0fc0e31231451101a614309e03019909e0000670680650690530260cf1540550520e11650e30fc02502200414f14e14b0591cf0a109d1c71891230dc1ac16712300005000a0090060870530260cf02e02b00811a15414f14e066067068065069,
0x2d02c0060850dd00a1211210000550520250e10b60af0cf00a0951be00a00002e02b00811a0fc0e30dd0a10271990dd0000950870851ce02610b09500002706606506717e0980270000550530260a114f0af0cf1540901c70260000530500080a11650c511a0cf01517e17e0000550520251540b614f14e0e100a1ce1ce0001bf0900900001bf0dd0dd0001bf01501500000a0090060871bf14000a0000a10cf0c11650e101301100909514b14e1bf1ba1521901bf0000550530260af0cf0a10e10b614f1541c71ba1ba00000a01301100908509514e02614f1540530500c5165067]
def h2_0x8c5b_sel : List (Nat × List Nat) := [
  (0, [0,1]),
  (0, [0,2]),
  (0, [1,2]),
  (0, [0,3]),
  (0, [1,3]),
  (0, [2,3]),
  (0, [0,4]),
  (0, [1,4]),
  (0, [2,4]),
  (0, [3,4]),
  (0, [1,5]),
  (0, [2,5]),
  (0, [3,5]),
  (0, [4,5]),
  (0, [0,6]),
  (0, [1,6]),
  (0, [2,6]),
  (0, [3,6]),
  (0, [4,6]),
  (0, [5,6]),
  (0, [2,7]),
  (0, [3,7]),
  (0, [5,7]),
  (0, [6,7]),
  (0, [0,8]),
  (0, [2,8]),
  (0, [4,8]),
  (0, [5,8]),
  (0, [7,8]),
  (0, [1,9]),
  (0, [2,9]),
  (0, [5,9]),
  (0, [7,9]),
  (0, [0,10]),
  (0, [1,10]),
  (0, [2,10]),
  (0, [3,10]),
  (0, [4,10]),
  (0, [6,10]),
  (0, [8,10]),
  (0, [9,10]),
  (0, [0,11]),
  (0, [1,11]),
  (0, [2,11]),
  (0, [3,11]),
  (0, [4,11]),
  (0, [6,11]),
  (0, [7,11]),
  (0, [9,11]),
  (0, [10,11]),
  (0, [2,12]),
  (0, [3,12]),
  (0, [4,12]),
  (0, [5,12]),
  (0, [7,12]),
  (0, [8,12]),
  (0, [9,12]),
  (0, [10,12]),
  (0, [11,12]),
  (0, [0,13]),
  (0, [2,13]),
  (0, [4,13]),
  (0, [5,13]),
  (0, [7,13]),
  (0, [8,13]),
  (0, [9,13]),
  (0, [11,13]),
  (0, [12,13]),
  (0, [1,14]),
  (0, [2,14]),
  (0, [5,14]),
  (0, [6,14]),
  (0, [7,14]),
  (0, [8,14]),
  (0, [9,14]),
  (0, [10,14]),
  (0, [12,14]),
  (0, [13,14]),
  (0, [0,15]),
  (0, [1,15]),
  (0, [2,15]),
  (0, [3,15]),
  (0, [4,15]),
  (0, [6,15]),
  (0, [10,15]),
  (0, [11,15]),
  (0, [13,15]),
  (0, [14,15]),
  (0, [0,16]),
  (0, [1,16]),
  (0, [2,16]),
  (0, [3,16]),
  (0, [5,16]),
  (0, [7,16]),
  (0, [8,16]),
  (0, [9,16]),
  (0, [12,16]),
  (0, [13,16]),
  (0, [14,16]),
  (0, [15,16]),
  (1, [2]),
  (1, [3]),
  (1, [4]),
  (1, [5]),
  (1, [6]),
  (3, [2,9,12,15]),
  (3, [2,9,12,23]),
  (3, [2,9,14,19]),
  (3, [2,9,14,20]),
  (3, [2,9,14,21]),
  (3, [2,9,16,19]),
  (3, [2,9,16,21]),
  (3, [2,9,16,23]),
  (3, [3,9,12,15]),
  (3, [3,9,12,19]),
  (3, [3,9,12,23]),
  (3, [3,9,14,19]),
  (3, [3,9,14,21]),
  (3, [3,9,15,20]),
  (3, [3,9,15,21]),
  (3, [3,9,16,19]),
  (3, [3,9,16,21]),
  (3, [3,9,20,23]),
  (3, [4,9,12,15]),
  (3, [4,9,12,19]),
  (3, [4,9,12,23]),
  (3, [4,9,14,19]),
  (3, [4,9,14,20]),
  (3, [4,9,14,21]),
  (3, [4,9,15,20]),
  (3, [4,9,16,19]),
  (3, [4,9,16,21]),
  (3, [4,9,20,23]),
  (3, [5,9,12,15]),
  (3, [5,9,12,19]),
  (3, [5,9,12,23]),
  (3, [5,9,14,20]),
  (3, [5,9,15,20]),
  (3, [5,9,16,19]),
  (3, [5,9,16,21]),
  (3, [5,9,16,23]),
  (3, [5,9,20,23]),
  (3, [6,9,12,15]),
  (3, [6,9,12,19]),
  (3, [6,9,12,23]),
  (3, [6,9,14,19]),
  (3, [6,9,14,20]),
  (3, [6,9,15,20]),
  (3, [6,9,15,21]),
  (3, [6,9,16,23]),
  (3, [6,9,20,23]),
  (4, [0,2,3,4]),
  (4, [0,2,3,5]),
  (4, [0,2,3,6]),
  (4, [0,2,4,5]),
  (4, [0,2,4,6]),
  (4, [0,2,5,6]),
  (4, [0,3,4,5]),
  (4, [0,3,4,6]),
  (4, [0,3,5,6]),
  (4, [0,4,5,6]),
  (4, [2,3,7,9]),
  (4, [2,3,8,9]),
  (4, [2,3,9,10]),
  (4, [2,3,9,11]),
  (4, [2,3,9,13]),
  (4, [2,3,9,17]),
  (4, [2,3,9,18]),
  (4, [2,3,9,22]),
  (4, [2,4,7,9]),
  (4, [2,4,8,9]),
  (4, [2,4,9,10]),
  (4, [2,4,9,11]),
  (4, [2,4,9,13]),
  (4, [2,4,9,17]),
  (4, [2,4,9,18]),
  (4, [2,4,9,22]),
  (4, [2,5,7,9]),
  (4, [2,5,8,9]),
  (4, [2,5,9,10]),
  (4, [2,5,9,11]),
  (4, [2,5,9,17]),
  (4, [2,5,9,18]),
  (4, [2,5,9,22]),
  (4, [2,6,7,9]),
  (4, [2,6,8,9]),
  (4, [2,6,9,10]),
  (4, [2,6,9,11]),
  (4, [2,6,9,13]),
  (4, [2,6,9,17]),
  (4, [2,6,9,18]),
  (4, [2,6,9,22]),
  (4, [2,7,8,9]),
  (4, [2,7,9,11]),
  (4, [2,7,9,22]),
  (4, [2,8,9,10]),
  (4, [2,8,9,17]),
  (4, [2,9,10,11]),
  (4, [2,9,10,18]),
  (4, [2,9,11,13]),
  (4, [2,9,13,17]),
  (4, [2,9,13,22]),
  (4, [2,9,17,18]),
  (4, [2,9,18,22]),
  (4, [2,12,14,16]),
  (4, [2,14,15,23]),
  (4, [2,19,20,21]),
  (4, [2,19,21,23]),
  (4, [3,4,6,9]),
  (4, [3,4,7,9]),
  (4, [3,4,8,9]),
  (4, [3,4,9,10]),
  (4, [3,4,9,11]),
  (4, [3,4,9,13]),
  (4, [3,4,9,17]),
  (4, [3,4,9,18]),
  (4, [3,4,9,22]),
  (4, [3,5,7,9]),
  (4, [3,5,8,9]),
  (4, [3,5,9,10]),
  (4, [3,5,9,11]),
  (4, [3,5,9,13]),
  (4, [3,5,9,17]),
  (4, [3,5,9,18]),
  (4, [3,5,9,22]),
  (4, [3,6,7,9]),
  (4, [3,6,8,9]),
  (4, [3,6,9,10]),
  (4, [3,6,9,11]),
  (4, [3,6,9,13]),
  (4, [3,6,9,17]),
  (4, [3,6,9,22]),
  (4, [3,7,8,9]),
  (4, [3,7,9,11]),
  (4, [3,7,9,22]),
  (4, [3,7,11,15]),
  (4, [3,7,11,20]),
  (4, [3,7,20,22]),
  (4, [3,7,22,23]),
  (4, [3,8,9,10]),
  (4, [3,8,9,17]),
  (4, [3,8,10,12]),
  (4, [3,8,10,23]),
  (4, [3,8,16,17]),
  (4, [3,8,17,21]),
  (4, [3,9,10,11]),
  (4, [3,9,10,18]),
  (4, [3,9,11,13]),
  (4, [3,9,13,17]),
  (4, [3,9,13,22]),
  (4, [3,9,17,18]),
  (4, [3,9,18,22]),
  (4, [3,10,11,19]),
  (4, [3,10,19,23]),
  (4, [3,12,13,14]),
  (4, [3,12,14,16]),
  (4, [3,12,20,21]),
  (4, [3,13,21,22]),
  (4, [3,14,15,23]),
  (4, [3,15,17,19]),
  (4, [3,15,19,23]),
  (4, [3,17,19,21]),
  (4, [3,18,19,20]),
  (4, [3,19,21,23]),
  (4, [3,20,21,22]),
  (4, [3,21,22,23]),
  (4, [4,5,6,9]),
  (4, [4,5,8,9]),
  (4, [4,5,9,10]),
  (4, [4,5,9,11]),
  (4, [4,5,9,13]),
  (4, [4,5,9,17]),
  (4, [4,5,9,18]),
  (4, [4,5,9,22]),
  (4, [4,6,7,9]),
  (4, [4,6,8,9]),
  (4, [4,6,9,10]),
  (4, [4,6,9,11]),
  (4, [4,6,9,17]),
  (4, [4,6,9,18]),
  (4, [4,6,9,22]),
  (4, [4,7,8,9]),
  (4, [4,7,9,11]),
  (4, [4,7,9,22]),
  (4, [4,7,11,15]),
  (4, [4,8,9,10]),
  (4, [4,8,9,17]),
  (4, [4,9,10,11]),
  (4, [4,9,10,18]),
  (4, [4,9,11,13]),
  (4, [4,9,13,17]),
  (4, [4,9,13,22]),
  (4, [4,9,17,18]),
  (4, [4,9,18,22]),
  (4, [4,10,11,12]),
  (4, [4,10,11,19]),
  (4, [4,10,14,18]),
  (4, [4,10,18,19]),
  (4, [4,11,12,13]),
  (4, [4,11,12,20]),
  (4, [4,11,15,19]),
  (4, [4,12,14,16]),
  (4, [4,12,20,21]),
  (4, [4,14,15,23]),
  (4, [4,15,19,23]),
  (4, [4,16,17,18]),
  (4, [4,17,18,19]),
  (4, [5,6,7,9]),
  (4, [5,6,8,9]),
  (4, [5,6,9,10]),
  (4, [5,6,9,11]),
  (4, [5,6,9,17]),
  (4, [5,6,9,18]),
  (4, [5,6,9,22]),
  (4, [5,7,8,9]),
  (4, [5,7,9,11]),
  (4, [5,7,9,22]),
  (4, [5,8,9,10]),
  (4, [5,8,9,17]),
  (4, [5,9,10,11]),
  (4, [5,9,10,18]),
  (4, [5,9,11,13]),
  (4, [5,9,13,17]),
  (4, [5,9,13,22]),
  (4, [5,9,17,18]),
  (4, [5,9,18,22]),
  (4, [5,12,16,20]),
  (4, [5,14,15,23]),
  (4, [5,15,19,23]),
  (4, [5,19,20,21]),
  (4, [6,7,8,9]),
  (4, [6,7,9,11]),
  (4, [6,7,9,22]),
  (4, [6,8,9,10]),
  (4, [6,8,9,17]),
  (4, [6,9,10,11]),
  (4, [6,9,10,18]),
  (4, [6,9,11,13]),
  (4, [6,9,13,17]),
  (4, [6,9,13,22]),
  (4, [6,9,17,18]),
  (4, [6,9,18,22]),
  (4, [6,11,12,20]),
  (4, [6,11,19,20]),
  (4, [6,12,16,20]),
  (4, [6,12,20,21]),
  (4, [6,14,15,23]),
  (4, [6,15,19,23]),
  (5, [2,3,4,10,13]),
  (5, [2,3,4,10,22]),
  (5, [2,3,4,13,18]),
  (5, [2,3,4,17,22]),
  (5, [2,3,5,8,13]),
  (5, [2,3,5,10,13]),
  (5, [2,3,5,10,22]),
  (5, [2,3,5,11,18]),
  (5, [2,3,6,8,11]),
  (5, [2,3,7,10,13]),
  (5, [2,3,7,10,17]),
  (5, [2,3,7,13,18]),
  (5, [2,3,8,11,18]),
  (5, [2,3,8,11,22]),
  (5, [2,3,8,13,18]),
  (5, [2,3,10,17,22]),
  (5, [2,3,11,17,22]),
  (5, [2,4,5,6,7]),
  (5, [2,4,5,7,17]),
  (5, [2,4,5,7,18]),
  (5, [2,4,5,8,13]),
  (5, [2,4,5,8,22]),
  (5, [2,4,5,10,22]),
  (5, [2,4,5,11,18]),
  (5, [2,4,5,11,22]),
  (5, [2,4,6,7,17]),
  (5, [2,4,6,7,18]),
  (5, [2,4,6,8,13]),
  (5, [2,4,6,8,22]),
  (5, [2,4,7,10,13]),
  (5, [2,4,7,10,17]),
  (5, [2,4,7,13,18]),
  (5, [2,4,8,11,18]),
  (5, [2,4,8,11,22]),
  (5, [2,4,8,13,18]),
  (5, [2,4,10,17,22]),
  (5, [2,4,11,17,22]),
  (5, [2,5,6,10,22]),
  (5, [2,5,7,10,13]),
  (5, [2,5,7,10,17]),
  (5, [2,5,7,13,18]),
  (5, [2,5,8,11,18]),
  (5, [2,5,8,11,22]),
  (5, [2,5,8,13,18]),
  (5, [2,5,10,17,22]),
  (5, [2,5,11,17,22]),
  (5, [2,6,7,10,13]),
  (5, [2,6,7,10,17]),
  (5, [2,6,7,13,18]),
  (5, [2,6,8,11,18]),
  (5, [2,6,8,11,22]),
  (5, [2,6,8,13,18]),
  (5, [2,6,10,17,22]),
  (5, [2,6,11,17,22]),
  (5, [3,4,5,7,18]),
  (5, [3,4,5,10,13]),
  (5, [3,4,5,10,22]),
  (5, [3,4,7,10,13]),
  (5, [3,4,7,10,17]),
  (5, [3,4,7,13,18]),
  (5, [3,4,8,11,18]),
  (5, [3,4,8,11,22]),
  (5, [3,4,8,13,18]),
  (5, [3,4,10,17,22]),
  (5, [3,4,11,17,22]),
  (5, [3,5,6,7,18]),
  (5, [3,5,6,8,22]),
  (5, [3,5,6,10,13]),
  (5, [3,5,6,10,22]),
  (5, [3,5,6,11,18]),
  (5, [3,5,7,10,13]),
  (5, [3,5,7,10,17]),
  (5, [3,5,7,13,18]),
  (5, [3,5,8,11,18]),
  (5, [3,5,8,11,22]),
  (5, [3,5,8,13,18]),
  (5, [3,5,10,17,22]),
  (5, [3,5,11,17,22]),
  (5, [3,6,7,10,13]),
  (5, [3,6,7,10,17]),
  (5, [3,6,7,13,18]),
  (5, [3,6,8,11,18]),
  (5, [3,6,8,11,22]),
  (5, [3,6,8,13,18]),
  (5, [3,6,10,17,22]),
  (5, [3,6,11,17,22]),
  (5, [4,5,6,7,17]),
  (5, [4,5,6,7,18]),
  (5, [4,5,6,10,22]),
  (5, [4,5,6,11,17]),
  (5, [4,5,6,11,18]),
  (5, [4,5,7,10,13]),
  (5, [4,5,7,10,17]),
  (5, [4,5,7,13,18]),
  (5, [4,5,8,11,18]),
  (5, [4,5,8,11,22]),
  (5, [4,5,8,13,18]),
  (5, [4,5,10,17,22]),
  (5, [4,5,11,17,22]),
  (5, [4,6,7,10,13]),
  (5, [4,6,7,10,17]),
  (5, [4,6,7,13,18]),
  (5, [4,6,8,11,18]),
  (5, [4,6,8,11,22]),
  (5, [4,6,8,13,18]),
  (5, [4,6,10,17,22]),
  (5, [4,6,11,17,22]),
  (5, [5,6,7,10,13]),
  (5, [5,6,7,10,17]),
  (5, [5,6,7,13,18]),
  (5, [5,6,8,11,18]),
  (5, [5,6,8,11,22]),
  (5, [5,6,8,13,18]),
  (5, [5,6,10,17,22]),
  (5, [5,6,11,17,22])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert_0x8c5b : checkRef 12 12 4095 255 814 74 (2 ^ 463 - 1)
    (h2_0x8c5b_sel.map (fun r => clauseOf r.1 r.2)) h2_0x8c5b_chunks = true ∧
    h2_0x8c5b_sel.all (wf 0x8c5b) = true := by
  refine ⟨by decide +kernel, by decide +kernel⟩
def h2_0x34cb_chunks : List Nat := [
0x6405e02702d0f30f41bc2a900000a0060090070021cb1c02a82a80002a528828800008107a02707206d02901401200700200a0060090130100040d80da19618719416725a2a800008508205904204103702f02608307d03d05605001702c02a01b2a32881ad1920e027c1a22880000642a40c62a700005e02706405f0291021040d10d100005f03c08307d03d06606304000f00e00a02101d00701301000410710b10c29c1791f91eb2702a600005402a05a05804108307d03d1a31ae0e02a500005e02706405f0290090d70d91672a400002a04108307d03d17c1810e02a300004204103703602d0660630401ad1aa0e12a200004e04204d04b0360660630401af1ab0e11ab00002a02d07106e02216c16f0df2a100003a06405e02729f1b61022a000006402906605f03c0410f60f91be29f00006301f06405e02703703602d0f30f41e129e00003a03004204103706405e0271f720c10229d00002302101401200906305e01f1fe1f610129c00005e02706405f0290090d10d70d91760d1,
0x1408708607704108a08908b00f04904301008307d03d03302e00b04e04d0421b72af1000ff1ed20b1fe2b021229d2ab1be2b111016a2740e02721af2b100008507e05508305405300f04203a03007106e02203302e00b02126e0c819c1970df2721792b100008507e05505405300f07102206e0212b026e19c0df0cd1792b000008a08908b00f06e11016a0cd2b00000140120091f62ad2af0000140120092a81cd2ae00003b03a0060070020090130100041f51ea1762702ad00006405e02707406b03a1022ab1f82ab00007206d02908307c03c0410f70fa1be2ac00005e02706405f0291021042ab2ab00005f03c08307d03d06606304000e00a02101d00707106e02201301000400f10710b10c2a629c1f91eb0df2701782a600002600c02a04108307d03d1c819216c1710e019200008508205904204103702f02608307d03d05605001702c02a01b26f1ad1920e02641a219200008107a02706d0290720090d80da0d21762ab00008a08908b06d06e00f1100cb0cd16a2aa00006301f,
0x3201a02e01605905603505304f00725824b25913925900004204103703602d03d02204002a15c15a0b80a212124c00002100901f00d00f1340a811515911411109c0a511f13400024c11511500005f07206d08107c0290870860770a80b40b51630a800005300905605101811511125411500015815315300007208108707f07009909a15915900007208107806908708607706205c01609909a13c16324c24c00008908808b07208108710e09909a13413400003702f02500102a02600c03501603302e00b08908808b14213514024b21710e15300002d02404103f02c02a01b04003d0221561581530b815800004a04405605001a01700805b05304724f25024d15111b00004005705001e07607405a0720a223c11b16009916000006e07d07806908708607703302e00b0cd0ce1ee21227229d1ee00008a08908b00f07406b03a07d07106e02201f00d07801d04702108408004b04804300b2aa11016a1f80ce0df0ff1ed19e20b2732aa00007a02201f00d07801d08408004b023021,
0x4706605f03c16115d1510b615100007d00d07a02705405302600c01501400f00e00a02a06405f07206d08107c0290870860772ae0f20f51d41c81d31d22b12aa1b91041051062122b100008507e05501301000405405300f02d02507106e08303d03005a03a07d07a02201f00d07f02408404b08007801d07206d0290420370412aa26e25a19c1c30df0e01971ee1831771000ff20720b1ed23b10520c1be13414315824c2592aa0000211151591430a91140a516014300006405f06d08107c0290870860770b30a90b51630a900000900f00d11111f0a50a500002100914311411113e14300006405f08107c02908607905d0b30b514414300000d06305e01f06005d00c0a50b014113e00008607906505d03002f00306405e0272591151f311b14313e0b11150000a811511500008908a08808b08001f04003b00607406b04203a03007306c03110e10f09013009c0a214614a14922c13400008708607708a08808b02d04104003901e21229d2ab1be13415815324c25910f12f13123b23b,
0x8607706d02907208a08908b08007f02402200d00f08303d07d04203003f06003502e01602d02501d06305e01f07406b03b03a00607306c0311031f32102121050d211013d2070ff1780e00c219717e1ba25e1c30f31d11cc26b0c200003702f02500102a02600c04b04702302101404a04501800900600500301301000417a1421351400b90b815014f25311113d21513d00003503201a04108307d03d06605f03c08607905d2421250ba0b61440b800004003d07106e02201f00d07406b03a0b80b90ae14a0b900004a04405601705400f05301f08205908507e05502104203a03002f00306e02206606304007d07a00d06f06b01207105705001e24f1512501fd17a0ff26f26e17919718d0df0e11610f21cf0c515e1832232aa17a00002d08408004b04702107c12315b1500a018300004104e04d04205905603512515e24415e00003d0220660630400600b80bb1172aa00002600c05601705705001e02d02a04104003d0221c823a2651231211250b816100006806705a05804105b053,
0xa0060070020140120090130100041f41ea1f62700b300006605f08307c03c07905d08406708708607707506a0441071081f32102122520b400006405f07206d08107c0290870860770b30b40b51630b500008303c03f02c05a05804204103707a06d08a08908b07202706900206f06b01200906405f08107c0290870860772b10f80fa1be1de1e41e32ab13d1032121050d211009513c0ad0a713714809a1110b30b51632ab00008101301000408708607700a00900606405f02909a2151631450b309a00008908a08808b07208608707806905e02706405f02906f06b01200a00900601301000410e10f09009913313c0b10b314814521513c00008908a08808b08606606304005805402a0420410370590560351580c210e10f0901330950b90bb15415c24409500003703602d02501d08005905603502201f00d05402a05a05804100f03d03302e00b04203a03015a13a1302440ff15415d17809521719709500007406b03a07206d0291f82af10513d00008107a02707905d084067087,
0xa015d15c1b41100c709013309f0b012f1091b90fd1de1e41e324409f00007406b03b00607306c03107d07a00d03a03005805402c02a01b08305905603504204103714a14609f22c0f21971d91d80c82441e309f00007406b03b03a00607306c03103002f00307506a04406706504d1b414a14622c18d27e1b01ab1b400008908808b05a04107406b03a07d00d08107a02705805402c01b07106e02205605001702d02a02600c10e0ad1b40a015d14a09f0f20f50a71d91c81d810a23a12f1400b90ad00006605f08307c03c0860b60b71330a000008307c03c06d07406b03a2ae0fa09f1d109f00008606605f06305e01f08007801d02d04003d02207106106001504b04702104904301008102908307c03c02a02504204103703302e00b0a01330b60b015c13b12f1090d020112d19e2740a72ae0f80fa1b91b41e32311b400007d00d08107a02702a0f20f51b90a700007a07c09e0a02ae0a000000906305e01f00f06006e1110ad0b90b011312e0cd0ad00002102d07111412f0d00ad000,
0x6808507e05505400f05b05307d02a01d00702301404b0470210490430100ad20521221128619c19f0ce12d0b913814f15021a28600006305e01f06800e00a01501406005505201306e05405300f13b0b90b015514b14d12e2290cd19c0ad00000700200a00601401200901301000413614514721514700006605f08307c03c08707707905d08608406707206d02900700200a0060140120090130100041071082121f32101050ad09f08d13614514721509f00006305e01f06800e00a01501406005505201306e05405300f08d13b0b90b015514b14d12e2290cd19c08d00001d00702d02301407104904301004b04702113812f14f1500d021a19e13b00008a08908b08108606305e01f07801d08408004b02d02302101404002204904301002a05b05304708307d03d06005a0580420410370850820591100c70901330b013b15b12f14f10921a12d1b919f08d0fd17d1e41e31ab26f08d00008a08908b08108606305e01f02d04002202a08307d03d03f02c05a058042041037059056035,
0x4203a03007306d03209b0a12ae1d11d029929900007a02708107c0292ab13b0f50f82ae13b00007a00d08307d03d03f02c04204103703503201a2900f20fd2ae1de1e329813b00005805402600c02c02a01b0560500171d91c81d829029000008708607707206d02900901d00702301404904301001f00d04b04702100f07106e0220d319f21210517605b13814f15012b21a0ff19e1780df0d300006305e01f06806000e00a01501405505201305405300f02107106e0220b90b015514b14d12a22910a19c1790df05b00007a02708107c02900910310617619f00005e02706405f0290091021041760d300008107208708607705e02706405f02919f0d30d22121021040b30b300005e01f06806000e00a01501402a05505201301000405400f05b05304702508303d07d04804300b04203a03008408004b06606304028613b0b90b015514b14d12d22921519c19f1270e00ce27319720b1ee10c19f00002d05e01f06606304007406b03a12f13b10110c1f813b00006f061087086077076,
0x8707806907403a06f06b01203e0380101c51d11cf23321300008808a08908b07107806908607708707f07001006305e01f03502e01603403001210f1100c51c51e81e02130f32351ce1ce00006e02206805405d00c00f02c02a01b06006604008307c03c04203704103a08a08908b06307108708607710a2041f117820217d0e128610820c13117713b2992361100c40c51e828600003a07106305e01f08708607713328617708d08f0ad2360ed0f31e828600008102707d07a00d0f50f22900ad00001f08102707d07a00d28608d08f0e32360f50f229028600007801d08404b08007f02404a0430161c41e21241dd23623600006d03c07406b03a2ae0e70e51d108f00008808a08908b08610f08d1101bf08f08d00004203704108608808a08908b20c13113b2991bf10f11008f28600001501400f00e00a02b0280132992900a116a1d31d226829900006d06405f0290870860770e70f61e80a100008001f07106e04003d02207406b03a2991240e30fc0fb1d129900000d03d07406b,
0xf209e12113300008307c03c08606702201f00d07801d08408004b04804300b2862111082101e02400f11c41e228a1e000006d03c08707f07004204103703503201a0e70a10e51e01e32981e000001501400e00a05405300f05505201311f1d31d21d424024000005a05804103a07d07a00d08607905d01501400e00a05405300f05505201320d1771000e21f32900a111f1d31d21d424021100006d08708607707406b03a06605f03c2ae0e71e81d10f928600008708607708303d07d07a00d07406b03a21210b1001f80e300001d00703602301402d04904301301000404b04702100e00a07106e02208708607707606803f02c04204103707406b03a07d07a00d06005d00c00f13815a14f15012f21a21519e14b0df0af28621221108d20820c1f81001f117813b2361ce0e308d00008307c03c04003d02200f10810917808d00004103f02c07d07a00d01f06005d00c08708607707406b03a0660630402081f81000e31f12ae2991e81d10fe0e300007206d02907106e0220f70fc290299,
0x1301000405405300f01d00707106e02208307d03d04203a03005f03c0660630400211ce14e14b14d12d22921519c1380df0e019713310710c17913300004102200d08001f04003b00604203007406b03a07306c0311311331770ff1bd09c0a21cc1d01d126b13300007d07a00d01d00703703602d02301404904301004b0470210b90af13815a14f15021a23619e1ce1ce00000e00a01501402a05505201307a00d05405300f03a08307d03d14e14b14d12d22910019c1770e013300006305e01f06806000e00a01501402a05505201301000405405300f02504203007106e02202c02403703602d08808a08908b08303d07d07a00d03a08d0b90b015514b14d12d22921519c1270e01970e310a05b20620a13310f11009f1e010b1001771e000008008601f06606304003b00604203007406b03a07306c0311bd1bf09c0fe1cc1d01d126b1e00002ab09f09f00005a05804103a07d07a00d08607905d1e013320d17713b1001f313300008307c03c08608102707d00d07a02a10808f1330f5,
0x22921519c1381270e00b01770e42932ae2400e212700005f08708607706007206d02907106e0220e61e81220f70fc0c829300005f07905d08708607707206d02904005705001e05a0580410e42ae0e61ca1e80f70c80a223c1e40e400007801d08007f02403703602d03502e0161c41dd1e128c0c800000d01f05e05d00c08007f0240680600540560500170e209c0e41c91dd1da23a0e400008102707a00d05405302c02a01b05903505605101804204103703a07d03d08300f08e2ae0f50f21d41d829a2931e31770e00c816a29a00008303c08107c02904203704103f02c03503201a0fa0f81e31de29808e00000906305e01f02d02107106e02200e00a01501405405300f05505201317610112f1790b90df14e14b14d19c22909000005f03c06606304002107106e02200e00a01501405405300f05505201310710c12b1790b90df14e14b14d19c2292a600008808a08908b08106606304008002d02110f1101332ab0900c709f2a610c1301bc17908e09f00000e00a01501402a055052,
0x4d06402906605f03c02d05803f02c04204103706305e01f05905603507406b03a07106e0221851871880d50d60931a21502262251b00d310410712f13220820c1012871f82a310a0b300006101506805405d00c0600550500111892012041f117d27a0d300007106e02207206d02902d0e310a10512f18900008107a0270090070020d81e01871e000005304f0072a51891e004f00000900600f00e00a07d07a00d1941990d521900006402906605f03c05a05804203703f02c04105905603510410720820d20c13121e1ad1a918128721e00008307d03d02a02600c01501400f03e0390110e01902190b914014d21e21e00001d00702302101403e03801013814f21921900008107a02700a00900603f02c05a05804203704101d00702302101402d03e03801006305e01f03a0d81940b30d31e009f2a620820d20c13109029a1270b913814f12f2191011771e000002600c00e00a01501402a05505201301000405405300f02101d00702508307d03d06305e01f03a00d14014e14b14d12d,
0x6006707d07a00d04904301006b0690020ec0ed1db1e726e16d1720f228b1c107e0000630710870860772360ec0ed1e80b300003703602d02301404b04700900202101d00707d07a00d02c02a01b05605101805305e01f06606304007406b03a06e02207100f2190b304f1e012721e0b913815a14f15012b1ab1871880d51a222612c09010110c1f810a0d01781ab00006106001500f00e00a05505201329a2011781f928109000007106e0220e310a29a00004904301004b04702107106e02202c02a01b03502e01606706504d21a19e0df1a221b1b01ab1ab00005405300e00a01501400f05505201314e14b14d22921e00001200901501400f07d07a00d19619b0d50b300005405300e00a01501400f05505201304f1e00b321e1270b914e14b14d22912700001d00703703602d02301404904301004b04702107106e02202600c02c02a01b03502e01613815a14f15021a19e0df1901a20d321b2a212700002602500100900201d00707d07a00d02a01b04b04702105104a045018067065,
0x6305e01f05d00c0610150680600540550500110f10f31c91d71da28e26e0000710630870860770c50c41e807e00006101506805406005d00c05505001102a07206d08107c0290870860771892012041f127a17c1051062120bd00006402906605f03c05803f02c0420410370590560350bd10410713218120820c28713200029c0bd0bd00005405300f05605101803b03a00614e21e22619518200003703604b04702102e01605905603504002d02501d05805402a07406b03b00600700207d07a00d06e02207106305e01f04a04501804e08808a08908b03a00906d07c06605f03c08708607713815a15012b21b22f10110c18a1541f81f51ea0df0af10a0d02a31770d62251820bd10f11008c1b61b50bf0c00f91e80bd00007202501d02c02403703602d03502e0160b307e0bd2890ee1231c31dc1e12350bd00008102707d07a00d0bd0f50f22a10bd00006900207403a06f06b01201301000408307c03c00a0090061c11d11cf2890fa1cb28900006307106f06107707606808507e055,
0x17c0ef1100c01b70f20fd1cb1d11d026b0ef00000703703602301404b04702e01605905603502600102d02501d05a05804107106e02202105306101505d00c00e05505001102a06006305e01f03b08a08908b07c00f07a00d08307d03d00a00900607406b04203a03007306c0311820b90af13815a14f15021b22f18518a15d0df1320bd12b12c29a2011f11f927a17c17d0d619528e0ef1100c01b70f20fd1cb1d11d026b27a00008107a0270870860770720f02350ef0f52121720ee0ef00002501d02c02403703602d03502e0161231c31dc1e123523500006900207403a06f06b01208307c03c03e0380100211c11d11cf0fa23312017200007107406b03a06606304008307c03c07707606800a00900605705202026e0f00ed1d10fe0fa1e71cb2960f000008708607708107a02707406b00900700208303a0712121031f81ea0f02891690c50f000008a08908b03a06606304003d02208607905d06101506806005405505001123607e11026e1690fe0fb1ca1d71da28e28e00002200d,
0x6405f02910f28a11f1221210f611f00007801d08404b08007f02404a04501808a08808b04804300b00f06002a06405f02909c1c41e21dd23e10f28a11f1221210f623e00002200d06305e01f06009c0f10f312209c00000703703602301404b04702e01605905603502600102d02501d05402a05a05804107106e02207d07a00d06305e01f03b03a00602105306101506005d00c05705001e13815a14f15021b22f18518a15415d0df0af1a10d619518912b12c0ef29a2011f127d28e18900006805406005d00c02d02a05705001e1892041f116812f17c27d18900007206d08107c02908708607710510621216800007c07106300a0090060770760680570520200bd1680c00c50c41cb1e726a26a00001200203a03e03801016816416923316800008107c02900700201401200904b0470210490430102350f81c01cd1d62340bd00002105306101506005d00c00e05705001e02a08a08908b07c00f07a00d08307d03d00a00900607406b04203a03007306c03112b12c29a2011f11f927d,
0x2d02106405f02912f12b10410a00007106e01f00d04003d02207406b03a10a0ff1091f80ff00008102707d07a00d05805402c01b00c02100703703603502e01602600102d02501d05605001707106e02202a0f50f21d91d81c81920b913815a21b18518a2640df16c16900002600c05405300f02a05605001714014e12123a19200006305e01f05300e00a01501400f06005001705903505605101800c02602500104204106706504d03b03a00607106e02207206d02901d00704b04702108102707d07a00d05805402c02a01b03703602d1890b90b014014e14b14d12e22222f22629a0e319018515c15f1950cd0df17f1051eb1ff1c723e26b09c0f50f21d91d81e119218900007c03c08307d03d0fa0fd24023e00003d02206606304006023e1c726b0a20fb0fe1221c700007406b03b00604203a03007306c0311691d11cc1d026b26b00007801d08404b08007f02404a04401700600503002f00303102e0041c41e21dd11f2391c61c716525b1c700008a08808b04804300b00f06002a,
0x1d07406b03a07d07a00d06e02207106106001508a08908b1ab0da0dd2a51ad1a927a1890cf1c613815a15010a22f21b10110c15418a1f80af0df0d02360b31a107e1101c600006305e01f05405300f05001705903505605101802a00c02602500104204103706706504d03b03a00606605f03c01d00704b0470210b90b014014e22222f22619018515c15f19526a1091c61071eb1ff1c71c600003a04106405e0271ee1771811021c600000f02a06405f02912a12d10410900005e01f06606304003b00604203007406b03a07306c03110110c1f51f71771f828326a00006006605f03c1222400f90eb00003d0220660630400600fb0fe0a21220a200005405300e00a01501400f05605101803b03a0061690cf0b914e14b14d22623e19526b0cf00000703703602301404b04705905603502e01605a05804102d02501d07106e02206106001503b00608a08808b08307c03c02104005e01f06303a13815a14f15022f21b15d18a0df1a10d619526a26b10f0fa12010a0eb1010cf1770cf000,
0x2905805402a18618727d0da1a318600006017d28e28e00006606304008607906101502106805406005d00c05705001e0e11931a11a42130d312b29a17d2041f127d21300005e01f06606304007406b03a10a10110c1f82130b321300007801d08404b08007f02404a04301618b1ac1a821c08c00008a08908b04007103a08708607706305e01f0d01100c30c51b61e80f321300003501603302e00b02c02a01b21b2171a221700003b00604203a03009219519726a09200000d04e04d04203704a04501807206d08007f02400f08a08908b06405f0290710410921ce1af1ad2250da1a80d017811010408c0c513121309200007206d00e00a01501407306c03100f08a08908b08007801d06405f0290710410cf0da19919b2831ce17811018b10408c0c51312131ce00004103f02c03502e01604a04501802d02501d08608406706305e01f1a921b22518a1b20d60cf00007206d02908307c03c04204103f02c00703703604b04702105905603502e01605e01f06606304005805402a02d025,
0x7206d08608406700f04a04501806405f02901b02a02600c05a0580411770cf0d70da1b217822510417b1f020d1311cf0cf00007a02708107c0290212350f50f80bd1200bd00007106307707606800a0090060570520201cf0ed0ec0ad08e1e71cb2961cf00008808a08908b07103a06900206f06b01203e03801010f1100a70c51b61c11cf2331cf00005e01f06606304003b00604203007406b03a08a08808b23621328e10a10110c0ff1f51f71f80b310f09228e00000c06405e02708607905d06805406005705001e16629a2041f128e0cf0d71931a417d27d28e00003b03a00619528e28e00002d02112f12b16816600006106806005d00c07108707703100403502e01607206d02907b00501c01505405300f04904301005001e05705202008606708307c03c01b01900e04e04603b08407907f04a04401708a08808b29a2012041f128e0d021218621721621b0da13f1a019c21a09027d2821b21081fa1fb07e17316616e23928f10f28e00007907800100900700205705001e07206d,
0x5e01f06604003b03a00608a08908b06306007a00d08307d03d28e0bd0cf16629a2012041f11690d60e119519a1861100c41ba0f20fd26b19a00003d02206606304005d00c06806005405705001e26e26b0fb0fe1c91da29118600007108708607703502e01607206d01c01505405300f05705202008303c08107c02901b01900e0420410370d018621221721b0da1a019c0902821081061fa20c19a0ad0bc08e2a419a00003d0220660630400600a726b0fb0fe1ba19a00008607905d06805406005705001e1931a417d27d16900005e01f03b00604203007406b07106606305d08608406706101506806005404301004904401107b07900504a04501800900700207206d02a06405f02908a08908b03a04010a10110c0ff1f51f71f80d00cf0e11931b21a11a421a21f13f17b2251871750da17c16910429c1cf1101b60c30cf0000710ed2891cf00007f07b01902c01b05505201307206d00f06405f02902a02600c05a05804119a1a217b2290da15d1781041f020d1cf17b00003a05e027,
0xe119522a1a319c0da09300008607905d06806005405705001e1931a422319a00006010912e0b300001d00703703602d02301404b04702107106e02205e01f06606304003b00607406b03a07d07a00d05d08608406706101506806005404301004904401107b07900513815a14f15008c0df10a0ff1cf10110c29d1091f51f80af19a0cf1931b21a11a421a21f13f0b32360bd1cf00008a08808b0c50b321310f0920b300000f02a1690cf19a12a12d1681cf00007d07a00d0af19a19a00010a16610a00005e06604003b00607406b07104a04501804203a03000900700207206d02a06405f02906302201f00d06805406005d00c05705001e0ff16910110c29d1f51f80d017b2251971871750da17c10429c0c51cf0ec0f11da16d1c92650c500008a08908b07104003a07003f07607405a06305e02201f00d05605001706005d00c1100c50c31b61df1e50f30f12641c90c500006805406005d00c2041f116916900005e01f06606304004203a0300d60e11970cf00006101506805405d00c,
0x7905d08606106001502302101401109c1b623e0fb0fe1ae0eb1ca1741d719d21421400003a1b62971b600003d02206606304008707708606d0fb0fe2401e81740bf1ae00007406b03b00604203a03007306c0311d11cc1d029729700006405e02705a05804102d06605f03c0210bd0d71ae17f0dc1681790bd00006605f03c00904107406b03b00604203a03007306c0311770dc19f1761310ea0a209c1d11b61cc1d02970bd00007801d08404b07f02408004a0430160ea1c41e21dd17025f0ea00007d07c23e18e0ea0e82400ea00002d03a08107a0271bc1b60f518e00005001705605101808605d07b07900503a05505201306605f03c02302101422222619318f1772290dc19d18f00005001705605101802a02600e00c00507206d02905505201301401200922a22222619018e0da22919622a00005802a05405300f07206d0291a319c0da22a00003502e01606706504d08c21b15f15f00007106e02201f06606304003b03a00605705202005802a05405300f07206d0290df09319a,
0x1d81c81921c600008708607707406b03a0660630401700930b31e81d10fe1cf00007106e02207206d02905805402c01b02a02600c0fc2400f71d91d81c81920b300006305e02201f00d06806005408707708607905d05705001e07206d02902a0f30f11da1e81ca24023c0f712109300005e01f02a02600c05300e00a01501400f07801d08404b08007f02408307d07a00d03d02206606304006806005408607905d05705001e1c61cf0b90b014014e14b14d0b30ff09318b1ac1a822a18f09e10b10029d21417009c0cd0fb0fe0eb1da1ca23c22a00008102707d07a00d05805402c01b02a02600c23e0cd0f50f21d91d81c819221400007801d08404b08004804300b1ed20b18027309e00003b00607406b03a1f51f81b60cd00006e08008303d03b00604203a03007905d04a04401708608406708102707d00d07a02a0e30cd18010b1001f51f718f0bd19322116221417023e1b60f50f209e12118f00007801d08404b07f02408004a0430161c41e21dd17025f17000003d022066063040,
0x2702a02d02c02405a0580410560510182491e421410010312d20620d25424900007d03d08307c03c00e00a01501405405300f05505201310b10812a1f91fc1fd2561e400000900207206d02905a05804107d03d08307c03c01501400f02101d00703e0380101360eb2300f71e40bd10b10812a1fc1eb24924900008107a02703703602d05a05804108508205921410320a1be20d29b0bd00005e01f0660630400ff09e10110c21418f00006101506805406005d00c05505001100f02a2012041f124e12a12d16809e00008404b07801d07f02408004a04301620b1ed20718027618000007a02708107c02901401200a0060090130100040d80db19619411121516f00003703602d02c02403502e0161aa16f1a725e25e0000070020140120090130100041c01cd11d23023000004203a0301f721421400004204103707406b03a07306c03115c14a11e2410eb00007206d02905805402c01b02a02600c2400f71d91d81c819219200008102707d07a00d05805402c01b02a02600c0f50f21d9,
0x700207206d02902c02402d02501d13623016f0f71dc1c325e16f00005605101802d02c02402301c07a02708107c02904b04702107406b03a05405300f08307d03d25427f1a71a50d80db19e21918822a21e19819c0e01a500008908808b00f04804300b10e11327318800003703602d08908808b02a05605101808307d03d07406b03a18a1aa2a518810e11627f0e01ee19827f00005001705605101807406b03a02a02600c08307d03d22a2222261981900e018800007a02708107c02901401200904b04702104a04301608908808b05505201307406b03a05405300f08307d03d0d80db19619e21927610e22a22919819c0e018a00005804107607405a06405e02706806005402301406e02107206d02902c02402d02501d20d20f1021052041fe0e91b80f71dc1c30bd0bd00008007802100702d02501d08107c02918b18818a0db18b00007a02708107c02901401200904b04702104904301025e0380d80db19619e1792740bd00008404b08007f0241ac1a818003800007d00d08107a,
0x2a02600c05605001720620d1f02500bd00003703602d02c02407d07a00d02600c02a0560500171aa1a72a52262830d519011622225a00007c03c08307d03d02302101400f0550520130dd0e019d21911322922600005605101807d07a00d02a2260d511601800003b00607406b03a07306c03117719519828328300007d07a00d04203007406b03a07801d08404b08007f02d02c02408307c03c02600c02a0560500171002141f71f81c41e21dd0cd25a1a72a525f0dd19219011622225f00007a00d07d03a0d50ce17719200002301404b04705505201304a04301602a02107d07a00d19d19e21922925f11616b0d519213d25f00007a02708107c02902300a0060140120090210130100040d80db19d21913d1921cb1cd16b25a25a00006605f03c08708607706e07206d02902d0f91e81920e90f71bc19200007801d08404b07f02408004a04301620b1ed2072541c41e21dd1bd28d25400007406b03b00604203a03005605101823e2141d11cc1d01920bd16f2541a509e109254000009,
0x1d11cc1d01802492ae00005e01f06606304003b00607406b03a07a02708107c02902302101403f02c05a05804102a02600c0560500172ae0ff09e10910110c29d1f51f825a0d80db19d21913d20820d1f02502ae00008404b07801d08007f03703602d02c02404203003b00607406b03a25f1e420b1ed2072542ae1aa1a72a52260e523e1d11cc1d016f01819519826b2ae00007801d08404b07f02408004a0430161c41e21dd1bd28d0e500007a02708102902301404b04705505201304203007406b03a00f04804300b08307c02108003c0d80db19d19e2191b12262291971981132ae26b2730fa1791bd0e52ae00005405300f07d03d04804300b04203a03007607405a02108307c06605f03c08619c0e02731971b11792ae26b1070fa0f90e51bf1b100006605f03c05405302302101400f00e00a05505201309e1091071fd1fe1f925625400008107a02706405f02903b03a00605405300f02302101405505201325425f09e1090bd1031041f51fd1fe25625f00002d02c02405a058041,
0x16f0000ff26a09e0180002ae26b0a20a200007d07a00d1a425a2a51160d50de1a400002600c02c01b02a0560500171901a211622211600007a02708107c02901401200900e00a05405300f0d80db0de19619919c11321e25a00006305e02201f00d25a2200d60d41a41a400006405f02901401200900e00a05405300f0de1a40d919619919c11321e22000008708607706806005407206d02900f1b31a42200da1131a400006405f02906606304000f00e00a07406b03a0d90e10cf19919826b25f00008607905d0610600150550500111931a122022000002600c05805402c01b02a05605001725a0de1901a31a211622225a00006305e02201f00d08607905d06805406106001502a0550500110d60d41931a41a111622025a00004203a03019728324900007106e04003d02207406b03a0df0de1980de00005e02706405f02903b03a00605405300f02302101405505201309e1090bd1021041f51fd1fe25610900008404b08007f02407406b03b00604203a03018b2ae1ac1a817023e18f,
0x291801e41091001f51f71f82141cf13815a10a2461ec1ea10510a00007a02708107c02901401200a00900604b04702105405300f05505201316f0d80db19619419e1ed11319c2291ed00008307d03d04203007406b03a05505201301000402100706305e01f08404b07801d08007f0240e019719801808f2291472151ee1381e42540b020b1ed2071c61b109c1ed00000905e01f08404b07801d08007f02404804300b02105f03c08707707406b03a0660630400861141110b01ee1e425420b1ed2072731791072121c60b309c1d108f23e0fe1bf08f0002ae0e51c61c600003a02107d07a00d08404b07801d08007f02405804107607405a07206d0291091ee17717910020b1ed2071a520d20f1051ee00003703602d02c02403b00607406b03a07d07a00d2a51aa1a71162260d519519801816f1e410910019216f00008404b07801d08007f02405905603502d04106606304020b1ed20716f22f11811a0bb0a21c60930e516f00004204103703602d06606304015c15a0bb0a21c60930e5,
0x6606304006805406101508406705505001100f06006405e02700900700206205c01608707707905d08607506a0441e410c2121f320420121024e12a12e0b11360ca21d1b319318427e21d00000908908808b03c06d07406b03a11110e0ca0cb1980ca00001401200a00602b02801302100906405e08107a02706606304008707707905d06008608406707506a0440da1961942281141110b10b21621630a62081e410c2121f312e21025225200003b00604203007406b03a03f02c02a02600c05a0580411f51f71f813d2081f020d0d917023e1b60ad0a720800003d02206606304006008708607707109c1b623e0fb0fe1221e80a30d900006305e01f0601010a612e0a600007206d06405f0290870860770da0d91b30da00002a02600c08404b08007f02403b00607406b03a08708607705e01f0660630401401a418b1ed1ac1a810a0ff18f09e17010c29d1010b31f51f81e80f30fe1b610a00007d07a00d03b00604203007406b03a02103703603102e00402d02501d00900700207206d,
0xbd1ec20c10e2762751fb1aa1a60da1941112700b10b220111c27715f00003602d06301f06805406101505d00c05505001100f08908808b06006405e02702c02a01b04204103700903503201a0ff2521aa21d15f2851012042011f124e12a10e12e1680b120220c11128428500003b00604203007406b03a00906605f03c08708607700f08908808b07306d0321f51f71f824918c1110dc1b321b20012a10e28528500005505201301401200901c01b01507206d02905605001702a02600c2561f62001052501f020000005a05804105405300f07206d02920d1fd10521b00006405e08107a02708708607708006605f03c01401200a0090060b10b211c1631190dc19619420818c00006405e08107a02708406708707702101d00704a04401700500308607905d03b00604203007406b03a06605f03c01401200921c0b10b215f1621631382210a618c1931f51f71f82490dc19620815f00000900700204a04303502e01604b04702104203a03006606304013621c21b15f1501490bb21c000,
0x3c0870860770dd0cb0dc1b321b00006606304000f06005d00c01a0170080de0e111319127827800003b00607406b03a0bd1f51f821b20020000000f08908808b06405f02912a10e22116810422100002c01b02a02600c05a0580410560500172021f020d27c22100006301f06405e0272201011020bd0bd00006805406101506005d00c0550500112042011f124e22000005805402c01b02a02600c0560500172210de2201a31a219022222200004b08007f02402c02a01b02501d04204103706405e08107a02708608406704a04401703002f00303502e01602d04c04902b01401200918b1ac1a82851801062021ec20c21c0b10b216222118d27517f0da22e19622100003702d03603402300a00900621c1aa1a60da14719421c00007c02908107a02701501400a00900605405300f0550520131061031fc1f412a1fd25610600002c02a01b02501d04204108908808b04a04303502e04e04603b03702d03603402300a00600901301000406405e08107a02706106001508606205c016202,
0x4b08007f02404a04301608a08808b02302d04c04902b10e1061051871961941111130b10b20de12e1621631a81a719e11429d1040e02021f020d19719826a13b1ec2711fb2742211c41e21dd28d10f1bb1bc24328d00003d02206606304006008708607707109c26b0fb0fe1221e80a322100008303c08107c02904103f02c1050dd0db1a910500008007f02402c02a01b0da1a81a20de10500000f05805402a02600c1051060de1132870da1a319022110600008408004b18b21b2871ac28518015f10610600008303c08107c02904203006b03a06d07605a08708607707407003f0590560350dd0cc0db1971982a50cb20f21220928729d28700004b04700902100f05e02706006405f02902c02a01b02d02501d03502e01608307d03d04203a03019e1111141130b10a612e29d1042021ec15f2750e019721b00003b00604203007406b03a07206d02902c01b02a02600c04b04702100900f08307d03d1f51f71f82491052021f027818b21b19e11111318c0e010500008307c06d06605f,
0x2082760c919321f0c900003b00607406b03a1f51f82760d917027600001d00702108007f02413811415708c20800023e0a70cd27600006022012e12e00000a00900608007f02402d02501d03502e04a04303002f00304e04603b01301000406205c01606106001519428d1572080a61ec27527618d1fb21f27027720127700015810a10a00006405e08107a02707905d0840670860490440110b10b214416211c21f21f00005405300f11319c21e21e00003a11e24111e0000ad0a70a700007406b03b00604203a03007306c0311d11cc1d024124100006405f02916810410400001501405405300f00e00a0550520131fc12a1fd1f925625600000f08303c08107c04106405f02910a20012a28d22213b1050dd0db28718116810428d00001401200a00900602b02801319619422821e2a513b00008900700201401200a00600900f05e08107a02706006708708607704702106405f02908307d03d02c01b02a02600c05a05804104203007406b03a02503102e00404e04603b01007801d084,
0x1c01cd1d616b25d0a600008a08908b04102302b0280131101be1bb2681bb00006e0220710600fc0a32401222992a00a300007406b03a06e02207108617008e09c1d10fc0a32401262932a029300000900700206305e02201f00d08708607707206d02902a1362ac17008e2770f30f11e82400f72991b92ac00006305e02201f00d06106001500f00e00a1960d60d41a121e19919600001401200a0090061961940de21e19600002302101400900700206305e02201f00d08708607707206d02902a18b19d0c91362ac17008e2770f30f11e82400f72991b90c900003d02206606304008708607707206d02902a0fb0fe2401e80f72991b908e00008707708607905d1b319305c05c00007406b03b03a00623e0a71d11cc23008e2ac2ac00005e01f0660630401700620f30fe27705c00008707708406707905d08607506a0441e81e61ca17426606200007406b03b03a00607206d0290411d11cc2300f72991be27700006408107a02708406708707705e08607905d0b10b214416216327712e,
0x290fc0ed2401b90f70ed00007406b03a06e02207102a07206d02917026e1d10fc0ed2401b90f729900006305e01f0860f326e1bf26e00023e08e17008e00004204102501d07d07a00d03d02206606304008707708406708607905d06805406106001500900700203703602d03502e01620c0a60ff1ec18010018e29923e0fb0fe1e81e61ca1da1d723d13605c12209817f1aa27520c00005e0270640090d709811109800005d00c06005505001114112223812200006405e08107a02705d00c06008406708708607707506a0440b10b214112216216323d23d00006305e02201f00d08708607707206d0290410cd0f30f12400ad1e80f72991be29900008107a0270410ad0f51be0ad00017023e18e0cd0ad18e00008107a06005d00c08406708707702501d02d04c02b08608908808b06405e02705505001100a07406b03b03a00607c00700201401200904b0470210490430102560c92ac0b10b214112e1621632082760a61ec18017f22e11c10e0d724e19429323e0a71d11cc0a31bb0e8,
0x10320d00002a01b02d02c02420d0ea2022060ff20d00005a04105805402a20d2031e40ff03820d00002500102a03702f02607d07a00d07406b03a03d02206606304000c06101506806005408406708707708607905d2521e91f01f20ff1801e41001f81f60ea29b0e70fb0fe1c91d71da1e81e612223d2750981b31930620ea00003703602d03502e01617f1aa27527500006305e02201f00d08708607707206d0290410cd0f30f11e82400e70f71be0e700006305e02201f00d08107a02706806005404203704108508205923e0cd0f30f10f51da1e31be29b29b00001401200904b0470210490430101f61791ff2741f600006606304006101508406708708607707406b03b00604203a03006405e02706005d00c20c1e40380ff10c20121021208e2990a71d11cc1d00ed27e2520b114112e25200000900700207206d02902c02402d02501d06405e02706005d00c1362300f71dc1c325e0d709825214125200008707707905d08607506a0441b319318427e27e00006e02207102a07206d,
0x25225200008708607706605f03c06305e01f07406b03a1b30dc0d61980e700006d08604804300b06605f03c06305e01f08008107a02703b00604203007406b03a0bf2a117428a0dc0d61bd1031f51f71f824925200007406b04203a03007d07a00d06405e02707905d0870770860840671d11d01b61001021f32121f61de0da0cd1b227e0ea00008303c08107c0290420410370dd0db1ad1de1de00007102206e0212400fc0e91b81f600007206d0290410f71de1711de00007206d02903503201a04103f02c0f726c1de1de00003b00604203007406b03a1f51f71f81b61b600006605f03c06305e01f03b00607406b03a0dc2a20d619519826b0cd00008404b08007f02403b00604203007406b03a02b02801300902106405e08708607707d00d08107a02702c02a01b02501d03703602d18b1ac1a81801e41031f51f71f825512812b0b10b21630d917023e0cd0f20f51d81c31e125e0d900004b04708007f02402301402101d00708107a02719618b19e1a819d20d1042560ff1801eb1f6,
0x6001508608406708107a02703b03a00600902b0280131f60f71e31de0da0e70df0bf1a219016c1710ea0fc0e90e10f21bd1a11b210321f1f51282551f600008303c08107c02904103f02c0dd0db1de1a91de00007206d06605f07905d08608406708303c08107c02903f04204103707106e02202c01b02600c02a01a01700823e1f21f60f70f91ca1e62520dd0db2a51a91ad0980fc1d822719016c26009800007d07a00d0d50de22700002501d07f02403703602d03503201a08008a08908b08107a07d03b00604203a03002b02801300902106306405e02705705101f0601c31dd1e126c0981bd1101030ce1f51f725528312812b0d60b122711709800006e0490430100610600150e928b1d709800007106e0220da0e72520df25200007806908708607706304006605f03c08408004b02104804300b1c51e80fe0f91e21b824028a1f20001f625225200007406b03a06405e0270e31f810229b00007202906605f03c06d08608406702a04003d02202d02501d0f70f90bf1e616c0fb1c3,
0x2600c02a01a0170081c816c26026000008303c04103f02c08708607707d00d08107a02707c02a0dd2271a929e1e80f20f50c016c0c000006b03a07407008303c02904103f02c08708607707d00d08107a02707c02a29b0981f61d11df0ea2a10dd0db2271a929e1e80f20f50c016c1f600006405e0270f429e26c29e00007106e02202c01b02a02600c0da0e70df1a21902a12a100007d07a02201f00d08707806908408004b0230140210490430102400f20f11c51e21d51b828b0ea00002200d06305e01f06005d00c08708607701a01700808107a02702a2a10f10f31c91e82600f516c2a100007d00d08107a02702a02600c01a0170080ea0f20f51c82a12602a100008707706405e02706106001508608406707d07a00d08007f0241e80f40be1a11b221f0ea1002070e50ea00003b03a00600902b0280131f51282550ea00004203704103503201a1ad17126c26c00006603c05f0410dc0be1710be00007202904203706d02c01b02600c02a04107102206e06606304007d00d080061,
0x29500005405300e00a01501400f0550520131d41d21d31b72951b700002301404b04701d0070210490430101fe1ff1eb12b24a12b00002301404b04702101d08007f02400900700204003d07106e02207406b03a19625610a0ff1fe1ff1eb1f61e420725a27b24029e1c01840fb0fc1d118400004b04702104804300b1b81d628a18400007206d02903703602d07905d08406707106e02202c02a01b06106001504a04401708606405e02700a00600902b0280131f20f72270fc29e0e51e123e1de0cd0e71931b20df1a21a121f07b27b1841021f412825527b00007b00508607905d02b02801306405e0270091ef1f325510212807b00001b08307c03c04103f02c02a02600c1d80ea0e70dd2271a919026022700007106e02206d02a0df0bf16c0ea0000ea23e1f21f200006b03a07407003f1d11df29e0982a10ea00025a0da25a00007106e02202c01b02a02600c0c00e70df1a21902602a100008107a02706405f0290870860770f50f61e809800007d07a02201f00d0f20f10e529e000,
0x9b0b913814f15012b1de0fd1e22321231240b21452952021f027c29500008107c0290da0db0da00002c01b05805402600c02a0560500171a21a319017c27c27c00002b02801329525529500006604006305e01f07406b03a00900700207107d07a00d02a08408004b0df1de10c1010da0e71f81ea1b60d00f217c1e22451de00005405300e00a01501400f14e14b14d25609b00001d00702301404b04702101301000404804300b00a00900608007d07a00d0b909b13814f1502452321451240af24500001d00702301404b04702105405300e00a00f05705202019619c1990b913814f15012b0ff1fd1f917828202000002201f00d0d40de0de00007106e02206d04106605f03c1de0da0e70df0bf1691710dc0df00006606304006405e02700907d07a00d08010c1021b61280f20af09b12409b00008307d03d06605f03c04b07904804300b08a08808b02d08000906405e08107a02706005d00c08406708708607707506a0440fd0f91e21ca23210f1231240b21281021031f1210212292,
0xfc1dc1e11c329510428c0ff2021f020327c0da19619c19b1990b913814f1501de29f0f21e21232321451240af1de00005d00c06005705001e0e629f19117d27d29f00006305e01f0d625f29f00006604006305e01f10c1011b60e600004b04804300b02d08002b02801300908107a02705e01f07905d08406708708607706606304005f1e22321231242280b21110d80d61931b21b316906210c0e629f12300008307d03d06605f03c04b04804300b02d08000a00602b02801300908107a02706305e01f07905d0840670870860770fd0f91e22321231240b21452281110d80d61931b21b30621de00002501d03703602c02402d03502e0161ec20a2061bc28c28c00002101d00705405300e00a01501400f03703602c02402d03502e0160200da2950ff1eb12b0b914e14b14d18420a2061bc28c29500001d00702301404b04702113814f15012b12b00005405300e01500f01d00702301404702108307d03d08404b04804300b02d08008107a02700a00900602c01b02a02600c1fd1f91fc,
0x5405300f00e00a02301404b04702102501d03703602d02c02408307c06605f03c0860840670610600150070020090f71de1d91d81c822719619c19b1990200b910413814f1502900ff1ec20a2062640ca0fa0f91e61d716618724c11114714700007d07a00d08007f02406405e02707905d0860490440110af15723624c0b114412623724c00002d03302e00b24c12f24724c00008107a02706305e01f07905d0840670870860770d80d61931b21b306216600003703503201a02d04107c06605f03c08406708708607704804300b08008107a02708307d03d00a00900607406b04203a03002b02801305705106305e01f0601e32981bc1be1081072102122481661300b20ba14514a14922811e0ca2672a90d616d0ca00002c01b02600c02a0560500171a219016c2642640000da22722700002c01b02600c05805402a2021f02031b929029000007106e02202403703602d02502c01b02600c05802a05405301500f00e01d00702301404702108404b04804300b00a00900608007d07a00d,
0x1b02600c05805402a02201f08707806908404b00a00900604804300b07d07a00d0801470fa1df1d11e50981e32a90ff2450da19619b1990200b910413814f1502902021f02030a70f11c51231e21452320af12407000002c01b05805402a02600c00e00a01501400f06604002207d07a00d02d02501d08408004b06305e01f0090070021a21a319017c1040201f91fc09b26c0c02a10e10f10f21691c31e22451011ea24500002600c05805402a05705001e1f020317c27d17c00005802a02201f00d05405300e00a01501400f02d02501d1be1a32a902012b2a10b90f114e14b14d1c318428c2a900003703602c02403503201a02d02201f00d06005d00c10420a2062981bc2a90f11c92642a900005405301500f00e00a00702301404b04702102501d03703602c02403503201a02d04102201f00d06605f03c0600da19619c19b1990200b910413814f1501ec20a2062981bc1be2a90f11071ba0ca1be00008307c06605f03c0870860770fa0f91e80fa00007206d02905801b02a02600c,
0xe91bd10b1001f51f82831b01b22840dd18117c00005e01f0660630402a20d60e128328300004804300b06e00d08408004b07406b03a08307d03d28a0e90e220b1f810b0e900008805705001e06005d00c06308604203703503201a08a08908b04104804300b08307c03c08408004b10d2231410971740dd1ad28411018128a10820b17400000906305e01f05d00c06005705001e11d0cd0b014111722317c00002600c05805402a1f020327c27c00002301404b04701d0070210490430101fe1ff1eb1b828b28b00005802a02600c05405300e00a01500f01d00702301404b0470210ff0201a319017c1041fd1f91fc09b1b70b907113814f15012002000001d00702304b04702100e00a01501400f02b0280130da19619b1990200b910413814f1501200712901d21d316a26802000001f00d07106e04003d02207406b03a0f10fc0fb1d107100001d00702301404b0470210490430101c21d51d612023412000007003f06b03a07607405a04204103701500f00e01d00702301404702102c,
0x2301404b04702113814f15012012000005405300e00a01501400f01d00704b04702114e14b14d19610a17413815012017400000900700207d07a00d08007f02402d0b41361b00f21dd1741bc0c81740000a417c17417400000a0090061cb2301b000008107a02705e01f07905d08406708708607705705001e06006606304003503201a04108908808b0b20b01441621632231172a20e128418110e0b40b400006405e02708707708607905d04a04401708008303d07d07a00d03b00607406b03a06106001506706504d03e03901103503201a0410f41e81ca1740e92631bd10b1001f51f82831a11b026128418117400002b02801300a00906405e02708708607707208006606304008303d07d07a00d06005d00c03b00607406b03a05705001e23f1cb0f20f409d1e80a40e914a1bd0bb10b1001411f51f82232832aa0a400006405e02707f02408707707905d04a04401708003d07d07a00d03b00607406b03a06504d08608406703503201a08307c03c04117c0f20f41dd1e81ca174263,
0x20627c1c016c2300af13010b1001f51f81b62830fe16d1c92651b600000a00900614523023000002c01b02a02600c1d81c826416a00001501400e00a00f05505201319b19916a26926900006305e01f08608406706005d00c08107a02705705001e02a0f31e61c90f526516c16c00006305e01f06005d00c00f05705001e1c00f32a21c916a2651c000000700204904301000908303d07d07a00d03b00607406b03a06606304006101506005d00c0550500111c023411d0af13010b1001f51f81b62830fe1a116d1c92621c000008404b08004804300b20b13024813000005e01f00c05705001e02a06008107a02706304008707703503201a08a08908b04108307c06605f03c08408004b08607905d07506a0440f31c926516c16d0f52a20e11e828411018110810720b0e31f32922a200005405300e00a01501400f14e14b14d24024000000702304b04702102501d03703602d02c02405405300e00a01501400f1c21d51d628b1041ec20a20627c1200b914e14b14d17424017400001d007,
0x1140000290982401200b902900002c02a01b02501d03703602d1d81c31e125e02900007206d02907406b03a0f70980fa1d109800004b04702302105405300e00a01501400f02b02801308307d03d00907406b03a03006305e01f08107a02706005d00c08708607706603c06405f02904204103702c02a01b02d02501d0da19e19d1140b914e14b14d10a20d2402190d821e2280e01111981970b00b21411632211d70f90f61e31d81c31220ff26a12e22100002301404b04701d00702104904301028c1041fe1ff1eb17927412200006101505d00c0680600541d71c91da1221d700009c22126b23e22100001d00702301404b04702104904301013814f15011421a11400005405300e00a01501400f0de0700201b60da19619c0b91200711d41d21d32691b600001b05802a02605405300e00a01500f00702301404b04702102501d03703602d02c02408303d07d07a00d03b00607406b03a06606304006005d00c05705001e1a21a31901740711d41d21d32400b913814f15012b1041ec20a,
0x1180af1452551281021031f129121221027e0fe0be0be00008303d07d07a00d07406b03b03a00606604006305e01f0e00d526a1981952910fe0f326b24000008303d07d07a00d07406b03b03a0060e00d519819526a26a00005d00c06005705001e1f11ba29129100005805402a1a316a16a00001d00702304b04702101501405405300f00e00a1d41d22400b913814f15011412b0ff28427c1041fc1fd1f91b728400002c02a01b20227c27c00002501d03703602d02c02412b1041ec20a20627512b00006305e01f06005d00c01501405405300f00e00a0ff2300f31c92841fc1fd1f91b728400002c01b02600c05805402a05705001e06006304003503201a04108408004b06605f03c07905d0870860771042021f02030a72911ba10c29d2842a31811ac0dc1931b306228400008007f02408303d07d07a00d07406b03b03a00605d00c0610150680540660630400602300af15708c0e00d519819526a26b1f12012040fe1861ba23000008008c11908c00004b04702302101419e19d114,
0x5d06e04a04401702108a08908b08607c1e81ca0c128f16b1101bf0cc1bf00007d07a00d23e0f226b23e00008707707905d08607506a0441e81ca1bf29229200006504d08608406720e2101e428820e00028428b10402900002c02402501d03703602d1dc1c31e125e25e00002501d03703602d02c0241ec20a20627528400003703602600c05802a05405300e00a01501400f08408004b07d07a00d04203a03002501d02d02c0242211a71aa0292840981c81d916a0be0b914e14b14d10a2180ff2a51ac1801e41001f70d91ec20627516a0000230210141041fe0d90d900008303d07d07a00d07406b03b00606405e02706606304004203a0300590520312a50e00d519819512b1d70b10bb11214922b2a500006604006305e01f0fe0f326b12b00029025610421800001d00702304702101501405405300f00e04b04804300b08002d07d00d00a00602b02801300906405e08107a02706005d00c08707708608406706606304013814f15011412b0ff2901041fc09b1fd1f92401ac218119,
0x1301000404e04603b0d82190e019719826a20112e2200b612d15c1041f928010e22c0b013a21a21514c21500003b00607406b03a07306c03114614a22c22c0000b51581580000b20b50b500004702305405300e00a01501400f00908307d03d08107a06405e02704203007406b03a08607905d08404b07f02408007801d04804300b02103703602d1b618b16a0711200da19e19d1140b914e14b14d10a20d0d821913b21e1110e00b20b119719814423e1e21dd1c425c16b0981e11220ff26a12e0b200002403703602d02301d00704702105300e00a01501400f02c01b02600c05805402a08408004b07d00d03b03a00602b02801300908107a06405e02708607905d1a71aa25e0981d51201c21d60b914e14b14d10a0290ff25610427c2021f02031bf1ac17008e0f21cc0e623f11d0b20b114412e12000008303d07d00d07406b03b03a08007f02400a00602b02801300908107a06405e02708607905d26a0e00d519819520e23e1dd1bf0f41cb23f11d0b20b114412e1bf000087077079,
0x1308307d03d08908808b04203007406b03a26d1dc1c31e11220ff21a0b91541401212af1520b60b015c14614a13d1a80d82190ac2011f120425112d1041f904c2800e010e19719822c25100006604005e01f06303a10c1010ac1290ac00008303d07d07a00d0fd0f211e13d0002af1cc1a82af00002600c05805402a0b50560500171581c81d912123a12100008107a02705405300f06604006305e01f02c01b02600c02a0b501a0170081580b20d821921519c09010c10113d2af2021f012d24d2af00006806005402a0b520422009012d10409000008007f0241a81701a800008303d07d07a00d07406b06605f03c0b206305e01f03b03a0060b50fd0f21d11cc0e612e0b60b01460eb1cc00002501d03703602d1580b513a15a23521a00000f00e00a02b02801317819928004c00002301404b04702104c04902b0981d51d616b26d26d00008107a02708307d03d03007406b03a06106001506605f03c0b202a04204103700f00e00a02b02808908808b06305e01f02d02501d0b5049043,
0x5e01f08107a02705d00c08406708708607706605f03c0b20610600151951ac18010b1031f52941b50f30f51c91e61e82660b61d715219500007a00d08307d03d03b00607406b03a06605f03c0b20610600150d50e019519812b11a0b61d71521950000420370410b503503201a1580b215c11a22d11a00004203703503201a1580b202d0410b505705001e08307c06605f03c08908808a08408004b07905d08708607707506a04415c22d11811a23c0dd0dc10d1ac1931b32662660000b515805805402a1161a311600005405300f2740de19c26901000004b04702301402104904301018b19e19d17927427400001501405405300f00e00a12d1041fc1fd1f91b718600002600c05805402a1f020312d12d00002c02a01b1d812112100002c01b02a0b505605001715820212d25012d00004203007406b03a06019719812b1861ba1ba00002c02402501d03602d05802606605f03c0b206305e01f04103703b00608107a02706101505d00c06806005405705001e02a0b500f00e00a02b028,
0xb50400d81670f40f51e81ca1dd0e923a1bd11010d10f10b1000912581f81f512415c24909610d00004b04702302101418b19e19d25125100005405300e00a01500f02501d03703602d02c02404b0470230210141210981d41d21d31951ec20a2062750da0102730de18b19e19d0d52510d500005405300f19c26927300003703503201a1580b204102d0b507c06605f03c08608406707a00d08307d03d04804300b04203007406b03a08908808b06305e01f1d715c25813112f1081070382100d50e021927319719810e2a822c0b009c0d500006605f07c03c0b208406708708607706106001506405e02707a00d08307d03d07406b03a0b60b71621631521d70f42a71b30d50e02a81981d700007905d08707708607506a0441931b311c2241b300004b0470230210141ff1fe01001000002d02c0241160de18b1a727527500002301402c02403703602d01d00704b0470211041ff1eb1fe0100da1160de18b1a71aa1951c21d602919500008004b08307d03d03b03a00602b028013009063,
0x7c03c0b20860840670610600151d51c21d628b1041ec20a20628c0760f40f51e80e91bd10b1f50b60b71621521260e900000a00602b02801300908608406708107a0271cb2680761672a41b20d807600006405e08107a02707905d0860490440110f40f51ca12623712600002c02403703602d1dc1e128c28c00000906405e08107a02707707606807905d08007d03d06605f08307c03c0b20840670610600150860490440111100d810d1670f40f51e71ca0e91bd10b1f50b60b71621521262370760000420370410b503503201a1580b215c1312581f500004203703503201a1580b20410b508307c06605f03c08707708406708607905d11015c2581311081072122101f327e29e2a411000006605f08307c03c0b208406708707706106001506405e08107a02707905d0860490440110b60b71621631521b32a40f40f51ca12623711000000906405e08102708707708607905d07f02405605001708908a08808b08303d07d07a00d03503201a1580b207406b03b03a006080042041037,
0x6305e01f03b00607406b03a15c11a22d0dd1181ac1a80fd0f21d01cc1520b014614a13d0b000004b04702104804300b19e16b25c25c00002d02c02402301401d00704b0470210ff0d507119a1160de18b1a725e2840981041d51c21d628b19a00005405300e00a01500f02c02402503602d04701d02302101400900700205d00c05705001e06006305e01f0420410370b503b00607406b03a08404b04804300b08008303d07d07a00d0da2510de19c19919b0e909821a1dc1c31e128c1041ff1eb1fe19a18725f1912231172aa0b015c14614a13d1e228a1bd10b1002ad19a00008107a02706006305e01f04203703b00607406b03a03503201a1580b20410b506605f03c0d80d619a1172aa0b015c14614a13d2421661250f919a00006606304007406b03a07208007f02408307d03d0e10d11980e30d219f20729e0e525f0fd25f00008107a02706305e01f0860840670d80d61b207600002301400704b04702102501d03703602d02c02406405e08107a02708707708007d03d06605f083,
0xb13a15a1540ff28b10412f1ec20a24724700002c01b02605805402a05605001715802d04108307c06605f03c08707708608406706405e02706005d00c0b50b904c2021f020325012f05529f1621311081072122102920f42a71910d310700006605f08307c03c0b208608406713a0b91580b60b716223616200008303d07d07a00d0fd0f229f29f00001501400e00a00f0550520131fc1f917828105500001501400f00e00a1041fc1f904c04c00003703602d0b50b915a15a00002d02501d0b50b913a13a0001540b90b900005805402a02600c0b500e00a01501400f15414019a12d1041fc1f91860710b00da2510de19b04c15400002c02403703602d1160de18b1a71aa0b00b000012118609818600002301401d00704b04702106605f08307c03c0b208608406706106001500a00606405e02702b02801300907125e0981d51c21d628b25c0b00b60b716215212612e1cb1022941b50b000004103703503201a1580b207c03c02d0b508408004b08303d07d07a00d042030061060015,
0x1462320af1240fd0f20e614c00006005d00c1f117d1f100006604006305e01f04203007406b03a00900700205905203115a10c1011f71f81ea25723623600003a08408004b04804300b15413a0b915808a08808b07d07a00d0721290af15b23223610f0f20ee2892360000660630400e10cf11a10700000e00a01501400f19919b05505500005300e00a01501400f02c01b02600c05805402a0b90b503703602d03503201a15a1580b20da2510de19c19919b04c2021f020305510714416912f20a25816900006405e02706606304007406b03a07d07a00d15408408004b13a0b915829f1f51690f416617d0e10cf19822c0af15b23616900003a15a11222c22c00005d00c06005705001e19117d27d17d00000a00602b02801300908107a0271cb2681672a40d816916900006604006305e01f04203a03010c1011f71f51f500006605f08307c03c0b208607905d0b60b714414400001a0170081580b205a05804102d0b90b510724d15d12f16229f1070000b90b502501d03703602d03302e,
0x20300002c01b02600c05805402a0b90b502501d03703602d15a1582021f02032a413112f1ec20a25920300008307d03d15426a08c1310ba13100001501400f00e00a1d51fc1f91b72a400006101508707708608406706406005d00c1d51f52011312122102a427e0c61c929113100008303c07c0b20410b51080aa13113100008707708608406708107a02721221027e2a40f526e2a400008408004b13a0b915815b08c08c00008107a02708307d03d04203a0300610600151d50d82190e019726a2011ba26a00001501405405300f00e00a1d504c2900981d31d41d227327300003703602d0b90b515813a15a1541aa11821711800002301401d00704b04702103703602d0b90b515813a15a1540712350981d51c21d624716914c18b1aa1182171d500005802c02a01b01501405405300f00e00a08303d07d07a00d0de1a31a227c1041fc1fd1f928b05514c1620fd0f20cd0e61f114c00005a0580410b504e04603b03a00604804300b13a1540800b908303d07d07a00d15d1071f123614c,
0x420410371ad11a11a00008606707d00d08408004b0ff0b927313a15400906405e08107a0271b20e710e0af15b1301031b50f40f506207900007406b06e15406d0b208908808b04904401108607905d08107a02708307d03d27303a14a0ab09410e2791f310310b12910e00002c01b02600c05805402a1d51d81c81d92642640002730ff0ff00005802600c01501405405300f00e00a02c02a01b1d52910de2731a31a219027c1041fc1fd1f91b70550982601d827300001501400f0da27319b27300004b04702302102600c02a01501405405300f00e00a07a00d08307d03d15403b00607406b03a05a0580410b51d505e01f06606304015a18b1180da25119e19d2732032901c81d91041fc1fd1f92740e008c0af0ba14614a15d1012910f30fe11e29100006604006305e01f03a05905203115a10c10129d12925710100008107a02708307d03d1d504203a0300d80e02401970e000001d00704b0470211eb1ff27427400001501405405300f00e00a1d50981d42031041fc1fd1f91b7,
0x1400f0da0de19b19b00000f00e00a0da0de19919900005405300f0da0de19c19c0002740de0de0001fe1040ff0da2742740001900da0da00005802c01b02a02600c01501405405300f00e00a1d502d18b0de1a31a21902640981d31d41d22691b519000002101d0070ff1041eb01d0000230210140ff1041fe1fe00002d10410400002d02501d0ff1ec20602d00002301401d00704b0470210ff07d03d15406106001508307c03c08608406700a00602b02801300906405e08107a0271041fe1eb1ff29b1300ba10711a1a10dd1b20e70791021f42941b50f40f50621b500008408004b0ff0b927313a15415b13013000008107a08307d03d00a00627304203a03002b0280130210ff00906405e02705d00c0601d505705001e10310b1f429b1f72942831b81b50f41c916d26529b00018b11818b0000b90b503703602d02c0240ff03502e01615a13a15812f20a20624b20600002b02801307d00d00a00900608408004b0ff0b927313a15408107a0270e307910e2940af1f415b130103079,
0x1b31b30001902740da07627400006305e01f2740da0d601f00008107a0271900da0d807a0000091301040da19b1760da00002b02801319b02d1fe1991901f428019b00000a0090061041301f41f400008107a02702d13010313000001d07c13013000008408004b0b907c15b0b900008708607707c0b61630770000d71440d700008307c03c0b20d70b707c00006605f03c0b20d70b60b600005a0580410b506405e02706606304027407406b03a27307202d19015d0f30540d70d10e107d1980e30d20d700005d00c0600de1d505705001e05421a19c1c827419116d26505400006405e02719006606304027407406b03a02d0da19901d07d07a00d1540d70e10cf19819f22c1300af07d00005e01f06606304021a04203a0300410980b505905603515a1d80541580f30fe1d01252440f300005805402a1d50981d905400002a02600c1d50981c81c800002c02a01b1d50981d81d80000b909821a21a00001509809800001501405405300f00e00a0de19c0da1d51d31d41d2269015000015,
0xb907c01f0770d70b607a274]
def h2_0x34cb_sel : List (Nat × List Nat) := [
  (0, [0,1]),
  (0, [0,2]),
  (0, [1,2]),
  (0, [0,3]),
  (0, [1,3]),
  (0, [2,3]),
  (0, [0,4]),
  (0, [1,4]),
  (0, [2,4]),
  (0, [3,4]),
  (0, [0,5]),
  (0, [1,5]),
  (0, [2,5]),
  (0, [3,5]),
  (0, [4,5]),
  (0, [0,6]),
  (0, [1,6]),
  (0, [2,6]),
  (0, [3,6]),
  (0, [4,6]),
  (0, [5,6]),
  (0, [0,7]),
  (0, [1,7]),
  (0, [2,7]),
  (0, [3,7]),
  (0, [4,7]),
  (0, [5,7]),
  (0, [6,7]),
  (0, [0,8]),
  (0, [1,8]),
  (0, [2,8]),
  (0, [3,8]),
  (0, [4,8]),
  (0, [5,8]),
  (0, [6,8]),
  (0, [7,8]),
  (0, [0,9]),
  (0, [1,9]),
  (0, [2,9]),
  (0, [3,9]),
  (0, [4,9]),
  (0, [5,9]),
  (0, [6,9]),
  (0, [7,9]),
  (0, [8,9]),
  (0, [0,10]),
  (0, [1,10]),
  (0, [2,10]),
  (0, [3,10]),
  (0, [4,10]),
  (0, [5,10]),
  (0, [6,10]),
  (0, [7,10]),
  (0, [8,10]),
  (0, [9,10]),
  (0, [0,11]),
  (0, [1,11]),
  (0, [2,11]),
  (0, [3,11]),
  (0, [4,11]),
  (0, [5,11]),
  (0, [6,11]),
  (0, [7,11]),
  (0, [8,11]),
  (0, [9,11]),
  (0, [10,11]),
  (0, [0,12]),
  (0, [1,12]),
  (0, [2,12]),
  (0, [3,12]),
  (0, [4,12]),
  (0, [5,12]),
  (0, [6,12]),
  (0, [7,12]),
  (0, [8,12]),
  (0, [9,12]),
  (0, [10,12]),
  (0, [11,12]),
  (0, [0,13]),
  (0, [1,13]),
  (0, [2,13]),
  (0, [3,13]),
  (0, [4,13]),
  (0, [5,13]),
  (0, [6,13]),
  (0, [7,13]),
  (0, [8,13]),
  (0, [9,13]),
  (0, [10,13]),
  (0, [11,13]),
  (0, [12,13]),
  (0, [0,14]),
  (0, [1,14]),
  (0, [2,14]),
  (0, [4,14]),
  (0, [5,14]),
  (0, [6,14]),
  (0, [7,14]),
  (0, [8,14]),
  (0, [9,14]),
  (0, [10,14]),
  (0, [11,14]),
  (0, [12,14]),
  (0, [13,14]),
  (0, [0,15]),
  (0, [1,15]),
  (0, [2,15]),
  (0, [3,15]),
  (0, [4,15]),
  (0, [5,15]),
  (0, [6,15]),
  (0, [7,15]),
  (0, [8,15]),
  (0, [9,15]),
  (0, [10,15]),
  (0, [11,15]),
  (0, [12,15]),
  (0, [13,15]),
  (0, [14,15]),
  (0, [0,16]),
  (0, [1,16]),
  (0, [2,16]),
  (0, [3,16]),
  (0, [4,16]),
  (0, [5,16]),
  (0, [6,16]),
  (0, [7,16]),
  (0, [8,16]),
  (0, [9,16]),
  (0, [10,16]),
  (0, [11,16]),
  (0, [12,16]),
  (0, [13,16]),
  (0, [14,16]),
  (0, [15,16]),
  (1, [2]),
  (1, [4]),
  (1, [5]),
  (1, [6]),
  (3, [2,4,5,9]),
  (3, [2,4,5,12]),
  (3, [2,4,5,15]),
  (3, [2,4,5,21]),
  (3, [2,4,5,23]),
  (3, [2,4,6,23]),
  (3, [2,4,9,12]),
  (3, [2,4,9,15]),
  (3, [2,4,11,22]),
  (3, [2,4,12,18]),
  (3, [2,4,15,18]),
  (3, [2,4,15,21]),
  (3, [2,4,16,21]),
  (3, [2,4,16,22]),
  (3, [2,4,16,23]),
  (3, [2,5,9,12]),
  (3, [2,5,9,15]),
  (3, [2,5,9,16]),
  (3, [2,5,9,23]),
  (3, [2,5,11,22]),
  (3, [2,5,11,23]),
  (3, [2,5,12,18]),
  (3, [2,5,15,18]),
  (3, [2,5,15,22]),
  (3, [2,5,16,22]),
  (3, [2,6,9,12]),
  (3, [2,6,9,15]),
  (3, [2,6,9,16]),
  (3, [2,6,11,21]),
  (3, [2,6,11,22]),
  (3, [2,6,11,23]),
  (3, [2,6,12,22]),
  (3, [2,6,15,21]),
  (3, [2,6,16,22]),
  (3, [2,9,12,15]),
  (3, [2,9,12,23]),
  (3, [2,9,15,21]),
  (3, [2,9,16,21]),
  (3, [2,9,16,23]),
  (3, [2,11,16,21]),
  (3, [2,11,16,22]),
  (3, [2,11,16,23]),
  (3, [2,11,18,21]),
  (3, [2,11,18,23]),
  (3, [2,12,15,18]),
  (3, [2,12,15,22]),
  (3, [2,12,18,23]),
  (3, [2,15,18,21]),
  (3, [4,5,6,15]),
  (3, [4,5,9,23]),
  (3, [4,5,11,21]),
  (3, [4,5,11,22]),
  (3, [4,5,11,23]),
  (3, [4,5,12,22]),
  (3, [4,5,12,23]),
  (3, [4,5,15,18]),
  (3, [4,5,15,21]),
  (3, [4,5,15,22]),
  (3, [4,5,16,21]),
  (3, [4,5,16,23]),
  (3, [4,5,18,23]),
  (3, [4,6,9,21]),
  (3, [4,6,11,18]),
  (3, [4,6,11,22]),
  (3, [4,6,11,23]),
  (3, [4,6,12,22]),
  (3, [4,6,12,23]),
  (3, [4,6,15,21]),
  (3, [4,6,15,22]),
  (3, [4,6,16,21]),
  (3, [4,6,16,22]),
  (3, [4,6,16,23]),
  (3, [4,9,12,15]),
  (3, [4,9,12,23]),
  (3, [4,9,15,21]),
  (3, [4,9,16,21]),
  (3, [4,9,16,23]),
  (3, [4,11,16,21]),
  (3, [4,11,16,22]),
  (3, [4,11,16,23]),
  (3, [4,11,18,21]),
  (3, [4,11,18,23]),
  (3, [4,12,15,18]),
  (3, [4,12,15,22]),
  (3, [4,12,18,23]),
  (3, [4,15,18,21]),
  (3, [5,6,9,12]),
  (3, [5,6,9,15]),
  (3, [5,6,9,21]),
  (3, [5,6,11,18]),
  (3, [5,6,11,21]),
  (3, [5,6,11,22]),
  (3, [5,6,11,23]),
  (3, [5,6,12,22]),
  (3, [5,6,12,23]),
  (3, [5,6,15,18]),
  (3, [5,6,15,21]),
  (3, [5,6,15,22]),
  (3, [5,6,16,22]),
  (3, [5,6,16,23]),
  (3, [5,6,18,23]),
  (3, [5,9,12,15]),
  (3, [5,9,12,23]),
  (3, [5,9,15,21]),
  (3, [5,9,16,21]),
  (3, [5,9,16,23]),
  (3, [5,11,16,21]),
  (3, [5,11,16,22]),
  (3, [5,11,16,23]),
  (3, [5,11,18,21]),
  (3, [5,11,18,23]),
  (3, [5,12,15,18]),
  (3, [5,12,15,22]),
  (3, [5,12,18,23]),
  (3, [5,15,18,21]),
  (3, [6,9,12,15]),
  (3, [6,9,12,23]),
  (3, [6,9,15,21]),
  (3, [6,9,16,21]),
  (3, [6,9,16,23]),
  (3, [6,11,16,21]),
  (3, [6,11,16,22]),
  (3, [6,11,16,23]),
  (3, [6,11,18,21]),
  (3, [6,11,18,23]),
  (3, [6,12,15,18]),
  (3, [6,12,15,22]),
  (3, [6,12,18,23]),
  (3, [6,15,18,21]),
  (4, [0,2,4,5]),
  (4, [0,2,4,6]),
  (4, [0,2,5,6]),
  (4, [0,4,5,6]),
  (4, [2,4,9,11]),
  (4, [2,4,9,18]),
  (4, [2,4,11,12]),
  (4, [2,4,11,15]),
  (4, [2,4,11,20]),
  (4, [2,4,12,16]),
  (4, [2,4,12,21]),
  (4, [2,4,15,16]),
  (4, [2,4,15,23]),
  (4, [2,4,16,18]),
  (4, [2,4,18,20]),
  (4, [2,4,21,23]),
  (4, [2,5,9,11]),
  (4, [2,5,9,18]),
  (4, [2,5,11,12]),
  (4, [2,5,11,15]),
  (4, [2,5,12,16]),
  (4, [2,5,12,21]),
  (4, [2,5,15,16]),
  (4, [2,5,15,23]),
  (4, [2,5,16,18]),
  (4, [2,5,21,23]),
  (4, [2,6,7,16]),
  (4, [2,6,9,11]),
  (4, [2,6,9,18]),
  (4, [2,6,11,12]),
  (4, [2,6,11,15]),
  (4, [2,6,11,20]),
  (4, [2,6,12,16]),
  (4, [2,6,12,21]),
  (4, [2,6,15,16]),
  (4, [2,6,15,23]),
  (4, [2,6,16,18]),
  (4, [2,6,16,20]),
  (4, [2,6,21,23]),
  (4, [2,6,22,23]),
  (4, [2,7,8,16]),
  (4, [2,7,9,11]),
  (4, [2,7,9,22]),
  (4, [2,7,11,15]),
  (4, [2,7,11,20]),
  (4, [2,7,15,16]),
  (4, [2,7,15,23]),
  (4, [2,7,22,23]),
  (4, [2,8,9,10]),
  (4, [2,8,9,17]),
  (4, [2,8,10,23]),
  (4, [2,8,12,16]),
  (4, [2,8,12,21]),
  (4, [2,8,16,17]),
  (4, [2,8,17,21]),
  (4, [2,8,21,23]),
  (4, [2,9,10,11]),
  (4, [2,9,10,18]),
  (4, [2,9,11,13]),
  (4, [2,9,13,22]),
  (4, [2,9,17,18]),
  (4, [2,9,18,22]),
  (4, [2,10,11,12]),
  (4, [2,10,18,19]),
  (4, [2,11,12,13]),
  (4, [2,11,12,20]),
  (4, [2,11,13,15]),
  (4, [2,11,15,19]),
  (4, [2,11,19,20]),
  (4, [2,12,13,21]),
  (4, [2,12,14,16]),
  (4, [2,12,16,20]),
  (4, [2,12,20,21]),
  (4, [2,14,15,16]),
  (4, [2,14,15,23]),
  (4, [2,14,16,18]),
  (4, [2,14,22,23]),
  (4, [2,15,16,17]),
  (4, [2,15,19,23]),
  (4, [2,16,17,18]),
  (4, [2,16,18,20]),
  (4, [2,17,18,19]),
  (4, [2,17,19,21]),
  (4, [2,18,20,22]),
  (4, [2,19,20,21]),
  (4, [2,19,21,23]),
  (4, [2,21,22,23]),
  (4, [4,5,7,9]),
  (4, [4,5,8,9]),
  (4, [4,5,8,23]),
  (4, [4,5,9,11]),
  (4, [4,5,9,13]),
  (4, [4,5,9,18]),
  (4, [4,5,11,12]),
  (4, [4,5,11,15]),
  (4, [4,5,12,16]),
  (4, [4,5,12,21]),
  (4, [4,5,14,23]),
  (4, [4,5,15,16]),
  (4, [4,5,15,23]),
  (4, [4,5,16,18]),
  (4, [4,5,19,21]),
  (4, [4,5,19,23]),
  (4, [4,5,21,23]),
  (4, [4,6,7,9]),
  (4, [4,6,9,11]),
  (4, [4,6,9,18]),
  (4, [4,6,11,12]),
  (4, [4,6,11,15]),
  (4, [4,6,11,20]),
  (4, [4,6,12,14]),
  (4, [4,6,12,16]),
  (4, [4,6,12,21]),
  (4, [4,6,14,18]),
  (4, [4,6,15,16]),
  (4, [4,6,15,23]),
  (4, [4,6,16,18]),
  (4, [4,6,18,19]),
  (4, [4,6,18,20]),
  (4, [4,6,21,23]),
  (4, [4,7,8,16]),
  (4, [4,7,8,23]),
  (4, [4,7,9,11]),
  (4, [4,7,11,15]),
  (4, [4,7,11,20]),
  (4, [4,7,15,16]),
  (4, [4,7,15,23]),
  (4, [4,8,9,10]),
  (4, [4,8,9,17]),
  (4, [4,8,10,12]),
  (4, [4,8,10,23]),
  (4, [4,8,12,16]),
  (4, [4,8,12,21]),
  (4, [4,8,16,17]),
  (4, [4,8,21,23]),
  (4, [4,9,10,11]),
  (4, [4,9,10,18]),
  (4, [4,9,11,13]),
  (4, [4,9,17,18]),
  (4, [4,9,18,22]),
  (4, [4,10,11,12]),
  (4, [4,10,14,23]),
  (4, [4,11,12,13]),
  (4, [4,11,12,20]),
  (4, [4,11,13,15]),
  (4, [4,11,15,19]),
  (4, [4,11,19,20]),
  (4, [4,12,13,14]),
  (4, [4,12,13,21]),
  (4, [4,12,14,16]),
  (4, [4,12,16,20]),
  (4, [4,12,20,21]),
  (4, [4,13,14,15]),
  (4, [4,13,15,17]),
  (4, [4,14,15,16]),
  (4, [4,14,15,23]),
  (4, [4,14,16,18]),
  (4, [4,15,16,17]),
  (4, [4,15,17,19]),
  (4, [4,15,19,23]),
  (4, [4,16,17,18]),
  (4, [4,16,18,20]),
  (4, [4,17,18,19]),
  (4, [4,17,19,21]),
  (4, [4,18,20,22]),
  (4, [4,19,21,23]),
  (4, [4,21,22,23]),
  (4, [5,6,7,16]),
  (4, [5,6,9,11]),
  (4, [5,6,9,18]),
  (4, [5,6,11,12]),
  (4, [5,6,11,15]),
  (4, [5,6,12,16]),
  (4, [5,6,12,21]),
  (4, [5,6,13,15]),
  (4, [5,6,15,16]),
  (4, [5,6,15,23]),
  (4, [5,6,16,18]),
  (4, [5,6,21,23]),
  (4, [5,7,9,11]),
  (4, [5,7,9,22]),
  (4, [5,7,11,15]),
  (4, [5,7,15,16]),
  (4, [5,7,15,23]),
  (4, [5,7,22,23]),
  (4, [5,8,9,10]),
  (4, [5,8,9,17]),
  (4, [5,8,12,16]),
  (4, [5,8,12,21]),
  (4, [5,8,21,23]),
  (4, [5,9,10,11]),
  (4, [5,9,10,18]),
  (4, [5,9,11,13]),
  (4, [5,9,13,17]),
  (4, [5,9,13,22]),
  (4, [5,9,17,18]),
  (4, [5,9,18,22]),
  (4, [5,10,11,12]),
  (4, [5,11,12,13]),
  (4, [5,11,12,20]),
  (4, [5,11,13,15]),
  (4, [5,11,15,19]),
  (4, [5,12,13,21]),
  (4, [5,12,14,16]),
  (4, [5,12,16,20]),
  (4, [5,12,20,21]),
  (4, [5,13,21,22]),
  (4, [5,14,15,16]),
  (4, [5,14,15,23]),
  (4, [5,14,16,18]),
  (4, [5,14,18,22]),
  (4, [5,14,22,23]),
  (4, [5,15,16,17]),
  (4, [5,15,19,23]),
  (4, [5,16,17,18]),
  (4, [5,16,18,20]),
  (4, [5,18,20,22]),
  (4, [5,19,21,23]),
  (4, [5,20,21,22]),
  (4, [5,21,22,23]),
  (4, [6,7,8,16]),
  (4, [6,7,9,11]),
  (4, [6,7,11,15]),
  (4, [6,7,15,16]),
  (4, [6,7,15,23]),
  (4, [6,7,22,23]),
  (4, [6,8,10,23]),
  (4, [6,8,12,16]),
  (4, [6,8,12,21]),
  (4, [6,8,16,17]),
  (4, [6,8,21,23]),
  (4, [6,9,10,11]),
  (4, [6,9,10,18]),
  (4, [6,9,11,13]),
  (4, [6,9,17,18]),
  (4, [6,9,18,22]),
  (4, [6,10,11,12]),
  (4, [6,10,12,14]),
  (4, [6,10,18,19]),
  (4, [6,11,12,13]),
  (4, [6,11,12,20]),
  (4, [6,11,13,15]),
  (4, [6,11,15,19]),
  (4, [6,12,13,14]),
  (4, [6,12,13,21]),
  (4, [6,12,14,16]),
  (4, [6,12,16,20]),
  (4, [6,12,20,21]),
  (4, [6,13,21,22]),
  (4, [6,14,15,16]),
  (4, [6,14,15,23]),
  (4, [6,14,16,18]),
  (4, [6,14,18,22]),
  (4, [6,15,16,17]),
  (4, [6,15,19,23]),
  (4, [6,16,17,18]),
  (4, [6,16,18,20]),
  (4, [6,17,19,21]),
  (4, [6,18,20,22]),
  (4, [6,19,21,23]),
  (4, [6,20,21,22]),
  (4, [6,21,22,23]),
  (5, [2,4,5,7,13]),
  (5, [2,4,5,8,13]),
  (5, [2,4,7,10,13]),
  (5, [2,4,7,10,17]),
  (5, [2,4,7,12,17]),
  (5, [2,4,7,12,19]),
  (5, [2,4,7,13,18]),
  (5, [2,4,7,13,19]),
  (5, [2,4,7,14,17]),
  (5, [2,4,7,14,19]),
  (5, [2,4,7,14,21]),
  (5, [2,4,8,13,18]),
  (5, [2,4,8,13,19]),
  (5, [2,4,8,13,20]),
  (5, [2,4,8,14,19]),
  (5, [2,4,8,14,20]),
  (5, [2,4,8,15,20]),
  (5, [2,4,8,19,22]),
  (5, [2,4,9,14,19]),
  (5, [2,4,9,14,20]),
  (5, [2,4,9,15,20]),
  (5, [2,4,10,13,16]),
  (5, [2,4,10,13,20]),
  (5, [2,4,10,15,20]),
  (5, [2,4,10,17,20]),
  (5, [2,4,10,17,22]),
  (5, [2,4,11,14,17]),
  (5, [2,4,13,16,19]),
  (5, [2,4,14,17,20]),
  (5, [2,5,7,10,13]),
  (5, [2,5,7,12,17]),
  (5, [2,5,7,12,19]),
  (5, [2,5,7,13,18]),
  (5, [2,5,7,13,19]),
  (5, [2,5,7,14,17]),
  (5, [2,5,7,14,19]),
  (5, [2,5,8,13,19]),
  (5, [2,5,8,13,20]),
  (5, [2,5,8,14,19]),
  (5, [2,5,8,14,20]),
  (5, [2,5,8,15,18]),
  (5, [2,5,8,15,20]),
  (5, [2,5,8,19,22]),
  (5, [2,5,9,14,19]),
  (5, [2,5,10,13,16]),
  (5, [2,5,10,13,20]),
  (5, [2,5,10,17,22]),
  (5, [2,5,11,14,17]),
  (5, [2,5,13,16,19]),
  (5, [2,5,14,17,20]),
  (5, [2,6,7,10,13]),
  (5, [2,6,7,10,17]),
  (5, [2,6,7,12,17]),
  (5, [2,6,7,12,19]),
  (5, [2,6,7,13,18]),
  (5, [2,6,7,13,19]),
  (5, [2,6,7,14,17]),
  (5, [2,6,7,14,21]),
  (5, [2,6,8,11,14]),
  (5, [2,6,8,13,20]),
  (5, [2,6,8,14,19]),
  (5, [2,6,8,14,20]),
  (5, [2,6,8,15,20]),
  (5, [2,6,8,19,22]),
  (5, [2,6,9,14,19]),
  (5, [2,6,9,14,20]),
  (5, [2,6,10,13,16]),
  (5, [2,6,10,13,20]),
  (5, [2,6,10,17,20]),
  (5, [2,6,11,14,17]),
  (5, [2,6,14,17,20]),
  (5, [4,5,7,10,13]),
  (5, [4,5,7,10,17]),
  (5, [4,5,7,12,19]),
  (5, [4,5,7,13,19]),
  (5, [4,5,7,14,17]),
  (5, [4,5,7,14,19]),
  (5, [4,5,8,11,14]),
  (5, [4,5,8,13,18]),
  (5, [4,5,8,13,20]),
  (5, [4,5,8,14,19]),
  (5, [4,5,8,14,20]),
  (5, [4,5,8,15,20]),
  (5, [4,5,8,19,22]),
  (5, [4,5,9,15,20]),
  (5, [4,5,10,13,16]),
  (5, [4,5,10,13,20]),
  (5, [4,5,10,15,20]),
  (5, [4,5,10,17,22]),
  (5, [4,5,11,14,17]),
  (5, [4,5,13,16,19]),
  (5, [4,5,13,20,23]),
  (5, [4,5,17,20,23]),
  (5, [4,6,7,10,13]),
  (5, [4,6,7,10,17]),
  (5, [4,6,7,12,17]),
  (5, [4,6,7,12,19]),
  (5, [4,6,7,13,19]),
  (5, [4,6,7,14,17]),
  (5, [4,6,7,14,19]),
  (5, [4,6,7,14,21]),
  (5, [4,6,8,11,14]),
  (5, [4,6,8,13,19]),
  (5, [4,6,8,13,20]),
  (5, [4,6,8,14,19]),
  (5, [4,6,8,14,20]),
  (5, [4,6,8,15,20]),
  (5, [4,6,8,19,22]),
  (5, [4,6,9,14,20]),
  (5, [4,6,10,13,16]),
  (5, [4,6,10,13,20]),
  (5, [4,6,10,15,20]),
  (5, [4,6,10,17,22]),
  (5, [4,6,11,14,17]),
  (5, [4,6,11,17,22]),
  (5, [4,6,13,20,23]),
  (5, [4,6,14,17,20]),
  (5, [4,6,17,20,23]),
  (5, [5,6,7,10,13]),
  (5, [5,6,7,12,19]),
  (5, [5,6,7,13,19]),
  (5, [5,6,7,14,17]),
  (5, [5,6,7,14,19]),
  (5, [5,6,8,13,20]),
  (5, [5,6,8,14,19]),
  (5, [5,6,8,14,20]),
  (5, [5,6,8,15,20]),
  (5, [5,6,8,19,22]),
  (5, [5,6,9,14,20]),
  (5, [5,6,10,13,16]),
  (5, [5,6,10,13,20]),
  (5, [5,6,10,15,20]),
  (5, [5,6,10,17,22]),
  (5, [5,6,11,14,17]),
  (5, [5,6,11,17,22]),
  (5, [5,6,14,17,20]),
  (5, [5,6,17,20,23])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert_0x34cb : checkRef 12 12 4095 255 731 108 (2 ^ 667 - 1)
    (h2_0x34cb_sel.map (fun r => clauseOf r.1 r.2)) h2_0x34cb_chunks = true ∧
    h2_0x34cb_sel.all (wf 0x34cb) = true := by
  refine ⟨by decide +kernel, by decide +kernel⟩
end P17Glue

namespace P17Glue

open Finset SimpleGraph OMA.R45

def listBits : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.lor (bit x) (listBits xs)

theorem testBit_listBits (L : List Nat) (w : Nat) : (listBits L).testBit w = true ↔ w ∈ L := by
  induction L with
  | nil => simp [listBits]
  | cons x xs ih =>
    simp only [listBits, testBit_lor, testBit_bit, Bool.or_eq_true, decide_eq_true_eq, ih, List.mem_cons]
    exact or_congr eq_comm Iff.rfl

def arcMasks : List Nat := [0x8c5b, 0x34cb, 0x694b, 0xd18b, 0x94b3, 0x58d3, 0x9963, 0x2da3]

/-- Mirror of cdcl/maskcnf.py: units, P17 triangles, P17 independent 4-sets, cardinality, blocking. -/
def maskF : List (Nat × Nat) :=
  [(bit 0, 0), (bit 1, 0)] ++
  (cliquesAux p17w true 3 17 0 []).map (fun L => (0, listBits L)) ++
  (subs (2 ^ 17 - 4) 10 17 0 []).map (fun L => (listBits L, 0)) ++
  arcMasks.map (fun r => (Nat.xor r (2 ^ 17 - 1), r))

/-- Membership assignment of an 8-set `M` of block vertices. -/
noncomputable def mAsg (M : Finset (Fin 24)) (i : Nat) : Bool := by
  classical
  exact decide (∃ h : i < 17, (⟨7 + i, by omega⟩ : Fin 24) ∈ M)

theorem mAsg_iff (M : Finset (Fin 24)) {i : Nat} (hi : i < 17) :
    mAsg M i = true ↔ (⟨7 + i, by omega⟩ : Fin 24) ∈ M := by
  unfold mAsg
  simp only [decide_eq_true_eq]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hi, h⟩⟩

end P17Glue

namespace P17Glue

open Finset SimpleGraph OMA.R45

/-- Block vertex `7 + i`. -/
def bv (i : Nat) (hi : i < 17) : Fin 24 := ⟨7 + i, by omega⟩

theorem block_adj (G : SimpleGraph (Fin 24))
    (hblock : ∀ i j : Fin 24, 7 ≤ i.val → i < j →
      (G.Adj i j ↔ p17w.testBit ((j.val - 7) * (j.val - 7 - 1) / 2 + (i.val - 7)) = true))
    {a b : Nat} (ha : a < 17) (hb : b < 17) (hab : a < b) :
    G.Adj (bv a ha) (bv b hb) ↔ edgeBit p17w a b = true := by
  have h := hblock (bv a ha) (bv b hb) (by simp [bv]) (by rw [Fin.lt_def]; simp [bv]; omega)
  rw [h]
  unfold edgeBit
  have e : (7 + b - 7) * (7 + b - 7 - 1) / 2 + (7 + a - 7) = b * (b - 1) / 2 + a := by
    simp
  simp only [bv] at *
  rw [e]

theorem maskF_sound (G : SimpleGraph (Fin 24)) (M : Finset (Fin 24))
    (hI : Gᶜ.CliqueFree 5)
    (hblock : ∀ i j : Fin 24, 7 ≤ i.val → i < j →
      (G.Adj i j ↔ p17w.testBit ((j.val - 7) * (j.val - 7 - 1) / 2 + (i.val - 7)) = true))
    (hX : ∀ y : Fin 24, 7 ≤ y.val → ¬ G.Adj 0 y)
    (hsub : ∀ v ∈ M, 7 ≤ v.val) (hcard : M.card = 8)
    (hT : ∀ S : Finset (Fin 24), (∀ v ∈ S, v.val < 2 ∨ v ∈ M) → ¬ G.IsNClique 3 S)
    (h0 : bv 0 (by decide) ∈ M) (h1 : bv 1 (by decide) ∈ M)
    (hnot : ∀ r ∈ arcMasks, ∃ i < 17, mAsg M i ≠ r.testBit i) :
    ∀ cl ∈ maskF, validCl (mAsg M) cl := by
  intro cl hcl
  unfold maskF at hcl
  simp only [List.mem_append] at hcl
  rcases hcl with (((hu | ht) | hz) | hr)
  · -- units
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · exact ⟨by simp, ⟨0, Or.inl ⟨by rw [testBit_bit]; simp, (mAsg_iff M (by decide)).mpr h0⟩⟩⟩
    · exact ⟨by simp, ⟨1, Or.inl ⟨by rw [testBit_bit]; simp, (mAsg_iff M (by decide)).mpr h1⟩⟩⟩
  · -- P17 triangle: not all in M
    obtain ⟨L, hL, rfl⟩ := List.mem_map.mp ht
    have hs := cliquesAux_spec p17w true 17 3 0 [] (by simp) (by simp) (by simp) L hL
    have hlt : ∀ x ∈ L, x < 17 := by simpa using hs.2.2.1
    refine ⟨by simp, ?_⟩
    unfold sat
    by_contra hall
    have hin : ∀ x ∈ L, ∀ hx : x < 17, bv x hx ∈ M := by
      intro x hx hx17
      cases hv : mAsg M x
      · exact (hall ⟨x, Or.inr ⟨(testBit_listBits L x).mpr hx, hv⟩⟩).elim
      · exact (mAsg_iff M hx17).mp hv
    obtain ⟨S, hScard, hSmem⟩ := list_to_finset_fin hs.2.1 hlt
    let T : Finset (Fin 24) := S.map ⟨fun i => bv i.val i.isLt, by intro a b h; simpa [bv, Fin.ext_iff] using h⟩
    apply hT T
    · intro v hv
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hv
      exact Or.inr (hin i.val ((hSmem i).mp hi) i.isLt)
    · refine ⟨?_, by simp [T, hScard, hs.1]⟩
      intro x hx y hy hxy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hy
      have hij : i ≠ j := fun h => hxy (by rw [h])
      rcases lt_or_gt_of_ne hij with h | h
      · exact (block_adj G hblock i.isLt j.isLt h).mpr
          (hs.2.2.2 i.val ((hSmem i).mp hi) j.val ((hSmem j).mp hj) h)
      · exact ((block_adj G hblock j.isLt i.isLt h).mpr
          (hs.2.2.2 j.val ((hSmem j).mp hj) i.val ((hSmem i).mp hi) h)).symm
  · -- cardinality: every 10-subset of 2..16 meets M
    obtain ⟨Z, hZ, rfl⟩ := List.mem_map.mp hz
    have hs := subs_spec (2 ^ 17 - 4) 17 10 0 [] (by simp) (by simp) (by simp) Z hZ
    have hlt : ∀ x ∈ Z, x < 17 := by simpa using hs.2.2.1
    refine ⟨by simp, ?_⟩
    unfold sat
    by_contra hall
    have hout : ∀ z ∈ Z, ∀ hz : z < 17, bv z hz ∉ M := by
      intro z hz hz17 hm
      exact hall ⟨z, Or.inl ⟨(testBit_listBits Z z).mpr hz, (mAsg_iff M hz17).mpr hm⟩⟩
    have hle : M.card ≤ (Finset.range 17 \ Z.toFinset).card := by
      refine Finset.card_le_card_of_injOn (fun v => v.val - 7) ?_ ?_
      · intro v hv
        have h7 := hsub v hv
        simp only [Finset.coe_sdiff, Set.mem_diff, Finset.mem_coe, Finset.mem_range, List.mem_toFinset]
        refine ⟨by omega, fun hz => hout _ hz (by omega) ?_⟩
        have : bv (v.val - 7) (by omega) = v := by ext; simp [bv]; omega
        rw [this]; exact hv
      · intro a ha b hb hab
        have := hsub a ha; have := hsub b hb
        ext; simp only at hab; omega
    have hZcard : Z.toFinset.card = 10 := by
      rw [List.toFinset_card_of_nodup (hs.2.1.imp (fun h => Nat.ne_of_lt h)), hs.1]; simp
    have hsubZ : Z.toFinset ⊆ Finset.range 17 := by
      intro z hz; rw [List.mem_toFinset] at hz; exact Finset.mem_range.mpr (hlt z hz)
    rw [Finset.card_sdiff_of_subset hsubZ, Finset.card_range, hZcard] at hle
    omega
  · -- blocking: M differs from each arc mask
    obtain ⟨r, hrm, rfl⟩ := List.mem_map.mp hr
    obtain ⟨i, hi, hne⟩ := hnot r hrm
    have hr17 : r < 2 ^ 17 := by
      simp only [arcMasks, List.mem_cons, List.not_mem_nil, or_false] at hrm
      rcases hrm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    refine ⟨?_, ⟨i, ?_⟩⟩
    · apply Nat.eq_of_testBit_eq
      intro w
      rw [Nat.zero_testBit, Nat.testBit_and]
      rw [show Nat.xor r (2 ^ 17 - 1) = r ^^^ (2 ^ 17 - 1) from rfl, Nat.testBit_xor,
        Nat.testBit_two_pow_sub_one]
      by_cases hw : w < 17
      · cases r.testBit w <;> simp [hw]
      · have : r.testBit w = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hr17 (Nat.pow_le_pow_right (by decide) (by omega)))
        simp [this]
    · show ((Nat.xor r (2 ^ 17 - 1)).testBit i = true ∧ mAsg M i = true) ∨
        (r.testBit i = true ∧ mAsg M i = false)
      rw [show Nat.xor r (2 ^ 17 - 1) = r ^^^ (2 ^ 17 - 1) from rfl, Nat.testBit_xor,
        Nat.testBit_two_pow_sub_one]
      cases hb : r.testBit i <;> cases ha : mAsg M i <;> simp_all

end P17Glue

namespace P17Glue
open OMA.R45
def mask_fmask : Nat := 0x1fe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000044200111800400010004010000000000080001040000000000000000000000000000000000000000002000601900041dd00000015401400000681d200000014000020000001400048200000000000000010004000018000000019408000000000000008802000000018510000000000000008806000000000000000000804004000000000000000000000000000002001000000000041aa0000000aa00800000558a00000008a000010000000a0008000000000000000000000010600000000220048000000000000680000000000000000000000000080012010000000000000000000000000000000002000000000000000005448b84aa8029119f
def mask_chunks : List Nat := [
0x500400300200106c00706102502f03004002c03603309602500000500400301201404004000000500400303c03001103000000500400301903203a02f01102f00000500400301703e03201203200000500400301f01902506902500000500400302602701f01401f00000200500400300907d07e06100d01206b06100000500400307906101406100000500400307e07200d07e00000500400300200101906907007d06409007d00000500400301706907601206900000200500400305004f00900e00c07a07f06c01206c00000100500400303404f01700602804f00000500400304e04f01804f00000500400303401801705705901103400000500400300104105503400603400000500400301100f04104100000100500400308e08c03700605805a05001105000000500400302903704201103700000200500400300900d08b08c08401408c00000200500400304300908708e08001008e00000500400300104305b006043000001002005005000001002004004000001002003003,
0x301e03806e05c01503800000200500800403100300a00903803800000501e00800400300200100602100a00903503103f03d02a09503100001e00500400800301301603103100000500400800301e01701403502b01603500000200500400800301e02106500b01406a06001602100000500400800301e06505e07701506500001e00500800400301301606506500000501e00800400300200101702100e07401306709202100000500400800301e05d07401507400001e00500800400301c01501202102100000500800400301e01c01b01601c00000101e00800800000200100500400302500a00b04d01a07c00606800e01e02201201e00000500400307506801206800000500400302400e00c07c07c00000500400300200104602404c04909402400000500400300106608d04d02300704d00000100500400307b00708908d00d08d00000500400306d07b00d07b00000100500400300601d07306605f00d06600000500400300200101207307809107300000500400301d02001201d,
0x7104703100c07100000500b00801601300403100300908603100000500b00801600401303100300904704700001e00a01507100200100500b00801601300403100300909305600900000200a00b00b00000200500801301600403100308500a00905400a00000500801601300403100307104508500c08500001e01501601600001e01501301300001e00500800403100301805104801508108204400e01500000500800403100307104808800c04800000207100500800403100300a00900f05105100000207100500800403100300b04b00900f05205301801800000500403100800308304a04b01804b00000501e00800403107100300200100c08a08308f08300000200500400803100303800b02e03b00907106f01807100000500403100800303b03901803b00001e00500400803100300201301602e06300902e00001e00500800403100300203801301602d062009038000005008004031]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mask_cert : checkRef 12 12 4095 255 68 19 mask_fmask maskF mask_chunks = true := by
  decide +kernel

/-- Orbit step: an 8-set of the block through the arc (block vertices 7, 8) is one of the 8 arc placements. -/
theorem arc_placement (G : SimpleGraph (Fin 24)) (M : Finset (Fin 24))
    (hI : Gᶜ.CliqueFree 5)
    (hblock : ∀ i j : Fin 24, 7 ≤ i.val → i < j →
      (G.Adj i j ↔ p17w.testBit ((j.val - 7) * (j.val - 7 - 1) / 2 + (i.val - 7)) = true))
    (hX : ∀ y : Fin 24, 7 ≤ y.val → ¬ G.Adj 0 y)
    (hsub : ∀ v ∈ M, 7 ≤ v.val) (hcard : M.card = 8)
    (hT : ∀ S : Finset (Fin 24), (∀ v ∈ S, v.val < 2 ∨ v ∈ M) → ¬ G.IsNClique 3 S)
    (h0 : bv 0 (by decide) ∈ M) (h1 : bv 1 (by decide) ∈ M) :
    ∃ r ∈ arcMasks, ∀ i < 17, mAsg M i = r.testBit i := by
  by_contra hn
  push Not at hn
  exact checkRef_sound mask_cert (mAsg M) (maskF_sound G M hI hblock hX hsub hcard hT h0 h1 hn)
end P17Glue

namespace P17Glue

open Finset SimpleGraph OMA.R45

/-- P17 adjacency on block indices `< 17`. -/
def padj (i j : Nat) : Bool :=
  if i < j then p17w.testBit (ev i j) else if j < i then p17w.testBit (ev j i) else false

def sqs : List Nat := [1, 2, 4, 8, 9, 13, 15, 16]

def aff (s t x : Nat) : Nat := (s * x + t) % 17

/-- Affine maps with a square slope are injective automorphisms of P17 on `0..16`. -/
theorem aff_auto : ∀ s ∈ sqs, ∀ t < 17, ∀ i < 17, ∀ j < 17,
    padj (aff s t i) (aff s t j) = padj i j ∧ (aff s t i = aff s t j → i = j) := by
  decide +kernel

/-- The slope of an edge `x ~ y` is a square. -/
theorem arc_sq : ∀ x < 17, ∀ y < 17, padj x y = true → (y + 17 - x) % 17 ∈ sqs := by
  decide +kernel

end P17Glue

namespace P17Glue

open Finset SimpleGraph OMA.R45

/-- Fix `0..6`, act on the block by `z ↦ s z + t (mod 17)`. -/
def affFun (s t : Nat) (v : Fin 24) : Fin 24 :=
  if h : 7 ≤ v.val then ⟨7 + aff s t (v.val - 7), by unfold aff; have := Nat.mod_lt (s * (v.val - 7) + t) (show 17 > 0 by decide); omega⟩ else v

theorem affFun_low (s t : Nat) {v : Fin 24} (h : v.val < 7) : affFun s t v = v := by
  unfold affFun; rw [dif_neg (by omega)]

theorem affFun_block (s t : Nat) {v : Fin 24} (h : 7 ≤ v.val) :
    (affFun s t v).val = 7 + aff s t (v.val - 7) := by
  unfold affFun; rw [dif_pos h]

theorem affFun_inj {s t : Nat} (hs : s ∈ sqs) (ht : t < 17) : Function.Injective (affFun s t) := by
  intro a b hab
  by_cases ha : 7 ≤ a.val <;> by_cases hb : 7 ≤ b.val
  · have h := congrArg Fin.val hab
    rw [affFun_block s t ha, affFun_block s t hb] at h
    have := ((aff_auto s hs t ht (a.val - 7) (by omega) (b.val - 7) (by omega)).2 (by omega))
    ext; omega
  · have h := congrArg Fin.val hab
    rw [affFun_block s t ha, affFun_low s t (by omega)] at h
    omega
  · have h := congrArg Fin.val hab
    rw [affFun_low s t (by omega), affFun_block s t hb] at h
    omega
  · rw [affFun_low s t (by omega), affFun_low s t (by omega)] at hab
    exact hab

noncomputable def affEquiv {s t : Nat} (hs : s ∈ sqs) (ht : t < 17) : Fin 24 ≃ Fin 24 :=
  Equiv.ofBijective (affFun s t) ⟨affFun_inj hs ht, Finite.surjective_of_injective (affFun_inj hs ht)⟩

/-- `padj` agrees with the block hypothesis in both orders. -/
theorem block_padj (G : SimpleGraph (Fin 24))
    (hblock : ∀ i j : Fin 24, 7 ≤ i.val → i < j →
      (G.Adj i j ↔ p17w.testBit ((j.val - 7) * (j.val - 7 - 1) / 2 + (i.val - 7)) = true))
    {x y : Fin 24} (hx : 7 ≤ x.val) (hy : 7 ≤ y.val) (hxy : x ≠ y) :
    G.Adj x y ↔ padj (x.val - 7) (y.val - 7) = true := by
  rcases lt_or_gt_of_ne hxy with h | h
  · have hv : x.val < y.val := h
    rw [hblock x y hx h]
    unfold padj ev
    rw [if_pos (by omega)]
  · have hv : y.val < x.val := h
    rw [G.adj_comm, hblock y x hy h]
    unfold padj ev
    rw [if_neg (by omega), if_pos (by omega)]

end P17Glue

namespace P17Glue

open Finset SimpleGraph OMA.R45

lemma map_clique24 {n m k : ℕ} {G : SimpleGraph (Fin n)} {H : SimpleGraph (Fin m)}
    (e : G ↪g H) {S : Finset (Fin n)} (hs : G.IsNClique k S) :
    H.IsNClique k (S.map e.toEmbedding) := by
  refine ⟨?_, (Finset.card_map _).trans hs.card_eq⟩
  intro x hx y hy hxy
  obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hy
  exact e.map_adj_iff.mpr (hs.isClique hi hj (fun h => hxy (congrArg e h)))

/-- The hypotheses of `H2` for a graph `G` and an 8-set `M` of the block. -/
structure Frame (G : SimpleGraph (Fin 24)) (M : Finset (Fin 24)) : Prop where
  hK : G.CliqueFree 4
  hI : Gᶜ.CliqueFree 5
  blk : ∀ i j : Fin 24, 7 ≤ i.val → i < j →
    (G.Adj i j ↔ p17w.testBit ((j.val - 7) * (j.val - 7 - 1) / 2 + (i.val - 7)) = true)
  h01 : G.Adj 0 1
  hA : ∀ y : Fin 24, 2 ≤ y.val → y.val < 7 → G.Adj 0 y
  hX : ∀ y : Fin 24, 7 ≤ y.val → ¬ G.Adj 0 y
  card : M.card = 8
  sub : ∀ v ∈ M, 7 ≤ v.val
  hT : ∀ S : Finset (Fin 24), (∀ v ∈ S, v.val < 2 ∨ v ∈ M) → ¬ G.IsNClique 3 S
  hR : ∀ S : Finset (Fin 24), (∀ v ∈ S, 2 ≤ v.val ∧ v ∉ M) → ¬ Gᶜ.IsNClique 4 S

theorem affFun_ge7 (s t : Nat) {v : Fin 24} (h : 7 ≤ v.val) : 7 ≤ (affFun s t v).val := by
  rw [affFun_block s t h]; omega

theorem affEquiv_apply {s t : Nat} (hs : s ∈ sqs) (ht : t < 17) (v : Fin 24) :
    affEquiv hs ht v = affFun s t v := rfl

/-- Relabelling by an affine automorphism of the block keeps the frame. -/
theorem transport {G : SimpleGraph (Fin 24)} {M : Finset (Fin 24)} (F : Frame G M)
    {s t : Nat} (hs : s ∈ sqs) (ht : t < 17) :
    Frame (G.comap (affEquiv hs ht)) (M.map (affEquiv hs ht).symm.toEmbedding) := by
  have he := affEquiv_apply hs ht
  have hmem : ∀ v, v ∈ M.map (affEquiv hs ht).symm.toEmbedding ↔ affEquiv hs ht v ∈ M := by
    intro v
    rw [Finset.mem_map_equiv, Equiv.symm_symm]
  let iso : G.comap (affEquiv hs ht) ≃g G := SimpleGraph.Iso.comap (affEquiv hs ht) G
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact F.hK.comap iso.toEmbedding.isContained
  · exact F.hI.comap (SimpleGraph.Embedding.complEquiv iso.toEmbedding).isContained
  · intro i j hi hij
    change G.Adj (affEquiv hs ht i) (affEquiv hs ht j) ↔ _
    have hij' : i.val < j.val := Fin.lt_def.mp hij
    have hj : 7 ≤ j.val := by omega
    have hne : affEquiv hs ht i ≠ affEquiv hs ht j := (affEquiv hs ht).injective.ne (ne_of_lt hij)
    rw [he, he] at hne ⊢
    rw [block_padj G F.blk (affFun_ge7 s t hi) (affFun_ge7 s t hj) hne,
      affFun_block s t hi, affFun_block s t hj, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left,
      (aff_auto s hs t ht (i.val - 7) (by omega) (j.val - 7) (by omega)).1]
    unfold padj ev
    rw [if_pos (by omega)]
  · change G.Adj (affEquiv hs ht 0) (affEquiv hs ht 1)
    rw [he, he, affFun_low s t (by decide), affFun_low s t (by decide)]
    exact F.h01
  · intro y hy2 hy7
    change G.Adj (affEquiv hs ht 0) (affEquiv hs ht y)
    rw [he, he, affFun_low s t (by decide), affFun_low s t hy7]
    exact F.hA y hy2 hy7
  · intro y hy
    change ¬ G.Adj (affEquiv hs ht 0) (affEquiv hs ht y)
    rw [he, he, affFun_low s t (by decide)]
    exact F.hX _ (affFun_ge7 s t hy)
  · rw [Finset.card_map]; exact F.card
  · intro v hv
    have h := F.sub _ ((hmem v).mp hv)
    rw [he] at h
    by_contra hlt
    rw [affFun_low s t (by omega)] at h
    omega
  · intro S hS hcl
    apply F.hT (S.map iso.toEmbedding.toEmbedding)
    · intro w hw
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hw
      change (affEquiv hs ht v).val < 2 ∨ affEquiv hs ht v ∈ M
      rcases hS v hv with h | h
      · left; rw [he, affFun_low s t (by omega)]; exact h
      · right; exact (hmem v).mp h
    · exact map_clique24 iso.toEmbedding hcl
  · intro S hS hcl
    apply F.hR (S.map (SimpleGraph.Embedding.complEquiv iso.toEmbedding).toEmbedding)
    · intro w hw
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hw
      change 2 ≤ (affEquiv hs ht v).val ∧ affEquiv hs ht v ∉ M
      obtain ⟨h2, hnm⟩ := hS v hv
      refine ⟨?_, fun h => hnm ((hmem v).mpr h)⟩
      rw [he]
      by_cases h7 : 7 ≤ v.val
      · have := affFun_ge7 s t h7; omega
      · rw [affFun_low s t (by omega)]; exact h2
    · exact map_clique24 (SimpleGraph.Embedding.complEquiv iso.toEmbedding) hcl

/-- An 8-set of the block without independent 4-set (with vertex 0) has an edge. -/
theorem exists_edge {G : SimpleGraph (Fin 24)} {M : Finset (Fin 24)} (F : Frame G M) :
    ∃ x ∈ M, ∃ y ∈ M, x < y ∧ G.Adj x y := by
  by_contra hno
  push Not at hno
  obtain ⟨S, hSM, hScard⟩ := Finset.exists_subset_card_eq (show 4 ≤ M.card by rw [F.card]; omega)
  have h0S : (0 : Fin 24) ∉ S := fun h => by have := F.sub 0 (hSM h); simp at this
  apply F.hI (insert 0 S)
  refine ⟨?_, by rw [Finset.card_insert_of_notMem h0S, hScard]⟩
  rw [Finset.coe_insert]
  refine SimpleGraph.IsClique.insert ?_ ?_
  · intro x hx y hy hxy
    rw [SimpleGraph.compl_adj]
    refine ⟨hxy, fun hadj => ?_⟩
    rcases lt_or_gt_of_ne hxy with h | h
    · exact hno x (hSM hx) y (hSM hy) h hadj
    · exact hno y (hSM hy) x (hSM hx) h hadj.symm
  · intro y hy _
    rw [SimpleGraph.compl_adj]
    refine ⟨fun h => ?_, F.hX y (F.sub y (hSM hy))⟩
    subst h
    exact h0S hy

/-- Each arc placement is the image of a representative under an affine map. -/
theorem step4 : ∀ r ∈ arcMasks, ∃ s ∈ sqs, ∃ t < 17, ∃ m ∈ [0x8c5b, 0x34cb],
    ∀ i < 17, r.testBit (aff s t i) = m.testBit i := by
  decide +kernel

theorem tmask_rep : ∀ m ∈ [0x8c5b, 0x34cb], ∀ w : Fin 24, (Tmask m).testBit w.val = true →
    w.val < 2 ∨ (7 ≤ w.val ∧ m.testBit (w.val - 7) = true) := by
  decide +kernel

theorem rmask_rep : ∀ m ∈ [0x8c5b, 0x34cb], ∀ w : Fin 24, (Rmask m).testBit w.val = true →
    2 ≤ w.val ∧ ¬ (7 ≤ w.val ∧ m.testBit (w.val - 7) = true) := by
  decide +kernel

end P17Glue

namespace P17Glue

open Finset SimpleGraph OMA.R45

theorem mAsg_bv (M : Finset (Fin 24)) {i : Nat} (hi : i < 17) : mAsg M i = true ↔ bv i hi ∈ M :=
  mAsg_iff M hi

theorem final_rep {G : SimpleGraph (Fin 24)} {M : Finset (Fin 24)} (F : Frame G M) (m : Nat)
    (hm : m ∈ [0x8c5b, 0x34cb])
    (hM : ∀ v : Fin 24, v ∈ M ↔ 7 ≤ v.val ∧ m.testBit (v.val - 7) = true) : False := by
  have hT : ∀ S : Finset (Fin 24), (∀ v ∈ S, (Tmask m).testBit v.val = true) → ¬ G.IsNClique 3 S := by
    intro S hS
    apply F.hT S
    intro v hv
    rcases tmask_rep m hm v (hS v hv) with h | h
    · exact Or.inl h
    · exact Or.inr ((hM v).mpr h)
  have hR : ∀ S : Finset (Fin 24), (∀ v ∈ S, (Rmask m).testBit v.val = true) → ¬ Gᶜ.IsNClique 4 S := by
    intro S hS
    apply F.hR S
    intro v hv
    obtain ⟨h2, hn⟩ := rmask_rep m hm v (hS v hv)
    exact ⟨h2, fun h => hn ((hM v).mp h)⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · obtain ⟨c1, c2⟩ := cert_0x8c5b
    exact checkRef_sound c1 (asg G) (fun cl hcl => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hcl
      exact rec_sound G _ F.hK F.hI F.blk F.h01 F.hA F.hX hT hR r (List.all_eq_true.mp c2 r hr))
  · obtain ⟨c1, c2⟩ := cert_0x34cb
    exact checkRef_sound c1 (asg G) (fun cl hcl => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hcl
      exact rec_sound G _ F.hK F.hI F.blk F.h01 F.hA F.hX hT hR r (List.all_eq_true.mp c2 r hr))

theorem h2_main (G : SimpleGraph (Fin 24)) (M : Finset (Fin 24)) (F : Frame G M) : False := by
  obtain ⟨x, hx, y, hy, hxy, hadj⟩ := exists_edge F
  have hx7 := F.sub x hx
  have hy7 := F.sub y hy
  have hxy' : x.val < y.val := Fin.lt_def.mp hxy
  have ha : x.val - 7 < 17 := by omega
  have hb : y.val - 7 < 17 := by omega
  have hpadj : padj (x.val - 7) (y.val - 7) = true :=
    (block_padj G F.blk hx7 hy7 (ne_of_lt hxy)).mp hadj
  have hs := arc_sq (x.val - 7) ha (y.val - 7) hb hpadj
  have F1 := transport F hs ha
  have he0 : affEquiv hs ha (bv 0 (by decide)) = x := by
    apply Fin.ext
    rw [affEquiv_apply, affFun_block _ _ (by simp [bv])]
    simp only [bv, aff]
    omega
  have he1 : affEquiv hs ha (bv 1 (by decide)) = y := by
    apply Fin.ext
    rw [affEquiv_apply, affFun_block _ _ (by simp [bv])]
    simp only [bv, aff]
    omega
  have h0 : bv 0 (by decide) ∈ M.map (affEquiv hs ha).symm.toEmbedding := by
    rw [Finset.mem_map_equiv, Equiv.symm_symm, he0]; exact hx
  have h1 : bv 1 (by decide) ∈ M.map (affEquiv hs ha).symm.toEmbedding := by
    rw [Finset.mem_map_equiv, Equiv.symm_symm, he1]; exact hy
  obtain ⟨r, hr, hrbits⟩ := arc_placement _ _ F1.hI F1.blk F1.hX F1.sub F1.card F1.hT h0 h1
  obtain ⟨s2, hs2, t2, ht2, m, hm, hrm⟩ := step4 r hr
  have F2 := transport F1 hs2 ht2
  apply final_rep F2 m hm
  intro v
  rw [Finset.mem_map_equiv, Equiv.symm_symm]
  by_cases hv : 7 ≤ v.val
  · have hlt : aff s2 t2 (v.val - 7) < 17 := Nat.mod_lt _ (by decide)
    have hbv : bv (aff s2 t2 (v.val - 7)) hlt = affEquiv hs2 ht2 v := by
      apply Fin.ext
      rw [affEquiv_apply, affFun_block _ _ hv]
      simp [bv]
    rw [← hbv, ← mAsg_bv _ hlt, hrbits _ hlt, hrm _ (by omega)]
    simp [hv]
  · rw [affEquiv_apply, affFun_low _ _ (by omega)]
    constructor
    · intro h; exact absurd (F1.sub v h) hv
    · intro h; exact absurd h.1 hv

end P17Glue

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1.H3 := by
  intro G _ hK hI hblock h01 hA hX M hcard hsub hT hR
  exact P17Glue.h2_main G M ⟨hK, hI, hblock, h01, hA, hX, hcard, hsub, hT, hR⟩
