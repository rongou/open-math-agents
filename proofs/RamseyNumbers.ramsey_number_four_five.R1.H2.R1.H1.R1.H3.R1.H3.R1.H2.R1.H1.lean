import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1
-- Labelled Paley-17 gluing (k = 2) by fleet worker r45-a4 (Pampasgras), shared/slice-r0-hg/HG.lean
import Mathlib

-- Resolution checker: Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H3.R1.H4.R1.H2.R1.H1.R1.H1.lean (via LTS Wiki)
-- Clause families, unit clauses and the checker wrapper: adapted by r45-a1 (Pampasgras fleet); the gluing part by r45-a4.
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

end OMA.R45

namespace P17Glue
-- Column lemmas: Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H1.R1.H1.lean (via LTS Wiki)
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

/-- Units for the pivot `0`: adjacent to `1..6`, non-adjacent to the Paley block `7..23`. -/
def pUnits4 : List (Nat × Nat) :=
  (List.range 6).map (fun k => (bit (ev 0 (1 + k)), 0)) ++
    (List.range 17).map (fun k => (0, bit (ev 0 (7 + k))))

/-- `L = {0,1,2} ∪ M` and `R = {3..6} ∪ (block \ M)` as vertex masks (`m` = mask of `M` in the block). -/
def Tm (m : Nat) : Nat := 7 ||| (m <<< 7)
def Rm (m : Nat) : Nat := 120 ||| ((m ^^^ (2 ^ 17 - 1)) <<< 7)

/-- Lex clause for the pair `(u, w)`, depth `t`, agreement pattern `n` on the block columns `7..6+t`. -/
def lexP (u w n : Nat) : Nat → Nat
  | 0 => 0
  | s + 1 => if n.testBit s then lexP u w n s else lexP u w n s ||| bit (ev u (7 + s)) ||| bit (ev w (7 + s))
def lexN (u w n : Nat) : Nat → Nat
  | 0 => 0
  | s + 1 => if n.testBit s then lexN u w n s ||| bit (ev u (7 + s)) ||| bit (ev w (7 + s)) else lexN u w n s
def lexCl (u w t n : Nat) : Nat × Nat :=
  (lexP u w n t ||| bit (ev u (7 + t)), lexN u w n t ||| bit (ev w (7 + t)))

/-- Rows of `1, 2` and of `3, 4, 5, 6` in lexicographic order on the block columns `7..14`. -/
def symCl : List (Nat × Nat) :=
  [(1, 2), (3, 4), (4, 5), (5, 6)].flatMap (fun p =>
    (List.range 8).flatMap (fun t => (List.range (2 ^ t)).map (fun n => lexCl p.1 p.2 t n)))

def F4 (m : Nat) : List (Nat × Nat) :=
  blockUnits ++ pUnits4 ++ family (Tm m) 3 true ++ family (Rm m) 4 false ++
    family (2 ^ 24 - 1) 4 true ++ family (2 ^ 24 - 1) 5 false ++ symCl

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

end P17Glue

namespace P17Glue

open Finset SimpleGraph OMA.R45

/-! Explicit input clauses (r45-a4): a clause of a family is given by the vertex mask of its vertex set. -/

/-- The vertices of a vertex mask, increasing. -/
def vlist (V : Nat) : List Nat := (List.range 24).filter (fun x => V.testBit x)

theorem vlist_spec (V : Nat) :
    (vlist V).Pairwise (· < ·) ∧ ∀ x ∈ vlist V, x < 24 ∧ V.testBit x = true := by
  refine ⟨List.Pairwise.filter _ List.pairwise_lt_range, ?_⟩
  intro x hx
  simp only [vlist, List.mem_filter, List.mem_range] at hx
  exact hx

/-- The clause of the vertex set `V`: not all pairs of colour `c`. -/
def dcl (c : Bool) (V : Nat) : Nat × Nat :=
  if c then (0, pairBits (vlist V)) else (pairBits (vlist V), 0)

/-- `V` has `k` vertices, all allowed. -/
def dOK (allowed k : Nat) (V : Nat) : Bool :=
  ((vlist V).length == k) && (vlist V).all (fun x => allowed.testBit x)

theorem desc_sound (G : SimpleGraph (Fin 24)) (allowed k : Nat) (c : Bool)
    (hP : ∀ S : Finset (Fin 24), S.card = k → (∀ v ∈ S, allowed.testBit v.val = true) →
      (∀ x ∈ S, ∀ y ∈ S, x < y → (G.Adj x y ↔ c = true)) → False)
    (V : Nat) (hV : dOK allowed k V = true) : validCl (asg G) (dcl c V) := by
  simp only [dOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hV
  obtain ⟨hlen, hal⟩ := hV
  obtain ⟨hpw, hmem⟩ := vlist_spec V
  have hlt : ∀ x ∈ vlist V, x < 24 := fun x hx => (hmem x hx).1
  obtain ⟨S, hScard, hSmem⟩ := list_to_finset_fin hpw hlt
  have hcard : S.card = k := by rw [hScard, hlen]
  have hall : ∀ v ∈ S, allowed.testBit v.val = true := fun v hv => hal v.val ((hSmem v).mp hv)
  have hnot : ¬ (∀ x ∈ S, ∀ y ∈ S, x < y → (G.Adj x y ↔ c = true)) := fun h => hP S hcard hall h
  push Not at hnot
  obtain ⟨x, hx, y, hy, hxy, hne⟩ := hnot
  have hbit : (pairBits (vlist V)).testBit (ev x.val y.val) = true :=
    pairBits_of_mem (vlist V) hpw x.val ((hSmem x).mp hx) y.val ((hSmem y).mp hy) (Fin.lt_def.mp hxy)
  have ha := asg_ev G hxy
  cases c
  · have hadj : G.Adj x y := by
      rcases hne with ⟨h, _⟩ | ⟨_, h⟩
      · exact h
      · cases h
    show validCl (asg G) (pairBits (vlist V), 0)
    exact ⟨by simp, ⟨ev x.val y.val, Or.inl ⟨hbit, ha.mpr hadj⟩⟩⟩
  · have hnadj : ¬ G.Adj x y := by
      rcases hne with ⟨_, h⟩ | ⟨h, _⟩
      · exact absurd rfl h
      · exact h
    show validCl (asg G) (0, pairBits (vlist V))
    refine ⟨by simp, ⟨ev x.val y.val, Or.inr ⟨hbit, ?_⟩⟩⟩
    cases hv : asg G (ev x.val y.val)
    · rfl
    · exact absurd (ha.mp hv) hnadj

theorem desc_true {G : SimpleGraph (Fin 24)} {k allowed : Nat}
    (hno : ∀ S : Finset (Fin 24), (∀ v ∈ S, allowed.testBit v.val = true) → ¬ G.IsNClique k S)
    (V : Nat) (hV : dOK allowed k V = true) : validCl (asg G) (dcl true V) := by
  apply desc_sound G allowed k true _ V hV
  intro S hcard hall hpairs
  exact hno S hall ⟨isClique_of_pairs (fun x hx y hy hxy => (hpairs x hx y hy hxy).mpr rfl), hcard⟩

theorem desc_false {G : SimpleGraph (Fin 24)} {k allowed : Nat}
    (hno : ∀ S : Finset (Fin 24), (∀ v ∈ S, allowed.testBit v.val = true) → ¬ Gᶜ.IsNClique k S)
    (V : Nat) (hV : dOK allowed k V = true) : validCl (asg G) (dcl false V) := by
  apply desc_sound G allowed k false _ V hV
  intro S hcard hall hpairs
  refine hno S hall ⟨isClique_of_pairs (fun x hx y hy hxy => ?_), hcard⟩
  rw [SimpleGraph.compl_adj]
  refine ⟨ne_of_lt hxy, fun h => ?_⟩
  have := (hpairs x hx y hy hxy).mp h
  cases this

/-! Symmetry clauses. -/

/-- Row `u` is lexicographically at least row `w` on the block columns `7..14`. -/
def LexOK (G : SimpleGraph (Fin 24)) (u w : Fin 24) : Prop :=
  ∀ t : Nat, (ht : t < 8) →
    (∀ s : Nat, (hs : s < t) → (G.Adj u ⟨7 + s, by omega⟩ ↔ G.Adj w ⟨7 + s, by omega⟩)) →
    G.Adj w ⟨7 + t, by omega⟩ → G.Adj u ⟨7 + t, by omega⟩

def symPairs : List (Nat × Nat) := [(1, 2), (3, 4), (4, 5), (5, 6)]

/-- Bit facts about one lex clause, checked by evaluation. -/
def lexFact (u w t n : Nat) : Bool :=
  ((lexCl u w t n).1 &&& (lexCl u w t n).2 == 0) && (lexCl u w t n).1.testBit (ev u (7 + t)) &&
    (lexCl u w t n).2.testBit (ev w (7 + t)) &&
    (List.range t).all (fun s =>
      if n.testBit s then (lexCl u w t n).2.testBit (ev u (7 + s)) && (lexCl u w t n).2.testBit (ev w (7 + s))
      else (lexCl u w t n).1.testBit (ev u (7 + s)) && (lexCl u w t n).1.testBit (ev w (7 + s)))

def symFacts : Bool :=
  symPairs.all (fun p => (List.range 8).all (fun t => (List.range (2 ^ t)).all (fun n => lexFact p.1 p.2 t n)))

def symFacts_ok : symFacts = true := by decide +kernel

theorem asg_col (G : SimpleGraph (Fin 24)) (u : Nat) (hu : u < 7) (s : Nat) (hs : s < 17) :
    asg G (ev u (7 + s)) = true ↔ G.Adj ⟨u, by omega⟩ ⟨7 + s, by omega⟩ :=
  asg_ev G (i := ⟨u, by omega⟩) (j := ⟨7 + s, by omega⟩) (by rw [Fin.lt_def]; simp; omega)

theorem lexCl_valid (G : SimpleGraph (Fin 24)) (u w : Nat) (hu : u < 7) (hw : w < 7)
    (hlex : LexOK G ⟨u, by omega⟩ ⟨w, by omega⟩) (t n : Nat) (ht : t < 8)
    (hfacts : lexFact u w t n = true) :
    validCl (asg G) (lexCl u w t n) := by
  simp only [lexFact, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hfacts
  obtain ⟨⟨⟨hdis, hut⟩, hwt⟩, hs⟩ := hfacts
  refine ⟨hdis, ?_⟩
  have pos (s : Nat) (hst : s < t) (hb : n.testBit s = false) :
      (lexCl u w t n).1.testBit (ev u (7 + s)) = true ∧ (lexCl u w t n).1.testBit (ev w (7 + s)) = true := by
    have := hs s hst; rw [hb] at this; simpa using this
  have neg (s : Nat) (hst : s < t) (hb : n.testBit s = true) :
      (lexCl u w t n).2.testBit (ev u (7 + s)) = true ∧ (lexCl u w t n).2.testBit (ev w (7 + s)) = true := by
    have := hs s hst; rw [hb] at this; simpa using this
  by_cases hA : ∃ s, s < t ∧ asg G (ev u (7 + s)) ≠ n.testBit s
  · obtain ⟨s, hst, hne⟩ := hA
    cases hb : n.testBit s
    · rw [hb] at hne
      exact ⟨ev u (7 + s), Or.inl ⟨(pos s hst hb).1, by simpa using hne⟩⟩
    · rw [hb] at hne
      exact ⟨ev u (7 + s), Or.inr ⟨(neg s hst hb).1, by simpa using hne⟩⟩
  by_cases hB : ∃ s, s < t ∧ asg G (ev w (7 + s)) ≠ n.testBit s
  · obtain ⟨s, hst, hne⟩ := hB
    cases hb : n.testBit s
    · rw [hb] at hne
      exact ⟨ev w (7 + s), Or.inl ⟨(pos s hst hb).2, by simpa using hne⟩⟩
    · rw [hb] at hne
      exact ⟨ev w (7 + s), Or.inr ⟨(neg s hst hb).2, by simpa using hne⟩⟩
  push Not at hA hB
  have agree : ∀ s : Nat, (hs' : s < t) →
      (G.Adj ⟨u, by omega⟩ ⟨7 + s, by omega⟩ ↔ G.Adj ⟨w, by omega⟩ ⟨7 + s, by omega⟩) := by
    intro s hs'
    rw [← asg_col G u hu s (by omega), ← asg_col G w hw s (by omega), hA s hs', hB s hs']
  cases hua : asg G (ev u (7 + t))
  · have hnu : ¬ G.Adj ⟨u, by omega⟩ ⟨7 + t, by omega⟩ := by
      rw [← asg_col G u hu t (by omega), hua]; simp
    have hnw : ¬ G.Adj ⟨w, by omega⟩ ⟨7 + t, by omega⟩ := fun h => hnu (hlex t ht agree h)
    have hwa : asg G (ev w (7 + t)) = false := by
      cases hh : asg G (ev w (7 + t))
      · rfl
      · exact absurd ((asg_col G w hw t (by omega)).mp hh) hnw
    exact ⟨ev w (7 + t), Or.inr ⟨hwt, hwa⟩⟩
  · exact ⟨ev u (7 + t), Or.inl ⟨hut, hua⟩⟩

theorem symCl_sound (G : SimpleGraph (Fin 24))
    (hs : LexOK G 1 2 ∧ LexOK G 3 4 ∧ LexOK G 4 5 ∧ LexOK G 5 6) :
    ∀ cl ∈ symCl, validCl (asg G) cl := by
  have hf := symFacts_ok
  simp only [symFacts, List.all_eq_true, List.mem_range] at hf
  intro cl hcl
  simp only [symCl, List.mem_flatMap, List.mem_map, List.mem_range] at hcl
  obtain ⟨p, hp, t, ht, n, hn, rfl⟩ := hcl
  have hpt := hf p hp t ht n hn
  simp only [symPairs, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact lexCl_valid G 1 2 (by omega) (by omega) hs.1 t n ht hpt
  · exact lexCl_valid G 3 4 (by omega) (by omega) hs.2.1 t n ht hpt
  · exact lexCl_valid G 4 5 (by omega) (by omega) hs.2.2.1 t n ht hpt
  · exact lexCl_valid G 5 6 (by omega) (by omega) hs.2.2.2 t n ht hpt

/-! The core: a fixed position `m` of `M`, sorted rows, a certificate. -/

def inputs4 (d3 d4r d4k d5 : List Nat) : List (Nat × Nat) :=
  blockUnits ++ pUnits4 ++ symCl ++ d3.map (dcl true) ++ d4r.map (dcl false) ++
    d4k.map (dcl true) ++ d5.map (dcl false)

def fullMask (fm : Nat) (d3 d4r d4k d5 : List Nat) : Nat :=
  fm ||| ((2 ^ (d3.length + d4r.length + d4k.length + d5.length) - 1) <<< 1179)

def descOK (m : Nat) (d3 d4r d4k d5 : List Nat) : Bool :=
  d3.all (dOK (Tm m) 3) && d4r.all (dOK (Rm m) 4) && d4k.all (dOK (2 ^ 24 - 1) 4) &&
    d5.all (dOK (2 ^ 24 - 1) 5)

theorem pUnits4_sound (G : SimpleGraph (Fin 24))
    (h0 : ∀ v : Fin 24, G.Adj 0 v ↔ 1 ≤ v.val ∧ v.val ≤ 6) :
    ∀ cl ∈ pUnits4, validCl (asg G) cl := by
  intro cl hcl
  unfold pUnits4 at hcl
  rcases List.mem_append.mp hcl with hcl | hcl
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hcl
    rw [List.mem_range] at hk
    exact unit_pos G (i := 0) (j := ⟨1 + k, by omega⟩) (by rw [Fin.lt_def]; simp)
      ((h0 _).mpr (by simp; omega))
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hcl
    rw [List.mem_range] at hk
    exact unit_neg G (i := 0) (j := ⟨7 + k, by omega⟩) (by rw [Fin.lt_def]; simp)
      (fun h => by have := (h0 _).mp h; simp at this; omega)

theorem core (m : Nat) (d3 d4r d4k d5 : List Nat) (G : SimpleGraph (Fin 24))
    (hK : G.CliqueFree 4) (hI : Gᶜ.CliqueFree 5)
    (h0 : ∀ v : Fin 24, G.Adj 0 v ↔ 1 ≤ v.val ∧ v.val ≤ 6)
    (hblock : ∀ i j : Fin 24, 7 ≤ i.val → i < j →
      (G.Adj i j ↔ p17w.testBit ((j.val - 7) * (j.val - 7 - 1) / 2 + (i.val - 7)) = true))
    (htri : ∀ S : Finset (Fin 24), (∀ v ∈ S, (Tm m).testBit v.val = true) → ¬ G.IsNClique 3 S)
    (hind : ∀ S : Finset (Fin 24), (∀ v ∈ S, (Rm m).testBit v.val = true) → ¬ Gᶜ.IsNClique 4 S)
    (hs : LexOK G 1 2 ∧ LexOK G 3 4 ∧ LexOK G 4 5 ∧ LexOK G 5 6)
    (hd : descOK m d3 d4r d4k d5 = true) {steps fuel fm : Nat} {chunks : List Nat}
    (cert : checkRef 12 12 4095 255 steps fuel (fullMask fm d3 d4r d4k d5) (inputs4 d3 d4r d4k d5) chunks
      = true) : False := by
  simp only [descOK, Bool.and_eq_true, List.all_eq_true] at hd
  obtain ⟨⟨⟨h3, h4r⟩, h4k⟩, h5⟩ := hd
  apply checkRef_sound cert (asg G)
  intro cl hcl
  simp only [inputs4, List.mem_append, List.mem_map] at hcl
  rcases hcl with ((((((hc | hc) | hc) | ⟨V, hV, rfl⟩) | ⟨V, hV, rfl⟩) | ⟨V, hV, rfl⟩) | ⟨V, hV, rfl⟩)
  · exact blockUnits_sound G hblock cl hc
  · exact pUnits4_sound G h0 cl hc
  · exact symCl_sound G hs cl hc
  · exact desc_true htri V (h3 V hV)
  · exact desc_false hind V (h4r V hV)
  · exact desc_true (fun S _ => hK S) V (h4k V hV)
  · exact desc_false (fun S _ => hI S) V (h5 V hV)

end P17Glue

namespace P17Glue

open Finset SimpleGraph OMA.R45

/-! Relabelling (r45-a4). -/

/-- Paley adjacency of block positions, symmetric. -/
def pal (x y : Nat) : Bool :=
  if x < y then p17w.testBit (ev x y) else if y < x then p17w.testBit (ev y x) else false

theorem mapClique {G H : SimpleGraph (Fin 24)} (e : G ↪g H) {S : Finset (Fin 24)} {k : Nat}
    (hs : G.IsNClique k S) : H.IsNClique k (S.map e.toEmbedding) := by
  refine ⟨?_, (Finset.card_map _).trans hs.card_eq⟩
  intro x hx y hy hxy
  obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hy
  exact e.map_adj_iff.mpr (hs.isClique hi hj (fun h => hxy (congrArg e h)))

/-- The hypotheses of the gluing part, with the block in symmetric form. -/
structure Hyp (G : SimpleGraph (Fin 24)) (M : Finset (Fin 24)) : Prop where
  hK : G.CliqueFree 4
  hI : Gᶜ.CliqueFree 5
  h0 : ∀ v : Fin 24, G.Adj 0 v ↔ 1 ≤ v.val ∧ v.val ≤ 6
  hb : ∀ v w : Fin 24, 7 ≤ v.val → 7 ≤ w.val → (G.Adj v w ↔ pal (v.val - 7) (w.val - 7) = true)
  hM : ∀ v ∈ M, 7 ≤ v.val
  hc : M.card = 7
  tri : ∀ S : Finset (Fin 24), (∀ v ∈ S, v.val < 3 ∨ v ∈ M) → ¬ G.IsNClique 3 S
  ind : ∀ S : Finset (Fin 24), (∀ v ∈ S, 3 ≤ v.val ∧ v ∉ M) → ¬ Gᶜ.IsNClique 4 S

theorem hb_of (G : SimpleGraph (Fin 24))
    (h : ∀ i j : Fin 17, i < j → (G.Adj (Fin.natAdd 7 i) (Fin.natAdd 7 j) ↔
      p17w.testBit (j.val * (j.val - 1) / 2 + i.val) = true)) :
    ∀ v w : Fin 24, 7 ≤ v.val → 7 ≤ w.val → (G.Adj v w ↔ pal (v.val - 7) (w.val - 7) = true) := by
  have key : ∀ v w : Fin 24, 7 ≤ v.val → v.val < w.val →
      (G.Adj v w ↔ p17w.testBit (ev (v.val - 7) (w.val - 7)) = true) := by
    intro v w hv hvw
    have hh := h ⟨v.val - 7, by omega⟩ ⟨w.val - 7, by omega⟩ (by rw [Fin.lt_def]; simp; omega)
    have e1 : (Fin.natAdd 7 (⟨v.val - 7, by omega⟩ : Fin 17) : Fin 24) = v := Fin.ext (by simp; omega)
    have e2 : (Fin.natAdd 7 (⟨w.val - 7, by omega⟩ : Fin 17) : Fin 24) = w := Fin.ext (by simp; omega)
    rw [e1, e2] at hh
    exact hh
  intro v w hv hw
  rcases lt_trichotomy v.val w.val with hlt | heq | hgt
  · rw [key v w hv hlt]
    simp [pal, hlt, show v.val - 7 < w.val - 7 by omega]
  · have : v = w := Fin.ext heq
    subst this
    simp [pal]
  · rw [G.adj_comm, key w v hw hgt]
    simp [pal, show ¬ v.val - 7 < w.val - 7 by omega, show w.val - 7 < v.val - 7 by omega]

theorem hblock_of {G : SimpleGraph (Fin 24)}
    (hb : ∀ v w : Fin 24, 7 ≤ v.val → 7 ≤ w.val → (G.Adj v w ↔ pal (v.val - 7) (w.val - 7) = true)) :
    ∀ i j : Fin 24, 7 ≤ i.val → i < j →
      (G.Adj i j ↔ p17w.testBit ((j.val - 7) * (j.val - 7 - 1) / 2 + (i.val - 7)) = true) := by
  intro i j hi hij
  have hlt := Fin.lt_def.mp hij
  rw [hb i j hi (by omega)]
  simp [pal, show i.val - 7 < j.val - 7 by omega, ev]

/-- Relabelling by a permutation that fixes `0` and respects the vertex classes and the block. -/
theorem transport {G : SimpleGraph (Fin 24)} {M : Finset (Fin 24)} (H : Hyp G M)
    (π : Equiv.Perm (Fin 24)) (p0 : π 0 = 0)
    (p16 : ∀ v : Fin 24, (1 ≤ (π v).val ∧ (π v).val ≤ 6) ↔ (1 ≤ v.val ∧ v.val ≤ 6))
    (p3 : ∀ v : Fin 24, (π v).val < 3 ↔ v.val < 3)
    (p7 : ∀ v : Fin 24, 7 ≤ (π v).val ↔ 7 ≤ v.val)
    (ppal : ∀ v w : Fin 24, 7 ≤ v.val → 7 ≤ w.val →
      pal ((π v).val - 7) ((π w).val - 7) = pal (v.val - 7) (w.val - 7)) :
    Hyp (G.comap π) (M.map π.symm.toEmbedding) := by
  let iso : G.comap π ≃g G := SimpleGraph.Iso.comap π G
  have hiso : ∀ v, iso v = π v := fun v => rfl
  have memM : ∀ v, v ∈ M.map π.symm.toEmbedding ↔ π v ∈ M := by
    intro v
    rw [Finset.mem_map_equiv]
    simp
  refine ⟨H.hK.comap iso.toEmbedding.isContained,
    H.hI.comap (SimpleGraph.Embedding.complEquiv iso.toEmbedding).isContained, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    change G.Adj (π 0) (π v) ↔ _
    rw [p0, H.h0, p16]
  · intro v w hv hw
    change G.Adj (π v) (π w) ↔ _
    rw [H.hb _ _ ((p7 v).mpr hv) ((p7 w).mpr hw), ppal v w hv hw]
  · intro v hv
    exact (p7 v).mp (H.hM _ ((memM v).mp hv))
  · rw [Finset.card_map]
    exact H.hc
  · intro S hS hcl
    apply H.tri (S.map iso.toEmbedding.toEmbedding) _ (mapClique iso.toEmbedding hcl)
    intro x hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hx
    change (π v).val < 3 ∨ π v ∈ M
    rcases hS v hv with h | h
    · exact Or.inl ((p3 v).mpr h)
    · exact Or.inr ((memM v).mp h)
  · intro S hS hcl
    apply H.ind (S.map iso.toEmbedding.toEmbedding) _
      (mapClique (SimpleGraph.Embedding.complEquiv iso.toEmbedding) hcl)
    intro x hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hx
    change 3 ≤ (π v).val ∧ π v ∉ M
    obtain ⟨h3, hnM⟩ := hS v hv
    refine ⟨?_, fun h => hnM ((memM v).mpr h)⟩
    have := p3 v
    omega

end P17Glue

namespace P17Glue

open Finset SimpleGraph OMA.R45

/-! Sorting the rows of `1, 2` and of `3, 4, 5, 6` (r45-a4). -/

open Classical in
/-- The row of `u` on the block columns `7..14`, column `7` most significant. -/
noncomputable def key (G : SimpleGraph (Fin 24)) (u : Fin 24) : Nat :=
  (if G.Adj u ⟨7 + 0, by decide⟩ then 128 else 0) +
    (if G.Adj u ⟨7 + 1, by decide⟩ then 64 else 0) +
    (if G.Adj u ⟨7 + 2, by decide⟩ then 32 else 0) +
    (if G.Adj u ⟨7 + 3, by decide⟩ then 16 else 0) +
    (if G.Adj u ⟨7 + 4, by decide⟩ then 8 else 0) +
    (if G.Adj u ⟨7 + 5, by decide⟩ then 4 else 0) +
    (if G.Adj u ⟨7 + 6, by decide⟩ then 2 else 0) +
    (if G.Adj u ⟨7 + 7, by decide⟩ then 1 else 0)

theorem ite_le (p : Prop) [Decidable p] (c : Nat) : (if p then c else 0) ≤ c := by
  split <;> omega

theorem ite_eq_of_iff {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) (c : Nat) :
    (if p then c else 0) = (if q then c else 0) := by
  by_cases hp : p
  · rw [if_pos hp, if_pos (h.mp hp)]
  · rw [if_neg hp, if_neg (fun hq => hp (h.mpr hq))]

theorem lex_of_key (G : SimpleGraph (Fin 24)) (u w : Fin 24) (h : key G w ≤ key G u) : LexOK G u w := by
  classical
  intro t ht hag hw
  interval_cases t
  · by_contra hu
    have hX : (if G.Adj u ⟨7 + 0, by decide⟩ then 128 else 0) = 0 := if_neg hu
    have hY : (if G.Adj w ⟨7 + 0, by decide⟩ then 128 else 0) = 128 := if_pos hw
    have B1 := ite_le (G.Adj u ⟨7 + 1, by decide⟩) 64
    have B2 := ite_le (G.Adj u ⟨7 + 2, by decide⟩) 32
    have B3 := ite_le (G.Adj u ⟨7 + 3, by decide⟩) 16
    have B4 := ite_le (G.Adj u ⟨7 + 4, by decide⟩) 8
    have B5 := ite_le (G.Adj u ⟨7 + 5, by decide⟩) 4
    have B6 := ite_le (G.Adj u ⟨7 + 6, by decide⟩) 2
    have B7 := ite_le (G.Adj u ⟨7 + 7, by decide⟩) 1
    unfold key at h
    omega
  · by_contra hu
    have hX : (if G.Adj u ⟨7 + 1, by decide⟩ then 64 else 0) = 0 := if_neg hu
    have hY : (if G.Adj w ⟨7 + 1, by decide⟩ then 64 else 0) = 64 := if_pos hw
    have E0 := ite_eq_of_iff (hag 0 (by omega)) 128
    have B2 := ite_le (G.Adj u ⟨7 + 2, by decide⟩) 32
    have B3 := ite_le (G.Adj u ⟨7 + 3, by decide⟩) 16
    have B4 := ite_le (G.Adj u ⟨7 + 4, by decide⟩) 8
    have B5 := ite_le (G.Adj u ⟨7 + 5, by decide⟩) 4
    have B6 := ite_le (G.Adj u ⟨7 + 6, by decide⟩) 2
    have B7 := ite_le (G.Adj u ⟨7 + 7, by decide⟩) 1
    unfold key at h
    omega
  · by_contra hu
    have hX : (if G.Adj u ⟨7 + 2, by decide⟩ then 32 else 0) = 0 := if_neg hu
    have hY : (if G.Adj w ⟨7 + 2, by decide⟩ then 32 else 0) = 32 := if_pos hw
    have E0 := ite_eq_of_iff (hag 0 (by omega)) 128
    have E1 := ite_eq_of_iff (hag 1 (by omega)) 64
    have B3 := ite_le (G.Adj u ⟨7 + 3, by decide⟩) 16
    have B4 := ite_le (G.Adj u ⟨7 + 4, by decide⟩) 8
    have B5 := ite_le (G.Adj u ⟨7 + 5, by decide⟩) 4
    have B6 := ite_le (G.Adj u ⟨7 + 6, by decide⟩) 2
    have B7 := ite_le (G.Adj u ⟨7 + 7, by decide⟩) 1
    unfold key at h
    omega
  · by_contra hu
    have hX : (if G.Adj u ⟨7 + 3, by decide⟩ then 16 else 0) = 0 := if_neg hu
    have hY : (if G.Adj w ⟨7 + 3, by decide⟩ then 16 else 0) = 16 := if_pos hw
    have E0 := ite_eq_of_iff (hag 0 (by omega)) 128
    have E1 := ite_eq_of_iff (hag 1 (by omega)) 64
    have E2 := ite_eq_of_iff (hag 2 (by omega)) 32
    have B4 := ite_le (G.Adj u ⟨7 + 4, by decide⟩) 8
    have B5 := ite_le (G.Adj u ⟨7 + 5, by decide⟩) 4
    have B6 := ite_le (G.Adj u ⟨7 + 6, by decide⟩) 2
    have B7 := ite_le (G.Adj u ⟨7 + 7, by decide⟩) 1
    unfold key at h
    omega
  · by_contra hu
    have hX : (if G.Adj u ⟨7 + 4, by decide⟩ then 8 else 0) = 0 := if_neg hu
    have hY : (if G.Adj w ⟨7 + 4, by decide⟩ then 8 else 0) = 8 := if_pos hw
    have E0 := ite_eq_of_iff (hag 0 (by omega)) 128
    have E1 := ite_eq_of_iff (hag 1 (by omega)) 64
    have E2 := ite_eq_of_iff (hag 2 (by omega)) 32
    have E3 := ite_eq_of_iff (hag 3 (by omega)) 16
    have B5 := ite_le (G.Adj u ⟨7 + 5, by decide⟩) 4
    have B6 := ite_le (G.Adj u ⟨7 + 6, by decide⟩) 2
    have B7 := ite_le (G.Adj u ⟨7 + 7, by decide⟩) 1
    unfold key at h
    omega
  · by_contra hu
    have hX : (if G.Adj u ⟨7 + 5, by decide⟩ then 4 else 0) = 0 := if_neg hu
    have hY : (if G.Adj w ⟨7 + 5, by decide⟩ then 4 else 0) = 4 := if_pos hw
    have E0 := ite_eq_of_iff (hag 0 (by omega)) 128
    have E1 := ite_eq_of_iff (hag 1 (by omega)) 64
    have E2 := ite_eq_of_iff (hag 2 (by omega)) 32
    have E3 := ite_eq_of_iff (hag 3 (by omega)) 16
    have E4 := ite_eq_of_iff (hag 4 (by omega)) 8
    have B6 := ite_le (G.Adj u ⟨7 + 6, by decide⟩) 2
    have B7 := ite_le (G.Adj u ⟨7 + 7, by decide⟩) 1
    unfold key at h
    omega
  · by_contra hu
    have hX : (if G.Adj u ⟨7 + 6, by decide⟩ then 2 else 0) = 0 := if_neg hu
    have hY : (if G.Adj w ⟨7 + 6, by decide⟩ then 2 else 0) = 2 := if_pos hw
    have E0 := ite_eq_of_iff (hag 0 (by omega)) 128
    have E1 := ite_eq_of_iff (hag 1 (by omega)) 64
    have E2 := ite_eq_of_iff (hag 2 (by omega)) 32
    have E3 := ite_eq_of_iff (hag 3 (by omega)) 16
    have E4 := ite_eq_of_iff (hag 4 (by omega)) 8
    have E5 := ite_eq_of_iff (hag 5 (by omega)) 4
    have B7 := ite_le (G.Adj u ⟨7 + 7, by decide⟩) 1
    unfold key at h
    omega
  · by_contra hu
    have hX : (if G.Adj u ⟨7 + 7, by decide⟩ then 1 else 0) = 0 := if_neg hu
    have hY : (if G.Adj w ⟨7 + 7, by decide⟩ then 1 else 0) = 1 := if_pos hw
    have E0 := ite_eq_of_iff (hag 0 (by omega)) 128
    have E1 := ite_eq_of_iff (hag 1 (by omega)) 64
    have E2 := ite_eq_of_iff (hag 2 (by omega)) 32
    have E3 := ite_eq_of_iff (hag 3 (by omega)) 16
    have E4 := ite_eq_of_iff (hag 4 (by omega)) 8
    have E5 := ite_eq_of_iff (hag 5 (by omega)) 4
    have E6 := ite_eq_of_iff (hag 6 (by omega)) 2
    unfold key at h
    omega

/-- A permutation that fixes `0`, the block and the classes `{1,2}`, `{3..6}`, `{0,1,2}`. -/
structure SwapOK (π : Equiv.Perm (Fin 24)) : Prop where
  p0 : π 0 = 0
  p16 : ∀ v : Fin 24, (1 ≤ (π v).val ∧ (π v).val ≤ 6) ↔ (1 ≤ v.val ∧ v.val ≤ 6)
  p3 : ∀ v : Fin 24, (π v).val < 3 ↔ v.val < 3
  pblk : ∀ v : Fin 24, 7 ≤ v.val → π v = v
  p7 : ∀ v : Fin 24, 7 ≤ (π v).val ↔ 7 ≤ v.val

theorem key_comap (G : SimpleGraph (Fin 24)) (π : Equiv.Perm (Fin 24)) (hπ : SwapOK π) (u : Fin 24) :
    key (G.comap π) u = key G (π u) := by
  unfold key
  have e : ∀ c : Fin 24, 7 ≤ c.val → ∀ k : Nat,
      @ite ℕ ((G.comap π).Adj u c) (Classical.propDecidable _) k 0 =
        @ite ℕ (G.Adj (π u) c) (Classical.propDecidable _) k 0 := by
    intro c hc k
    exact @ite_eq_of_iff _ _ (Classical.propDecidable _) (Classical.propDecidable _)
      (by rw [SimpleGraph.comap_adj, hπ.pblk c hc]) k
  have e0 := e ⟨7 + 0, by decide⟩ (by decide) 128
  have e1 := e ⟨7 + 1, by decide⟩ (by decide) 64
  have e2 := e ⟨7 + 2, by decide⟩ (by decide) 32
  have e3 := e ⟨7 + 3, by decide⟩ (by decide) 16
  have e4 := e ⟨7 + 4, by decide⟩ (by decide) 8
  have e5 := e ⟨7 + 5, by decide⟩ (by decide) 4
  have e6 := e ⟨7 + 6, by decide⟩ (by decide) 2
  have e7 := e ⟨7 + 7, by decide⟩ (by decide) 1
  rw [e0, e1, e2, e3, e4, e5, e6, e7]

theorem transport_swap {G : SimpleGraph (Fin 24)} {M : Finset (Fin 24)} (H : Hyp G M)
    (π : Equiv.Perm (Fin 24)) (hπ : SwapOK π) :
    Hyp (G.comap π) (M.map π.symm.toEmbedding) ∧
      (∀ v, v ∈ M.map π.symm.toEmbedding ↔ v ∈ M) := by
  refine ⟨transport H π hπ.p0 hπ.p16 hπ.p3 hπ.p7 ?_, ?_⟩
  · intro v w hv hw
    rw [hπ.pblk v hv, hπ.pblk w hw]
  · intro v
    rw [Finset.mem_map_equiv]
    simp only [Equiv.symm_symm]
    by_cases hv : 7 ≤ v.val
    · rw [hπ.pblk v hv]
    · constructor
      · intro h; exact absurd ((hπ.p7 v).mp (H.hM _ h)) hv
      · intro h; exact absurd (H.hM _ h) hv

open Classical in
noncomputable def cswap (G : SimpleGraph (Fin 24)) (a b : Fin 24) : Equiv.Perm (Fin 24) :=
  if key G a < key G b then Equiv.swap a b else Equiv.refl _

theorem cswap_ok (G : SimpleGraph (Fin 24)) (a b : Fin 24) (h : SwapOK (Equiv.swap a b)) :
    SwapOK (cswap G a b) := by
  unfold cswap
  split_ifs
  · exact h
  · exact ⟨rfl, fun v => Iff.rfl, fun v => Iff.rfl, fun v _ => rfl, fun v => Iff.rfl⟩

theorem cswap_keys (G : SimpleGraph (Fin 24)) (a b : Fin 24) (hab : a ≠ b) (h : SwapOK (Equiv.swap a b)) :
    key (G.comap (cswap G a b)) a = max (key G a) (key G b) ∧
    key (G.comap (cswap G a b)) b = min (key G a) (key G b) ∧
    ∀ c : Fin 24, c ≠ a → c ≠ b → key (G.comap (cswap G a b)) c = key G c := by
  rw [key_comap G _ (cswap_ok G a b h), key_comap G _ (cswap_ok G a b h)]
  unfold cswap
  split_ifs with hlt
  · refine ⟨by rw [Equiv.swap_apply_left]; omega, by rw [Equiv.swap_apply_right]; omega, ?_⟩
    intro c hca hcb
    rw [key_comap G _ h, Equiv.swap_apply_of_ne_of_ne hca hcb]
  · refine ⟨by simp only [Equiv.refl_apply]; omega, by simp only [Equiv.refl_apply]; omega, ?_⟩
    intro c _ _
    rw [key_comap G _ ⟨rfl, fun v => Iff.rfl, fun v => Iff.rfl, fun v _ => rfl, fun v => Iff.rfl⟩]
    rfl

theorem swapOK12 : SwapOK (Equiv.swap (1 : Fin 24) 2) := ⟨by decide, by decide, by decide, by decide, by decide⟩
theorem swapOK34 : SwapOK (Equiv.swap (3 : Fin 24) 4) := ⟨by decide, by decide, by decide, by decide, by decide⟩
theorem swapOK45 : SwapOK (Equiv.swap (4 : Fin 24) 5) := ⟨by decide, by decide, by decide, by decide, by decide⟩
theorem swapOK56 : SwapOK (Equiv.swap (5 : Fin 24) 6) := ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- One comparator: a relabelled graph with the same block set and keys `max`/`min` at `a`/`b`. -/
theorem comparator {G : SimpleGraph (Fin 24)} {M : Finset (Fin 24)} (H : Hyp G M) (a b : Fin 24)
    (hab : a ≠ b) (h : SwapOK (Equiv.swap a b)) :
    ∃ G' M', Hyp G' M' ∧ (∀ v, v ∈ M' ↔ v ∈ M) ∧
      key G' a = max (key G a) (key G b) ∧ key G' b = min (key G a) (key G b) ∧
      ∀ c : Fin 24, c ≠ a → c ≠ b → key G' c = key G c := by
  obtain ⟨H', hM'⟩ := transport_swap H (cswap G a b) (cswap_ok G a b h)
  exact ⟨_, _, H', hM', cswap_keys G a b hab h⟩

theorem sort_step {G : SimpleGraph (Fin 24)} {M : Finset (Fin 24)} (H : Hyp G M) :
    ∃ G' M', Hyp G' M' ∧ (∀ v, v ∈ M' ↔ v ∈ M) ∧
      LexOK G' 1 2 ∧ LexOK G' 3 4 ∧ LexOK G' 4 5 ∧ LexOK G' 5 6 := by
  obtain ⟨G1, M1, H1, m1, a1, b1, c1⟩ := comparator H 3 4 (by decide) swapOK34
  obtain ⟨G2, M2, H2, m2, a2, b2, c2⟩ := comparator H1 4 5 (by decide) swapOK45
  obtain ⟨G3, M3, H3, m3, a3, b3, c3⟩ := comparator H2 5 6 (by decide) swapOK56
  obtain ⟨G4, M4, H4, m4, a4, b4, c4⟩ := comparator H3 3 4 (by decide) swapOK34
  obtain ⟨G5, M5, H5, m5, a5, b5, c5⟩ := comparator H4 4 5 (by decide) swapOK45
  obtain ⟨G6, M6, H6, m6, a6, b6, c6⟩ := comparator H5 3 4 (by decide) swapOK34
  obtain ⟨G7, M7, H7, m7, a7, b7, c7⟩ := comparator H6 1 2 (by decide) swapOK12
  refine ⟨G7, M7, H7, fun v => by rw [m7, m6, m5, m4, m3, m2, m1], ?_, ?_, ?_, ?_⟩
  · exact lex_of_key G7 1 2 (by omega)
  · have e1 := c1 5 (by decide) (by decide); have e1' := c1 6 (by decide) (by decide)
    have e2 := c2 3 (by decide) (by decide); have e2' := c2 6 (by decide) (by decide)
    have e3 := c3 3 (by decide) (by decide); have e3' := c3 4 (by decide) (by decide)
    have e4 := c4 5 (by decide) (by decide); have e4' := c4 6 (by decide) (by decide)
    have e5 := c5 3 (by decide) (by decide); have e5' := c5 6 (by decide) (by decide)
    have e6 := c6 5 (by decide) (by decide); have e6' := c6 6 (by decide) (by decide)
    have f3 := c7 3 (by decide) (by decide); have f4 := c7 4 (by decide) (by decide)
    have f5 := c7 5 (by decide) (by decide); have f6 := c7 6 (by decide) (by decide)
    refine lex_of_key G7 3 4 (by omega)
  · have e1 := c1 5 (by decide) (by decide); have e1' := c1 6 (by decide) (by decide)
    have e2 := c2 3 (by decide) (by decide); have e2' := c2 6 (by decide) (by decide)
    have e3 := c3 3 (by decide) (by decide); have e3' := c3 4 (by decide) (by decide)
    have e4 := c4 5 (by decide) (by decide); have e4' := c4 6 (by decide) (by decide)
    have e5 := c5 3 (by decide) (by decide); have e5' := c5 6 (by decide) (by decide)
    have e6 := c6 5 (by decide) (by decide); have e6' := c6 6 (by decide) (by decide)
    have f3 := c7 3 (by decide) (by decide); have f4 := c7 4 (by decide) (by decide)
    have f5 := c7 5 (by decide) (by decide); have f6 := c7 6 (by decide) (by decide)
    refine lex_of_key G7 4 5 (by omega)
  · have e1 := c1 5 (by decide) (by decide); have e1' := c1 6 (by decide) (by decide)
    have e2 := c2 3 (by decide) (by decide); have e2' := c2 6 (by decide) (by decide)
    have e3 := c3 3 (by decide) (by decide); have e3' := c3 4 (by decide) (by decide)
    have e4 := c4 5 (by decide) (by decide); have e4' := c4 6 (by decide) (by decide)
    have e5 := c5 3 (by decide) (by decide); have e5' := c5 6 (by decide) (by decide)
    have e6 := c6 5 (by decide) (by decide); have e6' := c6 6 (by decide) (by decide)
    have f3 := c7 3 (by decide) (by decide); have f4 := c7 4 (by decide) (by decide)
    have f5 := c7 5 (by decide) (by decide); have f6 := c7 6 (by decide) (by decide)
    refine lex_of_key G7 5 6 (by omega)

end P17Glue

namespace P17Glue

/-- The 68 triangles of the Paley graph on `ZMod 17`. -/
def p17tris : List (Nat × Nat × Nat) := [(0,1,2),(0,1,9),(0,1,16),(0,2,4),(0,2,15),(0,4,8),(0,4,13),(0,8,9),(0,8,16),(0,9,13),(0,13,15),(0,15,16),(1,2,3),(1,2,10),(1,3,5),(1,3,16),(1,5,9),(1,5,14),(1,9,10),(1,10,14),(1,14,16),(2,3,4),(2,3,11),(2,4,6),(2,6,10),(2,6,15),(2,10,11),(2,11,15),(3,4,5),(3,4,12),(3,5,7),(3,7,11),(3,7,16),(3,11,12),(3,12,16),(4,5,6),(4,5,13),(4,6,8),(4,8,12),(4,12,13),(5,6,7),(5,6,14),(5,7,9),(5,9,13),(5,13,14),(6,7,8),(6,7,15),(6,8,10),(6,10,14),(6,14,15),(7,8,9),(7,8,16),(7,9,11),(7,11,15),(7,15,16),(8,9,10),(8,10,12),(8,12,16),(9,10,11),(9,11,13),(10,11,12),(10,12,14),(11,12,13),(11,13,15),(12,13,14),(12,14,16),(13,14,15),(14,15,16)]

/-- The six orbit representatives of the triangle-free 7-subsets. -/
def reps6 : List Nat := [0x4db,0xc5b,0xcb3,0x126d,0x12cd,0x18d3]

/-- For every triangle-free 7-subset `m`: an affine map index `k` and a representative index `j`. -/
def orbTable : List (Nat × Nat × Nat) := [(1243,0,0),(16603,126,0),(3163,0,1),(33883,32,1),(18523,125,3),(34907,108,1),(33947,15,3),(49307,14,0),(35867,123,1),(51227,123,0),(5323,109,4),(9419,85,5),(12491,126,5),(20683,109,3),(24779,13,2),(10571,110,5),(18763,54,5),(35147,74,2),(12619,88,3),(20811,105,0),(37195,32,2),(24907,40,4),(11339,68,3),(35915,54,1),(13387,68,4),(37963,105,2),(26699,11,4),(9611,75,3),(34187,83,0),(12683,92,0),(20875,92,1),(37259,83,1),(24971,48,2),(49547,14,1),(13451,64,4),(38027,63,2),(53387,29,1),(11531,76,0),(36107,54,0),(26891,122,4),(51467,122,3),(53515,105,1),(3251,0,2),(5299,44,4),(33971,15,4),(6323,35,2),(37043,126,4),(35891,89,2),(37939,97,4),(38963,124,2),(3283,130,2),(5331,17,3),(6355,0,5),(18643,41,5),(20691,17,4),(35923,45,1),(37971,32,0),(22611,103,4),(38995,28,3),(38035,83,5),(22675,96,5),(53395,12,3),(55315,11,0),(6499,131,5),(10595,93,3),(35171,73,4),(12643,97,0),(37219,52,4),(11363,85,0),(35939,45,0),(13411,40,0),(37987,49,3),(39011,11,5),(3491,130,1),(9635,61,1),(34211,61,0),(6563,96,2),(10659,35,1),(12707,35,0),(37283,52,3),(11427,85,1),(13475,44,3),(38051,27,5),(11555,76,1),(36131,62,3),(39203,35,5),(11459,41,2),(13507,6,5),(22723,120,5),(26819,85,2),(22851,103,3),(39235,28,4),(26947,93,4),(11651,7,1),(22915,7,2),(27011,120,2),(53635,120,1),(55555,120,0),(4461,17,1),(8557,110,1),(4717,0,3),(66157,16,0),(12397,125,1),(73837,125,0),(9517,76,2),(17709,17,2),(12589,56,1),(20781,107,2),(5677,68,0),(17965,68,1),(67117,16,1),(21037,65,2),(82477,31,1),(13357,56,0),(74797,124,3),(82989,107,1),(4813,0,4),(17101,128,4),(12493,91,2),(20685,99,4),(24781,126,2),(12621,47,1),(20813,17,0),(24909,30,3),(21069,68,5),(82509,14,3),(90189,13,0),(9613,75,4),(17805,54,4),(12685,47,0),(20877,34,3),(24973,13,5),(5773,63,0),(18061,54,3),(21133,29,5),(13453,64,3),(25741,37,5),(25869,30,4),(83469,122,1),(91149,122,0),(6501,114,3),(10597,110,0),(12645,97,1),(6757,22,4),(68197,108,4),(70245,101,5),(71781,125,5),(75877,108,3),(77925,12,2),(9637,112,2),(17829,53,2),(6565,87,4),(10661,22,0),(18853,73,5),(12709,39,3),(20901,17,5),(13477,22,5),(70821,109,5),(74917,53,5),(83109,73,2),(22693,104,5),(71845,87,3),(75941,104,0),(84133,31,2),(77989,39,4),(22821,65,5),(71205,84,3),(83493,53,1),(23077,68,2),(72229,84,4),(84517,104,2),(78885,10,4),(21189,116,5),(70341,74,3),(82629,82,0),(22725,99,3),(71877,91,0),(26821,41,1),(75973,91,1),(84165,82,1),(78021,47,2),(90309,13,1),(22853,116,0),(26949,28,0),(23109,26,2),(72261,63,4),(84549,62,2),(92229,28,1),(25989,116,4),(22917,34,4),(27013,24,3),(71301,75,0),(83589,53,0),(78981,121,4),(91269,121,3),(92293,104,1),(1753,129,0),(17113,128,3),(34393,112,3),(67161,16,2),(19033,57,5),(35417,108,0),(68185,43,4),(82521,14,4),(35929,95,1),(68697,34,2),(84057,125,4),(18073,44,5),(34457,20,4),(49817,106,4),(50329,99,5),(50713,123,5),(83481,88,2),(51737,106,3),(84505,96,4),(52249,10,2),(85017,123,2),(10601,20,2),(35177,110,2),(12649,71,1),(37225,51,2),(5737,131,4),(34409,85,4),(67177,129,2),(35433,20,0),(68201,33,3),(37481,71,5),(11369,57,4),(35945,37,3),(68713,16,5),(13417,57,3),(37993,32,5),(74857,40,5),(75881,33,4),(11561,56,2),(19753,76,5),(36137,20,5),(50473,107,5),(51497,51,5),(53545,71,2),(38441,102,5),(50729,85,3),(83497,44,1),(51753,102,0),(84521,31,0),(53801,29,2),(76841,102,4),(52265,37,4),(85033,27,3),(5833,131,3),(21193,60,5),(13513,47,5),(26953,79,5),(38473,63,5),(84553,82,5),(76873,95,5),(92233,11,3),(25993,92,5),(50569,82,3),(53641,51,1),(38537,83,2),(50825,82,4),(53897,102,2),(27913,8,3),(52489,8,4),(93193,10,0),(19633,89,5),(68785,130,5),(38065,114,5),(70833,92,3),(50353,72,3),(83121,72,4),(22705,79,3),(71857,96,0),(84145,51,4),(53425,80,0),(38449,97,3),(71217,101,0),(50737,89,0),(83505,44,0),(23089,65,1),(39473,39,1),(72241,39,0),(51761,89,1),(84529,48,3),(53809,80,1),(52273,45,2),(85041,10,5),(55345,11,1),(5841,114,1),(67281,129,1),(21201,80,2),(70353,60,1),(82641,60,0),(68817,95,2),(70865,34,1),(22737,79,4),(71889,34,0),(84177,51,3),(38481,114,0),(71249,101,1),(23121,116,2),(39505,26,0),(72273,43,3),(84561,26,5),(38545,24,2),(71313,75,1),(50833,61,4),(83601,61,3),(53905,60,2),(85137,34,5),(55825,26,1),(39265,114,4),(38497,49,4),(71265,40,2),(39521,22,3),(72289,5,5),(76897,119,5),(78945,101,2),(11681,22,1),(19873,5,3),(50593,73,0),(22945,5,4),(53665,51,0),(76961,102,3),(85153,27,4),(79009,92,4),(52513,119,4),(55585,119,3),(55841,102,1),(71361,6,1),(76993,6,2),(79041,119,2),(92353,119,1),(28033,7,0),(93313,119,0),(2486,1,0),(33206,127,0),(6326,1,1),(67766,33,1),(37046,126,3),(69814,109,1),(67894,16,3),(98614,15,0),(71734,124,1),(102454,124,0),(10646,110,4),(18838,86,5),(24982,127,5),(41366,110,3),(49558,14,2),(21142,111,5),(37526,55,5),(70294,75,2),(25238,89,3),(41622,106,0),(74390,33,2),(49814,41,4),(22678,69,3),(71830,55,1),(26774,69,4),(75926,106,2),(53398,12,4),(19222,76,3),(68374,84,0),(25366,93,0),(41750,93,1),(74518,84,1),(49942,49,2),(99094,15,1),(26902,65,4),(76054,64,2),(106774,30,1),(23062,77,0),(72214,55,0),(53782,123,4),(102934,123,3),(107030,106,1),(6502,1,2),(10598,45,4),(67942,16,4),(12646,36,2),(74086,127,4),(71782,90,2),(75878,98,4),(77926,125,2),(6566,131,2),(10662,18,3),(12710,1,5),(37286,42,5),(41382,18,4),(71846,46,1),(75942,33,0),(45222,104,4),(77990,29,3),(76070,84,5),(45350,97,5),(106790,13,3),(110630,12,0),(12998,132,5),(21190,94,3),(70342,74,4),(25286,98,0),(74438,53,4),(22726,86,0),(71878,46,0),(26822,41,0),(75974,50,3),(78022,12,5),(6982,131,1),(19270,62,1),(68422,62,0),(13126,97,2),(21318,36,1),(25414,36,0),(74566,53,3),(22854,86,1),(26950,45,3),(76102,28,5),(23110,77,1),(72262,63,3),(78406,36,5),(22918,42,2),(27014,7,5),(45446,121,5),(53638,86,2),(45702,104,3),(78470,29,4),(53894,94,4),(23302,8,1),(45830,8,2),(54022,121,2),(107270,121,1),(111110,121,0),(8922,18,1),(17114,111,1),(9434,1,3),(24794,126,1),(19034,77,2),(35418,18,2),(25178,57,1),(41562,108,2),(11354,69,0),(35930,69,1),(42074,66,2),(26714,57,0),(9626,1,4),(34202,129,4),(24986,92,2),(41370,100,4),(49562,127,2),(25242,48,1),(41626,18,0),(49818,31,3),(42138,69,5),(19226,76,4),(35610,55,4),(25370,48,0),(41754,35,3),(49946,14,5),(11546,64,0),(36122,55,3),(42266,30,5),(26906,65,3),(51482,38,5),(51738,31,4),(13002,115,3),(21194,111,0),(25290,98,1),(13514,23,4),(19274,113,2),(35658,54,2),(13130,88,4),(21322,23,0),(37706,74,5),(25418,40,3),(41802,18,5),(26954,23,5),(45386,105,5),(45642,66,5),(46154,69,2),(42378,117,5),(45450,100,3),(53642,42,1),(45706,117,0),(53898,29,0),(46218,27,2),(51978,117,4),(45834,35,4),(54026,25,3),(3506,130,0),(34226,129,3),(68786,113,3),(38066,58,5),(70834,109,0),(71858,96,1),(36146,45,5),(68914,21,4),(99634,107,4),(100658,100,5),(101426,124,5),(103474,107,3),(104498,11,2),(21202,21,2),(70354,111,2),(25298,72,1),(74450,52,2),(11474,132,4),(68818,86,4),(70866,21,0),(74962,72,5),(22738,58,4),(71890,38,3),(26834,58,3),(75986,33,5),(23122,57,2),(39506,77,5),(72274,21,5),(100946,108,5),(102994,52,5),(107090,72,2),(76882,103,5),(101458,86,3),(103506,103,0),(107602,30,2),(104530,38,4),(11666,132,3),(42386,61,5),(27026,48,5),(53906,80,5),(76946,64,5),(51986,93,5),(101138,83,3),(107282,52,1),(77074,84,2),(101650,83,4),(107794,103,2),(55826,9,3),(104978,9,4),(39266,90,5),(76130,115,5),(100706,73,3),(45410,80,3),(106850,81,0),(76898,98,3),(101474,90,0),(46178,66,1),(78946,40,1),(103522,90,1),(107618,81,1),(104546,46,2),(110690,12,1),(11682,115,1),(42402,81,2),(45474,80,4),(76962,115,0),(46242,117,2),(79010,27,0),(77090,25,2),(101666,62,4),(107810,61,2),(111650,27,1),(78530,115,4),(76994,50,4),(79042,23,3),(23362,23,1),(39746,6,3),(101186,74,0),(45890,6,4),(107330,52,0),(105026,120,4),(111170,120,3),(111682,103,1),(56066,8,0),(4972,2,0),(66412,128,0),(12652,2,1),(74092,127,3),(21292,111,4),(37676,87,5),(49964,128,5),(82732,111,3),(99116,15,2),(42284,112,5),(75052,56,5),(50476,90,3),(83244,107,0),(99628,42,4),(45356,70,3),(53548,70,4),(106796,13,4),(38444,77,3),(50732,94,0),(83500,94,1),(99884,50,2),(53804,66,4),(46124,78,0),(107564,124,4),(13004,2,2),(21196,46,4),(25292,37,2),(13132,132,2),(21324,19,3),(25420,2,5),(74572,43,5),(82764,19,4),(90444,105,4),(90700,98,5),(25996,133,5),(42380,95,3),(50572,99,0),(45452,87,0),(53644,42,0),(13964,132,1),(38540,63,1),(26252,98,2),(42636,37,1),(50828,37,0),(45708,87,1),(53900,46,3),(46220,78,1),(45836,43,2),(54028,8,5),(90892,122,5),(107276,87,2),(91404,105,3),(107788,95,4),(46604,9,1),(91660,9,2),(108044,122,2),(17844,19,1),(34228,112,1),(18868,2,3),(49588,127,1),(38068,78,2),(70836,19,2),(50356,58,1),(83124,109,2),(22708,70,0),(71860,70,1),(84148,67,2),(53428,58,0),(19252,2,4),(68404,130,4),(49972,93,2),(82740,101,4),(99124,128,2),(50484,49,1),(83252,19,0),(99636,32,3),(84276,70,5),(38452,77,4),(71220,56,4),(50740,49,0),(83508,36,3),(99892,15,5),(23092,65,0),(72244,56,3),(84532,31,5),(53812,66,3),(102964,39,5),(103476,32,4),(26004,116,3),(42388,112,0),(50580,99,1),(27028,24,4),(38548,114,2),(71316,55,2),(26260,89,4),(42644,24,0),(75412,75,5),(50836,41,3),(83604,19,5),(53908,24,5),(90772,106,5),(91284,67,5),(92308,70,2),(84756,118,5),(90900,101,3),(107284,43,1),(91412,118,0),(107796,30,0),(92436,28,2),(103956,118,4),(91668,36,4),(108052,26,3),(7012,131,0),(68452,130,3),(76132,59,5),(72292,46,5),(42404,22,2),(50596,73,1),(22948,133,4),(45476,59,4),(53668,59,3),(46244,58,2),(79012,78,5),(23332,133,3),(84772,62,5),(54052,49,5),(107812,81,5),(103972,94,5),(111652,10,3),(78532,91,5),(90820,81,3),(92356,67,1),(23364,116,1),(84804,82,2),(90948,81,4),(92484,118,2),(46724,24,1),(79492,7,3),(91780,7,4),(112132,9,0),(9944,3,0),(25304,3,1),(42584,112,4),(75352,88,5),(99928,129,5),(84568,113,5),(100952,91,3),(90712,71,3),(107096,71,4),(76888,78,3),(101464,95,0),(107608,67,4),(92248,79,0),(26008,3,2),(42392,47,4),(50584,38,2),(26264,133,2),(42648,20,3),(50840,3,5),(51992,134,5),(84760,96,3),(101144,100,0),(90904,88,0),(107288,43,0),(27928,133,1),(77080,64,1),(52504,99,2),(85272,38,1),(101656,38,0),(91416,88,1),(107800,47,3),(92440,79,1),(91672,44,2),(108056,9,5),(93208,10,1),(35688,20,1),(68456,113,1),(37736,3,3),(99176,128,1),(76136,79,2),(100712,59,1),(45416,71,0),(106856,59,0),(38504,3,4),(99944,94,2),(100968,50,1),(76904,78,4),(101480,50,0),(46184,66,0),(107624,67,3),(52008,117,3),(84776,113,0),(101160,100,1),(54056,25,4),(77096,115,2),(52520,90,4),(85288,25,0),(101672,42,3),(107816,25,5),(14024,132,0),(84808,23,2),(101192,74,1),(45896,134,4),(90952,60,4),(107336,60,3),(92488,59,2),(46664,134,3),(108104,50,5),(46728,117,1),(93448,25,1),(19888,4,0),(50608,4,1),(85168,113,4),(52016,4,2),(84784,48,4),(101168,39,2),(52528,134,2),(85296,21,3),(101680,4,5),(103984,135,5),(55856,134,1),(105008,100,2),(71376,21,1),(75472,4,3),(90832,72,0),(77008,4,4),(92368,67,0),(104016,118,3),(108112,26,4),(105040,91,4),(28048,133,0),(91792,135,4),(93328,135,3),(93456,118,1),(39776,5,0),(101216,5,1),(104032,5,2),(105056,135,2),(111712,135,1),(56096,134,0),(79552,6,0),(112192,135,0)]

end P17Glue

namespace P17Glue

open Finset SimpleGraph OMA.R45

/-! Orbit step (r45-a4): an affine automorphism `x ↦ a x + b` of the Paley block moves `M` to a representative. -/

def fA (k : Nat) : Nat := [1, 2, 4, 8, 9, 13, 15, 16].getD (k / 17) 1
def fI (k : Nat) : Nat := [1, 9, 13, 15, 2, 4, 8, 16].getD (k / 17) 1
def aff (k x : Nat) : Nat := (fA k * x + k % 17) % 17
def fwd (k v : Nat) : Nat := if v < 7 then v else 7 + aff k (v - 7)
def bwd (k v : Nat) : Nat := if v < 7 then v else 7 + (fI k * (v - 7 + 17 - k % 17)) % 17

def affFacts : Bool :=
  (List.range 136).all (fun k =>
    (List.range 24).all (fun v =>
      decide (fwd k v < 24) && decide (bwd k v < 24) && (bwd k (fwd k v) == v) && (fwd k (bwd k v) == v)) &&
    (List.range 17).all (fun x => decide (aff k x < 17) &&
      (List.range 17).all (fun y => pal (aff k x) (aff k y) == pal x y)))

def affFacts_ok : affFacts = true := by decide +kernel

theorem affV (k : Nat) (hk : k < 136) (v : Nat) (hv : v < 24) :
    fwd k v < 24 ∧ bwd k v < 24 ∧ bwd k (fwd k v) = v ∧ fwd k (bwd k v) = v := by
  have h := affFacts_ok
  simp only [affFacts, List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := (h k hk).1 v hv
  exact ⟨h1, h2, h3, h4⟩

theorem affX (k : Nat) (hk : k < 136) (x : Nat) (hx : x < 17) :
    aff k x < 17 ∧ ∀ y, y < 17 → pal (aff k x) (aff k y) = pal x y := by
  have h := affFacts_ok
  simp only [affFacts, List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at h
  exact (h k hk).2 x hx

def alpha (k : Nat) (hk : k < 136) : Equiv.Perm (Fin 24) where
  toFun v := ⟨fwd k v.val, (affV k hk v.val v.isLt).1⟩
  invFun v := ⟨bwd k v.val, (affV k hk v.val v.isLt).2.1⟩
  left_inv v := Fin.ext (affV k hk v.val v.isLt).2.2.1
  right_inv v := Fin.ext (affV k hk v.val v.isLt).2.2.2

theorem alpha_val (k : Nat) (hk : k < 136) (v : Fin 24) : (alpha k hk v).val = fwd k v.val := rfl

theorem fwd_lo (k v : Nat) (hv : v < 7) : fwd k v = v := by simp [fwd, hv]
theorem fwd_hi (k v : Nat) (hv : 7 ≤ v) : fwd k v = 7 + aff k (v - 7) := by
  simp [fwd, show ¬ v < 7 by omega]

theorem transport_alpha {G : SimpleGraph (Fin 24)} {M : Finset (Fin 24)} (H : Hyp G M)
    (k : Nat) (hk : k < 136) :
    Hyp (G.comap (alpha k hk)) (M.map (alpha k hk).symm.toEmbedding) := by
  apply transport H (alpha k hk)
  · exact Fin.ext (by rw [alpha_val]; rfl)
  · intro v
    rw [alpha_val]
    by_cases hv : v.val < 7
    · rw [fwd_lo k _ hv]
    · rw [fwd_hi k _ (by omega)]; omega
  · intro v
    rw [alpha_val]
    by_cases hv : v.val < 7
    · rw [fwd_lo k _ hv]
    · rw [fwd_hi k _ (by omega)]; omega
  · intro v
    rw [alpha_val]
    by_cases hv : v.val < 7
    · rw [fwd_lo k _ hv]
    · rw [fwd_hi k _ (by omega)]; omega
  · intro v w hv hw
    rw [alpha_val, alpha_val, fwd_hi k _ hv, fwd_hi k _ hw]
    simp only [Nat.add_sub_cancel_left]
    exact (affX k hk (v.val - 7) (by omega)).2 (w.val - 7) (by omega)

/-! The mask of `M`. -/

noncomputable def maskOf (M : Finset (Fin 24)) : Nat := ∑ i ∈ M.image (fun v => v.val - 7), 2 ^ i

theorem testBit_maskOf (M : Finset (Fin 24)) (i : Nat) :
    (maskOf M).testBit i = true ↔ i ∈ M.image (fun v => v.val - 7) := by
  rw [← Nat.mem_bitIndices, ← List.mem_toFinset, maskOf, Finset.toFinset_bitIndices_sum_two_pow]

theorem mem_iff_bit {M : Finset (Fin 24)} (hM : ∀ v ∈ M, 7 ≤ v.val) (v : Fin 24) (hv : 7 ≤ v.val) :
    v ∈ M ↔ (maskOf M).testBit (v.val - 7) = true := by
  rw [testBit_maskOf]
  constructor
  · intro h; exact Finset.mem_image.mpr ⟨v, h, rfl⟩
  · intro h
    obtain ⟨w, hw, hwv⟩ := Finset.mem_image.mp h
    have := hM w hw
    have : w = v := Fin.ext (by omega)
    exact this ▸ hw

theorem bit_lt {M : Finset (Fin 24)} (i : Nat) (h : (maskOf M).testBit i = true) : i < 17 := by
  rw [testBit_maskOf] at h
  obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp h
  have := w.isLt
  omega

/-! The decided case split over all masks. -/

def triM (m : Nat) : Bool := p17tris.any (fun t => m.testBit t.1 && m.testBit t.2.1 && m.testBit t.2.2)

def trisOK : Bool := p17tris.all (fun t => decide (t.1 < 17) && decide (t.2.1 < 17) && decide (t.2.2 < 17) &&
  decide (t.1 < t.2.1) && decide (t.2.1 < t.2.2) && pal t.1 t.2.1 && pal t.1 t.2.2 && pal t.2.1 t.2.2)

def trisOK_ok : trisOK = true := by decide +kernel

def orbChk (m : Nat) : Bool :=
  match orbTable.find? (fun e => e.1 == m) with
  | some e => decide (e.2.1 < 136) && decide (e.2.2 < 6) &&
      (List.range 17).all (fun x => m.testBit (aff e.2.1 x) == (reps6.getD e.2.2 0).testBit x)
  | none => false

def mk7 (a0 a1 a2 a3 a4 a5 a6 : Nat) : Nat := 2 ^ a0 + 2 ^ a1 + 2 ^ a2 + 2 ^ a3 + 2 ^ a4 + 2 ^ a5 + 2 ^ a6

/-- `x` closes a Paley triangle with two elements of `l`. -/
def triAny (l : List Nat) (x : Nat) : Bool := l.any (fun y => l.any (fun z => pal y z && pal y x && pal z x))

theorem triAny_sound {l : List Nat} {x : Nat} (h : triAny l x = true) :
    ∃ y ∈ l, ∃ z ∈ l, pal y z = true ∧ pal y x = true ∧ pal z x = true := by
  obtain ⟨y, hy, h1⟩ := List.any_eq_true.mp h
  obtain ⟨z, hz, h2⟩ := List.any_eq_true.mp h1
  simp only [Bool.and_eq_true] at h2
  exact ⟨y, hy, z, hz, h2.1.1, h2.1.2, h2.2⟩

/-- Increasing 7-tuples with smallest element `a0`, pruned at the first Paley triangle; the triangle-free ones
must hit the orbit table. -/
def chkA (a0 : Nat) : Bool :=
  (List.range' (a0 + 1) (16 - a0)).all fun a1 =>
  (List.range' (a1 + 1) (16 - a1)).all fun a2 => triAny [a0, a1] a2 ||
  (List.range' (a2 + 1) (16 - a2)).all fun a3 => triAny [a0, a1, a2] a3 ||
  (List.range' (a3 + 1) (16 - a3)).all fun a4 => triAny [a0, a1, a2, a3] a4 ||
  (List.range' (a4 + 1) (16 - a4)).all fun a5 => triAny [a0, a1, a2, a3, a4] a5 ||
  (List.range' (a5 + 1) (16 - a5)).all fun a6 => triAny [a0, a1, a2, a3, a4, a5] a6 ||
    orbChk (mk7 a0 a1 a2 a3 a4 a5 a6)

def chkA00 : chkA 0 = true := by decide +kernel
def chkA01 : chkA 1 = true := by decide +kernel
def chkA02 : chkA 2 = true := by decide +kernel
def chkA03 : chkA 3 = true := by decide +kernel
def chkA04 : chkA 4 = true := by decide +kernel
def chkA05 : chkA 5 = true := by decide +kernel
def chkA06 : chkA 6 = true := by decide +kernel
def chkA07 : chkA 7 = true := by decide +kernel
def chkA08 : chkA 8 = true := by decide +kernel
def chkA09 : chkA 9 = true := by decide +kernel
def chkA10 : chkA 10 = true := by decide +kernel
def chkA11 : chkA 11 = true := by decide +kernel
def chkA12 : chkA 12 = true := by decide +kernel
def chkA13 : chkA 13 = true := by decide +kernel
def chkA14 : chkA 14 = true := by decide +kernel
def chkA15 : chkA 15 = true := by decide +kernel
def chkA16 : chkA 16 = true := by decide +kernel

theorem chkA_all (a0 : Nat) (h : a0 < 17) : chkA a0 = true := by
  interval_cases a0
  exacts [chkA00, chkA01, chkA02, chkA03, chkA04, chkA05, chkA06, chkA07, chkA08, chkA09, chkA10, chkA11, chkA12, chkA13, chkA14, chkA15, chkA16]

theorem tuple_case (P : Nat → Prop)
    (hP : ∀ x y z, P x → P y → P z → pal x y = true → pal x z = true → pal y z = true → False)
    (a0 a1 a2 a3 a4 a5 a6 : Nat) (h1 : a0 < a1) (h2 : a1 < a2) (h3 : a2 < a3)
    (h4 : a3 < a4) (h5 : a4 < a5) (h6 : a5 < a6) (h7 : a6 < 17)
    (p0 : P a0) (p1 : P a1) (p2 : P a2) (p3 : P a3) (p4 : P a4) (p5 : P a5) (p6 : P a6) :
    orbChk (mk7 a0 a1 a2 a3 a4 a5 a6) = true := by
  have tri : ∀ (l : List Nat) (x : Nat), (∀ y ∈ l, P y) → P x → triAny l x = true → False := by
    intro l x hl hx ht
    obtain ⟨y, hy, z, hz, hyz, hyx, hzx⟩ := triAny_sound ht
    exact hP y z x (hl y hy) (hl z hz) hx hyz hyx hzx
  have h := chkA_all a0 (by omega)
  simp only [chkA, List.all_eq_true, List.mem_range'_1, Bool.or_eq_true] at h
  have g1 := h a1 ⟨by omega, by omega⟩
  rcases g1 a2 ⟨by omega, by omega⟩ with t | g2
  · exact (tri _ _ (by simp [p0, p1]) p2 t).elim
  rcases g2 a3 ⟨by omega, by omega⟩ with t | g3
  · exact (tri _ _ (by simp [p0, p1, p2]) p3 t).elim
  rcases g3 a4 ⟨by omega, by omega⟩ with t | g4
  · exact (tri _ _ (by simp [p0, p1, p2, p3]) p4 t).elim
  rcases g4 a5 ⟨by omega, by omega⟩ with t | g5
  · exact (tri _ _ (by simp [p0, p1, p2, p3, p4]) p5 t).elim
  rcases g5 a6 ⟨by omega, by omega⟩ with t | g6
  · exact (tri _ _ (by simp [p0, p1, p2, p3, p4, p5]) p6 t).elim
  exact g6

theorem mask_tuple {M : Finset (Fin 24)} (hM : ∀ v ∈ M, 7 ≤ v.val) (hc : M.card = 7) :
    ∃ a0 a1 a2 a3 a4 a5 a6 : Nat, a0 < a1 ∧ a1 < a2 ∧ a2 < a3 ∧ a3 < a4 ∧ a4 < a5 ∧ a5 < a6 ∧
      a6 < 17 ∧ maskOf M = mk7 a0 a1 a2 a3 a4 a5 a6 ∧
      ∀ x ∈ [a0, a1, a2, a3, a4, a5, a6], (maskOf M).testBit x = true := by
  set N := M.image (fun v : Fin 24 => v.val - 7) with hNdef
  have hN : N.card = 7 := by
    rw [hNdef, Finset.card_image_of_injOn, hc]
    intro v hv w hw hvw
    have := hM v hv; have := hM w hw
    exact Fin.ext (by simp only at hvw; omega)
  have hlt : ∀ i ∈ N, i < 17 := by
    intro i hi
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hi
    have := w.isLt; omega
  have hlen : (N.sort).length = 7 := by rw [Finset.length_sort, hN]
  have hpw := (Finset.sortedLT_sort N).pairwise
  have ht : (N.sort).toFinset = N := by rw [Finset.sort_toFinset]
  have hmask : maskOf M = ((N.sort).map (fun i => 2 ^ i)).sum := by
    rw [← List.sum_toFinset _ hpw.nodup, ht]
    rfl
  have hmem : ∀ i ∈ N.sort, i < 17 := fun i hi => hlt i ((Finset.mem_sort _).mp hi)
  have hbit : ∀ i ∈ N.sort, (maskOf M).testBit i = true :=
    fun i hi => (testBit_maskOf M i).mpr ((Finset.mem_sort _).mp hi)
  generalize N.sort = l at hlen hpw hmask hmem hbit
  rcases l with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, l⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp only [List.length_cons, List.length_nil] at hlen <;> try omega
  refine ⟨a0, a1, a2, a3, a4, a5, a6, ?_, ?_, ?_, ?_, ?_, ?_, hmem a6 (by simp), ?_, ?_⟩
  · exact List.rel_of_pairwise_cons hpw (by simp)
  · exact List.rel_of_pairwise_cons hpw.of_cons (by simp)
  · exact List.rel_of_pairwise_cons hpw.of_cons.of_cons (by simp)
  · exact List.rel_of_pairwise_cons hpw.of_cons.of_cons.of_cons (by simp)
  · exact List.rel_of_pairwise_cons hpw.of_cons.of_cons.of_cons.of_cons (by simp)
  · exact List.rel_of_pairwise_cons hpw.of_cons.of_cons.of_cons.of_cons.of_cons (by simp)
  · rw [hmask]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, mk7]
    ring
  · exact hbit

/-- Some affine automorphism maps `M` to a representative. -/
theorem orbit_pick {G : SimpleGraph (Fin 24)} {M : Finset (Fin 24)} (H : Hyp G M) :
    ∃ k, ∃ hk : k < 136, ∃ j, j < 6 ∧
      ∀ x, x < 17 → (maskOf M).testBit (aff k x) = (reps6.getD j 0).testBit x := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, h1, h2, h3, h4, h5, h6, h7, hm, hbits⟩ := mask_tuple H.hM H.hc
  have hP : ∀ x y z, (maskOf M).testBit x = true → (maskOf M).testBit y = true →
      (maskOf M).testBit z = true → pal x y = true → pal x z = true → pal y z = true → False := by
    intro x y z hx hy hz pxy pxz pyz
    have lx := bit_lt x hx; have ly := bit_lt y hy; have lz := bit_lt z hz
    let X : Fin 24 := ⟨7 + x, by omega⟩
    let Y : Fin 24 := ⟨7 + y, by omega⟩
    let Z : Fin 24 := ⟨7 + z, by omega⟩
    have mX : X ∈ M := (mem_iff_bit H.hM X (by simp [X])).mpr (by simpa [X] using hx)
    have mY : Y ∈ M := (mem_iff_bit H.hM Y (by simp [Y])).mpr (by simpa [Y] using hy)
    have mZ : Z ∈ M := (mem_iff_bit H.hM Z (by simp [Z])).mpr (by simpa [Z] using hz)
    have aXY : G.Adj X Y := (H.hb X Y (by simp [X]) (by simp [Y])).mpr (by simpa [X, Y] using pxy)
    have aXZ : G.Adj X Z := (H.hb X Z (by simp [X]) (by simp [Z])).mpr (by simpa [X, Z] using pxz)
    have aYZ : G.Adj Y Z := (H.hb Y Z (by simp [Y]) (by simp [Z])).mpr (by simpa [Y, Z] using pyz)
    apply H.tri {X, Y, Z} _ (SimpleGraph.is3Clique_triple_iff.mpr ⟨aXY, aXZ, aYZ⟩)
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact Or.inr mX
    · exact Or.inr mY
    · exact Or.inr mZ
  have ho := tuple_case (fun x => (maskOf M).testBit x = true) hP a0 a1 a2 a3 a4 a5 a6
    h1 h2 h3 h4 h5 h6 h7 (hbits a0 (by simp)) (hbits a1 (by simp)) (hbits a2 (by simp))
    (hbits a3 (by simp)) (hbits a4 (by simp)) (hbits a5 (by simp)) (hbits a6 (by simp))
  rw [← hm] at ho
  · unfold orbChk at ho
    split at ho
    · rename_i e _
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, beq_iff_eq] at ho
      exact ⟨e.2.1, ho.1.1, e.2.2, ho.1.2, ho.2⟩
    · cases ho

/-- After the orbit step `M` is exactly the representative `r`. -/
theorem orbit_step {G : SimpleGraph (Fin 24)} {M : Finset (Fin 24)} (H : Hyp G M) :
    ∃ j, j < 6 ∧ ∃ G' M', Hyp G' M' ∧
      ∀ v : Fin 24, v ∈ M' ↔ 7 ≤ v.val ∧ (reps6.getD j 0).testBit (v.val - 7) = true := by
  obtain ⟨k, hk, j, hj, hfix⟩ := orbit_pick H
  refine ⟨j, hj, _, _, transport_alpha H k hk, ?_⟩
  intro v
  rw [Finset.mem_map_equiv, Equiv.symm_symm]
  by_cases hv : 7 ≤ v.val
  · have h7 : 7 ≤ (alpha k hk v).val := by rw [alpha_val, fwd_hi k _ hv]; omega
    rw [mem_iff_bit H.hM _ h7, alpha_val, fwd_hi k _ hv, Nat.add_sub_cancel_left,
      hfix (v.val - 7) (by omega)]
    simp [hv]
  · have hlo : alpha k hk v = v := Fin.ext (by rw [alpha_val, fwd_lo k _ (by omega)])
    rw [hlo]
    constructor
    · intro h; exact absurd (H.hM _ h) hv
    · intro h; exact absurd h.1 hv

end P17Glue

namespace P17Glue

open Finset SimpleGraph OMA.R45

theorem finish (m : Nat)
    (htm : ∀ v, v < 24 → (Tm m).testBit v = true → v < 3 ∨ (7 ≤ v ∧ m.testBit (v - 7) = true))
    (hrm : ∀ v, v < 24 → (Rm m).testBit v = true → 3 ≤ v ∧ ¬ (7 ≤ v ∧ m.testBit (v - 7) = true))
    {G : SimpleGraph (Fin 24)} {M : Finset (Fin 24)} (H : Hyp G M)
    (hrep : ∀ v : Fin 24, v ∈ M ↔ 7 ≤ v.val ∧ m.testBit (v.val - 7) = true)
    (hs : LexOK G 1 2 ∧ LexOK G 3 4 ∧ LexOK G 4 5 ∧ LexOK G 5 6)
    (d3 d4r d4k d5 : List Nat) (hd : descOK m d3 d4r d4k d5 = true) {steps fuel fm : Nat}
    {chunks : List Nat}
    (cert : checkRef 12 12 4095 255 steps fuel (fullMask fm d3 d4r d4k d5) (inputs4 d3 d4r d4k d5) chunks
      = true) : False := by
  apply core m d3 d4r d4k d5 G H.hK H.hI H.h0 (hblock_of H.hb) _ _ hs hd cert
  · intro S hS
    apply H.tri S
    intro v hv
    rcases htm v.val v.isLt (hS v hv) with h | h
    · exact Or.inl h
    · exact Or.inr ((hrep v).mpr h)
  · intro S hS
    apply H.ind S
    intro v hv
    obtain ⟨h3, hn⟩ := hrm v.val v.isLt (hS v hv)
    exact ⟨h3, fun hm => hn ((hrep v).mp hm)⟩

def d_0x4db_fmask : Nat := 0x8000000000000000880000008000000080808888b000000000000000000000010000000000000001000000000000000100010107600000000000000000000000000000000000000000000000000000020002020fc00000000000000000000000000000000000000000000000000000000000000080003fffffffffffffffffffffffffffffffffff
def d_0x4db_d3 : List Nat := [0x7,0x182,0x882,0x6002,0x184,0x884,0x504,0x20104,0xc04,0x4404,0x2804,0x6004,0x22004]
def d_0x4db_d4r : List Nat := [0x400038,0x200058,0x401018,0x48018,0x108018,0x408018,0x410018,0x810018,0x240018,0x840018,0x108028,0x210028,0x410028,0x810028,0x480028,0x408048,0x210048,0x240048,0x840048,0x900048,0x81208,0x801208,0x108208,0x208208,0x210208,0x810208,0x900208,0x49008,0x409008,0x841008,0x481008,0x248008,0x490008,0x48030,0x108030,0x408030,0x410030,0x810030,0x240030,0x840030,0x480030,0x80250,0x408050,0x480050,0x9210,0x81210,0x108210,0x208210,0x90210,0x810210,0x900210,0x49010,0x409010,0x841010,0x481010,0x248010,0x490010,0x80260,0x100260,0x200260,0x41060,0x410060,0x240060,0x840060,0x900060,0x9220,0x81220,0x801220,0x108220,0x208220,0x90220,0x210220,0x810220,0x900220,0x49020,0x409020,0x841020,0x481020,0x248020,0x490020,0x9240,0x81240,0x801240,0x108240,0x208240,0x90240,0x210240,0x810240,0x900240,0x49040,0x409040,0x841040,0x481040,0x248040,0x490040]
def d_0x4db_d4k : List Nat := [0x2b,0x4b,0x63,0x1d,0x2d,0x4d,0x35,0x55,0x65,0x39,0x59,0x69,0x71,0x180022,0x808c,0x10008c,0x8040c,0x4400c,0x18000c,0x1114,0x80814,0xa014,0xc014,0xc0014,0x880014,0x500014,0x1424,0x80424,0xa024,0xc024,0x220024,0x180024,0x500024,0xc00024,0x40444,0x100844,0xa044,0x44044,0x404044,0x88044,0x30044,0x50044,0x110044,0x220044,0xc0044,0x180044,0x500044,0x18084,0x808084,0x110084,0x500084,0xc00084,0x11104,0xc0404,0x180804,0x54004,0x444004,0xc04004,0x2a0004,0x1c0004,0x540004,0x380004,0x700004,0x238,0x298,0x318,0x618,0xa18,0x2218,0x20218,0x40218,0x400218,0x5018,0x11018,0x101018,0xc018,0x88018,0xc0018,0x180018,0x880018,0x2a8,0x628,0xa28,0x2228,0x20228,0x40228,0x400228,0x1428,0x5028,0x11028,0x101028,0x201028,0xc028,0x44028,0x88028,0xc0028,0x180028,0x280028,0x2248,0x20248,0x40248,0x400248,0x1448,0x800448,0x3048,0x5048,0x11048,0x201048,0xa048,0xc048,0x44048,0x804048,0x18048,0x88048,0x808048,0x50048,0xc0048,0x180048,0x280048,0x388,0x800188,0xa88,0x400288,0x18088,0x808088,0x110088,0xc00088,0x708,0x20308,0x800508,0x11108,0x201108,0xa00108,0xe08,0x40608,0x2a08,0x22208,0x402208,0x60208,0x440208,0x5408,0x804408,0xc0408,0x880408,0x88808,0x7008,0x203008,0x15008,0x111008,0x301008,0xe008,0x54008,0x444008,0x38008,0xa8008,0x888008,0x2a0008,0x1c0008,0x380008,0xa80008,0x700008,0xe00008,0x330,0x630,0xa30,0x2230,0x20230,0x40230,0x400230,0x5030,0x101030,0x201030,0xc030,0x18030,0x88030,0xa50,0x2250,0x20250,0x40250,0x400250,0x1450,0x800450,0x1850,0x8850,0x3050,0x5050,0x11050,0x101050,0xa050,0x404050,0x18050,0x88050,0x808050,0x50050,0x180050,0x280050,0x500050,0xc00050,0x390,0xa90,0x400290,0x808090,0x710,0x20310,0x11110,0x201110,0xa00110,0xe10,0x40610,0x2a10,0x22210,0x402210,0x60210,0x440210,0x5410,0x804410,0x880410,0x88810,0x180810,0x7010,0x203010,0x15010,0x111010,0x301010,0xe010,0x1c010,0x80c010,0x54010,0xc04010,0x38010,0xa8010,0x888010,0x150010,0x2a0010,0x1c0010,0x380010,0x700010,0xe00010,0x660,0xa60,0x2260,0x20260,0x40260,0x400260,0x1460,0x800460,0x1860,0x8860,0x3060,0x5060,0x11060,0x201060,0xa060,0x402060,0x18060,0x88060,0x808060,0x50060,0x110060,0x280060,0xa00060,0xc00060,0x3a0,0xaa0,0x4002a0,0x720,0x20320,0x11120,0x201120,0xe20,0x40620,0x2a20,0x22220,0x402220,0x60220,0x440220,0x1c20,0x80c20,0x5420,0x804420,0xc0420,0x880420,0x3820,0x101820,0xa820,0x88820,0x7020,0x203020,0x15020,0x111020,0x301020,0xe020,0x2a020,0x222020,0x1c020,0x80c020,0x54020,0x444020,0xc04020,0x38020,0xa8020,0x888020,0x70020,0x150020,0xe0020,0x2a0020,0x1c0020,0x380020,0xa80020,0x700020,0xe00020,0xe40,0x40640,0x2a40,0x22240,0x402240,0x60240,0x440240,0x1c40,0x80c40,0x5440,0x44440,0x804440,0xc0440,0x880440,0x3840,0x101840,0x88840,0x180840,0x7040,0x203040,0x15040,0x111040,0x301040,0xe040,0x406040,0x2a040,0x222040,0x602040,0x80c040,0x54040,0x444040,0xc04040,0x38040,0xa8040,0x888040,0x150040,0xe0040,0x2a0040,0x1c0040,0x540040,0x380040,0xa80040,0x700040,0xe00040]
def d_0x4db_d5 : List Nat := [0x90e,0x926,0x214a,0x414a,0x962,0x4942,0x82142,0x102142,0x49c,0x409c,0x91c,0x211c,0x241c,0x1041c,0x40041c,0x2081c,0x20081c,0x4ac,0x40ac,0x92c,0x212c,0x242c,0x1082c,0x4cc,0x20cc,0x200cc,0x94c,0x214c,0x244c,0x2084c,0x248c,0x2048c,0x20048c,0x490c,0x4090c,0x40090c,0x4210c,0x8210c,0x10210c,0x10810c,0x1240c,0x10240c,0x10840c,0x20840c,0x40840c,0x2480c,0x20480c,0x21080c,0x81080c,0x42080c,0x84200c,0x4b4,0x20b4,0x40b4,0x200b4,0x934,0x2134,0x4134,0x40134,0x400134,0x10434,0x100434,0x400434,0x10834,0x40834,0x102034,0x20d4,0x200d4,0x954,0x4854,0x2494,0x20494,0x21094,0x81094,0x24094,0x84094,0x4914,0x42114,0x104114,0x12414,0x108414,0x24814,0x204814,0x410814,0x4e4,0x20e4,0x40e4,0x200e4,0x964,0x40164,0x24a4,0x210a4,0x820a4,0x240a4,0x4924,0x40924,0x400924,0x42124,0x82124,0x102124,0x84124,0x104124,0x102424,0x108424,0x408424,0x24824,0x210824,0x820824,0x842024,0x24c4,0x204c4,0x2004c4,0x820c4,0x240c4,0x2040c4,0x4944,0x40944,0x400944,0x42144,0x82144,0x102144,0x84144,0x104144,0x48144,0x108144,0x12444,0x102444,0x24844,0x810844,0x420844,0x820844,0x920044,0x4b8,0x938,0x4d8,0x20d8,0x958,0x2158,0x20858,0x2498,0x20498,0x200498,0x42098,0x24098,0x4918,0x40918,0x400918,0x42118,0x102118,0x104118,0x12418,0x102418,0x408418,0x210418,0x410418,0x120418,0x420418,0x24818,0x420818,0x820818,0x842018,0x4e8,0x968,0x100168,0x24a8,0x204a8,0x2004a8,0x240a8,0x4928,0x40928,0x400928,0x42128,0x82128,0x102128,0x104128,0x408128,0x12428,0x102428,0x410428,0x120428,0x420428,0x210828,0x820828,0x840828,0x421028,0x124028,0x24c8,0x204c8,0x2004c8,0x210c8,0x420c8,0x820c8,0x240c8,0x4948,0x40948,0x400948,0x42148,0x82148,0x102148,0x84148,0x104148,0x408148,0x12448,0x102448,0x108448,0x410448,0x120448,0x420448,0x24848,0x210848,0x420848,0x820848,0x4f0,0x200f0,0x970,0x24b0,0x204b0,0x2004b0,0x420b0,0x240b0,0x840b0,0x2040b0,0x4930,0x40930,0x400930,0x42130,0x102130,0x104130,0x108130,0x410430,0x420430,0x204830,0x210830,0x420830,0x840830,0x812030,0x24d0,0x204d0,0x2004d0,0x820d0,0x240d0,0x840d0,0x2040d0,0x2400d0,0x4950,0x40950,0x400950,0x42150,0x82150,0x102150,0x84250,0x24850,0x24e0,0x204e0,0x2004e0,0x210e0,0x420e0,0x820e0,0x240e0,0x840e0,0x2040e0,0x4960,0x40960,0x400960,0x42160,0x82160,0x102160,0x84160,0x104160,0x48160,0x408160,0x480160,0x420460,0x210860,0x810860,0x420860,0x820860,0x124060]
def d_0x4db_chunks : List Nat := [
0x15c00004b06806706404021b21f10b21f00007e00d08202708607b05105805402a0d20d60d71b00d700007b05108639824b1060fd22339210600007e03d08407b05108603b00604203a03005805402a06706404007604c07304d04b03604103f02c07406d03103502e01601b01900e1090fc3961150fd25425839823d10b10c0fa24827038f38123239800000900706c06a00300200106e06b00819519615c19331115c00006906105408407e03d39626911839200008607e03d06706404008407604c07305405300f04d04b03604203704103f02c03b03a00606e03207406d03100900700201b01900e03502e0160fd39639711811a0fc11b0fa26227424a24422a39238f22325c0a338122300006906105408407e03d24b23e10939800005805402a08407e03d39626811839700005804105b05a04e07607304c27627911b39600005804105b05a04e07607304c24b24e10c24b00005402a05a05804108407e03d1fa2040f220400006f04807607304c02a10a10c21639500008908a0b00b0,
0x7b00d07604807206f02208508104b10f11911727510f00000a00903b03a00603c03900822922a09e1eb1ec1bf35e0d400007a00500a00900608007c01901a01700819d1a11a93400fc0000860840fd0fc3960fd00008407e03d07606f04808808707810910a2520d50000a91940ab19400000600503002f0031e61e715d15d00006e06b00807006c01201301000438622d37b0ae19400008707a05d06401f06505e02708508104b02a02600c04804500d0d719a1940950931a00d40d51b719e0d109500008101d08807906a05705107206f02206405e01f06906105419819a0d30d90d41b119a00000600503002f00303102e00409115d19b19c30b15d00007604807206f02206804b0670640401191171df1db0f41db00005f00406305c01601b01900e37d38323238300009109509500000300207a0790010901e209419419400003b00604203007506c03a07406d03122a22e22f20e38f38f00005402a05a05804108407e03d26827611821b00009e09f0af1e30000090070020901e315c,
0x306706404007503a07206f02201501301000400903e03901103403007006c01207406e0320961a019c0dc1a70d918432316e2303601ee1ef31d23600006c03007406e0321c41c231d2300000150130100040a01141d435611400001a01700801b0a03733551c50ff00002c02a01b08108002406505e02705705101f06906105426726f11311026910000002201f04804507e07b00d08508104b0fe0ff1002490fe00000f00e04704600a04804500d2302310ff23100002302101501400f02201f00d2382360fe23800001301000437b0ad0d300003403007006c01401200907406e0321a41a51a335109300004b04702102d07607304c1f51da0f50d100003102e0130100040340300123243231a41d100001501b0a01d41c50a211400001401200922b09f09f00008202708607b05111411521b11500000909f1d11c009f00003b03a0061ec1d01d000001301000401401200909f3561ed1d100000e07c08407e03d1d01d10f21d000004d04b03703602d07607304c27427311b27400007e,
0x4a04401702c02a01b11111327327537c22e24d0d510c38a23c38a00008504608007c01904804500d01a0170080a711526025e10e3731d01f200001b00e08007c01908407e03d1f21f30f21f300008b08a08d00400702d02508107901d08207d0292a829d1202e72d30b514b14c2ff2d300000702d02508107901d08207d02915a29d0b514b14c2ff29d00005f05c03102e00406629f2d329e13a29d00000100707706a04f06e06b0080b40b514e2f414000008b08a08e02302b02805505201301000405804f02512115a1402a72a829d14d2a800005705206405f07206d0200780770692a92aa2ab15a15a00005b04b0570520201491432a914300000500a01901a01700808c08a08e0b60b80b92cb2f21232e600005705207206d02006a04f07807706905f05c00408b08a08e2e62e714e15a29f2ee1212e700006f04807607304c02a02600c0db0dd19e1df00007001206c03e0380101ef1c435919d00007c07a00500a00903b03a00603c03900823619d1a11a231023600008707a05d02f,
0x2201f00d08508104b10e10d27510d00001c01b06206101501a01700805f05c08c08b08e07503a07706908808707806401f06505e02703703602d03102e07001206c0130100042652663732e637d1262d322f25125219d0fd10611111327337c2360c41a51723230c400006f02207202a02600c08102d0820d90c219e1dc1da0c40c400003403001203102e01300403e03801000906c25617e1cc37c32335916e17223010600007006c0121150fd2570fd00007003401203102e01300403e03801008708506804203007506c03a07607304c07206f02206706404005300f03703602d02c01b05b05a04e06102600c05605001705805402a14c11525725617e1cc10637c32330d25022e1a71800d510c1df0d911a23724723c1b917719e38b2d32682d300007006c03403001203102e00403e03801006806604d03a07606b04406706404008508104b38a25725617e1cc37c30d24d18038e11a27514c00006401f06505e02703703602d08508104b03102e00404203a03006806604d07607304c,
0x1261cc30d10600001c01b06206101501a01700805f05c00408c08b08e01206806604d03e03801007606b04407506c03a06706404004b26526637337d1261cc24d10630d38e1a71801df11a18d10600001301001c01b06206101501400903401205f05c01a01700803102e00408c08b08e04203a03016e0a737b0fd26526625525637d37337c12622e14c10616e00001400f06206101501a01700805f05c06401f06505e02708c08b08e03703602d02307503a03102e01301000400906c07406e03203e03901103403001210d1001f237b26126637337d11111312638a27318822f19d37c32316e17223031d3601ee16e00000f00e00a25a1f21f200000f00e00a0d82d323610d0c425a1f20c400001301000401501400f37b2610c40c40000130100040140120090a737b2550c40fd23600003a01301000408407e03d0140120091150a718037b1182550c42d300006706404003d02206105d00c0dc0d819f0d800007006c01207604807206f02208508104b10d2571191172750fd000048045,
0x3201a07607304c01202c02a01b00408d08b08a08c1a02740cc11a1b226927c31c11b1602672e62cb2fd29612011f2b52fd00000100701a01700805505201301c0b40b51402f22fd0bb2fd00008c08d08a08e00100701101a01700801c1231242b50b40b52b72cb0bb2cb00001002e0342b32b50bc2b500007307202a04b07606f0480e10e01d61680f333b00008807806c05f05c00407406e03208707a06105d00c01208407e03d03e03801003a27e1cf33b31d1a019f1600da3591711a000008508104b03703602d04c04502711510d16e2752731120c400005705106405e01f06906105411011126916e00010626c10600000a00903b03a00600500303c0390081a11a215e19b31015e0000a71f211510d1f200001301003102e00403001203602306606203406405e01f37b33a25626c26d11126c00001301400907006c03403102e00404203008407e03d07206f02203a02402301c01a01700808c08b08e01203e0380100c416e1150a737b25525725617e37c22e10611811718026a373,
0x3a01c01b01503c00808d08c08b08e03e03901103502e0160340300120d80d91801ad37412812636030e1ee36000002402301c04b07607304c02c02a01b01a01700808d08c08b08e03e03901103502e0160340300121b218d11b26737312812636030e1ee2cb00008407e03d07506c03a07604807206f02204b34b1151181802590d811911718d34b00000907206f04003d02207506c03a10d20b34b11711625934b00008504b08108002407606f04801a01700806c08d08c08b08e27526f11937320f1cf1281260bd34b00003102e03404203a01301000403c03900807006c01401200908d08c08e03008407e04003d02233a0c425625820b20d3393741d11a51a31281cd1df0d01181161a02742fd00006c07406e03201203e03801003a08408508104b2fd0d02741cf31d1603591710cf0d81b70d000006706404006906105408508104b05705202005b05a04e11a2690d01b70d834b1b90d000008408605b05a04e0cf0d01b90d000007206706404002402301c069061054087085068035,
0x1609f22b1eb1ec1f31f215e09619c1062fd1273231d11a51a322e1df34b2b53591281c219e1151000c436f10600000903001203c03902402301c08508104b03a06c03503201a08407e03d05501102606105d00c07306d02805f05c00403703606806604d07206f02205405300f02c02a01b00100706e06b00805705001e08807906a08b08a08c02d02501d08207d02920b20d17e0bd36037437a3752cb1b21b71803961c431c0da37819e19f33132524724d10823723c1350b40b52ad1402f42c32fb14f11f14b2af19e00008d08b08a08e01c03f03e0390111241212ad0bb1412e02ad00004a04405605001706306001a06906805b2e32e42ad1592ad00008d08b08a08e0160040191351241212912900b913500000500a01906e06b00807708c08a08d0560500172960b60b80b92f42c31351222e413500001301003102e0040342ec2ed0bc29600003403007006c01207406e0321ee1ef16031d2b500007503a03c03900808d08c08b08e06c20f2593741281261cf0bd0bd00007206f022,
0x3b00606e06b00807007506c03a0130100040123371f11ec35f22d22f3561f732330316033700000a00903b03a00600500303c0390081a11a219b3281f700001b01502402301c07206f0221f71fc0f11fc00003c03904207503a06e06b07001201a01700808808007106c03100408407e03d03003502e01607406f03301b35e22e22f35f1ef2fd23f35d34b1f32001633570f21610a13263371643370000130100043561d115e2fd00002402301c01b01507206f02223f23a10823f00008d08c08b08e03b00603c03900802f00304203a03003102e0041281263043031ec09635e19c22e32430400000a0090060050030081a119b30430400000400a00903b03a00600500303c0390081f33031a11a219b31034b00003b03a0063702021ec1f319e00003102e01301000403403001236c36b1ee20200003502e04a04301604203a03004b03606806604d06706404036f3701f02022050f437000000a03b00602f00308b01300407006c01401200904203a03e03801008d08c08e03003502e,
0x1a11a219b3271a91a80da37700003102e00402f00304203a03401203e03903007c04604c04502705805402a05505004904401106906805b06706404008508104b08407e03d07206f02232419c1a61a40963121611c70a711510d26016e1122683952183783772070f42031ca0f21080a137700001502307206f02221421810821800001301003102e00401236b36c20c0c41c700007503b00604203003a07006c01301003102e0040121f11ec1f01c31f71c722d1c122036b36c20c0c422000008504608007c01904502705805402a04103f02c07607304c05b05a04e05505001102301507206f0220a71150c410d26025e16e1123702681ff0f520637821821410822000001301003403007006c01401200903102e03a03900808508104b07d03c08407e03d05d00c05f05c00406806604d08807806108706505e0271d13231a41a51a330b2b51623281df0d81b73360da19f32524d2520d50a01c726d0a711510d2203951131c700001301003102e05f05c00406606203436b36c36d26d26d,
0x5c03102e00406629029f29e13a29e00001a01700808c08a08d0190042c32f21220b929024800000100701a01700801902408b08a08c0b40b52f22c30b913211f15a13200006806604d04b03606706404024d24810b24d00001203e03901101a01700804103f02c07607304c04b07206f02201b3360961f31df26d17e0a90bd37637336027011b18d1170ab2150af36000003502e0161150c410d36f10026d00001301003102e00401236b36c17e0c433600000a00903b00600500304203007506e06b07006c01205505001107807706906706404001301000403a03c0390081a11a219b15e1f731022e22f24b3291a532c1bc0dc18336b1820a920e37418200003102e00401400f06206101503008103c03900805e02708307d03204102d0870850680650600291150c410d36c16e26126616118e37411333521d39518c25033418200007c00e08407e03d0a711510d1831820da18300007006c03403001200a00903b03a00600500301a01700808007c01b01900e08407e03d22d22c23f377,
0x1880d909800001301000404904401104e04603b37b38825f30400001301000403403007006c0140120091c13231a41a51a32b522000008d08b08e03403007001203c03906e06b00807506c03a1273043372202911ee1ef1fc26d0a70a937437525929100001301004203a03403007006c01401200908504608007c01900f00e00a04502703102e00403c03905805406e06b00808808407e03d02c02a01b07607304c02301507206f0223771821d132322e1c21a41a51a33600a71150c426d10d26025e1f316e25a11230b37426824d39519d3752211090a02161c51f90f50982911881840d92910000550500110690610540670640403782911fb0f429100001a01700801c01b0150983271ad09800004b05b07206f02206105d00c01c01b01506506008d08b08a08e00100703c0390080290411df16816a0d80d918f19f1ad3342c11241212910b40b52de2951452910000160040192912900b929100008b08a08c01002e03413229e11f2c12c20bc2c100000500a29e0b60b824829e00005f,
0x5c00406c03b03a00603c03900803003502e01604b04702101b07206f0221150c410d37c10022e22c17038424d37b26637d38a0d51721141ec0961f335e1df1c223030e1ac1740d930e00003102e01501400f0340300120130100041820a91150c410d37c26122c37b2c100008c08b08e03102e03403001201301000401501400f3372c112629522019f32422c0981820a937b11526110d29500002f00303403001201301000419c1a409630a19f00000a00903b00600500303c03900803a1a11a219b1f73101c329500003b00603102e00403c03900804203a0303772c11a21f718322e1c337c3740c42582c10002203602c100001501400f08508104b1820a91150c410d10016e26119e27537700000f00e00a0a725a11510d18200003102e06c01203002f00306e06b01a01700807001c0880800710130100040981d132422d23f19c38638409626b27236b1150a736000004203a03403003c03900801301000407006c01201502307206f02222e22c24d3853231a530417e11510d16e184,
0x6c01201502307206f0221261940a711510d25e2601d016e3841122683171d430a1a51841880d919400007006c01201502307206f0221ef1d41d80f11d400003407006c02f00304203a03003102e01204904405501106805b05a04e06706404008108002405402a06206101507607304c05f05c00404b08808707807706908407e03d05605001701b0a21ee1ef1fc30b19c1a61703571c138838924f24e10b2431090a01c61d61f80f530c1ca3171bd1bc0da31417431700007302807206d02003703602d3193171b531700001201301000404904405505001106906805b05a04e06706404008108002408407e03d01b30a16f35638838924f24e10b2431090a01c50a20a200001300407007506c06e06b03c03900801203a03e03801030e19437b22d16f3861cf25935f3851c11c317130d19400007001201300406e06b03b00607503a06c07606f04803e03801003c03900804e17e2571cc30a3861941ec09622f17211930d1df38519019400003104203401201a01701301006206101505f,
0x12615b3551d800003c03906e06b00807506c03a3103111f10a200006e06b00806c01207806207107001c05f05c00438625726e26b11538a37d19400001301007003401206b00803102e00408c08b08e03006c07406e03237b22d22c38637c0c417f1811ca1261cd1cf31d1bd0000083551ca1bd1ca00001a01700808508104b04c04502705805402a19435515b1d81bd1ca11510d10016e3843732751f31120a22681d800001301000407001203b00606e06b00803e03901107506c03a0a737b36b22d1ec3863762591ca00003403007006c0120130100041ee1ef1fc1c126d37b0a71bd00003403006e06b00807006c0121d81ee1ef1fc37526d2571d800008407e03d01206e06b00803e03801007506c03a1d80fd11511825918017e37530d1f11d800001c01b01501a0170080130100040122653731f330a17e18816e1d800003b03a0061ec1f31f300007006c01201502307206f0221a51841880d918800008c08b08e08001908507c04601a01700804c04502705805402a013010004070,
0x3851c417218c17e1ce30d18c00006206101506505e02703e03801007204102d07311510d26616e1131880d130d0c21dd18c0c318c00008b08d08c08e01300a00903b00600500303406e06b00803102e00407006c01204203a03003e0380101271283033561a11a219b22d22c3293571a51f030d30300007006c03403008d08b08e01201301000408407e03d3773550a725717e25629512720c3231f738f0ae0fd11838f0000ae0ab0ae00006206101508508104b08d08b08e01301000a00903b00600500303102e05f05c00407503a06806604d06e06b00803e03901106c06f04807607304c02c02a01b1150c410d10026616e2751883703601273553563231a11a219b2911f736c36d22f1c32053293121630f30f51f935500007006c01222d21835500001a01700801301000407006c01238429529130a36015b35622d23f36000003b03a0061a218329100003102e00403036c35337c1c229500000a00903b03a00600500306c08c08b08e0082912952c11d81a11a219b1831bd1941720a2,
0x1cd18c28800001a01708504c04502705805402a01301004904405505001103006805a04e06706404003c03900804b05b08108007206f02208407e03d04106206101501b05f05c00407807706905702d02408d08c08a08e1150c410d10016e38427511226818c23f3563883891c224f24e1d110b38517a17c2430d80d910918f1ae17430c0c22080c11da1c815a14b2881221232d62880000160040192882870b928800001002e0342d42d60bc2d600008e08b08a08d01002e0341211202d42d60bc14b00000100708e08b08a08d0080b40b515a1211202d715a00001a01700801902414b2f22d70b913915a15a00008c08a08e01903b03503201a03e03901103412314b0b913e2ac2cc0bc14b00002802d02501d15a28c14b14b0000720d10c20c200007006c01222d23f23f00003102e01301000403403001237c37b22c18c00008c08b08e01301000401238f1263032c118c30a17e11510d16e18838f00003b00607007501300403c03900806c01203a03e0380101a229119422d22f3561f7,
0x8407e03d07507103f01b07206f02236e37830616a2072063450f419c1fe16833f0f20d81b41640d937800003403007006c01203502e01601b01502402301c07206f0221a41a533f1ad1b20d91f600008504607c01904c04502701a01700805805402a04406906805a04e06706404008108002408407e03d01401200904904301005505001105b0530471ca3530a711510d26025e11238426823f38838924f24e10b2431090ff1ed36e3781f61ca00001301000401237b35336b1c135300000a0090061eb1f31ca1f20c418c1ca00001401200a00900601300408507c04604c04502704904301005805402a05b0530470550500111d81ed1eb38f28836b0a711510d26011236e2681f637828800008c08b08e00a00903b00600500301307003404203003c03906c03102e00403a06e06b00803e0380100121263032c12881a11a219b29137b18c22d22c0c42583861cd3851813571c332930d16f28800001301007006c01401200903102e00404203a03030a19f1a51a330b0971f01df2880a7,
0x11510d26016e37037626a1ef1fc37800001301000430a26a26a00007006c01201a01700822d21823f38437600001301000435632315b26a00000430526a3050000340300120c425625600003102e00403036c33a16126a00000a00903b03a00600500301a01700808407e03d01b01900e1a11a219b0fc3400da1a80fc00000a00900601a0170081eb1f337326b00007107001b01502402301c07206f02226b26526a11726500000a00903b03a00603e03901101a01700801301000404102c07507103f07607304c04e04d0421ca3781e336b1eb1ec1f315e37637333927027111b09327737800003403007001400901a01707506c08808007103c03906e06b00808407e03d03b03a00601201b1ee1ef1ed1fc37526d37325920f27237435f1181ec1c10ab2151e31e300008504608007c01904c04502705805402a04904301007006c0120a71150c410d26025e1123702681f633e3781ef1fc37800004904301006906805b05a04e05505001106706404003002f00308108002404b03502e016,
0x3003a06206101506706404005f05c00406806604d07304c07606f04808508104b02c02a01b00100708c08d08a08e03901706b07507103f34127125d27034238639611b1a51282773453571bc1f030d16316110f20e1f721f0ab23b10b3582050e50f50f32491f92980b40b514f1231242b92b82ba1541bc00006e06b00805505001108807906a08b08a08d03408307d0321402f42992f714f1200bc2ea14f00000500a01908b08a08d01a0170082b42962980b60b80b91202dd29800008c08d08a08e0160040191231242b42b20b92b400001002e0342972980bc29800007206f02203302e00b05805402a06506002907611733c1b035021f1db0e521f00011510010f10f00008d08c08e01301000403c03900803f03b0193561282c137b0fc34125d37600001301000408d08c08e2652561f61cc20c26a3560fc1282c11d400007006c03403003502e01601222d22c23f38120c11510d16e21820c0000121cc11510d16e1d41cc00008507c04607006c01237737826526b0fc2561f63050a7,
0x1603102e00406e06b01a01700806c07206f02222d22c23f3953571f01ee30a16133f3240df15f35f35d1632770d916300000907506c03a07406e03208808408108708506806706404015f0970d81a71713512ba1e10e421c25010b15f00007206f02202d02a07306d0280d10e00f121a1d63642ba00001b08407e04003d0220810800241640f20f01fe27700004b07206f02206206101502a06706404005f05c00407807706905605001705702417a10823b21610b35833b24b2083620df1670df00001301003102e00403403001233933a1a437600001301003403001203102e0041820a93390c41a433a1bc00000a00903b00600500307006c03401208d08c08e03100404203a08104b03e03804904301003008507c04603502e01608407e03d01b01900e1a11a219b37622d22c23f1bc0fc1820a92c11150c412810d1f635716e1f027530d33e1611ab33f0da1a830d0001bc1820a911510010d1bc00003c03b01904106e00807001204e05505001103102e07807706904203e03801006c,
0x1cd30b16031735635722c30b00008d08c08e00412815b32031700008007c0193760a60a73231151f625e3230000a50a60a600008001908507c04604c04502704904305805402a08d08c08e01a0170080130100040140120091bc0a711510d25e26016e11233e2681fb15d16312838423f32326a15b1ed31732300001a01700801301005505004904401103403001205b05a04e03102e00416338423f3563893881ee24e24d35716300008508104b02d08207b02709b0ea0e92031da0ee1fb00005705106405e02201f00d0690610540eb0ec0e91fb0e900008808007101b07206f02208508102404b08407e03d04004e2461091740d91b71781680da0de1691b700004c02704804500d02a02600c0ed0ea1e80ea00001301003407001401200906e06b01a01704203006c08808007103c03900803100403502e01603a01b07206f02208407e03d08508104b15d16326a3231ee1ef1ed1fc35735f35d22e17017224635e30b33f1091621740d90da1b716300007004203a034012013010030035,
0x2381ab09b0d423800001b01908104b04904301000a00903b03a00600500308507c04608407e03d01a01700800e0fe0a52312321150c410d10016e1f627533e33f3761a11a219b1ab1a90da3271731ab00000f00e00a01a01700821025a38433f00008508104b08202708607b05115d0ea0e92030ee0ef20430b00000a00903b03a00600500300f0130100040a430b1a11a219b0911a933d0a50fe0a611510d1000fc0a821223837b23800003407006c01400901a01700801203e03801004203a03009b10630d25e1ee1ef1ed1fc30f16033d33f0c425833d00008d08c08e03100404203003c03900803502e01603a07507103f18c12835733722e17035e33f1ce10f27133f00001b00e08007c01908407e03d1a81a90da1a900008007c0190a71821150fc25e25e00008507c04604c04502730b3763230a60a711510d26016e1121fb09f15d30b00001301000403403001208508104b08202708607b0510c40a50a73391a430b09b0e90ea2030ee0ef20430b00001301003102e004034030012,
0x1401200901301000437722b20b37b1a500000a03b03a00600918c2021eb1ec1fe20b3771fe00006e06b03c03900807507103f26b3423742711fe00008508104b1150c410d10016e19e27519e0000900990a31a515d09a0a41fe0e609b0951063780e600004508508104b0a50a61150c410d10016e27519e0e60e90ef2030e600008002408508104b04a0450182380a51ab11509510d0e90ef10016e1fe2032753791fe00008508104b30b0950e90ef0ea20315d0000d409b23800000a00903b03a00603002f0030ee09515d23809a1eb1ec1f315e0960a419c1a51ab0d41a500001301000407006c01400904203a03008d08c08e08407e04003d02201233e1061bc1f23763390c41cd1a51a32581df3201280d033711811616f1a02741a500000401226c32016f32000008d08c08e03001212820d3370d016f0d000001a01700838426c23f2310000a50a60c437633e00008504b0810e90ef2030ea09a0a409b0a511510d1dc16e0ee00008202708607b0510ee0ef2040ef00030b09a0a4,
0x403b00604203a03007406d0311e31e61e731f19e1a520236b35334225820d1ef20f3413571a21a633331b15b31f00006e06b08707808507c04601a01700806505e02705805402a01c01b01504904405505001105a04e06906805b06706404008107901d04d04b03603207406d03101401200907506c03a08808007108407f03e0a725e1821150c426d34210d27227e2603401132681fe1ad3443451b91ba0dc1981b627730931b1ed1f120031f31f00006e06b08007108808707808507c04601a01706505e02705805402a01c01b01504904405505005a04e06906805b0670640400080110140120091e30a71821150c434210d27227e2603401133702681fe1ad3443451b91ba0dc2773073081ed1e300001b02407506c03a07206f0222771641671f10f127700007202207606f04808107901d02402301c08407e03d05505001105b05a04e0d90db1981b20da3451b91fe00004203a03001301000419e1fe2581a537436b09f3531e31e300000a00903b03a00603c0390081eb1ec374374,
0x1207304c04807602c01b05805403703602d04008504b06105d00c08808007108407e03d08307d03208107901d02b02801306b01e07206f02202a3422591cf3411a21a631b16230837b12820f1e335735622e24d1ed1fc16010c10a0e523c23d2470de2030f21e92d127211835239519834932e0d917516000000804103f02c07607304c05b05a04e05905203108c08d08a08e00100703503206306001a04a04401706806604d3401b30dd1b934d12d1231242b40b40b52bd2d02d12e31562d100001901c06d0550500110770b90bb2bd2e214a2bd00000100516712d0b40b629612d00000700a0b50b829616700001a01703c03900803f2f22992f312d12d00000100703c03901a01700803f0b40b53072992f32f212d16400008c08d08a08e03c01a01706e06b00807507103f1231242bf2dd2df15430700007006c01400903403001207406d03106e06b00822d22b22c36532915b30800008d08c08e03003102e00412820d3571e300000502f00301301006e06b07001206c03c03900802e,
0x4e04603b03503201a0490440110340b91512d02e10bc15100001904a04401a0170080461672e329b2960b92f82a012c12c00001c05505001104f2f90bb29a2f712b29b00007406d03108707808808407e03d02a04101901c01305505001104f34e27e2211092160de1dd2bd1672e32f12f90b90bb29b2f712b0de00005605004a04401705802504f06906805b0650600292f92f814d12b1592ae2f900001903502e06305c01604a04401706806604d2960b92f02f12f81562f10000010050b40b62962e300008c08d08a08e0010050041231243081450b40b62b22bd00000700a0040b50b82b230800002903c0390080412be2de14514500008407d03c08108707a05d0670640403691dc1ea0f40de00000f02104003d0222122131072d10000340300121a42b52b500003b00604203a03005905203104904401105b05a04e1a21a62b534d3441b90e50000140120090130100041600a920b22b37b16000006e07503c03900803b00607406d08d08c08e06c03102e01000404203a030014009,
0x3420a922b20b37b2b600001400901301007006c03401206e06b03102e00401a01700804203a03001c07507103f03e0390112b61ed35622d22c23f2df3572dd1f00bb1542cc2cc00000600502f00308503102e04c04502704203a01301000407006c01401200904904405505005804f02506906803006706404007408107901d06e06b01700808707808808407e03d05401b04a04301605b04b07206f02202a02600c00708c08d08a08e01903503201a03e0390110341e61e71601150c410d18c10016e12827535711222e22c24d3952683561ef1ed1fc0e52b534434534332a1991ba1700dc31d1980da11e2d134234027e22110921617617435b16a1680f11e80de1a80b529b1231242bc0b91512d02e00bc1a800005202805804f0252bc2bb14d2bc0002b42f11a80000010b42e32b40de00001b01900e08c08d08a08e0010050040de1a812c12312430811e0b40b62b211e00003c0390040010070080b008e08b08908d01101701c2de1512b208f0b10b228011e11c2812820b311e000019,
0x600503002f00303102e0041e21e61e71be3571be00006c06a00200100600503002f00303102e0040e60941963882222261e409209d1e61e71be35709c00008107901d09a15c0e90ef1e51e400006c06a0021e415c15c00006e06b08808707807c04601a01700806505e02705805402a04904405505001106906805b05a04e01b06706404008407e03d08508104b16c0a32c134232109c0a711510010d27e26038434011323f2683883891fe24f24e17410b10924938800001301000401204203003e01103c03900803a18c37b0c416f25834338517109c0000d719a09400006c06a06e06b00800222409932909216c09c09416c0000a32c12c100001a01703c03904103f02c07503a07607304c06e06b00807006c01205505001107807706906706404008108207f02b06506002908708506835d35e23f24422f24b10c35f1ef2b636111520810d0f416e1dc20436a3672502b600000907506c03a06e06b00820b2593420de00011510010d10000006c06e06b0080140120090130100041cf,
0x6b03c00801203a03e03901109b09515c2881ca19612613b18c37b1bd0c41cd22d22c1ed1eb25835732938516f1711c331213b00007c04604c04502705805402a04306906805a04e03e03801006706404008508104b08407e03d01a01700801c04904405505001105b0a729111510010d26038416e1d011223f26838038924f24e37f10b2491092892d72f20bb2f62f713b13b00008b08c08a08e01401200901301000401a01706e06b00806c01b02407206f0221211232a22891ed35628608f2852a01783292921c41c51c80f128900001b02407206f0221741780d917800006e06b03c03900806c07704107306d02805605001707206f02205805402a3292923281c413c18f0d13192cd0f11fa29200001901c0130100040b90bb2c52850000010070b008b08908e01a01700801c04904405505001105b0b10b227f11d2842830b328528612928600008107901d0e90ef09b1e509b00000200103002f00322222609d09a1e40900d719a09d00008107901d1be0e90ef09d1e509d000002001,
0x6906805b05a04e03e03801006706404003102e00402d02c02408508104b08407e03d01c08e08b08a08d0080951e21e61e730b1961420a729111510010d26038411223f26838038924f24e37f24d10b35724224910933517815b2920bb2eb1211202d72d700006e06b08808007507103f08407f03e03c03900808c08a08d04203a03007406d03107006c0122a228615515408f2eb2a11221a628531b1ef2eb00001a01700808b08a08e2f22a012129200003c03900804203a03004108307d03207607304c0650600290870850683281a618f3350dd3341bb33500001301000407001208c08e04203006e06b03c03906c08808007103a07406d03108407e03d02c02a01b01a01700808b08a08d18c37b3530c422d23f12625817f3293863843851cf27217131b1181a92671422a02dd12014200001901c08b08a08e07106e06b0080b90bb2891211422a214200003e03901102b02801304103f02c2f52fc15328900006a00208c08b08e01301007006c03401400a00900604203003102e00406e,
0x1261ce16d38919d25131b1a41701412dd1202a22a02a113c28308f39313d1482f70bc30226f18b1170da18513d00008c08a08e04e03403501603100403302e00b01b06f1231481400bc2c92c62c737e1851d50bf14800005805400e06506002903302e00b02a02600c01b07607304c23d1363902c71e81d50f51db2c700008407e03d08307d03205805402a08708506806506002910939323d27c3903930000010070b008e08b08908d0080b10b227f11d11c28328300005505004904401106906805b04d04b0360670640402a52a41ba1b60dc14000001901c08b08a08e03f03c0390080b90bb1401211412a11410000130100040550500112ec2f714014000001b00e08007c01908407e03d23223310923300008508104b0e90ef0ea2030ea00009009909123809100006c06a00209419619600006c06a00209c09d2d709909009416c1962d700008508104b0a32c113b2d70e90ef0ea2032d700000100600503002f00306c06a00207c04601a01704c04502705805402a049043055050011,
0x2208107902501d02404d03605b05a04e03901e04b07304c07606f04806206101501000408c08b08e00907406d05905203102b02801308307d03207506c03a08808007107807706906306001a06706404002d37f22d22c32916d16f26f1850d90db0da1981971891b61b938c17a10c10a23b30236b1261cb31b31a31531e1f12002083660f41c918900007006c01400901207406e0321ef1ed1c136830200008c08b08e06c07406d0311261cf31b2fa00005705004003901e07707505a2fb2fa1582fb00008407e04003d02208108002411811626f26f00007206f02208407e03d08107901d0d90da1980da00007507103f03a07607304c04b04702101b07206f02208407e03d08107901d27118011b2631171850d90da19813c00003b01907507104103f02c04207607304c07006c08c08e03a00607806907406d03101203008b08a08d06e06b01a01703c03900807708805505001103408608305908102408007206f02208407e03d01b38538425d10027127025818039638611b20232822d,
0x5605007304c07606b04408507c04606906805b08407e03d05805402a01c02301a01700837f22d22c3293022d838116d16f2a20c417f0aa36b1261cb2fa31b27411711a38c26227838b11b38e23524f10923d1472fb1440bb1382dd38e00003e03905505001107707505a2f52f715814400008c08a08e03203403706601306502904604904401104b05b07206f02205905203106107807706906012328e0bc14414728b2e91372a417a17c0d931a18720828f14700000603e03807006c03403001202c02a01b01000408b01a01700801901c01308c08a08e1000aa18932716d2fc37f26f22d22c16f26730236b1262d82a00b90bb28928b12318900008e08b08a08d03901a01706e06b00807507103f1211202d82dd2df1542d800003a08e08b08a08d01a01703c03900801901c04103f02c02b0280132701802a11211202dd2de0b90bb1532fc2fc00006e06b01a01703c03900807507103f2a22a02a11542a100004103f02c18927013c18900003e03807003403006e06b00800601201b072,
0xf05b05304708407e03d07606f0480620610150880870782622641180f911923b27e38338300005405300f02c02a01b05505001102b02801305804f02510026f0aa26226734534919914400001a01706e06b00807507103f38c13d34838434227113800007507104103f02c07607304c18927127011b13d00003502e04a04301638138224d18900004600a05b05304702105705101f07506c03a07206b01e07406d03102d02501d04d04b03607607304c25b26426311025934834e1971b60dd34800000616d1f716d00009b15c0d40d400000502f00303502e01603401204904301004600a05b05304b04702105605001705705101f08c08b08e03a03c03900800603007406d03107304c07606f04805805402a0920ea1e61e713d18938e38c38122c24d38025b26426320238b1101261ce18032816d17031b19d10c10a23d38e00004203a0300c425838c00003e03807006c03403502e01600601206e03001301000408c08b08e00907406d03107206f02206706404003901e05300f06604d,
0x4d05b08708506807406d05905203108407807706908808007106305c0161e61e735715b1c30c51b81ba1bb31b31a0c62081e120037137100006404006708107901d08707a05d0840dc0c51981ea0c60c500009b0ea0ea00003c03901a01700803f32134134017917900006206101508508104b06502705e04505805402a06906805b0510fe0a522711510d16e2662751130f80f626824f0f722700008107901d09009209415c0e90ef1e50ef00003e0380100a30a510038e37f2d722700002a02606105d00c06505e02722722810422800008508104b04504e04603b0130100040a511510d16e2750f623437b0a62d700001c01b06206101506502706405e01f02a02600c03703602d03502e01623a23b1041022272470a53810c438e00003b03a00600500303c03801007006c03403006e06b00801203e03903502e01605505001105804f02505b05a04e07607304c2d722a22509109419616c0a32330d438e16d13838537f22d22c32916f3431443810c40aa3833451991b90dd383000054,
0x803e03807006c03401200600503002f00301301000408c08a08e38537f2c122d22c0d41e61e730236b2c512317900003c03900800502f00303e03800701407006c03403001203502e01600a00900601301000408c08a08e3543852c10d42331e61e725538337f0b50b80ba22d22c3022c53810c425336b2ec12326100001200901501400f25526111510d25500003b00604203007506c01a01706e06b00803a03102e00408808707806505e02702a07607304c22a22e22f2c124b38638423f1790f81963291710da18437c3540a729111510d27e1133711860dd3540000130100040c42560a737b18400003102e00408808707801506505e02705505001105805402a37c3540a711510d27e18411338926835400030b2880f800006e06b00803a07607304c02a32917135415d3710da0dd18609b00008e08c08b08d02e0130100040340300120c612612526b3543561ee35400001401200a00900601301000403e03901103a0a21ed1eb3563121c30c600000600503002f00302e00403a066,
0x3107001207506c03a07807706902b02801307607304c06706404006802d32134025e15b17817410b0d90db0da1971b61b21b931b31a1ef1f119d20831510c0f417d1da0be17d00004002208407e03d08108002410710924317900004203006c03102e00406e06b03f01904e04603b07707505a05905603504502708808707805505001101a01700803a02c02a01b07607304c22e22f24b37c3860a725d25f27a11510d16e39411227e23f38909b32134025e17117915d1960da3711af0dd39400003a03c00801401200903e03901101c01b01517924f15b1c33101ed0973121960da1ad1790001d026b17900001c01b0151f61ad0da1f600003102e0130100040340300123573561ee24f0000f829118819609b09b00001b01900e00703b04203007506c03a08c08a08e01401200a0090060130100042270ea09526126526f25c3830b50b80ba2ec17922a22e22f2c109c37b24f1ca1bd1231ed1eb2c526100000600503002f00308c08a08e0130100041e61e73533021232c524f00003c039,
0x3190fb1fd1a637233232f19937200007406d03107001207506c03a07206f02208107902501d08307d03202b02801308707a05d06404006705c03802d15b31b1ef1f131c0d919819731e3151ea0f43721da37200002a03503201a02b02801301b17418631c3151c51ff31c00003e03901106102a06706404007607304c04d04b03607506c03a07406d03132a0da15b1771860dc0c50dd1b61f131b1fd00003e03901102a07306d02b02801307006c01226d18f32a0da15b1863193151ef31900003c03900802a07306d02b02801307006c01238517d29118818f3280da15b18626d3193151ef17d00002a02600c02d04104003d0221e81ff26d1da1dd0f026d00002d02404103f02c04003d0221fd1ff0f01ff00004104203007607304c05b05a04e05905207406d03107001207506c03a07807706902b02801306706404002c02402d18f1a60dd32f1b915b31a31b1ef1f12083150f41fd1da26d18f00001a01700801b07202206f04802501d04d04b03602402301c05b05a04e07406d059052,
0x1206405e01f0db30426618817e1110db00003e03801006206101506706404037f26618811a0db00007304c07606f04805805402c02a01b05605001710c10a23d23c38b38b00002d02501d02a07206f0221971860d918600000403502e01602c01b08507c04604c04502705805505004904301003e03901106906105405300f06706404008108002403403001207406d03102d02501d02a07206f02237c38124f0a717911510d16e23c2601122680db38938038723e23726d10b09c24329133531915b1a431b3181971860d938000007607304c05b04b05905203107206f02207807706906206101506505f0280dd17c17a31a0d92081ae31831800006206101500905405300f06e06b01a01700801b07202207606f04808107901d04d04b03608307d07406d03103208826617d1c023737234234025e32215b1740d90db1981b631e31b3091e10db00005005804f02507607304c02b02801305b05a04e3221990dd32f1b91f632200006704203a03005905203102b02801305804f025291188,
0x2fe00001401c03403503201a0ba0bb0bc2fe2760000610da0c517719000007006c01203502e0161cc1ef1fc36f1aa0000140120090130100041ed1c03561c000003e03904904405505001105b05a04e32a32b32c1b932b00003e03904904401104603b04e03a04c04502702c02a01b02b02801325432a32b1aa19018013d11217918623c32f25400006505e02708508104b05a05804107308d08c08b08e01301000425411516e11327527618626d38b19d0c31251263563701fc25400007506c03a1f119d19d00003b00603102e05f05c00408c08b08e03a06125418036c37d0da1261ce0d50c517725400008407e03d07506c03b00607202206f04803102e03e03901108c08b08e03a03001301000901a01700808808007102c02a01b06108207d02905f05c00406802d02501d07607304c17e0fd11511825925418039611711936c32a0da38b1261cc1ce17035619d0c52301c03840ac24623c17739137d0c21921970dd11900003e03901138730430400001217e0fd11517e000062061015,
0x3e0390111a61a432a32200001301000406e06b01a01706c01207807006206502706405e01f08508104b05802c02a01b00805405300f18438024d3041aa3562ca3423400fc25726e1151131110fd27526818938b17923c19d31632132223738000003007406d03117015b31b31600006206101503c03906404006705300f03007407501b05805406505e02708508104b07006c01203102e00403b03a00608b08c08a08e03202f03406e06b01901a01700804103f02c07607304c02b02802a02600c05201305505001107706a04f05b04a0430161190db26625438511a0fb1c00d523732b17015b31d2301f110c38b23c2683821132750a725736c1901a22f21211232c528e0b70bc2a228b0b92a01b30dd3151911e83162a51ff1de14e1492ca2ca00000700a0140130100040b50b80ba2c52c500000700a01301000408c08a08d2762f40b50b82c52d91222f200002f06e06b03c03901a01700807507103f2fe0b72f42f32f21542f400007406e03501a08307d0320880800713002fe301155,
0x3b03503201a03e03901103424f35624d1ef1ed1fc1aa39531b0f536f3452211b71a81ba16a1090dc2161761981680e21ea0f407f1231242b43080b42bc0b913e2d02e00bc1ea00000100502f04904301003102e00404e08508b08a08c08407f03e27612e0b40b60b72ef2c613313411f2b107f00005505004904401105b29a2f72f612e12e00004103f02c07607304c05b05a04e01301000407006c01203502e01605505001107807706906505e02705805402a1b30dd1b92043561ef1fc1aa36f3451a827d0a711511310d26820400008d08c08e03502e01607406d05905203108808007102b02801312815b31f36f31b31a1aa20020431520400003e03901104103f02c07607304c05b05a04e05505201305805402a04002208407e03d03703602d07406d03106c08832232a28b1b30dd1b933023d10710924733320f22111533000001b01502402301c07206f0221ad1b20d91ad00002b02801303e03901104103f02c32f32a1b328b00007406d03133339524d2ca00004203a034030012,
0x2a01401c01a08b08c08a08d0c425625820d0a71e324f33336b20f19d1ed1fc27431b11a1160e727826911b0e81860dd32f1b91682161792941570ba0bb2c411f1222dc29400005505004904403e03901105b05a04e2b02f72f62f51571570000010050130100040b40b62ec2b000008d08b08a08e0130110051241212dc2942930b629400001401c03402e01603501a07406e03200102307706a04f05705001e0ba0bb0bc2dc2d02b00b413114e2a62dc00006e06b01a0170083423400fc1ad3301ea1100c42561e331f11000004203a03002c02a01b07607304c04b03606806604d0670640401a60da1af0dd1b61b80dc1ea00003c03900807705a07506c03a02c02a01b05705101f07607308508104b04c04502708d08c08e02b0280132043410da27a2591af1101150dd10d27511226d1ea12815b31f3151aa11000001301000407006c01401200907406d03107607304c02e01605505008806906805b08407e03d02a05408107901d04b08208707a05d06706404008c08d08a08e001019,
0x31d1bb0001a519e1a500001301000408d08c08e35636b12816900001301000408d08c08e2b533635612838000008b01301000408d08c08e3801101273221071ad2b53561283360a72910c416b1100000140120091ed2b52b500001308d08c08e00403502e01607c04604502704904301007607304c07406d03107706908807802a08208108706808506706404005b05a04e08407e03d05605001701b2c435612836c36f0a711510d26016e1121881862ca36e0dd19d31b0c82512521092160ca18e1bb16b0dc1691b90f232d1c516b00006706404002d08106508208708506810b21a21c0c80ca1bb0c800003e03901103b03a00601008d08c08e03102e00408507c04604c04502702b02801302a02d04003d02232a1a22942c435612836c0a711510d26016e11218632f21621a10710700007006c01207406d03103502e01608c08b08e1ef1fc31b36f1262c400004203a03001000406c01200907406d03106706404003d02207206806604d06906105407607304c02b02801305b05a04e04b,
0x6b00805b08808407e03d01b0540560500171f02013150c31ad1880db1c438932938617c1e10f21c51c63141c600003703602d02a04003d0222011d60f020100001a01703c03900804e04603b02c02a04800d04c04502701b02b0280133773321843842953851ca1790a729125f23c10e37011216e1c51861881ff32f31515b1ca00008d08b08e03c03906e06b00803008507c04604502707607304c05b05a04e0780770690590520311273221f732832919d3361c20ae0a711510d26016e1121860dd0c81b925133233200001301000403a08407e03d36b25636d1800ae0fd1180ae00006206101508508104b05f05c00406806604d06f04807607304c02c02a01b11510d16e26627536d3702050f30f51f936d0001071ad33616b0a70c433600007006c01401200906e06b08c08b08e01a0170081ef1ed1fc31112637737337300000600503002f00700300200101301000407006c01401200908d08c08b08e07406e03215d1e61e719619519311025518237b1691ef1ed1a51a8127126322,
0x3201a08c08a08e0ba0bb0bc2762d01232f400000701301003102e05f05c0040662c82f40b52d92ed2ee13a2c800008b08c08a08e01102b02801300102a02600c04804300b12112328a2a71430b41502c82c800000900700300200108d08c08b08e01a01703c00802c02a01b01301003102e00403003e03901109f0f81951933733561ca1281262c118438438517923c18f37b37c1941c224d19d0c310e31217e0db17e00003b00604203a03007406d0311a21a631b10e00003a06206101506505e0270410731ce11510d2661131861dd0c30c300004e04603b04800d04502705805402a07607304c02b02801304103e0390110a729125f11510e11216e2681860dd1c630418831518f1dd31218f00005505001106906105406706408108002405b04b02b02801304102d04030438924d23e10b24333517c17a31831518f1dd1da0c030400003403001207406d05905203107506c03a07807706902d0670640401a431b31a1f13182081da0f431800004203a03002b02801307306c05501106e,
0x900700300200106e06b01a01700807806206405e01f08508104b07006c0121a509f3773780fc19519331f34234025625726e1ad1151112753701f91ff1af17e1ef1fc17e00001000402b02801335631515b17e00002d02501d02c02a01b07206f0221971af0d91af0000083213301ff00003e03901102b02801304103f02c3123151b31b300002c02a01b1f91ff1f900000a0090061f31eb26b1f22551a51a500000a03b03a00600900700300200117e1f31eb1ec15e1f23821951931c226b2551a51c200008b01a01706e06b00807006c01203e03808d08c08e01301003102e00403012630f3111ad1ef35912818437b37c2551c224d2e62f41d71c200010628838200003e03900900700204203a03001a01706e06b00804103f06f04807607304c02c02a01b03703602d04a04301605505001105a04e06906805b07706706404008508104b08407e03d0540963121951a630f3112301b338b10c10a0dd23c2471b938210b31327927b1de1e011a27518d1182c81d71d700001401c034035,
0x901301000408d08c08e03503201a09f1a11a41a31ad2b53561281842c134f1a100000a03b03a00600500303e08d08c08e07006c01401200903c03905300f01a00805605001708508104b02c02a01b05804f02506906105404c0450270490440110413211a11a219b0fc25e1a92552c10a933d1693431281150c40da1ef1ed35e10d1fc26216e35d34727517923c1991b111234412c1dd2bd1a100001000408e00900700300200103c03906e06b01a01700808c08b08d06c01207807006202b02801306502706405e01f02d04104003d02202a21735626a1281951932c138532109c34234012525726e1af3151151131111da10d1dd0f01d632100007006c01401200900700300200106e06b08d08c08e02c03e01103c03901b03a06201501a00805f05c00406104c04502705805402a06706404005605001702d02501d1ef1ed1cc1fc0e619519331109c12835e35d16217923c0da3433280a017438c1ce1f834011535818234810d2171771122681d60dc3472bd1971672e329b2f1217000,
0x6706404003e03907807706905b05a04e0550500112e63403421ea1af3300dd3490de0c425827311a34327d1b93450de00002d08808707807706905905203107506c03a05b05a04e03e0390112f42e51da0de27e27d11534d2591b93430de00006704006405e01f11a1110de0de00003d0220670640400620610150f00f41f80f400004c07c04608407e03d06201504b08807808708506807202207606f04801b06105402a05605001706706404005b07505a08c08d08a08e05505201301000405807700707306e0290f51f40e40f21f80f40e31682522500d90e110a17417723d3620dc16a34a27a12d1231242e52d914614a0b52d22e500008d08c08e03102e00400200103002f00312818437c18c24d25538a19319c10623138a00000900700201a01706e06b00806c01207807006205f05c0040690610540961953403421ea25726e11537d38a0d523e23032b15b38a00003403001401200903e03801008d08c08e03503201a1a41a31ad2b535912818418c34f2551a3000034030014012,
0x7304c02a0f30f516536100001400907006c01206e06b00808c08b08d22b22d3292b61251e100007607304c01401200901a01700808d08c08e3401ad1ea1af0dd33b22b23f35d38412833b00004203007406d03c03900807705a07503a08c08b08d05905203102e00406906108707806706404006504104b07006c01208805505001108407e03d0542d122e22f24b3331710da3410c638c27a25912534d37c11510d1b127e0dc0cd39521d17a33b1ef1e13610f216633b00000a00900603102e00403002f00330b0e609a0d42652562551060fc3781d41f31eb1f209633a19c19c00000300200115c1e21e200000a00900603102e00403002f0031bb2d11961062883780e62562551d40fc1f31eb1f209633a19c2d100000a03b03a00603c03903e03803403007006c01200700300200106e06b0080130100040091c217e1a11f31eb1ec15e1f21a338a35e3591061ee1ef1cc19519331137b0f40de20b11510d16e2d12d100001a01706e06b00807607304c02b02801304203a03003703602d,
0x3630f21d30a136400006e06b03c03907705a06c03a07507103f05505001101a01700805804f02506906105408808707807607304c06706404006534234138c27a25927120c39434511510d3401991b127e0dd0dc0cd3950df0cd00001203e03901115b1c131232b00008d08c08e03c03900824f1281842c139434136100000500300a03b00601401201301000400907506c03a00f02107206f0221e61f31eb1ec15e1f232b2552b622b37b36120b22f11510d16e2122131082b600008d08c08e2b63881282b600001301000408d08c08e00937b2d11281002b620b36100007507103f03c03906e06b00804203a03002c01b00408d08c08e06c03e03801002b02801302d02501d07206f02208507c04608407e03d02a07334233b2651002711cf34126f3111a62671e137b12820f2b60e43592b53491970d93611f40f216532b0e132b00004203003a07406d03122e1713330e400003e03801008406206101506708708506805405300f02a3590e41f80e32500d523717532b32b00006f048076,
0x10d16e2753401121ea1af20134f3152f300003e03901103b03a00608508104b01a01700804c0450272cc3121a22f311510010d16e2753401121b32012f300006c03a03003c03908b08a08d01a01706e06b00807507103f2591cd1672e32f32991202dd2df1542f300003000808d08b08a08c16134f1cd1672e329912011f2cc2cc00008c08d08a08e0010050041231242c52cc0b40b62b22b200008508104b03503201a04c04502704904405802a05505001106906105405b05a04e0670640401150c410010d16e27534f1123443952680df3451fe1b11b90dc34f00000f02104003d0221820a911510d16e1d21d30f021d00004207506c06e06b00803a03102e03403001203e03908508105300f04c04502704904405501104105407306d02806706404004b07206f02206206101505f05c00407706908808707805705001e08407e03d02122e22f24b3291710da36123f16f32b3571ee3120cd2551822c10a934311510d16e27526211234434539521d2011b13640dc17a10823b358208209,
0x8e04203a0302b63651e73883711a81cc0a718212810011024f22e1cc00001a01706e06b00804203007503a06c01207807006207406d03107607304c2652552d10fc34034222e22f1ea1af25726e3330e40dd11537137100008508104b07506c03a04c04502705505001105805402a1a80a718211510010d16e11027522f24b1123892681cc00001400903403001203102e00408d08c08e22b22c34f35738812838800007504203a07006c03403001207406d03108d08c08e09f2f31f11f01cc22d22c34f36538812836500008d08c08e03a1cc1281c33882d12651cc00001301000404203001401200906e06b00803a03e03901124f35622e1ed2b51cc2d13111001621ce3431cc00008d08c08e03c0390080140120093642f32d12651003880a712816935e1ed2f300007006c03403008d08c08e03c03903102e00401401200906e06b00822d22c23f32916f34f38812835e3571ed21d2b23422f32f300026525620c34f00008508104b01a01700804c04502702b0280132f30a725e115100,
0x10019e31f00000603101301000403007006c01203502e01620a36c36b20d1ef35a1fc0e400003e03801013837f0c600000a00900603102e01000404203a03007001203e03901108c08b08d06e06b01a01700806c07607304c07206f02205b05a04e05405300f0550520130e40c619e25336c36b2581ef2b534310e12532932720f1af2740dd1171b926234a12500000a00900603102e01301000404203a03010025336c36b2582b51440c600007507103f00603c03901301000406b00804203a03007006c01401200907406e0323420e410027120a20f34136b3291a61ef1ed15b31d0e400001a01700601301000406b00807006c01401200907406e0323401ea19e20a20f36b3291ef1ed15b31d0e400007c08407e03d11510d19e21133f10919e00001a01700803102e00400607c08407e03d26525625538436c20a11510d21133f10926b00001a01704203007506c03a06e06b00809d1cc31f26525620c2553712d10fc34026b09f22e22f1ad1ea32924f0e415b0c60fc00002f00308d08c,
0x5907406d03104a04401703a05802506906808808707806404008407e03d06702a08207607304c08508104b05b07206f02200f08b08a08c01d04f01905705202020c1a41ad31b34d34e3461621991ba22127e0dc1090ce21626d0e20f520316a0f11d21451672e32f12a12f911f12a12b0b92cf22100008c08d08a08e1231242c62c514514500004904405505005804f02506906805b05a04e06706404003e03901104d03607406d03107607304c08808707804b08407e03d07206f02202a08c08d08a08e00f3443451991ba1b90dc3431b626d31b34e0f522127e16810929b0f12161231241d22c62c514520c00007006c01200903e03903502e01605804f02506906103007406d03108808707808407e03d05402a08c08d08a08e00701404904301005505001105b0530471ef1ed2b50e51fc3450da32a34335a1991b126d24d17039534e22127e10917621629b1231242c61450b50ba2db2e215217600000100502f03102e0040b40b60b72c62c60001672e32f129b29b00026b0c61250e4,
0xbc2d02bf00003c01a01706e06b00807507103f2bf2dd2df1542bf00008c08d08a08e0140530550500111231242c63070ba13f2e213f00006b01a01700807506c03906d03107604c02b02805a04e03a05201303e03807807706901401200906706404007406e03203703602d07308c08d08a08e05804904301005505001105b05304734234025920f1cf1ad1ea1af34331b0dd3491b916234a3590f427d1ed1fc11a3681642731da24d12d2f40e112312421e2c62db2e230715221e00008508104b04c04502705802a06e06b01a01708808707804904405505001106906105405b05a04e03c03900800e07c08407e03d1150c410010d16e27511226825a34234027e1ad1af1fe3443451b11b934126d1762102111091fe00008c08d08a08e01a01703c03900801901c04103f02c02b02801317629b1231242c62c52dd2de0b90bb1532ce17600000f00e00a03e03801007506c03a08507c04603502e01608407e03d02a07325a1763591f122139524d23535a1091f92160e125a000034030012,
0x1506e06404006708107901d08408808707807406d03103002e01602f08e08b08a08c03503201a01c21e1cb0e03591f11ce2470da3283431a41ad1ae31d0dc0ce1980cf27e34e20d35a1f914e2620b72c612311f2b02ac0bb1a400000700a01401301000408c08a08e0b50b80ba2c52ec12314e00008d08b08a08c01a01703c03900801901c04103f02c02b0280132a112011f2dd2de0b90bb1532ce26200003a10e16224700007001203502e04a04301606c07406d0310301ef2b51fc35a24d20d35b0e020f34e1703220e000006b00807304c07606f04803003703602d02a06d03107406e03207207506c03e03903a05405300f02b02801305505001105804f02532910c10a17024723d34e31d0e025934316214e3952623493451990e000004002208407e03d04702108808707804904404b05b05a04e08b08a08c01106e06b00802307706a04f05705001e11611826327e3440e51681b913f1672e32f12bf11f29a2a213114e2a614e00008b08a08d01101c03403503201a2bf12029a0bb,
0x8d08b08a08c01005504f27629c12011f2b32c012b29c00000700a01404708c08a08e04904301005f05c03102e0040660b50b80ba2c51301232db2ee2ed13a13a00000700a05f05c03102e00406804d02f0660490440111452f414d0b50b82ee2ed1560b713a2e104400008d08b08a08c02901005505804f02529c12011f2be2b32c014d14d00000803202f29929c0b729c00008d08c08e00603e03801007006c01401200903502e04a04301608504b03c06105d00c06708707806e06b00807607304c03007406d03108808007507103f08407e03d02c01b08307d03202b02801308107901d02a07206f0220c61281fe20a1a434c3590f41ef1ed2b51fc35a24d20d35b2033690f21e90e32520d532910c17034e2722711181442673523491981750d935200007506c03a03e03901102c02a01b06206101506404006708107902d02501d08407306d0280880870781f11ce24726f0da3432671ae0dc0ce1981970cf34c27e34c00000903801007506c03a03c00803e039011034012062061,
0x7206f04003d02207506c03a1cb11510d16e1d21d30f10f01f11d300007406e03207506c03a08808007107d03c08407e03d08507c04605d00c07606f0480670620610153681f12003690f22351e910a0e323b07d00008808007507103f07406e03207607304c08407e03d04b04702101b07206f0221d92722713680f51181f51d50f11d500003c03900813814438514400003502e01600607c08407e03d38120a11510d21133f10921100006e06b01a01701207807006208d08c08e06505e02703e03801005805402a07506c03a07406d03103c03900807607304c05b05a04e00e07c08407e03d31f3522652562551aa3403423841ea1af25726e1280dd11510d16e1133592681f124731b0da32834126d0f520623e21021110926d00005905203106805b06706404004b07206f02203502e05d00c06305c01606906105402a08c08d08a08e01a01703c03900801901c04103f02c02b02801334d1ba0dc1682770f135a1e924d35c0d523e21604413a29c1231242c62dd2de0b90bb1532ce23e,
0x6d03107607304c05b03502e0163593561f11dd31b0f527716a35a23e24d2381021f100001301000423323a35624000006e06b00807607302b02801302c02a01b03102e00404c0450270e61963421ad1af0dd34924021b23317923c1cc35710324d21b00007006c01401200901a01700803502e01638421b1ef1ed1fc35d35a24d1021cc35221b00004c04502702a0fe0a510311510d21610200001a01700807006c03502e01603001206606203603402306405e01f23a38421b1ef1fc35a22c24124010224000014e21b21b00001c01b01523a17923a00003e01105b05a04e05505201308c08d08a08e05805402a01a01703c03906c07507103f06e06b0080b93431b912d34a12312426821b2c610d2dd2de0a520f1542df21b00006c03a07707505a05505001108808707808508104b06906805b08c08d08a08e01a01703c03900801901c03f02c02b02801302d02a04104003d02225927a11510d16e34527e2751ba29b1231242c62dd2de0b90bb1532ce1da1d61dd0f00b900000900f021,
0x3502e01601a01706e06b00804203a03007607304c02b02803e03901103703602d05b05a04e06706404005505201307807706919c34f22c22d1963291cc16f16d09e1e735a07d1d33403422661af0c42580dd3493432731b911a34a27d27300003002f0032352d123a09e1e71790000a52350c423500019c2d119616d09e26d23a00008104b04c04502a08207b02708507c0460fe0a511510d16e27518911210221624d10524f23523500002c02a01b04c04502723317923c23a24f2d124d10310300000500300a00903b03a00603c0390081e61eb1ec35e35e0000fe0a50a611510d33f33f00001a01700806206101506505e01301000402a08507c04608207b02721b1aa24038434d19c0fe0a511510d26621411335610221623510526600006e06b06c01207806207607304c06505e02705805402a05905203106906805b05a04e06706404003c0390080701963421ea1af25726e0dd11510d16e11326834d1ba1b90dc0da3283411f121821934d00003e03801301000407506c03a041074,
0x8b08e06e06b00803a01203e03901136412627319632917116f31231200019c36419636400000700203403001200a00900601a01700835e10331d21433f19c1961951791cc22c2110c420a2533841cc00008c00900700202f00308d08b08e01a01700803502e01603005b05304707406e03212634a2352d127316d09e1961951e73873491273843811891d324d17026431d38b19d31d00006e06b03c03900832932819d10e34900004203a03003e03901107406d03108d08b08e06e06b0080c425625817f38731b12719d32938700003407006c01200900700206e06b08d08b08e01a01700803003502e01638e22c22d2731961953291273843812c11d30c41cd09e07d35a34a00030b28809127300006206101506505e08508104b02a04c0450270fe0a538e23b11510d16e10427521611238e0000090070020152731950e619c0fe0a523538e11510d21421400006206101506505e08508104b02a04c0450271792730fe0a538e23b11510d16e10427521611227300003407006c01202f003,
0x34f22c3843812c10c42581bf0912531cd1952610b40b62c61231222ec2d50bb34f00000601a01700803002f00300900700203e03801008c08b08e03502e01605b0530472d12330d41bf16d0913841e719619525523a37f12638c13d34938126424d31638b19d38b00003b03a00601a0170080090070022d722a2c138423f18435419530b28819c28800039435435400001a01700801b01900e0fe0a538e2d711510d2553842320a60ad2d700008508104b04c02704e04603b0451cc3120fe0a538e11510d16e2751122450a82340f610223400004e04d0420a60a824f0d324c1020a800000500300a00900601a01700801b01900e07507104103f02c08207b02705705101f0811e61f31eb1d035d2322452440a824b1050d310121c24500004203007506c00500300a03b00600900700206e06b08c08b08e03a03c03900822a22e22f1f01e61eb1ec15e0961961952b632912617131031200003102e00404203a02f00303403001200900700224f35734f1f01e71ee3121952880e61f000008c,
0x9f1c01c315d1e71961951aa3711862911880dd32f17b15b0da0c531c1b83710000990a308508104b04c02705805402a04505105b05a04e0fe0a511510010d05e16e27511226807b0f60f724e24e0000a309902a05b05a04e08207b02705705101f08110221624e10510121c07b0000990a30a30001930990990000030020010900ef09419319300000300200134f2d70990900941932d700008504b04c04502a05b05a04e08207b02705705101f0811e20fe0a505e11510d2d716e27511210221624e10510121c2d70000030020010ea0951e219319c30b3820d41e200008104b04c04502a08207b06505e0270870850680fe0a51150c410d16e27511223210221610510425005e00004501b01900e03102e0041890f623224d0a637c23200008d08c08e08508104b04501b01900e03102e0040ef0990ee09523412828834f0fe0a51150c410d16e2751890f623224d37c0a634f00003401201a01700803502e04203a00a00603000900700200100508e08c08a08d01301000401601c38b23f,
0x2a04c0450272681a524f09f1c312815d1e71961950fc1270c72440f532e23910a0cb38036c0a711510d26021611207c00003007406d0310a319309903b03a00605505001106706404006906805b0c417f0a73333801a232c0dc1ba38000002d02501d04d03607406d03b03a00605905603503102e00406906805b0991930a307006c01204b07304c07606f04802a02600c1970dd1b63331a21a918333836c1ba2560c51691ef0f41680f50f31e80f500007604c07304b04702102d01d05804f02505710c0c92391971990c70c700000500300a03b0060090070021930990a308d08c08b08e07406d03103c03900804203a0301e61eb1ec15e0961a51961952b61271263333101a61a500003501603102e00404103f02c07607304b04702108507c04607206f02204c04502705805402a05505001100500300a0090060a309918438137c2440a710c11510d23926016e1081122683893711e61f31eb1f226800003a03002f0030090070021930990a307607304c02b02801304e06806604d24f,
0x18c2d138423f18c00003f03b0190a309926525d18c18c00003b00604203000900700206e06b00807506c01301001206201505f05c0040611930990a308c08b08e03a22a22e22f24b38019c19619507c0fc3292882c11712651003860da0a725937b26f16f0ab23b37d1871bd3531f01261c332b0c535300000500300a0090061930a30991e61eb1bd1bd0000991930a327319c19c0000090070020a319309906e06b00808d08b08e1961950fc32912707c00001401201301000400500300a03b0060090070021930990a308c08d08b08e03c03900807406d03104203a03022b07c2651000a737b20e20b3801e61eb1ec15e0963741961952b61261273103331a638000003a08c03002f00303102e0040090070020a319309908d08b08e05505001105804f02504103f02c07607304c24f09f1691c312815d1e736c1961950fc2b512732c0c71992440dd0f538038000003a08c03002f00300900700208d08b08e04103f02c07206b01e04b04702106f04807603102e0041930990a308507c046,
0x1e61e70c426510012322c22d30232916f14438d0aa25d38538d0000130100041930a304203a03002c02a01b07607304c06806604d06706404036b14e38338d25817f26f2fa26711b27427811a38d00003801003b01907104103f02c05b04e02e00403c00808b03a06201506906105419307403100700a0140a309905505008c08a08e06d03e03901107707505a0c637f38c13d25d27127018027936c3280da3891261ce0c51ae1b117010919d31b1ea38d2fc0b50b80ba16714b2a512328d2a31581230000a319308c08a08e2e32c612338d00006e00807304702105805402a07206b01e08407e03d07606f04808508104b3860fa26323d38d10910a24910900003007406d03109919307307606f04805805402a24d17031b19d0fa10a23d17000001a01700803e03801009903102e0041930a304704600a2d738426b0c437f38c13d36c25b0c400003403007006c01203502e0160990130100041930a300a00900622c22d3813020c436b2530c400003c0391930990a301a0170082c138538c,
0x2b51fc12731b32a32932716220f1af0f42740dd11711a1b926927832c11b0e82511682030d90f21873342160332dc2e81241570ba0bb0bc2d003300001401c03403503201a2930ba0bb0bc2e82e80000a301108b08a08e15729312129300008b08c08a08d09901111f1222dc2932dc00000102f19308c08a08d00c03302e00b0990b40b72c612212f2da0330001930990a307006c01207c2d122d22d00019308d08b08e07006c01203c03900803a01b0990a326510020a22c0fc0a907c12722d32818026f0ab2150af22c00003002f00308d06e06b01a01703c03900809906c03f08c08b08e03102e0041930a302c02a01b07607304c06706404006806604d2330d416d1e722c26d12732932732834920f18a12626f36c26727411b11a27822c00003403007006c0120a308c08d08b08e03502e01609919306e06b00822c22d3021c732912812735a1f907d1d51d334222c0000990a30060a720a20a00000600502f00303403007006c06e06b0120a309903f03b01903c03900818c2330d416d,
0x6d03108c03006f04807607304c03a05405300f02c02a01b03e03901106206101500100502f0a308d08b08a08e01301000409903503201a01c1e61eb1ec15e0961961950fc1270bd32206e1ef19d35933312824d20d37410a10c18023723c0da32a0a21ad1ae2a10b40b60b72e31241210ba2d92ac0bb12100008b08a08c1220ba2a12ad11f2a100000700a0140130100040990b50b80ba2d90ba0000082ad2c32ad00008c08d08a08e0080a31221242c316712200006e06b00808c08b08e31137512606e00000900700200600500308c0990a319308d08b08e03a03c03900819c19619538d0331e635e0d41280fc37722d37412710018032838d00002f00302e01301000409919304203007000901208b07406d03103e03906e06b01700803a06c06706404005b05a04e05406806604d05505001107304c07607807706908508104b07206f02208407e03d06106506002902a08d08a08e0a301401c03403503201a22c2d722d2330d416d1e726b19e20a0e436c36b12525820d17f1ef1ed1c1,
0x11a2250fe2280fe0002250fe0fe00000600500311a22509d22500000a01401301000402f00307001200900700209908d03e03901103b00603a08c08b08e02c02a01b1930a303007406d03106c07607304c06806604d0670640400a424e0ea1e209535338d22922b2d12651000a737b20b12109f16915d1e71ef1961950fc2b512732a3221a218010e26f12626720220d33320f11b27427811a11a00000300a03b00600900700207006c012038193074]

theorem tm_4db : ∀ v, v < 24 → (Tm 0x4db).testBit v = true → v < 3 ∨ (7 ≤ v ∧ (0x4db : Nat).testBit (v - 7) = true) := by decide
theorem rm_4db : ∀ v, v < 24 → (Rm 0x4db).testBit v = true → 3 ≤ v ∧ ¬ (7 ≤ v ∧ (0x4db : Nat).testBit (v - 7) = true) := by decide
def desc_4db : descOK 0x4db d_0x4db_d3 d_0x4db_d4r d_0x4db_d4k d_0x4db_d5 = true := by decide +kernel
def cert_4db : checkRef 12 12 4095 255 707 137 (fullMask d_0x4db_fmask d_0x4db_d3 d_0x4db_d4r d_0x4db_d4k d_0x4db_d5) (inputs4 d_0x4db_d3 d_0x4db_d4r d_0x4db_d4k d_0x4db_d5) d_0x4db_chunks = true := by
  decide +kernel

def d_0xc5b_fmask : Nat := 0x80008080b0000000000000000000000000000000000000000000000000000000000101136000000000000000000000000000000000000000000000000000000000080208c00000000000000000000000000000000000000000000000000000000000000080003fffffffffffffffffffffffffffffffffff
def d_0xc5b_d3 : List Nat := [0x7,0x182,0x882,0x60002,0x184,0x884,0x504,0x20104,0xc04,0x40404,0x2804,0x22004,0x60004]
def d_0xc5b_d4r : List Nat := [0x408018,0x410018,0x801028,0x104028,0x204028,0x208028,0x408028,0x210028,0x410028,0x810028,0x900028,0x408048,0x801208,0x84208,0x104208,0x204208,0x108208,0x208208,0x210208,0x810208,0x900208,0x409008,0x481008,0x490008,0x408030,0x410030,0x900030,0x401050,0x104050,0x408050,0x410050,0x480050,0x9210,0x81210,0x801210,0x104210,0x204210,0x108210,0x90210,0x210210,0x810210,0x900210,0x409010,0x481010,0x490010,0x480060,0x84220,0x104220,0x204220,0x108220,0x208220,0x90220,0x210220,0x900220,0x409020,0x481020,0x490020,0x81240,0x801240,0x84240,0x104240,0x204240,0x108240,0x208240,0x90240,0x210240,0x810240,0x900240,0x409040,0x481040,0x490040]
def d_0xc5b_d4k : List Nat := [0x2b,0x33,0x53,0x63,0x1d,0x2d,0x4d,0x35,0x55,0x65,0x39,0x59,0x69,0x71,0x6022,0xc00082,0x80008c,0x50000c,0x800114,0xa014,0x404014,0x500014,0xc00014,0x1424,0x800424,0x404024,0x500044,0xc00044,0x500084,0xc00084,0x406004,0x602004,0x444004,0xc04004,0x540004,0x700004,0xe00004,0x298,0x100098,0x318,0x618,0xa18,0x2218,0x20218,0x40218,0x400218,0x804018,0x88018,0x180018,0x280018,0x880018,0x328,0x628,0xa28,0x2228,0x20228,0x40228,0x400228,0x11028,0x44028,0x180028,0x348,0x2248,0x20248,0x40248,0x400248,0x5048,0x11048,0x101048,0x201048,0xc048,0x180048,0x880048,0x388,0x800188,0xa88,0x400288,0x18088,0x808088,0x110088,0xc00088,0x708,0x20308,0x11108,0x201108,0x30108,0x220108,0xe08,0x40608,0x2a08,0x22208,0x402208,0x60208,0x440208,0x5408,0x44408,0x804408,0x880408,0x7008,0x111008,0xe008,0x80c008,0x54008,0x444008,0xc04008,0xa8008,0x888008,0x1c0008,0x540008,0x380008,0xa80008,0xe00008,0x270,0x330,0x630,0xa30,0x2230,0x20230,0x40230,0x400230,0x18030,0x180030,0x350,0xa50,0x2250,0x20250,0x40250,0x400250,0x110050,0x180050,0x500050,0xc00050,0x390,0xa90,0x400290,0x18090,0x110090,0x710,0x20310,0x11110,0x201110,0xa00110,0xe10,0x40610,0x2a10,0x22210,0x402210,0x60210,0x440210,0x1c10,0x80c10,0x5410,0x804410,0x3810,0x101810,0xa810,0x88810,0x180810,0x7010,0x15010,0x111010,0xe010,0x406010,0x602010,0x1c010,0x80c010,0x54010,0x444010,0xc04010,0x38010,0xa8010,0x888010,0x1c0010,0x540010,0x380010,0xa80010,0x700010,0xe00010,0x660,0xa60,0x2260,0x20260,0x40260,0x400260,0x11060,0x101060,0x880060,0x3a0,0x720,0x20320,0xe20,0x40620,0x2a20,0x22220,0x402220,0x60220,0x440220,0x5420,0x44420,0x804420,0xc0420,0x880420,0x101820,0x88820,0x180820,0x7020,0x203020,0x111020,0xe020,0x2a020,0x222020,0x602020,0x1c020,0x80c020,0x54020,0xc04020,0x38020,0x888020,0x70020,0xe0020,0x1c0020,0x380020,0x700020,0xe00020,0x740,0x20340,0xe40,0x40640,0x2a40,0x22240,0x402240,0x60240,0x440240,0x101840,0x88840,0x180840,0x7040,0x15040,0x111040,0x301040,0xe040,0x2a040,0x222040,0x1c040,0x80c040,0x54040,0xc04040,0x38040,0xa8040,0x70040,0x150040,0x2a0040,0x1c0040,0x540040,0x380040,0x700040,0xe00040]
def d_0xc5b_d5 : List Nat := [0x916,0x926,0x946,0x4906,0x214a,0x4090a,0x40090a,0x820812,0x211c,0x241c,0x2081c,0x4081c,0x212c,0x242c,0x2042c,0x2082c,0x4cc,0x94c,0x214c,0x4014c,0x244c,0x2044c,0x40044c,0x2084c,0x4084c,0x248c,0x2048c,0x2408c,0x490c,0x4090c,0x40090c,0x4210c,0x10210c,0x10810c,0x10240c,0x12040c,0x42040c,0x2480c,0x42080c,0x82080c,0x4b4,0x200b4,0x400b4,0x40134,0x100134,0x20834,0x40834,0x120034,0x4d4,0x400d4,0x954,0x40154,0x100454,0x400454,0x4854,0x20854,0x40854,0x2494,0x20494,0x42094,0x40914,0x42114,0x120414,0x420414,0x24814,0x420814,0x820814,0x240814,0x4e4,0x964,0x40164,0x400164,0x100464,0x400464,0x20864,0x24a4,0x204a4,0x420a4,0x240a4,0x40924,0x400924,0x42124,0x102124,0x102424,0x120424,0x420424,0x24824,0x420824,0x820824,0x24c4,0x204c4,0x2004c4,0x210c4,0x420c4,0x40944,0x400944,0x42144,0x120444,0x420444,0x24844,0x420844,0x4b8,0x200b8,0x938,0x4d8,0x2498,0x20498,0x21098,0x42098,0x24098,0x40918,0x400918,0x42118,0x102118,0x12418,0x102418,0x108418,0x420418,0x24818,0x410818,0x420818,0x820818,0x240818,0x840818,0x4e8,0x968,0x40868,0x24a8,0x204a8,0x420a8,0x40928,0x400928,0x42128,0x82128,0x102128,0x210428,0x120428,0x420428,0x24828,0x420828,0x820828,0x842028,0x24c8,0x204c8,0x420c8,0x4948,0x40948,0x400948,0x42148,0x82148,0x102148,0x48148,0x12448,0x102448,0x410448,0x120448,0x420448,0x24848,0x420848,0x820848,0x4f0,0x200f0,0x970,0x24b0,0x204b0,0x210b0,0x420b0,0x240b0,0x2400b0,0x40930,0x400930,0x42130,0x102130,0x24830,0x410830,0x420830,0x820830,0x840830,0x24d0,0x204d0,0x2004d0,0x410d0,0x420d0,0x2400d0,0x40950,0x400950,0x102150,0x108450,0x410850,0x840850,0x24e0,0x204e0,0x420e0,0x820e0,0x240e0,0x2400e0,0x40960,0x400960,0x102160,0x104160,0x420460]
def d_0xc5b_chunks : List Nat := [
0x2e00408b08a08e07406d03103503201a07107001c0c20ac0ad2510fc21b21c1140bb00001301000408d08a08e2422500ff0c200007506c03a05b05a04e18a1a22c21a200007506c03a1de1f015900002f00303003102e00400618016b1732b616809a1d300007807706906805b1d41c51d31d400007e00d08202708607b05105805402a0bb0c20c31590c300006906805b0c516316300008607b0510f20e92ba00006705c0382ae2ba16616600008607b0510d82c12c100000900700300200106e06b00817a17b09014113f26617a00005804105b05a04e07607304c1f01f20f51f00000030961672c300000311d0910f000007e07b00d06505e02705805402a0e90f01e40e900000209011b11b00005b05a04e0c516116100006f04807607304c05805402a0e60e71c51c500006f04807607304c05805402a0da0db1962c200007e07b00d06505e02705805402a0d10d61962c100006f04807607304c05805402a0c50c61590c500006f04807607304c02a0e60e71ae2c000008908a0a20a2,
0xcc0b81971250b41ca2050a80aa0ab2550fc0ff2152030ad11421e24511320300008d08b08a08c0130310342c82c922d0fd0fa2042050ad20500006d03c01a07507103f22c22f22d11622d00006105d00c07202207604806f02402301c06905b06805601b06308b08a08c00405206d07706a04f1820d90da0ca1971a41270cb1380b32132c82c910f0fa22722b22c11222b0000070140a70ac0c22c900002f04203c03900810f0a90ae25510f00003103501a07406e03207120521c21d10f10f00008b08d08a08e0130310340fc0ff2042050ad2c800000500a03b03c03908b08d08a08e01101a01706e06b00807107001c0a80aa0ab2550fc0ff20321321511421300003c03900800a00600903102e00408307d0320302c52af1841692aa28316b2c70000091a90a02c600000600503002f00303102e00417f1802aa2c500001401200900700201301000414f1412762c400003403007006c01207406d0311b71b82801f200000905b05304706e06b00806c1a91c22b01c516d17b000014034,
0x9f2bb1b40b900008407f03e0b928407f00001400903403007006c01207406e03215014f1201c01db1dc1342950b100003e03801301000403b03a0062ad2a91851c000007406d03102e06c00200106e06b00800600500301201301000428027716d13f2b028a17f1342a90b600003b03a08603e03801007403102e03403007001400901206c00200105b04705300f03904904401106e06b00807e00600500305f05c06100c08707a05d07202207604806f05805402a04b06807306402d06504103f02c06308b08a08c00406d03c08807906a04208307d03214e1521221612c40b91d42c71db1ab2ad2802772831871881861201ad13f1c21c02af27c28a0b117f2032ab18218322b0d90da0ca1e41251270cd0b416e0b615c0b32132c82c910f0fa22722c22f1130ae2390b900006806604d06f04807304c07606101b03703602a07208202304b06402d02c02400500a03b03c03908b08d08a08e06e06b00801103407107001c08307d03203502e01608807906a1f10f40f50ce13b1e31ed139,
0x8821d21e20110c22700000500a03b03908b08c08a08e03206e06b00806706003c0340780770690550500110a80aa0ab2550fc0fe20121523a0ad11921711900000701401301000408c08a08d0a70ac2422300fd22c00008b08a08e00400800122f22c0fc23b23c0a623c00002f04203c03900822c0a90ae21422c00007406e08307d08007108807906a03503201a03102e00408c08a08e21d21e11711325a2310fe22c00008b08c08a08d03c03906e06b00804203102e00408307d03208807906a0fb0fd23f2142150ae23121e11322f00000102f03102e0040a60a923123f00000500a03b03c03900808b08a08d0a80aa0ab2462140fb1e600001b01502402301c07206f0221e21e60f31e200008b08c08a08d03203c0420fb0fd2012020ae20200000406d05207706a04f23b24023f11224000005b0530471c21c52c700003c0390080a02bb20300006d03107406e03200a00900629329514d28300004203a03403001203e0380101dd1db2b728400003b03a03c03900800a0090061d81d9,
0x2000fd22724e10c24f1bf0dc0e61f11c416610c00002f04203c0390080a90ae24622700008b08a08d01303415a0fb2272000ad20000008607b05601805705101f0810800240f20eb0ed1ea0f200006c08808607b0511751790f220400005400f05b05304704804500d06c1df1e10ce0e81750e800003b03a00608b08a08d01303422f14e0b815a0fb2272000ad22f00008d08c08a08e00102f03102e0040fd0fe2470a60a92510b800003e03801000300200126322f13f22f00005400f05b05304707606f0481df1e10f40ce00000700a01401301000408c08a08e0a70aa0ac2502300fe13b00008c08a08e00102f03102e00422f15a0fe2470a60a925122f00003c03906e06b00804207707505a0590520312462470ae11825824700003c03906e06b00804207507103f03503201a23f2462470ae11623715a00002402301c01b01507206f02215a1580c415800003c03906e06b00807506c03a2bb2bc1de0ca00003102e00403c03900803b03a0062c52aa2af1850cd00007406e08307d032,
0x770691780ce28a1990d319e0d82c11a62c100006305e0560510180780770690d30d21a60d300007506c03a00303c03900818a11d2a019900007001207506c03a03e03801019d18818a29d19d00003e03801007101c07807006206305e01819d29d1981990d319d00007103f07707505a05605101819d1a30d219d00007806907706c08607b0560510180880800711f51780e91750d80d219e17800006305e0180880800710e90ec1ec0e900007406e08307d03208007108808707806305e01807001207506c03a06705c03e03801006101506606203407206f02203502e01602402301c26f27019e1a70d318818a29f29d1c41c80e529e1c61a700008b08d08c08e07408307d08007108706305e01803503201a07001207503a06e06b00806c08807807706910010326f27019e1a70d326d18818a15810c2bc1751792042ba1f510c00003b00604203a03403001208c08a08d07406e08808307d03208507c04607606f04806806604d0620610150e82040f209e0a01b516812a22f1dd2841b7,
0x4203e03901108d08a08e2c12a12a61c707e11d17f2a50d11f31f50e91dc2b709e1ab0d620a12028b14e15a0a90ad0ae2272570ff20a00008b08d08a08e0311c815a0fb0ff20c15a00008e08b08a08c0310fe0fa20c1c800007406d03102e00408307d03208807906a2362312391130d500003e03801301000403a00608b08d08a08e03129d29a12212a20a23f15a0d70fb0ff20c20a00002301c08108002403e03801301003a00607406d03102e00408307d03208807906a19719b29d29a12212a20a23f0d72362312391130d600004203c03900808b08a08d0ae2272140fb0d700008e08b08a08c03102f0420390fe0fa20c0a90ae20a20a00006e06b0080ce28a0d100006f02207202a02600c03703602d07306e0290d90c71811ce2a52a500002a02600c07e07b04804502201f00d08508104b1a51810d10d00cf1a107e00004c04506505e08207b0270870850680d50d60d71a51a500003001203602306606203406405e01f1b71c71c80e11c700006e06b00808808007108607b051078,
0x450271b91d01d10e21d000006c03b00604203a03006e06b00809e1751b51b90a00d82bc19800008e08b08a08c07406e08307d03200408807906a0fe0fa21d21e20711320700008307d08b08d08a08e07406e03200408807906a2242390fb0ff21d2071130d800003b03a00619b0f209e2c11b50a01f30001780d119b00006e06b00802d02402c02a01b02201f00d1a507e2a10d319a1950cf19900008c08b08e1a710120a0f209e15a07e09715a00006c06e06b00801401200905505000607406d03103e03901104203a03015a19d17519912c28a1da0a028d12a16129328b1dd15a00006b00807406e0320050030060810800242a12a62a511d17f1c70d62920d72c10a012a1c815a0d519b15a00006e06b03c03900807506c03a28a2891de2c100007406d03107001207506c03a03e03801015a2931dc1de2b715a00002f0a90d70d700003b03a00605905203114e1612922920000302841ab0d600006b00807406e03200500307505a07807706907006c03801003001203b03a00602f034,
0x1904a0450181b51be1bc0dd1b500007406e07001207506c03a08c08b08e08307d08808007103201a03501603b01903f03102e00403e03801000600500300200103c03900810c15a1991d02a618818a1f310127019e26d29e1581bc13129b26317f13f26519900002f00200100303102e00408c08a08e04203003b03a00603c0390080d80e21980a90ae1f313f11d2862330fe1b90f209e1dd1b50a02551f300003c0390081781f00e82551b900003a19b1f30f212e09e1f300003b03a00600500314e1471f30e200008307d08808007103201a03502e01603f03e03801000300200127019e26d29e1581312631f313f0d800006c03b00606d03104203a03006b00800300200108808008b08d08a08e03501a07406e03203c07507103f0d80f209e1751b512e2930a01f31dd2bc13f20719822419e0fb0ff23721d20f11619800006b00800300200108b08a08d03501a07406e08307d0320880800711780e819b2bc13f2070d822419e0fb23721d21e1170d800003a03004103704e04d04204c,
0x8c08e00200100600500305601808607b05108007c0190f200d0e91030d113f14709418f09a0e31d40de0e41bd00d00006401f06301806505e02702d02c0240e10df0e31ca0e300003102e01301000429b29a1c718f00008d08c08e03102e01301000407e09709e09900d10329b29a1c709900001500f02302101407206f02218f1910d919100008d08c08b08e07406d03b03a00500300606e06b00807006c01301003102e00401210210117826c14e14700d09e12a0a02bc0ca1dc1d02b529b12c0af07e0970af00001401200903a03901103e03801004b04702106f04807607304c02a02600c18616c2672630b01920da0db1810af00007206f02202d02501d02a02600c0730af0d91431810b00b000006e06b0080f20e92bc0ce00d0000780770690e91f50e900006e06b0080cf1950f21780e82bc17800006c00906e06b0081751712bc19500002d02402c02a01b02201f00d1a50d319a1950cf0cf00000900600f00e04704600a04804500d18418b18c0d00d000003a00604e04603f03b,
0x1dd1ef0ef1ef00006c0cf16d19d00d00008808707808607b0510e31d41d50e40e100006c0120780700621b81c90e31c900001401208d08c08e00906c06e06b0080060030020011990d00af0e10cf17818600d10309e17117518f28a09a12a13f09409400000908c08b08d07406d03103b03a00600500319109900d09e1710e110026c14e1472c10e100000607406d03100306e06b07007506c03a03e01003403001205505001103502e01607202205405300f05d00c06705c03806206101507606f04808507c04608608b08a08c00808307d03207a18f1b509a12a0ca26c11d28a2c11dc1de16112229d1b712c28d1c629e0e10d919018229f1d41c40e61bf0c90df2262360fa20821e1080e100002e00407406d05905203107706a04f23123623511223600008d08c08a08e07406e0320590770ff0fe24e22611022600002f04203c03900808d08a08e0a90ae2272550ff0df00004b04702102d02c02407607304c19219a0db0e100001b01900e02402301c07206f0221bb1c60e51c600008d,
0x1ef1912841711dc23c1e219100003c0390080f20e91f00ce2bb1910000ef0f20e90d11ef00000909e1710ef00007e09709700008e01400906c06d03104203001203e03801003b00603a08b08a08c07406e08307d03503201a0880800711ef26f1010ef17809e1da0a012a1991ad0ce2931dd09915812029d1a21851220d72360fa21d21e21c11717800005505201303e03901129028b16109900003e03801007406d03107506c03a2842b72931de19900006e06b07503a06c03c03900828a1de1ad2bb09e00000200100500303c03900803b03a00603102e00413f14711d2862a00d618529b09a17800000200100500303c03900803b03a0060f20e90ce0d11f013f14711d2bb0df2072a01a21852360ef00001401200903801000606d03100308e08b08a08c07406e08307d07906a08707808808007105f05c00403503201a06804d06606203403e03901103a03004204103704c0450270d018618f09a29d12a1a226c10111d1220d72360fe0fa1c821d21e11311a11725221c1f11e815828b,
0xc80c71ce17600000600500307406e08d08a08e08807708307d05505201308007c01907107001c03503201a17f0e11b70d61c82962381ec11a0ff11111023924a18e11423711100003102e00403503201a00107507103f03c03900825125a0a611623311a00008b08a08c07406e08307d03207906a08808707805f05c0040941b70fa21d21e11311a2521b700007406e03200105f05c0040780700622381b70a60c22521151b700003c03900807707505a08b08a08d0590520312332081180fb24b1b700008d08c08a08e02e05905207406d03107706a04f0ff0fe22024b24c11209400002f04203c03900808c08a08e0a90ae2332550fe0e100000200100500303403001308d08c08e03102e00400a00903b03a00607406e03203e03801001213f1472861db0d628428510319d29b18418526f29d1201ef0000090130100041690d029a23c00007508b08d08c08e06e03207406d03103b03a00500300601301000400907006c0120941c90e11ba00d09717810010326f0d026c14e14712a2b5,
0x62c72961d01a711d12009b29d18529600003602306606203406405e01f1e71e80ee1e700002e00400500303b03a00600106e06b00808807907706a04f08307d03205905203108b08a08d29b17f1850e10942960a625611311221e24b0fb29600004203401203007506c01301003100400500303b03a00600100708c08908e0080a203502e01607406e08307d0320880800711ef1dd1db1ab1ba28529b2c715817f1850e10942960a608f0a30a41f90f81f720726426f27019e20700003102e00408b08a08d2432110fb29600006e06b00806c03a28a0e92c11751ad12e2c72902900000f20e90e900001401200918623c23c0001a729029000000906e06b07007506c03b00603a03801001205505207807706903102e00408307d08808007103503201a04103f02c02b02801302f03404203c00803e03901108d08a08e1a928a2c11dc1de14e16112229d1202901f511129b0d62961ec29415c28f1760a90ad0ae2552480ff29000005808508104b07307203703602d1c82360d52c21761a1,
0xee1e91ea0f10ee00006405e01f07206f0220690610540ee0f31e50ee00006e06b00827a2c70bf00005705106405e01f0bf0c01630c000008504608007c01904a0450181571560bc15600008d08c08b08e10310125d0ea00006e06b00807006c0121c02b01880970000e407e09709607e00006e03207001201301000407506c03a0e400600500307406d03102e08107901d08507c04605705101f26f0cf18a18819d29a1ba1d017f28025d0ec0c31441570bf0c525d00003b03a00600500303c03900814e1472650ec00004a04506305e01806906805b0ea0ec1f41f400005601805701f08607b0510810800240e31d40de0e00e41cb0e40001a90f20e90ce0ce0000140120090130100041a91da2b51a900001301000403403007006c0122962b51e71db1dc2831e70000e91e72831e700008d08c08e00200100503102e01300407506c07406e03200301203e03801003b03a00610329013f1472862070f20e91f01e72852961ba00d26f11d12009b29d18529600000301203e03801003b03a,
0x7901d07206f02207506c0e403e03901103a1440c413e1ba16427b12213e00007206e06b00807406d03104b04702108507c0460490440110b527a2801c115727c13e00007506c0e403e03903b03a00605905203107607304c04904401104103f02c05304703503201a08b08a08c05b1ba27b14e16127f1d413e1640c627c15c1c22132812c92c810f0df0fa2362c216f16400008708506405c03806806604d06f04807607304c01b02a03703606505f02807202d02c02400500a03b08d08b08a08e03e03901106e06b00803407806207107001c03502e01606706003c07706a04f02305705001e16422b0b42ae1f10f40f51e31391ed27e0cc1ca1972050a80aa0ab2550ff0fc2482150ad11511424523a11210921816400005f05c00406100c08707a05d03d03800b08407d03c05805402a0e40ee07607304c05b0530470850490440111e52ab1821832ac2b41af1e40a10f51c213e27c13e00006806604d06906105407606f0481f11e50f41e500002d02c08108002408207b0270f20e91f4,
0x1105804f02506806604d03605f05c00402206105d00c02402301c07606f04805b04b05607202c02a01b02d07306e0292c309d09f2c51db1dd1ab1c018826f11d0f00b128a13e1640b327a0bf27d0c51450b713d1c11f11ee2ab0f30cc1821970da1261250cb0b51e316e2b31c100004807607304c02a04b04702107206f0220f40f52c01ae1c10e51c100005b06f04807607304c05805402a13d0f40f51e413d00007506c0ee0e403e03907808808007103b03a00606604d03605f05c00406100c08707a05d02402301c07604808407d03c08504904401106804b06307206f02201b1ba07f27b1d51cd14e24527f1f11ee2ab0f30cc1821831970da2b42051b027c1271250b30c41380b300000500a03b03c08d08b08a08e03e03901106e06b00803407107001c03502e01608307d03208807906a0a80aa0ab2550ff0fc2482150ad11424521e11324500006f04807607304c02c02a01b03703602d07202402301c0f40f51e31ed2050cc19727f0000e403a03e03901116c12227b164000081,
0x7202207606f04808407d03c02402301c05b0880800710561821830d90da2b41971261ec0cb13e00007807706905f05c00406105d00c07604803d03800b04b05407206f0221f52ab1820d90da2ac12513a0c413a00003102e00401229b18f25d1d01201b325d00006e06b00828a2c30ea2c300000200100600503002f00303102e00413f14714811d26111d00006e06b00804203a03403001203e03901128a0ea15215027b0b300001301001400907006c0ee03102e00404203a02f00303403001203e0390111a92b51da1dc1db2b61d01c115214815027b1a900001208c08b08e07406e0320e40ee00200100600500303102e00429513410126f00d0ca2c71b313f1472611c100003e03905505001127b27d1611b300003002f0030e403102e0041b316729b1670000130100040340300120ee2c52b51db1a900003102e0040e40ee13d29b2c31c109d09f0a01a92c300002f0030300ee0e403102e0041b31ab09d09f2aa13d00003404203a0300e407006c0120740320030ee06b008055050,
0x3403001209b13e13a13f1472772761ab28613425d2aa2a918725d00008d08c08b08e00410310125c25d00007503a06c0ee0e406e06b00808c08b08e27a1ba00d1ad09e2b026610113a00004203002f00303c03906e06b00807506c03a0e415214827927a1ba13e00002f0060050030e404203a03401203e0390110300ee03102e00408d08c08e18017f16709d09f1a92c611d13e1521502c127b1351d02aa29b1031a90000750e408d08c08e06d03107006c03b03a00607406e0320ee01205505001107c04606705c03808808707808407d03c05b08508104b05705202001c01505601b01900e02407206f0222c31dc1de1ad0bf25d10313d1c028018814e26f2c112016427d0c515713a13e2ae1f62b41811261a12b20d91940cb21315413c0c413e00002f03404203e01103c03900808b08a08e2132c921e0a90ad0ae2162550fc21300008b08a08c07406e03501a08307d0320880800712360fa21d21c21e11721e00006f04807607304c02a02600c0da0db18118100006100c08707a05d,
0x2761ab1d01582861342c90bb1030ea2a21870ea00003c03907503a0ee06e06b00807006c0120550500110300e40780770692af1591de1362b018819d00d2b116b1a614a0bb24a2c70bb00000a0aa2c92c900008b08c08a08d07406e03503201a07707107001c05201305505001100522e0fa0fd13c21d21c10b11424a2490a824a00002f03404203e0390110a90ad0ae24813c00002f04203c03900822e0a90ae23322e00008d08b08a08e07406e03503201a07001c07507103f03e03801003c03900800122e0ff0fc21d21c1141162442330a622e00000100703208a08e08c08908d0080a21f62c90bb0a608f2c30a30a413c22e1f70ff0f71f80bb00008b08c08a08d07406e03503201a03c03900807507103f0fa0fd21d21c24611613c00000500a03b03c03900808c08a08d0a80aa0ab2462330fd1f600004203c03900808c08a08d0ae2272330fd2c300006706003c03503201a06105d00c01b01900e03302e00b27126d14a18d26214a0000020010060050030e40ee03102e013010004,
0x6c0ee28a2660cf17514000008c08b08e05804f02503703602d05705101f1011400900c811b1a517e19f0d40c800008107901d0c30c01440c800003403001301007403207001206c0ee06e06b00805505001104d04b03607206f02205805402a07304103f02c07a07900103102e00407e18717329a2951dc1752a12c72a32c21a00d91960c81cc1550b20c315614028614000000600300200103102e00411e13f2860b20000810800240c30c015b15b0000ee03f03b01901301000405505001103a0e408107901d2c11610b215815528527d12e0c30c014415500005101805603a0e40bd0b212e0b20000060ec11e2b100004207506e06b03a07006c03e03c0390080120060550500110ee0300e40b32af1dd1591de28a2b013618819d27b26517b15813411e2c92b10b624a16b17b00008d08c08e03e03901103403006e06b00801206c0e40ee1032a219d1872660b31201ad1b30bf0b300000200100600502f0030130100e403102e0040ee08d08c08e03e03901103403001213f147148277,
0x5203107720121d21a10b10b00001300403e03801003a0ee07406e08d08c08a08e03503201a03907507103f2762631362100e121123e20121d0fd0fe25a23d11621000008e08b08a08d03503201a03906b07507103f0fc0fb25a23d23e11623e00000700a01401301000408b08a08d0a70aa0ac2422100fb21000007406e03503201a07120121d21c10a0bc00000100503102e00408b08a08e0a60a82512110fc21100004203a03403001208d08c08e0ee0e419f1891871290c009609d04a1031d30b912900003e03801003c0390080140120090e429d2a01b604a00008d08c08e0ee0e41031d31d300006c06a00217a17c0c000007506c03a0e41ba1d01b512912900005804f02503703602d05705101f1a507e17e19f0d419f00004203007406d08d08b08e03a03102e00403c0390080060050ee0030e41891730ec28010212e2b62651d609f12912900008508104b04a0450180c30c015b1600bc15b00000200100600500303102e0040300ee14013f14709028607e17329500006e06b008,
0x17c0000060e416809a16800001301003102e0042032b52b61c71b100001400901203a0ee03c03900803e0380100030020011da1341ff2af13626526313f1ff00004203a0300ee0140120090e41dd2842031b620300007506c07406d08d08b08e03a03102e03c0390080340300ee00300200101300403e0380100120e41ba1d01b528009f10212e2b62651db13f2b526312c0980000030010e406c06a0021b109509817a17c17a00003207006a00207506c03a08d08b08e07406d03106e06b0080340300ee0140120090e401301000409c12926f0cf18a18817517c0ec09609d1ff1ba1d01b528009f1022bf2bc1db1b62b51ff00008e06c00a0090060e401200300200103c03900803a0ee05007806900701400408b08c08a08d05505201301103e03801002f07707505a07406d03104a10316d0b90ca1b61b42c72842b51e213421013f2651b31611362681a611910b0a70ac2420fb0fd2191ff2320a911821b1ff00008e08b08a08d0040010e110b0fc0fb23e23b0a610b00007406e032059,
0x1021ad13d28213d00002f0030340120ee00a00900608e0e408c08b08d03c03900802e04203a03015214815013511c1b41b513e10212d1002a019c07e29818911c00005804f02504103f02c05605101811b1a517e19c0d219c00001401200907506c03102e00405505001103a0e40ee03c03900804f05605101804103f02c09f13313e27b1b60ce1ba1d00bf2b627d1ac2af2ad09011b11c1a50d219c11c00004203a03007e0cd1892ad00008d08b08e0300e403102e00410212d2b613300003c00803e0390110140120090e427927b1b627b00004203002f00306e06b03c03900807506c03a17a09c1d91521482662650cf18a1d900006b00807406e03200200100500304203401203e0380100300e403b03a0060ee03102e00408d08b08e17c26626f13313f14719f1290901891870960981ff04a2ad16b1681d91b12771021d900007507001206c06a00208b08d08c08e0e401301000403a0ee03c0390080cf18a18817c0ec09609d09804a1ff16809f1b11021032c61f22af2a91360ea265,
0xff21a0a80ab22222200007006c0120ee1b12031dc2830ce0000ee0140120090e40a01b60ce0a000003c03900804203007506c03a0ee2af1dd1de28313d00000a0090e403b03a00603c0390081b41b509a1681852a016800008c08b08e00a0090060e403c0390081d910111b09507e09609c09d11c13d19c1b41b51682a019c0000ee0e409f19c19c00005804f02d02501d05705101f11b1a517e17d0d411b00008d08b08e03c03907503a06e06b00807006c0130100040120e40ee07e19c1022c62af1ac1de2b018817b2a925d1aa19c0000060e411e1f20ea17b13a17b00003102e01300401400907006c01203c03906e06b00803a0ee08c08b08d03e03801000300200119c2b61c71d02b51da1dc1342af2b013619d10027b27813f19c00003404203a03001301000403c0390080140120090ee0e41db1dd2b52af1b60a019c00004203007506c03b00603102e0ee06e06b00800403a0e419c07e18918a18509a09f09b2aa0a02b013d20329716c13d00008d08b08e06c0e40ee07406e032,
0xee1031ac24c0c81731b62832a117524c00000400603a0030020340300ee03e0380100120e406e03208b08a08d02e07406d03100103b03c03900829b11e28012e2c113f0b21db28712c1582c90e120f0c221d0fb22024c0a60ab23324c00007c01908307d03207906a08808007103502e01608b08a08d0c218e2391131172202120fb0c200008b08c08a08e07406e03503201a03c07507103f0fa0fe21d21c20f11620f00008d03c0390140090340300120060e406b07506c03a0ee07706907406e03208c08a08e00800100501305f05c0040780700620ce1032a004a1b609b18718817212011e17b1ef2c928a1de0990e11f511c1d921d0c20fe2080a60a820b2521151d900003503201a07001c07507103f03c0390080010052371141162330a60a80c20c200008d08b08a08c07406e03503201a07507103f03c0390080380010fb0fa2382371162332210a61d900001b01900e02402301c07206f02218d1970d911c00007406e03208c07708d08a08e05905203100503b03921d20e0fe110,
0x5001104904301005b2bd2b813213200016709d0a019c00019c26609517a11b17a0000ee0e409c24c26607e09627009d1681d909f0a026600000300200106e06b0080900c013f0cf2662660000e400300200107406e03106c0340300120ee01301000403501a08007c01b01900e08307d03203302e00b02a02600c07604c07306d02808508104b03703602d07207e09609d16809f0a027513d0ec14029513f26f2612861751db28515826d18e18d2702621490c62911601ed0ba27000004203007506c03a07406e03218918a26f27500003b00200100600500303102e00403404203003e0380100ee01208b03a0e408d08c08e03c11b07e09609d16809f0a01d924c18918512209b2c113f1472861db1dd2870b112018f10016c10327524c00004203a03002f0030ee1521482c11d900007503a03102e0340300130100040140120090e406b00806c0ee08c08b08d07406e03213d1d91ba1d024c2b61731db2b51b62bc2821751002a624c00008d08c08e03a0300140120090e406e06b00806c,
0xab2250000e41f21a91670000ee0e41c71d00d60d60000060050030e41b21671b20000340420300ee01001203e03903b00603a05505001107807706905f05c00406100c08707a05d03d03800b05300f05805402a08407d03c02b02801308808007104103f02c01a0170082c51db1dd2a912028b16114e12228d0d11f52ab1821832ac1df1e42b428f1ec15c2881e400000600503002f0030ee03102e0041d61d71702aa17000001400a00900500300808c08b08d00603e03904203007503a0ee03100405505001105804f02504d03607306d02807204103f02c04b04702107606f04807006c0120e403201a03502e01608808007108407d03c08507c0461d81da19c1b41b21b52791e609d12d10012a28b1dd1591de2aa28d0c514515f2910ba1eb1e00f420d19d1b81c62a42b919e2c02a81bf1d800007406e03205b02f03404203e03901108b08a08d1812a61261c920d0a90ad0ae13c2160fb20d00008b08c08a08e06d05905203102e00407706a04f2360fa0fe20d25825111220d000055,
0x19d2931671991201811de1ad28b0992a62a51611df1e120a1a128c0a80ab2a81252461bf0fb0ff10e0e621d20923910d10925321811212500003b07001207503a06c00a00900603c0390ee0e408d07406e06b00808b08c08a08e0321d92c128a16114e1221dc1de1751811e71b41b52bb09e1032a627a1c70d629225720c1672250fa0fe20e1e700000700a03102e0040a70aa1c823116700008b08d08a08e03203100a0fb0ff20e20c0aa20c00002f03404203e03901108d08a08e0a90ad0ae13c2570ff25700008c08b03a03102e00401206c0e40ee02f03404203e03901108d08a08e16710012e29b18f0ce1c70d61201ad2c92921e70a90ad0ae13c2570ff1e700007406e03208c07708d08a08e0590520311e720e21d0fe1100ff11521a1e700008d08b08a08c07406e0320e408505b0490440110fb0fa2382251150d51e723612817728c1e700000503b03e03901103807807006208807906a06706003c08307d03208707a05d0a80ab24822111511323a23918311500003c03b20a225,
0x90060e404203403001203e03901103a0ee1e41e71da19c1b41b50d11521501d828b1741e700004203a0300ee07006c06b00808c08b08d0060120e407406e03210e1dd0d60d11b827a10012a12c2a60990e80d100008d08c08e07406e03206c0ee03e01103c0080120e408107901d04003901e04b04702103703602d07607304c28410319d2a61ad0d112528b2791201e613b17814428e1e01ed0f50d100003a05505001103e03801001216112228d29d12012500003c03906e06b00803b03a00607406d03106c0e40ee10e12527927a14e2931991ad10e00008c08b08d0060e407406d03107506c0ee03a10012a19d2931991de2571251a21221e61c823612500007001206b00808c08b08d0060e406e03207406d03106c0ee1b81c727a10012a2a629317510e00008c00603801006d03101207503a06c0e40ee03e05400f05b05304708104904400503b08404b03c03900808504608b08d08a08e07c07606f04807406e01108307d03200e02303302e00b05705001e07706a04f10012a29d,
0x21d0000060ee0e409f1a81b50b91a80000140090340300120ee0130100040f42c51861db2a91e700008807906a1e70c314609109209200006c06a00211d1420911e700000900700207406e03207006c0130100040340300120ee15b11d0911411e70f426f18819b2c52a91db0f400001400a00907006c06e06b0080060120e407406d03104203a0300ee17519b28a1da19c1b41b52711b827a12a12c2930991dd19b00006e06b00808d08c08e0060e40ee00d19d27a10312a19927100003401401203900a00904207506c0310040550500110060300e403a0ee05804f02506706003c04d03607306d02806100c08707a05d07202d02c04b04702107606f04808d08c08e03302e00b03e03801001b01900e02402301c03503201a1521501d91da19c28b1b41b51dd1591de13e2aa28d12a12d1740c516314527115f2911821830ba1e91e00f42b913210329c19d29d1bb0b01972a40f400007006c0120e403502e01608d08c08e08307d03208507c0461b81c62b91032c02a71bf2b900001400a,
0x6c03a08d08c08e06e06b0080130100040140120090e41ba1b519c18f1032bc2b51b619c00001401207506c03a0090e408d08c08e0ee1861921e71ba1b518f1691031951e700000a0090060e406e06b0081b11b400d0af27a1e70000e41c900d00d0000e403b03a00603c03900812a14e27928000004b0470211810b019219200008d08c08e18f1b11031b100001400906e06b00803b00607001207506c07406d03105b05304b04702103a07206f02206105d00c03e0380100ee08d08c08e0f41e71861711d92c128a19b14e1dc1de18126c13b1931921220d91822801c71d029d19910319900007506c03a0e407406d0310c91ba1b512e28028000008d08c08e0c918f1b11030c900000a0090060ee06e06b08d08c08e03e01006705c0380120e406206101503502e01607606f04808507c04608600503b03c0390081b40ef0ca0df27a10329d29f1c612c1d41c429e0990e62261bf0c921d0a80ab2550c900008008b08a08c07406e03503201a01307107001c1912361240fa21d21c20b114,
0x2bc0f300007006c0ee00a00900608e06b00803e0100120e408107901d08808008407d03c08507c04604807304c07605605001702a06206101504b04702102b02801306705c03807206f02202d02c02407807706901b05705202008b08a08d07406e03503201a0711e726f27518817513b19c1b100d1b427a2801022bc0e82b729d1a71c71c612c1442a40c419e2a81bf1c50e60e70dc2be1301c41e026929f0f319a1a613826b1610d70bc0fb24e22424d10a0c400003e03801003a0ee03208b08a08e2272b72841361e62020d70b820123f0fc2472b70000120e407406e03503201a04203003a0ee07507103f03c0390081c71c612c22719525424e24d1dd1361161e62460b823f22700002f03404208b08c08a08d05505001106e06b00803e03801007706a04f0a90ad0ae0d72271610fb0fd21721523211222700007406e03503201a07001c07507103f03c03900800100503e03801008c08a08e19524e24d1141162460a60a823f2540fe25400008b08c08a08d0320fb0fd201195000075,
0x320d70d50fe0fd2412410000140090120ee06c0e408508104b08e08c08a08d0321da1720ca1c916d1810b01a113c0d70d50fe0fd24113c00000701401301008e08c08a08d03102e0040a70ac2300fe0fd25113c13c0000090ee1711920ca00d19200003102e00408d08c08e1d01b529b2b61030c400001400907006c0340300120ee03102e00408d08c08e0c41da1dc1e21db1721341c11d01b518f2b61031c100008d08c08e0090e406e06b0081c119200d0f319d1031692bc1c100007403208d08c08e06e06b0080090060e400a26f27500d0f319d1032bc1c11b42c72170aa22c1c100002f03404208b08c08a08d06e06b00803e03801005505001107706a04f25b0a90ad0ae13c0fb2020fd21516123221711221700007406e03503201a07001c07507103f03e03901100519520125b25a1b91141162402480a825b00008b08c08a08e0320fc0fe20120100007406e03503201a07001c07507103f03e03801000125b25a1141162441b90a61b90000140090120e40ee06e06b0081b61aa,
0x8104b08307d03208007c01903502e01602301c02d02c02403e03801007306e02905804f0250550520131810b02a61a11c92a71bd29e19719a29d26e1a214526a07c00007503a06c0ee03501608808007108407d03c08c08a08e02e00407406d05905203107706a04f18a17500d19d0ca1c60e829e19e2721060fe2512592581120fe00003102e00408307d03207923f23123723910610600003102e00408d08b08a08e13c2500d72410a500d0e80b823f2312370fb0fc2470b800003c03906e06b00807906a07503f08307d03503201a08808007121421511311623923719e23700007406e08307d03208807906a24e24f11324f00008508104b08e08a03102e0040010070a208b08c08908d03c03906e06b00804208807906a08307d0321810b01a10d50fe0fd2510a608f0a30a41f80f60f71fc1fd0a51051fe0a50000ee06c0e408508104b0ca16d1810b02411a124100000701401301008b08c08a08e03102e00403e0390110420a70ac2500fc0fe23f2312160ae25000008e08c08a08d,
0x120e408c08b08d17f1801b217009215b11d0911411a81991da2c51351db1dd0d62a918818618126f1200fd1b529b16a1001a918100001203b03a00900606c0e40ee00700a01402e00408b08c08a08d05905207406d03103e03801007707505a29f16a10016428427b1a91b325716114e1b40bf1ad07a2390a70aa0ac2310fa0fd21a21b2441180fd00008307d07406e03200503b08807906a03c03900803808d08a08e1220d52392380a80ab1132462280ff23900008707a05d08508104b06705c03807206806604d03703602d07607304c1831a12ae0cc1f11ed0f507a00008b08c08a08d0320fa0fd20612200003100400a0090060e407406e0320ee08d08b08e03c03900803a06705c03806105d00c03300b07206f02201b01900e02402301c03502e01629b1b42a61c92841022791b31221d429f18229c0d91bb19729e29f00008c04203a03408d08b08e03000a0060e40140120090ee1011c11521501350c427b10212d1331b412a1e61920b807c00d0ca1da2500d70fe1da000074085,
0x40340300120ee18a0d01862aa2a91db18a00007503a06a00207001206c03e0380101680a011d15325718a18805e14215112326318a00008707808808007106305e0180c316515e0be05e00006a00207006c01200600500301301000414215114727627600006c06a00200600500303102e00403714214727703700006e06b07007506c0ee03b00603102e01203a0e401301000403c03900808d08b08e2b01dc1de1c00cd2af0d61a218509b29b16a16c2b52c925723622915627928910225700008807906a03102e00414c0c10c31561462611560000ee06c06a00200600500300413714214725f0c100008807906a03102e0040c315614627703700008c08b08d03c03900810027912214c22900000503b03c03900808d08a08e2360a80ab2292460ff23600003000306605d03702f02606505e02714814c14b0c114c00006c03a07705a07507103f05605101815316215d0bd15300015b17a11d00000600502f00300700203404203a0300ee01301007006c01400907406e03203102e004,
0x600500300200114c14713f25725700000600500300200113e27414713f25727400006e06b07506c0e403c03900803a0ee27a2741ba2792bb13627400006a00207001401200908d08c08e03c03907503a0e406c0ee06e06b00815305e1421512761650d018617109a18f16910316c2792741ba1372bc16c00006c08c08b08d0ee03e03801003a0e412f1000ca26316c16c0000e408e04203003a0ee03c03900808c08b08d1680a001809b1651012891dd1740c42a027b10016500006c0ee03c03900803a0e426517428913716525e27916c16500008d08b08e06c0e406e06b00810212f2bc16500003b03a0061852b109301800000500308c03102e03b03a00603e0380ee08d08b08e06c01301000406e06b0080140120090e414c1472571680a007810113726118526317203710212f2b52bc1b62760000372761c703700003102e0130100040340300120ee2862851db0780000140120090e403102e08e08c08b08d0040d018609a18f26110310110027325700001400903102e013010,
0xe42972b616b29700007001206c0e403e03808c08b08d01301000415315112f2630f310029a0f300001400700200a0060090e403102e03401204203a03001301000406c0ee17414f14114d12b29909a11f0d62aa0a01db1dd28509713711f00000a00903b00603c03908d08b08e07503a0ee06e06b00806c0e418418509316814c0a00782af1021de2992b02bc16d2990000e40340120130100300ee03102e00408c08b08d09a12d2aa1db0d628529b1352612771000d60000e408d08c08e03102e0040300ee2572c41c71f229b1032b627313512d00008e08c08b08d03102e0040300e425710110007829b12d25700003102e0120130100040300ee26126017228513513325700001401200901301000411f18626011f00001401200908e08c08b08d04203003b03a0060ee07406d03106c0e418a16c15b11d0d018617109a18f16910327410025717412e15214e0ca26c16d17400007506c03a0e40300ee2c11741ba0c40af13517400003c00801203a0ee03e0390111b12bb134174267174,
0x503b03c03900808b08a08e0a80ab2142550fc0fc00007406e03205905203107724e20624b10705900005b05a04e1d21c505a0000340120ee01301003007406e03203102e00407506c0e403b03a00600500303c0390080d618a17a1872a91db2971aa29a23c16b13e2822771ba14e14727918800001400a0090060e403401203001301000414f14d2c40d61f21871212600d600003b03c03907503a0ee06e06b00807006c01200a0090060e41841851681d90a02af1de2b018812311d14d2c40931f214c2af00007001206c03e03801015315112326312300004203403000a00900603c03907503a0ee06e06b00807001206c03e03801011f18918725f1841680a02af1de2b01d929917a15315112326329900001401200a0060090e414f14d12b29929900006c06a00900700214214111d1d900007003403008e0120e40ee01301000408c08b08d06c06a00900700209a2a90a01dc1db2971021aa29a10025f1421412831d925f00000400a0090060f325f28314d1d925f00003102e004030,
0x101400904207003401201000403006e06b07506c0e400603a0ee05505201300503b03c03900808d08a08e2992af09a0a02aa14214113f1d918a1861892a91dc1e21db28a2971341aa29a23c16b27a13e1ba16d27914e16113605b26a22c0df12206d0a80ab2462550ff27a00002e00407406d03103503201a00107507103f0392c825125925a0a611622a06d00000a0aa22c22c00005b0530471932c205b00007006c00a00900603102e00404203a03401203003e03801018815315105914d2c41c72772aa1891871212632aa00003102e0340300ee0120e40130100042aa29b1db16a2a92aa00004203e03807003403006e06b01201301000407506c03a0e40ee03c03900805505001100a18a1891871232a92631dc1e21db1212b02970371aa27b29a23c1ba1d01ac28905a27d0ae0590aa22c0590000fc05905900002f03404203e03901108b08a08c0a90ad0ae2162340fa0ae00008d08a08e02e00407406d03103503201a00107507103f0391220590ff25125925a0a611622a059000,
0x7507103f03503201a08508104b01c01b01507206f0220a611224f2462231161c524d1cf1c30e507700003102e00403e03801003b03a00628628714e28700006c06a00203e03801003a0e40ee00600500307406e03102e00400100707507103f03503201a0170080a208b08d08908e01c0111531422872861ac1471e60d720e24e2430a608f2140a30a41161f824d1fa0f60f91041fb0d700008e08b08a08d0320ff0fb20e20e00003c03900808b08a08d2462140fb21400006a00207006c04203401203e03801003008c08b08e03c03900803a0e40ee03102e00428215314215127316c18918717326312110103728927b1d01ac2b627300000a00900603102e03002f0030130100040120e414d2c41c727714809327325c26016a27300003008b03102e00408d08c08e12110129b27310327300000700200a0090060e403002f00328214114d2c40d61f209314828200003403001301000407006c0140120090e407406e03217417a1871d30d029a1b81b61c728213e28200006a007003002,
0x4203a03403001200700200a0090060a027312b14815215013518717414114d25714100004203a03401203003e0390111891871212671870000120ee0300130100040932852571721212602570000300ee13313513500001400700200a0060090e408d08c08b08e01301000403403001215114f14114d12b07810210107525726018712b00000a00903b00603102e03403001300407503a03e03801006c0ee0120e406e06b0081841851d02b61db2032b51ba12e2bc26317516a2a107500001300403c03900801203a0ee03e0380101c71d02b52bb1721362631d000004203a0340300ee00a00900607006c01203102e00403e03801008c08b08e1741891871d317320c1841d911d2b115315128626310115100001007001400903102e01208d08e07506c0030020010ee0e403a00605505201307406e03208b08a08c03800403b29a1b81b61c712c2b61aa10213b0d717a2831de17505b28713f2c112e14e1612920df20c26a22224e0fa07722121f0ab20c00000107706a04f03c039008050,
0x6c15b05e15b00006c15b15b00006c06a00205804f02d02501d05705101f18109011b1420c01a517e17d0d406c0000e400a00900609507e09c18109609d1a827a14109a16818418100002f003]

theorem tm_c5b : ∀ v, v < 24 → (Tm 0xc5b).testBit v = true → v < 3 ∨ (7 ≤ v ∧ (0xc5b : Nat).testBit (v - 7) = true) := by decide
theorem rm_c5b : ∀ v, v < 24 → (Rm 0xc5b).testBit v = true → 3 ≤ v ∧ ¬ (7 ≤ v ∧ (0xc5b : Nat).testBit (v - 7) = true) := by decide
def desc_c5b : descOK 0xc5b d_0xc5b_d3 d_0xc5b_d4r d_0xc5b_d4k d_0xc5b_d5 = true := by decide +kernel
def cert_c5b : checkRef 12 12 4095 255 487 128 (fullMask d_0xc5b_fmask d_0xc5b_d3 d_0xc5b_d4r d_0xc5b_d4k d_0xc5b_d5) (inputs4 d_0xc5b_d3 d_0xc5b_d4r d_0xc5b_d4k d_0xc5b_d5) d_0xc5b_chunks = true := by
  decide +kernel

def d_0xcb3_fmask : Nat := 0x8000080082b000000000000000000000000000000000000000000000000000000000000105600000000000000000000000000000000000000000000000000000000000068ec00000000000000000000000000000000000000000000000000000000000000000003cffffffffff7ffffffffffffeffff7fefff
def d_0xcb3_d3 : List Nat := []
def d_0xcb3_d4r : List Nat := [0x400038,0x400058,0x800218,0x108018,0x408018,0x410018,0x810018,0x480018,0x900018,0x800228,0x102028,0x408028,0x410028,0x480028,0x100248,0x200448,0x400448,0x82048,0x102048,0x108048,0x408048,0x900048,0x108208,0x208208,0x810208,0x900208,0x12408,0x102408,0x108408,0x208408,0x408408,0x210408,0x410408,0x92008,0x812008,0x902008,0x490008,0x400070,0x80230,0x100230,0x100430,0x200430,0x408030,0x210030,0x410030,0x810030,0x480030,0x900030,0x80250,0x800250,0x100450,0x200450,0x400450,0x802050,0x210050,0x410050,0x480050,0x900050,0x108210,0x208210,0x90210,0x210210,0x810210,0x900210,0x12410,0x102410,0x108410,0x208410,0x408410,0x210410,0x410410,0x92010,0x812010,0x902010,0x490010,0x80260,0x800260,0x400460,0x408060,0x210060,0x480060,0x900060,0x108220,0x208220,0x90220,0x210220,0x810220,0x900220,0x102420,0x108420,0x208420,0x408420,0x210420,0x410420,0x92020,0x812020,0x902020,0x490020,0x108240,0x208240,0x90240,0x210240,0x810240,0x900240,0x12440,0x102440,0x108440,0x208440,0x408440,0x210440,0x410440,0x92040,0x812040,0x902040,0x490040]
def d_0xcb3_d4k : List Nat := [0x39,0x59,0x69,0x71,0x298,0x10098,0x800098,0x318,0x518,0x10118,0x618,0x2218,0xc18,0x4418,0x80418,0x800418,0x88018,0x110018,0x10068,0x628,0x400228,0x80428,0x800428,0x6028,0x18028,0x50028,0x110028,0x648,0x2248,0x800448,0x11048,0xa048,0x18048,0x88048,0x808048,0x110048,0xc00048,0x388,0x10188,0x800188,0xa88,0x400288,0x8888,0x100888,0x18088,0x808088,0x110088,0x500088,0xc00088,0x708,0x20308,0x1508,0x800508,0x11108,0x30108,0xa00108,0xe08,0x40608,0x2a08,0x22208,0x402208,0x440208,0x80c08,0x804408,0xc0408,0x880408,0x88808,0x180808,0x111008,0x406008,0x602008,0x1c008,0x80c008,0x444008,0xc04008,0x38008,0xa8008,0x888008,0x150008,0x1c0008,0x380008,0xe00008,0x10070,0x2b0,0x100b0,0x330,0x10130,0x630,0x2230,0x80430,0x800430,0x11030,0xa030,0x202030,0x14030,0x18030,0x110030,0x650,0x2250,0x80450,0x800450,0xa050,0x202050,0x18050,0x88050,0x808050,0x30050,0x110050,0x390,0x10190,0xa90,0x400290,0x18090,0x110090,0x500090,0xc00090,0x710,0x20310,0x800510,0x11110,0x30110,0xa00110,0xe10,0x40610,0x2a10,0x22210,0x402210,0x440210,0x80c10,0x5410,0x804410,0xc0410,0x880410,0xa810,0x88810,0x7010,0x203010,0x111010,0x301010,0xe010,0x222010,0x1c010,0x80c010,0x54010,0x38010,0xa8010,0x888010,0x150010,0x540010,0x380010,0xa80010,0x700010,0x10160,0x660,0x2260,0xc60,0x800460,0x3060,0x11060,0x18060,0x30060,0x110060,0x180060,0x500060,0xc00060,0x1100a0,0x5000a0,0x720,0x20320,0x800520,0x11120,0x30120,0xe20,0x40620,0x2a20,0x22220,0x402220,0x440220,0x1c20,0x80c20,0x5420,0x804420,0xc0420,0x880420,0xa820,0x180820,0x203020,0x111020,0x301020,0x1c020,0x54020,0xc04020,0x38020,0x888020,0x70020,0x150020,0x1c0020,0x540020,0x380020,0xa80020,0x700020,0xe00020,0x1100c0,0x5000c0,0x740,0x800540,0x11140,0xe40,0x40640,0x2a40,0x22240,0x402240,0x440240,0x1c40,0x80c40,0xc0440,0x880440,0xa840,0x88840,0x203040,0x111040,0x301040,0x222040,0x1c040,0x80c040,0xc04040,0x38040,0x888040,0x70040,0x150040,0x1c0040,0x540040,0x380040,0x700040,0xe00040]
def d_0xcb3_d5 : List Nat := [0x200d8,0x20498,0x21098,0x42098,0x24098,0x40918,0x400918,0x104118,0x420818,0x820818,0x841018,0x204a8,0x210a8,0x410a8,0x420a8,0x820a8,0x240a8,0x4928,0x400928,0x84128,0x48128,0x108128,0x204c8,0x210c8,0x410c8,0x240c8,0x840c8,0x2040c8,0x4948,0x400948,0x102148,0x84148,0x480148,0x420848,0x204b0,0x210b0,0x410b0,0x810b0,0x420b0,0x240b0,0x840b0,0x2400b0,0x40930,0x400930,0x42130,0x104130,0x48130,0x24830,0x420830,0x49030,0x421030,0x841030,0x204d0,0x210d0,0x410d0,0x810d0,0x240d0,0x2040d0,0x2400d0,0x4950,0x40950,0x400950,0x104150,0x48150,0x420850,0x820850,0x421050,0x841050,0x481050,0x124050,0x204e0,0x210e0,0x410e0,0x420e0,0x240e0,0x840e0,0x2400e0,0x4960,0x40960,0x400960,0x104160,0x48160,0x480160,0x24860,0x420860,0x840860,0x421060,0x841060]
def d_0xcb3_chunks : List Nat := [
0x2306105b0252581132470911631640f21640000820550510270cc2552521cb25800006105b02507e07b02801110210d17225700005102705703e05508007a03a1ec1f51b125225200006105b02507e07b02803102d01301100907006a02f0f20fc1bf1be22b25500001300903102d07704e08207b05201110410e1e11e22532552341d42560dc0e617223400004c02305705503e0630590351811a30d009122425600005503e05805704b07206f0491d31d40fe1d400005508708608805b02506105c02607e07b02800a00900603102d01107006a02f1701130f20f90fc1bc1bf24f0d000008204c02305705503e06303503803705404f01e06102605c05f05901502a02902206005b01d00500300a00900606a0670080d61811a30910962351e010710a0d01ef23419d0d818418a09223809723400006105b02507e07b02801300903102d01107006a02f0da0e517218c18d23b25500004c02305102705705503e03a03500b1811991a321f25400007704e08207b0520110ee0f40fd1aa253,
0xcc0c62590da0e518a18d25d25f00007704e08207b05201125f2590dc0e616825f00006105b02507e07b0280110da0e516825f00005b02505c02607e07b02800a00900603102d01106125c2590da0e20e50d318a18d25d2520c825b25e00007704e08207b05203102d01300901107006a02f0f40fd1bf1be16822b25d00001300903102d07704e08207b0520110dc0e618c18d25a25825b2520f40fd16825c0000550510271cb25225200006105b02507e07b0280110f20fc16825b00006105b02507e07b02801300903102d01107006a02f10210d1e11e223b25a00004c02305705503e0630590351811a309123509625900005503e05805704b07206f0491f51f610f1f600005506105b02507e07b02801300903102d0111da17b10210d1e11e21641d425616300007704e08207b05203102d01300901107006a02f0f40fd1bf1be1aa24f16400001300903102d04c02305705503e07704e07b0520820110dc0e618c18d2571da1f51641d40f40fd0cc1681da000087086088063059035002,
0x1301100907006a02f1e21aa1e124f0ec00008708608807e02504c02306305903506105705503f03e03407704e08207b05201301100911325f0db0dc1810910960ee1d41702470ec1f51f410410e0d01e11f400008205505b02506105c02607e07b02800a00900603102d0110ee17b10210a10d1df1e21640ee00008205505b02506105c02607e07b02800a00900603102d0110e225f0ee1da17b10210a10d1df1e216425f00004c02305b02505c02607e02806100600500305507704e08207b05206a0670080130110091d425f0e61701810f20f90fc0ec0911be1b717b09609710410e24a1e125f00007704e08207b05201125725b25210410e17225f00006f06902607e02800a00900603102d07704e08207b0520110e30e518a18d25725b25d1d425210410e1720e200005b02505c02607e07b02800a00900603102d0110612341f625f1630da0e20e518a18d25725d1d42520c825b0c800007704e05203803708205c06105b02507e07b02800a00900603102d01125e1d40f40fd1bd25f,
0x2d01301100906505d05703e08007a03a06205e03105505102707006b03007e07b0280140f40fd0cc1bf1be19a1a30d223e19c1ec22d10d1ad19c00005203102d01300905e05d01401108204e07705703e08007a03a07e07b0280550510271f40e20f40fd1bf1be25f2531f60d21981680dc0ce1a30ec23e10d1ec0ce00008205207b06505d05703e08007a03a06105b0250550510270e60d219a1a30ec23e1021ec0d200007704e08207b05210410e25325300007702507e07b0280110db0e516825f00007e07b02807204906f0650640580821d425f0e20e50e70d425b1a52520d60e200007704e05208205506105b02507e07b02803102d0130110090e210410e0d61700f20fc1bf1be0ec0e200006506404c02305507206f0490630590350581f625c1a51811700d50910fe0962471b20e200004e07706505d04c02305703e06105b02503102d01301100907e02808207b05205505102703a03500b0db0dc0ce17019a1811a30f20fc0911bf1be0960ec10d10e1f61ec23125f00003102d,
0x6e06901e06a06700800a0090060c20f40fd0cc1bf1be1ca18119909122d1a01880e109222609318a22d00005d05106506405807206f04904c02307704e07b05203102d0130110090820551d41cc1d60fe1b52540dc0e618d18c1980c225a0d61b10c200007704e08207b05225725210410e16419800007704e07b0520820c80ce19819c10410e2531d419a0d616419c00006406505d04c02305703e07203a03500b05805004405505102706105b02507e07b02803102d0111a519a1811a30cb09121f1c91cb0f20fc1bf0ec19a00007704e08207b0520110dc0e61721640001f619c19c00007702506902607e07b02806f03102d01301100903803700605e05d01405505102708007a03a0db0e30e50c918d18c18b19825d1d41cb22e19800006506404c02305505b02506105c02607e07b02807206f04900a00900603102d01105806305903519c1da1a518117b0cb09110210a10d10f0961df1e21641d41b224719c0000650640720580c219c1d425c1a50d50cb1b219c00007704e052082,
0x19a19a00005506506405807206f0490d01701d60fe0d000002506f06902607e02800a00900603102d07704e08207b0520110db0e30e518a18d25d1d40c922d0ee10410e17222d00006506405807206f0492521f810f0ee00006f0d422d25222d00007702507e07b02806f0110f30fc0c91680c900007704e08207b05206205e03101301100907006a02f10410e1ee1e123b22d00002506902607e02800a00607206f04906506405807704e08207b05203102d01300901107006a02f19c0ee0db0e30e50e718a18d25d1d41d60fe22d1a50d325210410e1e21e117223b0d30000610d32570d300008206f1980d60d425222d00006506405807206f04905507704e07b05201300903102d01108222d0ee1d41d60fe1700dc0e619818c18d0d625a2520ee00003102d01300907704e08207b0520110f40fd2531bf1be1f60ee0dc0e61680ee00008708608816d0ee1130ee00005e2590d216d16d00007704e07b05208203102d01301105e05d01404c02305505102707006b03003302a03402c024,
0x5205507702506f06902607e07b02800a00900603102d0111d40d010410e2241700f30fa0fc1bc1bf0ec0d000006305903506505d0512542241cc22400005507702506f06902607e07b02800a00900603102d01106505d0511f623517b10310b10d1df1e20d02562541cc0d000006305903508007a03a06505d05123523e1ed23500007704e08207b05206c0680110dc0e618e22d00005d05104e08205201300903102d01107702507e07b02807206f0490650640580d322d0621f61ed1f810f19a0dc0e618c18d25d1d40ee0f30fc0fe2581d606200005703e05102705508007a03a1a319917b23e19a00007704e08207b05201300903102d0110dc0e616818c18d25825800007704e07b05206203101301105e05d01408205703e04c02305505102708007a03a07006b03003803703402c02406906a06700800a00900610410e2531ee1e11eb1d419a0d61a318119909123e23d0961e01880d109209709809323818a06200005703e05502708007a03a06505d0511641a31990d022e1cc256,
0x10410e1e30d000007406604c07307105705505102707702507e07b02807206f0490650640581f91db1f71ec1b619a1d422d2520f30fc0fe2581d625800007702507e07b02806c06801110310d1e31b300007406506604c0730710570630590351b31d81b61d52471b600007406506604c07307105705505102707704e08207b05201300903102d0110d00621d81b61d525b2571cb1700dc0e622d18c18d23c0ee25219825a25b00005517025417000007702507e07b02806c0680110f30fc1c025700007702507e07b02801300903102d06c06801106f0db0e518c18d18e25b23c0ee2520d425725b00007704e08207b05203102d01300901107f07902f10410e1e21e117223c23c00007e0ca25b25b00007704e08207b05206c0680110f40fd1c006200007406506604c07307105707702507e07b02806c06801106222d1a71821a40910960d00db0e518e0d000005102704e08205203102d01301100905507702507e07b0281990d00f40fd2531bf1be1f623517b10310d0ec0d000004e082,
0x7b02806902607206f04903102d01100900600306506405404e01d02301b02902208107d04803403302a06305903507807600502702400c05805204f01204504002101f01308708608803202f01803002b00b01901700d1b30d01f91db1f71ec1b61d42520f30fc0fa0fe1bf1be1b71d60c917b2550d718019d1a21a00910932471861871b20de23219511322a21e1c41f700005204f01201300903102d06c0680112310de18c18d18e16825525500003803700500300a00900603903600818b18418a16722523100005703e04c02305102705503a03500b1a318119917b23117b0000260120490460280810780431a60c90dd0e41940c900004904206105b0250830810640d90da1a61a600006c06801118e0c90c900007406506604c07307105705505102707702507e07b02801300903102d06c06801125b1b30d01f91db1f71ec0f40db0e518c18d18e25d1b61d40c92520f400006225d25d00007704e08207b05201125819a0f40fd0cc0dc0e61680f400007704e08207b05206c068011,
0x19d1a21a01950910960da10410e1e21e10c90f30c31b610710b1ef1772400c90000060050031dc1b61b600004206506405806005b01d02902203403302a03202b0150c31d60f01cd1d02220c30000780760050940930971860cf09a0c90c900005401e06f06902604f02a10710b0cf1770cf00009209409400005505107702507e07b02806105c02607206f04901301100900600500304504000b04202702400c1f61db1cb2520ee10310d10a10f1e11dc1b60da2200c31870930920da0000650640581d61b20da00002a06e06901e02416f0f80c90980921661b600000a00900600500306a0670081a91bc1b724a0c900007702507e07b02806902603102d01301100900600500306506405802400c02107206f04905505102704504000b0f30fc0fa0fe1bf1be1b71d609318722a16c1b210f1ec0eb2321db0000650640580630590351f81b22471b200008708608802a06e1131770eb0eb00003202f01803002b00b01901700d22a21e1c422a00007406604c07307105705505107702507e,
0x7702506f0690260630590350060050030241f62520ee10310b2471dc0da0980c30921660630000060941a909a0da0001d40da0c90c900005504c02a02301b05404e01d1811800d71b600005401d05204f01202a02301b07807600507e02508207704e0960c91700d70de1801860920970930981031042520c900007702507e07b02806902600a00900600303102d01106506405807206f04905505102705404e01d05204f01202a02301b0780760050f30fc0fa0fe1bc1b71bf1d60ec1f61b210f1ec17b0d70de1801860930c900007704e08207b05210410e0ec0ec00005504c02302507e02806f06902600a00900603102d01107800503402c02408307605a06005c01e02a02902208107d04802101f01307704e08207b0520c91810910961700f30fc0fa0941bc1bf0931861881890e019d1a21950da10410e0ec0da0000550510271cb17017000001d02301b08107d04803403302101f04e08207b05203102d01301100907e07702505404f01e06f06902602902202a0560530320d7180,
0x2c02403002b00b1cb25210310d10b1e11dc2501bb09218718816621e0c600007406507307105706c06807702507e07b02806f0690260130110092571d81d51c01700c60970ee25210310d10b1e12500ee00007704e08207b05203102d01306f06902602902205404f07c01707807600503803700a00901801600801103b03500f00608708608806005c01e02e02b00403403302a10410e1e21e125010710b1ef0c90df19218618b18a2361722211671130f72411d00ee00002902203403302a19d1a00c90c900000600307800508307605a02405c0921b71861891660c60c600005404f01e06f06902602902202a05605303210710b1ef1772400c900003803700a0090060800790391e009a1a91bc25025000007406507307105705401d02902208107d04803403302a07704e08207b05201301107807600503803708007903900a0090061b60910960c92571d81d51700d719d1a21a006310410e1e10ee0940970931860cf1e00da09a2501bc0cf00006005b01d02a0c30f016f0ee00007e,
0x100060870860880691d31b80972391722412552271671130ea17200007407306506c06801103b03601000608708608806005c01e02e02b00403403302a1d81c02271671130f72411d024100002d02c00600500306005c06e06901e0740730651b81b71b20f70f81d81b80000380370050030060390360081e01dc17123717100005404f01e06f06902602e02b00402a10710b2411af1b200007704e08205203102d01301100907e07b02805505102700c03402c02403002b00b0ee1d41b210410e1e21e12550fc1cb1702501bb09218718816621e25000006f02602a02902205404f01e07c01707807600503803700a00901801600801103b03500f00608708608806909725010710b0c91ef0df19218618b18a2361722211671130ea25000003102d0130110091bf1be0ec25500007e07b02806902601301100900600500306506405807206f0490550510271f60c60fc0fa0fe1be1b71d61b225510f17b1ec1b200005505107702507e07b02806f06902601301100900600500302700c034,
0x7704e13913f0b613900006e07204401f04a04803307006a02f0a10a413115215c21c15200007d01b08407506606e11613d1400a111600006e07202902202a05805004403202f0180c70cb1cd1af1c924e24e00000600500300200102700c03402c02403002b00b1dc0981bb17217c18718816621e0ec00007702507e07b02806f06902601301100900600500300200102700c03402c02403002b00b10310d10b1e11dc0981bb17217c18718816621e25000002a02301b00900700205404f01e03803700609218017e0df17118b17200002400104c02a02301b00700205404f01e07c07801703803700605705503e07702507e07b02806f06902601301100925017d18118017e0df19218b1721d41d325210310d10b1e117117d00007e07b02801301100906f0690260060050030fc2571be1d40fa1b72311d400007704e08205205404f01e06f06902602a02902207e07b02803102d01301100910410e1e21e117110710b1ef1720fc2571bf1be0ec17200005705503e05304d01601103b036,
0x1d01af2450f700005805004400a00900602902202a0470400151c91bc0f81cd1af2461c900000a0090061df17117100006e06906005c01e0740730650f80f71d80f800005505102703a03500b1f61b11ec2431f600006c0680110260120490460280810780431d418e0dd0e41941d400006c0680110260120490460280810780430f41f71831a61d418e0dd0e41941f700007204906f0690260810780430e70e31941d400005504c02a02301b07e07702505404f01e0cf1830911b51811800f30df1d418300007e02505102705705503e07704e08207b05203102d01301100902a02902205404f01e08104307c01707807600509617d0f31cb1d317025025210410e1e21e10ec1070c91ef0df19419218618309709818300003402c02405304d01608407506607407306506005b01d02902202a03202b0151bb09909223918308911613924f1d80f01cd1af24518300008806907006a02f04404300a07200208608508707724e1130ea24f1c30ed1521141100a624f00006800207306604c082,
0xe423c1031f60e400006e06901e05404e01d08107804307206f0490e41090ff1e81f610f0e400007c02208107d04803202b01507206f04903403302a1f01f324510f1f20e400008708608806f02a05404e01d1130d41f61af0ff0ab00006c01107106803707e02808207b05205505102703a03500b13914c14d0bf0c012a15420809d00007e02508207704e0550a60b50b612a0af00006f05508708508805204e03102d01301100907006a02f0a209d12a1120af0ab14b14a20314a00007600108407506600600900700206a0670080890a313714008c09011a13820109000000207e02508207704e05504c02313909e1140b50b613e0a300006f05504c02402300108207704e06a0670080090070020a213e1360b620113809e00008708608807006a02f00a08407506611323b1ab09b09208912d14013912d0000760750010060780a313708c09011a12d09e12d00007e02a02301b06e0e40a309e13c1220a80a30000020860850870771141100a60e400002902203403302a03202b0151cd,
0x1e00ec2431b71bc09c16a00006e06905201203403302a05404f01e00606005b01d06405807407306507208107d0480780821091061f20c90df1670f01d61d80ed1f31f716a1640d616a00005404f03803700500300a00900606e06901e02902203403302a03202b0151cd1d016f0df18b18418a1711091ef1f21af24524500006902607206f04908107804400a04b04303807e07702500600500310b10f1e81e61e71f71032501dc12d09a16517225000007807600500a0090060390360081b91a91bc24912d00007207e07b02804400a04b03800500303102d01100606005b01d07407306504904202506f0690260810780431d40e70e30e519019318418d0900920970e40f81671690980f01d823c12d10110b1e819000005404e01d08107d04803403302a04208708608806a06700802101f01305204f0120781f60ff1f31f20e81132381e910612d1ac12d00007e07702523c1031f623c00006e01e06f06902602902203403302a1cd1d00e417110910b1ef1f20f70e400007e0770250ab,
0x5b0250840830741f01b31021fa1f000005703e05505102703a03500b1f01f51ec2431f000004e01d08104807d07c02203403300605404f01e02a0d00ff1f31f01f20f70f81e51670df2401771f000008207704e01d08104807d07c02203403300605404f01e02a1901702501f609c1040ff1f31f01f20f70f81621e51670df24017716200006005b01d0420650640580f00e81d61e500007200a0090061620d51a80d124018a1e516200005201205404f01e03102d01102a0290220560530320de0df18d19d24024000000600500308107804305304d01606a06700808207b05201a01901400e00d00a03102d01107006b0301841942392380e61971e518d23d1e500005204f01206902101f01300500300a00900606a0670081060d11e918418a2380d10000241a80971a800006e01e05204f01206902101f01300500300a00900606a0670080242450f816a16209c1091060d11e918418a2381a809709c00000a0090061df0ec1a909c00003803703a03500b00500300a00900616a1dc1df,
0xb614512a15e20809d00007506607c06d08307408405f0590150a214015a1611342160a200008608508706e07208107d0481fb1100a80aa15d0a200006f06e02301b03403302a02b0a20a113c15b1301fb1fb00000601108608508706e06901e02802605204f01207202301b02a02902206506405805f05901511a11b1100bb0b70b80aa13c1301571602160b800008408307406c06801106105b0251b310c1fa1e310210200006f06902607e07b02800500300a00900606105b0250840830741f01d40e30e518418a0900920972441be1b31021fa1be00005404e01d08407c06d03403302a08107d0480062430d00ff1f11f21f30f70f81e51671be00005703e05505102703a03500b1f51ec24324300006c07106803703b03500f0111e31e409824416824400006c07106803703b00f03a03500b05505102702400c05204f01200a0060130110090390360080031701f01e31e424424310c1ec1de1061df0ec1be2491651721f00000260120490460280810780431b310510c1e810c000061,
0x1f21f31af0f811e17024018418a1672390f019219d1d61d80e618d15313908909d15a16113421611e00008407506614013913900013221415312a21515300007d07502a02301b08207206f04913d13c0a50c115315300008608508707208107d04807e02508207704e05504c0231100b80aa15d2140b50b613e21400006e0860850870a10a811013200007c02208104807d04704001515815d13221521500006e08207206f0490552140a10a51530aa0c112a12a00005805004404a04803307006a02f15315c20315300008608508706e07207e07702504a04803302a02902203202b0151100b80a80aa0b515c13015721421400004906f06902607b02800500300a00900603102d01106005b01d03201507407306502202101a08608508706e07207e07702504a04803304307802a02301b02e02b0041d40e70e30e516918418a16718d0900f02331d819b0a209d1fb1100b80a80aa0a60b515c13011e1ac13c21111e00007e02508207704e02702400c05705503e03a03500b13909d08b0b5,
0x1901700d03202b01502a07e07b02802108608508804f01207800300200100601105204d01006f06902605504c02318b21f1912331770e509e1751111061ac0af13511a11b2190bd13e2190000951c92311c900004f01e05404e01d07807600503803703903600800a0090061a82431070ff1dd1df1e017209209824909a1bc1dd00000900700202a02301b05404f01e03803700617e0a31701800df18b17117200005504f01e05404e01d00a0060090070021b11a81070ff1a91df09217e0a31701721a800008708608805507c06d08408307404f01e05404e01d07106800a00900700201801603903600803e03c02903803700606f0690261621be1131021b11a80d01f11fa11e1070ff1e41df1a905f09217e23623719f18b0e31be00000600500302406f0690261841660e305f0000060981a909a1a900000600500308a08d14113400003403308107d04800500300a00900605304d01606005b01d07801702a02902206405807306508207b05203102d01107c06d08307408405f059015,
0x9824909a1bc18000000200100600502d02c00306f06902603002b00b02702400c17c1841850e321e18721900002c02403403302a03d03601c08207704e05404f01e0380370061bb1d009724024324c1041071e018000000200100502d00306e06f06902602902202700c03002b00b02c02403403302a03d03601c04e01d05404f01e0380370061e80a317c1841850e10e319d18721e1bb1d00971dd24024324c0ff1071e00a300005504e01d05404f01e1b10ff1071a924000002902203403302a03202b0151ef1f21772331dd00002a0290221dd0a31ef0a300006902607206f04908107804310210b10f1e81e800003403308107d04800900700202a02301b05404f01e06e03803707407306503d03601c06005b01d0060050031dd1f21f30f70f824017e0a31701800df0c718b1d82290f01b70a300006005b01d06405807407306507206e05508107d04a03304804401f06f06902602a0920971c90f00981d61d81e50cb0c71b11a21a11962190e317017724024000003803703a03500b,
0x6a0670081bb21909217e11420110e00003403302a00900700206a0670081f70a30f81d02190f71e109217e1142011e100007704e08207b05205404f01e01301100903803700609724024310410e1071e11e012d1e100003403302a0290221f21ef0f70f700008104307600507c0170780470410161c71b91c512620e0a300007204906f06902607e07702500500304404300a00606a0670081021e810f10b1031dc1e612b2180d000007702507e07b02807204906f06902601301100900600500304b04303803402c0240a31f70d01b310310d10f10b1e11dc1e712d1bb2191720921b300009809a12d12d00002902203403308104307600507c07801705508207704e00a00900606e01e06f06902602a1801ef1f20f70f81c71b91c50972461b10d01040981a91bc0d12310e10e31770d000004704001508207704e04804401f01801600800a0090062432461041ea0982481bc24600008207704e05404f01e03803700500303903600800a0090061802191a82431041071df1e01dc172092,
0x1a11a21962261771ac1ab0af1dd0e30e519b23617514a11a11b1110bb0ae12009d00002a02902219d1dd1dd00005204f01201f01303803700603a03500b01901700d01801600807e07b0280211061e917718b21f1911dd2360e517517700006f06902602e02b00402a0e322f17717700006005b01d07407306506901e06e07600507c01708107804308708508804704101621510e1c90f01e51d81220bb0a814414f15111221a12200007c06d08408307405b01d06005c01e03803706c06801100600500308107804304704101603d03601c04904602815a1610b40ba14914c14115121a20f0be12212200008307605a06005c01e08a1341470ba10e00007600107501b06e06901e07c01707804307206f04905504c02305404e01d00900700203803702a02902208107d04804704101603d03601c0061391b313713d0bb14f1510c113e0b31381490d01e110e0970b01ef0f71f321a0f820f1221230981e50b000004e01d04f01e0540062402430ff1070b012b0b000003402c024009007002,
0x10717124000002802605204f0120dd0de1700dd00007204906f06907e07702504404300a03803703407807600600502d02c00302e02b0040280260120241021e810f10b1031f71e61dc1e012d1bb0921b918418521d0dd1661b900007204906f06902607e07702504404300a0380370061be0b00890f00970cb1021e810f10b1031f71e61e012d0f000003402c0241bb0922190f000004e01d05404f01e03803700a0090060390360080970cb2402430ff1070981df1e009a1bc2490cb00003402a02906005b01d06405807407306506e07204a03308107d07e07b02802202101a03202b01504805508207704e1f21ef0f70f81960950f00981d61d80c70cb1a11a21dd0e519b2331781e51b110409d1220cb00000a0090061bc09523109500000600502d02c00306e01e06f0690261841850e10e31dd19600006005b01d06405807407306507204a03308107d04401f06a06707800a06f02607e07b02802201a01801600802100601108608508806e06901e0460481c909d0f01d61d80c70cb,
0xac1300ac00005703e0550510271f51ec17b17b00005404f06e06906005c01e0740730651071091081f910900000a0090380370061df1e02491e000007204906f06902607e07702504400a04b0430381021e810f10b1031e61e72491e600004c02305102705705503e05404e01d03403302a08104807d07c02207204906f06902607e07702504400a04b0430381b51cb1d309618f1e51a61701b60d71a01a219e0940971b11021e810f10b1031e61e72491d300004e01d05404f01e00a0090380370061b11dd0ff1071df1e02491b10000240940920c316609400003903600800a0090061a909824909a1bc24900007e02508207704e0db0dc1701e500006c01106600207106803700500300a00900602a02902208207704e08104808708608807d03d03601c0f018e17f18f1b90dd18418a0920972401ef0f70f80950981b11041f31e51f717022d23911317922918f00007e07b0281d40e51f700005304d01607c07801722d2391922390000551b12431b100004e01d05404f01e2402430ff,
0x6508305a06e06901e04f01202101f01306c06801108207b05203a00b03b03500f02707006b03005e07600507c0170810780431881871dd0d70d81a31a51a71890e117b1061e91e324a1aa11d0fd21f2211c71ae23d1760a71390ad05014414f1510a311d00006a00807206704104404300a09f05012f21821b14e05000008608508806e02a02107e07b0281110a113012f0bf12f00008107d04808608508808206a06700805004c0071f31521110b221813b05000006a06700805304d01608407c06d24a24b0621cf24a00008801103000b07203202b01507006a02f08207b05205e05d01402908107804308608508700501700a0180160081131aa2300d523323b0fd1eb16e1c70a71391521100ad11811d11c20c11d00006e01e06f02606902a0bb0bd0ad1300ad00002d02c00302e02b00408708508801104604005203b03500f05805704b08a0ac09f08e14221111212c20a0a720915f0a700000600300507714111809f09f00007800508307605a06001e06102605c02a1441470ba0bc,
0x5204f01208207704e02101f01308107d04804208708608806e06c06801111d1061041e91f30cd24a2421131b40c71c021708a1390ad05010600006c01107106803703b03500f09f0ad21708e12414c14d20921700005304d01607c07801901700d08205203d03a02003102d02c00302e00408608508803002b00b06c06801102707e07b02824b1c51c40fd06222c1bf24212709f21708e14221111112f1fd14c12e0bf24200002402300106f0690261391360bd21700001f00702a02301b06a06701801600807e07b02801a08a13912f13213a13c20d2170bf12712700008708608806e0841130c70621b41b400008408307407d07501b06901e06e07c01708107804308608508804704101624a1fa0ac08a13913d0bb0a114f15111121a24a00008708608806e08406d06c06801103b03500f05e07c01708104307804704101624a1130c70621cf1c01c72211760ac08a1390ad14f15112620e24a00007e0770251a60db0db00003402c02400c05404e06005b01d05705503e064058074073,
0x900603102d01108207b05208104307c0780170470400150db1b607a1091e00ff1001f517b1f80dc0d71a01a219e0cd1ac0c40931871860de0c51951bc22a1bf0fd1c71c522307a00002a08708608803d03601c16f11324c1ac00003302a02204f00a00900603402c02702400c05405b01d05705503e06405807407306506e06908207704e08107d04804205304d01607c01901700d03d03a02002908305a07807600506005c01e1f21ef0f70ef0f60931bc1881871dd0d70d81a317b1a51a71890e11061e01041f30cd0c724b1c51c406222c16e1ac13707a1472151440ba07a00002d02c00306c01107106803708205207e07b02805102705508007a03a09f08e14213214c14d0c00bf15412120507a00006f06902602a02902202403202b0151320bd1571191ff13200000300202402307607500107e0770251351361370b513700007d07501f00702a02301b06a06700807e07702506f06902600608a13913213d13a13c20d0b50bd1231ac00008708608807806e1131ac0c70620c7000,
0xa518e1f70de1dd17b1090ff1e00a500006f06902602902202400c04e06005b01d05703e05505102706405807407306505201201301100907c01708107804305401e04f02a0e319619d1871091e00ff1001f51ec17b1f81f90de18c25d0a514f1510a30f60c516f0a500003d03607206b04508107d04802a01b05504c02306e05404d01c0870850880a516f1ac24c23f1a207913c13e0b12101120a500007702507e07b02800900700203102d01107f07902f0b50bf13814b11b20407900004f04307c07801704704003202b01508107d04803302a03d03601c03407006b03007702507e07b02800900700203102d01107f07902f0c51c71c52232221a21d024c1b023d0a50b50bf13814b11b2040a500002a01b05504c02306e08208608508813c13e0b10a51110a500006e01e06f06902602a02301b0bb0bd13c1fc00002d02c00302e02b00413713408d1421171fc11700006005b05705503e06506405807705401d03403302a04807d02204204e02702400c07600501204f02101f01300a,
0x17e17f08c1141382010c500002902203403302a00a00907e07b02806c06803102d01100605504c02308207704e0c514f1cd1d00a318a16f1d40e518e18d09e07911a13e0b60c500003403302902202a03202b0151a019d16f22216f00006c06803102d01102202101a06f06902603202b01502a11f18e18d19b0e322216f0a300004e01d05404f01e0ef0f609514f00005204f01203403302a05404e01d1f70de1a01dd17b1090ff1e011f00007d07501b07c01708107804307206f04905504c02300900700203803700606c06801103403302a05404e01d13d14f1510c113e0b31381492020c518e11f1f71a01dd1090ff1e00c500006f06902603403304e01d05201201301100905401e04f02a0e31a01dd1091e00ff17b0de18c25d0a30f60c516f0c500003803700a00900603903600818b18a11a20020200006c06801102a02902205204f01205304d01607818e1f719d17b0de22d20211f11f00000200100600502d02c00306c06801105204f01205404e01d17c18418511708a1391fc,
0xbc1451461c220617a1101282120a01331c200002801206105c02607406c05e0b70bc1560bc00002700c03402c02403000b02e02b0040860850871451461fd2061101c200003102d01108107d04808708608803201503903600801901702101f01303002b00b05204f01200e00d00a18d25d1d115b1132222251911c821e0f51c21c800007206704104206c06801105204f01224d0e81c00950f515b00006e01e06f06902602902203403302a03202b0150bb0bd15715b12820b0bb00007807600600300d00c00507e02508207704e05703e05503a03500b1441411430b50b615e13321314300000a00903803700608b08f14814920208f00002903403302a00900607e07b02806c06803102d01102201a05404e06005b01d03202b01508107d04806405807407306502105204f01204208708608806a06700800a0a50c508914f1cd1d00f70a316f10918a1d40e51e018e18d19b25d0ff1002221d11f81f916c0f50950e811323809b1ab0a300006806600900700206a0670081391371fc0c5,
0x14811420106600000500306806600202300a0090380370060390360080971e607a0a31a718418b18a15b08917f1391371fc09015108c1151481492000a300005404f06005c06e06901e0740730650df0e00e11a71a700000500303803700a00900602902203403304e06005b01d05703e05106405807407306503d03601c06c06801107c01707805304d01608702708107d04807702a01b05504c02306e05408608508818418b18a14f1cd1d00f71091e00ff1001f51ec1f81f923a1c818e1f717b22d19217422811324315b16b1d10e90951c21391371fc15113c13e0b10a011115b00007206f04908107804400a04b04303807e0770250c115114e1500b520215100008207b05207c01707805304d01608708608802708104807d07502a02301f01b00707e0770250380370061c81f717b0e619217422811324315b16b1d10e90951c21391371fc0a113d13c13a0b52021491c800006e0860850880b10a11110a100002700c02c02402e00403408608508702a03002b00b05405508f1430bb,
0x1390a115113c0a10000420720670410710680370e824d1c124d00002201a03202b01502105204f01203803700605404e06005b01d06405807407306504208708608806a06700800a19b22216c0f51bd0981e80f71090ff1001f81f90e811323809b1ab0f500007e0770251e81031e800007e07b02806f06902606c0680111a716f1d40e50e318e0e300002702400c00600500306c0680111ba09205f18418e1a71f716f1f700005404e01d05505102703402c0240db1b616f0d719909a09216618816600006f06902607e0770250380370060970f61021e810b10309809a1bd09a00005404e01d0380370060f717b1090ff09809a1bd0f600004e01d05404f01e0380370060ef0f61bd0ef00002700c02403002b00b1ba16621e16600003402c02702400c03002b00b0a31bb1ba2540db1b609218816618721e1bb00000600500306c06801105204f01202406609218405f18e1f70de16625425400021905f05f00000300100706806600a00900600206a06700808917c17e17f1391371fc08c,
0x14314300002c02702400c07006b03000b03403e08608508703202b01503b03500f06d06c01a1fc08f0bb1c20bc16b14614525120717a1291101ff1fe1550bb00002c02702400c03403000b05505404f01e02902202a03202b0150a11fc08f0bb0bc1461450ba17a2121330b915712820b0b900008107d04804b04303801901700d02e00403202b01502a03e08608508706005c01e03b03500f07406c05e2130711d11c619125d2062221281291100ba1fe1560ba0001391fc1fc00006f06902610210b1e81711e800007e07b02806c06803102d01108107d04807204906902606f0431d40e518e18d25d0e71d10f521310210f10b0d41730e500005404e06005b01d05703e05505102706405807407306503d03601c08708608803202b01501901700d0f71091710ff1001f51ec1f81f923a24d1132221910a107108f1391fc21300003402c02702400c03008608508803a03500b07106d03c03e03202b0151370bb0bc1461451fd11121315912920b0710000a11371430a100002a02301b08f,
0x20d13800002d02c00302700c02403002b00b08a09f08e1420bd1451191fd0bd00006f0690260bd0bc0bd00007807600514409f09f00002a02902205406005b01d05505102706405807407306508207704e05204f01208107d04801f01304504000b0211a719d1dd1091e00ff1001ec17b1f81f90dc0de1a219523222a0eb16c07700002d02c00301300906c06801107006a02f2311851a711f18c18e16822b07000007e07b0490460280810780430fc0fb1c707b00009309509300006f06906105c0260840830740fa0f92571d905c00007e07706105b0490420250830810640f30f20f11d70f300003f03403c02900500303700a00900604e06005b01d05703e05102706405807407306503d03601c06c06801107c07801705304d01608708107d04804b04303802a01b05504c02306e0540860850881d31bb1d21ce0ef1661f70e309718418b18a0e516f09a1e80f71091710ff1001f51ec1f81f923a0b918e22d19222811324d1d11c60620bb14313913715113c13e0b10a011116f00008f,
0x661880db1880000661881b618800018806606600000303803700a00900606c06803102d01103402c02702400c07807600507206f04904309109616f0f305c1b71bd1bc0971e609307b1c01bf0fe0700db1881870771860bd1391371fc13801d0a90c112518800002a01b05504c02305404e01d13c13e0b301d00000900700200606a067008138123]

theorem tm_cb3 : ∀ v, v < 24 → (Tm 0xcb3).testBit v = true → v < 3 ∨ (7 ≤ v ∧ (0xcb3 : Nat).testBit (v - 7) = true) := by decide
theorem rm_cb3 : ∀ v, v < 24 → (Rm 0xcb3).testBit v = true → 3 ≤ v ∧ ¬ (7 ≤ v ∧ (0xcb3 : Nat).testBit (v - 7) = true) := by decide
def desc_cb3 : descOK 0xcb3 d_0xcb3_d3 d_0xcb3_d4r d_0xcb3_d4k d_0xcb3_d5 = true := by decide +kernel
def cert_cb3 : checkRef 12 12 4095 255 382 109 (fullMask d_0xcb3_fmask d_0xcb3_d3 d_0xcb3_d4r d_0xcb3_d4k d_0xcb3_d5) (inputs4 d_0xcb3_d3 d_0xcb3_d4r d_0xcb3_d4k d_0xcb3_d5) d_0xcb3_chunks = true := by
  decide +kernel

def d_0x126d_fmask : Nat := 0x2000000020002008282ab000000000000000000000000000000000000000000040000000400000004044e000000000000000000000000000000000000000000000000000000000000001400000000000000000000000000000000000000000000000000000000000009780003bffffffffffffffffffffffffffffffffff
def d_0x126d_d3 : List Nat := [0x7,0x282,0x10082,0x602,0x2202,0x1402,0x80402,0x3002,0x11002,0x284,0x10084,0x604,0x2204,0x1404,0x80404,0x3004,0x11004]
def d_0x126d_d4r : List Nat := [0x200070,0x400070,0x800070,0x400130,0x200830,0x800830,0x204030,0x108030,0x208030,0x408030,0x420030,0x820030,0x840030,0x900030,0x400150,0x200850,0x800850,0x104050,0x204050,0x208050,0x120050,0x420050,0x820050,0x240050,0x840050,0x900050,0x400910,0x104110,0x48110,0x108110,0x408110,0x24810,0x204810,0x420810,0x820810,0x240810,0x840810,0x124010,0x248010,0x920010,0x400160,0x200860,0x204060,0x108060,0x208060,0x408060,0x120060,0x420060,0x820060,0x240060,0x840060,0x900060,0x4920,0x40920,0x400920,0x104120,0x48120,0x108120,0x408120,0x204820,0x420820,0x820820,0x240820,0x840820,0x124020,0x248020,0x920020,0x4940,0x40940,0x400940,0x104140,0x48140,0x108140,0x408140,0x24840,0x204840,0x420840,0x820840,0x240840,0x840840,0x124040,0x248040,0x920040]
def d_0x126d_d4k : List Nat := [0x33,0x53,0x63,0x35,0x55,0x65,0x71,0x512,0x40212,0xc12,0x40412,0x6012,0x202012,0xc0012,0x440012,0x880012,0xc00012,0x522,0x20122,0x2822,0x80822,0x6022,0x202022,0x804022,0xc0022,0x880022,0x200142,0x20242,0xc42,0x800442,0x5042,0x201042,0x202042,0xc042,0x404042,0x28042,0x220042,0x600042,0x800182,0x100882,0x808082,0x500082,0xc00082,0x800502,0x201102,0x30102,0x220102,0x60202,0x44402,0x804402,0xc0402,0x101802,0x88802,0x301002,0x2a002,0x222002,0x602002,0x1c002,0xa8002,0x888002,0x150002,0xe0002,0x2a0002,0x380002,0xa80002,0xe00002,0x314,0x514,0x1114,0x20114,0x200114,0x800114,0x40214,0x4414,0x2814,0x80814,0x6014,0x22014,0x202014,0x402014,0x18014,0x28014,0x110014,0x60014,0xc0014,0x440014,0x880014,0xc00014,0x10124,0x200124,0x2824,0x80824,0x5024,0x6024,0x202024,0x14024,0x804024,0x28024,0x110024,0x60024,0xc0024,0x140024,0x880024,0x20244,0x400244,0x4444,0x1844,0x8844,0x5044,0x201044,0x202044,0xc044,0x404044,0x28044,0x60044,0x220044,0x300044,0x600044,0x808084,0xc00084,0x804404,0x301004,0xe004,0x406004,0x2a004,0x222004,0x602004,0x1c004,0x54004,0x38004,0xa8004,0x888004,0x70004,0xe0004,0x2a0004,0x1c0004,0x380004,0xa80004,0x700004,0xe00004,0x198,0x388,0x10188,0x800188,0x20070,0x1b0,0x330,0x530,0x1130,0x10130,0x20130,0x200130,0x800130,0x1830,0x2830,0x8830,0x80830,0x100830,0x6030,0x44030,0x28030,0x60030,0xc0030,0x140030,0x1150,0x10150,0x20150,0x200150,0x800150,0xa50,0xc50,0x1850,0x2850,0x8850,0x100850,0xc050,0x44050,0x404050,0x28050,0x60050,0x140050,0x440050,0x300050,0x500050,0xc00050,0x390,0x10190,0x800190,0xa90,0x8890,0x100890,0x808090,0x500090,0xc00090,0x710,0x20310,0x1510,0x800510,0x11110,0x201110,0x30110,0x220110,0xa00110,0xe10,0x2a10,0x22210,0x402210,0x60210,0x440210,0x1c10,0x80c10,0x44410,0xc0410,0x3810,0x101810,0xa810,0x88810,0x180810,0x7010,0x2a010,0x1c010,0x80c010,0x54010,0x444010,0xc04010,0x38010,0xa8010,0x888010,0x70010,0x150010,0xe0010,0x1c0010,0x540010,0x380010,0x700010,0xe00010,0x560,0x1160,0x10160,0x20160,0x200160,0x800160,0xc60,0x1860,0x2860,0x8860,0x100860,0x5060,0x6060,0xc060,0x44060,0x18060,0x28060,0x60060,0x140060,0x3a0,0x101a0,0x8001a0,0xaa0,0x4002a0,0x88a0,0x1008a0,0x180a0,0x8080a0,0x5000a0,0xc000a0,0x720,0x20320,0x1520,0x800520,0x11120,0x201120,0x30120,0x220120,0xa00120,0x2a20,0x22220,0x60220,0x440220,0x1c20,0x80c20,0x44420,0xc0420,0x880420,0x3820,0x101820,0xa820,0x180820,0x7020,0xe020,0x2a020,0x222020,0x602020,0x1c020,0x80c020,0x54020,0x444020,0xc04020,0x38020,0xa8020,0x888020,0x70020,0x150020,0xe0020,0x2a0020,0x1c0020,0x540020,0x380020,0xa80020,0x700020,0xe00020,0x88c0,0x1008c0,0x740,0x20340,0x1540,0x800540,0x11140,0x201140,0x30140,0x220140,0xa00140,0xe40,0x22240,0x60240,0x1c40,0x80c40,0x44440,0xc0440,0x880440,0x3840,0x101840,0xa840,0x88840,0x180840,0x7040,0x203040,0x15040,0x111040,0x301040,0xe040,0x2a040,0x222040,0x1c040,0x80c040,0x54040,0x444040,0xc04040,0x38040,0xa8040,0x888040,0x150040,0xe0040,0x2a0040,0x1c0040,0x540040,0x380040,0xa80040,0x700040,0xe00040]
def d_0x126d_d5 : List Nat := [0x496,0x1096,0x4216,0x8216,0x10216,0x2416,0x10416,0x801016,0x12016,0x802016,0x4a6,0x10a6,0x800a6,0x1226,0x10226,0x80226,0x100226,0x100426,0x4c6,0x10c6,0x20c6,0x1246,0x8246,0x10246,0x80246,0x100246,0x800246,0x8446,0x10446,0x100446,0x400446,0x401046,0x410046,0x2486,0x20486,0x200486,0x21086,0x41086,0x81086,0x42086,0x4906,0x9206,0x81206,0x801206,0x204206,0x208206,0x90206,0x210206,0x810206,0x12406,0x102406,0x210406,0x410406,0x24806,0x204806,0x840806,0x841006,0x812006,0x20b2,0x200b2,0x2000b2,0x8232,0x80232,0x200232,0x800232,0x4d2,0x10d2,0x20d2,0x200d2,0x800d2,0x10252,0x10452,0x90052,0x2492,0x20492,0x200492,0x21092,0x81092,0x9212,0x81212,0x801212,0x84212,0x104212,0x90212,0x210212,0x810212,0x12412,0x210412,0x410412,0x421012,0x841012,0x92012,0x812012,0x842012,0x490012,0x4e2,0x800e2,0x1262,0x10262,0x100262,0x10462,0x90062,0x24a2,0x204a2,0x2004a2,0x210a2,0x810a2,0x820a2,0x9222,0x81222,0x801222,0x84222,0x208222,0x90222,0x210222,0x810222,0x12422,0x408422,0x210422,0x410422,0x210822,0x821022,0x24c2,0x410c2,0x810c2,0x420c2,0x820c2,0x42142,0x9242,0x81242,0x801242,0x90242,0x210242,0x810242,0x12442,0x408442,0x841042,0x92042,0x812042,0x4b4,0x10b4,0x20b4,0x200b4,0x800b4,0x2000b4,0x80234,0x800234,0x4d4,0x10d4,0x20d4,0x200d4,0x2000d4,0x10254,0x100254,0x10454,0x90054,0x2494,0x20494,0x200494,0x21094,0x41094,0x81094,0x82094,0x24094,0x9214,0x81214,0x801214,0x84214,0x104214,0x204214,0x208214,0x90214,0x210214,0x810214,0x900214,0x12414,0x210414,0x410414,0x810814,0x409014,0x421014,0x821014,0x841014,0x481014,0x812014,0x842014,0x4e4,0x10e4,0x800e4,0x1264,0x10264,0x10464,0x24a4,0x204a4,0x2004a4,0x210a4,0x410a4,0x810a4,0x820a4,0x840a4,0x9224,0x81224,0x801224,0x84224,0x104224,0x204224,0x90224,0x210224,0x810224,0x12424,0x408424,0x210424,0x410424,0x120424,0x420424,0x49024,0x409024,0x421024,0x842024,0x24c4,0x204c4,0x2004c4,0x210c4,0x410c4,0x810c4,0x420c4,0x820c4,0x840c4,0x42144,0x82144,0x102144,0x9244,0x81244,0x801244,0x84244,0x104244,0x108244,0x208244,0x90244,0x210244,0x810244,0x12444,0x102444,0x108444,0x208444,0x408444,0x210444,0x410444,0x841044,0x481044,0x92044,0x812044,0x902044,0x490044,0x810218,0x4f0,0x800f0,0x24b0,0x204b0,0x2004b0,0x210b0,0x810b0,0x820b0,0x840b0,0x2040b0,0x9230,0x81230,0x801230,0x84230,0x208230,0x90230,0x210230,0x810230,0x481030,0x490030,0x24d0,0x204d0,0x2004d0,0x210d0,0x810d0,0x820d0,0x840d0,0x2400d0,0x801250,0x84250,0x204250,0x90250,0x210250,0x810250,0x410450,0x481050,0x490050,0x24e0,0x204e0,0x2004e0,0x210e0,0x810e0,0x820e0,0x840e0,0x2040e0,0x82160,0x9260,0x81260,0x801260,0x208260,0x90260,0x210260,0x810260,0x410460,0x481060,0x812060,0x490060]
def d_0x126d_chunks : List Nat := [
0x5f05c00400f00e04704600a07606f0480d43b41cc1e41e709609e3870f60f70f92273b20e439c25325439839800005400f05b04705307606f04822b22d1ab38738700006b00807406e03206706003c04e04d04203000303702f02606505e0270ca0d50dc0de1d11d61f43b324824d3953b400008608305906b00807406e03206706003c04e04d04203000303702f02606505e0270ee0fd19e3b13b20ca0d50dc0de1d11d61f43b324824d39519e00005601705705001e02d02c02404b04702107607304c10110326525b3993b300004f00705b05306e06b00805601705705001e02d02c02404b04704904301007607304c02302101405a0580410670640401cc1e709609e3b010010110325a26525b38e3991e51f30e13b200008c08b08d07403205304f00706e06b00805705001e0210360641143af0dc1cc09609e3b01001031bb20a0c33b100002f1fd09f3b000005705001e02f06b3ae1031fd1b40be3af00003606420a1c00c33ae0000860830590c80d40e219e19e00008908a0aa0aa,
0x6e06b00805705001e10d19e3982621143b10f721309e3b51001033b73b10000860830593b13af0e23b100006e0320740210360640f70c52031c00c33b700007403204f00705b05306e06b00805601705705001e01c02d02c02404b04704904301007607304c02302101405a0580410670640400e40f721322d09e3b510010110326226525b39f3ad22c23c0fc26200005b05304b04702108608305905705001e02f09f3b63b51e71e60e20d81b43b500006b00807406e03202f0d50dc1b43b600008608305902f05705001e02101d0073870e21b40d80971cb3b500005405300f1e438738700003000303702f02606e00807206b01e02101d0070e424824d3b20f10f521209e09f0e400003000303702f02606505e02721921e3a83b200006e00805601705705001e06b01c02d02c02404b04702103702f02608207f02b07607304c03603402305b05a04e0670640401001011030e326226525b21e3ac3ad23023f0fc0e400008604f00705405b05306301a07406e03206703c03f03b019060,
0x7206b01e02101d0070d90971cb3b900003000303702f02606505e0271d11d63953b800006e06b00806301a06003c03702f02604e04d04207607304c04800b05a05804101c01b01506706404004904301002302101419e10010610924d26e3ad39e23c25d0fc39f22c3af00005400f05b05304704804300b25925c39e19e00007403208608305904f00706e06b00805400f05b05304704804300b3b73ac0f70fd21322b22d09e3b510025925c39e3b700006e00807201e06b05b05304702d03702f02608207f02b07607304c03603402304e04d0420670640403981001040e325c26326a21e3ac3ad23023d0fc3ac00003000303702f02606e00807206b01e02101d00724824d3b20f10f521209e09f39800008c08b08d02f06e00807206b01e02101d0071143b73ae1fd0f10f521209e3b03b700000807206b01e03606407406e03202110010420a3ae0c30dc1bb3ae00007403208608305904f00705306e06b0080f70fd21320409e3b51003b700008608305908c08b08d07403205304f007,
0x7406e0320860830590530f70fd2043bf00003000303702f02608c08b08d07406e03208608305905321921e0c91140bf0dc0e21bc0c900006005302105705001e03000303702f02606505e0273be2030bf1bc1bb0d81d11d63850bf00006704006404e04204d04b03703602d07607304c0fc0c323d1f01ef3883be00006b03000303702f0263bc0c91d11d63b70c900006e00807206b01e0210f10f52033bd00003000303702602f06505e02721921e1a43853b700006e00805400f05b04705304f00703607206b01e06404006703000303702f02604e04d04204c0450273b73ba3ac3bb1001040c925925c24620a0f50fc21921e23d20b0d23bc1a41d11d61f43843ba00007406e03208608305904f00705400f05b05304704804300b0dc0e21cc1e41e738d3bc00002f06e00807206b01e02101d0071fd0f10f521209e3b03bb00003204f00705400f05b04706e06b00806003000303702f0260740860830590530f70fd21322b22d09e3af2041000ca24824d09f3b93b80c50e21ab3ba000,
0x3ac00006e00807206b01e02101d0070d50d93b91cb0961dd00006e03205400f05b04705304f00707403702f02604d04b03607607304c05a05804106003c0670640400213b13ba10725925c2461dd0ea0bb3c00e321e0d23be2393ad38826d0de0e110c1bb0bb00006e00807206b01e02101d0070e30f10f509f2120e300002f06e00807206b01e02101d0071a40d50d93b91cb0960d200004e04d03704207607304c06705a0580413bc0d20bb1f41f21af3990ec26d0bb00004e04d03a03004203707607304c05a05804106706404006e00807206b01e02101d0073bf20c3bc0d21f41dd1f239926d10c3bd3b70d50d93b91cb0961dd00006706404005a05804104d04b03703602d07607304c0d20e126d1f01ef3990d200004e04d04204103707607304c1f41f238838800008c08b08d06706404003000303702f0261143c020c10c3bd21921e0bf20c00008605305a06706003c3c10c820420c0f920c00005305a06706003c1bc1c20de3c100007406e0320860830590530dc0e21bc3c0000,
0x807206b01e0210bb0e43af3b93be3ba3ac24625925c3bc1d70d91dd0be0f10f51a93ac00008305908606906805b05304f07206b01e02101d00710d0d43bb1f71cc1040962453ac3ac00008c08b08d06605d02f08608305906906805b05304f0071140be1d70e23c01f71cc09609e3ac3ba00006b1dd0be0be00006b00807406e0321001073bb3be00007406e06b00805400f05b0530470d03b010025925c3bc38800008608305906e00807206b01e03606706404004208405a05804110d3b010010420a0fc20b2623b30d31f33ac00008c08b08d0210721141bb0c426200006e03204f00706605d02f0860830590740530f70fd2133b91d70e20c51ab3b900007201e06b0210d93b90f50be1a93b900006b00807406e03206605d02f0d50dc1d73af00008305905b04704f00705400f06605d02f08607406e0320530e40ea0f70fd22d21322b09e0e33af1dd2621d70bc0d40dc1ab0e40000830590863ac10d0ee0e40e400006e03205304f00706605d02f0743ac1072460e31dd1d70d03c0,
0x9e0e400008608305905b04f00705405300f07403207d03c03000302f02606e00807206b01e04b04702103703602d07607304c04205a0580410840f70fd3b90ea22d21322b09e0e31dd0bb3870dc0df1d11d60e410010419e25b26a3b43ad1c123c0ed0e400008305903000302f02606e00807206b01e04b04702103702d08607607304c03605a0580410670640400840420e21d11d60e410010419e25b26a0d43ad1c023c0e10ed1c10bb00003000303702f02608207b02724824d3b53960e400005304f00706b00807406e03203000303702f0260600860830593ba0f70fd21309e3b90e410010724824d09f3b51dd0ca3b83870e20ca00008608305907406e03208407d03c04208c08b08d0670640400360210723bf10d0be0dc0df3b41c111410c1c02030c40e400008607206b01e0213870d43b51042032620be00005b0530473871e73870003af3b93b900006605d02f06e00802101d00707206b01e21f3be0f10f53bd21210409e09f3ba00004f00705400f05b05304706605d02f06e,
0x2033b31c01140c40be00008608305905b04704f00705405305d06806604d07606f04807206b01e05a05804100f00e00a07406e03207d03c06306001a03602d08403702f02603f03b01907306d0280420e31dd0ec0f70fd3b90ea22d21322b0bb24e26f3b43ab38710423c2530dc0df0db26a0ed1d61e13971c10ec00006605d03702603002f00308608305905b05304707607304c07206b01e07421f21e2190ca3ac3b410d25c19e3ad3b11040ec0bc0d00d20ec00005d02603002f0033c01b51b31d13b70ec00002302101402d02c02404901004a04301601c01b01525a26539f3a022e3b100005d02f06806604d07206b01e07607304c03703602d24e26f1043ad26a3b400004b03604e04d04206706404023923d0fc3ac00000300202602500108207b02709619f1c71c83860ca00006b00807406e03206605d02f10010724e24500002101d05304f00707206b01e08608305906605d02f24524610410d24e24600006605d02f06e00807206b01e02101d0073ac0ca0e421f0f10f50e3212,
0x38e0ec00008303302e00b07c07a00c01501400f0130100040053bb0a10d138c24a1fb2583891a10a80a50be00004800b04904301001c01b01501400f06306001a37b37c22e22a0f63c00000960980ca24600003702603002f0030e42452460ec0be3ba3c00f11dd21e2190ca24500006e00807206b01e02101d0070f10f52120f100006605d02f0860830593ae24e09f10d1dd3b73883c03c000006605d03000303702f0261d71d11d63b73b700007206b01e04b04702103702d03606706404004208408605b04e05a05804107607304c10425b3bd1dd3ae0d526a20a0fc20b0d30c90d41f51f33993ae00005405300f06605d02f2590c93881d70c900008608305907405405300f06605d02f10d0d02590c91d70d500008c08b08d08608305905405300f06605d02f1143ae10d2590c93c01d73ae00003620a3ae2623af3ae00005304f00708608305906605d00807406e03208407d03c06b01e03702f02604e04d04202103608c08b08d0720f70fd3bf21310d0be24e0d50dc0df1041d61f4,
0x27139039000004b04702301402104904301025b25a1bb38e0d500003702603002f00307a0790010960f109821e21920f0ca0ca00003000306605d02f07706a04f05701e05605001702101d00707507103f08407d03c09e0c921921f3ac0be0971ce0d80d61cb1ed0df0be00007d03208608305905400f05b07806905304f00707707505a06706404008c08b08d04b0470230210140490430103b70dd0e21e41e71f81cc1f60e11e53c01140be10225b25a38e0be00005705004003901e07707505a10310227110200005705004003901e07707505a3bd09f1031022710c900007206b01e3ba3ac3883bd0f110409e09f38800003702603002f00307a07900121e2190ec20f0960980ca38800007706a04f05701e05605001702101d00707507103f08407d03c09e0ec0971ce0d80d61cb1ed0df0ec00007d03208608305905400f05b07806905304f00707707505a06706404008c08b08d07206b01e04b0470230210140490430103b70dd0e21e41e71f81cc1f60e11e53c01140be10425b25a,
0x100ca09e0ec0f509f2392303880ff0be10225b25a39f0be00006e06b0080e310038838800003000306605d02f07d03208608305905400f05b04707806905304f00707707505a06404002301407206b01e02106301a06706003c03f03b01921921f3ac1ce3b70dd0e21e41e71f81cc1f60e11e53c03903be0ec0d50e81041a90a10f60f92270a30a50ec00006b00807406e0321001073be0bb3be0003902690ff0bb3bb39000003c03901a01700807507103f0ff0fe2680ff00008307d03503201a0880800711081052692690000be39039000007706a04f05701e05605001702101d00707507103f08407d03c0971ce0d80d61cb1ed0df1ce00007d03205b04707806904f00707707505a0670640400230210140530860830590560350880800710dd0e21e71f81cc1f60e11e50d51020bb3901bc10d10b2693900003903b439000006605d02f24e3980bb0000830590560350880800710d110b2693b400004800b04904301001501400f38d38e2583b300007806907707505a06705c038274,
0x306605d02f06b01e07205905603507707505a05400f05b05304706404002301402106301a06706003c03f03b0190e338821921f0971040e80a13ac3b70e01f61e41e70e11e53c01a90f60f92270a30a50e300006e06b00806605d02f1003be09f21f3be00006605d02f0c90ff26909f24e3bb21f3980c900006605d02f07c07a00505905603507707505a05400f05b05306706404002302101408c08b08d04704600a03102e0040bb0c921f0973ac3b71d30e01f61e41e70e11e53c00d51141023b33bb25438a0c900006605d02f07c07a00505905603507707505a05400f05b05306706404002302101403102e00404704600a38810209f21f0970bb3b71d30e01f61e41e70e11e51c63b338a2540bb0000880770860830591c61c510d1c600004b07206b01e06605d02f05905603507707505a05b05304706706404002302101425b25a3880f521f0973b70e01f61e70e10d51e538800004d04b03603402304904301023923039f38800007206b01e04d03603404b047023021014049043,
0x4705405305a05804102d02c02401500f01404c04502700a00900602502a01301003102e05f05c0040660620340fc3791a61140fd3bf0cc38e22d22b23c2651e31a83942503110b40ba0c90be33633733818b31100008d08b08a08c0041131113090be00000604604804500d08b08a08c0b50b80e331b1110c900008d08b08a08c02804c0463be1131113103110b831100002b01306505f07306d0280780700620e334734934a18c3be00000600e04604804500d0b50b70b833f0e300004d04b0360230210141f01e50d51f000007707505a05b0530470670640400230210141f61e70e10d51e53b300007906a08007108808707806306001a07206b01e05905603507707505a05b0530470670640400230210140be1cf1ee1f90960db09e0c93be0e33ba3ac3b31043bd0973b70e01f61e70e10d51e53ba00007c07a00505905603507707505a05400f05b05306706404002302101408c08b08d03102e00404704600a09f3bb0973b71d30e01f61e41e70e11e53c01143b338a2543b3000030,
0x1102a52c92b314d12f2c836e00008807906a07508407e03d18516336e36e00000600e04607606f04804300b08807906a02508407e03d04c0450270750b50b70b836f3561850b436e32116336f00004901004c02701500f00a00900604500d04804300b05f05c00401408d08b08a08c00e38e3941e325038038d38b1a834c11311115d0b70c934c0000280250be3100b415d00005a05804102b02801301000400201b06106305e01807206d02008807906a07508407f03e0e30cc15d23c33f3673360b318917a17b31f34c34818516335034c00003608107901d07406d03108407f03e07517f18434c35016334c00007e07b02201f00d08107901d34033e18418900001201504804507e07b02201f00d08508104b0b60b933f34033e19133f00007306d02b02801307101c07807006201206305e01834a34715d18918c0b631f15d00002502a01301003102e00404804300b01204d04b03602201f00d0b40ba33633733b0b619033e0cc00006706404007a08c08b08d08608305905604904305b,
0xaf13200008b08908d00200601201301000410f1310ab0ad0ae2bf2a300000d05100e02a06906105408207b02706405e01f05f05c0040aa08107901d2f528b28f0af0b21432fb2a329913628f00000200601203e03804904301003102e0040aa04e04d0420ab0ad0ae2f32f429814b2f500000201204804303d03800b08207f02b05b05a04e07a05505001113d0b30b635635537119515535c13d00004804303d03800b07504d05b05a04e07306d02800a00907e07b00d07a08708506805505006505e02701c01400200601203102e05f05c0040aa05d02f04203a03006603e03901136e35635516319319536d25035f15519735c36516b1683730ab0ad0ae29829913c13d1322f513d00000d0270aa02a13128b28d0b237300008b08c08908d01f04503604b04702102403503201a0aa10f1102b32b413114212f2ab13100000202506d02807607300a00900607e07b00d08708508b08c08908d06505e0aa04c04502701f06906805b02405605101808e0ab0ac36e36d37325035f28d19710f,
0x8c08b08d04c02704a04501801501400f05a05804101301003102e00404804303d03800b04e04d0421cf1ee1f90970db1d33b30e01d11d609909a1f00e11f431121d2200fd3bf22d10126626510d34c1141c137b3843821e31b923c3771700e333f15218933733b33a1931f90000020b318918900002a02801308b08a08d00c04c04902b05505003e03901105b05a04e0ba32511215237035c35a19515200008c08a08d01502a00c04c04902b03e03905505001105b05a04e11336f11e1700b90ba15237035a35c19517000000202502b02801306505e02706211e0b30b432532216c11e00005f05c01301000406231431216c11e00002502605802c04804303d03800b05505001107504e04d04201206201400a00900607e07b00d08508104b13d0b416617016d35635535c1631930b616c1682a32f511e25035f28f19117000002505206d0aa07706a04f1320ac11e29329413711e00000e04606f0aa04c04502708807508407e03d0af0b02952c911e11c2fe11e00000400b0aa00e288289,
0x7b00d08508104b28f35f19119c00004901005405301501400f04804300b0d438e2591e338d37400000300202602507a07900108207b02709409519b19c19d19a37419d00004c02704a04501802d02c02439439226539200008407d03c06706404004b04701d0070230210140df0e11e61cb1e50d53110000860560500170810800240d41012660d400008c08b08d07103f07707505a06306001a08608305902103702f02606405706105d00c05b05304704804300b1141701ed1f60db0e21bb1d60c30c234d21d22d33b34c00008407d03c0670640400210df0e11bb17000006605d02f0780770690860830591d71f80e21f800007103f07707508608305906602f06306001a02106405706100c08707a05d03302e00b08207b02704b03604e04d04205a05804104003d0221ed1f60e21d70db1bb0c30c221d22033938619019323c34d34d00007906a07108807806306001a07c00503503000303702f02606706404006100c08707a05d05b05304705605001708108002d02c024086083059,
0x7a05d05b04705302201f00d08207b02704a04501805605001700e00a01501400f08108002d02c02404904301008608305904208c08a08d1043bd25b25a2031f91ce1f83111ed1f61de0db0e21d61f419d1f00993741140c30c221d22022d20437f3863821011df1e31b926626537c10d1c12fe1890e336f1131df0000151890b915218900000202508c08a08d1630b30b418911311e36e18900008c08a08d03d03804804300b04d04205b05a04e07501301000405001108607f05500a00900602605d08508104b02508207b0270730aa08807906a34c11311e3553561931951632f529535135c37225016616719128f08f0ac2fb29613816300008f09208f00008b08c08908d00200601201301000410f1101370ab0ad0ae2bf2fe00004507b01f08508104b2b42b62b314913700001201c06201400a00900602500e04606f0aa04c04502708807906a07508407e03d0b616b16c1682a32f519c2501320ac1370af0b02952c913811c2fe29500005206d0aa07706a04f29329413713700007e,
0x6605d02f05308307d03236f1143a60e622021f1ab0f836f00008707a06605d02f0833b610422021f0c636f00006706404005b05a04e0740590560350fc3ac23f0c50fb38010400007206b01e10410210200005705001e05603508608305903f08707a05d06706404010310b10d1be24f10c10300008808007507103f03901e06706404007807706906605d02f0860830592372360f30fc24321f0fd38000002f08608305904f00705405300f05a05804104800d04c04502702a02600c3b61b40e21cc1e41f309638038409f21c3b600000600e08c08a08d02201f00d03302e00b03402303703602d0020120100aa0b50b70e311335d1f935418a18f28b0ab0ae28a28a00000d0270aa02a28b28d0b228b0000020250270aa0b408e0ab0ac28d1f900007103f07707505a06306001a02102f0570530560350860830590810800242033111ed1f60db0e21bb1b40c220410b10d26618900007206b01e04b02302107103f07705a07506c03a06306001a03702f02604e04d08b06405706100c087,
0x4f00705400f05b05304708707a05d08508104b02302101437209f1ce1b41f80e20c60e11cc1e41e722023a1e53c01c200008707a05d02f0831c236e37209f1dd2201b40c636e00002100708107901d08307d0322122150f837200005d02f06806604d03703602d04c04502702100708107901d04208407d03c21f23e23809f3a721221520b0fa36e00003703602d06505e02704208107901d0841c22383a83b020b2150c71c200002100708107901d08307d0323b609f2122150f81c200002f08608307404f00707a07900108808007103302e00b06306001a05905603505405300f1dd1b40e20c60c51cc1e420f23737a0f60fb22b3b600004207d03208605904f00707707505b05304705a04d03608508104b0831c10dd0e21cc1f61e71c209609f1dd36f1633b623923a0c636f00008c08b08d06505e02702d02c02406306001a0590560350531140e63b23a82330f60fb1ab16300008707a06605d02f08605908307d03205322021f0fd0f81ab0e600008c08b08d06405e01f05708707a,
0x2960b335d35e35f19129600004804304605f05c00406604d08708506906805b03302e00b07e07b00d05705202002d08b08c08908d0020120103560b835319419719631535f3690b615e29610f1102b50ab0ae2b029600005e02e0100660620342b52af2b12b01452b500002508207f02b0aa07e07b00d0150ac1672af2c60b12af00008708506808101d08807906a04804500d07206d02000e14e1361382c52eb0af16700000202508207b06505e04c0450270870850681320ab0ac2fb2fa2f914e29600008605907d03208307707505a05304f00702f07206b01e0fd0f80c62402131b40f53b51ce28f00008605907d03208307807706905304f00702f07206b01e2440fd0f80c62432131b40f53b51ce34c00007a05d08808707807206b01e2202440f524400003901e06706404006605d02f23d0f30fc21f29500004103704e04d04204c04502723b20b23d3a723d00004d04b03703602d04c04502704208107901d08436e1c22392383a73b020b2150c736e00002f086059083067064040,
0x1f07d03207807706905304f00708608305907206b01e02f2953a62440fd0f81ab2432130e20f53b51b41ce3a600005e01f06706404007206b01e08807906a36e29534c3a60fc28f30409f0f521730400007c00507a07900102f08608306706404004f00705400f04702302101403302e00b02a02600c05b05a04e06505e05905603508808007103f01c01b01506306001a05308b08a0020250270aa08c08908d1ff21b20f3b60a31ce1b41f80e20e11cc1e41e71e537a3c021c1fb23f3850fb23720822e1061bc2b51131123040b30b408e0ab0ac2fa28411030400001002e05c06606203430330430618b30400000e01502a02b06505f02801b06906105405605101804a0430160850020060120130100040aa2960b70b90ba34736c16a1873610b33591742b50ab0ad0ae2972b500002502a0040aa04804300b0462b52fa0ac0b22882f20b02b500008b08c08908d10f1102b52b500008207b04c04506505e0270870850682fb2f92fa14e2fa00000202201f04804507e07b00d08508104b,
0x2e00400e00c00537a37821a28f00000500300a00900603102e0040992181a01d93781c200005304f02101d00708608305905705001e02f1cc1cb0e20d81b41cb00002f00304203a03004003901e2952192230f329500000900706c06a0020e523d0960ca1ca2113041ca00003002f00309f3b021923d23d00002f07707505a08608305937209f0e53b53b61ce1c21b41f60e20e500008707a05d07d03208605908307807706902f2200f80fd0c62431b43b51ce3b500008c08b08d00600500308707a05d07d03208608305902102f04204003901e11428f2180e52200e60f80e21a91b41c10d70e500005f05c00403f03b01900e00c00506308108002407d03208608305905b04705405300f04804300b39c2552490e52340f80fd22d22b39e0e500008303208407d03c0420dd0df1c136f00004d04b03703602d04c0450272392383a723d00008c08b08d02100708107901d08407d03c36f0df3041143a628f2122153720fa23d30400008608305902f09f1630e21b41dd1ce28f00006405e,
0x40460d73583510b834c00008c08b08a08d0130100041131120e33120d700008c08a08d06206505e02733f11316c3651ca00007707505a05307406e0322712041071cb00006706404006505e02705a05804103f02c0590560350fc38523c2350fb24800007a08605908307d0320530dd0e20c61ff10d1081bc1c200007d03208608305905304f0071ce0dd0e21c21cc1ce00003702603002f0031d91d61d119d1ce0001dd1ce1dd00003002f0030970991d11d900000600303102e00407c07a00508605908306706404007807706907506c03a0723a321839b24a10d0eb2440e70fc2742240e83a300000e07c07a00502201f00d08608306105d00c06704006407806907407103f07707505a0590560350a13a621a21b3a30fd24c10c0e72430ea26827110b3a300003102e00439b0a33a600003702606605d03000306706404004e04d04202f08608305905405300f00a00900608c08b08d24d24e24810c26e36f1ca2951cb09609f0971b40e21e41c23041d928f1143a630400003300b031,
0x3771e32b600008705d08108002407a06306001a05603508605908307d0320532202341ff0f60fb10d1082042b600007a00108807906a07206b01e20621320f2170f520600007d03208608305905304f0070f80fd21321300003703000306602f08707a06105d06706404007d03208608307e00d08207b02706906805b00e00500c02605a05804108404e04d04201501400f04904301005905603504a04501801c08c08b08a08d02502b02801309f3a31141dd1ce0a11c21d61d11d719d2481fe22021d10c0f80fd3813862411d21b21fc23c09a0c70a309b1f41e337c1cb10310b3822061ca2b61131120d70e30b432520600002b02801300202508b08c08908d04604c0450aa07b06505e02708708506828a0b30b408e1f93670ab0ac10f1100b82a42b62ca14e2b600001300400600e04602201f00d03302e00b0490430100363510b50b70b828a35d3543182fe15f28a00001201508c08a08d02502201f00d03302e00b03703602d0b60b933f1ca1130b435d35418f1ca000049043013010,
0x600e04602201f00d03302e00b0490430100363510b50b70b835d35433c16f1ca00008c08b08a08d0430130100040461131123073053360b820600000202507b04506505e0270870850680b30b430830734519730700005307707505a07406e0321bc27110716300006306003f03503201a0f60a520810510500002101d00708407d03c01a01700807507103f09f0f12120fa0ef23626d00006602f06706404008707a05d08605908307d03205321f2460a11dd3b70dd0e23b226710c24f10d1081bc3b200005a05804103f02c05905603526d26710b26700008207b02708707a05d3b23a924f3b200000e07c07a00503302e00b02a06105d00c03702603002f00320637209f1dd1ce0a12b63a621a21b39d24b24c1b21631d61d119d1c237200007d0320860590830dd0e20c616316300007e07b00d00509a3811a11c200008c08b08d03702603002f00307d03208608305902302105405307e07b00d00e00c00501301000401501400f1141c21d61d119d2b60f80fd22c22b3811d209a09b,
0x9f1dd3b70dd0e21ca21500004d04b03702d03603402308107901d06602f07c00507d03208608305908705d07a05f05c0042392382301cb21509f0a11dd21f21b3b70a30dd0e21ca24f1ff39c23900008605908307d03205310d1081bc1ca00006602f08c08b08d07d08608304f00705400f05b05304704901004804302100900e00500c08207b02705a05804102605d06706404005905603507507103f07406e03201401201502201f00d03302e00b03603402326d21f2463b20a11dd1143b70dd0e21cc1e41e737c37b1e51da21a1fb3860a31f31b30e11b510c16310b2681071ba1ca0b60b91cb30835d35418a1cb00008c08b08a08d07b04302201f00d08508104b11311230830531a19130800002508c08b08a08d0b41cb1131123071cb00002201f00d06505e02708107901d03603402306208307e03335d36518418a15c32b1cb00002b02801300202508c08908d04608207b04c0450aa06505e0270870850682061ca0b30b408e1f93670ab0ac1100b82e92a42e814e1ca000013004,
0x3a03003c03900800900700230437235421922309f0f021021000006603702f02607d08608304f00705405b05304704804300b07c08707a05d00e00500c02302101200906706404005905603501500f07507103f07406e03201400208c08b08a08d2392151cb09f0a11dd21f21e3b73ac0fc3b20dd0e21141cc1e41e71ca37b3c024a24f21a1fb1e51da10c26716310510b22a2681071ba1372f03540b31f91131123073540000120153542060b60b930835400001301000400600e02201f00d03302e00b03703602d3053510b50b728b35d35418f3540000020060120130100040ab0ad0ae2f02f000008b08c08908d00200601201301000410f1101370ab0ad0ae2dc13700001201502201f00d03302e00b0360340230b60b935d35418a30500007706a04f05705001e03702f0260ca2160f421e2461cb00008807906a2442151cb0ca21721500007a07d03208608305909f1dd1ff3b70dd0e21ca1cb00006408707a05d07807706907208807906a07d0320860830590e724f10d2740e8217,
0xaa29016f35d28c0b70ba31216428e0b01492882f80ac0b12a716f00008508104b04800b04904301000e03603102e00419135633c0b716f35216f00007e07b00d00e02a03102e00403635f0b70ba35229034616f29000007b01f08504b08107901d04804300b0040aa00e29028c1491362f22880af29000000202508a08c08908d06706404007807706908207b0270aa08101d08807906a02201f00d07206d02000e0b408e3460ab0ac1131d91cf1100b71f926710c27436b2a61361382f62fd0af36b00008806a08107901d07206d02018518436b36b00004800b04904301001c01b01501401200906306001a37b37c1e81da0db37c00002201f07e07b00d08107901d35d35f1841cf00006505e04c04508207b0270870850682e82e72e914e1d900008207b04c04506505e02708708506834634434519734600007d0320860830590530f80fd2041a000003002f00600500303102e0042191d90992181a037821800007a00108806a08107901d07206b01e1c91cf1cd0d91cd00002f003042,
0x2b20fc0c32271eb1f137d2b200003402308504b06706404007506c07406e03201400900200601201003102e00403a00302508c08908d00e01502b02801302a03703602d03d03800b0200aa08107901d08207b02723037c1f10e11de0dc1da2b20b30b50b60d731235215615036b11f0ac1d91102f60af0b12a70ba18f3552912671362fb2b200004804507e07b02201f00d08508104b2f72f82f61492f60000130100aa01508b08c08908d04804300b07e07b00d05f05c00408708506809111f2972880b110f1102e02e42c114e11f00000e04600504804300b0af0b011f2e011f0000020060120130100040aa0ab0ad0ae29736b00008c08b08a08d05c03102e00406606203436b2b21131120d70e330631318b2b20000020060120130100040aa00e04604804500d3052b20ab0ad0ae2970b70b835e2b200008b08c08908d02502a05c04804300b07e07b00d08708506816f10f1101d90ac0b22b22e02e414e2b200002201f00e02a01004504608508104b00407e07b00d02501502b028013,
0x22a0ed39f37c1ca09c1ba0e01eb0e130529d0b30b408e3460ab0ac1112f610f27e0b91cf17c2a53261280b80900932a40b027e00001302b00e06204804500d0aa06505f02804632527e0b70b812e2a02cd0b027e00008b08a08d0060120130100040d711229d0b50b631229d00001506205f05c04600200601200b0aa01301000408b08908c29d0b917c3140b82910ab0ad0ae2772dc10e29d00001300400e04603302e04904304200201203e03801000b0aa03a3120b70b831533c1712910ab0ae29d27711629d00004804500d08b08908d04600b0aa02506505f02b0280130622f62a010f0b02770ac2cd2cc12e29100000e01502a02b02801308b08908c0af0b10b22ea2cc10e30500000600e04604804500d3050d70b50b70b835e0d700001301000408b08a08c3303121110d700006706003c07406e03207506c03a0de09b0dc1de37c00008c08b08d06605d03702f02605f05c00400e00c00506704006403f03b01908002408508104b04a0430161141a021f21e3b73ac37921a1fa09a,
0x27c00008b00c08c08a08d04804308508104b06706404004e04d04203302e00b06605d03702f0261141fb11337b1f10e11f437a21f21e3462b200003706605d06706404004e04d04208c08902f07d03208608305902a02600c05405300f08b08a08d0280aa00e04604804500d27e24d24e1b410c26e2fa10f2f61141101fd2b228f0f80fd1d422b1cf36511227c0af0b02e31cf00008207b06505e04c04502708708506836636536419736500000e0b737c1cf1cf00007e00d08207b02702a02600c3a53a921c2f600008c08b08d02f08307d03203102e00404704600a1141fd0f83782262b200008605908307d03205b05304710d10827e25c27e00007e07b00d08c08a08d3a50e311337c00007c00508707a05d05f05c00421b1a622037929d00008307e07b00d06603702f00e00505c00402600c00f08404904301001405905603508108002406706404000202508a08c08b08908d01506205e06505f02805d04c0450270aa0462b20eb3a521f21e3b721a3ac3a70a33790a539c1b32671a2,
0x2a04804303d03800b0aa04e0ac0b229c27729b11b11b0000020250b408e0ab0ac09309300005f05c03102e01301000406606203431431331218b0d700005302302101406306001a05905603506706404003f2b209a09b0a81ab1e51060e00e11be12e00001401200927c1da2b200008b00c08c08a08d02502a00b1141fb1132b20b40ba30230200006605d02f17c21f3ac1b300007d03208608305905b0530470f80fd22d17c00004d04205b05a04e08608305926e27010d1ba00008a08207b02a00c03707d03208608305a05804102f04e04d04203302e00b02608b08908d05301200905905603508807108108003f06306001a04a01601501400f02d02c02404904301006706404004c0450270aa04606505f02b01307306d0280780700621122b23a921c21e0f80fd0eb23c1b426e37a2fa1a310f27a27c1ab1da0e01ee1eb0e11be1063a025823339f0fc1280b82a40b02cd2cc2ce14609300006505f02b02801306232632533f16c12800006706003c07406e03207506c03a0de0dc1de,
0xb409336512e00000601201301000408b08a08d3630b50b60d735111236300001c01b01501400f06306001a25d25810625d00002a08b08a08c04611b3650ba1931110d73630b836300004303d03803302e00b04e04d04233233a33919319300023d29523d00008605908307d03205405300f10d10825936200004804308508104b06704004d04205b05a04e03302e00b05905603503703602d08808007103f07206f02206405e06306001a07807706905405300f05705101f3171f10e11f41f53150e018f1ee1be32936310619825936236300008a08207b02702a00c03707d03208608302f02603302e04304203d03800b05b05a04e05905603508808007103f06306001a01501400f08b08908d00e04604804500d0aa1123023a921c21e0f80fd0eb1b437a1a312e0930d70b70b83153171803161f50e01ee1be10625811b2bf2fa10f2ce0af0b02a011b00006505f02b01307306d0280780700622cd2cc2ce1462ce00000200601201301000408b08908d0ab0ad0ae2f02bf10f2bf000025,
0x5d07d03208303002f00307e07b00d01500f01301000401437938b24e24f1080d10a51d13b709b3913a61a71e33892020a91a70000030020260250011cd21309f1dd1c71c819d21300007a00108807906a21320f2170f121300006c06a00203703602d2130ca2111cb23826d24621300008707c07a03706605d02f06706404003102e00400502a02600c01400905405300f05905603508808007100601200302508b08c08908d00e04604804500d2101cd09609f0971d81d31b62180a129d1b312e27e24d24e1b42f610c1143b01ba37828f21a1fa09a1d427c1da1e40e01ee1cf3a935d0b50b60d736b15011f0ac2fa10f1102ce0af0b02e327e00002a07e07b02201f00d04804300b08508104b3650ba35f35d35619135d00008b08a08d11237c0d73a90000020250b30b408e0ab0ac1cf1cf00000e00502a02606105d00c06706404002f07d03208608305905405300f08c08b08d08207b02705a05804100202524924b24c1b210c1ba3621b423d0f80fd28f22b12e1143a923c25d3630b3,
0x507e07b00d1d329d2191b31a738b0a321a1fa3a523800006605d08605908307d03206906805b03000303102e00402f24e10d1082721ce38a1d109a26737539b1a41a700005d1fe1a03b726700000e00c00504804500d0a321a1fa3a41ce00006100c03302e00b06605d02f04e04d0420670640401ce0a12021d71d51f838c3bc24e26e10c20200006608605908306906805b03002f00306100c05d04804500d0a91b326721920224e10d0d12721d109a0a31a721d1fe3a420200006706404005f05c00400e00c00504804500d10c38b1ba0a321a1fa3a420200007c00508707a05d05f05c00424a24f38b21900000e00c00600500307e07b00d08707a05d06706404003702f02604e04d04204804300b08307d03204704600a1d21d039124f10c26724d26e3b838d0dd1e026700003302e00b38c2673b826700007c00508707a05d21b2200a90a900003002f0032191ce1ce00000e00c00600500307e07b00d08705d07a05f05c0040a31a71d21d039124f1ff39c0a900005f05c06608707a,
0x1bb0e11de2f621f0fd0c52433a600006402108407d03c06306001a03f03b0190c32030fa0f62272f600006602f08707a08605908303206906805b02301408c08b08d05d05f05c00406402108407d03c06306001a03f03b01924e24f10d10827225a2183a61b32672f61141fe37909a27c1bb0c32030fa0f622724f00007e07b00d2f63a53b12f600007c00508707a05d05f05c08c08b08d01301000401501400f04804500d21b2200a30a53791143a639a3ac22a3a43a600000600303f03b01906306001a08608305903702f02607c00508707a05d08c08b08d1d31d03111e10db1ca0e21d626721b2203b73a62b611424821800007e07b00d1b32672f63a53b12670000060050030992181d009900008707a05d00e00c00600500307e07b00d2382020a91b321924f1a71d21d039139100000e00c00600500307e07b00d08108002406306001a03f03b0192191d21d03912660cd1061e131121900005f05c00400e00c00507e07b00d21938b0a321a1fa3a521900007c07a05f05c00400e00c,
0x8104b06306001a02302101404804500d04a01604904301001c01b0151b32182661b624a26c10625a31127c3a43a039f22e27c00008c08b08d05f05c00403002f00302111426721937909a2f61d127c1bb27c00006605d02f05905603521f3b51a010b21900000600303f03b01907e07b00d06306001a06105d00e00c0050640211d21d01e13810db21d21a1bb0a50c320326700008c08b08d00e07c07a00600500307e07b00d02a06105d00c06505e02703702f02607d0320860590832181141bd1d21d31d038121c21d3851d60dd0e20c61ca3b021800007e07b00d06105d00e00c00505f05c0043a521d21a0a339c21800008c08b08d03000308605908307d03205f05c00406605d02f1141bd1d11b409a10d1083791a021f1bd00005f05c03102e00406605d02f1bd37937821f1bd00008303208407d03c06306001a02f05405300f05905603502403f06706404009a27c3a610810a1061fd28f1e40e01bd1be0e11bd00002106706404007506c03a06605d02f086083059074078077069,
0x8307d03205605001702d02c02406706404004c04502704e04d0420f81a009b1011f02650e13941f41f000003702603002f00304e04d04204800b04904301001c01b0153112181d61d11f438d38e3921e80c100007c00508707a05d03702603002f00304e04d04204800b04904301001c01b01521b2200c11e229d3112181d61d11f438d38e3921e81e200007d0320860830590dd0e23bc3b321800000e00c07c07a00504804300b04e04603b1d21d338d3111e21e200008c08b08d05f05c00407c07a00503f03b01906001a0630210810800240641143791d33111e10db0c11bb2340c30c100006e06b0081000ff37e00008705d08c08b08d05f00407c07a00600500308303208407d03c06001a03702602f04d04b03606704006405e01f03f02d02c02406305c01609f09709939127e24f27c21b2200a339c1141ff3791d31d021810810a10624d1fd26b36f0e52480fc3832081ea37e1ff00003f03b01902106001a0633110a51e12031890db0c126238021800008002407c07a005085,
0x24f0e01e71e438d24f00004102c08808007103702d03604c04502706706404003f06306001a00c1ec1ee30f26a20a39427c0fc29508e1ad0f624f09c1a224f00001c01b01501408c08a08d01301000424f1e81a839111337c33f33624f00000b00e01505f05c03102e00404904301006806604d38330a0b70b931431335819439100008608305907407807706910d0d027430f00003601001504604804300b20a24f34038330b0d70b90b835624f0000020250ab0ac27c27c00001005101505a03d03800b24f34038330b30f0b933f17335517300008b08a08c11135733f38300008c08a08d05f05c00402a04804300b07e07b00d08708506811337c3383460ba33b34019734000000601208b08a05f05c06602502a03702f02603102e0040aa04604804300b08c08908d0b50b60d736b11133835718127c0ac0b208f09113b2980b02f22e011024f00008d08b08908c0271d911010e2bc27c00004904303e03801004e35835716235700003702603000306605d02f1d61d109a1f021f3b71f0,
0xb436534611330f00008608305903302e00b07400c01501400f07707505a00202508d08b08908c00e04604804500d10d38c0d030f1a21e32712ba08e0ab0ac1d911010e2ce0af0b02f72ba00008407d03c06306001a03f0fa0f61ad30d00001005c02e0660620342ba38330b30d30c18b2ba00008a02508d08b08908c00e04604804500d11337c34033f36b2ba0ac1d911010e2ce0af0b02f72ba0000040aa02a04604804300b08f0912ba1d92800b20b02e02ba00008d08b08908c02f02e11010e1202ba2ba00003703602d07d03208608305902105405300f05605001706706404005a05804101c01b01501408c08a08d01301000430f26a24f0f80fd1a020322b1010fc23c27c08e1731e81a829539111337c33f33617300003b01907507103f07306d02825526839729500001301000403f03b01938917325517300003702f02621e24f24f00004800b04904301001501400f38d38e1e30dc00003501a07406e0320880800710da0dc1ee0da00005905603505b04705405300f04804300b,
0x2a114e18600000b00e3570d730a0b730a00001503d03804804300b04e3570b935535616235700008d08b08908c00b11010e2b82b800000202508d08b08908c04c0450270460ab0ac1d911010e2f92ce0b024f0000140120092fa24f1da15015000000202508a0270aa08c08908d0b30b408e3460ab0ac1131d928d11034600008a00302508d08b08908c04c04502704638311337c34033f0d736b1501390ac1d911010e2f92ce0b015000008d08b08908c02f01001509113911010e1202b91400b11390000040aa02a07c07a00507e07b00d1d92800b21392e413900001001504604804300b38330b0d70b90b835638300006505e02701401200901001504604804300b3951da30f2fa38330b0d70b90b83562fa00008c08a08d00302502a03702f0260040aa04804500d04611337c34033f0d736b1502fa0ac0b209113b1402802e30b02fa00008d08b08908c03d03800b04804500d03102e00404e04603b11010e2f12f72c014014000008c08908d1d92fa1102fa00000202508c08a08d0b3,
0x2f22f114b14000000e04604804300b08c08a08d00c01500f01401200912b0b70b83561130e31a222a09c2dc1da18630512b00001c01b01501408c08a08d01301000412b1e82b21a809c39111333633f12b00001301008b08a08c05f05c00400600e04604800b04304a04501807c00a08708506804e04703f03b01908407d03c0aa3890d71113382800ad0af0b02f22822e512b12a19716215913e2ad12b00008608305405300f05a05804105605001705902d02c02401401200908c08a08d05f05c03102e00406630a0fd1a022b23c1010cf2652953462fa1731da38311337c33833718130a00002f02603702d04200c00f01401200908c08a08d05f05c01300401504603302e00b0aa04904301003602306606203406405e01f21e2ba26a20b3461501a222a09c1da30524f2b830a1132dc18633833628018b0b90b029a2e11441452e630a0000060120130100040ad0ae2dc2dc00000600e04504a04301604608007c01905f05c00407e07b00d0aa0870850680b50b70b828533d0b01862de,
0xb933f11111332632735f19935f00008c08a08d03102e00404804500d00e01502b0280130aa38311337c33f33733a1922e30af0b12a719200004602b0280130aa08501507e07b00d0b02ce2a711d0b12e419200002a04204103703d03800b0ba19233a33a00004c04508207b02704608708506806505f0282e72e90b011d14e2cd2e900008d08b08908c04c04502704611010e2f92ce0b030a00000a01401200901301000409a2001da38927100005f05c00427c3792f62f300002106706404003f00a01401200901301000430d2030fc1ad27c09a2001da38927c00008108002405605001703702f02600202508d08b08908c00e04604804500d30a2661011a021e2712f30ab0ac1d911010e27c2ce0af0b02f727c00001c01b01503302e00b03703602d1e82b238c27c26a27c00008e2f32f300004207707505a07420b2710d027100008d08b08908c04904303e03801004604e04d04203102e00412b11010e1402f42f30b014b2c02f300001201504804303d03800b04e04d0420ae0b1140,
0x8b08c08a08d0282a733f1111133102e000002201f07e07b00d08107901d2e22e413624700008c08a08d0130100043911130e333f33625000008307d03206605d02f0f830d21f37c00001301003102e00403403001237c10038938a25125100000a00900600500306e06b0082502471000ff10000002301408504b01301005b05304706706404005701e03508807106100c06605d02f07d03208608305902107807706905605001708108002403f03b01908c08a08d02502a04804300b0040aa0461ff10237e21825a0da1f13891e70e10a20d80e01ee27c21d21f0f80fd1a020324310126625533a38311337c33f36b1920ac0b22e02800b037c00005a0580412e919223c19200000202508508207b0270aa08101d08807906a00e04604804500d0b30b408e0ab0ac35f0b02ce11d2a618418533a0b70b837c35e33a00007202007306d02808b08a08c34832711133a00004804c04502700e04602b0130aa01508b08c08a08d06505f07306d02807e07b00d0880870782e32a40af0b10b82a7,
0x7103703602d06105d00c2512b21921ff10237e21825a0da1f11e71e30e10d80e038c1ee26a38330e39135f2f321d0d800005705004003901e07707505a3bd0f40f324035f0000020250ab0ac2e92e900033a39139100002103608307d03220320a0f830e00001301000430e33f33639139100001401c01a0170081a81ac0ef37c38300000202500e01502b0280130aa0b408e0ab0ac2470af0b12a739100008b08c08a08d06605d02f05605001703f03b01900202502711111315d0a22f321f1a01012553910b30b430e30e00000600e04604804500d08c08a08d0b50b70b80e335e11333a00005f05c03102e00405d02f04203a03003703602d08508104b05b05304700f06706404005905603508808007102101400202501500e04608b08c08a08d06505e02704c04902b06603407807006207406f03310038b38a24e26425210237e0a021826a0970da1f11e71e30e10e01ee37c20309c1a82500b30b408e0ab0ac2470af0b12e00b70b80e311111332237018b18c32a19200002b0130aa,
0x2f05605001702d02c02401030d1641ff10237e21825a35f0da1f10971e70e10e01ee2f321f1a01012652952bc30a1402b92f30000020250ab0ac30a30a00001501400f0020250272b21e338325008e0ab0ac2bc2bc00005f05c03102e05d02f06606203404203a03001301000403703602d04b05b05304701501400f06706404005905603500202502800e04602201f00d04c04508107901d08508207b0270aa10038b38a24e26425210237e2f038921826a2b20da1f11e71e30e10e03832500b30b408e0ac2bd27a0af0b02c42a41361642a616400005f05c03102e02f06606203401301000406105d08508104b00c05b05304706706404005905603527c10038b38a24e26410237e0a038921809721d2b20da1f11a209c1e70e130d0e030d00002302101408508104b06105d00c05b0530470670640400590560350880800711ff10237e21825a35f0da1f109721d1e70e10e01ee27c27c00002302108508104b05b05304701501400f06706404005705001e05905603503302e00b088080,
0xb02be0000040430462b72bb0b02bb00002502a0b40ba0c90cc0be1af00004b04702101403002f00308307d03201301000403603402306706404004e04d0421ff10237e25b25a1af35f0972711f01a41d11000f809a38909b1e90dc0e11f427100008508104b05b05304706706404005905603504103f02c2182b90da1f11e70e10e01ec37c2f327127100002108303208407d03c03f03b01906605d02f06306001a20330e0f80fa1a01af2b90d81400a622721f0f61af0000420360670640401af1ae0e11af00003102e00406605d02f1000a038a09721f3b71a000009f1ff0a11ff00002302101410237e21825a0da0dc2b900005f05c03102e00406605d02f38b38a24e10237e30e0d800008d08b08908c05f05c03102e00406605d02f0d811010e2f314010038b38a24e10237e30e2f300002108508104b03102e00405b0530470670640400590560351ff10237e21820330e0da1f138a1e70e10a20e037c14000002302101408508104b05b05304706706404005903508808007106605d,
0x1842a42a611d0cc00004904301003302e00b03603402335831518a2e00000252e00b40cc0be0cc00000f01b06105d00c06306001a20120521d0f620100005a05804103f02c0590560351f31ec0e01ec0002be14014000008307d0320dd0da0dd00000f00200e01502502b06101301000401408303208407d03c04204103706605d02f06505f0281e32bb1a00ab0ac2472e00af0b10b42fc0be12d33f3361a80f80fa23b21f2ec1400000040aa00e04604804500d08e0be33f28036b0af0b02e31a00002f31af1af00000e00506105d00c05f05c00424924c38b37c00010237e35f0971f02f300005f05c05d00c06905406206105605001702d02c02403001203603402303702f02606706404008307d03204e04d04201501400f01301000410038b24c26125e10237e0a01013890972651db1e91a41d609a0e10f81f409b2011a81e31af2be2bb2e008e0be33f3361af00000202500e0150ab0ac2470af0b12e02e000000e0b70c92bb00008d08b08908c02502804c04611010e2bb0ac2bd2be,
0x37e1f500005f05c03102e02f06606203401301000402302101501400f06402201f00d06105d00c38b38a24e26410237e38935f2b21e51e30c337f21d17c00006806604d17c23e3ac23e00004b04700a05405301301005f05c00405001702d02c08102402101501400f06706404005b05a04e05905603508808007108d08b08908c02502806505e02700e04602201f00d04c04902b03603402307807006207406f03327137c10237e25b25a25325938938b10126526636230e35f0971af2b209a0dd1e51e30e11ec2011401f50d40e01ee3830cc11010e2f02b70ac2bd2ca0af0b02c42ff1441462cf2bd00000400e04602201f00d03302e00b0490430100360340232b70af0b02c42c22f41442b700000600e04608b08c08a08d02201f00d0cc08e1a00b50b70b80e311111331a2e00cc00000203702f02601502b02801306106505e00600e04608b08c08a08d02201f00d02508107901d04c04508207b0270aa0850ab0ac2e924721e0af0b12fc12d2ca0cc0b50b70b80e311111331a2e00b4,
0x3791fe21f1020f82031fe00001402108307d0320360340231001f51ff10237e25a2732030a60971e223e27130e0f81f02301e62300000a20a60a60000971f01f000003302e00b04b04702101501400f01301000406605d02f0dd2b938c1e61e33772f60a621f1e600035f0971e223e2710c327300005f05c00404700a04e03b08507c04608407d03c26f38b25425625710a25700008708506905b06806604d08608305927327226f10d26f00005f05c06905406206105605001701301000403001203603402302201f00d01400f01c01b01506306001a0c52f338b0c337c26125e10237e10138935f2011db1e937f1e31e80db0c300002101401301000403001203603402306704006404e04d04206605d02f08307d0321ff10237e25a35f3890971db1e909a0e10c31f421f0dc0f809b0c30001001f52f31ff2f300005b05304b04702105905603505706408808007106605d02f0780770690740dd17c1f51ff2b910237e1e71e621835f0e00c20c31ee21f2430c50c500000f00e00a37c253,
0x2d08102407707505a07604c05905603508808007104103f02c07406e03206306001a01405405300f02b01307306d02800206505e0270780700622611010d42652662011f61b13993620fb2371ad2350f70db1a81e418f15b0fa31034734a0b334518c15b00000600e04604804508b08a08c02201f00d06505e02707406f03307807006204c04902b0b50b70b831b11133e34515b34f18318c37015b00003403604c04902b15b17f37015b00002502a00604604804308b08a08c03302e00b02201f00d03703602d0b40ba0fa0b50b831711133933e18f18f00003102e05f05c0130100040660620340be33733833618b0fa00008b08c08a08d02811111331031000000604604c0450270aa08b08a08c0b50b83212841112bd00002108108002406306001a01700808707a05d2032340f60ef2200ef00023e2bd0c30d80fa0d800006105d00c1ff24c1fe00002108407d03c01a01700807507103f1fe09f1022033bd0fa0ef2360fa00003000305f05c00406605d02f08307d0320210971d109a,
0x6805b0020060040aa3420b40ba33833b1962812870ab0ad28014100002502a00b0aa0ac0b228128100006505e04c04502704606906805b0520aa2e82e70b014d28728700005100d0aa05300f02a0690610540650600292862831410b21432ee28600006505f01406306001a08808007107306d0280700620780770690550520133491881a80f623734a18318c19836834200002b02801307507103f01201502201f00d04c04502702402301c06906805b0560510183be3472360b60b933e34418819634218800005905603508808007104103f02c06e03201400600e04604804508b08a08c02201f00d06505e02704c04902b03607807406f0330fb2372350f71a818f0fa0b50b70b831b11133e34531037017f18334f34f00003603402307807006207406f03318a18c34f31000002b01307306d02800206505e0270780700620fa31034734a0b334518c0fa00003403001203702f02604e04d04204804300b06306001a01c01b0151db3b71d61f415b0dc38d0db1e815b000069061050017,
0x8a08d11334f34f0000030020260250011cd1dd1c71c819d1c800002f06100c08707a05d03102e08608305905b05304700600e04604804500d0140120090130100040660620360340232440971d71d51d80dd38a1f80e21e734f0b50b70b831b1da38926426325d10220234f00000202505d03702f02606505f02b02801306603407807006201507406f0330be0b30b434f10224e24d20225d36c36718b18c0b932a34f00003702d03603402b02801301000401502302101401200902201f07e07b04804500d08508104b26a2633673890b91e51da31a31c31b19134f00007206b05705001e07707505a0f50f424015d00002302101401301007c07a00506706404005f05c03102e00408608305900f03602d06906105405b05304705a07306d02805605001704204103708b08c08a08d25723038b1fe10237e25a3890d80ef35f24409721b29d0fc37931115b0dd38a2182b21ec0e21e43b326a2611e71b13972be10120134f23b3ac2bb14111111315d24400002502a05f05c04804300b069,
0x8908c02701f0180aa02d02c0240b90ba36732718317e17631d32318519136b24d10e27a27927814724d00002502a04804500d04605f05c0130100040aa06224d0ac0b22e30b02de29727611a24d00006505e04c04502706204602b0280130aa2a527a2e711a0b02a724d00001502a02b01306505f07306d02807824d0b90ba36732632718332600000205f05c00403302e00b0661e80b330931431518124d00002201f07e07b00d08508104b1e831a31c1911e800008707a05d06706404008605a1d829d0e10ee1b119d00006406605d02f1020e724e1c70000360230660620340642632640e726300001200901500f04804500d01301000405b05304701405905603506306001a01c3891e80dd1da1e309a31b39a1e71a80e00f61ac1e800006605d03002f00303603402306706404004e04d04204804500d01400f01c01b01506306001a1d71d11e90e11f431b1e31e80db1e800003002f00303102e00438a3b71d139b09a26900003603402302101407406e03226325a26910725a00008c,
0x2a02b02801306505e0270613260f63801ac22e0f70db3883ac0d21e51e319e39e0e00e11011e71ec2652662bb10d19d1e831a0b90ba36732217b1e800004804502201f07e07b00d08508104b31b31a31c19131a00000201205f05c01301003102e0040660b30b63143513131811e800001409b1a832600003702d04d04b03606605d03002f00301301000407707505a07406e03201434f2692633891c726a26b24d1d73b71d109a39a2372400f709b1a824d00008608305905603508808007101c07406e03206306001a0140fd0fb2371ac0f70db1a823700002302101200900f05f05c01301006605d02f01406306001a04103f02c01c01b01507406e03207306d02805903508808707807706905b05304704c04502705605001704203a08400203102e0040300dd1e51da1e309a39c39a24e1a80f63802351ac22e0f73ba3aa0e03ac2752741e72bb3a710125219d0d31ec32624d1e80b330931317524d00001502a02b01307306d02807807106c04a04508207b08807906a08508104b08b,
0x1f41b00e01ad0f622a09d39e1b932a00000d04c02700f00c02504800b04904301005b05a04e05905603503f01c04a04501831b3211b91a20b439e31823f3ac0fb1ad16b31d27800006703c06306001a03f0de09b0db0f61ad0de00003702f02603102e00403606706404004e04d04206306001a03f3883b71d639b1c00e11f431e27909b0db0f61ad27900007a3091a627a31a27900001502a02b0280130b90ba32531e00000c05405300f04804300b05b05a04e05905603503f06305e0181b91a21e439e23f0fb1ad27a31f31e27a00001c08001301000408207f02b02516b16e31232e0b427a00004a04505605101806906805b31d31e19631e00008307d03201501404804300b00f23e0f822a09d39e1b930900002102506706404002b01306505e02707807006207306d02807507103f0590560350dd0d71bb0b40e11ec32532218c3273b31ed0e038800001c01b07406e03206306001a02302101400f04804300b03506706404005605001705b05304702d02c081080024086083059015,
0x4804500d08b08908c2e32c510e14500006505e02b0280130aa00e04604c02704804500d08b08908c2a511a2a70af0b02e72c510e2cf00001506603407807006207406f0330b114514611a2cf11a00000202506505e04c02708b08908c04804500d00e01502b0280130aa08e0ab0ac2a52aa2e710e2c50af0b12a715b00002a01000402602506306001a01c01b07406e03204300b06106505e04c02708b08908c04804500d00e01502b0280130aa2bf32a31a0b70b90ba31e3123671a308e0ac09d0f638022e0f73ac39e17b2a52aa2e710e2c50af0b12a70be00004608708506802b01308207b02707807006208807906a07306d0280aa0b014e2a72a61461852aa2aa00001501400f22a09d09d0000020060120130100040b30b50b631232a0000210670640400020060120130100041fe10237e25a39a1e80de1bb0e132a2790b30b50b631227900000e04604804500d02a02600c2790b70b831b2781d427900005b05304704d04204e05905603503f06306001a01501404804300b00f1e7,
0x6d0280782d82e82ed1332d800008b08908c08504e08407e03d10e1271262d02d000001000400202505a05804102604c04504602b0280130aa06505e02701508b08908c08504e08407e03d3120b408e3250ab0ac1f31a33a12791b332f2a40b02aa2a72e80b110e1271262d031200008504e08407f03e17417232f32f00005f00406406505e02703f03b01902d02c02406305c01639c0e73a82272653a13a10000090a11b737e1b700005d06905605001700902d02c02404c04502726f1b51c410237e1011b72653a727900005f05c06602f06100c08707a05d02105b04705305605001702d08108002408608305906306001a04103f02c01c01b01507406e03204c04502704804300b00201203102e01301000403009a39c26f2791d71d51d81b50dd0e21f810237e1bb1e71bc25a10139a26526610d0be3260f638023522e0f73ac3a739e2bb1450b30b63133511750be00001502b02806102502a04605f05c0130100040aa31a0b90ba36717b15b36b2cf0ac0b21450b029929711a145000,
0x3f02c05905603521e23c2350fb23c00005b05a03b05903505f05c05d02f03702d04d04b03604103f02c06901301007406e03207306d02805605001701401c03102e00404804306606203403d03800b04608504704e08407d03c0aa1b323f3ac22839b0fb39c1c726324e26a26b3802351c42bf39a0f73aa10116816b32731331718b1741723161ec14a0b02992d81271221262ad31600002502a05f05c00407e07b00d0aa0870850680ac0b22992a114e29900002502a03d0380aa04804300b05a05804108d08b08908c0512d10ac0b229b2c314a10f10e2d914a00004502708b08908d04902b07607304c07107807006206305e0180aa2f910f2d12d41301462a22d100002506d02807807006206505e08207b0aa08807906a08708506804502707607304c08b08908d0b408e0ac2d31ec32718c1852a52a613814e2f92d410f32700004c0450270aa08504e08407e03d03e2a417417232c2d300004608b08908c08504e08407f03e0150b02d810e1271262d02d30b103e00006505e027073,
0xb02d52c42c614929900008d08b08908c00410f10e2d52d500004804500d08d08b08908c0432c510f10e2d62d60001c42992990000020ab36b08e36b00004c02704804500d08b08908c2992e72c510e29900000e01502b0280130aa0af0b12a71c40000460b029929900007c07a00505f05c00404704600a04901004804300b06206101524d1d31a12ad39c1e026f38e38d25e32700000e04804500d07c07a00504704600a3a114a2352991b70b70b80be31b1d32ad1e029900005f05c00400539c3a11a11b70be3a100005d26f3b11fe1b514a00002d02c02405605001710237e2653b110119e3b100007c07a00502104704600a2350a110237e1b70be1d31a12da2ad1bb1e031329900008407d03c03f03b0190df0db1e12ad00002a02b0280130aa01502201f07e07b00d08508104b31a0b90ba2a70b12c42c614931300008d08b08908c02810f10e2da2da00006306001a06605d02f0db0dd1d70db00003002f0031d11b70dd1b700004c0450273a13a726f23500003702f02605a058041,
0x31231e3162ce00000e04607e0aa07606f04804300b08807906a0b70b827d32d31718527d00002b02801300e04604804300b0252cc1ec3111f827b0b70b82d33170b427b0000130aa01527b0b931627b00004804300b0151442c32df0b931e3121ec31114400000e04604c04502708b08908d04804300b0150af0b02f910f2c31442df0b931e3121ec3112f900004804508508303307e07b04d04b03608107901d02201f00d0aa2a017432b2a119013629f2df00000e04604804500d0aa0b70b82a014400002502a03002f00600500304704604808d08b08908c04904301002201f00d03302e00b0360340230ac0b208e1261d11d00dd1aa1220b02c310f10e2f42e22df1442f400000400b0aa00e2d52762770b712200004704600a02101502a04904301008508207b02703702f0260be2ad1e01bb31a0b90ba31817432f3231ec1d612600007c07a00504700a02100e01502502a04602201f07e07b00d08508104b2350a11b710237e0be1d31a12ad1e01bb31a0b70b90ba36b2990ac0b22d6,
0x8e14600008508207f02b03702f02617432f32e1d61ec2dd00004602505f05c03102e00406806604d0b02a70ac2de2dd14c2de00002b0130aa07306d06505f0280780700622a72ed2ec1462a700002a0b21c41c400004804507e07b00d08104b08708506806405e01f2c52c614912714e2e62e600007e07b04804500d08531c31b17412600004e04603b03102e00403703602d3273a126f31314a3ac22839b1c726a31300005b05a04e04603b07a03102e05905603506605d02f01301000407406e03207306d02801c01b0150020060050032991b323f3ac2281a639b0fb1c726324e38039a37e0f73aa22e3130ab2bf08e1d012631300004700a02502100e01508b08908c02201f00d04608107901d04c04508207b0270aa0852f42ce0be1262ad1e00b408e1bb31a0b70b91c431310e2da2e20b01362a42a617431300004804500d0462c50b031331300003002f00600500308608305904701508505a05804107506c03a1d11d01b70dd0e21aa2f92da2d827b0b114403e1271f31de2ce27d,
0x1492c400003002f0060050030140120091d11d00dd1da14632a10800008705d07c07a00508c08b08d04c0450271d81d329d24d23e1143a114a0be26f3a71b735300006105d00e00500c08c08b08d03002f00305405300f04804300b0860830591d51d21a224d1143a10be26f1fe1d137e0dd1b91e439e0e21b329d31300008b08c08a08d07c07a00600300504700a04904301000e04604804500d31311411334f1d31d01a12ad1e014620238e26f25c1870b70b831b1460000250150550520130690610543530b41080b915b36818718700005304705b05a04e06706003c25c27010925c00007e07b04804500d08706806502806405f02003703602d08508104b08307d03231a31c31b19119736c36a26a0d526c10810800001005f05c00401507e07b04804500d08708506830b3530b931c31b19735300006105d00c25a10220224c25d20200005b05a04e05905603500e01502a08b08908c04c0450270aa0490430100251b323f3ac0fb3801260b70b90ba36b1c42e610e2de2dd2a43180ac,
0x7406e03202b02801302f01b06106305e01839c39a26f1a838d0f624c26138022e1ac3b11010f73671a43ba17a17b14531f31f00000200601200504704600a08c08a08d05f05c01301000401406306001a04801c06105d00c07406e03204a04302f08108002404c04502708303003300b03502e01601b0b30b50b636b2d624d2021a12ad1e035111332739c39a1a826f0f638d3801ac24c0f738f1023b11a42663a70d117531531917a31900008c08b08d00504704600a02101301000400e02a06605d03702f02608207b04c04506505e0270870850681143a10be26f14a1a12ad1e03a70a110237e25a1bb3512db0af0b21c42d50ba2c61d71d62cb2c92ca14e2d600008d08b08908c04604c0252c410f10e2d50b02d62db0ac2db0000252d52da0ac2d500000e01502a08207f02b04c04506505e0270870850680af0b10b22da2d22c92ca14e2d200008608305903302e00b0530300560500170810800240e23151bc1751011ca2662c600004804507e07b02201f00d08508104b2c52c62c4,
0x3531083191b323f3ac2280fb3800f713824d2022ad1e03271132d51461261e50b70b90ba36b3511c408e2c40ac10e2de2a72a41151171691740902a613613f2e229e16a1b30000020060120130100040b30b50b63512d500001301000401432739a1a832700008c08b08d03102e04704600a03703602d01401c01b00200601204904304e02a03f03b01900e01501301000407f0aa08101d08807906a07206d02008008504a0450181140be39b2ad1e01c726326a39a1a822e1460b30b50b631836b2dd17417232f0ba1e12d52e60af0b129727f1361382eb1251272c713800008b08908c00e03b02201f00d03800b08407e03d0aa08107901d10e2d50af1182e229b2ae1362d500008c08b08d31914631f1143a114a29926f31900000504704600a02302101400e01502a08b08908c08a08d01301000402504c04506505e02724d2021a12ad1e01e531a0b70b90ba36b1c42c410e31f11335108e0ac2e72e82aa31f00005f05c01000401404804300b06001a05d00c06905401501c056050017,
0x22f00007c07a00e00c00521b21a1c232200001301000407c07a0051c81dd20239a21b1c21dd00008c08a08d00600500304704600a03702602d02c02406706003c05603502105308608305902a06605d02f04c04508207b06505e0270870850681131171c81dd34f2021d02ad1e02d51871a321e23c2330f90fb1a91ab31a0e20ba1d732132332219718700002106301a06706003c07507103f09f10237e2033bd0f60f923611700004704600a1dd34f2022ad1e02e82aa18718700002109f0a010237e0a42030a400002302101404904301034f2022ad1e538e26f25c18718700000e04604804500d0b70b831b2aa00000e01502a01301000402508b08908c04c04506505e02731a0b70b90ba36b3511c408e2c40ac10e2e72e82aa2e800008508104b23a23e23a00006706404005b05a04e03b05905603507406e03204608a08d02302101400e01502a01301000402508b08908c04c04500500a04708508207b02708107901d08007c01902201f00d01a0170080aa01b0fc15d1c809723c313,
0x10e16e00004804507e07b02201f00d0aa08508104b2a02a129f1492a000000e04604800d04c02704a04501801908002d02c02405605001708607b05106405e01f0690b70b835e32131d17716e18d10132432018218200000e04627a0b70b827827800000e00c0052491ff1a900004b04702100f04804300b25b1b939e25700004804300b07a2571f51ff39e10237e23e25a0c11a61f500006105d00e00c0051b323a22f1a934f23310227e21309f0971d51d21ff37c34f00008c08b08d00e00c0051141171c809734f1d234f00008c08b08d07c07a0051a91141171871c80971d334f1a900003000600500301401200906602f01301005f05c00408707a05d23310227e21309f0971a91d11d00dd2691da24e38938b2021d81a900004904301004d03608508104b08608305925a39f26f26b26c25c10d23300010227e27e00008705d07c07a00505f05c0130100041a91d81d309a39c39a1fe25a1021a900001301000432239a25a20210227e1a900002401c02302101406306001a22f22c0f6,
0x30014f14f00000207e07b02201f00d0aa08508104b27708e0ab2df2a129f1492df00007e07b02201f07901d08508104b00b0aa04804500d08b08908d29b2a129f1361492772f710f27700000200600403d03800b0aa03a0ab0ad27629b11629b00004804300b02a02600c22539e21c24a00007c07a00e00c00507e07b00d0a324924a21b21a3a53a500004b04702104c04502737e25b3b13a722500004604b04702100f00e00a04804300b09f0a210237e0a622522625b25339e22600006105d00502a02600c04b04700e00a04804307c04607a03302e00b06706404003703602d05a04e06505e05603503f01501405405300f02108305903002f00308508202708607b05102506906805b05f05c0041c80971a21d51d21d41f527e1a937e25b25339e23e3ac22923a1a639d0fc31126a23c23f1b03a80fb1ad0db1e31e41bb32a0e21d127830518231e16e1743233240b419631430500004c02704a04501802508002d02c0240020060040aa08b08908c32131d0b416e18d2a00ab0ad2dc276,
0x200601204804300b01408504e08407e03d00e01502a02b02801308b08908c03702f02609b1bb1aa09c2de31a0b30b50b632a31736b1a817417232c2d70af0b10b22ea10e2e61d61ec17400004c04508207b0270852c92cb1272e600008c08b08908d00d2e610e10f2d72d700000e01502a08c08b08908d00d0b70b90ba36b1c42e610e10f2d72de00003002f00600500308608304701401200905305605001705908108002d02c02406505e00e01502a04904301002504c0450270aa1d11d00dd0e21aa1da1bc32a1010e92662653a819014f0b70b90ba31e36b2dd3181c41ec08e0ac2a42de2d02dd00014f32b14f0001f83b31900000460b814f14f00000d04300b07606f04808807906a00202508307e03304c04508207b06608708506806505e0270aa35e31732d0b408e1850ab0ac32b2a42a618114e2a532b00008504e08303308407e03d04d04b03600e01502a01308c08b08908d07306d06505f02808207f02b08808707817417232b32c1901ec2df0af0b10b22cc10e10f2ed2ec,
0x25b0a20a439f2322310f50f722c06b00008708506824223e24200007807706902105605001703c03900803f03b0193bd35f2432030a40f20f02270a400000a0a22260a62000a200007706a04f05701e05605001702101d00707507103f03c03900819f0f12160f40f22122360f019f00000119f09819f00008c08b08d08705d07c07a00509e34f1001a61141171c80972542492291d81d32302300002292020c122900000c00500f00e00a24925337e24900004700a04e04603b06706003c26f25425610925400006605d02f1ce10237e0c11d71f83bc0c100006706404011715d0fc11700008507c04606706404004b04702100f00e00a06605d02f23e23a2290fc15d1c80972020a310237e25b2530c11d71f83bc22900004b02100f00e00a07c00507a06706404005b05a04e05905603507507103f07406e03204804300b06605d02f0472261c80973053a510237e25a25b25324a23e3ac23a21b1a60fc23c23f0fb2360f71740c138d1d71aa0dd1a600000a2dd1742ad1b8174000021047,
0x25e0000260140880800711a31a82950db1ee29500006105d02a02600c06301a06706003c04904301007507103f02302101407406e03207208108002407d0860830591de37e24c24b10625d10939f26822c1070e82660e41f836f3b80bd0cb0e20e60e400002f0860830593b51b436f0e20e636f00008303002f00307e07b00d00e00c00519e37627e1de0c61d13811d225709b09a1de00005d0560500170810800240840420860830591a51703871de22510123c2663620ed1c136f0e20e61de00000c1b20a83221de00003002f00307506c03a0860830591d11de0dd0e238738700002a02600c04c04502705d0052451020a824b3a723c3761a51a137c37600004308308404e04d0423760c60c71f437600004308306605d02f04e04d0422453760c61d71f431124500005d0051a531124537c0a81a124500005605001708108002407705a08407507103f2251010d423c2661f60ed24526824500004b04704904301007807006606203407206b01e07406e03202302101409f0a010237e25a,
0x7a00502302101403002f00339e2490e41d81d325e27e25a23322c28f1eb19e3a01d109a32609b3093a000000f01402105903506706404005605001708108002403f0840dd1b91a80e61bb0e00e13a022510123c2661be0ed3a000007a06105d02a02600c04c04502708403f04a04301608c08b08a08d0130100040251b624c24b3a723c0ed1be3a011b1111120e333f2d53653510b43a000002502a02c04604a04501832a11b3650b40ba1930d716d0b836011b00007a06105d00c08407d03c06306001a02f05905603508108002403f06706404037e1b624c36210a1061b40dd0e60e01eb1be0e11eb00007a00c08407d03c1dc37e1b61b236210a28f1c128f00003002f00303102e00403600f02201f00d1dc1d109a39b09b1c01b937f1dc00003302e00b00f0dd37a1b91dc0000420360670640401c11c00e11c100005f05c06201506906105405605001704904301301008108002408407507103f00407006c01238b37c25e2611022253b110139f38926623c0ed2682953750bc09a1dc,
0x8708506806604d02b02801301506208307e0330b70b80e33560b408e3700ac16c2a42a50b014e14c2fc0b11242ef14c00004604c02704a04501802c32a3010b80e332131d16d30100000402512811e3010b430100002302101405605001708108002408304203a03008400e00c07c07a00504704600a04804300b1eb39e3a02490a110237e3b125a23319e22c1012660eb2520ed23c0bd1b72db1dc1d21d32ad1e037b2db00005d00e00c07c07a00504704600a01402108608305903702f0260120151a50d41d21d31a12ad1e02bb1a80e61bb0e21d62b22db36b0b60b931a2db0002d22db2db00008c08b08a08d0040280251111123303350b42b20000ea09a09b3090d400008405a2b20bd0d40d31b10bd00008705d07c07a00501301000403002f0031d81d33890ea37509a1d12b22b200001403002f0031a80dd1d109a3260ea00006706404004e04d04205905603507407507103f26f25c1eb10c26e10b0ea2681eb00008508104d04b03608326c26b0eb1eb00004804300b08705d07c,
0x7b00d02504608708506806505f0280aa0c61d71d61d138638123c1d20c709a1f409b1e337722c1b237e25b2042620d51b91011df1c31ed2fe26526637d30111218910033a34d15228b0b30b635636b1c43712892f72f81970ac0b014e2a914e00003d03800b0421f928b3552f516128b0000150b915215200002502a03d03804804300b04205b05a04e0260550500110120620b40ba35535634d16119516635c0b616c19c34d0002bf18918900000c1b21ff1b200005300f07507103f05605001704a04301602d02c02408b08a08d02b0280130252042620d51b91891ed2fe10137d2653011122d514c12133f34c3670b418900002a02c0140620250152920b40ba16d34c13216816c0ac2ff0b112124712100002801304c04902b0462fc2ff0b02ff00006201c01406306001a0aa1241231212ac12100002b0280130150623670b916c29208e13229200002502806505e0270aa00e04604c04902b0620ac2922a50af0b02472ff12429200000e04804300b04902504c04506505e0270aa046,
0x1702d02c08108002403b01903703002f00308608305903606706404002201f00d07507103f04d01501400f04a01604c04502701301008b08a08d02504804303d03800b04205b05a04e03102e0040260550500110120621002491a933a37e2042032001013782652662551d61d110d09b1c02620e137f3b31ed1f41e337d3843771523011122c80b435635516119533716634d35c0b616c19c25500008207b08508104b07a08808b08c08908d07206d02003d03800b00202501f06505e04c04502702406906805b05605101837136436628b19115516510f11034834d35508e0ab0ac2b32ca2c912f14d2c82c800004205b05a04e05505001101c01416119535c16b1682a334d00000201204804303d03800b08207f02b05b05a04e07a0550500110b30b635635537119515535c37100008306605d03702603002f00302700e00c00508404e04d04201501301000402301404b04702105300f05605001707507103f02d02c08108002404a01608b08a08d00201204308207f02b00b04804507e,
0x2b309a09b3771bb1e337f09b00002302101402d02c02405305605001722c1f11ff2bf37e26520410122c00003002f00303302e00b1f11d10dd37a1b21f100004804300b02201f00d08508104b09a09b1b237b37f1f11f100000f1b21b937e1b200005305605001708108002408608305902102201f00d01501400f1ff37e20410126610d2b309a09b1bb37f1e32bf2b42bf00003002f00303102e0041d10dd3783a62b300003102e00402102a02600c07106706404004e04d04204c02704a01608a00e04804300b08b08c08908d04502504602b02801301509a09b09d3782621bb1d41c11df1bf0e11f438437d3011122d52b30b70b814c35610f11008e2b40ac2470b02cc0b12b400002b02801301c01406208b08c08908d01f04502f08508102404b04702107e07b00d06305e01801a0170080aa06105d00c15234c36733f16b16816c29210f1102a32b32b415314912f1422e42a229e13a2b300002503d03800b04204103f02c0140b435534c16118e33f16813112134c00005302100a056,
0x2e32862843441481421471781942ab14700008d08b08908c00e01502a02b02801311010e2c40af0b10b22fc1ea0000130100040253be3360b426b00008508104d04b03608608305926f25c26c26b10d26c00002a02605f05c00406704006406502700c02302101402d02c02404904301006305e01804e04d04207507103f07406e0321020a11a91fe1ff24b39c10c0ce3951fb1e51ea38e39326e2681070a80a51a900008706106605d07d03207807706900e07c07a00600500304704600a07e07b00d08608305903702f02a02600c24222021d21f0f80fd2432db09b3b92441d21d31d02ad1e02023810e60e21d625b1020a11fe1ff24b3b83b900008508104b04702106706003c1e926f26c25b1ba10925b00004904301003603402306706404003f03b01938e1e90e11e13920a137e3741e900008707a05d1d81f83b93b900008c08b08d08705d07c07a00504b04702111427e25a14e1d81d31b637e25b09b25522c09b00007a1fe1b61bd1b600001301000402101501400f02201f00d203,
0x2a02b02801306505e0270610fc23c1b118839c0ee14134210e0b43383301810ad2c40af0b10b22fc2ca12d18800000200603003102e0040aa0ab0ad2f01292980ad00001402501301005f05c06606203400200603003102e0040aa2801a81880b433633818b2810ab0ad2f01292981880001ea28128100008608305903702f0260e225b1d625b00002502a05f05c0041880b40ba33828128100006505f02834918818800006301a06706007507102403f07406e03208407d03c08608305905a08207b04c04502706505f02800202506906805b0f60f923620723c2080f710a3ba0d23bb3ae0e21ec1b13962800b30b408e3443490ab0ac1961ea28728000008b08a08c11134f34f00005f05c0020060040aa08c08908d3383510ab0ad2f028011028000001502a0130100041ea2810b90ba35114735100004804300b06906805b33b28119628728100007306d02806c07107807706902201f04800d04c04502703604b04702102d02c02400f06806604d03503201a0aa34a1c417617e1982e2,
0x13429e0ad00001301000401c01b01501400f06306001a20139a22e22a0f61fb00000c05405300f0560500171fb37e25920110120100003302e00b04e04d0420670640400dc38c26f26c26e10c0dc00004800b04902302106706404003f03b01904a04301602d02c08108002405804107707505a08207b07607304c05405300f02a02600c06505e02701301000401401c01b01506306001a1a926c38d38e2491e50e11e138f26526636225b1f31f63963990a10ff2591dd21c20138539a1a822e0f625b00006706404005a05905603507507103f00600e04602201f00d03302e00b0340230360490430101883ac23a2480fc34f23c1b12370fb1dd23618c0b50b70b833e2bd33918a17f3581dd0000020250b408e0ab0ac1ea2bd2bd00002502b01306505f07306d02807807006218b0b434734934a18c18c00005f05c01301003102e00406606203433833633718b18b00004800b04904301002137b2bb34f18822f39f28020318800006706404005a08608b08908c02505f05c00406600e015,
0x6105d02a00c04c04502706703c06306001a02607507103f07406e03202f08608305905603508108002437e0a124c24b3941091061a32681071fd0fd0fb18c23438039400006706404004e04d04207426f25c26c10c26e3b40d03b400006306001a0f636237e0a70a136200005405300f05605001702d02c0242590a51021013622653620000a10a50a500004901002302101401c04a04301608108002403f08426c38e1e51ac38f2662083622800d336200000c06105406706404004905605002308108001f00d01406306007406e03207306d07507103f08405a08608b08908c02505f05c04804307806606906805b07206f02203302e00b02102d02c02405d06200e01502a05505201000402b02801308207b02705304f00701b07a07900101a0170080aa39a39c22f26f24c2610fc38e10237e10123c1e526526637f36234f1a80f62360f73aa3ac2682bb2250d31ec1b10ee14134210e0b40ba33833033b18318119634e3150ad17918d15415c2c40af0b10b22a82972fc2cb13512c,
0x2bb0b50b73ac23a0fc23f0fb2360f73262f00b232600000c07c07a00500304704600a06605d02f08608304904301002302100600e06706404005b05a04e05905603507507103f07406e0320141d21d31d02ad1e032220225b1d71f80e20dc2491fb0ad3b438e1e526b0b50b726037b34f0c93ac23a0fc23f0fb2360f71a82f00b21e000004804303302e00b37b37a3ac37b0000670640400e323a1040fc1ea23c0b20b200002c01b02600c05805402a05605001725f24b26010126000000d0aa00e01502a02b0280132830af0b10b22ea0b200006301a06706003c07507103f07406e03204804300b01201502505f05c00406222d0f60f923623c0f73ac37b34f36226b3be0b60b90b431a33815c26b00005b0530470590560350670640400141ab3ac23a10422d0fb0fc34f1a838023c18c22d00004804300b01405405300f05605001702102d02c02437b34f1a81ab3942592f00a81021012032652811ab0000a10a80a80000670640400fc28123c28100000208c08908d0ab2f02dc1102f0,
0x401c01b01506306001a39c37526926438939a0ea22e0f637500006602f08707a05d2012441d71d81f83bc3b43b400007c00503002f00301401200903102e01301006606203408707a05d05f05c0041f521b09a23e1d10dd1da1ac38a3892022641d838b38b00004804300b08707a05d10025424922939e1d82441ac00008707a05d05f05c0041ac1002542492291d82443791f51f500005f05c05d02f06606203401301000403703602d06706404006306001a07507103f01c07406e03207306d02808808707807706901500f02302101401200904804300b05903505605001704203a03005b05304708432639c37526926f24e26410237e38939a26a22f0ea0fc0f623c2361ac0f73aa0db3ac3ba0d22752741e31e51da39e2350e01012521e719d0d30ad1ec1881ac00006602f06100c08707a05d08608306906804800b04904301002302101401200900600e06706404005b05a04e05905603507507103f07406e0322441d71d51d81f83af0e23b42021f738d38e37b2601e51da26b34f,
0x600500306505e0271ff37937e1d01703851ec1ff0001f83b31ff37e3b300006605d03702603002f00306505e0271d71d61d13851d600001c01b01501400f06306001a22e22a0f601b00006706404005b05a04e05905603501c01b01507507103f07406e03206605d03702603002f0031002490a337e24a23e3ac23a0fc23f0fb22e2360f729d0df3781d71d61d12480df00003102e00400a0dd3781b837800006605d02f04e04d0421d71f41701f400000c00600e04604804500d08b08a08d04e04708407d03c1a211118c0b50b70b835e1123171b01aa0df0df00000d04300b03002f00308608305900202504c04507606f04808508807906a08207b0270aa31b3171d10b408e0dd0e20ab0ac1902842a432d1271852a631700008b08a08c11123011100000600e04604804500d08b08a08d0b50b70b832b35e11232b00008705d07c07a0051d81d329d29d00002a02600e00c00508707a05d1e038b21c21a3b43751002542490a32291021d829d22523e37500005f05c066062034013010,
0x1808a02d02c08108002402f00e01900504804300b04904401106202504c0450270aa08c08908d04602b0280131bc26220322b09c0fc0c43800fb3823361132d510b2652661ca1fd3670b70b82aa15715135635b0b408e15c0ac0b12ff2a41100b02ea2ff00001502a02b0280133680b90ba36736700031a36836800005001705905603510110b3b010b00002d02c08108002404205505202b0280130582652661ca20b17136836716036800006201401c02508c08908d04c04502702b02801304615c15815a0b117108e0ac2ff1102e72ea0b017100003d03800b0420253551711311322ff0ac17100001506305e0180aa01c0b111a2c42a21190b100006201c06305e0183412070a531a33615c15a34333600002b0280130100040253473360b43360000020120130100040b30b63360a500001502a02b0280130b90ba34720700000604601904a0450180b50b82aa15734134100006301a06706003c07507103f0560500170240f60f90a523610126220726200023a10410400005f05c004,
0x2e0040b32d517533717500008608305902105b05304700205f05c0040610dd0e21bb2571e731a0b32d52c633817b25700002a06106505e0272e831a0ba17b34531a00008705d07c07a00508c08b08d04804300b06706404005f05c00406906105405605001708108002408607707505a1d81d329d37923e11411123339e0e322f2492600fc39c23c1fe2612b223537e1011b72660de1e80ee30932a2403ba0d238830900002a02600e00c08c08b08d08705d07c07a00505f05c00421c21a01b0df1140721d81d337921a0000130100040df39a0df00008608305905b04705400f02105300a01401200908108002406301a06706003c03607507103f0721d60dd0e21e71e41fd1002490a30df3b337e1043781bb1bc1b83c010b1da26609c1ca0f60f920a2360c407200001301000401200902302101404c04502705d06703c06306001a07507103f07406e03202f1fb39a2f03b31ff1043c01da1e53842ff37e1b51091062681073b61fd1fd00002105405300f06706404007205905603504a,
0x1700202506505e02707306d02807807e39e3ac23f39b0fb26a24e23637e0f73aa1aa2741012aa3300b30b434533534a1832aa00000600e04602201f00d08b08a08d02404a04501806105d00c03f0b50b70b833e31033111217d2aa31d1d51ad3112aa00000b04c04902b0253313700b433100005d00c06906105405001708108002408608305b05a04e05905603507507103f07406e03200600e04602201f04804500d08b08a08d04301004c04902b02526024c26137e10126610d3b73ac23f0fb2360f71b907e0b50b70b833e1aa31b1123103583700b407e00003603402306505e02703302e00b02531018a3453390b43100000471f41aa0dd1aa00000202506505e02707306d02807e07b00d0880870782b23300b30b417b34534a31c19907e00005f05c03102e00406633833033718133000002a06505e0270280610ba34533517b17b00006105d00e00c00500f1d51d21b90de1b900006605d02f03600e00c00500f2350e32b22571d73b71f41c017531a1d21b90de3b7000002030031,
0x2707306d02806607807706905905203134534a18119834b19800000600e04602201f00d08b08a08d03603302e00b06105d02a02600c02508107901d08207f02b0b50b70b833333e31011217f3173391d51d40b418423732e23700005f05c00439c1da1da00008608305905b04705405300f1d60dd0e21e71e437b37b00003002f00500308608301401200904705405300f06105d00c05b05a04e03102e00405905603507507103f07306d02800600e04602201f00d08b08a08d04301004c04902b0251112aa1d11d01b70dd0e21da1e71e43b326024c23537e23e3ac23f39b0fb2363aa1830b50b70b833e3103171123583700b41da00002506505e02707306d0280782b233032a0b433434534a18318300004804300b05b05a04e03102e00405905603503703602d07507103f02506505e02707306d02807839e3b33ac23f39b0fb26a32b2362b23303aa32a0b433434534a1833b300004804300b05b05a04e03102e00405903503703602d06605d02f07507103f07406e032077069056050,
0x4004904301008c08b08d02108705d07c07a00521e23c0f80fc22f39f11420337e1b41d81d31b60f800008302f0c62b61b41b400003702606404004904301002102d06605d02f06706003c30906511221e23c0f90fc23a39f20320937e0a12b624e1b41090dd0e50f900008c01301000406706404005b05a04e05905603507507103f07406e03200600e04602201f00d02108b08a08d03603302e00b02a02600c02508107901d07d02908207f02b01501400f37b11411123339a23e3ac23a1002490a339d0fc37e23f0fb2360f718c1aa0b50b70b833e31033317911217f3173391d40b418432832e1e311200006706404008c08b08d04805b05a04e03300b05905603503703602d07507103f06505e02707406e03200201205f05c03102e00406804d06604904301022f0fc23c37b1141111da1002490a339e37e23e3ac23f39d0fb26a2363a80f71aa2370ba0b30b633833719418135806500000d02702a1983333340ba0ba00002505f05c03102e0040661980b433833718119800006505e,
0xc821600002101d00726c07a21201d00007706a04f26c0f121621600008807906a26c0f121721700005d07a0fc07a00026c07a0f10f100021406c1cd07a07900126c24620f07a00008707a05d21406c1cd26c07822024605d00007807706905701e05605001702101d00726c07507103f03c0390080f12430f40f22122360f007800002600102d02501d26c04003901e20e2140f315d21400000300106c06a00226c20d2110f106c00026c09619f19f0000961cd1cd00026c09609600004904401102107506c03a03c03900809e07c09f10237e25a26c11724206b0143a23bd35f2032240f026c00001400903403001207807006207406e0322212222320f70140000490440111170fc23a22f3a21170000670640400fc15d0fc00004804300b06706404000e00c07c07a0051c80970993b937527e25a26c21a0f921b23e0f837b23339e22f2492600fc2351b709a1d21d31c207c00008c08b08d08705d07c07a00511437b1d61d81d30dd09a1b63a637e37b00003702f02608307d032067064,
0x5304f00709621607d1cc21600007d21719f1cd01d0c007d00008619f1cd217216]

theorem tm_126d : ∀ v, v < 24 → (Tm 0x126d).testBit v = true → v < 3 ∨ (7 ≤ v ∧ (0x126d : Nat).testBit (v - 7) = true) := by decide
theorem rm_126d : ∀ v, v < 24 → (Rm 0x126d).testBit v = true → 3 ≤ v ∧ ¬ (7 ≤ v ∧ (0x126d : Nat).testBit (v - 7) = true) := by decide
def desc_126d : descOK 0x126d d_0x126d_d3 d_0x126d_d4r d_0x126d_d4k d_0x126d_d5 = true := by decide +kernel
def cert_126d : checkRef 12 12 4095 255 961 140 (fullMask d_0x126d_fmask d_0x126d_d3 d_0x126d_d4r d_0x126d_d4k d_0x126d_d5) (inputs4 d_0x126d_d3 d_0x126d_d4r d_0x126d_d4k d_0x126d_d5) d_0x126d_chunks = true := by
  decide +kernel

def d_0x12cd_fmask : Nat := 0x80808b000000000000000000000000000000000000000000000000000000040004046e000000000000000000000000000000000000000000000000000000000000001c00000000000000000000000000000000000000000000000000000000000000000003cffffffffffffffffdfdf7ffeffbdffffff
def d_0x12cd_d3 : List Nat := []
def d_0x12cd_d4r : List Nat := [0x20038,0x200038,0x400038,0x800038,0x100058,0x918,0x100118,0x9018,0x21018,0x108018,0x208018,0x408018,0x120018,0x420018,0x168,0x800068,0x928,0x40128,0x20828,0x200828,0x400828,0x800828,0x21028,0x41028,0x801028,0x208028,0x408028,0x840028,0x900028,0x948,0x40148,0x100148,0x20848,0x200848,0x800848,0x801048,0x120048,0x900048,0x40908,0x400908,0x48108,0x108108,0x408108,0x420808,0x820808,0x240808,0x840808,0x49008,0x409008,0x421008,0x821008,0x841008,0x248008,0x920008,0x800070,0x100130,0x400130,0x200830,0x800830,0x208030,0x408030,0x120030,0x420030,0x840030,0x900030,0x40150,0x100150,0x200850,0x120050,0x420050,0x840050,0x40910,0x400910,0x48110,0x108110,0x408110,0x420810,0x820810,0x240810,0x840810,0x409010,0x421010,0x821010,0x841010,0x248010,0x920010,0x960,0x40160,0x100160,0x400160,0x208060,0x408060,0x900060,0x40920,0x400920,0x48120,0x108120,0x408120,0x420820,0x820820,0x240820,0x840820,0x409020,0x421020,0x821020,0x841020,0x248020,0x920020,0x40940,0x400940,0x48140,0x108140,0x408140,0x820840,0x840840,0x409040,0x421040,0x821040,0x841040,0x248040,0x920040]
def d_0x12cd_d4k : List Nat := [0x39,0x59,0x69,0x71,0x198,0x8098,0x400098,0x318,0x1118,0x20118,0x800118,0xa18,0x40218,0x1818,0x80818,0x44018,0x28018,0x60018,0xc0018,0x140018,0x440018,0xc00018,0x1128,0x20128,0x800128,0x8828,0x100828,0x28028,0x808028,0x60028,0x440028,0x600028,0xc00028,0x8848,0x28048,0x808048,0x60048,0x440048,0x600048,0x388,0x10188,0x800188,0x400288,0x8888,0x100888,0x18088,0x500088,0xc00088,0x20308,0x1508,0x800508,0x201108,0x30108,0x220108,0xa00108,0x60208,0x101808,0xa808,0x88808,0x7008,0x602008,0x444008,0x38008,0xa8008,0x70008,0x150008,0xe0008,0x1c0008,0x540008,0x700008,0xe00008,0x80b0,0x4000b0,0x1130,0x20130,0x800130,0xa30,0x800430,0x1830,0x3030,0x18030,0x28030,0x808030,0x60030,0x140030,0x440030,0xc00030,0x20150,0x400250,0x1850,0x8850,0x28050,0x808050,0x60050,0x140050,0x440050,0x600050,0xc00050,0x390,0x10190,0x800190,0x400290,0x8890,0x18090,0x808090,0x500090,0xc00090,0x710,0x20310,0x1510,0x800510,0x11110,0x201110,0x30110,0x220110,0xa00110,0x402210,0x60210,0x440210,0x1c10,0x44410,0x3810,0x101810,0xa810,0x88810,0x7010,0x2a010,0x222010,0x602010,0x80c010,0x444010,0xc04010,0x38010,0xa8010,0x888010,0x70010,0xe0010,0x2a0010,0x1c0010,0x540010,0x700010,0xe00010,0x20160,0x800160,0xa60,0x400260,0x40460,0x1860,0x8860,0x28060,0x808060,0x60060,0x440060,0x8001a0,0x4002a0,0x88a0,0x180a0,0x8080a0,0x20320,0x1520,0x800520,0x11120,0x30120,0x220120,0xa00120,0xe20,0x402220,0x60220,0x440220,0x1c20,0x5420,0x44420,0x3820,0x101820,0xa820,0x7020,0x301020,0x2a020,0x222020,0x602020,0x80c020,0x54020,0x444020,0x38020,0xa8020,0x888020,0xe0020,0x2a0020,0x540020,0xa80020,0x700020,0xe00020,0x88c0,0x20340,0x800540,0x11140,0x201140,0x30140,0x220140,0xa00140,0xe40,0x60240,0x440240,0x1c40,0x44440,0x101840,0xa840,0x2a040,0x80c040,0x444040,0x38040,0xa8040,0x888040,0x150040,0xe0040,0x540040,0x700040,0xe00040]
def d_0x12cd_d5 : List Nat := [0x4b8,0x12038,0x90038,0x200498,0x104218,0x210218,0x810218,0x408418,0x210418,0x2004a8,0x820a8,0x840a8,0x82128,0x84128,0x81228,0x84228,0x90228,0x210228,0x810228,0x900228,0x820c8,0x81248,0x84248,0x90248,0x24b0,0x204b0,0x2004b0,0x820b0,0x840b0,0x2040b0,0x82130,0x480130,0x81230,0x104230,0x90230,0x210230,0x810230,0x12430,0x102430,0x210430,0x410430,0x92030,0x812030,0x490030,0x24d0,0x204d0,0x240d0,0x840d0,0x104250,0x90250,0x810250,0x12450,0x102450,0x410450,0x92050,0x490050,0x2004e0,0x810e0,0x820e0,0x240e0,0x840e0,0x82160,0x84160,0x480160,0x90260,0x210260,0x810260,0x210460,0x92060,0x812060,0x490060]
def d_0x12cd_chunks : List Nat := [
0x7803903306c06507207106306005702c05104a01d1140d710e0f116c1a61e70d00f91b423219d1830e20d000006005702c06105e03b07206307106f0540800f81b423210219d1cd0d80d000003b03505104a01d07106f0540f70f81cd0f800006c06505e07207106306005702c05104a01d1e70e31830d31cf1b40f81e700006c06501d06105e03b05b05700c10810f1d50f100003d07e16e1a80d70d700008508408606c01d02c0650f11141e710816819f0d01e700003306c16c1a60d41e700006c03102103403302a07c0790280f10f31e01e316c0d41c21c82300f100006501d06902006c02702405b05700c03402a04503306105e03b07006d04604804703d10810b0f31d41d51c81c910f2311e70f300006501d03306c0f10e316216c0f30f100002c06515b1680f10f100005e03102103402a0470450330460430281e01e31e416c0d31c21c81c922f23500006802f06e06903004e04d00f0fa0ff1be23400006802f06e06903004e04d00f0e40e918b23300003305e1a616c0d3232,
0x1e600003102103403302a06501d06c06902002702400c07c07502506606400202d02c0031c21c823010810b0f31d21d422d1ab1af0920931d400003102103403302a07c0790281e01e323023000006c06501d02406005702c03402a04503307006d04606105e03b04804703d1e60f90f31b31b41e31e42311021cb1e600000303402406005702c06105e03b07106f07e08005405203c03d03602d07c0750250f81af1b31b41021641cd0de0f41e61da22d1e600003501d06105e03b06005702c0d00f10d72320f71021b40f700003d07e1a81640de23200000302406005702c06105e03b07e03602d03d03c03407c0750250d70f81af1b31b41021a80de18619820f0d700003306501d06c06902002c03d07e07703801f01c0071a610810b19f0f11a80fd1ac0920930f100003306c01d02c06806500801f01c0070d71a610819f0f61ac0920930d700006c06501d00302406005702c06105e03b07e03602d03d03c03407c0750250f91af1b31b41021a80de18619820f0d700008508408607e,
0x8206800806c06501d01f01c0071111120a711b1260bf0c208813c0c900006e06907d0780300820c90ca0a01260a000006802f06e06903000f0e40e916a23500002c03d03800803b01d03501f23515b1640df0e10d916b0df00006c03102103402a0470450330460430282350ce1e90d418f19519622123500007306407a06b08208107205d05601617b19419e08a2081e900005e07207106306005702c05104a01d0f210b1e91d710710b00005e07207106306005702c05104a01d1e62350f21e91d710723500003306005702c06c06505104a01d07207106316c2351830e30e219d2350000330820810721e610b16c2351e719e1e600007702f07803008007d05304e04d00f0fb1001031be0fb00003306005702c07207106305104a01d0f71d41e60f91b40f310b16c2351e718319d0e21e600006501d06c06902005e05b05700c10810b0f21d510b00006c06501d0f90f80f900006005702c06105e03d07e07703803b03501d01f01c0071b415b1021640e70e117708a08b0f30000ce1e6,
0x7306407a06b08100c07607400501301000406a06601202101f01406103b05408408308508205e07217b19419e08a08b15a17f0ac21718509118c0ec1650a01ff09f1111260b10a713713700003803500806600207106404906f06b03a05004b0180a00880be13b13f12514e1ef0a000007e08007d0530540de0ed1650de00007206607702f07d07803000f23517116916b0e50ea16a16900007308207a00c07607400501f06105e03b05403803500806600207106404906f06b03a05004b01817b19408a08b15a17f09116b0ec1650c90ac09f0a00880be13b13f14e1ef16b0000a01320a000005105e0720710630a10a21560a100005102004e04d00f1ff0a109f14909f00001f01c00713c1ff1ff00005a0770810740570ab0ad14713200002101404504101f04303e01013214a14b1ff1ff00006806c02101404504101f01c00704303e0100bf0a00ac0b213214a14b13c1ff0ac00000c02c1271280a00a000006800806c06501d01f01c0070bf0c208813c0bf000085084083086074,
0x7703801f01c0071071d719f10f0f91a80fd1ac0920f10f100006c06501d1071081070000f90930f11070f100007702f07803008007d05304e04d00f10910d1101de10900003102103302a00303402406005702c07c07502506105e03b03d03602d07106f05407703807e07803908004e04d00f1c01c21c81d42301071d21d61d722d10f1b81e80fd1010f41be1c000005104a03b03501d07106f0541071061e810700007702f07803008007d05304e04d00f0e50ea0ed18b0e500002406005706105e03b04803102103402a04704503307c07502502c00303d03602d03807e03901f01c00700a00900604e04d08007106f05407006d04606c06902000e00c00501b01a01501405f05902607702f07d07803000f0f91af1b31b41021cb10b1e01e31e423022d1d21da10a10e1d11d91de0f41cd2310fe1b01c01bd22e0df0da21f1e90ce0e50ea16a1c000006802f06e06903000e00a01501400f04f04c0130e40e923323518818a21f21f00006e06903000c04a1690de1370e923315a0da0da,
0x22b1c91cb10221f00003d03602d07703807e07803900a00900604e04d00f1da10a10e1d91de21f1d900007306408208107207607400505905600417b19e08b15c17f20512600003306005702c00106105e03b03d07703807e07803900e00a04e04d00f0730640820810720760740050590560041a60f91b41aa1b11021a810a10e1dc1de21f17b19e08b15c17f2051a800003104704503302d00306002c06103d07703801c00700e00a04e04d00f07306407a06b08107207607400508601301000406a06601207105406c06902002101f01408408308508206f05e07e07803903b03501d05b05700c1c00f11e01e41a60f91af1b41021a810a10e1d11dc1de21f17b19419e08a08b17f10811421718508f0900e616619c0fe15a0910ac18c0a01ff09f1111261250b10cb0c01440c000005e03b06105a03802101f0140ec0e618c0e600000f06c06902002101f01406f06105e03b1a40900fe18c1660ec09000005d01605905600403a0370192082051bc10800006005702c06105e03b03d07e,
0x6105e03b06d06702603d0e30e818117e1800ec22016e22000007607b06501d06c06902008105707300101506105e03b01301000403d05406e06802f08508408308600f07807415e1630e30e81841751600ec21716e16f0e40a111111211e0a60bb11b16000006c0a10a30a10000840830850ab1110c00c30ab00000805a02f06005702c0a80ab0aa1460ab00008206f07e07703813112f0c60c000006e06802f06c02d00303402c0240470450330460400250bf0c30a31411451331502020c300008105707600506802f06e06903000f00e00a07407300102e02b0041b51aa1b11260e40e91880c015c1752041aa00006c06501d07b07301c0e308b1790c000002d00303402406005702c05f0580250c021f1071d21d61d71a81af1b31b419f22c21f00007b07301c0f91ae0920931a800003102103402a0470450330460430281e01e31e41a821f0f91c21c81c922f21f00002d00303402406005702c07300107607400504604002504503304804703d06105e03b1af1b31b41aa1b11261d9,
0x6902005b05702702400c02c00306105e03b04804708508408604002507006d04603d03602d07e07703800906606e06802f2260e30e818118017d0ec19922411421c2221da09410a1a11a20fa1a100003d07703807e07803901f00f05a22416e10a10e1a516a0d122400004302804604002501501400f03d03602d05a07e07703800922121c18a1da0940d110a1a122400003102103402a04704503304604302816c18f19519622122600003202b01607b07a0220961092261e109600004401703f01107b07a02201f01406e06802f06105a03800807105406a06601204a04e04d00f04002507e07803904203e00b03701906f06b03a03102103402a0470450330460430281e01e31e42292281e11bf0fa0fc0ee1cd1b70f00941de22b10e2241dd1e20961610d522016c18f1951962210960000532330d50d500007b06c06501d0740730011610e51630e31750ab1ff16016100003102102a04704503304604302822016c18f16119622116100006501d06c06902005b05700e00502702400c,
0xf06e06903006806500807105406f05004b01800901c00702101404504101f04303e0101141630e31811801750ec22121e10a1dd1b915f1bf1a50ff1051e81a920121b15d11d11c0a113c12a14a14b1f51dd00008408308500f04100904204000d11111e11f11c1f911c00008408308504803604200d04404001801b01a01500c04303f0110c31110a912311d1f91fa14c1191f711d00008408308504803a03e01604403f01700300202402307407300104604002507d07702f03d2010c31110a91231201f61f813813913a2020c413520100006105a07e0770380350810740570c50c60a91470a900006f05407207106306105a0380a10c309c1551560c50c30000530330a409c13309c00001c00702101404504101f04303e0102010a113c12a14a14b1f520100008408308500f04103003903d03602d03a04404001811111e11f0ae0af13514812020120100006e06802f06105a03806f0660360370fa0fc1b91a30951b900007703807e07803900f00e00a10a10e1dc10a00006501d06c,
0x3000e01506e02101401f04e04d00f03803506800807106f05406c06501d05b05700c07407306105e03b05900405d05604301000a00900604803a03e01603f0170440400180030020010961a71091e01e31e41a10e50e40e92331d918818a1dd0d50d61cd0f51bf1a51be1041051e80ae0e31811750ec2052082061b611e1310a90981231201f61f81fa13818800003402a04704503303d03602d0460400250a109814f13315014820209800008508308607700807600507b08207406c06701e1130ba0b514312d13111b1f213100008508308604d00f08006c06902008212a0af0a111312b11e0bd0c813111e00007f04507b07301c04303e0101971792060ae00006c06501d05b05700c07407300105905600404303e01000a00900600f04103003904204000d03d03602d0e31811752050a12061b611e11f0ae0af1f91480af00001c00702101404504101f04303e01013c12a14a14b1f512a00008508408607b06c01d05b05702702400c07407300106105e03b04602802601303a037019,
0x5e03b06e06903006601501400f04303e01001f08508408603803506806500803d03602d07105406f06b03a05004b0181a81ca1c51ae1070922271091e01e31e41a71a618821f1660e519419e1670ec0ff0f618719c1bd2251a51141041051da1e81e221b1bd00003c03404804702101404303e01001f08508408603803500804604002503d03602d1f61981991861661bf2251a511410421c1da16600006e06802f06105a03806f0fa0fc16616600021f1e912021f00003102103304303e0101c21a62251a60000e521f1e918821f00007f04507301c07a02207b04403e0162260e51971791921632071a700007a02207f07b04504403e0161e11a71e522722700003102103402a0470450330460430281e01e31e416c22116c00003c03406603606b03a07106f05404804703d05104a01d04403e01600300202402307407300107c0750251f619818719319c1990e220708708913813913a1151f112000006105e03b03501d06005702c0ec0e11831f600007b03103402a04704503302f069,
0x2207f07b04506501d06c06902005b05700e00c00506105e03b03602d03d07407300108508408606e05302e02b00407106f05403803500801f0920931071a61091e11e521b0e30e818117e0ec2281b81640940e523317522a1140dd0dc2181e80951040971a509500004401703701906f06b03a07006503f0590560040820810722291bc1c709522a2231ea22a00007e07803903804e04d00f04303f01103504a02101f01407106f0540680650081010f51be15f1702280ef0f01df1e810522800001f08508408606806500805a0820810721a51141050db1ea17000003602d06b03a07106f05403d03803500802101f01404303f0112191f618619319c1640f51db1a51df22821b00003803506806500806603607105406f05004b0181041051db1e817021b1db00007306407a06b03202b01608508408608204303f01106806500802101f0140e517b1942191141722281051df2190000310210470450331e01e41a61a600007f02207b07301c03102103402a04704503307a081072082061,
0x8308607400c0781120b711b1190b012f00004a0710640490880bf0b713f0b700006105a03806806500805402101f01406e06903008408308603506600208207307106404906f08007504b0fc0f61cd22a09702e1df23510c1a90c51121230880bf0b613b14013f12f1fe1a900007400300c07e07803904204000d04811b1181190cb20012312300003305306e06f07207106306105a0380a11ff0a812c0a40a512f1560c50c50000081320a80a800003803506806500806f1041051a902e00006e02e02b00406f0380350080dd2181a909710409700003d03602d00a0090060380350081b81b60f500900003102103402a04704503304604302809518f19519621417000006903006e06802f01501400f0e50e90e40ae18a09500003307301c07a02207f04507b04403e0161591620e519717919208a0920931071a61091e11e516d21a15900001f01c00706800806406c06501d00300202402307407300107c0750250951ac08a0f61590870e308913813913a1731741751151f115900007a,
0x7f04507a02207b04403e0161a917919719216d21a22a00003402a03303102107c0790280e519518f2151a900003402a03303102107c0790281e90e512019518f2151e900001f01c00706105a03806806500808207306404907106f0540801ac08a0fc0f617b17a1cd0d809400006105a03803d03602d07b07301f01c0070770941ac08a0fc1b81ec1791770d20d200006501d06c06902005b05702702400c00300200105f0580250e30e818118017320e1ec00007b07a02201d06c06905b05700502702406105e05902605f05802502d02c00300200106e02f01501404604302800f00e00a07e01f03803506806500807106f05405308508308607400c03b03902007d07803003d0920931a61091e11700e30e818117e1800ec21200920e09417d1730e50e423318a2141a91ba10122a1a510410502e1e80dc1ec1130b70990a111b1190c70ca12e09400003302f12a12c0b809900006a05c08208107207d02f02807e07703803d03c03412f0a109909a12a14d1570c41ec0c61511ec000084,
0x1901b80091010f51c10d819c2160e30e817e18e1ec21a1a51041051e80f00a21120b711911a0b80bc12a1240c71860000820730640a309b0a20880bf1400a200002101401f04303e0101df1a52251a500007300107607400500409b13a1431eb0a200008508308605e06c0721130990a20a31300a300002402300300207407300107c07502508708911513913813a1f11ec00008206407407300106c06501d17b1750e309400003102103402a04704503301f00706105a03803d03602d07b07301c1bd0fb1c21c81c91591be1070931ac08a0940fc1b81ec1a91791be00009209309300007f07b0470450331be1e51e41091be00007b07a02203c03404804706607106f05404604002508003d03602d07e07803903803500804e04d00f0d20940921a61091e11e922a1bb0e51f619819918719c20d0d81b81010f51be1be00007306407a06b08208107206105e03b07106f05405104a01d07607400505905600407e07803901a01900e17b19419e0ec19c0e217f1082051011bb1bb00007301c,
0x4a01301000406d06702601501400f06e06802f04703d07e08005203c0550540480462101011c11ba0f020321318a0a30e41991eb0b30b41521541ed21300007300107607400500413a1431eb1eb00003604804703d02d02c0030460400251b821019917d20d21000006e06802f01501400f02802601303a03701904403f01707b06f07e0770380e423318a0a121012a1bc22902e09909a0b81341360c621000005a02f06005702c0b90b81460b800008508308611309909900004e04d01501404604302802601304804700f00e00a05307e08408308600c07403b03902007d07803003d0db18b18a2142101991ba0dc10112f1120990b711911b0c70ca12e0c700006e06802f05a08408308600c02c07407d0780300e40db1120b711911a11b0ca0db00003c03404804707902807c07502506005c03103d03602d07e07806305b04e08007006d04601d06c06900e00501b01a01504403e01603803506806500807106f04a08408308600c02c02f05305403b0390200e51f619819918621520f,
0x2005b05700e00502702400c06105e03b0030020010e30e818117e1800ec14b0941731ec14b00007b07a02206e06802f08208107205905600407607400514b1c51a010919f0fa1d01bd2051b114b00003302a03402406008107405702d00302c05f0580251c81a61071a81d21d61d71b51af19f22c19f0000810570760740050590560042271071a81d81d31a01b51b12231a000007e03803402a03d03602d03307702f07803008007d05304e04d00f0fb0fd1c81b82130550a11ee14b12c0c40ca0cd14914b00007714b0ad14b00007300108105707607400505905600413a1471431ee1ee00001c00702101404504101f04303e01013c14a14b1f514b00005505404802d02c00304604002523319b17d20d05500008207307106404905104a01d08007d05301f01c0070330770880bf14013f0c10cd13c12c0ad21300003506806500805408107208207307106404906f05104a01d07e0770381a51041051e81ea0c72130880bf0b714013f1360c10c612a13600007803906305b04e00e00a,
0x4a01d08007d05302a02301c0470450330460400250880bf13f14013b0c10cd12c13e1501fb15000000c07407d07803002c11911b0b00ca1280b000006005702c07a02207f07b0451b40931071a61091e11e513618613600001d06c06902000e00502702405b06105e03b07703803302a00c06005702c06806500807106f05408007407d03007e07803904804703602d03c03403d0460400251a80e30e814b17e1801810ec0fc0fb0fd1c81b80551152131190791b40f61cd0d811b0ca0cb15314815112e1fb0d800005a05f05902601501400f00e00c00507c07902807407d07803002c1be0d121218a1b021511b0b00ca12807900000108708911511500007b07a02206e06802f08208107206103805a07607400507106f05404e04d01501400f04f04c0131c51a010919f0fa1d01bd0fc0d11b11cd18b18a2110fc00003402a03102104704503306e02f04303e01008208107201f01c00706806500805a06005702c1700951c818f1960fb0fa2061d01770e00d11831a800006501d06c069,
0x5e06002c08107405718c0950e81811900f90d31b41b50fb19000007b07a0220d82121c51a01901091aa19f19000003102104704503304303e01009518f19620609500006800806c06501d02101f01404704503304303f0110e00e308b18c09519620918c00006800806c06501d01f01c0071740e00e317720700005702c05c03106206004704303f01120718319019a08b20919000006e0820810720e50d61aa1d01be1aa00003102104704503304303e01020718f19620620700006c06902006105e03b04804703d04301004403e01601b01a0150e80ec19920620718e2070000740730240230030020011751741731ec17400003403302a06501d06c06902000e00502702405b05700c06105e03b0030020010fb1c81700e30e817e1801810ec2120941731ec21200005f05902600e00c00507803902c00307e03807d07702f04804703602d03d03c0340460400251361be2121af1b008f05510117d0e51500b00a11ee12a0c60c412e1531481511fb212000071049082073066064002051,
0x3c03a0291ce00d10217f17c17e0e508e0eb18218920e2081c60eb00006002c0810740571831840e518400006800806c01d04504101f07006503f07206a05c1901b70e00e308b18d0f91be20a1c41b700006002c0810740570d41b70f90421b21831840e51b700006005c03106105e03b05905600407b07a02202d02c00300d0fb1c31af10220510808f19217d0e51b20000810570760740050590560041b51b120500d00007607400600300e00503402c04704503304602504204000d02702400c17f17c17e0e508e18219620d20b1b204200001f01403102106e06802f06601207206a05c06005703402d02c00304704503304602502702407607404204000d05905600400e00c0051bf1c20fa0fb1aa1b71c418318217d19620d1be1b21b120b20517e1b700006c06902000e00505b05700c01f01403303102106e06802f06601207206a05c02d02c0030590560040e817e1810d41bf1c20fa0fb1aa1b71c417d1be20508f0d400005e06c07206a05c0d30d41c40d400006c06902005b00c,
0x5406f06b03a1840421be0931070fd1d01c51a00f61091bf1e01e31e41a71a50ec10410518719319c1e21db19300003102103403302a02207f07b04506105e03b08207a06607e07703806806500803d03602d07105406f06b03a05004b0180fb1c21c81a61091e11e522a1860ec19418719c1db1a50fd0f61b81cd1c720c0fd00003402406005702d02c00303303102105905600406a06601200d0fb1b31b41af1c21e91bb0421a92050ae08f18504200006105e03b06f06603607c07502503402c0240ec1bb1870e520f1821bb00008105707607400507b07a0221b51b100d1c51260420e512000d00008107405705e0f908b1841cc1b21b500d0d30420d300003402406005702c06105e03b08207a06b0fb1b31b40d31020421b21081a91941b20002071b71ca0f908b1841cc1b700004703307f07b0451c91ca0fb1ca00004803d06206004706105e03b0f90eb0fb1cb1cc1021cc00008107f06206105e03b07607400600300e00c00507e07803903402c02403701905f05802505d056016,
0x20717a1260e20e517717818f1960e709e1d71161171111c50c20c80b11440b100008206600207105104a03403302a01f07e03801c06406501d06c06902007407300105b05700c06105e03b03d07702f08007d05304d0490071b706a08717b17417617a0e50e21951770e709e1161170c20c813a1440cc1220c40cd13d13d00000804a04d04900713909d09e13d09e00007407302402300300200107c07502513a1391381f113900007b07a0221ca1c51a01c500002d00303402406005702c07c07502506105e03b03d10916c1071d21d61d721d10f16e1d700006002c0810740571b41b50fb1b400008208106a05c05101d04a04704507207106304303e0100330310210d31ca19308b1be0931071a719e19d1910e50e20cf1961cf2342061c206a00008208107207b07a02203102103402a04704503304a06105e03b07106f0540fd1d01c51a010919f1e01e31e42341a70cf0ec19c1a700008208107207b07a02201f01403102103402a04704503306105e03b038035068065008066036071,
0x15b0e517f07705814911b1ee15b00002d00306005703402402c05f0580251411461451281fc05800006600207104908207306408007d05305104a01d01f01c00703402a07e07703807c07502503303d06105e03b0880bf13b13f1400cd0c113c14f0c61fd12c12e10207700002d00306005703402c02405f0580251ee1491411461451f01f000007600507402d00303402c02407c0750251b10b117418415c0e518211a0561391291491411451f11b100002c07407300112211a14913a12911a00008005307702f07d07803004e04d00f0cd0c40ca14914900007104908207306408007d05305104a01d03301f01c00706105e03b07e07703803d0880bf13f1400cd0c112113c0ec0c612212200006600207104908207306407c07502505104a01d08007d05303403302a0880bf13b13f1401f10c10cd14f0560000810570760050740590560041471431291f412900007104905104a01f00702a02303102104704503307e07703801c06408408308506501d06c06902005e05b05700c08b087,
0x1c51d02261090f60ec19f1e41e01e31bf1a50ff2251041051141da1e21820e502f19c1941db1bf00006903006e06802f00f0e90e415f02f00003402c02404804703d04604002518219921c18200006005c03103402a07a02207f07b04500e00c00503303d0fb1c31c81a61091e11e521b17e2281f00e51621641f605c00003306c06902021916221b0e821b00006e0690302190e921900002700c03d03608408308507402d00303402c02407c0750251802281b81501f011111b1491411451fd1f000003307a02207f07b04504403e01604901d2260fb1621a60e510919216d1971e11e521a21a00007b04704503102103403302a1c51631090e51e41e01e322622600003b03506c06505104a01d07106f0540e10e30e219c01d00007104908207306405104a01d02a02301c03102104704503320717a17b0e20e517818f19616c1621090fb1c504900003402402d02c00307104908207306405104a01d0331b41b10fb1b31af15b08b20717a17b0e20e50f31621b100002c076005074174184,
0x8c00008c0f90f900002a02301c08a01d1781780000730e507300006606400208a20717617600008a13d17408c08c00017401d01d00008207306420708a17b07300008a20720700008a17417400013d08a08a00006606400209213d1bf18409308b20717613d0000f90931ca10721a09300000600503402402d02c00317418417d17c0e50720fb0781b41b31af15b18400003102103302a07a02207f07b04502703602d00306005703402c02405f05902607c07502500e00c00503d07e0780390f90931ca1c21c81071a61091e11e52192281801b81501111ee1491411461451f31fd14212e0cb07800008408308507400307c07502503402c02411111b1181491fd14511100007407b08208107206105e03b06806500806f06603606e06903015c0f91be1ca1631c51d00ec1090f618719f02f0ff07200008107206105e03b04704503103403302a02101f01406e06903004303e01003803506806500808508408603d03602d03a07106f05408207a06b1b10f91be0931ca10721a17418405c,
0x460400251ad03317808c1761ca01c20d1ad00001c01d08a13d0f915801c00002a02301c13d0f91ad1ad0000f91ca1ca00004704503301d07319603300008c08a17413d17608d]

theorem tm_12cd : ∀ v, v < 24 → (Tm 0x12cd).testBit v = true → v < 3 ∨ (7 ≤ v ∧ (0x12cd : Nat).testBit (v - 7) = true) := by decide
theorem rm_12cd : ∀ v, v < 24 → (Rm 0x12cd).testBit v = true → 3 ≤ v ∧ ¬ (7 ≤ v ∧ (0x12cd : Nat).testBit (v - 7) = true) := by decide
def desc_12cd : descOK 0x12cd d_0x12cd_d3 d_0x12cd_d4r d_0x12cd_d4k d_0x12cd_d5 = true := by decide +kernel
def cert_12cd : checkRef 12 12 4095 255 278 106 (fullMask d_0x12cd_fmask d_0x12cd_d3 d_0x12cd_d4r d_0x12cd_d4k d_0x12cd_d5) (inputs4 d_0x12cd_d3 d_0x12cd_d4r d_0x12cd_d4k d_0x12cd_d5) d_0x12cd_chunks = true := by
  decide +kernel

def d_0x18d3_fmask : Nat := 0x8ab000000000000000000000000000000000000000000000000000000000000105e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001980003bffffffffffffffffffffffffffffffffff
def d_0x18d3_d3 : List Nat := [0x7,0x182,0x882,0x2802,0x80802,0x6002,0x44002,0xc0002,0x184,0x884,0x2804,0x80804,0x6004,0x44004,0xc0004]
def d_0x18d3_d4r : List Nat := [0x1230,0x20430,0x810030,0x420030,0x900030,0x200250,0x401050,0x810050,0x420050,0x9210,0x801210,0x108210,0x208210,0x210210,0x810210,0x900210,0x208410,0x408410,0x210410,0x410410,0x120410,0x420410,0x409010,0x421010,0x821010,0x920010,0x1260,0x10260,0x100260,0x200260,0x810060,0x820060,0x9220,0x801220,0x108220,0x208220,0x210220,0x810220,0x900220,0x108420,0x208420,0x408420,0x210420,0x410420,0x120420,0x420420,0x409020,0x421020,0x821020,0x920020,0x801240,0x108240,0x208240,0x210240,0x810240,0x900240,0x108440,0x208440,0x408440,0x210440,0x410440,0x120440,0x420440,0x409040,0x421040,0x821040,0x920040]
def d_0x18d3_d4k : List Nat := [0x33,0x53,0x63,0x35,0x55,0x65,0x71,0x292,0x100092,0x800092,0x3012,0x180012,0x10122,0x800122,0x622,0x2222,0x1422,0x1822,0x8822,0x404022,0x220022,0x600022,0xa42,0x20242,0x5042,0x201042,0xc042,0x404042,0x220042,0x440042,0x600042,0x800502,0x201102,0x30102,0x220102,0xa00102,0x40602,0x22202,0x60202,0x5402,0x222002,0x150002,0x2a0002,0x380002,0xa80002,0x2214,0x80414,0x3014,0x180014,0x400064,0x10124,0x800124,0x3024,0x5024,0xa024,0x402024,0x404024,0x220024,0x600024,0xa44,0x1844,0x8844,0x201044,0xa044,0x402044,0xc044,0x404044,0x50044,0x220044,0x600044,0x400284,0xc00084,0x20304,0x1504,0x800504,0x201104,0x220104,0xa00104,0x40604,0xc0404,0x203004,0x2a004,0x222004,0x150004,0x2a0004,0x540004,0xa80004,0x2b0,0x330,0x800130,0x630,0x20230,0x400230,0x1430,0x201030,0xa030,0x404030,0x808030,0x220030,0x500030,0x600030,0x650,0x20250,0x400250,0x1450,0x800450,0x8850,0x3050,0x201050,0xa050,0x18050,0x28050,0x808050,0x500050,0x390,0x10190,0xa90,0x400290,0x18090,0x808090,0x110090,0x500090,0x710,0x20310,0x1510,0x800510,0x11110,0x201110,0x30110,0x220110,0xa00110,0xe10,0x40610,0x2a10,0x22210,0x402210,0x60210,0x440210,0x5410,0x44410,0x804410,0xc0410,0x880410,0xa810,0x88810,0x7010,0x203010,0x111010,0x301010,0xe010,0x406010,0x2a010,0x1c010,0x80c010,0x54010,0x444010,0xc04010,0x38010,0x888010,0x150010,0x1c0010,0x540010,0x380010,0x700010,0x660,0x20260,0x400260,0x800460,0x8860,0x101060,0x18060,0x28060,0x808060,0x220060,0x500060,0xa00060,0xc00060,0xaa0,0x4002a0,0x8080a0,0x720,0x20320,0x800520,0x11120,0x201120,0x30120,0xa00120,0xe20,0x40620,0x2a20,0x22220,0x402220,0x60220,0x440220,0x1c20,0x5420,0x44420,0x804420,0xc0420,0x880420,0x101820,0xa820,0x203020,0x111020,0x301020,0x1c020,0xc04020,0x38020,0xa8020,0x888020,0x70020,0x150020,0x2a0020,0x540020,0x380020,0xa80020,0x700020,0xe00020,0x4002c0,0x740,0x20340,0x800540,0xe40,0x40640,0x22240,0x402240,0x60240,0x440240,0x1c40,0x804440,0x880440,0x101840,0xa840,0x88840,0x180840,0x15040,0x111040,0x301040,0x2a040,0x222040,0xc04040,0x38040,0xa8040,0x888040,0x2a0040,0x540040,0x700040,0xe00040]
def d_0x18d3_d5 : List Nat := [0x40816,0x400816,0x41016,0x408016,0x4a6,0x400a6,0x800a6,0x926,0x10826,0x40826,0x946,0x41086,0x42086,0x82086,0x84086,0x204086,0x240086,0x4906,0x40906,0x400906,0x42106,0x84106,0x108106,0x408106,0x9206,0x84206,0x104206,0x408406,0x24806,0x204806,0x820806,0x840806,0x49006,0x409006,0x842006,0x902006,0x400d2,0x20492,0x41092,0x84092,0x240092,0x4912,0x40912,0x42112,0x81212,0x84212,0x24812,0x204812,0x420812,0x240812,0x840812,0x842012,0x248012,0x400e2,0x204a2,0x410a2,0x810a2,0x420a2,0x820a2,0x240a2,0x840a2,0x2040a2,0x2400a2,0x4922,0x40922,0x42122,0x82122,0x84122,0x480122,0x81222,0x84222,0x24822,0x204822,0x810822,0x420822,0x240822,0x840822,0x842022,0x204c2,0x410c2,0x810c2,0x420c2,0x820c2,0x240c2,0x840c2,0x2400c2,0x4942,0x40942,0x42142,0x82142,0x84142,0x84242,0x24842,0x204842,0x810842,0x240842,0x840842,0x4d4,0x400d4,0x800d4,0x41094,0x84094,0x240094,0x4914,0x40914,0x400914,0x84214,0x24814,0x204814,0x420814,0x240814,0x840814,0x400e4,0x2004a4,0x410a4,0x420a4,0x820a4,0x240a4,0x840a4,0x2040a4,0x2400a4,0x4924,0x40924,0x84224,0x810824,0x420824,0x840824,0x410c4,0x420c4,0x820c4,0x240c4,0x840c4,0x2040c4,0x2400c4,0x42144,0x84144,0x810844,0x840844,0x92044,0x204b0,0x240b0,0x840b0,0x2040b0,0x4930,0x40930,0x400930,0x42130,0x84130,0x104130,0x24830,0x204830,0x240830,0x840830,0x842030,0x24d0,0x204d0,0x2004d0,0x410d0,0x420d0,0x820d0,0x240d0,0x840d0,0x2040d0,0x4950,0x40950,0x400950,0x42150,0x84150,0x24e0,0x204e0,0x410e0,0x810e0,0x420e0,0x820e0,0x240e0,0x840e0,0x2040e0,0x2400e0,0x4960,0x40960,0x42160,0x84160,0x84260,0x840860]
def d_0x18d3_chunks : List Nat := [
0x1c03f04904301007802406b01e04003d02207206d02009e00e00c00525f2a125d0aa0ab2691351311ff2082031391ff0000660620340490430101341422692a100006703806305c01603f26025f0ab25f00001700803503206306001a06605d02f22722f2301121b000000100703c03900809f0a02280ce00000100704904401101a01700808c08908d0e709f0a02412270f20d200004a01604904301009e01c08e1f61f50aa0e700003801003e03901100123924009f23900007202007306d02803703602d0e70e91e10e900007e03308608305906105300f05805402a08206502803703602d03b03a00500303c03900800a00900606405f07206d05705202007807706929c0dd0de1bc1b81bb0cb0d71e11ac1a429b1ce0e60e70e51e60cb00007e00d08202708607b05105805402a0ce0d20d31bb0d300004203a02f0030340300121b01a51ae29c29c00002f00303401204203a03003e0390111cc1d01d229c29c00005705202006505f02803703602d0e50e81e12a000008908a09e09e,
0x1641620be0c327914d14d00002200d05705106405e01f0690610540b60b80b918418400002201f00d0e50951310b60e500006d02007206f02200a00901b01900e00600500301a0170081570be0c314d17317a16a2770e500006405f0570520200780770690e60e51e60e600002d02508107901d08207b02700606c06a00207306d0281661670af0bb14a1650c018700007406d03100624d15715f0b00c214a24d00004203a03003603402303e03801017815f18728615f00007e07b00d08002408508104b08707a05d06305c04a04301608b08a08c0951310b718918e17227624d0f324d00006105d02a02600c06505e02716f16e0ba13100007001207506c03a03e03801015717717928615700002d02508107901d08207b0270021661670af0bb14726e00000100701a01700809e01c03f03e03901108c08908d0a60a708e26e09f0a00ab1f90a30a42400ce0f224000000100708c08a08d03c03e03901103f01c01a01700809e0a608e26209f0a00f51fa26e0a40aa1f926e00003502e016,
0x4203007e03308608305906906105300f05805402a03b03a00600501b01900e03702d04d04b03606505f02806c06a00900700300200106e06b0081d01cc1d20cb1950dd0de1bc1b81bb0d71ac1941a41b30e91ca1962400e61e11e20e828709226e18414716516416227928700007e07b00d08002408508104b07c00508707a05d06505e02706305c03702f02608d07406d05905203104904307707505a02302103502e01601c03e03801003f04e01408b08908c01204a04501814d1870b00951310b718918e16d1720ba2761700f60c20c128719117f24925f1462a125d0aa0ab25b24b0a40a50d20a11b00f00ff21528700008d08b08908c01401c06706003c03503201a06606203413f0f20f02390a10a321921611824b00003809e0ce1ed13f00004704e08708506808407d03c0a90ac14626614600008d08b08a08c00403804304e04603b0f50f324924a24b13f24900007406d03100615f1570b00c214a0b000006c06a00900700300200106d02007206f02206e06b00800e0e5184165,
0x3801009e0151f31f412412400004309e04e13f1ee0ac1ee00004804500d06705c03801b01900e06603102e00421421011710c20d19400004a04301608b08908c20f2240f020f00004501804a04301604203a03000703503201a21520f1160a02161a200007001206c03e0380101af19629419600006a00207001206c0130100040da1a21af19629029000000a00900600500306c06a0021ce1cb1940da09d1a209d00000a00903b03a00603c0390081ab1ac19429b19400007406d0310eb0e90e900000a00900606e06b0081ce15528d0e300007e00d08202708607b05105805402a0df0e30e41dc0e400005802a05300f06906106505f02803b03a00600506c06a00203002f00307e0330860830590542870ee0ef1dc1d71dd0e81cf1cb29f0da1a209809d1a50cc0dd0de19929f00007202007302807406d03103703602d0d60d80da1bf0da00000a00903b03a00608407d03c1ab1ac19429f29f00006c06a00900700300200106e06b0081a11a20921471651641622791a100003401202f,
0x8b08c08908d03808e1ae1950f62840f00f220c28400005905203102e0040770ea28316116100007406f03301b01900e03508c08b08d03102e05f05c00404d04b03608808707808507c04603f04e04a0430160dc1b32740f62832841e21e724929f13f1b70ab0ac25e28400003e01003403001204b04702106f03301b01900e06206101506301607706908808707808608305908507c04604a04401703c03900806705c03806605d02f07107406e03229429b1ae1d90dc1b31ba2762991e61e70ef29f1b729d1240761001b022822621d11210b2321ae00008b08908c03d00b06705c03800e06806604d03102e0040f020e21010011a20d10000001c07108b08908c03d00b06705c03801b01900e06603102e00420f0a323910b0760f020e21011710c20d07600007606b04406705c03807406e03206605d02f22c22623211207600000701404700907108b08908c07606b04406705c03806105d00c03f04e0a00a10a223910620f10b1940f022c2261101ee1240ab0ac24d12400003d00b03e,
0x1351340f426528512d10912e20929d00000100706e06b03c03900808807906a07707505a08307d03208607f05505705001e09e0360340230a60a71fb1fa13714520620b1fe14113700001c07102400100706e06b03c03909e06c06a00203f04e01a01700804a04501808b08a08c0ff0a323910b10a1ea0a60a71fb1fa1360ab0ac2612520f31ea00008c08b08a08d0381ea24d24c0f30f42581ea00006705c03c03d03800b01406105d00c03e03901109e24e1e824c0a813b1fc24c00003f04e04a0430160ab0ac25e24d24d00003d03800b06104804500d00608b08a08c03f04e2851092140fe1ff0f31ea0ab0ac24d1ea00006705c03d09e03806124e1ea24a12e1ea00004704e06806604d07406e03203803502e01607125f1ff0a90ac14426525825d1321ff00004a04501803503201a0120302152160ff1072390ff00002302101401301000415a17f28201300008b08c08908d01301000402302101401c06706003c03503201a0660620340f60f228223917f0a32192161181ae000030,
0x606e06b00817316a14a27927900003b00604203a03007406d0311741780c217400007e07b00d07c00508707a05d06505f02803702f02605a0580410590520310951310b716d1720bf0e817018f0c118f00006505e02703702f02602d02c02407e07b00d07406f03308508104b07c07a0050590520311840950ba1311701880b70c418e16d0e80c10e800003b03a0061cf09d1cf00007507006c01200a00903b03a00603702d04d04b03606505f02808808707808001908507c04604301608107206f02203f04e00104a04401708902302101403e03801003c03900808c08b08d1d31d109d2900e61ab1ac1961611e11e20e81e729f1b51b72751510db29d0a40a520f09f22b0f01a217f01328629b0f60e800000100708903e01003900804a04401706201506706003c08708504d06906805b03501a01c07102408c07806608b08a08d07406e03203d03800b02106107206f02209e28409f0a00ce0f01ae29429b29c29d1ba0132191ea11c11a11b2160a323910b10a13724d24c0f325f258,
0x3f04e04401709e04a04301607a02608c08a08d08207d02904c04902b0142710ab0ac1fd25e1231220f52702720a81fd00008c08a08d03e03801001408407d03c00809e07a25f0f52680a82711f212327100003d00b03e03801006206101525f25a25b14025f00004301604a04501800222422e0f722e00003401200603005905203102e00407717618d1551560ea29119e1560000e90e30e300007503a07006c01203e0390111d31d128e18d00007302807202007406d03103703602d0c00be0c218d0c200002d02508107901d08207b0271841661670bb0bb00007c00508705d06505f02803702f02a02600c05905203107e07b00d07a2900931480d31a61aa0da0d71a91a70d916b1310ad0b714914900000600503002f00307406d05905203107716a16b0ae0c20c115316b00000600503002f00303102e0041a41a509614816a16b27314800007507006c01200a00903b03a00607406d03103002f00309909a1cf0e91d31d12901ab1ac19618f1572790970c216b29000000a009005003,
0xac25e1f51260f31271eb14f00003d00b03e03801009e06206101501406706003c1f31f414011f0a825611f00004a01604804300b01b22422010822000008807708608305904d04b03604901008c08908d04a01604804300b03f01b01900e06705c03803102e0040661a019e0ef2a01e223a0f22242200a411722621e10c22600000a00900603c0390081ce15528c1ce00002d02104d04b03603c03900800701404704904301008c08908d19a1981e228c0fc0a00a10a223a2220f20fc00008c08b08908d03c03900800103d00b06705c03806105d00c2460f20f10fc21209f21f2261100fc00003f04e01a01700804a0430160010a40a521122409f0fc00003f04e00104a04301602607a08207d0292480a40a524109f2240fc0fd24624600003900808407d03c00101c08705d07a06305c01623f23924809f0a31130fd22524800003e03801008c08908d2392210f225100004901104a04401400100701a01709e08b08a08d07106e06b0082412420a11fd0a60a71f21f90f4132251241000,
0x8c03503206306001a0662262942992922911b91e415c27d23a0f021621710c12e00000703e06705c03102e00402302101403503201a04901004a04301608903f04704e06806604d08b08a08c03d00b0380610a00a10a208e2262942992922911b91e427d23a2972200f015c0fd0a40e70a90ac2601441350f325a25812e25800003501a07406e03201c07803e0380102532550aa13526813500007102401b07a03e03901125d0e710b10a1081f314f0fd2130fd00004704e03e03801009e01c06606203402e01603503201a08b08a08c0a90ac1f40aa26014225d2530f325d00005c03806706003c08b08a08c2602560f326000007102401b10b10a1081f31f300006206101515c18218d15c00008407f08107901d03d00b03e01009e06206101501405c03806706003c08b08a08c14f21b1671261f31f41400a82602560f31f300003f04e04a01604904301002308b08a08c07007209e0ab0ac25e1f51260f31271eb12600003f04e04a01604904301002308b08a08c07007209e14f11f0ab,
0x2110f022e23022f11a23000008e22322300006206101508c08b08d06705c03d03800b18218d0f629929215c18d00001c08c08b08908d04e0382512230a30fa21118d0f022e0f60f10a521d22300006706003c03d03800b06806604d03501603102e00401b01900e12e23925d12710c23321f11a22321e11722300008b08c08908d06003c06705c03803102e00407806607406e0320f00f221929929110e10c21810c00004901006705c03d03800b03102e00401401c06806604d04a04301608a07007106e09e08b08908c2260e71f52992922910a80aa1e425e2970f312710b2201e90f012700003f04e04a0430160a40a512e22412e00003e03801008c08b08d04e2940f618d0fa2262510a525100001c08b08908c01504a04301603d03800b04e0a32110f00fa22421f0a50fa00002302101403e0380100880770860830591b92941a019e0fc0ef1b900003503201700806306001a06605d02f21621121711221100003e06705c03d03800b03102e00402302101406804d04904301008b089,
0x23328c1d913722d1fa19e29929210928c00008807702d07908608305908205804f0251a019e19a0ef2a01fc0f90c60b416819e00000100703c03909e03f04e04a04501801a01700808b08a08c0a60a71fa0900ab0ac26324f0f31fa00008708506604d06906805b08807708608305907800100703c03906e06b00809e02403f04e04501804a04401711c11a11b12b1a019e0ef2a010e1fc0a60a71371fa0901fb10a0ab0ac26312126f13700003f04e04a01608b08c08a08d04904301001406306003503201a1fc0ab0ac25e0f30f52690a82542532a11fc00006705c03d03800b03102e00407806102403f04e04a04301608b08a08c06306003503201a29929229129710e10910a1371fc0ab0ac25e0f312b2542532a112b00001404904301000f02100902201f00d09e0a826912c12d12b20012b00001403901108407f03e09e08705d07c07a00505f05c0042070a81fc20a12313d13a2591fc00008407d03c03900809e07a2071f11fa12320700008b08908c06306003503201a06806604d,
0x6100c06602f08707a05d08307e03316f1711720c516f00003b01904102c07507103f07306d02817b18a18b0c018b00001a01700804102c07507103f03b01907306d02818627718a18b17b0c01d300006405e01f0810d30d019c0e300000a00900600500303c0390081ab1a427818600006402006505f02802d0d50d719a19a00008808007503f07107001c08407f03e18c18b18628128100006a00900700300200107506c03a1490bb1651641621740c209a0e32791b11d327900000a0090060050030da1ab1a42792790000060050030e90e31cb0e300007503a07006c0121d31d11961d30000d328c09909a09a00007c00508707a05d06402006505f02808808007108508103702f02a02600c05905203107705a07503a07006c01207406f03301b01900e03503201a00101c03f08b08908d00206003c03900804b04702104804500d06705c03d03800b06109b1a61aa0da0d50d71be1c11a91a70d91c50e31d31d11560c417a1ce0e62581b927d18d22309f2300a30a423921210c0f10f7,
0x4603b02301402106906805b06608608305914a0da1c81c90de0d41a51c00992970f61540c227e28f28b17e17d1d81980b21921520c60b200005e03003f04e08b08908c01a01700804a0430160010b214b12a0a40a52110f022722409f0b200008b08908c03900806706008407d03c08707a05d12a0f021221921a11312a00003900808407d03c08707a05d06705c03809e08b08c08a08d06607803502e01607406e03201c0470490430100ce22823408e11325e1ed1f80f30f512912a26a2550aa0a926912a00003f04e04a04301608c08a08d0ab0ac25e26b0f525e00008007c01b01900e07b00d08307e03303017c17a0b70c514b27e00007806c05e15414c0b21540000060050031a414a0bb09514a00006305c01600a00900600500308c08b08d29819a0e31ab1a427e0f628a14a0bb09529800000606c06a00214a0c209716514a00005e00200100600500306305c01606502806405f02002d02c02416f0b216216a28a0bf0bd18828a00006301a06706003c1d316f27e27f18b27e000,
0x711b51be0da1be00008807808707a05d0db17d0c31c91aa0da1d30c300003002f00306105d00c08307e0330c31a51a80dd0c300007806908608305905705202003703602d02101a00804a04405605001705b05a04e03e03901107006c01207706a04f0991d30da1af1c80de0d41bf27719818528b27b27c19027a0c31771690950c300008507c04608205805402a02d07206f0220c217e0af18315e0c30c300003e03901101b01502402301c07206f02218b28127a1811850c318500003c03901a01700827827718b27700000a0090061ab1d31d300006604d06905b0870850680860830591c41c61c70de1c400006502806405f02002d16f28a16c0bf0bd15e28a00000600300e00c07c07a00507e07b00d16a16c16d0b716c00004a04303502e01606806604d2972961c417d00008807808708506804a04301608107206f02205705101f0690610540d31c91c729719c0db0cf1bc0db00007708808707805705202003002f00304d04b03604301608c08b08d04a04401a01700808507c04e,
0x1252552670f426700005c03806706003c08b08a08d26d2560f426d00006706404003f04e07804a01604904301002308b08a08d07007209e11f21c0ab0ac10526b1f512f0f41301eb1eb00007506c03a17417907f00007006c07806908608305702003703602d03c03e03901102103403001201a01700807406f03306206101507c05905205805402a07707505a00701404704901008c08908d04a01604804300b03f01b01900e06705c03803102e0040660da1af1c81850de0d41bf1770c217427827a19817628b0c41820b11590ea1dc1e507f0a00a10a22220f223c2380a411723d23610423600008b08c08908d03900806706003c01c08707a05d08407f03e1162470f10f22112122190a311323507f00006706003c03900806105d00c00103d03800b24723f11009f23724700003f04e08b08908d04a04501803503201a04203a0300a40a52110f124324411611600008208605805402a0af0b11830b100007503a07006c01203e03901117917727a1770000bb09509500007c019088080,
0x3502e01606806604d2192110f123c24523b11a24500001c03e03801008b08908c07103900806706003c07406e03206605d02f0a32210f010321221921811221900000600500307506c03a0c32981be0d31bd1a418609517417917900006402006505f02802d02c0240d50d71bd1bd00003002f00306105d00c08307e0331c40c31be0d326d1a51a80dd0c300000907806904901108608305702002101403403001203703602d01a01706f03302306206101507c04804300b05905203107707505a08b08908d03900806706003c01c00106605d02f03e03801007406e03207109909507f1862780da2361ad1c829518517727a0de0d41d80c21761bf28b0c415d1820b115b1592930ea1e526d1162470f12112122190a309f11222121810326d00000701404901002100f04804300b08903f04704e06806604d02e01603503201a08b08a08d0a00a10a208e2221021012380f11eb0a40e70a90ac26d14426726a2530f426d00001c03e01007101b07406e03203d03800b08b08a08d0aa25b128,
0x25313c25300001c03f07108d08b08a08c04904303e03801004707506e06b00809e08407d06706003c08707a05d0aa0ab25b1280f50f32692680a910d1fb25725613d26800003c03900808b08908c0ce2120f021200008c08b08d04901002302101406104804300b05805402a00e0590520310f62951d811614e2931dc1580ea14e00000100703c08d08b08908c01a01700803e03901101c25509f0a01162120f10f023e2290a311600003f01404704e01c03e03801007108b08a08c06706003c07406e03206806604d08e1f50a40a51160a10e70a90ac0f40aa25b1280f325625514425500006806604d02e01603503201a08b08a08d26c14426a2530f40f400004704901009e01401c04a04301608b08a08d06306003503201a0660620342450a10a21f41f50a80aa26b0f42542531421f500004704e03e03801009e01c06806604d02e01603503201a08b08a08d0a90ac1f40aa26c14426a2530f41f400006305c01606706003c08b08a08d26c2560f426c00008b08908d04a04306306001a,
0x14314300003f04a04301608904e08b08a08c05b04603c03900800407c07a00503b03a00608207d02905605101809e05a0580410a40a52111f60f00ac13d0f312011e2621ec08f10f1142310912021190f300006306001a01700808407d03c08707a05d25424f25713d13d00001c03f03e03808d08b08a08c04904301004706706008407d03c03900808707a05d0aa0ab25b0f50f32690a925625725013d0ab00003f04e04a08b08908c00204f04904401100100701a01707507106e06b00809e09f0a02120a40a52112420f00f70f822a1380a60a72401ef1f910d1281fb24200001700808b08a08c06306006606203403503201a03002f00304a04505605101809e05b2680a81f92530f311d20511820413820120212013800008707a06605d02f08403c08207d02903502e01604a04501809e04904301004101203e03901113d13c14626626426a20125c13311d28e11d00001404704901004a04301608c08a08d0a80a925c26b0f50a800001700809e06306003503201a06605d02f1f9254,
0xf629717d2961c00d00d514a29600008007106401f06505e02708508104b03703602d08b00704707006c01208808707807706908608305908c08908d03002f00304904301002302101401a0170081e71e00e10e21e31e128a17928f2980db17d0b21c414a0f60a00a10a20da1541af1c91c80c22220de27e0f21a523a0991d828b23a00007001207807705705202002f00303703602d06c03007406f03301a00804a04401703502e01602308507c04608608305902106906805b01404704904301008c08908d1be0d314a0da1bd1af1c41c80de0d41a51bf09909514c07f14b0c20c427e14e28b28f2881d817e2950c619819224208e0ab0a81f70a10a222223a0f228f00008b08903900803e03801008407d03c08705d07c07a00506305c09e08c08a08d06603502e0160f32192110f022822123411310f1f71430f512926a1f700003c00405b04904301003b03a00606606203503201a03403001203702f02605605101802909e05a0580411ee1f11461ec0fb25c13e1422041151112021f0,
0x2c0241840ba1880ba0000710780770690860830591be0d314a0da1bd1501c80c20de27e15000007001207807706908608305905705202002f00306c03004904301006f03307400e1e11be0d314a0da1bd1af1c80de0d41a509514c14b0c20c419d2951de0ed0b515814b00006606203603402306405e01f1df1de0e11de00008c08b08d01a01700807400f00e00a03607206f0220f628b0b51d419b0ec19d00004a04301608c08b08d01a01700800f00e00a07206f02203703602d06505e0270660780770690860830592962970f628b1d40ec1e10e219f0d314a0da03519d1c80de1e100006402006505f02803607e03308608305905805402a0d50d719b0dd0de1bb03500008707c08106405f02019f19719c0d519f00007c04608508104b06405f0201c417d1b71c10d517d00006402006505f02804d04b03607e03308608305905805402a0d314a0d50d71c00dd0de1bb17d00007406f03300f00e00a01a01700808c08b08d04a04303502e01604d04b03605e01f06405f0200ed1d428b,
0x951770ed07f0c21d427a28b1761580c417700006402006505f02803703602d05905203108307e03305805402a0d50d71bf0d90dd1bb0d500006402006505f02804d04b03605905203108307e03305805402a1c40d50d71c00d90dd1bb1c400004a01604904301002302101407807706907406f01a01700808605902f00303e03901100e07c03403001208307e0332972951bd1de1d81c80ed28b0de1a509517707f0c227a1581591760c515900007006c01203002f00308007c01905905203108307e03308407d03c05405300f18b1860da1c10d31af2811850c21a517c0d90dd2801b807d00008808707806405f02008504b08104a0430161be1c90d51c119c2971c100007206f02205705106405e01f0690610540ec0e00e11dd0ec00008507c04604a0430161860d31be1971b729718600004a04301608c08b08d06c06a00207c17d14b1502970f60ba06e16509314a0d309c19706a00006c14a14c0da14a00006e06b00801b01900f00e00a06f0c228d17a1d40b306e00006505e02702d,
0x2201f00d08808707807406f03304204103707c0810cd1c31c90dc1c21dc19719c0e90e607400000d02702c01b05805402a04a04501805705101f08508104b0c70c81db1dc29e0e01e31dc00006502703703602d05a05804107406f03300d05105e0690610540d11bf1c30dc1a00c70c90ca1dd1c300007c0881971a00e91a000006c03a07707505a05905203108808707804204103706505f0280da1b11c50d30d91c91c20d707500008001904607c07a00506502806405f02002501d02a00c03702f02602d02c02408307e03308508104b04a04301623a0e91d51d61cd0ec07b16f16c0bf0bd16616e1701880c516018e28907b00004a04301608c08b08d08808007107807706908607b05117717d06a14b1502970f606e18c1930bc14a0db0e307b00008507c04604a04301607d17718607f0bb0930950d31be1971b729717700007006c07807706908608305905705202002f00303600f00a03e03901101a01700803403001200e07406f0330da1c10d31af1c41590d51c80de0d41a519b,
0x1f0e416f16c0bf0bd16316e1701881800c528916007e00000a0060140120091b603e0390110790d309507f1731750c227a14a03e0001be0d30d300007901f0e41e30981d51be07c0da1c11be00006405e01f2790880870780e40e10ec1e701f00008504607a00504a0430161e307c0880870780e406505e0272790981d500700200a0090061b60791b71a62971970e30e90e61e70e228a09516417309707c00007c04608508104b0e41d61e30e90e61e30000e41d51d50002790e40e40000790982792790000791b61b600007909809800000300200108107901d06405e02200d05705101f0690610540920bb1620941a10d31a30d00cd0cf1bc07900003a00604e04603f03b01907c07a00500f00e00a01a01700804a04501804b04702105705101f0982790e407b0751ac1b61b40d31a60990741b20e31d529a29e05b1d90e01b600007c0190880800711d51e00e91d500001a01700804a04501805b05304729a29e1da05b00007c08808007108508104b1970e90e61e01e30e30db0e3000,
0xd31a409507e07807916417309717300000a0090061b60951731730000090070021b60951641640000d307e0791a40950950000060050030d30781a41a40001be07006c01207807706907e05905203103002f0030d30da0750d51af1c803e0d91a507800006502806405f02002500102a00c03702f02602d02c02404b0470211b608307e03304a0430161e30981d5081]

theorem tm_18d3 : ∀ v, v < 24 → (Tm 0x18d3).testBit v = true → v < 3 ∨ (7 ≤ v ∧ (0x18d3 : Nat).testBit (v - 7) = true) := by decide
theorem rm_18d3 : ∀ v, v < 24 → (Rm 0x18d3).testBit v = true → 3 ≤ v ∧ ¬ (7 ≤ v ∧ (0x18d3 : Nat).testBit (v - 7) = true) := by decide
def desc_18d3 : descOK 0x18d3 d_0x18d3_d3 d_0x18d3_d4r d_0x18d3_d4k d_0x18d3_d5 = true := by decide +kernel
def cert_18d3 : checkRef 12 12 4095 255 263 108 (fullMask d_0x18d3_fmask d_0x18d3_d3 d_0x18d3_d4r d_0x18d3_d4k d_0x18d3_d5) (inputs4 d_0x18d3_d3 d_0x18d3_d4r d_0x18d3_d4k d_0x18d3_d5) d_0x18d3_chunks = true := by
  decide +kernel

/-- The labelled gluing problem of the Paley-17 slice has no solution (statement `H2` of the
reduction drafts by r45-a3). -/
theorem hg_main : ∀ G : SimpleGraph (Fin 24), G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
    (∀ v : Fin 24, G.Adj 0 v ↔ 1 ≤ v.val ∧ v.val ≤ 6) →
    (∀ i j : Fin 17, i < j →
      (G.Adj (Fin.natAdd 7 i) (Fin.natAdd 7 j) ↔
        (0xd18bd18ba3168c74634668da3d1d1a6b77 : Nat).testBit (j.val*(j.val-1)/2+i.val) = true)) →
    ∀ M : Finset (Fin 24), (∀ v ∈ M, 7 ≤ v.val) → M.card = 7 →
    (∀ S : Finset (Fin 24), (∀ v ∈ S, v.val < 3 ∨ v ∈ M) → ¬ G.IsNClique 3 S) →
    (∀ S : Finset (Fin 24), (∀ v ∈ S, 3 ≤ v.val ∧ v ∉ M) → ¬ Gᶜ.IsNClique 4 S) →
    False := by
  intro G hK hI h0 hblk M hM hc tri ind
  have H : Hyp G M := ⟨hK, hI, h0, hb_of G hblk, hM, hc, tri, ind⟩
  obtain ⟨j, hj, G1, M1, H1, hrep1⟩ := orbit_step H
  obtain ⟨G2, M2, H2, hm2, s1, s2, s3, s4⟩ := sort_step H1
  have hrep : ∀ v : Fin 24, v ∈ M2 ↔ 7 ≤ v.val ∧ (reps6.getD j 0).testBit (v.val - 7) = true :=
    fun v => (hm2 v).trans (hrep1 v)
  interval_cases j
  · exact finish 0x4db tm_4db rm_4db H2 hrep ⟨s1, s2, s3, s4⟩ _ _ _ _ desc_4db cert_4db
  · exact finish 0xc5b tm_c5b rm_c5b H2 hrep ⟨s1, s2, s3, s4⟩ _ _ _ _ desc_c5b cert_c5b
  · exact finish 0xcb3 tm_cb3 rm_cb3 H2 hrep ⟨s1, s2, s3, s4⟩ _ _ _ _ desc_cb3 cert_cb3
  · exact finish 0x126d tm_126d rm_126d H2 hrep ⟨s1, s2, s3, s4⟩ _ _ _ _ desc_126d cert_126d
  · exact finish 0x12cd tm_12cd rm_12cd H2 hrep ⟨s1, s2, s3, s4⟩ _ _ _ _ desc_12cd cert_12cd
  · exact finish 0x18d3 tm_18d3 rm_18d3 H2 hrep ⟨s1, s2, s3, s4⟩ _ _ _ _ desc_18d3 cert_18d3

end P17Glue


theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 :=
  P17Glue.hg_main
