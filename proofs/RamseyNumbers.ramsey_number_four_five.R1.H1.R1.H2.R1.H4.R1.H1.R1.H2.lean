import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H4_R1_H1_R1
import Mathlib


namespace OMA.R45
def sat (a : Nat → Bool) (p n : Nat) : Prop :=
  ∃ v, (p.testBit v = true ∧ a v = true) ∨ (n.testBit v = true ∧ a v = false)
def validCl (a : Nat → Bool) (c : Nat × Nat) : Prop :=
  (c.1 &&& c.2 = 0) ∧ sat a c.1 c.2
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
private def subs : List (Nat × Nat) → List (Nat × Nat) → Bool
  | c :: cs, d :: ds => (d.1 &&& c.1 == d.1 && d.2 &&& c.2 == d.2 && c.1 &&& c.2 == 0) && subs cs ds
  | [], [] => true
  | _, _ => false
private theorem subs_ok {a : Nat → Bool} : ∀ (S L : List (Nat × Nat)), subs S L = true →
    (∀ cl ∈ L, cl.1 &&& cl.2 = 0 ∧ ∃ v, (cl.1.testBit v = true ∧ a v = true) ∨ (cl.2.testBit v = true ∧ a v = false)) →
    ∀ cl ∈ S, cl.1 &&& cl.2 = 0 ∧ ∃ v, (cl.1.testBit v = true ∧ a v = true) ∨ (cl.2.testBit v = true ∧ a v = false)
  | [], _, _, _ => by simp
  | _ :: _, [], h, _ => by simp [subs] at h
  | c :: cs, d :: ds, h, hL => by
    simp only [subs, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h0⟩, hr⟩ := h
    intro cl hcl
    rcases List.mem_cons.mp hcl with rfl | hcl
    · obtain ⟨v, hv⟩ := (hL d List.mem_cons_self).2
      refine ⟨h0, v, ?_⟩
      rcases hv with ⟨hp, ha⟩ | ⟨hn, ha⟩
      · left; refine ⟨?_, ha⟩
        have := congrArg (Nat.testBit · v) h1
        simp only [Nat.testBit_and, hp, Bool.true_and] at this; exact this
      · right; refine ⟨?_, ha⟩
        have := congrArg (Nat.testBit · v) h2
        simp only [Nat.testBit_and, hn, Bool.true_and] at this; exact this
    · exact subs_ok cs ds hr (fun x hx => hL x (List.mem_cons_of_mem d hx)) cl hcl
end OMA.R45

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H4_R1_H1_R1
open private baseF seg1 seg2 from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H4_R1_H1_R1
private abbrev Cl := Nat × Nat
-- The certificate is the list of learned clauses, range coded with an adaptive bit model (one presence
-- model per variable, one sign model per variable and last seen sign). The chains are rebuilt below.
private def dat : List Nat := [
0x3a839c9daa3ac052073d64f35769f4fa0208e6a5734ccfe48e4fc6423b6adc13e5e0d441f65ef896f5010d50741890d7fba2d77e5d736715fbd43debc1d1e8e686ee266a8f0ed1a6d1b576e144cbdf750d9b41d95a50b9aa07959f6321e1571acb1971274a34c910755d0eece697c6e56713141a8ee8b48937c73d3ec75ee921b02c6ead22c16cf541ca766235c29a88e2f2cd438e0f6bc100e94b594786680300602ac97614be43cd9c0600164ba8519f873fbf794edd950000008e82a39d6cf8709b87acf54f0eca4de34879e66f346c3051281b79a37502d71652ca9bd16000df35b6470a8f530f8bf68cb6675ef4cfdbd5ac801975a22709fad1413cfd16efe5d23b01000005cbf7bc5e763c4795551c21b6be8857d322ca9a98a3450100003c07a463fda283321c2b3b44d8241ecc45f3efa3c9b7957fa67002e2faa4800085435068effbb757e59fc46ee91200000072eacbdf20788dc691250f5b2eab140000000000000000bc1c3280807bccc227825528000000007cbfa645ae4746e42eb9a32c000000000000e6fde6954e16f9333e0c0000000000000008ba09a5f3d3712cc4670000000000000000fe5077d490fca257f2080000000000000000ad6367343513b0f50c6907000000000000000000345ffe8a4078ab221db2a08f01000000000000000000000000c6ed4ce74e62fb050000000000000000000000002eaa615268b2af8e8300000000000000000022f4ad090082c038b9046105350000000000b4775a180000000094fa5fc322b2667d0000000000000000000000000000000041180862a75812d147a7809ad7548ce02a0000000000000000000000000000000000d7bb6b827499d016e036c10000000000000000000000000000000000007a5258379067dd2a777e6900000000000000000000000000000000000000008e5f89b7c9615d4652432b000000000000000000000000000000003028b4250000f39b144f95d446f9b81a02000000000000000000000000000000000000000000000000a75ed2abee38ec51390000000000000000000000000000000000000008406813000000c467033ded6d54205f5a34030000000000000000000000000000000000000000000000000000000000b2baeed80caf6e864902000000000000000000000000000000000000000000000010b26d0100000028ddecd5722ab0531cb0553000000000000000000000000000000000000000000000000000008096ca000000000050a2e37d91610a532932630b32000000000000000000000000000000000000000000000000000000000020f02b00000000008057312e5c672c6155fc734147640000000000000000000000000000000000000000000000000000000000000000000080000000000000000000f02078dcf27fd8ccc38f2d,
0x77eaecdadb1eaf16a7148657b022fa0050513544c0a66a0c97c2fe0cc9e1f76e6d30c26c434454c0eab0765442c9669d725b9cf77b281efa1aa0da8220f1f44a7df9fcb288b9aa1c01955eafcfd203feb68408223c598251a00e434af1c9dcdfcf330b194b00bb20ef56a2488c40a00338c4519a26e176f8bbffcabaf76ff3029d6f22aef00f28dc8071126b4257d127cf87ab4be4486b8985d410c2a63ebb5dacb54d94740ceb1c1dd62ed752fb8df9f7006b5f2c2b57868525778ddc5ec8f747bca3389c7a1d3d8a5056fddfe1b6e265ddfcf05639a2f15289ba2fa769396bfff94499f12772e16de603d7f478d64b2b7ca3c679cc3a8e33658fe8da7f94df3bdf8117615c137d75cb74b597a69dd2e6a6820bb153c6449404299aff13a8b79b7d6c78ae53914f1c705e75da36876f6c0149f62fb605cd82e6b7f46651ff76ef4fe33b710ce6c13fb739ce4d2909e740f34505ab108ce5e000251829d72cec6e9a7a369ee0a747ba7d55df8286e0a6b91ba2628bada6601a1a00533d58c9bc19ed25968a87175aa1d6437206c864d32e394b3bdaa401e0aeeb1644bb5eadf9ad93f5aad77e7a68824d40e32f5d4dff8fd9da49efeff1cba178f9e525c731011fd1f1444dcba78271ae9f90a4f4270b3d412bd827505415ded8a7b42a258cba936d3836ef6e50eaa54872762075210774d38a5c7406ce720984b9ae467efd3481527e7a4bad78deff72774d9cc95c0d41ec2e5c011729719ad176bb6d6437aa8f8199c6b4d7f9aa5f82f849b9655e86f184cf4eb4c7ff64a0028d09e6a27d226f54b000a7207c024796ace95c8ae2e91033d51ccfcc9fb15e46fb0f05778e699fe1729705161dc5c850cb82955b6f1df1816b4ecc17d88f0b29a3f62fc7dbae2c7a0432491dc1d8dbdfd36fc78ae5e51648e5d4739da78a1946b3f3896335e48a03ec52d1554fcee58f68722529d6e9dfe5c4b999ce255a9199b3f2a76a99688db8fd21362674ecaf549ff1718b413f3e0dacbdd3b9e7a393f057b20db6c89b0e04cea82eb675d2b628d9ccaaf87de138d42db367e16859887eb0fe39bcfdf8cdc26c8f118894a8d4a9f4bababd42efb453d0022127896de3f782f262be82099f62077c7af26c6027f5779a77c7b18ce04d8424f92fd786ee15c008af41b825ed433d67185325b6e16545231ba7ec261f015105021d00a73687faafb216360100fcf1dd5341aa49356c0e0edc8ceddd323d81bddbb6b0ab8a7671b64d582277a4235a80c81fa05b141c93b5be44b338c9493c7283eb3b4f319098b967a993947ce5b19db260ea7bf003869aa6b7a4718abf6d049f5dbdf37fe6bbfc44263c50e7a18afacb6475191153120dc94a00c2284d0080b2e2526e31c17c757b47eb3ed4760398935044584e5bd0bde96385f9e2d5f61ee95876af6c0f7db0899e24e8,
0xb36ab363f20ad13d0ebf22dfb5bd38f7ad03ff005e4e017b1f703306b201d401101bb0923787ad1f4413816118c1ab62946b978f328b4590b13131fdfdcf6d01f406d53eddeb1366c156590579ecc07108807956d31d0154fe6383a2b8f2ed0125adbde04dae12fff0a62631a7c0d697067c472050f6a39368145f44c8a46d75530692aa514434ab723e584db51c5f8b131d8ba66683b3e6093be19b85f0d912710cae06cc6ce73c1548d6c372ad6985c768592adf78a78836f6cab6247aff14e80f60c68bdb3ea6db0c759681c2ee0bfe8db3524d7627d6eab3ab53b8e6b57ed6124931a1f58d704ad12b62370cca848b03f151842db8f2574317a02f1ccb8cd896bb70dbbf6eb53c6321899490aa5270352d76664e8a813cd594df4bfbcab2492585cc4f6d17e0664790bb6ad493840106ea89d7289ae41334e368907b839c1d1473421137939058190a359c2fa3cd4de716475df27e61199658bea326543fd592b5aff96e5021876df5847691465befe27d19a15322bc79cddeb664eabfe9ef3e094bf0ab5b6645ff9f53f178bf3eb24b4d4a56fcce93b045d87ddb08efe416bd5ceebc35c0cf488bb569a422e8666136e8da8c4e4e71ea3f49582ad10a0ca20a14f21c66013ef1daf54b45fdcd94b44cce18a42efd143f92c8d989849921fc6738b1b69de6be578bb3fbe58d9a6ed5bae01f497bf959940c4476b331398cc007ccef2b8957bd1196cfb845d07a195996ef4529572b23da9bce059eebb70d284576d1824402bcee76775c7ee96e470b1ce3cda9f03f9f2608db650598f3e1b4e6c72ea3245bb9c6e87f1a0166250db6bd8939840af4d5082297fc09e686a8eac36071ead2a0b196da7d1531fc888ed12e743e25edbebcb8f3bc5ec0f7e00ab4a83cb2b2c445cdd6c0968d76e567709efc75c8b79107d55de8289c4ad33f6eb92b4f5d0cb2f23764925b7c694723a68365e273d862ede9e32c4f182fae796839a22aa46a841c2e7f577d85be59fe7ed43c6031118f910b7c0e868f720e26161f5f1ab82d80bdc8f915caaf1bf02ade70cf3d4fe7db1dacd65e48253b081175985e7d7f68a1512feb6c01ed128bd163289f8d7d6d90a514ff31c897aa2674bd09979de63f266e2d212ccaf7ae99df2b5f1f415171e54f2bbfa44c82685a61942060204d4e26c1a7862ebc9a6a4c5c510f55ffd47dac4cd1792f3a2e0b16414d602ee858036d4605b2783c5a3d8a9a80b364c003fc8e2b487bb4253052d9f1d68bbabd27f8c9c3093d3205bbd2d19acd2309686870fc65fcfcd2f3fe5b4268cbe04303a15d6a31e2115c0a2e011570f649aeecbd550aa8d9ea669196b6e26c4abe19eed51317d3562b2119083ff3f31227fd4caaff9e87a9a878acffdbc65158c13c042c2dd576cea2bd8beaf864167f8a1faf7c69793e3a97cb8b2096c348c3,
0x27bea02be3e73cda17049fd8b1ff6c5079cb35c31f73e2a819c5448ef48116f1c491be1ef41a978be3ca33c90e8df726b8e483d6dc016e829447065cdecd525ba920257d398fa1b97874be5a00f7203d21818e2457ab41aa16aaeeaef62972423d8539fa62a480c58fd53f9ce483a54e8c6a8b506222c22f570d15b90eaac670d1bf44bfa1f6158a635490100f44ab5e2952354624aad30bf80c112a9016d53298619f7692883b2da6cd43d5bc804a4501aa186e3c5386c1eefebe5e8e3b1155efc69ecaaf110d6a0b259733b3062ecd3be0caa7105efaefccfe4c81a24b82a8886221c95d1fa0926d29d101d1f3ca78e047cc30ecfa2e2e852f369bbd6c9eedd9d345ca0a45d368c2068c44a4675ca41aef98133c5724472667869ed4fb1e30f317c812cb440020d42154a8d5418a334e3465f190969343dc18b1856af8bbd751bf6f7e905cb8d909aa58f410e29829b5fb423ac478594a8b69eb221f058628fd5c632bda479488323741182b3c3af32186cd7dded74ae29b213105f7854784a0cb573d7a69d2526f497e8bdc18a1750f6eac98ed98c07787a7e79402201e77d0ec2ef2585e790eb1af85cf8cd4f9d1e9b004c5adba9cdbce63714cb080a22a1f547f3c84affc5b3434eabe168f90e23bdc5e84296131768d295313aaf8c285aae26747d600dd4f90bf8393e6d01349c0858f40acb3585a197f9ac821088aa949978652056e7cb989720d9abd93dc4100c940673593c9f649cb22a8b2cbe28e31ebe5d7e3f940e22d24f7789cda101f95cb690513f25cb5741030ccbc30f673d9c2f5139bbe7b98f73a7c12248555789108e2f13b29be4e342b7c3a9ae79fd0244b60e505d9d6d1a24999f6beb278a5b57c9b8cdc888528c850c1653991358c8d04acea0b2f051650cab4f0c02d42de7e50727873cb1313879c50ed72a9909b3a1d1f367620d0e1b6ff9d1153118125c67b8f8cc50550bcdcc20a9d9538ef33f9d4c608c79550214f1c892b23975a52e106f500196aa920714a039276003b3d510c0ab449a9d4939f1fbf71af67e960bec7eb9902530e4b9dc19be74d93a11e185cc17f4eed8ce1ebe5a513c33b295dc80d683545c029a7db51cc3688b0a381d8645084abdeea080afaa9f792558e78e8cfdf86cc33a73575cfdf5654ca1d7fb79e83ce9bac322bd8a8bb480019346dbe9cd03f13e357e5323092ecf7927e7c64c7274dac5e54fd39ccb115d21009beb41ddbd58c50b5f65cde397e4367add47311cf2d303938b04f64d400410435508ae1c6557dffa4ffcc3ae648c62e2a2f874e4bdd025f4b9d7aaaa93c1ee1ebb8fdc82127ff05ac7a2bd1fc7e276698423136ca79cd886699469dfc6f6de9fd56dbba59dba0607c620b1d013103b359779fb1b766ce3db61d58f9516f9cb0a8c5df00ed348424a710b629733467f82d9d,
0xf0718ceefc6fc17826e3d6f11ae30b0000c03c188389ebfdefe565a0c92cda50d86dcd2cdcdfc73e4ef960f2035b64ba3b4ac0eedc5954766f7c87c1d49f53a3568743fc6864751bceaa5f30e863910afa32026cfca483d422ac757f76e33dfa4a34741d8a9b3e596a905235ce7755ae163643ce3555d752ed6cbdb0f4d07fca8246dea185b70df281d68c4c2d6faad235be7f88236d0653f34ab9c0e533aec70186e9e9c4b2958ad089f8190716415cea00db186a6df899b9de110ec808f93d14303621014280ba115fed2c00ce504892fb47d29c560733b2a870c3bb0eeade9235506a69e81740e853cd0e025d34c8a0f9ea46460e3d109877d87998324fe96d1c8bf844f91b19a63ec3de3c8909271a38e2494da4b364510bcce03dc61666e1fb0bfeb595b7d078d51e1a51427af922f15493c1468c4d64f31c917a331604727ec8bd9bb05ce83ed02e06c60660460a7153ad8656112f8af42013eccdb82b56ee4d9c435127371c78714c95766cabc6a8ab392a76e19a71f6408704efc271778a83916f7b6b94a99cedbf53030e5b126b55001ebef2d1978e5f7da4cda9bf921d306bccceca1ec00c2dac7255728d7dfe5d2bc83263b1c08d2aabc1e8fc380800a63b20d93f7f5ae07d8b1d28639f6091ced94715f118ae10043458aa20bfaeeae1e387260a6d18a2e979ebe9401c8eb6c33c7c3d6ca7bb2276d6f5bb9b46207fab928e676bd3ab66323a4cf791a13fe55c74db317e46b48a36110c6ad3141675d80b1475a80c6031d2674d9536b7c31c2deeb550d5f9913accce2ceeb2d2108fc7e23bb7545122e28f42b4aa8be9003479a3eb80fe217a26080173d30d04ff70551062d72fc4346e6b5e19e114ad3aeb9fb29b26201da9fdbd225a008dbc5237af11e989bde840ddb91e49ab67fcab0403257608bec21101df89457c3673e125e3a062912348a54d062fdbdde587b5315206370f06887709935779e7361754296c02d769880c54e2d918f95c29b209b3898aa18920d97a2d822d175c95551f1ac5cc8b17bec0600ccf218cf1ede470054744a6c3c273b5cf7301c3f40af175ed4b607c9cba7cd02081d4de4122952f6b4a11a3d3d1c788bb82db6d1318f75e817e1ffd0adf3b127148019e72e3d8ba99062d548672c057c54cbe5c59e751f7214610c8493c4b8f9bec287955e6b9a12474ee5007a9b3def2c3cf0e79ae0d7b2b1fb193920a90ad53a5a61b8be33d2d822cf922a5b8d6547796da837db91b637588fabb8a396d2e5b986b790add35b3a29b987435349dd8086028538f6b8099f3af08e11ea12102e2d9a42f832dcd84124b6821f842b9339233cbd734b1ec693b592d7312354ee59fe0206626cdc5832a776f4fd1e5a099ac24546f17c975070661ecc96a5e5bb42011a96b8020c98521c4d70463b93cc3d11331e29dc384,
0x219a79ffd27d749ab34f1d08a252d43f2a823fbed08980a6f3769221eb38b0b5e55e59a5882167278544e66b9ddd17f075cfe48f00e45e46cf1b0e3a4f4070249fa469307d9cba70777409fb9c457fc68e552e9db32286d20d5082e725adb51a96e1c066f5524f6d34404c8c11fb33119e9993ca32fdfc706695f186d981b0a2e215fd998990b617228b96d466689876e39f8f5e72c5296e65fcba2e4bfff519bba6b123f242102166cedf9c6b3fea45bbec53a6c165f43b7833b44607a4f2d07659a25e4f6c421885067d05b66878c8ec57f6f7aeb760884eb9decbc3dc079b4be9ad622391dcf4ce6faa88b7e883df4bb03a02a89143c32dde5f31561cdcca7eddf52ddca60b893ff0f2f5edfa92b48fbcb1ccf807a8693f0de828d3de6f3f068747324220b9c0cfa1acff381e80586c3330c865c3ca9a804f3456660aff55c9b1711fb899ed2782a7239492642aa9b8abe1bd2aeaf706bf8b6bafb441b048b3cbf7126de6fdb5b235d9195b1a76d11dd2939cb90ad7ced8c49571cad0fbf693814ffbf91a37844a3b970183ece493dd8385c0c5ada93dc2871b724453e054f018ef441431db516dc866fafdfb8365372f681a85673d319d9c8bec353ae77cacd79bccf1a52d79ff95827695fb202d01610b9ddc78a35229e99d2f19e76d5741d4a6a0a42e26bfe356c7bb0193160f82b897e112a3af4bf482e492ca9c5bd9fc63bb9fb877238297a11a8c830518c5324c7d0066e309bab75a7d2f1ac0048fda80a962c0e2dfe577bd06d54bfc949bf545c5c1393d19df8149f9d2dd45b553f60fc629c0540cf31533e6f2034afb9634b46154e9d20b442057ce814465dcff49153fd00017df4d02fa25f82a79bbf413ff19d7e9ff5fd478a8160703232b9c864d3c7d503ccd4a2379305c7c8fdc7f3b57b01bb2929f72b77d5f9d74fb3b9421772dd937aa66888c0d3782b23571a034a208d2d793ff30c5219fd4ad300ff7d9193527947b34c146db83ae27a3d3f353afeb0afd71f08c85220154e5de48389064343ddf85b822a55e120a8c5f3e705762e838d3d827485eb244a40b8116a28bea00da7091379bed440dd53e51bbe7ec2f772194ded4042fe1f7b00358c59f7522be6e8a89704b6d1c5837efc2c55193a29b28fbd0a82a52f03cd4dd38c74560f08fa170f70969a0a105638c136c54193bb27469296a42df369c5118ec1c5250346d7179daec0890d487ff7d9c0a87aabc8c4dcb19e4c37d09a365f28749fb26a00479f05339db82e16dab377e929dd057617f1e5c3321f76993d8b4e2f338e2e3f68ae80d3d8285c3a0e497432baec5902fa194662f1e541269357285eebbed0de7ca30fe312db11ba910342222769ab4080f133f5296f47faaaac53ba8736105e9b8e817f7d81e5edeed82dc55e3cc7940c3275a38b42fe587b8ac569b3c,
0x804f84e7e91bb673bee6b004ac210c1c2512ebb6617d0f012ed2433d57b8e647f5092c3cbb1ba9eb3575ce88a389b9d890260e4531a267bb85dad2b1b911b561a989d8e3e57ddb55f32e09e6d1610e93948d84a395cebe145bb0825a5aa71f31868bf95d5ab882fe193a47b5e2051f7b0be5ecb3791f009645f0e105e9b8f7491b4555e602ecdef191aeff20bb4db776598193753dce75b25d44659a584c9cc74500e6d80e28ba18cca12a6f661b00583e6fdd5cfd21dc0be2f277c2db51dd419859ca01321c0b99a0b5670c4e5fb383f99603dcd6671e80676af1e8c83278d26810489b641e248935267431e1795d60f84334823393a00a11f69219dcbea57189ea22016421e53be2be87480b653efeb649482a0dccdf6d7d94573657b667b1ce56aaf6d5f7e6451ec8b786475e244e137e32e336fe18bd7f103067df26b8537640b770ebf7076bb738055ca5e40a90adc74876caf09e581dab3665da7b328d189bd099ebd9c0dd679a952782cee544a01651332f7941416c131af3e1138c7b2db80c67290d54dbb04e8654848a34bd59836b5fc12f93071bdd16cf0dee2ca6c3d6ebab79a006db53d7f35d7bc39771bc43d163ef38a130c9ad63fb907fca8a2e03991500ec11f19dc09a0435bb242964d41dde817a439ef02ad19a38680229be4d9c35d9e5ae6127112e8fcec7d5f2df95491495ba0e94b4971f1c93f9e7266fd172f7dd1a25d5254b0a4bf868d8b5477b510f5ef168ef0a7ace0a6731682639f8f5a9531b691bbc27ecb1a17309ab1b5d761108fb403aedd1097b45ef5c199ec8ef298e4c00dbe8b5c4a8c6c921a1c15a6250e5543b49422e850c6f694d93e555d0e1114d7f29b967f1aa16f8b2d8e545895f0f8301c8fc2543a82fdda7ca791b890000aad76476f7057ccb016409a58e2cea55ce0c1b2f7ffcaf9fa0d6fad74ff467c131019ccf5b3a533df89b0148f7713fd988f50dd7a7a03179e6861c56c3af174b7b5de93b2607fa13e02a6cd23056f2a720ce6d87df2dd6ee447a82fc4056a606533b309be56d3df80f2864aded632c3f8cc12390221d18f640743d7d1a17f4e427dbf6c157fc746cd7c8346df2710b9536fb9d5c9d701642681fc0b9721a1d07b930c76c1677fd25e5447005631d807118538dd53164a43a48ac198d8b6a66b0afb34b9c4db2178efb3082346c39611eab8e309257ea316ba9542a3443d95ceff836d9902cc82e265674d32a937f5d76fa1abf0875c29383fedc83d404a4c3dfe3ed829d235f263add99a84a762d2b367cfa13e71302f968ecb9daacabe1588fd2f9cd7d0dd6bd4aba3d005267f768a3742c61e6bcd86ce68c51e1f2b35da431efdbaea19ba09d14eaf953332f5a84d788a661284fa87febdbb96aa7b470e4c3f4cab3eefa26b62dc21a98ca9deacaf6e1984f644c69a1c7fdd2cd,
0x870630a4576b12cabf06345c62be26549420d018cb908c24c2265a0576927196c4deef7312918ea2382b5f01cfa065c9a952ff7aa43e8a03374b6d591046a66fd54b85233a3b108a930ce4b2ed1223e1ff07b278568c232310a1dbaf723c97d8eecfd483c0fefb53e3eced21cfb0b5fa218a91a6562bee1297cc898bc18888aadf7307923b64ab560c771ef5ba0bc817d76d4d2fe016a0b35c7b336513f0fe24583d9e937222ae66704ce3992d241de2d7d753ddf6394616a3d9b9cb62ce0f17ceb1f89bc9c5a246bd1983ab2a71537b96cb236d5a4e0fb3286af54dfe19d355b57e9b1625ad03a7d30a19b429a6cb6ff6191ccf619a55e425e95b739fe46f6770a57796e03df8477402aec4e412e589d14f1031575f9bf0e5485d2e9e3d77e834d260ece8237e7730ffc81ab791650ef2b42e94869c19d9cdfda70234d6381053347b8bc92d4d09e1f3f115a0e29a718e7676cf7b975b7ce10ea7361c31c418971f517c3314091b0b76ad595c07a79f9b1ed46641e58fa954bb23877f099db29264f6e9da96051812ef568db65a2681f81e0c083b6b9df3eb834fa17d0a2cb11d5c735adce01b126411b92da8102bc86431f77a5f52e9763963c24959e39775bea8fac94eec1ad3c5c784069c9d65d5a64c6694247031d69b35d78ba146bf7283330400623d941e6946697bc93be25d0f8499537ca56b54023d536986acd8c86c8cc08644eb13db2f9b8796d16331312b93ba973b603fedb208ea4634d3294d99a99fbaa07be25d995abf41147d8955e19fac33a896d6b91943f8aa2ac22c382395b9923183f6dc6967c5a43b01c6898e99ee0e52571520543d44180dede0771a81fe854ae3fe68677f911600cb1ada39b4b7562764a6da04a852c4d7e84d483693c3995385f68226ac26deb97d1ca62df8a419f557f93f847d37933fb45f8ae3cd2b7369f24f30c55dd7d8429e6e47c883555af8a392636e94a440bf661050d17364f8527053373f4620661b6e0a1251a2d6c20e289078978625c6c0ea3c3af1f0c1aace9a2c4d789b45040c17465fdf81a0966045bf393ad3c8e781a7b3ae572794d02d33eb35d9305cfc07e535a788199415b6f1b2266ed4a2c067c88cc15740631f5d8606736d01046fd4e86d0eee24cf034400d3a1d3f39ca7584cc097ae54e6469ac9c2ee6853efb67fadea3df86a17022170a12dc55b0e0a10345bb631b762f74f779039ea76e91a16489d7796ce58e340fb8f169cf987e20e3149670a135405d653eb9aacfb2e0c33dd31e6fcaf5bfb45ebda399219d45a47fb5b311ee5acf4dfe32ebcc1cc509205ab6daa190f7e073d84d37ef9815647d7bdd044c2278f2167f1229b4016fe7d9da322e9411c0d46cef6f9379993e799f53045aa6b7afef195f6b3596b2535957e4a363301c3027495c1e4d871f9a713d3420055,
0x6feb18d1e6d2fec87da1a1af2b10f428b549702cdea2c59a64347d2dbb522c2fe706d66531487500a726186609e1cca41906c2a53526ec024a42387acdb9d079554348c544a74ec741b812e2cfcc56569e867c7e1900f5a8ada509cc03703995f48163c496df2e1aee869d09c80fcb8724d47d965610c48c9c1c65989af93294a55ba3440b421ff7ba8c4c65257a71ec69244ecd4f2bead9d4c6d82f773e30c8139e49795e31c73ffe1fe5fd9b57274e505e3bac7f48845e8246d3dce2a18f6ef92d5b972dac9cb9bc83f000ee5fb9cca61b2e16b0e3c5f05fae1ff4165beda744c02b13dfbd4c9de86d6922251642d30a02885290d3b2e4eaaa21df6d910f344a64b89eef4d0b6f6687eda5ca8437d48e3b1358985f1c86a5fd381824578d5fb9700a56f0fb5c4cd128433c6197edf5ea20057d231053db389e6c3a539ca8ffb3f6c4554f79d4bc73994ee424225975094ce350ee8aea88d3e950931589fe7268a4a77fdbfaf73d2eb1d357371d1fb18f88180e75be51d4708d0d5cbb6c53d4b90907b3812f1043c5fe1a5ba55c12977cc5dbf5cc28838b4ccc05aa2d5afa1cc560e8912d0a084d602e9c3ec585eb1ffc96fefef8b9be9cac456001d260e79f335f2c13413945d30d8f5b5b10c99ad54968b187ce0d931aa27910f93805a9e30d9ff5b6ab3aa7838d2dea3a9119523c156c5af3baf3af5221b69da117f86e3aefbff61e5e8dceb6aa8a568cefed1948c970ee2d19beb102dd62b65dec6177063c653aac1e9f019124d93eb5bce2373c4f045302186103f3fbfdf75998f583ab376a6230fb0db200ba4b54bafeb461d93916181d349db2e44a2d6c0160740728409cd02399302217b2a76f696215e148cba2915576a3cd13491c71bedb1dccae5a3d0145576d8d60a804067241090bb87b5671a2dfe9c6e9e2ea8c07892d0ac453f7b4c8d87e97ac67327b3ce5110d7cda66ecd19d87a9b3159cbb9695f7b0d30921582b98abcab2e811e3fe2b4f5db202ff62ce20e9ba29df451ed33464f2ba0370b599ef19595e8e199d80116d7940aeb7cf8e3a36e933ff7c0b4c7df8a0df6634a88c6ae40b673292e447d380ba381acf5781ba5d2b5cc91b00728d5ffc6c2e233cc70fd7c0c4046843fdc6b6c9dca91e547646f25626eacb709830d187169bda401a046a78ccbc43af8840863a75fe2d7c4b6af2386c9ed5760c05a8542621ec563513a3f557f8d4b56f856343ccb3cbfd16f8f6bf9c9bbf9c5076df5d8215ed638ff7db340bcfd1f1132942d862bf4c286575422187d7e6620585b71d1c05a4d2a077dbd0f6728e9aeccd8e1d6ca659060a5731515bb2eae40bcf7f265f58b9c0096fcf09dbccf5085dc2b47b4050dd829836fef01782eaa5b09c30b93b0845806af4ba78456cc04dbc292a47481b11b2de6d1b789ca35c4800f3ba6b54,
0xacc811da0a97b6c6f6cf299dd543f5894e153f4b470571af6714b71770e3458f4e0fe78bbac8ca92287a9eba73a8db3d072d39b562a13352d1f500bab79b334ad3e79549e876f50d43405fe13f9f4468ea6f9cf281ccdf8ba31f6c3c3bf9e473e62a24801ce980fa1e57d2e8e73e582a3f0fddf9d1ca6723ce0bc39a16df122fb215daac48fec75d668dc344037cca341c5446f7352fecfd65fe88f3b316f7b11c9cd64ea88322f0827336a63f24d36d8fb3f542482f54e8d0b45522e9fb54337ccc9a6369d965d0338d2aa0bb270c6b16023d5ba5e06c9176976a540b13fed8e795c26462e67e25e999c2404eed78faf2d314a628d66cd69b16dfa301c975ac8eff96b2266d3db352e1ea743a0a0fd22517e4975610df0dd00df4807ac128c296675a2d4ae5c93b9e1880f1aa2ee1166f7b5db2df271285e625c77205f61e2f4594a8621ebe5473945bd3bb041244bdb806b5ed0a04e2d434577062f584342c7af213609e53236a31bb2005bbaee3f6ff48975633ce7eab12702e854dc24a41ae8c20f8d87482c19150f5ecc8c2f7c1a4dd538a987786e54064b59fa8570e699f0ef9c34e3fd75b0fe0f4d7c612d34fca283ed4ad696b5f291fd6590b297b490b1048a43f00ebb90fa2c77f41c97dac0c9d87224bd22726aef7e457a3074b4a86d17ba3f0c820deff2052b7bdb95bf07c1b203841ce06579d4dfad82278756f288f6a6779b127042dea2b2c6ed7085440ba04ab9f52b740cb5bb8a48eb4f381c1964a851f738081af2a446593a761b4ce106aeb6391725d046426f478d1d111a8c259bc2882fbdb4a48177ff18bd702d7c98320ebbdf51513dd2589e8dc9a99027bf5bb4767c47d8e043e3faff618a1460974a3aac3403b8d1e5e96323aa92ec7d01c4939aa233cbbe7953e61bcff601027b0067de441bbdedd958d05d3fb7cbe9115e68c976c5d8efa78eabea4c406b27e105357e602bfd0732401b49b1a3a518d1a604dddae409ecfdd72c0b6ae8785d0f01d50dc7b334179dfeb519cbf81e68956acfad99e4f93664f4ae0d53b4ee60d6b3c8abca119c2e74aedb4af04e4d7febe3374b0770cecbcc40be14c201f4be053d15ef86871575f5404510fc5a02b14fb0cb63c72e5eb4ca6203ec798f0267cfd6f3bbd21896810fa12cad04595125f73b916ef341f838dff6f05a954bea6b7194a7ab06794ced9d7da16c3f2946ce46c14c76bbe35a6a8e5bd5835f5a355b24844b51231fe1f3635f75031f35f57a83ab9403fc8f8bb530fa1d52202393f639e73b8903f14edea5272108224718cc3435798ad14bf86087d11a9158367fce50cc6fb903a2fbde2fedfb1483cc42989ac66bed79c0ad996350c6cd5069e10e19a86d7df60ae6162721f85c41781ccd4acf972b0cacc57d6fc5c1037d858f68e509f035342e68ac2c87000e20eca,
0x3ef8849ba2f0eb16383c68b4f296d6a6843ac9439072747eb6ef8febce886290e9433c00f27390285879a8943018d3f68ee1d136cdd2dbbec7f9bc70dd78dd53eacb511f2494898654fba3b60e7fe46587f4617ed7e43c3baf230bd85eefe9a628d35fff13e23000ae20c27941543d8d9603cb13eb592da29122585aae92f20ba86a36895c2a8df70c0df22ca2c6b2b02fb507700decf0d650e4e4016baed6a990d8de398cf30b77562ebb5f43d278a74d24f9ccb8b19acafc5de3698cc54a0f95053d78ffeafce83bcc3b4845f7be59861d1759b502fdef8cc76c77377a7cd9e68275240733258666236ec568f17856270b08ee9a493c2badce44afe2db6926b1c539d6de40e36f75c6fff83bf7362d659ca6e91f53d6b101178c3478dc9ba7ea9de394a881c34beb362f2c282ec09b1b9ecee604c3ad2f4812ad1bb100324eaab3a4c8180b0d47b9783c9e27e3d7e3b2e55d417b189b2edac603d1ba979dd852316fd4b78edfe755f90383d4e3dcc58b96b838bb63f4580a362f88297a953367f37affe1280a0e4e72f1d2fdb8a0389e3334a386e0e6c1c103583f841509a34987fa302c4e85919fb0e5b00734c91c46d75ef7ccc50f47e2c8d7b6648a4be9a1ff9812005a71da0ae16d28a5e3938686b17e904573be6adf041c43091691f9b62b4b774b8ff7fab6053a385ddee699d7ec4cc7403ffe2fb979fe61867a86419880ddc198c33f8181a2433a7a54a18df26d7caa012b8145c1db6f0e42cafe9b25d6b3650a26990ee312ec59f3d13f8e4ee3fa44615c31cffca7d4b80d226688ef244728151d598e3c1d95d53f662e0c7a9b193ad68baee55c13007cb7a9a3ac6914b8ef014ed9951e1466611d60ad332627e798a545ea3a55c324b87670d7b0a34e37d2c005c5a35c0af6c833b37abc47d6a595af0a37d87077feb33163554bdd0620a3fee93a7d27916556e076c608058bfe69524a2c48dc629141b3e6efa054323609d761a4461a1eb3ad5704038b2490cc5b6b00e58451b38319be0ea8acba69787da73351c4d5a97855763cd9306154b0a985b8a7b634f7497ffd88a079e6657c709fcdc4207b0cd31a8656973d6aad0020d7e55a04fffd99ed06f15732d4766ea5ab03a6ccc67f814f9ff968c5d4cf081f1f072842b9b6ab19ecd4f2e0b09a4036eb17755d19c80509b24be2f03741727d3a1968d7cb71463e141b8223ef78491ce55103432b8686a24bfc85eecc98563bc0d87599eeb1421890de924a13c1c4c177ec3e8acc06123ce56ca2354a5f3057d520d5f2e9d0bd158687965365aed7eed60ad51d74a301a49ef63cd4f8152ce29e8fafb213f4925a253503592ad412f0d6ff464ac24b38c566b58020234eabca4d6625acf237e29baad222c33406a4fa5370f9412d9365f7c0123a90e92bbb0ff8dd1800bbe6277eab5d0c6f,
0x4a7011c6fd5674bcd30671c08de432574fc528125f78b8fffcbdd0853779c16818fd1d4e7d547a279475401b2d03bf09fe648d70d6ef2848c34614d3e1d8d51fd75c26265d131e96bd98b75cf1ef4e4f3948603042da83531f2f12770f63c5c252239406ebecae9621a167e4ec0419ee542de61984e2a555c72933a9c580a35090ce0145786c20db830e468880346010ab5a540aa688e012450f277211d9f1b5451815f4fe18b8a6ebe7fcdd635550942d874189f5c75308d2b4edf68ff79c0ff253fabea4628d4b3503c7aa8f4ab8848112c58279e6e8df119a4a716fd279492a957409b2e5f59e9b7d2e6120d4866043cd4c7a9882fc4451651ef01ea77881c51836b04dbddf088fd36af4e400ecd1d8fa0f26afdb151ad19b09a5ab4cda3ce1374373bfe890ac6aeb52f04961b27fd5ec0db45e648a43200f180e1e674751b40204f62d018e1190fbc6bc3aa8f5e3bca8374a3516e62d565c0eed9ef2f24c8da08c85a0a438a250971b740359becfa06b5fd44f52d552867396df396631af32c075761a5d8ec01d34fa28b2b9d4b34696dd80da529d687514921e9fd02aa704c948f5902ab78d6a7254277c586c35b01ad7f106db98ffdebca37b149fb1acc1ec64da8382c7245f80cfead3d4dfcdc0250067635a7d695410cedab33f9c6d421b8409308293d61397ed0203c49de8339d2de0f35a212b910204d788af3491b46124801be06bf8bd06ff0607486018b9f0fb95bd16814f478e0615003d10fb2acd5097c8bc721ca6a6f598f5ed8d846e1f0ddb356c39ff2a3824cf188267eb10db48b193f34d3d345e9ee45cf77a2adb7c9baa8ca4f6285421f080ac6765b5eee0c054c85aea5fd161136a2c5057d042cb6ca2ee8a17a5901be142c43dc80be1c07db8459f6635708156ed28d809c154045a7d7d677a42669b2975849137cfd550e9fa55f849b83184c8615f01c96b5219ead3391cc23d62e60a8da158a7f3daf114e79e5ce12457a81cbb1f0db5b7767e1356ec4a9e48ad5f47063e0cf063525781ee87f6f949ea50087f55fb7749245ebdfbb1ba9a3269e4ac67672372f965f6c065952d977a10dff436bf6fb8f7b8567e4736a107743e8a084a96a19d7c2aaec7ceea1cd56f3dd6c709d8de62f83786ae70e7524ead82fdfbbd6b1140d538dd96a48f0d8d68b5659d5023f31dda606db5e7d8083f19d24873abe2f997b5bf768ea20675ee3940c2f4a495f629812f3284735f42f4120800063e4434009db0bb2556fef7acae2882082a89518983eb2e8cde7522c8c274998838ad5fe72aff6256c83b141c98762fbd8ad04fef4b03c6550dcc300cb1b351b523c667f5675ae53d1760e9e4d981161ff32771dd09e3b6661bab9864c023bd415364f6410e0c7d03780f54cf8049ac0647cd9d14ff08d79a4b17a1b1efcbaeb900c26f9126,
0xa687f01feb03aa748010f916b25c39c7728466d3f5d8151346297164ba7639685961bc250837611d01d4cb0cace1c985a40a7d8d9dd5517cb768eb469a31afe0559b00acdac5193982bf6009f96ddcf2348ad66830ce5a1134e4bb76704d6378be11ab4b00124d50068d430b563c678fd854e635a2ee6455ec0e67aaaf284059ac41a8be4e8c6c4cf016d27c59206a3084f393020377599d9a6fef0ae6c28e0912e98f6762f760b6ed563b119f1819e6019df2e11999f225304799f5640ce183692d5888bd701e8e86502532fc76d71105112be998fc41e6c27d01a5b4324f2594244c3d4ccec3fdd67a2b12fbd5613b60488e05bda303f269866080dc042b50e378bee2d71d56664693ccb025865bdc8977d0d22ac4864726e4efe0e5009c45d7d337ea400e664b0cfc95cd0100d2788a47c80a090147c70701e636666978414073a8648ad651081d7002d441d2b2d1a1cb910794580973c26b6186ba7c4caa7a4aef6df33174b8942a8ad7924db441af8f3a4b2fd8c696acaf4c5846f872120285ef44eab7fe7f999b848fcac39c26731f110152b8bf984492468144e7021b3045c64c083cfed033cde8105a6642477c6dda0385b41b56478f3f6b580946a38bd63a06668ef6a2e675875c3dfc630110e344ceea1716c54a47c36483dd9efc18ed031d7d5d328fca7dfad2bb3a767db3faaff6313d65dd809056bf5972d2d1e4d1a8f89aef4d4fc303eb35ed00fc9fabd82829ee21b7bf54f7c95ba86c49bdb720f9f62258e6b1a84953ae2b4a63ea7b5f057b32cfaa3b4fe2cb2e50a20cbdb7e8c08e0110ed170acbb804e23f25baf2274a300d64b5c6e07156071b0fb179e43bf88f727178b06ed3f6d403801e473e3573be99bf262dfb72d7a1e07b63f061baa2caeec41947d62c2fec758d5b19645d1973e1eb64edebf7b730c8c41cb0b9873b2e592446ea0c97c097b36254fd7753a18ca1b9b98fcd43c4ec3f93680dbc5b1c1dd050527fe283b9d1c80ee734d744091f2deba933fb344e1a6e107890deaa4dadb18ba94bd00029a2fec48b26088642f5fed7057498b91088cbd0ec2789438e1ec8696d8a42f2e6814632ad7bdf83a167899714f21fdbfe74180f50263b7c71663f578200f43b69b1b463561b8b6976515e092703e05215ef32884d97b0583eb963bdc4152eb152acc6a925b2b12cf00858a0c3e4f31f64e282a8f11bb2e019fafa8ebfdb26e074122325665f56b4ffcd3a03829be9f5dc498c97f24f26a738ce8445041fb494b5ce77a72d1ac872bab2970e7bac718c02af8dfb05ccf19c457ab9e7c3f41436ec18b0fa99e5db8620ab090f6a05a5a4b7dc38fb56a68cefb3578965d21b5b3048f07d69c8891e38ac6d0b65db33165eabc575acceee44bf001de0041e5eb8eb5c86c0ddd06caccae593c435925ca623e78a369ac2,
0x28d4ad522d966e9bdf63b3f8432eb5db406d8f21c4a6c4e5658174f2104b2fd651e6808e6021130c5553dcc0344c4552e3458fbde7aa9deb646aa9b5530c8b1c4725a9d4c6c70637606746e4ef06e77109a5c202f318be9e3b1f5c2377c8bb3a617de83cc5bd78d2bb08b5641a9b94eaf96d37cb64e75b163bd1491280391dad8dead78e11dc5a774fc94ebc76ed2451d61654208b21ba41db3110baa346be8b7f19340a0dc811ec652a5c0456326cd613f7548e4d468e01f0a09581ec67d68bff8073433f5575af5903f0acb91c39b4cd3a0bac88f538b7bb66e2a955cc538e4d88e616857c5549020d1d373c3cdbf567334889a119a251f06ea6f54d77119795a6f73820be79fe039cb8dec93ecd9bcb59ea5ab2fe0314edd8c3f5494e0641cb558570e899c2a51c6282003e92ab66e188a19989246c118bca128c37bdb2d75e64e0e1f19c330c443552dfbb73ee9cf99ac088ad7efc57debd6f0d5b2d11bb58fb0bd65fbcdec60e12f05984891afd2dac8b3ef9b7f21ad34e2178a145ae5e6349adffefda25e6303339a219fee8334713547969d383067cdaf84f6afcb30e6f6da962443c07fbf594d48a8dcc20c3b04b13c182069720a2dee5c11279bfdabc3ab13a961138b9002851f146a90bc46ccbbc91a878b01782cbd93bc802ae911777b760d221eb02e339c08e5793913bbe8f067048e112c9e8712e1db88d9c24207b90660f9b4b2593a37079ebb964d431900a51abedf2c4688a8f1efde948f149601fc00d9c30b2112d01f4fc56d1fd7e2c7bbe24be29d6935173a894b906be99daf38d68192a88095e751ffbeb3ae6f7db4ec51c70f84836ebc700c600603ac7d8c3cde743a0c08d054938a93da5d9822e7671a115af6ecf72c034b305eb7e481509052a00901cb37f418129bc060a6082bb6ce7ef3397576ad6be61486f50ab4dd3bca8af3a0de0dba2f10a0e0cf2d2fca5c59a00f07460392d4157c4c9642f20fde3b117d2f0f966a9d68794fb85722b1a889cc91a427401cd3e3a4c79d760d54ed5a0c823d3bf89550d9201757ead96621634bb7ea6c9a26bcc0a179ccc3364af0206f96652235f7580e6f65c5ff2efe3809fa4ca4f4f9e7c95fe901643628d724b0e79dd7a172a6c8438f493668102f690927ce44ffe97b3dbc40aa94b0913b0ee123af418444a46d8cf7aaa58fe436a03c610f5ff6d47b7125cb42965dfefa6d0641fc45ea9b16d98eca4c9f40f5ed84dcfc5c65ad807e781be3a5c0aa00b5ea95e6283d99b0c83ffe8c097779aa07c188640e04fb9ba2af3235a511590078805b2ed477e6970a7276d832125e612f34bec7e4578702a688df73371a0d081659754a028f53fefee6195915d42493fc3a7287656fdd5f54346d75dcbb13ebb3aa70ab0fb040525f86a4d7fbaf29610d5e3d500b7da342626236b0a6967,
0xc7f31e763046d101c1e22c41c8ea7aec9c48d33c390fc22070362f347d920062d0a19126382ef3553ca73b02f86787f1248cc942e634f8de5bd54ae02e396692cc3154f7dbfce1ea42d9a02e73d91ecad1ee9b5d3dee1a9b52ef3f2bb8eb8ade7639311db38a169b2e5150b14f38c4ae43dbec931f6226ec01390d22dd16705430abf454771803cf7de11987a0dc0fb704df402c48f2f9c605ac9200a5e9443a1f5f127d54deffb1c81d4295a4f0d6f9529a783846e1d36941b514acd1424828e4a9c346c15c2c307bd7ad7e74da294c2faac9423be15afa188d16d3f7ace1dd6e8984259d2c8933345abd722641e4a749f711264a2c724ed5c29b86ed6829f94665631eb42aea20034183c47cb0cc5ca1edb8ef099c9b71fc4c726e69b31f2a957e73fc23b779ad8f8fef7e3cc268e2446dc36b2a644a02406593aa6344573eec0820b58181f9ea839095b6cc84ecca834ac52cbd903bae5a9634b1ca995a5a2d8ff3d37954a058bc333677d6a5fe72b6b16d6b34ca1007530cf24b5a301c66b43923f06366a441ee9af2d8ce3846e635a2373d18ee9604adce0fb6ed28847e7c095fbc4ea35fcce41b379a1f9feef9452cdfe026f57c6339e83d68003f80543130e12cbfab92287907630daa8bd1e728b51b554019b7d3c3998d0940e567662c8b400f56134fef029ea2544278f1c62604be6534786d48b19062fbe090b7ae2456e28a7c34e2f668dc6b675480452e332acf45ab457f87bc4c3ad1373bd5e0dec3ad0141a81a46a796f1bed6cfd6d729553a6fdf7d6609c8aaad5f7bea29dbf5385d6400962ac1b5f4f5c280543f6435e9dbfff8a7792fd1e62a27be6ec24da7e416158b6c3b326bffa6951895bb1d835ceb3e83ac7419c6282e19154535a9bbb3618c8390d6c37b7ea6e30480f43d015dec7f5c3ebcc4b3375f1f14fcb993f9ba2ecbd9d6b5a67db5bf14908738f0fcb92532d37a0e2af75632b90ed8ba086f4aef54430e951fb1bb6a8c9871b68a2ccf7e134410135a70be3851ce5e908fe7eb85720280fe538bc19d26afcb4a7cb84b0d40f31744b711a785ad6e02bb8760b054810ca51c5a9bbc450f2535430b94bf0b25c8d23df23a06ff11e85611ed0b78a06d0e9da3c61054f213005ca43cc5ab84799be48cb84570cb13c545cce48fdca71148cb98818bdea18905ab10050c41ee279c4311e1ffb9459f2e3487b60a6cb0334cabd55d573fe16a1f9965e30098459c2f91415ec318b98baf171d454ba53c90b0244106a975214d310345336b431302cc97a0ea076071cab4ad16f16c5530a77524143c67121e2f8060736ae36db12a90a8e56d75bd8f3207cc9f7b28341b5f5335b48082d36ab399f6c044e9ea74e75dec75dce43cf96f723fc34a4ed9fdd8e32793bcd6195dd2609b7ec88cf3dad7ea861c3aeec0f00f900f8fa1,
0x9df27728deda0c8481344b3cda974a573a06f0f9272e1118310b9c0ad3410a0a7f21b3c4fd979f8d9fe5618075a321ebbb2d71c2d2034f0e5b742841d70e8b4f3d19b4efda935130e089b31a2c18961b4ff549ded8f1878fcf726ab66486f688532462f063f5998342f4dd0454b8734951337cda1c7e3861d726f8533d14448548de3b9e5cd65b231ec2e8288db94b20de7982cd0fc415e30ac21f8dd3423c5ab6901b4b3de63a6d9fb3ed4d69ae86e9255f702922734c529665abdd48fa33378d12520b6780f042335aa622e1570a146757eb3281eeb86233e3501f787c40401d0662914850b1b800413ff5be0ec5b1aa4f7440014e85e106de8cd5b3d4d68e889232d4b89aed6d32f2eac004782823b0308eed175af88319288d81bb634347ebf478c2e30b7a7bd377a327fdde26fa7ffc4fdd6e2879204f185a0924cb11f2b05929eee1765891f6e97615dd2041796ac78407a0b2e847ea0f2b939b5ac863349a5f5154a8ba8a18fe33c834c77874d7a1ec664672059887c7249f9cc55261480b10d184c80d4ff21899411b9767a26b2c81f81e56f47ad796e9dbea526d79f36546b2964dd35b3ea285a28d8fbaa7f0831e2b56d679361b474e4c4b01b8ba69d048cea083b9fb187a972d53c268ee8df762ca9e4251f5c324dd1520ba5caa11aa813704a77fdf5aa3806b74c96a466cac068419846d9383c3884eb766441f5430fc0b6d9d53138cc892273048fccae827930000322b6e0ffec15e04b3c77b5f603b88bbbd9345c15ae56742319c54aaf0e9204ed7359b5bda28888259cd85c2809b245d199cfcaa3a96ec48fad4497e1431120eb5ccf0d259cf8e3be409feaca6a797098f7be38ee3e72396e4ee208cb9bb275250f4fbac5b5cc038c53adf544177df845a82fb192cb2c8f606ccfd1d7b732199c5386db2c7f9bbf2214f92d7d16b9d676cb97d32e47ca7985086f88ce013dd7783aced40200a6ae4006bf308a97d44cc7e5c76e18fc44bd7145413ea79cb6138941a661ff34c7054f0ff28c60c91c90b14a896a61167670e2c72ffc52bcaa5ba18eb88c1d405117bc48b5e677659f7d6e2e205bf6920d265c2c8df9e677632a545cdfdf02147512c3c1f82212b2ed839f49ada9361d64d810de1b321fbdabd83bc751b2bd5044753b2477ff20da1175bbb43acc37e7b07d55f9a8fb7a17c0ff008eeca94a51324627143a8b13afd41d819d1257cda8e01c6a8ed27903cc3a7eee7aa7390915a77c1445599de8a2f7940b4f147b5bedf5866fd2142e7ca2d3ffc00af13e80782d529b593d930f3a04702a72678b9e84f363385113df1b52e796a17fd254f0979ff0bf40d627b52a08a40598c8b701cfe608f86f0d873d1d61d8cbbb81df8d3023f066005a1c4acb90095b6e501a612934bfa6d97f6a2471af3134ae106aedae36a126227,
0x77ff984ccd4cd89b81b3f08a2e6f697aab957f57031e528a6cb763e604aacb44a6fd4cd33dc7a7c123a69002b8f089c5f3cd4c0273c89c81b723837d60078367dab1d303a27b095785e932d0dcc38e09d736b0a6d89631c3534d1477cd8a08a29bf1a71875d653989c9a0e481a22fa9f1138de64c1dea76d41fbc62415c5961c5498949218d434230b7131401a3be5f79d0008a32d943535facfdd63e9996475c2546d18568168ffdfa658edfd32fc25b4fe1703ca499630c80ed5c13ba59ef08629f0c6bfbc0d131488108406d36db00be815d181b1974587bd5880d18a3165366c1a58fa5dff25f45be23a9a40b99c6e2a59ece9c5aa6cb1a70ad77b0ff16bcf73314cd06867607263151555c3ea907c5920d145aff4204057683a35907843ec258fb681254d20988178efa04ca7127b99e4f1259273faeb55e005ed5fd2aa3afabe6835cfe0733b5db470426a6241329609590bb071ada6b1019c42235cfa0714e1a7c3c67948b7b0d1a0833ac84d20caf640a04ea0fb9cc1b0a17147622394211dbe5f3fccbf3e063f937d5a8cdd64da38709762186b27e1e2d373cda4f48a925e1ee684f80b91c5f126d125926be5448185604522505286f3ca01e951e109c99af95bc35fa204f7621fe99fe6e0c6110287450310c33f87b2f831be83e391e317d3587f2cdfc3e009c50d6de6450c6e57a27c1eb44ae5bb9cbbb1a4391a06d6362406313f9186d516c52c1b2cfc3021f9b9511f3674705373660a828950fe0ba0c9328a61eac42cafeaa75980d6011cc95d4b9d7e6ba2b1d3c91af5df3a52001fb3953d579e1ee3f3ebc8c3ee5a97a72033def3c90370b31740e70329d508ee701524fda931ebfaa27f24c21ee3921479bca89f219f0b7b012521696a34b1645838b6220d1f2f71d51a977df9ab5f32465e13be9fec28e20a4716cc1a9c2958984884be0a1fd360b59095f27dafd5e47f4e76956948a16f18b1ba9afd0b0293a04d2e48a43f5776bf2e77883114ab021840d659dff3122efabe3ffdccf5bd59401bf6a41d7de925fda951d95e4df3cab8fffba2fcfd4c5a2d5a32b547cb520987cf965dc9ed2d4b9f48610b43ae30de96f3eeeb8cf1bbd71c75939d0622abc30648aa7e9d117727eb6a747c7d4b32b9092928919544dd6228410a2ecc5b779b2276676a87b807012d41aa6f9354a87b849f268f22b19d8964dd0c57fd662ead80e90d2645f63f34d27e8cea56cb57a3384ad5ca6c34eb18f8d38b9b5fafaf92ee9f441f0746fb066a275dcfd5b091680f88952eb09380400a6299e7945bac9986627abd4cff0013fdccae52755acc56ecc0c12070bf0341fccd8d2221a855fcd949b2735b0251ad63e1d678510f71d710b4ae3534913bcdb22339afbff7a2646792da4d570d7355fc63560243530b14028a2b2ade799b258c6d179ca7e,
0x68f1e7ee13420f7db8d217d1f12b768862be934e37cb54c50e110e1c0eebe0ed743a2cb115ba7e649ef0e9399571bc8285faa7020b03bb131f10045d58aa69c107791ca80e2b8cce422ce74e61c71a8c356c55de4c86076f103857eb0bb177e00afb634babdf958c10e0af03199a2c494713c90100dff2f20872d6ce8c832aca5ba98ed168dbe7ce08730d194a3efb217b9efd21f4b69624a1d2ff9bb03ce461118d7912cafafe5ba68f5784794a143643085cf284fe1b2bbb3a0749f4a4b08267ede82f751eea962678d61790e68dc1a491aa6b179aced34b0c61599c5591116c4b7d80d2fce41d0070a205a0a000b45ee9fb2f6fc30703df23a4e5f09042d12f89be79ed407bde7761f8f0a8e206e77a6025bf5af08b52de456e5b21792aa07a2dc014fc3a27d6d06c23333dfc8161aaedc9448ba836ff64a3e7459ea6147e92baf36c29b5d2e796028832fe428beac6d198af874024a4a80064f50b83d4a5837780b5142b34db4c3f6818eac2e9172fff632e21ce982c3697ae7e714341e685e131134319917559a37ed1a166b76bf2f7c7758c9d6e340fe553b4d28db6e40bab60297f6fccbb642c5e1fcdf67b2439b49263779a71c4b8cf411888a710b4c4c4b5caadd563a7b2b0c3d45adc042400a7ececd3404a2dbf189fb525d05240e453a4b6db47c3cf344abbb8d182d0b347f7493229595b950bd6138b71b8cc667f5900cdbdbba1f4efb2dc108adc3029a8f51a9e1a9bff1af0b250fd9f854be174cf8c3d8cb00fc1f2562d385535f8063837cd04be99bf6232ba58779e97c4bfeed9b29390bc5d13ab37f16410ba480f079b5a06de4bbab444500067accb46185a25cefe85047d7d76b39f537e9f8c00009549f28cb7b2cbc5b027f5f6a99f05b4ec499ed6a91527c88e4d492fb52dff0cf0bfe762c2d92832f854aba9417884584c983fcbebbee2842c838f5b3dfd52cc2678969d375e56f555260d617284d8ce2bb620903a601e3b689f8f764bd31a76bf087692b4abd28d7747141c5b43e2baf3613bcb95969af882105a3dd1a3ff7ee6b58855dbea6b91dadadff8a34fcbc9322cefc168b118078da8415efe4b46ccd079765f85d07094b8048c9fe8c3b81d42264b3e695e35932a58b06e5d5c2febde62897a65cf4c3ba0029e176470c685bf0bd1c5a86504bd4a1a3dc342c5f8d13f76fe447311bc455cb9815f178afc96feea4d9fa713d970881fb89e0d29d7743aaa9c95ddee6e4742e5ce0fa20effba7a12ae79e0c86900112efd11b4f3bee53b43e29b108bb5bc235ceb33b41e216e1ae1e4183ae17d594adabe5b60d98602b2ae1b4b3c2a6a334dbb67f9f1be7ad4c3ee5ac59bee7275b635f0707e6ba9ef68bb397418c4666bf66620eea7658702ca0c496a7d637dc7ac1af1a9fbb7fd3ff4248ba4d9a2c2519c562577c4a96a,
0xbed51543532112b4128168bea10000954b054dbec1dc69c8a8d5b6b5e99988b20f88f99b0245d7899874d1816b5cf64116a46778292b3be406e77716c49c95a40af3085093ebd3774701ed222bf8eeee59e7e9865b1f7401bd08a048262f9ee230db656d497181cfba5b7440e2ce2f937bbc2ce74c5a177688c5115096026debd13f1f03cb373e456b2390ce1fd5bd40de63f473a1f4d9da2a0c5fa0546e63496fc83f0ad2bf4c18fdb9386071a02132212bef98326190341e889d7a46944b7a813a1c49a7f722ff31d822264a4c584c487d48361031ce80e77c26e5a23594ae109e1f60eae6f641fefc6b8f4b0fe3443b06299e02b24e99ad77cc64a8a806c036e42cdd41d2e1a29a96eda30765fbd7d4e71edff3e8cfd3ce557f2193033d43ffeb71e61b0bdbcd01438b864c006f72aa56b37ef6f6d69d26e357b39d52b0900bb3844d883cb52a980c262df13cd8e4d668a493dd23137dc00f9ecd3cd9cd60ca7d0571c5b2860650b1e65224e83fac8269c8230ed37b80446a681c5ff4ba5572f71bdc3c0d79180fc9556e3639c2a8742f784e546a4a4bd560c3b03ee07a6e8a16d4d9ff8e062d9c4f113c75fd540b64328b4f5ddd4a4fdfde71c3d87c6e36500ba3b9690cac8337c9fc8b0d3b03c08ece94a79a89550b418312bf6e672eed775cb9e2529bbd0ac9886a26d528322b993e50ad843af4aa8071e769d88f8ce2bfa1ab8fc0ea0807c8481ac6ad56841a9abc75ad69c4f172624d0f3de7282ade9c9ecc1db457a33f1e9bceb527ed7f4bb45d587026b2ac911a2600b2a044ddbbde548d4425b34e8c5e0eda7a60a40479c5acfa5fc1f084de6025cbc050951b19d92e6c2cab80dde258f79aacdaa7962cdb9785769181a6a7a0ccbe8f7078cba1e535a18a448ab7ee0d4251123a3e09af0dd6e766800f523c089373808df07008ddd770fadfe9b4ea660a8743ff11ee17e2b4086275aaafc384466869c4a0cf64b009a0e380108974c081f400438717b405f531a7b6d568707940ae8e664f5298a2f3b61349f00a723462bfa41ec51e5602f792277ce2acae5d681ff6dec0be899a06b681de1d6eebdcd43e0779b650b090e4bbdfed9720da2f15ed5333ed94bd47bd43c8baba7bf9b777d0ab5c33c96b4d70789b961c28c524223f49d32edd368c743d74b063a46063ef6d087b4ea4f10bf1dbf316c2217111497ad763f57db17c30056280192cbf7de192a849e27a582999516aba0085e177f0d0c0ebcfe3a93f08090e2d2d205aad774b7f8dc72851d58325d6f90ead7e5dde6466d045bd91ecb7a7c82cc2de3171264a679b295309c916a93cc47f324d48a90cd3bb4240a874c26ff835a35f5f1a73e5b4ea078551245a4ef44a8eca59e6c9ec3708575442f959eacd597676af5419f4ecaa0b1fd2a3c85ac8f4a4df6ac45999cec0e24ea6,
0xbfcee81887cfa78df944b7be2f18a043bbda1466b833684029493395ea8bcead332ff8b9fb9c9400108a8ad5648600649e43b855078dbae743bff35e9f0c560f4de60a5172197e7f476f231a32a33dbe27de880632fe5d0d536256f2860389c6be5dbb7d496aa29616220758ef843473880198f7966f263500b2664619ff44f9301d895dc3f5fc72833d67444b0e12c86da55ea623fee2c8404f40ebc63a2c5decf44fcfaeae05caef56b5eeec20e1887224fc49d68105d32cb5b60ee714380b1625ef661a38a1b1eef3904ae62c070e712085522bf7a0d6572a7c4e1a14caf5eb5f169e16418366895d9136695934808ad05a43abb4fc00b3c028dadf37922df4e9ec139a9ffac24c21334c8214ca66e363d867abf94969b031bdce9f690ca434fe73a17000003a9f07986343ce5a373cf1c5c8d53c97d6ab3853ff4e3851cf2ff862f17d847f6350c0479f8145800d974eaa1ce99e290e595f7df479ed436bdf8d3b97883d7708cfadb8cca603dcbf803c8f6ced6cd6ad29795069a3808de0ae3fb5857c67d1fa71b6436d02642f0680dd4fa44956d2ab1e818f890d896f4e5516b3358d7f851a048194d763f4512d0d3e24af05c14489da98cdb2ae562371d20fa6fc6f4e0f51c3162349c910e00b16c2197705c09392466e1ccae2459dad901d35a8cbee04ce667549dd648d06e237d45a4166bbbcff94a0385665d80e68b833cf6525d6d7eaf5e174c0f24f0ef3c48c98484640cad23fb6b92631426d7febe37e6c647b2221d3fe77300aa98372c5887841fd68650f88f2d7fa1c5438b0c3243b386e4ac890022a38c376ab0013a8cc36d1160df00fc72cb1ce1b9ba925f74263a1e47dfd48fc7c2b9cce3245dc366acd3fed5716ce76148fb5b5ac3233122f9e0c29079d8891da3e88a099d870f3360574b74d28918a5e760ad4c66813eb38d9ce15168582cb283a409144978422b172edceda88561db5150095b619df9d8ca896fbf2293b980f95ea715ebaf7bb4e4de92c5a87a57d0c090cf1417ac888a4eb56e7a25f640de5e9d951bc5ac72b99da1f37b49f6f8c8e3d127902c079e413dd5a216c91c4a940fd624e15ba759a084f72d098c6e28fb319c9c11e2d5620140e13df976d3788c36dd7e1ecacfc8278f7199a2c8123f8ce13d9f4a9fe12323ee0f7e780659e30ff7fb389d80337900c6194763222ba96783a9113e917cbc5cee0002e4a9d962b5b6bc8093299717ca20645196c4eec2999ccfca6242fd3008745cd3d9c6cb580593e92e1402d97210276da9391be9a17e1860c435da74c830361869b95ca75e17f03db9936e6098b5eee0c22afa96d33e3e8dee08d1d9eab8bdd034770acfbe5dfe55aaccfe42ce4ac2141766131d780563a71491fa040ec35547cf4ee9114baa3ed338efc84a64fefcffb23a64627b3d852fe29416795,
0xaa0b3d28720c96d87e11dbe3ede82ee561589a3b1bd2635fe50ff9143b653735e05826d74dd87a730c12e74d859ab1a4bc025f7370c668273ad17e9d2273785cfde55527bad994b1a2166a0e75724c35729635ebafd9fedded4fed45a316ad4fb52183743e9c807cf6dac7aeb1879ace22090b74c2a389224f734bbe23ae2c964556eb5fd2792799d6704f7884f8a4c93d06541bd5f8c8e5478f689d800fcabc72c41b191cfcbf0d57fc7d6ccd9a00ce06655028e7b41403f77ef51600005d007988c85cc94a03f7f083046ad22bc96fcf6f0fe6c1b8bbcfa68bdfa06c2f1723f3507ffd2bd51d43e2a0bfabc291e436c073a42eabddb56aefb9247bbcec2fb141da4d7d18aa2ebab2c66cec9713a059a1b8580ae333a4734cb944ebcea9cdb74b62f2f7f650c0d8bc78846ced7a8a2e9ed18070ea4e6eba60e297b9c4bee4a25765879ef1a745f7565e7212fb22a2136eaeca65a482eddae94ab45562d9648e239efdc8eb57b012805e38b175567ad27d3219bf027bfc115d0aee540bf275aa70236fc94630fd5658b553c80ef252ca41226de87e3b410ff744de0f73da99d2c88e4687f470848049c0058803e88d0eda596a635eee8ef582ad1ce5ea03a9a0f5ce96e8ba01f6dce10161eac36e5665bdf78072b08c2e798a5ff8bef5472df643d484fac75c73472d42a1ed39ce9f227a68ab1e700d317351b352c5899db466e2f4bdbb3c297fc2e628ae249efc9ce447c2a171b2906eb1e34d30d694004af736069140ed5edb86d029ffeb3ae46c84235a9aac27d93cb3ca0cd94804542359c8ae07f42a0babb66b830515c7e7c65a03cdcd58f3b75a61617209556682083b7ee7a3ecec35eef75bd610ded99c1f34cd9f6b57e34279f3e3c001f10c6cd02ce66912df620d6aa4f1dc70f20c25e65e7947c88bd26012827e3868db9a4317b0da33862833862c208d7008a790479cda7755a27af77db62eea8aa3353044dbcea1dff4bdbd11a11ee9cb26052daea011002ca99a0d1a68440b6918450742a6cd5a246b18cde1f793399aa99aefe2f864cf5a36e57215a7b95e5558f48e8731dd5af70e9f0900c8fcee279eb8685813b6765759f4e9e9aa94709ab3b0cdd471e9ff3ad242c309357ce8f6e4fc7ec37264403733b488104804aa490a79c0242275c13e3708f3e62fd9a33f715d0637a245cf126c4ec3b34cf4c9543080d2707b777ae9577d9cf4257a3095c35ad5d07ec6ab0f45c176865c9b1f35e604b1834105cec8fafebb330ded3c6c5815fc40fc6d348c0d1c815eb15561da39976bfae013c1558752c092b12a9adec7b556424f72442f08acb22058ef5f7f5029a36621711bdea22de503e53763eed44defdcbaf4fc163a14373cea1415e224c06c8d62b77512e917680b7f5cf6d2389f2db05f401581020138103d5992b5d121faadf52e,
0xce4a01b2502749c65373949077b01a11ccf71d9455f248f081ccf5d738241ed01801c948035d42eb02060c89385816f122958b9a7530445c53e261acee99408a8c3e830279d6388377b6b21bfeb9ed2967705cd1f154ee398c1cda45f18b7f75bc14032fca3f9e556f64a59d55f80f5f76f1e98ff8cd88e167e88d3fa4c7928bd3f854796520ee848c8c48bbf09d2bce3d2cece82b1fe4122a046ebe6e896f5fb6ed7124ed9b6fca11ac6ce199acd4efaed0cd7d739fe4038201001b76b09afd0cb8e97f5a27d70ed6209149de11b50ec1ae9317e5af51a68b6ff3d485e2b94c8a554b71e58ad6c064e40683b2b9e20bf001e7449478b2378ae615fa441a4965afbee3f438481063a304d907f601af2ad86f283e4c30b57e29de297250112a17b4b895f432d97652ff5b47f477726a71a841842a4a1e189f0cb9990e5e939a30a1c3076c2b04a23ce6df9c369378d6aa1bfc2ca47ccb12188dd76197e476b1789ba3d0da0fb087161046dd675688447210eec85d9d0b20c88fd0d9a8b32ed1fda91a37abfd7af6eb0b47bd6db505b85f597502f53a60ebfa69fbb4a26d6f8172e70fad0ae56f6d51396a756e40ec13be2295d96c3ff995ead1aa7051fc2ddf021be8f72c119f5024df67f44099cf06804727fa232b0d0ec2cdbd938614a22f81d9200673245148c89f60cc227f734e6105a2b4ad2fbc8200ac727361a223aa2422db0f038a91c99abec921f5434f6fe508f2a3c2ec902b57e099143cd0855668af2bef19d087665631de89560d8ddca4d253f4839031b26efd4a32c349cb994726d599b2d08b7fb32a8ef93dcce0ac6792b1011e458f9d056546517064d72c0d79873df668ed30a1cc609408ce74abb9edef1d942f6bbed45ec3e140ce5d45a507faf434dcb84fd32a40082f1ba31469d08fc0d2e350887d5831ae80bb0e8b1ef95ac197b6dfc6c7a098bae9d26730c1fa3cfc00e475fd940f0134a2555ef1fc2b53fc46c7e7190083c0e38f17febab665e50c9a07406dd2b5dd8ad15ea17b0ee91c753f36471b3944e5d6837f8bd28a913048a1ef3f12c1e67a59bf8f51e40027e59dec75d3aea7488542b4a6847b51344c172f7d191060f79ce8fe8c02601920270910a3b936a06f274f56e0dcf846c9b05df1636933c485b06de00d2a2662ec440001a722f1ac7ad7bde10c685b54d12153264f73976f14238c22052e79c8f192b38894f1a24768a51413a216c5df0ebd152b9d44ee04fb9f2c9a1288f0598f7575e216e651889ae2f0f831ad774ad17730358c795fbcc45f0504e8befd42d3ed55beab8e8c03423069b598eebbcc602bb8eeefcd53eaa04dbfce790bf5737f67025d2dfd7bb26fbed57d2d6c2b0b67d5c852099adf10f060daf461b87773e31674a6030ec0df28a657d99a09e698df6935b3c57321bf1015c4b1cb5bf9dd,
0x1cc97ff40111a43c1ade53e444bff6d05bf427cbbe80a219b5ddc8c42ceb3226729dd1a3783895eaf95a0f0ec5febe55402f9eda6dc2f3ba8166493792723cc2874e9e144b22c0071a3fae1d81ef78bb86dab61afcbac4c85640325caaab0809d3edd07c0d44dd899b238b3ad8eed6776614fa72bbd2227cb336250726a3bf1e8bf374894c6f06346f6a5e49d28157f17cc8b915b219879694c756d16489a45868da129ee5c45231b0edd7eb4ac9747846c77e56195770101229d4fb79066558ca8e2927ecaad5c1673dbf71d33935218bfe952392b506f7a9c6c6ab4e119c2498c7c16e85bce734d1462e2172a1477b14da39ae78fc8d154380c6aa7a2858a42bb33193f5bb071cab59a0412b462171dcad81cacbd4b4afed53127e2bfe684de62dd195ae4527b8feb95c07296273e2dfed1a8ed48baf4e5b26c8c44f47a79d0ec14415ff8aa2c87189b7e95812d18ddd9cc1411a046d1ed05d6901ac4dab8b1bf7c0e9df9184accf60362ef34a9087d50de6232bfdfb9d5cf96bfaed5f1030ca841a99a1bee9b2bfa3e7f6771bf48316e660c62f90e9cfc6d2ff936f58cbf2b689bb58bba406664e6125453a95c014661bbacb15af2ed1b4e9c730b90fb1c90ec27bfddf8a68998359aab63860c5f4a69a6b74429288b75f27a5c3b6465b344226fec823d4c7d4d4af40bec5089d2e7e3177be11f279375097ec81a434a91c59c93c8752ff3576b8763683c1eee786b2b83a1f164feb98a5e32c93f9b842fa1e17d30f4afc07b36f4a9ca7c4d589f653a7c2132ee4a7f33042fa6756811b5c140da2de933f1b4b7f37161b98fbf216e6a01f19d9e126970c237efb8a5e138e0ffc37f1abd9a58c6b5d9695c9499ada05f99d2a3e8f3bc1d1317c19e9dddf5d0e087e84ef9a9d84afd8371555c6e162c716d03f374a32e9a9efddf39e2dfa3d28f1d2a3e43aa12767d9ed6614cffb21a4fab9175bd277a649d06d6bd3418b12eec29c33db69ea769894811224bae7f1340ed335e84e60389996ceaff4814c06914a9b58477bfcded294301eff423266ed1990da4cc0c31144e1d1f9c5658c067964932dc6d8ed47eb3f7c3533c93c00f2c0920215f43eb4b81ea0770275e076161893fea92ec2d87f295c8c0a66993c6d261530c55ea567ca5f551daa078d8999e5bed0bc60d99b20d34b3c8ae81fb4eea1a9606ac6998f3b5cf594fa7f7811685dd49dca0cee98a2175eeedd587a68d5bc8ef15f4cb7983ab1923e0cf401e311ebad2a8bfa90e869db7d4997b1c3e73393baa1195c46483f2754facc1f5ca5a7138d185f4d4add7ca160bc55f92d2ac9784d3daa754fbcfa9814fdec8075bb197e2d8e39e9e39b34f14023f413870d0749a522f19a4206c80489062f00e079b457a17a1f704b4c6caad105ee4ee9508cb5f414c318483d169c3d96b646afa9,
0x153014f2c4746e7d3126d889aaa525431be1eaa1c8a53085b2796640e74350a434d5661a0090adb4a5b71e15e6c1ca333362ac7e097401c34df1d721babecfa93aeba6c8fa69aa15c1fa50f0cf5eb0f17c0b67d60d47fa3229b9cf5761807a355efa0f29e4ead28c5ae830f975ac36a15ae593bbb127b460e7a92997c9437cc5647d2527b1f0172ff0d6a81e6b4e2b6262a5b9257aca03d58aa20305a4653b0c3434cda84b59fe4aa88cb60b2dcbfbe7f9c7c81f932599d194a0ef18b5f2c7aa7b992664717a4aecb8fb8919de12f0eab7d2a299dd1ee1d7e71f0e2f5d7418fd45ba104cb9c04256fc49d20b0f04c6bb5e34f92759b21dcaa8b9c943fe38ac838a81d340e0e68abc8923928f39a27bd3666f24cfef1c37a521c374cf0282d85378014d192621a8e2161029bd2317ba7b76c5035653fe747b0cb141e39f6ccb418295d74e32371a09eed17f6196b2bb863e82e80543f57158e0c6fde4d5b189802e6b59c4d907d1cdcc49ac45b7e6fe66b6d35d83abed200ba12e9dc0d6223fdc85e0fd49c3b05737d5c606190db3e2ec4c6f278a218bd376847d5ca83d9b6f84f0ae8160b30ed88c63b1d84d4d16ba586db1a609c752756212ff53037d0efb722328911d72f5ebfe94f94e40b87c742cc6c582b8ab0fa3cd965f9ce956cf19405edd321e80c82f705e52cb7791140f31addba9c0dc4d136bb29bb2e79597cd95347265882f4c5b3079ec862f92e96aa14e28e401f1b1a30f8d9676c1e4b5dbf9415ff036a57c0227c798887a2ff21792e3f1c6ee2a7af672cf370e1b36d2d4fbd894e8069ea5b226decc4a02d2d997d935394d5827c87bfee481ff15b4e75feacff40e30cde20faba51053ebba8f703cdf0c6fbe29d3c105224dad68af7e69aa7e196f25215b1b6ad93888d3d05fa7efa9704617c060b0c1d5557aa0ecca1031313c6646f1be3e5dc26e9d15c42ddc3ce4e880ac594a639889e1f0357399c171deb7c85ecb9e97be085f88f93ff0d1e2aad881c72edec1dfc41fbdb5e2b6398f5a42de34a3d4a69fda1e0670fe70b271f9e8769f7c01a819d42587812a5cc4c7b780ccbaf8626f6f8132a999eb42e210703d549351946278d871fba4e22da900bce97e8f91e519661d2aa36ef99f29b2eb4bcb4436f1bdd7b7eae5509e7600e718b8f5a4fac5442c0c5ebcfaf6bca39c1b1b1f69dcabd7a8fb2c54e570d103783500c6e6d035e1a9bd5edc69d536d052fc62c68554b6efb0194b1531f47b5e6abc9ff13d27d80bf17b2677a5ddfe306f86f10b6d61d638653e5dbeb375e321a8cd42eaff7fd3478a14e351a3d396cfd855c5c8bd636ff14d9f1120b6fc0697b37b1714993f462090aea0da1556bdc535ddfeb1f68c974f9b194f1effbe555f4226e532387ea6813ccf94c8bc4d5c90d5b6e0e95e08c1ff4071e9e65f67be8350,
0x4d16e2069d63942e466fc99b8878c57e2281ad53e7a8d5b68db90b5feb400d799be0b84c7f9cf8103b12e61a6b5eec36da91a8191fc70a2cf6da8e139d5061069a00facf16fca47600138badcc7287a26e266bdc8513f9b997fd2705756a97fb251883209b5629f8972509d757f9549a3f20ca57d151a91e06b2672efa7e1abf0b52a1aa4696136fb00d211cd981698838ae4cfb206e44c8e97b299b54a883ba9f8fa4246a6b20e2d524c50ad702e078812fefb128616d98a0159204eb76ca939de8f912a1ca4fa6ac07c4e2407b7dbded9c216d102225f100f82629bac3691f6cc13cef7daf2fecaee4daf64bfe338f94b90cd6e5cb47926e79a87830b4165f29b1d8d44524a9cbf59aa6644c0bd05d53bb59059429ccfa96fc9f76fbbf7218b9d16db07da55d091ed4ad5f35967bcf0a2acc10d505f29fd8933299fe3108f75004902f73651512abed54b97817b0d0d991c979548ae61d54efa5b6ed3f66cc236eb3a741d1ad05468c715a46ccc489da9348fd0870e1cb56a8b3a670806baa8172c4964eb4328ff8248fcecd456d58e72f76834aa32fcd29a2c67b85e9a6e28cb6bae1da842984386a7b3cb99489def5214d460bd4e65668c2bbdef83f7104f64e6aeee73216cba90596fc8e2c2d71ea2b4047c17c2c1f73db2716789b6971d98f9cd0c7cf45a6b76eb00400fe3dde99a004c0f09885999420e4c894843625b2a8e94bf13580e83aa1886f0f2967701393fffd3554b5453ec3d7a98547b6cd7f90b6581e115a7b6a473bcdce8fb128d3c906b4ce01924948e34d14eaf34b8b20645d398811c950b8e70e3bdfb17fa3efa4c213a22fdf8f82944b86ac8845e0ac9c76571a4eb926f636b74550f40de7393a3537dbb0a1f330054f1f7152d0736cdcf20b99d1a760d731c9d86abaaa5fa407ba6d38e7c30ba49d5fad42b224a317bf1cc5779efa9b0db67c20a7415e003c767b26ff3210b33da30235592d0781fabf728c76b6bd10f844ea65ebe799a74bc8312418a52fa6b3c4731be65d79463ff9372a700df90f786f59b9af8e0c0b3810c21dfeebf93e251d43fe7fe788f1eb98e021e58cb7b5d741f89b616842727d90ae5d70ad527154c5849f7757c2f085d4deb364e052a369e9e875e8e1dc98114c410208e960f36811aa489b165e91fa13996371edacf7b0066c0754c0c1cf3ba1700df19721ff0ebc927bc381d355f2b3122ec9fd1d24e999a7c75e3a5f279eba30c5701aff0db82f350e40089dd28671654425748b4f283602ad2b7ad8b03ac4c60000c7448c8e53e9ad7e6d62064a001729bab485544be160c0351fea38e721fbd887447f202d8e53e78b4cc3c0cd50567c8401c45bf78dfed271ed8d49101a5a553291995c851fd162b60e849cc7da493612e4d60588508ad7f5c60270a720bba37a53b78f60918af37c3c2a8a,
0xbb8e348e03ef089299e5cbaf91659973daf93d5f8f0e66b2b1b1e38a0d21fad34d9a967efbfa2f2eb7143e2c094efdd72eba49c654b9cac5adfaf60e304da98b3ac4dcd4b4d48f19ae6193f3b53f81f93c369a544fa5c6de8f3202d8172b554c0544b2dd90a1baa50c4e76094da3c0e236ac11b4ef01a583a7c9ab39b9ec7406118c781560eabdad6d03baa7ec67a7bba56a05dd5adc7687e3b861edb7d89b1c0686efa5b6724e508bafc624999283bb0aef9d76aadab977fa316c04dcb52a989e70b4b73a475808ba7ff16e9a690505c00bc7c30ca5f1ca71102eceb2f7614b0b7b1e862e52d44b434a9dd1ca3f20b23ed2bd71bfdaeb5557e433daec8a9cc740a429065b221915bd94c072f02957663de98b62808fc8704e960e3737f03c51a981ee06fe33cb97ff0de32d244d94bc0d12c90772b92bf94f22c24c1aee6a31f2d0997ef3768d984fce3ba33bd32797f9652e16b248741283479b14cddb95850dba86fbd4b362e0a07f84913151e5c28a5018a04d35389bcf409345467d8b1cc89a67b2eeebcbce77a1849de68dc8d533f4c300a7a70e5ad2d48d8808095a3159b3c684e225bb12b6e68872b0f48172e330828252cc6f9f8b354d0ca7c973c3d516f7fd34d7b242820160fd0b787a6c5910ec9326bcc65f77b409f944599facff22c6b16541950300e2aca716dd1d01bc7d0257499dd546c05f91643ec3ecefd01d61079c1d73a7738aba20dd10070895e6e522f042cc20f9df68e37ba53cc67263ed997ac6ec016fe71ababffc6cfb9fef1959bdb1148bbf37ff7689cd3a0a52912351706ac9361f18cc10a061c29db40712e26bf36173e95d32bb82b893aec6c39660e9931108de1ef699d01c032076b6562c1d3bf5429fc83f8929f3f1e183084895e26a45bdbd0bfeebd493896b98f62a2f754adfc246d8993d97035162632ce52daea392c527a8363674871152443df42c4b03ae21aff8fc033e12bc34ff8bad39b16828f26734c88af9be8f562bbf51d7615062089863003b1087eff6db1607cd28f9faf48dba8fca0e09085a7632c8793a78d590f85455c0ea87a2a4645e742367cb420d6252f3a0fdcb1a3b51cf95ac21ef3aeb63a6f69bdef76b6fb537a7d093643e1c1b494ed19180fa075240f452a160ccf611789e32efeaa3f32b2a0dc7c9d76774d366e6555772b2d8ba99639d322040935e89398955d5a2977430eebfe4a22a74203db144121b6df7e852b9d0a3cc39a391fc3366782a0856d03a1d8dc29d5dd6ef3fb166ac47faac684b13dcab2404ec70dbe405989746eec825b3b4789b0d378306a1f16b032abc7a97bfa9d145212725d93021004016036c73f5baa95cc534a63b5dfa40e07ec68da60116d2b2715c698b808d384bf5bb1df867a95d7d40c29263527d0353a8325f5761b092d247d4a5b49410c5daf4b4,
0xb7be5507c23cc61598a1ccb32a73697c8f52729b6fe18dc3a139cfbb0bc0de949b6560833f3a23cf17ce42843d8467d69f2d67749bbc4b36344ade5a8b7fa1bbe5bd56cc406502228618d9aaec82545b92a19ed83d697cac960a8872dd2f47507fe7fd44e3c1119d474e26bb41f004ad8668b6e39f7c305d31a4e849c370cb8e1dbb29979d3f4f17e7e1c598706b20d06115f0faccc6c5229382ccc88832fcfa00bc08709829333c650e18d74c33c0a6de4a148543de8102e38159c7e83fbd85522b5531346e8b00d2f8dee07ae01fcc02a02dff7278aa5b8877445eb022e8319f5873260046a19eeb4bfb181ea8153efd209db928d93ad0a9cebf6059c2ef18766e01da60ad3435e984a180e2ffe77626827e0312a42f5952fd5fa5a4613654809ebf772e01ff5a23e67a91abd79162dbbe46b9fa8a75d8a96ec0716d589d61fc5c38196db806423847a9567c52e3e3ff23236828b1af06e9aa1216faeee7b380376121f915e9b25d02b60aa15bdacf7ae5b617bfaaa3548736133af3666a088ef8841a11bf4263f131e112e4c5fe4824c9b9497f46ecd8d936722b3718cf82d869090c4b379f8a974eda088d2923be125f8f674eb8e3f3ed7b582cfe017d3d9a20c1a144dcbf3b1fe7df81387a1aaca359426f84e3a4173398cf58820d26693214f8181a03c35fe89e643639b069f80f06d6acca543c4294ff717ca7c615bec0bb560c6fbdb26456a653dd17df4a404fea30f8a8e73508685d598c154ebf7a41436e410d0cce808ffd79164706cc2f01134212f0540c11803542f3649a4ce80d527acbcdf2f33f8795dd45a3336501161d2a2f17951d98452ea105e00fe2cc0325faf665e9bc7a380bbb86a0f456140c07879b7815ad0c25be2c84fdf9da17efbdba144eb322780ba38b3e51e45c06ee0a39d089bce8c8cd38993ba4d6800f6e6ac229b40afe8b481ecf7d5d659a23f46352a6ba1849f9be1d26b3a65a97ac95c71c73d8a02845c1b5da7e15d89f45fa63bf836ea222d47319155b49f747d05b54b6b4d9a83a9345531b66f8c376b0964718bf5503fefe5141f0f13dbb12b42217adf9282f7546790bd140524ea02475510d82af372cb91732aec0518ac1818c70a3d7716ae0bea1215ad768ebf5140f006ae5205bcc9ee293d578851e8eca5c0725ebfa92901dc915273940db700a7975b64ebcbab9560d0489a0e9259ea67d953ce414dfa82690b8a90b972e4dab764c0eec60486bfe6dcbffbff4be659c43611e96c61707214f7ea66af845d84243751fcb9a575d01c3faf8dbe49270fa55ad35bcc2de5301101d32bb8a2a804edd9f7f18f7374a51ea7106031d5acd43732939b333b3b2708b2f7a6f4509641920c6b3e2360005325c40b51a30b5124935ac5376bd2bf6883a139345dff725614469805d6d73bf5da583a2b4836d00ae,
0xef58bb9dcbd66a6f69ca42e534edb2c1eaae9d73baf075791beedb079f69a6bbb983e6f2fc0c0624478323dc2b59a267639ad404b2be8c968b5e7f32111625104fbdceb653e5bb09c8d309c9ad2368a0e5432cdbb4febca94eb25a378bb391a6dba78012a1083cab1db6350647d66730d330a500ffc6a69d0911aba4a6a83e4a23d314b04899cd1118306f939336016d998f3e725d7c3f9fa6d7c44d95b86d75b5365d619dabf8e6ade258bf0b63f77ecfcd2f07a9866018e4484aa2b80b17ee430335f487f9e91620d7b6394cb95ad10507a8378c7ee94bdcc86bfd2d515969ad63058cce69b78e1688c38acba5b9189fad0a35ce34b64d9be0c93f2a8f86e3b45d152c94923b210f7e540c7074bda74e864c44bb27a99576a7b2d5894ff0561124bc316803da6882a117641d027147bc52df11104578c106ec046f592b2718e317185b024c7629598c67445a6c2fd2255a89216e3b54e39a3f6725849bb70425c3bd9d74f54577795b16f10a9338251684a867c9005660ab50e8a38daa243a8ebd0dc1057d6c0f83101630413a45d73c6ef8ab04e3300000a541b9ff4e2a639f74d09432685419ce1416de70a8ae1a601bbcd34381cd3d37824ebfe1a5a5fab80732a4164ddfa574b9294fa135fdc7364e834fddc57083960e761298b443b8653f008eb6bf5bf4071a545f7e1f278a7a09ebf75340ffff0330bfd2d5839c9fa14c3ec36c31c65f07592dd093e4ebc208629accdf8f3133b98ad466bf8b0490e7ff7834ba2865128379a86ade484b849542d6c4549867917fffc79647a083844b69b371d2a4b8c7ad06c8756ab065d02ffc299a79e1357a944872156ac93df6dcab8e37ee9ef32df36f0bfa70178b089b4fe4e2a72bef06a927d703d3b271e778cbb8c4d7f8085b6b1e0631d136a211613d101693063b1c269e69543c7bf1181ba315449b0c7581151d48fe8e67135f7ec2e27213981309b4f92e43a5609a86fd3c0e685582112e1a3fcf97c4b47d260585371974b8ddb9ba963be866cd16f19c3914e6d329c2892dafac5750fef925ce4ad5eb31e47cb928ee666f6780773f563fff22209938dab3db88cbe5d290ce1fe26f0551561c9d8fa4cb096b05f8598f788d3b1c5b88b80d1ba96e7013b1321562d918e2c30f4c20fde9f52186508a9534468955ff2693fbe61eb9d8cb49f7bb1d30de55db53c876770fe626ff2762a1060ef339a7cb786e59ab31d8a0e6067e1e968f35cdd593b38f7b2907cf7236985d7109495c9423b0a72b6d798b830d3d51ef7e3864ba55bc74d2774192c929408873975959c48abb879b5f90c41a6cdc4c128263b40528698300942875886c373da0a0af8a77dad054e757508c16e78a6030a0c2c2fd81a70d966bfa16d57a1c32bf6acbb8a33ba8100d61e93cde6074fd5c8b9133c71895096aa22050b612,
0x8366656a2d4b4e5393b892a6240b9c87ff177d2dca06973a652966513983c87f351f090946cc5f82de2617b857e0eb8a13c70061edaf66fd9867b2bd853b8fd700a82474f726eb964f6f19e82936c404ce72054fdf40decc6eb7c8dda02b9c9bb4d5c73d720c544d88fdb26979f75b8ab09eae6d0cb895287bb332433d1f38c6148c9649fcd711f047c55b82b975cf02de29bc52860d4af43af6424175353f6f63a10e5956639c95bd13c8ca6b70372a9af6212e8e17e751166354f40ad8ba3c17cb11d719c024192705346a8518b771209570b29ce717ce1cdde6a4f50cd0c9259fc61abebba8965d58f5f6cd67be6d49a0d2669b4e83e9ee6f0c1512254c390edafc579323fd2367ad23f50e99924e2f79ffcce3a7f1f2fed36b194591f3cd0089172b3f94014afeb0de8162af05763a411d395d069bfdf530b1d13bb6430bc4cf2ef642de8b1414b5ef4fbbfd27e2767b2735f1fac63146278f5aba2c144c31606883ef787dce7d49e19fad9051cc682d4980ec8a48bce25d42e24af3bdacb7e8f35548a20b75bbba9dec43a7541cd4a06a624af0789662de6e02c7d481001b94d6c2fd9a8970f785c8694f8c38286a2b9746773e77a9b4e5163ed601661dcd5bc3340520ed04e0e09ff4ea60a0060ee4fa1f3d49d68e0c5d6feb53c87274217ee9cab801e74a107ed1826e8b6ae9a8470d0f83ac498851526160d05c6c6d6837bd45b66d55fd4033080d1f9616d54635162ec9c1560be0b0742b153589e0afba4c551bfa5b800156144e9afd902eb2f53521244a8008c241c3f1eff0d623ac4328feb036cf657e9f54787db00bddc302fb44b8b8bc16dcbafc30074cbca491ff21c2f377be4a9f75520e8dd8f0fa19588bd7f3cd81c07c38b6c4e87adbf82efd2365266412abd662130f0fe75c30ad809f751fe797d43377670361c81266ed490b5d4e6e277867740d3334eee8e36bd183a4e734c755c2eccc0d67a59fc3ba7afc7f91cffbd80410805adea6df3691ecf11db292cc4a54901e29127b0ebff9d577172b8ec675a12676a5eed6d609860bcd3c283f22d9cc6df5d2c66398d6d4fae541f0c023c3904f3d08454099ee23e657efa4749a7ac39e2ed01363705afb26f6afa39ba4fde50c02d94989ce4a2e18be7e2f484da3afa8ebb1fae5013f86cf9459980de3730bd7e1aee0ad850e8284428455ec665e13fef79ad48ac63c7418c8fae93667a5b804df47574bd7d704a9183561849c822172a0c8505b69247f032b0f73555932e1a41da7e2f226908f30455d51dd0caff1099f6cf2ca7702c27df68d5ddc5b5e5c729b8579e9ac6b3da20812084de32d118ac3acb1d7ecd2ae6437b2d3dd36ee3a2d4326bee57d98291baab58b37d01ea2847bee14f2c43b77e2975f38a177dfe24919cc7873edc0a2765c1bb2fbe337ecdc75b948782a8c,
0xdad5bc1dbf0c933c57387ed2b6cbb2d84d4cb0599307ca0151523316c42788d37bb2e6f8ffa1fb75fa5cda74e75daf7d98368b62b492530444882265e18439871d066d78edf91532241783b27512ed956bbea6ba4d5b5ea8cab1ac238df345fb169aaa11f9bb006022d4411ce235e45f681cb264520cbc28466a152d79438f4a74d2090731c4809a4444ab53e9430815b337c9830acfe907d997e2112ff059a034b4ac60b8ed60491ab89023f40c1ddebba4c097b6f07d9c714317dc4ee7af0d4002dc1d779235f0859dc14ebd76fc2264e85c6975cd9d39ce18ce2afe5b8a2d3fd9101f385d5524535622438403ff44bf3ebfceb51e1f5ea574983477a8159ab286151614e063054184361fbd41989e923dbe9191081307f6a74f063d1b5d95f2b01aa73ca1a5fc79b1e2d3205167715f4ed29531c7504ba3fbacad44b69b543545de76b90e1305a314f43086ff4a84bbfb22ec8237e9d0fef8d94a8f54dc05a2c87127a908599f19238c59007e96bfd105b57daaf2728fbb5a062cd70a7702f479f61728d187e3ab4c8be1597b845fc75d02e820be9b39c14ba0166db6c44f2a54fc2209a3c2563f0a4f62081ffed30650230b1c379f1d5a63da8c1388eceb73cf85f5b75b097bb5d1c2fd90546c1436414452e85cdee722c0dc78555a3de526a019df4213dda935fd8adf70e19fc6887d2b6fff92280fa9a13ea27fee33e0a63ae91bb81b1a04ca18ac97bb1e04fadce1cf1b2d8e0b3088aa5f31a805a33905ad72701c56786016b3b7bad97752789d989fd959612876358003a4a543352b8b47270d87d8aa79ad5f1d70be7b95d52c661fc695259a15a6db422e2e0e4abad4efce2f717b3ea7e66c0bdba4242cd541254e6c77f1c9dee8827761e9bbb2711e8b07ec32edeefb495e9c8eb2c3d95a52943b4fda4df0169b46afa989253bade12027a2796ff8b6376a83fd38149312f342d0511f023fb35b585c306cab755d58943c29f21d0093a800930ba2fc70eb9b6f124dea7eb3beb39f4ac33b3ebdb347b23b895da9fa7ec092d2333f98714c52638b9f3d508c6de9e407bafb6078298743ed83bfd8346d33320642607bd3be0babd7dd85e3b6e006ed85aed14e2b9a49124e1221d92b10378d2d609cd6d1344593c220aa9422e6b01d9a4126666c9f0dd1005b8cecd26e8132047de3438cc1b0b3687c6741b9d1e1a5e71e9d9bc735b92cd678b3f5f8e94909a6ca606b5a257aa0959940e4c435bab446da176c73163ade0b4d82e78691981a666f1cf90fcdeb0ec4527d96a64de2d8bc67ba5324b0cd7e8c33f27c56926e0d67c298482292ce7f80b9c08f36f1f00ca8690217d55d51bfe3712e6f0a10c395fdf30aa708a3f04d5d1da8c7d3c2bbbbf89250becce149d1cd7ab1dabcde4b643688f32b6622da1ddec7c5d2eaacf0d625ad0d709c7a,
0x27ec05260248170e4ac53ec1ca6a2c663da88b11e1869c8f9a9b82bce86cab15a845bb8ca4450d0b1b11526089c6d30e8dd0d4165ffb8efd53fb1610345dae3c2db4e9b55a99e22f296bfaf32f5f4e68cf10add10b4e11938f5f235e3d9ced2cea0f4c9b86aa593c43ee5c96a5e86a709117de9ed68895055d1165af95f73defdbb386960ec8ceef61ed936f5dec9127c611ec53238207933927242ce38cf59bd7bb0e05d0b1fd375f43fd2293a5105f180da40ec7b126029a8c40ab792da583ca66cdafd53d213869083503ab415fd7d7382af9735897b954701a6ae7390b5b283d86f4e2f473ddd0ba9c979a4a435b811c44bc16b9d8ec395c71aa37675317aefcc4efaaa1fe96c9ead00bc59e340a826ac154ef378bf6de150106983d10a30a572c3e80c6a8b99e65b738fa2a1103cc982059cc62ed0b2da17b9412da46a88aab5f630f7360c08d293f012817fa6083411cefe292dae3fe5c2ad76c6774dd87196f99772f6f64ee84cb7f21da1fbec13c11aa9fd7f7ac083d522fcae266d7bd6e2298393cf321905064bbad6249a112ea192e8eaa698c5e340afb949d7ae7d00996a74ab4e0c5102c8b96cc14d86df154c17a77a6b52c5d6fa2038352ed5375e001df6dbe89b901c4c2e6546e71bac486093922558ae6042aa1847d0d8dc09e9377285eef43cb3929239db7be1b54f21d86dc776156116a275fc4caa1fb52ce3144fbf28023ca976d7b653f8927c5abbb91bc7790a5ee8c81e8f2b9cdb03145ee83631207d02caaaeb85dd53ff882075816136021dd260544a64552e74ee86575c35fff6d3ad94e0356b054b423ddd0b2cf3202c7135789872b14b37be6fc0ec5292cfa790e46e9959ec82226df943c0f1c4b454453997b48365e429b1fa65da6d2d518eba0ffa662b9e526fb8289ee25901c9e0fdaff64da4532eee7fd480efaccb4dafc97e7eddad38ce12d1bf798e3f1d171e276dc4efbebf879d47865d31821d35cd286db240826acf92cfd5b0de8e1f698c0cfef501164d681fb7e5e00c506780facfeabf320e49b91fa362b117a106940a7370ea9a899ba6d255f40264fe198d34d8121a89c0b0b7038b12a29d0f4c01179d4c42246abef58204f35f0db6f73a4ad9d33e8000c63b81753098ea0a2b2dd1e1f8af45f137d4f03be01cfc4049336d7589ab32dd47da6dc2a0cd7b3d05d5d55c1fd3c19ea230bf52bf301e55c088436d85aee86340ad12646dd0cd94c8b266db6900a542a40b05a980400367afd14adf89419bb72908739508fcb20c357dee857df933950e03e13e0c2e52856b0aea15a97067d753d8e806c994573066d2dbe29401b0ece3cabe7d6c52458f59664dc13b31f985d9cccf242b92472ac21e8704c3f9c90698785fcb8b0a913ee94288d89764bda76e2510e8ad213aa9884d9eee0b8c6a624325baa0dc4,
0xc48565233d3f6a67d5e7bc4d24e62589039f8fef525506edd9bf5c775b3e2a20471bcef341910f5a43ae01ac948078330add7651a8e0080fd5e63073431f422d584292103b4343d56581b71727452f12f6fd1930237e336564365cca015eacd11d22319e71eb1f59168d4375f5b69c0a370bc6917e106ec9247a8314667af8580150007db166f61d4407b4d166d4479f862868d26a99b059e559aaa9690250ae454b38c09f0c3d6ab23dc268a50096efc8954367b4e802f383f2449b0e12b4eef18cddfe73cf434b93bdc8d542f8fd4fc5fd83482cfea6bb9db244ab05e878cda8703ed1173104d96935e52517b85d3710ea09eade4d2ac68a9379ec4ad9383fba8b3d50f9eeceb33d58fa15ee7ddaae0f0a4d0a011d489a74793c9c2a89732d3e3cc66117a38c5c3d1ee6d1c47d5d1b8c8fc2b30ba3f50fe61bd0a7d2b835e6ecb6978f0e04a2adddab0feced6e1304f491c4ccf34ecc0da647b1098f49bad2445a027354f0af402848155da4dbc8f9bad26f98d5f81be4d4e14b7130024581c34a3ca8968397795c5e77140e23304d246687a35d578d136924d4a742fe83fcef441fb5641706e93cb13701c55b68c9568335126683a74a8e9cb6139d82be027e8c61a9da0fd3554eee246c37aa16a65b67646fbda9e4279fa5f92fd2773dc1c0cec5f98d2870fd936dc27a48804ae3b4432bf3bfc4827505eae74f87a4638dfac458551a869b972f308c3742a66c53e5c9bddce404ba3a26616ae7259d7496d6fc65557d1b8414ebf22241fe1918166550b02eeddeb2774e691f3dddcaf2bbc1066a1a37d494520fae98b5c2db7a2b8dcb90335732d22f53e4c45147fdd0eb323a277075480d6892adcbe51e49592d649752703f410de2fd10a9d9267a9d1ebe30300c809003dad8be541451f0471c6c91bbe20e4b4c21eb76f6a2215000042ec6fce5456b76abc818451a99b208720f7012cf7df98ff525dcb19a9d73fbd157b03318db71a65bbc1fd1024ab1612551fc3e49aff60ba8bb499c502506f34b7832f48af06a5b69a0702cd486db1d151663d75b26054664f21af9db5a9a285268458386a27da8cdf86d14dd1db017ca6f7edc36ebafd42fa585106340e83cfeba63ddb40618c4ba0c2fc94905d4a51e8630b7d67297aa16df43f50124e596acd71cda909d1d8573257da07e8fe1647bb8dd1a86328ebd26676de11d63aaa8640894cc2a0589abeded9f84d2b284efe8d08e1c18cbb7b3f0bec03c7150154a528b4eb52fe765dff8a49a703fda8cc7b7407b78785d3a8b49394c01fc838acafbef91d07af4ab6fac6c6d44829e584f9c641f4816b54c6848a5e50b5e9c0f792258a2781bcf08e1b0908a29c62af6d067749c3d403d2fd49d9a33ac9ea623e558ce1f1e94e15cb6cadc4ef9a39fafb91748289c6b8eb6256b2d5cebf1307954e,
0x11a261f611613a19c26d8d10357adbf707ede25b774bfebf0335384928a9b14d8546816631b7d32ebd8a63ba656ad8c28b7479525bdeb6e636cb82b674572983fee844326d8c3f6ff920dbaf8e03d816238fe0e6c86a2e9ee012df0614a80c9172ab1d271109a146a0954109dcea0c3a3a92156d07daa9004207c6b976dcb98ec9200173ed2cd6d5181b18cc4a7a660cbe86a46872e0cdf34495a7a20676948bd09bbcad009f970265091279ccac77032f3ee960bab9374acf713310fa3c208695fcaf5963b12c9844e225e0b89cb71d80d2a668f40d126dbab0d5ce134f726979f519d34c2026d50ef82b8a065f1baf176bf41f68b9a94f7dbf39c159b8a8c6eac7d4e62294eec0176c34225d45de38e8a59b6127eba1d5f882089f9330accc60eda12ce5391ee5a23617cfa6d14acff9174172a5bb12f991ec6af91062fce424cfa7818d0c364f0ad2d57fe0d1eeea699828701da8286b67e471da66ca782cba4699ed8553b2b15b97d74bd11d89208cd6107d2074a37a9941b2760dd777900ca93babe14be37b4908b0597b48927e129050c3ca3b36d9dcbd52b86a13752146a5ef0bd5cf1cd5f0ee7b8135d3ecc41f7bc85533da148b09c44df08f86e05d88fe2256a217ba61815f32df504f749096bf9d737bedbf3e7f0b6352075f3042a4a5db5b6352bb440b6f9b8571f7749f6ef6a1bcfd6463a6654327ee51d7e202d5069ac993415dded00b4fc18186f9e652a046b92e848e6d4e4c4a458ed50adb4b83e2bf79b0d338ad9ed6d306fb2fec04284d5445dde4a4dfa3ad816f4777fc852892eefe36c963185eedbe0dedbf9eee4e05e28db2aedbd437573022c6982bd5a7298eac75dbab979bdcf69a36429a5ec43b5721fea30ddb150cded30470926b6e17949c265350b233afc5b9e195bc23e0fcc41837e65e4200ff7f20886c32a1437e62cbffd352cb5ca9e8666bd9b012d44b9ceb906b032c94ff36fcbab4775e6c58ce48b74ec3ca6bb4b2a360f1b2ff458f8959154b6fce166b3e85c22f21eb92b2a1537fee6b9ae55ce9f144075ddbfcc6232c8e4c4e151fbc030c861add057aaf48dcb7d79d888d851d06d608f0a972d9727957ced46b8ac202965ed690aecb327d7108f33f7e2961b109d3e01b62bbbd3a6b9a6973c1293b3e56edce684c96c52e4cfe165f4fc42fc1e7d70c4fb65680b4fb35e2fe1ef1c769ef75baeca8dff020071e995b5c6d288ab74ac07984843566da6f14b788baf35c77428e6f39d779a5c39ae89dd984763c29f79108af0957e36c3306fe74fb82dcf9a2d98426002c4770ef0daa1bfd791efaea41108d6e65e791fe4afe27ea18ee4c15dcfc92863b1ddf3ed9205c03e13cd6e1e65d4766759efa2545dbf7539de8cd47f58b7553f843bf7ea32d2b8d96520372ddfdb105cf8d3c02fe17c4d99123f7bf46df,
0x21dad911b90c3fc3c01b0b94d1109d9a725a145894bb59eee53a71ea929a1a03a9443c1d2ffabd1fc08ae49aba8e0dd678cd1623fc55fa759f9a90b7366a893e7fed4e28b12ab57516b56706f36a137b8932f4e4532f41d1d758d8b4c180fe100c996aaa9772a4dcaef426f39e14da04572ee6c906bb6ee659ee1d208b02280d43851418f8a9d8d81fe9b3220705f238c68ad2834094869e61d837e3187b1d079dd114e9f176667bc057a4e15ce495e943cc6bbe1679458fb5b0a0fe5ff0a350c711881c0be7217f69ea0261f37b9914521fd05aeeb2b9c27d9e684100bd1fec4df28b21f89c09897d0ff78ec904dd6e659bdcac8a62ccad33aec0dba1964d0a3d122f389ffc682fbdca67e9f184523b657f4d941c5410166382ed5f412e639bb791aee19de1feff318fc79bfde4292861b37017033049600d99d8f75b9285dd98ebeae0a2364cb92034d290a8e18ce5208673ddf8c81856f8ace3244597932b31c8e5ed187c8fc60194a3f89e514d851c55fae36fd8791d1b0cf8a9fcf0690cc95acc8810fdcc720907d10f1e4dc87dce22f664ca7a8df0cd4735169399a3d18d060d3fc06fbce9dad6f4d6679eb7f6dc8592fd5737a7f40779a9e64c2b1c01968759ed4846481a05fdf47c5c0e641689851a3cbd37dc1ac9a684e9bdfd704532f0e9d2a8fa6a4add8e245667e953d52b19666f53594ad17525a96e843638760f20038a55a931ff77241003c4c9c2263413581b973091b734e01db54f5bd93a259a3f8cdb412069fac71dd08e507ae4164e7e391258745a87a1a1e39cba3fbd2967328b93861072a13b78f84a6d996f96c5d1678cb9402d6cf46f320c2f2fafb535e6d64466c549d8fe056d411d798492c88413eb50cbf256855bd863e14c0ccf33586547d9b4325cbab16f44c682110dda834baf2b9a6c8778714a83ed2d7ade1dee228a888d04d897e6bd521e0746db958a57e65e02a5bb400d828691b11f9c4d8031b4ca5b64aa0bb794eb302ce08810d4ee57f97928fa18c90fbad8f7912b25f63a1d3007943603bf37a5f64b9a18e787b2e5fab619c6c41814ef4f070f2f0921b516a1b869c1f9e7f72ee18355e2030bd78b417cc8abf92ddeee0a5204b4222a85fadcd824443556bc3b85a4fe85f92235a75112042feef3eb0b619d784154982e311fa8f36f5fe0210ff5e4d995fd18d424d7c42126e5da98ae60ca3fd64d4062ab242814ff4cd5a3b01e9df154acec0f3f1ef186ba7e9196aee8c0702b12920dc91c38716fbf6fe6058c0c9321d0eb5c8e147dc829ef8d40efa606301cf62a8562ce969e7336a63cd41b9a84feaf756e9c271cf3872af3899b9f9a1596bada69a85106140fc11879eb162a2f30d5aa9015bfc6cf10052ffec8f00f6d7420b5af3efc274f6b493876e4cfc59b51309bca1e6e0f5adfce26b6806a0ded,
0x887bae0a7de358f12f4a6d14fe2e879d375f9092e01652f604c5237ce49e10aaf099cb9a8eccafb057b180dd7f6df443c4f2c6ee74209e055f01d30388f98f5c76edfa661faa0827ba3ac2a790e00f7b2b5c23d2221bf7c180d02d31c8a4b1f3be960eb4c3bb07025e3ccbc864537ff8f03cfc1c1de27f447527294226d3dfdb6580429ffcde4cdfafd8d638a9a9f1bcd9d5024cc33dbbf53bfba057aa40e05a1e894865af9be9f8f7b87410a5d925d4ddea8df17f3ff9d8730d8150ce8cd596079852d72b81326487825276e77289c5389cd6f1c5e99f952ea7ea1df7ae4b1c33ca66dab9624a819bad4688e16c447f5e6a1627590e9a30ce59197e0049be8dfc59cdf50e78fa2bfad128cc050e522c843b7c076fa76125ec398c67de635b80bd9176b19a187a4c54ba5a5dfc3b4b9272b66eff31c2fd797f531015eb74c391aead51b709b6f454aef610530cc5df1a9d197af73726a69d2d8f778881c95bb87cd404a67ee8a78250a906a3003fc63d7b0848bf1a1010008573669087bd0c29462e00fb03c93688f68848bc831e6d3508c84e0b0285a5d27c075d30c1dd9cf2171c39e5006f1aadf3e01155a76fc53978a4f21b94339aefad1dc071326bc8f2c495f416d4f71453822711706736712e05610b11261ddac5f8ffea7fb122b057c6ee5109bba7e860ab645bb05e77cdfbf826b078c0c3e7bfb066125f7ddb68d97082fe80b1a40238a583d0708b5c28edf122253c2ca2ad0496401029546623bf7cc66e3e5285eced7c24fef369f1a21a34c3c0c17cf88a0ccbb7990b719f66a7ffeaf1820a6c78055727c77ea8fb4e40ee9c3658381559c76896dfaf04c588ca48ef3ec5c01417e4d5050b02dcdf2e36054f1bd50f628facff12c59f82cd505887ada36f631bb7881f6cf4ae4bbd9bc63a0e34a2c062e349d86be10bb2b2e0ab2f6e7dff5c0e3253a48741c77f5f85591f859650ff7d45a7eaaad0aa27cdf5e42c588d18ef92bed264d54d25be450c24e66834fe142e100e905dbcb3d4001346c9831e885ce506767777625d938ad252518829e86c3302e3701fb2bae2f52bbfb197c59a264dc4bc4f306e85f9dee4460585e3361f75134b1f52d37f02f4640d1efa428176c0a76ab2cf0145c3cb0a71f477c978f29a8f98407ffb73803de4e16b1a91ac2ab0a958e53acb68a68f2048be5fef539e538268fa44ea0e45dee060288bf705f9c6145089e72d928cdcb27735ccb3d2782e3690159c0598eda28037dadf108873ccb7c95b52d98767f0de3bfc6deb7ddbc09f981bde1a016097441d285afd7d1ef53e34715af3eaac05a954c6d56d90737c20d90f856af9053ebe0eff7d9f2d1b2e4a8f948a6aa51c132ef76db838e6d54b45bffebff9630b60ca58f4b31a21bae9b513aee443fa612dc12052d1668256f2a8cf41da75b45e0cd702,
0x316165884bdb3035b6436e7c0844a613fefd1370bfccbcba6cd4baffdb709a4b1525969188d834a2f885932ad0e6f18786d9b78a88d0e28e372fc1ec4ae857c72cb495a5491908ec7841d42f7815cc69961d0dec36300793e3bc2affb7853b70b67c20458b29258529176fe2da91c55470b1e09f0789ba9259270b3f1218ec9f5d9b972b630ea2cae4c5819a8db37b95e07b6a82ab7844fd0575d1d31e2a7132a75a123405d3c5a8a33cc36408102d2606e6d8bf562ad1db4543074e64a8cd8cf02a6a50a64844ce62119c1062d7b9291d24f36309e968d50dbc6a11363e5bc464afd5cfac584ecf980af7470646ad9958f97301d1ef689159e8c820a046dd558c1690a31c7e4e6fd18078e85d2042392a7d2aac505b575a2a1377261528335b2bb547a66d4e1a2f032b9b313096a3707393e9dbf4f52f795957b873a4a8f92df6917d29184ef4b12b932b8ab2b9eebc4e56131f685833eaaa77e4a69e70d7cb022b46b55164dc64b74f07fb91f9076db6de6bf767b34c7d04fd551a21d8a30add525b7edad172e008a35c617158288ae2e31a89831a3c062593582236e7a1975e57137d3a94b4a7eb6651005274d202a5d6f9ace6e719ce684dc5a8a8c6a4f70eb2466481747ada764f680665b6d4865163acba25af8157a08376b0985d634114e61cc151351d912535959979281f2a5e736842c9a74aa8c402f7035cbbd788ba78ab4b6239f452976bda48d6da2d1008a137e7346a3356dfb7026a1a07630594a76aead65abf2832c66be558e878b42fddd6b7c5dafb6533fa1a0de13916b86cb7a4a09058085e940477a1f10bf77934118905cee2b2de31e03b302f4a68b66303c16eb55331a76a6233acaf5ea310d2cf08bcc19dbc71679fe6ea47b02969a376f91d87e705765f7f8ddd5bc27844b96ca567fc1b6450863c063df8e52c51b776da0ab7e4d2090e9038d1d630b5cd71b9105bd86181e13e7451b4c31829a6013b80080be57ce4c52daf579916394e68a651fc9224e196e885262d4a2312aaf5bc6565d63c98109e76f19cbd41b5a01b62bcb12279ffe6a41e6f019aadeb943e3ec2d042e0fa04c8c48413d5fa105b379f62b49c70aaa11f4a9ac65eb02f7d8674cd6b4643862d6eebe7742677476e7d13c172977492dcd49b2803f001debdf5eb17db6ac2ffa46b505f7a95cf51481896f21035ea89bd4491d1f49a049f5ed7900bc4ad6527159f0fe8f23652e4dee08178195bb31b2f5540ceb990e748bf8b43ddbcdb1b2eec2ea45e71832faf310adf783c5c03f3fcafb0ddca5d5c9b889b671b630c19382f85a4bef03bab0e26f5ce46fd64f9e041faa0656d104a4a867922256f7127607d0485ee52ce6ca81e7805f9ed29a795e80403630692e34a3f71ef293b678b1b1bfdc65e7f7962ba5d42c76dde3bdca5d8565330ec37d5ec97,
0xfb454a12904f8d66736303d75b259e923f8973b293507c35547ed261c55482256f8a8f4aabf0e700923189e5ed25972f0006707694e9860ee9d0c544419af6d6b7db76dd01bff0b92370122fe17ec558d7f1e69b879c921c1a8d0b8616416501a0e8e6f552950754cc07b443ecd31a36a206940370d47c8c7135fff78d6633d57598edf58187056891d2037c6cc2a85d6c5d1d6d5616c1de97c7de888793241563bd01f4402eff00ac92e9eb46d67c3c6c193db9b6299a589b615a8bc6e1c86c60ddfb416c09d2080c835b2aa62517402b62d7664f8aa7b4df4d228fae767e0267d8fa15e82df31ecfc92268f7f4068da333f4e9086d064d11ec7f146340fcbdd331ed41a89020f254ac958f221fab7a762a838fd71adb42881c9235c95985c563468616a77922ef4a03d0c2d3d6fe9da08056e41722118e746efbfefd38c31830e4476ab876d98fcfde563a353c83614320348f89896fd47d5f60c8bf1aa58500fd11eb990a21e4db33203edea5684a98f5a05c545f6884c1980b787bbbf9bb5d1dd34bded5f93809db0abc0b9c8fd83c7b04ff89c5ed48bd1d221fe0af159af11d8f3edf740895b436ec0474bb968e3072b82addd000fb85d78151133721705c08d7f14905d8f5e9decf94eb8fb4d4c30912c29bd51cdff0defa31eabf74e5a9f8b5a8b8b2b8ca28b2dc27746cbb24f6baf0f203ba82de0abef19d00ac63e2c1ee673951769f7ae59d4d5c3f5cfa9ea67d1304c7193b51fdf8fffde729fade401b076e11b28565621062b7f8e99afb326161443d90746380b9a309948ddbbbfcbda5ad26f2298493ec1a1a5e0da9cde58152859985be89f08863a2b680af76cdf46396caad7ee2ceb46af618b858d441640c79ab517a9c5e5d62156a12bf755d190a40903e1ff76f50dced25de263d57b3ccf357d03d3bed7045027f5fee70dc302b4c3e5a6135de5d009e8ff2819af7f5b7baffe6d418708360eb1269617c0d8ee6572de5e103725ac616cd3dc57411351f56f7218c5a032211e073044a57a0ec61c4dbbb4fcc74bcc9944e1424345a34650771db41196ce7ca54636c76b1b4507bf4fddc3b0086f714d2595623d38371cbb6a5d517f1daa7113ae4841662aa16467064bd50cca71b56f1d6634a79438dde7ef545e0c2a4240b4851bc1c9fb2faacb3562ffa1171516c7dd1348cca133aec9f69014431142f2a04ac8e8b69b715dbd967113d90acc92209848380961b0c124aad6800c9084efab9ada556a45ff1e0fe31d8cf1f9a786446ffb9777342eb637e61de3a599939db51ab4ef92b090b54459079b7c6ff7bb0ce7a19d99b403e1e2cb4ab4ef067bb992971ee46e955b5c54d3b18b56770adbcc6f097414980d55177604f71870a46f860ed6096129d462c85a4b669f84500c6e0ec9d2ff47e12ed3ab909f0d01d83d62deac59495,
0x7853dcc0eceb0ea2becdce5d4f5b28ef05575b857605f5e771d019113e4ac0a12d0b8478c8dcc5f71e2c443b7f5cfc3525830d74040beeb6ce8ec2c8e3f4101907af9a9f8b3dee654600882c82ff8fe0a96e7b1b52c4d25223f109ea2ce06b4b5892c005fc908647cc54342d36fdd5f6d41da25901e05c3b8dfd90a8c59a9407a09ee4f69f1c0ff24fe7f0b223b09a7e53c01df73cfafe78631184b928abb576a4b69181e094a5075839f085f4a76e6eddabeef5ed7b35591c5c897bd300fa39f467f250dc4cec901cb36001772af58164f7f0a276c2d91b1727b537a978e18f529ccdac33c646ae93225cf0495b556245d3aaaa4bfb84e05ee44d845183805fb9ae16614e2b11495a592f591c2bcbc67455f4571c6f5946f92076d984ea33c1944233cab5eba37e0d5052e0693d4f73aadbe231b44e1a44932557259b46dfa4e6146398730e15ece8f7de8c18101af452eaffe9132f34450b66a54082bc7feac1514109b6423070c7feaba8cc0f35fc3d0bd50d0ec772811f01586bdb9a7c4f4ed6f64a37df6bcfba4665f174b991961db975d2d78bf625f44f5dae90e7ca324ebd5e9fa735663b2cacd86077b9c67a8236dc0c42f126e2a212b9c68cae142f7848b968b8e3a82c36f48a4d9b86f5e2a66ffebd43b9766e50a2f34ac8f6de0676cc491aa3b63a7859d63a6bad37c785494ead0093289c0368877f9a0e3735b47b0c547e13d42a9f35714d84330f9eeeb60434d0e86654e3566e4230b03d156be642661f8e3f7afef763a0be2391302480417edca41e830ef80cd3186361e91cb31d7a92c5004123574f9baa8d67e0a672b5d24a87dbab0ab4d00e2b69bee1060a30a2e36e8c330dc040bdbc6e7ab8f756c68eb32d475faa53e7b99b69de1885d7aabd769dc5c872cf501ef88149dcb1d603916bdfc8307c39254bbb5810152fd131cac916faa0567080e6333aaeaec86c23e4e303ba1228d920ba155bbaea26244b26893b7282017d1b93bd1af29f9d6ff2e17ec507f17858741a0e16d0f569bfff178da38c7d4caabfbe1308b17c2e7784141808cd12b3686a5523fcb8e9e3f25763a2ad9e9762b40ce567d5f9d92c79dcf0db111e12821730c3c312a819f95e3289e0d4f9315349937886939291654a048bbd93a9ad5022745ae8c3cc53480c666228a79f253646092b6a37270277d217fa336397cf4107c8859e1c847d2ea96139c18d739628a17b50e59d5cd4c894045cf823583b2cebe27a0f0c17d77f3462505b6f1b95f2c3c408c7c89974670e3077145eccd2f719b8abd43089fc3cc2550109ffbb9364fbf51c97f782c5a9a96992b8a60ce8fb26907e1d7a90ca1281e0b420924929ce8601117f5509557c336ffef38ca753992aa270ba9813aa3f2fc0abccc668462c84e1fe7492c9498303b3d577632008512a7b9ab0c4b415ae,
0x69412718d2c5ec16a50d4c8297049f46a13176d8931a42ab6ee2aaf50fafe16926420f01bcc1aeb951542bff5ecd92b20fb67e04d5923a8d9c56bba941d8b68fa0eab81706d41a056b7af971c07448587968bc889e85314e0e44e4a82b610a134b7075df95199947bbfda63b12cd4bc49007f23e4e580cebaf32ad99f69a41b4ccd238ded6bd2bb4bfa45b740f219546c90a2b3ff4e855aac2cfe3940725be7764234c58abb225b0535da3b665f7d1f78ed6ca24a4c5ad792622aec256332c7252bad355bc2ce76421a5cc5bffaa5392d6934a357caa96051a99b32ce24178cf269ef828920081c07fc1fd50b397487c03140e3b68d2342395c84488a5cb49043068d70d610b4021b73f2e3b3c8613b23ec4ebc9c6c73b094b93fab9548af98dd94fec738ef3bfd6b9b59fd5a3608d19241de7b86ba96e0e13739cfbad2ce726124c341439e0b31c930c6fcb0f8698481293d5cdf73648f7d179d87835771f222cc036e1ba23483499891d366888daecc0a5c7233d6588b2a5374d0db16a49924396c24b5277288f41401e5e30354e7c4a6fcf0422ecb821683550fbd0c4471e81cfee6669c43b1c61a9bfb509598f2c24e3b70eccaf14c175a9343b1b2df3a07eedb99c8e672f613c6cd4aa29b21f6354b96ee208cb378d0359c433e282371f389a264b02bf51c2dc0e9db909c6a24196a4a59436bcf873df0fdc6a86b632b311a2174cacb027fb0a6510149326a1bbd0646cebf5cd8845c58278a7c1dc506189e88163d412189273b55ecd70b3a7ef43337402145299e1ba4dfd400a979e45c14924cdcb28e542e42ca2b708843400e36e6bbe1b9ff7da033404d89f6b961ad199759ce49bc21c521d370274ce69e23e945738076ab2f3c9097094d3adeaea6c0bff914e41a8efaaf4c4b880ad20d92b22e80d94317075b90e93f3c6a731890560ae47f049b13461c7d12e2f64f077c4bee6c29e3b77f0ffafe93879f3021e9f53af7d761228799e2b8048fd6434072a92126b983c71223ed3bec6bb74b9d8f6f8057aff214f1848c532fd0676794c047da9ef69df416f1a9b945ce6dccefab3d6773ac8d846f3583c60296dd258e98480a794bdaa8100a3f68a56ec22e24fc7018c91140efeef0936c29a942f3151f93cf84e79d80959bd59f0e9cd1f22c73a846d548b2a06108e34822c51a5a683460f38eb1db16149e1e27fdc3fb45e318846e20c647c272f27117c81b66592137d2f50a2f292f838fd39c599e89cd1f2f8a69e4847511eb0c2dfae0fe023bc512399ef2124c7eb15a5c3c03bd648b515aeefdbf2645e20ec439f2dc608f77afc9a77bee949a0a2eb2c0bb809eeffbf22b3c387b0cf6b41aeea4ef283318ecdb9559f2669aef00f68d195e2899009219205374ae6779176c92628335430fcae1b40477b1bbef3ad6cfefb2170bce6001e,
0x1f111d3ab9e8cddea142a702155c6978c5a17e5024e61369a1910ea14462e656f650b62336101ba6357ddb177cf215b7fc8fb635d691af6f0c40936e6a241a65e93e64e849e479645ec86ef2229bc3564e5fcd241e1bdace738d357d083db13d8c091436a59230daf0b7031687a76b16a16be5f25af39b17596a155bf918453a73198cedd74054e0845fa6696c4d54826db79a0060c71bd8ea39954316b3a156e843276c3e5ac1a452b8c65370d53e9b6340956b1cce0738a717af50bd094a88e8c22bd58870f6654d82750e4486c69361f05a8ff04960e77ad613003ba522fb16736cbf66724784862fadaadd75a8524efaeb515cea42f45b8d19995baa405be2260b9788bc7c4aed129b6ff6f6343663a13e371dbe34602bcf9f13dfea7ece2ab2f49da87501fb37d2f83b5b3b26b532f261e5529801c2237e6f779a4cd7fe59f46f1239d80e20559ac4508067b12a1a8047090a5dfcff68a91025456bc23f5380a77e081ee946cf304283e3144e207fd1938c39241be01586a6e43b52e3e302d31b8d3af01742c581d83b5a4ea4d147bb51cfb5d983cedf4896d5845aff7c4d97c1084d968c98ce6c19387573bb8d72ac38cfd91cb320b4fd98d8da12c5e31f5640120ea0a0d6bbeffb02cce103ff5ffe8eead74236a4f8b12daaade219b4f7a6d8a4e9c4be46bc1276ad635f3f5496b30839765d7af573ea30f780e6751c65eac0359440a4120f90badb7d0772826515dc850ac669bb2ae744ab0aaebdb44ea248a3861dfb600a5e46061f8331ec999a18866b5a50f2d8922fe55e461e8c71286d803ba157ea2e8f6c15ed98b7ac55b561a98a5f26aaea1c810909648f7c7b3053b510cc78eb24e8aadf0d9405f3235afe4e2639d74e1c1fb7d5f30e23a73ae2e5af08458c5cd14ce404d90006f6507b7f3d277446373320c7bb61a201411406501c0a476a87de8835eb098933cc30e69a2472bcc24545a2ba9d5683819e6d50826064dbf4aee2698d961396cf95ce4302b768f9b5432de5dbef9139db3124ec2d1fcf978bed00154e525fea32f44ecfe2894197004eb8e5c2ba7cb7cefa8e8a1ac2bd96d621c0f5b864136bc5bd668ca3040ddf660f2b8e04b286584e40c921b0d6b402f866b7e5ea7ead17c8f05c71f085811df2aae5468a5fd468c77c3e0b5f70cd52f4b3a506b97d939c2b2d7fc793260161edd1dfc40db0bf5c8fa1fe2cb10ab152a128cf9d308c19888b8e51947e2a0cf88099487621587a8364f4166f6f64c83e5118a3bdd6f5aee86ef180829baccf59f65e1d5080e2fa359c077498b67817767ff5426b90b63a2f8d428afa02b0c998fbf8983d0987b2ebaba60010c50cee05fe07042d5b70f6b9931adca3de83e41bf35e3a08851e542e12eccc3ebcbf3491467a6d6b0289b324a578d0ad1ec9a4ae663f97ba4b0087235314,
0x6a6b09530c6851b582b3e0cef560b2f2acbbe7cc5c26d702e61cc7bf4ff9280157ad47360cd8d156aa0b2213de1fd98e41a4578e30e6b9b599970c6b5acb351e116b4a8221d62b58a47b28a3a7c259630a5218b24bde359ff075323ad3e925be1ea536cf6f4d5c91a519a1982148464990ac6f9c103f68dcd988efc72ab6c7ab0724cd610b76cbac41c550a8bca2a1caf448ad86e1a3ef4cffe0451ba7d87dcdc761c2cc82c5a3a13f5ec16156b534edb42db533a9bf920adf0a7d8c24541c58655f3edf2a80ec16dc82c3d751b9d91a9e0dbe5309ac15f0513705575bdc5d34bbf7091740dc3ab7db724d8f3017eaf382b294ce2de97e9c8cd6d9388b25e302a7c65d1e17f8e2c582e3b58c83c26a062e78deb226147124b9e1ed91bfdfc1e53a14e1e42fef27d20ca6d4c230d77be173d0c73293683e77d02a2ed885486efcda03d4053121f1ccc2f1c7f7eda34cdc233f1943d0c338657a420a5350ac1b0455e2ce36ecfddac9285fb7cbfdda467e1e71098afbce0d2021aea3517754930339c9c56d30ae3719a11562a00c59e55d30d94cd2800113e91ef5bbe6f52cc861124ff638f76988f19271a4d527186fe9a47d15642ee062e30bbb4d0b61ff571c5ed9dd34c902c4005efdeccb28712a7f11f2da6af91e7c3b360ba45464b1721a95ccf495f5fe56979d9fe4a7f216ca13add9b75a3557dd2e4c3edba9e82caf2590ffd3afd911ea47ac8bd79ae744e8b6e7832338737f5561f5a4b607e9d253cccd659b9b61af67da703b30ee7fc843480619a1b9c12fe51cf89bdf6b42dc17e652bca99effb19898389b02b356a487dd9b63fcb9fc702e789a33c3df3dd8b0a5b714b95f05ac7ff672a34adcb6a6031b2b6329543ad4671ac97ecf4aeef27e4491366f20458db23ca5c4f234408aa3f587def381a2746ce7fcbc4bb3033ec68d40322f913352e38b4150f9ec1ef5672384300bf1efa1a45d687c2e109b4c8cc6b5cc99c5f26de736e4ef5d58cc5625e210619addbbc6e8afe4274f27e9ed02d7cee403a342c80fdb93401a3fa9d15c4449dd300226e1234d42f94dae35aa84c07839b69b09227cd9135e2e9645b1eecc220d74304a697a5e02e905b7416f1fdfd34a701ca1f7bcc159d47316d3f355ed58e1d2b82494fc30d31ae9c17c302f4b2b824f957e37e4fadcab10a97dcad7181b8a7bd4a2c458fa91d0a9a7120893be1c003653c022bbda8cf82aad32d6d8a9adc2f5458e1a67915673799809d81894675a2151afcabfefd985cd6db6ce7e521eb2a40de000bcdab3e16600902a1dab84809f0f8408e197da9db1b9df4139f4186d83f30deae2fee4881cce1f961f9ff7b77b78ca0305ab3164df6ac66c76651a45d2e4097cc7c76c3592d0ec816843af9f1ad7ebaca4bab17f232ec1948b09604354105a706ad327b50fbe8e95914a,
0x3ac5061a6bb447196616712778e49b309851ef7a7a4bbb97ff8f0904fd9abf4d777db25e61a48c1ed8f3dbf1dde9e58330f8e30321e02c22c1e3543c0da7ec9a7228945193d489caa10cdd9944361d09964902d64c543957d18a7304f699053c4ac2220f29f155b5d26e34eeee551911ac2445611a56b2b018354c03be0814ea33db7971724180a12ead58c147ce708ae717bf20c4bb8a92bedaf877f676d5af0add38135664a53217a2b0ebba7a6584c6e1d0627639aaf60f8dd308b9eb056d5ca2a95d7e74c051c2ff808d473adfc86b8c86f33a88b13aef9f7eb10d1b143302d78579b3961106cbc0ee5bf9f79cea7a6347f2fc8a4d83554f86b38a8811abec03ca6ee8ef9a426ab6d15280ee455270e81611c9c563bc3f3c1caf4ab0813d35085b330b0169b4122e35cecd6ac1d3217870b094c76c221e4235cb22a8e2c9ce92898221b5622977ab3063ef67ba809eb0d27a9a3fab2b88d2a2a230cd9d5464f9a8ec82a89fe2cc90d8c7a5cd8d9a7355d27b86e004ed51887caf8f6aabde50acdfc0846d45bc5de74a5760623cffdb1696256cc26081a3680a346895114b018ecc4de6dfca3ced7258ad0fe441eadc778d841f399f5928cedbf88045dab53588994c0f981b0560d6dda36c1cc40caa5a63138b675fabb9faf6132705a25f2404f803eca2d94c4be2725e701cabc0c918cec49da79626dd3da321f014801a1e887cd6ac53dfeb37180f5b97194c653640ba61bb9ebcd71b1f6b5999f300c21fb69482cf865c4d0a1ec40995a2a6d76c16894fe2896c76e34b6f8eadc9f63dffe53869e87e182d3ffdf15564d7e937c29a0481c5112e688515edae82131970c062007adb8a1498f719b610967f1303e6ad0b170b0fcea3052a77bf7fd5b3d52eab9d2c2c5b4e4964a22ece12cfca85737a6330d54e871c84b88e68529cc08b923961ff1b6ed067d9bb683c75d43bea2f5fd8457222da3dca316ecd768839a38f142ac4c4060c51763bb85aae869739ae9c83abed948c85371330809241c880b49169baf3b752df594fc8b18c9443631e7d3568de258490c25a23700e6ec7357dc7e1123a07c5943a9b97376c97f881f1c46e5a09f2b306e1fb685462d46f350bbf8f1f7073e614687ad91aa27d8c30e9e69296cf74b221bdcf72e0cc21ec80428fe5ee0b48358df708e0f0640919f1ca5ba99174bdf4bd6e163c2455277f2cbf976b2049b787e6a821ecf585d17238588ac4fc984455083745a607da7d6bcf0f7103237324141efaa32ac109007ffd58afed40f8613e15d80860a9f2dd15d4c458f164ad11837a4225dfc4d748263cc586c07f531eac49fc5f03d129156a3a653cfdd0b2a2721cb71893ad5b0679910b4bd182fc4df5036216e744ede48ccc25032bae4a46e35ebb6ee6a410dd2eb9577380a9d73765fe85fe94592c60236b,
0x9bba4d1fb73c98c4dcd35b5f09644448d82b13e01a89adcb6290d6b8c4896079c4766fe41715f1fa9b57eacef0d0f087515d181eed280056b257649a0f5ffdbdfef3f73499478f0de715fe688d36e1f2afd030afc81e260430b65afb564d9e5cb71d8138fc735082445d5e83499a68f56d9966279ca21fa9652da8f578e224a2f2bb7ec72dc5137b7704862c2ebcb12e281e7f691a810a8693442dd625756620a1a9d3ecc320273509ede93a79294be957f9087b40314f9dccf78cddca1393c92300031e2d39781d77845224e5ac413d1ee54ac09ed66fd0c689c41cc1facc244d1b19e7613af8e8b40ceec52a836e818f4cf641314527ecf0ee088b5add19d6f6c91b376bc6c874dcd3e09e404aff0df77b026da8cd7b1b3fe05eea6fe99c18cdf2136168bf7d26c0e03952032eb4cf65accca33490dbd52e7c26221e0e0adb8048a4e02fa96a9159c0d035f0b4420f6512770ced91831b92457cce7457eb00e8e92471d1a31dfc4e54a792af75ef4ea1b11c470492e16da1745df2464e3f56dbc438d330e3aa88b7d704d754acdaab45bdab7e153457cd6c843d28a087132321601279e2745aff414a4c7d2cb1adfb0fe5332702579c408cc04e01a5ea09461db1e170295bffabfa0ce4929620061199d6dcaa072288c6566244add8496d3c585eec815a7b4bc8275bb0258fc07ae1cc76532d6a7f1820f4bde9fe5a64b4d98161005b64441d6d38df9571964e2501d60585ca9d500fc9c4235ebb5ae06162ba33f5d2358b249fb870d963ef0f4bd46b3c79d507eb9142d775d08db6c62a3b238e4084d43e13bc8754757218825917a4766e865682d8f5c6606a930fb38237c681d11fabe2047482369dab32da1a5d3c12e6646808cb60a7cc2812907f37f7ae855bb43c4b1ed9afe6d80e982ced7413e4994ef9c85e8585a6be98f7b1c116eafaebaa28805d9029a0852d04b4a686102808d3df962cd748afe771035154b97d2a428858451b10c23d774999ff713d564dc45da7484ff3488a7b88cc7b50f82a7ae9e593ab04abc969a335c77a0f982a9c29377d57d25ea4a4faee332d2a700fb82bec5884d94c1ddf755579cb744d500fe7f3970d1360f45564eeddccc5fc21102894abe2b6acc131444dd684eaf1c81bf908a5b561914ba9d4640bf0565e9ede6cd7fceeb6ee666994c91d60440d8c9e430ea8007632b8e86b6c3665dbce846885f22e03a2c03dc30d3ceaa6a07bd84148c2c29cf319a4e9087fd31291abc03929ad598fce23625b28cbc72939445352903c73eb635772898e2057815cf78f1c99b14c53e8d7c6570944e6a668c96145b503682154afe6f3139dd32c73ca0157e0c8d5ebd15f9033fc51ed6cd6db576284ecabe5e3751a252b3a598e62cbb4994ce553292616babd31be789a9d68fc4d840f9a541623fca80bfec519f3f1,
0x587cd045cce003ea71d2e64072a5d26f9dea3e44986c0dd0cfc7169ba4cb5703417d0fc70f079e0387aba64713ce89d46f414dcc43980baa15991e7f9aac2e489b881da42c0f059b9c0ab9f825cc3e1aba32b1d01b9e07b1d438dc3e1448b7ba501010642ae865ccf005baf8d1e8c539ef9f9bfaced72e820d120238186e8c36fbfa98ce737a1ad7788a1a106681732fc21b8856de9d960e128dff8865219d14b7a8acaf3d8923b309a8a799b5e51d09d94669cd3acf06b17fbe074698007d10dd592833180878128fb00b9469b9851bf3c385eecc835a31f92b4cbc180000509a1f34f3ddea47195706443b6fb6814ee83a86330b4f0590eb6f2a000c71c574ff8570790bd43a9b8d6fa5ddf67d3d5c693dffd266ac041303f80c2b767e40a2017c1a8c76b31bbbf830139cab4ff776f9180f9f2e503fbe472c5ff72a40741e885c1b39d5f2b82376c60a7e9db5a921c3f2b88b8b6f12374feeadd04ff4d6db3cba7796566a55e513825c02790cf197c09e9098f03b20fabb52a19babcacb7ca57b36a40135569e36b232df6cf28320fe420ee001dd75b2cd2d8915128874b3822ce99c1af4bd00562ef9fc9b2ef44545ad5cb56919fc8bd94273d0c5e7b583403bfede2a5838b5dff61ed950f983d9775ff17c6dd6becaa8e00cf5dbb079bd57e2ed23d6375e10a4118ee8f9c2e15b514d7dd9437cac9195d18b5292aef5dbfeaab5b4081d1eda6d33555010dbe84a05180768b6f6a47f52d820eebbd5b929c175f19ea84f5822ed311a775324536dce80e7e8551bd8bde586b55271c947e684247ad90f5cb457cb1a798763bec813d7c82409778aee8dd3f1538032135d9090a740ab4ba2cf1ab54edd69e2dd0c0169009d033a44033a2b45562a9f76a66b7b49273c8fd7078d5f02bfb6ee3413c5f50edba6cdd2f173911dd94fcc769fbefd7729fa4f093124f6e28cd49e9d858f49f4236c47579c6454b2168ffbead0f223679d4cd3e1aaebd7bfdac0e13610b19ad3ac54460ef632c2827d46fd6c49f4bd3a0a7a18e5c812159153558545758e940ce23c23e1db6398d320d58ef51adceaaf69d281001b68313081e7189cb092455741cfb9bd65b918f7d858c6aaa4f655ac967db740fa8d74145595fab6a074d9201bf84901880549ff2c94e99a75f3e863364c821eeb9bac103b2b706eebb18586aaed93e63dcb41632b3facf4b5161830f486969fdba8a9255b25e5ad9e6c15396af98751e36ed786bc160259058a882adb26157f7df40bc25c807abfe84139a6b08e2cbfa5773764789e4a50f0852985ca12dc9e3302147a71b6587bf919e52e6aa765cf1e3948f3540526ef7d2cdfedf11b62e41c88e99c7fa1810aed003f9532be1212f488b51e98bbac759d5ac09e34a2ed68a36b4e4acf56fb9b7a18f242f0a7f4963cea6a807836f5f3be47,
0x508f86bce085f1f83cc4af844137596bb79cacfa93f990c5cf3653e30d60376f63f378b480fd6cfc75067b96fa6b2bf34fa8bc1cc241add5684daa84fdd694be508e36af09b3f92b32f40158b1a5fab55a929e0173cdb6b191b2ccc3d0408f41d8999fac4cffb2ccaf14c576e1d186b710d9dd8411d701ecc0fb522a1fa5d1f03e48732d3071d8e9f730b2108c5d61d8484a66934f96982ddfe5f40090e330d7e2eb2201e625034af963fde5ec4f04105144b8d0a547a29456ee047cef9e3f51a4e2b495770c016ce67c49fb918a936915d6e86187c4802253c7c8b1888bbf8236adceaf97b19082b5a3fc25ba3b8c6bc4bb915bbd4a15fa16d05b77c8c9dee862e747a3516d4ab818ea1c7e4c308a61e316309ba57d8bd927bb7b424e1ad389f7485902bc5e78de9517e0dfa46e261b22e6fbba3c65ebe5927855a042689406f1a7daf3c69155ef3866f51aee1e75614ac9897c1bb2d84f83e185d561a342efaf4366137ee0b675c288cf1d1d913a26d4568ed1c1046f3f81572864b174072235b22fd011b58474727437f37fbf3aca94e4d0407b73f347661c96de97111cbbc412e3ce9bcc02a76116d07f3fcaf61fc4d560074712e2900decc6bbd962f4038544ee1f89ba4662a2698e27735938d890900fa1379ee9ec601915d4c78591bcfdc8685390e7f5e1e3db2beb665048c8242ae72b7aa7ab525c6efd25f3b6b08edcf131bcd0b6ffe75a22fe23869caab47419ec9f0829a408b8f1f29cb69be117fb2e02375e66b6513ad8099407ad66fc2f47d65755289397f585c3e93a19ef6054e9e0d6d83ee255faea72cd5ba5a33a45e7045cc2b53895d0fc6b3bd6e52fdcd28d2e45082ee9a1d6be9f60d67d6c0e52832bb4a337a4ba72c494439d930f3cd86e00da905e9912ea365347b55bb2491f435c06dd0c9ac4d2b69528deb151c29d7a58c65798ced45e388e448352fd035945b26308f404d47844e353b64a913c61d9536ed2b5345f2256b03968c98e0bd7305e80ac1230a8ed6c35918e6ff39df642544928c1e4ef85ee113826c746941a335d34280b27e122b7f2f76fcdee45568a52efb3b2a615a89e7d805c346dbe8133d6e29047a0c09e47b5c0c4683543c80593d24d0ecc9bc69a445ce21922973a2beb33c88a16f31944d8199aa2749716db1c60928cb9b5b68de0692be14cf5ee2115633d7b01decf359db44cdbdb44fc6b4bc61340b645406a204aebe3a9406fbcb7657d56df39f02c40ada65df325a0782c03c3b8151c918cc8ba13e769888e30cdd30d8fe770471a387378d9fe27d0f0a054b4c384581eeb839c5deca474b8e6dad5b769ff26d2d1eee8a412ab0f40909d33703a08db0b98d7fe73201b15e00db964fbc67292752f74f7cb0dd45ab07b2e7a7aa0ca1a3d6db192b9f83440b97d5e20b03b63b58e94cfc5641ef26,
0x309f95e58dae3ceed289ce54de1b023bc719843b0456d6577946d784d99809977748acf67b912621ede804998479aa7bde999bf6664f90962927c350ff707c1d6f534e3645e0adf24e3f73e4f88812c3d9b5a51471ba3d74e65af0f83271c8d629e7222626fbd9bf1a9ef52d5719bdff707c92227a9345006909fa20c7f84ddcbb9aba13da9281aba3c760a03fb235da599d8039a47a0e0fe7a96d6fb00654aeb56c320b93ad71ece3ce12d9452fe4de87a5fda151e29b0e1a70e0392ae2fc785dfafcbfca53cffee6a4a4585329877203248ca2a4e30a4c35fdd865d867a1ba619405319ca771b7e3f9204585b217f2dd4812b8750735af641d3dd70d2765c25b6fe6074cae414051cf5d7931c1bc60bdc814e6b8a01ac4985909978f51162ed2e98c4695219f3238b6aba6b409a1b8cf2c50d549bf97f3e5a5cbc4602c2f1f63609d2afa252a0d63496f85ac36425f08c3e71f7e7a61ff27c87830edc89ceb970256c6f3514a74317bc3e95c7f36579ab097c6d5ce54654d32f21daffe0e3852e074bf8a5a6d94f35cfb7ef269944d10ade301ba4d9b40e69328d9bcb1a24e68b429ff8eb9dfcd23add856c67be079e6bfd0cd791b40b877106e4355fe488795d5a85af09907650e86fea39fe5bdb781266d449c1e1d09a449ac9da14bd275468713c136a961a213923ed82796dc7b4d54dfaf575d86eaec2d71f5cf046497918117e0b02a42153dcaa0af74edd1d59dd7c4a1eed6ff7263b5c0a91a1ad398e28b0d207839e29d7a2bc5596227a74d5c4b9345bff5c8eb0828f4721f4a89be7f196f1393b14aecf46c709fb3f04b48f8df45c0409fde5e675b7cdca456410d018a5c6064cde038404f481d10b203433e3a81ce86258e4e45b55db735ee53e3100f0fd960cf084dbe7ccfde0c1827f5b26e58481630eedea35e8ba91cbc4d00bfe0b0919a3684976680bea02e43774f566d839cfa286513e4740677588a391e41ddabefd4c434e65f153d5d2ddbca554c086c2658d0060d9e6e58d98aab4e78b32f1e5b8686d121c89c9a56d3a040395966187460a52aa13084525b6afe5fdbe3616d6ee24944a650e3cc92e9304615f4701279a4bc1646fbeb728bed2b25b284c2765399902833ba416cb3c7ff7aa2c77b1379068a49b9171d5179f7d4c9a063a8aeccb88d9b70b9906dce2912eab3055b6a118a66bb05be494b740c03849bf45208af53dc27d020e4530a7d055b72ea8c62be2edfdcc2a438d265324ca66a242d11ef0ae0d5540947b4dbe389ec199b8140f001946dafd15cf2490071e9eb9d12e7c180774632cc708675695ecd4765314c4ee4a1e19f28e88fb4de1bc0a254bc2cfd721f61cb8d0bf5e47040bcd91940c3d16fb8495820b3edbbf9b1eded10e0b84e88b152471bd1b92d9921ac915e699a4b6c4e8e803ef0b2a48af62add,
0x959d7389d72b09de9569f4879d42632fdb62284fb94962b0744a0ad672b2ad0a98af50842c07f41bcbb1197a09f29dc7cd8f89bb38045b053e0092215a3630ce6658416d777ad827a511781fab6a72349aa42e0e34bb1f59c55b23ed90c655e5325794737e2a9918bd7c103df8f1a37f5ea7b06cb306712a4fedd56097bfddea8e010b08dc5a0abbc7e4c56a85eab38fbda9f140b52be1a23318984c524e9488b994bc4446bdd6062b175d34312058f4a04d60718da615f541f721a462c82b7eaf11582d9e63dcdbdcd4cc2029d1beb07097ba9be93c18add3cd9c952cf2747b7a4a8d86bcc6d053e3a43b5eddc7a15b816fb45c2e2b6c564734ed46dfae2e54d189394200b76dfb5dd2fa8217dc11abdf6ddcb697c0d96d6433657a0f059e0768a4c98b87fc813f6a98ae924816df9ab2918419dd24f3a013bc99a63e6ad9b0242abc8d6bf210533a2dfc46203a9b1eb4512a20793d649f5ea70626e771d81eef4381e1af242ab91c3d53d3405e4367da03a0a27b0ff143e5205ddc0a5bbe4f6f3cfa5b5eedff4c089755cf801e85bd33af4db6aa67b944ec46bcfd8a9dbd3422c41ae55bc1adac2d4ba1871210f05c0cde702fce46772e77eb751c55e0b3d7b749924e2e207d3e062534555edb5fef27e1e4e79c92f10b59cd6610d9d608cc75e9625f39020039e09bbdb127911c1a48da446e0364c5d7a512c39bca9ac6d36d60e06ca31d3f470fb932b214ecd99439ba1bbfb79cad0cd56ab3b7e6e40739db5d039580571c3f2c9fbbac70ed07c372d4ad7785cb5d3a65c26aa57fa8feaa4c602396d87586fb137227d53621f8bdd03033abbf0fec561e6b2b177a08838f7c53830d7a11bc4275dc1273780dd36d566b9368d27e0912c261432c73bf16aadb1acdc83ea596bd961b194a20b1f5218e2a6bf594d32c6a24e15d3161425c3110d20aa3f2936d024b1d18260090f99367b7fd0dc98e74185ac1d2b1120752816cb33ab92d2ea338158599e931acb749309b6cded042035b4f8f1f57aaf83f8084dc48ec77b9862c2080a7ea6c0365965bb9beb9a1a1d48857a113d573fcccfb6161ebd2154cb35ccaf9aac449a6613d9ad45c208545959877d0249aaf423d385985bf95d44b3cad7954cef06d31cecd3979095268c7573a33c02834a11032c2e3ec1b7eb0a24f6b7e9c9c06b2bb3313b138c609077789518c9ff87ce13cae368803577c83b1b59689f258a8ad78f789df311fda1556274fc2dc0e05fece7bd7ed2ee257bbf773f9d39dc94d9a08931e1010ee319d3b141ad9d33615f4a99131e056a28969c5a7bacf24770cd19ffb79390c943108da5b93f394ea3395ec41cda2c49526dfe15c0179fcae896287ecdd15184bb8b644ad2e166fb5a182d4cf301d3968097c4a7e4bcb83373c30b67ba830bdacfd327bcb4e1f0aa32773ceaf56,
0xe5e7911afcec6ce2bdefc14b3c1cf931eb11125f19d9a49517b99a7f0f74615539a879c21b18b3f11821e6587841a2de1fccccf92c6acf52e99b9484fc05faceb121b4bcf846c6f01eb2b71b2e44bfa219ec6055785981ce761cc335fdb3931f7e6c967011d1b8e88bf85670b3bbea368e081422bc2391627cb0f5669c15ad344e883a22f05eac4e6c51b24cc2b031c32922b176be5372d74621adb0efd9928323948e7f00ac7bd8338ff70e28a094f1292e49f7bb4e8bac683f946ce1a6be1ca04cf508cf36ffb6ad86613d4d3850a5667d00112a10776572111586cb3434bfadc179d1237053431e7d2b6f0714971be8886379abaf68f846fef39c9fab5a1595f02c78b6b02159e642edfbea727600044dde5157e1a25a0be61d7dcc90dd1317abebfc44c4c248516b75549d65b04c07f82b179a29bbf09261bc54e5a87904e9d87490189557f85732ca9afa658aaaec4c7b0a06beaa29dc212ef9ddec6d6acebbb90e95a48718b7751077d4b0c99043830858de47453723c47fd1ff4add8cada1f84f39e5f3bc8c00367e786ea2da0c6da438a6d1fc4907c0c21046899acefbf21158e2a83415a004df833ef306f1bb0e9be286441bd7df6f4c6f9b5f2055cf8eeb49b82bd0b03bc93b67cd2d74548268c27fefe3ad3c5582a3fb449f1416b28fff18c3044e244ea4cffbe699db50f5560bf7a21483b5ad66513fe05214948987a129f61a0cd349b96bab9f546c62bc5bda0424f5478fad154cd5787c300b2383f1792f0ae6e5758678f1c40d6813ed81e06f61baa2cdb39ddad2a5f503127a3b636683a7bc4bdaa66e85df9f98b048426e410bb199afe80289c839b0abfa12ecac644fb77c0e3647489d72987edd5b79b9776b52d44f8aa6aee5b1f8ae8dbe185e1af277aa5c30db5a5695bd77dd7389d2b498a5beaf557aa0fd5fbeacb536649b2396fe9e41aea4198c4e4f105d4e1d4e84d595150d2445b86c693b4126dc36de68f1058861fea9c39e92a22254c0123c8577e6b4110bbb7ba0842b5495c8ee4ce34fbf9445aa6a505c8a8d309af2ddb79a8676adadda8a23bbf79d0a3264ccf133b828eac0ef2bd60e31a920f7925894941a58709d9dfc8fff2e056635c5e20150d99b093d9cd03be7ee969c4372f78f1ac6f849f378f189bece8656d23429ea2be90eeec1dbb0b57a736b0da2a22dab5426b5ec1ea0cc108e4af94685fb6b02e8b35d56b807da4cfa7ea8b05e68f4d6b2406ec0a66550276c4cdc55e730d92c0a5f6ed9923635e873b9ffffdd063a6f329d79ceb8a4b4e946189a36b91b8181858063f89fdd97fe35743e02633ec51bbcc88fa5a873b6e11c68f2515dbeadafb903500122c2e5f71de54ab6de495640f3238fd1f0c9e91a96efabfb95efa5f916c5b8f583177c9b5fa23c3ef72e8cf7a92b608a09d7b8002beaa6a699,
0x47bb1a53e818c3f618a02dc41b63daa848bef135960e22fb6a26ed524e4d2fdadf2f77aef2daca3e0cc6a601f8413d0ac3c70c2acc422e7110f82c4506df991dfe9b1bb54dee29a251865abae8d575edac13ebe6abe134519cd9fd2dd63ef9ddcf0c24a4bf57abaac413d618fc618fa550e21f93a893b847815208fc3ec4a083c0691135de826e8a452e245a11c0582d6e8c9f844cea1ef7787add0612cc8fc3e5d73accf9561d5b0ae614e6b1d26d688bee3314c6f1e2662e774dec411e8e3250d6793790f11f5c28b67b312d2c1663859b6253073dfca5f3769c3d9ba744e495be7bdae3b85d95bf4853aa56dbd9e48c267d807eff71ce13dc9d274ea737993f4a36103e902f55e30bf83f10c6b31596478cd4a7e2f504dc18ff1d8667d51dd816f99963e82211dd2aacf823d15007f983cf034c43c9d04d7c989b99b8a86ceaf68fcc945ad2fc8b85d273d38734eb4abf2890e17d1c571e8425d3bd0297e2d1976711edaf031cd5954b1e53e9d75a4714e1b96e51a503c95565b31c878b9deae6aa505a9587c7af12ca609e5221c6cd60cd0174fc354bcad1b15c9a6f4272021803d19ebbfa8609a4a990a6812fc2843bb511e656a08628ec9c2528cdee9a6e344391aaa54586cb928ae7a8805d755cfcae1208dd491f76b2015b14a67512899ce2701c0c8d5e9c4036e0a2367b5d461672a8f921bcd522a52b14cc525472eb325f88dab9143f5d880e37bad6aad46b55b0484e9ef99517d782d27741c2b43768311d0c64ed5c299e433658fe539e7a7ff797ed0d43097c760715a2669a7f57a9451fcd79ecb285822e027542735e89619765c7523bb8119c4e60966ba033bf9d5be98fee47cfa7443f5d2d5d37f7ed9ce164a9ed9cfcc1fc25020e98e12f0281488b0a8bd2055b022274515cc05979439713cbd469ad37f69265bd4bbe05e655180287fed73a78548fc31b759289c8bf76137faf2e99cd7b3d6f311ff3ddf4182050663778bf0eb336e09e78f85a89a1d35aa754773b0f2b30edbb56efedb7d023114edcc942a36663f9dbb10a48140641d917fc37a3734e7cd522a8fb072f44762ed6687e1d1757482a37ad017c95bb589e2dd2c8b2bee2f4ab082ddb10cde7fb549f18a633d3d4b1df556a202055f5b0b2c3f93c7fc0e3c2279d5906697753507a00bf5211155f05a313ba893e945cfa6dc86c9e78884c538612be00222b1b4b2521ab5296edb8f91d2c063146aa20900f6f91d8f9860fa1fc686ef3969766dd7d5de96719db1ece911eebc410292d60c850981bf5f0014c2ef79a686f2ad013fb23668a918b326f7ff8bac07f01180b22c67e3322a5f0b32fcefd7832b2a1683ac1a4b8c7944ee71072850f3f93572cce7626ca722c72daf4070f829c0042120a4bf4af9b26d274f47d514f9fc2df4e5950c3e46680e164b4d73b658c,
0x35cc58a4f736b7b28e6b2abc851f18c8b28ab3510dd49836af42adfdedd06f27777244dc716725c92bf0a8b6d7eaf7d9163143c4492e06e26985f334eef642a229e824fb6664336f2e60e298a3b82691a8a80b45da4861c9dadfb73844cd2841e3f073b1c724dfdb27f8397a5d96f9958f46c62693a068d4ae19cce722946d33b5eac56278d56eecee438c9e832cf6af773219220a2197029165e8f66c08a1236a7d109a93dd238b02aafb1075c8f7fdc35414d4bf1304e83cc60a75df654c1729b3906713d04f1745f362e10bcd277a08ecb9db3013d06ada4b87b737b730c4c573c6cb0fea76decdb9c5fd438208fa1162294e62728e8b68544375cfc08f4e1bae54ba5175ea2b5f09854da60752ee73e93ec489dc123cbe5b22dea23d3c1db7c32eb862c11b347ac86ac4da4865fd71b4c08808ddee0502f98107931d399f22ec2632da33aee5dc1f53ca578d005f270407507bbf7702c8935ef4db3d1a1c8da829ff1ca4020365452348a37c1a6766484a94639dfd744a5805c09b87448ce53928c42359529fffa307f6b6d64c398ee70e87e9edf904bbc1bdd91c669b0f5284f74425f1587b8483f924aefb264593ea03c5fcd6790c80290825ffc55479faab3ad33b94aae2ac358509ac49a1dc9bceb11d77202c6e87459c2400bdedc20abf71e5790aac93e245b96f6d0f33a20c4e1904fc93555167676ed4b7b29c8b8ff2a74b5b95703bd0f12899f170dbf071af17b59e9ee40034408a558d7fc1209c5ecd504ca74df1d56cbbf28efa43a9524a758179c13d3551a1b09eb854953060d1a5bd2b0669ef77cec78216bc60323359c65c9e2ed09c1809cbcaf0584689b690512a3ed54cbf294378a57fc9153955792161b3fc381d6bd666f9eeeb5449f02b04839a99b263b0e7e09025a47bc8ad61d343acbbf47c9f61680d7ef7bc0f388fb01dd4bc0c27eb76d4a870a1e390d9c8f5a27f4d09e701ff1d871a8082ca54f1ad048a53196098ce6331e3338ac5421f8a8532dc67b0893593ee3cd4499668a09b695be25d2f321f8f44be4ebdbdb13020684d735eb1663db1586886bb5e84a79d11012e24a9869f264bb6b281bf595875bf84e4cc6b0fc661c50910625c001aa47a6c3209e50b9e8e6f811a4e51dd70d6833ed175ae9d703085d3f675b07c7edba4f08fbc861ed3036d045fc520fca8b6c594da640638b841d9328ac65f1b47675a75f799944b327e467c3a342d7bbe802b2a65c450ff595fa1fc469803e71ebd64780f8486d70450f5ecfca271eea7394894a4a55a5f0351fe13a596e20dac6aa34e791379ed402e2140021ade4fdfa3b29351bb7bcbc39c7e9264379b99f164e8b47a910dad24db022df06cbac4ea0219fd41329f268f09c512d279e6340560142a16b807a3ec0ec2ea66835746acd88c985c050c18740d056c0a3307,
0x14c713faa411273263c753f307e5876f10f6748e9674724df848f52aaf324a480910803d14df0f0919284f456ff99b8eddf64adaaf0e69563d58d02e967439ba3bf62ffeddda16708deef0ba6ab61d2cd9d28eb0bd4cd7902a779786ff21bbf91c3f8911d8373c2e2aed97001ab10d481f495a7738e3218829c19eab2e4aa8f08d6084721cb7b8f601bc4ced2f1bac056a8cae92847949dd98825ae721edbd21858be18376705b8842527eca8f29be4301ff24778bc4fb9cb6ca123566b054504f2fd7ae594be9cd14ef952b8304305c53cc8d4b7270ed7e4c22f1da898300a370b92b14040abc4a4d4d28196325d48b296753f509ac38109f98649bb52db38fad8cd6f2af321083466dc03268af38fbb81c693b1c2cdedb5fab623221c3cd9d1243551ae3dbfae7a09c92770e1b30f3c9be4dcf453c0c8f9975c1292569a693aaa6ef70b639025f28073af06319ae3b12534f30502b44f17440600ab5febe01410bccdab5a3b0782351d4bb7d448bd5710baddcfd08111baded63c852af29c1ef337a8e59a786ea41346be6033607b3c2394a983ec5b546028a1d971f50f8e4d1204f4d65abcc76e90c3ebd8b59a86c9bfd7f28268da0dd1d5c3f67342f837cbe102be1dcc95f23ad59630258fc1d8ba52b959a554789f79b3f0dc07552d57d49dd325ae2d2e9357e96538667fe29a0768533a23f22fb3a471e8828c52eaa8f78ba2ddd3686d69885ac8560344aa34bf0de7d50a36a87acac7145efec5831e342f1b05f4a9e43e2f8c1bd4dacb21b5f7b3a35d641898b88bd25c3fd7ba2fb0e6a5c9f48886b043c1c00c1a28d22bf0f3390ebacfad263f0dcb7173787bef39452d041433115662d0c847a8a0de7f1239ff5c8fa131a5779cc2b5681f979a2ad1bb73270fbc6562a9c057513bc4421bc871a623f317ed1f80ffeeb6570b01c7a95ee7e05b1793b3f5117279f938d65da312b9f3da6749d057778aaee77737892439ab485221a5ade2a13459368afbf7b1aed4dc694d3f81a7078120d472e8663955ff8d21606fc483ad18cbd0cf2c69f40c88678b2696ee9feb4bed66abde2ee4ce1d91266ea60bc648f658223b38e98fc57e40f71840f13923ed321e1dc2ecc4ad997e745b8842bca4b2fab7a6c35635972bcf46d18b991a47125783f5d0d668f8f5884428219a31e402e61a63e042795477aaefe39021b19aafd78a998615eaa7a350450fafb7aff515ec2cbd995cb629bd22f3977e97d8828ae7e92349f9dde6441e80053b2eff156bdb989c2e3c1fcb5bbb894dcb74d85c39017fe0b3ddd47d40a6e7907fbd00534804216e09bb02a7def5f7017154fde44bb616a9e8202168cfdc58cf345b92b2164b3d5bd76fe795fdc03e282a8a9cd82f4af479722335f04cbc952d0e39003ad1caf9a2ceadd910befa80aed99b36c62195cf82dbf9,
0x1212d0af8ab63228b81a4823a62eb2d5711d1c444b725eb03f3cba259cfeeb77413c9b48ebe71898be000517f778b1ecae50e8bfc53e12c662bfff31457c3c6e3fa783c69eedabc1c474a24f1cacf67dbc41cfa57f95b0fd4b83a523b3d574676143db23f781d819b1125e601ce55a3702b1ab00588b829ec79ce10cd30e3c6c325a225980c208918dc26980c00f2fc274a5fa527443edd22dd213069eda19facc860e6d46b7079433970c5cb7b4578ae48aa296e96c32a234ebf71bc98ad87accbc81d727d6dc30fa69f5be66bb8465009f6142470894a8a1256f5dbc5bd7e999f26d5577d65633a5d6723598a195564403fb486639223a03d65ba142503ffde34680310de2f5e03efbbad16a82832a5334e48da581c2b8d4e641da3137618f682aeb78de0ecf86ea117505aec7e4e07fd45f67b7531b6875bc8dc8130d45649e4b698a6ea0dad4fd1daf667fd998462193bab269af884d70e911244932cc5a19462dfe70d7ae4bdcd2a59ab3fd6f53d75a08ca45eaff4d9151988e1bc1c05d77e00bbb6712109b3d1132aec2d21d360ccd70691505fda54ff5fc7081e759819bdc51c45f83d32e251036db91d43e1b868e2d1cd9e2997932abea6588477cbd38f12c3e049031350640c76f748afbac6d614918c4939f15940812fed254e8408fffe937471070bb849bc4e3390897664449f8e31b3f85cd50af42d435753d8e6cb453309677ab73e84d21cc5db3f4fbb12c6fba9235c3b0092c218d573dab78bb5a3b95d14d999586c35324710991948a2f2184656097e9bd557264eaeaa847593e6f10291ae9e6fba26b7dd70d24d25430af39ceb202860265c7ccb75268fa0c476ee091c613eaf8aae6dc0436df71355348447a073f3a6e79ff4f6fa3e09c8d956ba6fe1df26ea54cab3306a9c2f9ca2911e4dc2b85b5bb02e781d29acfd06ec0663439fe254b85cc06aed2417f7da6593d361cbc34df844573a322036894c53f2cc32b71b629c67508e2dd1cd863b0a2fda8aca97c5855e298fbedb97cb7f5a57c1f0ca8745d82de3fe5d8cb2fc0bbaaa357f97169fa03de142730c6202dcb915af8975c87e5d454a2ec4224b069ea3f2fcb359d6bd3167bf095b1df66dfe6e5ab5efe88714110f7a541d00805f1757b4dfc0e547f269f5575a0e07d3bb930d08ff705957a2b2754f87c1fbc14cd857f6d8741f063d174d468614b8546f997c54152547df765e5cfac7b6f09cdf895c490980bbca6246d74bf80f724459d6e57e2b0a0f287434900179cbe61ce2f107611561db33e6c095b4e6fa3b996341ed4059d4dc23b907faef60980c9d8163c8016f4ab6b4117e79f92e5cbf94ba71fb4827a4413d721ac3ac530021686cf54dc4c77e4ad4baeef3881efe1c38d9341e9bb69a00dc99dedf68afdff82727899c487b6406569ccedce0f7864a89852,
0x8ba56746af721bb91fc2dfb4b94511b3c3990b56a6df7f18ba2eac3d45cc334d5a9fed593c11a7cc66b38bec6033dce6f278e3876f6b4576f8e246283cec0c02b0f7070a8c948ea1117332ba203921d0cf424765d99f067c4f31cb4915bc2003cfa32d344a9617e73cc6330e39269118f4da3e7eb84593316418e8ffed82b05471c4d7cd3ab5aaf366a956002b46ea74b486f3b94d17b15442bfbe78ecc506eab03b222b85c176fdc6370fdc5aedf6d3983ce560e5a00be7abe54034e6fef967f25945c2bdeba470aec94c4c540a84dffa2c6bb12e2049516591cd172fb78efd5d5465c8f36ad04a4cfcda3f533425b2d8bdfc388d31fea21f1fbf58eb49c82595be7ae439a32fa701520accf9c2c121bc44db77fb57dba5097eceea2986b15cddc94713482e9ac830fef602fa4ee7bd2a27f2b29c2eb4fa2c08697abf1af135f044309550babc915fe8c7f98aea8741663c3ae1979d917388dab941088d3d61da6310f53153c66a9e13041566d7ee140e6ea46a13bb8a14008bef06c8ff33b39fb2174e4d9c38a99e86ab7a6f621d5bd557be1a33a78fbdfc72ff36ae463578bd85a613214b45ab5077a08cccd9f79a12c4c173a8cd7cad8034642320bf5f0ecd8a92ad9c3a7f18fbdc2d6cdd132fdd8ae80361f04188f2e306c494e50d00bde4cb5c483d9d0f00048ddc78792da2e9119a629c4d814131585eef6d0086085604e86e38b1eaf5dd54ccfa55ee0c1d03850aee8b9fc97a6cb8c4ec0430da3257d107a2f5f9929fb7e2547be7917eaf03753a9859df548d521ba6eb3ccd3cced79318e86644709f4f2fe1b59a3e5026a22019824687aecf156e880700b0eb869d4292585d319edd929371b9e0030c18e057b9b32e662deb224a2c09563952709dc04ea9be9ab23a73ca83f6ed6864825b5755599e657d7d12277a9fc79b298f99a884b9b8390d3d1123909a1362898df8a39cdea51b2f4b092a773caf1177f18edbb28b2ce9a00fa118af797f98caa351116311f67bb359c3a10330ab93a2fca0c6a6d8d110e18bee6832f4873f2c90ba57d86d8344599bbf0854d362de09460a0b6e4c16f0c16d5dcf0e107f7b46448dd5607b6d4bb71dab88ecdbba7a3d28560e1ce1f103713797bf6cd7435da1c5db4b2fcd09c85f62df742e2fbab5d034d8cde2219f355d3bb63020b22a2bb96e93dc63ac060bf80ddb19044fffdf9c1548ae11651288571cc30379187a0fcf1f343c0aefbdd4a7aafd01de4372f7f3009a92f6b00cf77a3997d83fb6ba845db95030a91d7cd05fb8e71071ade33c19770036d964b52feefdeef0c7c24089d034a28b6f8dfaa45476e189a94330aec1abd9ee19f49300bc5de1c7a54ab6875c1300ba4be5d335bd4995cfabe0ff5ff3804d4cc946dab340eda391b743231a8fbd4a10cf290de0686006b53c7eca3b95fe1c,
0x73ac846377d6a476bbac8945bd436c771c2e03169e6708766293c28822c392ac499ed69690b8102458990cab8e494ae767087ed7243e84b435cbca0c5c0ab47dea8a9ae769a585876d79e5fc5b3f53b90ce75e55e81379992f12e13d6ca658dbcee90ab7ab2cabebad44c31a71ca72515cbe9d7bacddb9224f734bff68c310f4f9522e6ec0a52baa2d090cfcf559e57a8498756b060c122d83cbdbdcbe35793424e9d4f53590243e98653eab94d74f0dc9aeb47a741b3c179d15f96db40b239f2d8a1fd4cbb6088f9e7624fd288fb5e69f172046d276ed659f4f9834eaf36af59ae04690ef8bf556612bcbf5772cc4edb776f3ab58d15616b479b4516e927afcca0940904fe69e6c4956c1118eeeec36e71503166c2f6f5529c9eb0927eb6a20a670b99ec30e0056a5b250c8f9b0a14970c97c71f7d2507e24ee28724b8c97ed838339aa038d13dcc7149db5696fb0856309e8cc8be13440e0dee4d56784408cfbc966ff7b070bee365bda04fc525d75efc90fcd7c7300655f212076f07cf50559c7a0fb4fbb7b41d50a6c02bbd2aff482d5cd16b3eb6fbfe2b3c5b4ab46e136334cda06eb87bf2ec88808e2539dc65bbb8b2a7b90734ebcf83e778ad0f7c00bd0703db67bd51adeee3b39365b931521a81740a4bd026a17aaa3f6f679ac1fdc1aafda2e8b15b25999589bafabb297ca43012f78e276ef998633be8d6d30179ea81633e84fe93e22488eac9f4cd0698f0b15bda9564136c9d681e07ec6fc82412d5f6e67c36e538b738625e25c5dcafb3cc7ad7963740e32d3abfad5dc2c581baa33d96b3531c661144fcc1afb5887e440c3363b0af51e3da8f7a2261713f510e57d78cf52e9559ffbc0a4469d07add4b7317bb10d8a6fabc5a4127a96e88b1b73e2e0cd4b056b536178ed7a2aa5d5dc4b39657551b087eb93f186dfd91c8721c6bab9ca6494db4b1334d806291203d8fc4dcc008872f7417542ff12c810303606e91319b92649a9a129d43a93625effeb68b9f236315c24b24c28317af13c405ab9c37fb66f0f3e0a4c6caa8a0162a30859a4386345aeb2bbf608e9426135d0f9407c2d38327738d4c3602870226b27b95a57c17bd8a31520926ecef8b25daff0c338e9bf0ef17ccc838f9560ad2007548233cc8f4acc7eba0a4ae5e47a5a215ca3146714cbf48a6a90edf817feccea6d1ed247b0b2ba366291e03dd01cce7c4b6e51594dd04e9eff70fe23f82c57a64e7cf4c77d235868dd481df5f5fb0a6392bd1e7ee67953cb554ac55d3c668a0bd2393f91f9c658cfd61ab1567c9b40e3c746b949dab34ede740b373f62f83267be7550a69b6535576f63e005ad3acc9511b2163d252aa36fe377d0b293ca0848d122dd0b0c51f83d223ac9e456bcaf270ae3d843d052e8de3969ac9630396981ff6082848a33158d7ab19154ba386001,
0xa510008e023dd2ed5cb9bbcf4e6505bc8e1c209e98d15cea553bdfb1f0273cfcc2a8ef18fbc0937b5967c408188a9e434188c5b0c45faf6e0e51d44c83e611a9f5925265034ea7b63468f5380a2f608943cf31603787681040df392ba5c3b71eac8a1f78b3f4c4cbc951ee6bdbc7593c131ce71b9e6d122d83df2fbe52a5530ed23406347ab50a8a47370f69bdd9e572ea87dba1333e91ea11ab5a318dfa5595e4e32fc839baf6304e08ddbb26cb557f3ee7b0891d17a011475480c058796e3d8acc9633c085a1a57097e28ac17a4d0aaafdcfbe097412ca09200b4dd566b7b17f9652a589ad90bb26616419762e29ab3303638f87a6e1751e67299086225a064818d84ed6a25b6d2df0309c1dd9070a307024ea604397f9a24730254e0ac3de72442d248eda689d935eee96933a23fee57c93ef81d9e1e4fbecc80af2eee672be9d188b44f3def59d3b6faa97d6148bf2cf559416c26d8e8a61beb95c6dc2eb020ab86d665b0486b41b792309e30f68763bff61576a87f0d480b3affe43021797d61ff46bff50319141c3cc51c6600d7a1dec4fa3156fecf244c9f81b7e72f3e5c892c3d00f3fe4fba18d2eaae17a1b08100dd76e752376b0e54aaaac7943efc483043ef17ebf59a17958bd6ee5b2dcf73bbd0f61da9882967cab50146ba2b2b6a72319d9204a8c4d80dbbf93dfe29786b3f907547f7030e6cc082b18904b0e6b2481d0c57b1c18408725c295dc078c3284a9f4173e0dc3e559d74a1d16e442ed7009e627f8adbf86ec20ae2e0f2fe06523299758bb0b7fce87e74880884a281dfece0a5f0898c31a950f296a3774b4856a90b0887cb17a52c53f9d5ead42e1d5253a95765b8c9ab2b55a375aef8df61c698b15cda64731312c651bbac41483c85aba4d59739bba5d77dfbf1258ebcddccd70b7659d1f5b9806542a2b6750d80629bbe789beef45ec7bb56dcbe5a6cbcfd5b14d5cca9a4621fa3e07d01addff80e2af3c9d00f24d65f7a44b332084f72f6a78ca12e3ac7d6731238ee54db94129f74a4de7ec7ff5cfc8e5366ddb5809597b19a1edaf38bfbdf674ba0461bec4c027cd774eefc6a3f9c2bd652ebb899b4b8c8229568e2836512a031e4b12782787922e3055bdcd8d6c7478152c652caaf37b0e77fd062e032f65461b6e95a77f9ba238c93038304c575ba21f21bb493b23226d31ae32538d3ac20150537852d7c5be6fc25984f451e324d07578bf9f6e4847142e33b66d1483a9481834d354d320c1d952201be2dfe70a9b1a839cacbbcfcf3316ff7e29d997e5ae95352d9dc591e4c566b9f4a9121b0a89359f3dbba91ef02e73dc6143904ef6db30fc83d2faefdabb8c78673d76bf16f2c536f619ce2e847afe305eb3e7db871da891f9437defe63b052803017327f4f5de0483e636991af8c8c5ef8f2ecdddc8ce5e33b9ff,
0xa48ec96b86a58c78b7b43a56b6db1843de97fa7e76a578305f4a069e8008ae20c358671b6792f16ed385accf1bcd72fb23aae1c8e03fb14d71fbcb205472c30c54f99ce271f456455ce79a66df128065805f9c5438778ddd4b70973e5856a049724f08a53f62c45a3f2ef76bdb9b2b464c2b6f72a62fcf73913d93cb027e750301c48f4b6add8f25188e0cb25ed5f7aaa08f20f805c35c52de92a87cf91932edd21d3b10545dd1acb87044f5208c78df6704e7348dc8fc65891b769544c0f74da7aa0bcb620869293e85cd3dd5d7e575bdea3bede0cf40de97aeef22af1be062384902ee35d782d7c025e1e1b2198e9d2b2f6294b730dc540c8ef38c20b59a4b79b08a00150cda0e4785a79928d03381eb0e5e723a865231c4ca3fa453478b6dbe3922a646278b52a6f2812619b3b7d5cb1c3a765f64d755e5cf515cbbd2a5ca2a34c78a71891072d73065f2d7365377af58d465ebd374bd17f57f91999791e5b03d23a7f7079682c2827ce3154d09f9308a4273f926661ea1d634686f02f5f468a7ec65786a0b14485baae8aab52796a5de088cfc1e969923e7f944814c86ccff81cdd907ac5a3dbc093b9eead5de0334ba8a664c0185c49c09825822f5d39294a91b003cd8586f4c199b40639a8360ad04c1efdbbca6cfe2fe792a67a0f96c3433290b5e85c114628bdd587e1300aa3bf404f6aefb567a974ae3af7e0df647e87429af2376dad4b7333e3df1634d8a33228e7c73ff7ea3f06047467ec680c0dcd724f76146e60a746cb0d96789266644bfd8058fd9579a683000bcaa02c3a9bb04a98c7078d04bffc2243445f91c054753e42e30b104e5a2c32be2db99d64d4fa5c2ee28dfdef0f3bb31dd563c4f901d25bd3cde37ec0cd3e305f17c50257ca1a198ed7173335f6d8777b656405c94ae9a80133557802e797516690e57af2a6a32368fa656ac38a8a2577c7758a0dfd413230171e6b8dd6b28c18fc879842102a5e7ecf3cfb71842b9ac150cba314a38c9927db6af31db7a82dd8df0b66ecc8ec4ce74f46a0a5dfb7504b801a67af8c1ac78ad3da8fee808669e8b098146e44fbde67a258df889cc7fea220222e350db7fecc90773d334a610e24ce96102ba59de0732ee30016b53c0b77dcca8c25074864e23501101f10aac3e587baa2c7f3fc2b8fa03c102bd7605a1643b281186c3f1215d03e852aaa105b620d4517e8d252df3ecc2d5eb75525bb837d774321b07dbf1eaa67bf8ec2d741431ef9abf30326a4e9db9e86a42a319b00613f7617079d77c7e568da4fea33597a7c3be5a50c1855d82811d7af291e9a4007981df6ac40d01e020f6c629093cdaa290db371688ff0f5ac76511ef2197243ef8fbd2c88a91b0fcf23274c271352d51dfe64a8fe11619339ad5e8748d59e67025c063213562b3fe0fc39d1252bc0ca6cb74210a,
0x6cfef3fe846183d1387abaa66ed12e06ce15de5c4823f08bef683a46702bd5917e3afe26de1498ba0531c17a2898eda26fe4c3dcd43748678f2b4d44fca01f8f1c9ba06958086f1810b3d41f03467acda9c736c458cef36061e1a73e50f115e0d1cd7bc17221029e7f14284b1af562551ced821bb4a4a44f62ff49095d490ef97508f415f82948b3cff364dc784029d7cb29029094a5d19b5585ae48907cd5d6215a4fe34ca2225ef531ad8e2647a291df909371087bb111bc778d8da539f08e83df8b390504b040649a3ddffcb3c80d1d1a2d8de457f7f1c1eeefd32171fb819fd9b6893026390d3fd7ae36a12b214a4a419b1384c0fec9ef99d8bf4e91ea8c25e774d9ea8fe50dec6741501637e8abdfd0efa1b36e9a9b1fae3e0dfa0e6fae27b59930ef1e465766bc19666a9f8e42836c02fec269716df87dd89e35e17fe61de9bdbb55f8735c56c5653385bf8df53f2832a2142e5a2b3de108fc3f5e46debe50a2e201dbadd20fe8b19399350b70672d10f1de2bc37ea78c76c1828171decacca8a5d4d457f08f299ef6c6e01d809b6aa99df94e5715ef256a79abdfcce5a8b176684f3a264612bf03982a85ee072f2a4819622bb7b48eabfb25f78fca]
private def bytes : Array Nat :=
  (dat.flatMap fun w => (List.range 1024).map fun i => (w >>> (8 * i)) &&& 255).toArray
private def norm : Nat × Nat × Nat → Nat × Nat × Nat
  | (c, r, i) => if r < 16777216 then (c * 256 + bytes.getD i 0, r * 256, i + 1) else (c, r, i)
private def dbit (s : Nat × Nat × Nat) (q : Nat) : Bool × Nat × (Nat × Nat × Nat) :=
  let k := (s.2.1 >>> 12) * q
  if s.1 < k then (false, q + ((4096 - q) >>> 4), norm (norm (s.1, k, s.2.2)))
  else (true, q - (q >>> 4), norm (norm (s.1 - k, s.2.1 - k, s.2.2)))
private def lemmas : Array Cl := Id.run do
  let mut s : Nat × Nat × Nat := ((List.range 4).foldl (fun c i => c * 256 + bytes.getD i 0) 0, 4294967296, 4)
  let mut P := Array.replicate 412 2048
  let mut S := Array.replicate 1236 2048
  let mut lp := 0
  let mut ln := 0
  let mut out := #[]
  for _ in [0:8762] do
    let mut p := 0
    let mut n := 0
    for v in [0:412] do
      let (b, q, s1) := dbit s P[v]!
      s := s1
      P := P.set! v q
      if b then
        let j := 3 * v + (if lp.testBit v then 1 else 0) + (if ln.testBit v then 2 else 0)
        let (b2, q2, s2) := dbit s S[j]!
        s := s2
        S := S.set! j q2
        if b2 then p := p ||| (1 <<< v) else n := n ||| (1 <<< v)
    let m := p ||| n
    lp := (lp ^^^ (lp &&& m)) ||| p
    ln := (ln ^^^ (ln &&& m)) ||| n
    out := out.push (p, n)
  return out
-- Unit propagation from the negation of a lemma; returns the conflict clause and the trail.
private def up (db : Array Cl) (occ : Array (Array Nat)) (units : Array Nat) (lp ln : Nat) :
    Option (Nat × Array (Nat × Nat)) := Id.run do
  let mut tv := ln
  let mut fv := lp
  let mut tr : Array (Nat × Nat) := #[]
  let mut q : Array Nat := ((List.range 412).filter fun v => (lp ||| ln).testBit v).toArray
  let mut cur := units
  for _ in [0:100000] do
    for i in cur do
      let (p, n) := db[i]!
      if (p &&& tv) == 0 && (n &&& fv) == 0 then
        let u := (p ||| n) ^^^ ((p ||| n) &&& (tv ||| fv))
        if u == 0 then return some (i, tr)
        if (u &&& (u - 1)) == 0 then
          if (p &&& u) == 0 then fv := fv ||| u else tv := tv ||| u
          tr := tr.push (Nat.log2 u, i)
          q := q.push (Nat.log2 u)
    match q.back? with
    | none => return none
    | some v =>
      q := q.pop
      cur := occ[2 * v + (if tv.testBit v then 1 else 0)]!
  return none
private def addOcc (occ : Array (Array Nat)) (i : Nat) (c : Cl) : Array (Array Nat) := Id.run do
  let mut o := occ
  for v in [0:412] do
    if c.1.testBit v then o := o.modify (2 * v) (·.push i)
    if c.2.testBit v then o := o.modify (2 * v + 1) (·.push i)
  return o
private def isUnit (c : Cl) : Bool := let m := c.1 ||| c.2; m != 0 && (m &&& (m - 1)) == 0
-- Untrusted: rebuild the resolution chains by conflict analysis, as tokens for the checker above.
private def ana (db : Array Cl) (ci : Nat) (tr : Array (Nat × Nat)) : Cl × Array Nat := Id.run do
  let mut acc := db[ci]!
  let mut ts := #[ci + 1]
  for (w, r) in tr.reverse do
    if (acc.1 ||| acc.2).testBit w then
      acc := (OMA.R45.resStep acc db[r]!).getD (0, 0)
      ts := ts.push (r + 1)
  return (acc, ts)
private def trace : Array Cl × Array Nat := Id.run do
  let mut db := (OMA.R45.filterMask 0x100000100010000040000000480040004000000000000000000000000000000000000010001000004000000040004000400040125803401fd01fc017e017e8490800001fc01ff81fd81fc817c017c01b41000002c0030007c002000fc00fc05b0000411ff017f01ff81fe81fc817711b49ff7fffbe05c20901c1201010230158034003a28109f100eb933f700001395fb87a00fffce7f053666f6fffff7ffffffffffffebfffbfffff3ffff7ffffdaff00fff7f7fe7da7f00fffffffdf5fff0000012902000141a4e8ecbe49fbf2e4766be760fad6d8ea5be179effe5dfe6f7feff7feebf17ef37ff2b74166ff8945c4bfffffffff7feffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000fffffffffff000fffffffffff00001020008659618200000808658e7affffffbffbeda400ffdf9bfcff9d4fefffffffffffb4fecf2f62d0945324eac1e025298daa7fffffde77dbd86fffffffffffffffffe2ece025302500042e060252867980ebe8eaefe9e3980ffecfffff9e798010a9402020000008c90808800000dffbcdfffcfaafffffffffffffffffffffffffffffffffffffff6ffffffffffffffffffdfffbffbffe00 baseF ++ seg1).toArray
  let mut occ : Array (Array Nat) := Array.replicate 824 #[]
  let mut units := #[]
  for i in [0:db.size] do
    occ := addOcc occ i db[i]!
    if isUnit db[i]! then units := units.push i
  let mut toks := #[]
  for (lp, ln) in lemmas do
    toks := toks.push (db.size + 1)
    match up db occ units lp ln with
    | none => toks := toks.push 0
    | some (c1, t1) =>
      let (acc, ts) := ana db c1 t1
      toks := (toks ++ ts).push 0
      occ := addOcc occ db.size acc
      if isUnit acc then units := units.push db.size
      db := db.push acc
  return (db, toks)
private def remap (nBase : Nat) (outIdx : Array Nat) (toks : Array Nat) : Array Nat × Array Nat × Nat := Id.run do
  let N := nBase + 20000
  let mut last : Array Nat := Array.replicate N 0
  let mut ph := 0
  let mut k := 0
  for t in toks do
    if ph == 0 then
      ph := 1
      k := k + 1
    else if t == 0 then ph := 0
    else last := last.set! (t - 1) k
  for i in outIdx do last := last.set! i (k + 1)
  let mut slot : Array Nat := Array.replicate N 0
  let mut free : Array Nat := #[]
  for i in [0:nBase] do
    slot := slot.set! i i
    if last[i]! == 0 then free := free.push i
  let mut nxt := nBase
  let mut out : Array Nat := #[]
  let mut refs : Array Nat := #[]
  let mut dst := 0
  ph := 0
  k := 0
  for t in toks do
    if ph == 0 then
      ph := 1
      k := k + 1
      dst := t - 1
      refs := #[]
    else if t != 0 then refs := refs.push (t - 1)
    else
      ph := 0
      for r in refs do
        if last[r]! == k then
          free := free.push slot[r]!
          last := last.set! r 0
      let s := match free.back? with
        | some s => s
        | none => nxt
      if free.size > 0 then free := free.pop else nxt := nxt + 1
      slot := slot.set! dst s
      if last[dst]! == 0 then free := free.push s
      out := out.push (s + 1)
      for r in refs do out := out.push (slot[r]! + 1)
      out := out.push 0
  return (out, slot, nxt)
-- Untrusted: cut the steps into segments, each checked by its own kernel call, with the slot contents between.
private def pack (ts : Array Nat) : List Nat :=
  (List.range ((ts.size + 255) / 256)).map fun i => (List.range 256).foldr (fun j z => (z <<< 13) ||| ts.getD (256 * i + j) 0) 0
private def build (db : Array Cl) (toks : Array Nat) (nS nseg : Nat) : Array (Nat × List Nat × List Cl) := Id.run do
  let total := (toks.toList.filter (· == 0)).length
  let mut arr : Array Cl := Array.replicate nS db[0]!
  for i in [0:4375] do arr := arr.set! i db[i]!
  let mut out := #[]
  let mut cur : Array Nat := #[]
  let mut k := 0
  let mut cnt := 0
  let mut ph := 0
  for t in toks do
    cur := cur.push t
    if ph == 0 then
      ph := 1
      arr := arr.set! (t - 1) db[4375 + k]!
    else if t == 0 then
      ph := 0
      k := k + 1
      cnt := cnt + 1
      if k == (out.size + 1) * total / nseg then
        out := out.push (cnt, pack cur, arr.toList)
        cur := #[]
        cnt := 0
  return out
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def res := eval% (fun t : Array Cl × Array Nat =>
  let m : Std.HashMap Cl Nat := (t.1.extract 0 4375).zipIdx.foldl (fun m x => m.insert x.1 x.2)
    (lemmas.zipIdx.foldl (fun m x => m.insert x.1 (x.2 + 4375)) {})
  let r := remap 4375 (seg2.map fun c => m.getD c 0).toArray t.2
  (build t.1 r.1 r.2.2 4, r.2.2, seg2.map fun c => let s := m.getD c 0; (r.2.1.getD s 0, t.1.getD s (0, 0)))) trace
private def nS : Nat := eval% res.2.1
set_option maxRecDepth 100000 in
private def outSl : List Nat := eval% res.2.2.map (·.1)
set_option maxRecDepth 100000 in
private def outs : List Cl := eval% res.2.2.map (·.2)
private def S0 : Nat := eval% res.1[0]!.1
set_option maxRecDepth 100000 in
private def C0 : List Nat := eval% res.1[0]!.2.1
set_option maxRecDepth 100000 in
private def B0 : List Cl := eval% res.1[0]!.2.2
private def S1 : Nat := eval% res.1[1]!.1
set_option maxRecDepth 100000 in
private def C1 : List Nat := eval% res.1[1]!.2.1
set_option maxRecDepth 100000 in
private def B1 : List Cl := eval% res.1[1]!.2.2
private def S2 : Nat := eval% res.1[2]!.1
set_option maxRecDepth 100000 in
private def C2 : List Nat := eval% res.1[2]!.2.1
set_option maxRecDepth 100000 in
private def B2 : List Cl := eval% res.1[2]!.2.2
private def S3 : Nat := eval% res.1[3]!.1
set_option maxRecDepth 100000 in
private def C3 : List Nat := eval% res.1[3]!.2.1
set_option maxRecDepth 2000000 in
private theorem g0 : OMA.R45.checkSeg 13 13 8191 255 S0 200 0x100000100010000040000000480040004000000000000000000000000000000000000010001000004000000040004000400040125803401fd01fc017e017e8490800001fc01ff81fd81fc817c017c01b41000002c0030007c002000fc00fc05b0000411ff017f01ff81fe81fc817711b49ff7fffbe05c20901c1201010230158034003a28109f100eb933f700001395fb87a00fffce7f053666f6fffff7ffffffffffffebfffbfffff3ffff7ffffdaff00fff7f7fe7da7f00fffffffdf5fff0000012902000141a4e8ecbe49fbf2e4766be760fad6d8ea5be179effe5dfe6f7feff7feebf17ef37ff2b74166ff8945c4bfffffffff7feffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000fffffffffff000fffffffffff00001020008659618200000808658e7affffffbffbeda400ffdf9bfcff9d4fefffffffffffb4fecf2f62d0945324eac1e025298daa7fffffde77dbd86fffffffffffffffffe2ece025302500042e060252867980ebe8eaefe9e3980ffecfffff9e798010a9402020000008c90808800000dffbcdfffcfaafffffffffffffffffffffffffffffffffffffff6ffffffffffffffffffdfffbffbffe00 baseF seg1 B0 (List.range nS) C0 = true := by
  decide +kernel
set_option maxRecDepth 2000000 in
private theorem g1 : OMA.R45.checkSeg 13 13 8191 255 S1 200 0 baseF B0 B1 (List.range nS) C1 = true := by
  decide +kernel
set_option maxRecDepth 2000000 in
private theorem g2 : OMA.R45.checkSeg 13 13 8191 255 S2 200 0 baseF B1 B2 (List.range nS) C2 = true := by
  decide +kernel
set_option maxRecDepth 2000000 in
private theorem g3 : OMA.R45.checkSeg 13 13 8191 255 S3 200 0 baseF B2 outs outSl C3 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
private theorem gs : OMA.R45.subs seg2 outs = true := by decide +kernel
private theorem done : H2 := fun a hF hL =>
  OMA.R45.subs_ok _ _ gs (OMA.R45.seg_sound _ _ _ _ _ _ _ _ _ _ _ _ g3 a hF (OMA.R45.seg_sound _ _ _ _ _ _ _ _ _ _ _ _ g2 a hF
    (OMA.R45.seg_sound _ _ _ _ _ _ _ _ _ _ _ _ g1 a hF (OMA.R45.seg_sound _ _ _ _ _ _ _ _ _ _ _ _ g0 a hF hL))))
end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H4_R1_H1_R1

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H4_R1_H1_R1.H2 := OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H4_R1_H1_R1.done


