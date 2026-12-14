import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1

namespace OMA.RamseyCubeBlocks

private def sat (a : Nat → Bool) (p n : Nat) : Prop :=
  ∃ v, (p.testBit v = true ∧ a v = true) ∨ (n.testBit v = true ∧ a v = false)
private def validCl (a : Nat → Bool) (c : Nat × Nat) : Prop :=
  (c.1 &&& c.2 = 0) ∧ sat a c.1 c.2
private lemma land_comm_local (x y : Nat) : x &&& y = y &&& x := by
  apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_and, Nat.testBit_and, Bool.and_comm]
private lemma lor_comm_local (x y : Nat) : x ||| y = y ||| x := by
  apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_or, Nat.testBit_or, Bool.or_comm]
private lemma testBit_eq_false_of_land_zero {x y : Nat} (h : x &&& y = 0) {v : Nat}
    (hx : x.testBit v = true) : y.testBit v = false := by
  have h0 : (x &&& y).testBit v = false := by rw [h]; simp
  rw [Nat.testBit_and, hx, Bool.true_and] at h0; exact h0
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
      have hpred : d - 1 = 2 * k := by omega
      have heq : d &&& (d - 1) = 2 * k := by
        apply Nat.eq_of_testBit_eq; intro i
        cases i with
        | zero => rw [Nat.testBit_and, hpred]; simp [Nat.testBit_zero]
        | succ j =>
          rw [Nat.testBit_and, hpred, hdk, Nat.testBit_succ, Nat.testBit_succ]
          have h1' : (2 * k + 1) / 2 = k := by omega
          have h2' : (2 * k) / 2 = k := by omega
          rw [h1', h2', Bool.and_self]
      rw [hland] at heq; omega
    let k := d / 2
    have hdk : d = 2 * k := by omega
    have hknz : k ≠ 0 := by omega
    have hkland : k &&& (k - 1) = 0 := by
      apply Nat.eq_of_testBit_eq; intro i
      have hi : (d &&& (d - 1)).testBit (i + 1) = false := by rw [hland]; simp
      rw [Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ] at hi
      have hd1 : d / 2 = k := by omega
      have hd2 : (d - 1) / 2 = k - 1 := by omega
      rw [hd1, hd2] at hi; rw [Nat.testBit_and, Nat.zero_testBit]; exact hi
    obtain ⟨v, hv⟩ := ih k (by omega) hknz hkland
    refine ⟨v + 1, ?_⟩; rw [hdk, hv, pow_succ']
private def resStep : Nat × Nat → Nat × Nat → Option (Nat × Nat)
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
def replay (bits mask perChunkM1 : Nat) (tree : BTree (Nat × Nat))
    (stream : BitStream) (steps chainFuel : Nat) : Option (BTree (Nat × Nat)) :=
  match steps with
  | 0 => some tree
  | n + 1 => do
      let (dest + 1, stream) ← stream.next bits mask perChunkM1 | none
      let (first + 1, stream) ← stream.next bits mask perChunkM1 | none
      let (clause, stream) ← runChain bits mask perChunkM1 tree stream (tree.get first) chainFuel
      replay bits mask perChunkM1 (tree.set dest clause) stream n chainFuel

theorem replay_sound {a : Nat → Bool} {bits mask perChunkM1 : Nat} :
    ∀ steps tree stream fuel result, tree.All (validCl a) →
      replay bits mask perChunkM1 tree stream steps fuel = some result → result.All (validCl a)
  | 0, _, _, _, _, hin, h => by
      simp only [replay, Option.some.injEq] at h
      exact h ▸ hin
  | n + 1, tree, stream, fuel, result, hin, h => by
      cases hd : stream.next bits mask perChunkM1 with
      | none => simp [replay, hd] at h
      | some d =>
        rcases d with ⟨dest, stream₁⟩
        cases dest with
        | zero => simp [replay, hd] at h
        | succ dest =>
          cases hf : stream₁.next bits mask perChunkM1 with
          | none => simp [replay, hd, hf] at h
          | some f =>
            rcases f with ⟨first, stream₂⟩
            cases first with
            | zero => simp [replay, hd, hf] at h
            | succ first =>
              cases hc : runChain bits mask perChunkM1 tree stream₂ (tree.get first) fuel with
              | none => simp [replay, hd, hf, hc] at h
              | some x =>
                rcases x with ⟨clause, stream₃⟩
                have hcl := runChain_sound hin fuel stream₂ (tree.get first) clause stream₃
                  (tree.get_all hin first) hc
                exact replay_sound n _ _ fuel result (tree.set_all hin dest clause hcl)
                  (by simpa [replay, hd, hf, hc] using h)

def blockCheck (depth bits mask perChunkM1 steps fuel baseMask importMask : Nat)
    (F units known : List (Nat × Nat)) (exports : List (Nat × (Nat × Nat))) (chunks : List Nat) : Bool :=
  match loadTree depth (filterMask baseMask F ++ (units ++ filterMask importMask known)) with
  | none => false
  | some tree =>
    match replay bits mask perChunkM1 tree (.mk 0 0 chunks) steps fuel with
    | none => false
    | some result => exports.all fun e => decide (result.get e.1 = e.2)

theorem block_sound {a : Nat → Bool} {depth bits mask perChunkM1 steps fuel baseMask importMask : Nat}
    {F units known : List (Nat × Nat)} {exports : List (Nat × (Nat × Nat))} {chunks : List Nat}
    (hF : ∀ cl ∈ F, validCl a cl) (hU : ∀ cl ∈ units, validCl a cl) (hK : ∀ cl ∈ known, validCl a cl)
    (h : blockCheck depth bits mask perChunkM1 steps fuel baseMask importMask F units known exports chunks = true) :
    ∀ cl ∈ exports.map Prod.snd, validCl a cl := by
  have hstart : ∀ cl ∈ filterMask baseMask F ++ (units ++ filterMask importMask known), validCl a cl := by
    intro cl hc
    simp only [List.mem_append] at hc
    rcases hc with hf | hu | hk
    · exact hF cl (mem_filterMask hf)
    · exact hU cl hu
    · exact hK cl (mem_filterMask hk)
  cases hl : loadTree depth (filterMask baseMask F ++ (units ++ filterMask importMask known)) with
  | none => simp only [blockCheck, hl, Bool.false_eq_true] at h
  | some tree =>
    cases hr : replay bits mask perChunkM1 tree (.mk 0 0 chunks) steps fuel with
    | none => simp only [blockCheck, hl, hr, Bool.false_eq_true] at h
    | some result =>
      have hall := replay_sound steps tree (.mk 0 0 chunks) fuel result (loadTree_all hstart hl) hr
      have hout : exports.all (fun e => decide (result.get e.1 = e.2)) = true := by
        simpa only [blockCheck, hl, hr] using h
      intro cl hc
      obtain ⟨⟨slot, pair⟩, hmem, rfl⟩ := List.mem_map.mp hc
      have heq : result.get slot = pair := of_decide_eq_true (List.all_eq_true.mp hout _ hmem)
      rw [← heq]
      exact result.get_all hall slot

theorem append_valid {a : Nat → Bool} {A B : List (Nat × Nat)}
    (hA : ∀ cl ∈ A, validCl a cl) (hB : ∀ cl ∈ B, validCl a cl) :
    ∀ cl ∈ A ++ B, validCl a cl := by
  intro cl h
  exact (List.mem_append.mp h).elim (hA cl) (hB cl)
private def decodeClause : Nat → Nat → Nat → Nat × Nat
  | 0, _, _ => (0, 0)
  | fuel + 1, bits, signs =>
      if bits == 0 then (0, 0)
      else if bits % 2 == 0 then
        let (p, n) := decodeClause fuel (bits / 2) signs
        (2 * p, 2 * n)
      else
        let (p, n) := decodeClause fuel (bits / 2) (signs / 2)
        if signs % 2 == 0 then (2 * p + 1, 2 * n) else (2 * p, 2 * n + 1)
private def tokenTable : Nat := 0xa662957da1b82800a38e900ea0cd2800a461904da1542800a2dc8009a0802800a4f89091a17f2800a33d801fa0a72800a3d6902fa1162800a2495000a0592800a53793b3a1972800a36981aba0ba2800a40f9041a12c2800a2968003a06f2800a4c9905ba1692800a2ff8010a0962800a3b29020a0e52800a1de5000a0302800a5999472a1aa2800a37e85baa0c32800a4259047a13f2800a2ce8005a0782800a4e29063a1742800a322801ca09f2800a3c39026a0ff2800a1fd5000a03f2800a5029390a18a2800a35b8032a0af2800a3f39039a11f2800a2677007a0672800a4799053a1602800a2f2800ba08a2800a39f9016a0d82800a1c65000a0172800a5bc94e8a1b22800a3899006a0c92800a42c904aa14f2800a2d58008a07c2800a4f09073a1792800a32b801ea0a32800a3ca9028a10d2800a20e5000a04e2800a50e939ba1922800a3638043a0b42800a402903ea1242800a2848001a06b2800a4999057a1652800a2f7800ca08f2800a3a7901ba0df2800a1d75000a02a2800a56293b5a19d2800a36d8393a0be2800a41f9044a1352800a2c68004a0742800a4da905ea16f2800a31b8019a09a2800a3bb9023a0f72800a1e95000a0372800a4fe9305a1852800a34f8021a0ab2800a3e69036a11a2800a25a7007a0612800a46c9050a1582800a2e6800aa0862800a3959013a0d32800a1bd500095c82800a62c94f5a1b62800a38b900da0cb2800a44c904ca1522800a2d88009a07e2800a4f29081a17c2800a32f801fa0a52800a3ce902ba1112800a2175000a0552800a51d939da1952800a36581aba0b62800a4079040a1292800a2898003a06d2800a4c19058a1672800a2fb8010a0932800a3ad901da0e22800a1da5000a02d2800a56493b7a1a32800a37385baa0c12800a4229046a13a2800a2cc8005a0762800a4e09060a1712800a31e801ca09c2800a3bf9024a0fc2800a1ee5000a03b2800a500934ba1882800a3598032a0ad2800a3f19038a11c2800a25c7007a0642800a4759052a15d2800a2f0800ba0882800a39c9015a0d52800a1c35000a0122800a5b494cda1ad2800a3829002a0c62800a4299048a1412800a2d28008a07a2800a4ec9065a1772800a324801ea0a12800a3c69027a1052800a2075000a0492800a50a9391a18e2800a35d8043a0b12800a3f9903ca1212800a27a8001a0692800a48c9054a1632800a2f5800ca08d2800a3a1901aa0dd2800a1d05000a0252800a55e93b4a19b2800a36b8393a0bc2800a4119042a12f2800a29d8004a0712800a4cc905ca16c2800a3198019a0982800a3b89022a0ed2800a1e35000a0332800a4fa925ea1832800a3418021a0a92800a3db9035a1182800a2587007a05d2800a465904fa1562800a2e4800aa0842800a3929011a0cf2800a1bb500095b62800a64f957da1b72800a38d900ea0cc2800a45f904da1532800a2d98009a07f2800a4f69091a17d2800a33b801fa0a62800a3d1902fa1132800a2275000a0562800a53093b3a1962800a36881aba0b92800a40d9041a12b2800a2928003a06e2800a4c3905ba1682800a2fd8010a0942800a3b19020a0e42800a1dd5000a02e2800a5909472a1a42800a37885baa0c22800a4239047a13c2800a2cd8005a0772800a4e19063a1732800a320801ca09e2800a3c09026a0fd2800a1f65000a03d2800a5019390a1892800a35a8032a0ae2800a3f29039a11e2800a25d7007a0662800a4769053a15e2800a2f1800ba0892800a39e9016a0d62800a1c55000a0142800a5b594e8a1b12800a3889006a0c72800a42a904aa1452800a2d38008a07b2800a4ed9073a1782800a325801ea0a22800a3c89028a10a2800a20c5000a04b2800a50c939ba18f2800a35e8043a0b32800a400903ea1232800a2838001a06a2800a4929057a1642800a2f6800ca08e2800a3a6901ba0de2800a1d25000a0292800a55f93b5a19c2800a36c8393a0bd2800a4199044a1332800a29f8004a0722800a4cf905ea16e2800a31a8019a0992800a3ba9023a0ef2800a1e45000a0342800a4fb9305a1842800a3448021a0aa2800a3e59036a1192800a2597007a05f2800a4699050a1572800a2e5800aa0852800a3949013a0d22800a1bc500095c82800a5cc94f5a1b32800a38a900da0ca2800a43f904ca1512800a2d78009a07d2800a4f19081a17b2800a32d801fa0a42800a3cc902ba10f2800a2125000a0512800a50f939da1942800a36481aba0b52800a4059040a1262800a2868003a06c2800a4ab9058a1662800a2f88010a0922800a3ac901da0e02800a1d85000a02c2800a56393b7a1a02800a37185baa0c02800a4219046a1382800a2c98005a0752800a4dd9060a1702800a31c801ca09b2800a3be9024a0fa2800a1ea5000a03a2800a4ff934ba1872800a3518032a0ac2800a3ee9038a11b2800a25b7007a0622800a4719052a1592800a2e8800ba0872800a3969015a0d42800a1c25000a00f2800a5b394cda1ac2800a3819002a0c42800a4269048a1402800a2d18008a0792800a4e49065a1752800a323801ea0a02800a3c49027a1022800a2025000a0452800a5099391a18d2800a35c8043a0b02800a3f8903ca1202800a26a8001a0682800a47c9054a1622800a2f4800ca08b2800a3a0901aa0d92800a1cd5000a0182800a55093b4a19a2800a36a8393a0bb2800a4109042a12d2800a2978004a0702800a4cb905ca16a2800a3108019a0972800a3b69022a0eb2800a1e25000a0312800a4f9925ea1812800a3408021a0a82800a3d99035a1172800a24a7007a05a2800a464904fa1552800a2e3800aa0822800a38f9011a0ce2800a1ba500095b62800
private def decodeToken (packed : Nat) : Nat × Nat :=
  let entry := (tokenTable >>> ((packed &&& 1023) * 16)) &&& 65535
  let token := entry &&& 4095
  let rest := packed >>> (entry >>> 12)
  if token == 2048 then (rest &&& 2047, rest >>> 11) else (token, rest)

private def decodeChunk (width : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, raw =>
      let (token, rest) := decodeToken raw
      token ||| (decodeChunk width n rest <<< width)

private def stream0_0 : List Nat := [
0x66238c1b21620b16289392708d4425c282a5f975a0b4d9294a415c235a4c6dbb61da779d9e9f4bb4326dc3851c30be70e0b81d9f65c519044efd41b1e810bf444128d911451b8c58e3064029b72e7e4b471c8dc46a1f72b57ea09d917022e19c089cf1fa113882ce8863ce3d01e711888b8eb44ad1a3231c320152e165a9b1e94976915644b49798e8ac388896db83d038617d86106bb733771c382e0767d99e579b85b31d668cdf18e2b3000fa9ce5e44169b2d32fcbd2e20e1b11585d18ab245c738f786d9f31181688d1423b045e2e2331c25ac93080c9e8bc9d7b5df2bc8a65de4f924d5197caf22f65d91704f2bc8c814a93c89c395e89c6b70e087182e0765178fd01342308d8dc8ddc14d80bc2c61aec4b54bcd82dfaaed798dd46ec3a2b0e22db86ee1f339c7c86f837a1432a9ec0b7063427a03e40b9765e6d36172ecbad2d0b9765c2c16,
0x32a8aa8d05313a638d37f80a6cb55ea1dbd1520c166db0eff87fe7a3e5bfb06c75a16dc8832bbfc257172ecbd2eff89d44b95d260dc84afdc6607268a91ad307fe091a08dc095ff02e5c656951c08dcc72351a3ad65714d96abd43b7a28948305bf60398e6574e7397fa7a3e58d90b1cc0aefec7f428b2d36c4e95143f6054bf2ecb89639849824b2757fa0a6cb5cb8731520c166dd94afe8f963642c411cc0aefece4dfe08f8671f4132052895c54bcd997e5f938348daf35a7527c3fa02549c27851455810c5a8e0a113a10c15986c03c4a50aac7f808840b28a6fec152fcbb2ecfce4c8d7f40b9765e970e44b1cc24027549804afdc15f932353e89e45657157a65de54702b8a25094840b28d11580fdc172ecbd2ec3f0e23ed69ca340eb9d4840b2b30053f444b49834afd816d723ed620b2d52e94a4b8436ddb0ed3b3d3e9768642e0f65c589d1b8fd4,
0x57b477f6876f70e23ed69c93111a07593e09917ca631311e4a3306aab3c9105a6d4bad32ea19e94976915644b49798e8f384b3de30130c20da2ddcaedcc7645e71c7cc285710d987f4dc6f866809b802e045e0997a5f97996bda3d0edee1c47dad3926223412607593e065dd6f91a22631310c9f9354a32caa66aacfc4df02a5dd9f667945e230331c25280328c8093995953ad4c904c5299cca2be4688cd01900b97a84ac6f85e454b85a6cb47ad22edbb243dbe92949768ed8769de767c8f28ab2ef195ce8bcf63e79e62ee0c70804ef3be81799060b5c2498640b6bb2c2e14af09d0917d23d23cb7d43d306c85bf60391cc0aea2c55c4e82af50ede61d575160cad2a381fb029b2d32f4bf2f5e8a2520c1764fd895c397f87a3e58d90b1cc0aefece4c8d55d47027494e9c7d04c814a04e826551514d57172ecbd2e1cd784b7fa0e62257ee0afc991a9f4,
0xed3bcedb70dbc45e3a21d18e9451c4e87ad22edbb243dbe929497687c8a9c07f28ab250d9a0dc0466db82fd19a12f0bc35cfce673cf34744c638ec99e69cbd03bc210719f0778a32e119157a876f70e239cf36b4e7394681d68981f25f282a621930454118466e9ad2898152fecb8b32c4e8dcb0f1d988a28d449c212f3c132e165a2858087cceb638f697389682d36046d13de3700536a5c2cfa50ddb0ed3bcedb70dbc45e251e9497684b4bc93b83a3e8d3bcb3b2678bcd1c0e83d12e2937307448232246e23811a944d1220b52efa50ddb0ed3bcedb70dbc45e3a21d18e9451cf5a45db76487b4a525da1f22c8cb0c20b98ec94ef279cce4671c4e62e65af68eabb2a0656951c1e489c51c623726511cf1fa15ed1e876f70e23ed69ca340eb44c14b7c8d11a54c43303e5aa5468a80c2519105a6cb4cbf2e20d9291ef31c7cc285710d98374ca6f8,
0x134ae0a76a275062eccd5414dabd43b798725a5e5d12f488a4fa89a94b1960ae012d2e110b1b3322e5ebd43b7a687d80ab771996b55bb5434334e67126629fc5499148987e1c4791c330cc55ea1dbcc3996724c065c1fa02d999a0c59365c8b355c04c8abd43b7987266296aa28a14c05084d5fd8a455ea1dbcc3df28286738aac14895cb5504cb859bb95ea1dbcc3a92e20a128415a17d4d4a58cd06a6136a6d9ad546650504dc2a0298199110ac2b5519a029b72e165aa5cf5a45db76487b7d25292ed1db0ed3bcecf90e887463a53c97b8ab2326dc36f14745e23308e2248946bccb6d801e5b58fb445709bdcd1d41710dc066853a897147d8508af68f43b7b8711de900a95a117514273238668c8868882d268b8abcd2aaea4c7a608534d22681697a40a977d097863982262bda3aaeca8195a547033404e2ccb44b164e44c096a6d4b859db,
0x600223a5e5db708af33cac8c999025e18413c6eb46e2380a562ce784e6640a6cb5cbb2f4bd7a876f30e4adb8ac6570956bade998ba6908d1a53f9758a6d4bf2ecb92b6ebd43b7987bade98d2f0e23d538bbf62b94d5396e5fddad280508274eb09e2e2a5f9765da5af50ede61d57825fb034451c281309236ebbac536af50ede61f8711c95b754852fd84e64752a62e2a5c7d9a3bd30534d263234a7f319152f36e5ebd43b798725a47a525da123e5db6bccb2326aa08278d3b513ea316a904d49908dc6640b9746432c0a52945d6a9014d96895b75ea1dbcc3aafc388f1544bd21a5d1d709daa1acc87ec272dcc1323aa4033c14690a597175a950f13c4536e5d97a25a5af50ede61de904adb55ef91a2552a387a60f384be2cb8bac052356952a2ab1990b8b32043ec055e99a3896a6d4b92d23d292ed091f2e2980108af33cac8c999,
0x6a83533ad0a4442d0ac2a1410a025a9b05841af3e91560d502846abeab6610d884c2e453629b52f669e949768b092d2247cb84579976f28ab23212d99e6717a7598ea0b20157b793e546166896a6d14489160022308ac29341f64d0af5ed2f2eecb6b2527a402a6c9729aa900fa8fc80b82b66d3826e57e646b8a693710b1cc8a6c16584969123e5b772bcfa8ab76a86d364dcaf66a7282854c3f264ac716406c9b226158d7d25379c80aad0a6c55e26da6966cae221685615b36cc55e1a220aa3015c53665f970b2c24b4891f2dbb95e5c41425082b42faa44a84a5882aa813926e012fa46a613766a0810506cbea0542b0ac6abf1f4820b2d4da974a3d293e97688cac24b4891f2e29800bccbb2d84e85db763dbb61da779d9f23cac8c9991ecb8b32d138be184189d130cc8152e25b33a8cd3178b896a6d4bc5123d292ed091,
0x4cbf2f4bcd96894533211b93ad7a876f30ecc0e1c47675378e39e6d69ce7275a4c2f91a220b54a6213702301f26130594bf2a8d0460265f97236bd43b79878cc055a5b3540136230f354d6a04e76c88c04cbf2f4ba372753b22351091e224e2c31469b14d9691b96db0011c144b38a5b0ce784e6640b9765e97af50ede61f8711da56647a2ac44e5b9ee76b15f1dc9a660ec846dca9f45620a6cd2d7a876f30e4adbf2d573c69cac44e5b9ee6090cd4702b8d3c9b32054bf2ecba3412613aab1043ecd1de989a422a2690536a5c2cc3923b87a34ef2cec944bd2199cf02a3ec2f066d1a725403afad105a979b2d72ecbbeb48f494a4bb4465615e65d96c2742edbb243dbb61da779d9f222aca11246db60079688b3205c01cc735e49a0af66ac80411cc632abae11470a2cab76b82a7304bd32691a5348868534d9729aab11fdba4a12842b3275694426850,
0xa4bb476c3b4ef3b3e479455909d1195b5d9615e6052a1fb85c0ecb8b32a37331b644bc308361b321e78c046ee3f511807ccc24a149c6166e731d93dc2f469d44db220b52ecbf2e2747d052a1e91e929497688cac2bccbb2d8bb6ec90f6ed8769de767c8f28ab232f70731c8af66f2646db2208e63adf45fe89f44e5154c46392008f09d4dc9e62db3004943399b009905285562a93a9f70b975f4d80d63600a6cb55eb310c20b654a551a4e6265f97235352942a91559d4a73054b9d9134172a620536a5edb55dcc9f43b253bad12d4da97e5f93af691e9798a4bb4f28a24770f47e1a75b6c00f2cec8998667417e405c16f59ab0db368c5169c24d06e04dc69a5b220b2d32f4bd7a876f09d1f414a87a47a4a525da232b0af32ecb62edbb243dbb61da779d9f2007f28a61fadc3082ac466022acc8f444606db010156ee3f50f989cc2927b93e9ee,
0xc3835254239814da21256d9e239846e2380a53823164e3c45365ae5ebd43b798788495b7158cae11ac8cdd6fec095fb039814da9da8a0118b4d55208c896a6d4baf67a525da42248c51260009d34b115e67ebcbf2b23212d990a41d342e0767d97151308b8b6429152f360b023763a8147bd9f627412d4da9765f48f4a4bb4c4579915e44891f2d99906684b07300111846c8290e63949a3c62bd9a3ec590259710d98ab6a2febd2135054d90a44b536a5d97af50eded23d292ed3115e6457912247cb666419a12c1cc00b261daa8965c43662ada8bfb44bd20a589ac52cb00a45360b52eb5e515643d9231ccb49d10ed9e94929f41dba317689de76e94f73de2c7ca033df1d70bcc7c23a2b0e22f8812db707d43e8083466de28f68b8318b45e4f7708627643e63012e737576b8837c7b84165a65e6d4b9eb48bb6ec90f6fa4a,
0x3518a4398e6cd7a402a4cb620f01daa1a944ce4790a9874df9b2753b244cb82b668ae88cb9e31f648364a5cc9b2964d5710fed5899132fcbcd87d92092d2f2dbb92eaf50ede5261d5c0f484b4520aae20336b27338a010994d629152eb4169b32fcbfb97b8ab22465a47a525da42388922bccb6d801e5fe91113a05310f99cc788b83d9716795f56c51a2fd0b5971181a58a134e1f20b56e5131bc9f3498522e5d4d8a60294226054bb2e93449c36a7c810b83f513a2617d105a6cb4cbf2e4adb7344315655ea1dbc78ad81c51a2fd0b59708b889052db4bed865a872dc8f295c61ed3ae4055301e22452228065b0c5cbd2ecb96a3ca5712a8da9be055e694a104dc45232a14503c9d369afa29b32eb55e256db9bcd10d91e21cc722bd9a93455da5c654589c84a4dc4760e609cc084b1426a03c44cbf2e3988b258ab7f6a11cc0b97,
0x16e5d69979b300011b6dcdccc42909e11708d640214750dda7d39c2589cc08b344e6206c9dd14d9ab639c1e0343273b85360b72ecbd7a876f591468bd86d63ecb50e5b95c46f6c39426c04d5131668a6c4adb7379765459cf2213c5778780271b229b2d582e0c17cc896a970b4dabd43b7829607ca2ac891969295b6c00f2d119733290b771b3914d924cb0e8e066074a9381e51a9a8b0218b5de15a2ec51b2909c96488398e52684c896a6ca56414c57912d2f2d99485bb8d9c8a58012e446db705812057bb241177592232d2a2ec9b2440e872ef229172f36a5ddd766c435bb540226a918e951909140e5dc29b72e1665ebc40d91468bb58fb5c46f6509b0135770731cbc6ee152f5ea1dbcc3b2c119052c01605e945364c244095770f2ab877096a6d4ba9457912d2f2d991f63771b38c00446dbaf59193170e
]
private def stream0_1 : List Nat := [
0x4d21a8029105a6dcbad52ecb92b6dcdfa8a6001e2ce50cea12084bbd9f680428ea14d56d3ea3112104b80a455ea1dbcc3ef27c8731ca8c2c9152ebb412d9907483c1d07a0d3983770a28905240f336e2451cae39c5b85365aa5c945053ccb0240fbbc97bb232d252b6d80088cbb5cee1707b3e2cf364b99e3046cd4885b8794aa2d37639c6864eb70969de4f9a4d69152f459cf2217158b49c138794aa3c625aa5d970b4db97f145c04b4bcb8a600732c0902bdd92933290b771b3914c4f648229106e479b723509cc085de258a1bb1a70a345cb544c6f27cd27648a970b4d9c5b7386918deeec7d9476e169516bed9225a9b12d28a6006bbcb972236d853ccb0240fb97bb23252af59343b79cc6c82366bb89961d69bb1ce0f01a1939dc20b4db9728d17e85ad819f21b91e4b553429b005c15694ee2d22,
0x73240b002ddeef25eec949dd10b1628d9becf8ae2bc69386737290877096a6c168a24c00b2a2fcbcb77442c58a2ddcb6ec93659cb4c52b63d65867db723cef689039413acd11c0383273fb1330990015691333c5c820ee0ddc2a5e6ccbad05b978a24c00b6eddeef2b21ecf4a4bb43c5d15879c18896a1b021cc553da58a17061a70d407a0a86416847d3c44b5360b52fcbaf714498007a525da0536ddbbdde5643d99692f33cbfd1e2eef65c5f339a215f5bb8f68a56c519e83a16b1f6e0c5c4607bdcf67503b2338f907306e4b5272138133c45c889d029152f365ae5d97fd592bb48a24c00b6fcac9dde6884293c5ec28b0212c509a8241a0d9901cc722bf27d691a78896a970b4db97fd59314498016d9e2ce50cea1bd9f680428d6cfece4d3205283c453665d6a21fd59314498016dd9052f6145810c5a58a1,
0x9d7a548a072dca261651a23d6a002962a9053665d69810bbc4b2433eaa60471c7f6264133002aa40536e5c2cb440c5146d63ed709bda42728366833a64524eb0db91e512029882d3d8f9c18e1009cd9364416a5fca2acbbc3da933290b771b3914d073d8f9c18e1009d181763645c1ecf8a8c448837298814db97b28a5b11a1b5b51402542d1f5a93c0e47946a230054bb2fdaa6a918e949708c8eb44e185f3870d912d4da9725a5e5c51e3ccb0240b002ddeef2b23252a2ddd66c42c58a26cfb3e2b8af1a4e19cdca421dc25a9b72f14498016545f979766c42c58a36db99b11566b733649b2ce5a4e588048a49d50c57d6a4f1b94601b22a5d278938e952782e5d97a5ebc1c8f29549d7a54605a6cf80148d4e823004420595334600a97e5d97697b54d42548c24b275eb44ccf1690c8314f0766896a6d4b9e2c099695164bcb8a,
0xfb3434822723ec105bf473c3986f67ddf680c496686d29327c8fed257ed1a0b64c409396e7b947624b054bf2ecba4c12593ae8625ae5d97a5ec9d23d2f33c8f1525da7a225c436e8aef0f6ddc602339dc6cad84604ca3719813a9081270fe86e5dc2a5f9765da509526092c9d446025aa5c2c7a525da7a3e514c0467096e6f3593a4bcc887f4bd9d931c730decfb3d6746b67713223066022aee134aac426023c0397709975a9b72e16b77ba2ac87b2464c003c481607997773831604258a13501a712162f433a6723767467b28dc18d63d01b40ac78896a6d4b9e314498016ddbbdcbdf787bd252f2ddc08f2298814fd9f152209086e5dc25a9b52fcbb2f6db9a29801c882240d959229dd9b1072c6b55900950aa609d15aa912781cb723ca55275e95570b28d11334ee14b053132fcbd2ea6c234a509d055c0a6d4bf2ecbb59009daa6a918,
0x422b73dca4d0451578455b22e3588a261a3300eb2a008a2697436e49b88a461a2dba9152e165ae5d97b27c8f478a92ed3d112f497996e5ee2bbc3df99ddd4cf7209b22307061b6b845b339ac988265018ffc8b3b84b54bf2ecbcdbc8f5e8896e6f35935ed25e67ebdcbdc51d931c988671b6c041f608a9cb73dc8c812708f09d46522a2da6b24f0545595692267d4c6b58daa4ec14c8524421a168016f522e5d97a5e6d8eaf7a3c1a37393f948a91ad63d891aa344c629413e982f5264daa4ec14c8524421a168016915055e6a4636168a629b5aa4292210c08680b6d5105abcd482da05b16f37b181b6a896b97a5d978a36c7d9e4c04b26bda18ca298731cc6b58f6293815d4513a8d6cf85b11bc1b0b13e9f29310e9b4cb97d234d1a902c88b6aac004512d68632c51b63ecaf0a6b61aef91a226e1156553314c5c1a3719803e40559882989a5,
0xac41326498d1193132b4694c1568ac411cc0e796655209682cc043d6338fb3986f695c14cbc1fca265d6a21fd7a2f64c60f124136c516cc258a13500f1054bcd82ccbad443faa0f833b239b3d859792c50fca7e068d9ca98a6e394ae25207883c4134a4dcd0d530265f1c6e6cc258a161626304169b2d72ecbd2fe47a3c549769e8897a4bccfd5bbdd15de1ec93b9439ee41364460e0c82d6ce6380638454c423711a93aa125ca441dc265e970e49709384c4096b979f4fa15088a2a5d979b2d72e16af691e9799e478a92ed3d112e21fd5bbdc43bb917b8ab224ee82f0b9052c50f7b50f5222b4bf2ad88a8ce7343010f6856c73991cb86d06b31237b49efb7783f6ef4feca79addc222a373dca4d08a823ee30b31df28abc4c91516c8b8d6454130b1fa845417a3a1a72dca3c11498e5b1f704512d59310c53771808ceea499117a9,
0xd0d148dcbb854bcd96b970b1e36ef710e03f92f715643d9232d23d292ed1799e8897108f11dc2e0767d99e5c55760b727b905c186dc16b84f3399ad72b3b315b3267a0c37219f6a1eb3ead989ccb684948b50485c82c221606d8b9ad4163894e622a5d1b88c4cc5b948866220b38b72ad9933d06468a9f200d6e5a29a193d2e5138bfa9951b8f1e63728a9765e6dcb859c5b28a1e2443faf4543f956cc9a2a2dcc2d2dded4372e38e95c103e7962946958a60baac83031ec1121cb8d1473239a05b82c34755582c804b4c044ae3387b044868a2c5054b85968ec87b4b959c89a2f728a9765f9750fd18ab2f3399953b26392b8ae0195332906f27ce922405900369fc4fc2e2079235ac3ab49331c26732da05b16ac41629b98b705b825a0b4d909884458d599cc45b40b59b5a00bd97645c042d0ac2abb15d8265ca15621a716402d0d1e0dcab80432aeaac4,
0xc340d50e2820881d48968cb4b316068b3c6ddeef28ab2f478b8858bc25ec28f066dc8384896a97e5d97cc581f2323c7d1e2f4a8b2515cc9036ef73b917bb2ef0f7d48b81d9f67c59e5c578d270dc8f29084aa33b1c6d9c116cc9a2a9e2371569226384b382f97e54d0ad0d2709105a6cb5e8b0240c57533dc826c88c1c186dc16b6731c131c454265310ce117a9172ecbd2e8dc46a4ea84a4e08a8265e6c16b26bd10fa315ccb0240d9706b664d157734a94f522dcc2d2c50f7b72e38e51bd9f67ac5d68d2b14c09a06d05907522af0f126b1a260a89dca26e4794480f104ca8ca998b7054bb2fcb85abc1cc729389ac579d4a7c15136923bd31c7abbc0e5093f52265e6cb4ee696bcc9a2b10c57336494e1696287bdea48a8ce6022eb46958a604d03682c8129152eb564d7995195330e499ec527135b394a06dcd23f864e2522,
0xa4d886b128ae65cc78061c32608d2553e17c8d110564e0caa340e4794cd2a954ba7c4912a3c52800a5706ce736a045a448abda1a8e1b964e0a974fa2810688c98157b15255d38ac54bf2ecba2a6aa4e01b9d4688d245a811ac381072dc8b734335454bad4db9765ec9af442d62515ccf95934ba1a72dcf730481294015e7558a22ab9c1785a58a12882d408dc54ae0adc817f5df77361a3666abf25ca902091579a984d972186825a69030130ddcc54bca69fcc156a0265f979d6bd43b7ba5655d351a0d334a941b1e1fd311e475cc55e51c29313e034ac504b442d0ac2a1515f06a9aa29b2d442a89a3149e03837348305ab405cbb2e165a6c4359818ae2ecd544d14061e022d9e2f1f721d14cd217d4a871c5452287054b9f20791152a840050e0b97af54a22fca0993e12b04f451c28b06888a4177204a563e5152fcbb2edc8f209fc73a88a2,
0x9702e5c9912c89972620d2265c970448b976b3585cbf43d08b97a86a1132e50942265d2c96132f168b0b97a5d69979b29612d886b1969662c0d164a2b99204f1b77b807f2b250e442ad02c5d9f67c57155d8f1a4e1b91e74348425519d8e36d8083aa3f0780c482870b9cc95016ac216212c9622526c4128ae66c92c71c72c39c338892c44cbf2e44b2608d4f82722f92244b54bf2ecbc51b63ecf260257a21248ac1293806e751fc60ad241a7735200eb9cab808914db21b20e5b91e4d5d0d4e185f7a4d0014e95d564104896a6d4bf2ecbd935eb252885778d888a250491305e16c384541564c11a5704f85f23444172964e5d79c8f29385184ea58fa6588a9765d6abde49541fc1441480a44016b96cd560c341d5809758a97e5d97aa47949c0373a8d11a48b502358702a5f9765d2a8d0c9d70569227f08daa45cbd2ecbd935e,
0x52e76450c54b9d60df82a5cea0818a9750c0312d1bf3fd14d903bf453600cda829b7fa6bc12d5fa6b812d1b527d12d4d8d79de8a6c6b8350096a7d34c0a6dde9a504b46a06f44169b1a62bd105968d2868810596a6cde9a10416af4bd105968d1067c1058d086781058bdcf44169b19f13d1058cf11e882d9efba20b27aee882d1edba2a5fdd37454bbba64c152f6e990054b9baae8a973264ba2a5cc802e8a97574c582a5e5da7454b8ba4e8968c5861814da9dc745362751d14d8c310e896b1d30409691d0744b536874c0029b1823ed12d03a57014d8c0046896bed8344cb95c3f5132fcb91b7a8b97834f5132ffa94a05cbdea524172e7a94705cb94a0a20265ca493a899728e13e04cb9441b5132fcbceb5a8b9727c16a265db52640b97ad49882e5cb5,
0x24e054ba5512602a5d299f18a974a0246054ba4e12202a5d260908152ff1bc62a5d23088c152e9104420a9748422004b488c43e0a6c88443c0a6c88043a0a6c87c43609690f086812d21d10c829b2d21b2e314d90d085412d219109829b5c67189690a8844105a6c84c420082cb471a0f05360b2d211363105908083412d059078b1882db1a0b041641a20a05360b2c68241059058820105905131882c824408082c82018c4b531a0105364081ff053618cff029b2010fd025a3fe1f904b47f83f00a6cb47e83ea0a6c7e43e60968fc07c414d8fa87c012d1f30f7820b4d8f8951882cb47c03da0a6c165a3de1ec0416a8cf5825a0b1ed0a31058f6191882c7ac3d00a6c1628cf3820b6467981058f4091882c79c08c4163cc1df054ba47e18a9708cee02a5cef8764152fe19d6054b9dc0ea02
]
private def stream0_2 : List Nat := [
0x152e9e6420a9768e3562a5d1b63e0a9786eab152ecfc63a0a9767465629b756c5c12d32118a025a9b356158a6cc7c61e096aab61c09698e8c2814db2b6120a6cc5c61009698a0c1c14d82b60c09698791e1059850c101059848c0c105a6cc20604082cb4c1c602082cc18600082d1ef2c41660839620b3032cb14d9810be812d3010cb12d4d9801a58a6de5a9625a72e4b12d596258a6cbe85e60a6c65aed04b5a5aeb053652d75025a92d7482a5c4b5ce0a975e66162a5d768858a975d64162a5d750058a975d22e1054bae716f029b617f989690b7cc4b53682ef314d80b3cc4b4b845ac09696f0a3014dbf350e0a6cf99a625abcf5314d8f350209696b09fc152e69a7d054bea7298a97502278054ba7f13b02a5d3e89d0152f29a55054ba7812982a5d3b0940152e9d0,
0x13d0754a42560798228868982a552f5a553d8f0810f222a4c080022882cfc00b082cfbc782082c4bbbc04167da64e20b3ec2271059f58be1059f4013882cf9c9f082cf8475e082cf8075c082cf74756082cf70754082d0be8e20b3da14710581774a082cf60748082cf5c746082df3ba204167aa39904167a8398041679ce84167a040e20b3cd0bc20b1cf7d882cf2c3ec416d9dc3820b3c91c3020b2cee101059e38e0c105a676fa082cf086f8082cf046ec082cef06ea082d93b6f041609f3b105a7c9d882cebcb6c41675c1b620b3ab39b1059d50d541059d28d301059d209e1059cc8d201059cc0d1c105a0768a082c5e46c416beda1820b1f70d882ce1006c41670633f04166fa33e04166f83d620b37619d020b37519c020b67775882c9db270536b6e6c25a36d6854bb4c3ab,
0x37610302af662b0928ab71e384fbacb494993775cb0488a36c870d1d4f3f339995195791f5f52762d00532158538e09157845504c1e54819e69e6d09a50d7916e87031ec11214882288819cad79951954a1e689bb9d4d76b882325bac3e88a23c6dd98ac372e38945612eeaf32764fb9dc964a5fa88515695bb9d4b5b21c34758266b29c68982bbd06b6ea77292c49d89050fe6ca8cb6a93b168029b5f0911048abcb884b142bad1a69c2b1b407b04485227522a9c073d293a22e544d16c421640f3272c3c06db3cd3a36d146f81df10719cb1f67c544022309b1848abd83bc516b2c4478dbbdde5156465a4a598b0345e1258f53c5c42bbcfb0a3c1ad483988949b10d632d26068b2515cc903ee01fcac9513455a0780b373c8da0622c7dcfb45334b579be6def5250bc20459e55d939b5a49c5942c7e6f5227847535e45208aa38,
0x65465de4f9c0d568ac027a00a3cab21e3826300c2c6014ce51bea89a5f0848cd8b9c1880681cf634cfc5ac246118d98c159896164e295e18e57056665b772bb733181710d6c870d1d6731f4b6816bea4ec66d5e024b7587d6300b9c1880681b660692c50de6de95566299e7b67e1df1237d7ac89b660315a4be10915e0264e2ac897ea21715156306395c0f1c5a32cda0d6c870d1d5676cc7e739f99951945b816aa93793e448116ab00b3acc791ae55aaf012008a15d68d34e2ac0a60b3897109628575a34d38562981b41cb8d2073422e92c5501b405ce0c4036cc48296285bd78e0a679ee4167e2d1df123e706350f598c0c601006818e74ce225156e3c731c27c8f4b9c586a7b2ef0f75e36403e72d19704bd90306e4c6366307e5594840c20222c1e282af32a130040c23a329307157845e55160ca42022ca0496b9d3182fd44298c452094328da7,
0x1edc19c127bb859f8c5a4611c4260b182091128ab71e398e13e4642406078be6481587dc43d929412ecfb3e2cf2aec64d33e72d19690b7718bb855c073c36835b211d70d59ff39cdcc5b425445ab041b649ab102760fa888715150349e82dc1224422201b94cc44a2adc78e6384f919090181e2d61b2af3b9931658b0c568cb826091243e6de62c8b315849455b8f1c27dc43d4fe43de91e949738f141703b3eccf2aec1203d8595a32d3188ecc71b9fa011f06cfc9ec480299d9b24d3004244760851e70068b89ef1ccfc48c233be7585912c3e5156449931202bc0c1e56b35a32d4166f1cae02063180596b0db21c34755904e63e80a4ec5a0090058e1662c52047660750f426bc80d95194ad850c4cc5917987b0e5c3cda40d0b9a0d788f847612e11d826303c72a1e85f534a4e6ca8ca16aad2055960b316ac711716443eb4256c2861a505b9e6,
0x5f4c5c3fa623c8e888157939ce5e31fc0d2b89a70a6094cc55480e9ed22c8b996c4358d13c06791b82521304ccf9b1612b2b41226b45341cf6cfc68e2c96c852bfcc69ccf9c1223c6ddeef28ab224647a52cc709825b1085902c0f1688844a2ef121884c15ae70b272cf67c5db22311004d848c236306622b87ec70444a0abc28f3977872cdb6387882cb2a0932060ae894ee459157a2859e5743c4fb915c5912739ca241120225147a5242f99604816c435b097722f764888767d9f167957626730f38f40c9ad64386a42bbcb84e78ae01d5676ad9b139ceb7cbf3169a7113a84ac16a0b11102205ad155e1201cb261e71e81dcc9ad0eb8681b35ff6dcbf635b432f9ded9b09c46240d38ab568881452d5788129c688ef41adba89ca4ecd847e31207f13ab56068b6d8eb94480225156e3c731c27dde5643d992c224020581e2e09,
0x539b5a49498d891128a3d291e398da285f32d88946dc03f9413ecf8b3ca66089d968a346f3c780f84cb64f0d7d65350a62b04889451e948f1cc6d142f99205b10d6946ddee01fcac87baf59372d0ede3b1cb209aceb561a5eac4de7d292af4ab69ce7234ee2dea9432122699725b38a6c74dcc82f1278051e00ad9ce6d408b60913d37ad6a8888e4896f67554a40ad9ce626e5ad6056c57ad6b5e4e7391a7716f54a0449d34ca9b2334178951e0b224b142debd22bd6b53b57a876f5927a5242db11e5156449211fc62aaf05de7e65c84b36bfa9966941654983aa54339625110e9c72f4ab7189157a876f61a5301654288887e7050e5b369c136d4c56459132605b61a087f090d6b7ae2aaf0fcd2c50b6bfab0d085a14af884456cb905c817a60ca7616a034416c55e5203a7b4b3624ccb94987c6f181359887f1d2c56af01253253,
0x23b0545b175d86265c12299e7b67e24677c4767583108cf115ca6cbdb83cc45ee01fca2acbbc3d923d295b8f1cc6d19450b20609c25895467b3e2cf249ad73b914cedc26c445242bbc0c4cb28d1bcf2af19324d301f6212306498b0d7d65350a62aabc1455ca6cf22b451a428daef33df660d51823b6d8e58c488f4a478e6368a1728dbbdc03c559413c8ad242bbcfb31251a379e38e30720c1223d291e398da285f67e2fb2ec8b8209b28ae4569215de7d9b1128dbbdde5a476626834622233793e6416e7b90275b5462af1bb8fca1a65a820d16245049e398da364a47a42e2b915a485779f6946ddee01fbc3dd92c49b251b068de7bb311e94ad142e29692125cc902d886b4a203f9590f7a476a0e7b904699f9ad9c71bb99e32d1b3e24592dbefe6c490b4295f1e29e99ea86f669f47e58915eb3af66f14,
0xf1d6bb8826758a81f054dc5f0601ec240f3273cdac514494b5da5c96aeab7b313b3ecd8a8e856a0b13b26ad0e63954623d11f05ad5a2af2739cda6fc80b82b66d3869a0dc15182af50edee1c47ab6474c255a24c240a9bc4e01ea984126c14a87ad72cdc47a16a984157b134e739ab6d3ab457ca0a9bc4e01eb898b394e5f90153607aa7010553029b2b92d5289568b8765c08f9ced658413f202a610a402b741a8132d2a2fdde51565de1ec9622e8ac3c5f8336bccf3825215051d98e9545c0ecfb362cf2aec8d79c658c2d09a50a40f637706118f93b95443092f066cb0ba388b26ae02b61143952901030a18ab0016055382b5079ee4641899d658496d0805b4290090345c3da351782b0ba388d03155eb24d9e0c037b739937719656c22872a40c2860f81a16521a52352c24b6d4c95655155a5846ae16104b0ba388d4fde1ef313c679,
0x7672df662a2f9c2e92c760cd8141a8132d2a2fca289296b8e192c7602e56a767d98b8b32fc11b1e63b014ab6e8350265a545fbbca2ac87b24a5b69855a95e7265bd7063b5b1736bcd2154403e2e7b67e3371e389cb73dc8ec0750cd815d1d0fc972a4051e11d2054ea3922d0c81809a4325978e0b4b92d51e2ccbf046c79cb62b74ab06a04cb4a8bdb4c2ad4f779451252ecf6b3cdc98c43132e4b1b39228a2465e5eeb741a81d2a2f6d30caaad4ecf6bbce6d643db16908073db3f0eb66e4b61cc722bbc70d1e2d9b0fca552f57253d8e489ab88f447c0ea2b54403c70475c512bcec8c98b484039b57a876f593e5c3cb6239a323f16cd896c46944002599b8278e1441390cdc22856b2cb3611003a866c0936041c22824e13e17abc70564d7a876f70e23c8f64a556afe12c6946ae29520528827025b15732ca3e1ab824e739,
0x6686de688e38024b1fd79e439b3050b113674d627e0e7b4d1c83cbfa27e405c153589ac13673a3f04a1fcde782185a16223fb967f4564d7bcaca6c7e8f05a16ce6ce3e873661e589f8f96d31e479091479a09b949e7ca508f9455e4e739b4ce710d11054fc2823294fc0805c14e54ee3cb045cd729aa52367133603948a2213a51f099b08c81e433605648731caa305754609970cb00159b025ee2aed68b22dc0d2c4e879ce661bdee55b97d9f1533dac588a22e1caa2b741a81f77945597787b2465a4a52ab92cd8ecc7603edac03531b33656a639c91502c590290de6f4ed6be8c76d62a2e310c4761258ec0506a04cb4a8ba9fbc3decfecd8a88c48e78ada806118f93b1f08eba058bf28a255e3647893390290bc22f37a7c15f471668a2a1e48a84be5f944f67100b02879e4822e6b945422a0506a04cb4a8bf28a24a5ae,
0x85a14af884458012814c02af6b86d56434cbe35a90d6b9b31a8505e9a85141174a82044295f38d1cf8d1463f65ce1c00814d808ec54d7a876f592a8c39c7a8584be468882fd93683d416eb6492d27e40579d9989b03cd39ce551886a980a95322e3f196bdaa9e0a915ea7afa7ba894d64d79ac76b2ce5518738d110550428f0f579775ca54e138a470b5c97b551a29407703d47a611d31b6a412707a82214af8d5823a0abd164b406d981ea11d14803d411a907da85e982b25f9015360ccc79739546299171c97e379c44add067276bd23d616fefb362f8a88c7f444a2add06d23d617cc903adb93b5fbbc97bb252b25fdd2d6a4b472b9211b1c00cb873660a16223133677a03f202a6c19989ce72a8c530152a645c5261f1f6afe89532947a69f4435e8025042a686aa62af24b13589f839ed34720f2f3c157894573240c1bcacb91445c33c271b7b
]
private def stream0_3 : List Nat := [
0x4964b4b572510b53b6eb5ea1dbd649c3e4a6c94cd4440721ad622b9a91410d08b4de58149b0a147a60e642d0ac295f1678b00914af82af3f382aa71469b49a90564d793954629b08e97ca0a9bc6a03cbc2b521ab19699a2256e83393b59da2949fdd7497ba9c2ad4af50edeb274b577bbcb48a9504192798daac86997c6c6338a3a0b5ed51101cc721a9a52a11ea0c6370914cd58619221b40db14557c0f50564e72a8c5384e3daa47271112b7419c9dacecfeeba2b4b571c2a525ab50a95046eb5ea1dbd64b596bdde5647af054c3d47951d05ae4a8880e6390d6b147228d0574d810b1428f3bd409b0049a91e9950918c9814196a439a49c18cc9110b42b0aaf859e0dc0191578f4cd456c03264b460798d98284fd2b40760a981738d486a835a648abca2c0678d6a434d1cd7a80857b26bcd08b4e0526c3d3073216856155f0b3c1b83ce2af35231b24e0e62,
0x3d69128afa70be675b3b7959722e1d67c63350674c8730d0b9179f82f98d9a140a31522d966f4af82256e83393b5f945691e948c92be3b362cf2feeb8e13d82d49651ab511f8ae1723d0cbe246df19e64ecf05738abc4c07578a9922325c9b7418078a25a47a7f4113d8146ae46fe9cf3fa232495ba0ce4ed7ee01fca2b48f4a55eb26876f15f1fdd71c27b092ca3576eb50a2a1e4854ad697c0f6723c9312e947422211c995c721ab62c304567d8af82af418113d82d49651ab91bcf7d22e32c6c79f82b9c55e32a0752767c69501fc15f05859e1399fa444add067276bf7794569291d9fdd71c3a5c96ad45757ac9a1dbdba9925cd729442d4af879f6b94a22039ac45780d410d08b4d0d10671aa14c6fe9515aa0ae8d64c9157a876f2222b10e5f901705352366d381060dc1a69018ac94e5518a6c53c5f282e529bcca4514a5ae,
0x1ca6c05780c750247416a3a84442201218d8a6f0564a739caa31198f1d6aa6cbe468882a6d1379f620e00674c4848382e443149626b136099a432b5dc5b16d5110bf8dd540022e6b9fada1082a6c0499a430800980167234bc7be89c93b12b741b6bd23d61657cf66c5f1511857c15ba0da47ac2c81d6cc924e4ed7eef28a522be6fba5c96688d8cb2be0abd43b7ac93b455912e46b3ad77d9b5e668a42c34fcef52e4259b5fd4d289804440731c8aeadc4ea40bbe8ac94e551878455c57282ab7130023b5675ad7a876f593e5e0a9ba5a0f6161a3672f5255a162a658d384491d1110d484e7715362940688829502995002a022de25a81be8ac925156e83691eb0be6481d6dc93b193b5fb807f2b252fa73c8d95f16a4b485ac36ab196fea9b8df99af12c50eced1efb0e7a03f202e0a7845422950392be0939ce5e348636a784150674c873fa2,
0x20e7b3e2a66ab81291eb48900f06dad4c1e51564088b96a4b28ccba851beb6439e34a782a65ce30690aaf1b31f6b95939e5831794561657c04791b96b3f154c02d6cf61259463646ccbcf1a3f495f046492b7419c9dafdde51565a47a523b15f36cad4af0ea14c1a5ad49668996363cfc1532e7283205213a67d93587284dc2a70b9ae547882a552d3578373f1a460751d4091c88e81dc2a7049ac4e73939de3be4688af04dc7a786a6e055ef28a25c88629ac20e1027003946c3c63a624379bd3e0afe1b3990b7bbea600b9ae547902a0a9d44aa52aa6012391300dca60049cefbbe880340f8c41c15b89419c9dacec57cdb2b52bd43b7ac9327dde51565a4a4a005a92c75001d0640a42fe9d30cbfb57692c4d61ca14109b021661a99a7815e03a81452d29497ba9071ad5ea1dbd64f912d253718f335e0d8cb8c53785cd732ca5111103a8,
0x1c5d1bc1bcd2150d3785c8e812015a96bf1d5a2347619b706a656c08fe0bf8284fe02db2c395e51449b1085b5881e64e70704d878b55c06289432cfd9beab807403aa3a157026c42ef0eb485e94002600b91d02402b52d7e355c091d05a936013440100130025702600740e48a61eecc916580d9465a545c5123d296bb113874b5aecd5d54859ce081b70bdde4bdc55912d23d5ba0ce499328d22f0e9796d7223f2e1776e64f38e1c37bde5853653783a590708155c6594b0c4e98be8485e9cb09a1184ff0c54276598899613671f37f52155c0a6de0c569706f25ef5c88e17adf32e1ef70d9fa1a16ce6a2be8f95834ee7b25cd735eb4d47882fca21d474adaa4813b82017054a027709560c488c4420ee07502726dd06f754e03af7144b48f4a5b59923a8530306ab8e45c60b525946d6a85a19bd9af14d33d0690fd8e98648ae5,
0x6b7f4b87bd99a1b79a0f311c5ca6b125969a7e079823b5d9b10d6ab74b3f47229bc12395c738ab447e8472b9e783cc118f96b1cdb6edbd0cf8b6c0d95ee01fca2ac87b2465a4a545db8c9ab5c76fe6629bc1d8316758f1070962a231239e2b6a8003fc2fe19f9569ecf350fc1cf0f338b46cd1c8d2884c8cc455e1e20d130544c7882cc4c7b1cdb6edbd0cf80365196951664b7f2db71ec8f4a4d8842c814de2ef0eb485e10f4a000788384f1510088c26c26f055e1e278ee005425f2fca263c415ca384f153355c08f4a48590203f9455946218a2516ae524e794de08c7b1cdb6edbd0cf80365196951664f9457787b74731e2c7082e076679a310938350dede2a679889d19ed9f891b181001708628b85a7b26b1134be1090848231f2d639b6ddb7a19f006ca32d2a2cc9b77bbca2ac891e94961db2ae0760ad462cebaf59343b78fe1bad5aad8,
0x31ec736fca2acabd64d0ede167915a32d218a4fa09a02e47388d84a806a2c891e15a9128884622729a0122011189c96a1aa2211e02cb01b4b5bcc6eca4d88ab0d8798763d61663d8e6df9455912acd2594ca42af05de7e65c84b1967d08a45916580da5ade63763b0f3125959d6a63d8e6db58fd15ea1dbd648db753d61640fbbca2895e6f9f4a4ad1be9346991d00b288856c3947853227a62895e75ad935e5460b24746a84e7ea8b22ad6bd43b7ac9e25110ad8728e4a6455ad935e4e7395466e2a6c5322941050169951e2a0389e245e9a1ab504ec0d112582cc4ed7625159603691eb0be648131ec736d493783cc1c258be2a23079822514ae5231f2d639b79881b48f585903cca6f0ed76d6d7bb2b247992ed2d6a4b4724292cfb3660a16263d00a92e6b94a42513b51e608a40a084d021a92c1222aed2d5c2af128ac2f99,
0x18de5b168da1600048ac9af272a8c23a29b1a9082c5ad402160ab92e6bce1a521288048ee1360a34c140911735ef4c5b61a1a2e1a52128842cfc4770a38fc455c9735e9b307d2a8f2054152716992b74b72e9a4f1f17c4598dd879876e46b3af0b39603691eb0b2075bf7795929712bf87a4616d47f090c48e373dc81220c48a24d0d16ce30d07c1fae2aa4c6781063891663761e61db91aceb5af50edeb2459cb01b48f585903ad98f639b7ee01e2ac891502f52e45e7d292bc4a220398e4894720f512282ba8d1bd56f059d7a154a40a528065058b1c91789145733e9b0d21c71ccf2368d8345c340a10b22c9d84a01f40a8002a550a8029b0f91b021e666276bb6580da5ad9eb0b31ec736c07f28ab224a4d881b558591c23b2aecf1533440722dce96b4658f512134629fa4fa19e8b23682c18e4516459603696b798dd949b11561b1db751e61eb0b,
0xf33313b5db2c06d2d6cf58598f639b603f94512527c74b5a92c6c659a3f4e791bfc4092e6b94a42513b57c45144b4bf25292c6c659a356dd6bd43b7ac9026b5e27ec8003c2258a16d51108504862470398e6b11060f50573522c71e8122a0b00911f41341c48a289697e4a5258d8cb346adbad7a876f59288044623c1396e7b92d4f882bfda03400255153fd6054ea01221b35921af5912acd2583f857862bf9a58a16d7f542835309b5650508246b7f1157a876f5923cccc4ed76cb01b4b5b3d617644b91aceb57c789dd52594ca425c86cc1e11b5fd5110cf08e6055223e22cc6ec3cc3b72359d785925159603691eb0be66c8b9ae5f1fc409484b903f8c55b30a406d7f50154889d4415f116580c4a2b48f585f3398dd8ec3cc166b9acdf1fc6f52e6b5af50edeb2481f75e7d292a0490b11101c912a346f7059d547902b66d48,
0x2af5d94b5d25b590d50a71b0ce36d505175941243222d6ec4b4b29ed4f3c94cdca455e63e28f148174fd227c4f5a44a2bcb2c06d7663765292d0b02631db18f639b6ddb7a19f064f128e8446247371e24598dd8c7cb58e6db76de867c3e264928a576b8f4a48581a4bdb2b50a9504697901318d7a876f593bae965ace279bcb92f1266a220390d6b11ea0aef5026c4922a90a71a161cde2455e6a42c71cd92455ea1dbd64928a575da39ee48e88886a4652e6b5b24ab938915da294b5d2596b64d79ac4b4b437b5e367153c0731c8f505758e0dc1cd4124e225ce197e08d8f302459898f96b1cdbb6c0d5380fe4bdc512d23d2961640f32f8bb03f153015f15dc8fd2e1e79a7ded1b68a37c21b41c673f41628eab55a8f88a2b99035a2c8e967e855c4372aef7f88b2c06d23d61798dd8ec2cbe2384b17c54463e22,
0x11c81cf12292cfe018ce227c76d98dd8c7cb58e6db76de867c19206f28a25a4a5ae57696b525d56ebc490273856a57ac9a1dbd389735c8e712899496a8880e6b115e03b4d411f4a900418d8c3279bcaa345284d35889f1db6637631f2d639b6ddb7a19f064928a576b96aab89204e70ad44854a4bdd5ac062a671474223299ad67116637631f2d639b6ddb7a19f0f89924a295daedb2d55712409ce00ca525ab50a950457a876f59290eead6d2f48b5a651101cc721ad623d415e713cde5c95ea1249360552168542c2be06e1388aed14a5ae92fc86d3899718ce22af50edeb26cb395461ce4742c25f23444171b4da0da06d8a2fd90e0d982869916637631f2d639b6ddb7a19f0f899314a5ae92f755a25a5abb6c06f2d23d216ad4af59343b7b892e6b91ce2510b5ca51101cd622bc0769a821481f48831b1864f3795468a509a789,
0xf4a576db562d88e105c0ecab5117085f8a99f23f65a9a7ec2cc6ec63e5ac736dbb6f433e1f13254aca2b6d38eeb5881bc89691eac9925b12e6b9e27e9d2d687389502d6e94e72978f615c40932c85890d764abcbe9b622af50edeb251101c8af01a551478a40ba6e9157a876f454e2d6f225c8862a004d61fb36151e14302a0a8006cc24e13a956a54f35ce783f48ab92e40de514490b2079939c6c3c4ad197348e7121aefec9504dc0ea904e2455ee44314d62ef147902a0a9384ea52bc488c7cb58e6db76de867c3e264edab1926bd43b7ac9cc6eca5651538eead6031eb89e47ecb534953f4d6bb8a2211d01cc72d88ae90c4aa1361001faa75148902b6224e7714866e22af50edeb277544022311e09cb73dc93607a82ba0012a850fea8504ea2c7205915a81f4890b5de243348abd43b7ac929016113301cc722bc9223f6267bed6a888
]
private def stream0_4 : List Nat := [
0x11485f327383826c338fe26e62e697a50009804e7714407e22e2dad147ec4cc694742b807532c3162dc9fc44d8e6345e17adca348903cccd8fd0d686db11bdf82e1ae3a8ec2be83e0259f11086d9c270c2be85c45765868b6c45a46596ca037db3131ec736ec891e94add28d2376f94fd0d886b5622985e1a2f31118f96b1cdb6edbd0cf8b6fdc03f9591e94b317c4c9fb37f1c7ac5b15c4708eccf2aecfc55a962dc288c48e56ada9fe17f0d6dd673cb44d6b05f2fca27f6145216ab8e456a6924e31fc448901e22e22f765b317c7ed5898f639b6ddb7a19f064bde1ef8ebc7c6018078a24a5ae3855da5ad49651d53591bcf1e015a95eb25150f902a56b0f6723ca0a0c8f51638370735048d888c7b1cdb6edbd0cf83240de4bdc50f648f4c8e22e8fe372ae707082e076679a3109143ac4463e5ac736dbb6f433e1f1327318ab2,
0x5346522b273954629c32913a388c55912c713b4b5f46e2962858c07c0428246f63f4267d0b5ab56d47dc0c132643724dc84c7a8b195a5ac5866662c872451545e1728d23cccdb4b3f43070def72aa67e2f4b5eb25f208a0650072dc8f24aa9a1280344e245ecb803f1178bd2b6a8b47c45f631f2d639b606caf25ee2ac8919691e94b316c5f1db4e2d6ac651a44fd158894aca28c7cb58e6d9eb48c892f7e59406fb3e398b63b69c6b1f75e23b056a3175eb26876f7e35cf1324ab638bf0474179e8639c6e45758a1063954ea562247c23d0b59245e44939e271356c717a18e838911cefc80a9384ea5ea74fea9c83fc2a3c48896e28e82d7f156c7169001f07e2247c472984e1e4711ff11273b8a20371118f639b795156448c8f4a485903cc9ce0e09b0f17f8fb35c8e83434e5b9570240057375e2b1462c831caa752f1112,
0x26e2c62e02b52d57a667c2b1847ad23224bde5b280c63d8e6dfdab1b6dd80f787be3af1f18ddb7a19f0dfcfc78974711f7794559716c6f066d04e3ae90c4dc65e52eccf362ab819320610608a1caaac18c2cb651eb48c892f60631ec736fed58db6ec07bc3df1d78f8c6edbd0cf86fe7e3c4ba3e5c5d198d88fba2bbc3db93748626e2a74b32d334d63586d90b180fd83e8d274ab82795760ea4ec64e735a061ac61597787b62f713a45c08b87b266ae047256a40c6e413ba455e365f21c1b331ed7ca3906b6e4e917bb2c0631ec736fed58db6ec06edbd0cf86fe7e27ad23224bde53de1ef8ebc7c6712e8f9716c6a339388c559290626e32d8c0b88ca5d99e51c8c9b724186723332f92a4463e5ac736edbac5d809acca3d6919125ec0df67bc3df1d78f8c6edbd0cf86fe7e3c4ba3e5c5e235eb25f20ee64fcd3cca1856cca51c8ccc0e5b91e6f9,
0x3ec2834d48376a062c1b7096df66c70b087ec2834d48376d82a1ae733ce646ff33e225bec2f6db90de48edba0dec64e3381eb34e6585156448c76ef4b2d63b7a3280c6ddb6cf8fb562ec06fe7e2c65c6dd28d23a5eb8314cd7d0daa48121891c1063185a44b2d940631ec736fed58db6ec06edbd0cf86fe7e2c65c5ef0f7c75e3e33dde5156464a56ebc4761b8f12a8e3b8b9c51d05a8f812016e14d97d1e0f16ad812511962be4389e2455ab6a09c27dc8922440656dcf737afea2ba7b389159123d29217789038e274d2be87a6f11792f764647a52a2f0bd6e51a44819b1fa1ad0db6237bf97c14cd71d457f0f8ae2231f2d639b76dd62ec06edbd0cf86fe7e2f787be3af1f19f6e9c0d95eea9fc97b8ab22465a47ae27117458d28d2336d2cfd099863d0d6bb8afa1be096285b57c5a71f50a09204862e718c024b72918f52c3,
0xf516341612817115f232052a0f3a4ab21511b4a92ab45c45f6a7562ed976dde598d1448cb48f466467696b58e4c68bc2c214c44a47ad23276cbb6ef2d644bc98d14b4b8997a599915dd5fa834d4e376a58a14c6582f65ce6187d869c4c7d92683b9311291e9db2edbbcb5912f2634e296fd75143069abb6c15ce618d3856eb45196919915c788b81d99e55d8ae064d751ec14c28d45489098d6aadcbd53b1bc8d11130dc8f516341612813112441908dcdeaaa06925f298a951511a4a6224b14269caf3b993ea57529851ab203c44b6b74e2d8e1610ae22834d5dbf9d83e65ce4e224b1427bcb70ab176cbb6ef2cc6a9c07f28aef0f64ac8c732d23d297d961c45d1e73b00a35aa86dd6dd8f38843339e26ccf3f613a2ed976dde598de465a4f6f1760e191d9388aecdc0ac44664f859cae5afb5ba8bc2c21,
0x696b465e3ba971b6ec7bc4418a4f03e0fbb8113b7a45db77962515e5a5e3ba8f464b57888318c65ae364a420fbbccf6ddba4d9bd95254911e66941b458c61ee129593b65db7796631e8cbca296af11074896978eea106196b8bdb76d9949766795763f40718f648032640ce5749727290144a9eed244b205be458d28ca8caab4ca44840d8dd5724416c5ab2cf709b088f827a69228a5aaf2926e08f0759455b953cd949e69011160a48abcee64fcd114d78d6524586106ed104465e96964c60c2db83ceeb73076c601060b8b5ce0437889a12b1e6b80f3582b9c5c45e51465ad12d2ddb2edbbcb31ac8f4a5d5fa834d4e376a58a14c6582f65ce6187d869c5c7d92683bba84a47a76cbb6ef2d644bc98d38a5bf5d450c1a6aedb057398634e15bac788b81d99e55d8ae064d751ec14c28d454890b8aa81b9,
0x415c56af30c7ccf6e50073d9533f1e908f285a47ac2dd1c4561ef0f6ed976dde58c9494900cd91a5c45c0ecfb370c6ab88b2aa9ed524420cf62667e5da9184660b18171101a0d38e96b448f54e228301a715c6ed68b22149e7181e65ac5f85ac4d4e228301971bcfedc5ae71815c4578f57d8919b2e2283019d1f466ca5fd9999aeabb55d08d8266413a4e22887cd76fd853520dda01d83d4276cbb6ef2cc601fca2895919691e94b81eae045f6a73c3d5ce5a92c5c98a1604f50a0d3485ddbcc8b85f63b02251ad4962e32fad38a6285813f61303ccbda9889685df095f20cbb042ec1170baa6117738a35a92ccbeb5e2369c4f3f3782f6a1610fd84664f859cb52599636d6e0d3485ddbccf509db2edbbcb31bca2895918e65a47a52ac7ed4e4c561c479cec0,
0xba94c28d5904e22771e24d05c45356448f4657aac74b2b81bc5db2edbbcb4194b6d737e6509bb36c7457e98c065521cf1ec6e452599fa0249b02c9a84c3138a72dcf72d5c47c0ae5af277a9ea5105564e227fa2421fd08d06947a17ca0a3e466027001521c46738895d08922aa49b139cc794db4216309d1a71bbc08a289593b65db779631ccb48f4a5e4c6e072a714c50bc2e817b5710256af30c7c1531981738019a3b0d8ebe836d2c7c0ca12922600c09161685abb5c66092e31025711794559191e94bf406830b8e586fc6c42d5e6fa607996b7d9e92fc2ec1995715717c8ce3b63ce0903d9f15339c44a5ca2c34acc8214a92a400f17a55284e223457d0a5c62542e05db2edbbcb31bca2892f76465a47a529c531c2f117457399540f82f6de7542600f285a47a3276cbb6ef2c4931c2f115847b52,
0x35f0911d889db2edbbcb4180dfab2524b14269c5c5d9f66795702b11935c4534ed976dde5a0c0628ea1eb1b934976679f155c0c98ea4ecc35f556625f3151200abcee64c9d8faad7a488f5a595c0c51964b4bac5db2edbbcb4180dfab252fcd2c98ceb3d9b7061812eebc70766945c5d9f6679570326bad1a5305901e223d195eab1d2cae06f19a76cbb6ef2c06fd10f144ac948dd9c70ce5cf334726df9b4831c96284d28c2ca85ecb630c39a1ac7989c45a5947a374caf558f0378c8334ed976dde5a0c06fd10f14497bb252634e2fa6078362decb6272a912b894b39d9f667957678ae2e96ae064d2206d04570d6b6423ab21167bd7f39cda481696d095084ac42711291e8945653b65db7796fd41ab19a32bd69703789bac603596dae69b7e78e4b4e2ce32eddd67b2d9b70618bac3b34a2e2ecfb33cab8193,
0xd23d76294ad73a8bc2d81ec45d8de8f5a595c0d62a514b892b276cbb6ef2c65789e2b0e23ced2ccb1067b8ed7d102c0f3290b1704dc2894f05710365ba2f2254f25d99e55d8ae064e731d49d986beab404a4590d79dcc98ea3293b30d655f55a00a642b0a71f92276cbb6ef2da4bb33cf8aae064c7527661afaab312f98a89504e6307f3f70a8bc2c213c45d0b58c30b889d1f441c6ecdb516cc1d312d089f02a130c358f397662c21d076d9c44ed976dde5a0d7aca8a2465a47a52ac781ec6f32f439b41e2fb111eb4b2b81ac5db2edbbcb4180dfabd4512b232529a906f19c561c479da5996ddc3c5cde6f276d6058bb851283ec5520901715c435b21ec45c0ecfb33cabb3c5570327398ea8a85a5b425445a2dc5882c13793e49d9269668601ae7622c86bd64bb9931d4654570d6545b86ac73d8cd76aa941a92762d0053,
0x95d88c22489990f39769c44ed976dde5a0ca51594b89232d2635e65e873682ccbd94b585d13ce716c8b185e8da3c5bd84ed976dde5a0c06ec54a2b2971256465a47a9a90671632c38880674c2a5f57086341e9665bdad11203184a47a32b28a0341a6a419c7f4b89ba54c2248a9679c6ee5d9b38c6630a419a037e9dc8bd80674c7d138dd419ca16dbda4ed0c6ea3f6ef44a6bdfd94f359522f67c54cd291122c69b7998c2528aca5c49593b65db779632d23d563c0f6394e96b448a5298a92789dab09ed04c750731835df622130d3dba09e66bc6844c2ac7295a03419294a45ce6719932917033520ddb60eda94ac388f38f687506ee083f6f725bac694e74ac948a6aedb076d90781ac571374cc8ce57696750c7083f6f75b92c50bd8d29d1d42561879d4a4558c53b65db779632,
0x5c25e873683d63b65ea4cf6b18540f82a63b65c2273683c5f58545e16c089851449aaf35a52ca5c7a91eec9db2edbbcb19691ebf406833196b05e8bd39b419c44cb0ba2189db18b9eccccfc48c23eb0d8a1e74d80566309cdd49ba2406a44c2ec54a2b29711ec9593b65db779632d23d355ea71b856174441898a92019db3d8999f891b5080d06ea1060ba932374f12a6e112945652e3d4f623d92b276cbb6ef2c65a47a631e2b0e22e8de22546af06e16a141220c6a6a1242609da25414135d84291806cfc9ec41823d69193b65db7796b2251594a4b8f52c63c5d1bc769c4561ec7cce63b5f440b0290b177086289432c41894ae206cb745e44a9e4dc223c66da5b98313b5814858bda4576b45913ce7522d04ed8744936389c5f852d7d0661b1427eb522f475152d7d036284d70240
]
private def stream0_5 : List Nat := [
0xd6f0b1b1027ea773d9ae535966c92652683b84ac36bc4a9e19097af922434a585684f27122523d1931519b596a334a992a818ad2e9c63b76642662f5c90ab60033b4cc0f78b1dbd15446bd3df0db39e33e1d79b66fe3e33f1e26a8594a47a631932289593b65db7796fd01a0c85be981675e65e87a5cc2e9c4e587447859c2276397d1388951d457d02e1128a631e949db2edbbcb4190be65f4d88037eb28c98b8bb917bb232174d3357ad449c6e3961ce1e1672baf132c7d990b50ebd8a2b868900d38c482686f6b3b433f3195959c6617efc91703b22dc47e6f23c056033855efec0d9afc910831abc56754e209004348fe11f820c17637a8a32ca60d44d065465526c40ea7a42e7135478164a3f1d99c449105540fe365dce7113262f54e427c2f9ec45a1ab81396a12945652e249db2edbbcb19691eba96abcd8c26c45d1,
0x128aca5c58c64c67552d5e7ce1710340f82a6f25e1a46513f42fa2090c49084c76cd779223265e7ce9c45cb48597a08160531735e8e88ccca3adafa0312044a0a1676a5119e9e709f440bd2a0899d94a47a63193229712564ed976dde58cb4aa941786919466da59fa1eb6f473bc153413ae0c4033a6243542d6f0b685316ce5ea091217349024e396738464c8a5c495909bc9a0541b84f39879d7a4c5ed0254117170489539c2e74c3259ed06d308a811319315dae3864b96ef498a921e9da6e4a4f31b1ed0fc93094281fe6a0a822f048c7444a44268a2564d8842e697d102c0f3298a424e370637a39c1d10cb8255ce6c846cd5d8af23ae1a2403f61a70c96f433e3c91291e8c9914b8d93774e54751174db4b9a54d55c89fa2a17acc30de8f24e9801a435423f44dbc12874bb23d292bb5c660,
0x1c54d259290889946e2380a5f044e5e47a25a4ed976dde5a2a5d52b22466d06c454b9a033771b39f60a576970899482368436640eb1f04f38b6a07d92e6b9b252918cd02272f23d12d276cbb6ef2d152ea9591233683622a5cd019bb8d9cfb052bb4b844ca411b421b320758f9b41fd742d62ad71116284d81b3d02b66dc5d61ded319c537c1f23c1157ac9b0c3925c66a89829c14d293630bcca564ed976dde5a0df69a325f6c9c6499a26811792f764647a52747d1074da28f1c2eecc8d63d4be98170583484f60d686c6d7b77b534aab88206bd64d03a8be3545cd72a3c81532899059628488444007312a322a855e9b30671c5ad1b05cd0221707b28c846244a408bd19b039d1b20341a6a411b421b34dab84fb4221481abab18a71534964c50ab1073a24cdb3142b276cbb6ef2c65a47a52,
0x64a508ca215f63327c2889f522c9664e0b8c601d9c81ac36ab3cb0fd0b6c935da6640e09944504ef24f84fa2500a5904891b05ca6acb84c4412272d252ddb2edbbcb41bf5e56464a4ae5ac3326646b443e66753b51171fa18b7a7c170a142135b252408c94b1cc272889cde6885cb494bab191991db2edbbcb018959319c5697b5a06bd648e616d0f4855d2c509420ad086a427c042835434dd57d538d9c2d9ca58ab048444cd12c6138a12b4b5eb25577f628b28117939125eddb2edbbcb19691ea2a5dc46112466d409e385ddba9704f610dcabbdc509cbc8f44b49db2edbbcb454ba48cdb1152e11b23252fd01a0d3520b7706d6ce04366d07ede640c2ab1571cc281274e296284d8150a42b66dc1e72eb6b07781ed3185c1eccf2e28e30f919abc2898de4f9a4e81114e0a6949bc223ce586c62725728ac630bc1,
0x190dab68f052c50bd2e2b4a508ed7a3b25575a521271d295dd2d28ad52548c2d22bd48609e0ba45b4f575a9322133a457afea5285106d227a421a5684852115790a0d50d57d538ee35356913b65db77968301bf515e4e44ac8cb48f4a4e8fa20e944c89a8d50a3a59f5029939f633207654fc272020741af50ede5a77961c9f01c912d4c4aa34594e54aa4a2278d1005cb52267321084052c49c338412a6a88067089591919135172d252ddb2edbbcb4180dfaf25ecf4a4ce0afb1993e1f26ed2a481af50ede6a5037d302b4b0e1ca4f025aa2e53578d86044d50aa9229d2d5090dbd9995210def2c39fa039a84d304f8226ab6a445d89b5812a44e0c9a6df2444ac8c8c89a8b969296ed976dde5a0de4a4b58665ad56fb339b01f0d027e8a26a14c4346ce17a2e5a4e8a960e76cbb6ef2d0603457912b2,
0xfa41e474b3992a0938494584798506bd052e27fca0621733165e8db421530a0ccc95320d02224bdd93b65db779632d23d29397945502c6bb5a2c8f53363d8437bda9a5dc4655c2dc18a131ba96b5a3367441d85be981705417b45c1471c5ac3994c54a98426c45d1d758c28aa9c07725eec9db2edbbcb7e80d06a06ed68b2358f527b09b742d686c4e9feef6a0e79a73944e2be868a37c03141c672c5c5f152789301e681179391232a066c48fa3aed02276cbb6ef2d06f2b2323d294a340fdb8b5ce303408bc8f44a519749172d2c454b845db2edbbcb4180dfa8ab232520a572d61996b0daad10f98f38b66338ad2d03dad9236ada16955d81284a107e840fa34d521ba49cd2849014b408acbc16331673c273184a4e5a4a5f93b65db77968305333e68856b1561b358f44a5d57697fab2,
0x181705413a21db09c88d46c505b1f522d90adf10916dab8433422764944576b8326db46dd052114d483768db60e83b6f822835e82bac5e8db66a416046df309db2edbbcb4180d14bdd9691e949d1f44ddd454d76647a93d8546b889d029c1506ed9a530b4a28f4e89bba8f020ef45db2edbbcb4180dfa256464a46448454df60f5113ea1ec22c963fc3660c6150cd643cead1ae3cde0edab6b82a61642d6f44f5a515c0ba26eea2963fc54364d985f412323224220e76cbb6ef2c6640fc1a1585635550853108dcad4b5965609e08bb526026aafc0845399270c558d051a2f822077a3a5147a744ddd4495919191149db2edbbcb422a60f5113ea4592c630c87f506fb366268d71c09fe2a1e75acbe83d801bc92a56d33207e64c424f11b88e0426b52d6598945f8fa49cc95049c24a2c23cc26b1fe2a5097b526026a920,
0x2219056ca0f7ab886b6427a053085d322138ddb6ae1241d344220bd3deae21ad909e816c419c0329d0447643a269b4c2b32c3889ec0c8818d98506fd1ba664b31910dc4ed05f4c09c10e8845ada21904f38a0b597116611bb06332598c884e3701bf5b6ae12410af293aa6f7a686ce8879c1056c700d04508a22159ec26a415b0da7d4b3259848b886b598506037eaf4152eae388c22489e70ff8c243756d40c42ddc32d1153303a6db54c262c9c70439e6194c2747d1077026e9c43517d07661b2710c7d440c29844c888613b65db7796837ea2892f76465a47a525349891b44c882ef98dd8efb1d10436074db6c98506037ea4d76646b1ea4f610dae2274dec29f4728f05e9a8c9c189bb26179a4d26149961c44f606440c64c283243e0fdbf46e999109932dba09d109c6444458a07b05b1f522d90adf24c2837ea51,
0x1c101fc9c9817d362095919692519108bd4631874835468ab40f0166be79ec851b3ee21850642dc1fd55aaed2f5ca5d0310b99778780d45284497bb276cbb6ef2c63993a8348f4a51486931192aed68b2358f53d0b5a1b5c77b0a3aa33b63a931636ecc7c06dc45084cc658711bd19105d37138313da68294fa607bd7b6c14a11ed3413b57089546e31986aedef6cd866dc698f78ea46aa250afd3b20c2d09834636a5185164b642630d045dedd61dd985d0b5a1b6777b8b158ec94634a250829429311991ea61b5c77b0a53302e0bda4611da76473298426636237a3220ba6e2711981705ed2308ed7311b4c4613a3e883b0b133e981ea4e48b8b8214f6c98514497bb276cbb6ef2c65a47a52034990ca6b4591ac7a93aa437bda18506037e94d66244c882e9b89da0be9813a2116704,
0x2b5f8d2848d44700f230c29a9046d20450601cf4a485b8355e4fa6c43580dfab2324a0afb2ec2ed2a4d1d8668f387e860d416245c5440a227208f412942ab358fd150b0640b475ea1dbc468258754810228300e7a5242dc1aaf26c43580dfab2324ac3612c49e712854e047e13b14678046f3d54283216e0b621ac06b2c32a2689e01cd9e2a68146e414063e7162b1f718b11499b0c2b24a83216d880329740d5918110e185147a5276cbb6ef2d0642dc1f2726c412b232d2436182becbb0bb4a9f84d1d866941172fa231144fa846a25c5a9425af50ede61dfd8f4851442a86106a44fc688c2e48c283216c0a519108b146415dc6185147a5276cbb6ef2d0642dc1726c43580dfab2d243052ec2edf84d1d8668e587e860cf38a0edaa1171555222c283ea412861451e949db2edbbcb4190b,
0x17a11913e0954ca1909298c84434c855a96b2ca233485065de44285b0240b621ad7a0a5dc5027fce465c6443d09db2edbbcb451e94a0c8599591260481505f4d88d272f24ae377bf9e4310b6714852ec190b604816c47e9c1ab78c15f65d83671111b486a59c3c617ea0c85b8356b0240a82bb8576b8e70a5ce3409e01cdc6100fe4e4ed976dde5a28f4a50642ccac8930240a82fa6c43580dfad217254dbbdbcff33462c15109981b0854c630e3322fc30dc8c8711a3b3c6646cd78519d88c8646a173544f828c7a694266032c0a595428b358f30763961191d860951988c42e70c246a1723ca3112683a4c308254d5188861593b65db77968a3d294190b3224c0902a0b90b807f26c401bf5a4e0a1aa92b75e45771118539b3cbb02a51b347612a28cf88c491b0ce284bdad7a876f30efec66c29b0b9,
0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421094c8a54fe528539927092831850abc7291014a1e4261d110a6c1c5c855095b9db2119320c85d930240a82fa6c43580dfaa76a2a89cb2a33fc6d8f4660d84e217aa44ff9565f2222bb83ea75a93c4c40c511c1d2990d00a58cc464213e0c85a5509911113ea45b9deb51b8449914b0a20d24
]
private def stream0 : List Nat :=
  (List.flatten [stream0_0, stream0_1, stream0_2, stream0_3, stream0_4, stream0_5]).map (decodeChunk 11 256)
private def exportData0 : List (Nat × Nat × Nat) := [
(882,0x800064006400,0x40),
(886,0x840041080000,0x18),
(197,0x10001000000000000000f,0x3f),
(1014,0x1000300000000024100030,0xbf),
(1018,0x1200002402000024100000,0x87),
(1021,0x2020612000004100000,0x3),
(198,0x840804c00000,0x28),
(558,0x80000000000020000000000000003,0xf),
(260,0x30602000006010000,0x47),
(135,0x4022642000000000000,0x0),
(879,0x309000000000000,0xe),
(973,0xb003400200009000,0x88),
(977,0x40200002642000000000000,0x0),
(819,0x1000a000a000000000000000b,0x87),
(662,0x10000000000000100010060000000000000000,0x10),
(173,0x40091009100,0x40),
(170,0x2040126220000b4000000,0x40f),
(716,0x1000e0000000000000000000f,0x8f),
(531,0x1000000000000000e0000000f,0x8f),
(616,0x2040126020000b6000000,0x41f),
(817,0x402261a000040943000,0x80),
(856,0x4021652000048100000,0x100),
(626,0x2000d200000040800000000,0x53),
(431,0xc012c0000,0x0),
(181,0x402870a000000000000,0x26),
(156,0x1000000000000000003320000008090000,0x171),
(229,0xc2001040da0000,0x0),
(473,0x21a0210000a0000000,0x3),
(497,0x42004a0008000000000,0x1),
(549,0x12021a0000000800000000,0x1),
(151,0x8002000041004100,0x30),
(171,0x40204a00000000000a2,0x47),
(174,0x8803000,0xc),
(146,0x2000100000000000000a2,0x17),
(590,0x4202420000028000000,0x3),
(371,0x400210a050a28000000,0x43f),
(180,0x800000000080000000000000010011000000110000,0x63),
(139,0x4008210000084100000,0x47),
(470,0x80108210000000000000,0x0),
(250,0x4009214000094000014,0x41f),
(609,0x4020420000200000022,0x27),
(677,0x4008210041084000000,0x8f),
(604,0x800100008031000000000030,0x3),
(695,0x80048234000000000030,0x3),
(698,0x100000001000000000000000f,0x3f),
(721,0x2001000000000000402000000000,0x0),
(128,0x80018231000000000030,0x3),
(182,0x8402840200000000a0000000,0x93),
(276,0x4020662000000000000,0x0),
(722,0x8002182500000000a8000000,0x247),
(792,0x80030010000000038000000,0x47),
(805,0x880000008030000000000030,0x3),
(155,0x40004400660000000000060,0x3),
(53,0x8200000000,0x3),
(55,0x400200000000,0x3),
(57,0x400400000000,0x3),
(58,0x4800000000,0x3),
(62,0x6000000000,0x3),
(63,0x12000000000,0x3),
(134,0x8020000000200000000,0x7),
(159,0x8040000000400000000,0x7),
(176,0x2080000000800000000,0x7),
(301,0x2200000002000000000,0x7),
(304,0x2400000004000000000,0x7),
(305,0x8800000008000000000,0x7),
(311,0x3000000010000000000,0x7),
(313,0xa000000000000000000,0x3),
(315,0x48000000400000000000,0x7),
(317,0x80200000000000200000000,0x7),
(320,0x80400000000000400000000,0x7),
(323,0x20800000000000800000000,0x7),
(326,0x22000000000002000000000,0x7),
(328,0x24000000000004000000000,0x7),
(329,0x88000000000008000000000,0x7),
(336,0x30000000000010000000000,0x7),
(337,0xa0000000000000000000000,0x3),
(339,0x480000000000400000000000,0x7),
(341,0x600001006,0x0),
(344,0xa0000200a,0x0),
(347,0x4200001042,0x0),
(382,0x40200002402,0x0),
(383,0x200003002,0x0),
(384,0x10400001104,0x0),
(385,0x800400009004,0x0),
(386,0x2800002028,0x0),
(387,0x400800006008,0x0),
(388,0x42000002420,0x0),
(389,0x14000001140,0x0),
(390,0x18000000000818,0x0),
(391,0x28000000000828,0x0),
(394,0x108000000000908,0x0),
(396,0x50000000000850,0x0),
(397,0x8010000000008810,0x0),
(398,0x420000000000c20,0x0),
(399,0x8020000000008820,0x0),
(402,0x140000000000940,0x0),
(403,0x440000000000c40,0x0),
(404,0x5000510000,0x0),
(405,0x401040110000,0x0),
(406,0x801080110000,0x0),
(410,0xa000a10000,0x0),
(411,0x2020210000,0x0),
(412,0x802080210000,0x0),
(413,0xc000c10000,0x0),
(414,0x4010410000,0x0),
(415,0x408040810000,0x0),
(416,0x30010000,0x0),
(417,0x800090010000,0x0),
(418,0x400060010000,0x0),
(419,0x610060000,0x0),
(420,0xa200a0000,0x0),
(421,0x4210420000,0x0),
(423,0x40224020000,0x0),
(425,0x230020000,0x0),
(428,0x10411040000,0x0),
(429,0x800490040000,0x0),
(430,0x2820280000,0x0),
(436,0x400860080000,0x0),
(437,0x42024200000,0x0),
(439,0x14011400000,0x0),
(441,0x18000008180000,0x0),
(443,0x28000008280000,0x0),
(446,0x108000009080000,0x0),
(465,0x50000008500000,0x0),
(467,0x8010000088100000,0x0),
(469,0x42000000c200000,0x0),
(472,0x8020000088200000,0x0),
(475,0x140000009400000,0x0),
(477,0x44000000c400000,0x0),
(478,0x51005000000000,0x0),
(481,0x4011401000000000,0x0),
(483,0x8011801000000000,0x0),
(485,0xa100a000000000,0x0),
(486,0x2021002000000000,0x0),
(487,0x8021802000000000,0x0),
(488,0xc100c000000000,0x0),
(489,0x1041004000000000,0x0),
(490,0x4081408000000000,0x0),
(491,0x3001000000000000,0x0),
(492,0x9001800000000000,0x0),
(493,0x6001400000000000,0x0),
(494,0x1006000600000000,0x0),
(495,0x200a000a00000000,0x0),
(496,0x1042004200000000,0x0),
(498,0x2402040200000000,0x0),
(500,0x3002000200000000,0x0),
(503,0x1104010400000000,0x0),
(504,0x9004800400000000,0x0),
(505,0x2028002800000000,0x0),
(509,0x6008400800000000,0x0),
(510,0x2420042000000000,0x0),
(512,0x1140014000000000,0x0),
(513,0x51000000000000005000000000,0x0),
(515,0x4011000000000000401000000000,0x0),
(518,0x8011000000000000801000000000,0x0),
(519,0xa100000000000000a000000000,0x0),
(520,0x2021000000000000002000000000,0x0),
(521,0x8021000000000000802000000000,0x0),
(522,0xc100000000000000c000000000,0x0),
(523,0x1041000000000000004000000000,0x0),
(524,0x4081000000000000408000000000,0x0),
(525,0x3001000000000000000000000000,0x0),
(526,0x9001000000000000800000000000,0x0),
(527,0x6001000000000000400000000000,0x0),
(528,0x1006000000000000000600000000,0x0),
(529,0x200a000000000000000a00000000,0x0),
(530,0x1042000000000000004200000000,0x0),
(532,0x2402000000000000040200000000,0x0),
(534,0x3002000000000000000200000000,0x0),
(536,0x1104000000000000010400000000,0x0),
(537,0x9004000000000000800400000000,0x0),
(538,0x2028000000000000002800000000,0x0),
(540,0x6008000000000000400800000000,0x0),
(541,0x2420000000000000042000000000,0x0),
(542,0x1140000000000000014000000000,0x0),
(543,0x8180018000000000000,0x0),
(544,0x8280028000000000000,0x0),
(546,0x9080108000000000000,0x0),
(550,0x8500050000000000000,0x0),
(579,0xc200420000000000000,0x0),
(581,0x88208020000000000000,0x0),
(584,0x9400140000000000000,0x0),
(587,0xc400440000000000000,0x0),
(589,0x81800000018000000000000,0x0),
(591,0x82800000028000000000000,0x0),
(594,0x90800000108000000000000,0x0),
(596,0x85000000050000000000000,0x0),
(627,0x881000008010000000000000,0x0),
(629,0xc2000000420000000000000,0x0),
(631,0x882000008020000000000000,0x0),
(633,0x94000000140000000000000,0x0),
(636,0xc4000000440000000000000,0x0),
(638,0x210021002,0x0),
(640,0x220022002,0x0),
(643,0x410041004,0x0),
(645,0x820082008,0x0),
(646,0x2020202020,0x0),
(651,0x4010401040,0x0),
(725,0x10011001100,0x0),
(726,0x40024002400,0x0),
(727,0x30003000,0x0),
(728,0x800090009000,0x0),
(731,0x400060006000,0x0),
(733,0x8000008080808,0x0),
(736,0x10000008100810,0x0),
(738,0x20000008200820,0x0),
(739,0x40000008400840,0x0),
(740,0x100000009000900,0x0),
(741,0x40000000c000c00,0x0),
(742,0x8000000088008800,0x0),
(744,0x1002000200001002,0x0),
(745,0x2002000200002002,0x0),
(746,0x1004000400001004,0x0),
(748,0x2008000800002008,0x0),
(754,0x2020002000002020,0x0),
(755,0x1040004000001040,0x0),
(756,0x1100010000001100,0x0),
(757,0x2400040000002400,0x0),
(758,0x3000000000003000,0x0),
(759,0x9000800000009000,0x0),
(761,0x6000400000006000,0x0),
(762,0x11001000110000,0x0),
(764,0x21002000210000,0x0),
(766,0x41004000410000,0x0),
(767,0x81008000810000,0x0),
(768,0x1001000010010000,0x0),
(769,0x2001000020010000,0x0),
(770,0x4001400040010000,0x0),
(771,0x8001800080010000,0x0),
(772,0x1002000210020000,0x0),
(773,0x2002000220020000,0x0),
(774,0x1004000410040000,0x0),
(775,0x2008000820080000,0x0),
(776,0x2020002020200000,0x0),
(777,0x1040004010400000,0x0),
(781,0x1100010011000000,0x0),
(782,0x2400040024000000,0x0),
(783,0x3000000030000000,0x0),
(787,0x9000800090000000,0x0),
(790,0x6000400060000000,0x0),
(794,0x80808080008000000000000,0x0),
(796,0x81008100010000000000000,0x0),
(799,0x90009000100000000000000,0x0),
(800,0xc000c000400000000000000,0x0),
(801,0x880088008000000000000000,0x0),
(66,0x1000000010001000,0x0),
(67,0x2000000020002000,0x0),
(806,0x20000000000000000000200000000,0x3),
(814,0x60000000000000000000200000000,0x2),
(823,0x400000000000000000000400000000,0x3),
(825,0xc00000000000000000000400000000,0x2),
(826,0x8000000000000000000000800000000,0x3),
(829,0x18000000000000000000000800000000,0x2),
(830,0x100000000000000000000001000000000,0x3),
(831,0x300000000000000000000001000000000,0x2),
(832,0x2000000000000000000000002000000000,0x3),
(834,0x6000000000000000000000002000000000,0x2),
(835,0x40000000000000000000000004000000000,0x3),
(836,0xc0000000000000000000000004000000000,0x2),
(838,0x800000000000000000000000008000000000,0x3),
(839,0x1800000000000000000000000008000000000,0x2),
(842,0x200000000000000000000000000000200000000,0x3),
(843,0x600000000000000000000000000000200000000,0x2),
(852,0x4000000000000000000000000000000400000000,0x3),
(858,0xc000000000000000000000000000000400000000,0x2),
(867,0x80000000000000000000000000000000800000000,0x3),
(868,0x180000000000000000000000000000000800000000,0x2),
(875,0x1000000000000000000000000000000001000000000,0x3),
(876,0x3000000000000000000000000000000001000000000,0x2),
(878,0x20000000000000000000000000000000002000000000,0x3),
(884,0x60000000000000000000000000000000002000000000,0x2),
(885,0x400000000000000000000000000000000004000000000,0x3),
(891,0xc00000000000000000000000000000000004000000000,0x2),
(892,0x8000000000000000000000000000000000008000000000,0x3),
(898,0x18000000000000000000000000000000000008000000000,0x2),
(899,0x2000000000000000000000000000000000000000200000000,0x3),
(901,0x6000000000000000000000000000000000000000200000000,0x2),
(902,0x40000000000000000000000000000000000000000400000000,0x3),
(905,0xc0000000000000000000000000000000000000000400000000,0x2),
(906,0x800000000000000000000000000000000000000000800000000,0x3),
(912,0x1800000000000000000000000000000000000000000800000000,0x2),
(913,0x10000000000000000000000000000000000000000001000000000,0x3),
(914,0x30000000000000000000000000000000000000000001000000000,0x2),
(919,0x200000000000000000000000000000000000000000002000000000,0x3),
(920,0x600000000000000000000000000000000000000000002000000000,0x2),
(929,0x4000000000000000000000000000000000000000000004000000000,0x3),
(930,0xc000000000000000000000000000000000000000000004000000000,0x2),
(931,0x80000000000000000000000000000000000000000000008000000000,0x3),
(932,0x180000000000000000000000000000000000000000000008000000000,0x2),
(933,0x20000000000000000000000000000000000000000000000000200000000,0x3),
(934,0x60000000000000000000000000000000000000000000000000200000000,0x2),
(937,0x400000000000000000000000000000000000000000000000000400000000,0x3),
(938,0xc00000000000000000000000000000000000000000000000000400000000,0x2),
(941,0x8000000000000000000000000000000000000000000000000000800000000,0x3),
(942,0x18000000000000000000000000000000000000000000000000000800000000,0x2),
(948,0x100000000000000000000000000000000000000000000000000001000000000,0x3),
(949,0x300000000000000000000000000000000000000000000000000001000000000,0x2),
(950,0x2000000000000000000000000000000000000000000000000000002000000000,0x3),
(951,0x6000000000000000000000000000000000000000000000000000002000000000,0x2),
(954,0x40000000000000000000000000000000000000000000000000000004000000000,0x3),
(955,0xc0000000000000000000000000000000000000000000000000000004000000000,0x2),
(960,0x800000000000000000000000000000000000000000000000000000008000000000,0x3),
(52,0x1800000000000000000000000000000000000000000000000000000008000000000,0x2),
(116,0x1000000000100000000000000000010041000000000000,0x18),
(965,0x200000000000000000000000000000451000008190000,0x181),
(791,0xc00004420000,0x18),
(670,0x8080038000000000030,0x3),
(548,0x4620000002060000,0x68),
(545,0x10000000000000020202060000000000000000,0x20),
(661,0x90000000148000000000048,0x3),
(699,0x80008010000000038000000,0x37),
(857,0x900030410000000000000000,0x20),
(165,0x400010060000,0x8),
(964,0x206080200000000000400000000,0x5),
(136,0x7010000010c0000,0x68),
(686,0x800000001140814018000000,0x11f),
(822,0x40180018200a0000,0x0),
(966,0x10c2180008c0000000,0x7),
(288,0x1130000004a00000,0x68),
(642,0xc0000005c0050000000000,0x3),
(978,0x412045a0000,0x0),
(334,0x20000000148010000000048,0x47),
(641,0x140000011c8000000000048,0x3),
(438,0x80180000401a0000,0x40),
(262,0x38000009080000,0x2),
(433,0x40050000400000054,0x4f),
(678,0xc012c000001200000,0x3),
(233,0x8080128000001200000,0x3),
(452,0x4000002028000028000068,0x11f),
(145,0x10000000000000000408000000000000,0x7),
(693,0x8290000003022000,0xa4),
(685,0x79000008090070,0x3f),
(368,0x2110000001840000,0x28),
(95,0x90000000003000,0xc),
(160,0x4100000011004900,0x10),
(115,0x49000006000600,0x70),
(118,0x101000006000600,0x30),
(123,0xc4018000000000014,0x23),
(140,0x840384010000000000,0x1),
(126,0x8006001400028010000,0x8f),
(127,0x20000000000000080000000000000009,0xf),
(138,0x8004290400000000090,0x87),
(56,0x4210000000000000000000000010000,0xe),
(117,0x308000000000000,0x7),
(114,0x1006400000000000,0x1),
(125,0x8200000090008a00,0x8),
(23,0x81024180,0x28),
(147,0x2001000000000000400050000000,0x3),
(113,0xc013680,0xa0),
(30,0x18000015084180,0x60),
(76,0xa5004180,0x70),
(141,0x14090680,0x58),
(24,0x8080440000006400,0x60),
(129,0x1800001c810680,0x98),
(15,0x7f,0x7f),
(22,0x8108000000000c40,0x38),
(142,0x18271804000000030,0xf),
(122,0x2000001140,0x8),
(124,0x600000014000e00,0x10),
(144,0x400080406000,0xc),
(153,0x1208000000000680,0x28),
(75,0x2100000082008200,0x30),
(158,0x300002000000000,0x6),
(148,0xd4000c40,0x70),
(33,0x600000004010e00,0x8),
(64,0x8200000020408200,0xc),
(84,0x8210000021010000,0x7),
(29,0x80008234000000000034,0x7),
(119,0x800000008234000000000034,0x7),
(130,0x9001104000418000000,0x87),
(143,0x10001001104000418000000,0x7),
(91,0x8040400000006000,0x18),
(121,0x44400000006000,0x18),
(137,0x40000004108450800000000,0x8f),
(152,0x8204000023400000,0xb),
(72,0x8508040000001100,0x2c),
(40,0x400018010000,0xb),
(90,0x100400034010d40,0x190),
(6,0x3f,0x3f),
(85,0x11000000a100b000000000,0x87),
(149,0xa0808810,0x18),
(154,0x80118a10,0x10),
(87,0x80008000418040804100000,0xf),
(157,0x8100058000000000048,0x3),
(162,0x80000004280408000000000,0x23),
(28,0x300000004018e10,0xa0),
(48,0x10c000004000000050c00000000,0x1f),
(104,0x81000000c9100950,0x280),
(37,0x8224000088440000,0x2),
(35,0x802000002c200c40,0x40),
(41,0x800200004180,0x18),
(26,0x802080202c600000,0x42),
(10,0x10000000000002f,0x3f),
(25,0x20148010200000048,0x8f),
(14,0x16004210,0x30),
(20,0x402001a040804100000,0x10f),
(21,0x27e20102059c0068,0x50767),
(27,0x2040a040a040800000000,0x3),
(0,0x400006f,0x7f),
(1,0x6500000004014b9a,0x30b),
(2,0x2000108010800000000,0x13),
(5,0x678a0108280046d0,0x13c0),
(3,0x8100000004010f7a,0x160b),
(4,0x8408000004c0,0x28),
(7,0x10000000000000021006020000000000000000,0x24),
(8,0x4060010000000060400000,0x47),
(9,0x1000000000000407020500000,0x7),
(11,0xa200e0000000000002004,0x3)
]
private def exports0 : List (Nat × (Nat × Nat)) :=
  exportData0.map fun (i, bits, signs) => (i, decodeClause 268 bits signs)

private def stream1_0 : List Nat := [
0x32784edd375cb84c40dc36d08e3ea794426f09dcbeec73e9c26206e1b6847ca45083445b72ca13ed916cbd1ca812881301253f765082dac5df40d67c232c3c12cf6324e40610e8c7300b143fe9af0db96f41b6d5b8c601ffb987b38d37d2bb3e41f8071175a302cd8c47bc2adb31708392b6fa0b6b177d0359f08cb0f04b35f6c6d5879e49f18ce06db36ffd80f21b067dd8c5d43421b5605b58bbe83c16b3e117c11c1e1dfb741ffb466a36cf296dc6d2318078f6f3ceece6140b562bb82cf907e00c751e4763d8c5d8de2fecaec47cc3de3662e17f60ae48ea305b5605b4be09ea84163246c5c93d5f1e3c6d15a03db9bbb3a271a8108ec383e3381db703dbced9e06eec4b37e81f13512cc52bbf72dda8c16cf013596bc1ff6030b55007e08b6b177d0359f08be09ce207387ec2ce5fdef8237967578f27be319a8cd865809960cf06ac576df4dada,
0x40b2843186ba3e47a547040c2085ba6eca699483847291c117a0bb0c5acf1481c2312a5a501e97a45de3455d02ce55db48e4a639516d778d15740b2e15f5198d3e10523d847c02c0b09ca21470410b75dd3765310708f72b16bc91831ca8b2794218c35d94a4a205144a2d679420b6a0501650928c51c28e05b50280a630d747403e49484a105b4384814058a22cef241f60e928b490193f291420d09ecb96bd50028e05b50280bd3d3b09d1728c2061043273265350057b098b697d46634f84148f61e9e9da2e519144c9cc91c23c907d83a44907ca45083427b2e5af540109893751c45a92012fa8cc69f08291ec20dc36e305ee136842470c5e9e9d49064f2884de2db95e59427db22d97a395012382b75dd3752f9298117a0bb093894a0a5209bc5b72bcaa1494ccf929017ca4508341a77299f253948097991441f64a304bea331a7c20a47b08370db8c17b6842473a7a778f,
0x1042dd3760e146b9a8844ca57b93ca64c8b6a050167c42cb95e5a35cd0de0909ed7a5cca65e8c9e5089d8d769d1d039713321ecd1036dc8c1deb6a623d09d82dab867c3eef00b02f0a40c2085baee9bb0708b68d44257b29e4f2844ca6bb4e93299aa30a104c8b6a7dc2ebb4e8e8085916d1a1bc1214289ec7b6693b0a10a60e1449bc17085842c16d40a02ca32289c2bc907d83a4490114085905c5005cbc28b6b63ef0f8c383c3bf6d0f6ee3742836aa37fbb3b5617d3ec5c41632471b41efbb39850361c671b819d9066bcf06c170a3171c311bc2b42472bb371f21fa07c4d452382da83c3bf6e818ce37033b20d7d46634f84148f611f6f67d91e6ddb607f7b177ee4af11cd44d1b72da0f88d9cbeee1575ef02c70e72a36a4e91c76dc60bdca42dd375cb48e081b86da10a5b4fa2d97a3950252028b60d2b441c0ad0294218c35d1f23d329052c5b5de3455d02cb86dc3e,
0x13afa4fea3c05540690b17091c460bb5c9df0cc7838b6b17d8fbc3e30f6783c3bf6c993883741acddc38e21e35d4f4886a43a01ca8d3a5180c1322dad8fbc3e30e0f0efdbd9f17265f08d6cb742dc886a1c132a81f0e1d1b0aa34e9460304c8b6a8cd435e1e871b4eec7b6e40b6b63ef0f8c383c3bf6e7db3af90f6ee3741ab141d19a8996e43530e61dd8f71b43c0019ebd44d148e40c09916d6cee540b531eb6a608575942a2dc816a291c5b4353047c8c8e5cf5895da89a3ebc0b091171f812382da48e6c63eef18707877eda1eddc6e87fa6ddb607d06d546d9dab0bec5cf78d98b8457264e60df4eeca1d047b35e46d00c7802645b43e36edb03da8f78d98b868cbeef18707877edcfb67c5dca813c01f3361576a2689577bc57ebc0b1cc489af0f899dc0edc03a8ce46828fb0cbb41d9a8d4066c33809b8b83eece86a413b005814995a859a40c,
0xe8caf05e3e56b009384a72b17aa2e019195c09f60faccb7d95992b4119f561f04ebe21fc748eaa1d872c4b4391608b8f543a256023902869633c5b44cb571ac14db37cd8b63ea9b079f78125e50dc10dcb94bfd9e91e3a2f0d701600f2aaa034861c12a8373d82549a89a2f63dd1782da25e5f3bd435195409ec11043465482daa5fede421c3707dc092533562813c24f81d28c94e0075501a42c5cb72df351f9e0b3740629d31ca80f51948186eb011ed6b46d9165308bc45e0b6932893ff20dc36d086862fe18094eb0104ebcd960b104caf654020b45a2691386c77185e5382ac4d15be4a3054db37cd8b63ebec02c01e510e7649f3d2043e09d7d27b5628121fc748eaa034862cc5c4025bbed05adf35172e09f5961fd88716d4fbc092f256478fdec1c87f0f2aa8ef8f6570258e4072c4870712fa4f5701e012c40d51c80e589090e26262b6043,
0x25a8186c4b704c4c56c4370275f3cf1ab140bd425b131823ce82e5b02b86518064b605b44cb571ac14db37cd8b63ea9a7d25e5c0e0e3e45e4ac32a5892ccf1e4d9409ae02cd6cb2c018c12c0e34b21218765e22e98d17828705776e7b44b205b43e6ae35829b66f9b16c7d534fbe50e83f623487ed2d47aa2a32c89364b424d82da6ae35829b66f9b16c7d534fa4bca3c12d05842c608aa3f3cb50488dc2ff49680b6a7d25e43ebec1890fac0b35b2d2c0e74b9ea8f6896471a8139e7c11a3a0094e275c70bb2248d472cc143a0fdd724326c96408275f49e91d03e3c3a0fd7d8559210b65a58178eb9639620a2788604223a32c016d0fb838fa7de0497919f564865692c4aa9584b025706b8e365a1d10d8f4631446a39580a4f9584ac050ec39625a1c8b8c2331cb105b5e38f89794ae3aa1d111fda578f545469cb1aaf88a22f5c9600a5511e0a744f2020ff4,
0x16c7d534fbe4491791508605fbe3f7a5b07989761ae281ea64e3cf0d09f55a5e12f496e3d529d28aa300441a03a2ce8c2645de79e7d3ecaa25b94e945517b40625b82c455d2e07a84bd053e98dfd924c53d638b2012e3fb039d17fc43609c968724bc05b50c0ef45427df20b35b2d0d096071a5d0b0840c2ba5d82e74b9ed12e814303bd7ec541939d4fe85b2d0d89002b9050c9c12f8278a84341ad5665d2d0d80c5d157416828aee2cb1b2705b4d5c6b0536cdf362d8faa696c45427d25e50dc86204f2e8f9e55008ea2b59e626340c327311b862b8ff03cc0b6a188be09e7df286e4303bde3dfa4a5b8d58e33fb01859214027da5c91e0945519681f025d0298ee3045913de5c82da9f494b725c131823ce82e5b82a74a300c9700a4996e58441608cb705b50c0ef5fb1509f4979313311574b625b8be7b1dc0ef93ee34341ad5635c44a1fd940ca2f5096c095c0f3c,
0x4ba05d05bda01198a0a7de06cf5866c01d5406909fbd595cba161131eba62027a43eb3ecf4816d4fbc092b3d590c4c56c78e13afa4f3c055406909fac5ceac449182ed7b849d31b9e2c5df40b0cc205de1f2b22cf1098c1fedf41beef0f8c39800a8cd40185941c5e7dd332705b5269a36f177c23e82db9b4c213afbbc3e03cc3d9e0f0efdb45e4be16d8c4835e676dc08ce587c08826d4974752d416d82da1f77b6797c22f0c383c3bf6d9384b81b0e338dc0cec83ea3981db2ab1dd9cbf16d0b6c5c56d82b85b312fc16d12ecdee12a8373d80abd45cd15f662caa04e612f816d6ce8bc64e391cc2469f5b3f22e8f8c66c3352c38ce37033b6cfd18c51181832705b5b3a2f0c383c3bf6d939d473091a7d6cfc8ba3e319b0cd4b0e338dc0cedb3f45115b432705c1e86b5073556e72e87aef1ec604971da2c9c1519a86b4345e0b68996ae35829b66f9b,
0x25792a898ee39720b9ed2a4770b68995b67fafdcc02cf9843571ac1a69f78173de91e39264e4c426387ea4301d5007320f3e9762c7da5a931bdc39c08fce6e58f1189a5ae68b2271a1e1ec6943d465b74dd770370db421a188dc7b1dc8d6c510c806188a028f0a7ea51a114824a58a8c4770b6a15fe6530ee4681251d588c4b15dc2da376dd194f568a0370db421a188dc7b1dc8d6c51180864030c53b4ca981a282da376dd194f5857f9c56530ee6024a129932018629d53034504d0c46da28e5b4611b15eafa9eb0aa2b8aa722650275e7cb06882a1a50d28209d7c91f9e2da80ea8036ae35827de07fd73de91e392b3e629270a5d8b129cfb4b52b198c0b04591f9e6402daff5cf9f7812567d03d5314a5d8b1f69461e122693e074a7003aa80d2162e5bb115be20a1d198e0b69cf9f781256784ebe48eaa034862c804fb4c52630b0858a4ba01182e6282d74b42630298ee3,
0xab1fa278844574ce052e8d74c67e16d21add0ef0facf7d86cec487d6187269a36e6d969851798e9f41eddcb6c3b43c0ff6cef86bcaa1056ba04e88ca08ae3df22f7cf9c8604220b8d175e685408832fc6cc02ef704625ba6ec1c38d20e225110926c5e2c36bde360b88c4141420a9f2e1a2da6e8098cca0983300c5e610ddc7ef2d30f787c87ecedc868c21a6e4626120348d1b34450d16d7787c61cfb676e837710f6e44b6adc620dbb6c0f46212e04ed98e3be21b2fc5ac3e608b5f3e7a721a2da335548676c6e837710f8d465817b8dee0dddb9089a89a2e8fcf15c0b391873af61bdf10db74dd83871a41c44a22124d434586feb070e360a1054f950d17ea86c153f5161a1e86f868a0e09803942f16d3975706d18148d0eb12fcaa3de2d62f11721811882da2656d9febf6c9c98059f3086ae35834d3e92e05cf7a478eee35c49eb0cda9762c007f6caaa,
0x25d2e82475d0b82f7193b8cc8c0601c8e08d7002da99c21b35308936995c13ef024bc87d586ac6b87d81fb40f52fa965c05525eb3c58466708822f6859e0b69f61e3817ddc59c011b859e5c30109ed67825f52d31cd127c78408fecf6bdcabc461159e2cf04c5c9a2622f6b5cab271bbe79a209f61e38173e3c22de3ed34c445517b0016298ee3bdc5cae7b04d304c5c402623f689a4b42691718162f1d039384a72690b8002eb15c00ad1645ea134816d21b35308936995c13ef024bc87d09d7d27cce3c7f3f2aa92f9a255921cae279d53485842c62e8450f133816232f47b84d204beabe12d34414c234cb0cdb2d2c09a00b6a7df29741f9610978a611a6933ec2568c485682c336cb50290cb039d2e05d63d74ce05b53ef024bc9590c4cf1e671e1e5551df0fcf65702597dab44f1088ae5700b69591e3b1327de049792fbcf57065552597d,
0x1c73671aea866638ef8553449a62d61f3e7098588eb9ee134c12181088e8cd10588cbf1ee133816d3b8993881ce2188fdb92fa6010c0f1fbccb09369a7df28fc2c2162808f3be743c416c88bb8dd47c08fc0b6899771c41fb9804303bccb09369a7df2f1e188be09ce70e5150c455cb80a05fd79e3aa16118e1a1c680d2f4857588048fc7d9ed12d07f84c72e4277cf1f81622be09e5e931acf2691aba1c09cb8012f8278067ae4e59e0a0b2740420193485700b11573d710d1132ee9a770b690d9a98449b4c3ecfbe44b815704ce1678b80f1e7b4be68195c4f0d71d47ea433445842c708b630bcd080bc455df67ae4479534416d78f3ef024bc87daa95c718fd88d21fb016b0858c5d089ec27b14c626305dee1cec46278058b6a61126d34fa4bc87d7d84ad1890fac9b4d025d1ce973d5170082858d914855a07ecfa81e304751a389d0045c00b9cf54
]
private def stream1_1 : List Nat := [
0x6ac04f2d89b1756c7bb6e311dd81e8bc97e3663c12b458247415dfd8d4cb7623b99f22f710751346c33e240b1b00d840160584ddc40c2083ba4ca4f2843186ba3e44cde933e4a6a5898311e7921322da81405b728e3279444a114b1d03b85b44cbba2a11f8134300d817ef8fde7265849b4d3ecbb0d71d540bcf0d09f559979a83131611358e74b9638b20110500efb3a300462a1392d998985b526626779e79f79699cbc79aa4596353c5d08c4a15c1abe67f3ca2f64b2ea3ecc54ef4f5194818fa9bb7ab011ed6b46d9082720359ac09d78688ef6091de89008828fb3a2b7c9aa0b6aad3ef2d349b11574bd2250f5098d751348072e93578b138974387d9a28c5475e15c20a904c6e66a022b81612372b80b6a7df25f2e01976262c212d35082e5cb1c59008828fb3a2c5465c5b8862b1b1522df64024d405b51f86e83ba2a04c899413066018bcc21bb8fde5a61ef0f90f,
0x18b5de14b1f116d00af8c0abe7227457ce9f6387ddee14818410776dd3760e116d1a884af653827279426bb4ea66bbc28470a2daa6e5b8f3e115b5f7ef18860c6c63e30e0f0efdba0e8cd5a0ad60f68d7c17138f78b68636822daa6e3cc18d8c7d2dab7fb98707877edffa6ddb607d06d5467c22f94b97e1cc0a34acfb9dde822ec70f655c6d18c780d045b4b6c9807fafdb0605b4e52dd371e56ff77c22f827c5c4db18f8c379e41ed580efdbff68336e8cd4a5db678003f6197e0aed4c8fc782fecc46f760c2962daa065ba6e3cadfeed1820dcd9d956dc010633961c7e05b52dd371e56ff75f04f466a1f3530dbb6c0f6cc4bf0c3723c06c2f3ca06311e095a2c123a3fb0abb70827c83f0587a89a27c48163601b0802c0b09bb8818410776dd3749983824fd6b9b28450418c35d2f53360c0b69ab8d608f0b68db1f186e4bea31e03618da353cf281,
0x2cf98447bfdd339f3ef02f48f1c93270a594bb163ed31898f9c08c2f88c4f16135c4c70a582da9f7812527cc53a8a582d05f110e8cd473036a70bb1c794ccd8fbcd8b6f88b6bbbef0facf7d80b6162879b35e336068f3e107b5f46d0f01c28b6b41727c7638f337cd8b7fea99cf9f7cb8186e3d21cb94bfda63131823f3c2e6ee14d701600e5c99554f69523e22da7c741d8e3ccdf362dffaa69f7ca1b8e7b9702e5ca5fed31898f9c08c2f88daf0e4133d2227f1dab140cc70f090585a7d968072a03d465b74ddbd74f82628914032070a278247b20916d3968226ef0facf7d83121f5861ece2d9b78e9f41ed58a079b66e3cf84b6c3b5f01fedcbf1b31419af05727519ab3b81ca16a6739a33e2456dc03a3e432319c8d051ee8acf2c32ed071059a8d402ad9b0ce026e2e0fbb3a1a904ec815f10178545e59a40c2085ba6ec1c28d44257b29c1393ca135d,
0x23cddcb6c3b43c0ff6db9070486a5030e897e2a328baf3616d354d3740cd4dcb7668f2b78bec6ddcfdf2dd08f90f30f6783db901dfb6c19c100da08b6b419b35632b6c9847fac4c5842c534d1e64e0233e92e04f58f4885cdde3ac690c58fd00d05154c89f026393106a16d354db41136c71e66f9b16ffd6262c21628a6e70233ef912e0443f9f337a43972173778f13d2eb1fda2c01a0a32aa9917b01f01d16ac5ae78482e9d3ecb65407a8ca6edeaf8e329c81b5279421900c3192a393191413a7c5022886407c45b536d07bc3eb3d890fac30c5b5b663a0fe6d9b8f3e103b5f7b741d19ab853da1cc05ce4ebada191045fa0d42dad044cf8adb3fdb3d939308d3479cf9f49702f48f1e272961fa90c07320aa39879f36a5d8b1f696a4c6f70e702388fcf6bc4d0dcc89a2b8838ded969a5065b74dd826280f1c32023c2754746eed2cd85b5a0be2b6c,
0x7a83220e5d212f16b345b4d5150c661806c0ef32c14d1e66f9b16efd9a9761ae3aa8186855bc77279e7ccbf0b3ef94b625e052c16d779e79f4fbe5e3cb725e8f54a72a300458c1d1640270a2da9a6e83545429b96ecda0c795bf6f176583773f738e65ba11f21f1a8b9c6baa1998e3be154d9419a24d316b0f9f3b19143521d14e546008ddcd85b4d471039c4313db725f6830c0f1fbccb03cc49a69610b140479c7ac82d0f1c8b23c6ea3e04d0b69aa2a07388621c43dbd06181e3f79960a63cc49a7df29a5f04ee588ab970140bfaea85861a1c680d2f4857588041c7ecf6898c3fc26397213be79a16d2f9c9e78c4ca05701342daa6e5b8f2b61dfef07bcb341135682d42da9ad066db1c799be6c5b1f54d83cac27dca03797032c496678f26ca04d70d6cb05a7b96025fa08b69ba1de1f59efb07d6187b38b66db5b2dd0e3a0fe6d9b,
0x14d8ca0a05cb1f0b161ae4491d1d549d00447047c63e032252c8ee3b9315b1d1700d93110531d7605341d42549642b1e118c8a15555d8052c11eb2a364755170a0893bd18023fd11c788467c0e370a23d64943851458571ae0b6a7d27d2e758994d318b8c5d1615e24988aba172740124598a80abbc270ed415d598c894d718b811f9e5c8c8a3a0311049a3d4dd83a22008411613af3e52104122684cb86603e122c82616d099aa2a1358cc300d817ef8fde726584794ccdf362dcbb27d35c7975502f3c3427d5665f8598ca5966eaa35c5d420114f8b2c6d42daf1fcbbcf3d9b3e5344ff6073fa71053c5d2e8458b8ae05d22df333cb7bd9dcf57d6f51ae27206d9551a035c12c70048b13905199ba29662a1c405ce9464d522511653d637f4513f7bc7437115744a1750f50647edabb1516f928c274ba25c870cb677115d590a0d575514f989988aba250ba8,
0x14d3e924341a4fa5cd7016f2b3e2de39fc3ec3aac210502ed55630449c90c4920087eba2f60770af4c08c57e33d80f8052c6463b8ee489f15b1c1b3001da6399321d974138b0b68921a0d27d2ff60b791d626534c60753cc43a1ee0b092388c4f07516d124341a4fa5fed31898ee317791d6263880af124c455d0b93a008ff091662a02c27177414ed7561e605b5f698c4c7718b8979023f3cb91917b406220934329032dd37609b35fd8a054eee489d300710114ef6e5a9947f44f1c3041903d3b345b4a62527d2ff698c4c616b8c5de486cd222486bf3a55008c4f25c8b0bda1d10e4952718f08b7cc64f51948196e9bb7ae9ec0489f2d7c47513af30df94cf9048c645b4d47589a3d4db37cd8b63ea9a7d24868349f4b9ae02de567b120e75644fbec764c64fd4862c82858c5d16149f4bcc61ee116c462491616d6520727d2ff69f1d626,
0x3341850161d75e1080d384404c44180cc8828b68f51948197aa7313286648745b527a9b5c48cc6f7085f9d2e274011577b2b90d7a61c722c484057ec62b09c5dd053b5d583a8b69a8eb1347a9b66f9b16c7d5359f3ea18d71166b05b2d2c0250693eeb8b4793121f5873ab239d2e9f7da5699481f0a82858f554849c7ec01157666239d108ca59c63e03231dca9ddc963a2e098882b34185fc47521011013109d833270a275e1eb7aa7320e86641d45b52ee729a63048bdc21727401157571c722c484057ec62b09c5dd053b5d59c28b69a8eb1347a9b66f9b16c7d534fa8635c058941a4ff2b3e978b45421817ef8e7f0fb0eab0841448005daaac60893a008f6073d3023e178c2bbd80f8052c6463b8ee489f15b1c1b3001da6399321d974138b0b6a63188ab90d98ee385c5c08938578023fc24598a80b09c5dd053b5d583a8b69a8eb1347a9b66f9b16c7d,
0x17c139b007d36edb8c643be3f79f41308f06837c6518a13c01af00d0e89057d243a2da6aa6e3d8b8ea3e8c632c1f41308b6dad60f826dbe12032cc7516d5371e96d5bfdf1730f679f41e1dfb682be12478dd03359ba16ee46a3851d691145e18060ea2da7aa3f53c88c34a0e863a88b14c5bb8123c3ce41e70a2da83c3bf6e7cbe43dbb8dd08b2ca2431488a3eba0a22c5318122cf22c2da6a3ac4d1ea6d9be6c5b1f6cf534fbe486250635c49e168b5d6d6cb45a258082c5421817ec343c71d78cc4c58420a39d2e9006aab19f01ec04e485918023330a591dc7b54eee489de9831d8e8b82621daeab34185017158761c0ebc34c1a80d389fc82671ad42da6a3ac4d1ea6d9be6c5b1f54d67cfa8635c459ac16cb4b00941a4fbae2d1e5c2f8e3ab131610828e74bb5558c9c90c011576661fabebd9d1ca18ca58b00e31f01918ee54eee489ec745c131105,
0xddcfdd908dd08aa1ce0430a8a504c19844c3619db0e6119cc77d754dc067e6771743fc398ab39476778aa33444203985b4d43a9d6268f536cdf362d8faa69f7c90c4a0d27c8f3e785e916a16d350eb0ec8f0f68fd9ef23ca666f9b16e7df225a1fcf0b8a2f0f0300c7a04f875162ef84fedadbe7d01dc07c7bc16d3543b23c1d4d803e8b66df36cdc7b177c25b6d6cb74318c7d01af3bc067d66cf8e6e41df343106173da0b68756a09d7c87c3add06ee4799be6c5b1f54d3ef912d0cf31f3fae28c3a2cc6430f543cc0b4309d8911659e3d50513320b697c138ead50ec799be6c5b1f54d3ef91233278fa19e622a138fcfeb8a30e8b6892f827e052362e55243019e60548a62f54d0c43ab37cd8b70c0564702f483320b68271d5ab17875fb0b7f7be33278fde45df18cb0f061d16d0eb0c07d6187f68c61d92dbca36c033320b6b17,
0x28d2180a7d6cda9b88745b40dd5038ab8a5f04e49e987b48751706a85b4690c12b07dc934a19cea8a17d05241b44970e8b681d14be09c93d332749c6e036c1e61b3d2bbb7abebc9a680cf86aa6e1080206c2745c05b4690c1080be8674c61369969044ac26e2bd2921b2ab4364505c83449a8b810374690c34b5f44da84010363c81e624507982da8a5f04e49e99fc9f28ac3a32f4aeedea5ba680861d68a7b1881c13c3b05c83449b0e8b6a297c13927a61ed02da348610efdbb6a7813b09caf27dc674c61ceaa921d13081838b39f70450c2842ee0f8024de0e1329ef05b5284d74c6114be09c93d30f694690c21d4e5428a981ce43a22201ca9b9ed05284a775d31843a9b85b469ce2535044a23ad8745accf2999ce05284a742799536029c9a3cf5b05c4d04a202d366538745b59de2edc0cb467043b0e611de1d45b487af8276aaaccb4a9b96e3cade2ec7c,
0x9457540e2ae0311413bd3089a9da7c54990ef436465e95ddbd5f52dc860a98a69c8d00798c3459fa719d50044881b09cf688b8a34860a9afa139e752b9a59760d916d2f89457546414f60073ae889570188a09de988bc3da22e02da34861b19b2449313d51276d24e4db2843e028235da74e70448b697d1413927a603a031546414f6075d1145e1570e8d00892245b40d84e0e45c10c28d5f128ac6e036c3650804c4d2cf806c8b6a297c13927a603a2b45e22e08614685a7b4fe515d8fd51276d24e4db2843e028235da74e71b188fb89d43181f013d9420929b81245b432f4aeedeafa96f4690c117836a4fd6ca11410630d769d39c22f049c84dc1aa8bc10360e09cf688b80b68d2181b28404ac1f724d6779d4a82870894e52a844881b24e4da3cc5f4210040ec9d271b61b23cc3645b40e80c551566414f6075d11d8e297c13927a621021d197a5776f57d4b7
]
private def stream1_2 : List Nat := [
0xade2eddcfdc2cdd03b61cc043faeaa610cfcc745d0ab7c6242448b697c13b5196939afd0a8a35e1fa44e592cd0bec0da9e39248e2baa934d9845618e613da1ec1a8c9a2da6ad23209dcd7e85451af0755f087a636a12227c7ef24754534365ed0f60d44d185edc8787462791345848912ca255053416d19691ba4510b9b22da32d27b0156b1839114ac4916d356939afd8a5f04e64146bc1d443d31b5093d30fd7d83121f58fa421ec328561071cc2aa5d0860174d21ed0f602ad678eb8232a8745118ae27844c3a7b445c05b4690c20b09ed7b269b20d892d393211c84c43e0696699760a6865aef05d224495844cbb08e4104e0e45c51bb1a390989ea8925d84ae27038912449584f617611c82c9d274e06c62da8a5f04e49e99fc9f38a9b26c8b6ba5bd51305b90c21d104e7b445c05b4690c20b09ec7b5ec9a29a6c389e4d3705d83645b4be,
0x43e41d2655c0081b7cf4b2ec4da95c5b6099de75438f9881b2f7d948a2d615485d89b52b8aa41036aa447a0aaaa412ea4f450e2a02675ac081b4e05aa93447a13d15482e342d2b642a8acca13816abaa5d84dc17beca4512684f455225026775445d849a4a51e48934116bdaa8717705185520b697c904251555e784ef4c5ac1ea32f4b7abeb3282dc1be3554953b4eef447c2ca12202ebc91200a80b549e890847c081b2f7d950424536d1b52588f8175e48aa847c0b1c7b457015b02de3554953b4f8abbd01b2cd650910175e489005405aa4f44842d6044eccfcea9e1650206cbdf657d095c50424509d99c6d94a2a005d2cc5c685a56cd8d5490a8da0dca10c61aed3a73894cbd05d847c2a904738f64e7024de0d1f2ab80456c0b78d4e017a0bb09b82f7d948a24b1270ac45520ceaa4113b33a4d12702d769d49c24b04ab45522ea09899d31873aaa448a0911f463181824105b48784f4dcb71e,
0x10e4ae9d28c060fd82daaad8f8c848aa196958676c8748e7f88ba33f3eb3ac128ac894223d7091b721b10882da32d24826a20b9122da6a3209d7ce6d0cf31eb8a258bd51cc2da6a737b63a85112e616d35695fba08ea2da7335694511256c1d7178f29a9b36a1122da6a8a2b6696423a9b507516d1912365ea92a82b60b6b210b35453f687af82732d2a6e5b8f2b6ddc1d7fbfddba1be3b60867309847d7558e67e45d1f18909ca097666cae2b741d45b51465a4449fa90c426d42456c935ed0f608761570b9a36e47c4c224cb1aba27913458489177b1cfac47c0b6b48ca28893f62136a124850f5f04f55e7f8efb06243eb087b0c2c7306e8659bb871a410178740e608f38d17462b9a01af8e47c2a915c056c0b78d7557018abbd0cc00da5716b0f9daa5d847a15b047a9bab8055209d135fc72b605bc6baab80374cc0aa45b63aa2,
0x19029d544143055386a8d02840b6a28ca1df67a6246fb4aa8764d95042fea8b68cb4a834b342c19b50912705b4d5a483cbf628fd35e398cb2c50be129762c3ef0433984f81da65864d54af436a1229a15b254926bd8217346dd018430539d198e279de1f5867f0d65171d29bb070d6440e80c05b469ca430d66a769f152643bd15306e795046da49ce75651a5bbbac8b681b5f430d3a51ec0f505312c68049c16d10c0e5a342d250e8ac7c0e80c53a28ca1745e14215c89eeb3ea9abb6a100938a00327591037a5a750a18630e77d555a2fa0a4836892fd51036b285f475b36a6e15c82daa34943a2bfe51524e1f7108850831873bacc501588b394205b692726d9422820f81aed3a73824e093707dc1b4c612844220b69ccd465a54dcb71e56f177c27ee66b365ba17d01067044a504fd856c91a5e2a8ae283c41e0b68834aaad8f8c848aa6921127c70b140fd8ae4,
0x7fc5c3ea8b6b177d878fde93128a2b652ec589f7aa0ed3196942f6e344554a80497b00cbd2beab4688172bc89e40610291204163a2ee9bb7aa1810f104a100d102da62c45123285edd8bbec3c7ef498ad94bcfbd50769b49233981430497b02d1a205caf227901840a4481058e8949065e95dd7d4ddbd6094201a204ebc3441a60372920b6b48e604a7cfb0f1e292362c1942f6ec5fbd26a5fd507698a18b7c7fc53a63292322694197a5775f5374981d1ac704816840a66cd7f62815393403546a14305a79422288640a7551084016d19692d0164949080d111a88cc29c98022601251d5849416d039ff14e8a24650bcfbbd8bc4d227188c4810586a931065e95dd376f57c4a4827c6a777244e9807c4586a2e2d94e498822621aaeac354586c6f6cdb22da8a24650b83b1793699f61de3471989a406065e95dd7d7117469c81489020b0dd826f5d3ca11144,
0x3791fbaad8f9fdb7b1f40b1efa359de1f23e11162415711c05dee08c495474a6ebba87c34409f08219cc16193552c6af4434fc8f889e13005b4d536f6c758a0a7edcd5599695372dc795bc5df08c7cfeff70b6439633599909be7d04550ec9acc38ed895c6b0e16f63790e8955eab66f602b66b228c51190e20a1d7177aa2daaad8f8c848aa691fe22e8cfcfaceb07442456c4862b38c89d645b4e66aaaccb4b590a5ae2a06c086243329b6e819acd23c79bb8fa038e62ec7c64c46a07c95d0cd9419a24d3105038bae86cac66c2da7335196920f2fd35e451fbace2efb0f1c939a6931b50915b3d54b55898095c4754f68935ec12a88acd1a73da031ac8b6b837d8778cb4a4729a0168142600224e80213005b4b1a051f61de32d259645682c64651b8c17e71a24c02600a1df67da14d05b51456c258bc9b4cfb0ef78f4bb161f785349f03bd5344023a8a05263,
0x171bd80e389e13aa8a18b8868e1c8ee8cd287a8cbd2bea6ec121acf34cfb24c08a02a20a77b65086186a54d93a89e3860832029011e03a89d51d04c0159afec5027914f3ecbc7ec8aa726806a8d40d45b4d536f6c750a8ad6748fd884da856c485cc6416260658e33441a61634351198c1787425771f38d19a01afde1f23e159855e533e55261aae0e372916d0224a1d15d50fbbda51464f704622467a8cbd2beb3285521bb7a837070e35129f2a052a769dde99492a06802a8da8285942401210bae5222f7d950420a05c9a71068034010368285942441e49aea0b13982aa4217527a65219e5229e4b95542b017541608bdf65348a045040d00b91b53e09c4b5505023600aa36a4fd6ca10c61aed3a7385002820b92f53340a093809c82541b005b5559969357268aa43a120888c62eba39ecad434c0b6a6cd5a5ed8eb15ac9fa90854426d42b6193982c4c0cb1c756,
0x2224b29545ea9367ec2d909b529b96e3cadbe118f9fdfee664126fa3f82e8104d85b4d465109e63438a85d8c4829eb9a4f708c51173556f689b05b213ac1b53eba6e3cf8463e33f2cd9664245d1f407288aa242ebbe30e1ca45b4d465109e63438a85c9693dc029cd55cd8d787e9b5093930cd85b54dc79f08c7c6e8199bb827c6a1bb9b0b69ccd55599694dbdb1d42a2b593f521884da848ad994e2efb0f1fbd3ad58a18f607a83d70e3aa4b4ae22334453a5180c45322688e0721b15a46b1b571546f50d132baf0f5197a544822321214cc3257c22a1a81952b4c009948844eac46032aca8b6a030ef0fe46d88b44c815a6a016d5ba02132baf0f5e9512088c6f5bd14ca6a034e22626514c60bc3a39d2689e2c6869a205b58b99691a61634351189a02e6894305b4fb0ef78f8b854515b0944290996952ec5810e5512658d0d89a323289a358c04263,
0x11ea6efd8a36a218949f4b85193120e79f1d93ed0e65759482022f5c8924af88c9963654527c3a2e3934d21633dd0d046248ca8b69ab49cc7589a3d4ddfb147e85191af32c50c42862527bef27c73c326cfceb0c8462116d451293e979f3d321c0e32d29961d10ce9a1916b3f0fa2ff89945f3c9435916d451293e979f3d321ddef1c1c1465a531bdc21d171ac3269a41fc2031104277cf36c45632620cbd2beaee9bb94c322ca6a777244e980ca4504cf34ce9f14432053aa88ca4512489e5ba6c2da731d6268f536d5a57e851af0a13291a1b52619061a8c1aa34e9458c7cc34c1af2608fe4422da6a32d2887433cc39a2a6d0be2e4a3d4d9fa6d46874c21b985b4d465109e634373695fb0c47a06834dcb6dd03359a7dedc795b6ee1c73f78d42570af707aa4b81cc2da6a32884f31a1b9aabd20a8a7ae3dc217,
0xe8a67782a249363465486945a7fc0cbd2beaee9ba4be52b429074cc19422da6ad2731d6268f5377ec50519442cac32509236a4c2a687443515188442691e32b164bad9516d442d5a4e63ac4d1ea6efd8a0a328649318da8f609854d209a621a8704145e1284d78fe1422674e398c860d74263d423165450bfcf48c322da6ad2731d6268f5377ec519443909b5094326cfcf08ae331c422da8672ce63ac4d1ea6dab4a21c84da8490d7ec51fa9085828c8e334c2c686a228207b843a12bb8c919a04d23bc6bab309d0e3de1916d3569398eb1347a9bbf62a21c84da886252785194326cfcf2a8dc62490c8b69ab49cc7589a3d4ddfb1510e426d4431293e973f5210b0555664caf8fde864939acfc3e8bd41eb9289af018c451cb1b57268aa4aedec3227b843a161934d963c449382da6ad2731d626,
0x9f49a51ef78f58922b1a1a098832f4afabba6ee53328b681d3e934a3def1cd198627848ac6868d6465e95f5774ddca759122e0d486848df5916d398eb1347a9b885f61e3b5695fb14146532a98da8868a649f3485aa6663946317a82d089c08bff29916d3569398eb1347a9bbf62a65531b510d27d2e641510c5326907ea42fb0ef78f0bfcfacc3a162171c9963434918924da020878344358723969ec0719e109734a1ea32f4afa9ba4c0826798a0533ecbdaa888a21861a95362d0b69cc7589a3d4dc42fb0f1dab4afd8a3f428c8d78509b510d14c93e6914bbef27c0e7a643a658742c42e324e138117fe4ca2da9369451903a7cf4c874caf700a8a64d224fef7ceb588ac730bd81ff0494262484065e95f5774ddca50bb74a306888d446614e49c16d6230e074fbbde39a252480221a065e95f5774ddca66116d49b4a28c9ee10e,
0xc61ae8f913333e4a69347a5cc2a9d27e548e8d8426613d30add26d33b6d84e546d948498509bbb4c276db08980904593a4ea38e55b092616d356919398eb1347a9bbf42a2a217d84999586491b514d20e9a1d10d4145e154603112c7b350b69cc7589a3d4dc42fb06ad2bf428ca4c498d24036a49814d20e9a1a8a8ca34e80c44b1ed2616d3569398eb1347a9bbf628ca4c6cfcf08ee2b8a0824c2da731d6268f53710bec3c76ad2bf628fd0a325a6e834375b760da91648d421a2993481a249a99f8663930b69cc7589a3d4dc42fb0f1d6aeb8b23741bb11a86a32d2bf42a28fd684da8868a64d2068956ef42ff3ca30e84ad62171c992c90ac68692313c930b6a4c65f3c542e15348686ad1ea6df61de35e3f012dc1c56534d652c27fe37634416d49bbc1465acbd826589e622b1925242034446a2330a7d645b40e
]
private def stream1_3 : List Nat := [
0x34d9ba2934d5a1343a6c1620995ead0a0a09b9091a116381c8e08dcc23b48824116d51bc8ca9b8f4b6adfeee1470c46f2310d413afa2c9e7c9f61ae122b66046d068ec563ac7bdcc8338ffdeed6136f7b5a00aecf0b6cfbb45d1b70f80f23cd78161f10c381815a1b397db601c39b0c99cc40c2085baee9bba6cde0e0888337394852d20a65205a548e929a720bb1d6a76105126154fb1a422dad847c56809d5c172bcba673259a148650929e7aac8e80bd05d8885f350e2a6938eb5cc2da69cc5815de81e76dc60d845ee93234cc0e5b422da0164506e1b76dc60d845eda11f1f1f74e4a52aaa12c2da9424a63a01f244369fcb9ba880cc00694c07d8a1c54413a9088bb05e86745d19d289108b6aa7c9f6394f3d015454ae0369ec9b4cb7cfe547e0ba920a95cc2af7dd4446985b5262061042dd774ddd3399db71836117b72e4c2dab740a02c27284,
0x1f23032290f08930b69d79a6fca4503360c104c8b43933e3d32841d00f9146869ed2628b6a8de4654dc7a5b56ff76a1a907737c4399738eeba55d8ae830cec811ac275a7a31919c66034d2db6e045a22f06de76cc466434e1639819b90e357776e683460583dd7b9d1b48dc31e7e05aa1dc191ac6f63791fd86290308206edbb9be9bf299a8a4af4848f4ccb0280a3ec77081b66837b1b70824026514a11401928f90ed8ce290f081f609d79a6fca4503360c104c8b4397a7591a2516b3bc71e28ab83145b402c8aa2b2634416d0e83251f228d359154e53bbc13f0f48b697394dc79f11e4652dab7fbb54fb617c00c350bf70d1ba4eb66045a1988b479c81240b311ba45b5e1ffb18c36edbba45b4b9ca6e3cf88f23296d5bfdda87c70987b0be03c3186a13adfb8cc03462d0cc45a3ce409205988bb85b430ad3fb1dc40c3773744409ab426874d1360b0ee16d2d1030dd,
0xb71f83619f48bcadcaf2bb99569f458141b86db0965bb6d082a068eee16d4fb61e56509aed3a3a0654bd33e28c25399cbd110ca21501d6ab2a9b2a25f64e93bb9dc282e41a13717e72a2a9edcee4dee594ebdf74cf8a00654c96222f31330f2429852a4745de3b843e234cd2dee5773b85b5f680b228370db612cb76da10540d1e45154f29d7bee99f239500192cab111dcb3e7be9a7217b025dc2da3186ba3a050a32a26222f316799db55343b85b5e4654dc7a5b56ff7a3499fb0b7f781efb7b30cfb8e04985b4654dc7a5b56ff79319acc6e468c6f7b39f71c0930b6a8de4654dc7a5b56ff76a933bb6739c7d18c9f46b2db5741d91bd86d9d69efb3791639819b91980d345ce0c3ddb9a2a15b45a22f0fec1eebc719ca1f10cc466434e2dd88c6d2370c79a3c65a81f820b81650ee0c99605014c52061040ddb7737d37e53351495ebd2a009421720ed,
0x24c2daf2a6e3d2dab7fbb851c311bc8c43549b417965cfedcf88c3561c8319cdcdb819db6641b592cf88ba5cd2616d1186a416b2c32b9a33ef2325f4593cf5c2456cf06606c36e1f1d701875cfc07c4ff55c6def65688165b67db601c380791ed9cbeddc049030820ee9bb6ee9921cdd1110709152c66e7302a65253a548e85d84e42763ad4142585b4461af2b71f83619f72b72bcba60252cc4b4fa2c0a0dc36d8476ecb68468e5400245b53ed87959424a63a01f2176221627373303e6a1c2766749c2a03ad565410c48ad394cbb02fc6e5400f9a8726749c4521896245b553e4e93ec729e7a02a5701b32e6d7cc5d49c28c00916d2badcee2061041dd376dd0264581405325dc206e1b6c23b6d0846e4514a10c61aed3a9999f2532f4442c5aa016732446ebbb53a4fb1d7a67c4dc6daa00324094e419a9844e811d009152a04ca61db0245b4461af2,
0x6d8edb98122da9379195371e96d5bfdda88c3520a59dc61bcb231820db7b99b7b6c84dc89616d351186a41a6e3d07877edbb9f1174b99dc233599a30ee16d351186a41a069b8f4999a8cd867045b22e1e4652dab7fbb851c311bc8c42fa2c915ed8ac666cf737ba1c9198020ac275e82f2c7f633c257f6edcce41f1a3fe9f10fc0b683c015a0dbdedd1b6cfb81601e47b601c38d9cbeddc049030820ee9bb6ee9b3744441c245484cdce60501532929d2a4742ec27213b1d6a0a12c2da32a6e3d2dab7fbb549ba1db643159b917c6ddb718c30f679f11a811ab0e41875d32616d79195371e96d5bfddaa4cb5d02c98d9ee793ce76500fa319469f46b22b9160b6dbd8f7836dbc8b0b5ac158e606fec95dfb9b9be215dddb9a02d6e345949c67340b07baf31415d06e43f04171b48dc31e75a79c1943b301a691688bc3321a7132c0a0298a40c774ddcdd100420,
0x6dbad2bbfa13124e0b68ca9b8f4b6adfef46657c9897ee11d159d9e3196d9b7819bf02dc637218a6695d59150234ac98aac8aa12b38281b2a27455c7b023a08b135e058f0f38f8862888d46b9e8c2da93793548a765b0da4407443ac303d09cc24516d49bc8ca9b8f4b6adfef1886ace7a1db68b159b6beb6df1118c4718607bcd24f8df41064516d79352e67584b223509c79c8b6bc8ca9b8f4b6adfeed526ce767b9e31946b6cdbd17039156d2616db2137268a2daf23262703a842c719b9351334af228b6bc88d408d48374ab39c8959bb7432bab22daf262657b3658e48ac8b5104723ba45b5e46410a8381b122daf2a6e3d2dab7fbc6224c96446e16be646b5b26194110c8ae4985b5e46479c3d635f29c9616d79195371e96d5bfddaa4c96d9ee78c651841b6cdb024dc88185a4c2,
0x14691c64264347e0744d7a725722ffa75fe99811647c4038c33b27da4516d499cbca9b8f4b6adfef4691c3516376e8657b70d1f81d135e9c95e43d63236edb8c618607cf9be80e7ba319d77c445721d1088b23281980b59d6419cc0ad1dd8f71b48dc3832452025ba5ba2614d91450e074faddcaa9af2b9b0584f63daf513090c8a2e0fb76d1b5534de46aeca7424516d34f02aa6e10914464ca105c0630d769d4cc5c02da72a6e3d2dab7fbd1bc9a8eb1b9ae750b18e37963cd1118c41cf7c75fec588b6a9b8f4b6adfef46f2326a655592c5b5625fb9a8caedd06ea37710f91e49a45930aedd0bf7257d45b511c6b9fa3228b6a9b8f4b6adfef46323b2da440818d6f7b39f71c05645b54dc7a5b56ff7a348ad464caf9127189565fb875823a05898035b3dcf18cb6cdb37e1b9041334ae58a627d42c4462cae66b37064c015dba1,
0x190b351a80fe83983f519c04d9d6fa6069191c45b22e0fbb3008367233a1a91164cee07a73700e92b28c578ce46828f91f9c7643e46565da0e3e2766ceebbf302943395376dd83848a2da1f53a912123cb469272752021bb6ea7211088941b5272da173284d769d4cd52051028609a182a16d27516d10b08096e96f1a8b6887040482810e049ebba1b92705b52672a6e3d2dab7fbd1bc9aa4524e312758a842c3abcb1e680e88e3c2fd4334af1ac8a203318e503a8b6a9b8f4b6adfeef2c79a4f81d167c446a2da93395371e96d5bfde8de464d458ddba1db75b2195dfa8fe891c5ba351a915fb87c864c2d7228b6a9b8f4b6adfef466a9316376e8657b779193948e2351a3f048ae8e77509aedb86e01cc29d19c3ad2b3b233001d1647c448a2da72fde311b3dcf0f003319af855d392bfb038ec91a8b69aa4c58ddba195edce5e54dc7a5b56ff7,
0x16d9b6e5c6732ba0dc8b4b42da32b95e59c5ddfefbb1ca735ebf7ede6ffd877a6c732331060cf476ee92b0280aa002123bc239136117b2f276bf8254499450412a42416d3e42452065caebc82e09b2289ddeee6e8881364512293b7d35dc2da1047c75a7969980d348d645a22f0dec66434e1bc932bfb205016717710308206edbb9be9bf299a8a4af5e91f62d09d79a6fca4503360c104cd64399423d2ee11092e545276fa6ce22da727d5371e96d5bfde8d3e773e43cf66c3350b116d5371e96d5bfde8de464d5819b7e6b6dd1918c30e4c2daa6e3d2dab7fbd1bc9aa4ce522962b63ac5dba13981d6fa6604592479748af110f85f42da917ca9b8f3516376e85b595f3bcc6e96dc1622da9164ce54dc7a5b56ff7a3794621a8eb120c2c6a16be4e23ac3d0b116d499ca9b8f4b6adfef46f2326a914ecb61b5827583a25dba1,
0x1c995f2624b17ee0fb08e8588b68ca9b8f4b6adfee35c6d9ce0118c36edb2600b69c898062bf72bff6dd0b36f9ba8ddc39221f40fe714c1447d82730391c34b748a60a3dc8b6a9b8f4b6adfef46f232c0e4c6d83adb30e3192616d355371e96d5bfde8cc4993932afa7ce796e7c67349bbb1ee368b4dd0b33751bb872443d6bf0d9403e8ae3de0b116d5371e96d5bfde8ddd8f71b47345798f8dc3e9f38e5c673193532afdc23a793851c311bc8c44ae68c530d78163601c39ce3e21f829ce0ca1cb130de583e8c6082794b6fcf36d06922c6b1bd8de47f6472b4fdfb7fd8771cc8cc67a3b6d7ddaf6101a6fca450ee4818eedba4ac0a028fb16843ec5003bc07d82da1f0d135983014a4ec9422cef14795dc902ab03b97080b229f722daa9dde11445003c20a51d20b319a8b25d2945b4ee2063af2099a6b6a21a26b34593b04b3bc71e28ab87945b46518c,
0x81467222735f23916d5371e96d5bfde8cb61b2b2f90728b61d119c0cd44b0b69f54dc7a5b56ff7a37919353e72cc965a03318b1bb759f213e30cec918c8ce7dadb6e02566de76b207ee2236611d6075a84b113cb1e680e5a16d59a9b8f3e9f392dab7fbd18ca310d4caad5db6dd67ee456fe847256889eb12d48a585b4d4654dc7a5b56ff7a332b667d3e72310c4e72fdcee48e895a23189eb0d7785685b54dc79f4f9c96d5bfde8c64e1470c46f2310d4e4ca9301cc58ddb6dd67ee456f907f411d17d3e8b61c261bcb19c118c66a5b7219d30dbeedcd1998f75e444918da46e18f81440e0f88d1e576bb6ad8070e262e0ca1ecdeed7ab51cc20203d348a1e69d69e66034d22d117866434e265814052865985b450c2062800848ef028608e183014a3caf2f49090a1821f64a10a52945b43a0c95458a349747d82da7d1301a8ca9b8f4b6adfef46,
0x3715c60510f46a32a332a450f2235ccf7c8ae7d994061ad73e3941c90416b5e62ba6374d985b4d4654dc7a5b56ff7a332afa2287959a4c758eec2c3dc6d3b14ad513d672e88c985d8bdf3ed0e3c07622db75b215963fa0dd6616d35195371e96d5bfde8ccabe88a16693776161ee369d891a510a379737722fd83e833619a926111d0a81468b6bc8ca9b8f4b6adfee35c6d9cdf918c36edb234502c81446254010ba5cd1944040e472dd1711c8f622da6a32a6e3d2dab7fbd19957d793df22b8ca05ace51c6392359f1013afacc3efb41778cbbb14325985b54dc7a2c8cc03ad7c13b5194b6adfef46655f4450f230d6d082b66d4c44457b30b6a9b8f4b6adfef46f2328c4353e92cf9cb3472510725a03318b1eb3e427c1398676491e7d8f999cbe85b445032655fb9a8e732bb991c661a86414405766248a02f4431
]
private def stream1_4 : List Nat := [
0x84571acca390c3e85b4fa6aa6e3d2dab7fbd188a1e465267ce599c9680cc62c7acf90aee7c709867648c67dadb4acdb544e00b781a930b6a9b8f499f38faf296d5bfdecd08ee2b8c0a1cc0e2604080a390c5985b54dc7a4cf9c7d793559bb9473981d1593016e9b65cd51b30b69a8ca9b8f4b6adfef466564cfa228662344c08a66ce95c6278ca23eb31eb2d7b86cc228851b6681640a0f1944f89988b69b11c5fb07d066c3352cc2da7d355371e96d5bfde8c450f2933959ba1db75b21ec6115c4a315f319309fa8fe8377622da93393ea9b8f4b6adfef46f26a2c4eb0f2c79a5ceb5508d3df22b9f68732816b392359f111646601d682ae6f5a412cc2da7d355371e96d5bfde8c450f2326564cb8a63663ac2e616cc643123c15d8a0dd0415ba92612e3d0f5b2115dfd9a89bb974c45b54dc7a5b56ff77d49a11,
0x36c6623a51b2bb5f1b01ce315a3e847d18c82f2b8845b6be104db85f3118a12e16ba0594073c5722c0ca8ee7030b50675a79980d348b445e1990d381c73116d1c10e40166f278381b7b10d1ac39c9702da75e1030ddcdc62821f7ca42022019a3144407729ef722834dd8dc62821f539100eec6e589e22c86c26d6988ee45b402b632841643b93f14c00b205b4ef0fe52a1b59e22da5f0fa9dddb9a07baf46d2370c7b6ae0ca1fdd33e57b32a20005cf5dd75e46ff299b16962d88b2062838ca11dc9f8a60071114eef04fe27c09703889e97968b6c45b43a01f20ec0d32c45b53e83ce70ee81f6ce09988b6b48c3d9e0fa043b3827b7d08b6b4a9b8f4b6adfef26eae36cf0ec1f7d8c17bc5985b54dc7a5b56ff7733df22b9f6650186b5c1e1dfb670420cc1930b6a9b8f4b6adfeed5e5462283ea4c765b0dac15652d5db91d60e89d0e42730ec581,
0x61a55aaeccfcea9c12818ec1a2dafe68506f1b32e9513d2f2f72628b688806696b111506ec609228601f6236b98a9ec7b5e8bf08d53405a54af85ea52b3bc71255442ab3a94a443e062d8583553094ad2a705307529489b08bdb3431b4c047b1848ee45345b40295f07c0a69031329f8d2b29b0ac5aef1e394a8b687c03a05356778e24aa88b4fa95344c5b0b06a8c15d99f9d0ad4e05f83b6edc7534956bb91280a68a8b9420f61355e615f05b553ff342af78dc7b1848468b69117a5e5ee73d2f5b926000ad88e807c0c5b0b0698aa982065ba94a651480d88d6cc516d00ab2912132929fe30689b08bdb0009802da795e91d00f81429b4ad2a8cea42b2fc1dabb84fc1320c510e3c599125d575561dc88bf076dda9f01c45b5a54dc7a5b56ff7cc6ec10a8260a0781998034341b6785e191f2c795923988b6b4995b37cf4dc7a5b56ff78c443921d8fdc,
0xaae04ab3b63998511d60e6086b70b69f5f3d371e6afd0f917cae2e8cfcfad953ac207263325601ca3ae43547ae16d5371e96d5bfdcc3d9e0f0efdbe0cac6620ffdfd7e85b4faf9e9b8f4b6adfeed50e887243b251a7158cd11c4061ae8105a74441aa68cfa16e7445b54dc7a5b56ff7d2cc7eb67c33f22e894f571b678760f8c145f3116d695371e96d5bfdd29305171f187b3c1f40877ed907c19592916d5371e96d5bfde1c856333f73a195df003e344275f7aecf04a45b5a5f3d371e96d5bfddc28e188de462195b3663d5c6d9ee78761563ebb042a09828bbde0df8b2040e2b9c09999410bc9f0c9ce01ad788922719d69e2a05ae860445980d346c0387062934881c45a22f05ac3348807bb321a70949ba660f74c54f63d17e52ac2ace39c495558a1c5773116d39b06b0acd062c051f015f18513b91de829b9a24e027b3892fc1da9a4,
0x1f5e55533f0e51174e05f0127fe22daa6e3d2dab7fbdce758e04e73a246b1bc8dec2645b4666a2b3ebe7cc75ce8982a084376a6e3d2dab7fbc6230d6e207eb67e45d1f008b84ebe1f3e31bc8de86f642f0c9db2c3c3ce358f1cdf0572410912ae4100bd5682f2c87a7b6d80ff6ab6424563ab1f01329ec7a3a8036101e685a729153f16c20d617fe222dd1304301d40b687cbe09e0d0360f0169ca4542184163a5777cdfc5b083585e4c8b697c3e4821f217fe22e0fb46d267a76043163a8fc45b493ff2d841ad2f9e6887745410c20d119a268ee8a82180f805b54dc7a5b56ff78c443a21c928d38ccd7c10e1e1867445b4d4facc5d1bb042a0983ae616409c1fb7a0c542f0c922b1eb85b4d4e8dd821504c1d73ea9b8f4b6adfee66616e78a85e4f864e77c42c67092395b0a2da333515a9b8f4b6adfef6efac8167e1067248ba7b6f80d0427,
0x6d8ccc2ba210a8260e3a29928b2228dc78e16d5371e96d5bfdf0d6efaea99f901c5d129f008b84f8e3b66385b5ae7d5371e6ad23461c810a826f840fa9aa094b552300688b5cfaf9dab6c563366314c94591146e338c61346573445b456b319b4a9b8f3e725b56ff7a07ab31187bb92e3f73a195dbf8474a347c3df3a2111b482c415f1c82456f246b1bd9988b6ba8cdb6d2a6e3d2dab7fba53174d859f861fd718cb6cdbc0c03436622da7d7cf4dc7a5b56ff78c435663ae746ec10a83f8c5606dce4ce555156f604747f12b2a0539af9ae16d7e315af9f5f3b5663ae744c150421bb5371e96d5bfdf0c72fd640b3f22e8f8045f2c3e0352a1938d633f6223eda57a0a3aa8ab0345b477037241fed876068a2b40ce609596864e358d114ad1d0e7be1ca2da7d7ced598eb9d1506ed4dc7a5b56ff72b19bf1b9c99,
0x46b11c76c3445b528fd6cfc8ba22e3e3fc2fa478f806e8659ba871fa3a882f2888eb16e43658f3071fa3a882f288b6a9b8f4b6adfef1888e5f50e860fe17effbdf4730f301f5c26a7d63bf456b30c30e87ee7a36616d199ab6cfac77ea9b8f4b6adfef1888e6cd73c3c099aaca7b06a31f4b30b68ccd5b67d63bf54dc7a5b56ff78c44736efac8167e45d1f0013c591f18cc06f2798eb6f449a798bcea963c461e96616d5371e96d5bfde3111cfe861a86ccfdcce7f42dad7695371e96d5bfdff573ece3e8c65b66da07f5d533f21d917430517fd08610b306208b6bab5da54dc7841084c140ff5f58f99f88bc5d3f42daeaa075da50ec60fdbd06a8413aa32b2681045b54dc7a5b56ff78c4473b62b59b394061c6ced709f54dc7be7d73e70d1c74568e4ae51a744631c2daa6e3d2dab7fbeb9f3868ad3ebe76a,
0x39695371e96d5bfdcac66937571b671f4633ed6dbdf1ef06d838c180cf3604dc73c382358de46f63022daf9d51377230bb3519b0fec4282836616d3ea9b8f4b6adfeffa72b343a21d98ef858d11c5afd0b6acdfa72254dc7a5b56ff76abb042a0982758fad9f917445c7c7f85f3e0251cef2cdb86e03e72338b470d86c68a37e5985b4e44a9b8f4b6adfee3abcd16a1cf7c9445b566fd393ea9b8f4b6adfef0e887631b415af6e238fd4a76385b5fa7224faa6e3d2dab7fbb56d8ac661d7417962d7b711c7be3e222b916465033016b3ace0882842b1ae770d985b4faa6e3d2dab7fbc621ab1d1cfeacdaebb28328dcf0f0267ebcaaa67e4d21ec117488a7a2ceb8ff42dac7353ebf566d7182a084376a6e3d2dab7fbc62239945f38b4689035526bd830d9cb9a5116d5371e96d5bfdceb081f0355c86c846f24551bd8fb4,
0x2dad2fd0426db836df4318cfd0b69cb49033727d6fdb3f3fb8ba6f91730c7dfa13ebf4c08543a24cb8850b682893034dc7a5b56ff76abb042a0982758fad9f917445c7c663fc2fa517c0677966dc3701f3919c5a3858d619bf228285b460a834dc78289302d5763ac7d6cfc8ba22e3e0865b56ff72b198757c03cb2e75a8b2102cc03ad055cdb3f54cc2da0a607f4faa6e3d2dab7fbb543a15186a3f7edff7a0ef80cc63ce4b8f503960b9112b382824930b6981fd3ea9b8f4b6adfeed566847715c60590f48745d8215064c4c8e76e9a419829030a16d7d794cfc9a445d2e388a33a4c2dafd3ea9b8f4b6adfeed5a4e566847715c60590f481430326bb042a09b91037ef2bfb9a46fa399719e603b398116d5371e96d5bfddf4e56684571dc6051a4c1bf7fdef8f330cddf67f61d91bc940b7a1bd873c6b24c2da,
0x22d8beb3819a8c616d691b7e6b6e319b398740cfb7d35e3e4321630b6bca29cb49f5e38195f8468643cf23196d9b7a2cfac08bc7ef22ebe7b3e01f38d6030b6bca29cb4a8c81b2a6df9adb8c66ce61d033edf4d78f90c85f42da72d2db1d8ad3eefa2d9b6b5d03cdb371eb6d94118c8ae6cef3c7be3da285b4d54dcb71e56ff77d051d96c36b07f4c0dd8218a24758fad9f917445df183e9f1c27f87960198c76487257265c6f15450b0798b8284f604463175e4c2da6a60421bb5371e96d5bfddf414765b583fa1b257d6cfc8ba22ef8c1f4f827384ff07f0796186dd0caaa8a6ea1d921c95c99719362843eb3432f60f564c290d033aa25250b69aa9b8f4b6adfeefa0a3b2dac1fd0da1d075066a33822d91707c83e322e8cfcfad8124758c861a94e97033918116d355371e96d5bfddf414765b583fa8726b981,
0x16d19190b6b4b485b4d24d745b5358ba2dabd5e85b565642da93a18c05b5254fb45b49e2f40b68ebdb45b4d602ec0b69ab9d68b69c28168b6a5bf345b5edd1a2da7ec0d16d40e41016d67640c16d39906516d37908082da73410005b5ddf4a2da51c7f02da75078a2daf158516d3ae09916d3a912916d1003f116d74b788b687f1988b68820e88b68818688b68659445b4404d70b69d218e16d4850e116d2d7d616d33532116d7d7608b69a50608b69a80a08b69aa16616d37408c2da7303022da72d2f28a1a6056c367d78fde7c622e13c5b1f00ce06b3350da121919f428f337cd8b63ecfaa61a16d793969303ddb7f07b8da318cd18cb6cdb1f42c6b87ce0d49c18116d39691e017cf6f0df10dd46e81985b550e93187d9f42dd635c3ea281,
0x4b88e63120590789e22d2b3dc917f3f037c042f1ac4b814224e0440795dea8d302f40b204d41515a4fa2b0423e81bfdef9e59c0c73159167ed9890e5f3c2f0c9b80758ce387653891e35c795846bec0e17873b5897001be2257eb6da5e8733281980d3418a45722c11688bc7ca669100840ca866434e0df078e7a6604401e22314713c4dd666373c454e4403bb1b962788b213b9b59e22a727b1ed7a880374cc14a962e6ca100506d9a18d9966f8169502865f403ab6062d2bf421b6fa18c60422da93c6d0b6a4486e416d12242da727216d79790b6a058145b40280a2dafe7f916d3f2fc8b6b79de45b47c9f22dabe6f916d3a23fd16d0e907482da1d00e805b439c1ce0b6873039816d0e307182da715c516d1b77e8b6b7bdf45b4d1c35e0b698e86a016d1e8f42da525216d3481bd16d556688
]
private def stream1_5 : List Nat := [
0x45d37cf8c79645b3299c0764c863a0be9d1043f4272d20a6a8ae95bf83dc6d3f4668c65b77e8fa167ce1ae24e1d5142e95bf83dc6d2a1185f4e5a4c48633823ed9e0685bfb85e3e737d1cca07a9ccf2c1644360f29c0fce4745f2fa0390129cdec81c46b245fd09a829f4e5a515e3f780c8bfe87d037fbdf047d5c635c2c3a2b5a7d7c01cf24f834509cb4afdf35b6f8c8c64f9c3fd09a829f5a515fadb3823e81bfdef9e5995547648ce370081872cbb2c33ec2f381432fb01d5a284e0842e089cb490365421db09a829f5a4568a0847db3c0dfef7cf2ce076d60e55533f17d39645d0df08ba1aad01c509a82a2b49f4560847d037fbdf3cb3818e659fb6624391e26f84312e25dce7aa00e4e7861758c91db0a17873ac31ac7bc37b22b84046502fbd637c0b4acfeac0f2b25c0829a8ad14fa087487d037fbdf3cb381,
0x167084410f981b86cccd086866d8b9029a6c1098c440da3d16d9b53e1b6163a4f478a29c14c014842206fcc53bbc06e0664f845b36a7f11e99aca00cc2e751d3162993cc2a9ca77780dc3f94f80373699909707ccc2c47a18b0cc2c749e852078a29c151814f9851ec8a445007c8f1cf4dc110370db421318d0c46fcba26500661351582989115a51e66f9b16c7d5359e34fa72ea43319e5811f02be25c4bb9dfa271e615738c3163082b4a2a3ccdf362dab21a8ad40ab33ec348600fa98903ea9acf7d4fb613f455b2b97739ea8c633491291145e1806318415a51434e4d4fa8f337cd8b63ea998912efd703ce7aa11d21f066458d11246e359e322661138f3101838e319a45c6c6142f0c922b1fe8414d514765b0dbf5142fd78fde7c622f3e09e2d8f8067035b21368503d47845f633840c6e07e84fad27076c3ed8206b3f3fb,
0xd70629f299a269100840e0cd6139e998110066118a38cb22c851463af1453461223d4dd440382244689b5fec314f94cd1348806670645e751d31624b2cbd2f2e6a6609f53b898851709a2d8b4ec6d25208b55786612db56cda9309f44a28314a40ae051845b9a891df97cd5cbd2f2842a701c228b528f917989288d3d4e5d2902b8142916c8a222009a66fca689bb6eb835cbd2f2842a2a651879848f918b538152e0893b89b0ab4211043e6526462e08911a24bd0f4cf8e08e266164287145092e3b2ea9c0cc2576675f84523f973459023d4d1374218f6462a501f219a291fcb9a66119f1c1c34dd70440d8e70741fc80b45d1223d4d10842112932313c448887a67cc34f5344218f6462a501f219bf945405735c14ca2821097045e6344cdb6734b902ac52253029a1266163af145204622f304318c2bfca2a02b9a9a094226514115697207c884a5002b,
0x770220d671ec2a817983e420c4a9c61e0f9083154e53d0a9c894d3d82303820b1d78a462a700a44e8a6013a08da06fc085454ca2821093800bcc53bbc3f947a55b36a690df828c4da06d017ca929be2b97a5e5085538a28f918786f811e26d037c042a2a651410849be04ef0fe76c6f8163af1453429c3c9368088304206de0a0ee9060415a51434d4fab9f8172864ad1e66f9b16c7d537cf0b9b8e358d11a26e3644f7b3ff588dae73cfa4f85e2b2189066caf8c55c3b11c3142d619a269101e93173d33017adca202458b753e751d3164fa9dc2fc1db76a520cc2795e9c765d34f8be74c585f83b6ed49827e1dc91689e57a4212fc1da9f877262ac085f263b9a89e57a6dd9940425f83b53f0ee48f430211dc7552922882b4a2869a9f573f02e50c95a3ccdf362d8faa6f9e17371c6b1a2344dc6c89ef67feb11b5ce79f49f0bc5643121acb0f832bc3b0ccacc,
0x9248577a30e1c792458ebc525d53866a23724b42d731ee12f4c5b9eea66f8474c58be49f4ed4ee5722cd53d37c0ee0cc1e6ae4d3976b9142a8ae2a9c837c0a7c7a9bb6ecca1c11dc0f6042fc6e4c54944274a14253b6ed4840ee0410d4eef04f024226d0944aeccfceaa82851798df8e68427dc2fc5db56a692b911594c6e38d6344689c46d79f6971b2b6b2c32b8064181dc3af3e5334880589c02b99a8dd99cf4cc0880664458d126e9f6129ed7a88066685736508a2e0a9dc66455394ffcd0a9c844d2b9c4d0a2f94b12205126e37c67a660ae44e892d7b8684a108e11455e65163d8ae455394eef0fe6854e422665f1223009529869aba128925d4d25147b2cbd2d8a8b82a770e0022207cb44f98d337c57b86cba6fc7342194228a6f811103e5c2753c34da1ee9be0588cf8f5944d1376f5b75c183a7ca6f8af4e015c9c10211c228a418ec0770bcc,
0x484243269ed4a70a78064410d4e538dc13909e024460ae3c51228114806469116b0cd572228e81c09b24a92cce7a6f81a4bf076a7e17c84c88f413d1754fe2a038d9244f2bd215a770693224bab6f1ac2c44ed51a44f2c1320c1c69123e934d469b4cd2ac46644644975560ab85167d3f4892b0c9ada488264272069117a67c8262922572228e81c5a26b9a32297a67c45249220ad28a1ae04e79f42f18911e66f9b16ecf1f5a9f4e4d6584ff90e5660d73091351582989115a51e66f9b16c7d530d3931ae7e064fc26112702323c55ce30c58c2630569450d5cfc09cf3e7293e178d4568f337cd8b6ac86240faa6b3df5f3c2f0c9b96338ff488e2371daec89ef449997d664ab87623a0703142d619a44021024a3d8ae5494404926608f709c2446e4f73dc254912200df0660f76492fc5da9a45f43b915d99cd355645006992442c85f82269585f4191149,
0x2bb2b5d640e2d79265c83141e6b92d6198508938117b02ae18e1226a2b0569454799be6c5b56459e34c6c25e5973cfa81ea432b3160001fdaac80463098cd456d20a8a8f337cd8b7678d3e9cb81f3d99c27ab035806122866478cc882b4a286b8139e7d0bc633979ec486300b9a8ad1e66f9b16c7d5359efa58ce34455d68d126b93be785cf7c25601c62ae1d88e81c0c50ff8669100b595cc92acc210382cce7a6604406122470bf1b91a78d4524130d1ae44f2bd234f165f83b53f09fc2640d223224baab855e14e06912bad135d891a51e66f9b16ecf72271ee8e18a16b088066a23038a278139e1782e2b2b22495f48415cb339e9be3058f6bdcd4692fc1da0c9b01340ee4924544bd2429dabe44a84bb829a657c1d860a2a253b8bf0c165d2be6a63b0214504c666bd66444e3d4ddb766512289d2bd1a4bf0768326c04d03b92b91712488,
0x881f6764ff835ce37dd33e0d23ce930602245aaf14974d351a4d3b4ab134916a6a285164d36a88d1b77351d81dba48f61dc898014d09d2449d461855ab3bc218103d8154e370fe53a8c3050038fa4e92208645a9dde156a801369a48ec048a48261a235c118a3cbb3428d72dd51463af14974d33164fb229db76a541869fcbb224ee2782a7914542e6b249db76b0a06b8208425fe64910531222b4a3ccdf362d8faa6b3c69a9f4e456633cb2e79f503d486927e721691145e18063185828b951b8c8512c671a2324c575c71089a47396790f8c14508938f30b19c688c932e38064d2249143266330be785cdd24c58ccc2633515829891a5151e66f9b16ecf1a7d6555702be99ba90d01cba2ad95b18415a5151e66f9b16d590d45663652b33ec35c0afafaaa39631207d5359ee50bc39e4f58599c27e785ccc6e3fe156f605907e911,
0x1f4e5f3e9454799be6c5bb3ee7ea6366724c970456be1a43502c481f54cf090b71cd23497d444e01db08c50ff826d5a73e743e0d390584561a3b08a2b5f48132dce62c6922d20a8a8f337cd8b6e4c640d590c48b3c7d1a6a7d6555703a4f521a03974657565f55a067cf8273b2046b7866709fb6670ba1a6eb5cab7b453862944eca4402d631b348d70b09eed7b0603d4d1b748903cbd2f294e38b2fc1da9f84f81343894e671223224baab855847b3c929c0b35da4ed17e0f609a0ee454d3008491204370fe46d83cc4862ad32517e0a45084940ef0fe46d83cc4862ad325da44ecc7a2fccd685924bf076dda9084a47f2f1c61a4d220ad28a1ae063ccdf362db931903aaca5643122cf6a7d42f0e793e7ccce12764f9e1c915e670bfd96143491374e76b956f60a70c528981c6ca4402d66931ed7a268bf3351ae2fac6d0b2497e0edbb5210948fe5e38c34d2445ac,
0x2d20a8a8f337cd8b6e4d4c63b206365643122cf1f469f59555c0ab417d50e7c139d9199c27edf3c5799c2e48e226eb5e9c31481c5125b4d948805ac63761eacaf893fe0d70b09eed7b060346dd3686d22e26e2a69d8426ad4c06c22634881b296d29d44e23f609e0706e9a7894f63daf60a86e9b424926c2aae4b9a9b8ab66d14f89154eef0fe46d89b81e64da9087245248423c87787f236c486492209f898344152e54e5c99149b89d84aa7f3c488941368bf153504392028f317d0e489de1fce262fc11ea689bb6e9b43695545ce6a6e2ad9b453e244ef017e0b85f609e1792a4cb4d27fcd84414c488ad28f337cd8b63ea9acf1a6a7d712f2cb9e7d40f52198d08938113cc2c6f549264b820183cb185c4dcfd540bcb27cc60a62445694799be6c5b1f54d67b53e9cbe7cce4992e01e6018f0ec3718b98c29a40a3718f22e25e593e6a0a,
0x1e132917097cf6aad2431df091eacaf2bc79f1e13ec7fcb448802e1709d787ab6f0902c25a225f3daab490c77cfb123d595f8e5b4d94b58c68d73ddaf4b09060346dd368413b48b9580a9426e2a69d8c94c583685b57702e10569450d7031e66f9b16c7d5359ed4fa723b65b61b8647879893d0d9614913d10c6e335ed1b8450bc33fa58ed7c476110569450d7031e66f9b16c7d53353e9cb2cb08b86638659d96135158ec15a51435c0b1a3ccdf362d8faa6b3df4e44efd65ba897105d53d8abcb09a829f4e44ef9f4a286b818663ccdf362d8faa6a75c6c8c910ecb1fe98de3d9e6b893cf77b44138d5595ab71ac459ff0e21f63c26327aca2689bb7adbafebe39614569054799be6c5b1f54d678d353e9c9890ac8631d86db0bcb2e79f503d4867d41fa1cdf63f2693968449c08ac52030f5498c0f2c6,
0x1e72b0bc75f3da009018ac59180856223b491163572226bdc6c8d384d414fa72f9f2cc6f1e2b4a3ccdf362d8faa6b3c69e1a74c771b23c4c18ad0e48af335f3d9e813e92681ea9263923640221521cb0e92af02b0a27182e92e48b49cb338acd71100882480311e3692718d900985c3a4911d8ad244900503d4429584e5f3b23a50bf1399c93311ea8807122723b4910cd200eae24515a4151e66f9b16c7d530d353e9cb81cb0ba115c66391e1e624f436585f3c2e6e17082b4a286b818f337cd8b767b53e9cb2c81e5553d805dc4c9a18ea28655e4fcb0b3385e3f848dafc48a2b482a3ccdf362d8faa6171399df0cc62e16905454799be6c5b72cb207559435c0b1bc71f54d67b53ebe787245799c2f0cd397cf624663a2479882157d4861b4811ed077c5f45c80495014d0f5945f5376dd
]
private def stream1_6 : List Nat := [
0x1ab958415a51434d4fa722b71a47879809d7c86833d338c20a8ad28f337cd8b63ea98ac4ecb31bc7b3c69a9f4e570d3a0cce7aa3da1ad58f1a190f3d033e4000d9639264b820183cf18456cb31a2b482a3ccdf362d8faa6b3da9f5a8822b0898d0313182064671b792dc7b07199c2f1dea9588c6d65861b8d61354569054799be6c5b1f54c56275c3966378f678d3e9ca9de8fc2cea07a90cf507ae3cf58c9327c31ac515f156a70acf35c49ece670bd18f337cd8b7678231e05842062d77fa21a40c8ce36f3e1178f0047b0c6d65854395c6cce1354569054799be6c5b1f54c56275c3966359e34fa7298ee30469d40f521a690f3bd50d79f56286abe1631b5385e3d9e6b893e008f618dacb08af4e133be1274c64e16598d15a4151e66f9b16c7d5359ed4fa72f9cad58c574ea44518061ef3eea,
0x4a288abba321de9f088d3d4c788ce14569054799be6c5b1f54cd4c6185f550858d7140c3616cb1a2331ab9ca1c9f3c970690dd567c2e720337eb07aa82f2b68d7d566458b11387b2395983143374d22009bf2f19b5f74cf8ce82c65b8c22207cad65f239b5d3689675bb2cc181e57a53927633859aaac0a504f8673bb060b553967094c0f08474f1f255383d455e27299953708e11455e6338410c522a7b844f1c3161911538d61239ecbe435598b088d13c6cb4172e5d335a9d7087b42c8aa2850e4da74b0d17d1fcf184a2dda9e44fa28204814e10b21450a1c3a5589928f924be2c6d9708a59190158590a297e2ed4f228113e9ee6b09450a302901584689ba888cb09d91c659cd4df9e6ee5360e6acf569721281c614569054799be6c5b1f54cd4fa726378f96e315a115c771274c67a074a3185f38b8ddc8aa390a142e366e3c316c,
0x86ea5b29acf72e3138f31a8fa218ac6f5455e57a26d735c275f122c8eae11bfb3c7ab2b21598b04fb496011274a5133a3717528c42e1113344d55c0ef2c9a90d0867853026654f18488c1b13735222223d4d1bd55119ba3288891b08e05d411135318610a7d543a5151e66f9b16c7d0b1ae28186c2d9cbe7e33c2289ae834577184d4c618429f4e50e4f9ea1d28a8f337cd8b63e858d7140c3616d25cea5359e34b1ab911a2663e36c36b9afc0f3891645e755e577f64fb57f869147014a26746e42d0a31c614569054799be6c5b1f54cd4c6185f550858d7140c3616cb1a2331ab9ca1c9f3c970690dd567f1b8179e4991089f3fb39d2bc3e2acbe59e2bc19143878eac8fb7c208ee306c4dcd49c611a26ee6fb888615b4af48f8ebea24cdd344d1df2c6840475304443c01e22ebc5aed327a44544b3bcea3b14503e41e02ed38bc9c11,
0x26908237584f74715734b08888042022a7194cdcf32bcdaaf14974edc598014109944256113bc3f91b61267611800edbb53e9508b8b8a454e1610365a9392b585515c55278e0894ca2cd4e255309e292eaa7146912a98455ab838c23d4dd7060e8420ea10559f14d50e8bb1b509256b1073502761b6667ef030692602e854e748118c2251385872be77e8178350220a6ad2727d45478699be6c5b1f54cc6e94610b1ae3a90dc6a06a1845713cc4c7142f9c5c6ee4551c85fd8cdc8b640335714636931b800a21508b8cd4c618429f550e9454799be6c5b1f42c6b8a061b03486eae954d67b913be7174390ddc8aa2f0e43c0bfb26366e3cf2e28845b20b884656e005f55a368ad843a39becaccef4f5944d1376f5b35fd5b3043a7a749f08f0a0442a8db2aa3216c26a630c214faa874a2a3ccdf362d8fa1635c5030d81a,
0x2511f4f509e7c3658f11b3c925648cb9b78482ca9c9dc209545ed159ef244706f599472267c86d796840a2ab85602a51699709f5944f52430dd92b89c157540ab2a819cc0e3bd5115444d4143e9ea48beb157636a4a33e1b2c788d9e492b973da2b3ddc39223837acca30d04a2821b22a342391f957980c5155c2b00a3064c5a552867c540352a5468644e56c5225c2825e292ec621668615a288b35571b8af864c30c466a701ea72226b4c009b03708f5245f5947c79f5d86cb1e2248614ae27055d57cacaa06adc38ef58265c7ba282dc4544465c209e7d5e89adb922213a2ae0a308899f1528b4ab8af8d6a6c046164a68111154eef06182b84a8055676a14a95111141213cfa116de1215ea720a89d15706082982951d3ed65c28244df95e57a44e8ab8304300227cb58609c815611143bece1f38413cf86d678fa48615647d8ec995d481baf1c1,
0x2ae09e9d42bb0d963b74dd7d4f5e0490c2ac839fed86b0f2baa5f081839c1bd66511382ad1d08020e71a454d46313c431425678f47166c049f284168a40f509909184244d68da9a0e4c95078882cf1ce9d510b88aa56943154826a370a76508188870962a7405506631154ad2af315214e862227a1471755426a2213484088447082a29aa1d17636a12f9de11b2c7c0c2f888c371b22c6b3c7d4ad6213e09d61f1f9c8e75e16b04d220422f68acf770e488e099b8605d498dc8a876f47516e579b565cf149778b5844660f76099e888eda8acef048258002c95be9f1664cd44476e4459972a3a9aae1580b4ea2278a4ba1654445698013292e115786f1ad94e611135054543a162095dd8da84be778461b8d91632c3e384f3ee06171b2c7678fa7aca2fa9bb6ecb817431ee8e2aea90356e5eb08b6f0905951c27d42a29aaec6d4,
0x640544558553a4e6c0aa122120f041ce0453e09de80861124341a2010be23061350d880815150e8bb1b5097ce30bc371b22c61f40db3d2b58870395fdb7b37d1ace76181cee9bab0e508808dec8d678e0645cf748ead86aa80f0c23b241d11cb0882a29aa1d17636a12f9de11b2c7c0c2f888c371b22c6b3d2b587281de3c39d7906c4de4f22a65084d82e41605b9b286e91c3a1c2b3d59073fdac37b41b13722a0384269080377b082a29aaec6d4e046cb1d9e3e924ad6207aca26edbb95e3f1318839ed0908acf770d2322a5eb04c1a5cc9218b5a6003726d06d99423261862335380f52491713e3beb289ebc08d890c255c6354adcf3d23ca5b7848073188bc7e04909b18bda2b3dc7c091f122f1df5944f5e046c486189c1575481ab7123bd7ed04e53d4640b37d90c5ad7b53589a024446222be4512a70c44a88,
0x42108421084210842108421084210842108421084210842108421084210842108421084210842a74c81565302a32a9106088a80ad6f188bc77d4f5827298ad23706f599441b0dd7ad08c45918a218629d5442a014782546444d68da8da68138020c6444ee489d1bc44445421822c1e113eb289ea8624f405f2cf22b3ddc3706f59944128a086c8a8d081debd2e461bb4511dc913a37f6135a8dc4e96a7013d8230bb08c30361ea466a6c5220523089480a70077a90cc6c253829a07a05428a8743ea14d57636a4a23e9ea4be7186e36446cb1c190c0bb192b5642d3cb2e7fb156550bd878890281dbaf5e044daf6100789150839540e47517144e9d355442f30a60408a9d54429e169470967dd63d945c534eaa401c2ab516f1ce9d510b08a9d
]
private def stream1 : List Nat :=
  (List.flatten [stream1_0, stream1_1, stream1_2, stream1_3, stream1_4, stream1_5, stream1_6]).map (decodeChunk 11 256)
private def exportData1 : List (Nat × Nat × Nat) := [
(47,0x5040202c,0x78),
(882,0xc00000000c400000,0x18),
(853,0xc205020,0x6),
(1189,0x10000000e000f000000000000,0x8f),
(1184,0x4000e000600000000000000,0x0),
(345,0x4000000000000000000650060000,0x4f),
(266,0x1001000000000000004000002040,0x3),
(582,0x8234014200004280,0x5c0),
(826,0x8210000000004212,0x40),
(917,0x4624020052,0x80),
(1186,0x1020401000004010,0x30),
(1190,0x1000800020880940,0x18),
(1191,0x100000000006040e000002080,0xc3),
(768,0x60a000004020000040800000200,0x7),
(1192,0x8020800000009810,0x20),
(1194,0x8600950,0x10),
(1199,0x4200400062900000,0x0),
(1203,0x4404401000000000,0xc),
(1201,0x400000000c408860,0x80),
(1207,0x448004000000000,0xa),
(1208,0x628010006821100,0x180),
(1209,0x4002000000008820,0x18),
(1212,0x2404004000000818,0x70),
(1213,0x4a03030,0xd),
(1216,0x400000060006,0x10),
(1217,0x400028010000,0x2),
(1221,0x404401000000000,0xc),
(1224,0xa0000001c0,0x8),
(420,0x1000000001020c0200000a000,0x63),
(1225,0x1000000010000000009090000,0x3f),
(835,0x10000000000006000000060000000000000000,0x10),
(836,0x100000002060f050c08090200,0x8fff),
(837,0x41081408,0x6),
(1226,0x6000002060000000600001200,0x3),
(339,0x3000000000000802080220000,0x47),
(343,0x2100000000000080200000a000,0x3),
(560,0x100000000006080601020a000,0x18f),
(1227,0x8000000000000000000000000000000000000680769060b830,0x703f9),
(1230,0x4200000006068026,0x200),
(1231,0x4200400038200000,0x7),
(1233,0x1080000000000818,0x18),
(342,0x2004000000000850,0x18),
(718,0x1042002000000000,0x3),
(1229,0x80000000000000000000000000000000002004000000000c40,0x38),
(1232,0x6200000042900000,0x20),
(1234,0x6004000000000c40,0x38),
(347,0x21000000000000401040300000,0x47),
(425,0x100000000a010c03000000000,0x70),
(772,0x100000000000000000000000000000000000000000010000,0x1),
(131,0x206080000000000000600000000,0x7),
(41,0x40000000000000000000000000000000000000000000002200a,0x18),
(33,0x1000000000000000000000000020010000,0x4),
(49,0x1000000000000c0300000a010,0x7),
(291,0x18400000000110c,0x20),
(330,0x88231000080090030,0x41f),
(170,0x1000000000030c0300000a000,0xc3),
(358,0x602010000000000050200000000,0xf),
(438,0x602000001000000050200000000,0xf),
(53,0x220006200000000,0x1a),
(209,0x200002a00010028,0x70),
(215,0x400000000000000000000000000000000000000320004241080000,0x1a0),
(470,0x240000000000828,0x18),
(408,0x20000220002082a,0xc0),
(485,0x300000000000828,0x18),
(492,0x201000000000000000000003200,0x17),
(494,0x1003000000000000000600002004,0x3),
(495,0x1011001100000011100000,0x87),
(502,0xa1000100a100000000000000000,0x0),
(242,0x8030010000000000003080,0x47),
(557,0x1001000000000000804080400000,0x3),
(386,0x1000000000000018401011084,0x11f),
(568,0x8031000080010000003000000000,0x3),
(138,0x8200000886048014,0x81),
(180,0x8008000000000144,0x19),
(354,0x8100000000008830,0x10),
(576,0x410010400000000,0xc),
(580,0x4a000100000000004b000000000,0x1f),
(585,0x4e0048000000000000000600000,0x3),
(586,0x41040180000440800000000,0x87),
(589,0x9008180000008800000000,0x43),
(695,0x100100000000000080000000a000,0x3),
(461,0x1400401800000000000000000000,0x18),
(712,0x1a3900000281009044b800000000,0x220ff),
(713,0x818008000000000009800000000,0xf),
(588,0x1808280000403000000000,0x17),
(725,0x8a9004100000000008000680000,0x2f),
(728,0xa100110000000000b000000000,0x17),
(730,0xb100000001000000b000000000,0x7),
(735,0xa000000000000000e00002004,0x3),
(298,0x100000000800119244bc19692004,0x47f9ff),
(573,0xc00024020000,0x18),
(346,0x800000000000027c,0x61),
(134,0x110010400000024,0x31),
(528,0xa1800000a100600041800000000,0x7),
(696,0x899000008010000009800000000,0x7),
(321,0xc000680000008800000,0x43),
(293,0x1008210000081100000,0x47),
(304,0x1000000000000c0708040a000,0xf),
(126,0x30e000001000500050e00000000,0x1f),
(292,0x808210000080900000,0x47),
(527,0x90c080000000680050c08800000,0x3f),
(328,0x1000000002050407000000000,0x70),
(332,0x41011040000,0x18),
(299,0x610c00402840000,0x150),
(421,0x8010000004070006,0x56),
(431,0x928000008080000000001200000,0x3),
(516,0x9b28000008000690449801680000,0x1807ff),
(207,0x202c000000280000000000002004,0x3),
(521,0x1210000006800090000000000000,0xa3),
(300,0x8004280000048800000,0x47),
(185,0x1408000000000000401800000000,0x30),
(197,0x602080008000100050200000000,0x7),
(67,0x2040402060200000,0x20),
(153,0xa0f000000000500050e00000000,0x9f),
(168,0x300000000000948,0x20),
(57,0x2090908,0x28),
(72,0xb5da052a08010204,0x31fbf),
(172,0x18200a000000000,0x14),
(29,0x2400000a,0x0),
(37,0x420000000000062044200000000,0x78),
(50,0x2002200000403000000000,0x2f),
(51,0x828000002000000002800000000,0x7),
(36,0xa0024180,0x38),
(42,0x840000004108,0x18),
(60,0x2001000000000000002000001020,0x3),
(165,0x940000002000000014000000000,0x7),
(179,0x9001040000000000000000009400,0xf),
(208,0x9001000004000000000000009400,0xf),
(260,0x2000000000200000000000080000000008000000000000000010000000000000000,0x1e),
(286,0x1001000000000000804000000000,0x0),
(145,0x4c0800000e004630443800000000,0x7f),
(129,0x8200000021008200,0xc),
(136,0x2a020880,0x36),
(164,0x320000000000212,0x18),
(222,0x3204010c,0x70),
(26,0x200000882,0x6),
(284,0x2110000000000184,0x28),
(285,0x20100184,0x18),
(178,0xa0020902,0x3c),
(183,0x490800000e004630443800000000,0x407f),
(319,0x82102300,0x5),
(294,0x18000000000049005000000000,0x3c),
(269,0x120000000000000002000002100,0x13),
(302,0x1000000000000005014400002140,0xc7),
(320,0x210000000000008020a0001020,0xf),
(121,0x100000000000000004a020801420,0x11f),
(128,0x42000000000000004a020800000,0x3),
(264,0x682000006000000000000820000,0x3),
(282,0x2008000000200800000000000000000000000a000000010000000000000000,0x78),
(274,0x940020000000000014000000000,0x7),
(315,0x2000000000000044a020800400,0x7),
(250,0x9041040000000000804000001400,0x1f),
(249,0xd84100000c000600804400001c00,0x403f),
(322,0x3ac200000c00060081c400821c00,0x10037f),
(66,0x80020000240a,0x20),
(55,0xb4020802,0x66),
(187,0x4000000000000000000000000000000000102000000000000,0x7),
(189,0x112040200000000,0x18),
(275,0x28020880,0x1e),
(323,0x8102000000004180,0x28),
(335,0x2012040200000000,0x8),
(113,0x810000003e100000,0xf2),
(119,0x8100000009480000,0x20),
(62,0x608110c0a,0x4),
(116,0x8011040000000000000000008410,0xf),
(118,0x940040004000600014000000000,0x3),
(196,0x2000000000000003442200000400,0x61),
(120,0x1c000008000000081c000000000,0x1f),
(303,0x80000000008000000000000000000000202020002010000000000000000,0x60),
(344,0x80000000000000080000000000000000a26000002000000000400000220,0x60f),
(350,0x40006002600000028002200,0xf),
(355,0x80000000008000080000000008000000a26000002010000000400000000,0xf01),
(223,0x9c000000000820081c000000000,0xf),
(283,0x80000000000000000021000002000000000000000220,0x27),
(359,0x28400000a000000008400000000,0xb),
(114,0x6a01480,0x4),
(247,0x200000000000000001c021401080,0x11f),
(341,0x14000000000000001c000001080,0x3),
(233,0x104000000000000018400001080,0x3),
(270,0x8100000097854da8,0x2040),
(23,0x31800908,0x68),
(11,0x41c40180,0x0),
(34,0x8400800400008810,0x20),
(9,0x402000a,0x4),
(16,0x10280810000,0x18),
(32,0x3020e,0x10),
(12,0x20020c0a,0x2c),
(19,0x1000000000000000000000000000000000000000000000000000000000200000,0x1),
(25,0x100000000000000000000000000000000000000000000000200000,0x1),
(39,0x4000000000000000000000000000000000000000000080,0x1),
(40,0x200000000000000000000000000000000000000000040,0x1),
(43,0x800000000000000000000000000000000000000010,0x1),
(44,0x400000000000000000000000000000000080,0x1),
(54,0x20000000000000000000000000000000040,0x1),
(64,0x80000000000000000000000000000010,0x1),
(80,0x20000000000000080000000000000008,0x7),
(82,0x80000000000020000000000000002,0x7),
(98,0x101000000000000000000000100,0x7),
(104,0x201000000000000000000000200,0x7),
(107,0x401000000000000000000000400,0x7),
(109,0x801000000000000000000000800,0x7),
(115,0x3000000000000000000000002,0x7),
(125,0x5000000000000000000000004,0x7),
(127,0x9000000000000000000000008,0x7),
(152,0x1000000000000000e0000000e,0x47),
(171,0x100000001000000000000000e,0x1f),
(213,0x900000000000000000008,0x7),
(228,0x1000e0000000000000000000e,0x47),
(253,0x1000a000a000000000000000a,0x43),
(254,0x40000000000000000000000000000000000000000000000000800000,0x1),
(255,0x400000000000000000000000000000000000000000000000000000000000800000,0x1),
(256,0x2000000000000000000000000000000000000000000000000400000,0x1),
(257,0x20000000000000000000000000000000000000000000000000000000000400000,0x1),
(258,0x8000000000000000000000000000000000000000000000100000,0x1),
(259,0x80000000000000000000000000000000000000000000000000000000100000,0x1),
(340,0x4000000000000000000000000000000000000000000000000000000080000,0x1),
(348,0x400000000000000000000000000000000000000000000080000,0x1),
(360,0x1000000000000000000000000000000000000000000020000,0x1),
(361,0x10000000000000000000000000000000000000000000000000000020000,0x1),
(371,0x80000000000000000000000000000000000000000010000,0x1),
(373,0x180000000000000000000000000000000000000000010000,0x3),
(376,0x1000000000000000000000000000000020,0x1),
(377,0x10000000000000000000000000000000000000000020,0x1),
(382,0x3e,0x1f),
(395,0x10000000000002e,0x1f),
(4,0x208,0x3),
(5,0x408,0x3),
(396,0x4000000000000000000000000000008,0x1),
(401,0x40000000000000000000000000000000000000008,0x1),
(2,0x404,0x3),
(3,0x804,0x3),
(417,0x200000000000000000000000000004,0x1),
(419,0x2000000000000000000000000000000000000004,0x1),
(0,0x102,0x3),
(1,0x802,0x3),
(423,0x10000000000000000000000000002,0x1),
(430,0x100000000000000000000000000000000000002,0x1),
(433,0x200000000000000000000000000000000000000000000000000000040000,0x1),
(437,0x20000000000000000000000000000000000000000000040000,0x1),
(227,0x500000000000000000004,0x7),
(226,0x300000000000000000002,0x7),
(229,0x10100000000000000000100,0x7),
(230,0x20100000000000000000200,0x7),
(231,0x40100000000000000000400,0x7),
(232,0x80100000000000000000800,0x7),
(439,0x10001000000000000000e,0x1f),
(202,0x90000000000000008,0x7),
(201,0x50000000000000004,0x7),
(200,0x30000000000000002,0x7),
(203,0x1010000000000000100,0x7),
(204,0x2010000000000000200,0x7),
(205,0x4010000000000000400,0x7),
(206,0x8010000000000000800,0x7),
(8,0xa00,0x3),
(7,0x500,0x3),
(6,0x300,0x3),
(440,0x7e,0x3f),
(426,0x400006e,0x3f),
(301,0x40000000009616c2,0x38),
(13,0xc100000082040948,0x100),
(46,0x184001000000000019400000000,0x1f),
(70,0x1c0005000410000019000000000,0x7),
(135,0x100000600000000000600,0x13),
(48,0x8214000082000000001400000000,0x3),
(428,0x18400100000019400000000,0x1f),
(363,0x895100410000820081d400000000,0x23f),
(261,0x10000000000009002800002030,0xe7),
(435,0x8286004000000000004400000000,0x7),
(446,0x18400410200000001d400000200,0x7f),
(156,0x830e004000000000004400000000,0x7),
(212,0x8810008000000000809000000000,0xf),
(234,0x8a1400c18001000000d400000000,0xf),
(237,0x8b1e00010001000080d400000000,0x1f),
(238,0xa90000000000820081c000000000,0x30f),
(445,0x908000000010000000009090000,0x1f),
(308,0x8204004000000000804400000000,0xf),
(141,0x110000000000b000a000000000,0x5c),
(166,0x19c1800100000000814000000000,0x17),
(159,0x1940000000008200814018000000,0x1f),
(192,0xa90000000000820081e018200400,0x61af),
(173,0x200002000000948,0x20),
(133,0x102002000008810,0x30),
(38,0x100400082046948,0x0),
(220,0x8a10000080100000000000000000,0x0),
(184,0x2ac000010000820581d400000200,0x101ff),
(214,0xa000000000000004a000000400,0x1),
(235,0x9e54000080000000005400000000,0x7),
(245,0xa5400400a400000001400000000,0x3),
(296,0x10d1004100000000000000000000,0x0),
(160,0x2a9000010000824581d400000200,0x203ff),
(333,0xbc6800000000000814400000000,0x1f),
(142,0x102000011104920,0xd0),
(77,0x8101400082040948,0x0),
(108,0x2000000000000000402840290000,0xf),
(91,0x8100000000000948,0x20),
(117,0x8009410200000000,0x13),
(83,0x101000006020000,0x18),
(56,0x41000000000003044200000400,0x71),
(59,0x40c1008100000000000040400000,0x3),
(86,0x6e0000080000000808000008400,0x1f),
(63,0x8210010000000000811000000000,0xf),
(84,0x8214880080008000001400000000,0x3),
(87,0x8051001100000000000000008040,0x3),
(88,0x800004c0008000008440,0x8f),
(99,0x4080008220002000608240,0x43f),
(123,0x2001000000000003040200000400,0x39),
(89,0x81000000e1000000600000,0x3),
(69,0x804c0040800c80000,0x11f),
(10,0x400040a,0x4),
(17,0x9502c0008a044e08,0x882),
(28,0x950000000404480e,0x0),
(31,0x1001000000008000800080002000,0x1),
(35,0x9251000100000000804000001010,0xf),
(45,0x100000000000009090000,0x1f),
(52,0x8a0080008200000000000000,0x0),
(58,0x4c000008000000084c000000000,0x1f),
(71,0x1041000002000000004000001200,0xf),
(90,0x4180000010c,0x30),
(95,0x840084002000000004000000000,0x3),
(94,0x9b4e080000002630044439282200,0x1fff),
(97,0x48000000000060004020400000,0x5f),
(100,0x8204000006000000840400000000,0x17),
(102,0x9a44080000002600844428003200,0x1ff),
(103,0x10000000000206004000008200804600000000,0x44f),
(92,0x1000000008000c03080002000,0x1),
(93,0x602000082000000840200000000,0x17),
(105,0x84080008200804000000000,0x23),
(110,0x30000000000a200a000000000,0x5c),
(106,0x2028004000000000000020680000,0x1f),
(122,0x908880080008200010800000000,0x3),
(124,0x12c000004000000040c01200000,0x3f),
(132,0x880180018200000018001200,0xf),
(30,0x948090000000000000000480000,0x3),
(111,0xc0004002600000028002200,0xf),
(140,0x9204040000000000840400001200,0x3f),
(75,0x2001000000000000005020402010,0x8f),
(79,0x200100000000000004c020402140,0x29c),
(21,0x1100400280c56144,0x498),
(15,0x850100000444280e,0x150),
(18,0x1104000000002a20,0x13),
(20,0x4000002028,0x8),
(22,0x42000000000000005200001010,0x3),
(27,0x928000002000000000801200000,0xf),
(61,0x9080c0000000000050800000000,0xf),
(74,0x908080006000600050800000000,0x7),
(78,0x620e080006000600040c28000000,0x21f),
(81,0x9180c0000000000040800000000,0x7),
(14,0x700000000870000020445280e,0x40a0),
(24,0x8284020400000000000000008080,0x3),
(65,0x822e060400000000002200000000,0x13),
(68,0x932e040000000000042600001200,0x7f),
(73,0x1000000000882e000004000000042600000000,0x81f),
(76,0x7000000001522440a0809622c,0x46be8),
(85,0x1100000000000000418000005080,0x87),
(96,0x10000000000006000008000000000600000000,0x27),
(101,0x207000000000560044e08091140,0x9dfc),
(112,0x400400000000000080040000d000,0x47),
(130,0x490c040000000000050800000000,0xf)
]
private def exports1 : List (Nat × (Nat × Nat)) :=
  exportData1.map fun (i, bits, signs) => (i, decodeClause 268 bits signs)

private def stream2_0 : List Nat := [
0xbf7bee7c6e5650edfef6437644253a9c8730e7e44135fe78f93e16b8ea7153c0fc556cc35f220013b701d48eb888867a749174916177538d67b09c674210bc10ea05ac1be973545513f8da1be9fafe89341aa4a0bb4c315347f65b259b7228c95084f636e4396b05538bf7bee7c6e5650edfef643764425382d71d4f03f9f5392441358aa5accf0df5809b7586b8284e66ace329715443785aab183df71ec3b50e98bd282b0021ae0a0079aaf9c25ce0155813ef1f68768de291036736031facc980bd81357237ce02a5ac154e2fdefb9f1b95943b7fbd90dd91094e0b5c753c0fe7d4e49101cc26bfccb58fecb77d3f6ab19eab22d66ec9860427274162ad939d5c0558b6d91af0740647e2bd0a9f498070f6699aab4154443aea5104fa27d04b437e0e80caba47e2b8aa8d020df1ac028ee5b7a8773028a055154b13f74a56004ae99814589fc7c5f1136ee5b793f132bb6a3423f,
0x196efb6ff78da0fe831021fcf98139853aed90b6736075218ef14eb3263a140054339c1ad6e8952383f47c88d12fd87e853b36d2b9fdb3b8a8e23c4d15a894feb14d5312b0c30d1755d6126e22f56258c3012911ff041e1a2894254ae25116398afc2a915bf508d7b8b0c15daa57528866b8691ac04dc44b0456e7eb9a8987069c8ffabea4d8cd55a8b006025535489b74fdbce5c2883a50858a14b2fb161808d10deab730d2377172e1441861b889870e604d4990a1451e301371dc44dc851c4789a19aad45684539f8bac6ab2a5d8460176dc8b6689a9c0baae9982b08c3834eb0123bea4d8cd5618c0420c8d80c2bf08394489bd58aa7584130e2b791dc955656004dbd422a70234437b3eab730d236891755d6125122a8430e2220e60264106a646023fe2898954714489bd58a992a1026f35ed78ab7522663110155d1f12d637204a388f1345667925d89b7aa6378b582,
0x4a8a305862eb5807d4520c264379752880e2a3874c8912a27ee94216596fa88d10decfaa9455c55225412a0a220dbcfa4c8165b16d522a49550a56aa923a7e2a8befbf7bee7c6e5650edfef642884a74d7063290c2d71c942893a8802d4a71d5191e6e86ebe6dd6730d6cb9ce11ddb79f6cc45b4f093c553358612f02621321fb44fb5a907a676d122a55bdbd5f5a982bb2f05d4a20c0444c4d26e54b25e8768aa25762b90ad94a88f408b8eb5122bf7bee7c6e5650edfef6437644253a6bfce4414e41564383102c087f24cdc689cf3bd16f8b54f8a5771132620b817d426a9d50976556f820fe9ceb8c1e4a835d561f78fb407703a551c14a8a440d9cd80c778a7582f4001aa5d87ce5122b7d818960c4087f3e9101cc3bd4ec84da1be9fbb8e79de9564a256993151d43838d7b88a0c730e7dd49b8c401b31b8896e8b7ca8625165afeb7eac8b530864c0d750d122,
0xae81396c0073076aa2894e08d48decad033ad5808c0c1e029224f96a441643f2af0926098486eaba1ec880ed20e470de5d5f55185a7c2c0ab0c46a4c52d3128a1441dae629dc91c09c161637975f55f56845eaa387e7852cd61946a3349c88040a8f2bc9ce0b358654b2f5466e94c65ea234d8700aaf2de9ce0b3bd585827042cb7c6dc988ded5508361c2f34aab91cc0a444084c5184825d5877d53f60048e26abb16f826f4d78aec60609afa89b76f6aa8c380557939c0664c42620afdefb9f1b95943b7fbd76dc4da1f9efb4498e067521d4d7d61564378a2002f4e0d2e05517bf35f5a078df2dbf7e6e795943b7fbd76dc4da1bed126381a7c0e7521d4d83ef7f642884a705ae364c66f4e0607234aaa275e76adafd8354151546b7d547b344789a19ac304a55e8afc6f56f91f46160ba2a8a877300f0145165db374ac416f82df4da0febb3722d97d45d574cc027a7e0b1,
0x8ba0426db6acf11a954423a0f005efc6f7ee9fa1fcdcf2b286069f03b217064b81664c32f6ff791094e9ac27b4d6bab85eaa394b2cd33586094abaa2825476a64bf63c41e0527e590e129128ee09d4a71bd4a55e8ae83b56795444a4452a52a944a4407b82cbd2e15da7237975f54a2152091e28b1460c49daa38bd6f5137870838c8f247826842ba74ded5515d80a89bf48b232324ea506eeca3cc4c654804c3851448e4a83258968454a0d321c4d2700ace9c8291c2eb4b8aaa27ec0091c4d57652e047005e6419508a5c09c16dc988de9da41abb15c826b92aa091c0afdd3f43effe60e73cad90b8325c65ce9439aed359e25551015ebced20ea912f451ecd61868f2385fc2bb29c6f55e9c2c83148858da62aa455529591d3f5743d9782fe17551870b02ac311a9decbd05d095b217064b969a8f6699ac30d1d5d0ae87aa2860676b698a5386a46f64992b43b4839062ba1540a44726a9,
0xae87aa2860676a3c0128f3694e37a6a495a4831f57e548998962a285fc3981f5128eae03802362b37483ea29b74256c85c192e542c9803c858ae87a6ed481bcbabeb5247e7855861060b323a2351d11deafe0830220c232bf820c09bca1c38023614d15ea92095d61c1a6a2891dbd3802f24a8325558b2c68454a029a90096f8dbb7b55461c1c017973023614c92e90b05f7b2f7ee9fdf8df2dfcdcf2b2874498e069f039d48753607f5bfdec851094e9ac2cc981e00d7150c1e6d7aab8204323db6a8876deb6c90b147b34cd61848f2a40ae9981441659390780290629133127259752014faaac58839323c132fb690b15d33053917591e28c0858261c37ab0cac05390520c2642ea51074f317ed3f74a10b2cb21609bd9f55c96595c1fb155d1f16e428ec3072e8773028a2f517bf44cd81cf0b3263ef65efdd3c6f969594331c0d3e7521d3fadfef642884a74d7f9b8316a537aa705a7254,
0x38350e5a5ecf5bfdea77e7d0a0629e127b4311bab454800d3e072d77a09ea61558175093301928e0a946a61fd412a0152c64c0b204532445eab40ba8499811c19e3e43fb271841c0b2bd58353149a2a0950ca8808a5988a25146a684a122e84bdefdfbf3072d6e7959430338335f59031268a873cdb8f011c153464c1282a001fbae1fd955c20eab02a9a1b0205116120fec0cddda9a0b212b221111b7e6b431283af3e45402a09500117a5f86acc011c1530149a3ac8897adf8a641426012fc1e054c05d33028a353426a4023444faaec5686d23c017bf7efcf7d73e372b2876ff78da1b8d0d2ed90cd744cd81d48639d44000d3e070f01b31b5f3f0a0e9c551ae2a136bd64721a505a729448aa17052739c6ef77b3305517bf7efcdcf8dcaca1dbfdebb6e26d0df68931c0d3e073a90ea6c1f7bfb214424d7968abd3b2fd08f0243bd45416b7040f8b500125c20c59ac30d1df5,
0x497219bf02c8dc64c55c2098282e4132f44a009dfd04e24e416209823cc3af10d04c14d8bd268d4e6012fcb64780db8ba6604262d17bf1be5a5ecf7df7e73caca1dbfdec851094e9aff3a85c18b4c93a5a64c66f4e0bd41324fab85eb2983e419225ac860a1174bd50184a015d1a9b6c9e2b7c273acb73cfe9844140f90064a9f1ce2ad904c139fefc6f9095910807a2350dc71697b3df7df943b7fbd4e9aff332519983ada6c8c8406326337a706da2b9281fd08dc24e1bf2a7904c3244e7fbf1be425644201e88c5b50e5bf7df9437f5bfdea74d7a9d4800d3e3273798e5ea4309c453245efdfbf373e372b28735e42884b7fbd4e7f7df9681f16ea7520034f81c5ee84c95ae43bd19226f3970874e86a62b7e6385e6b2380d50349a05902ec7a84c2409506c068434311bd4c3f11445136f5341640befbf7bee7c6e5650dfd2689afad90a2100f4462d,
0x9d24c716af48cc90c1db65fd0618bb4d5327693244de21d3a09dc15170eb3cc0947e1ecd5562a81569b4ed2218a1930908f4c911b00cf8aa855851a314136e199b02b584827c39d32445efbefdefb9f1b959437f5bfdec851094e9af2d3246b5b3ae2610f847366e1690d0f906bd4661cc273fdf8df21cf5f8aca1dbe648d783fdefecb66bef22129ceb898420316c5efcc6297ab980d3e074542f557090d93016730b21b7c6bc1d018e65b77a9cf843a9b4170f317a93dcc25b3fad918a0af42a7d2601c3d9a66aad062825b60f9edb51a88d0a1462854cc00875d64189dc574628251f8754c2a91558549522b7fbd4e82e7439095a2a0798a705c2860b09714c3cc0bdf9aefce7c6e5650edf1ad6d8397b3df7bfb218b501904cedf3703059d7121c19d702bf7bee7c6e5650edf1af074644d6b67c24db21fcfa1736da2bc1300d3e75c03a0d150,
0x166e8ea90214426aba1ea8c29c9da89a26dd48920c6f4d7954abd04d13440ead1d05e75bf3c2cc61d70a394b2cdd1d335fc4c503d5221d6298c3ae15d61c2881bd98a2c31d70298c36ea446f6628ae475c081d5a3a0bceb29659ba3aa40eb103ae0b2c15d0f4dd61628c143841f6abcd390eb136e97b7ae6061c32c04ae9bac2c61609020fa8db55682706a10bf079b2041678800db4c9f50639db54454c09d492cc4fa0afdefb9f1b95943b7fbd90a2129d35fe703f5a891af07becc93ab66f521baa3233b6a887a017bf35df9cf8dcaca1dbe35adbf38a853801c169f48640db227521e80c8c9115aa1706e359e194d80c7a9e07e17d380d5055f39448b71a1a5fbdf73e372b2876ff7b21bb22129df9bfbef3686fb44e78bce6daea78504efd0f6f0680332c0f309dc3246b9d205a4377a4183f7309cfc873c5ea9fa1fbefdef959437f5bf35d42f04,
0x2cd334830faf5e7c8db65e12bc98c2bb2ec7d15d0c5c35210e1058cc8302075c13a9c62532a73896e5261f514c625b06e9911489da8a975a3a0bd021b6beb2a9082cb611e1aecaf18b8418138323861610a2f7efce7c6e5650edfef642884a74d67a04fa1d2d2a620a0069f05eaaa2f50b2611dfcc85a705eaae121a534b83a948bdf9ad69f09709d05f7e73caca1aaae0d428ee428842164340076ade5d7d589630e4180755689c87e7854de09b3142144b47417aaa07d428ec1314729659ba3f6a0eaad1520fcf0b3184cd7f13140f5489da8b47445f55743d5143033b5ed44b47417aaa07d428e90601d55a5a704c15a6fcf0aeb8b4c40eb2c15d0f4dd5181a7da8f2bcd392d317bf35ad3e12e13a0befce7959435540fa851db4c1d55a10ade5d7d589630e9c87e785135d11deafe08512b91618de89a207568e82f555c13ad679544054837d010b0289a52c,
0x25201c078b90b21c1af51982c5bcbafab12c61e8d0755689c817e3f226a6f26285889a10c3c4b0eb175aa8593017a3ab7caaa2ba6ea8713582fc1dc16752821051a23ac5ea15a0bd1d2c41d55a5a652cb37475480bf1f9ed4b111d62f04c5a0bc830a394b2cdd1e538de9a914e12b47e4335224830252c57f05889b7aaa106057ef7dcf8dcaca1dbfdec851094e9ad69f0807806748bc078bc1400d3eb842f55511a851d20c10abafab12c61da10ae8075568c184e451a2fc7e55f0269a608512d30915d376440ae811d62eb4f84b842f5540fa851d82610a0e9d6ab42144aaa3a42a8f6699ba3aba08512ba6e9a704c11d62fefdf9cf8dcaca1dbfdec851094e82801a7d35ad05eaaa2e07a2350a3bf9d382f46ad2e0e9061bdeac4b2970ae9baa1c4f00e2418139f7ef7caca1dbf0509ad68e82f35697077177c222f70aab90a2100f446a164c23a42a8e52c
]
private def stream2_1 : List Nat := [
0x77026237bd5af2a69c41c21e804a3ba415995994a770130b09884c415fbdf50d29035bee7b6639f154ee035dea6d21e46164a9ca10a2f7e37e86fce795943b7fbd90a2129d35fe7d9ba90c9834d8271ae0a0f807040d70a1c27c42ffafea19ad7de03b72bf710c2bf7bee795943b7e6d0501ad0db6a35f780edca8cc430afdefb9e5650edf9b41400d0690c2c35e434e864c49111d4320f0ecebcf9137ab74f09604b128d9687ab5e4dc19109b89504308f806abfa11c00ed1a275227d2518d690a273efdefcd71b95943b7fbd90a2129c2fcfce07eb51264db274b57a0bd29c8cd5055f396c8ba7eb19274b4f14cdc2c2fc15fbdf73e372b2876fcd7f99e813e874b41796235e0f364a40d3e074542f521e4616aa22ad0ed2c4463baa20c948bdf8de6b3d027d168e82f476fce795943b7fbd90a2129cf84a840f44553105045c0caadc33e,
0x85852cd1df57483eb15111c90b0536a84f4041821600642c12d2bb04c9782f281075c1e80475efcd73645dcf03ea1bf7e60e5a0bd1d7c21e809880eaad263169aebeac4b1874de2722629c289a4c414c6168e82fb4dd70a394b2cdd1d335fc4c503d5225a625e78582625f698bdf9ae6d7efcc1dd0b9e56c85c192e01f50a86b47417aaa8ebe111087c026237bd589630f5e6842ba23c76caf15692b826209f608d880cf802f7efdf983ba173cad90b8325ca85439ad68e82f5551d2622ad1f56123ae2098bc9310531851ca58e9062e29e25d98a2881f51742e795b217064b97ef7d439ad68e82f5551d3b5f52622f2a3d9a66e8ee905961a92498ae87a6e99e4c417bf35cd9cf706fc5650d68e82f556df5d81aa4bd2e0e9da7a000e578fafab5e684478f40295e39e7683befcd736706fc5650d68e82f557212623eb2dc51fafa3231725e12ebea25a3a0bcd5,
0xa59a3ba414f0b2c2b637a6a40955d0f4dd4c604a20cd48812d529ec094442c375468c441dc1a9212059908077026dc3335204ac445326ba42c17b3c2f0a2556f46ac87ecf0bead793889b84e0092248a893758892902965191821c288d4869c9547b220cd4884dca245efcd6e7c6e56c86fca1dbfde4425385f9d0db2863a8802d10bf9a52069f0382f2c5fda246b8a860f36bd3ea243c8ced057172c45efdfbf373e372b28735dbfdec851094e17e5b2863a4a40d3ee86200b442962fe8382f475f0950b82c98e168959e2000154ac5df41d79db1c91d3d909e0397a14b2cdd1d521448bdfbf7e6e7c6e5650e6bb7fbd90a2129c2fcb650c749481a7c0ee85c192e4401688503ea12c5fdff42f5551d7c24d9172624877aa7010b01d55a4c62d35d7d589630e9bc4e44c53851378514d968e82f3e010b1bdeab0f5e68427123d1ccaf1f592b82160968e82f,
0xd6bb0bd572179f20d565497ae45509d07f46d3a2b915bf050c1d6d36bee0b858db31c8ad90bdf91e5f396c88e8499583f003fa76a7971db227e47946e09227d63e91052c44e6dc6fdefb9f1b95943b7fbd90dd91094e9aff317e5b2863a5a0bd29034f81c5889235c5426d7a09f239a202a86139f7ef7e6b8dcaca1dbfdec86ec884a76e22fc735b2865a3a0bcb16b4df1d0c4008547529a85c139c02a95d7eda12892248849c5df415c892264c05fdcdfbdf73e372b286aadbfde9aff39b22f81bec049a7070beab0f5e9642711f591c89229af8590c770a394b3477482a11510b2c2104726a458070a2f7e6bbf39f1b95943b7fbd76dc5cd90a2129c2fcb650cb47417a5258b5ae09ce12bafdb415a85931dc9be3a188010bf981a7c0e5551d54c22f81cd11f6024d380256f7ab5e6844794c869c3758201288e9f6135f0b218ee147,
0x3dfbf39f1bfe65650edf607619f0188190d7d1740b52a1ea9719398115fbdf73e372b2876fe4335fe686ef398177b06da638b4b61ae0a15081a9793ebd3020ea7c44af4cc73022a77c2884730bdfbf39e86a627d8ad1ba185efdf9cf432c3deb7d432b24279481c1de46507eb29e1788617bf7e73e37fce6b2b642a1dbfdebb22129db8b990d9e2f5b26f825e3998e35af44481ae0a12184f50b82063571fc0d0e93e7de0df8e83a83c3c03f7ee5472940d8032d564d1a99ce05914f08f6969518430adf8e40d3e0757217bef1f801fd3b4e88e444b9aafcaec1f4983d72225e0a105cc1df48fc85f2b07e01d3af09411c88bd9ebf7bee7c6e5650edfef642884a74d7f9c72069f03ad998e2d35af435c8613d1b8fc6709cfbc1bf1d0750787807f51c6c05cbaaa33353116d9147206b7eb9c1e6d7d9636cdb22b659314ebe81f803cdb22,
0x2455ce7c560117b01bb3c5e6b383dc81b850b10b71a1d24504e30643081441fac820370adff7efce7c87060fde588249cc70a20b0428744141824289cf43303f0aba2b0e0dfbdf50c9137358bd9e046dfede730814414743109e00818ba46e1041120eb3d33b91542e081e82c704486604117b07c3158bf7bea19236fb9e39cd836cb50690c2d71c942450654f837095c0bbd4011dddc7bbc91376c283c66233209115bfe3fce062062e8488981435f9cff84ad96484377a46e3118b6639047d1246070e3bd308d77eeecc46667c227b021609d1c89cf486fd118f7cac7945066ac33980565591ce1d7860ad37c2d9102e0892303871dea046bbf77662333371130286f7efce7a876ff781105dec1f081b712f3586ba86979060fdeb9284275c7f0890cc0dfbdf50edfef0220bb9e39cd836cb68352f06ba877110231a08280e6d6f84486,
0x50edf207eddef1d5d288d85079f6139ec099bdf8dedf435fa4190e0c4087e7782321805d9f12849b043033cd6faf85d3c0f6a04bb09b6a47d85f6587bc8617bf7e73d8157e8e07309d4286a0a4253c870bc3bfeb6045efdf9cf43303f095921dc6433bc9123283f594f0bc60457e73d2188c7bf21e58ac76c3985b3657a9b03af1ac74f2c2445f0b0286f7efca190be892268fef2887b420e062f253f08981217d1f855c6e71efc86f7d43246df73dc1ee66c19e2f359e98228192bc77cf61305078488adff7dcf8144e61028828eb74310a080f01174204451303f0ab8dce3df90defa8648dbee7bd80d1707b99b0679ac428192bc77cf61305078428afc86607e1f7d43245cf571b9c77b01a2e0f733606b17b3d6ff6f39840a20a3a1884f0040c5d2310820b8fad22821456fc19f465219d5267016c85e81dc8afc86607e1f7d43,
0x1fa0fd83b771160f22c3d80dbd1150b2732fc3ec296041da224cd4f02c9a2251dd10269b85deba21cc96eafe091116b6ea9814592eab84fd44621dbce12ba1eb0f01113a224751dbce607322643e1153229b076ec22584d405e9a729994841a252b3ec253629c18d58448b865dad98453dc3681fa8b82b09cfbf7bec09195fa384ea1432b6592190ceffae17853a82579cc26e0a65044c0fbf7e73e612b659218de43b44ef2bc8ca0fd653c2f08c2607dfbf2876fcc368f3bbd308afdefa876fb02e7c6ff9e4270c39dfef22120c40bc2e6bb07ef5c9845efdf9cf6054d20c8677cc2afd1c2750a1fd70bc89ca7ddd416661ce2ef6045efdf9cf6064190cef33511237fb4c3b8ac246507eb29e1793089cfcb482a6337be76c3b2057e83f3c04d8269acf2c5844b0cc3038e7c8cd986b05371005ce438261139ec099bdf8defd20c86a6,
0x44a6cc5b1b4aa628fc388ee5aa51bd3680afb9a853a8abf017d145af8b722ae8a3b969e885746a22a168bf50b55c0af03507ea22ed42948c62a18c25d14f6e6426e2461ff15e6b44dea1dcc0a288b45b8a300e0856c16a72688483ea251dd28aec590753d489bd439083d37716a2a8e0b8064d444c44f5355403a23bd5fc13104be9a2bf874426a22622a03cb74413104be9a2e882457f0a4c61c98827481a715b84a0126a6642106aa23327ba420532612aa88cc9eea9414c0a4a9225362a10d3847411d30ea07a2160a9604b97a02915342939c29991dd210313041841a680299a6269e488304a284fe39708402db483a520ee04a4065afb7e87a114c222d894416084ea01289534e80db04513181608e5c2f58513488da020c6c44f5143971b114d214d2b1340a454aca401930c58deadd85023f0a22edaf63a2930d705ad6e4289477482cb3b911ec0f5983db22,
0x5f65885e4a8f38ba21053d8e81228ff8af20b057d85e58f2afc92e824149e0a998048643a7713c09ec5c504027f1eb0f58246a2340c007b0149e0a998048643a7724189e05c4f5823681e005b87a0137a436de7d27441797609d7ce17604caf2afd865449ec5320db06d8293849d08b3ca0a4f92e03c0086803447ec0d1044eb85ed0061102068ba1022831021fc18535099022b4ebf0115114b0cda5a2a3368ed826be9285ea8e23ab32c3152d0b3a281d9054d0a4a12a0476185212958a347749502a684875bd200cc85e8a9a1109991ddf76b74e07aa4a8153429294aca8c52115f05ec422b344361d984a3c4da39709516aa612d511ae0a486a08cca482a961ae0d40b043aa0a9a149ccce6f83eba429a875013a50d714f456a08e74c152b147052029009bce6851a067aed1a1380a189bd43d6f218b1d30c3fa0c3021348186bc0627d39c08959b5180730142a8abf40e082,
0xd0e7d42054c42fb42479e700b72e46c79f507153151035f524dc06e9c04e221f7bb2713902687414de271053e81cbc8e547915f3dd2f430d469c0122010d0ce4de094a7d440d7e072f1c2e8bd85cf7c7bc723b6a8e8697a8aa45c28c99043d6788eac1643626e04d0f990e0990117a5f17eaac1284c33be50d0caef8aa3332881bbbab127db263050397a5f78e68231aef75e9e95164c61beafe36d9a50a0778e6832f8c6bbdd7a7f99a117d31847a6406bb9f5f0abb4f9a302c1c98c140e5e17ce1745ecf7c68c0bd7f915ce7d41c4c80931835dcfafbc38daf843bd2630503bc734197c635deebd3fccd09785f40a0d932070bd9a337d293189421af5fc6d8f90e472201320281cbc70ba2f67be347afa92e73e96a7228704c609a181cbc2f91e79c4a7d18f63ebf41c7080d73e745ecf7c02f914a121c21018e48a0a577f417a0bd02,
0xa8ca2f0f917a5fa30bfafe91c397bdc177baeaae78a821e708951946072f1c2f67bc017b6686acb39c2297e8c2fa631380949b854d4a173a50a8ccb8a30a072f0bef0b3aecbee8dc8c775059294049c04dc26335f4a0dd2850397b8d16e9d37024e026312b0781cbd2f9c2e8bd9370f7c7bc6d93917bace3494217da123c0be467d41c8ab1d39022f0be9c037d5f8bceb09c0126312b0781cbd2f8be9c854f41bdf1bd3d97175aee8049bfaa5b4de4f9381c89e73b7724e0085f54e5fd053888e5458f8d1afb1bbb1dfa7dd6f5aee8787b86a3a088e17b346a9893189583cbfafd101390a986f69dee87b2713902a206bf0397a5f17da18a811ee103ce2a2fa72b4e839638c3b644a5a625457c77c0e5e9f3b0391db3df1ee963ea30bca1a21e22a8cf0b4c52fa6312b074e46bf039785f385d17b3df1ef1b654ef759ead16002dcb91
]
private def stream2_2 : List Nat := [
0x46a2da217e0bab5102072f79b411f20f10e0c9c3de4fa84114d5d8f708c3b644a1fb0548f22be79e3dd2770d308681ef050397b11174db1ef93edb29272341140e5e97e8c2fa55110aa4da66b05d6bbe826fc5eea0e07c33ce5df153f066636137787a1ff0f683583a4e7bcdb4d01d5894297e8c945575aef262f0bfa092f25f1c328bdc20d90e33483d1b87ae9f3e202a2a2e9a08a5fa325155d6bbe9a4c5e17d51528682509df2ef6666ee938c3b689ca34f4ee34110bea9954bf46b9cccd3e8316d045afd101938339ff0cdbbb332eff5fc33be295433e0dc5ca88a072f4bf4617d28df57e2f54db36aceb0ea01ac6d371c0987a792bad77386e7b05a8e74023cd107c1e5011fc4a13c2ce3f61c2281cbd2fd185f4a25e4be78651544e154d3815575aee7f87b835439009d1c2d35ccd89f50512850397ae7434099a1e9d3802,
0x13dccc4d08db1d40e5e46a3da8c03801dc04dccdb54ac69a57c2cd2b026842540af88ca5612a850c61c33ccc583bb00779b4631000a98151035f4c62da1ba67e66846bc1d2a5fa3666a4a983f65d8fd82d7c6bc1c374dc40e5e17fc33ce2e21f4e4ae8a0e35763dc230ed9129998a7cec0e476d05c5740a881af86e99b4235e0e9b881cbca53e3f622317d7aa8c61db225153029f40e5e38d38170f22be7ba5e861a8cfd824a17cecf682f413f62db7b8d2da2a20267e6d05078c9c1074115ee87b2713310bf05d5b5f4c64bf463f62a74209f4a905cb69e700b72e47b75b453ed7d5381de39838bf05a722f4b6af9118b6885f3ac686e4a98a072f522888a73df217272230577d102f764e178e76646ee88c3a4482dab68a239ce5e9cb434e40a91bde072f46310d84e6ae17328163b02049b65b6529240a0ea88fa860d6d140e5e9ee7df5447b56d,
0x14af53e90e2fa4b89c04402641e9a73d2264e0828c016d861a32ee36bae854776d20df694289f50fa4e551d140e5e9ee25a7ecc41fa88d0e5685129510133f3343af8d783a6e2072f4bf4617e8697a8aa0827f83a54c3d257c82e3950b39c7a44750397b8f1b2030af951c94618236d7ea2393952be0a072f4f712dfbdfa931046872a57c11d51025fa1a4553072f391f138f4604a50c10f2a3b3107d43eb1eda1505ea62d52a797a695f15c8b1c74850a228636aa540cebca54169a57c2cd5c8253c2b92bd4ac0a072f4f712dfbd1893107b51a88c011d51025fa1a455041f340e5edb4da0b8800cce7b80fc3e96fdf96b2e6aa7a6cbd2418f28c07a4503979979b6d8eb0746a3da8c03802340ee026bd29585c49d53227b2bc4c87a44660575714e65392b08b88ae97a643ece5f09ecaf1321e914ea660b2fb314d8ea528f2a3a6ae66418f38be662c1df50facb9685,
0xe00c6d9a1a7ce62cab2f0cc78a5b44f4a51785f9f50ac7c68f1bd7323a7af9ee8d7c3be1798ffd7428bccd0a632072f4bf4617e4389c0bb416990846856cdd4034e4758a1442f81705c0e5ebd50a7f818dc00358de0f25cd3d6d1860b87ec9202030771cf6d7de3f029da144fa87d653a398a072f4b32518f2a0305039781fdf7ef45c1fb0451cdb2389cca3183bada297c5f3a5deebd3f1b39e2d00ca319020a14498c4a97e8cb69fb2857a6ec71a70243970d1e17cf48a5fa317a07a206be98c5b4374601fe177bace8fd899f99a11af074dc0bed59d61cac7db0d901942a9786b887d03ae182a22a17d99acf36d855f694289f50fa43922cf053dc4b5fa88c439242a8e4ccc436db51977bace8bd3e76050abe54c23b1f8db68514f712d7ea23109554c0a881afa630374cfccd08bef4f86b88a0e4871e910bf05d1035f4c606e99f99a14dc4bf46,
0x1db8b9370536db1d40e5e07d2ddf7efcb771aa255c13ddb4ed365858a3d9a66e8ec3091e2bd3b36f5488e5ac409b84e4a1cad02993704745edf771db72d4b41f1358485702b434218513a87aaea26a30ad5858268413a9ec2642ea51074d1326e30a0596a5b45ca2c3abea89e4c861209a10ce067433918302f281cbd2fd185fd7e881a542fe7541b9d9ecb9c275c2f7802f6cd0d59676080963b8e2c0b9c140e5ebad938bb9fe3f3126e1333ce34342885f7a6853b3d9a37a44f4a6312a0797e8c2fd0b7bbc731bc1f4fbada75de73a0a4f96f918cfcca7a8c61a145ae6457c87c6dc13eb7c14bf464c63d342def8de9f75aef39d0527d03b803a9a778e60e945e17da382e31921c3f60d14e9c04400c34e82e4900734063ab25d0f9f5a6fc4387e6245e3e81e5a75f78f989e94c617a5fa30bed0f9a85a0a4e674bbdd7a7e36219cf16d8a75450a281cbc7f8,
0x81d96092b79872fc27b14708140c6b13224af1a1095cc4fbdac4531862a30b12f826317053183709aeb8ef5875fc31505b681e7a00fa5bbefdefdcab802ab2b8b5eaae147616396e6034d451e2b13049fc8eaec56e10015702fbe072f0b706888d8ad4ee15e88dd31872c9b820f55d5162873c571452fd1938016db1d40e81026e38a179821e555a02a6aeda589dafacc5c91082fb2b2caa2bd95e2b80b9295570abc2b451308e8828b6c750397a7a00fa5bbefdfb8d5c015db5c516e0d111a0770596b50f55d5162873c5714492b6f5a89bd35e2bc15c04005944dea8427b125125a0fcf42b551f4761638a92f96e6034d451e2b8a21fc2caaf049440fcf41c5495450e28b4751dbcc3afe18582fbe072f3e29e8b706888d03b813a9eca9c37a6bc9f55e089884daaa15c0ad0599da29a7eeacea1eabad0844d4615ad6a291f195760a6281c2db64081d06e35cd89b817aad015,
0x494f4925f3043ca072f4bf4617da3416eb5dcff031b80273c1faa8293ea45380fba3636d367c2138910d3acfdb8d1d60fd92401cdf3eb4df8870414548c0f2fd1aeb5ddc0031978ff1e64c8122091022f146eac878619b001be3e9b89ce23605d583f9122f0bfb69b24e347583f6490091139cc318e3b8e6f99bf09102c7c2cd801de1e0a7922042fa53d2497cc1068e072f4bf46d3f1b10fa73fc343e63a39e3aa0a35a019456da0413e0b522874b8c0b84505c1c6b62605e60879415357c5614680afcc5df410192211b0b2b8a7706ddbd5e53220a240a0e612b8a3e8fdcb96afc7d83990d3041b1215f82ad5b74fdfd6f30ee8851c3120c8895c114a0d786a45380e60475b60bc15c1c6b1cc2cae2aae147616396e6034d451e2f8a23adb05e0a9823071ae112443e818b8fedf2814ac547d1d858afc4bc8004047301a7e28e62cb1cc09d50f4dd4d820504c5cbe707,
0x41e500f7c415e9140e31ce783d050f681e8b1bd3e072f582d4f404023cf08a0f254a44a302f6cd0bc11051250bef4925f30403d414ecf668de91253d2497cc1081cbd2fd185faab04a1bad773fc5032820d4d4cd6d0090dc3dd07c1e168ea828d9b1b6a0a2ef1277824f89d70b43ae02d0e0d1b540db24405e608794d52b40380cd486ebb9851a03ec12b9dc87a2374d4883ed82f772990ab7f6f9e4ddc20f4dd4d828728b06e88d4883ed82fc1fc891785f51d858ae056e39619bfb7cbbb97b255587c8b6e6814601dd4500ebb84c2cd1d470f4dd5fc2871468ee5700a072f23311705695a2e4cab35e08d786a45381a904de4f6062d54e4c4a3e8ee905381a60d48aacb25ab96db5628b09d83221bbaef27648833522397c4ab704a6434c1a91618a6412b814e08fa9c04adc47d4e06bcef5618a64140e5e07f7d3f517048813d2497d2fd1905bb1c69c0b8505,
0x567ccaa415e88ff322b77dc50c2602810915862c534d52009681a6ac51d1048d3d1d35207bbdc258627ee885a00947d1d858a207325babf8b744839a90dd6cd851a02573b951f477d8396a7020dcc86986243662374d48d9a990ab7f6f9e4db3117947d1d858e5a9c1cc86986243fb7cf2eaac956db5145181b3119a4189dc3ddeef66626c0493cd03771dd99866906ef70c3d10bef4955111ac103979d40e5d1b47a6932514305a1d094b8617c220b254775c3c0816ee117861db1463089277786eed4ccc39e5de8289285f2860b24be7a4aa888d6081cbcea072e8e4c8744465cd19da5fa35d6bbe9907c1ca37c06d891170a4ef040bc0bddcc10f29ab40b3327d779cf28194102b5a99ad80701c370f73521bad5036ddcc28d01f6095cee5dc24a81cbd2fd185f7a4df57e2f6adb37501d631be067e09b81ad3db0861dd70f424bb87b60b53d01008f3c238e,
0x69aac4177a69853877a25822c50d30a04122e11890187a2c1e5fa3155d6bbc0e5e37e1c000346622e279ab5480c2aa43995621430980a0450a399098023521bb64b0a340ee52b96488dd35207afedf26bcb26c912d02dd0f44ee17da37a74d262a4a81e5fa30c2befd07a0eb85e3fd086117e888d6081cbcea072e8da33b4bf75aee05a1a10e140bee88cf8f6951be121e84886c24fc15e81e946eac878619b0011e3e1e8a5fbad773fe24eaf437e4910731dd5e827d055a45045e2bd05bbcd999835ddf861dccd20b861e897c30bb85f7a4aa888d6081cbcea072e8da33b4bf46bad778565370e4d34992907c1ca3e2c6b7dd9810747c24f324b0488b842f02d0e0608794d5a067c1ea6c0671de819410fd35335bc8e1b87bb540db6ccdf870000d1988b89e6ad52030bccaa4158850c2602811428e64fd08480dbab105a69eaac456a3a2152026f30f2f85180900480251f47,
0x75039746d19da5fa35d6bbc2b34d264afd1de49eb82cfc1f592221791394fbbb332ef39e0fbc31aca77a4fa4388686604f3059a8f6ceac8fc3ca6a982139ff5fdab5f508c8254b900197393d2527591dc4213b6143dd364d3d5608b14ba4a619d9a70371acd38c431288327fa11a75b9930d3130f5e53426505348a303181458c39a704b0c58e2323ec61c30f1870f44c2c34d8561448b8e5d1889ca7222f3ea14404a9128c45147fb82abd18514bf462abad778566985f68cec8686604f30bd410d6cf736e818d4c86e3540ef7afeb85e5111ac048fc048881f071ac590be699b67560b2217da32aa223582072f3a81cba3974950ef7afeb85e0d3bd0a79344e48fc12fd1aeb5dde5354c104c0b25d593100f7fdab6591460ef5588c2abd059d34f554023f44c4ca2612311644af4ef65914604ae2c20a193a9a714e041cd95811658b344c58811d0951644a3e8ee90acd5e82b75618a04,
0x14b31190fed42217da33b4bf46bad774aa2249b4cd60a6de1081887019a41ddd999779cf3c370e8187792ca6a67d677ca8e7d0d885e542de475014e57bd21d587e0fd03fbe9fa8b8ca15f71f82e43ca6084644c43f4297e8c2f97a074a7a68885526d33582eb5dd517507e9c9ed76db20f83c2d21d9280e2ca18c68293e56f819bcf38f399a2cd3a5099a0cd88c44554446b040e5e17e5fa349b4d75aeea8ba81ca9b8723bb81a0631c2dee085eda4b15192db08f39e1cfc229b087b487a3b842fcbf462f1549b4d75aeea88620e9f3161dceb2311155111ac103979d40e52fd1aeb5df4d2617d0d086028505db0c2eac253408241f8cd06c0c446fd1015164e691ff3c3ddeef6662a2297e8cf4955d6bbd111ac1a6932540e5e17dd40d1b97eb813ce78605cfc2ef8a0736119990f4ddcf687fc8760d7195b79e6ffd09dc2fbd2554446b040e5e
]
private def stream2_3 : List Nat := [
0x15186c0129a6c02c21f810c04b81e62793cb7340f304bf05fc06ae684f221804584534a104f85f81f80551966e8ca8c27f1ed462534d805845822c8065a8c0f30790c0ca8c52eedda729f230f41fdf797aa21da69c15f74a03b7170f442f8865c83ac0d1864b8d2fd1aeb5dd8528fb7878342d8040c63f0c870da313bc61442fedfe4cfc86cc386255aa72e408eb07c49f843d1b095689ebfacf510be21baa0ef24f59863475877a6df0c486ca60217c43723ac4fc06b8cd8430e1e848f8851c54431c36e013ec2885f68ced2fdd6bba010ff137b5754b631a0627d36ddc1cccc5e65de2cc39379d1b4d16f16453e17da30721c2117563c20ec2cba82c9e95f1477dc3c1b018fb8790a202a7862437b7ce730db682e0b227564f9e102fb46e5d19f121e8d849f81d62c97c51c3c1b018fce71c39a03d37dd3b72ed9f8150bca2c881fdf6598f48a55c76e5a84df181d5fb6,
0x55a5b89da759e7d0bc6b038f518d1488b43be9d0e5f1d11f008748cc0b20ffde5e846603a988afba5003af9c2241aafdc1645942fb467697e8d75aef0ac4a166141b5d0d0435bc5031a990dc6a81723a33ac43a7e13f41ae33612bb30d0e90f488a12c74b9ba0beb85f18cc09e630bd677224ed0f52d9a779e0e869c87836031f70ca680fefa7ef2e0efda8e0874a702dc2ed31ad45d27c27f13111766882c2262ac86ea26223f77d21013e03513cc60e5c4f261bfc88c26b053813430e1a43a4b96d074e3753cfdbf5ae1c75f74a0a8e03bf6be71178fa4877797948a05c94d233053829a0a3d51c471e614e1cb6f39a03329c0a3d2ccd08e8c29c27f1e88b083cc5903a323d1759f390ead85f9a047a7d029a086b85cd3b29185db421315542c70a685c88b087e0e4e6b15ba62988aa351c471e614e1cb6f39a0338f443cc28447a2e93e0d805385546d796de7347a653812fc1308438d951f,
0x49822791c0615bcbafaad08686236d1489268aa29f6be828674b929a800789443366927a4c263ec29a03fbefdea94c344d08bee3c72429a0a23987d8a64c7fa30a21cc2fdb5e91254bf46bad77ca7b5d8cc98d0d36b85020126f96e7dae6457c77d93d7f5bb0217853a2ed0f9a6c818ca119a5fa30be218b235c630ee724d4be79a6b93114bf46bad7717e4da67842060cd20eef73b330a1bbcef8e192330a5fa35d6bba56526360f99a730459a1a6d70a018de9cf4e92a7ab65085f68e5fbad77a1a6d70a04024df2dcf81c31b4e60d3ecd8b70e83b74fd4b5af3111153a6f2f54e5f647dbc3c1c9b018fce71e97562d9e08c283fbefde8b87a457dc9026d7cd8510bf867a60bbee6db969d955f3950be80d5c0cdf128cabc397a442f9720eb02c8b285f68ced2fd1aeb5dd2931cf4361a9940c10ce79434bbccb6b6664283774023b926f085a1,
0x1c6c7dc225c7018589e2ebeab0c1a10d0cfee2508de9b14f9a6a04be47a0d8024aca17da33b1a70ab4fc6c4339e1955433d1b97940b36d4b05911085443c5c30c8b3c95942fb467634e61a7455a7e36219cf0caaa3d3605ea198bc3cb21910bed188673c328f61cbec947d8ebc0b077a049c88cf90b0870e44d8024b05af31f6085f72f28161d12319928aa8ec651ec3b3c7454952fd185f257a8bc016ebc8701c968a0a5b476f14c0de9c71b1f708971c06162792e85d7d582a3421a188db452249a2a8a7dafa0a19d2e4a6a001e2510cd9a49e930994d07d80fefbf7aa52191150bfa7e36219cf0c9a3aa686ad1ef46e5e56beda69c14390e888cba0a9074cdd6d1e8b3c2fc170e477468b4726b40c36d165150bfa7e36219cf0c9a33b55254bf4640c6cf31cd9d58ec082a679ad14141be4325c8a40391c8a843a05a739e505ca71c64e,
0x2b42d603d127af88b706888d0494bb6ddbd3444faabc2b80befdf52d07ced96dea6c93918482695c0ad0c289d4cc1d9bf6e94725558568128ec30b34cd91e766a4427259743e629ec272092b2aa85f68ceda7e3673c34e21830d2a10cca5fa3432d6360746e5e4c9de97c9fc8b5ce1bbc21505c9f4872114c843224442152e14fe080b75d1d18c64c2590a8878b859312f906b07054f90c0287678e8c8ed5454942fb58d80be4301f326cc9c5710e971c532331153e4be03e96efbf7a7927a06c86e820cb4df87003682340d8026b678f415704f45b882037e1c011a09e4152802f7ce1aa97c1678e8ec650e6b2f90c07ccaa2a4a97e8c3ec1dc9c889c6990a7039f093e0a0de2d79c260fefb96fde6d064c57dca516787247e49784c554552fd19cbca29905c4c853ae138d0c026b438e8caa8aa5fa30be4af4c988bc016ebc8701d141514c82e06f4e,
0x5bda3425720fad4100b73a99bc69a86a523ad16f736a0805b9fcf53378d350d4a4234054ff370e8328725554bf4698dadb39839ef31d8a85f257adb40b5b43976f14ca76f671dc31c02b407a0fa5bbefde9f09b69d46e1cb0578a2273246945868434311b4080afb9b69d7d007a228e1360fb2b4091d88e48570d15f617cda72c7ce4b2217da33b651569f8d88754952fd18e786469cc34e90c10cbab0c78102d4d9ca29001d1cf82d0e0747a874b8d9308685ad1197125f07a6c007d2ddf7efaa26e2419da6a82b2c86f3d04f5f116e0d10ee15ab7b3eaaf15e052c322fbf7d4b41f0b2d1d8ab2d2b45ea810364cd224cc0ae8bb4e413c715d54612c884d2753d84c81c57528828e1d32244a8c0072e59266cb2244a3b0c2cd336479d9d54148943c936599a2bec6f3b415c5cd8029745394d8e8ed541e83e96efbf7d5137120ced354ae13d00df21,
0xcaaa97e8d31b5a19d9cc1cf7985f68cec55a7e3621c390208ec5f27c16d0a2ca766fdb8fb02d40ce727c7c45ac4d83d07d2ddf7ef9e875aa3895cdf841a0805b9d4f9ecebaa50c3303421a19e5a37a6f9aab0e1ccf0d14adc8767449683f366b4db4ea3710406a8b73f915d1a1378754a184d068434314788dd5a1470238d79970a8b042fb9791d123189f0112bd590f96d114c72476085f68e1c9595552fd1a636b433e62ad3f1b10cc9020bec951d971e6f70beebcc4080b3d2fd1b673074fc6ccbcd92ada17d4ff370e867db39104aa98dac2fb46762a1f60583d3a24e701f4b77dfbe2a7a13e7602d63ad76d1d92b9bf0834100b73a9f3d9d754a184d06843433dbf2d1b8f469be690eab062270e8ec179fd4cde34df2ca389f021d9d0cd45004b3a24b41f6b4db4ea3710406a8b73f915fa9f3d1a1378754a184d06843433db51e2371e821d1d829f4d10abc56834a8d0,
0x19455a7e3621d5254bf46cf33a746605f793d19f321cb43401f63a671a1629de48ae3cdee17dd0d03401256515550bfa7e3621b46768659d3302f8eb3de697e8ce5e5db9d136d0b40b0c90209fc74ce37847d08cf91508985a41203e96efbf7a2217c835cf414d06001b5611c1f922dc1a0153a993300c6dc82050caddfe03a4f245a69a215a901056c1324c895a1e494309a0aea8714789d81c7c912a00641e4a8e29ac33c9125313fa960df25539e488e9fd872c1a02b4161050c2682baa1c51e276071584095017cab714714d5c8b1458409cb56e3795b82d36aa868849c28ead01153a99061500247823a3835340ae1274201d311e80da13d0cb4374440a1d2e1f20404759ef34bf4617c95eacb6d02dd78bc2591cf2c5b4359c993ede2994edece363ee189e397a6a1a9483300a1917da33b655515254bf46d9cc1677a344427f3c91c8788c633a24a,
0xff53401c8d71f387706bcbd0e4557ff2ceb5edba8e23ba415989a0122f12a03441ae176d797a9501180319fe52a02754a184d04da1a205494a4e5343853323bbeea680c0029bc14a0749488c6447607d2ddf7ef9e872f36d3a8bc8a45b8344a4851f1afec5d52861341a10950a4039a32911775ae9ab00a6a3a5243add3d9d8f622a766ddf52d07452ea94309a0d0868652b14788dff2de72e753234f2c71d357f0cce52aa88a454ecdbbe938c0041ff3490676292ad6189fb7b19a4027b0a39d8b00269f362916fa7651c4774844d22b56a45343b9a3856c5341148b4d435608b0051d9d1753e7cde34d437cb58208ee901e2066630025398a28ec4c002af39713103c412b63655fc0e12711e227527115f63987b36dcb4ecaafe906fc0794d5be69203a483468877023a35ed086ddd51b45e7cde290050c83445284354d83a411d85f6f24ba06801e83fbef2e8bc9b46802867cc2fb4676,
0xc1e8cf390ebd5033e0721a29c389d3c50a30b2d66e38885fcad3f1b867cde4daee5d1cbf46aa68ced3398279ca067c0e434539297c85421de97d0ee9c680eac3e214794e6f05e18379ce0e20fbcb819be08a17dcdb72e3a1cd5f82d271af1d252d1b72960e223b54106d4b77dfbf2de5e6d24e22f292835c7549a0d08686236684af397246838e26438d94a556c30d0d5c254383889478a34774d0823421b349ca680d706b821ae2be0b34346b82a4a28e238d735da4221ae680ac6b82ea7cf9bc21bae88e68457c1a1054941e2066ee98c1478988d775d143afb9b6e524e63a1c8dbfed5f82d8749c6bdf383a46dcd529652d06d10728bc4a8525305a4e534074835c2f621af3ba9a41b44a388ee5d211bce6851a0d704ea93413589b47743911555798ed2fd181c868a721617c90e305c82d39cca6fb1b66db969d954d101ca5430337c55e35ca4e176d78e91b7ca450e,
0x1176d7c6b1310224be17da3d3f1bf35aee5d1c3a67304aba7ab1daa9f194e83a66eb6756147860dc231b41fc0efb21c63a8e812d9f2076a82186087096efbf7f2f369271178469140d9a4e5343651b4a104d05f852b0cc836898a019a1a5180ad7e064c1b4446f9fd4afe08a050822809cd5358d2cc8d179f3785357f051827606645015f736dca49c0e4749378c169384386dd5f0ba91ac0021c0947b35cb6003789b068421c09dd734520365114a10d1d2467b43a4155bcc76aa2a4a17f3db692f25f7470eb8ee127612fbbe30e8f98b52e859c6b83be1aa283583e96efbf7a2206b822aab7996967aa9741d1da5fa35cf0ec265d9e17cc1bcc218f62d614b07d2ddf7efcb511035854f40fc9e4906768d0235826b78a3029ccabf81ae0b87b35540ab06f468024743fb0e41e48a0e99bb5b091433e617da33b651569f8d887552fd1bc9b5e6772,
0xe786438bdaaa5fa35d8e3b9d2b8b57451c72fa278834a2cef257a9b3ab1d80d68e04538521985e33c10f1a8c171930c8d5985d9cf38de5d7d568434311b68a449145fc43dd29a8225166d26ac927a494d2fddf58410c8aa9ed2fd1aedc5b5b3d73c3235c86447dc7c63e201cae88c9d810543e62ea22895eb5170a2da1931561ae0aa9ed2fd1aedc5b59cbca199b2061a1ab40c21917939553da5fa35db8b6b678c8a8e3b9dd810541471cbe4584702278834a2e1d05c64c32356617676f2ebeab421a188db452248a2fe21ee94d41128b369356493d24a697eefac20864594542fe9f8d88754952fd19a33b433e61c6ac35cb5e67e9dc8c1e8e1d71c16497d709391d074f1428c215a97466f91c7b1f797194503fbefdf73c6616b1b8e5a720354154c41b29e8d693c2002ae2358508575754840e2251dcd11dd20944564100080025350d6f527893c
]
private def stream2_4 : List Nat := [
0x8651c845446e0b80a9fee251a699e15588dc16a32e89e4bf46726b7914d3673907ca72446e4ae2e0da7fb89469a67855643221c5ed9554552fd1aec718bfa7e3621a51cf0ca19fc58f8eac31d6a2a7dae072f90d08e8fc447464f6aa2a97e8d7638ee7d3f1bcf7e2acad0d71a1ab23a17dae1463313e3ee0ef40856427445c20430e52ff11559a132257a29a46622a7c79b2210a1f11d02b9d0d170afaf4ebada3211ae0b3c64ec03e60d702af51bc56459e3a327b55154bf46bb1c773e9f8db9793853f15a29a20a1599b7e22686ad03029a0ae770a21a2e15f5e9d7d242cc98474500fb98e564487812e299a48bc9cb3c7464f6aa2a97e8d7638ee776041502851c70d6be89e470116083463dad7ad460b8c98646ad17875c4b61575f55a10d0c46da29124517f10f74a6a089459b49ab249e92534bf77d6107e22ca2a17f4fc6c43,
0x2f8cb9b0a81643a06b63dad13c8e040c03dbf52dfbf2dc34e41f2a8aec8aecec5122b50a1431d9127413c0a2a8a2fc7cc38bdb2aa8aa5fa35d8e317f4fc6c434ae2c8a8be257ab25771d0cb1f1d5863c0816d2e87230514079c475599310c8aec4545f799ed54548dc8665d03e08645ae145f1045414bf46cf2422adc5b5bcc7192bd5932615d8cc63b514507568e305e4810a1f1919f47307c02f3155523725d0f697e8d76e2dac71dcee5e5db94d2060c8a8b3670b25a7cf885f44f03d43c63b5107efd4b7efcb47d0c91537d4642cb1599a6a1a3e0fec13e1e19154bd2a481ff9c3a320512a08119045422a0aa9ed2fd1aedc5b5b3c548dc5d42422ac1e5f6b8517c8237044af564c988b6078471a8b06b8beb24840aa9ed2fd1aedc5b5b3de6a7ee72a72f2edca69030645459b3a5a7c8a87c82fa2792ed451d9cdc3a03d07efd4b7ef,
0x6785c0acad4ba3455f6b851b867c868ab6b2ae8f830d7646bc36b225d675740982744838042ae89ed76f96a90d03a063eade62a9742d1d5cfa7e363e0873b3b1af786304238f65fa96c5786894791dd28abfca2c254b97042744a06288b1f008a96bcd2fd1aaaecf643455967974678eae729a3262818a5d61170e976c70743058f5eef38f603f7ea5bf7e5b12eb23a08ad4714e019ac894d6f67d4a00e804b59e3a97e8c4af5651981ae559930ecaeb11588e8e01f731dbe47c58b1d0e1ccf1128d145a8c38fb8ec8b3cba8564f984af5650548b66387cac88ebccf6aa2a97e8d7638ee772f2edd919f3b2b52e829a40c10d170afaf564ebc5e1c281ebcb10f00fdfa96fdf96b1f13c8e04b945df759df23e22bb17451d055d13f02e01700a38113c93c3082251c3a8a2f33976ec8cfbcb3c754fd53da5fa35dae74543e425da88a23e,
0xae5f490ee0674b127ccd73cffa7cba8c1ae1640c488cc8eefa7f488d09f4ed1ae29f95bcd618962450905821991dd1e456e19ba53e9064a10aac6066ebf48886145454652d368e9151628d80e871db157bc1f3f77de5c939f6eb26cff24202d7a93325bbcb9bc6d1ae0e95902af047b70afba501250939f6d72fa420cd0862c3260f80d706a08cd609454c5455b88e430a2a26115183f81f00a8b146ca0a3342830d1c86634801d26c3b3b916b865ef07cfddf79724e7dbac9b3fc9080b5ea4cc96ef2e6f1b46b83a5640abc11f4515160bb2f58706fc47c7f0b1451034a1a49ac8afbfb5f484be2b0c88432a93698e78ee4bbf776667e22a06636d4cd3c711254bf4617f2b4f2aaac6c431c5ed7638ff1f343275acb1f2d799de28e4608585c0b52e8d157d91eba2a7d94217c95eac993079c4723a20c045e3b4513ab0a3b217008ebccf6aa2a97e8d7638ee7d3f1b,
0x573c1d2ecfbb1229b758634023535085fca57d2bf1c6f4f16468c32438c3622f9f836121e93f4aee2290f8e34bf46bad77c2dd5851d5aba83b4d02829418873621ba0cd0936462d1c7a02011de0f3c2e21987e970399b8d207c64ca2ed46ca2c2de019d65a1edf813e85b9897bc1fdf79745e03a49cfb4df8a2829c28809f0664a1e1d97e0ea23e8a696115e03f8696abb70a5cd0f6e0e875f74a06249280e9273ed7ce572fa4de66b9e7fd274f9751835c1aec48a8b146c071dadc7cbde0f9fbbef2e0ea8a09f01abfe1398630b70afba5012501d24e7db5cbe9097de4d0874fd262c32631d07c06b83e440e3b2d7a2f03050d645458a364bf46bad77e30d43a828cd079c1cf8cbb5061a390cc6903bc10084a1e0d80c7de8126c3b2be35bd234568743b7312f783e7eefbcba2f0939f69bf2799aa2880840bc8ea3313322750c6129ff25db0e18e83f806440e7c643afba50547092849cfb5f388bc,
0x359e11e4607fc976d7d873cd1f07c0e9435c1d315a851c3327ba3e4295410c0c1c234a2ade4357619304547ea5a2e0e115909542947c027e82310c103c816bf542e1adac6f86e20954bf463fc422e5dbebb451d44f701f4b7efcb797a77954721bf083be69a05d97b21b97045d1446cdf34a4be442ed75f68ed282a3972d3bcae3a4192efcd290ed982d340bd90dcb8228ea052089ee03e96f2f310e551c9a28ba34461019085a7387c885f52a0e787bc88e34345c3ac88df3b3da84083c9f0badc2d9cdfd7c37516643767853f905ca74985478b27607184942fe52bff8e3638e9f0d88bf8d4449369a9b8703a81ddc0e5085f4aca57ff1c6f4f1678de6305a7e3085fca57d2bf1c6f4f16468c32438c3622f9f836121e9c697e8d75aef6e6a77224ed0f52d8197b5d9e688a422a038fa9c612bed1f46b78873d01e7c74b81ddbf027d08304d0019,
0x3b78b27101d48ac683c5f63aca0b0d28b918450e03e011bfbccfaa8ab5f97e8c2ff19d80be32d7522b80f0c5d08e906e35eb31a8784f97282e76ed68b27f24b92147bc68a74369044f712d7ea4c439547268a2d7ea85c35c232fd18ab5978749ca0b8d6edcdf0dc4117cca351ae40c1fe345697159ee03ff7e5bcbd3bca9252c31f04f3a28a1178749ca0b82ed75f772d3bcae3a494b0cdf93cd5f818f80880430c54e98664f754c0a081c262a2a3e35f49c2ec7c074c3323bbeea66141062c1f00b05fe6af24a0b5faa1adac6f86e20954bf463fc523ae24a4f701fcb797695a513c3afd50d66f86f48ebafbb969de571d694880fe90c1b9c0ff9b0e79c54e98664f754c0a081c212504aec47ea55442b20a5c544fb430433382b72a496bd4f97a69ae07d58e2bb0696e44d7d873ca92c743a60fab20594332cc89d2052c3b829e1511fca32a842180b95a76e5,
0xcf0d1099a16b4cf8e9da37f3a1d5e692922e0a5af525389a4a7029a4d706a05824d225760fe29e934999269139a23a9c17f03c435013b2908a3429c0a9a04f82f64372e52013a122c8a251c4789a2b507b04f811df20b329460a92888dfe32faac35ca46ab5f0dda12a97e8c2fe8bd1e2ace876a271bde1f18ac9d2b2243a66f08e2a23d3914d34511bfc65f156be2fcf9f2141c8f013ae31ae0b2a8806fa56f33ed14f93b3dadc2e46032810e07bc84e1f22aa97e8cde437f799f156be9435cd9030758a9f376d732271a1a17c0eb27ba0d733c7c88dfaad7c37107799f154bf4617c7c1d186a889f2ce876b3b1bdd17d90e7af4b683e4554546febe2f93e17d48ad67ce93260f910be4af56505baf16827c090e083c0706a237eab5f0dc41de67c552fd18f4e4d2ddb5cc8afa0b9dbd945022d0588a462a2106a8a87c105c,
0x9be796b01084687cbd5941e6c88dfd7c5fa0e51e17011e09766e6c88f9caa201be94acd082dd3e76023005c65ebab2217eac6ff197d28e979556bf2fd18371ad591335b8f36654197aed15917185fab1bebe947caab5f0dc4cd08d6acb5a67c842397e8dc79ff0aba71ae523d1e921d2e38471d198edd377c62f334cf701f4b7efcb797a8211409386ccf3229b22beee53b49398e93b0a7134ffa494b0e69114e07f122e0a4949ae1be2699a447009e6af29c09477349f1829253cf3802fe07f03f815282a3922e0b35cf3c7f0bf87358d57c2c80d404ec114609d8684f4cc983f8171bcaab5f37c371334235b5a67c84233e62f33dc4b79cbc88dfaad7c37133425435b5ba799efb1bee53b49398ebca538ff70d1fc60a5af5334af246afe0a10518276066bc8ac39e5792d7a9554e994f45760fe07f0251dcd11dd2052c566533305874b55fc0f10a104ec,
0x1c915a8ac8c170516bf5435b58df0dc412a97e8cf902881fe11d8e2064f701fcccfdcb7971e453a724fe6c36bdcd9e7fba3e1ae0b7adcc9840c1239f218e276bf54359be1bdf74ea06724c7615397f9b0e79a3e39bfdc0134d2064030818251c477482b31cd16bf5435b591c6f86e3c83721cadc88ee902962b0150840c3944b3c7d842b0a88e86d99df6b3c39242afb0288098561844a3fb35c30a2251505cb1e9d13c617d56181441cb87cb863fb1b438c06d0240c09674a689bdeab971a10d0c70c2371243e455455946febe952fd185f3e5a1ab31a35ab37638cb092e85b68aa6cfb5cbe248e83be2b2237f5f17d4a83947864247817d9bdc32e3f829a237f8cbed70a2f902c20a5fa3651f35663529593655915100dfd7e8416e9f2303a85c78439de804a540c68aacd0d51bfafcbf4617c371ac4cb6d17a33667d8ab3a1da8a0d36384721,
0x1ea8afbe569408e92efc9db296872bf22d7ea86b6b1be1b882800206103042fbebc3527237eab5f0de2c48410d71c3e01ae5fa30ec20b8d67bc48712288808c614a10308003a1d80b5faa1adc894171ac6f86e20954bf462061d44e0ff1eacf701f4b4fdcb7972569de54a508e424a14e2c329408df97cd340bba4e1ae52815f64ad3bcae3a41c24a14e0951ea8afbe569408e92efc9db0e554652d24d74654613f28610705afd50d6d637c37104a95317d92b4ef2b8e8f21f604401b1fe0818dc807494395508a8820e10304d082943abeab6e7288a58e905422a2083840c14ee2aa5fa326f11cf78cf0ec2380ce43c22c1a610d01d809be93aa4011f83b01d8095383c25ba51651bf55af86e208d6ac8be54b784a97e8d3e7c82913b1de1ae217c83c8a248ed0cc38b1d61f4ebc5e10f0a68da1acc2d38a207f820644e3fb51c474a474a6a0c16fb9ee03fcbe0a2a7503,
0xd33aad29986021e2788a8f8d7b9a50c28e1993dd555b7522316141124f1326ba50c589986022b304e9c488dfaad7c373971c35bc3a4e505c6b3de0412a97e8d7dc8229de571d1b1fe11920f0380ff9b0dcd6be79a3e412a78f56f152631d0e98440d37cd56456eb2890db73266623d46a69950a4ea9984c01e3788aa51f4848c388480e30a1851c6de4d54630125f104c122d7ea86b6b1be1b882552fd186c7f8a3e35ee69caa78f558e874cd37cdade4357636e64c11469756754cc1e37892749d337888cc9eea8a23d458f544d61e41101fd254036e4477482b01508a8846519152508184a88a58729ca223a2a214f08c903042f952de0dfaad7c3710435c70f806b97e8c48c3e962c758727d7863b0a45d34fe271231905c6b1030e90307f8f567b80fa5a7ee5bcb92b4ef2a5284721250a71618ec053dc37e5f34d02ecbd90dcb82294a057dfaa4ad3bcae3bb4fc9250a704a8
]
private def stream2_5 : List Nat := [
0x2a5bc55655100df4abc4ec048b90e083c4603280f7909cbc4544037f5f9f3e4149d1c449de1a1d10788c08b03cf1f51780244ac8be54b78aaca37f5f4a97e8c1b8d620e0a3e00d71d0541d82fa9174f595af2178748eb0a9a7f231861b94171ad78a06100075788b5faa1ade1d27282e35b1c6f86e20954bf46bc4e8ff104cf701f4b4fdcb797a7795e251c84946be91961b9b3cd1f0f1a947d61c4240718049991330a083165e2220ca51c489ac20954bf463a3fc1caf0e3afba7795c778924a49381c06d7d272c3736099e7d5a3e1d32b790cc98a144cc18c209163a49429c12a249123a41f13c488838fced712237eab5f0dce5c70d6f0e9394171acf78104aa5fa35e33dc07d2d3f72d1e44c41fa802ff3caa3906c7f8b0dcd6be793c6a51f47a042457630e2120e94a2c1430a38aaaab148924c9a49de22a3e35ee6f12c743a669be6d6f21abb1b7596193045,
0x88f370862e0f34c4446fcf9485f2a5bc556bf2fd19bc8b6cf0c0b9b455c2818d0d7c7448c3d244e9d1c5822d083cc465db1c1719d888a2949f4ebc5e12cf3cc46299a5a0b1d56fe38604e825bc01770f8620c590787587d45e22983de922132b35455946febe952fd185f0dc6b1056d368267da4b4356d1553c57a3c87518733b638245946fa52b226d7ea86b5b4da099f06e208be54b7897e8c1aa0607c18ed24eb116c860f1a488eb5faa1ae6cb637c372a3d3958f05cd0e0b1164e203a917be2fb3c8849ee03e7ee5a6d0d2446fd56be1b8be54b7897e8d78b4356d174354cc3e8e2b2124b8092841e25d048948dfd7c3717d710818f0ee13a8a5f6864a2c619d61f5178d26f112b22f952de2ab2a8806febf78b4356d0d5330dc892f89cf901306e76173de107909c650098426c866783c67a113e22e02284c25645f,
0x19ed45151a489f206fcfaa8ab5f17e09d0d6e8e5158e9287464b513f441227c81bf3eaa2a97e8c2f8d72839478ab2fa4a1aca161f7a72de9fc45434e21a9048aa8ab28dfd7d2a5fa30beac899ed760dc6b5ba08304eb9915f44f09187564340390698e7be74bb1e79ad1c08b058eb087872b1e298d4cf701fbf4fdcb64d112c4a34933c2061840c789857d8e7ca9c40976a459ed7ea9ec35ddb5d13c9ee5fa969fb26889419e0d40aa437e1c011c9a48aab5f2a5ba0d66f86f2fd185f9f3e9f20f889b1d5e2d0d5b4354cc38ac84941c16a010c12237e7ca555af86e20952dd06b97e8c2f8a38e5f1230ead78f871408ad0e2d1647d3af1786150f03687d09592acaa201be952fd185f1341276c445c83c4603280e784e1ef10e15630d0e84a2e02610be54b78aa37f5f97e8d3e52c45a1ab686a9986e5144ba35c049425d0787be6431bc,
0x6fd56be1b88235954bf4617cf4e5dba47089fa2541acbe33453a1b35a41133cf712de70d85946fd56be1b8823589bcc54952fd1a7ca5a4ada6d26bb1c68ce86a9b94564333d32be9285c307822cfe12e930b3d54552fd1aec71ebe35cd96c2f9230eace9eceeb9d31e8849ee5fa96a8b4c8aa8aa5fa31c6a46febe2fd0728f0be9284782e1d668f22eac7f09766e8c8b2b5faa1af499b2d8df9f2906e2089bcc54952fd185f93686a9add1ca2b21e8d6924be8f03532610d30787dd021b1ad22c76a2ba41a4595afd50d7a4ad8df9f2906e2089bcc54952fd185fa0e51e23c0be6a563b8ce342c3c7567de9db79e9c93f8c983726c861887533a0927b80ffdf969b424c237f5f17c9d70ad7479f92add1e6f2e6a45946fcfaab5f0dc4113798aa5fa33e4209bb16105138f4354d7d8e8ac8494ce3e,
0x134a152f4e149501948406c2d7ea86b9b2d8df0dfcc2faf2bea449cfcf47a4e94660c9a99024a821d0787c647734910bf2fd18aaaba3d26ac6febe1b883e65665410e467633ccc108423d245afae2349d2d245af9e9cb45eed2374c2cfc8bcc2f92a3c5eaca33134f474cd5a0b3cf510860c087ce457913ae79c3069916bee5a2f6eb88e4669149b28dfaad7c3713798aa5fa30bfc61b1c68589503ef08d38f4e48543f43850c86c293651bfc65f523afd50d61b89bcc54952fd185f274150c86dd1d32ace92d67e46a6116b71f0787bc18211cd2bcc7b27b896f386c27c6083e62a6b74e3683f81df6438c7579171bcc6fafa0a836aad7e913217f48fc908c1e0c108f8f7c606e20950d6d6e9def1dbad7d1d32bccd23683f348b4982eacac88dfd7c5f8f0438f88f78cf532284021a0c1674e72319a488ca91,
0x25fa30be4b8da1aa6b7830dc8c1ab0d74733ba7b3e78e8f88d4c53ef2e3f46c6e8c98426f35515651bfafa54bf4617c371ac41930daedae644e35f76e87c3bc93933c2178d4ada6930e67156e9667d9d0d18e8e003b7c8f8b163a1c399e2250208890bf478bd59533178084f39a45e6eddc8df5f12d7c5fe3187338e9667c76791607c4d46287cd48a4d946fd56be1b8823589bcc54942f8db4354d6e8e590ccf9e6b3527c43da4d9195f5224e74c7783c559f730df19a47949a46c2d7ea86b9b1be1b883e62a54f2199dad9ed0dc96e92fd185f2461d5b673a9a6fb44216217d323c9aaf9c46453dc07cfdcb4da1348b5faa1acdf0dc412a54f2199dac2fe86e5d1add14a2a6924be8f0352d4896e861d59711c8c1e31da89fa269149b2b5faa1acdf0dc4de62a4a97e8c2f8d96da49c68587de9c7a72,
0x11ec59cf39ee25a6d4fbc213ce2d2f7cdc683354e4134a0a1c98d6379cb95e6f6280141198e62251c477482b0159006b9292c72440fc6d2692b80b71311348a99566358b488dfd7cf4e5a1f7691d582d0808163a2652a43d0b5f17e840a5a1aa6b78728a306e12774645c1e25d142f3155549a5d06febf2fd185f2436d0d535bc186e4608d55ba399dd3d9dbc8b4c54f85d4cab31ac7dd9c840dedb77fc69adac2406c26f10edec5644a3f0e93049621b4c8b5393446b119145b54c4f547355cb4684d22becb10be836a444a4de6aaa201bfaf8bf478bd594f86ce54cd5a30105c1820fe45ef909c8de3282694200d85dbf77c8d580b1b0bcd545544037f5f97e8c2fc997c36d0d535bc391824e83c3de1f784e6c6ca09308df5f51035f17e8413e7600ba91323f2691fa22e0e8be31ef0759e84e1f31940e5b1c0a1230b35a06036179b5f,
0x53182a98822caa201bfafa54bf4617caaa84de6104ecf6934ba06cbe8a9f0ba913d747d5a1ade26704e74c7783c559f730d140b4ec7a474b493c460116b39e52239ee03e969b50fdaa25da41ad8f9198c6b1bcdec25c24309a039c72d801238caffc3d094711dd20930dd47b09442026627205602b22e9cc44fd856c127331115c13d16e0d11310b612565155509bcc209d9ed261b4ba0df5f454fa913d0bb5f97e8c2fcd3a598adaad18082e2e08a0d8d6ba8f3ea15579a915b0b8aa5d144037f5f74f676f24201633a7463008c06504a937b88e138650241e67b9f7d510837b51a8bcbf2dbe9a86eaeb61379cb8dec48246afc894711d2389382a02f22bee480c1d5107911bfafc0a3bb8162daac650809083a2b611166519883d73934892b284c209d9ec362aaaf349a5d06fafa2a7d489eb5f304230b0bfd18ba319180eee2e0f8c3a5a,
0x18e85bf3a64026c23d24c26f14612b1c609bd086e7b00cb14428bff0d296296ede28c2eb95a8c0c8028889a064470e58a21bce404bbec2ed1ae0b51bb67947e1c47b37e3a94d299cdfbf7cf415a9e49c733910de72839012efb05666739c891688acb87051151eb07aaf33c733c2fe9f8d886afa54bf4668cedb6c1d2ad31af910508603300391c8105f5c3748f2a8c0429e8e880144a388e93849a71a3c88a184f44882461cc9748b4de3601894c7442a22434d3100c1444a3f0e23a4d1529528d84179cb29725f95d3089791f314c22a17f4fc6c4357ea8f583a0e73c3282a653d8511ad170a6467d2610bfa7e3673c2a10d5faa3d60e94d19d90c069cca1254bf4617f2b5f37e8807abad938ca48aa2ef09ca1a0ce209ff3776665de263fc75758f42a20327194909cd32a22610be5c81667e096c85b0861c3d091f31c387863ed80ea1583e6,
0x41d06bd3f1b10d5f93254bf46cf00a4bcb0cbee8d897de5c71f17acdc24e49e0ee35c07d2dfbf7d9e865a8cf93fc8c806813185a014209a090c144554547ac1d074a17e4daf8d6767b0a2b78b15ef08942749842f952de2ab5f1ae8806fe7a138a6650187565b620a1492d3e74c5cbe41e79a995674372ce5088e8ef6dbe9a86eaf62885d5617f917de10187ba24d06df4d43757ce45547ac1e4daf8d6f63b1be5483a550827c2e147ccf1c814396a39e7bc2251d1272c771ef6fcaf2dbe9a86eae288b073e848b2f5a88aa8f583c9b5f1acdfa104f85cf63b51005fb72e01180ca03284e4150f78e8a1c10e95614455455a79eb0741d2a5fa30bf8d886af8b833d26f33c71e58a6015ed761ae0e9739c7c5b233e0ac165c8101f3b3a8d96c6be3e605ae1d65ca0619c8d701fbf7ef9e865be4dda769c72c57fe48e6941455a84594a38c,
0x4bf4617e138ca001549cb43f362283c17290b3daf8d66ff467d0d25230e7d56174c683ca65595a59dbdb6fa6a1baba90b2a88109c65067aa8f583ebe35a56a36e72f340a005149aa8ab4f3d60e83a54bf4617f1b10d5fca7b5d86be2d69919f051cf3cd2e879600ac7cb5e67c8e810b1824ac99308e22e0c1148ca1551eb07ca7b0bfa7e363595086afb233e0a39e79a0e883bcb1e392697442d2828cd497e8d76e2d68e34acf60b2e1457d250d66e14325586b845dfbf7d028cc0c37dc31f700512be4ac87cec8a22c1d07d73228bb2222a17f4fc6c4357e4d547ac1d074a97e8cd1e51dbcc35c1d25d0f2c146d799dcba3625f797438e3e2e3184b0cbec8f59b863301493c9f7f20fa5bbee5bb8d0731826e14209a090cca10de6a82af9cfe4435cdf67a1b89aa7204780c8047a41eab07caf33cb0a9e382fb4676,
0x83c272301ef873beee8894aa8f583e56be35bd8ed44037e8413e1733bcc990b71ef1180ce1551eb07cad7c6b37e8413e17293d8ed262a41d285f9743c71e590284483952334e93386e002bdf1d12746037b7e5796df4d43757670aaa5fa360e6febe35d080a9079f0b9120e548cd3a5440460043318bfd1bef6280a86c746300fcaf31ac0145af955520f838d62e4483952334e90be16016300028907aac1f5f1ac5c890273a602d8a2ab042784084483d560faf8d62e4485228a072d44051bcd5a5df393680a2d7caaaa5d083e0e359bf4209f0b912102872a4669d445fe8de58f1c58e674dc9cfbbe30051bcd5a5df39368dc055583ebe358b9079ee03e96fdfb8d067204c40b70dd3186f60dc17f03d449637a0051651bf547ac1f5f1ae8413e41d485c76448522952fd1a4bab31ace1551eb07cad7c6b7b1da881262a4a
]
private def stream2_6 : List Nat := [
0x1c0160943a528068cec0eca1a685e10058f82f52547c03aa24c6abcb4ba3801dd2160e83bef1f680ec06fdc93091482fb4e53e3ed7c5f3aa1e18a8ce2ec23313401a103ff7efa8b8ca10def29ab4ba3801d8a12950d19512fd18f50ec85a46341456e6fbad77dae140e00286c157e7d83a0e942fe7a1b0389cf2ef326666eeee489da1c7da76be2fb5d48b4676db5149e4fbea2f80ede331fc83ff7cf41199a423d60e83a50be555526cad7c6b3b3d9499cb9ade3ada5e6c445c8904c85c2a429315656be7ac1ea99cb9f586b7b0beb78523b1be83a5686a9b9746e8883338d1864b497cb6c8cc455c24e9f3df05d2047dd140b53485f6e055f418b9c734855583ebe358bae149e1d89cf7c722522ceb3d9079ee03e969b50fdaa210798c6b1bcdec25c24309a04dc16e0d11311348a9d00abe83177ce40b6e10be54b78a204bf46c445c890,
0xa4c697e8d73dd95f0dcbd9e17e7c15eb9eb4911c77468a844c397940b0a68824d9c1f4b7efdf5111142c1df210701de6de0d92d434845ecf2bec6aa2a97e8c2fa42e1bd20af257ab28d44662ac9642823b0f4297e8c2fa5295d6bb9eb5f37e880c9c652455213943419c41131ff0ff1bbf59999d577a9085f3d1d9ecd19e842fa5697e238c36148f50ec85a46341456e6f41e5fa3455da50098bcd22f9124d90f4217d2b4bf11c61b12fd194aeb5dcf583a0ed18d343e67843b9263ddca16665de479df0979146ea8e8fadc0c39361718b31670e281f3f77d45c45085f68d2b4bf11c61b0a47a87642d231a0a2b737cbf46bad77c1d0769ca7c7e410b35f0b902c94c16f1d1cfc3213061cd84625e743a43d01d2e916032352549a003f3d0df63308e0dc4d51a1291ea1d90b48c6828adcdf2fd1aeb5df0741d285f57e8693e6546d70a0,
0x11612beb5925f3c2951615595f17c9594120a68ecb9746484f482bd282c22f6795fd3f1b63554bf46484c12bc2c4af50485aeac608af34f8058514d6c1c5faa52634bf46b9eecd197b3caf954fa41b050b0fbd39cbc915089881614d1049b383e96fdfbea2202112bf54c60de7c15a7e3760de84d250f060e160895faa6306f60bc29560895f0de7c14be7a4597831781dd4bc74802c115531ae757c37d3f1b2a484c17a415e264a42c21429d208af5409d104c2b856b8cc55b0cc984a10bf54a4c697e8d73dd9a32f2be55140e4ae050b108befebb91940b2284afd506f2fd185f1abd2f89ce98efc0e1b8115506f2fd185f5af8125865f466068556aa0de3510480a2bc21e04554c697e8d739795fd3f1b484f457992512bd41216bab250b3c2fe4afb8fb3094a135b07aa,
0x703a6c031b720814305daddfe09041181822808424082050c27a56e91048c08c38115d2a8c0429e8e888a10bf54a4c697e8d73dd9a357c372f67b076b45343e69ad2072d77a5f3c3c0d9e60f929ba39b22325e9095f17cc1812197af210445cba330441540c840c11343e6e06a9498d2fd1ae757cbda40e5aef4be785ad83dd837cf0be7a320a7604d903125c22f84307cba38a625f01f4b7ef9e86fa7a0e0442fc5720b83ec72304554a4c697e8d73abe5ed2072d77a5f3c2d6c1eec1be785fe049c7a3282a4d903125c2305872e8c7d897c64c03e96fdf3d0df53c9c08b07aa52634bf46b9eecaf86e5ecf4f82bd73d69223b3e391508989b6e77a5f4b901f4b7ef9e86fa7a0d213585faa52634bf46b9eecd1abe1b978aa2821071831642c3eee5e502cb2325f4841e18a12bf16bd2f9e1273a63bd5b0cc98,
0x201894ce0c82132c8eaf0d215037ab841cf0dd8bd9ea722314c83861a0b8b5c793a1cce2877dc7502207d1cce17de448a5e1c22861c67c34a2a515403e428445ecf72b2aa9a09c280867ae889969e8938e74c804f4a24273183945c1c254b89c3857083bccd0bc3762f6794b7375fad65863e639438794544559081cf0dda9d05c2703ff7efb0e87081cf097b3c8ec743ae5a5df79c197e1f604e117b3dfe9b9097c70b0337c3ec11c2eb222f90b84bd9e2861da699f0d2900c54a1a607c8a9c5501c0279534438450c0433d7441a629e893828673a6401f227e9cc934c53162601c183ac384a3f0e23a4e1528694284554a4c697e8d7397b3d07430791a722d0c1122b117a764222f67b0574e9c8b842257ea9498c1bcf82a5fa35cf762f678a85f78e3cb18983a243e0f9538cb45a22b305472130fd03cc541c1151d697216d3efdf753,
0x1434d26546d775c28177bd0c79669de10d0e908bd9ec1dac8049a69d67ab25aa7bd08ecf668cc845e57d498d552fd185fb9f48ea21964f0994c6d0d598982479690b49073a57ea9498c1b97a5fa35e9a1f36ce7a40c19054d9d806426b552931a5fa35ceafe94432c9e13abb178a85fbd2161f7a7397921420905344b6cf7a10bf54a4c697e8d73dd9a3d23a41dac481cafc432c9e10dcbd9ed3f1b4a8b5e9214f85027443e23ef36c26ac9640c2d603d07d2d2da7df3d0df5041d6a8e0df92bde8554c697e8d739795fd3f1b2a17e7d40bc9367b07c1248583a23eee4484afd5318370a2f4bf463d48340897cf486de13f64217ea9498d2fd1ae7bb346af86e5ecf1569642f0982d0f9a6a635f221810507a075c3ebcf9e75dc595023cc541c1151d697203e5b4fbe7a1beea6a68e04bf1a6f1afec,
0x1084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108bc2f99294bf46
]
private def stream2 : List Nat :=
  (List.flatten [stream2_0, stream2_1, stream2_2, stream2_3, stream2_4, stream2_5, stream2_6]).map (decodeChunk 11 256)
private def exportData2 : List (Nat × Nat × Nat) := [
(1373,0x100400000000000000a410201080,0x10f),
(1374,0xe0004000600000000000000,0x0),
(126,0x410c000004000000050800000000,0xf),
(1251,0x1001000000000000004020400000,0x3),
(362,0x9080c0004000600050800000000,0x7),
(880,0x286080000000000000400000000,0x3),
(1091,0xc2009000c020100000000000000,0x2),
(1248,0x284000008000000008400000000,0x7),
(1357,0x6800c0004020400000000000000,0x2),
(1375,0xe0a0c2009080100000800000000,0x21),
(1376,0x284000008060000000000000000,0x5),
(308,0x8818081000000000000080080000,0x3),
(155,0x410000224100000000000000,0xc),
(779,0x80008000000000038010000,0x3f),
(283,0x928080800000000000001200000,0x3),
(305,0xc2008000c020500050000000000,0x13),
(148,0x2e040000224100050c00000000,0x1cf),
(337,0x490c000000000600050838010000,0x7f),
(908,0x8280c0011001100050810200000,0x21f),
(1336,0xe2a080009080100040800000000,0x3),
(1352,0x430c000048180090010400000000,0x4c),
(287,0x8000210b000a,0x60),
(239,0x190c0c0000000000050400000000,0xf),
(132,0x190c00000d040000000000000000,0x4),
(177,0x5b0408000c008400850400001200,0x10037),
(643,0x206000008000000000600000000,0x7),
(154,0x616080000000000000200000000,0x3),
(196,0x2442800000000000840220400000,0x3f),
(162,0x360a080000000000000228000000,0xf),
(485,0x1000000000000040000000000000004,0x7),
(630,0x206000008040000000200000000,0x5),
(145,0x1a0000000e,0x2),
(636,0xa000000000000000e0000000e,0x2),
(684,0x3001000000000000802490040000,0x82),
(353,0xc28082000000000040800000000,0x3),
(318,0xe38000008000600043800000000,0xf),
(1042,0x81800000c000000041800000000,0xf),
(261,0x91808000c000400040800000000,0x3),
(152,0x4200001202,0x2),
(190,0x900004023006000e,0x142),
(348,0x1008000000000000410821001108,0x21c),
(475,0x4284080000000000008000004004,0xf),
(495,0x18100000000004401c400000000,0x30),
(135,0xc6000000c000000000000600000,0x3),
(185,0x4e0001000000000049000600000,0x3f),
(116,0x202100000000000080a000000000,0x20),
(138,0x1028000000000000401800000000,0x30),
(192,0x1081000000004100408000001100,0x102),
(42,0x1408000006800000,0x28),
(187,0x1141000011040000,0x10),
(45,0x8211000021000000,0x3),
(20,0x401000000000908,0x18),
(19,0x800000000400000a,0x0),
(25,0x400080a,0x0),
(40,0x400000a,0x0),
(59,0x100000000000d000e00000002,0xf1),
(72,0x6000000000000000e10080000,0x3),
(74,0x4051001100000000000040400000,0x3),
(76,0xe251000180000000019440400000,0x103f),
(77,0x1000000000003044220400400,0x1c7),
(88,0x20002000000002800000000,0xf),
(89,0x4008400804000000440800000000,0xf),
(90,0x402000000000000044220400000,0x3),
(95,0x418800000020000040a801200000,0x7f),
(97,0x2000204200402000000000,0x33),
(100,0xc28020000000000042800000000,0xf),
(107,0x20a1802100000000000000000000,0x4),
(108,0x100100000000006004e410040480,0x160a),
(110,0x8024000001cc,0xc0),
(123,0x1002000000000000004220400000,0x3),
(181,0xc0000012c,0x0),
(194,0x6800c0000000000008000000000,0x5),
(211,0x8aa6000080000100818401200000,0x3f),
(215,0x8b14010080000100011400000000,0x7),
(118,0x90100008180000f000400000000,0x1bf),
(216,0x286000002040000000000000082,0x3),
(234,0x60448024,0x70),
(236,0xa0f000000000500050600000000,0x4f),
(62,0x5000400008000222,0xf),
(237,0x920000000008260814018200000,0x4ff),
(263,0x90c000001080000000400000000,0x1),
(130,0x8b1e000000000160815401200000,0x1ff),
(150,0x8100000000000044a040200400,0x7),
(266,0x80a40026,0x1),
(284,0xd1004100000000009000000000,0x3),
(141,0x41c0000080000000818000000000,0xf),
(290,0xf8c000082000000818400000000,0x2f),
(291,0x90c000080000000810480080000,0x3f),
(295,0x818008800000000009000000000,0xb),
(304,0xa8a100010200c200c02000000000,0x7),
(306,0x9000802400008204,0x2),
(311,0x94c000002000000010400000000,0x7),
(158,0x948020000000000010000000000,0x3),
(338,0x206800080008000000600000000,0x3),
(346,0x42000000001010005220400000,0x63),
(363,0x908000002000000010800000000,0x7),
(370,0x40006e000a000600000,0xf),
(397,0x8ac600008a000000004400000000,0x3),
(339,0x41188000000000000110c0080000,0x3f),
(361,0x8004000000000000802400001020,0x3),
(411,0x490c000000000600050800000000,0x7),
(432,0x1000000000000c020a0001020,0xf),
(435,0x80f000000000700050e00000000,0x11f),
(448,0x22000000000000004200001060,0x47),
(459,0x2002000000000000005220102040,0x10f),
(461,0xc28080000000540050800000060,0x1f),
(389,0x808000000000000400868000000,0x47),
(463,0x90002000100010000000000,0x5),
(465,0xcd100000200000000d000000400,0x1f),
(327,0xca100000021000000000c0000000,0x3),
(466,0x8204010080008200810400000000,0x47),
(467,0x83d400000000800081d400000000,0x3f),
(468,0x8958080000000000811000480000,0x1f),
(328,0x8011010000000000811001010000,0x3f),
(296,0x8811010c80100000000401090000,0xf),
(39,0x58800828,0x68),
(50,0x8a5008008000820081d400000000,0x3f),
(415,0x8214080008000100811400000000,0xf),
(297,0x8ad100000000830081d438010000,0x3ff),
(472,0x1cd1084000000000000000000400,0x1),
(280,0x10000000000008020a0001020,0xf),
(18,0x4000000248,0xe),
(14,0x2000000320,0xd),
(16,0x45400000000000,0xc),
(208,0x882000000000000000200000000,0xc),
(479,0x70e000000000500050e00000000,0x1f),
(484,0x1000000004020c0300000e000,0x85),
(218,0x682000006000000000000000082,0x3),
(285,0x82000000000000000200003080,0x27),
(373,0x1000000000000c05050100000,0x7),
(390,0x80006000500050000000000,0x13),
(487,0x50f000000000700050e00000000,0x11f),
(491,0x2400000000000080a480800000,0x3),
(490,0x41f000000000100050a00000200,0x5f),
(519,0x616000000000100050200000000,0x7),
(520,0x1000000000000c0e000002080,0x3),
(522,0x40004e0008000000060,0x7),
(544,0x1000000000000c0f000002040,0x3),
(377,0x2008000000000000402840200000,0x3),
(610,0x400007048408,0xd1),
(611,0x4210000016000000,0x6),
(622,0xc100000041880000,0x40),
(624,0xc100000015800000,0x4c),
(648,0x850040201780cc0a,0x9603),
(621,0x400008840000,0xe),
(659,0x8409400000000c0a,0x172),
(26,0x4000000000000000000000004080000,0x7),
(623,0x41084000050c0000,0x18),
(80,0x84080000000004c0,0x28),
(494,0x4432000208110c00,0x504),
(625,0x59c44908,0x9),
(546,0x26a400042800000,0xe8),
(642,0x1384010c,0x2),
(670,0x10000000000000000400018040000,0x1a),
(41,0x70240000e048c0a,0xb83),
(697,0xc40040200000bc20,0x280),
(717,0x110004001100050014000000,0x4f),
(122,0xeae080004100100050800000000,0x37),
(597,0x8a9082100000000008800000000,0x3),
(696,0xc40880000000000000084400000,0x17),
(660,0xcc0000080000000008084400000,0x1f),
(350,0xe2c42814852446,0x7e733),
(387,0x2100000000000000a000002080,0x3),
(559,0x10000000000000000000008020000,0x7),
(709,0x100000000208004e204010062,0x1c1f),
(718,0x2100000000208000a000000000,0xc),
(506,0x100000000000340080000000c,0x7b),
(514,0x300000000000040080000300c,0x2f),
(720,0x210000000000008020a0000000,0x3),
(375,0x242100266,0xe),
(721,0x10000000000000000000004008010c0002,0x60),
(728,0x13000000000000801aa0001008,0xf),
(734,0x720000011010c00,0xa0),
(212,0x1000000000000000040000e044280,0x1e0),
(731,0x40100000000000000004000000d0000,0x38),
(742,0x8206000003044180,0x0),
(773,0x8000000000002000010000000000000000,0x6),
(777,0x2e22184004010500050038600000,0x7f),
(617,0x9080a2000000000000800000000,0x7),
(600,0x452b000000000700452800004004,0x477),
(778,0x80008004200400000000000,0x19),
(238,0x68200000c000000000000000000,0x2),
(265,0x4118040000000000440800000110,0x3f),
(313,0x6820c0004000400000000000000,0x0),
(227,0x4118000004000000440800000110,0x3f),
(310,0xc28040004000600042800000000,0x7),
(418,0x4d03040004000400410000004004,0x88b),
(685,0x9180c0004000600000800000110,0x7),
(788,0xc28080000004600443800000000,0x1f),
(117,0x5d1a080004004630443811040000,0x2403fc),
(516,0x4011000004000000441004010000,0x3f),
(228,0x4809000000004732442815059010,0x7fcf),
(229,0x4011040000000000441004010000,0x3f),
(598,0x46900c0004000622403000000000,0x1f),
(702,0x4691000000000662447004010000,0x3ef),
(565,0x100440041058cc2,0x820),
(289,0x1000000000007400800000008,0x7d),
(667,0x4019401000000000000000000008,0x1),
(664,0x4c39080000000000443000000008,0x1f),
(614,0x800000000000000000000060200000c000000000000000000,0x22),
(424,0x4019040000000000441000000008,0x1f),
(430,0x8000000000000000000000e020c0004000000000000000000,0x80),
(367,0xc000000000000410801020000,0x13),
(695,0x4858080004004200441000000000,0x67),
(403,0x4019000004000000441000000008,0x1f),
(209,0x802083110202,0x10),
(68,0xc00000000442,0x18),
(619,0x4020150840,0x28),
(716,0x80000000008000000000000000000005419000000084662443800002108,0x6807f7),
(404,0x828080000084200402000000000,0x23),
(719,0xc200c0004000600002000000000,0x1),
(144,0xaca008000400c600402084000000,0xf),
(655,0xacac00000008c600402084040000,0x1f),
(174,0x6289080000000000400000000008,0x7),
(143,0x721800000c080090400000000000,0x2a7),
(675,0x8224040000000000002084040000,0x1f),
(146,0x8000000000800000000000000000000541900000008462244b000000008,0xd00ff),
(303,0x541900000008c6b4402084060008,0x1407ff),
(640,0x8830880000000000003000000000,0x3),
(425,0x4019002000000000403000000008,0x1f),
(688,0x8c38002000084200403084000000,0x1f),
(700,0x4280080000000000408000000000,0x7),
(188,0x40a000000000000044e00000000,0x0),
(612,0x428000000a000000408000000000,0xb),
(645,0x818090008080100011000000000,0x3),
(111,0xc108402006040c0a,0x152),
(128,0x2442115284,0x8),
(112,0x3000000000000000000000000000010000,0x2),
(13,0x1000000000062446e34043048,0x380ff),
(58,0xc000000000022002e00002004,0xc3),
(70,0x20000000000082ea81ee28002104,0x13fe1f),
(336,0x60000000000000000000000000000010000,0x2),
(368,0x420020506a4,0x0),
(369,0x40000605008c,0x46),
(493,0x8d5008000000e60084404500e010,0x3ff),
(503,0x40004004100000045000000,0x67),
(242,0x44206000000c30084404502c000,0x41ff),
(191,0x800000000000000000000bcd3000000004100804445821010,0x5403ff),
(175,0x40000685000c,0x42),
(38,0x108400006050808,0x29),
(165,0x10000000000008060b0200000,0xf),
(376,0x702400292008408,0x141),
(410,0x782000093102400,0x180),
(246,0x82000000100220ca,0xa),
(250,0xc0a00000c0,0xc),
(599,0x1000000002080c0e080400000,0x183),
(606,0x10000000000b0c0f000005000,0x703),
(632,0x50f0000000007b0052a0000d000,0x47df),
(535,0x502410041000c10,0x81),
(604,0x382c0004304e200,0x400),
(638,0x2c0000042840000,0x10),
(312,0x2e2208000000110005003c210000,0x4ff),
(347,0x452f00000000060005aa00000000,0x132),
(431,0x1000000000000407020401010,0xf),
(357,0x6e2e080000001700050c3c010000,0x21ff),
(134,0x6e3e080004007700050c38000000,0x7f),
(176,0x1000000005000c07020100000,0x183),
(345,0x200082100000a0100000,0x47),
(409,0x1000000000000c030a0100000,0x7),
(635,0x82000000300200ca,0x4a),
(515,0x1082000000008810,0x38),
(545,0x40f000000000700050e01010800,0x8fa),
(657,0x44400060000000,0x18),
(665,0x18000000000404041c000000000,0x30),
(694,0xc60060004000600000000000000,0x0),
(171,0x92040c0000008020040484000000,0x4f),
(341,0x8b54040000000600015484000000,0x3f),
(121,0x9006820482004200000000005004,0x47),
(240,0x2840a000000008400000000,0xb),
(392,0x8a10040000000000000084100000,0xf),
(151,0x290d00000000866f01d4a4110000,0x108ffff),
(119,0x869600100c008500011484000000,0x1f),
(170,0x895100000400860081d404110000,0x1ff),
(383,0x8b1400000000010081d400000000,0x3f),
(417,0x8011000004000000000084110000,0x1f),
(595,0xa11f00000400870081ce04110000,0x2003d7),
(615,0xa99400000400860081c484100000,0x200ff),
(153,0x6e340eee411700c,0x7d95ff),
(186,0x8051000004000000804004110000,0x3f),
(401,0x8c5002040600000080d400000000,0x1f),
(416,0x8850000008100000804000000000,0x3),
(133,0x9100000291000000,0x8),
(149,0x14000000000108001c000000000,0x18),
(207,0x240a080000000000040a28000000,0x3f),
(232,0x8051040000000000804004110000,0x3f),
(268,0x8214000000400000805400000000,0x1f),
(344,0xc4040000000000000004c400000,0x1f),
(275,0xd4800000000460001404c400000,0x3f),
(609,0x286000000000418048c04100000,0x3f),
(590,0x40000004018040844100000,0x11f),
(255,0x184080000004210008448000110,0x23f),
(605,0x80c4008000044c,0x107),
(561,0x800000001a000200000098,0x8f),
(276,0x248002800000000,0x18),
(221,0x602000002000148050200000048,0x1f),
(184,0x8480000000002402,0x28),
(231,0x40000004108050844000000,0x11f),
(277,0x20000000108010800000000,0x13),
(398,0x60a040a0501200e2,0xa2),
(183,0x44200000406,0x2),
(120,0x2000000000000000000000000000000000000000000020002,0x2),
(127,0x400006020206,0x20),
(168,0x100000000000040a020804020,0xf),
(163,0x90d1080000000000804000001800,0x1f),
(166,0x940000088000000814000000000,0x17),
(29,0x438000e0000,0x51),
(136,0x101010019080680,0x100),
(31,0x4200400044e,0x2f),
(179,0x1480000410c0000,0x20),
(200,0x4210002e,0xf),
(233,0x10000000080f2c1f4b8012086,0x3f57ff),
(202,0xa61000000008200814018000000,0x59f),
(241,0x42000000000000044214000000,0x3),
(267,0x60a5080000000000008008014004,0x43f),
(173,0xeac4080000008300819400000000,0x401f),
(193,0xe8c508000000830081d494000000,0x401df),
(292,0x2a8000000000820081c000000000,0x28f),
(247,0x1220000042100000,0x28),
(252,0x72080004e119c04,0x1321),
(300,0x230000042120000,0x20),
(222,0x80004400008a,0x1f),
(281,0x8220800092100000,0x20),
(104,0x640040082108604,0x101),
(317,0x8206080000000000000400008002,0xf),
(220,0x8216000000000100811400008002,0x3f),
(343,0x28cd08000000420001844c410000,0x204ff),
(314,0xa8450000000043b281f448408002,0x80fd7f),
(253,0xa84608000000c29081d448408002,0x211fff),
(333,0x285000000000829081c000000000,0x93f),
(180,0x70044204611040e,0x597),
(352,0x60004200400040e,0x97),
(201,0x200080200000004080100a2,0xbf),
(355,0x50401040580000,0x0),
(217,0x81f08110b80100fe,0x43ffd),
(213,0x8178811038010078,0x7ff),
(323,0x2080c42a04010062,0x1c5f),
(279,0x8100000000208000e000000060,0x63),
(359,0x284080000000000008400000000,0x7),
(258,0x40f1008100000000009000000000,0x3),
(270,0x10000040000000c010000,0x17),
(282,0xc8f1000100000000809000000000,0x7),
(124,0x8fae00800000b7008194b4000082,0x7ff),
(140,0xa0c100000000839081d438010000,0x40fff),
(137,0x88a5000000008370815418000082,0x28fff),
(129,0x726442043100602,0x2801),
(125,0x5044010431c042e,0x200d),
(156,0x7624040dc1100f2,0x20abf),
(12,0x272840000611040e,0x5095),
(131,0x72004201601040a,0x2b),
(159,0x2084801000008010,0x70),
(142,0x72444200611040e,0x1ab7),
(157,0x1000000001020c0e000000000,0x60),
(169,0x206000000000418040e04100000,0x3f),
(172,0x80000000612000204100000,0x87),
(178,0x8000612000204100000,0x87),
(161,0x61a040a04100000,0x1f),
(147,0x1a4080000000212008400300000,0x8f),
(198,0x80000008206000480020000,0x87),
(203,0x8008616000484120000,0x81f),
(69,0x452f000000000618052e04100000,0x10db),
(115,0x1260c000000569200864002b012,0x4937f),
(23,0x2610010c,0x6a),
(30,0x440026150c1c,0x602),
(35,0x4c000008408,0x5),
(37,0x1000000005000c0c000002080,0xc3),
(65,0xe080000000284000600000088,0x8f),
(195,0x80000008284000480800000,0x87),
(210,0x18441c000000000,0x10),
(214,0x100000000108040c060400000,0xc7),
(226,0x4200420008000000000048000000,0x7),
(106,0x40a000000184,0x9),
(189,0x800080017604000a41004c8,0x4ab3),
(199,0x108341c260405100,0x783f),
(204,0x1000000000000405020405010,0x1f),
(101,0x320002000000000,0xb),
(103,0x49000000000045e,0x96),
(114,0x1000000008000c05080003010,0x7),
(160,0x10000000004ed042e4413b01a,0xbbf7ff),
(15,0x1000000000003000e0000000c,0xe3),
(34,0x1001000000000044002421000000,0x3b),
(0,0x401000006000408,0x19),
(1,0x10000022611001c,0x1eb),
(32,0x450440000c114c08,0x251),
(11,0x8044c00004004100,0x65),
(33,0x10424026,0xe),
(36,0x100c00036190026,0x2ee),
(52,0x104c0000d484100,0x221),
(10,0x800000086a0002084800000,0xf),
(48,0x10c014260000000,0x64),
(54,0x14801c000000000,0x8),
(81,0x90000000000c800c000000000,0x5c),
(83,0x2000000000004040014200002180,0x1cf),
(79,0x2004000000000000400000004004,0xb),
(87,0x80000000000c800c000000008,0x79),
(4,0x40000000000000000000000000000000000000000000000000540000009010c00,0x4),
(3,0x501000000000602,0x18),
(2,0x40100020400040e,0x76)
]
private def exports2 : List (Nat × (Nat × Nat)) :=
  exportData2.map fun (i, bits, signs) => (i, decodeClause 268 bits signs)

private def stream3_0 : List Nat := [
0x1545bbb4b3ce750e0c2a7f74e672cb20a10bcd64bc90dfed87eb9ce28818589be75f4695c23d0f661124caa477a454a5c91116d1118914982f450d13889988c565827bfbf7ffa9a92d32879e2d34b4b63a39e1c5403ff6fecb831d0235a012f2c8421b2303eef976cae5cf459f11118ac63a0b9784a34ae01e95f254bc46d35e04805361541680c972e02748379875322403f548009efefdffea6a4b4ca1e75b1d1cf0e2a01ffb7f33a6b59612f2c8464777cbb5cf459ef32d14a4bc245632e026a7ffa92cf3b39efefe650b639d6b68508008c161c9658b2c11d3fb2c0d4f7f7efff51cf0ef0cab2c90e0c2a00ffd9b51cb2303f9c810c064d9658b3df120f05e79de18872d9869af1cd5c51e5096421f3bb3e627f7ae3e24794fd0540632d829b2d8eba9a8a807fed2cd0bceafc59633b0d40f7ac3bb65a2f687c45da17af08b2c151a5708f43d9265522571968,
0x9a8b2cb1672f2be168162e47ce08f21086bb0ef018444298f96288a9a96a69ff8b2be1680c747bfbf01d672f2d8eba8e7877f6fef208c9df0dc286c9ae101765da4913afa34ae01e95f254b126d35e0b147d94d5c229005502ae3d4b14440495c0ea2c547058a274830e40447e10104f7f7e03ace5e5b1d353ffd473c3bfb7f5f132e9970c8c0f8242be0964207d76c34d6b14c745356af81357500f7c479d6c7455fdad79786ad5f161e3b2d1080bc02be0515409e526b4471d06ccbc0a0b10482504812d9a9efeffa8e772f275665c32e0201ef89fd93ae14364202ecf0aed32e826aea79d6c7403ff70585ac114365db2d07dd9123f9724632030454b65ef197013e734b474fecb0353dfdfbffd473c3bc32acb243830a803ff69699465c0bc7c4bb2cb0235a012f2ff6c30a59609f39a7bfbf5a01dfd960cb2353ffd473c3bc3cb8178f8976,
0x50d1cc0f9896798c41702cf04747dda932d1b7e5a54cf86987ce4aa7298b09cb29501ea2a8152064431454484a85882a295c47ae7284ff3f41484e1312b515586444a809d20c3ba216792ccb72fb862edbf6a540c5127b253314c5130ee90c622a22c4106df5167826a7f6581ffea53da51628ce9679ca9efefce7876aee407a0429d0bba819dd397a65191bc12f72afefb232f5ffd4346f369af289800b0d658219ceaecf63d666f7b4ebc3d7d421e34d57c09fd9607fdefefc0787061532c962b2e27757c2cb169a73e455ac513dfdfb2e27729c6d563e41012ccb2c100ffd9d2d9200b51669dde893b42af8114f53cd9a177a24005964870615007fedfd9607fdefefca9aba8e78778762f564045a9a8b1f224b3e817b1d70e551e80ce6858e811acf3cb210860ac8f6c3bb1f111b144fe36a6191c880827f6581a9efefdffea39e1de195659007fece9f35a,
0x1f313dfdff53525a650f39d1cf0e84c3d2f4cf87dda9260196e9a36dfd1678688966fd9098b189514b082cf045e7bfbfea6a4b4ca1e739e1d09f5f4695c23d2bdf517e4d346db105123189514a165fa2b5f5686889b9821317e9efeffa9a92d3287f218f28f39d1ce7de5ba68db4adfd2133444b37e00be13169a36dfd0bd09abf7f8af61310da756a47ce77a72acf21384c5d4d586f5ff4f7f7e73c392d3287f218f291bbcf4e3a85cbca7b4a0ab3d67faf99f662e5a36fcb4aabe5ecd022f966c09458c625451599090b74c512bf6083424b360c9884b712a144cc3018b2fb8af8a8b160817054522f8485812dd5665820509d821bdb0409d20c3ba216786849669012dcd7efb980857c4f7f7fd4d4969941cf0eebe8d2b847a1e95efb01b7e5a242cf1f317054515fc15cc05e8e3d3909b44c5f3150b15f44f9fa0a6da9b457c4e9aa2048162412542c41514a165fa355ad55f,
0xad850a0f28a0a8651e08a1490504255042e034c22815b023a8b661150c2281a6213b082f3310a3c2822921098874183d4739384c4f7f7fd4d496994391d1f745ccb455f9613a566212dc4aa0f28bbe03395042fe0dda3025429f4aa0a9009544a80f52958aa05041ca954130f32d3ef9ab608a015e183010a04db4c0122a5512a829948303a41d030002b11bb52a9014684507cc5480a1a60728b06180ad42823a3eda8a8e0116d60117ab6135e66212dc5042fe0dda3025429f84c46188770c0a141d028205480c2e4274ac30c43b5b8e8283898484c550c84e95945830c43abca821429a9b12c4895b94701d6131353fb2c0fff529ed28b14674b3ce54f7f7e73c3b577203d0214e3a2aef799474e5e57c42eea0c8de0940e1ac3f5d0d1b98b09be61e97a67c3eef69300d346d7bc5fd0999a05ff0d106288bcf9f5e8787d469af988bc747dded32dd346da550f17f4af5bdc0c4d0259c625451b7,
0x700984092c747de5a2ad8226114549840a8a8bcd15042ad39ca6114806f62d3807ea95ff7e5a4d2a0aa01ea4c2057f9123e5ff6c102a72cf2900688a4ec186188751dadd30141c9840a898c3857afe0229313dfdfbffd4d4fecb029ed28b14674b4ca0e7876aee407bce54810675ee62cd736cdce8abe9cbcaf859653a17750646f04b0e29234aa4bd10d1bcc23afa34ae11e87b37c2bdf51a6a1e2852e4799882282a1947822852414109541516290181cad41862b8142d2792ccaaa0a144f7f7fd4d4969943ce74739f74b0a2e65a2ad2af99723ccc425b88bbe03395042fe3dd3768c0ad4a7e61022f4275e9a210f1458c0e5202b50618ae050b49e4b32aa81f31606300817c262315fd9607ffa9efefda8e78729ed28b14674b3ce55abb901e810671d1577bcca3a72f2be2c38a48e6b9b66eb2ca742eea0c8de087acca07fa954ebe8d2b847a1ecdf1f51f2c26700a566212dc,
0x24219535e3a1784cfba343d7d84262f94d81878c6007b0988e9fcf3abd0f604acaed21008ec367654d695413a82019764b1ec097023aea7bfbf6a39e1ca7b4a0ab2a7f39794bb1d49a3beac95e0ebc84023bb3c30be3a1009679e4014687a8807d87ca6288e9fd9607ffa9efefda8e78758aa7b4a0ab2abdde09ab8cee496c8c0fe9de79942040bd4e672be1d410bacb0c59ae6d9ba552611429f7d787afa8a144f7f7fd4d4969944d9ca5e8868dcbcf39cf0ecb74d1568a94a92e3af8f43d43c50b428a6dd4f7f7ed47395426f9f7b5e9a20bda16a28f78ab6fd86fc25c27d1408ea92e048ed7315525c0789702a8a6312fc9600adeb983705025fb05ee93ed2a8d2fc824aa3dfdfbffd4d4fecb029ed28b14674b4ca0e7876aee407bce54810675ee62cd736cdce8abe9cbcaf85963a83237821eb328173cc23af2b847a1ecdf1f51608a2a2cf2858b4af,
0x50b169a5a3a7f6583a9efefda8e78758aa7b4a0ab2a314bc51bc20f599e4b5d9e775042796a5532303ec30f63a6ba072bfd32fd5103d75a01c0055a745b858a363d0f514150cef48a83ec82c1341799884b712a062ca5630a30c18398a2a865202c21600c1ea389982680aa18488a225261558adca1a0fb3f5894760c00b4c9a03ec13d0217685119a621bf47940f094f694156745e2a7bfbf28f3d09b5753c212cf39eb2ec73c39fce5e52ec7d7af1bffaebb436515408e176748110809544aa08fbebc3d7d44262bb1d62b96fca36d2a954a363d0f55b150c50a5202c00954162b9e3ab4c52c28b88bd203394aa4b350c50a58012a829884b714282ca5517f1069bb46056e2990494aa0ab5c305b212a827fe858b4d2d1d3fb2c1d4f7f7ed473c3ac553da50559518b9181e4b84aa25a13bb3d95e065fa9087aeb40be241222b0cd5cd78e3144b4a7b4a0ab2ac281d52c3,
0x3bd64c75112d193ed1b46ea69a881cc03a816aa5abd6c10dd4a70c00dd44a14555934c47dac98ad34f67daa1414300e94f6944d91cbca5d8fac559c9ebc6ffebaf154a546df96179024d022f966c098c4a8a5162120accb749702315ffa162d34b474fecb0753dfdfb51cf0eb154f694156544b8e972303d428f083b2cb2ecaf032fd4843d75a05f1209115866ae6bc774a22adfd8503aa48409416023cbc5f11abc742026b7870d96c59609fc9679d5e84aca42011b3a6bca37c1bf1a150a0a18134b475d4f7f7ed473c394f69415654fe9b239794bb1f4ce4d1fd78dd5e0ebc552caed0bc8415d011e3a4090809ad0807684f2dc57e5a546dc3c07a67c13cad4aa1a13189514e9499ae4581212106dbaae455e2b30a9e945514c622852c0895ab52c015bc1a568e95391e2b181810d8f4a2ad51d4fc1a72b010628504b3ca404b344c1f65193ed30031312a8230c23ac4c1f609ff,
0x2d9b765bd0a71620bac4ffba886dcb7a525c0a6c588f45bb5174876b1e56e3063a929c095526e3d7e5b060ad04b8113e3cb7d69f8bf05323a52d88aa8931e34e89e945614af435e3a811467c8cf18a23e62bd1a124b58da04fecb03ffd4f7f7ed473c3ac553da5055d0ab534368277c3328b86ca991a5afcf088064b65e7d1eeaf04365da8513ff42c5a6968e9fd960ea7bfbf6a39e1d62a9ed282aca8c5e94bc51bc20f599e4b5da1375065a4b8c8c0f0f63a6b29c7ae3a8c30da06d02437ebfdb2ca37c1bf1a129c0b2dea4b3cea7b4a3d79a67de2ab4316ad028a973d821679480a2647a6881d458328c8c3ebe3a8118621d474934c048eaab14075025acf63a6bcb5aba92cf3cd1d29ed282a82c12431223fdf5e698644481562d5a0538751d7c7a1ed432a29444dd79f615eba3250d29094501b439809b112c29c0da0576461a3a30c883e055a6ea268691122c2b739,
0x16b1b72ddb17a2cfe97215a7294e259ee4f9bac30b1d9b96d93ca49f18c0ce425c6aa4e83af6bd6cf04be54f13c095cfadcb8e8f0f1dc25c0b2dbac0dadb92e2ec04b8119825d62e17ece4156a4f862e53f3cb7d58c0293e0eb06cbaa34aca27e3ed7325da95c62e09ff949011d8982b7a5d42df8ff86160b2dea29c3e76ccb32dc9598b963a22ed62814e045edd48a19cc0e2df8f98b2d2f7517a2dcdd6bf19cc0e2dd96f4ef4a7053815582dc96c4dd44d4f7f7eb55d925ac6dcb59d4edb17a2d0e1d4357baf5f46b5e1e95efbc448673dedb358d882eb049acb09d075ed4ea0ea056c89fe12106acb055a93e27f24f5d9755284989afebc6dcb61c980a3203ab2cf7d8c14fcaf3ea9c8f2eb1ac45968db464075d20e94b622ac0d3d74680c5826e796568325858b2c143ab527c1261eaf50ec5c6043ea980175e69e0a340e3d3b8988784e9433053f3cb7d493165b2e4b5215b9cf7a67c,
0x2b95586babf021d094ee45224fe43af981e34e0d1062fe2291439a9efefd6abb24b5d399c54b5f28c2b62c450ce5abef530024fbeadc1ea0f21520aa0522090229a484242f5af50ee6460227b0b57c7137c44e9074a5b12e28ab034f5dc157e0a644e82aa4dc26c083049fb62bc4cad094a4d04914a30ad6a7bfbf5aaee2d2d8b523579cf7b6ecb7a74bdcd3f1b756e76bc3deafad7a87732152aa814d3d989f53a8be29342a44e9074a5b117e0a64b821a6aa93709b020c1246811595a0c949a252129ee45f7b3a9cd4f7f7eb55d925af6d1687753fb2d1b47504b8ebe8d6bc3d2bdf7958f727cdd60a7172db279493e126b2cd549d075ed7ad23953c9424a20c98abcac4527cad67fb644bb18b970874fc2573ed24c4a2014e318c4449acb09d075ed4ea14e05d7e5ace875622e0b665996e4acc5cb1d10c50bb6b1175f96fdecea743b75228673038ac7bdac44d4f7f7eb55d92
]
private def stream3_1 : List Nat := [
0xefd6abb24b5c39f14a7afa343d2bdf68248b72d99665b92b3172c7445dac507c441eb5f46f5ff7b3a9cd4f7f7eb55d925ae2d0eea9466ea450ce6071dea60049f7d5b83d41e42a41540a445744814908485eb9fd0ee6460227b0b52fc626248a2dd58b95a72a52f9db32ccb725662e58e88bb58a0948b17394ad8b7517a2dc9466ea450ce60716ecb7a5d43bde94496debd43b9913d98997e129133a9cd4f7f7eb55d925af6d0e4a4a9ebe8d6bc3d2bdf68f8db2890326ab96bc8a69215ac633fdb2087975868f88a0d5722993498a44e90bac3a22b48a80ae65d1e4192a9c56629524932450e6a7bfbf5aaec92d74e671521eb5f46f5fb69463e28908a7df5602b92d78f889a9efefd6abb8b4b6317b5235672db267c2a4a9133a9cd4f7f7eb55d925af6d0e6f4bd7da15a2dc2a5af2bdf1448453efab02d794fc53213b564525cbaf2522873a41d296c4ab227f229,
0x29a53da50d5960eaff4af043751cf0e3ca152d18a5e8b156f8e140ea8f70e2f2a921008c0f0461192de19763d021781c592355ad5eb13a0da09714687afb01b409f418bafa4b8162b4afcb878e5c3d35057106d0229414c2a55fc2fa1cb827413fb57c32392522314bd85090804725b39f11353fb2c142f56fff53dfdf9cf0eb154f69415654ea07524031c92d9181f86479d6a6abb314bcaf43d80da096d96b5ce2ba29cce92eb1125f14a7afa35af0f4af7da5880f9bac14e2e5b64f29d2d6a4e83af6d4f21210695a22956229a38713a292aa4ac453facb0cc12e93e2314d610f98b0e3a51353dfdfad5765e1262d8b95a72b727cdd61296165b327c1d46ab5a93a0ebd692048e5670c98948aeb1dc93e09b97606de121068ea04a0072e1822d34f25dbdc8a4f975824d659aa93a0ebd71e4901932b38548b1796c5a91abb64cf85384a449695c25c8248bef67539a9ef,
0xb622ac0d3d749811e844a0ab54d4d344a5b13df32608e52b4bcd4b4f7f7f5d89316ead47f54c01f375849a07ad993e627090835b7d549d075ed7ae3d288516193351156b89b6e16b1731313e76ccb32dc9598b963a22ed6282600456a58bc24c5a0d818fea7cdd63130f42420d29836ead0075ed3204a23f5157aec01e156a9aaa7f6b992ed6dc753306baa3c9446262bac5bb2de8c9b6f43a4d045697849b4824d2d97c42522eb15a4a660dfd60960216bfa8ad1955ca485af12902b642cb13f869ba41d29049301cb824528c49a3e21291aad591eb608399126824a453375864ead143a52056c85964a813f869ba41d28aac12e5a52059c99f2eb16ecb6455a12682ef42d7c40622397a8bd1e45c0dcca3351dd48a19cc0e2dd96f4ba877a89426026a29cba28c81897e313d444967c441b339ef6dd96f444a13013514e3d0c58d46d89dab062d19a888d3622578a50c5844a08973e02250b58538,
0x16ecef512975ba892d06c4ae257042dc6e59c64c34405a980dd48a1dec0e0c98216e37264c5407bf68c56e5240a5064c10b71b97485b12ac889434f392605f317f106aa0042dc6e5f0818e736ecb7a22515b94fc294257052e47da07a0e8bef2f352d3dfdfd7624a196bdb3fbf47948b751552a43825cad394a71a887aa808275114129d43e6eb01e4a45b327c24d659090075ed8a52b9c3c122d26dc96ce729480f27504e90bac3a23399665cb18a176e922db4127cdd603c948b6512016e9304893a95ac2420d29829815a1a4e9225964fe9ac63aecbaa990e95cfb53a8233036e4e83af6a75129023306bb2eaa50cc02db2a72d944805b690825291aa93a0eba52b48f5a4735d82449800b6d20a9cb467bf49056e14a15382b485b12eb1564ce60954e0879170372980dd48a19cc0e3bd32651901d44a5a33dfa482b70a50a80125b6d06c448673de99328c80ea252d19efd2415b85284c009d20e94,
0x29ed5d4d2839cab8750a94ad6a24eb872392e5d9660d444f7f7f62953529ed28a15fd9607ffa9295a314bd169aeace78715758a1bf47945780da2bbdb2d624ae715d0f0fdf65a3abd07ce4966764607df1351074ad39775fd6092bfc53e6e70c2cb67890f62654c24319835b7d55eb4be5672b29a88ad96a2a3e03e302de2755ad5eb4be3062b39594e24573830466bc4b6f09083789150f73ce279f4c87122b665609f872e18204f9db32ccb725662e58e94b623dae5a7f0c11e288ad5a4b5f119c5e1250cb5eda2cd455e2b5e1e94e2098244cedb17aae89d43e6eb09340f5b389c2420d6df55275ed4c82783c5f144b496be217849432d7168367ea57cc0031b67397c624d3f5115ab496be2338bc24eda2cd455fab5e1e94e209fd44b496be233b6c5eaba7ebfa88ad5a4b5f119cf0978498b75351517adc8b70c9857a57375228673038,
0xda0541cc304c425b8bf873fdda305a2c54a7ca9158afecb03ffa894e367bfbfab1cf0ef0d2cef081d9713bc2694dd9ec13d4fa6ded3894a45a894effd8afecb00d9efefeac73c3bc34b3bc20765c4ef09e5af3ba80a9a1427d3783a6bbd3898603de19d1364c8c0f9a676e8104352b4e6742f35e1a558dc6dbda2535eb7b3408be59265f4950ca225812a28acc8485ba948a0743c17a67c265299a02210d10948a1590f0a166f6ac35828513a81de10b8bb865fe1c0e53b3126d871cfbe5d99181fdbe1a6bc733a1708d11435cf2d0a145a894effd8afecb00d9efefeac73c3bc34b3bc20765c4ef09e5b0b8bb865ef3eaf7b8c8c0f82427d3783a694681077a4d319c86a566bc346e36f137b47bc252878af5bd9a045f2cd812a19458a8a2b321216e95222f4999a01a22ff9514ad7d54fa2522ebc3d43c712286643c2b19bdab0d608245feb4326c1588ac57f6581ff7bfbf,
0xfd45ebc6e86cd45a8c3c3c59bdab0d60f145a8a53667bfbf65c4eeff94f564b3bc2171770cbe091aeee141b583efecb00d8e78778762cee1b091046c461521c8d389b3d0215953bd9d4103c2796aef75cdc1e76625cf36c844e39dba0425d82ae47e2a1a9537e1df77dda11b85a4351998d14cd77589ca9bf4e93af8f55bceeb811008905051af8db897078a29a057a688ef6a295c04ec0dc37510d40f13a2ef80a5855a4508e4a99884b70fc548a9c2ac0edec5a5e8f22e089e9017f03444c425b9499faec941ccd44fecb03ffa894e367bfbfab1cf0eb152cef085c5dc32f85633126d871c976647e1c0ecb89de134a66d53bd9d402ad9a091a7a05cf08a043b7eef2d5deeb9b81ce2fd3a48b55bcecf78804482c36be36e0efbbeed08dc2d21a8ccc68a4b82838368ebe3d0f6a18c34316b815bbb2bcd203c511862d184836e1498a2a0e63a07ac05171177c052c2ad8e4a95e6901808c2e1802b7,
0x3a83c5cd7ef9760ab9181e810a742f3ade235ddc73e0cbd0c986f8a5775b309fd9607ff5129c6cf7f7f5639e1de1d8acb89dd2cef079d77bae6e103c2796a53669b54ef675078b9afdf2ec1540f40853a17c8e75bc6770d8488236230a90e469c0d777dbdcf1ca1a9537e1df77eeb76846ca985a4353af8f43de25998d14ae01a61cd14144be3913da0728cf59e0e9b2f4a54c99340af4d11ded452b809d84e85e3788ac389c3b9a819304de97a2e043c4ea27f6581ffd44a71b3dfdfd58e78778762f8acb89dcf593b86c24411b1185487234e129b30d77736b9d2cef081ea77b3ceea0cd65d807a0429d0bb3bb7c8e131572d85c5dc32f5deeb9b81ce2fd3a48b55bcecf78804482c36be36e0efbbeed08dc2d21a8ccc68a4b8283968f5f1e87bc4d431d961a2770c58e4541c81eb0054d171177c052c179ab639c2e4eb600addcfb46d113a33dd55c652ae45324eb3a8a8b149862457921d,
0x89d0d4a9e50234459d0bcd78682c28f0e826f1f37c6ea5e8b82fe11e9a215fff452ecfbdd40b4fe3aa12f9423c3c3383d2f66b7c665618f751d5b8745f89b37c63e64c13dfdfb2e27784ce7873ceee45a7f7af9ade2866872fb2f962766a0470c085c5399cce8c3c42f35cd903dca37c63e4dc3a147bb678a2d45fd9607fdefefca71b558e7b341d30c808cd919c0ce85e64302cc2d45ff29d2cef085c5dc32f7f65806cf7f7f5639e1de1c0ef3b2e277b16cd9e586a7685298e7c5fbe5d8a381e73805d0d700d0ec29661679fd96039e1de1fae86fd1c734d6a8bdfbb3bfbda1c8132716a091478a2cf3fa1de1ba91c80f05e9d700b525850f3067cb565b38bbe706d8e459e873fa21976825d4178fdf2ec97c28e07a1817d0ee016144a45ebfe8e39edadf7889efeff5165c4eebbbfb2c0ff94e36ab1cf75cdc21de1a59de103bcf62c2796a5336b354ef6,
0xb0a25227f6581ffb3759efefe2da89d3b92ac73c3bc34b4d32e277b16159766624db3c5dd6170b0ddc127cbd294a44fecb03ff66eb3dfdfc5b51772558e78767ac565c4efdde3ed4051dcb237507869679cea848f2811a2370085c4f2b4e59642211f08584dd45669ad46158cc49b658b767504431efefd9713baeefecb03ffd68b1d3b92ac73dd7370877869679d6a13cb7c5fbe5d82ae46079932171770cbe099dc6151b090e488234e1b11fea4ef40c74d78651e1d04de3e8944352a119bf0efbbeed08dc2d21a8ccc68a6eaef449a5fa749d7c7aade775c08804482828d7c6dc4b83c515153756f4bd1705fc0d1131096e1fa8394144ee6ea277a61612682fbe1d04de3f8e9aeec74ee49a62d02fd3a48b55bcecf78804482c36be36e0efbbf0b176846faf8f43d85a4352a18ccc68a4b82838c34316b815bbb2bcd20112823a7bfbf65c4ef098ab2ecfbeecbbdd7370873b91fcd08db2f8,
0x330cdce03c9dc61a5051a1079816791100ce33734d0c4584a5511064c140f2e43959d4e7f39646f7f7f56cf1ed3c34b3a80f31babea0bd33e49f0c98688d0f0dcaa4772c3425c21520aaca66c9ba66ea238e3ae684ff4f9b9c5c32e316f8d0c572c5482ab07a9fe8b3c888c66e697403e6b481e6deb5276d54f227209b864c140f2e43973c5841b77544417a67c7664f9740ad21930f9b8c5be37515d52e98a9011dc957219305665a4a5efeff5165c4eeffd58f90fecb0758e7877879eb14f698fb501477203dec17008b78ab0a4f614b5235667cdd7177d41cbe288b0836bef10e872eea2b32d252f7f7fa8b2e2777feac7c87f6583ac73c3bc3cf58a7b4c7da80a3b901ef60b8045b75aed27b0a4b92d48d59ca67c43a3ea0b09e289ffb375a2d34b4f7f7fa8b2e277b15fd9603a7725592c73bcf0ef0d2909e7d9e85c2c3ddddc127c7f2f686396a028ee4079ce017435c0343,
0x5cb33c88823a26018689d89ca0f82b28a344c00abd41c7323531388980133ae5903e78f99574bf4e908e8ade7710089035f1b7095ca0e30d13b13941f056514698989eb6c036f182095c15d307c0a9054c2ba8941678b0887444419f08e8ecdcb2e983e05482a615dff45a8d9a6a158cc49b678bbbdda0ef81d69297bfbf65c4eeffd58f90fecb0758e7877879eb14f698fb501477203dec17004b3cecec8d77bae6e13dc06e1910df56d0e4fbafda02ea025679e512d2b4e5bae1930bd3cc778cf98c9a20d09294b568287cdce03d750adc8204fa8c375140e9668727ddeed077cd42b198936c88655bacf3ad3dfdfb2e2773e4678e77f1ed31f6a028ee407bd819d91f87d5cb912d2b4e5dd50c7943263ea0bd3cc5e3de33e6326883424a528296a9f37380f5d42b720813ea30dd4572cff55d9482a627296a8b3c888d0f193e6e817380f36f5adaa9bc4e439731911cbcae866843cc4a528389d84e817e0f302
]
private def stream3_2 : List Nat := [
0x2396bd7c864a2eae95a0a7ebacf7f7e73bf9c80f91c679ec0ce3da40f34888e34d112cb32f90f153b8f744b735af50f6c44f06731cd5d2d57321d50e38a2093e5a42d185aaa4180992c7222f4798e63913421a98d9cc6f5b49e6ea2a0a50713b9e28ae59754ba608eae9420338e4494bff66eb45a6969efeff5165c4ef62bfb2c1564b1cfd59f21e7dd67d03ac3e2a4ffa8e561159969297bfbfd459713bbff563e4678f698fb5027e86dc421fd960eb1cf0eb15477203dec0d9826e1d8d48f0ee009679d9d91aef75cdc27b80dc3221beae2d350ac6624db3c581f757a07faea03aa66b97cd72cfe559a8d182b4e585e436259064c66c3471300f5b421a98d9c66e3481840c0c3446ea2b9650528395ba7608204fd651460980145bacf409ab9e075a7bfbf65c4ef563e4678f698fb5009b8763522e00ce724b576b5cb90925a569cb724e57fd7d417a67cb966269803425c211294cffa2,
0x7726583259e1e396a6ae784647094b4f9e7b053904975cdc27b80dc3221b1dee0162bc22770d8488236230a90e469c40f2503bee20688964870ccbe41477ba15ae58c9be31f9fa1366dc3b2210d486cc6eb6acea19b3aa4056b431220c3ba267372c44a332285633126d98e81f278e68389d02fc2763399645d12d5108671c251c89f217e2d62b6f8c3df19158ba8bdfdfb2e277585e113b86c244130a90e47fecd1677240eb4d3e7a4a077a53d69a9ee0370c85ddfd96039fab3da43aeb86f1f9fa7873706a01366db4e1b10a3c3b2210e59181f2387b05399d7006a4366077fd6eb414c9639c5df509695a0ce6bde136333a866cea8750b5419162fcaf8a98006419115f0bdc5ff4fe431e519c67cb54f9ba45ca2d5133b43b961a20d0968cba65aa27f396465ee2f03bdfdf9ce07c8e325eaff4863ca679ec0ce65c4ee7b49f64f10c3cc77af133e6326883425aa7cdce2ea01eadc8204fa8c319,
0x33767b1f120b05e0459917522bb4664534553647fbc804529ad628cec6c3322d9de582e264449fd86898e7ce11bcd29c0c8a1f9a63976eb0ac2247e1f90c946f362a9a6394fc1efefffb84e1f4193874b682c2c335164a411971f81291096bbca452912eb1e5948ea2287e698e48ffae704b384f426bef522b089ff7bfbf7f6582c5d459713bd9ba129d6a6a2dd669ddc9039d2c3e1c3a4b8f2cb30b3cfecb013ae15866342841a1e15844fe875983239762c221b5592d328e844f7f7fa8b2e2775dec57f6581ffb32d4d45bac94ac325069de10ee43bf3d3b8c2a40ed84872441019e86e77a064b211f0e470f6069c36231d4eb80209077bae6e1bab964b91dc41993441a13177d4632f742b4bd33e3e325291ccea19b3aa406e88b59334cdcb112966142b198936c8e6d5e5639168ea3d96ea27bfbfd459713baeeb0bff668b75819e85e80fe,
0x74b5a93ae144f02791dcee158b55c61a5af07b12ea4415d12f6dbc1baebfd12d163e54d4064c33502385c64f05c3029cce87ae4d900fe344ff8dacc8fc3f564b48797b32cd477842e19913ff661b5592c8fc3febec28e90c946ed0ac39e01e6cf7f7e557bcd31e28e474704edeca7a1868ef49e2cf8f61725357f5f4695c33d6be718fa4da4480daccece08c5a2398e058a2dcb54f9a8074acc8abc09dca6c63b6a88bd766e45b95ec43e5722dc110af690e8dcb14474f6448179f4976bce2232b916e21f23913842f60a004d63f24a0745c2902a6d1380439af11b8cc8ad49b58bbe706d4a448fc3f21928de6d97cfc1efefdfcb0b2e1930ca08b63351de93bc2701f85c430171011c16ce8a74d91eb807ac2247e1f90c946f36f5defefdfc5534c724a5619a8b3327c8accfa0a57a3b77960011c1605d48bcd17694edb7ceb089efefe68997247c946f363a,
0x1d1f3160076b29e8093de93c4a729179a45a2381d2d8a96817b2d3875157f5e37d1b9eb5ef5b3c1f49f5ed2badc9f24a0ad49d70a2783f1770aaf6dd6592e9282738cf825008079a045a14b558bc747cca463811684b40b3b0932e42b4d29b43a81d40a69a1d9755ad5bd90902846ca29b37c1b725041b090d9443a8ad5c290908160d28423211d99f8ea045e6852d563a3e61da5c8dbcba3e461a0dadc9f23a81d40be7a72e1085e94442d5f46832428a9d2e42b7681921615f0857be6ca3e46df55ad5c2897c8178572e27108510eb06bfd14683e41e208e8fc1f208856df55ad5c2897c2fc10a21d60d9483fd08513ec30f13e83222148746e23111c0d8b6227bfbf7fc6d6647e1fab7aecccd458990452db0a3a43251bb42b0e79fd3f0cbc07e37bb2f4da698e56b4066a3986c5756093653d0ef49e2cf82e4a62d11c0abfafa373d6bdf49b48901b55d6e4f9,
0x1e52379b1421efefd67ede2a751cdc3e1cb23feceb161cc3780abfaf2b867b1ea6b5a9daf6b851369f8f1a2aa44931b77f441a9ad761351195ea05850814fc21383a864e1523ef7f7efe1d49790f80f3f21f529c3a891f87e7e109c1d4357aec9c2afedefefdfd1bf4b36ef49e05d48cd64a008ce097c4721f01e7e0c7463b32403a88caf502480c4861c894029f84270750c9c6a2a47e1f7bfbf90c946f3659cbdb2c1c0fb97c4d9453f084e0ea1a9efefd1f87e43251bcd9672f3c90ebd72afedfdd2f785d48cd77a08ce097c47279a01f61e3c365143efe9e81c11ca2b233ca4bba5132619403a8175485199159a7e08fc3effbdfdfbf86d564b7af21ec28ecbc946ed0ac203e79999a8b133c6f765e773d71ea8f4ca73b84ffb33167bfbfb30daac9647e1ff5f61474864a3768561cf3fa7e19780f344cf1bdd97a6d34c72b5a022ee,
0x4270750d5eba387c48459a5a8b6caeb9420231d6e77bfbf59cbdfdabafac8f5daccc352b0e61126f0157f5f9ec7a9ad6a76bdae144da7e3ae89fcffbb999b323f0fcfc21383a86af5d1c22cd2d45b6575d5d7d6463e2450808ffb2a7bfbf265672f71a3adceb61260917808aabfafcf63d3ac5869a91fae8a0590185257448fc3efe03c113d393e8778162977a031489d7eebb4284046b00a76d90d9c6891f75e1f7f486f3424508be20463a891f87d5c2eef41b148eab3d944ffbb999b323f0fcfc21383a86af5d1db0b270abfb7f6cb3a888475edcff07dc725753b231f12e6e373ca43e26dc69d566f14114bf15795c23d92626b5ac2420d298401045114b2a82af902fc09f408b9b00a5157b0741d168ddc115eb6787d6de467c14aa5a390a502289dd6647e7e109c1d43271ff6661f6af5f61476cb108ea7f82a3ee5387cae7f12,
0x13b9ff666cc8fc3f3f084e0ea1abd74708ab53516d95d7056f889aff654f7f7e4cace5ee3475b9f617f1d2da578ae8920bbeb233b86572f01b6abe8dcf576925492c123de2983871170ddc21deb67830c3ebe1e5d67c23b0a602ad4eddeca6027f122840469a8accee7fd999f84270750d48fc3feba38455a9a8b6ca3adceebbdfdface5e2afedfc3e2450808ca603bbe8e01aed66b004d44f2d63e31170541515991f11669ff773333f084e0ea1aa1ff5d6a2db2bae5301ddf4fe470f89142023feca9efefc9959cbdc68eb739d2da09114758b0d35db59335d17f6ffbb999b323f0fcfc21383a86af5d1cf7f7e22ad2ce553516264bdb2bafc68f8914c1fc50808c75b9f5d3aaccfa0b00ff53529808bcfec8d0d8e530c160a6029f842707515795c23d926552135ad61210694c20089a88a5055f20f8c2d67fa27f3feee666cc8fc3f3f0,
0x8acca3f0f94ed5ebec28e2504d81529848710bd005d73cde48bfa37d248dab90f0f2c8ca8677bfbfa746a3e77ae1901e70483460b0bd30e4c267abfafa34ae19ec7b934a6679bdee401c3c8260a23706bcaf60efb46ec1220054e468626651f87ca76af5c15298487109281e811b923a53592804f7f7eb3978a76a6651f87fd7054a6121c43b2df10a8677f7fa119e527a065de8120ef02c80c122e44a03ac8de298f8096afa34e3867aed1c218fc6de0d5d5fe84a013ec11013e9c70476729b617a217f49c0e5956e57d03de27d36042b19804c81e12b263204e6519294c6433e128905fe42545604a287fcb4a2f1fe89f464700d7448fbf8946f36be226a11c9e27a053013328fc3e53b57ae5433bdfdf8f8946f36132ceb097a214266ca679c60a89ff77333669f823f0fbdfdfff709c1d4357ae8e1156a6a2cb397b6575c15be226a5303b63af1c845,
0x4d3ae0adf10997f4f40c8f31de1de059fb922e4bb4c8c0f095e9957d1bb60642516ca0adf11fdc6bd30d508ffdc84017b635450f9e63239fbb91aa247e1f1f2130e32845db6cb00054422bfeee666cc8fc3efe29ca9abd7d851c0a94c243884941367a046e2e247cb4ae7c8d239bdab90f0d0d03007a110bc7b43b1167dc3821f22afa34ae14ccf367df9f0586ac6e1d20c3a3b12083c01e00abd83b761190029aa2c806d3ccd781f68dd835e1270d5b4f691178e393ee0b1f686bcad246e27faf39909c969cfa23b17a6f29dab90f0328120ee7c8abe8d2b835f4cc38e60a27d35e3ed0fb829725caf787ba79a7c813feee666cc8fc3e53b57ae8e11761054a6121c424a09b3d005d73cde48bfa37d248dab90f0f22ad0d03007a110bd918cf90890c1db261c7011757f5f4695c33d3cc1c10e014ccf37bdc806d3ccd781f68dd835e1270d5b4cf6829e8194060f3027feccee,
0x3dfdfe78abbb2f7591f8de6a1ff5c99476c2b403bfa7a1643c0ef49e0773a1759b165a745c170807822268b43627c03b47004921659abfafa373d6bc97da055b91e21ab9fb6222f09208c5a25c856ed1a50156e4f9964af83e46df55ad49d70a26238596443c4ed73f11ec586ad6b2cc242b392c8a297fa24107883c4158b2b615ac0ae14354555c4ec565015100ef544261c6f3403c115ee2d0df47f43f24c046e2ca2cf00e8fc3ef7f7e538cf8795353c50e82590e21eed65f2ff4f79f663c25123f0ffaf1b898780704380392ca247e7a079893c0f0048fc3e4a37115c8e09024b20944268bc1c02f42289dd6647e1f7fdefefdfccc88a3c05a9a8b34eb3953517bd7d851db29323adceeb82a530be21aa7609423d2ff631959cd69b8167448ddbbcb2d5f468320c8a4e122c2b56538e2ca25a69ca9a9efefd672f4599947e1ff5f65,
0x362f7f7efff4328a3b614b0dacc8fc3efe2a772d4d45899e77c391bcd1c85dde529aeb33a85eed5d9f116285eb15f5054067afcf47883e4d571d9ed860ddbbaee1739bf83d8f90525492c30c07b02e1c7b12ea44078829721a817d7bc03229451f87e439f83f81964e4271eb8ee382396472f403e5db3bb848fc3f219294419f847807047297a1c00fc0d08b8e51de8a06457ab243c780247e1f90dfc7f0771c11cb2397a4b9e680c891f9e85eacbbd05ca45dc2b34fc11f87dff7bfbf7f3b81901f3c12cd45bac7cb5363eb92f2d851c4c8f80f7ae3d329cd889970c989dde107c89ffb33b819097ac8fc6ef7f7f351687fd72651db0e78077f157765e3e67a03c06c64f1fb8f8c9c87703e9cf4c6c459e01dfc11ac00ea59a77ce9b8ef06cfb5d84dae8b96d87c8b3c03bf9ea884c03fece4eac9644ffd99dc0c84b16
]
private def stream3_3 : List Nat := [
0x9690f2f773351de10b8770869efefdff6c7a1d8407947e7fb3d711c36b323f0fa5a43cf155eef1433e673a115c8e093d0ef0ba914a6afebe8d2b867b38c6bcbcfa438f6be18e5121b38da2dc3263715ea1ed908d4f55dc27fc69aaac53b4eb43426c6cc8fc3effbdfdfbf9dcccfae8e944771a5a9a8b6caeb932fae7646342773636647e1f7fd99f5e511dd1db0cfc1efefdfc53c1e0aac5f87913f241a2100c9c2f4d86a1384cbcb3e71719f30ccf898c8c7887043802ca6fc25a521a467c8abfafa34ae19ed333cd35c77bccc860ed9b48d0815c1600bccbed0d795a49ff9911393d57b51980a8b0599048dc57b076ec2720050144a51491aca247e7a06421c7f348788283c14e3bbf87d6470472c8c0f971f920d0c9c2f42710987199f6289b1b34fc11f87dff7bfbf1b25ba190f619472f7732e19303a866a4ef09c85c3d420bf85dc2,
0xa9e5d8f6c325985661a6c52cf487f06e8fe583ef1ad4fa334a13c73f666e4698438934d02333cda840467539cb0cf682e64607ad6d09c03f4794da7a757c17b9913d96b684e9cbef47d4f694279a60d34fed5f8eeaf81f7f98db45c7be6d22ebcae01ecdf23dada3b84fe1a0dd1fcb03deb5880e1cd2839d4f65836221a7f0d8aca0c5816b0a1cd61cbcbb7d729a0387d1fb359e3bc31cf325de3d98420a99de8d2486e2984fe1b2d60aca1b976faef25046b87d1fb3c37a3bd96529e61d13c7b28ac46a363b309efefdffb34fc068076c5aaac7c8d086b3c03b63669f823f0fbfef7f7eee3e4ababd7d851d288eff3fd8c99a8b133ddfc31802f12b2965b113dfdfd8b33fc3c8cd904864886b3c03b636647e1f7fdefefdfc364b74321ec28e94497cef5cfb3ba6a2c4cfc207bcd1c85ceacef4f41dc27fc6d6647e1f,
0xabd41c41d3494a814d318048d70524caa45162930ad45565283298f400a2a77de8fa9ed284f34c1a6848917297641bfb82a46a011ca4381bf0e9ecd0d4694bbb285661a7f0d8ac30a873649659d0ef48604b227f0d868aca1cd614d01a3eb5872f21ae2c10ff56f682c6bbbcb59d43941b33df2c9d73bbda30711541f44f3c717dd5802e0f8b427654909297cbf73db8c259146f224835c2540ae0289fc361a2b287358534068fad635ddecb0d716087fabbb3d8ebc9ca1d661854140061b0fd88341f5ef25c2fe2e1d58e0ded175157f5e6786363da3eb692cf3315001625100477659154922691249ef9f014550cad844a0edc1ddd6de5911af0d80fb4e64434f7bfacdcc86ed8a3e96cb04ca28ccb0b30acc3435bf86c565062c0a1cd61cbc94d01c3f6786f4658e883c03f620d09dcc88686b7bdfd660dd1fcb036296e65960ef085c5dc32f37261526310e0,
0x2991d459a4a76b4ac5562b515b9948b22a8a63128b049c6dd558ad4ca47516d9ee84a81649d83c4a77b5a5642415b866427609d214fd1c0dd5fc1aaaa9361309da88d31e239821d74847a17f06641e20b6cf74af507307b643d74ed1c0c59239ba9582760aa184a0fd7791e253b4ac8482b70cc84a8157b07a8e266094027b4c2fe877de4823fec05cae1010ae01ecdf0af8f5e39265523ade5fe5ef6b97e01271b733218c1590a8811c05153a76d2813984d824e09f713e95eb5e32020893fbf47947b4c3f78470380bd795c03d9be15f1ebc635cf97bd7e000a2aa44930809bc8f129daec52b0cc8adc1ae0a07fef6c7dd2c28b996d2bf28aaf78eb405167f11ae0f129da5642415b866401455ea0e0d72950f58f34aca380d704e906f2990cc9b29aa69ea729fe3f889cc10eafe0d51379d215e41d839b28a499548017791e253b5d8a5619915b8028aa9124c017f534e10104db9a66648761203c4,
0x21de1a59e911679e123f78d6a7b4a13c6e46981269a0474ecac8c0f27661a6b8d46d2ae8db00b30bd8f59d58b3d787bc4bea3285f7a3ea7b4a13cd3069a2ba36cfe2411c596b684e006f8fd2bc005ebcae01ecdf0af8f7897da3ea3ad22829bda8eb56820c44d09b9ee9755500288ed7b6b809b01b80ea28f47964dc26e0abc3a4c1c2b4cc7bf6e4f23dbe5d3f1f5ed441ee9b5fce24bdc48af6963481c0513fa1df79208f0d1a82466b8b6523ea7b4a13cd3069a183b4cc3beeec05da45fdbfbef2411e1a35048cd68fa9ed284f34c1a68965ada13801be15f9fadb1e53693e617a07af875e5700f66f857c7af1c932a905d8a2476bf2f7afc0da44ad462410409f697051b668be2fc7da89fd0efbc90474e47d4f694279a60d348b18305882a4c2f6aefbbeaf6c029eb059ebc3de25f51a693b0530ed91f53da50609eb1f7cb695f94559d74d7bc3dd3ad81c9d94b0,
0x3721cf241bf4e93c1b9d5bced113de20112082e35f1b71b4c3a36c4dcf97d8fc0ef684fab8b455a550c8a837e75a77ddf76846e1690d466634525c1414a0e78bd7d7b45cd4e1d016b7a5613f470ca17771ece27af0f50e94b96136913ee8bc5bc489ef65c4eefe2411c6a34d0e8db137c4e3fa6165ecd485c3decb89dfbbd34faedd5d9fb49cba6123f2ec877deea451e1d1b626f1fe274739e40f7e9d2782d0c26ade7613a4f73c5a2a9ef1008903d9af8db8ead0d4a9bf115077ddfd6dda11b85a4351998d149705052839e2f5f5ed1735387405ade9584fd1c09b8274853e6ad1c0dd014597b3521713ef31be0efbb46ef09fcba6f12f74e24566965b1305efca65c4eefe1a0dd1fcb01cf0e4b3d222df78d7fdc3830a86e4cbc933502385c53b27bf782d08b73e5af2303eedb6aef2b9d5f77b4c152351861645679933ada5f6913f86a590dd1fcb0599b1304e7,
0xdc6d87a831605ac32c19716b0b5a4efde9f85aa0efd30869ef7f59b2b4c8fcfc0378c45a70ac30a3a1c2c9ca2ab2c1970b889df28435c3fd5dd8e91f0dc6cfe2b287e430a833f0b4e46227b8028f8fd997e599a041c2e1ea871eba5dde41661c1c115444eb850807288686bd343f667f23f18847757767b1d06e362b287e50e185419f85a732a7b9fdbbd2590147c7eccbc59cb33408385c78b1e0da70e0b2016448eabfaf33c35ec6d6d3c5161b3070cfc86200a2275c225cb22cbd1f0dc612b7f6ef41ae1feadec74367f287e4e4a0cfc2d39188756547657a1e0382e008e661c0e407ecef33435d0b882a455051c1a44e07a83c8da46f9cc3d6cf067c7d62c8aa087dc7e66ed22cab30d3fb2c120b6260f43a610d8ad01a86a69ac4822b30d0d6f7bfa590ddb147fef4b18316cb03d20e779e43891f0f299713baef75cdc0599766464dcc34d7a6,
0x86b7f06eccc8504180e1feadec4b4cb5e98435bf83766642820c070ff57767b1d1196b13dc99f4c3e376238380147783c7790b05e284c9499d6bada1ca5c7a033083790a119fcccad609595ea0483bc631c8dca1a0f1cdae400779e18af1f4c21a1adef7f6500f9efb6985947fef9766581471554f65832e2775dc9b8a0999b139de913288b4380fbade79e1e460bcdc2e004ec5ad2725039d1cf3259727577ec67952d62b7de9ef89e509a13965df61446e1a04ec13df942ca3ff78aaa7b2c19713b80f2ecd367a421ddcc822cd893704d284f4841a60d341545a61a1af2bed9e01e7b8f7bf8378c40d8aca08c28e87286e5e4eac07ecd0fcfc3ab8b61d0aa029cb0585af5d96ef20d27997bc16441bc06ea4106c99603ec3659843435e57d807d323ff7d994fa9e63196e9cdc90b8cbeee1a6134a13d7bb4c1a69661650d3defe,
0x2859a118c59e17147d932af33c3071bccec4a325143fd59d06e2091a7b83ee4591c4707002f4706cef1789c90a95ae7a0721e00a428208cffdbd8ea1f2365e4acaf43c081240b1cbcf3f6142cd04866759042e3c53ee3f97211405910d0d6fe0df29998b048504180e1feaeec465ac698e08b40721647c6ec459d078ef29451e816d12ed3086837ca90a119fccc88301c3fa63823959e22c0b4019ffb1afabbb3d8e96b10ecbc9106e6333627dc7e2cf7b11d720f20f050b3425e082085c78e3ecb92e57bc0b228a22878f2e497817a0d02c8aafebccf0c6c7b5b46c4449ca428208cffddd9ec750fc38eb0a515e3cbc077e8e0f1068d75ef0bd47e1216f964c6755fd799e18d8f639983caf43071e9de4770dea7a3fe0cc21a0df2a428208cffd8d6fe6662c101c3fd5dd9ec74b588711a7b866f14fb8ff4c3e376238380147758cbc6490c901621a6,
0x1ded7249c6dccc86305642a20478844fed323f960fbf28686b29d4f69427a03ecd0369851baa0cd3439f0c86d48701ef6c364707840873a9d9bbd2221285e7935e3acc2ca1a1adef7f06fa601f3df6666311d6a8461474394372f275603f6cb2c0f96544fc2cda610d7f6cf06eccf59fd50a87e4e4eac18631003cf71ef2359a1feaceaec028facaf43bc5722a96c9ca84438cbd6c8acf9e3cf32d9114f87b3221a0df286b9ee3f99990a45816b0461061d01c3fd59d3daeda6a846150c0572f21f65f6c9cbd19fb0518aa33406385c1c7fd8f01d5841b627dc7f6449382ba66e985657a8160f0050ff5675058d77794a059aef8eb148aa38306cb6443435bf837ca6662c12141060387fabbb3d8e96b10e230cffde98780485920ce08b40b3c399cb2552ef1d635cd8c1e0fb8ff7d7ce3df2d9d30b2ffecea1f8779e7e43744f23987ec,
0x32b87cc27607b37c8f4af29c4932a90e896b3ad45413b045ee5fbded5b73b5edaa226c1328e8ba22974c60a445502a6249ed443ab6f2eaa81530d2b4a23eec9827d2bb62d655d09d82c761a6b2460f58e7e72d650bfa1df78468fa9ed284f34c1a69068b1d5d9e385e127953d879ac68700ebc3d9be47a57d7b3ad7da3eb3e5e5445ebb1d12e72d6fe877de11e3b0d35a3ea7b4a13cd3069a41bfbcae59303d9be3ba3d3ac5475e88ab1e1760f28698af637ef4f2a2b33fb4c8f8d29ed2880cc1cb0758e7ca40e0d0ec8f9c07c59e79d98d7109b9395985ed5dbc21e39d5ff703c8e32b84dc88444dc2bde3eb7cde5c9b827de9578fadf35f204dc17de8fa9ed284f34c1a6905843756b403ce7ef76be23c70a12f5290f79a3bbb951183d639f9d0efbd1f53da509e69834d22cfe2411c162617b576f0878e777d5ff703c8e32b84042b807b37c8f4af9265521e3eb797,
0x396348b4c8f8d29ed28ececcfe80fad1679e63a21c34d660e580e7ca40e0d0ec8f9c07fde9e69834d06b2411fea617b3c21e39ddf57fdc0f238cae1010ae01ec7a57c932a90f1f5bcbf7b5c9270696dff427f59b4c8f8d29ed2880cc1cb0758e7ca40e0d0ec8f9df79208fb38b3cf31d10e1a6b03d3cd3069a0d6b5942f48a772bd5fe89d8ae87846d8bcaf0127cd63439675e1ecdf23d2bebf03a95f14deb50f9f2e8ad2f6a3a4a7e797c39041541fa1106265a7c2b89a7b95512e8f523d1e5aaa4d8d1413d144fb47d67ca57c112e72d650bfa1df78468fa9ed284f34c1a69fd93b2071272b87cc2be71a1ecdf23d2bca7124caa43a25aceb51504ec13ee27fca5ac7c671a281e2c60f764040f66f91e95f24caa43c7d6976397ef4696dceda745512828f5b3c3eb2be08c614e4bd5508a8c1a46917f64b9cb5942fe877de11a3ea7b4a13cd3069a458c178e17849
]
private def stream3_4 : List Nat := [
0xfbe334a9a21111fa147a57a220c11599fda647f2c1943435a9ed2880fb340cc18b75a0cf3c39f1d0e03f23e7443869aff46e4b74c2f67843c73abfee0791c65709b9fa175a2cf3cc761a6b284c139e1df7a3ea7b4a13cd3069a4196b43756b403801d5dbccf1cb141ef2e72f75e5700f66f91ebba5e11f8a6679b5ec7a731ef6dc4887da16b2e52505433456ddedb422742dc2b730b6e130b55cd15b77b71da8c30a2975dd31868b600a880a7a289d20c3d3f134b122a23dc3e0d153f8c2d4823d0cf855469614476bdb8ea51345127f2a6029b3e1551a58517d6cf01a455e1d060e15a66139155cb730a988e9149bd5d1965db84a6472d495245a28d24a02d63ed3312446622696008db94a0a598e8d32b8d22975dd61a2aef694a0a58fe81a5a5157874183a7339361531cc474900429414b1cbcc452ebba6304a20e904e900ae269ee1a5fd12be3ba2889804c8,
0x1566b042565054372f220ce480fbeb2a2d93f0905d4803e5086bf5567f06e5650c216b791c91f4a0906e4b588745806b7bf8180e1f9e677b25988eb87ddbc15209997bda0b0b201476366842e34c75cef6601f3cf54c9c65650a91997b34217156085acfe39228241cf31ecb20186f50e2b4d720c7aa7f71ccda6af91035fe28d385c891e11a040a8b0b30b2f66842e051ab042d67f1c914120e798f65900c37ae04ad144784fa920c9ac07cf14785c6b32aafebcad8d7b1b5a03344ce9474424322705201ea0f214e1a614012a503d4130a5c866d561f11bee508686b7bdfd95a647fefcb07e807fb0ab2ec53d960cb829e7778409a1c73f5aa150ff429281de53ad63c3c8e2c4e3983b90e587426ead6b430984fed323f960fbf28686b7becdfa65832e24a121469e773bce7c85e390e39840e7506eace5807e4686bf799ee1ce08d5b3df2b84dc9f6d8c1,
0xd41e8e8761228f2f0d7767b1d69bf5c0e50cffdb1a031f4732c995799e1838de676251108ac1bb1d70233c3e465d241a3070f0cbc07d13c8e631d1cbb7d777b16914cc15fd12be3aa08ac8c87c6ec4707106cef17ac1c382c4121b30bf5c0e50cffdbf98c3501c3f07c391c1b9186b8120eee46e50c7c4b4ce1add14af488f78e6041987aeb05cdb67b82e90bda613f86a0fca1dcdc3e25fa634091c943e06034706e461adeda673106b58b3a610d0d7767b1d3fa0fca1dcdc3e2502472fd70233b1a03872383723698e60aebc714a28bd661672520f4c2372d6b6c285e18381ff35d6615d891b9cb8119e1f8723ac1d34bc0fc0ba463e17a2976120c48663d30aecf63a3743e8e1647817a4874c5e5d841c1117875c7a042c033e2e985767b1d7f70e232e91e142fc53ee3f35259af78d3086837fd3defe,
0x5c2a4e1b93ebb775478f7bc787634341ff207b71f7698c56cd45ca117f68e3721a2077848cfe63591220e1d57f5e6782b631b65078fe535259a5d8b72d2ee894098f529018c11e96e13a41bcc394d14c819a3e329770a49944889409955994db847dc7f8ad9a8bc4221f1ba0d05e75e1db1c9411699fdfa630d70301c1f0e0dc8d9435bde7576b3198eb9df0703e2441b9b4150f633f6393ebb7bde198474fe1a83f28ccf1c884dd88c1b0cc2fd653f86a0f6343b8180f4c7435ddacc8e0dec1504bd109bb11e8fbca466b7452c51620909984a46e83c6225eb06ecf63ae046787d1c468085ae90c202f88b14e45f4780972ee3312b65badc23ee4e04485f5ef1988948bd767b1d70233ff70fa388d64c2b65ba020c74723379e66131a678ebeaf4743b090d8d6d16992a6434d47fc29907716e13798753223c25dc844fe,
0x6363d2be29a87c0b6dd1283d4a20ab873098789a3a22c49ee4865b847dc9c37d535ef85088e91dfdb636447308ff882cc6e282287d628c7c52ef6b8f08f0f4708090619843586e30acf30c3e3bc0b0dca43eef1cc0781ae704f09058786289a613f86a0f8706e46fd31b81ca7bf4c663ae77246ec47070b1f7b773bd990484fe1f12b220dcda0a867ecd8dc9f5dbdef0908cda6fd7039433ff6fe630d4070fc1f0e4706e461ad4125645097a61b71bb11e8e0f0b1f7949700e1f22cec863e98e957f5e6782b631be3def1dcf2d343295a769a94557387974770a643309d20ded9583914c1ededda4524caa476b4b86df29117b973503b969ca7df7fc2b72a57709d20dec854c819e53948a499548f7e298dbbdaee143ef704346ba5dde5270df5e3def051e8edc2233f98d644883e0467fee1f87239678342180a1371fb24198e,
0x3de61c141abccf037b5f3dbe91d353479019c500a202614b914d7be3dd02d50459e01f81231471ac144bc30d973ece0c511e1c2ccd57f5e56c6bd8d7d219a2674a3a212191382900f50790a70130a5c866be21f09be9984fe50fcbbd3ccc385827fc4163c228f8fa613f86a0f8723837237e98dc0e53de4aa11854372f2d31d73b999f46ec4707050f7b773bd990484a1bea0387c6b1f59107a09fb363275ef20b104c7b3e8501c3e358ef02c37290fbbc3c0d710704c3c268376784fd971e38cc21afd319fc1b92a8543f2721878180e0f8723b2b4cfa331bb11287bce0a91c834c21afd319fc1b92a8543ca83f814743a0372f2d33e86b18567984bd0f9187d64eacdb19ac128541d74133090e6330ba358e1018e28447560b979593ab36c467f318837d0c350c3f0e47283ae9021e1051d8dccf54c74b250d5e678,
0xc309478266d89b93e230a0d7e56cf729def65832e277fbd1f7f3c200769d0c007e5532b8fa826387867d0bcc8626e0473e3726db8d305f4247dc86bab358215ac407854e343825d932079e64b311d75c71e90f69d44eb1ee0cda77114f21702c680dc85fa1a7bdfc1be51265832e0a79284852778c41de03a3bbcf08c96719dc848594341bfe86b7bdfd07f02c62323a1d01c3e4807cf7d999b2e286e5e4eac131d73bce32ccfab2c1c7ee484c67f287e4e4eac0dc61e06032341e3b9b87d97e9b259ae82c0a3b1e82cd03de42e0cd6613f943f272ef4f330e160a0b22b028f8fa610d0d64bed9efd319fc1b91acb8a1f9393ab007e060387e0f87651465e13597eeebcb35d84c2259e01ff5c08d06e4628cbc35fd98cfeb2e287e4e4eacca6646180e1f83e1c8e1dcdc3ed364b35d04c82c3d52ed848146e1d8c4c730,
0x15480025de7d3c3354a6e1e9faaae6181838fe18faf505cb860c46cdd07996830ae1aa2555cc25ec66158a9a8cf9aa5370f4bd64ba8d0f5af634afc8d069968cc24333e1ab415f8aee22a6a05f6152321a2c91aafaa76bda3a8d32243a6a394647ea0e608c26bf0915ec3a494150ca7068b0041e41185fd9f43fc74c9524b124caa456f8614c25e2b153519fdbba922b17acfed068bcca343d6bd8dcb4cffe3a64a92589265522b7830bbcea08287f6864c20222fa04502180ca7659079fa138eec00a7d0aabb1c11a07b7f213f86bf4491fcb039793ea0c16e34064852503bddc8b9e4b20c27f0d7e8923ee5960f29281de53bdecb065c4eff78d6b58f0e2dd67722e673081ceb1d063966477ef31395b3ddf526b9e11446471068cae61b3df630d6b433e848fe1521c1067721d40f2503bca7fbda723619c34313702337e4fb6c60c7b1f778e95,
0x2032f291a8487289c615ee7ec50576ec1822564065e5235090e5118c283122a6a9aa77a9b87a7ebc3bdea8fd1f5eac79848ddba0f22b2c90dfb9bf82729184557bd51fb7ab1e612f3519f354a6e1e80891a0b834c1bce1596486fd99fc18f051a9e87ad795ec6d5eb415f85f78c868b241daf6a6d1360370230811984bd54547ede9a8cf9aa5370f4bdcac834cb24333f06157ec7828d4f43d6bd8d2bd8dabd682bf0be8ebc6b2421a068408955ef547edeac7984bcd467cd529b87a1198379c2b2c90dfb339e7790f063c170c5528d4f43d6bcaf636af5a0afc2fbc64345923d53b5ed70a26d073046111f79cb247185fddf00fa0c610233097aa8a8fdbd3519f354a6e1e97b95a2a8834cb24333f06799cabb88f051a9e87ad7b1a57e1b57ad057e17d1d6bd96484341185de2abdc9551fad4e3a0002afd8361b235090e5120c26a2a,
0x18ebdda84c81083a76f1a8a71d5037a82818f4c857a19ef6fef01859cd92af297eded28d4f43d6bef816660caf9378fa0b7ff4a82261282e90e1dd18aa0504469834e2233411283eabdb8ea6813b883a822af053617e0de5d65d5282822fedec7526fa5bf13512088c2564c26aa36f8095fd9d31b26f1ecd74b7e69834e2232cc27b57b2bc12abef06dae70294d4a6c2b72b57b71da5a5aa9b42b4752daf62c08b30bfb7b1d53c2bd974b7e6ca2411184ac984557b92aa3f5a8114065e538d4e9b53220a0f24e9dec75fdcce63e3828d4f43d6bef802610faf479a42f3a0f0ac08a0d06858e2abddaaa8940c2ab4002080ac5e485e49d3d1f8482353a0a18445f81391edc751a0c61155535639041362555979e48b699ffb3a41a20f2ef108e381f54687ad7bae2f818e43a48c22abdc9551fad5de831198d7ef83c693d021dbc6a281830af7,
0x7aa34b5a9d830b0f36c5185347d848a445077a88898dc6651bfd9d682884ef51488ae2b56d56b5f54696b0c2adcdb29a0ad0d4d243ec26759f083cdb5bed84dec354d03088ad0a686f33aadc550593d6141abaa481ac2ab3a41d195d4b005d229a0f36d6f56105ae9aa853f20d5d69201993e19d4d620f36d6f561058a15f82fe20d0b0abce684ee1a638942227c26b1079b53b869ce216101f08b027940845de85e3b888798481018c117044d55454e3d5680076061b10c5e6753a6c90bc93a7bced73aa3f091fd938b36342f08b991b8bf071471806a45081832b002c116aa4e472d1c006b8a38c48849b1cc246e2fc1c51c601a9142060cb958d0b09147e1117e04e47b71d4683185e192aa2a3f5aa0d8e630d7c226f05a1c4e20a262908e0320c22554547eb1be1c75eed426cb242814bca4974e0460a19bbd84c22554547eb1be1,
0xc1d53319956d56b5f54696b6d95b8a6853235356135418955151fa65e1d90fafdf06c1f866a0e0d3bcc10c1d0ebb7675eeaecfef018b69b1e7794ca2586c0f8fd88e346a7a1eb5eee65e97ef44d95729fa6a98d8eab5afaaf58d2d6db29a14c0a646a729151ad5546e2bee960ea998ccab6ab5afaa34b5b6cadc53248f9489afa37fb3a56c0db8aa283bd777d354c6c755ad7d57ac696b27c36d6005323a31dc26be8d5b3bbddaad6beabd634d1913e89cd3b1f78ee105f74d5327ff70a0d5d6fc0ab818a272e9096e3ef17f0c3df61dc23ec6dc55f388bcaa3888cbe1607c75b7f674d555644a353d0f5af4471534e32fdefd9832bcddf4d531b1d56b5f55eb1a5adb653429814c8d4f622145d18ced3f0335d5b1158005341e6dadc51157502daad6beabd6d6eb24829205186f29a0dc23aa37fb4471565fbd34e22b8cc637ed56d56b5
]
private def stream3_5 : List Nat := [
0x15dcad057e355f54ed7b615454d403a8d32243a6a394647ea0e60dc2818159c79b65b0d882041e20d31d278e615608bc32abdc9551fad506b2321f5fbe0d83f0b82cea71b8cf6a66d96ca4f3bca4975d807de044eaf6956ca353d0f5affed692f5f02ef926b378ec1e8257b7ea0fd3061354da4b3aaaaeef68d7d1ab4d2efc0957bd136acdffd2b489aa6d259d555777b46be8d1b74d6fd131f48c505f92ad751f795d05a57e1aad6beabd634a7d29d8b48a0d3182fe2fb0b48af36040fab66031a914db2c79e51329112aa2a3f60d643e6a32bf7c1f0ec17069df0cd43cc109bb2d198c0666ec0abb18f3709aa0c4aa8a8fd32f0ec87d7ef8360fc33507069de60860e875dbdef9497ba7fef018b62ce6cc0d912f29e3d1a9e87ad7a228ae2a69c65fbdab7d354c6c755ad7d57ac696b6d94d0a605323526e151ad5546e2bee9,
0x53f2d781489c77d054b8ea1914fecdc2aa250302b557e1951fad43eb2bd1bb1c82088e2a8fa2341d2470c675c118449a8aaaa060563f47d657af0cdd8e88e2a8ec07d20820d60d565e71ef72319f30b1a67792053aba51f23230f5af2bd8dc205de399ad05330f1b97cd45460a306074ed2461355512aacbc820633c90aa6199cadfda1a3081778c8c1e382ca343d6bcaf6371c98103a439737cdc0a6d20145411016381488935155540c0ac3eb2bd7878e88e2a8fa4105565e71dd40eb8fec8c7486c78a6102ef1918bce8d0f5af2bd8dc0839af49e2148727f81ababfb1211c391855487f436e3845d6bb0fec0a42917aa4e470a2330f13c44e90234614842eaf48adc006aeafec48470fb488955151fa3ebd593578706b06ab2f40c31985640038f7b8e6fa0a786fd8284170cf986e1cde67a2ef3970327591a0d03d6bcaf6350d1fdd92357,
0x5ef8e82e3d2810ab63c3ce8fa64694f4880f8fe253d22f0fbd45c55c37ea4705cf062a9b488aaf725547e8facaf563cc2d4353397bc3fef2a875609e3918527de3825c9dba0f115735f196089aa8d4f43d6bef80148b08008e030f1177a8be72ef0ade0b077e8558226872c83c41a022342bdc7d657ab1cbde1ba83fbcaa21b0e96d840047f4eb8cdf1d94fe8506f0caaf725547eb538f55a000bd6091b0d8ce3c6c8c90d7993b231a33d8c750c8a7f646135155520029ccec36178ea9fde450ea8fc242da17b2240a28d732228ae2a343426a2aaa40011a9ccec3612f0e0d60d565e81838f7b9fb1a88285e8cf9858d33c1d1e486eef422ec00a757c942507ad795ec6e475a0c205de32486bcb94f1c1460c0e9da4f11355512aacbcc679241d0aa6199d001fde453081778c8c1e382ca343d6bcaf6371c98103a43973702955c,
0x59112aa2a3f76932bf7c1b2fd3511be1b059d06f0ef79b65b29bca49601d07de3a58417ba7fecee0c0c803c7a353d0f5af635114571534e55997ef45917e8a9a88df0d834ebdc9551fb1a88285e8cfda75757655b0bc079d412b69112f0e0c46fd15357c360b3a9d050aa3f6f78d45eb69fecf1c0621c0e96d45ccf08e273c112de92f0538e0da44b63afeca9a8cfbdea8fd5846511e9a353d0f5af165cdd35bffa6e9aea5740d95f87aa4e446a3d22035754841b22a5df8045416447dc7fa69151ef0f488a9a8cfbdea8fd9b34396ca64baec03a641d74e63ff777ca8d2829bf6f69b489028e0b4360888d06f0caaf725547eb50facaf56397bf467cc23533d83abbd3deda628ea4717ef57954047c1b244b370e32f40167f4282e24715496445e4f43d6bcaf636bf03a8b2297212e17dd35ef18c8b5733fc3,
0xd4e0def1a8671d551fa63f1a8bc4e422f4b5222554547eb57ea84139b0656706f7ca63517aa71df3e1eacea0cf633e6d96bca65100339c023de31d2aad826bf7fba8ef68148984d5faa107567455544a7360cace0c19ec67dee7e8f86881bd77b29d5cabc74171e15b4252d43cf04737ca44d5faa1075674487c4098fde2aaa9cd832b383067b0d4cf61833ef73f7fb3c58b5a8653dba55fb1e0a353d6bd8d0a6f8077c9a5e123ebc18e8a6c6522fedec74d58e08468d4f5af63429be01fa31d134d352a1047e522feca9ed339d3566f89cc7042346a7ad7b1a14df031d134d352a1047918505075c538811f4184557b92aa3f5abc38311bf5f0d82cea76d364657ef822c99ed4cdb2d94de50f392ebb00e83ef022757b4ab62c213d0f5affecbd66bbe7e844aa8a8fdda6c88dfaf85a859bcd8103f37c0631eaec,
0x52f2b5f568c9d889d20de4760985de2554547e995fb643ee32bb30a05ee308c9aaaa84139d949d1832b658e70c0f8f36dcf199d59d7f6b61c68d4f66f0d7b1bc62f2228ae2a69c65fbdab07b34a335e0aea5f826708ecd55bdb61a78c26aaaa10307d59d7f76456cb1ce26db9ad871635af9bc4e69ed1a65274607c75847184df69a7b1ca597a5e19e308e95b036e2b7e045077b0cdf51131948bfbc66355083ab3a442683dec335d496e52e36df826708ecd55bdb61a7b111d7f6b61c5afa34c981f1ddccbd2fde89b9cd5bec2a37fb3a447ed8ab2f4bc322611d7f6b61c5af4f68d32607c7ec43d7732f4bf7a26e7356e308a9aaa897ea84139b0656707ab3abdcfd8319ef6ca7e1a746a0ef97a1366e08ad438c46d5d5d8945e3a81185f0958aaf7aa3f5a92f1188c2ef517c6e308abe17b66e08de5267,
0xfd6abdff5b0e580ab68db3a107f6c19588d64651801f33b296a411642302b5c9e16c068107e85fdd083b7cdc0cb693c2ca1816a44656536cb4d794439c49e181ca444b2c142060cadb0957fdb66d1dee7e9df15d28d38fd03ec761037aef58fc1cdb8ca28d01bb04633e615af371c20231fc70a321385f551b84614d890fac3040ca3fdd081d7086c3ac8e02302079266e94465b64f19ecde1af4e44d12152309fd0fd8f578c2a8214a8ad5be6a2908c22554547eb57ea840c1ce65623591949d38dd8abb0bc7543a819ffa1756b6c062d608b02b50ec4454d5544bf54209cd832b3827e91ac87cce3291a5fb274eaceaf79b65af29b9e5100339c023dee319ef6ab65ed13d9bc35ec6f63669a6bc15ec956997de11f4d899c3a4187835511c613555508183eadec757b46366f139a7b36dceca4e8b085a43dec6977e0433d8886dd36fc026,
0xbd051a9eb5e1ed6829992adcae6f7be8b0657d7b2a0179cfa6c415709fe5d776335520f41e9107b54d4b48204f68d3acb1531b534ba5e93de5e92f5076d571edc778f4d80e92a31e8b6a9e4f445798aae1470a48f496b8eda02a70e8c9254c8f48ac716b814c92952c7a45c19e7420da444aa8a8fdfd4d5fa64b4d5fd80e46bd0fb0d9f0ed34209a47577943a5b02384a051050b5d3a0d4c43be65263e5222aaa6afd2d123f66afd01c8d7a1f61b3e1feccbc3bc62db098ba20510514e8285d8f8994e477944a9a441502b119deda445ebb2d8e807fecca2b115debc251a9eb5e1e853788d06e96ff2915e87df0994d2d15343794047090aef532312977c8ac2561222a5abd0f9a1bca658ca69aaa98339c63312a0b10548ac53b1280bb863bd19c8d044a4f8834ad042449c1252818fdc8f436f84a1ac3997848b839ae84015e1f7b1c46112aa2a,
0x1c19b423e0aee3d1112aa2a3f7f5357e997a3b0b467e83be3c3fa112aa2a3f7f5357e992d35652aec2ae628ea075217a292bbd894c46639041b4de87caf4b34659028b5d39e9cf7a3420c8d1942699a353d6bc3d2be9e0fa4b947f5fedb801b7077a66db128334f0d262797e88b3d54d4b58e410178aa5c92adcb4cbdf1ee92fc23a1a237f29c0febf8c81b90f55c1b7a6457295b54d4b58e410178aa99dfc640dcdbf299137aacdbf299167b2c5e2a3de53346a7ad787a57d3c1f497299a3faff6dcb703a42d88bf04fe21243a77109167b2c547bc9725562192b655b94cd736dd96f47c447e3caf328074436f43b991438988a0a5322cf658bc5475763de43346a7ad787a57d3c1f496c0335191658bcd55455d5b0675763de432d787b4f07d25332e5335cdf47d1165a5c9558b95cd7ba4322bd0fa9d54d4b515dec72080bc4af187576,
0x1f0b3a9c08e9294143b7f1fbd4c831ccfbc255e9eb5f66930a1fead6d80c5ac113d2d422c29b6586af2934c0452bb7930aa897e86d2c0934d45afda0c2bf426afd2586c4aaa581420cb03cfd0f870302a3f6f7f07fb93591966a8600efd9b343e39f41c13a5b33b29994842077a836b19f7b4a34ae19686bc3d6ff41930a6cd0b52103fb3e82d8e92c3679eaba1b0c71a34ae0d787be8a28111135dd54c6c755ad7d57ac696b6d94d0a647d5ac2c54d3954c6c755ad7d57ac696b6d94d0a647d7d112bb3a72f78222abddabf4961b12aa96050832c0f3f43e1c0c0fdfefd1bf7c17069d1a88285eb28867807dea64506f242cce96c63c9b01933e3802993096c74d4961b3cecef07fbaae866d7b442051a5704f72d0d787adfc9b41f1e4c2feef7a1078615dea64639e4874b675c19fe8de8034ac8eef878fa228d44d6810,
0x9ecd11cdf353c8f690edfc46e3f3c614b911545df19e6e5223d2d728fc3de1f26aaee42445ed87fb2b1d47817799ea7ad7b1a2eaf011f8e8a6c36222aaa6a87e5811699ffb60f19856aadd80ae174143bc67a946a3836c7557b4ed772ca31d1d2376261dc3fe04c22721ea7bccdbb6ea7aa06a471dc270e5f6d88bfb87d832b7a2b668590896e70239ba58555a592c28102ca12bd1117bfb685908366b4140ee128d392c9610ba2b1de8a1b08fd18f06b08f4950286845fdc3eb5e6e7a64264725c7e8c7663a31e1c675c0db0708e148483740800ff04b0a1f60cad81cdb2dc1cd33494af5dea640fad7175e512bc776073a2c2feda895543ec1958ab03eae733a5b49a678b73be1a3e2d4106997de8f4cd0b1e0510b84a43619f99c782afa353d6bef81261153512aa87d832b4e6e0f56b63afef039604db2c3526bca70734c,
0xaacbdd38d99d4e8d441434948cf81477b2502eabe8dcf5af634fc15a09576b2935e0b22f2890e0b01559000729155ea5a50fe5274d7b1650f4ac82b312cc6ec7f2e5a4a8e86ea6522c7a46e2ab95e73260e50cb5e26e17c8eabd22a86128237194887c84c33ce3170dbbd91902361155eed5550fb0656eae733a705b17b4141d714e521f58f8bc2f1d90d8d88a1f6aeaceaaa7313155eec1e330ad81c996a07a6856b8147c347c41a65f7a6687070b848564006966e183021329133d77871d9222a9aabb9b1173811cde4c287e6d96e0fa752a640984557bb512aafd43ec195b039607f726d85a38b25b8cb65862ca2613d41415d28f8fc61122aaa6a87e581268b6c3fdb06561371990927f3b37e308a89553543f2c09345a67d87fb60f19856c0cf4b5c0a39df0c9d251bd4142c7e0ccf2f666c5a42d8a122ec767189904c4ca73d
]
private def stream3_6 : List Nat := [
0xeb09afabd6dee1341a3694374db22c5869b9804c2aea14362c5fc2737d87de30fceaae0a1131b469d633115c54d38cbf7a26d56b51a461775d2167465803c9ade6d3002691dc241eaa89a42c7c91575292106f59dc26f0c386a9b14a9e48c22aa66da920a648342c2135d354c145d18ce991033130aba8161308aaf76aaa25fa87f03960719b1d85a3133baf43ea74142617b2c338c296a23331c77089557ea1f96015719b1d85a38303509af7c0f2993ddcec07a723467494af4b5ca604c2b1e3505e4261c667a3226aaa87d83c66156067a5ae4e928dea0a1c1c170cfa45097a44d5550fb078cc2a570ba639de33d4a351c18f881c8ddc3ddf6ee16aaee77089557ea1f96015719b1d85a36a135ef81b4394bd3a57a5aecd1948ac78d41786cf48bf44aa9ab8c266861f96015363b0b470607825eec195b03,
0xc54504557fd8bdfdfb9e49344737cd4541a73293a6a9954861e3751751dc3fe3ec2c0a7beff81dc5af11d9948941d34d38049d325492c5432a90c54f7088faf060529b00489413a64a9258aa655218a8a08bbd36fef1990fc2e770b0e3031b4fb763aa93927b6ea24708d0351d8ff811ddc27063871cb88b8ec45504455177c679bce106beaa2f1c39f6143f81d90f8cb83bca692977a4f02ee73b03ac2fedaaa891543f81d90f8c9832b4b03ab9ce8f874b6707b191a33a6d96da6f2934c3a269290e3e3f7aaf4f5af636ac260b1796107c4fb5584d5545581b5ec195a6d969a64b02f2939b82ceda7ab3a33eccb085a4f8956151b963afed1158822b8a9a72accbf7a16131ad7d1b57c3e54569b3565a699d59d7f78cc77228111ef4d3026d56b51a7ad74d5302d23d2615b9e4c1b090130ab55b57525b8165fc27306f586d7de53b13e9b68129cc,
0x18d4f6c60fb04502b606def50f050dd3444250543293146cad817a37114b72ba850eab5a8d34345fc273d8c893edfc8f41cb2845839629f4ec452244e63f3b8b091840e4fd845085f069422bde1fef42ea467cb53833b24d8bd45f4e90d584d55448abf50fe07c6b21f195ef2c0ab6c2d1c8d19ca0e92977a4f02ef85d80a088915553543f2c060cad56eb4db61fef0332b2c66283180ec45df633e5a926425908a08bfbf1d23605a964249fd889dd0bc0ff61122aaa6a87e580c195aadd69b6c3fde06656555bb00bc2eef3ba5a933a8259e471651f6abe8dcf5af637b13a64a9258aa449318a8a0888faf03871171d889df3efec22a9b4ce2e2f6c3fde331a98181428275d8bc93557b4ede70d357b5f4ec9123f42f950446454d467cd981cce051338b8bdb0ff656b2255f46e7ad7b1bf65de242f245074d024e992a4962a9124c,
0x2c60fb04502b606def50f04d0ba53996e5751a9d56b51a7b15fc7da0d3758756e7d849ed7525b817c1a6aafe15330c56b1a911d5a6296145c3efbdb180da4386b6b0147091cdda2c18b06292dc5fc5f632911799d0fb5756758ccaadc5dd57d1ad7a7b6307d80da989eb10f1a6b922a36af87dabab4c6e9766a19eeb003a30c8804a622b1650d2b5f7098da36af87dababa162622fca225452a19eead52b8a5d19600adeb606002f4226988aafa862cb2c58e607342275acdb5381ee127ac6d1b57e3325b95d44c755ad4695fc47720dfe5cb497a953026224f58daea4b728dc6605f06afe10934cbd138f1e9b44c531139930724a2700694c6448848a1f6aeae858508bf2a2804dfa1d195ad6a0a1150b0a196e5751094a82a4157164942274430f7dc53c26724a943d3b26a95fc3975ad1269a12255a452048ad487df7a69833e0da438c55f38f7c4e6b894447708bc758cc1c6afa35af,
0x2724384e4557d2c2b91179abab3aaace5ad65494150c4e4f5994e9a9ed7af78ac07ebbcb129c8995a861281abab4e5d95e6c209c89f507da7b9c89abab3a6b59525027346a283bd9884b728f18605fc2722a861281abab3aa2e5a6117ac05843bdde5894e4442cb18072287dabab3a2a7825ef55d3a63200a821f72683b4aa8a90e1cd6b6a298c4a67100bcd7221216efbaa3c4cc7a06c8aafa36bf4c4454d4567059d0ff56f04bdf19955969a674e5e727ec2cd5f46b5e9ed8c1f61948da98fd845e3a3ec6d21c62ad6e223a9218532b3c7a5d916447ac7bc69b4c8a8b18c4a8a50b1a9da53909c4475e913981cd089a703edda449c8ae62d22a2c6312a285efd6bdca5678ecd0b1a9ad83981cd089a703edea4540c2f46da9186a447ac43c69b948b189514a16162e60734227b6fda9c02c4562cad81625e844cb111799d0fb5756758ccca6afa35af6353d,
0x1f72686b6dfa2a3b2f4a722847b70e4a9a8ad550fce6e0b3af7adc4d9815afab3a7826066c9793958440b57d1ad7b1a9ecde3394502b6329ef49a0bccc425b8e6b161b22b4c22f66c0a22abdfa7e72626c89416aaa2455fa87f03e35919306569cdc191a7cf47ceaceaacf041f5ef8cc960707794d25293fc7edfed26bcef9364e7161b1f028d03053ef39abfec2c665535acab9b454a8a6312ffa345163011fa9eb2931ead5f81899c60a26f4bd7d465349cb1032a2e01a00af987dabab3aaa4c6a087dc9a2556b5cda645c1514c62620179ae44242ddf75478998f4205137a2e02f479a26520205b0830fafa7413e929ce22e015202bce64c1c9294344cc1863f94a624b07a10288aaf7be5a8ace0b3a1feade09546ca73bc9b2221c6562f910725e3a19055e4303ee4d14cb5b6fd151d97a7791178eb396b595a2a75232010725e87dabab3aae739,
0x1bc88910450a8a6311678ecfb3820d66c00e687467bb604d4d5103b02640f31811ac8b5930c4241390a042105ba344915458c001fc6b22d4eb72643a31cbd644e6d411ed5fd5bacfb3584c5051339d3220c535faea5742fb89d04fa4a738ce226aaa24550fe0765d5bd98f323a2b1ce121584291d916a03209ccee15ce724886b5cdc5451a9eab630498a0ba5391122aaa6afd43f81f18c941b2a3e75674c195a73706469567820faf7c664b0181f1e118301b29cde53ed5dc98cfcb74e5e7755e9ee73949b22edd813a19033a6cb5de676adc272b08e9d214e44a0922aaa6afd43f81f18caca8f9d59d306569cdc191a55981f1e1183076e3ebde5806c99ef65ae6d96e0ef29d38e35c9793dce7293644a0922aaa6afd43f81f18caca8f9d59d306569cdc191a55981f1e118300fa581f69b1b3799b226bc8707d8c804760e4e8c8641bcd5e764,
0x2ed5106b2248a24400d3a4454d4a0fdb61aa25fa87f03e359194b01a391a7ce678f99d06093d832b75a6cf04bdd816f407338fc355bb00bd308bba7ccfbdac8c5379616afa373d6bd8dad02726a02281d3598f7e598e65f839855043503dd1ef86b861445e0e7611904782afa373d636b409c9a808a074fbf55c1dc5af11d9bc89d2046ba21228314154531886c90e5bf0f2e8baae44e455b0b161da6c89211773977957e7a755dc45479bac8a4f17981a71115282f046aaa25fa87f03e3590f8caf760f1985696075739d1f0e9c191a33aac3203656a073893f2ddbc183377b31ff6485610a55b83b22cb79a7338eb32d8ce6affb0a1f6aeaf1984886b5cdbffd96f4bdc506b374d1b824d64588859e7b22bff1598a018a1be950d6450fb5756f63a1902635043ec910d6b9b3897bacab2314c525752ba142cde7d9c103964e427a1320d39c455c45142a42c9,
0x7351a8a0c6a56f17950458a9d0bad3145cef4cdade1341899e5cc287da85dd59d573662f67b396b715be491d21b54182c6e2a08b3d0fb50bbab3ac3a51b8d44502822c3c77b698a35f6088e2b6611d5321d7176aecf60b5e584c2fd43ed554480cb5c1a977a5813589417756745581dea8f939b06561f12323cbca62334bfb01d6cb5c1632d84cd338d7c8e357a7a26bb599609c61355543ec180fa45581de85d47cead6cb59d7f638b1b57df2488982cb042f0984754c875c2c42edc613555122afd43f81cb02f7e35919283f6d860c0d1c9f234f9ccf73647560377a5311fc93c690184d44aabf50fb06552c02b71bedd6c0cc941d860c127d90f9a36739990831439c647234f9ccf9b3c12f7fddbd1020190693d8ec91fc5b417aacc2fc357d1b9eb1b378aee5683cdaf60b22a289c96e43eb356170e2e9d29c89ed,
0x1492ac255056e61831540898c8d44a82b0039a1d19eed812b80a8851a13e1711e61491800c48a8595145a6b99b8d8121203d04ceddc24436e2b878af7bd17e2cf3188ecd0b2ac56fdb71ad85801cd16044e023b561503105db5239b889251e82931d35220953ec2a8a63131a16e9031468959492b527c27f18011ad584d554550fe06b5c1df2f5ceacea73d282c073567b55f46b1a9ee1e2590fb017e172890c62059d9f739ac006440b0aa298c4a1657802c1615a925c92c82b5ec26a87ea96b83d282c0725581df2f5ceacea735228d611774abe8d6353dc3c6732c817e1738c4ab3b3ee735800c89561545318942c0b5801cd0e8cb125702291e62e295ab209f052460055855b0b16503068882edb5a96a91c8481070ad0c000b0bdc04d801d18e6135551543f81994b02696b118c19589191e3d731282eeaceb83bd51f273bca2969573662f146b08cf5f39ce2ad6a831b45ad95,
0x30656246478f5cc4a0bbab3ae0ef547c9cd4b4b198168da2d67628d6119ebe6ad57d1ac6a7b378c3c6732c82e71559e6311d9c26c00e681ce5061d19eed892b80ac81e62e252449805859ebe5eb8747de2ad6b2b8c4a8a55886067c7b57a5cacf1d9dc7092b44a9eea8d1480524ab0b3c747db2b6007340e71d19eed701510a345c47985246006e22a8a63133c747de20179ae44242dd51628f147154bd859ebe4e8fbc5595c6261e2bdef4b959e3b342cab56c309dc4adfb55859e3a3ed95b0039a07394187467bb624ae028d0798b894912615613d721f6aeaceaa8ab030b678a33b3daafa35afc3c4b21f605ca2402c27ae43ed5d59d554e6b5c1a96330ab03be42c7628d61156abe8d6353dc3c6732c817e1738aacf3188ece138d0b0039a2dd2065812b80ac827c2e26894912601615f2f5c87dabab3ac661f78ab5a36d5886067cc3e6212bd17e2cf2a28ecb138495a254f75468a40,
0x2632c46306561f12323c7ae1d5e5141582178f61965ad8f3b5736650444aa9a80cb535fa87f83d252ef4b031282eeacab03bd51f38c26c46306561f12323c7ae1d4e7794c66282738b0f2d19840a2d6c7946b08cf5f2e61a060a7de7357a822cf5f3a5965ae3310fb575674989f75046b5cd654cdc3c0b81ec4307309aaa8aa1fc0cca58134b58941775675c1dea8f939b065624647988c52d2c66282162f146b08cf5f2e6284fb167156b71111b440a5152df7a5d950459e2f1d55ec6e73454c57111d49422aa2a2f1479ebe5eb90fb50bbab3a2474b198b5c161dc1cb9357d1ac6a7b9c8dae6ba45f850d0b26212dc34c55971dc60d1202b70c5964a911cc2a482b212095a93e1092920f313f8c008d77112b5154062cb25208b889d10c3a9e34b4cd20924b52a44b26ac2c625110b1767dce6b001911cc2505aaa8aa1fc0cca58134b588c
]
private def stream3_7 : List Nat := [
0x7cd53659ef8986caed020e0c9f08f7841e33c53ab4386443218d7a7a1e95f7c8934b6826fa5b9aa45f41b7ad5ed3b51809b41b87185efbfe2d794fc48856a540a480985fd9d2152c8814f18406aa2af0da3a104b0041112037eaa8a8fd7f4cafd9a19ffbbdec87cd486f85916ceab76041e3612717a1140064510c87486112037eaa8a8fd7f4cafd9a19ffbbdec87c20b02865bc1dc25812797a0f0b3d3a6c8144308901bf554547ebfa657ecd0ced5e38831bad7d4b6bce841d5c082711044480dfaaa2a3f5fd32bf66867feef7b21f354daf8820ec396068e8412c0104536c362041c193e114321d6541e299101044d554a7b4a04187d830309aaa8a897ea1f960606065a9ae0f494af5dec4a0bbaba3e7184c64a0ddabb5822d65ecb1ec3f426aaa2455fa87f03032d4d707a4a5de96062505dd5dea8f9c6,
0x38c262f40f559d916778e0c826c90e03335ca249e07f7990942024611eafc75b487267a353d6366f15b40f669737185c62a2406aa3f7f4fe995fb34d48633c67feef7b21f09b0199ac9fd591b211029420be248d19d91471f238b6190529267a353d6366f15b40f66973423dec2609841695a63a2550a0d8013f733984e8c675dd4760584dd8a961393d546a39841fb6f8e9db5445045c62a2406aa3f7f4fe995fb34d48633c67feef7b21f4daf8986c408082e0c9e07d08183eaf83c8e63304ce1095223722c9638a0c20ae9029a24b11f83d01309aa841d5d55765586cbe22cf08cb110b10800a4191308a8901aa8fdfd3fa657ecd35218cf19ef7607c7e317a073b22cef1c9b24380cca2423dee308901bf554feb02547e995fb3433ff77bb571a375af019d4b693d029914e308901aa8a8fdfd3fa64c0f8e86bf66867feef7b2,
0x19ffb2abddaaa98187f039604e7d5ad98c67f1a6d2699ca193a595e8d71dced56f3cfd0167363b31d15bb184b63d34399d5aac25b1d153c324468c293b096d170859cd8ecc7456f56143fd5adbfbc062d67ad2c8d6f92fd2240f78a1143fd5ce7818f03831f51f3494af88b5f79020e092208e232117084a911b916473420a8d8e30a1f9cf03434da4cb783d2d7f0c9d10d9645e35d8c287fab3ac0c781c18fa8f9a4a57c4ef3ae1021089978e86112037eaa8a8fd7f6c8c87d7ecd5ee33ff686607e1e45916ceab8406c24e6321c1811151203551fbfa7f4cafd9a6a4319e33ff77bd90fb8db0e58041a105f12468ce9603073683c49e26607238c8495a143563b62c30bcc08b615b059cd4a4cf58d62a5584e9029a1d2508b1d9b5cd08b87309bd138898454480d547efe9fd32bf669a90c678cffddef643e,
0xaafa35afc3c3ec25905ca241ac201c39d2a85a891b2c2d65e87fab3a97215a5c8956590f887c22f25c90e30f8c6b33a30c88d65b2b27634f53d55cd034c772cc23b0830894fe6ab5a96b26c8482b920d3b08ec82d129c48487da2404a01d84e5da692fda9403b08c88e8caf05a22ad249801280b615041f9fe5310d612772ed4e0287105ab098a8ad4b001802ccac9426409445da9c4b4d05b3095c0998f40a115a21541548baae0b30a877321251310c61572770b310226aaa2454c0c3f81cb000dfabdd8db0b467a944773f25949d2285c69b0cf0fc51e96d30ac30f42e34d867fef375acf5a440d9190fa4f672df0f4219ffb35c778d42b87cd69301eb7c20691ef1022fee1f286040b0c2f3c91218ab2323b84e27a8a143e3b9c415ca514e1f8e7a8a17f674b6cdd6b3d2de2c393cca2a04850887817c41f7184480dfa,
0x1030ea3685565e6a40061b1041c61f5c38e2b595ebbc74c0a7d5fb1d07860a067d77a46527e3283433c51ad7b1a1ee5a678ad5ebb95a0afc42a8a9283f5914b243dafd07ea0dc34844a0a86612345a704010791fa17f75489261f4257114241e66f963212d79683820d2f79a4224066aaa2afd3030fcb0183c0e296a6aa1e0f494af5de1f12388cc4a5e52479208170ee82401f3d674b2c75664f083a2f10376aef333d86240173b35aafa35af6353d7d24ab5ecba49c87c34e07aeb0b652177a16a2409c20c5acf7434e35855cd46766bf417d221f0cd0b51207615170317ba1d8550b51222eb2c4b90312b4b912abdd18c68434c2d9f0987c6b0ab9a8eccd7d3e1f496613e3031b308bd0fb52977a696b1282eeaceaa1bd0f891b2c678072abca696332d28b5e240816b4b90ad2e44ab2c87c43e10792e487187c632da6987b0b31022b485a32120b6,
0x1084288a4462a8511c89051842306a8150951c6f8111a2d54a0440eb6c8111c2edfe85b0b291285c0b26228546658050af5b7de853bcbd0b496892923a1ce3c3e5406a105540c3a8da155979a9000fe95ac8cfbd0fb118d449802b28940be8ea090f6f158fecdcbbc3ab21551252875568e6a2a400594c3a4b467c0c00ce3c3efe95a6cd9d083a8da05ebd46a12bc14862bf4f0c172e1c7192d7de970321564833c31a1edfa4e4f56bb95a0857cd35051913d83841cc57a57bd0921248e8738f0fad6af369866733cbcfa76069fde8a45e81641aec719e1af0f6ad9074c22533308147e122156145b8791004fd0a35114f0c172e1c7195172e3a434450a351fdc53c305cb871d80c9720d10d0909d51694271e1f7d3b03bdaeedf374ac203212285050785f5de75c64b2c84480d54a50e4738f0fb6655420
]
private def stream3 : List Nat :=
  (List.flatten [stream3_0, stream3_1, stream3_2, stream3_3, stream3_4, stream3_5, stream3_6, stream3_7]).map (decodeChunk 11 256)
private def exportData3 : List (Nat × Nat × Nat) := [
(575,0xc08014010000,0x2),
(595,0x950084000000000011000000000,0x3),
(1416,0x8206030400000000000000000000,0x2),
(718,0x8294000000000100819400000000,0x1f),
(641,0x1940000080000000814000001800,0x3f),
(693,0x241000000000003004a000000000,0xb8),
(603,0x885009000000300081d400003800,0x11ff),
(1300,0xa80000000000820081c000000000,0x18f),
(1528,0x8021010000000000810000000120,0x1f),
(307,0x8296000000000100811400000000,0xf),
(250,0x180018080000000818000000000,0xf),
(596,0xa390000000000100819400000000,0x41f),
(644,0x4290000042000000009000000000,0x3),
(714,0x682080084008400000084000000,0x3),
(786,0x880080008220002000000000,0x1),
(112,0x682000086000000000000000000,0x4),
(602,0x6a208008000040004b884000000,0x17f),
(151,0x682820000000000000084000000,0xb),
(138,0x200000000000000804012010000,0x27),
(194,0x66a800002400000040a800000000,0xf),
(126,0x83400502410e8602,0x1000),
(156,0x4080008220002082400060,0x43f),
(301,0x2001000000005000400000000000,0x6),
(333,0x104000000000000018411040000,0x4),
(111,0x41000000000060802080400000,0xb3),
(605,0x4280000008000000408000000000,0x7),
(407,0x4018040000000000441800000000,0x1f),
(593,0x4018080008000400441800000000,0xf),
(142,0x1a8808000000420040a800000000,0x84f),
(628,0x1e8800000000460044b800000000,0x403f),
(384,0x3000000000000003804200000000,0x18),
(385,0x1690000004800090002000000000,0x227),
(117,0x1000000000000000000000000000000000000530042,0x0),
(131,0x1000430042,0x20),
(212,0x8648441258430602,0x6410),
(217,0x2a810000000183b2c1d044821900,0x211f5fe),
(223,0x80809018400810000000000,0xb3),
(154,0x80000000008000000000000000000000b810000000082a2c1c044031820,0xc07af7),
(308,0x8100000089002800,0x2),
(339,0x8ac6080008000000804400000000,0x7),
(108,0x80000000008000000000000000000002a8100000001c3b2c1c044831920,0x3843ebed),
(320,0x208000000000008a001a00000000,0xf8),
(125,0x100000000000000000000000000000000000000000000000100000009412840,0x4),
(588,0x100000000000040a060014020,0xb),
(598,0x2000000000200000000000000000000000000000081000000010000000000000000,0x18),
(334,0x4600003002,0x4),
(62,0x8100000022080000,0x16),
(106,0x1008400848280000,0x80),
(171,0x108000008380000,0x20),
(74,0x860240000fc0040a,0xc3),
(152,0x10000000010208020a0000000,0x33),
(187,0x52f000000000600058e00000000,0x134),
(182,0x918e000000000600050a00000000,0x1a0e),
(296,0x908080008080600050800000000,0x7),
(365,0x80008008610041084000000,0xf),
(211,0x20008000800b6f084e294030096,0x6315ff),
(233,0x30000000000000000000000010000,0x2),
(254,0x970000001104842a,0x907),
(321,0x400060000054,0x7),
(249,0x4001000000002080408000000000,0xc),
(381,0x100000000208040c000005040,0xc7),
(398,0x402060202002,0x1),
(306,0x8204400060000058,0x7),
(331,0x834040002c00004a,0x18f),
(401,0x1842110,0x5),
(216,0x810601c0,0x49),
(234,0x800040003600040a,0x9b),
(201,0x4010000000000000000000220090000,0x30),
(167,0x1000000005010c05000000000,0x70),
(245,0x70a000800080000050200000000,0x7),
(225,0x100000000000026420000310c0d08,0x4001),
(265,0x4210000000001222,0xb),
(145,0x1000000000000a602800435040d08,0x18041),
(35,0x4000000000000000000000000000000000400008820000,0x15),
(174,0x82000000003080000200000000,0x2e),
(268,0x202080008000000000200000000,0x7),
(293,0x820000408200804000000000,0x13),
(127,0xf52080000008200844200000000,0x4f),
(214,0x4b46000000008690844600000000,0x1007f),
(295,0x286000008000000000400000000,0x3),
(297,0x4ac6000000008600844400000000,0x200f),
(240,0xc4000000c008600844000000000,0x7),
(137,0x4001000000000000408070800000,0xf),
(36,0x40002c000602,0x30),
(205,0x40000000000000000000000000348002041050000,0x341),
(270,0x8102000041800000,0x28),
(287,0x100000000000000000000000000000000000400000000006,0xc),
(239,0x400060000044,0x3),
(173,0x400038000000,0x9),
(181,0x508400025010c08,0x89),
(109,0x190e080008000460050c00000000,0x3b),
(350,0x1002000000000000004200002040,0x3),
(141,0x602062042004200000000000000,0x10),
(159,0x10000000000000000100010000000000000000,0x0),
(222,0xe220c0008000100050c00000000,0x4f),
(43,0x9000000000005010c00000100,0x71),
(15,0x401000020000c08,0x19),
(54,0x6020b000000010c040e00000000,0x20f),
(115,0x1000000005000c07080402010,0x60f),
(50,0x1000000000000c0a040202080,0xf),
(38,0x100000000a000806010200000,0x63),
(37,0x2420000047802c0e,0x2087),
(7,0x5010602,0x18),
(6,0x401000000000408,0x5),
(8,0x80400810082028,0x82),
(12,0x118000000000828,0x2),
(21,0xc07000000000700440e41800000,0x878),
(41,0x140000000000b000a400000000,0xb8),
(45,0x10c000011840000,0x20),
(46,0x1000000000000000000000000000000000000000000000002420040000010c00,0x84),
(48,0x9228000000002610,0xb8),
(70,0x10000000000000080200000100010200000000,0x2b),
(94,0x48000000000006004e000000000,0x30),
(103,0x602090004000100010200000000,0x3),
(120,0x1000000000000c0a0a0007080,0x3f),
(32,0x1480000b1000000,0x1c),
(124,0x588000291002402,0x1c0),
(176,0x4300400001846210,0x0),
(44,0x830c000033040000,0x50),
(18,0x404042000002e00,0x41),
(25,0x600400041084c1a,0x4),
(168,0x1000000000000807430441010,0x3b),
(47,0x2104a000a,0x0),
(53,0x7000000b70c2c0a,0x3a01),
(60,0x800090000092,0x7),
(110,0x18011800110,0x1),
(55,0x7064002b70a2c1e,0xca80b),
(34,0x88800090000000,0x18),
(118,0x700000234032c0a,0x2a1),
(65,0x742004211042c90,0x1001),
(169,0x416400211046008,0x200),
(68,0x340a080000000000000228000000,0xf),
(149,0x21600000e000000000200000000,0xd),
(64,0x7000000438c2c0a,0x811),
(90,0x100000000000040c060401080,0x1f),
(119,0x8810000084040000000400000000,0x7),
(129,0x8692021000000000000084000000,0x3),
(116,0x78600400000000001d400000082,0x7f),
(153,0x200a000000000000001a200a0000,0x104),
(161,0x8f8c000002040000818400000000,0xf),
(162,0x18408500a04000001d000000000,0x2f),
(172,0x6001000000000000401a200a0000,0x104),
(186,0x80000000000000000200003082,0x2f),
(189,0x2002000000000009402a00000000,0x30),
(192,0x20000000000a200a000000002,0x79),
(202,0x4000000000000400000006004,0x17),
(206,0x8100000000000040a040202080,0xf),
(199,0x4000000000000402000002004,0x13),
(185,0xa89400000000830081d400000000,0x203f),
(121,0x8300000082009810,0x44),
(180,0x686000002000000040400000082,0xf),
(196,0x80000004280008048000000,0x47),
(163,0x28000004680000044000000,0x3),
(179,0x680000002080000048800000000,0xf),
(76,0x120e400000000000000000004006,0xf),
(148,0x9929090008008500810010200000,0xf),
(75,0x4ae5000100008300819400000000,0x1f),
(16,0x4030808,0x1c),
(23,0x606000004010c0a,0x30),
(40,0x190c080008000400050400000000,0x7),
(52,0x10000000602050200000000,0x47),
(33,0x8300040093008910,0x300),
(42,0x1000602050200000000,0x47),
(19,0x601000004010c02,0x38),
(20,0x5004400710c0c0a,0x1),
(31,0x404400060000c04,0x41),
(1,0x87064000370a0c0e,0xc203),
(28,0x4081000008000000408008010000,0x1f),
(57,0x4184018000000000000000004004,0x3),
(61,0x498c000009000000008800004004,0xf),
(69,0xcc0080008008000008084400000,0xf),
(39,0x800000000000e280e690c41086,0x781af),
(71,0xf280f690c40006,0x7c06b),
(83,0x44000000000060802480400000,0x163),
(0,0x601000004010c00,0x1c),
(3,0x9140800031000000,0x4),
(2,0x401400044010c00,0x4c),
(4,0x401400004012c00,0x58),
(5,0x100000000000000000000000000000000000000000010000,0x1),
(9,0x4000000000000000000000002080000,0x7),
(10,0x10000000000000000000001020000,0x7),
(11,0x40000000000000102000000000000,0x7),
(13,0x10000000000000000000000000000000000000000000000408000000000000,0x7),
(14,0x800000000000000000000000000000000000000000000404000000000000,0x7),
(17,0x2000000000000000000000000000000002080000000000000000,0x7),
(22,0x8000000000000000000000000000001020000000000000000,0x7),
(24,0x200000000000000000000000000040400000000000000000000,0x7),
(26,0x1800000000000000000000000000000000000000000000000000000000000000000,0x1),
(27,0xc0000000000000000000000000000000000000000000000000000000000000000,0x1)
]
private def exports3 : List (Nat × (Nat × Nat)) :=
  exportData3.map fun (i, bits, signs) => (i, decodeClause 268 bits signs)

private def stream4_0 : List Nat := [
0x3198e1ddb056949360c1f7969813831db7e85f97dffc2bbfc4c3516c00c9897b4c3e91478eee9176c03051d31f58ffb16c16f71a8ced53976c13aa1dbbf34383075e51511110ffd8eee9169813831db7e85f97dffc2bbfc4dd43516ccac62814770cea3bd75152e906a439e5a71538a84b4c39207f0def118ba81f72ef116c13b77e5f7ff0aeff13750d41c0eadd958d150e7969c0b1db76c8b609dbbfefc4af4b2c177c31588384c273cb4e42f20e028b675a1782acc27eb2779d9ce20e025d8629177025da2ec1770bb412ec1768bb411af01880c0ad78104080502481440a0502c81840c04ebc0e20702f5c370dc51bc122090282641420a0282a41620b0282e41820c024de0d1068141b20e106c141d20f1078166f08084008b7adeb7136f0908480bb71dc7714282779dc4bbc2b21582dde1690b4142e21790b8143021890c4143221990cc143421a90d4143621b90dc,
0x136de59e77d4fd0ba88a5d00ed976c14c39de4f45409cf3998da505898b4c04ff0d7c057fdf84dd435ff856bec5b3dbc4e1eee0c70825b6c70b950608e4f14c75456f2dd926f84eabe19e8b60afcbeffe15dfe26ea1a8b65a51178086290edb6bb67db76472ec6838b609db80809ba869aa8fa4b4c0bbe1c9f3c138de06cedd73ae3ce78a845ba5bb0ef948dd42ef18a413b679c54e3b928a808da6057e5f6ff13750d5a50edb6b4c3841ca83046ec848eabfa7e38748da504a347de49aec82bf2fb7fda609791d5075fe331c3b4c0a2d97e5f7ff0aeff13750d35520e0e1072a0c11c9e91d45d516ecef498eb612ec5d92d3969415f97dbfc4dd434edc1c0eadd9aea2a64e73cb4e4532179e507015f97dffc2bbfc4c344a0e0019334383075e7fb5fc1c057e5f7ff0ac4dd434e0c7e845b0edb6bb65a52d3126fb5d50e58cca0e2d82bf12f23aa0d11,
0x22d9b792ed459e777fdfbf93b6da338083a21f3930b9507d89a2f74b5c04fbde63870fe45fced84d16cdbc9793351679ddffd4d6ae6467a1d7e7576ca085c233d73c8cc5b6136de59dff7e8ce1cf74b8002341c662dbc4dd55cc2cf3bbf6f7738529cc7c38d08cc4268b66de59e777f8d7f30107d228ea51def79ed85ee958c4ee3aa3fc884d16cdbc9793351679ddffd434d6fe5561898ad8686d89d05f76cd861f10748ed839199eb0ddfc8a2771f31974fa1f021345b36f25dad262cf3bbfefdd4f747e86f71145259627be576401d561398e3d3f8ab01677b0c3b2709fbca8bdd05b7f53584d7e251589885ca24cd459e777f8d3f437bba88a27f2e815cc50a57e7fdbf1b107acb885c529189e208ab0109a2d9b792ed693351679ddffd434edcc35f0d0ebf3a99c5a52ed9948ca67f26e3d62f80bf5ff914421f787c3771560dd485dee9fcff22,
0x6188c52ceacb0daa5b1059add631cdb12b6e8ae3b7df84dd48ef9394b7158ff4c30d583cb9625a5b16deedb5f13c073cd2eb5d91af82cec73130ef793a9662b2c6be09d15c6799b7dfe265e633a0a19e62e738a4b2c4f067639896c3d94c44f1ac63ab62bfc27cf6df7e13750d79395d90078ac7fa618aff8f4b3ab2e50d88d56a536daf872db72ddf37187b8306dbc22036625b10fb2a57bc3dc205a945fcdff7e130d7fe15afacee767a1f08bc041f48a3bb63987460c068ece79f69f6ada5829f59f6886fbf2fbce675ff19b551ee813e4eebadd156073c76dc20e5068a627aea49343e04d6eb3ae156027063f41db74473073c0b35bac63c662cee6109c7302bfefc26ea1a8b66de5992f9db549bf9f6c3b3deb70c1a5b6d1dc66fd0dee2291e0dfedf876c1727f0274478f7b44e7e4af257a2e38398c3e7f22cef617ba6262b61a1b630f88cc426,
0xb5e35a29a44d810015a4737220d7c16d84d96d1fec769318eeda7626913602545aa800ad239ad6f5a9ac7a3d1884365ad152af84b0c4787d91e11612957c052a209e7ce0cfdddb1cc27626913602542002b499af5a80496c5850af466a9d817f37fdf84dd435f6edeadcb6d544ec3dd3278083e9147747494a3bef00f9e4deed17e62bf04de1e5314114c3edcbed109afffe7eddbd5b9e65f869fa12dba2fa451f494a3b01f7bcf45f9db3adb3e257f18ffb854f1daf87da6ef6725f864f14c3ca4b6251e3bbf4131db62daf9fed7f13b8e7e44de915f81d92db16778a0bac1f6e4d7c12e2ef049db1cc4eb3d3e036769e056c4d54dbeffbf3dd0434f0477a4a57648ac67bad3104ec4a2e57aef3852ec9d817dbb7ff37fdf84cfd05c55b6be4b69de767c44f057fa5158ff53b17a96c5fcbf4171744db135fafffb5af8adedfd5bdce71491d59679394b7158,
0x19d9f10e48e8c4de22318a5a258a70ad61e51aa918a618efac890198e60f68ba6122fa0a7010df39c5ba2c529b4463b3e22f305fcbf41d15c7ed9e66ded6877eddfe26ea1acf4e7149378b14ced1109ce81c48f8913e13179905062d837b1f72bc948dc7227039cc3e31626b7dbfe6ffbf750d7fe15afae0c7081eecee71c2e496cf64f41c5322b517501db26fb45fcdff7e13757da76db35bb7db6ef049e02198e7a7d39c4ef3b30c68ee514d0d0729850a6a2d68b6fbfefcb8ba3764d224755fc4691c98cc063c5e26f998f8f01c2719096d8beddb1dbf9bfefc26ea1affc2b5f59dcecf5d906f9ca12f23aa0ebf3be44691e596e8c04934533517b5d78361980c78a834f8276084072dfd9ee899b5a8bbb69d89a44d809516aa002b48e6f5b1eeedbb8dda4c10785846b45b61365b47ea53fec769318e34d6b5f35bc8a2760b91d693b13527a39b1ec8854b025,
0x1ada0cd1fb64c4bfe88c819cb05ff85626ea1a2ec59191d31ffb9db6ec51d2d8d4fb447e7d7900f1143457387dc8ddad15f84dd435fcb5a1dfda76db1eee90904e107536fd07b2e3748bb27f22fb76f6b43bfe6ffbf09ba8694e070b16ce9446e0b8a4f010cc5081e472c38dd18d984b3427947566bbed109ba86a2987944b059d21310ab21005fcb5a1dfdaa70387a84cc5ca37fadf20717e1b82e301049f31ced081b0b3b6ff6c6bc9cabd38db30d09982f501c5e97b85308072c7d054272c14d932f8edb00e39e535ce1416637e137556b2df0a3074805ab89566cc0bed6b7f9ea935750e316df7e13750df39c52c382dd1c3072c3d44f108023843b13750d3dd327ef3a33314b56b0f2926a4629863beb2241844eedbf871a1006e037016df7fe7a7389bccedee93e5c58b17dbb7b5a1dfb7fcdff7e13750d3f41717458b5be33a070bccded3b,
0x7fe15898cbf40125e4cd98162605c08cdc28377234d21c87dc10994e03472c6aa6786fbf2fbff857fcdffd4f7442064e1396769c4edd7232dd007b52506e47dcbb3661c2879838df209a44b1cb050bc8ac786a94afdc28213754ba229778ba8366057e5f7ff0aff9bfc4dd476db21005c08d06ee47276df20a7015ff7ec085d924c4a233aafd0802bf2fb7f898e5989817023370a0ddc8d348721cb057e5f7f9bfc4dd43472c49e7c9de7659da7043235d92d488407b1cf2ea97785425d40e582bf0997dbfce593eceed3893ff25991ad4941b95d913bc604c833dff857d4347dc4201e60e3bea17b3faa52f0001ad01ca3ecbec2061760aa48150802ced3b76eef873cbbc5d40e317f2262cc8d7e5f6d39ff857d4350bc8ac41c0f597d44200bf91316646eac162a11c31070cac1f7057e5f7f913751cb33b2ced3846bb200f2e88a1a2a84bbc5d40e582fe6ffbf09ba827,
0x3db9c743f68bf9bfefc26ea5f7ed67739453b5d909118eabf3be447969319814515f97dfb59d9e1bf9dff857fcdfe26ea1a515aa8f74c9c274edd75ba4c77643963a3a8bbc2833f3e9c9f00aacafffdf0d7397788deea174c7464d226b97e0514474beb276dc3136dd92c9a45560affbf12f23a8a657e77098c57e5f7ed6767b9dfcdfe26ea70a3a2ef049f1813ed466409de7741f9395d91f00a2d7ffef873fdde1dbbc45d42fb8e8c9a44d72fc0a28a7c9de78e8fc95a03947d88185d840b31aa9105515558a2893c07d819f002bf2fbf6b3b3dcefe6ff13750d1cb0979118eabf53828f1ddd20bd76dc28236e620d0d5a235380bff0ac4dd43576401ccbf4fac2e45007fdeb4db26a86bf51dd491dc532273960afcbeff37f89ba8694e07dc3967c279c7782a71ee8d98c6264ee1440fc88df692f26fb44ef034622941bb926d9bbb2e1c282,
0xbfc4dd4359e3ee4c7ce5c6738ef030c362e5147586c474942f0fb821aea137f2a287a76db1f736fbfefc5992f9dc9a7d738ec61d41dc026316786fbfefd7644205b693cfa6375d6e87dc128b77edffcdff7e13750d07aaac56c973ee3549b43afceac9738618ae63935a83c367621e8a4cd426ea4b7436f8b7e4451275ce09450f5c29b7ff37fdf84dd434aac944e58b9c5560b4892cb0ea3170a08078bccb0b9fe9b75fa8f1dc4ee3e6314c4dcf28bf05ce083d5176ffe6ffbf09ba868b325ed288406a932ab2835ce2a268a4eaac109baadf8967441b7569882e704e472c545278064453a15560945dbff9bfefc26eacf292cb13c19dcf83d5c5b1ec4973aa0e4d4107d394600c301e8aff1328bb7e79493c19dcfbf9bf0d0e61ee813fdae89cb2830f4db51ff7b8c07a2bf3ebc9033960aff9f6794b6ffe44dd44bb5b26,
0x1a75e60a6747c425649d83abd14c528c6288ac50ca43901e90a621312f168db2e71080213750d7fe15afb89c3dd9d6465b65ce3aa1bfc6264f3189450efdbfe6fc26eacf7da1eedea47dc25f9cb8b16d3fda2137549a2d15b88c06170fb8213750d7fe15afb89c3dc5dceb2db1e70eb5c1e8b3c37a8bfcdfe260f76f3ee7da4beda2d1f68b3d7fff2a28de1ea96de1ddf84dd43539c4de2c533b9f04e88ba20e3a39644e4a29984c89c1f705eddf84dd435ff85789cff1ef64651da59bf9ec533b72772cb49a298ea40f459e1bd45fe6ff13750d7fe1eede59e76f74fb7ed17b77fdfb139feb28ece9bf9eedd993b945303d17f37fdf84dd4a2ede1e9db6c7dc98d558b8f624bd072642028a277824f98aab057fdfbc9c89d8065966274ef0ac50802bfefd76442012b6ce9de118cc620f76c76516efdbff9,
0x37b01ec303057c311cf70bf9bfc4dd59ef77dbb79664be76f74935ca2e193e09d3f058cb8e8954a03c5e97b62229b00618b9a32313c413dc2f767aff517edfb459e1bff9bffa868718944551278083aecdadd2e50770afceaa58862a920540c2053ddee17f37f89ba868b30afb4edb67fe322e1aa32bf8ece8900f59ea3f67b1f93ed1098b30affc2bfe6fdd43421c77f6a58ed933aa091645e39f688438ecb30a7fe68ec8b876ec3a240601e2912eacdfa0d54fb443987ba38314515ff7eeafe545f6c3bfb6630f76f4203397169ce114cedb67487f22fb6ff98d45bf7f21eede8405c527cc6511a14d2d5ac3ca49a298fac7d0a62517dbfb6ffbf7f33187bb7a1019cb8b4e70a4f98ca37787626ea8b41eee90c3a19aad85cae2406298bed5143bfe6ffbf09ba86a63dbd081288a6f741b83a336d31899d7fadf20701dfb77e
]
private def stream4_1 : List Nat := [
0x683ddbeef522cc97cedee8d5268b44f827b863075fc88e1620e4fc3db8f89c7d5e4b8e0e730f81e886ff6c4dd435ff857fe7063840f7fb4541b278c03232675407a2fe6ff137b83d0c6dcaac4c4ea27ec42f87041d2f20c1c3d61ec3a1f70bddfcdfe26ea1acf0de1e8e3154e724f010cef7d66dadb7a94e724d5cc4f06d83d167bdd7fdf84dd41eedea45992f15ccee4c753e25410ec49d3b4521f487aceb07a2cf7bbf9bfc4dd435ff857f68507b61bbc37d1707a23b6784dfcffe15fda156c8bfefc589d128b8587618ac31f2f93bb0c5ff85626ea76eb408bac408703ec20c42f05c81088a58620f6dd9ae0f456c8ffc2bbfce82f24065963e905d0bc5881eb1db60e2fa0e81e8ad919ebfcb3cee7c3e2c5db3a7082c400ce52d8fb45fcdfe26ea1af70636e5562627593c4f7600bc943820e979060e351ec12db6e85aa9114,
0x139c4de40a22ec1da65f68bf96b4711a8946786f8aa3aeb743cc5fe93b37728937bafdd4755292b288613aaa4e6e058145eefe6ffbf09ba86bff6b42bfb4f7c4e6dac8eadd848b5a2f77f37f89bab6f2cc97cec730f746a9f35b70c477a16b3a21ad109ba86bff0adb31f6918070f527645d50e1c9abf2ec1d597da2ffc2b13750d1632e3a70ec99100c4f268705e403d17fe159664be77269f1760b1b23afb45fcdfe26ea1af77b61dfda18db93189e1c11dde41836af7083df7077fc89babed1c79cfd0df58bfb459e0f7dd7e13757dbb7ddea45992f9dc9a2d15b8ada57f0f5f68b3c1efbbdbfe6fc26ea1affc2bfb5c208b9ee1506c184603ed17bbf9bfc3d0c6dd93c4e0e0f45ee0efdbfe6ffbf09ba86b3c3787a38c551277e8676cdb16e8c6a9338412d147687a2cf7b83bf6ff9bfefc26ea,
0x26fe6053cc7a21eff717c0a2130d44effc8ef6c219e60426ea1ae47d1dc5c354e4680ec9b946bf00f45ff85626ea3b7fb63d2de8846d68afc261a257abb21da29021aa523b814570e39c3fe457e13755fffcfba050c6dc989d24f1385e4aca1c1074bc83071aa4c7b02ec743b7c4530b87ac01fb1f70bddfcdff7e13750d6786f815adf6c3b0f471e724ed3b36c5b52c420510983ddbd48973ee07a2f6c4dd435ff85789c588590b8eab79ae0f4502e786ff77f37fdf84dd4341e9d12b20335a38c55127ced9b6a9317609ddbcec9e06b459ebfff98143d3a037bacafc26ea6b76f2cc97cedaa4d3eec47cedd87d0c6030b8d68ab98e886b58622c5b177807a2ffc2b130d1d590064cea8bc83230e089dad16786ff77f37fdf84dd434d68e31288aa24f9dbaecdadd1aa4c770816bf0ee2d096fb76f,
0x10f0cedee8e0cdeddbb4a4c2ee43b5b02076b42a0510d7509bddfcdf9029b79664be77269f2100513c6b170eb7879c81e3707625b093b7481410d7509bddfca0536f2cf3b9f12f266a7ba0e637b5298f1144623903d87410420094b6fbf09ba869c34fc72339808e30131886ba84deefe7ff0ad029ed8767bb8312db6385030289e35bc40a0945c9e441c8ee279440c086ba84deefe5028289e2e1bbc234079cec76cee453ddb7062050435d426f77f2a2a051030939e60b140a09028261aeaf77f2a2966c8fa3b8b86a8c54e46823bdb29ee0c76ee905e01c290302130d757bbf9514b3ffc2bbf40aea8e4527c9dff87984b6dabf10daa91dbdae9073cbb217bfd9b64dc3ac158a03b407fdcd165c34d21699a066435010213f029504882859502825d833309b55420405ff85635d426fe6fd262ec40b5fb8711f2276a7e64e21f42f639e40a21aea,
0x229f00a8c17ba05a728b2bf9c545b444dd434e8c5465dbc7ef6e2d5448ceca2c109bdd02da338d394540a791251657fd434e0c14ddb98ee909dc771541f0867688cef926cb4b719c5460bdd02d3a71516d1130d28b12db610e3b89d0fdc4f28a2c17ba05a74e2a2da226ea1a746205097f7318a776f1fbd1b8dc5aa8919d945827066f6eda7774814c415158bcc622f00e15158ba0505ee13750d7f2814814513c5d50e1d6f0f38d52655646e2bfdb762a7bb91db7066de59c0f61e777502886ba84deefe6fd02ede5992f9dbdd24dbda94c788c4714591683b57f0392ba27605120506ba84deefe7ff0ae05f6cf77062c436c70fc279cc9f9181448141aea137bbf9816bf8c5c3e4727a7e6d9aa8a9c706515205120506ba84deefe5081c8db9d5102c0a2c9cf310e985c188401757fe15dfa4c5d81a137bbf940a2ab205,
0xa539c5963e9311ff54e07a62c461edfee81671b469c26ea1a5162053173d69124f077a7676d79877c8dc57ea7b16a2c148250ba21dd36d79829c6d1a77f717c56f69de8ee3a1f139429bee2ea45f83bc24c38946c58b6f9c6d1a75fb3b7ba0e622a9bda94e70c30e587047771c44db48df48e88d054582f740b38da34ebf0986bff0ad45898b3a5109f058825f26f6ddb55418696db1d904339e7231dcdb0dbc9e276aa57f18e151dc86a466032e2168618bff0ae05516339621edfbad1a709ba98b53fc78dc6e2619862130d7ba05a75a338ffe15a8b19cb10bf2632884bd3e1265544c6edfb7178a7bddd913b3b68ed0be71c8d4817e1523715fa6f0ec5f83162f6e8a930ba83bd79c0b15502ffc2bf740b38d3ba869459ed8767bb8312db6385030a2c17ba05a74e2a2da2261a51625b6c21c76a8c5523551031debb28b04e0cba43b6aa41178070a,
0x36c79426f914452762c4a2c0ecc3dbfdd02ce368d384dd434c5ba313787249ce4765e3d691289c1a83917b64e9bc1077b7ce368d3afc26ea1acedee93e8aa04fbd8394a738b14c451180f0e11798609bdb316230f6ff740b38da34ebf09ba86945898b3312db662c434f0477a403c5e4dd7f18ffa794bd7227de4ee4d54fdd4582815458ce4c4c3dbfdd38da34ebf09ba8699998bb933676bb2691256f9b53fc78dc6e291b33055fc63604f1e039326f1798ebf056c5fdc5f15bda76e3a1e9bafc0ec863b57362dbf17724c671b469d7e10d3c11de968e03c5622f26ebf8c70a9e39a81377b2fc3273ca722cd8ad1a744ee3a1fb8a6e7945f8136281545898987b7fba71b469d7e1375676f7462f7b3b4e72ec8618258708a8c7fb66608c3dbfdd02ce36889ba869459b662c434f0477a4a8c5160b6f9c6d1a75fb3b7ba45537b,
0xe1dc0327328471134e5b8c3187059444bd869bc3241208b3cec9730c7313eb0d37864b2886ba84dee30e05bf7fe15a8b0b3fd11807f461191024f93bff03b34622896db1e626d9370fb62e021b550b1ff6cbf765c34d21699a066435010213f0295048828594a517fe158d7509bdc61c0af745167b61de271839fe3b5160bff0ac6ba84c61df9b30a2c556316b104de7c296db1e73ede464d9392efac231a311477242f1eca3a8b04aacbf09ba86a8a930da51c3c9cecc7dbaec8498b15f9b319dffe158d75098c31cc4f8274de25b6df6c98977d6118d188a0fa178f651d458274426f3d1844234de080736c931ee1e2f13782a77f2618bdc26ea1a8169d68ce261a8b03b4de2df1316740e18b6663a30e4896db477cdc62794e4527896223028a2743f713ca7362cedee9bdb3305b7da34ebf09ba8686f529ce2dd16294de231dc078708bcc3096,
0x138da235d42630e05bf58696db7db267d63a81f4b2f2312836f2751daa91dfefcde152bfb0c5ff857ee29671b446ba84c61c0b7eb0cfb898b3a51072c58845e6531bb7b51b8afd3753d7e069c3b227687d8621aea1340bee30ca5b4671b0efc81425e4463ee7f75fa0913b8ee2a8219d8ef911943263301f7046a076cbd33e29e82417fe15898ca6300c98cc0fb0cb1f705ff8577ecee2a8d6b3a5109f058825f2655458623966763989f3a20db59407244663ddd686ad11b5a2fd61716510d7509bdc61c0b7e294513c5d50e19e72b78d526aff6cef0ec5dc8edacbb7c0f61d914a2ea6cc1761adb2594435d426f718702df8a5dbc97594fb95b8d2c2e00fe8c451272944262976f25e4c35d5ee30e05bf2ca96db74385c322692900e5e88a2ab1651098a5dbc9793350d757b8c32cdee99dc0b7e59555882476e8a930da518b,
0x3ff263cf5222dd98e8fe3b43564dca35f840a27ba3331c198b8a2a7b857ef740a52da338d86d4966b4077d66949a300d42db25a71b446ba84c61993e965e84db75072293e4ed546b43b072c539b445ad14e368ba8391c9e250a3c77fbf378586b4561edfee29671b446ba84c61c0b7e6a0edd199dc550e5882401f49ad80f116a114bd4266a0edd199dc552c3bbeba07bedfee9c6d1816fc64b298616286d99a2b11c303ef1369a520a8c10482b0f6ff714b38da235d42630e05bf3500e7ad225fdd7ed6f7a9e076cecbcc48cef96e672b6d42b467101c97f77ecee2a901ee318a46d6c4d1ad1587b7fb8a59c6d11aea1318702dfa2f327d2ca61836e29a9d10ed9f73bdd240a262cddd90ecd42cedee869c3ee09a8cc63afc137f1e371b8a46d42f714b68c0b7eeaffc2bb0f1387b99259f59f6c9ac317fe15fb8a5,
0x48319da1e572bfc7263b31f09bc1350d6df254cc209bab3b7ba33322a8fd0525ee5d8eced119475fe362af89dc78a84340f4cfc8a65f6828140bd4d59403df308261adb5adb0dd19467d9e4edd71bf475ba558ef8eb8afceaa50be670c1c02e0f01bb0930b87458621a6aca0751ef984815addb44c6dd877dc4a1368ed9cf1050769442092819618a590e0cef29e9b416786f815a84d9401aea3df308d6eda6dd877dc4a0e787641250317d41462d2918ed2389ebf4140a4b09dbaebe5ba57e77c4140a4a89cc88e3bafe275f52282414c79e9063397d5885031dbc745862515ee8ce7064a74546b45d4d59403df308268176f7ecb3a2a3dd1998e887e82963d17b2c5918ee278145d4d59403df308261adb4a581551d473ca2cc6b6858f00a98afce8f5817cce2b40c1c02c7d90780dd84985c3a20511b7ee8168f54c3b72c87067794f814426ea42053f0a5145fee,
0x45f31c83125d0e23674521029a4928ad11aea131871b8afd3726d7e07628d2516575099ab2807b8d187ee7e6d1dbe4a99db3322a8a4bdcbb1d9da2328f118dc55eef086846b19f9028b6f7ecb3e459994fc5243d7b8edf910d7509b28c36aca01ee36edbeeb45ad4da1b6ed9cf0ed7cdf7c8c4a104893a4740c63f11bd407ee15a297cc748890668ed0c4651c6e2f38165f221aea1365186d59403dca5e47d17d462e2fbf7499c6117db83df70ba9ab2807b8986b30902d87b783a2ee53a328a4f0107e83bc33d3ed45aca7bdd06f524edd774662eb749764d1a3f8676acf0d15fcd626b87552afab40bb876d75ab855a238092df2fca2e3284266a1ab0f6f1764a902f56500f7cc220a13991de8e9bcbec078941eb4a5d8a477a50c46edbdabf74463f327c781d3599d14c51065650ac3dbc4c34d49cc8ef17ea0764a902e500f7cc24c6959e
]
private def stream4_2 : List Nat := [
0x96f709ab28026ea1aca4b6da0530d25dbe4a92ee92917999859da320cb7e65086ba84d0298795b64b3565036d5b575496d16b4db10ce78edbd9c20b10c9e299dc8b8c12517b61dcb21620818c9fe1e47d13ca2ea21aea13187b67e44354e6e388a4f93a101ec58c6273c55875aa188d251656d92cd594013750d40bb7c9501d1765de87494af45e3a0c6d41978b7c5bf0d149e051656d92cd5940130d6dab6fba051b87b6edb5a73c73cdb0a9473d0289c20b108a676786e026aca065258696df76d84d02fb72c87063843277ba451679ea062a36e1b840a26aca065258696df76d84cfc96769ca06054a6bec8219142040a27ba5a51c18fc89ab28026ea1acc26543db7849ce1058856f22be1cf7b84d594013750d1ef9461fbb6f7e6d181539892df603f227ad2c9fbd7b65084db78d27323bd1ed192a756500f7,
0x26ea1a27386764b1ef64eddd533b987259338fee90ace09a4a8d363e91f88f452d1571b80a3bacdedf69fe61b5c1fa28ff709a84dd43595ee30e71144f17edc3cccf395bcdbe3715fc77b677829fd8b8317cede50b29ab28026ea1af76df2540746e096db4baa57acf5142514c6df9ee17bb6f8144cd4342ef503b959403dd253a0be6717a5ee3b1b82e2aaccf4faa5cef4760e0170780dd84985c3a06e02f76df02e575356500f7494684c0e9d5e97b8ee277ecdcc8af9db74463d06e026acbc3c24e7ee051653565004dd43436edbee8152db65b575f6d340e105880dc23b8a4a1762633c79c73f5d40c89e2996ef709253abd2f72ee3723b0a89f3d6e5d456c83dd253a816f4bdc7713af95176f3ce0c7082c414f8ae70b9348ef00b4452051562d8bbc12511d5e97b8edc75f29eedb832051356503a86b309ee3dd6d,
0x5ce6413dc2ca6a1a13757bb6f076c8ea0592a6500f7afc6e152a62ced0c6e02f76df02e5350d09ba81db23aafd2592a6786f52974ec77c88d6e9afbaf528bddb7c0b94d43426ea076c8eb2807bd7e92c951c32ce4a144c7ba6350ed9541b80b29ab281d43436d9191d2da963dfdd5f8dc2a54c59d944f7086ba84cd5940ca1b6c8c96d4b2eaed9ee75eeafd25cf54a379d9233be51eb741f3af52893411d97a67c53d7516786f1b8753565006b286d325b52c7bd91d7babf4944ced8e61d1873ca948c03ba293cfa8f75d6e877c3b844a2ef1750a9452ee2f06a945d4d59401aca1b4c96d4b1ef6475eeafd251353f1c3a3c91c5e65102ce8876e8a87d0772167f0d0308c3ebb21d8e31b80ba9ab280359436992da963dec8e84d950cc040af093a41018962762338799ca6ae8efdc088dc0472f4cf976f709e1,
0x499d40ea46c00fb11fa7dee00bcca528a6d476058a297bd76dc188ba9f2984d240a2ced458aa4a20a513333bd76d175881b6ce744df102886ba84cd59477ffe15adecfcc62ff9b5cb13801933aa19149e9f852c4e7b0ec4e01eb817338f70a298c8b2229d24dfcf83ad4213750d3565032bdd02a5b6c370dbc1d974cb494aa59c64399421aea6aca06540a961b809b6db7cbaa5a40ed90bbee30e8a12502f2e72a510dab6990dc05eeca6aca009ba8686e1b783b6502ce3450814594d43426eaca07b86e1b783a65642e9ee61c0ae886b54b68df603ff7c89eb4abf48e2790289fb81f1795fd4a23dcc31b6c8c975815259c451fedc38446e0230e05b46fb01f91a2a1511b274e67dbf7814461c0b45470efb846051166ffc237a203c0a2ca6a13750d7bb6f92a03a2ec0b6464743704b6dba1e754b3d208,
0xbd62d15263108ac96b05d4261a6aca3bfff0ad6f67e6317ffb975515d1852e2726d633940a01930df3948b6250c8afb41a4f93ba352a07019d893ae0c748f2cb7460268eebc1b23b96d820a7e9a8bb5f35bc8a75a4ec2d613d1cd8f52634d14e506fea130d35651dfff856b7b3f318bffdcbaa8ae8c29713936b19ca0500c99d49965ba30134775e0d91dc5527c13b040435f683745d4081c064a5b53f4d45daf9ada763229d693b13527a39b1e3f643f52c71475012961123916886ba84cd59477b3ebeffeb7e270430ae6317f84f3e00bb69d89b012a2d59a45691001d6b9b1eeedbb8ddd261261169611079a68931672faba886ba84cd59477ffe15adecfcc62ff9b62999897c5fee72636270032637c3a23894ac8e4f529d9d7063a47966c057fa38fb29f7bc3dc0a7132b610a513e92336aa54a24be2f1aea1335651dfff856b7b3f318bff13801,
0x1decfadfff85789c00c9a63136b95ff02aebee630ea0252948c3eca0d03d45d149fdc26ac4551d489de5b471f60ba84c34d594b7b3fff9de15cc626d72bffdd89c00c9a055d58c3a80951d4f077a7676dd70e88cb1b7a3ba29dcf8a516763988aa4f9d10e89b681a3a460945fa5962b031d477aedba20db7475149c7502cedee8a601d409a9d50c8bff29f87b089f3b6872d1dba520510d75099ab28eff740bce5c77df7086ba84cd59477b3fee5d7ff0ad6f98c5ff36b931b138019340aa294ae8cd34df181ba2389af10380c5353fbcb1ca97ec7675c65b474ec7d88bb5f35b4ec6453ad27626a4f4734fd83a80948314ad8622db581722051406db8ac906049d8d75099ab299f5bfff3bc2bc4e0064c7675c7da630eda7626a93602545ab348ad22003ad7345914abe12c304ab2a3ec21c1060b583ec121417605ac15260b582c81640a957c65862df,
0x2944ebc89da18ee470944261aea6aca67d6fffcef0af13801933aa32db698c28a21c77ee644f3193d7e48b553fd5527b84cf9deb7ca43c9dbbc057e48ffbee10d75099ab299f5bfff3bc2bc4e0064d3189b58ce5ee30e05b4671cb262ce94427922fc46370b2c4dcecbf031f2c2f70d75099ab299f5bfff3bc2bc4e0064d3189b5c8c381671b458d960947d852a070191b71c453c0919db2c2fd2cbde9b6edba20a510e60257442ca6d84a2f70d75099ab299f5bfff3bc2bc4e0064d3189b5c8c381671b458ca28fb0a5cb68e9dc7752886147680f71c4523cb0a2919675c6585ee1aea13356533eb7ffe7785789c00c9a63136b918702ce36884fbdb5514f3b78f1b8dc523a9448ef7a6dbb68b94a21aea1335651dfff856b7b3f3189b5cb13801935ff02aebeee72e2becf87d99dfb8435d4266aca,
0x1bfbffcdd772e3b6e1011e0d151801a1650e739daf3283f30a08b8dce6143e7676db3972629209438e0ea17fe35d4266aca5bcef67c2bc4e00663126cb25b6d50f38c3cc6d19c7071c8c4a3277e5aa95fed7face25e5eefdc8ca3a9c328435d4266aca67d6fffcef0af13801cb543b64b49a6317fe62bae0e2250bef3bdc20b2341a4f939a2d547e6bfff4911bf753828fce144eeac8eda151df9133e77adea28871dfb991c9e276aa57eaa4ff7dc267cef5be521e4edffb5fc4ebea47dc2cb6d86ba84cd594cfadfff9de15e270032675466292e0c0dca3c7713af99176e52198884c35d4d594cfadfff9de15e270032675465b6d9888252b22129e62d29988bdd96db7fe35d4266aca5bcefc4e3f2a9c8c7314206622130d75356533eb7ffe7785789c00c99d51ee10591294f30128e63dc2afc914fc7fa46,
0x4ba57d5af4ca45de7f876c2c3e0e96c2457fcee32cbf96fd4b7e5612fa817591f725b6ccee0f17a6ee5e122ca9dc0e6b7b7823f75919604331ab47782033c4343dc28066537a591cecbe5dc20dee15ff3b8cb2fe5bf5650e739daeb7e99418da2d93dbd1d5bb191c252d83fb82554e2a115d848b4d1b45b2829ee49277039adf7a3a246d4183a6ee5c5ea143457da1d7f2de73b5f3bd867f99e1c11db4829bb344de14d9886b729cb364732bd8f393402513832591b0f4ea9c577b84a0cee0735bf4d1b45b27b7a3ab761236a05f591a1d7f2de738105af7fba3317900cced73833bf9ee71964b331870476d2033c2722dc96689bc43412d534b6931006f5b2355fda8f12cd803dc124d95ec8e64eb96bcf92bb37bc464225309c2453f99f14fcc452c8a4430f5eab73859439ce76b899d1823bb730de632c2ca4b6d96dc1e2f4ddcb130b28739ced7,
0x20416badede74667752d9191d37f98b0f1de8266ab6674c8c5e43414f5cd8f5760826769ddf3da73a91a0640326215489aa6c9034113787b964476c3d7aad528b2a77039ce76bba333b6f5ff84fbbdb8102dfa65056d52a7b7a3a6fedd848da8187647178bed5a018b9d7a6210677e3bcf7393914c853c83026a9b240e70a3bceebd91ccab64812144b5d9f65e99da8e907893ac9b02520c0b29bcb6bfe77039e13ee5074d39daee8ccefdb8102df32861666ee5c99034233dceafc3eac8a97dcc4e9bf51a4776ecb504660cf18bc53d7377ea91354d92054a28edf4b79500f95a699430b337cee77039ce76bd7828f1434ab6481214acc3b3ecbd33b51d24ea12b751b908f4396a5eec8a990cf8d26154d5226ea47fabb7d2f9952891808c844a212128bdbca3dd340968ec6e0b6edb2c88bdcb4dce3843d5bdc2ca9dc0e6b7dffd5965fcb7c268182e967a6506369310,
0x4f3bd202d2240b292d1dd53b6186df1d3c635ac2241002cd3344d0d63593c36b92c89295766cb17e4657cdb54e546422e0bb2000a4488e08025fd0a6852428c48b2d512bd195298592195158834fb0a59124f851ca54518c77ed9001e77a405a40010c35ac6d72527c12812d766fc96582004737c8d5f55be6326de82000acb17e4a56d5a864eb7cc2006ae40011283b9b1069f614b2249f0a384a0112b7f02b49402ca4b47754ed861b7c74fed91204d9354d9a43cedae4a4f8f95160dc028e14611785692b7e8ee60f3fc5cbd2cea8a82240a7e99985dc4703e516525a3baa64f15ec6d72527c7731c99a4aa5b7e4b2c5ab3a900357f94941aaa4d089022241000e545410004cad860e52985102d5115b35524d9515962f787adf12f814a8afd0418bf658c1ba8dd829823609517764544981060443a0f56aa453b81ce73b5e65094c2861673b9bde8e6067cd879c2bff2a77039e13eef6e73,
0x35c3727768a2d6cabb3658bf24ea51c29869ac9a633e97a533046c9ee688a6051c3d4ad922cd3448f45862380ad886a93a4e4e120086c2944ea2bf25961353d49504a8123d11c0a4e937bc4d44caf9a9ae5927e8d1c32d938ae46544dd8aed17888c9fa26a2ca4b47754cee0739ced7db0c36f8e9e31ad669ad41ed9121b5c949f07492812d534b68ecd962fc8f2c736ac890f528e14c24f43648b1301d4a650e915f92cb03c83d4950f28afc9658b0c15b38d57a226528a8623f079029dc0e739dafedc7644827c40817377dcc84d01e425aa696d1d9b2c5f929a0f2cde5a53d4a3853025479bf2a2f15747618baba12894525ac0afc794e949848b0e9114c2f7888857a2351499fa15b08d6b02650950247a2381a5525148d2889f03c825449b348f94ff08b06e01470a308bc2b579bf441f72f4a8a81e40a9a0f2c1e4640bcb2be6fcb96445e5764a8148d2fd17244c0527f7fd299065444a95be6df93e53fc65907903c8
]
private def stream4_3 : List Nat := [
0x5bb09d7ffb92c64cee9861b50522dfce76bf4ec7bc10e94ee3ba645376e4200566e6d7b23992142681d221354d92039a22ab14100057fe54ee073c27dcbfd6fede83b65bf9d64756ec27258c99dd30c36a0a45bf9ced7e9d8f7823152040b9bbfcecff82c33e41b61cf166724398503080129c3a45a0ed92d84fb7953b81ce73b5d6fbfc7b70638425911df3a819408bafd9672ee7861276c37ab7c55275d3c04111e70b2affc27dbd052db670638407b8ef9d2c85bce97d433a4e8be297da0dcbcf18b3e14dea1ad655268c0439c2cabff09f6f414b6d9c18e101ee3be74b2277039fb97fade738105aeb7e98614f6f5063acf4822dd918dbe17db5056b23c1d3b152020b9bbf54ec2599cc0800a343a6cd3344d0d64f0dae4ae6d2b2242da3b3658bf212a2d528e14c34d43649e98cea5328748a3b93c4ee0739ce040b9bbf3bc52e0b1a5b991e59b3cc83cfe64628d0c,
0x408309f6fdcbfd6fa0a5b6dceb2323a6fd9de76dd9a61849d6a0a47a75cd8f573bef04ad63150e913c6fcf10023b9ff05867cd84b33985032538d2d9a6689a1ac6b27879636b92d2a5b4764951658bf279b6a9ca8c845c177a088614b50325391d93b2a77039ce76bedb4d6a0a47a75756b3db22436b9293e1a525025aa696d1d9796cb17e48e6f916ac8935728e14c34d4362630696945953b81ce73b5fdb8ee91e9c890da89e37c0817377e778a5c1634b7304c83cf26834306b95043727768a2d6caa5aa696d1d9d9ecb17e41d234bf29cba6aafabb260cdf31a5132b26fca8b06e01470a308bc2b64697e844277760ca6a32a27966ce3145e5956545ede54ee073db5bb09dee4b2de64cee9861b5052364dfce76bf4ec7bc139da641c929b7373bd867f2005671988e649024289696d1d96d72527c1341e988047966f3658bf24ad1a5be61cbab9000584fb7953b81cf41db2dfceb23a,
0x676d68aff70067b1dc5a278de36ac416d7f45ffa62c396a99672ec2413727676c621d0773057b9ea863a16f8e9cb902aa53772e2f5b79d634199dd30c3e6076818463a6bdcee2d16d92d9426e1f075fd372ddcb8bf9d2003aa19d67e520c6645c00fd46dc8cc58075fcca8b4d878187cd3280771da06100057fe83ceca6f30f56af4779993b190d2fb61de7ad28b29bcc3d5abd07461005f1de67d63b5e61db8df1c19e916db9f98b0eebfa819fac74cf0b653f000d28b2b9c96db613ed8763db8423b6948741ea92bf6d13d5d8083280cc37b18eb3c6308c641150c7839c21ee3b708383137d85cb2ce2fa062dbceb1a0ccee7b4c309d3e680818c3cf1ae779022fb1e0f85a511cc31d8dcfc459d22db25b284d83f0ebfa6e5bb96e0c70845fb0f3a59b1a818cee9bcd8781866518ee122caa97db76ef31ce15ff94b7cee0739ced7,
0x1a54b6d995f6c3b2e42ff5bb8033d8ee2d13c6f4ddcb8bf9d6333b9ed30c2d6bf98b1090eb4b3a0611a5395ea940078fe3181515f5e38c54f84f387b41dc3cb6699a2686b1ac9e1b5c96952da3b20ad962fc84a89125aaeef34e528e14c34d46449e994a863b851d877ed9121b5c949f04aa5aa696d1d9055e5b2c5f9239be45ab224d5ca38530d350d898c1a5e51477edc7f295cb7b925495129b784054540c8efdb8fe2fbf0a5b293772e2f6311807545e3830ca734c1d97a17ca91830dae4a4f873449707716689b1a82aecd962fc9b69cbaba393552ee4c0c98ee048e00f4bbdb44404772380bb770b4f776da0a87a72eae8e4d564c0c982a2b242383559300783d169fddb7c2c880a94610d00a8ac28dd8bf257688c9fa23e064164c1065943cd91a5951610570db4515bb88093f447041e5349306aa9100f7dedfc55c3b856f47a60ee07702cef61af4bd4375a2076818463a6bd,
0x44ae5c9b64dc2eb69c42d3340cc4c6e4e93f4a7ce51368f112893bca905cb84e8ef2385a93b07b03c4c0649b49855caf922b7d31008ecab46281e394446fd50309c81aa29dc4a4b8b34cd135e812a02760f62f592f8bd805af2d281571a015011c912888dfaa06139035463b4ef2384ec1ec5eb078872c4acac4a2654af922d1603c56f9b016544f2c7ec2aae3402a023919514b9e52b7cd80bca2b565ea02d794446fd5031035465c72bca57c9168b01e2b7cda4c1ca27963f615571a015011c8f28a9f6157612ec5c258210a92ab0a297376e2a5102df36f50f28951ab72dbd05162b017a83945a6c3c2db1d99434a2686ac4e8ee0436e382c1770b29bc5bcc2bf8dae0d8221d7a3be70b41bff2b9cd2a5b6ccafb61de7ae008ee2d13c6f2e43b88741ccc57b280cf8fafd2caa2854cb3975fd4893b3b633163a773057b9e3a8485431d0ae4198595a0dffce,
0x138c5fc8009bb340b7addd50e5c2e14884e8bd8a8cd4e759d67e520c6a0dc00dbb161fc0e918771fea06ebc4455ca9ccee677946f9ca01bbffcd8105efef0388362e01818ca8d01cb98249b64dc26a826c9b348bada7191c85a6680b527633131ba4c30b2749fa2ae57c6fa62011d9568c5245c2459d9387896699a26ca83672760f62f597b8bd879a4b8a502ae3402a023906802cec9d91c2760f62f583c4956456edbe0c292e28b04a8a100f10456f9b0125c0ad596b40b495026ea30ac28aadcb64d945897d85b705ad2b014206ee5514aa57c9143d228a3f615571a015011c92a889dc77acca88c01674a85e5119b2a256fc1c17d79831128b29bc66d06ffe744b3d0b059c15e8604779ec4a2cabff416f19b9cee9c63342170bfd6f5283b40c237e87715e4ee3bccf3d33c13aed0d0ff57d40c1b62a33525d57ccea8c031ff87b0697000ce9da4194813a600a0c6f9ca77ec0881c41b1700c0c,
0x9dc0e739daf7fbafdf8df9e904463119467e84462c11187e85d712bed758ccf1500ae822af4774885eeee866165754e926fe7da8b39e8382ce023e5d860553801c3130f50b2aff3368296db757b61dbbab61898cc5b15221b033d0be3b60c20ea94d87a8536ce84eb7544b72b80b8899c3b855b0c4c3626c00bec98316c83d66622bfccda0ed92d9426e1f075fd372ddcb8bfa8800ea86749c6e67e52141f50b41db25b2b074ddcb8bf9d5be7717a1cfa8eab816ecea16537b41f6c3bcc73d8eebc57d59940c3b7fa08aa55be7716464399d663ae8ef33cc4594ded072ceec25d512dcd715eca0ae01d4a43411799a5076819848b29dbe75e632c2ca9dc0e7d5965fcb7a96c8cab8198e671de822bff2b413344a96db613ed876df83b3d70005ef660c39a107e853772e2fe759d631984668976cd544b6837fe509b87c2707,
0x22a106125856c8944dd4e96c588982986622bffa96b2987d07db6fea5b2d045d594de1b2d30f3b81ce738105aeb7dff16d06a511ec8c94c74cee9941c1e87e75ed924ccce404e4ef3b88ca3b5057a7f9ed115ce919bc419df78234833ce6e692ed0d24c95e81dad6a4d83f825aecfb34ec776623e094044a66c8906e122f2b47c64ef56f46ae99463741144a450e568f898c49810b1a509e07d1d8d308944aba6107f0d28df63f1289ed953b81ce73b5f3b3f83b2eea767b39899b2241b848bcad9208597aa3b11c88c85273113db2a77039ce76be767f07669d9ecaaf96021631b7f4d5f7591449aabd0a6037013752bb4603b84f6ca9dc0e739daf9d9fc3d9764256ea17798c728b44726eb988a9d92fe58395b0c5ea530a20662261dbd3b81ce73b5eff2dddb9857f1b82db17b969be0e662bca16506827283904db3ec75fefa08a6f057b281a410e05bcea2f72d37,
0x143c5b07b5d6f22436b92e62f2d6b78c7a04d21fb536252b6399569d807d2a07f1128a25f7e00856c4352a112886d95069002bab593b81ce738102e6efdaf1d9121b5cc725db69aa320c592f286b22495635f369d91696d27521614c15743649fcab791328f2891608901fc45a291244b4d81b816d235125a56d36035155b96c4a3c44b5e51fc10b1149004a8641256c66c24b1e5123b15722872b6184985431ac17bcd25e51654ee0739ce040b9bbf069001062d75bdfbb26c9176a4f80d5ea041810db6da6575475acb248316689b7686d6448f2cab0b8fe08593f44703360bb2920b76489b819389544dd4aefa57764e11f9e694c15e02df76de42283df1e514764486d725cc483056f9bf2c2e8bc28c1060512d3605b840091218a37024ed920c09ba9d2e62894f373116c31dd5a66e5af606d7318947882dc20018bcaeaf618b24a390bd9227be2ae8690b2c3040017bf4e01e20bbb,
0x1518d3f2a77039ce70205cddf1b6db4caea8eb593bc52e0b1a5bcbd2c6a56f9b224cb20fe08588e0b0e1493954350c095822a74a2a8c69f953b81ce738102e6efd77d292529a9869aa56f9b16a2d0a38524b24218395436294ae74a2a6a61b518d3e46948c4345921ef1b61471208079aa2e948817291509286aa19092825bdfb796352b7cdcb27caf28bdf1e258708a856c434138d45518d3c8815df4af2a1a10b106b7c08a0f7c7945518d3d5c658db27e8ac0e1558862a571568868d2494b242630a3816c5af28b6d95c38da2d069005be277039ce70205cddfd32baa3ad6106287c1ed7896cd3344df56ed164b6b92c8925579435f369d91a96d27521614c15743649fcab7913291289160aec21621b6488d45224a6c16d1351b810b36524a54b1569ca86a2955ba972d76ee47e24002df348585304742bc349eedbd0de484d0e90cbca2ca9dc0e739c0817377f6dc38db4d069002baa3ad6476418,
0x42c4762ae2af2ac9a631bd1f4e525d89011c8ad0e172912321581c2e52247023d2c905d949349e5519149c4c271286cea7c9da50c0ac0488453148a9d8ee5a326b31f031212c725dabf11c0de82162ae450e55260c488c92165eaabeae450e558d49826002946523064891e90042c272babaafbadf10c9825118648ab51f004ac490b0a608ec45e2af440120114055e150956c2b406d8c4891e900412031256ce561324d57cb00d23f8ca6310c48b6d95c3afe5b90616fbd1d69a879c633421715b8d94d16c1e77039ce7020b5eff5a9640f6e0c7082a22b373241911572e7200cf6fb5aca8ddfb7c31519a912f4b6699a26fab7686d725766448f40d3ea303c9aaf2f9b9641fc10b11c161c29272a86a1812b04547944f29460a508cc7945518d3ebb24a3cbe6a2f085961ce550d4ac1aa291a21a2e48f7bca2ca8348023bdb70e418d350f16c1e77039ce76b9121b5c95d9ee7a5ad6997a074a2,
0x98cea64515f9331b37e9105be68dc06912382c905df2a894a4e6522d076d953b81ce738105aeb7dffd4b5161370f83afea61b26e5bd6ee5c5ecef3ba6bd50e74418797248c4e531dbda7f9ed51159b9920c88ab973a4848033d5aca8ddfb7c3c118a9d2d9a6689beadda1e80dabb23cc8934fa8c1ab9641fc10b11c161c29272a86a1812b0454624436ccce404e4ef3b88ed413da2348bc11cdbb44841d994e53a32912dfa0edbaa2d7fe560e9bb9717f3b7a3a1333ba6a1e718cd085c2ff5b96fc38d94d3b81ce73b5d69898eded3fcf6a88acdcc9064464019eb7c3c118a8cd4895891683b6ea8b5ff9583a6ee5c5fce8996f675e5c9270ebf96e418bd1d69a871b29a77039ce7020b5d6b333901393bcee2328ed413fcf688ab973a460cefbc133ce6dda1b5c95e815a9fc12d2da3ba9d8c499b2241b865359c8bcad92193bd5bd1aba6518d62455a8f8229
]
private def stream4_4 : List Nat := [
0xd35a815c51c0817377eb3cc49516e45326a9afd9e826907fcb273110b7329694c70b993db75fbf1be4011621eb38a655b2c6525b491639b56448530d350d927b7913291489fb85c8018298babe5228ec1539dfb0b6d9f942585db81148a4f04481344915ff953b81cd89f72ff5bf529bdbd076d39c082d75bd6a2d998f6720a6413ac8c93bcedbf3a6779d9fe7b544567a61860c88ab9732a231476a0cf3be6a0ae43151cd93c36b9293e3e9ca6cd337d5b2c489069b1a16d06e0249ea42cd94a608f855d1d8450e55934c615c1bd05ac4cc2b000912021b15a0b4cd2274d5ee342509136a8e0bfa5922292eca6852493071bca92207c0880a4e2613a986647090c125768d5c1245ede54ee0739ced792025a5b4b2c48b1cf9b9490b15722872ac9a4c1bd1948acb122def0f5b1223f0ad852857a48a2916c4856ce37954822aebb08264511767a90b0a6088855d5e804914395c350e0930,
0x22f31667a401ce8c36f8bd146f1c9ed8f573c10496d72527c3b3dcd2ba08affca9dc0e7ee537b7b69ced75bd6a2d998f6720a6413ac8c93bcedbf3a9ed9de767f544566ae83698612a2356b2a3cf5720d40e6892dae4a4f8767b9b1a53302df36cdf56479224426c957a1490a608e04244dfcb2258e12089540260ff26c913752c28dd8aed2a109a3e3a92162b02c91c6a122cabfe77039b13ee9c63342170bfd6fd4a6f6f41db4e7020b5d6f5a8b2131dcfe70aa22b373210eb9e76eba6eeff7ee58df1798b33d200e774c30dbe2f451bc727b63d5d6a078231519a824b6b9293e331b34cd137d5a569e12afd36589125925b49d4a61a6a1b24f6f226533116d94cb7e53afdf8de62c1862d200b7c26ee5c5fcede98f7824779dbc715c7a0b26c912996fca5a385cc8ebf7e3798b277039ce76bfb71daa233bdb0c3169005be1e3843a6ee5c5fcede98f7820924f8c95b5,
0x454db26e10388361a60d29268bada70b8060617bbbc2d3340cc4c6e4e94f8d391cca6b52d47b03cc9b25696e056215f28d4223e212f98ce6221368f034889ccfe56d9bd280232a31dc806382b43688d87c8e16a3d81f060124da4c2bef887c672b94888db654601994de2719b96e470b51ec0f830097b4936c9133e26ccf2b874e80da500c600afe5b8f729023322704cc459417b061841074af6d84dc3a7417fc316f2801ed81130affea5a8b652df3b81cf41cc7dbf7299898ed096fcea8a13db0ee64ac75cd8d0336cfa83d06a6d65b41a539200b64547a0896fccc7bd7591d31225bd6a2d9598c76849d5142b1d736340c7d446d1acb694e5b21fa1f6a5658f14175ea3efe41037e622ca0bef4c18af20fb681673af9a5e84896fccf5c75657a5ef311654ee0739ced75beffea5a8b683b6627dbf729b314263b9fce1544399087cedd74dfbf72c6f,
0x2721fc37ce531defd81136c9b840e20d975b4e1700c0cdde1699a0c120d2cc4c6e6a926a9b91c93a56a5a8f829ffa4799364ad2dc0ac42be51a97c4c22d2dda4e3e9127776a4c5ed15fbd236bf484b16813f48a69fc4ad1fac011288488fa4598dff9993b41ea5a8b65653b6705bc368d94ca0946600675d7114a8c0333116664ee1f074e80d93728dcb8bd6d676718bfa99ade666816e600a1ed409b06962385c0f73948352268dda8185fb0229c8fc08064cfcbb9920d8cd460665334c1e86b7948883140c2fc9d94d9a6689beacbe35b97e05a31498050715f80cd28c84606eb9488a2050c43e4d2220c5030bf276472b5bd665256e5be692e294141c57e5e0129440a1887cca456aca2c4be16c9b25699492a2dc1420ac037794889296a84c201b948baaffccc9c26d056a2d94746c067f31db382de61c6d4d834a369402fea631dd705b9801511ee52037ce520191dc231c031defd81106,
0x6b8dd6cb3ebed062e9944a41850edcc50fd026145b28e82f99c30620bf5f31af6dad912d45b2a3b5a787c1f311b26ecfb96018bd7fe775d2dd8d869efe9147795b670587af0dbf62bd7f65016e5ead22e1f074ddcb8bd6d6779d5fd4de62dcc00d2c1a9c9988b41bffa96a2d95999384d98b3ebefd3b6705bcc38da9b06946d2805fd4c63bae2232dcc00a8fc23dca406f9ca40308d41e3bdfb0220d1536c9b83af0388361a60d29268bada70b8060617bbbc2d334034b3131bc8e49d2b52d47b14fd923cc9b25696e056215f28d4be2611696edc54c43b34f849c49a26153e4e67f2b6cde9400d391c1f00f60b5ad48ca8c031c15a1b446c3d9380433e4d5369317b457c5f90c84b16813648a69fc4ad1fac01128974c322bff3327662cfafbd426d056a2d95c3e0e9d01b4a018c518057f5316f9e8f72909edb7234a1191a0d3b62c72eeb88063fb63c,
0x1bc4f1b33f8ef7eebad299cc9cf93b552689b65d7bbcae26e0d38cd042d0d304e4fe283b69ca30220d90381ee2c51bae25cb806062a2f048067c32e8334819541c42b51ec19e19898dc9d09fa7f29b24b99364ad2dc12e45620e3169157aa49948b9f9be748ce902fa80653b48d521afd20e075745221bc4f1b73f37ce913a154062759fa2840f9481859436adae0a5f83be702cd045d4b516cabff41137b61db8033d8ed698e53772e2f5b79d5fd4cc68356e62c30067bcda66f3980c6030e77200b7c3c21e3888ab9e087a0ad6546c54d7619bf2f6b31248c54dae4a4f86f629767b9a544c2caf33789f0da8c31da99cc19dbc703b7842bab59eda22f048a6cd33655b2c5f924481adaa530d350d927a651bc9148b2bccde27c36bae1855d5ac5339809402dc534b69658bf248b14e5b6a90122916198151a618443a0edfae226711c8b41bffa96b2be9ccc4c4e,
0x23917ce4dc9aca085876f55d3200b4bf42392085a015d898c85569165042dea3e23d3152062bb239152f357bd4a1147047a22a0480b4897b34c7db40ccc4583d0e9bcdb1cb3ae2f3b6818698bd17a0d4057aeeca4d0453b81ce73b5d6f61dbce8c9861d52d320479fec8ca1a10e006da4157cde3041a65b61e2650eed0325382614e92ffea16575459684d3a49bf9f03477a0fb61db8028c40adbcea9b6ce0a82de61ebc60058a4b81edf62be5209b865046f255194d2504d3e234e8881851dcdf3a45a8b65682bfa98b7cc76ce0b7987af1801edf62bc6f65077f3dbaee5c95c4aa329a4a3ab350134633e234f56d62ab0d04537ce9387c1f311b26ecfb9717f3baed56622134df3a4037b61de7a06109a74999f3f37f52d45b2b415fd4c5be7a3db6ec587f18006f13c6c06db28314b3f2902750cb4eb8dc6fc030a6fca9d22fe5be7adbb161fd290,
0x4d65042c38f80b9336092165eaabeafcab1b49a6501982450042c272babaafbaf0a88c47e4130489dd359410b0e12e650b9b0c10b2f555f5722831be2a4c12301497229aca085872c262bcaeae878dd7858251185c891e9004470161149d27574806eaa4896f9342cb27f5061c06406904de23915032538240165018216f754d35ef5c3204c368b4ee0735bd872de615ff31bd1d2d224087034826f0662f4191985ae6c5a35a44060872abcb7f535ef5c32277039cd09a2cde1b30f3096ebfe637a3a76e73b5c48140cfb4ed8bc29cbcf4821378c4a388da33f402b118c545d70480203043955eea6bdeb8644ee0739a13459bc3661e612dd7fcc6f4ede833bc52e0b139c082d75bdfb3504940fba0c2559f90828e233f41db78c9a629ac7ae7a5cc229d1f3bbe4c93909b94c45a5f78543e47e852f239d5ef528451c1150f189004802eee9709482b4cb0971f,
0x145088d119b681cf458a3545db8c4fd0698af1a801599459f4e86147cf494a4250e4dc27a4d324ddf5fa15381347c91e8a5a52f29015648025ea0c882fcfd8315e5a445baff359410b0f30b5ef5c321bc59d03002b6f05d795e5a60e8c200bdedbfe413fac081a518de0897ba4441a09101a6b282161fa8cdedb7f52d91985953b81ce738105aeb7f5019af7ae1913410b0ede134586c66a9447b232531d0901fba28494283111b1eb9bbf1ce492094ee1c0d209bc19034ca09ca2d4148c031e09067373dadd9a2b5ed49905b44b65f0f54c95d9a763b8c929c5be9844c672a66123b11e842c324595d406084cd52cd30ed7bd70c81345a77039ce76b88f6464de1b09016fa28506239c9240824a111ae6efb1e51f5e558eefdd56a6a6417b5ec166c306cf2a2f0473692992d3a05b8ecdcf4ec7a01310990ee826dded4c9335492165eaabeafcab1ac9a650198244ee,
0xea0375e558eed7bd70c89a085876f16eedcc2bff83161b0059fa063f668434c13aab6dd8b0fe9b681cf2d2754508c4a388cfd00ca770e0825a41378bfc5ff0bd1068c1d2f7d796f99a72060b682e669926a9b4e826785965f783e41f07ce0c893b985db6b55d13a95a4ad4628800c444b32c8a616ea36e29684c89a8004104b346c26459516c1d3b445db9a08587986313f43786c51b3fadd0d24215aace4f4c94b97de0f93b9e142d3668c167cc4803eddcc425a0363a3c1722a402bf82d1b20fe144dc8c7d760c005b6213305148413b446316ea36e1b79dc85a6cd182cf8bb407dbb90f4ee44db86ea3b74b4a3651e1041dc889e99410b7ab59083e93b4468176e69876b0ea9d4cd5e4896af25cc930821994c48472ac9722908222dd46dc36f2390b68c0bb407d7790f42e45480a364bd2391198b75ff280c10b7babc11b0059f5a4ea818fd939af7ae19134c3cc26846dd8b0fe,
0x10cd30e669661c1ebd9c2670d209bc5ff0cf117d96e5c1a12f7ce06183be422aa5fd3e96209de7adbb161fcde871a714c1bbfc375cdb1653040d802cf9d3f725028e2394a2da3cb9175b9087735a8ec08359f25314890b4d995a5b828c993456231a4488c5cd49e8cfcd65042c3b8afbc1f02bf82de242c21c20b37546423708922459a93d07193cc06f1bc4462e5042dead66987ed72617ac57f051c61042d0124c4c616d1c5141e8e055795212108157038c13752bb58d0684383144a689b5a43f60ec245133f9517d9783a773410b0eded6e4215a8ec3038b393d3352e694101ee5f783e057f05bc4858ab95f1be89fe27bab001181f8f72283d1f9caeeaaba370840b6c4705e22ca292f114069419410b7ab59a61fb597c5eb0b68afd29249982e2a41097a77220b4d997c1722cf5b762c3faa5af15eca02f67bbb438cf117bebf515659a8307ddca1bacc1136c964466ca,
0x7ae19010cd30e669661c1ebd9c2670d209bc5ff0cf117d96e5c1a12f7ce06183be422aa5fd3e96209de7adbb161fcde224b3f4cd3036273180341828ceb3d2945b479778a990d3834e472b51d80f430387ec40613214d2da64af24a3266b0e8f828c0bb05da03e2e07c785366cf989012a5a0126178895c0bbc1700b2a2fb2d2f7ce0613410b786c4e28d6d0dbb161fd11f57af67099c7e98d418c1e29f49db5ef5c32187ddeeb9b61822641e7c8ad0c1af5b908437277ad4760d145ad6727a64b9af72e2e3f7885a6c8e30c920814e24993ca5a2e0a3003f93456231b788ad004f4c16a593c8b25ca085bd5ab1a6987bc482042cfc51888b0014b69128b8279b5a5e2280e0b1289760c9c68e2b51c5166a4f42165a015723a327498b2c69fb3572da14e37547460a2cd49e9359410b0e38cbc4751f23ef2f113752bb3170394a047e05a6c90b2d008e8a9614e13196ff722067ab280cd7bd70c8
]
private def stream4_5 : List Nat := [
0x5aae01819274a7cd99354d4a47c0314de49d95a5b82ab84ec56251204a824a5ba19940fc6419cd262b08948a191e69995a5b8158857ca352f8984455296ed24094893ba4c04b58457ef499c8bf21986454f96a3d867cdb4ef2a8694f87926062ad6e49d92b4b7049b09d5620f80af946db713086c8a65129061461e09712a09bc61880653a365315113bbdd736cc759f92819028fa0c28351912272e29a0dbd448915e2bfd6f95d40608669876bdeb86419819967d7b384ce13bcf5b762c3faa56f45e97beacb7ce05983a832098eeb854652900c782453153e1874c10f149b64dc09d75b4e37785a6680d390e934166a64630d2cc4c6ceb2395a8ec30383e03f62030990a696d325c145a22cf9ddda11f1327120dc8c4010e3c55603e226efbb6ea36f1f155e216087054ab01f116575018219a61daf7ae19066066598707af67099c34826f152ac41f217fc33c3ebf578d1425b0c6bc440cf565019af,
0x378d9d35033f446694cf14e93aa047de4342ec3663036a4475e55ec5466a2b91150e3c516593393991906837fe43a37ce53bf60440e20d8b806060d01cb834cdb26e191cbada704ec85a66818566263672c9d27e9a616501a6819ea086a5bc4d961daf7ae190669661c1ebd9c2670d209bc2779eb6ec587f75e558eede7c44a929833c0d94d468522113a632018eeb867d8df0aa38ed9d09d34c2cb08300d239b64dc06f9ca13aabbada71dfb0237785a668207106c1a59898dae0181991c93a56a3d82d47c14fd923ccad2dc126c56215f28d4be2613194c43b34f84a64dd30b4cd2982281d30a6512902a61461e1f786c8b2ba80c10cd19819a95af7ae1919eb6ec587f30f2ca77ebd9c26710e06904de2f17c4cf14688680375791338c66842e1488cd45feb762a75e558eede2ced34fc2b91178a4ce4eaac4a88ecdb26e0d636eeb69c19037785a66819f34e29a300037ce506966263720f7ec08c8e40e20d83d8,
0x2a35e6860d6ff44ee0986e4eeb4012f230d145ae6899289ac49aa6cd3323988ca4c55d2f18b56a2544e21fb32da52493089c5482004cbd1285953286141f88b8de87db37ab53bcf4767de55d1c1bbdb3eccd711e0a8a5cef29da06a715e826a989de46325134c9ac2500f59edf468b250184f4cd50082541526311964e3f26c226adb245498c4654d0a2050c44c65b4a422619c040c511d96489938d1c57e112264e3471868bac57c3e22cabbdb3eccd77076c23cd62699498c461dfd5b7bf6a6c1514b9de03a59b5fd7bd655c33077faeab3363f534fc60088a4c555527a3329586fa2b8133022de2263e33e24b56e1985d594066bdeb86419b4ded8779ee98466caea0335ef5c322682161c19967d7b384ce34d78e98578ca40eb5d58b62f14bc455c051e0b81178a1c02b1bc459578ce319a10b85feb7ea0304334c3b5ef5c320cc0ccb30e0f5ece13386904de13bcf5b762c3faa5,
0x14dc8e653510a741363b5ad45f955c44c2250a199488efca6f57aacd0d83b795eca0a0c142b2cd27de5ded9f666b88f05452e779468545fe900c88d1161c097ee929ade4a4d8ed6b50669d1eca5b25c7171f724c9a7a1070859f8b33ddb76df025c2162e493dc0644ababf08e8cc8abbb952008fc1ae3938c8e12c556439225622c118dc645ddb7c16088c88196ea37431f47632c0191033554865589dd8e135756657635c48003222be31a97c4c82330c892d2b579b36ac145844c4beae0a104f706d1faa4101911a80d490e5a44deaf58377b67d99ae23c1514b9de559872bd940d09dfb7bf6a526820cd4948eef00cbae819b663a254137aef6cfb335cef5ef494a910e1caf4282c1ab0d623bef3cf82a35aa98a5cef00916569aef6ce799c5c143b380c1ae77f56defd93a6507e3d30a08b8de873b6d9c17de378475b415146911a96b4cef0ea9d4452a8101ea999ea9c4c83cf,
0x4651305281900ab54b4ad5e6cda7420011312f94a0a188940b75945210b24947814e079b7d30898ce56491776dda1a07910bf31f93638b56b722bd60bf0b9a504055fa0e4d28c04646ea2fc115b66a262d5945897e8401681adda6105f82bbdb3ece030b409a24f338b82809677d039e35f6fea34e2c8287bb43a4d034f07a591c6bfaf7de6073b5ad5eb2ad0190cc1df25cd7ebaade4926a9b88ca4c52c0cd24c1066722dbe593bdddc08358d914dbaceecb22ca6f1dfb7bf6664806459686d48946a8e786f52fcc8375c5063cd948b2bab4c04b792aef6cfb335cefdbdfb27578afb06acd0b2804761cea83105452e77929828c4a99e546018b4eef75cdb0c108ee3b320f3ca16860d783d470d886e4eed145af290644a829084d301911df94deaf559a1b076f2bd941418285659a4fbcbbdb3eccd711e0a8a5cef28d1018545fe8b409a240319490acdadfb274460ccd624d,
0x77edefda77ade0722dc1d6bda8526983316d0991dc80bddb7c09384b84cc4f23a045219859577b67d99ae80027a0e8335ee5148669260830cc297c1735696d2941017164994a410662b0040a449deb75a83316ca8707af67099c34826f077ede9bb97179903b56e4d3014b751b918fb8b9ad5a800a32193ec99224ef5bad4191b458a33bf6fca59660fa4fbced5b90a5ba8dc8c7dc5ab68c864d3a3d9c6440ca77add6bdab72a8a2277edefdc9214a000b698ceb202872340f36d692f94a1608dec07eaa014895f5801440a708c81a008c929c5be9844c672a0288c94d749216333a48819aee940e4f9a1ccbeb046f603f550d645ddb76df025c232998b5414a0a946a2160a218c887403200142956462956a2515f71669fc7f523600893ce542911f3e6eb289845219252821614e157c66df0a6aa014891298142881f2649f22aee94016f9baca2908588e829c6336f83f55001444b8,
0x31da04c11e78d73bad73206864371a2977b67d9c061681344067ab6f3be59a0c3f64e88e2c51a766beb75a99ad404198ba4fbcc9876a2dc16783f65390a7592da1320050a459577b67d99aeb393d0740029fb0b69ec893bd6eb5c7dc5ab68c926c0169d1ec8b70462a77add6a77edefde322ceb25b40149e81c8d03cdbde5ad087052858c59120009e99a8e31c5926083359118a9deb677edefda72bccbf9346f60e101f164b682dc48a0b224ef5bad76fa7420012284f41d066aac8e32858894fc45915eb319f3539a0e2bf34a301191bae322a2c12a1572966322caa07cf1ae775ae640d0c86e3452ef6cfb380c2d026893cce2e0a025832363bfab6f7ec9d1628cd7c64c9e0dafebdeb2ae1983bfd75599b1f71735cb567330b2aef6cfb335cefdbdfb4ef5bc0e45b83ad46c51c383d7b384ce1a41378333ef0c81a43b034c2ce5c8524f4a500b33ca290cc2cabbdb3eccd7,
0x26d8d6badf78640ddf4a28d3926812a0b29c1f360e6404de2f72c5b82d36de9594de12a7af67099c4381a41378967a8093646c77bf64e8b146c3e52749ddded9f666b88f11d0620a8a5cef31da0419cf18215199079eff46860d70dc9dda28b5e7214cd624d5372395ac936a020cc5d27de64c3b5d6500174f067eccb48992652904198ac01359113d3352264998f8830719ac8af598cd6115fc7d3917d761748b2aef6cfb335cefeadbdfb4ee6b191cad54d93681f3c6b9dd6b99034321b8d1480c2d026893cce2e0a025833168707af67099c34826f04e92707e0f039229fb29410132065bda91324ca520833158024922ad62d950e0f5ece13386904de1fb4ddcb8bcc81da8b34e8925ba8dc8c7c8592d141100ab48992454e8ad5000894925b7850c80a260f9cb462844d2915ffc6698027eb74ed294c92457ac17e49b2a88dd4c7ead25c1122c8b2bd7b384ce21c0d209bc1b23682a2973bc,
0x20c9ac49aa6dbd323956d6bdae9324c7a71fa1446044b6704182cabbdb3eccd7bb693a4b5599de964ddcb8bc07f6439225397a44dd46de2b3a48b294a640d0c86c691de964ddcb8be178b6db46a2a3f32d44759d0fadd6bdabd220c106084198fb8a4d0ab5e6820c1692d567763bd2d949bb971780f77b67d99afec873a4e5be6b8a9c8e83392da493294820cc04401157e5441827fe19aaa03eac4ce456f4564629f8d4c2008540e55574e4576cabbdb3eccd7bdc0c52de8f341d019adadef349d245762b579b36b096f40b4391776ddb7c0971acc046408c85a3a0dd6195627b225e6cda2c2262841ac8aec77e925b293772e2f01d51bbdb3eccd76ea36f088194ab23a0b34cda5005be6bcd219aaa5e71b55622b31e9244326f48ade8894565591576dbc6ea37c079ca4495a63bfab6f7ec9d94de0244a89dc383d7b384ce1a41378ca65961cd98b0b7359,
0xeed93a0a460099034321b1add6a230f3c6b9dd6b86e34534a178fd9396c03aa2f048d45470185a04d116a23acd811061f6e4f938fb8a4d0ab5e68e48b2aef6cfb335c2191d2c77f069bb9717b3bb64e8297998382a2973bc3004c81a190d8d6fb5dbc1dad6ecfdd13e48e80cd40016d1e68da953e488a92162afca91d1932a4500447072a42055ca9156b6f45646295696d1c5a5253a3f1802122369f25239e48b2b6da477dded9f666b84323a5b834ddcb8be17943f76ddb7c0970f48e82cd4002662f788c96d0a929421611a944d122bb2b28982863d22dbd813ef48efcabbdb3eccd7086474b7069bb9717c2f16db65278246a2a3f330776a1dba9a48e82cd4003925b46d5e68e4887a134cd6c4602cadb750429d052bbdb3eccd791d2c77f069bb9717b3be660e0a8a5cef0c01e78d73bad73206864371a290d8d285e6defd9396d1a8a8e030b409a203ab511dda87,
0x14937cf3971780f0bc67551a1fccb660e0a97652e7792940771d3003f41e08b4c0cc83cf5a046a2b388ce9a1835cd12a386c43727768a2d6230334d624d5372395af6bf8c922cf2e942cabbdb3eccd7086474b1dfd5c1a6ee5c5eceedefded93a0a5e660e0a8a5cef0c013206864360cd358c8e76aa69396c0ead4472688c3cf1ae775ae1b8d14d285e00ea8bc1235151c061681344606ec20cb7a6927dd3a2adfc71f21685225b39f88b2aef6cfb335d2c10f0776d2647ad6498f043bf493772e2f01e8956489a521433f180272a488da5574a26ae430fd5a9e250f9d489d1100ac81ae7e22cadb750429d052bbdb3eccd791d2c77f069bb9717b3be660e0a8a5cef0c013206864360461e78d73bad70dc68a6942f36f7ec9cb601d5178246a2a380c2d026880ead44759d0fadd6bdab92dc99b97330b2aef6cfb335c2191fab6f4b1dfc1a6ee5c5ecef998382a2973bc,
0xb2aef6cfb335d83dbc89d2487acd37d272f9d8bdc91476f65a537084e9225b69b6f3bf2aef6cd2a89087b335c3b60e3bdb25ba9fb274ca0f4c2ccddcd057d5a2b0ca0ace233aa0c7d911b503f41a7055f5cea967b899ac648073866d2533b8504510e727c0f30b3a7859e3585ba7f33e7d562a98bb07bc1f9f82ba38911122a20daf122ca6f1efe6b0497af2d03987a24595a6bbdb3eccd73bfab6f7ec9c950c88edeb6bc41896db70f83a6ee5c5ecef3be66b2db494a87cf46ef6b7c1167e226b3d71baa7a8c5c9429b55a620448a3bbbdb3eccd7dbdbd5e2bec1ab342ca011d8782a3d94b5a67793283d13ac28a7681a1ea7020c16569aef6cfb335cefeadbdfb272551435c6e0be670c1882fd7af29e12c10ed85c71c91d3a1830a8e059a50bc7cd2f4a16569aef6cfb380c1ae77f56defd939284a8960876d23a74383d2
]
private def stream4_6 : List Nat := [
0x21a6de8448ab5b54023d7078025416569aef6ccefeadbdfb2725513b6e244f1bf3c96186df96f8087b335e478ec3b80c2d1672ec4501dcef4a020ff89dc5e9cc064b408d44e675344a8e040e4e933108cc74e24ae6dae4a4f82683be254f27677ae4d626b8a681f6106e053289472459d8763a4cba1fe179de6bb9e4bb3560ab62b1355aec48a1be1e48a9d97e4cb47922cecd39970d844a828ef2aef6cfb335e650c2ccddcd034b93f6b7a55b5e09ae746f38f01b57ae3922323be33196cc8c3922d36de77e55ded9a551210a5bb335fab89f35824bb3ab517b969b90e71c077122d36de77e55ded9a551210a583beccd7ea60e3be266d9d0f58ebbad9ddde2f72d3721ce38b4ae22671c48b4db79df9577b669544843d99ae1db071dedba9fb27713450d71bb06017d46c181729e389169b6f3bf2aef6cd2a89db042960efa9c93d7124bbef16b89,
0x32a6d9d09d77592ece98b3775a8be640e5b4313786c10e69cfb3922d36de77e55ded9a551210f666bf1323c76278dfb64b753f64ed268a1ae3705e84b060c00a78a845d51e922d36de77e55ded9a551210f666bf1323a583bea724976756a2f7de3967a4df4921f49169b6f3bf2aef6cd2a89087b335f8991f6c960efa9c96a74921eb34df49cbe762f7245a6dbcefcabbdb34aa276dd4fd93861e244f1bf3dd99ae96b7e39311cb9ff1f0d470185a04d120216f8086478ec3b9941e9f4c2cacef7e7737fb302740a89533b8504510b31af2300cf9f54c9dc4e70205cddf6a7a9a65b81429768d06a459577b67d99afb4bd36f444a05b4c8b3b0ee6b14f079e7324f8aac3d225da4f701f87a6d22ab4cdb7a75220673bfb7c31d8763a498413937992e7928c046420a3447d44e8384b15590d4895d0ac01b609d05ddb7f15805489b805da2b3c9,
0x9da286b8dd9f9f12a31771229a5a6ad30bab2b4db79df77bf6d9f664e35e030941dd12960876dc489f238df1de79c9d267a0fe66e3162120d4ad732f6fb39a0af6501d5141698c66507e3d30b08b7de5ef0808240c36f8ae45471e05a07520ab0c17510109a23b39dc511e119180658c09ccc209c99cab21cd32942c7fc98af39105b269ce9c8819cabbdb3eccd7c8c677f67b4761dcc209c9bcab33580e7694602321878bac29030e1158908a8a2b2206480832c5695c1e8fccce1221051a22b22c5d152801c8b2aef6cfb335d59aca1011591655ded9f666bf533d066e0d2254b7a32e4c0c8c746ec88efdbdfb21d3772e2f6779d1874adf159d7baecede39cc8b2bab4db79df77b669544843d99afc4c8e278dee4e933d066e67a3bdb2583b7ec9c5992f2ee7630e957b6f87b7d9cd0688decaf6501d4635c8ea6a31a44a96f465c981918e8da9104296,
0x17ad411e0332a2d145ada7fc66b145c9354de5d6815af6a2ccd10cc22771d3d1922ea4a6aca035ded9f666bc8e36e7cefd33f64e8b7069bb9717b3ae4d7a0e8c200be8a14189bd3601d947764ee23974cea8c0328cb2c34c34f2e8ed6b580c2d026893cce2e0a02581303f12d611854f0c01320f3da1835c3727768a2d764906d4993248122bb2772e99f9fea3bdfb276481a9a2225a56af35440b64d93638a4fcb911492bc1ea3522bb2772e99c3bcb6ad9364ad1130ae028649689427e4d9722292a903d45e6578d4883b4ec46177b67d9c060d7bb4b9a75a04d125d133f3fd477bf7328c8c30b337aa44d624d536c9b24577b67d99af23b59a86d37a6c03be7cef7ecaf6505142831a49eb4b1d20cd30b2ca473b286a789c8724537a8d29da3502b2ca9c6922ca035ded9f666bc8e94d5163bfab834ddcb8bd9d6b0da6f4d85d83be7dfb2769987db27434ab3,
0x140946572cb229130618415e83a0122e7e6faa5ed6588681e830ae1b27e3f112569b9f9bfab280cd477ddf167edb3ecc9c6b99a3bfc76c04876b14e25edf6ea6293d6926e1bde77a1cee2f31cd10e5cb86f4dda799c4f38e5420afa4a3282a39039985ae371f93a9119b2ba92a6fd3019aa2dcf9defd93bf1db0121df13f67b2c523bbbdb3eccd77de56e0614dc39a0a32be5cca069e07b50393ced194a2891182f0952291102fa88c392221d3809be9397cec5fc48a3bbbdb3eccd73bf87c1c6c9bb9717b3bceb5b4a877b2702b3bb6b8dc7c4a8c5c048a3bbbdb3e7cef7eda9bc7bb0f5e1b3d8af6505142831a49eb4a3786facb229285ace5cfc459406bbdb3ece0306ba573fd477bf64e6a8b69a6f4d848fc1877761b26ee5c5eceb5b8932409db274287d2a3291802641e7b4306b86c43727770e302230a2840f41888ca3,
0xdee7e6f7ee8a125081e998a6f1aa5ecd312682acee6194c5923628e23a0c4b88399da7a465d100cad48134a0738eab34083377cf32a5154c6cfb3e2e641e794301882834306baf190168025c37277ed6688d145ada90a649bc4537f3ede94c01217cdb1ac5add6640ddcaf26c329177a841ce1c8a6fc7681a0a1822415645cfcdf810475ad648ba92b4c6608729bcd7bd70c8e7c090be8a103cdf4cc5325061e9d7de28128c40a82d65b31eae5ecd3126834a00e4ee939dcc3408337fcaf4ce23b4f54cbbe7992e899079fd9f17dab4306b80c41421b93bad004b68a2d7344bc6b5b24836a429926f117525698cc10e5379af7ae191cf81217d142079be998a5f78a0d3a40d18d292505b28115da4dff18f61e4d0698985a7bbfb380c2d026893cce2e0a025e772e8ed5ac4ed0354c5ed1d99464618599bd5224dbc6f116535ef5c32021f6c3ba273da2e7994c8a6ffc69d,
0x18f2949264175c2a300c48de09462058a8cd4f84d3126834a3c5083cec9df5d572e81ec0523e00e46d8ecdb26e05add6d38dde1699a0a220d2d4b3131baf2b326a9b2b0a7d2992441ddceacd72ac88efea6f4c717f2de6febe3d820f3f294545e08d7bd70c8cf43b80651a4d0698cee5d03e01ec1563bfc2f14aae199f593883204d2938c66842e19a95bb1525a80485e8ecdb26e05add6d38dde1699a0a220d2cc4c6da9af3af2ad5664d5365614fa521c883be7e9f173e0a24e14fcb0159115e4d86522ef50839da911dfd4de98e2fe5bcde20f3f29896a18f29475c2a2f040ed8780651a4d19dcba07b1f090738c66842e19a95bb1519f1dc13b0eca02bc4ec1be7288ebaf3bf6044db26e05ac0e20d975b4e1700c0cdde1699a0a220d32a866263756b0b27496213e1489bdcfcdf83d1a1a7926a8d30b2ccefe199e4914df4ea8107704ed186cb2c75e2ba49165198210242fea6bdeb8642569987,
0x8ed290a68a1ae3705ec1853c1c705c9bb9717b3bd08c3519384278df77b67d99af23f3f37d51eb9d5762f2050ce5c5113734410ef64a459577b67d99aee612a48f1d89e37b83c3f3f24bf64e9be7a0ce0860566fbc2f3dbedd08c36fc545cd057b282078c6b9151c78202014d480d10148b28af6504df3d06704301c17373efa7679d8a251829179ac16762f72d3738e7071d89504e6ca6f01344d82178b72491254df94669e83382180e0b9b9fea9a5a03166a9cba479df77e764ed25270c12ed9d4a1edf6987cd1d9a21bdd4f4230979cd16fc544af65d9412e38234f010570952a3bc4495cff565698cdd7842de61c090bef13bd9f98e2ff1ec2dc4196a49214d549a25b0d3d63d89bf0cc2e7e6fa747704ed186d26896c27e1d78d3a221488efea6bdeb8644dede98e2fe5be7a1df5f1ec1065a9cfca62718cd085c56ecf812179563bc33187,
0x14d961650b98733251b8e99510ac65215f5e8ec1d99a4b5f92311ad86c4be0436f130f796cb0b292a57371d96b4dd63a035238bc3aa2b85c2ca4a374e9275075b9c092050b5833379fd1b6447874cc3b330b292a7506e9d21d5e3b9c0a16b0063325b6c2e330b738142d6204892d63ed87760060ca7bbd7f62856f78882f99c30620bf5c3715d0b370a751b9c0a16b13a4bf3fc1435fc41a1cb8bc5c48e99516ec8560d99486442bf48bd0dfa99fd874c8c45c27de6bab6170b296aadd6033867ac90e5da8a4e4e125654ea3738142d620493a40242f3a65442b194857d793bb62019870724b5fb87118d8cc23b2d5bb00c2caea4a9bf9f334f419c10c0bc49c77819af085eb61e190684cf6614a1199cc95cfcdfd5944e086996f0136085e2dc27092b9fea7ec9d78cdf94669e83382180e0b980d77b67d99af24895247,
0xade520c50c74d8136ce7eeb37e42d1980a8896c36685d79d611999f3bd6fca4a371d96b4d96033aa0d80c50add7fc3c03c3adb2c267cef5bcdcbe88302f9275836afe5bd6f2906283235c052264ed54cb0b2928dd24b2a2158ca42bcccd784334ce87ae576f5798786443313b0733c125afdfbb6273f118b96c365470218b8a44198594946e924cd966f09efe8eb0df44d426611d40fcfc922ac5112c623a24430d4262ca84594dedb70e1d89e37a53fa0dcb5a63a172228daa121b99db431cc1320eb08cd94946ecb25b6dd6a266fe7daa51903d1424a1500a2632a1fe0bf80ee1580e83426c1948e5bd8af8bdcd0cef439611b8e85c8dadf2310c61b90383a277ea88de93b432b14466411198b16d448b2928dcb5a6eb1d0ba313a21ed0d154527eb0b3c37f7ff9baefdc1708cd94946e95c5d96e7daa8a1250a800d951a261d3289,
0xe84611be3c118e78bd3a4aae752849bc1a1fb0bf84a449594669e83371fcc588483171b7705cc6e3bd9fcb2fe8895f60b291bdc3aef0ac087db9ed95129045e4789e0b8be49d62da40fe9913682a22375fe2ff90687ec2fe111116f5ba8e18a196165251b8ccb79dea8bfa1bdb64b043c3e5bdb0ef0f9482c517f4465d5ba86c50ec4d806fce7ccc2331deb7e5251b95165442b194857a52d784334ce87ad87af43221989d8399e15fa4b6c45021b4223230d87bf0551165251995167cef5bf2c94ce939f6a98e64236532ff4493a6002deb7aa1bd8a0b7869dd793458f129165b2928dc665459510ac65215e77adeb0ed92c94e1f7fcc1d29133e77afe5bd6f2906284b517d0c491b763a914c9488dcca88563290af67cef5bd8795ebcb0b7e9dd7e92a81029f2645c3b620da235844cf9deb78db99afec896f2900a44cf9deb79bbac5d85fcb7,
0x1cb8bcccca88563290af3202d821db25222bf96f5bb1409db9cea161b36980dc8eb927c9d8f6fdde984c152778a5d98544a4f4bf222407ed61125652de77999fd0dedb25b874a7db0edcb58a38022fc465cc634ccc267cef5bd2b28ccd784334ce87ae57864723e8ee2b0f58bb0bf96f5ba8f18a066130e77ade6e65442b194857d793b075b12bf497c768ea006d050229f30f3e467062c2267cef5bf28dc94664b252e5c5eb0f58bb11805fd8c5bd6ec5035c3f03d13308cc96ca4a5cb8bf6ccf9deb79b99510ac65215e88afe5bd6ec50276e73a8e7561aae7f4c4eca316114092050b58b76138a71b5124e11dfceb19f813d8531dac2267cef5bd2b2a57e47d133758bb0bf96f29096a63aea00b198495952bf226e65401a158b0b29274857e675e8eccc2ca4a37199cce0aa324b2a2158ca42bd2972e2f320799fd0de13cb1ac421
]
private def stream4_7 : List Nat := [
0x54443612050339f7d427d1ad3b89ced7144f29220cee62963c9640a22dc4f178474f3149640a22c75c395b7ddf5049d24ea373b00449204983cee1334deece5dd122f844436b35fa751b9c0913382a076a5aa42778d8c625d83be29acc21b3ea1fb4fa35b9fa06090277139daf66910677314b1e4b22cc23ca62e231718598495946e3313a2fb33fa1bcc7ed821e1c3b58a4deb0ff703fa3b7c4edfc77d3a6628998496ca2745e6e63d95058c2b1948579903a1184f0944ae90d15a82428508ba061f9dd5845944e8bccc6e4ab34afc8fa3fddf6b0e57d7d98565a52e5938495956695fd1e44dcca80342b18765215f5e4ee3b075b12bf496a00e1ac2233651b9292c94b9717d9bfbf452789cd187034826f06403a835acc24b65252e5c5e10ed8cc6e4a65442b19485799016d66dbeef6cfb335e030b3c276e73a892868676c846cc2ca3725929,
0xebc8cd0adabc6404ec2bf4e1c0a150336f14448046111a114a3363ae1cafe40c36a246a751b9c091330ede29b8b629181844633257f236b840d44e5422c3e438e7d43f799a7d1adb7f3f40c1203da771669644fb39a8330dae34a8091048201128c685950881217f5a07dbf9fa06439afebe699d0f5b0f0c86fc5112011a2c4e8988c24a3363ae1ca8f60f6019867707cc9ced71445950881217c0f40ce7f6feb2519b1d70ff390ad30e2406fc519d46e70244ce0a8a5cef0bb0d2afeea02dfd17062470e3c5a3870b2a110242f81fac664afe7215a12030f40ce7f6fc75c2fa8ccd3e828cb21ad1dbda770a0cc35e3ac0d3c70fc0e30046dd16414449466c75c395b64b043fc8d96a11b32a350481efd3a4255a8d77078bd3772e1112519b6c96087f91b422b58eb872b9f146751b9c0913382a076a5e0f3bc4deece5dd122f,
0x1f21ca259f0d9808db7e95fafbc045c841595690f6d6a7497e4a9e833719c10c4cc839ac7965c384117065fa2402309f50cedc3179380c24aca33638296f58a076066f70fb60a12519b1c14b7ac503b3bf2869af6743d70c8034df22cd5f83d599e21380610d35f94ce87ae1909466c75c214b79b400d34c3f5eb140ec8cb61b75823f477131de29588184064a33638296f58a076cf9df70e57f29f4c846cb53a8b3c5a30bb1b9cb526d90247505d7e8eeea0048d8c78a9b1e29d88d0928cd8e0a5bd6281db3e77dc395b64b04383ff29f44dc6d3a8b3c3965d8dce5a917afea68124600b775260d1520c6f85f800612519b1d70e5053784fdb258211bf87fe43b5a58a26737c1717c93ac7eea1dbc481ee3182982849466c765422066bd9d01537c0b459ab3c004747850b2a11034d30e0485e9466b85af6743f7cfededfbd70c8,
0x6704303cd60b3b17b969be0e83fb71d89533da2e7980611b89c6408bd284e5954eb473204e8bdf5877e59115fc2859494153d07059b8ce08604313320066bdc84fe1c6ff6f819d40d1b40fd236dea387007c2c6d4dc84278dfc8dc2f08cedcc0a4cf3e6b1ae771a16525053833d066e33821810c4cc8397033a80335e278dedea8787f6dccfdb8c36fe7e818a38f84f2879c9102d676240b1e4b208c2e1fdb0335fb9e192049028bbe4788828e0f999dba50f90a6f84f39c08b29282a7a0cdc67043021899900335ee6b05c8efe06e1cb222bfb90b29282a7a0cdc67043021899900335ee6707cce5c0ee73a83bec174dd40ea83684772201b2d73e24041fe9d87db706702267c0cd7c0920511107503aa0f99e88db3b65d8dc0d98381133a1eb8644331d3cc6018415e64aca9e833719c10c4cc84301c17301afd3a8dce0490288883a81d507ccf446cb59db2f690,
0x24a0a72cabf4e92751d42e5a81b89cbaa63289d45f78c6203c07a5c089cb2a9d689b89d17a51dfc091a6f896eae5784e723b8a953c7372477edb1a7b4a170294cf9df94e54e2745f38da2a1d5a69115042ff128adcd792cc23092b29ca9c4e8be71b44db0a9d44eb16a0be482e41817d0066856cea09be25babaf4af09cdc7bc7d407702267cef5bf2b1db464a43db030b29ca9c4e8bcdd68857f6957df2293caeb0a50b29ca9c6eb449d17ff6ca88563290af9c6fd3a89d62d417c905c8302fa12a6f896eaebd2bc27371ef1f501c942ca72a71bad12745ffdb2a2158ca42be7150cc80765b1d11429b88e293a509cb2a7a0e6706c1f333719c10c086205251decf81baaf2931c5fcb7cf5c010c863102f5f3ad785099c9964457f0309cd60f9b2a7a0cdc670430218814e0a575018219a026bcc385e0e16e250a7a0cdc,
0xc721cc002eeb9718ab65a7a764d154861593923b814a945d1230d476c0cde65794cf2db40aff4e42dd811476b66b393a28e7842b286d5fd412de5a14bbc13ed48d536a0bb6c2a40433024e9d3366044e48eb2233a328f0294143537995e533cb6a7128185fdb92671a139650da9b05fd410ecb7c1e5a1761a1393a3c0a5056533b17b969b990da465fe3b2dea99687d88c29bccb7d3216545ee5a6ee528a5050da9b05fc3b2df071ee5a076db483fa21dd700498024d1ae0be28d814ed51184e48e787810acaccdf511db596d6577b67d99d60ec86bcba519683c11c61f6d446fefff375dcc9563b29e2d41642e05f50b66b6671db9239e10aca94d7f504b7b2becf2917b969ba0e7c0ab362ae88ec851db9239e1e042b2a519683a2e30fb52ef041bea9d47bffceedb0da81d773260b148136a06c8e9b2,
0x14b1029e5a06537d322280a7bae14c64261ce11ec090bf3dbb19e307fd3ea419343ec1d71155c0a76a8c84e48e78781ca32dbeef6cd48ed8b61b0baa42ca32bbdb3eccd7dbec9c91cf0f0214e8cb41e0948d02d65b3031dfdaa94deedb0b9623c5fb6e76d40a4a7892255b89521307c1dd98116533a2ec5eb4e5a6fc190ff6a04564e48e787814a0aca604c96c76c5fd412df2343476469bd09bca1d4f718d039e32164676c5fcb72326ee5c5ea14a0653901da054c600230b073e0076ae58a1184e4f0a396c76c5fcb74a0a434df4c8625489b0947763924d90c2727851cb63b62829415949b00ef07c26ecb4d3946b8a1849594fac8bdcb4dcca3b41ea9ab7d9ec63f52642ca7d645ee5a6fc0a539218ca990b8fb663e0e76321653eb22f72d37e052829c86d4d82fe1d96f838f676db483fa,
0x32b2dbeef6cced8d0ad86c6605211965290420485f34c3b9239e1e06c8b79857f4f61db1a15b0daff883998263a447eac846594a41081217f02d7bd70c89a61dc91cf0a52c414783dd92d94128c481ae5c6430a4069c1d468c1ec8463eb9f68a402bd77652590b2948219a61dc91dc0a5054a265b7dded9f666bcb404793441534a294ba76778642729472948210242fe05af7ae19134c3a39e14a0a326b2dac8b7f6ddb9857fa1f314f8455031ed8a2142e5c321192d9ad95c0a935ef5c321ca51746c8210242f9a61d1cf0a5052c425a0f041ed41386911205a83073aa344df642cae0549af7ae190e528ba3641081217cd30e9414645bfb6edcc2bfbea2a6d7b66f686281a0bae0a1321662bd9a61a1fd17a1f428351b3d14219dc60eb8dfdfd909c9d19472948210242fe05af7ae191348e4a,
0x1e73403d593a81d49320f3da1035b4327786e3261a30faa7d760c9c68e2a80f4205ded132be84a414d65b01ac84a4cf9de94e53a45d7ab29d149e7da8bafdf8de6f8c0c413d082b2b81529be259abeac0984e05efabeffbd700f65b7ddfa47a6ce5307bcde6941062909f594a537c6af81bed2c0485ffdeb8077289475709c8b0592828cac8b7f6ddb674a22315fef3140c0ce61aa74627720a854a5efb3bc63d3c9642ca529be357578370d44b45b814a0a729461b47596df77b67d99af2d011e0a8a5cef0c300ec54d49a1877d0b29492c0485f37c6afab84e45b814a0a322dfdb76d7fbcc4c2e8c82a2973bc9b79d15d79a50abedec8467c33c476642e05282b2948dc4e8bccafbfef5ca19db4c74417462a42e052829cb2a517445d3e9bdd785077e37b8c06b63a79e3b9800abebcc84e594f0a3948210242f,
0x3870efdb085ca751b9c092475feb796628e0c9fd07a744f42c77519099f3bd49cb289cfe88bc7135e1e84e5941494a4b79decf9e8c9f5fa475e539fd34c717f2de5a0068bc8172dc009b87643e0f268db5553aa42727d3a2a477fe91c7a67d2af2931c5fcb7a5e5a015a6e7cc96fca0343223bfb3d754b0ed7ddb6d82ce758c06119e28d0061393e9d1944c8f4a4cf9deb7e51b89d6493cfa2f5ff514edd72deb7efe52067c9ee598379b518ca409682baec710cf6401fa1191e9499f3bd6f4a0a72ca7d3c28ebca1af39fd34c70818bd7f72cb74de520e0021e5a81d98f83ae3b669e9d934553e84647a5267cef72ca2745f64bfd6f2cc35e0fb1287d089d17a2276b436423d2933e77ade159537c4b357d581309c0bcc8b7f6d7f00cdad0b1abc6948ecc84a4cf9de94e5953a49d4752eab50dce050b58,
0x3491d7abbdb33b63fe1d1521396953828f594a4dedb70e1dfb6278de10a5af528e7a6f70045103cede84e5a48ea7652909e37b78213d0554320cdb70feda5ab597a8bdcb4dd2a6fa6467a3b8c548084de8594a4de4b5ea2f72d373d3909e3785483021a86b59a48edb70e1dfb6a38cf55d1d9f012847a72ca5213c6f0a90637821a86b59a48ea76db874b73aa08677a14a9bef59e3605722f4272d24753b29484f1bdbc109e82aa19066db870efdb4b38014719ec52ba3bb7c54e942ca5213c6f6f0427a0aa85ca419b6e1d2c6e273fa22f74571e77fbad600fa518d50b9bfdc727d21394ea02baa9c1427252ca6f043b6e1fdbc325dfb9c092475feb796640a0f41d9b89cfe85ac45ec79ef028594a4dedb70e1dfb610a59c96f3bd9f700318f5cec5e4093a9d7943d08ef5bf2949bdb6,
0x842108421084210842108421294df1c8efbf4e93ff0acbf1c6c562dec446243130f526c4e059a1bb49053b695fa205d50ebc96e122fa2429c4717d102249dde1b8fe8481ffac848dc4271f42529d25f9650ec0afd25ff5ee8189627389f276942523bdcbff0ae7497e2fc3437692e362b16f62231218987a9362725209ac58872776f1e319f0f79ee8d540ac4771ff5272c471eb050949d8163d7e56ff6051f6050a750b50dce0517a72f27502d62221d4e42526f1df3a4bf46d3a1187db8f6521e4252bd4ea16a1b9c0a204877ce92fce5d46511075079b12899876e423bec96b0bfba80b796a4a41c84a53a4bd3784f486211bcdd3260837a1294ea16a077adf3a4bf05b21304f46ed2f29480ee0b7bb57fbd094a7497e8f7dd687485d4619e8594e4a4de13f6c960846fe1fdb3d054832a1
]
private def stream4 : List Nat :=
  (List.flatten [stream4_0, stream4_1, stream4_2, stream4_3, stream4_4, stream4_5, stream4_6, stream4_7]).map (decodeChunk 11 256)
private def exportData4 : List (Nat × Nat × Nat) := [
(1078,0x6000000000000000000000000000000000000000000000000000000000000000,0x1),
(1069,0x60000000000000000000000000000000000000000000000000000000000,0x1),
(1068,0x180000000000000000000000000000000000000000000000000000000,0x1),
(1066,0xc000000000000000000000000000000000000000000000000000000,0x1),
(1064,0x600000000000000000000000000000000000000000000000000000,0x1),
(1061,0x1800000000000000000000000000000000000000000000000000,0x1),
(1057,0x6000000000000000000000000000000000000000000000000,0x1),
(1055,0x18000000000000000000000000000000000000000000000,0x1),
(1053,0xc00000000000000000000000000000000000000000000,0x1),
(1050,0x60000000000000000000000000000000000000000000,0x1),
(1047,0x180000000000000000000000000000000000000000,0x1),
(1045,0xc000000000000000000000000000000000000000,0x1),
(1043,0x600000000000000000000000000000000000000,0x1),
(1041,0x1800000000000000000000000000000000000,0x1),
(1039,0xc0000000000000000000000000000000000,0x1),
(1037,0x6000000000000000000000000000000000,0x1),
(1033,0x18000000000000000000000000000000,0x1),
(1031,0xc00000000000000000000000000000,0x1),
(1029,0x60000000000000000000000000000,0x1),
(749,0x10000000000000000000010000000000000000,0x0),
(1070,0x20808810,0x18),
(1496,0x8200000080018a00,0x8),
(1445,0x4103400241080000,0x48),
(988,0x8001050000000000,0x3),
(229,0x8021010200000000,0x3),
(683,0x8020000020a00000,0x6),
(867,0x8010000020800000,0x3),
(629,0x100000000208040a040200000,0x63),
(458,0x8210000000002088,0x7),
(682,0x2021400000000000,0x4),
(221,0x8021010000002402,0x8),
(515,0x2000000000200000000000000000000000000000000000000010081000000000000,0x18),
(516,0x8030010011008800,0x0),
(518,0x10011000030,0x3),
(674,0x8030414041008800,0x0),
(754,0x80100002512001c0,0x48),
(857,0x52041005109080a,0x1c0b),
(818,0x8001010000002420,0x8),
(502,0x80010180000004a0,0x10),
(202,0x85004100b1052818,0x3112),
(238,0x8041400000000000,0xc),
(29,0x10c0400,0x1),
(101,0x1008000000000680,0x18),
(324,0x520000000000602,0x18),
(177,0x2f82080000008200844600000000,0x409f),
(362,0x401040110000000000000000,0x0),
(206,0x10100001b0c0280,0x20),
(233,0x8521400011067490,0x2019),
(250,0x32101001b080000,0x304),
(249,0x8149400001042204,0x184),
(203,0x105140004a180000,0x4),
(234,0x8286000002040000000000000000,0x0),
(155,0x805020110000,0x4),
(283,0x4c28000000004630443800000000,0x7f),
(241,0x4e9200000400040044b800000000,0x3f),
(306,0x4ef000000c000000009000000000,0x3),
(356,0x40004000000441800000000,0x3f),
(359,0x100000000000b000e00002004,0x1e3),
(278,0x80000000000c900c000000000,0x7c),
(237,0x20448204,0x30),
(285,0x22048284,0x40),
(301,0x210080000000094008400000000,0x7f),
(128,0x284000008040000008000000000,0x5),
(219,0x4ef0081008000000049000000000,0x7),
(240,0x918080008000400041800000000,0x7),
(138,0x1000000000000047804600000000,0xf0),
(159,0x20000000000a300a000000000,0x7c),
(160,0x85008040000005400000000,0xf),
(21,0x8200000082006040,0x7),
(30,0x401000000000008,0x3),
(143,0x82102100,0x3),
(141,0x4ee008000c008400848000000000,0x7),
(131,0x404800003008,0x12),
(187,0x9204000002002600840428003200,0xff),
(171,0x20d000008000601c40e00000000,0x66b),
(191,0x218400000000824481c000000000,0x93f),
(183,0x10000000000202020002020000000000000000,0x20),
(126,0x80000000008000000200000000020000000000a0000000010000000000000000,0x78),
(161,0x80c0000005c0,0x40),
(168,0x41c0800000000000818000000000,0xf),
(169,0x280080002800000008000000000,0x9),
(173,0x820080009200100000001200000,0x3),
(167,0x200000000000000000000003200,0xf),
(176,0xa04001c0,0x30),
(180,0x81000000214020c2,0x49),
(190,0x2b000000020283d681d400000000,0x807ff),
(193,0x8000000000800000000000000000000000002b010000000283f681d400000200,0xe01fff),
(195,0x88002840000000400000000,0x21),
(170,0x2b0008000a00835481d400000000,0x401ff),
(175,0x8000000000800000000000000000000000002b0e0000000283f681d401200200,0xe007fff),
(164,0x2b0408000800835481d400000200,0x803ff),
(153,0x80008000000008400000000,0xf),
(179,0x2290008402020082819400000000,0x507f),
(185,0x23000800020282d6819400004002,0x90fff),
(139,0x200000000000000402000002200,0x13),
(134,0xe0840180,0x50),
(149,0x2c000002040000002800000000,0xb),
(154,0x80042004200400000000000,0x21),
(156,0x204020042044200000000004004,0x3),
(162,0x102060000000000000202,0x23),
(165,0x20a200010200c244c0e018000002,0x83cf),
(174,0x3208044d019002e,0x2081),
(188,0x8400000000004500c000000000,0x3c),
(142,0xc2004000b2448400,0x49),
(145,0x82840206,0x1),
(147,0x90000000000490,0x1f),
(158,0x840804c000000000,0x28),
(127,0x81004008e0048c08,0x2a),
(151,0x81404008f0040c08,0x422),
(146,0x81000000a1042c80,0x4a),
(157,0x2080000000000003048220410440,0xb1a),
(148,0x2201f0808,0x90),
(100,0x1000000010040,0x1),
(58,0x12080828,0x30),
(135,0x2040000082040000,0x18),
(64,0x140000022000000,0x3),
(83,0x800000000000000000000000000001000000010000,0x4),
(19,0x40a001e0000,0x40),
(10,0x420000000005800,0x6),
(4,0x1000020130202,0x20),
(3,0x5000000000008,0x7),
(0,0x4000000,0x1),
(1,0x10000010c0008,0x11),
(2,0x208000c8,0x11),
(5,0x110808,0xb),
(8,0x28010808,0xb),
(7,0x10000000010808,0x3),
(11,0x401408009c0800c,0x2),
(12,0x8000000000000000000000000000000000008610400000018204,0x288),
(13,0x2401400000000000,0x4),
(14,0x8000000000000000000000000000000000002510400000018204,0x3c8),
(6,0x10000020100808,0xf)
]
private def exports4 : List (Nat × (Nat × Nat)) :=
  exportData4.map fun (i, bits, signs) => (i, decodeClause 268 bits signs)

private def stream5_0 : List Nat := [
0x8af1d8886a2900d6f113d443fc7a18fdf11f6e0a9c53516394a42cdf5acea9a9b39fcf526d14107e4335faa2610dfee74b9aa924436f2c640616585203085817558e7087f8ac9b472356361075691b1196e735539c21fedc11e823f7d53858e3eb54d47a9374d463cb3acdb39fe948d50bd66b15ec6712c7514021fedc11e823f7d53858e3eb554d463cb3acdb39fdaa9496f4fd50c8988acf54503532c0908cba489e6704dbb0850811a830b1d1a687a887f8f431f6e0a9c52908fdf2c71f5aaa6a16759b673f9eb6ecb7a22622bfd50d19c0c77f2586bd60b134d34c6cabad417a114021ff7d1e8b7054e1638c7d2908f7d6a8b3acdb3a6a4ff6f444c457faa19a93d88e43d6c09e6705150d585a077367a887fdf47a2dc153858e23918fa5211efad516759b674d49fede8898fd50cd55f8385ab15ac70668f5b065ea20d820913a7a887f8f431ed204502260ab185699b16ebd8898,
0x51c5224e244bf51e3531217f750ce0db522220c7484e43bf6887f8e628c2db8d4c8f431fbe23df5fd52143036d4887683090887fe747a18fdf11e7aebb1c6ed6feda9c2c71f5aac868996b4bd751258e9ea2e71ea6ed6c91d719023d0c7c7308f5185aa2d88a387f17e33a8f14891108b22ff1148c601ebb46085552a90bbc60c572242920c70c7da21fcc811e863f7c47fdb53858e5290b37d693159e42d9dea7ad3648ad358af623d0f5147337c47a8c2d516c451c3fa272fc67ab228f1678600fb5b39a8fda21ff9d1e863f7c47806a714d458e5290b3acdb33206bb1d6ec3737af84f3190043fc7a00353858e6f8c81faa198f2ceb36cc8f7d5aaaa9494d4e723911309eb0257e0e1a45ab15ac56e698e8d40320087ff33829006ac1235c044c087f63e3d001a9c2c70b3acdb323f7cfad2929a9cef07213d75d6ec7c2190043fc7a2a70b1cdf5ea488f7d5a98fa5253539d4ddb926b15ec,
0x343f67d910ff1e823f7d1cc4337ff67b1eafabf86788844a16395385183533a9a91ce244ad8c62ed1e48c7db2122195804ad114b225d6208260eb73c50738fc58b0dd0eea341886d970766de3334ce86caf8673c1ce0e7043fc7a08fdf47310cdffd9ec7abeafe19e220c7f3a229f6d662250b1ca9c28c1a99d4d48244ad8c62ed1e496c8488656012b5912eb10413075b8dd0eea341886d970766de386073873054c32ac98788918a3aa7b47544866fdedf690a4802418e18fb44d6686a78d4c3d443ff3a3d0c7ef88f3d7eda9c53516394a42cdf5fd6b3aa6a43366640d7638dcd4cb0223825c16b087af0742ada688610fec7c7a3eda9c2c70b3acdb33d77dfaa188f7d5aaaa9494d43207393d88e444c3532c09fe0b6b6d5827123114072763f4d885a8ade3320087fdf47a3eda9c2c711c89ec23df56aa6a73abf070d22d58ad42b6169a63a350113023d79d1e863e39847a8c2db8e90,
0x49d4baf618a67847221ff2179e33a0ca2c11546b37ab68d0ab718a0d3c813c5e6ceb1ecc57244a575d10d8e80e8deb98fdc704950644b549b0c5cf6449d4bae378af6443fa1b7c47beb90dea499d1154b5435a878e654f1a126d5b920b4e2dbcf39b82a5ba0e8dcbdae25741c1e70aa714a4bac7633970b54121147308f63e3d1ce4337f6c8fb3dbd9485638fea9c0cea30b6e28e2220d4c89fa9d400db5209163a42721d43087f4337ef6fb47a2399be23df5a9e2434d46a6a624221fe3991e823f7cfad4f3d94337ef6fb5b239c90a8e09189dd4090887fe7219bf373dbed6c88f431f1ccdf11e7abeab1c7f54e067518006220a3889415b13b53231856ea5da3521e49ecfb60ecef2bff4ebaae1beb6fd14494df6443fc7a08fdf47310cdffd9ec7abeafe19e220b1ca9c15b18c5da3c90ac01e71bad90c792311448859132b78a5d6398831f804ec596e1ce3ab1cb56744,
0x242492110ff538a52352750bf0f6c572448aa7ea0a9709761a7f5d695b8c746a86373592887fdf2188ff65f56aa1f5c18f3bf5ade7da9a91cca9e19594432f59a6a4357211cb1b6c2c85e4061a7039c147337c47ac71fd53819eac8a3051c4492278e4c01ecebbd917a2f9c6ce47227f5592248b1ca9c6f88f30017e3ed154b5c7b221fd0dbe23df56b64343debf6d70624ad50ce8a9c7b3addbb211a52738cb9c21ff7c8623df56b50fae0c721bd4933a22a9f6b547a2909973a1136de79ecc152e169daa0adcf6443fef90c47bead6a1f5c18d6d3ed90dea499d16a8f452132e74226dbcf23992234315eba55b1d23b91cca9e7b2d501ce6c2e5f2354ce6db104a8b34c895d05a1754395fa8b2568ead2a758d0f25f644219ce32575446eefa28816adc597eed3d22d8b2c6019a0c1ad12a043fd6d3216862bd758e8ce86b3799e15cc7ec3f702d4a92a0c896a93618b839c,
0x34d02843f91fbe7d5ab9c86a6a50f1cca9e35325d86fd4df7b4226dc2f35b0a2471d0d8b27c237acbc6300f61634e0ab80c7aebb06066a3554aa42ef18315c890278a7583a80f412110ffbe4311efab550e158e8e654f29a9ce6a63da11d6e5d90dad2f5d44937b1d2b4361f098610ffbe4311efab550f1cca9e53539cd4c975782bf5fd6199d01421ff7c8623df56aa1e39953ca6a739a98f68475b9757b21b5a5eba8924859d1641566d7802ceac0a10fe86df11fecbebce1ce2375bf42168da59bce10ff1cc23f7decbeb53ce7219aa87fb6b8739addbb2114ac9b33227b61704d4039c10ffbe4311fecbead543863aea9c4732a79e88e7294890cd64a4db522339b0c430f37b66782a0e7043f91fbef65f5433550fae0c7d11ce24335538a5273bf5ade7da9a91cca9e423929b7b0c031ab8c74aaf2cc2c69c57509f9b64a21ff7c8623df56aa1ef5,
0x2a70a3051c17f13bf867e76f88fc349acd498a872b2b6298e4b0cbae891d3d5a18e8630ea9fdd18b10c3087f9373a39814b1ca9c28c14705fe1a277f0ce86df11f43bdf31c6e6a604356eab363693ac49e1b4863b9ecdb8738cb888e23be2b9503edc4b24c23b4c2818e705114475cbc510ff1cc0a58e54e1461ce51c17fbe4350ef7c6a655baacd8da4eb12786e4c6ec761a277f0cede2496c1efe882eef59db785c83b7b2234d4409385f24221ff9d1cc0a58e54e1460a382ff0cfe19d0dbe23d21a4c54326cacad8a679392c32eb3ae891d3beac98e8ce867233f2d1f87a8d492610ff1cc0a58e54e1460a382ff9c86df50ef7c26da9810a4221ff9c868e66f88f7d6a7814a382ff0c8dd6fd085a3696685087f4347337cd63d6877be61843fc7308fdf3eb53ce721aa714d46a2ce876a656708cb9ec6d8563b0dfac2f1216cd1c0ded8402debc1d0ab,
0x155385902cb23d81fef90d43eb831ada7db8f8e611f53cc852d24dee7242d9e568aca3c56a1c807662059860c3ce7087fdf21a870c7214b493782a3d81ffdb8f8e0595eacdaf01ee16723ae7087fdf21a87d70635b40a23fa8ad3d393799d096ab3ea4d1bc4872b79e3313a8418ebbed6ecf477fc7633970b5412110ffbe4350e18ebbec15c7d9acf0af06c2289d47ae0c9843fef90d43eb831ada7da39847d4f1a1c852d24ce88aa7513719c56e34e2dbcf2dd9bff37864c7a843fef90c9692a1c31d77d88f7ce4226deb6f3cc35d63b19cb85aa1d421ff7c86a1f5c18926747d82b8f8e05959acf0af005b61a7a3a522bc3087f8e66f88f0a58e3faa7033a8c30c8dc9a0a050f439595b14c725865d675d123a7ab447718e869837d53fba316201421fc29639538c356f1b48e628c14705ff390dbea1ecd7be7535324c21fe39814b1c,
0x3aa232a489529d19fe2495253187acee64912a50fd87e81972510ffbe4350e6ec74b82b8feaaf1511e4bcb492d89669bddb75f59ec887f0ae3fa90d5eab34210efa8723dbcd5425e5a58e3725bf5e99fd16b034c339917d63522217be4d3211d87aaf77533334cc8034354a3560caf63b0224fd87d4de59c254a10107f1519123143fc11227ba3de1ab53087f0ae3d0dbe23fa88d466aa84ad3d392994a38168cb14558ad1d6e723713e155d2fcba3c29dd421ff2b79e33139c21fd0dbe23d4c18f2ef58a2a610fe1447f5543be6a2b4f44653e8c8685633c22a9b0a2228f2efd07a047aadc69c5be6de78a610ff5380a8f671e86df11f43fdb5c18d6d3a93f81fac8027aca2cb2a89ce2b4f4de6742594cfa4b7d9485b3cad1589d8aaebc14ea5d49211d420c7ec15c7a1b7c47c702f4cf0af00a28dc4846574e4c5b31ec887fea,
0xfe15c7f521abc10d599dece9a65bea1cdd8eb749296dea2594ebe809174449221fc8f0ae3fa90d5e6877c5684356677b3a6c6f2cd32a1cdd8e975b8ab4d10c92eea4221d7afacd1d6c47a56999003aa95e56f4cdddf5955b3acd061cab6424f42615b4aa4a8a760f322f15aef32803aa1141758950b124887f9005660c847a66f447b43be2b42b8fcecab6422927697a16d3d0a0a45e1f72540f33794c04183b97a5328ea895288c832994de7b9e8cf5932ef2245cf008c92a05d41432bd29ca32744716b30a9854e30e154831455420029511867641ea0ca26420aa7503c0232a4887f0a8de196f90d439bb1dc7c9395be83778965577afacd16458792443fef90c151bcb362132a1cdd8e975bb8faf27c2f5f59a2c888ec3e7755c163778ad4dedd332001561ca945247a912a868c832404de4fd9249e3248b79416c01bc888083f84c21010477c,
0x71fd486af3425410efa878e847319d6e97492e6426cca378acc51a59b5397f4a9a2d50fae0fd34431508ae5e80bda57c29813e0b3d5b2b0995bd31d5944f5b642911600a6c8b25cef7871593061b385febfb559ea2b70571ee8a18d1faef54eb96fb87aaf796683aa21fe39815c7f521abc10efa87674ba4926d4685fc74159953b99237966995ba3c156684ab3b4af2b6ce52ae423bab7a3d7fdb642b214891fc59158032bd31931167bc6d4a34a89c8470adf11f55b341873b4a34f0484458f510fe15c7a1b7c96fd6fb4886efda75443ff50571e86df11efac8963fd2f54a887fdf21a87675b82b8feaaf559a10848f377b3a69946f2cd925cb871f08f55c58d16687d6765b5e92109f04af2bde4abfdc798dd06f211224911500a20dc81e60a2d6e0ae3d0c68fd77a4f8656959da5c0bd56d84a661393f7ad4d795d3884a024e4aa61ef22,
0x1fd2985f810ff8dbda21fcd71d6887f334cd10fee6b9a21fdf605c810fe5695a21fd20896887f7c859a21fef5bd443fd9aa6887f4727ea21fdab0fa887f4b69510ff4d900043fd0f52887f6140e9043fbd810510fef3cf6443fef90d439132eb73382b8feaaf559a10848fc71bbd9f151dd6f4d2b63945698c1166a5b0e7d07b79dc5655c92e884f824b357aacd79e80dbb6ad4de0860b2d6a828ca3a83a21cc09592451800a8bc7b7add33200c6474959890e5204a9d507509cfb89c971a651a920054b2bc3cc327105143a0b74e44149c8cb4cc803191d22a52493f60c51053fe1ef2659244f4a73218e913910f507487541d2095283cdf27fc3de4cb24887f670571fd486af559a10877d4391ede6aa12f2c71b92dfae2288eeb7a67f43d93b0698645f58d48533334cc80343225528d5af63b03f674a314becf3951e1244887f0a
]
private def stream5_1 : List Nat := [
0x10efaa52265d24936a342fe3a0accaba54f6e671567695b6721c36a412d90ad052245906564c38607a8e2aa515a849bb026565808c0f982301657c7a760c11a63d73920822277c86a965d1d00ae3faabc10c924dab32a7b767695b6721d95b9919c5447b94553a600d27a669bd96920dac741b443fd2c120021fe9a08e410fea7a38043fcb711a821fe5c08cc10ff2d4454087f89a228043fdaef1887f8a0226043fcb910b021fe0987e810ff0203de087f81c1ed043fc2f0f3021fc373b2087f7d418621fcb585ac10fecba8621fcc9864c10fed283a2087f322191043f98b0c5821fd86121887f41c4310fe8cc398087f33e19f043fbe318310fff3ffa21fd3d4f443fa560fd10fe95c360087f4801ae043fcfb3e887f3f4cf021fcd806e887f25f5d10fe678320087fe5c5d10fe6398c043fa7b21d10fefac300087f8067da2,
0x51a30f5397e7adb231752245906570a6aa328ba88f67356faa12b5c89d2242a37894c32a311b8f434742dbcedd116c8a9ef4accfadf696eb0f0e646bd4ac090dbeb708c1eb4a6099cd55093a4491fbe2b5ca8c46ea0ae3d0d1d0d6c47e1c7d6c8b232aafadf5a2a294149c77522020a23d9cd5bea84ad3d21821ab3ff115029975b1b49d122a2111b44dfbda6517511ece6adf54256b9518890ae3e53aae491181e88d1d0996515724309dade46f2bc0cd0b644fe76775599454a9e7199d9122ea23d9cd5bea84ad72a311215c7ca755c922303d1190d1d0d6c471f48f3fd9759599f5d272a77e8677eccca28e82b6dfcfef656627753c9220ae3d0dc8aa3f588f64230111ece6adf54256b9051e90c10d5a210ffc328de08ecf0944891750571e8623ebc10b388992446068b543ebd358a0933851cc0ae3fa90d5e,
0x2b8f437d6c74aad9b37c3fe0233c232c09883cdf64c410571fbe4f824b3ad5590ecd03b2560486df5b9517ad29820a45446f2add5c7a18891181a3f5deaca2b8e891ece6adf54256b91ea8dc38faabeb3340ec8c4196dc9084f86f295e5655fee9102a03751bd044846209bc92b84880b2b67751eb6c85224b71647bc3260730359cb0d4826fcdd6c229832719444491ece6adf54256b9051ea8c46eae3d0d1d01184a6f84aad9d16fc6f19a0cf0af02d8ecdfdb22659fe474fa5151315664a353bbb01ce30460223d9cd5bea84ad720a3d7571e86ab44211509f4328de33c283128b343873b08c0447b39ab7d5095ae546ea0ae3e3984e91232ca755c92230d552b7f875a9406a46ce28d22722451d0b6f3b9fea75666aa2488339aaa12748923f7c56b97505219150651bc4a6256065372b9eb1944ce7f875b2b085aaa1277aa3a11ccda34e4a2acc,
0xbd0ce85b692460ed172298ab6df9a20415c7ef88fb1ca12b4f4e523f0e363b1d1046020ae3d0dd53eb2facc8ab7d52b38f4e4ce83770f238d8ec7442245d53eb2df21a95a94c98c5415c791e56b3bfc989b99d0e642e4695829e30c25715b23410752338447b1b7c5695756b763db2265300798cc8ce07323dee58cc694670a7c64148623cd4116935efd2678338415c7ef88fea6711a8cd55095a7a72226d19628ab73a532b423b2abb644d60d78230746b8124f50ad9015c7ca755a1b7d5a88769d8e7c433a14adf66808c04cea85aa8dd415c7a18891183a268fd71508ae1a92537c21a20d796c857c2981e1156cac2336d8458029b06db9e40039855dc30aa9122ea0ae3d0c4488c0d1faef564e891ece6adf54256b91ea3a11cc086ac8a88de23106d4a625632b7f875921128bd66e34e2b31469258a9cbf3d6d904c44f01a90d482,
0xdf3915a86ea226a5a71da11b79cc551e00ae3f9167829457db4ad908694c89e1b653e56ac04627da21875769025305be43753188f722b6a5a71da1444847c8b3c149bd15f6d2b64e5c10d9d048ea2e62ae3e656a44593da3c57abf3ea6bb69990063359840a45e08615ac601f74544a420089cfba5109d0462098b052096420506d8814175154593c1517821856b1807de5209ccdf3dc5204305c649c4540b7c86a969c15c791e4b4beba57913527db6b06ae19ac193423111ee6cb49b60fdad4836e65fb44fbc72e5ac0cc7841056f8ca378e6c42e5c1d26571d9a90447b1b7c56912551e0ea0ae3d0cc74aac3b6de14f95ea3c8ab028206948ace889e5af373b967bd9e1a4e5c934c8ed1318aba82b8f434fac8cbeb2268c2303b4f4e4ce87da1b95cdfab6448a7c656415c7a1b7c4795bfe286af4f4574103445b79db7e559b8ed,
0x7a03a80bbce39063ed1112c62aea0ae3d0dbe23cede1eabb764725e5f595bf684676886c763a25ba22258c55d415c7a1b7c47b915a76dbbf592b2bd37843a75cc94c244db6744cb1bc26d4db04ed111fbe722b4290da8dc3f6b79cc1a9d414af47bc67852b10d830fb4e091b74a352461994dbb744744db62b28c4e415c7a1b7c47d3a92c2459d148032536bc160cca4d9d405959e623b0d44e669c0c31df3ea49c00d79e812a07a07584cc2324104ca147dca922524357602d6d58d6750524515ca40e010e88027ba5109d035209cc15c7d570580ee2be7ce88d201854936e650d5d80b5b56359d42dd132903528cfa1dc86a2b87510ae3d0dbe23c96952b4e9a909130c7da223d8dbe722b50d52912551e0ea0ae3e9c76846de737dbf5d95e8434a61b71dcca53ab02dd0735214d4ce33e18f6225d0d7b6aced111ec6,
0x23b68c44b18aba82b8f436f88f722b4a1abd3d159d4023faecaf421eaf76d6a13e96c8995cda3fba0e2f54d4ce33e18f6225d0d7b6afc3175318893b68c5447ef9c8ad2853c7500ae3eaf8ae82086d46e1b587222ee8ee667829456af76b3a0db24665e7cbdb054cf7d33200acc047658c8868148bc10c2b5d96300fba2a252100494427402314802b3146631136b00ab05efcb533c7b911fbe2b6afea2a2853d15a95dbabc521b51176e1a08046b645e15678a2a1028118a401598a331ad601560bdf96a65cb8fea2a23f7c569429e52d5ee1d46af8ae820219cc2a28559e281408e2f129008c5b8b2a789d60f11390571fd45447b1b7c569429e52d5d0da88bb15d1aaf40a10c2b5d9630137c29014410c171a143f108c447ef9c8ad0ae3d0c4b4bebcdf57d46d61c8c766dc0b2652f54cccd33a1b56bdc4bf6ed6ca03d84f2418,
0xe4ce8328de60ea6b3c2c18b4a20f9e804a4ef90d529b93184489ea3b4849e19960fe6d049b3d008290c4798619d1a5e1898c55d5be23dc8b909e4ae2b21210905be4354a6e8442b8fd4651fadee049ccde3b4486df1f414db049b1f5cc4241112c62aea0ae3d0dbe23ceda3046e5e195a50d5e9e8acf40a4fd7657a10d259ab8275a85b27d091995ccfbc7a83aa0ab52441191fbe722b6af2853c7a00ae3e2ba0821b51b86d61a3b986c6dcca7d028d69492459d0f5032736c134e3d50191641d53431ec2922a779f5261c0410ef0f407b03e43be292220810608487cc20809c8288f52a40026489f405158571fbe1b6aff1a9122518c2b481f37328d8415c7b945741023f7c56a189697d692cd5c134f86a370dac0db81612332986290064e694760ad9278f5435c191641d60ea83d83d0082b8fdf11fc38fadd286472b7c823,
0x253149131ba8290dbe23c89524f41dc832c44c1cc3eb1e87b03e445433a36a37960b9a4488290dbe372b91c83e410521b7ca8a628e41ec098dbe23dc8192b41910571e86df11f6465f5ea22ea626ef0fb9175151e80a14f45746abd492242b8f436f88f72a081f310288a8a400336c89ac5793ebbb6f40c8b7ce415c79e828d57f5151429e8ae82047a927cc40a1128a8a406dbfe1ce31bc332736c11f5cdb4864620f619e17a04cab7aa63e5e8064861b2c6002f9e81d613003e4ee53280c89270f505a04c439c1847382635823eb9b6a8205492c04d6d5b87a810c1f77aa1ae0c8b20eb03d01ec6c68342960f605e18571f410d2496026b6adc3d422f11887ddea86bd660193ac4183e9462082b8f436a328fd6499d0cf08de22a04e415c7a18dd88abad814ea0504e415c7a19514c5bfb6035f3573e6094963750521b7c47d4a6e3d015a7a,
0x57a8dd44694edd2859c9eabeab6adf11ee47ccff205355ee515021d6a2d913f9a51cc4488db6f6d90ce1756f88f2a63112a4f915acef210547035c86df42b19e065b08a2e6c7b60a9220a226380a4832424d7756f88f677fbd1f0ccb0730cb90ce1112151c0d7318a91c1d486df6b6a4fa27aade33c1cdd86c18f5491112151c0d7318a91c1d5c7a1b7c47b915aa4ff819677a2424f0e8c509955e9e736bc115d8376c7ba5b0b3c084820a226380a483247b1b7c56eb8a91c1d4869f5b7646495b3913cce2859c2436f911d73d7ae121b7ca8a62f5832223d8dbe2b4a889470054703ab8f436b66dd23e89e6149e6fc369e2a864adc10e3d1f7617333c1299a4a4890dbe23c89631523835bf445da44db2b42a381d5c7a9346285e809e6786afa4a4888fdf15a15c7a194db063d7320fb1b9939b4843,
0x449e9cab795a01f3111cd1a0b49a4c2577db5bf44db0a8e06bbcbab8f436fa49f0e2a86421b9b30913cdb4f0d056e519aa834e64a630b2f510d2a44890dbe23d5df6d6fd1174db0a8e07571f2491a8cd450a79e81abb3c34a4912bbedadfa2151c0436f88f536490b4d52a4ab40cf08dc6b91cf649121b7c47abbedadfa22ed3a3c0151ec9253f83413d650d295445603660a7924414ae8e06f90ca6fd8dbf2ea23cf312498022c44d2a1a710189245d4aefb1b76e9e610dbe23f5bf445d0a8e07971e9ed5f4af4fc06781ed1ccf40aee19a4916f88f3004598584489bffb7d85e5d415c7a1b7c47d7a5323519aadd224ad3d3948eae6745bf1bc9f60e0cb9a8a8eb383b4ae10571f29d5686af519f08ae9255c2ea0ae3fc90d5e234a76ed57462859c44b112c8cbb9fae493442ba51f0c891790571e86,
0x6357a685e5d415c7a1a688c50d8e68e1bebb723a2a0dfa7aaf86c23c22685e5d415c7a1b7c47d4b5eb74b8ab0d3eb1ec8c8c01e6a57bd33265a258ffcd29a10571e86744d1a77ebbd6185d41486df2ba381aec3033e47a7285633c0c851c1dcd0b38316daf21052ba38186067ede5d5c7a1b7c47ff868ad335a82d341692b2bd37abc0fa446827a2bf210d118a1930d0b5dd4151ec4347437c47a9a5c89327f06b8c13d651bd54425a54acd2423d18e7bda9d598342fb6bba82b8f436f88f4f25715f376dd792ed69fd1d2f0eb40cf08aa39b6156e19824c2577d82a381aef2ea8f621b7c479b7adfa3863d3956f2b410ac6780f843737610b383169863dda6165193af3da2838614995df636c2a381e5d5c7ef88f2b4cd6a9a0b6caf5861d271b0c2577db5bf442a381aef2ea436f88f
]
private def stream5_2 : List Nat := [
0xdf420ca20a48b9d4aa457248bc95c15c7cd3970fbeea436b8d1faec8435b5ea2a15e2ab758d52db9dd558fac18b41e13e1bca5795bc20ab57c7eed501e63741bc8448224415c7f92b90d5e63156faa5975b9dd34e43e3d7511f3ed6ecad914a913aeb054d52484199ddaf61dae16f90d3eb2a54cb5da6a83ae1792b82b8f43754facbebdf54b2eb757a69cb87aac7c7a8e832377ba92a7b05599ae2245e4ae0ae3e69cb87aac7c7a8a67521b7cb08287cda0f4f52d7add2e2a631376ee3b5ce89a3f5d9086b6226378f7e9b16cb34d1a90559aed84e752b80842022f04308c43ef5ad66279906027243324cdb2751b475331a061040ee770a300151784acd48cfc922570571e86347ebbd596faa5b711ea6c593e09084add569015644890dbe9f77b6464a1e9bae17da31d6d5c20ae3d0dbe23e68ad6a,
0x22f04308c44601f7ad5890df0454881298a0c6d084fba5289bc3a6e942a22e7805c571121d10f88784250916f90d52e38295dc79a3f5d939b1bc7465da6c9255b4d1493d52b8404601f73884eb2cce0c7bc56491056f95dc7a18d1faec9cd8de3970e21adaf56ed4b2eb75563eea6392ada68dca4612bcacda9fb8f325d8e4b791be8438ea44540725b90e48b0527a37507982570571ee5c3ad90c68fd72e05dd1b75563ec729295c56d8884045e2310fbd6a4e462421d3b76e5ed0dc895c15c7b970eb6431a3f5cb817746ab1f3613b98bc4621f7272472c4843a1341b97b447228821101b90dc02a00da1ba1dc882a2f1188ad49c8c4843e47220adf2bb8f431a3f5d939b1bc72e1c435b54b2e05dd1b76dd558f8f4f7a7734dc765a492ada68a4a5715b6221011788c43ef5a9391890874eddb97b47522572930801e6656fa06e83790f527610e1be8a4882a2f1180,
0x1c3d56eed7119abad6eae2e89a3f5c572ca9503288695e576e972d8da18e735ef8e4ab69a7eedc9b507992ec725bc8df421c4d0bc95d34e43ed775971745dcd4688571e86fae2b832db8da1bef0fbeeab210d6d4a8cad2bbd45408d6ed1aab23ec1de64d784156af86907ef8e0f48927a3751bd0448c70a5d8c2b92dc820d2207291229763949c70bc95d34e43ed7759a9dc15c7f0f55f521a3a13ed6c9db26fed91f5dbbbd75e2b31f4153c3aef3682e2277792b82b8f9a72e1eab1f1ea3c1d486df11f52d7add2e2a635bbae744d1faecaf421ad889736379d49b40c318eaf55806629e495c5a68a49ea95c0421011788c44601f7acc1c420c13a8da2191d020635c2eaf20a574d1e9c87dc7f0f55bb90d5e2ab775dbe347ebb210d6c44ba352db98dd49b408fbd39b1bc30c63abd33478158053c932e05cab35db08954ee62b,
0x9818a4a922608302149130623d24891a814448919814ee122602971147426b7c86a94dde52e0ae3d5d5e7b82b32a7eac71a3f5d90876e1ce6baf5150746c18b35413e0af84af2b7847ee7ad332d904c4d708295291fcd70bc8290dbe23e380188baf58a2ae1790571fd53eb25dcca690d1d023febb471c46a3352bb5cff04f5b79dc56dfdb22a72acdcacc3321a821d289c00c308f8af6abb74d7a8863e4a88bc462025acc5868cbd3060c709a88d68f50571f1d0df11e50f58adef5d78e4acc4adf6953a8f77c38da1ae15188dd415c7ef95cff04f3af355cee2b886c12ae0739822f1c96c5e85709aba82b8f8e86f88f287ace095bdeb92b31f6953a777783eae179754fac82b8f437d768aee65351d0df11f52d78dce64b054d5230c4a2ea46a4556fb456624b1caa74ae258d9cc70bcba82b8f436f95d34e43e,
0x4a384ae6a62534299153129b14c8a0812ad13789bc12b013f8a0412b115789fc12d436ddb4585a7b13d825ce2169ec1297dca7504ab055626f049fca3026304b2c5940784b2058e326251a28c12b824ea2e29581282127093c1281140093816a6a9a3504a2846223304a2cb4d188252222f1178252028f117825283a68a812931d344c094a93ac43a094c019a060519a9c102825401ed0f9825422667b412a30f407a012a415107a012a715306189548aa050c4ae056c706256e2b60e2025741b528312bb15c86d412bf15e86a412c3160868812c50cc06601666b1033008735a013a25ce73db4579ad602d12da09e93a896d8f993d04b74fcc9d825c03aaea896f8b787544059ca8a8a0b5c41ca25d211642412ec07403289768bac1d009778bb86144c5d17bc8a4b12fb911971cb7225f26971c897e0be84644bf872e1913001c9ea44c04f2dc9,
0x5348eb2a7057bad6a9013fa32154609fd92e5420bf70a5400ad5860a662b2e25a3315930ab5360ad212e5340ac51a65320a9c0c9c5300aa08a20510089fdf0662b7ff5fa103f28a95052c86e8294052444ad49823f4451fa050f0aa74c5018185488288a522a40144b0e151c0a1f1d5ffa2872252948bfd4451113e129151a08fd8a943f608ff0a943fc09340a944d009348a944d209358a944d609f4826518091354a2262e8d529d18a9354a5262e4d529c988fa8a943ea09a354a34623f22a50fc8214d5282988fb8a943ee08fe0a943f80b1354a626279d5309b411f815287e011ff15287fc1126a9424c49b054a26c049b454a1ef058e5763856c01044111ef281a045218c3218a3f8a945160a378157a8af55c57117eab8fea2a0c0a2288a6a921c5140a6a047da629ae192648a220ee5100943869a8704a2034cd3,
0x10008c9f86b090b11e866e742242c6f971c844858df7ea6089a9ac8df42d42306a90f12d0b145e1f1eca3004e8de42d24784342d68f471f16c540d49542b344396b02efe1cb50143d3e15cc523cda673154b1bd03988cf7002d00568468a2cf053bcaaeb3126f765960aa302faca05618144b314e70515900a8b07043820a4f5a56915a637cb1c15172c9b24531464733153b34cb1415a23215880a7b9ee5860a88148c5840a4a8de85820a51817ac004f80b542bf055d88b2be049ccac13917dfb4ed22d7c4e827414882480af415a924190456602255d8295c37915d0286a656ae414481bd0ae011720a12e409869edab7043cc8bc0f304910698244054fc5ad5b02a9232115a82f149de28ac78d5ab4056782b2b3054e8ab2b105394dad5802a3c0984c27bc2957829d2482ab4152000cab014981bb8aac149e2430aa414c234caa0,
0x1a71dc49a092795944860927159446a0940159444a08848ba82120912887043808283cd9a2504a1aaa143120514f08141235142888c132753843808284f42c082a3d9b1882a3d031882b8f8d448580a0a14ea286961cb102242c691aa251118c4922049d025c2b5098031a1510c004a190910048a5605bc013c7f549a04b84401070441c2950d8de84381320a512c7b1de37889bb15d8da0f80262c0dc1bb154b702a914d6b5a11371b8f7110da95fb795b662e13880921844c7a1bcd44488898f471ece8374766ddb225b0ee1467c7a161dc864309528eaae116f09a07544a7054a20514f089dfa26aa350fa3e89c61b59f00c80249a2791db6b1ba11bf5a74ac47b13f0466a81c422a8b8c7a0a9ac018b3a0952a2c863d14ae42232055351831e8e3ea5df15f18cd0a361606d276363693ac30448588f439813d121638f8f43383f5121623d0cd85c449e9831ec,
0x48cc5111916971a054409b98d037228e63411c893a887a750425a1ea78177287f7225e647d14e02e2f79de45550de77916cfbcfa620aa2f0f51e082b79c3f79130b554614432c6306510e823183a0127b2ab09ec121755850e091583d1511cb079ca227655709d82fceab8698a758a44ea227a45209e820b6338168b73ab028505b6c6a36d113b1f8274487050a21c044650a118454a142a1057671ac50a08cc156833008d1114c34408d49150352095e1570d4c541c6e28311b523706d41707154e0c4ac88fd53128123c0a04127f23c09fc12ae13f5040951158050008f415803d008f991583e608f691583da0953ac227e04a08ac22790537c5713a0240c45710302f4f3f0f0a7591b464c48748da21d048a88b022a048988b0226048bc2fd178251e17e95c16a71cc4ac092b91cc49e091995fa33048c4afd188250e47712702,
0x46a8b445a0a356b5ad146afb45c40a353a5c20a3566a2e0051a9760bb028d5228914146a8ac4560a356602df051aadab68a35f8fe3146b29ca628d7875bc0a355422a1051aeaeb74146a60830408636747e6218d9c8b6c10c6e685b408636783e6218debbcc51aa3b11d828d525892c146a31be20f310531216b020a3a4e91055735c882a2f1b9882b05c144151685a8096b1b0ae625a86c2b4012e788f6625a01d8ec25962c2b2c12d2c745a444c4fd49882b502ae162029e67eab0c159314d9225886996102586352d4896112a058209608ddc28408a56ee14a213a14204e8257434c15d028087ead9895c0ddc570095b895ab7040bfeaaf013d23f5446094354c286240a2a5102824462a50c3128661a862926a91248981007ab204a481ea48bcb8cc2ae05d4c663a9139319872450cd5321912fa2288aa8,
0x8d60b02588638dd79828d46381671628d46374dd3146a31baec58a3588051628d5480a40146a7643b208638362ef051ac24177028d5470a3810c70a05da0a3518e1d8bb010c73baeb0431c0c1750218e158ba410c65702b80a352da16d051aa3411a028d6edbb451aa3f11f8218f5dd744318ba2e8a354751d1053d2f4882a410a2c1055d374882be9fa4414a2c4de0828b92e44159ce7220a17e0bf04144290a20aa16851216137885810529290a3518feb22c51a97a0bd028d69da74415a5a420a3d1e851aa8c14602d8d31898c146b86e1a28d60d834431f9be688636358d146a8dc46e0a35cb72d146a3195f0af8218d4d534431b991738218c4d13451a8c716c5a218ea5a9451a8c75ec2c51a95a0ad028d78de34431e9ba688637fe216218eb390588636f0162,
0xa034962d92982aad03cac9887add879820a1e6050a354a646a20a482241041568c5660a35566266218d3318c51ac67198863a9a33a0415500672082ad00ce010554819b8218ea38cd810c720c82218ebd0cd4146aaf857c0a3518ea60cd010c7694660082aa19758a35b2a32e04154f03ac51af8be2886358e2c70414b3c59e0863b4e756218eb40c5c10559f18a020ab38312041552861e0863a5e30e0431a40120028d46f61a0a3513098415470618086355a2ad041431a3911c820a5582ac04153f061608291f6140b63a306c628d4639203060431c8d23c28d46396c30404153106060a3597a302051acb4180820a98e3000431aa7153828d6589e58a3597e2fe051ae9ee58a3518d5e8af410559ebf01054d82cb1054ba17d028d6230be4146a31c4e0cb10c7070d2c431e6ea588638244962
]
private def stream5_3 : List Nat := [
0x1bf92bcb144a8c28c309bd85d88a142eadf796395ce89a245deac82b0772c328e2dcd66fea540c11b274f36022bf216fba95de58e3448bb210ef4e8cd26f08fd735143d6a355a368e9295095e563d83cd2103e49451c83cc734d08abcbb1313b52ad9b2a05fab584f22062950a124881ddb7c06b814222014e0a6887843e1300880222f6b6522232fb1244914800730e2b860a80269a2a03b5c15ba8dd02a076a2df63b5c50b52bbc8d122ef43d83cfad653447a422514720f93aa951958da46745378e0c2e93c89c7987adda5b45e4591ef035b26073072c1e6095de58e3448bead775a95134d4508db65beb70f612003d812bbcb1c689177a9adf11f85d4ac6b71bb5d2898612117ac594dd7095dbeeaf2c71a245d908752dba6a111ce1bb0bbd3a29bcd73dc14dd05279138f3129115a5332b7f5501dae0add46e815035c297676adf46fe10e3b5,
0x155dba6bbdb1dad4d63a8f0604cc26e18555ccb85956faa56448b2405e5b9d8aeebaa6b52722c32685d563efb0b6311fe552eb776475c8adf34ca546003323a827c0e35045b1d26c503ac0a913218ed4d4cc80199d0dab5ec761864784d1fb3a518a5477d9e7309c3087f03ec3ce6473ccd0b7d52ddbc91d720745b0b6311e56f9b1d26c503ac0a9123b9954d4cb33a1b5790917d4541acd147865a8adb7bb773ad49c93d0ede1d0efe185a4a4f9e3852ac802ec8ed32c841863b5a8b157be23dc8adf34cb26c503accb6fa1ee75a9391ab94020917b292562588ec30c2addb3d04e227234926826430c2c364a3f8c30a2c0edf7954b76475ca6523f0b6315a5c8f3751506b55a4fbba1d14c0eb2129990069302ccc9b76e43a1c562ab567445ed6a551d864a3f8c36e6da854d0968ab9401492e528e054602b54321150c9,
0xf6844dc988925696276e129ef0ec144c256a6bb914a0a89f0c751e0662590e185bea95ec989ba11c2fcba88f3d392b8431ce33132b5a82a4078ebcb251ee5ee0248b7c4795a5c82c4586c2d8c55bea97cba88ff175c569629e4ae2b125eca4c36eed2ec6963b491b31d051f5f1db85ec2077239e916dbc40c64fa488a93d15a563edf61360a9b40c52dd2edfcdd715592733dab6c7b82db9148c092226daa8e6c245bec2d8c47f5156b8adc37978b529800b91e67b2e70db3cc5bab788a5362cd382ac619b7ae19dc3a8e3a5888f4e4b7891eddd70b0b63156faa5f2ea23e7d86844dc98ab8ad2e42792bb763af33bbb3cb0abee49b7b858328a9aab0c751e0c099a07c308f4fafcd5c2df11eb9c26df46009a1754fb0b63156faa5f223f5bb1eed3286a8eb91820c0056ba80cc9e62af0ddec594d3505031492c,
0xd418e5344376b212ab9e829819d0392c65f3d76e7b290c2b527226e0e963e12abddc6f88da10a8ce140a0f8052cd70a2bc75db3d0aad6e855dd99cb52aa46229f36df73ad49c9dbbbf4e4670b7c19947f9c5338436c3519abcbab7c47943d62b46d727b43adfebb5a8946535be63b2b72e2b9f588c9b3ed82f611e8dc98ab8431ce33132b5a4f84151288a48ecb05cd7b0b0d466a2379756f88f11878bae2b4a1abd3d15bda655261b77697631da4f36365a63a0a30efae8f0b846c2eac311a8dbe6a23f5c56942ce4f3da1d6fcdbad40e716e9a4e39ec294d9d6eb385d586236f9a88fd715a50a7a2ba355e230f2f14232a05661ed8498211e06984ec7bba8b9a0e8458d891b7f9c53e651dd609956ea86de4ee0d79e83664e4b283d85769ac1b6d84b74ab40f09127a9c750f77f35e6453d85e5d5be23f0ba94a98d86,
0x4f28c10e06987b0bcbab7c479626002e4353182d86a9a870525ba46a7441b086d868459d861756188cf64f4574ac1b6f88f875bf176b5128e3af3bb5cb07576232db1d12737c21d351eb70c27b0dba8dcce725760ece10d931eac3119ec9e8ae95946f2df33a532b423b355aaeddbb35f2bc9289f419c21b263d586233d93d15d2b28cd5e5be2a056619daebb61355d6b2b515e4d4deda0d9c2df619a88f2b7ca8dd4f6a560d88c9e4c4a81598676baed35822c915b1cc6e82a1cff9b7269c8adb105d8496206b58e2ac43945ea8ace131802181de3709144944c5b98ca1330911f37c8f28841245028a3414b2456ec6122df11e56c56608478276251d471c45dda9f05ba12aad4c0af0ad63669f47317aa6adc633b99391370b5cd7bdeb85862a056606c989bba88cf64f4574aca3357911f3e75e5b79ddd9e585598211e09d8ee651,
0xe3392b843ad42df32b5ae6f8c224989ba11c37dbcbab8c16f0c693c95f3673b7326aa6a26f8c224989bbabcb0df6e305bc31a4f257cd9cedcc5708ef88f2b63d936c2a55acbb64c2eaf2c37d89263c60b1ba112a43815a30d5580d0d0bd1a5edbaad2bcad3c54870456058449313742386fb6f88f2c4c00366a0b51405b6a41cf28b73e1f18586fb79756f88fd6cdbf445d9859c95c49e127b5c3ebb1d0abdb34d1a7110f1b3d4f6c2b74c712161bed30b392b893cdf11fadfa22e9b7e5d44b1db87d763a157b669a34e22c48586fb4c2ce4ae24f35bf469136fcbab7da4496e8a446901528c10e03ee1be6242df11f86fb6b7e88bb489b7e5d47a725763a21d6a2615be41516a6116f88fc37db5bf445da44dbf2ea1b0f9ed4eb87c3558361068abdb15b01d5351ce4db72ce163ba4b74,
0x1b0ba89063c6f21a3d3905add2ec31ba7cfa9327a2bcede59dc99921c700b74abaae6e043075e10f9681f736624f40d7b765da512723dc0d40a62a06cb609338cd6613b96505b31f1b3254c99719df0820528ec53983616567986620585be23dd799df5a2cf2cc2d4dee5ee0a52898624c22418f198d86374badde5d458a792b8ac69d13043622ec342ea2418f1b0c6e97318b14f2576ef2b76677767961823b98719906845446c2f8c26a63616c6112b7063e5d5863d392de11dbb6b668f8ae8916d8479a753c6caf6ccc4c30b9b6c42da2b7781d10f98546bce30895b831f2eac358e68ba2459822ecd8479a752be952792b8adb118611297063e5d5be23cc0186f15d12c4b90c647e61852eb7063adf7b76eb18230b871519930c2eadf11f8625c6177d1a5e51eb5e0979d064844b0df6f2eadf1b931,
0x103193a791b08d80bf6511703257c80073198b8618c225e5d5be23c31b74bb0c6e6371868f4e416931a2e891636986693d83c56fa3805576eb6643b312ed462a023c2b3128a98d085eb9b0c222d5e160a993b84ce327709ad554da2aed5a984b9cb054d7b549692317616168eca34c22e305aed0546c44567441ce2d33106c22526747abc831e30d1e9c82cc6c31badc47cd518a1eb23c13b109ca3159a10e88e0ad25126844a4ce89a3d5e418f1868f4e41663618dd2eb76f88f9a796157dc936f70b07cd28a9a6d0af548cc92c30c2550d71b0d64c8b2e109a122e7801d40d85d5e44831e30d1e9c82d86374baddbe40e03aad6c21bdb34e0cd0babc89063c61a3d3905b0c6e975ba7cfa930d8ad185d1a4c2eaf22418f1868f4e416b765da7cfa63618dd6edf11e3630c23c11f0a546b054d,
0x51e2163634ac29e1de913b4830c93044a30e2d91f6f263751e9590e47b453223aef0e71b9a119dc06f0869cd49c1917f99a2484c6f225b1a5622751e29e10b0ef4c324c1129f6b6418221d26c45481d59df508925622751e29e10b0ef4c324c18db1a252d91f6304439a40be4df11f5b426cad6a93098c4b634ac44ea3c53c2161de9864982252d90d20cae3b4ec7b3a6ea1124ac44e85877a29e1478a7049a33abe630896c695889d478a7842c3bd30c93044a7dad91be69030e13107791eae453a3a9fcf21124ac4ca95cc308929e10b0ef451e2562276906c7be23d260894071ea53bc513f84eaf927f2f6d78d093d1550b7bc73c85beea2586a948de5189c267c242df61aa5a3351188f175bf25e5d4c61a2b55987a720b5b75ec7448b37503196c9d3c9beb612fd171503c8446286af4f5b715ba2d881a16fb0d529188f175bf25d568a388b33e359d1,
0x6dd39d3e33906b6eade3abc9480c65b7494b81c72f339122fd779a5a7d495a1ef99c844a5d08b040db2ae6debddbc8e398c224e5d5fac234e973040dbe35ba1d94e1aba747a8118c50f58ada54792910b58d38507c844bf597422c1036f8d6ea7b495ba63ba844bf5845821adba74e971b6e5c60d6dd0eca750261891a3d6f0c6f20329ae0c597394a832c85488a0e798c22547ba6569803cc5703210f3c30b1844b8d6efc715cd93cd205b74152bd57abb422f0c225fac22c10d6e9d2e74dca8f9857c8a40ab56d1aa946f2235c844bf5845821adcb8dba73a7c6c3616e5eced9519ebea2e42254efd61174ea1a315be5564cdbdeb61844bf5845821adabd2d6169fafe4225facba116081b7c6c2eac05e92dd28b72d364262c604ab66639089697eb08b0435b57a5ac181f5d99855b9088fdf12,
0x12ea771a119306ac1036eddd6d6f12987653cd43bd72ad6d525e629b12bf324761a07eca2c1c638a738bb3b3f616a3c8e3af981a1c225fac22c10d6e5ce47a36f8d26b756f095f99234e0ee530d5d35b54b1d40af33917a00a3ebb323eca2c716ecec9ce0e78caec22fb5d2ec9ce0e50cafd84a9422f133925d805fe6d916e44a7e03fe247c4fd85ad9e92bf32446ca2c716ec35bb3bd9ce1957b08ee074c656ec2d6cf495f99226daa506d89c466a9322931b08db4d7f93ca0d844bf5845821adcb8f495f9922e9f52812bd1954961649ae44811c53aa1d31d99a112723d53bf5973a7e5465349a6147a55a4c225fac22c10d6e5c6df1bd9db25bd7b5829844bf5971ebcaa1845821ad9b74ee3751a52bd7a025891c7486ae66649844bf5845821adaec351bd597aeccc2afa858581756f2112fd6116086b72e,
0x25e0afc413e52281432641b08897d9e122dc9d3e37ebb0d4346b2c348dca835a6d846de2c355982fd407290187b21127848b7274f8dfad1f6456aa92d3bcdb080e584c1b2112fb3c245b93a7c6fd70ba97c8801560868fd2605030d54c9d480d846de08eb0d56409820e7d5878840d26ec2224e4e9febf61b411a84c1152d1ff61127274e4d50d19ed345691b47fd85564cdbdeb3d844bf557a1a532ad3585768d849a112e37eb85d4be5560868fd26aa23a608520103adac260aa301c26b5718193657ecc7726112fd54d926aadb7145ada9f08c08b4985c60eeed8acc59cead49844b8dfab0421197538dbd6dc8f5260d6dd94d6f01da514ff9923350e22fd763a156a6c5b54b1cbccd25edf6eb34e24b1b0c1718b0d7e8a5186edc85b0dd2ec9ce0e50caec22c4ce4802ff36c8b70ff891df3b0889391ebf5
]
private def stream5_4 : List Nat := [
0x9397eae98db50d4aa8e3bc1ad83c24008848bada138ac05b0355b0f9526902db85b516818c9f4d47e1608b3028f9b9c5d09b85a90c36101ce14947602e05eced84045ae4212ccab2987ae5663752064be1308c7c5302f215ec2225fa822459c249c94c1dc37bdd4790d8a0807b514e113867d88316b6c504882898c6938444b735b116818c9ff5045511740132f2be5f1328dd6e5acf61112fb3c2e5faba76436d42400d354b47f8208f1be39b656f4c5be6824095c26c224e5fa822f0916e98db50d4a5602e49915900103193aa35b08874d47b0385d6d09c2ee333026db0902b7ce736e1875a2be8f870cabcaee64dc2d47613284165cb36111724c8bd9c70f384708d7bdaf7129c224947604045eecd92fff6344670a599081dc07a91290117b3ea59b0641fd9c222515a06327546b6110e9aa12b016c0d4b5b4f071c6095c24d4606839522468e30eb5250,
0x13b0064745829dc5a3a24577689736a351b0e6fb08951f464ec3a6b0a3c091adc6e71708ba16a430d966c17ee337c2904d85360e7e94124d84c543ac11d26c27d573960cd0893969acb8c6083b412471c1aba70ed4a2ede745d1a680d1daee07c50f58b5996b9714132a361882b9061a53207822258ee306b3e31858fd6d17167063b5a4601923a40c55e7a088971bf560c23be16b1828185845d93b6134c224e4e9febf67848bb2172a2368235b4a86b604ea94800818c9f4cada791b0117dfb210b2112b2547f574c6dad87d9e172a8480110e9aa5a3c8b2b016c0e175b4277838e0445dc69b556db861f2a4dd872b7a66828a4c479d2100e49412ccaad1d802170fcb2c3fbd30b9c928ec0ed9ce154352af23203e21f2081988888b606ab61db70e19f6c601062d6c981a266a4d01901db399895018988dad897ef9c23b86f6359c22,
0x18e9af068f87652389db0b0323fe640ec2225c6c74d3a7b0bea950a311a50d5ec445363ef1d51b088971a69d3fb5188d286af6223ae14d9b0ec22c74fac7eb5818b38323c9a40a384488bf068fe363a68c183a3e69e06067d27c2736f3ed4687582e0e1b5f075c39a1c2243eec295bfc0e89d65b1611280a0c384e5c7de459d51b0889616400b06216aa161141fb0af31772bc111272d35971b4136edd5bc4d69297038e5e6783c8b59760d8440c64fa08892dd28b3a24d0893969acb8c1aba7faac26083b1da0ec248f8347cc28e903f9cd518d288f04ec0191d160a77168e8915ddb55fd981b4dcb8fbc8b4d9d51a0889397eab0f18c1076c245fdbec272e31820ed845dbcfc1caf04449d333c18228fa945dbcca1030fb6111272d35971bf5584c1076838e0d5d3247c1a3e614761c40cd518d288f0,
0x9b64d2ae8f9b9c5d09b85a90c32f94c1fb15c44449cb4da0aa3c6b2c74d7eae98da08ec2f0c389dd6d06f046be18c27c2efb27d1cc45f8347e16400b05031962b864f141666234e16a8f9b9c5d09b85a90c39d97c0113d4b82bf75224567ce112eb4c613e22f8dfaddb41c2bd3d4b893a11239c2871178e6067c4ee73ebf6fb089116c0e57838e74f8d46286af6227c29e666102a6c90807315a3e2b30c54bb4df8a6009471fc6553b86b2bdad6c7c4da286ca440073850c070e1f7acfc2222f1dc67cd819f13a1cfafda1c2a314357a7a2bbb524155c3844b8d8e9afd45c60822e98da608a3e1da97fd79f8346286af5140188b34a279af801e0ee68ad6ace865514bb66d2ae07cb23038db07adecd2390c8dccb5d95cfd84449cb4d65c6fd7417848bd856136db0934f34d252ea5798d6d0444b417848b72d3593a7c63041d074,
0x63a6b617848bf068f877db9df9c53313e116daf8b4c743a21bf22bb211272d3597eba08b95174c6d04761787ec45f8347f1b1d350ee77e714cc40b27d1cd88d18a16227c306a7a4212cc5759862a5db04d5781ad72bae62c5521422956dc845c62bf08893969acbf5d045ca8ba636823b0bc3f622fc1a3f8d8e9a8773bf38a6620593e8e6c2c800faa061f7996a0f2769c3c13112beed37e2da989b9c5d09b85a90c32f4f52e375224567888a5962a0f40781049dc311112fd5d3d046d72d371ac951c74d0b811d85e1fb27d1cd0e22fc1a3c9d3e31875b41bc11af9cea314357fc306a7a42160c57598bb56c49cc45989caeba8f8a502ad160ae853cbce16e64dc2d48612908302c674be2bdeb8449cb4d65a0aa3b0938c61cea37eae98db57e3b8c50a7a2bbb56dd6cd0b811787ec9f473117e0d1f06d830ef868378235f32881,
0x24e4abbda10359d7098987deb3ae112a2e43f65b70ccc272bb1111236f5b6c2138abdb2b9999ce112b23d39699d3fd741172a2368230ec73e67cc514019de181d169f42b39b9d85beb6095c1f4584c1e2da08893969bf574f411b411b23d2a2f98ba1ca283e63bc0dc98ec0e8b4fa73ee62b2d6572d81b2b8c50b1113cfab3a4da55c0eb80a7f2db996bb2f1a9790c0480b0087472a3c445f9c225647a72d371bf5d0435f87eca406872c3b09b6d84b74ab5b7411591e9cb4cf9fdb9122fec2e32de247b77e1112b23d3969bf5f2a8741fb296543961d84dbd6db08f342af6dd4b330dd57123a08b1d1768f870961d475bd8444ac8f4e5a6e37eaf9af33916b182818587276c27d8449cb4d647af2a33a645aec15e9c8d5b1cf9a3b1bda3f5d8740d45c8fa088939699d3e37eb65a08b9511b411,
0x459f59308f4ac83da3e6ef0554326cfc49ecc272d359683266ab31a51ed26112fd5615d85aa341112b242c3bd363e37eac109753ad506da2508b5d836639129de298e4fe13b45a3b1dd3a2342e4225c6fd5d372d3591eb417848b4b0b9511b411c73e7e09f3329de0c5c2b7d91c4eeb5f541b5f1e0964224e62b1e95df996112b2cc44200238449cc563e63bc38dfacf8c61d6bea8378262346286afaf82791d60ada8d45853237326e16bb290c12f99c4db1e57d089616570b07111125b681855a3844a8b3cc5ba6fc5b4abfb089682f0917647a72d33a7c6fd7eca595ce584c11741c96f852bf32718c11d45a584488bcafd54b9cb08bb47f18c183a1e98b8e9f91592d5656251bad29c1b88c8e9534cfce4ddce2e84dc2d76527382db85b52336957ae9a04574d89752c24af2b6f84bb06d9aea44445cd12549ae,
0x758e76e76ba85e5469851e9568a1126086b7facb8db74ecb8ce515a60d66addd2525bc077c0b82a0d1b0dcdad1d10a38ac4b721290091c3618405a82a08b4af4a40c779b832d086e08b215222839669c282224e9b94530435bfd65d26a33d8d29a6159617e4fd4d22469d930acaa1ada79123a54ee508930435bfd65c6dd9719761b08a3eb95769edba94808ef36a6c72d81fce288128cadada4508930435bfd65c6dd971b1d4ecd1235b4727ea61679d1bdf72112fd65d8e6081b6bb0d87d72af6ccccea6051d7cff38a72112e37eb64e4a8c2208e9acd946087848b55c27408006ee4e50b432c8485877a51ea7049a54a6b85f142d1cca159683c672d31820ec759a4cf091707455c274080193b536f1a187ead8a1eb33e2adcb5c1ca830425e721593969b41e31820eb34991b0d5a31050,
0x3bde6140122e9b9c57e6f71933f49cc38e4d0f04417ac02049b5b2806887b0f3088d4340c06112e2fcc57070444acb8dfaac2bb0d84dbd6db09356e9577a5bc290381e6e1d72d411392569a4dd5a61124a74e8cf634a698565c6c2ea5f208551947e923a4089ac0ba232bf663bea11274ff5585761b0eb6d84ca79a5a656f5347a529012844bf56084bb5b72b849debb1d0abeae72b949990e4224e5facb98206deb770fafb682a116f34ea6d32ad8e84ee3254d5baa57a5bc397c0947d4224e9e515b47af908d6a851928449821adfeb2e36dd3b2e3391eba835b77e14962563bf3245b1115bbc13c7ccd33235e9b428d16a05c844bf59771ba835b26086b6e47af852bf3245b106ddba1dca7eb8d9c5386ec494655d9d0f4c224e47a6086b7facb9d3b2f2a3542a68aea34a57b56245bde6ff3,
0x481db8ef165d4acd58e618f897cacc286d0889556e5c6304cd642eb032f3eb27a2bb1c519bd1f43bfa9165ace2fcc06d6e0b5d9486117073c481db8ef165d4a41e4cf6566ac730c7c4be566143f3082f1deca1d0844dac840c9c9553289b842a56256179fb8c58730c7cacc59422c21deca1d17190819409944c04e316112e37593d15d570efea64a6c736c495b8d95f78b839fe615961752d1ea4047781205258b9c48c55760ad9ed3309cb4dc60d5419f19981834398111272d358fc60d6c9d79d6a968f47481e04c6092c5b4da55d57351de1716d6e7ca0ba7fab82063309a8c89b24571742d4860b2c013cd0eb3a258ad66c5482c00c9330a2bf07c73266005611343d525c22012c2a3d1d0bd6010246500d009a07acf044430802457e6f05ab1aecd8834580193e6110c3739adc5acc799ab3ac4183e9f30a009174dce2bf34093dc648d127e942c,
0x1bdb05d330429036b2de6f30895e62ef18c174ecb6df992270033c45650a7b6c22529916e9d18d2965c6fd5cd068b053d15fc62597a091b1c156a6cdab2c56e0b5d9486137c38e14804579715db0902ecb58f81ab1cc31f2c3acc2a6143b280b2100902ed850dc3c6e34302143f1bb0a5605bc8a21b89c03c76c225a66874be1e306ae4c099ac9411758190eba74634a7eb6e8c38694ff37341a06c9eb4ef515b6f0c1146cb1210c0e39228e11c1836112734cd327301ae611222da1d274dcb4dc60d5813351b0df9dba1dca70e8c3f0d92822eb032f334a183fac1a2c14f6d457f18965e8adc3322c705aeca4308b84df0e3853029008b8ad240480365adab9361d606c2dbe928388b23f13aa0d8449cb8da60d58133592822eb032f3875d3a31a50c1fd69d9a4f824b09136e3beb65aab5b279bd48c457638f341ad366639aea8b1256e36521845c12f,
0x4f824b3f348c1b7d6cb556b64f3db15cd88b7545a77a11272d371835604cd4674eca1dbd1b75a8c3077cdad5e844b4cd0e97c2e5c60d58133592822eb032f3875d3a31a53f51b476b5e6835a77a7366130429020d160fe7b49ecb456940a36589373d94861170db556e7b320481165d6452b3daf428b86e76994271cdb0901edf65d5c18b0f0bb614a121b92aa1520483b825c4aa36b2102653ec25ac7c0d5b1f0eb08247c60938dec25865542220f3f158448609600b70d9dac84099458452b02de969c2cb025598c20f3f1db0a451c23830a1112728746d1dad699a1d2f878c1ab0266b25045d6063a74634a117b6aafcdf9a9009133c71650a7a2bbb3162198a502881565db4e1a68f2f9844aab22dca1d5a33590bac0ca3719cd0684f798c94d97662c4410a41c2b703cc225faee65aecb1707ddcfbb0893919a8d642eb031cd068
]
private def stream5_5 : List Nat := [
0x21a135c309686138e10b49020c9f0c088945756d24fa0c240ee65acbe3cb830892d55b493e830ca70c51c2253e5b7b0bb8a475854a927c58c1521648b57bc9a93621684088954b5096b08b87653ab5924b3493e83084346e3183fa902d69929b197115daf1a38be894e10e3cb32112a96a1334b5910c3b56d24fa0c2fd4086f374ccf02ead2bb2582044b2f458e1991658833024dc2d7652181c724d148820456585aab6927d18b122c0a056152280e12910aac28405326c9a6bf92389383022242ed9621da95d3a84cf12582056aada49f4186a100ac2a450a2208a72020c7094902162ab2470149321950998a165ab061125aab6927d0618ac8163a29b20db996b50820c452044494d965863a456b430b1602a1522851104521470949055648e02926432a24b8998830895053732d65f1e5902224e4e9d971bf5d306aa0b0266a31a52f547cc260852023a8f0e04819a,
0x2108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210844bcb21c19844aa5a84b590ed5b493e830bf5021336f374ccf02ead22c24b10612cbd16386645960cc4dc2d7652181c724d1488a4854228890612d55b493e830c8b18b05d82b0a9140708aacd3511291014d2124d927044422410d944998549091c0524c86542662d5a1669844a1d5aab6927d0617ea3a752d426781762b8331d14d9658d36e65aeca430a8449a181a224184494d965863a456b556d24fa0c2fd462c02b0a9142889c0cfd152146354928810b8dc5d30a4e1de43426b46113e0bb1c2052aac91c4970990ca84cc70229fa2a4160994c9724e1de
]
private def stream5 : List Nat :=
  (List.flatten [stream5_0, stream5_1, stream5_2, stream5_3, stream5_4, stream5_5]).map (decodeChunk 11 256)
private def exportData5 : List (Nat × Nat × Nat) := [
(51,0x500400008418204,0x188),
(297,0x2804384010000004004,0x7),
(185,0xc00000420000,0xc),
(209,0x412005a0000,0x0),
(255,0x440000008400000,0x0),
(338,0x420000008200000,0x0),
(358,0x101000002000600,0x18),
(365,0x600000002000600,0x0),
(367,0x2800680,0x0),
(359,0x20202420,0x0),
(357,0xa004a0,0x0),
(371,0x2420000020200000,0x0),
(380,0x42020200000,0x0),
(381,0x420042000200000,0x0),
(383,0x10090680,0x38),
(386,0x400040000000400,0x0),
(395,0x2400040020000000,0x0),
(403,0x4c0000000c00000,0x0),
(413,0x680000002800000,0x0),
(428,0x4a0000000a00000,0x0),
(431,0x480048000800000,0x0),
(434,0x440044000400000,0x0),
(452,0x49000002000600,0x38),
(414,0x2402000020020000,0x0),
(459,0x44000400440,0x0),
(460,0x40020002400,0x0),
(394,0x44200420000,0x0),
(400,0x4a000a00000,0x0),
(464,0x40220020000,0x0),
(402,0x4c000c00000,0x0),
(362,0xc004c0,0x0),
(485,0xc00020020000,0xc),
(550,0xc000000008400000,0xc),
(551,0x2a01480,0x4),
(567,0x101000002020000,0xc),
(372,0x1008000002800000,0xc),
(480,0x2040400022406000,0xc4),
(300,0x9004400020020000,0x4),
(489,0x420200204a0,0x0),
(404,0x810020020000,0xc),
(382,0x80089008100000081000000,0x3),
(259,0x8000000041800000c1800000,0x8f),
(132,0x616020200000000000000000000,0x0),
(145,0x880000000000000000200000000,0x6),
(648,0x4000000240,0x7),
(649,0x2000000220,0x7),
(103,0x220002000000000,0x7),
(463,0x800800c00000,0xc),
(17,0x8205000,0x3),
(23,0x420000000005000,0x3),
(494,0x8001800080010000000000000000,0x0),
(619,0x4001400040010000000000000000,0x0),
(602,0x200020012001000000000000,0x0),
(510,0x600060010000000000000000,0x0),
(503,0x202020210000000000000000,0x0),
(620,0x10000000000000020002060000000000000000,0x10),
(507,0x408040810000000000000000,0x0),
(502,0xa000a10000000000000000,0x0),
(617,0x81008000810000000000000000,0x0),
(504,0x802080210000000000000000,0x0),
(501,0x801080110000000000000000,0x0),
(500,0x5000510000000000000000,0x0),
(614,0x11001000110000000000000000,0x0),
(603,0x800080018001000000000000,0x0),
(508,0x300030010000000000000000,0x0),
(600,0x4000410041000000000000,0x0),
(618,0x1001100010010000000000000000,0x0),
(616,0x41004000410000000000000000,0x0),
(615,0x21002000210000000000000000,0x0),
(509,0x900090010000000000000000,0x0),
(506,0x104010410000000000000000,0x0),
(652,0x2010000001840000,0x18),
(94,0x1110000000a00000,0x1c),
(152,0x1400000000000000401800000000,0x18),
(439,0x2000200000403000000000,0x1f),
(505,0xa03010,0x7),
(658,0x8009010200000000,0xb),
(659,0x2100000000000080a000000000,0x0),
(660,0x1020000042100000,0x18),
(13,0x1842010,0x3),
(647,0x80000000000000000200003080,0x17),
(663,0x10000000000000000200000100010200000000,0x1b),
(664,0x20408204,0x18),
(665,0x800804c000000000,0x18),
(666,0x404000003008,0xa),
(675,0x284000008000000008400000000,0x7),
(679,0x60408024,0x38),
(680,0x1104000000002220,0xb),
(682,0x1041000002000000000000001200,0x7),
(687,0x908022000000000000800000000,0x7),
(688,0x1480000b0000000,0xe),
(691,0x85000040000005400000000,0xf),
(692,0x680000000080000048800000000,0xf),
(693,0x21600000c000000000200000000,0x7),
(579,0x2001000000000000802480040000,0x0),
(696,0x610c00002840000,0xa8),
(698,0x81000000214020c0,0x24),
(162,0x228000000000820081c000000000,0x18f),
(188,0x606000000000100050600000000,0xf),
(702,0x79000008080070,0x1f),
(703,0x908080004000600050800000000,0x7),
(708,0x1000000000000807430401010,0x1f),
(709,0x920000000008060814018200000,0x2ff),
(448,0x52f000000000600058600000000,0x98),
(711,0x46900c0004000422403000000000,0x1f),
(712,0x4c28000000004430443800000000,0x7f),
(713,0x289400000000830081d400000000,0x203f),
(715,0x452f000000000600058a00000000,0x9a),
(720,0x9929090008008500010010200000,0x7),
(721,0x289000010000824581d400000200,0x103ff),
(27,0x2080000,0x3),
(29,0xa000000,0x3),
(62,0x28000000000028,0x0),
(63,0x442000000400000,0x0),
(122,0x18000000000018,0x0),
(339,0x108000000000008,0x0),
(411,0x8000008080008,0x0),
(43,0x602000000020000,0x0),
(54,0x8400440,0x0),
(283,0x42004200400000,0x0),
(399,0x801000008210000000000000,0x0),
(427,0x8210000080100000,0x0),
(437,0x100000000000000000010041000000000000,0x8),
(298,0x800000000000000000000000000021000000010000000000000000,0x8),
(20,0xa00000c0,0xc),
(128,0x8400800400008010,0x10),
(134,0x8200000080008200,0x0),
(451,0x4a400002800000,0x34),
(123,0x948000002000000010000000000,0x3),
(155,0x100000000000040f000002040,0x3),
(495,0x8100000000000000e000000060,0x3),
(125,0x110c000005040000000000000000,0x4),
(262,0x30e000000000400050e00000000,0x1f),
(129,0xee008000c000000049800000000,0xf),
(289,0x4ef0000000000000449800000000,0x1f),
(264,0x10000000000000000000000000000000004100400000000000000000,0xd),
(548,0x20000000000000003000000000000,0x6),
(564,0xa0000000000000002000000000000,0x3),
(578,0xa0000000000000001000000000000,0x2),
(588,0x400000000000000000000000010004,0x1),
(589,0x400000000000000000000000040004,0x3),
(560,0x1400000000000000001000000000000,0x2),
(562,0x1400000000000000004000000000000,0x3),
(549,0x100000000000000000000000000100010,0x3),
(553,0x100000000000000000000000000010010,0x1),
(540,0x2000000000000000000000000000200020,0x3),
(604,0x2000000000000000000000000000010020,0x1),
(605,0x2000000000000000000021000000000000,0x6),
(517,0x40000000000000000000000000000400040,0x3),
(632,0x140000000000000000000001000000000000,0x2),
(637,0x140000000000000000000040000000000000,0x3),
(492,0x800000000000000000000000000000010080,0x1),
(498,0x800000000000000000000000000000800080,0x3),
(487,0x2800000000000000000000080000000000000,0x3),
(639,0x800000000000000000000081000000000000,0x6),
(641,0x200000000000000000000000003000000000000,0x6),
(638,0x4000000000000000000000000000000000010004,0x1),
(640,0x4000000000000000000000000000000000040004,0x3),
(642,0x4000000000000000000000000005000000000000,0x6),
(453,0x1000000000000000000000000000000000000010010,0x1),
(436,0x20000000000000000000000000000000000000010020,0x1),
(424,0x400000000000000000000000000000000000000010040,0x1),
(417,0x8000000000000000000000000000000000000000010080,0x1),
(407,0x28000000000000000000000000000000080000000000000,0x3),
(24,0x1020000,0x3),
(25,0x8020000,0x3),
(539,0x60004,0x6),
(390,0x40000000000000000000000000000000000000000000050000,0x2),
(376,0x800000000000000000000000000000000000000000000090000,0x2),
(644,0x800000000000000000000000000000000000009000000000000,0x6),
(361,0x10000000000000000000000000000000000000000000000110000,0x2),
(316,0x200000000000000000000000000000000000000000000000210000,0x2),
(320,0x200000000000000000000000000000000000000000000000200020,0x3),
(645,0x200000000000000000000000000000000000000021000000000000,0x6),
(314,0xa00000000000000000000000000000000000000020000000000000,0x3),
(270,0x4000000000000000000000000000000000000000000000000410000,0x2),
(280,0x4000000000000000000000000000000000000000000000000400040,0x3),
(646,0x4000000000000000000000000000000000000000041000000000000,0x6),
(634,0x14000000000000000000000000000000000000000040000000000000,0x3),
(231,0x80000000000000000000000000000000000000000000000000810000,0x2),
(654,0x30000,0x2),
(661,0x200020000,0x3),
(200,0x3000000020000,0x5),
(667,0x50004,0x5),
(628,0x8000000000000000000000000000000000000000000000000000000090000,0x2),
(187,0x100000000000000000000000000000000000000000000000000000000110000,0x2),
(193,0x100000000000000000000000000000000000000000000000000000000100010,0x3),
(673,0x110010,0x5),
(169,0x2000000000000000000000000000000000000000000000000000000000210000,0x2),
(681,0x210020,0x5),
(168,0xa000000000000000000000000000000000000000000000000020000000000000,0x3),
(147,0x40000000000000000000000000000000000000000000000000000000000410000,0x2),
(158,0x40000000000000000000000000000000000000000000000000000000000400040,0x3),
(685,0x410040,0x5),
(689,0x810080,0x5),
(471,0x80000000200010000000000000000,0x6),
(516,0x100000000000004000010000000000000000,0x6),
(694,0x9003400000009000,0x4),
(695,0x9041040000000000000000001400,0x7),
(697,0x2001000000000000802480040000,0x0),
(156,0x1210000004800090002000000000,0xa7),
(249,0x9041080000000000000018010000,0xf),
(704,0x8ac6000000000000804400000000,0x7),
(157,0x221000000008200814018000000,0x39f),
(705,0xc2004000b0408400,0x15),
(146,0x9184000000000600050a00000000,0x68e),
(707,0x2080000000000003048220410400,0x58d),
(161,0xa80000000000820081c018200400,0x18df),
(714,0x100000002000f050c08090200,0x2fff),
(71,0x5b0408000c008400840000001200,0x400f),
(719,0x8000000000800000000000000000000000002b010000000202f681d400000200,0x381fff),
(722,0x8000000000800000000000000000000000002b0e0000000202f681d401200200,0x3807fff),
(723,0x80000000000020000000000000000,0x3),
(210,0x22000000000000000000000020,0x7),
(724,0x3000000000000000000000000,0x3),
(192,0x800200000000000000008000,0x7),
(163,0x220000000000000020,0x7),
(726,0x4100000011004000,0x4),
(586,0x4100410000004000,0x0),
(727,0x420000000000420,0x0),
(728,0x8020000000008020,0x0),
(729,0x20000008200020,0x0),
(730,0x50000000000050,0x0),
(731,0x8010000000008010,0x0),
(385,0x184000000000084,0x0),
(732,0x800200004080,0xc),
(672,0x508040000001000,0x16),
(733,0x1100010000001000,0x0),
(633,0x100010001000000,0x0),
(375,0x410800004008,0x0),
(734,0x10400001004,0x0),
(554,0x10401040004,0x0),
(580,0x104010400000004,0x0),
(373,0x18400000084,0x0),
(735,0x14000001040,0x0),
(736,0x10011001000,0x0),
(737,0x2000001040,0x4),
(370,0x10c0000000c,0x0),
(556,0x10801080008,0x0),
(738,0x8000000088008000,0x0),
(739,0x20808010,0xc),
(740,0x80118210,0x8),
(356,0x88108010,0x0),
(351,0x41084008,0x0),
(345,0x11041004,0x0),
(741,0x100000009000000,0x0),
(251,0x400000008000400,0x0),
(363,0x9400040,0x0),
(353,0x8500050,0x0),
(742,0x10000008100010,0x0),
(355,0x8200420,0x0),
(350,0x9080008,0x0),
(366,0x41804080,0x0),
(566,0x410041004000,0x0),
(349,0x8280028,0x0),
(360,0x88208020,0x0),
(341,0x10c000c,0x0),
(343,0x1840084,0x0),
(610,0x20000000000000000000000020000,0x1),
(651,0x80024080,0xc),
(1,0x8080,0x3),
(2,0xc000,0x3),
(391,0x4180000000004080,0x0),
(377,0x1c0000000c0,0x0),
(743,0x140000000000040,0x0),
(0,0x4020,0x3),
(533,0x200000000000000000000000000000000010000,0x0),
(212,0x8002000000000000000000008000,0x7),
(211,0x4002000000000000000000004000,0x7),
(190,0x8200000000000000000080,0x7),
(189,0x2200000000000000000020,0x7),
(191,0x400200000000000000004000,0x7),
(166,0x80020000000000008000,0x7),
(164,0x820000000000000080,0x7),
(650,0x30000000000000000,0x3),
(165,0x40020000000000004000,0x7),
(387,0x1104000000001004,0x0),
(396,0x600000000010600,0x4),
(379,0x418000004080,0x0),
(563,0x18001800080,0x0),
(364,0x11401040,0x0),
(347,0x8180018,0x0),
(744,0x8100000000008030,0x8),
(745,0x8020800000009010,0x10),
(746,0x300000000000028,0xc),
(747,0x300000000000048,0x8),
(750,0x1080000000000018,0xc),
(472,0x628010002821000,0x60),
(655,0x2010000000000084,0xc),
(751,0x840000004008,0xc),
(752,0x8600050,0x4),
(657,0x2010008,0x6),
(754,0x4002000000008020,0xc),
(755,0xa0000000c0,0x4),
(756,0x2404004000000018,0x38),
(757,0x6004000000000440,0x1c),
(758,0x2004000000000050,0xc),
(759,0x31800008,0x1a),
(760,0x20100084,0xc),
(761,0x100000000000d000e00000000,0x78),
(762,0x682000006000000000000000080,0x1),
(763,0x286000002040000000000000080,0x1),
(764,0x4180000000c,0x18),
(765,0xc0000002c,0x0),
(766,0x1008000000000000410821001008,0x10e),
(678,0x50800028,0x1c),
(767,0x80a40024,0x0),
(768,0x1081000000004100408000001000,0x81),
(769,0x8024000000cc,0x60),
(770,0x5000400008000220,0x7),
(771,0x401000000000008,0x6),
(772,0x102002000008010,0x18),
(773,0x8100000000000048,0x8),
(525,0x20000000000000000000000010000,0x0),
(777,0x8206080000000000000400008000,0x7),
(778,0x8216000000000100811400008000,0x1f),
(683,0x4210000000001020,0x3),
(684,0x4020050040,0xc),
(779,0x402060202000,0x0),
(33,0x800600c0,0x15),
(780,0x8206000003044080,0x0),
(782,0x120e400000000000000000004004,0x7),
(785,0x23000800020282d6819400004000,0x487ff),
(787,0x102060000000000000200,0x11),
(790,0x8200000080018200,0x4),
(801,0x81000000a1042480,0x26),
(718,0x3208044c019002c,0x800),
(710,0x81404008f0040400,0x109),
(812,0x800090000090,0x3),
(813,0x80c0000004c0,0x20),
(814,0x20000000000a200a000000000,0x3c),
(819,0x8300040093008010,0xc0),
(701,0x80100002412000c0,0x14),
(820,0x85004100b1052018,0x188a),
(36,0x2200f0008,0x28),
(821,0x8300000082009010,0x22),
(822,0x686000002000000040400000080,0x7),
(823,0x20a200010200c244c0e018000000,0x41e7),
(824,0x78600400000000001d400000080,0x3f),
(825,0x404400060000404,0x21),
(668,0xa00000c0,0xc),
(513,0x12000028,0xc),
(670,0xe0040080,0x14),
(690,0x82840204,0x0),
(576,0x184400020021004,0x18),
(9,0x4001000000000000401000002010,0x3),
(82,0x8020000000004000,0x1),
(95,0x8010000000002080,0x3),
(31,0x100000000020000,0x1),
(52,0x400020029004,0x20),
(72,0x104000001010004,0x2),
(32,0xc001000028840000,0x46),
(6,0x8,0x1),
(28,0x4408410800000080,0x72),
(8,0x8100000028008000,0x4),
(35,0x500400022040000,0x2c),
(87,0x8040a66000a420608400,0x40ff),
(49,0x800020024080,0x10),
(77,0x1248000000000000,0x7),
(79,0x8604000000018200,0x4),
(88,0x9100000020009000,0x0),
(90,0x9045000000004080,0x9),
(96,0x100000008280010,0x4),
(12,0x27a58000808144a0,0x377),
(41,0x300000000010000,0x4),
(39,0x8020000000010080,0x1),
(4,0x4100000000000000,0x2),
(15,0xa100000020800080,0x16),
(34,0xa300000028010080,0x4a),
(10,0x8104000020018004,0xc),
(7,0x1500000000010000,0x5),
(11,0x9300000020010080,0x16),
(30,0xb704000028000000,0x2),
(40,0x9700400020000080,0x10),
(45,0x1000800038800050,0x14),
(16,0x2a41084,0x4),
(47,0x90800000c001704050c00000400,0x1f),
(55,0x10c040000000000050c00000000,0x1f),
(42,0xa02404b0,0x81),
(73,0x1000000000501050608010204,0x9ff),
(57,0x4100000000000000014000005040,0x47),
(5,0x9104000000010080,0x2),
(3,0x87054100200114f0,0xce1),
(14,0x10000000084dc45c429605200,0x7d5ff),
(19,0xbc8000000008614c54600004000,0x3ad),
(21,0xacf00010000820084c400000000,0x81f),
(22,0xc5000100008214c4d000005200,0x8777),
(26,0xc108018800820080c000000000,0x7),
(37,0x5ad3000102008600844400000000,0x2000f),
(18,0x864f4104210154f0,0x3e7e0),
(38,0x1000000000000000410831081000,0x11f)
]
private def exports5 : List (Nat × (Nat × Nat)) :=
  exportData5.map fun (i, bits, signs) => (i, decodeClause 268 bits signs)

private def stream6_0 : List Nat := [
0x732577594c346b16ea9bc22663254c868a7c0e0c9c83b092e5e20577c3d014677c975e104988ad47604d88a41be2ef82b2e554ec6b7549580cd67cc91545d15d11f38e641c16c4ca81cc48b27420cf684185949b03d09202ca216e2b26c68a51c562bb256a2ef89983a64864e4bb20995183cbaef8216e2b2721363453d05d905d5bab2ec023fc3f533eae695bc43fd380d8f00f157cd7600a58e27fa409d5b0cc2a8a6b11e004d8c9ffc776015d1fe1fa9ae695bc80d8f00fff61e87dd70fd4f8a7a5340cca5a7e099822ac86349509624bb001b0add603d1545754f8334069a09f82660e9588243154013f5d816d44e1c96285562a92d54143dbb00ae8cc9f82660dd927b87258a2ec02ba43e9f06680d3413f04cc10fd4c07be802979fb3f8f05d82ef951cbc22275fc4e416f788b54558555302a8add3302b31c9bc40aeaa394f8aa009fa2c0a04b0a5e027b5564ae2d5be5599784,
0x100f2d811cef979815d5972abaac2c053fa665559802979faec8e495b095f27cdcaff99ada71a2e0ec582725d9057565babfe5361f764636a9d5eec82b2e55756ec99ec977be4f457a81cc319bb2099919e2f632c047fe67857565baad5caacc8ff29b0fb5555bcc61b74dd922bc66b50ffc90c9c84dc26c2310df89acbb20acb7566b80268b0f0bcc0ae9936ee31f18592ade5057565c053fa6655007137d45813ba7a7978249ff8ff5361fe9a5f0f461495756558662cb78855e56530d54855378c29a26b047bc82663934642ca23d014677c975e4047d47445e3056aaab6eaa208dbc40ae9390c308660aeacb955d580a7f4ccaa00e26fa8b012a9d927fe3fd4d87a5f788596d555e577594c35a31add589b4aa50b17847d5330990e4f458661f009c8b28a5575495b748d59725dec7b0dd43ec87040446a2ca2b2e55756029fd332a80389bea2c04aa764995a155,
0xba24f1355c297fe5361f7ac636a9d5ef582b2c93c4d5712ab791abcf5e71321bdf278cb7b0fb48c532721c12f582ba3fc3f5347833fb9a56f29e9e54d4ff47b055b2e0287f82fab35b00134fe998a5d512789fa6014beeb9794ac243d165615d5956ec92e054e5aaaad652e9bd412be4f9bfcb7643a3e3457a449809c8438887c1e1b84e474a23e11f02bab2e55f05538ead559893bd44bf1511e6d529dcb63ab654347bd9470fbbd40aeacb955d5aab37f94d87de93f9236a9f348796c277b5f57bdf270ec7a421618e8f0dea04d5de81321a2c942f4826f232a21e04d088e5e8057589f82498052fb2fcaf290f4616029fd3314baab31faec97a067412bfcf9b76415d5972abaaa5ff94d879f918daa600979801d321a288ec1de804cc8f05510a902b42ab5945a6f39f49f90fc823f264bc9e8a7303f2099519ab012077d6e5694fc87e4133224790853111995a860808721bc379c,
0x4d6404ba62b7b01b2ba85d40acb256029fd3331355e56530d16c5b12776eb2a0ad122cd786aaf2e96ce4565242984ba4f0c044c410e2baff1fe1fa9a9e91ecb9a0ab65c050ff05f566b600269fd3314baa24f13c3eb79e9dd70fd1e021ddffd40d45615b0a348157149cab5846f25ed3dddaef70c6ff354f9b2d861032a1749c99f6039480530df6b1379293b2f13d75555a6f6192a6437be4dbd87dc4651c14f353825ee05748ac2b65926efe26ab8955bc8a5d527f66ff29b0fbdc31bfcd53e6b0836b5d2726f483ec0786e0a61bed62b2c93c4d5712ab791abbdc64a990def93d15bd87dc280538882410e095a8ba7354664474c4c664217b81179808ffc5a719c1ef702bab2c93c4d5712ab7914bff29b0fbd65ed18daa600923de60073ef930dca417b4159649e26ab8955bc949ebb79c55719bd864a990def936f61f711947053cd4e097b4137919519ab012077d4a4172a0b2f602,
0x93c7062bab2dd5ff29b0f21c31b54eae4381596eab579e4c86f7c9e8af5053f1929a50727826c10e057565e27e09272185421fe014bfd387a4aaead3d185f280a7f4ccaaff29b0f7d45821989d92ab290e16dbc42af2b2986aa42f195494d135823de41331c9a3216515964aa772abaa4990e18daa5075505ab82de30a689ac9485e41331c9a3208702b2c954ee5575493c4d75192ef63d8d148716aaaf383aca61b290bc610e056ea0e7d95a30d2022af11a97490e1ec08541e48702b2c954ee5575493c4d7516aaaf2b2986de30a689ac2924a41069790c6575024eedd41d950568c364555e5d315b672b506c9490e7927826c2ea057565e27e09272185421fe014bfd387a4053fa66553ea2c04aa774f4f28664aaeab0bfe5361eb2adaba86348daa6dd7325ab594bc614d1359290bc82663934642ca2bab2e029fd332a80389bea2c04acaaea927fe5361e978b76a90f92ef63d8d14fb,
0x6606375dbce2ab8cdec325def933edbd9118a68c4cd48702bab2dd5955bc8a5927fe5361f7ac33031b9ebce6f7c9e327db7b12314d1884e421c0aeacbc4fc124e430a843fc0297fa70f4955d5a7a30b0104d3fa6629755667d2ca43894e4b815396ae0b594ba783257c9f37f96ec834c868af489281390a5126059447c069c6b27b420ea3d710623e04df07586e21610881bb727c013a5223853026e3160f802f06cb956538ead56277a85b6f4954cb61950990def453ee4a051ce0c57565e27e0926014be4310f4955d5616029fd332aacdfe5361e7e21c3930e4257c9bb279ab6ff395cd6d38d158b04e426e1f008702bab2f13f049300a5f21887a4aaeab0b014fe998a5d559bfca6c3d9904385b6ec87e4637f9aa50755079b23dab82a7778c29a08e8c8bc872643815d596eab323fca6c3c871c1b1b54aa81ea182bcf148bc856a4381596eae7b7be4f457a8633234a0ca684d8,
0xbae1ff013f21e1fd6f1f42ae2649d97e0d9ad8009a7f4cc52d650f58276f06effea06a2b0ad851a4113aae07dd4e33eed9f49c5a65b0e3b2a37be4dbd00386eb28aebc124df476d97014fe9995566c4cff00cb82d520e588b146ee27219b8b6cbf18595555f355384ad652e9e0f83131f18592a9062babca27219b8c2c9548702bab9a1fe1f8ab65c050ff05f566b600269fd3314baa24f13ff29b0fade7a6014beeb87ea7a7947b29a9b5c8615090f4615d59556577ff503615b0a10e3ddc14835b5bbd76771e6b1b050aa76f6104b628f0ca8decfb42c14816515d78365caa49fbb82bab0ab791df52ea93fb37f94d87906c6ff3050aa7cd96c3081950ba4e4de907d80f0dc14c3720c565bab2ab79083def93d14fb6f64280538883802b504e44662463ce3285820c45e8783012290ffcc66a33d0722418aeacb7565580a7f4cc6f22975449e27fe5361e0121c2db7b4,
0x48c8d2d9c970083d0cc3a65b95e4c025043c014bdb38568556ca91d0b483e221982ba80a7f4d00f25606d802aea19f96ac567ff1d60002979f8351fcfc8c2c435a97b06d36490eaa844cc81e4ba51e987e4171a0db6721c9e4a26cc47b00b69b25550fa075e7321c4e3e5e8c46ce0aea029ffc61ad3403c958b54cc014bffca0d4e7e4dad0de35a916dc9f25550e947a61f904640b25c7cbd1882d8ae9410f004fcba4724ad8254257c996cc788c1761d2927e2a938dc0ed9b5883c6e95a2c971f2f4622e905014ffe30d69a01e4ac27802979f910d6a6ca98adb10d581c4ae7e414053fa68283f186a1e4ac0052f5d20951191a4fc80dc740fc82c6c39964e20ba814053fa6807ab009e46a51e66caf8ae1b6545d2083df59ab2ba35041e4ac27a81556d89f59aa63c4625793d19c6dc7cbd1887e415d5842b99548c350266f062ea632d42a90485515d7a7734,
0xcfc5d46d713c14077f4ffe30d69a01e4ac0db2a796abef147e46348d66c0595e3e82a90aa98f1185ccfc8280a7ff186b53ca680792b16abef9f8052f5461f910de36ca964c331c95544ae7e415d54f2d57df3f0f0052fcbd1a95ccaa4618a7a3d3689a495ebd13cad443304cfc5d443311a82ba80a7ff186aa8ca6828353c0f2562d57df3f00a5e7e46a51f2b95c30d90a5951ac0568cbce9ae65520a7af2692b5113c3f2099f8ba89301d22badfe029fd3403c9581b654f2d57de2b3f332780297ffb830159f8ba83f2476a096286f1aac006d19b24e955c5941d79ccb115d4053fa6819a3b5043c9581b600aba867e5ab159fd603fc7e97e2e90ad85705524b60dc431a112ec55c2923fc462a793cb19cc1d0ec2c449bc4da20410c884c2c4b115d07a029fd600fd2fc2b615c15492dc4325d92bc7d04e72fc15d2821e80a7f5804f584002979fa5c12609b4d7c34b666e2b2bc7d04e72fc,
0x6d953cb57e38a155f7cfd4b330052f3f06a9086e030b10da378ddaceda0715aa433f1750f60da5550eac44e3a06404d8792e0074a2420574fbf1a8686a1e4ac6d6e492be4aaa2b9889b3f1750cc406c87dac5741a8792b1b5d732a918673451e52c294144113af1b6d4cad4485243cbf6b10792b0cfc5d43e9087dac57501dfd3fa6807a2807f9369581b67c7142abef53c52cfc8908a348d014ddae612a90814077f4fe9a0a0fc61a9fe4dd4f03c958b54557df3f00a5ea8ca9f6b4378d388393e4aaa1d5863c4619889b046649ed384840ae93c1e2da28353cb5455dfcc8164e2ae3e5fb6e1a8f6b03e92a90e686ea1c41b39bcbb91995a8ed51d08bc4c47c89083880b1b0e614071088816a4dc37532117924c3c4e20267e2ea1b38fa415d54f2a74f078b681adab9fefe014be2795ccaa461895555cd1479ba528b25f48e3e5f86c9836bde4fa88ccad056a11d1b58b1b0e614071c88853224c02,
0x14d00f2562d5cfcfdb295b0ae0aa496db00d08dd536127a331a71b28ae93d01dfd3fa68078b6953c4ac5abf18ab9f9fe014bcdd2b45938aaa91f48e3e5fb695b86a9e8f88661b2603882e90c9de4e988ccad46ca2a9e19a3b80efe9fd3403c958b55f78a52ce96348d66c0595e3e82a90aacf6d08bba1d22ba80efe9fd342a78668ed410f25606d96abef159f8052f3f1d286f1aac046a15c1b014deea9b08861f30fc147aaa365771928603a4574a0d4f2d57df3f0f1912a7b2a5928d4ae655230cdd4a3d3689a489c3531f208d415d54f0cd1deff014fe9a01e4ac0db2d58acfcfc7495b0ae0aa496db0110ca6ce915d4053fa682821e4ac0db2a796abef15f1a7802979d35ccaa415b86557cb9eea7a3e57c364296548663751c7cbcc94d24981f18748aea029fd341410f25606d9159f8052f3f33f1750748fe6b99125b525f4856895e3e82733a457501dfd3fa6807a2807f936958,
0x4febd8ac41180d2e3e5fadecbbcc0b11981cd6a0e89b28ae9414febd8ac41a65c01ca332989baf47b28ae9df6922829fd7b158836c0f4527ac20c6bf5005aa415bc1d0eaab5009b8a0536d08b2835625a876c2e45747faca9eb084077f4ffe358e450aafbe7f4d00f5602e6953c52ccde98052f3f2562d51b63b8b1a4ce96e031f18581ad1a5c9db40c74113a3e0705889a97dd0d0d43c958dad258d30c6dec0439722a4c3ca0b9a3a147aab3d9aaaa03a45741eaf6582dc0770aea03bfa7eb1ca680792b036ca9e5aa7faca9eb087c7142abef9fd602e68a599bd3bae1f8b126e2809088ed413a4b68ee6368d2359b0155706ed520ad93da36d085262306d9f513685ce76588aea03bfa7f4d0504ff26ea781e4ac5abf18aafbe7e014bcfdb2a1bc6ab0157164e2bb6e1a8f88615c0d7a9ce2064a353793e61f81dcee133c01b3fc6361cd3124f46a0ae8ff26ea7901dfd3f
]
private def stream6_1 : List Nat := [
0x1b188c239c6c39966140798eecc3165ee3b6737946656a2393a847226923bf6507186c78d8730a0f1ccfde4f93fe6c626923bf39c16379ce5371b1ec62ba3f01bfab491df7df7f80a7eb1c8acfe9a01ef8ea789e00a5ff588c1a4034b8f97f0661b531e9dc3794660735a83a213205cc0030c434e5ee3cb80398362330ee057d310f91f20f43a346e212770134935b44e8f8f49391e8aebf56923be014be027e7ad13d6cc3de73946620f039ad444e2a32640b98006189f098d87306c8502330c361253111dd1a3210930c547bd6f58aea029fd3403d65048415a64444e8ffac939c6c7ad5c6846f39cf8fb18729b882c7d6271874739d31039f1da10242c2c79ced62b282421274dc14b2421b1d31121026a40735a83a624205747e03603bfa7f4d000a5f5ec507652e693a1e3a05c8ae9df6924053fa682835ec5620db0fc06feb58000a5f6142e4c896542e4574efb49141,
0x22b3ff8ccc864426006a23028c1dc06d8b4c72770114603d389dc1b38ad4e34ee0227c26a5794605bc9ea51840a2002719c457501dfd3f58e3ee5c9f80dfd5a48efc567f4d00f54f0cc9eb0818676d850dda0513a378daa451e7f01b61300460e3e5f1ce361cc28119867ef27c9ff0c313f650c82c24f2ccb72431cc9804c0126e0a1921028609a48efab41a9355fb3f86361ccb30a03ca19e93c8413707f013491df3f83d20fe02ba3f01bfab491df7de03bfa7f4d00f2c722ab009eb080052f30d8da365b56c22636c016a9056f0743b5009b8a03572ca0d5896a4340c315d1f80dfd5a48efbefbfc053f58e4567f4d00f27ac20618db1588ad844f8da3f0d5ccd8c460e3e5f1ce361cc28119867ef27c9ff0c313491df7180567f0c6c3985078e67ef27c9ff36313491df9ce0b19ca6e0a187f03f80ae8fc06fead2477df7dfe029fac722b3fa680793d61030d588ad844f8da3f0d5cc,
0x1f1ac7228557de9a01eac05cd2a78a599bd3bae7f8027e2c5df6927ea06c2a5c98749eaa76d035488f51382813004603e3f844e1aab406d8b4c732ce6ae19ce12f8588a3a0b6d831e8aea933f01ad2477df7dfe2b3f0f0052fd54ee0c6d1ae108f57e174c7a66aa269241515b089c7aaac7423d15d5267e035a48ef8044603e3f8582bf0ba63c72276ce2dbaaeaa2ba1181f80d6923bf159f87802979fc1588ad8e363971f1b0e61408cc33f793e4ff87f010d31e9fc0575499f80d6923be014bcee160afc2e99378d756d7486ab13ed2e107a61dc04d2477df7dfe2b3f0f004fe036c3b82420ee02ba6923be1e562227b1d1f5ccc31fc04d248f78d555eb5b5133b80aea03bfa7eb1c7dcb93f01bfab491df8acfe9a01ef8ea7861d82569fc0cc86442601dc0351181baad0e346d8e3e5f1ce361cc28119867ef27c9ff0c3151a02ab50fe02ba4fe034d0b04ad6923beb1c,
0x175014fd638014be9a0a087abd90d8db3d58a04567e568fd59a1aae1a5cf0acd866a3430b9133c19a08d4de51981cd6a0e985c883d6547c45a43b115d2ca9eb087a67f806e6897dd73fd013f54f37f332969fd603e358e5342283d9f8aafb962b50ecc957b141ae655221ba06d51b62ab7445021273b177da49fa81b43ecb49d943eba35fa85c9622556d580a7f4d00f7c6a5f634691acd9dc1199764f6254cbdc73d62332f52a03750634d27622ed49e8ea03d60e60f58252c8d8744af0ee1c2db6ef45cd271cca81bc9db07a0a2a13180808b96770133619a9399dc05752bc5053faf61932dba6dde8b9a130a805c8ae955249ff6256aa2293ec44aadab014fe9a15397364eab3daa82576b009505742637532f71d199d8a691a76a67622556029fd34002979728ceab3daa804a8d606ea0c69a42e45014fe9a08dd8d19b0cd406f55107aca92bda40b915d1feb2a7ac2101dfd3f,
0x2c72ccc60a8a02d4140922454f3f2456be2c6d1a46cb70e895e44d1f115d407e3b32d409298cc7fbebfd87a97d8826c691215ab1c0acfcb950402a9a8103d1404bfd3f3437eadab63ca6c1367ed94ad1faeaa570ba5f12441927ac7c44d985040366632a6cf06683e9408b503fc9b49597dd5752ecf99daa2f928f81301a2bef12308c8492e845a19feaf2f8c9a2480ae7c44d985040366632a6cf06682d4202448b9519082841a3ef1257c822e5a9311220b88e2d0c896636ec92324045e1e292899e0cd03b8232089042465cfa9ba9eb043e0496f2077017983d31c7546aa2ba5043de686cfdb2bbe06ba9269ba59a0cf06c23ae8cc45f6512821ef3437b2dd2fd87546ca2baf3078fcf8887c3aa1d48570d94501a7a534128b915d1994de98052f80a7ff1ac729a16663450796a1d9e7f140255ec506448a8086d5350215b6afaa36c2e7b16368d96e1d12bc89a7622,
0x12e220176cbcb85218c811915b4f64e992189a187f8f66b488c890c494b50f5541f3078ff26c031eaa915112aa4b74cb6eac20c1f40a809b429448664c42256606407c8494464f9263e5ee3a3324315d2a21296a1eaa83e6ff1fea6c3c0297c04fcd98494ae186e5ee39930c926234331bf668346416a6e08d1792e22024419742525138f978c81190828ada2e311090d1990a02d751d14f684c415d07a280014bd41f3437eadaa7eb85df036e5a4cc88ea47ec529355150f1edca20f4503d5b540297dc3300b95fb14a4b8457549a827e21215c30d35dd49728aea93507cc1e3f4b72ba36a8c2b65660c8842417aaa0f989b00c7aaacf6a88956e1ba55415bd660453265c22ba5447aa014be027e6cc28fdaa4a570c372f71dd412e173430f683204c0232043b86e112a225755024a2ba3fc0297fa6667d7f94d87a97d88265ca821ef3437eadab01b1e5363e3,
0x14c98828e830faa89cd4992789a4af8fbb5949a6e93261092997fc02eab90904de46aef407d04c84b312084241526e6495f1da6997fc02fc38d7359f224529a2067d028e3e225482a2269494549e26014be03d8c7415561eec186be22cf3d41e7ec4574b2a7ac21734bae1fffe80962fa5355b30f334cca5d8f14dec4132e43d2e2da21c1cc588ae9f1ff1994b3fd4d87a52ee0f7cfcb90f45016a16600a5fe9bebb104d41f3437eadab01b1e5360fd2e6368d2365b7343a25786e46dfb11342b6536f69f6ca81ce10124594036a4c84c61db25c2507cd1edcaaacf7549932b3063c46173370ae9f1ff1994b3fd4d87a52ee0f7cfcb90f45016a0014bfd37d76209a83e686fd5b560363ca6c6aa568fd5259804b9fb14a4970ae8b93fc0297fa6a087bcd0dfaacf06685271404a5a87f94d87c04fc4242b861a6bb66243324988d0cc6fd9a0cb5370468bc,
0x25f01ec55891d0c36ec0f889cd49e270100dab64be2a9caca6aaf6d38575fe4a80f53c6c29372a92bc2999cc09d27898069d6ac2aa98076d34cbfe01726256535596c2aeb6d76daa621a702dc3c049e078042094003844241d6737f66f2b9b6a23e224711922424113749e26014be024246d5df76dedda69996c3fe01755d6daee9d128463aa398214e11e00ea83c01e8538231ccdf07381d7f170a5384de47b59519ac0e74c3d045211cf689bc8f3f267d80edec14c377b444243339813a4f1300aa601db4d32ff805f8726256535596c2ae7803aa2da3c01e853abb08c7337c1ce075fc5c28da89530a90bc60d65343e413104a9873526014be020ebce7635945480384a98c4e02015624742b2986f56a90bc60d735ca42f080e914ea80e1199cc09d2789c040242477f552626d34cbfe01755d6dd755521209cd4992789b792f39eecd374ebb7a06ade74c81f6904,
0x20e08e4c43aa1e007803d0e71c00ef80bd323c0130a4df0a667302749e270100dabe8bbfaacb629d4cbfe01790f1b0e4757657308f79a620f435c7f814c629019fa24d198e6229cd821bcd6a17390c4c6cb632b37c52227326e14820337c0a5b0f0c37203aad0c0299be054889cc9b8c746d44de4a732a1e74c81f690414e9c2b54cce604c937c6997fc02edacb60c99eed6526937c1d53d11d7e19cce89bcd6a173f44411a8b27891a3ebe88833a3f445128463aa3b913a21be04c693909b87b03acf38c8a062e1c9a03ace6fa94810508ec20e193056ab9a9324f1300c74355556b29eef0e4c43aa134011f8673de4fa841c20c0e7274515b51046a2c9e24685342680a452683064c4137929c7d096624113204d06543e2228e26d0fba70aea9324f1300a5ee687a7f92a03d4f1b0a4dcaa4af0a6604c1c568fd55114e7c769a65d58ff805ebb55e3a00e12a629354462601,
0x819e02730e573a620f3d19e704520298406780131b2d837c4510433ac1d50e13a20a5b0e624f57f76b287003be1e1145144e1850444126029a390e0024cc3cfc9bd200786e4b30373800b85c4ce0086f1ad4f52ffc1e04852e96c5330f3f2685848c9c890c3a64135a84681db39cd889ff8ab979378c04a8e420a8d3111a08106c5b1170ae64a24ce008cb0a34b56f186affc73fddba50808509660830797c25c78d8724e4dc64b07001398933800f0035a65e3ec5abf76b29349d11330f3a640074824b30e0023e017b59a8ce88224f1390a5d3d8fba70013fe01755c7802baa4c93c4c0297b9a1e84af0a6604d294bff407aa5578c9b6141cc691b988f01df855db96c53a997fc02f218ea11c463d007094b634cce604e02a981e01072997fc02e4c4a444e6ff0347795cc780254c6361c8eb2345cca68e882620999100491ef3173f2653446410704a98a4f13808055891d0aca57778c,
0x151367594c23228343fc1d41e370e23a6256c09b83e49262360f15445898f02428d5bff1330f3f2699042c2463c9391c0074c14db902609ad43c66fc4162b9e546c4122e14cce604d4b3e036ac691b2d8380532ff805f05855531959be2289619d509b92903c0556840c144c682eff896c1f32b2982a067807a60eb118463d0c144c682eff896c39893f74df11443ac1db07a01cbfc0f982d5ce00a98854e002bae152893ff432c2bc61ab9ea98fd615f74f81829f004e66d769a64780da8893ec5530effeb0afbb82a3299879f9301dbd92cc0ddb5117a1e079c464575c2999cc09a5297feb57156c68d6d5196146978c353e036223e02661e7e4c079662321f51062160f8023d61f003986e2e68581e4f8029cea3de4d95ccf8023ce0eb9ac520233be0a27ac11e82a3647918a41e704c6b9a5b0700a65ff00b9e71dfaca2a732b37c4510ea876cad4396d5b5131b2d873126744f7669,
0x4c833b60910d73d50171300a5f018b8782e0aab3db76095cbdc7367191e53800bc520f91749423393ca3432593644cbb75080052c40c0f2251745914f08dc8987c35d5840075e21812099ca6409b8c5836457402c053c49d890bfa665aa660f626014bf7f8a1b633f17519fc12c7c20d85876bee86f1ad4e2a2db93e4bd31379210430063048ae83c49e2697c5c3c1706815567b54021a0955d20b686c122ba4f12762424ccc545511006cb5d654f2813345c3b36c457449d890bf80f93c78980699966333392b9986b625038ac5c1cc8beaca2a22ba2c4935953d610f4ee6975c3fffd01a7c53d2a3950c332512a4dcd580542766a8be94d66ba279a0e070aea9e8b2a78b124ea3949e26a843fc037344bfd3bae5431cd0f4e169f06604fb380a556009297610ff57330c4a839f7ba25035488e82dad8e0a86d1bc6b53d4bff07812146ae092f2af51b0113789c0
]
private def stream6_2 : List Nat := [
0xa043c49a5ffe809f955824133b53feaac05331e326cd9f370c870f45dffd40db9558160cabaefbac68db33158a7a226c6023409a7f4ccb568124ceda4cff9ec839549558a2a7385616e9f45f1b27d1147aaa87892ee083015dfb975db04d9127ac2189d271eaab40927e0b9ae555021c0939048ae83c49e269eb08004fd614b122a2aac54c52f15784af9336ab12c1544575014f1276242fe998a5d603fd6100f2a2bb8335ab049b2fa5321a10e16c41ae6d20990676aa22c4e02018b8782e0aabb4dd23c82f11831dff0b9ed222674961c7915d40493b1217f4ccb54cc1eb086ff5cc8a1b661b83aa40d72815550e1b4906769b220f127e0b82a809ec95da4d9a348d377691382a88364d916d34c98eff805e230b9ed22cbca779e2905083ca16a7843da0e60d915d4053c49d890bfa665aaa5d603fd6100f2a2bb833412fa5321a2d888704ecd9,
0x450db33ff7529e375dc14574c5f84b820990a0f9c1890c4de1b227083d3209159bab3100c8103d014ac3701e2933b37125135c23298f6c68899622ba073670159e59bab313fe3501f973608064081e7dea79e9ee6a8dd70fca1c2b7d1c31277da49fa81b0adc222b3f2c5134443540cc84c00d446138ab538d8e72f71f1b0e61408cc33f793e4ff9e8886d834ab427128c367271141e0c880296224fe451708cc4574012e64081e80bc50adb8412f44574013f4d5cf033e3d5115d5d70ff80dcd01d724b946592cfacfd4bab627b490fa6657b21380e15d1fe01b9a25f75cff404fde9aca9eb08163899260e0f362a8d271ed0235e8e62099db00ca4227fd52abbed24fd40db96998f1fbb0ab48293967cb629d4c82eff81ee43070a81a4c93c4d3de0b99db54021c12d9ecd57464dc33fcc45757345953d61000838b1c4cffbae7a6d8aa349c7a3534c,
0x257159fa22ba5a85963fc1fd6f1f41521857c566c6435ad31dab40823e415d1fe01072a297dd73d1cb30e33f4b7fa0338a79f94fe2be3b37545e15f026834b126986691a7115c229c849f915d27313905fc7220feb78c34b1e05463271167e7f972a84ade48633115d1fe0e546eb901009fb738d47a6d9acf2cdd553c0fdf74f1721e90258398d603d1a4cb177da49fa81b0ae0a89bc712d9c5f9d9c4611386aad08d569a924724f8cd4af3c23c297c39c7a2280d9bab31ac041411416587e6e11143e4132ce8907e45d534c3b48d064480f905660fda48efbc7113b043dd4fbc047c9b388c2270d6715680271ace220160a08a01f20ae8fc06d983f6923bf4980640897e0b00c0d6271ec4612141cc0f430513d313788603fc0623d011ea5204142002b11cc0ae9904c122a4ec100c8103d660fd3dd4fb9b2ab8c1413b8465a265f47b3491d35dc144ab8,
0x3aa55124b3404fc400a45c9257c967415b3f9f353f1b40260bbfe3071d7e97d6468d38514f888c89044f268a37291121110b0418fa4549b32098154e32a88495520568fa5b579f93d14fb6f624673014dc00f0d239a9d6291132a33581d8089bc4e01481068828fc5b512cb94907200892cbcc68a4c01526a8854815a092809d652f38b28aea55756cd01ff1563b26c3cfc40072495f24ad995cb6165fe503f346d00bbfe0f0155956400123e26bd156513323b1aa7196af3cffce4f454c82472342721360a686fc2000bb1d5f29ec45756680ff8ab1da7c3e893c4c027ea8e4582c289da1a3b04dd59549520d6bafe56530d1f22a42a9236dd2a6f185344d608f7904cc7268c81f20bab1ac801a28f926b2347c82bc25df2a93be4d72290004998d153210ec9aceb60de11d849707c826e6dd9ac8d9c45747f8041ca8a5f75c80fa3964b67ec38cc640938ad43b31f23f29514bcc,
0x29384cbbb2d8a75385752a87893f76b78d2077c3fb3407fc558ebab49d8326c3df589f95350981aed53050ca65b14eab653306d074ff84787d2520fa454e8569c20f404775a41389d3f8569984c015d00713d4e552a63ec10f71e4990729c54c2a7013b843b006b97ca4b34dd28652aa7cd1b41d3fe3e9c1cf527c0e63e415d004fc5d8b0a218133b483fe45740e00fa389ea67f87f26dcd51ade0547833fff61fc7866c792697dd72027ea7c53d22491ec1f252758487a3ab2aff2effea06c2ade42005538cb6af3f267db7b12314dc00f0ebb353ac3c227b729a74b608002ba07007d1c4f533fc3f937fa9e91ecdcd51ade0567e49f1e9786775c63f0f8f044907c949c3d255756b0855e54d4a7c59a916182a6153809bb02f906669ba50ca5e68da0e9ff1fcf93f4e0efa8eb2345162407b41d87f22eddf1515259fc8ae82b3f24f1300a5f49c3d255,
0xa621c284047214716514b632b37c1d525204d83e855641c13fe017a4c78092aa4098959490e25176241c59729ec44f189a0d524b62455d03e915d127898052fa4e1e9c2924aff407aa55b883c64a854492be086a92539dffd61520048529996c02eff890c391d57308f79a621f3129fe0ff8298db11e88ecf74a694e15d137d5fe2ac7655c4c83a748529996c02eff83267d254931291139bfc37934573a709ff00bd263c04955204c492643fa45d89071656369c2ba076e601f478f0cf13d4d8f24cff5452fbae7fa027e0feb78fa930567f1e07843d60ff349c3d1d5a741e07c7b0ed2f417f708a667d2effea06b482151dc7d13ebae3f538ce532d82603cfc9b7a0070dde115ae7843ce13e098026163fd297894ebbf48ae8ff0fc1c01f4713d4d51ade0567e49f1e9786775c7d49a3c01efe69387a3ab6663e027e9547c9fa81ad20f77e9b8427f4cc85627,
0x8a21d508495aee221b80e33c5a0fb11332247d45e7e4c0746414d351148ecc8d440729a08e8c83d00eba889991f3c52335ad4f41a88aea0f24f130ce9387a70a49293db9ffbe90af28925d014dab07964aa1aa49a8b0b129ea50de375d1e03ff2428d5b2299879f934c824685827274a7046080c5279026b615a84681bf2469ce5721201f38589d27aebff1572f26f1380c046085468343fc34e05b95a86469888d892a1e2c88b85a4f13d4529ea50de375d1e03ff2428d59a2998e4d3209193909b070437e26b35113ff1572f26f1380c0460820d0ff098869c56a0a494c492a1a22ba26f85c4ffdd8c8529905dff11291d31d237512a4988ff0a444e668ef2b9ea227fc02fc2cb609b596b29a8e361c8eaec9c717308e46898811e98870a2284a520ed87d0bc5c57f7511522273de5797d4a407d45cd1e88284d63a35a8d47714081b53a5c45fdd444ff805e5b121e361c8eb2345cc9a011bea534,
0xab9793789c046220d130840c1fc3864dc1d27fa3f815d06b49924f126c2c54c2a7013cb669066e91c623225425417ae611d1510e2ce78d8ea4e4a0d19134c1f52981f21c5106bc2d264b1300a330ccb60171b811d16d40cf0139e363abb323408de522a0f524f88c8a935440f006e02808dc1194645c9a640e507bc514718201e93c4e02014648e8b6d5205f885848043705907a0464549aa21194644f39eb06e0296c02eff847814805328e2182f115d127898052fa4e1e9fe4a80bc61a921b785ac06e294b52868d038dd76ac04a8f01ff92146acf155d331c9a6412327213611886fc4d66e22c4c7812146adff89bc4e03cef5441a3380a489844c41bf1c326e1e22ba24f1300a5f49c3d0354f1fb717244a84a82f5cc23a33a26bcaf1b98434c1f53e46e22ba0d693c4e0201d461990a4b60177fc6e2474236b98b690732b37c0fb1908754dc457549e27fe1e02da92aa208c568337b1,
0x11d3b114861c8eab9847bcd310ff029a6b11c88ec3877114040389b1fa8d332147fc02f49ea7c78dbf49a24743a22dbd88a5b149e263c05b4911e80ebe18463a43444fa94810513190309115d1fe0ebae2a3e88078fc4d8fd4c33dcde1a7c53d13c49d472a19014aac0526a84a741e97c3d38525ceec42bca249548ab011d095247a94378dd746e0e2c850d176032299879f9348c9c83a41d423118a829a0639c2c4e93d75ab345331c9a6412327213611886fc4d61a22c4e93d74d155e9c8789a2226d3c49923a8bb01858488a93c4e4294c82eff81e044a92aa40132546e339e363a9ca2833981224889f52901f21051f8ee22ba809ff75c072a2014bfd1e3f1363f537869f14f44f12751ca8625560293542067b9d3b9d07c3d097f86d78c35dc5194a5a91a071aa88b1629b560cb5c52562878154890a7623f84cc3cfc9a464e41d20ea1188c5414d031d88b131e04851ab,
0x22a0cade16409f529020a11e87294ab98b20575fe3fc1ca8fa3b9bc34f8a7a27893a8e54320295580a4d509898078f4bc33bae43d18fd4e9dcefd615ec4fc06bbfc2da3124760653b8e6a98490d8207a08a42391c24cc3cfc980f2cc0dd190fae5223be1e11453845185024c11d08e414f7115d70a49293c01c4f5363f8f24e02f1fd21aee2474ca6b995488a04f2db45330f3f2699001cf792cc1ea23233b22a5a22b44071641e80ef99ada22ae6b402fca640b21597f45902bc53789c04da1eb2e31a4e5b4475cd629077c3c20a36888f4112d321595e4ea08d8b44740784b44501d76e2f380edec7004b337116bb7181f7110eb9a847e1ebb5c2a4f1380805379b8ada48c4a3ae6b14808cef828ee223d02311308289e122513ff0bc7a04622610513c26e22ba3f0078f0cc0d77f8524949ec4f5363e03a888c24294ccb60177fc76215e5560dc413431a3548,
0x6363a93e0e50784904422c88b2f71c935d2546fa93b1190ae11e722903af38574f0a781db9807d1e3c33c4f5363c933fd514beeb9fe80d3e29e951ca862512a4d5090f4e151cfa93599d5336e89e51242a957cd25751cb5858efc2a400470aea9e8f0a7bd124ea3949aa1313070078f3fd514bc33bae43d38580a55600954329f1b9ea6c7ff8fd4e83f9cef81b0aa39296a7a91a071baed74780ffc90a356c8a661e7e4d32074c48d218858ad80a604a9e8184121bf10920613615d96c556a2a908d8fa46288e162749eba3c090a3ff35c49c0ec044c21e11c31d25530f1cb62991aa47d2c88aea9f1ce854fc0e00fa3c786606dd73f577cff5471363f53dcde1a7a27893a8e54320295580a4d5094e4be1e9c292ff763eea38461214a64177fc0b21d81218db0395cf79a621f27fc470ae9ff00b8071363e5b1a9f1f0178fe93448e95ccaa4450262c81e80ea118f5173,
0x2a78fa9355b05f8277f13a4e0e2230a647b1cc0f4071144e3e5a5c71c5e7e4dbd003a3210b020c1c443e26073b3597c0e22ba6451c1e7853c0edcc03e8e27a9b1fc79267faa3fe80ca7185809dc21d80fca53c7580a665984c8cdb85740e00fa389b1e8eb043cf0a7b73e3c33d4c933fd514beeb9fe809f9411614b12618bfc3e998c8c76ab063e2ab19b84a8a55d80fc9af34bc666f546b079e329c37471846d92cd06782b36e06f1b1d52592346c014e1911405a607abea7c83ee0e68284645b87a838f8a6e4b7093809b43ee5c752ab22a369786443c4574f0a7bd124ec487e070078f0ceeb989d851410c7a3ac10f6e7a992a78b0b15306edc22c9e1591644494d2f0c88788ae81c01f4713d4d4104ac05e14f1276242fe999fe3fd51c361e7ee3c33bae58518f475821edcd2f94e30b1530a9c374137603f26bcd20c91a8678d51197d98358bc0e339cae
]
private def stream6_3 : List Nat := [
0x7d03f429b2a5a817bc1d25a8a888bf0f7990f96f7ff553c018e86aa34aac97598d362804ddd82b72355115d278fde9cd03a3fdfdf5546667269b2e970ae8ff0747e8eff6fea6c3df501009fa9f14f4a6817398d5296ce4b140da0856150f8b002be495b1568aa8bc0277eaa8134154643a1292365791009d5732a01f71a34259115d6fefaff5cb11d4f1990fa7c7991c2ba3fffd0100dd701ca8fa389ea68ecb25991c76699661345e01c2ba3fc020e5452fbae23b2cc38cfd2de8e27a9ffa0254466453f8a57c4b12b78f1a7acc66c5e20cc88ae10fcc7b19112a612578440e00fa3c786649e2775c64693473371dffd55708e13234983803e8e26c7a3ac10f3c29edcf53e3c933fd514bedd2aa5307a1baef1b9fc540b96a385740e00fa389ea6f0a785f8c8a383dc7866c79267faa375c809fadcd24fd40d857dd1c6dc2,
0x3c7ff990f8e41d19c3742cb71feffeaa797f473ea0201b37c65f96d25d0c82555177ff56926aafd89763551c212bcbc87a26442a5099b069a3b817e24e98c69c5eb28038c840a889c20d5483858f6182643bd31b4124a008082fc13552d60fd02a7d115d12be643d3c1e80eff66f8cbf2da4b70dfab1cff94c7e9ac3d51cfcf71a20d12e2378fac7ce5b95115d12be643d3c1e80eff66f8cbf2da4b70dfaa7e9a473e802a8d5328cf463a0fd89764c41e0856854449e1a5564bd349bbb07a22baf321e9e0f4077fb37c65f96d25b86fd58e4fd348eff29b0f7d00551f45fb12ecb743a08d2a65794dde41099b069a4d8ee05f9070b1c990ef41cd0490102024a0151124e98c69c5eb2803ea10805f8275c3bd1734120ca8489518644acc5b841ef34371d05564b5fc2a222810e8234a995e1bbd115d4077fb37c61ef321f2dfaa8eff29b0f7d2a2fd89763eb0ad12bc,
0x160c50251928a532ab9715188780555115d19a9f160878fcf4077c0d55e191097024075dc216a8bc824f28b4e05c07aa6e18b88609445747ef4e681d1fefefa3fe0201647cc87a79515025892cc5ffc6c88aea333fcfde9cd3221ef32a0151437a96a41d1fefe87c37eac7342a7af4bfa3bfca6c3df50100cba19102ad40f94ae155330c15bc6f8bfad241d77080328bb611735444bcaaa3c515d35294f983c7e9adfd4cfa8080655a6612b4797ee5cd34689711d07ee7ebee7d640a2ba0747fbf9fe7ef4e6991f321f1987a1bf5639a16f4bfa3bfca6c3df50100cb6a8ad4140895c295b2e3e5535e5fb12ec77ff5f455110d5260f91005f4a043ffcc87aa66187ec4bb06290e8234a9a6e578d40bde0e92d45e452ec7ec4c41ac0568c9eb94c868b25018a09b30f902d49b839c472b915d1fbd39a0747fbfc059c92eb1e4b85747ef4e6991,
0xcd4f80f47328a66a042ec58529984abd03a79fd0dcb56b6445740e8fd9104ccd4f80f66642d90d467e9efefa3fe02015461d84e2a728a570bf195b60c36a80f54970e8a52d4f5286f1b58feaebb841aa89006de1322c39288955193d861de0fe8c6cb526e0f80a549644724a0b9bab073ace1129b03fc5622ba8fc1325c6ffea99a9f160bea1901e3f4d405e812dbbe06fea2e07a4696a065ee3c0ae8a601321a29d93438501c3244744512b8f97c06f21e2ba23a448021625a9c89128c85ceb11d02381d404e7444ba8e9074824101c632c4a27444187e84640ca52ae63a412150735d4b538463bf6b39e2893489b42242010634643a2529fa119832c0a295e3e81aa96b02a5c3851029614a1a98f683cc0e805c02ba544cd4f80f47242d91fa69f487d6f194914094615a3689452972e2a300d944466a7c079e8128a2b288ae8cd4f80f472429fa6a02ead330bf4a1b421f5bc,
0x226884d9e151147427b9445747f83a3f3f7a7348e647fdbfa9b0f8cdf401a7c53d0b9cc6a99c887c58341945df03615455841fab4815781ec280d775dc214ac4d4afb0e309051ad6686288aea3fdfe9f0017d5545813bd059c8a5a3bfca6c3cfcaac35ed59459395c4501e78a8d6603d54615b04810e89644af22097740a5b71288aea570c9c501559eaa77a0a96a895b2ed97705445752b864e280aacb57d5d054bff29b0f3223721edda04810e85a5d7a5644127516e1cb15112db3dca22ba8cfd30747fbfbea02013f32249b625d82565104d333358529f14cc0f17f3fa721e8196a1ab5b222ba645b10747fbfbe802499760953f7a73519a98ff80c5c3c17051d25a1f43a7aa396240f17f2c454053317f945a94365555e17a2d5da65115d2ff0124fc143d3d6242fe99951c0f47e018b8496a9879e0d72d5da65115d467e983a3fdfdf501009f99104f33,
0x61f19bea0201a7c53d29a05ce6354a5b3927f43f8d8b051a86e82ac04ed59064464e5706bfaa06c502590a8cbbc7a22ba3fc1d1f9fbd39a47323fedfd4d87c66fa80807d15a8595390510f79a3943e1ba153c952e3e7d596ead056c740c30fd8b711bfaa123141445310b73e72b1b7088df71934807d424b1a5c6f459cd0913f625d931095e3e80a989a213678b70a034d01445115d1fe0e8fcfde9cd239918cf7f7d4040366f8cbf1443de68e50f86d7fa153d2ef565bab45b9df035a49faeab2ec7ec3aee10f469bbc81910a94266c1a68ee05f893b4e13197aca00e32107a22ba0f7990f96f7ff563980d9be3477f94d87be80328cbb1fb0a8dbab17ce523151822bc23754d817702c27a1ec0e418ddb85747e1a215b33fac441ef321f2da78bfb70900a98744af1099b069a4dcc62f53f01c6420b70aeb7ff55fb12ec3f3eb0689eecfe6212bc7d015b0a9,
0x3353e03cf40cce39954590d6fefa3fe0201a667c656c3aa9d8287b491d1144574c8ff81d1fefea63fcfde9cd61f19be8028e147d10f79a3954021f0daff42a1a9e977ab46d5a2dc94b50c440d6927ea644d56621494a3dfb94a4c4451feffea87a39a157ff300651544c88a8cac445e6c19a463c23754d840b089ad61cf143c471111ec0e418d9122dffd5f30794ca8aaa28f1144e94a4a46736f087a7754d8176d9881676a398f63453922a22ba0747fbfbe8fff321e9eab407a395fe8df5685bd1fa691ca680806999f195a7cc740c31c6db80dfd6621479221097a628197b8f67809dd708ccb709fb8ebb8401945db08b9a122ba8083a3f3ffcc879f3bffab428791dfe5361f6ea3dd516e15d1863cc018e83e8ff43d3d5680750abfc7efd86b04bb2dcbcb660c942527ae5fd03e0b7093784484322122ba14591ff03a3fdfd4c7f9fbd39a,
0x60b9a4488e43c6a4b3e6874f1732eb1e4f61ea6669a952aac51e788e15d467e983a3f3fc027e6471124dd104d33b0a2ac15584b8c445170f05c143e879edd115d32319fa60e8ff7f7d1ff01009fb1150259be32fe7fb122790f1443de68e4138703141e8086e222ba2fec49a59f9fa9f0a78b0a2ab1f816ac72acccdc5115d32319fa60e8ff7f7d1fe7ec4413ccccd654f8a720a2a8cfe9486d1a87ab22c125c191156006e222ba8ff3304ccd4f80f4732a8b2a720d1fbd39a8cf7f53404034ccf8cad876138a9d8287c36a808647aa4b84368de3556006fead245468f2440b9e9cbdc709d198528e83c375016aa889aa8adbaee1042c240163173da3f1170a022e07a5a8197b8ee1c4d226d089031a320a54660cb189fb15115d03a3fccc133353e03d1ccaa0fd35bf9fef4077c0d45559028a521f5bcb06280644120152ebb841b71445740e8fc13,
0xa9f05c9990f04cc1270aeb11a4cfde9cd4660e8ff7f7d1ff0100a3813ccccc35654f88e82a74e40f47ba0d331ef93fa53be06a2b5bc6903232ea375de344e99fe95b82ad14a8ad856b2b69e890b00c25c0624e70e4ca4108c4f30e18e811c20947512688c44bb04c43153c31167eeb9f11329acab73d115d7a60e8fc13333227e9a3ff338080711a4c6953a662556f1a41bfa2a06bbf4f88f63a119cba0184b8657d1b7139b78c449970ae8cd01a6653e1f4998c953003d8d14ed82193ab1ab438726520849a09c210eb6901b3645311809b8ac4574d20454fc06bbf014de11037b4d22ec131e5d01824de417b60866a9ab002dc277fd1b736f18893e889330be44c01a7043275b851bce64f8cd6fb8c449bc22026917de5fd1110a368974b84d28fd6dc0c889df75dc21138936a801e374ca2611c312e15d623499fbd39a8cc1d1fefea67d1ff01,
0x5d47ffea7c53d2a8cd6515ca9667ea8490c0222ba0747fbfa99f47fffa02013f7a719cd61f88d268e24db10443d2e77c0d457d104f334cccc35fad3323a11eaae1286d05442d6f2272f430a24de28e17a7198221e24e938ff7f53404032e04f3366e3d00cc34f70e9d29a6647410d8920b07490dd773fe365c224e938cfd38b8782e67450f54017a21f12ab0ef3ce156292e15d127499fa6a3fdfe0201a7c53d14f0a8433339013f28b8782e67469b087b4521c8ea90a4df0baab3115b0cc8b560222bac46933f7a7351983a3fdfd4cfa3fe0201472812cdf197f3f9383d2e77c0d457d104f334cf2d1a4afd74a3a11ed6f15719fd825447469010a3682f46ba7513f1a24cb60314cc3d213210ec3e20228e11df2fb70d110c454998322443e87f4441ea4e3f4ac4b81366e3d006897094c74152160cb841ea4cc17321f289d2952aac51e792e,
0xdd9a419b24718acabb1b1d49f07289041e12118444cdc8f52523a4622ba59e15b66ea9140622ba3f7a7340e8fd1d708dce550013fc8f50459539353044938fe71f51cb0a0269e0feb79124f2a6c4b993c4495a555612e12d70ba1b7caa631115d12751c3d67e863f58529f1350100b371d52556b437119742ea98be65c266e2da4745482a22492b45bb888893c448d8a84ba719265c2ba4ec93a8e5ba4a89715378c11d961228e80e39888a2b1d07cf12b870a492e14056794d0b37548a01115d03a3f3fffd013f6fefa53238110f4ba93f44c173489311a3c69b1634570a94a0c3c9a470a3f04f3333594a129c9e88aea93809f8c17348910fa3e37034c61862b9f1a9412a696a134c2ac445747f83a5d1fefefa0443ca6ff404fc9c88e4bf6c699966aa3330f22b809cd382a50970aea3fdfd4dfe5fd2c30dcb30f3d57725c2,
0x2a4c68854aa81031c62b395cb620320e0fb03115d07fc2a502249d3e0fd3460d27fe80d732e204623a41f560c3e43834078c35572a419d04a824507d70e31599cf1115d004fd3497d27017155c25487202f35cc231b570b518651198426f13808c441a2620a488fc570875cd49c9e1a222ba3f0673501437d3710f2ab04b85740e8fd1d708b2a720075363cffff1f94118684461c3e6abb97009dd5091acc2e8d1088ae91c0150403a3fb84596a6c79fffe809fb73f4c8f9a9707a40960826189271fcb0a423664453d5bcf2a6c6224ad2aab0844574ec0b123c65fa222ba3f7a7014703a3fb8400753b263e5d6086249c7f2c28a08902026860f4d6e72a8a721fffea9e07f1784f253b02c48f1b333aa0f8c6115584d31a8334a9e329c37471846d92ae3c21df1c344611148a39c39249c09d8f2c8d15c2ba0f1269eb1233320234025435e16538a9c
]
private def stream6_4 : List Nat := [
0x1fd141b4e39c2ba96c3ab66caf9c47440fcd1b43fe017aacf0101a18053e70b2b9ada71a2f3a6f8c58272738549abb11d4529e3551188889330693aa71954812a107d70e315981f111526ae4a7a9e34780aa0570b51aa719cf3ff11179dc0029a6b1040ae15d0051c0e8fee11a98231fc24d8f844c13fcfc19cd25f49aa121e94f8dce55009d97f83f4f2570b2e573be06c2bfa9982f3bbf0fa7762d4a53d49a34e15d07e01d4c1124d8f304fd3497d270f4a7c6e72a88fc13b2c4495572da474495520a885a49516e245071c62b339ab8575fe3f4d61b0f2543fe152b73a4e3fb2a724043178e24815e5548a6c11d15dd4f1a3c05502b85747e9a80ea2aea655c225773a4fa83583c316a529e34780aa00c4575fe3f4d61b0f2543f80ea2ae8648e846d52031b75222d9c8eb588ce61228622c6c753981ca2d9b70b354c2586131,
0xa4de1abcd115d2a60c154e4d329ca4ec86d1a4f9a474786913461b884442c0128603fc56729114df1e906889e774a1e721b9488a9105ef1244911633a4cb6329dc69115d0051d1fc24d8f844c13fcfc19cd25f49aa121e94f80747f70895402765a9ffa021fa792b8576065b2e78c6801af39df03615fd4cc1688b20461ae15d47e609261fa7b2d1a0595393fd29cbcd19bbf0fe70ae8028e0747f708d4c118fe126c7c22609fe7e0ce692fa4d5090f4a7c6e72a880d3acceae23124e701b0afea660802123a8de3d4d38554e33ae7fc40e488aebfd5bc78d2b1115d7f8fd3526c3c933040297d270f4756ccfaa7c4aa23f04eca9c901892795363112561c856cf279cce823a25246adbe6d22368935ff00b9223a9a323469c34d2c34645b33ca3739c27d4a68844344551bd70f403c4e45f590448d145244575fe9361eeaf3929ea50d86c0ea4e4,
0x1fe7e63e11304339a4bc1d1f82749dc22cb53ff406a781fa792a5cec0cb62f0f1c3d39dc28d000d857f5f7471e70ae8028e63e9d6083a3fb846e72a83f422608673549ea67fc0567966eaa9e07f07962ef81b0ab49305fd5894cee083e89258609f09abb26980445740e8fd1d708dce5507f804fcc7c22608673497d27a9c069f008aa10938fe43d29daeb33ab88bb02249e54d8a45df03615fd58c1c8a53d4f1bae8f029c224cc1247dde4451fc06cd88f95361d5933e89300a5f49d232aa53d4f1a8697a151109005c6e1e4f223a9391fd141b4e29112452c30fa94c1a707c84967222ba80d9b11ff49b0f7563f30413a4eca9c80194e2a71531348324892be4d2309005cd123a5a2b6f223a862fac8d1459041ed0789488908885802441923446434e03115469143d00f13917d64112345179114b626f881c3710888580250c0528aaed112a60c154e4d329c,
0x12989a00c811f9a9e227fe6063be06b49215a73c3fab1299dc12248c4c046e90c104be3c224d5d934c022277c3c89bc715a11abc313928046187ecf05078457553c476260e8ff7fb84591fe1fa51721e80fc7d5198b04ada4ea48268bc3ee89b032156921fa53006bbf340190210a1abc3fab1299dc107d124b0c313135764d314e13bf138f63981180f41e115d03a3f3fffc013f23ae10c7ea7654e4844c10cc139a78461c3f819311ab988e15d1fe013f2398f844c10ce692fa4f530747f70880ee72a8a707ac1044938fe73acd88bb0224815e59fd3621e8eabc2ef81ad2824529e375d784449878c180fbaee9234cc1b444f78892488a152449113ab1fc06cd88f95362c10f18209d2601a46998368974a71538a987861200bcd20cc6354eb87527c062399eaf08aa348a0f10f55cd0a842cd70929e355112e15d0051c08c7f093a707b73,
0x52b10e93aa6ac202be140c2438611246061c6ad251eb8564d1844071aaaab50911226c9b4638d5a5be1088ae9f5fe9a3323b1f827551244a43eca9c93fa2789d3ad20c0c4ac3cf19bf56d5a178d6fa27b2c8e754715985bf38575a0dde10e89df38489e26c9d3a1c94e15d404ff786cc7e476272644d1680e8feca9c830fa735888052f59e7c69487cfefa95c0221ef358369004dee8661a03515690323a3bb00bd1a4548800445748ec4e571013fde1b31fa4c89a2d01d1fd9539061f4e6b1159e7c69487cfefaff53e09d98d519a398720268ed8a29cefa2b0ab483f568c07aacc88471ab4e8215a1d2958c206f842801115d58a2aa7b7e02ab341b551001edd629c2ba476260e8fcff809f83fdfea485cdc203d2984a9af8fa84d1787855f0be8f2b823c22ba0747fbfdc22c8ff0fd291d899721e80fc7d5198b04ada4ea48268bc3ee7e,
0x3406a4b6850c7edc60938e6ef02d69c2ba0747e8e3854104cfd2989a046ca9c8f09fffedfdb34b0c3704c3fcb81b8855809c2ba0747e8e046ca9c8f0a27899fffe80804fd4f8a68172aecfe8787e30bebd36ce689d546667225f988268ed3a24815ce77c0d45615fd6c50d1c0f5c6015e834ac43a4ea9ab080af8503092113849181871ab4946708ae9f5fe9a3323b1f826ce4aa9fec913c4e5711cc3929d62877d15855a41fab4703d68c44202bd078d5a69588746f830821414e153d3335041115d23b1380bc366f8e7f932268b47d03a3f3fc027eb24aa7221e30fa6b3c9a4bf1104624815ae0f79ac1b48026661a82e32206a2ba397a20a054dfcd9d100ad0a4c993323c22ba809fef0d98fc8ec4e4c89a2d01d1fd9539061f4e6b110442b3f8920052f59e7c69487cfefaff53e09d546604d1de73be06a2b0afeb6280f55991080af41,
0x11b2a723c289e27fe537a2661a96861f0ef3bca9b10f88462494e6520b80d457f5d1e0a1b389248c4f8c932ad0a708cc928c2655a0488aeac9e5905ca4cad170ae8ff0723a3f045e13849cfa5054de8826668779d654e43f4a606a5a1e54d884624889ffa6b0f00a5e1e87c6270143e3b947a7a1909549bb03e32b5b11048f549714281ad24fd65b7ea71a4881753a9c2ba44ffc7e9ac3c029787a1f0fa5071380ac725711cc3923b8ca47ba22ad20fd7478286ce24c4f8c932ad0844575fe3f4a62694d87c7ea08272d0333e83d654e444f1380d6f3114f2541839cca42b6937964391df455a49fabb932d5f46b13f13b3b1b14bbbce15d591fa5313589c05f4a68fd4104ccd5bc4a83043213d88ffb0f1a00a5e1ea72226a808ee51f0f8a4db110482b7d525c50a06b493f596dfa9c692229cad0173d213b3419e08cc29474011f865af385741e,
0x5385747e07158ff00ffac9156270234e7d406dc93497b0e1e6998c9b5350513386b395a58308f90527215f0c6f5f2d245df035156903b93f5a259162442bae97c5d69a8f228b84449a42181af35c266e256253892a52488aebfd5bcc453c26b361115d1f811386028e2729a8d4685a807f85a794a15b89584d05392c52c5896c749c2c3e35935468528616088ae8fc7093a02010fe2f09e4a25468c2d508a500f48126b0f78753c4fe3134198d66a233ca9c2bac311ab98f0891d468c2d4a13587a9aa501f92270a2f11ac532385018fd3fac01c22ba3fffd013f03a3f476268982364f0d390e194c2833409939f54e6cd2c30c3a99dc130f25f81e77c6a204aa4d0f173be06a2b0ab4834797c5129add7458f201c280b37085b1a0b850190632e1731e60f50a51f79c2ba273e8ff009f91c70ca62692f0747ea08261e,
0x407fd1f4a33594c1fa7a41684e1a9412dfcac8ea05cdb244ac1cac598eca82ac9860aa3461753c00a5ff18392cb100f54029744e7d8dfb32cd3b418b0182ce77c0d857f5ef37439507099b857ca0d51082b38489d1a30ba1e512be1ab2ad0735a0b598d769c2ba3f7fa6a3e8d65307e9e905a1386a504b7f2b23a81736c912b072b16407e3e868d8eca82ac815468c2ea7891ca745df79abb2b40f799390b108263be06b491a410a839e38c486263123e2726f13489a08141af11707f84742b7309677c2320ad848f01c26f42ba15c841827094c1fb491dfb06efbce8d185f79d21caa0aaa95f0d598a262c4b2a07cf482127b20e15d7fa02013f1fe0eb24558ac708224ea72d424c460fe2f09ea345b72b7185a9426b5d62c845ca6858eacf12dae109a0d66c222baff1fe0eb241faac562702301a73eadc92679a4d36708c8625715bc3d251244c0da96,
0x145a653991f41115d1fbfd351f4684e1070059da9e270144d5d902027c08794a8d6e86a781fa7be124b004e25eab014e82fe7fab02d0838b89a4191789a465b398d458208d2748bbe06b49215fd4e797808c0699703343d9967bdf84529c1fc911488ae802209fa6ba1ff2d62ed0a781c496017aa74406b01a9e2689abb2043853881e52a3595f8fb077c0d69242bfacbc1e3823039c6892e0cbfd9967bd0445747e684e16b5392e20b4fbfc22ba071fa69a1387fd1f46b7430100c9b0c46786a781fd4913c4adb94eea1358b2418fbc5e0bf5aac053426917abbc3d2044e73957a2fa2f38cc2710fda4ee084ba950534dc47afb077c0d69234821582c409335670a541f1cff4e15d1fa69a1387fd1f46b743015351a41a9407fbfa7895920ac8ea068d12b07370b0a72b164a831da70394c0a4caf45e77783840124ed915004b0796214e15d1fa6ba1,
0x670ae81c7e9a684e1ff47d3a1808059da9e2689abb20404f81f85f408ac029c26e479d568ae41ea9c24de11208606d0e44575f1d38bf9feba8a556893441a70aebe17d1fbfd351f4684e1070059da9e270144d5d902027c0f4208c3212be3e726f08904303680222baf85f47eff4d47d1a13841c01676a789c051357640809f02d6e86b79e54d85aa72595602ea1c8ca80111073fab4690222ba3f4d742d6ade79039a138402ced4f1380a26aec81013a6c2d5393e17d595d410fb043dc8bec29195c7222ba3f4d34270d3616a9c9f083802ced4f1380a26aec8103ca546b3be06a2ad20e472da7468ffaf222baf85153f03802ced4f1380cd34289a9500d77ffd1f43855d902027c0879add0dd51a50a4b3abd09111389314bc939115d1fa69a180d60168e1070059da9e2689abb20404ffd1f4e86540f8064e53a011044516c,
0x3a14bffd1f463f53c3119441560d74a80c1a742712efbcd5d52a07a09806b49215673480460898f96e98bf089db3882b384efb39891f7c2de85762b90830ce126f13486c045c5671354744fb5acf844609b2bf08064126ab385740e3f7fa6a3e8d600a5b13d4e4cf087e492c2ba3f538ac0e9a684e1ff47d1add0c0402cef85f56e49332e391d4d135743d2040453c492ab01ceb3513036f02b496ab40bbb9dc520f106c182465a87477c0d457f577225857489d920fd21895a0b9df6903492ebe70ae81c013f4d34301ff47d1ac70d38accef864da9a26aec8103dd0f22cb87d5b92c9087d6f2c1f20a90c12318c8e5df035156905d744892ee489cd359c91008883f8bc2784cc683423a6f97c22baa759201c7e9a684e1ff47d1add0c040388fc7ebf90548624589518c95021e1f95082fab726a74f86522261e90212396c72ef81a8ab22ee4
]
private def stream6_5 : List Nat := [
0xb72083f0e8208bbe06a2ad24857f5baddc8dba1d0e76a6f4028d12b00664dadc7cbe35ee4ee08c8f8457536ca469343a0222ba273e8fdfe9a8fa4992d4eb242530f553880b42708559bd0839131c0b3a419c8b2e003a9a26aec8103d6e46b46a25682ed27f081a8ac2a7389a34448c3340798529ae3e112562538269611561f08aebe3d717e20c9ace15d1fa9c56b244d34270b5bfc1fc5e13c4e1331a0d08e9ae44e15d53ac907e2b4d35a2f1468c2c3f4f54f12c0e684e1ff47d3a180807e32fd9c89abaa5495a07a40960e5a48bbe06b49215272c01609c0a882ac0f1cb887eb7aa7413857553c672260e009fa69a180abb204a75920acd68bc51a30b95a5821e246150fda48a54035df3853df197f96ffa3e9d0e188ca20ab06ba540f1ca747cac4a2607cd20f858904e270aea03f197e0e59e53ac907e2b4d35a2f1468c2c3f4f54f12cd09c201,
0xcc9668545830fa6df87eb1c8a15653afdf38cfcd0df429e07313b4d718b9c5ab1f8396a0618db13ca699b14026e9d5482b45f555710aa40d4953f23388db25b30d603881b786b3846e9902978ce15d3986d9014fe9a1e68acfc3c7eab4d57ef9dc60033a80156b0ba867e2a30d70d6518865395714bc524dd46cad94e13e8257939d38575355fbe601ae64db3a85ac13849e25744aa45020e15d37e1fd4f2aa6abf7cc0343424e0174a0aa44ea092d616a1174c37422a9e5519a6a029d8f8d6d89f83f5304b0ae8027eff4d359a18fa1c20e4b74389db73534f4983f9a15d25a9d648071fa69a1387fd1f46b7430100939f56e4932533530a3d226898b36a70af0577810f48119dc8fc319850e6834992206a2b0afeaca0e84575013f4d742d0ffa3e84e073ea9d6484b2530f4148989354e0e1b378167722cb800ea689abb2040f2bc1ad5bc,
0xcb9061af185c9f2489c1d321d615d4d5c612cc18e85bf80fc69ff9ea6c3c0297859814fa5e677db026c009b9a828b848e42b3f8ae21f3fd0826a98db4e1a195fbe70dc74155b3e5abea9367e8fa172e39f6b89f511983cdd2638c22ba9ab8c25bcf60c29ba16ff0f00a5e1680fc74145c221f5fbe70db029f4bccefb60154d313f04ec9938ca5c23b36073472159f9fa3e85cd9f2d58a02760bf4f58927fa107ab458a3052c2519566a8d38b384572e1634dd2bceb0ae8fc96f3e69830a68fa405640b28b37422ba9aafdf3b8c404027e4b27e1400c7f527903c79d3426f9145af2c59efd3c2bc89615d4d1f92c70eff648eb15a8d88e4b0ae92d53caa3369a6abf7cee31013f34356dfd4591fa7e30d343d38cd6381e6fe283fb9c0aa9e94fcd0ddabd0a781cc0e5a81864e6733f40d973155bc5521cc9624a761b2ec4b0aeaa795535013f55b7f4fe9a01e,
0x5ae2ad866a3a9fc8ae4d32d58922a02251420a302661328d3866852c2df49a15a38d77d7611201844969a60c302a680fc69f42fef33bfac07a9a9eeb0aea692cc185327d203f1a7fe7dc63a16ff0f00a5e16606f33bed8009b9a6c15fbe74145c2472159ff594096845b421ef7e836104ec758575349660c2993e901f8d3ff3ee31d0b7f878052f0b303799df6c004dcd3f9fa3e95fbe6549d8eb4583cda0d3e2bc828de03ac2ba9a2a4ec25bcfb8c30614dd0b7f878052f0b3029f4bccefb604d3203f1a7f36004dcd4145c2472159fc5027fa2c51828408e97f64c9c652e0fd1f4afdf343e1b4f17367cf56d5b12759df036e5fd6969d615d4d259830a64fa407e34ffcfb8c742dfe1e014bc2cc0de677db00137317e87a7ac494145c247367cafdf386ed5f566c04d9fa3e85c952762698159fc5027fa2c51828408ed9327194b8a5847425117d559555f9aa34e31bb387588d,
0xa8f1ad4baed5470836f1af82193206115d0c27e4b79f34c185347d3ad665a8742dfa1e94c64f852648ada0a2e12e30014bebf7ce1bf54b95ba23f9fcae18150261e16074ba21d86447f71c5fe5510f896dd51c692228d037f5425e98a033419e136009dd708cc070ae8619a3f25bcf60c29a3e9d6b32d43a16fd0f4a6327c2932456a1744ca0a2e12e30014bebf7ce1bf54b95ba23f9fcae1815022da1efc3c2c66b551db624572699124540039a49fabf5365070ae8614b79f3571860c29ba16ff0f00a5f4145c275accc64f82dd11fcfd813345715010f83f47d16a12b8afdf35022da1efb6244902c87a552648ad42e89934c4761bb57d52e6c9938ca5c336ea8d94ae17495a1c766823a2dfc6db3874ca4070a0e15d4d1f92de7b0614d1f4eb5996a1d0b7e87a53193e149922b50ba26505170971800a5f5fbe70dfaa5cadd11fcfe571458605408b687bec9938ca5c61e16bccef,
0x4cca9879e9d0517095fbe6b6cb041fa7c198134ffcde7d6f961421c0c22ba4b127355fbe601502511281b1227c293eb0aea680ba1a505170945c4b1275fbe771880804fc54d4c3c8fa7a6dfa1ea804f58920ba4dcd4488e85a006ba115d4d57ef9804fc96f3d830a66063e9d6b32d41408b687bfa1ba247e77de69e064cf34f84df2c04b0ae803355fbe69660c303d6b32810fde7a9a3e8b50b265c63a16fd2f9c652e30f0b50528b0c65c227c29395c0c3a0838ef9f85c72c97f9545e73cc9fa50828c10f82b61010784a037d5fdcc8912412015346baee1088a34e043b5426b28c6de9f09e99a9589fce8457430cd25bad666327c16e88f9fbcf60c29a3e96b88f027f0b9f30385753496eb5998c9f05ba23f9f9fbcf60c29a3e8b5095c5274145c2006bf7cd815025932e31d0b7e97ce32971878590f86d2897aa568c20e4fe19a6b04b8876e38bfc122551e8c3e1a49facb6fd4,
0x1753405d0d2f33bfa14b1275fbe7718009fa3a1c6a068d82f8d47d2de99fd9228588ec5712f43d3d43d842ad866dd114d9466992c4a7a546253736da4af5ad51ae6d3d612af15a94bceb0ae92c49cd57ef9dc6202013f50528b8b84eb753574230e16b74a4dbb946447ec489ea224d02de85d879a25f4d4275fd0f88702d6c50257a115d25861f07a19aa2e758aba8fd0d45b65820fd3e29733158138fd3fac279b46cc327b06115d4d5173acd49624c61a4ec489ea2221f6f418457430f433545ceb3550517089624ebf7cee30013f474256940d1b06ade88b0cfe2b809acb12f43d5010f48fe877460c22e866ae3101a2e75ba9a8ab1da0a2e112c49d7ef9805c18b850346c17c6ade99fc5712f43d50142c746875a955d18a9479e10ab1418453545ceb157525af3e84eff046186a27716e935847fa115d1fa6a8b9d66a02e8691f44b127d5d0f837188093b56,
0xba5a70ff805ece8f8f9383c38f691201d80c22ba3f4d7429f86a8fa25803d57188093b568fe1530f373f4e828b84e3c93afdf304d3b89f906b6cb0a03f05f9b448eb092d35d0f581de08c29e094e41e84574960778230f5ba124e68fc1e3ce9f14bcde662b0271fd612a1946c4f27b2aa0a6184430a58939aafdf300c7401d40a8101c2eb74334c98c29e0a380c22baeb742969aafdf3009fa5691d0e350346c1ab7a21e9e386bf80e8fc13070ae803355fbe71d0b8c7192d40dbd12fa3667e2fd0b10fa1e511a3f75a5688ee5ba124d3c0a80a383a30e115d258939a3cec7137d1c2c600e1742969abccef187ade083a53330d54f13e0c0d9ad81d615d25bade0cd017434bccefe86bf7cc021e3ce9f13799aa80f4ee27ac40a6c176a0a24038535799de30a5893afdf300c743ad40a813ac2e852d34c9add1c147e53b5c0c22,
0xfd1f4bccefafdf300b1f1ea7529e8b6c07c1c9e4ab1079ab7ce7e1c28f04620281c2ba9a02e869d63f7429f86a8fa5c60abaa02c3cf4dbf4b0049dab47f373afdf38ce828b84a2e71ec792746cfe50d9fc3d2551853d0c8cb53f20fcd037f569212f769e84a81c46115d4d7429f8afdf33f350174348fa25803d57188093b568fe71e54c3c8cfd324e8d99fc3d255eb21b73a0a2e13f96fef33be8b8c7c6203fa6a3aa30e5b56c4fc83f35df037f56904ea3dd1dd6b04a8d74801548c22ba9a02e869d0a7e1aaf33be311d6435932bf7ccfd1f4b8c157540587919ce32970960093b568fe6e7e992739452bf79bfda7f708185dffd5800c284c20c22ba9aafdf33f7429f86a02e8691f44b007aae3101276ad1fce3ca987919fa649d1b33f87a7590db9a979a9fdc206d1799df1888924e52fdfdd0528b8dfd3528401fbab2ad9327194b85c20f91fe8a9c54c4d529f04a8,
0x51220fe16ac166757cda0811d1700ce8d478d4375d5a15d25803d0f1f349f824ebf7cee31013f50528b9d454d4b84c74615a4f5113ad85add2936ee51911f50467fcfe1a8184ecd925c80e8705351e78dc89558a1d614d2d51113c30dc6203d0a7e0a9abab1d4b1275fbe601eb27b23d932561ff58430cd505170945c4b007a1e3c934b72d8fd685753571800d1b33f17e858dfa5f64818603d0a7e0a9abab1da0a2e128b896e3ebf7cd8f24c3fa6a3cd1689deb47f21f10f4956539fac14077d76c1a7a5611bf9d615d4d7429f86a2aeaa2e25893b8c406f302cefa1a30f3731870ba4e8c9624072786115d4d017434eb1fba14fc3547d2e3055d50161e7a6dfa58024ed5a3f9b9d7ef9c674145c251738f63c938751b10c30e7ea08a2243d32d9553f20e999e6bbe06feb3a8f756b04942546baddd534f41c46115d743349f86ab8c15754040ba1a30f373,
0x2ba146aa9525a73a115d4d3d9bfa7e25a2c93fc82c3c486541b653615857534dfbda2c934c5b2585747e00c066abfb8c3e69624fa14fc31fc7f593c8c9878f39bed78b54b958614f5422c49500a8665a0bb24a8fe8e171c2ce89009cd713d936487a55830f1370aeac393cdd46820474e350d5c06bb342ba3f4d743d64f2079935aa5cac9f83ce6fb5e25803c7d7ef9b1e49dc62c9901aa846324d668fa01e9ec9b213aa78a7a0671fdc717f9c643925511c087a0274b88a81982248eaa1941030bbe24b04351e368dea75d4446115d4d57ef9f4201eb2791935a4fc1e737d5424c9ec4b71e7e0f52e5603e3f04d0ca08a7c1276bc8fa066a788c653d255115033012a26c90f47563811246fee3101b313b0e4b8e31eae972a4351aa46115d4d7429f8eb2790f39bed781e64d2c01e3ebf7cd8f24ee31013f5e6059df4348fa01ea7854253d13d969b2124ab127a705b7f0f4,
0x1589d34cc746aa1d863de2e8805614d2d86ca44270a6ae8aba84b44f216fdecb4963862c93bad98f8e663e4f902bfd5501c865a14d5d0968787fd627cbf9d609e97fc75ec5bf2174f2115d4d157509689b7ef62b25a2c93bc8234b68e830f09fd8545019ed9cd3fc735745fce114d5d7f9130f1e73acaec759bf7b74230ea78f93f570a207ead3aaa0de86a5c54913faae126a14a7e7b9398fbe739c5ff6d633e53a6784c243857534f66ffa8a968934af1da8761e2e3f944018453574f66fe2c8b6c77610cd4a0e6db53f27f5a15d4d3dabb1fe2b74249a56a5a852d3a07a115d4d7fabb0567b37e89c5916ca5da7408d31ba1aae3993f04fa115d4d3d9bfea2a2b12695e3b34ca87611ae2d338b85100ac2ba9a7b37e8995a2c8e65b0678eec25615d4d57603fa6a13e90a5fd615d4d53f13faec7f9ec56
]
private def stream6_6 : List Nat := [
0xaea2fb00359b344457449b7f5701be971440a7e7b9398fbe739c5ff6d633e53a6784c24b853575a9e3e4fd551ecdf8ba778e62ff08a18810703853574dfc5928804fbdaa489fc57c7604d851d53253eb689ee4222baaaa5a755c4327f524170aebfc1f93f65aa790b1b9c2ba9aff439684b44dbf7b13b7752ee124ecb674eff0a740bf9d62dee9a911cc08aa74409a24d932d4edc221a635492ab11f82229aba7b6eedfafe140ef4e816b4a922ff84569a85281670aea6a1c25bd9bf27297fe5a8b25c33b854729d0734eb1d35bee116eebf83a311408d054a922b94e00a17436997ec6aae5c229a12d6ae1a721e1ffefd627e4de4e427a5f87d4402d3bad0aea68aba84b44dbf7b0c24e9df1d63ea1d86881c5d38534b4259590f0fff7eb13ea6f27213d2fc3ea20169dee115d4d157509689b7ef6,
0x9e19a385357516fb11f19e3e4fca82aa9328c347d15c29abaaec079138722334cc755d86436238f93f55c5144ffb6444535755d88e862f3fcca2bd91f40cf1115d2881cc19ca827fa6c2c23cd8a25518570a6ae96c36dcfd399453622a3e9518c3498957311115d4d1e73acaec078aba9693dfe44fa1b851c49d402a384929cd5d0f363fc361f558af063e1989e8e14d5d57622df64be33c7e54160c99447d2e114d5d1e73ac0f7435d82aea5a4f7f913875c28e52f1daae27f3fd7e36c17a38534b61b7a74d89b47e8eab467470a6ae8f39d65760aa811a9a623ab61b0cfe9cca26d1f49f299e1c6c94d42a313bc9dc5c229a4f04227e3f55c4fd2a7f1b4a831d53635a50c3853575fe44e1c25ad739bf7b5c24ed4f1f27ff5554071272e50a4ef1cc5fd114377fbe5a14d5d3d91d34ea173222a4af0b12596111,
0x13470a384b2aea5a4f7f9131861c8893ae19de6998ee3e4fd1029f31610354cdb4a927f5840c229aba4f04227e3e4fd3f554c361f56c8fea48860bea88f80c45130e4888a6ae84b4f4389d34cb871f27e8814f90355caaa55b30f2fd0d8885f0e14d5d1384b63f179fdd3af65c229aba3851c2595752d27bfc89b7e30a589d3be3ac7ec38f93f4f90219d531cd2a48e46114d5d2384b2aea5aff22670a2316fb5c297a9c2332ff1ff8ec1955cbb61f60cdb9d3845753425a7bfc88eb89d3beeea5cd330f1a8f63784fd3e33d512ad8898c45c91114d5d27bfc1089f8f93f4fd832ad987c7f5241a0bea898897ee5f1dc10a1d70a6a3fae853622a9b6c771115d4d097fe871394b9a663b55c1a4fcbf9febf1b60bd1115d4d15752d27bfc89878f39d657611c30ab91124ea0151c2494e6ae879b1fe1aab187e3f5e0,
0x140d5098dfa54fa115d4d078f39d67435d82b7f8e113d2f18521aa9feab9542c7c9f171c22ba9a0f1e73ace86bb0565aff22697aa690d02353fd362650a049a623b4fc5b0cee64de7d8d87292cd3edf1edef326c4da2b90830308a6ae9693dfe44fa8a91c258c24995a9c70c5becae23e33dccbfc7e9fa9a61b0f9525780ac29aba12d3d0ec7c9fa7eaa891cc361f56c8fea4886aa245e0a1c44bf7278ce114d09f70c3853574309268e12caba9693dfe44cad0e8b7d92f5384678fd3fe0d832ad987c7f5e04e2122b0a684b4f2270e3849d3bcd331d1a8f63794f94291c870a6ae82113f1f27e9fb062472ad987c7f5241a0bca1cb63b19cd8e115d4d27aa0151c2494e62d679be586ae861f1fd782ab019e3e27c385357455d4b49eff226708c2f68b7d95c47c6a3732ff1fa7ea6955cc35832a44420c22ba,
0xaea6bfc8995aab535a4f53f8fd4e12ba1b843df1ac211112c943209f0869de48987c045e14d862c4357826165257b1dc6995a0afeb06afc12b89443169c2ba9a087fc89ea74fe3f7087be358422225d3aba11fc559a2ae96087c046a1b36523babc13095a0afeb06afc12b89443169c29aba12f1f6fea1275102cd0bfa222a82557093b84535748995ba15a4f7faa9ed16fb29c233b844b4bf1fa7ea70ca424955e0af661f4690510869927542ba9a4f078f39d657612fc7e9fa9c3392893aae5c22ba9a44cadd0ad27bfd54258c38f93f4fd4e09255c249a4729de4f196b2a12868d178046a8535754fd742c491fb9aae869d385354fe3f53827c4be84e1f8d1d46b080231fd742c89e53442e4143708a6aa988842758210b3e11c2ba9a12d3dfe13d532750235bba9756ca9c47e4ad483089132b7421eaa24d9d8faa6bac,
0x29d8b085fcdc2ba9a2aea0f1e73acaec2d5c256370aea68ababfd54160f1e73acaec2d5c256a6c1271fd43193134cddd4b1a2fc538534f68b25f708a686d8bad0a7fa6c57023f2b0a6ae84f12c9d8b9821480169a66ef3fba6355ec8ee0585753489d56bf64ca2e5761a93f09f0e878d4089ebac59075eb28d852faa15d4d5172bb14145c259335f2a6a13c9dd79821a85357489ff9693c56e86ab53c7c9fa7ea710c84ab843c25d389348e6ba9178fcac48e634f2daba47f542baa84a18bc18b10d5ec34e9114d510021d70aea69693c8995ba1aad4f1fa7ea7095708784b250c827ffd79fc74e7b45bed768f446a1b3433292bd95e0984d32b79dc3d489020bbc158375cbf0fd513156f9538495c4a218bae15d4d2d279132b556a74fe3f5384ae85611f1dc21e12c97f911a713a8813bd3917f8d44559a2c114e,
0x2811ae723b16460e58016b13a4a70a684bb844f272d05a7f74f5358453b17f0b0aea6bfc27d5aa83c79ceb2bb170959211b2d25e20d5705c9fbeaba045ce91470b58870a6aebfd55d4550ec7c9f37f5d554c35384b374d893645edf60ff0f5404669eab5783c1a7e6506556c4e247f5615d4d0975549feab11fd4929b0868ee55126885f8f33918c1e32859115d4d7f84b377dac8bdbed87aa02339b5838ef3b769b0a6aebfc259ba7ff8eab08e8fecaf5524a6c472bcc912551268999b9143b0dc119114d0da5418ea9b36c6e17c75580463f9a253636cae15d4d63e4fd5530c6f957555078f32fc7db5c49d6218938febb176d49281972ba9c2ba9a2aeaff55538dd89b2225c3ae1870a6ae8ddc7926279575078f39d657616ae19944fe19d3623e91fe1a4cf0d4302d526445342795751b84b272d5c2e9c3a7f,
0x1562b7ebac1e12c9fc7eaa9ae37ffd553fcd96110e077393d4fd4e0cbc9130f808bc18b14d886b4a57823f8a4544d853574b08f8fac1e12cdf6fd112753e0e4f0385753feb8df99453623f8aaba229137686d18d9a9b13d15ca7e1c29aba2b7ebe39b55bac1e12f5c6f93f8fd55195d5580463faa24d123b8e450cef7046fe6c2ba9aab15bf5d60f097ae37c9fc7ffd546e9b4fe40a392dce4f12a7ea713614d13f8f9c3514aae3d9283feb0aac56c4d758a9ea74095857535fe13ead55d6637425612c9d70c38c1020a83699585357490b3027f74d779e857029f977c8921c2ba9aeb31aadfeaa0f1e769ceb041aec5c2564846c6082b0aea6bfc27d5aaa1c2593ae10b0834e506ab95141727e5fcfe94faae875a74845ad61471d615d28329851e45eb589d228229abaaaff55a1c1612ee113d53d4c61,
0x27d28da429abaff558ad8f93e6ffeb5d554d224fcc25f93dbedce5384669ef069fa9c2470d32495489035e027748535562b697984b24cdfc7eabc86c0eeb7393d4fd4e095962ba096c7fe42ba9a1b7984b24cdfc7dbf972dea149d67593d5384b4947f5d0eb0a1810bc5ffac2ba9aab15b4bcc259264fe3f554d77e8dfff554fec89035248ffadce4f53f5384b5239e548bc7e429aba12cdf6fe5c4e52223b34c8ae58014693a45ac75857534499be4fe3e1e3cd4293aca7ebb09e9707fe614d5d1589fc7eaa9aefd1bf56ff557583c25e93dbedce5384669ef35834fd4e09124940ad780adf8d81187a902ed1e82043b34e6c95c314709b5a429a8343c2593e17e09afeac48f8f0867c34a63a6c2ba9a2b13f8fd553f5569b03be34fcbfa925740814355134a9fa9c55b2cb485ae37f6d30a9b01c29aba,
0x29364fcb1f27cdffd6baaa87aa7ef4f6fb642a708cd4d16208fa61aa709448ad3d0a68f54f93f8fe932749c737a4fcbfa925740819525e8535758f93f554fd1bfa4c9d271c8969e3d64308d5110c7a15d4d695274fcfd7c77ad71bf8fb271c89688e429ea9c122b6c153833e17fa7259a22ac117a15d4d63e4fd553f46fe932749c725586bd27e5fd7414a5494fde8574c9d271cd3f2ab08ebd5e853575a4c9d271cff84bb844f272ffe54644ea921a0e25e608a0c082a0d452b815c4a9027e95bbf034e490054914ac40fa60e1803c85753faef4fcaa15d4d796932625dc349c73fe13c9cbfea6a5eef46635a62431147a2e45842ad833be94514614d5c35584fcbf9feba0b52a40351853575a4c989770d271cff84f272ffd454b53fba74fc43e48130ca5d563c8555a5afd7f4146a7cd7089f84f874340f1975816,
0x3c9292f7dd21f215d4d7f84f8b26c2b60cd4a0a5c8923f16fc5fd285747a0f53f3e3c3119e1ab04ce168c9f78565462a1d86dd9ebb5b1ff90a68f5741eff57616191017f21c8b23ef07d3f1f4a6b319a2db6247e9e04d0f3074847ad23d0ae9a93f1a5320f3f4d554d214d5d1e9a93f1a4c9897afdc345ca0a09eb202750737799447d34857535a4c989749ff8f589926e0deb1f27f5d554107cbed19a9a23e986204d33d0aea6b499312cf5fe706f420e3e4fd553f449a5791a686aa24861e32a4f2470a1a862f1e429a0fe301b086654227f13a7e5c9e0fc4115d691e8934a64ffce0deb1f27eaa9fa2ac379790aea6a9364d3f2fdbb85b4ae829250a6ae993bd63e4fd5504baac47f5244355124305ac78ec938999a7b610ffc85357425dc227939d30cd47890ad612f30435a74917de853575fed2,
0x3508f5357427d1a2c8b6f7d213043190baaa2801ac00600aa128d1471b6630a684faae27e5fcff5d01b2d51410b51a28e36c542ba9a3d07abb0b0c880bf8b25571f7b3790aea6993ff09fa5e566a345916c549f97f3fd7412130451410b51a28e36da42ba3d4d7f84fd2f2b351a2c8b652c3cc9d3f0a92947085d54872cb036d1412c6081324322451406633b5a030bb46220b2b9c6f5300bbca801508f5357427fbe9098228a15d08be3f8fa5bf033aa15d59a8d862358b1e199c19151508f53497bee90d185351644b479acb6904670ccc1b7e47ebfb5b1cc4f150aea6bfc27e9327e49f97f3fd7406cb545042d468a38db790aea6bfc27e907993f8e9f9e4fa932525f87a4255e9866a505b39a44915c44a2f317ff214d1eaebfcd0ca22650a5c87161116afe542fde9a921cfd0ae8f5341ea7e7c7fe13f4993
]
private def stream6_7 : List Nat := [
0x2da511e9a508f535a9c1eb0844d6cbfd703a857535f1ff84f8b26c294b60cf775845bf17f4a14d1eaebfd5d85864405fc8722c907c2b22d7dccd1fbead8809a7abd887f90aea68f5fe13f484bbd13bcacd466a8cc297bbd1e89b9a395ffe14f5842ad896835ae23a0a2890c450ce5c8d211eae89d5ec3053f9fe4511cd3914ac40c1c51c35b30b50aea6bfc27e913af425f9297bbd527f3fd391215a4be8a00642cc00c1cf215d1eaab15ec5fe8f8e5cd5429a3d5d1384b8cc5982bd860a7e5fcfea1cae82438694a2925f62060e28e1ad987c857535fe13d930f69791559aaa946c345916d549f97f3fd741216318210ba28690a6aebfc27d1a2c8b60f3275521c6a4858c60842e8a1178db1edb550a6ae8f5feaaa7e09f468b22daaa854a301317e244889866a3c8e86c2d642f41b2c0dabb4a8051418882cb32a286f467,
0x60e28e0c0130be96a1228d215d1ea6bfde57a12ebd89497c671214a11ea6aebfc27f5795eabd9198dde8f73472bfa26955425e97c29e186c2156c4b3ea0d6b8514486228672e4250a68f575fef2bd09627f569297a9c81233089951829f97f3fa87239a72242bfa925e888b1035702c1c7d23a9429abaff09fd5a4c987bc92ad31341a4147669833a8d14a085b2928a117d7823e91e9777744f53f214d5d57618b85c45f208aea683cc9ff84fead24a2a4fe7fa72242c63042174504a14d1e96c368b27a707bef28853750b494bd4d13ae047ebfd391601645429a3d5d7fabb0b0c880bf90e4593d383df733299f56c48da27abc087c622bd96884a15d07993ff7925790a6ae8aaab95d82fd2857534c9ff84ff24a4fcbf9feba0365a634e916b1e42ba9a3d7f84ff20f327a54fc4a4be8c90f5296a6,
0x7f84ffd242608231557128c85d1422f9b247bf42c4d478a34734d919da309938fe9c9450b242ea30a3c51a45c28592f950a68f574fae043da449a5695fe13ff5665185553df1345c03351e35b6142e2ff2b2c51418895005142e7177996e4dbd3500b3fa14d5d09f534c355623fa6c4871e39b06c2860ce2e1fa14d1eae9283da449ff84f4be8c90beacb937eb0f4f54012384ae895e02a7d0ae19e9e58a85747a9a4a0f6912789ff84f4ad4bd4f8f0cd478d6d850b8be8a06089a663a9089acd3285144063cacb19662254034b32c7a8529ca32915303e045347aba0f69127fe13ebb0b0b172202fe439e9f93ef07d9726b34a222d8be3f5fec96195004f21fe082666a9a252e7325def4591c4264504a11ea0f7df35914740950cf4594a15d17e95ec317f5a64a5500f215d4d1ebfc27e97579096949fcff4e44852f30451410b,
0x14e0d5c089a8d086a4ada350b354c257b5b46a4de0a6ae0ce66546835091888c8190350a6ae8f5a44f97e9fd59081ff1bfae0fd3d228c7eaa8868bc2547d1f71b539381237b32c9a838114d1e89f2fd3fab26b9f68fb8da9c81f9193309803441a72c5230a735a00c833914f7d230aea68f5a44f97e9fd5935cfb47dc6d4e40ff1faaa2612451d02550d392ca600d1139ae75b41901142479c08a336b72c9423d4d5d13edf87e9ea7df71b4438fd5535c6fd3f2ab9948ed4923fae055b1cd86ecea290682514c08b0432914e1142ba3d4d7f84fd2c4d284bbd139c1e3fc18b86ef47d0234e6476699fa4be33890e90a689cfaf4d488d64854d1fa15d58032d45051a216fa15d4d697f84f64c3c94fa4fcbf9feba0908d92f3047025545042d479c7eef5c4a325083cc9e912789beb81fd6a6ce7d0a6ae9f5c087b48934ad2993,
0xc64750ba7e0d4504f55106daa8392508f5a44fe3e1e4a24fc9f70fe4409e106a09e42ba3d69079288c49e3e4fd5535dfe4afc841a8228513d5502fe4391a08fe9c952432caa3e3c7b0f90aea6abb0b0b17e9f9790aea689327f1f6fe210fc414f54108c2ba3d07993d2d71be4fe3ffe4aea233ee1fc882168c64f2174fd41341316457328dd55ca2827f4e44a14d1eba993d71be4fc591612327e5fcff4e4ab231b290b3751408c29a3d459161ea0f3264fe3f55cca9a628c1f40e6323a85d3f06a2827aa8836d541c88c2ba9a3d07993d2c7c9faaa6b8dfff37f10bee1f8d81c9ea7ea09149f97f228a7255932881431ba2f145042d2a3e8cef02f807da0988deccb26a04a1261074095434e4b29809cd73ce4655700985747a9ad237f5c4fbee364fe9c945042cbfab2103fe0fd3d228c7eaa8868bc2547d19d7bc70396,
0x4e24ea08a144f61aaa17697efaca4355d2a891fb95391e3329868f9fa14d5d1e9bf2712625cd311d3b5c1737e9f423d126a4474d4608ac7050d969a22508f53575e5a5ae37c9fc7ffc94fb87e364f53e067d54122a9f955c85a5279515c6318b3418a15d4d1eb489f4a0fd3d4fbee36f212f1faaa7f93f2fe9c95644366510286c3d4d95245e311b306db81030ae8f44f87e9ea7df7c7eaa8faca437c7178db3e85347aba4f0d84baaa4d32a491fd5b2c21868cc54e2c1af612ecd810fa14d5d1ebc84bd227f1fff37fd5064a9de331bb9182b2be3aa984334a14d5d37fd5bbc5904b9a654900d1fa3b56c7d27a930a8e42847aea27f1f74d46155944615d1ea69bfeaf212f4b1f27eaa9ae37ffc9f97f3fd392ac9550ca4327aa8916890c318dc85d1420c2ba3d37fd516427f1fa7e557293ca9a628c1f40e,
0x8f53575a4f65227df7fb458df8cced308d94e01fffac9cb288159e4a809d8fa57814d0d4129917a6a0ada190ae8f534a5a4f627c3f4f53efbfda2c6fc67308d94e18fd5516396560a28094a92a7186b211e93f2feac8e42ba3d4d69459edf65237d4e04f87e9ea7f1fa82682fbc67308daaa8b1c4504a90961aa296423d4d693d9489f7dfed1637e333b4c23653866a98434477b5b43214d1eaeb4bed167b7fae113c8faec31625c883d32fd930f3eea68da4a22bc065518b28625d893eb6a00a4a4251a4bd10b0768a1642ba9a3d7fb4b1f27eaa9e425c512620d93ee1f8d93c86c2fd2b290d178aa26d9c9e3d214d1e89312e6995243b63ff06c211984a14d5d1e84b10493c7c9faaa6b8df6fc9c95fa9de331bb97a1f5956c08fe9c96547c95051410b51e519c1b214d5d1e89f37f5d8fd5504b105bf4a,
0x9e05215eb48945c3484e440b02942728af2dde2846595a57abd08ca289d142323d292791c8415fa72f2d28aba4a246594a41e4acc114542a8be9c15fc9b2017434321103e7e50a29c948f495e5644828814f213b777302782a89c6a0469f44088f4a5faba0f1e737d542ac09ee7ea38b7c20444893fd0a294a2b09420a244841574dfc508c9cb492f0a1194d3f82132139695c3e42ba9a52aec0970ffe6e42ba6fc912129694d1945922b0feea584979ec18604c10600a2a582090ae948f4dfc561caa304a4504857534a47a6fe2c8b0f54561ec9e473055138c3414e423d5d29078f3a7e4df05d58289048464f9d9094abf321296bfa429a3d693da2df652c7c9f37df70fd4e1198d93d309da9f3224fc1a820790d87697f658aba27123f52,
0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084216929390d29092829489195979653e948514647a52
]
private def stream6 : List Nat :=
  (List.flatten [stream6_0, stream6_1, stream6_2, stream6_3, stream6_4, stream6_5, stream6_6, stream6_7]).map (decodeChunk 11 256)
private def exportData6 : List (Nat × Nat × Nat) := [
(0,0x0,0x0)
]
private def exports6 : List (Nat × (Nat × Nat)) :=
  exportData6.map fun (i, bits, signs) => (i, decodeClause 268 bits signs)

end OMA.RamseyCubeBlocks

open OMA.RamseyCubeBlocks in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1.H1 := by
  intro a hF hU
  have h0 : ∀ cl ∈ ([] : List (Nat × Nat)), validCl a cl := by simp
  have hb0 := block_sound (depth := 11) (bits := 11) (mask := 2047) (perChunkM1 := 255) (steps := 1150) (fuel := 78) (baseMask := 0x1400140014015521b520140014000000140014001401552014001400140000001401b52195219521b5201521952196503521b521b521b521b7a037a1b7af5900945100021032ff16bc698fcbfffffe8208a439a7cfffe8648210820c00017f1410c4000000e865a230820c0002900080028b16b4c112023281016ef51fcefffffffbfff7fff6ff4efffffffff7ffd7f0a409141d9dfff0b50954bdbdfff9fbffeff5ff0000b50d55fdbdffff4af2a000000002b409140d14000fd0e0000000000e1e462471c20838931b9921f611600931b99a1b61960068402244000106cffec8f779001040ffecaf77d80107c4000004860861870000000869a61870000004861a6187803b0a80008000defffd3c71a00006ef3e38f1e9c0679fffff9fb6f55a10a424c16900ecff7bdf06b5ff00000083061417) (importMask := 0x0)
    (exports := exports0) (chunks := stream0) hF hU h0 (by decide +kernel)
  have h1 := append_valid h0 hb0
  have hb1 := block_sound (depth := 11) (bits := 11) (mask := 2047) (perChunkM1 := 255) (steps := 1150) (fuel := 91) (baseMask := 0x142200020002b4221622142214220000163b022a023b143a14221622b622195300221422142a00020002000200021965002b163a1e3b163a0002143a0002c5fe0692590d6503bcfebe00400000000100082c8200200000049105134a0b0003c610853da23000049141118e2d005fbffff33b7dffffbffff37d3dff030326120877ef40120040000058e20200c10004002310441b0a90002300000c080000ea46d1f06420242310001e0a0000e90641f22530002110441f0a9000fffffffffff0086004425e6986987030a8881e50f280030a8881e50f2806c6c6ace2865acc2c0d4e1ed9a204cfc08f85ef9c2b4cede462c6202007fcfe0e927204007fcee02ba5206007ff5df5db870c0cb02253571597200220470f5189647679bffff9fb6f5421004240120009dff6bcfeeff5af4ff7bc00e01ff) (importMask := 0x28415e1c98557c0595f400465c41fdfffb400fe67cfe937d4ffcd3c9787fffffcfdfffffffdffffff7ffffffe47c41000664c6)
    (exports := exports1) (chunks := stream1) hF hU h1 (by decide +kernel)
  have h2 := append_valid h1 hb1
  have hb2 := block_sound (depth := 11) (bits := 11) (mask := 2047) (perChunkM1 := 255) (steps := 1150) (fuel := 92) (baseMask := 0x14201438142814100020000014200000042000280028003800000028b420194000180018a4200020000000000000006500380238d4380038042814280038c5965793708b4791229ebe00004000000000410c133c80200004c0030001210003410004058200000490c5200c2f00f7ffffffedbd7ff7fbfefffdf95f0b112c22c44bcf400644a027a000421280809900002310441f0a90002310440c0a8000e906d4fa95a0042110441f029000620600806800002310401f0a8000bda76afc3cb00020206eca61a699f830a8881f50f280830a8881f50f2007d84eece682127cdf868e5f7889be8dfa68e5f1889a6ce86ceeca7860880a4284d9ed9e7900e0280f5e91e79807ffff9993cf5c183d3dcfd8ffe0202f1e67ddffeca279fffff0eb6f542100424012000f7ef7e9a375fb684976bc70e9400) (importMask := 0x3dcf7c7ddfe7f23759295c6b92bedaceebe6fe6f6ffbbdd0a7c42dfb833bc3db6473ef676aa79b3e5eef2975d85fbe64e1d86fa966c0702a0b7e5d25aa7ac80fbefeeba01f439f53fef05ffffffffd6cdfbeffefb77bfffffffe206f74818272)
    (exports := exports2) (chunks := stream2) hF hU h2 (by decide +kernel)
  have h3 := append_valid h2 hb2
  have hb3 := block_sound (depth := 11) (bits := 11) (mask := 2047) (perChunkM1 := 255) (steps := 1150) (fuel := 90) (baseMask := 0x1420002000180020020016201420000014380018001000381000942814001940002014200420002014300000000000650038143004100030043800280238c5be3d93700965510cceba00404030100000491c731cd0f00004d0432000000003c1008030a220000490c7238e0f007ffffff7eff57cffffefbf64fdea091122fa041f97e00200fa260000e00244a86640002210441f0a90002310440e0a80002b54c5f7ddf0002100441e029000684680d06000002310041c0a0000cfdf78de7bf00060006ace698619f030a8881e50e200030a8881e50f200ede0eec660290785fe8fd5da0011305fe0af6530099706c4ceece4822980ec047c5e59e7880fc4c7f5e79e7980cfff7bda36f7dd0214e4fd2076060075fcf9d3fe93049f6bc70e947542100424012000fffffbcd36f7ff84c36bc70e9400) (importMask := 0x6cbd5df767fe92be67cffdf77fdffdffffffffd40267ffdff5dffff9763fe7dd9f5fdcc327ebe1c7ba9dc8039af95b5fdbff4b5f926f34e803047983aefb997f26edbfc7fff6ff8321da4ec2ce7873e99b05858c8f631670bd70c7b215778590645e139b1e80f6571ae83a47a95aa7b6e0fbafdef601f83bf7ffcff7fffffdfe001ffbeffff35ffbfffffeb2be6c1b8d13a)
    (exports := exports3) (chunks := stream3) hF hU h3 (by decide +kernel)
  have h4 := append_valid h3 hb3
  have hb4 := block_sound (depth := 11) (bits := 11) (mask := 2047) (perChunkM1 := 255) (steps := 1150) (fuel := 100) (baseMask := 0x1c30b4201e28023016280228142000001e3816281e2000381628362006001940b42808381c301638022014201638005316300a38163814300a2804280628c59e040a414c4121302e3e00000000102e0041100124d0b00000d00902c32b00034110752f91700004110413cf2f00ffbf67f264b5bafda712ff7c310240033a2084601388020080200000e00000a02000722210401e008000231044130a1000a906d5ff06f1672100401f029000eb5644d76fa0002310441e0a9000efd7ffffbff0000000460861e699703088881e50600083088881f50f0005dc646c40485f305fc6009125916804f86809924996f0e8ec4a441820980866842104040900a868601a008108045cdfabf36e0c10034f067955c62421c700b89907f679fffff9fb6f5421004250120007fef7fb0b7ffb6e4ff7bc70e9400) (importMask := 0xfe3ffbeb9c7f2b7f6fc39e050757beee563ffffd77bddf9b7e6a39378016c3f981684eef2a04d084040142bffb8c079ba284a77dcd61f66f60638c13203e8fd67ed603a3dffbca103a10041260e2310210d42d19511efed7ffffe5fe3fffff35776cf7f6d3ffabac02401198fe03bf0e37274f6ac01a880611315827a867e073020b39affffbfffffffffc087eeb1eff43da6bf3dbfaffffffffbe7fffffffffffffe6e453aac04402)
    (exports := exports4) (chunks := stream4) hF hU h4 (by decide +kernel)
  have h5 := append_valid h4 hb4
  have hb5 := block_sound (depth := 11) (bits := 11) (mask := 2047) (perChunkM1 := 255) (steps := 1150) (fuel := 73) (baseMask := 0xa3800380638003800380008021800000a38be38f63800380238002802081fc00e380838023800381810023802381b410e38de18021000380e380e38de18c5760780400000030df032812000180aac000c2cd20810a000049007000c00000385000405a2100004d2c1328d2500502180022424c05461ea537a00c000020200005ffda05451eb0024c3ab42c1f69071c0200044030290002310440f028000eb56d5f57ff000231044070a1000200600f82c20002310441e080000ffffeef768400060a06f8e60a38b603028881450d00003028880c50f200a80462ca180004e940ce2c88044040902cfa98406225a60204e4e000788022a06e0338c598026082f0f79c7980148532b21e190424c0f00121000002403431c98e80679fffff9fb6b4421004240120009dffebcf2ef75ba44f3bc70e9400) (importMask := 0xffffffdb8ea5c51ecbda7ffffffffffff41e0011073de10859054a3f87fdf0499e8eb1604120604000c00193e00200080062c28049801400000040800620800300080212013000041e6a7c200b674067e3c027e784988c0180b2401f804613b0181c302902048bbe07fffe7fe3efff8d0c000d08013aa0d1ce3e384006e00a73ab780eefcc8560902c4abe5fee2958ddadff13a88a2aa2aaaaaaafdffe51d43bffca97bd77ffffefffffffbfdf2ffff397f7ff0a05720804843)
    (exports := exports5) (chunks := stream5) hF hU h5 (by decide +kernel)
  have h6 := append_valid h5 hb5
  have hb6 := block_sound (depth := 11) (bits := 11) (mask := 2047) (perChunkM1 := 255) (steps := 1097) (fuel := 77) (baseMask := 0x100000000000000000000000000000000000000000000000000000410000000000000000000000000000c02416c240895001300ebe00000010000000080000042000000000850000000001000000010000000080c531870000f7bfefd66c9d6ef7feffbf7eadff44114b90148000c0020070000000e01284e161b0042200441f0a9000221000080a9000880200c004a0002100041d029000000281840000000000040d000000800285ad0000004000004a618618e010a8c81e50e200830a8c81e50e200ec0ceede182004efc0c3ade988604cbc0c9ade98c71ce61e06e4e202000043e00d69400000043e049492042000ffff59fa36e1cc025477f53b6e000495ffe53f6e8827134bff1eb2514210042401200085ff4bc72e9408200d33800e0000) (importMask := 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff2002502475da7be976758236227880000000514048074c424013840c28426c18001081083f844f57008020090082015804020004000006080518010400849018200042c00411000413e9271de177d7dc8abfbc1178f09821ecfc684f095d04e8e5e25e8587dd00c880020000004c0000714f02064200ef2a0be5811f9f8de0342149a660834196000040113e4800186200023cc08a0aaa0a8a8a07de41e1c60073cd0a02fffffcffffe58befffe00781fffffe9204530000000)
    (exports := exports6) (chunks := stream6) hF hU h6 (by decide +kernel)
  obtain ⟨_, ⟨v, hv⟩⟩ := hb6 (0, 0) (by decide +kernel)
  simpa using hv
