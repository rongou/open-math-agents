import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
-- Paley-17 gluing with four pivot neighbours inside L, degree-free, side B of the split on M:
-- generator k4/genK4.py by fleet worker r45-a2 (Pampasgras), adapted from r45-b4 genK3.py and r45-b2 genHG.py;
-- base proof shared/slice-r0-hg/HG.lean by fleet worker r45-a4, checker and clause families by r45-a1.
import Mathlib

-- Resolution checker: Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H3.R1.H4.R1.H2.R1.H1.R1.H1.lean (via LTS Wiki)
-- Clause families, unit clauses and the checker wrapper: adapted by r45-a1 (Pampasgras fleet); the gluing part by r45-a4.
namespace OMA.R45
def γ4 (v : Nat) : Nat := Nat.shiftLeft 1 v
def Ξ5 (a : Nat → Bool) (p n : Nat) : Prop :=
  ∃ v, (p.testBit v = true ∧ a v = true) ∨ (n.testBit v = true ∧ a v = false)
def γ (a : Nat → Bool) (c : Nat × Nat) : Prop :=
  (c.1 &&& c.2 = 0) ∧ Ξ5 a c.1 c.2
private lemma γ9 (v w : Nat) : (γ4 v).testBit w = decide (v = w) := by
  change (1 <<< v).testBit w = decide (v = w)
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
private lemma ο9 (x y w : Nat) :
    (Nat.lor x y).testBit w = (x.testBit w || y.testBit w) :=
  Nat.testBit_or x y w
private lemma γ5 (x y : Nat) : x &&& y = y &&& x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_and, Bool.and_comm]
private lemma ε3 (x y : Nat) : x ||| y = y ||| x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_or, Bool.or_comm]
private lemma α5 {x y : Nat} (h : x &&& y = 0) {v : Nat}
    (hx : x.testBit v = true) : y.testBit v = false := by
  have h0 : (x &&& y).testBit v = false := by rw [h]; simp
  rw [Nat.testBit_and, hx, Bool.true_and] at h0
  exact h0
private lemma α3 :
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
def η7 : Nat × Nat → Nat × Nat → Option (Nat × Nat)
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
private lemma η3 {a : Nat → Bool} {c1 c2 : Nat × Nat}
    (h1 : γ a c1) (h2 : γ a c2)
    (hd2 : c1.2 &&& c2.1 = 0) (hd1ne : c1.1 &&& c2.2 ≠ 0)
    (hpow : (c1.1 &&& c2.2) &&& ((c1.1 &&& c2.2) - 1) = 0) :
    γ a ((c1.1 ||| c2.1) ^^^ (c1.1 &&& c2.2), (c1.2 ||| c2.2) ^^^ (c1.1 &&& c2.2)) := by
  set d1 := c1.1 &&& c2.2 with hd1def
  obtain ⟨v, hv⟩ := α3 d1 hd1ne hpow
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
  have hn1v : c1.2.testBit v = false := α5 h1.1 hp1v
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
theorem ξ4 {a : Nat → Bool} {c1 c2 c3 : Nat × Nat}
    (h1 : γ a c1) (h2 : γ a c2) (hres : η7 c1 c2 = some c3) :
    γ a c3 := by
  rcases c1 with ⟨p1, n1⟩
  rcases c2 with ⟨p2, n2⟩
  unfold η7 at hres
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
        exact η3 h1 h2 (Nat.eq_of_beq_eq_true he1)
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
        have hcomm : p2 &&& n1 = n1 &&& p2 := γ5 _ _
        have hsym := η3 h2 h1
          (by rw [γ5]; exact Nat.eq_of_beq_eq_true he2)
          (by rw [hcomm]; exact Nat.ne_of_beq_eq_false he1)
          (by rw [hcomm]; exact Nat.eq_of_beq_eq_true he3)
        rw [ε3 p2 p1, ε3 n2 n1, hcomm] at hsym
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
def ο {α : Type} : Nat → List α → List α → List α
  | _, [], acc => acc.reverse
  | m, c :: cs, acc =>
    match Nat.beq (Nat.land m 1) 0 with
    | true => ο (Nat.shiftRight m 1) cs acc
    | false => ο (Nat.shiftRight m 1) cs (c :: acc)
def ε6 {α : Type} (m : Nat) (cs : List α) : List α :=
  ο m cs []
private lemma α0 {α : Type} :
    ∀ (cs acc : List α) (m : Nat) (x : α),
      x ∈ ο m cs acc → x ∈ cs ∨ x ∈ acc
  | [], acc, _, x, hx => by
    simp [ο] at hx
    exact Or.inr hx
  | c :: cs, acc, m, x, hx => by
    unfold ο at hx
    cases h : Nat.beq (Nat.land m 1) 0
    · rw [h] at hx
      rcases α0 cs (c :: acc) _ x hx with h1 | h2
      · exact Or.inl (List.mem_cons_of_mem c h1)
      · rcases List.mem_cons.mp h2 with rfl | h3
        · exact Or.inl List.mem_cons_self
        · exact Or.inr h3
    · rw [h] at hx
      rcases α0 cs acc _ x hx with h1 | h2
      · exact Or.inl (List.mem_cons_of_mem c h1)
      · exact Or.inr h2
private lemma κ9 {α : Type} {m : Nat} {cs : List α} {x : α}
    (hx : x ∈ ε6 m cs) : x ∈ cs := by
  rcases α0 cs [] m x hx with h | h
  · exact h
  · cases h
def δ0 {α : Type} : BTree α → Nat → List α → BTree α
  | t, _, [] => t
  | t, idx, c :: cs => δ0 (t.set idx c) (idx + 1) cs
private lemma γ6 {α : Type} {P : α → Prop} :
    ∀ (cs : List α) (t : BTree α) (idx : Nat),
      t.All P → (∀ c ∈ cs, P c) → (δ0 t idx cs).All P
  | [], _t, _, ht, _ => ht
  | c :: cs, t, idx, ht, hcs =>
    γ6 cs (t.set idx c) (idx + 1)
      (t.set_all ht idx c (hcs c List.mem_cons_self))
      (fun x hx => hcs x (List.mem_cons_of_mem c hx))
def β1 (depth : Nat) (cs : List (Nat × Nat)) : Option (BTree (Nat × Nat)) :=
  match cs with
  | [] => none
  | c0 :: _ => some (δ0 (BTree.mkD c0 depth) 0 cs)
private lemma ξ8 {P : (Nat × Nat) → Prop} {depth : Nat} {cs : List (Nat × Nat)}
    {t : BTree (Nat × Nat)} (hcs : ∀ c ∈ cs, P c) (hload : β1 depth cs = some t) :
    t.All P := by
  cases cs with
  | nil => simp [β1] at hload
  | cons c0 rest =>
    simp only [β1, Option.some.injEq] at hload
    subst hload
    exact γ6 (c0 :: rest) (BTree.mkD c0 depth) 0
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
def α6 (bits mask perChunkM1 : Nat) (t : BTree (Nat × Nat)) (st : BitStream)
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
        match η7 acc (t.get sl) with
        | none => none
        | some acc' => α6 bits mask perChunkM1 t st1 acc' f
private lemma ε4 {a : Nat → Bool} {bits mask perChunkM1 : Nat}
    {t : BTree (Nat × Nat)} (ht : t.All (γ a)) :
    ∀ fuel st acc res st', γ a acc →
      α6 bits mask perChunkM1 t st acc fuel = some (res, st') → γ a res
  | 0, _, _, _, _, _, h => by simp [α6] at h
  | f + 1, st, acc, res, st', hacc, h => by
    unfold α6 at h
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
        cases hres : η7 acc (t.get sl) with
        | none => rw [hres] at h; cases h
        | some acc' =>
          rw [hres] at h
          have hacc' : γ a acc' := ξ4 hacc (t.get_all ht sl) hres
          exact ε4 ht f st1 acc' res st' hacc' h
def β2 (bits mask perChunkM1 : Nat) (t : BTree (Nat × Nat)) (st : BitStream)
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
            match α6 bits mask perChunkM1 t st2 (t.get h0) chainFuel with
            | none => false
            | some ((p, n), st3) =>
              match Nat.beq p 0, Nat.beq n 0 with
              | true, true => true
              | _, _ => β2 bits mask perChunkM1 (t.set dst (p, n)) st3 s chainFuel
theorem Ξ {a : Nat → Bool} {bits mask perChunkM1 : Nat} :
    ∀ steps t st cf, t.All (γ a) →
      β2 bits mask perChunkM1 t st steps cf = true → False
  | 0, _, _, _, _, h => by simp [β2] at h
  | s + 1, t, st, cf, ht, h => by
    unfold β2 at h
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
            cases h3 : α6 bits mask perChunkM1 t st2 (t.get h0) cf with
            | none => rw [h3] at h; cases h
            | some p3 =>
              rcases p3 with ⟨⟨p, n⟩, st3⟩
              rw [h3] at h
              dsimp only at h
              have hcl : γ a (p, n) := ε4 ht cf st2 (t.get h0) (p, n) st3 (t.get_all ht h0) h3
              cases hb1 : Nat.beq p 0 <;> cases hb2 : Nat.beq n 0
              · rw [hb1, hb2] at h; exact Ξ s _ st3 cf (t.set_all ht dst (p, n) hcl) h
              · rw [hb1, hb2] at h; exact Ξ s _ st3 cf (t.set_all ht dst (p, n) hcl) h
              · rw [hb1, hb2] at h; exact Ξ s _ st3 cf (t.set_all ht dst (p, n) hcl) h
              · have hc1 : p = 0 := Nat.eq_of_beq_eq_true hb1
                have hc2 : n = 0 := Nat.eq_of_beq_eq_true hb2
                obtain ⟨v, hv⟩ := hcl.2
                rw [hc1, hc2] at hv
                simp at hv

def τ (depth tokBits tokMask perChunkM1 steps chainFuel fMask : Nat)
    (F : List (Nat × Nat)) (chunks : List Nat) : Bool :=
  match β1 depth (ε6 fMask F) with
  | none => false
  | some t => β2 tokBits tokMask perChunkM1 t (.mk 0 0 chunks) steps chainFuel

end OMA.R45

namespace OMA.R45

theorem ν0 {depth tokBits tokMask perChunkM1 steps chainFuel fMask : Nat}
    {F : List (Nat × Nat)} {chunks : List Nat}
    (h : τ depth tokBits tokMask perChunkM1 steps chainFuel fMask F chunks = true)
    (a : Nat → Bool) (hF : ∀ cl ∈ F, γ a cl) : False := by
  unfold τ at h
  cases hload : β1 depth (ε6 fMask F) with
  | none => rw [hload] at h; cases h
  | some t =>
    rw [hload] at h
    exact Ξ steps t _ chainFuel
      (ξ8 (fun cl hcl => hF cl (κ9 hcl)) hload) h

private lemma η4 {n : Nat} {L : List Nat}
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
def θ8 (j : Nat) : Nat := j*(j-1)/2
theorem θ0 (j : Nat) : θ8 (j+1) = θ8 j + j := by
  cases j with
  | zero => decide
  | succ j =>
    change (j+1+1)*(j+1)/2 = (j+1)*j/2+(j+1)
    have h : (j+1+1)*(j+1) = (j+1)*j+2*(j+1) := by ring
    rw [h]
    omega
theorem ρ0 : Monotone θ8 := by
  apply monotone_nat_of_le_succ
  intro j
  rw [θ0]
  omega
end P17Glue

namespace P17Glue

open Finset SimpleGraph OMA.R45

/-- Variable of the edge `{i, j}` with `i < j` (graph6 column order). -/
def η (i j : Nat) : Nat := j * (j - 1) / 2 + i

def α1 (x : Nat) : List Nat → Nat
  | [] => 0
  | y :: ys => Nat.lor (γ4 (η x y)) (α1 x ys)

/-- Bits of all pairs of an increasing list. -/
def Δ : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.lor (α1 x xs) (Δ xs)

theorem η2 (x : Nat) (ys : List Nat) (w : Nat) :
    (α1 x ys).testBit w = true ↔ ∃ y ∈ ys, η x y = w := by
  induction ys with
  | nil => simp [α1]
  | cons y ys ih => simp [α1, Nat.testBit_or, γ9, ih]


theorem γ7 : ∀ (L : List Nat), L.Pairwise (· < ·) →
    ∀ x ∈ L, ∀ y ∈ L, x < y → (Δ L).testBit (η x y) = true
  | [], _, x, hx, _, _, _ => absurd hx List.not_mem_nil
  | z :: zs, hpw, x, hx, y, hy, hxy => by
    rw [List.pairwise_cons] at hpw
    unfold Δ
    rw [ο9]
    rcases List.mem_cons.mp hx with rfl | hx'
    · rcases List.mem_cons.mp hy with rfl | hy'
      · omega
      · simp [(η2 x zs _).mpr ⟨y, hy', rfl⟩]
    · have hzx := hpw.1 x hx'
      rcases List.mem_cons.mp hy with rfl | hy'
      · omega
      · simp [γ7 zs hpw.2 x hx' y hy' hxy]

theorem θ1 {i j j' : Nat} (hij : i < j) (hjj : j < j') (i' : Nat) : η i j < η i' j' := by
  unfold η
  have h1 : j * (j - 1) / 2 + j ≤ j' * (j' - 1) / 2 := by
    have hm := P17Glue.ρ0 (show j + 1 ≤ j' by omega)
    have hs := P17Glue.θ0 j
    unfold P17Glue.θ8 at hm hs
    simp only [Nat.add_sub_cancel] at hm hs
    omega
  omega

theorem Γ8 {i j i' j' : Nat} (hij : i < j) (hij' : i' < j') (h : η i j = η i' j') : i = i' ∧ j = j' := by
  rcases lt_trichotomy j j' with hj | rfl | hj
  · exact absurd h (ne_of_lt (θ1 hij hj i'))
  · unfold η at h; exact ⟨by omega, rfl⟩
  · exact absurd h.symm (ne_of_lt (θ1 hij' hj i))

/-- The edge assignment of a graph on `Fin 24`. -/
noncomputable def Ω (G : SimpleGraph (Fin 24)) (k : Nat) : Bool := by
  classical
  exact decide (∃ i j : Fin 24, i < j ∧ η i.val j.val = k ∧ G.Adj i j)

theorem θ9 (G : SimpleGraph (Fin 24)) {i j : Fin 24} (hij : i < j) :
    Ω G (η i.val j.val) = true ↔ G.Adj i j := by
  unfold Ω
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨i', j', hlt, he, hadj⟩
    obtain ⟨e1, e2⟩ := Γ8 (Fin.lt_def.mp hlt) (Fin.lt_def.mp hij) he
    have : i' = i := Fin.ext e1
    have : j' = j := Fin.ext e2
    subst_vars
    exact hadj
  · intro h; exact ⟨i, j, hij, rfl, h⟩

end P17Glue

namespace P17Glue

open Finset SimpleGraph OMA.R45

def η5 : Nat := 0xd18bd18ba3168c74634668da3d1d1a6b77

def ε7 : List (Nat × Nat) :=
  (List.range 17).flatMap (fun j => (List.range j).map (fun i =>
    if η5.testBit (η i j) then (γ4 (η (7 + i) (7 + j)), 0) else (0, γ4 (η (7 + i) (7 + j)))))

/-- Units for the pivot `0`: adjacent to `1..6`, non-adjacent to the Paley block `7..23`. -/
def ν1 : List (Nat × Nat) :=
  (List.range 6).map (fun k => (γ4 (η 0 (1 + k)), 0)) ++
    (List.range 17).map (fun k => (0, γ4 (η 0 (7 + k))))

/-- `L = {0,1,2,3,4} ∪ M` and `R = {5,6} ∪ (block \ M)` as vertex masks (`m` = mask of `M` in the block). -/
def Tm (m : Nat) : Nat := 31 ||| (m <<< 7)
def Rm (m : Nat) : Nat := 96 ||| ((m ^^^ (2 ^ 17 - 1)) <<< 7)

/-- Lex clause for the pair `(u, w)`, depth `t`, agreement pattern `n` on the block columns `7..6+t`. -/
def υ8 (u w n : Nat) : Nat → Nat
  | 0 => 0
  | s + 1 => if n.testBit s then υ8 u w n s else υ8 u w n s ||| γ4 (η u (7 + s)) ||| γ4 (η w (7 + s))
def υ9 (u w n : Nat) : Nat → Nat
  | 0 => 0
  | s + 1 => if n.testBit s then υ9 u w n s ||| γ4 (η u (7 + s)) ||| γ4 (η w (7 + s)) else υ9 u w n s
def Γ (u w t n : Nat) : Nat × Nat :=
  (υ8 u w n t ||| γ4 (η u (7 + t)), υ9 u w n t ||| γ4 (η w (7 + t)))

/-- Rows of `1, 2, 3, 4` and of `5, 6` in lexicographic order on the block columns `7..14`. -/
def ρ6 : List (Nat × Nat) :=
  [(1, 2), (2, 3), (3, 4), (5, 6)].flatMap (fun p =>
    (List.range 8).flatMap (fun t => (List.range (2 ^ t)).map (fun n => Γ p.1 p.2 t n)))

theorem ξ9 (G : SimpleGraph (Fin 24)) {i j : Fin 24} (hij : i < j) (h : G.Adj i j) :
    γ (Ω G) (γ4 (η i.val j.val), 0) :=
  ⟨by simp, ⟨η i.val j.val, Or.inl ⟨by rw [γ9]; simp, (θ9 G hij).mpr h⟩⟩⟩

theorem ο0 (G : SimpleGraph (Fin 24)) {i j : Fin 24} (hij : i < j) (h : ¬ G.Adj i j) :
    γ (Ω G) (0, γ4 (η i.val j.val)) := by
  refine ⟨by simp, ⟨η i.val j.val, Or.inr ⟨by rw [γ9]; simp, ?_⟩⟩⟩
  cases hv : Ω G (η i.val j.val)
  · rfl
  · exact absurd ((θ9 G hij).mp hv) h

theorem α9 {G : SimpleGraph (Fin 24)} {S : Finset (Fin 24)}
    (h : ∀ x ∈ S, ∀ y ∈ S, x < y → G.Adj x y) : G.IsClique (S : Set (Fin 24)) := by
  intro x hx y hy hxy
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · exact h x hx y hy hlt
  · exact (h y hy x hx hgt).symm

theorem θ4 (G : SimpleGraph (Fin 24))
    (hblock : ∀ i j : Fin 24, 7 ≤ i.val → i < j →
      (G.Adj i j ↔ η5.testBit ((j.val - 7) * (j.val - 7 - 1) / 2 + (i.val - 7)) = true)) :
    ∀ cl ∈ ε7, γ (Ω G) cl := by
  intro cl hcl
  unfold ε7 at hcl
  obtain ⟨j, hj, hcl⟩ := List.mem_flatMap.mp hcl
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hcl
  rw [List.mem_range] at hj hi
  let a : Fin 24 := ⟨7 + i, by omega⟩
  let b : Fin 24 := ⟨7 + j, by omega⟩
  have hab : a < b := by rw [Fin.lt_def]; simp [a, b]; omega
  have hb := hblock a b (by simp [a]) hab
  have e1 : (b.val - 7) * (b.val - 7 - 1) / 2 + (a.val - 7) = η i j := by
    simp [a, b, η]
  rw [e1] at hb
  split_ifs with ht
  · exact ξ9 G hab (hb.mpr ht)
  · exact ο0 G hab (fun h => ht (hb.mp h))

end P17Glue

namespace P17Glue

open Finset SimpleGraph OMA.R45

/-! Explicit input clauses (r45-a4): a clause of a family is given by the vertex mask of its vertex set. -/

/-- The vertices of a vertex mask, increasing. -/
def α2 (V : Nat) : List Nat := (List.range 24).filter (fun x => V.testBit x)

theorem ρ7 (V : Nat) :
    (α2 V).Pairwise (· < ·) ∧ ∀ x ∈ α2 V, x < 24 ∧ V.testBit x = true := by
  refine ⟨List.Pairwise.filter _ List.pairwise_lt_range, ?_⟩
  intro x hx
  simp only [α2, List.mem_filter, List.mem_range] at hx
  exact hx

/-- The clause of the vertex set `V`: not all pairs of colour `c`. -/
def ο1 (c : Bool) (V : Nat) : Nat × Nat :=
  if c then (0, Δ (α2 V)) else (Δ (α2 V), 0)

/-- `V` has `k` vertices, all allowed. -/
def ξ0 (allowed k : Nat) (V : Nat) : Bool :=
  ((α2 V).length == k) && (α2 V).all (fun x => allowed.testBit x)

theorem κ0 (G : SimpleGraph (Fin 24)) (allowed k : Nat) (c : Bool)
    (hP : ∀ S : Finset (Fin 24), S.card = k → (∀ v ∈ S, allowed.testBit v.val = true) →
      (∀ x ∈ S, ∀ y ∈ S, x < y → (G.Adj x y ↔ c = true)) → False)
    (V : Nat) (hV : ξ0 allowed k V = true) : γ (Ω G) (ο1 c V) := by
  simp only [ξ0, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hV
  obtain ⟨hlen, hal⟩ := hV
  obtain ⟨hpw, hmem⟩ := ρ7 V
  have hlt : ∀ x ∈ α2 V, x < 24 := fun x hx => (hmem x hx).1
  obtain ⟨S, hScard, hSmem⟩ := η4 hpw hlt
  have hcard : S.card = k := by rw [hScard, hlen]
  have hall : ∀ v ∈ S, allowed.testBit v.val = true := fun v hv => hal v.val ((hSmem v).mp hv)
  have hnot : ¬ (∀ x ∈ S, ∀ y ∈ S, x < y → (G.Adj x y ↔ c = true)) := fun h => hP S hcard hall h
  push Not at hnot
  obtain ⟨x, hx, y, hy, hxy, hne⟩ := hnot
  have hbit : (Δ (α2 V)).testBit (η x.val y.val) = true :=
    γ7 (α2 V) hpw x.val ((hSmem x).mp hx) y.val ((hSmem y).mp hy) (Fin.lt_def.mp hxy)
  have ha := θ9 G hxy
  cases c
  · have hadj : G.Adj x y := by
      rcases hne with ⟨h, _⟩ | ⟨_, h⟩
      · exact h
      · cases h
    show γ (Ω G) (Δ (α2 V), 0)
    exact ⟨by simp, ⟨η x.val y.val, Or.inl ⟨hbit, ha.mpr hadj⟩⟩⟩
  · have hnadj : ¬ G.Adj x y := by
      rcases hne with ⟨_, h⟩ | ⟨h, _⟩
      · exact absurd rfl h
      · exact h
    show γ (Ω G) (0, Δ (α2 V))
    refine ⟨by simp, ⟨η x.val y.val, Or.inr ⟨hbit, ?_⟩⟩⟩
    cases hv : Ω G (η x.val y.val)
    · rfl
    · exact absurd (ha.mp hv) hnadj

theorem ξ1 {G : SimpleGraph (Fin 24)} {k allowed : Nat}
    (hno : ∀ S : Finset (Fin 24), (∀ v ∈ S, allowed.testBit v.val = true) → ¬ G.IsNClique k S)
    (V : Nat) (hV : ξ0 allowed k V = true) : γ (Ω G) (ο1 true V) := by
  apply κ0 G allowed k true _ V hV
  intro S hcard hall hpairs
  exact hno S hall ⟨α9 (fun x hx y hy hxy => (hpairs x hx y hy hxy).mpr rfl), hcard⟩

theorem κ1 {G : SimpleGraph (Fin 24)} {k allowed : Nat}
    (hno : ∀ S : Finset (Fin 24), (∀ v ∈ S, allowed.testBit v.val = true) → ¬ Gᶜ.IsNClique k S)
    (V : Nat) (hV : ξ0 allowed k V = true) : γ (Ω G) (ο1 false V) := by
  apply κ0 G allowed k false _ V hV
  intro S hcard hall hpairs
  refine hno S hall ⟨α9 (fun x hx y hy hxy => ?_), hcard⟩
  rw [SimpleGraph.compl_adj]
  refine ⟨ne_of_lt hxy, fun h => ?_⟩
  have := (hpairs x hx y hy hxy).mp h
  cases this

/-! Symmetry clauses. -/

/-- Row `u` is lexicographically at least row `w` on the block columns `7..14`. -/
def ν (G : SimpleGraph (Fin 24)) (u w : Fin 24) : Prop :=
  ∀ t : Nat, (ht : t < 8) →
    (∀ s : Nat, (hs : s < t) → (G.Adj u ⟨7 + s, by omega⟩ ↔ G.Adj w ⟨7 + s, by omega⟩)) →
    G.Adj w ⟨7 + t, by omega⟩ → G.Adj u ⟨7 + t, by omega⟩

def ο2 : List (Nat × Nat) := [(1, 2), (2, 3), (3, 4), (5, 6)]

/-- Bit facts about one lex clause, checked by evaluation. -/
def ν2 (u w t n : Nat) : Bool :=
  ((Γ u w t n).1 &&& (Γ u w t n).2 == 0) && (Γ u w t n).1.testBit (η u (7 + t)) &&
    (Γ u w t n).2.testBit (η w (7 + t)) &&
    (List.range t).all (fun s =>
      if n.testBit s then (Γ u w t n).2.testBit (η u (7 + s)) && (Γ u w t n).2.testBit (η w (7 + s))
      else (Γ u w t n).1.testBit (η u (7 + s)) && (Γ u w t n).1.testBit (η w (7 + s)))

def ο3 : Bool :=
  ο2.all (fun p => (List.range 8).all (fun t => (List.range (2 ^ t)).all (fun n => ν2 p.1 p.2 t n)))

def ρ2 : ο3 = true := by decide +kernel

theorem η8 (G : SimpleGraph (Fin 24)) (u : Nat) (hu : u < 7) (s : Nat) (hs : s < 17) :
    Ω G (η u (7 + s)) = true ↔ G.Adj ⟨u, by omega⟩ ⟨7 + s, by omega⟩ :=
  θ9 G (i := ⟨u, by omega⟩) (j := ⟨7 + s, by omega⟩) (by rw [Fin.lt_def]; simp; omega)

theorem α7 (G : SimpleGraph (Fin 24)) (u w : Nat) (hu : u < 7) (hw : w < 7)
    (hlex : ν G ⟨u, by omega⟩ ⟨w, by omega⟩) (t n : Nat) (ht : t < 8)
    (hfacts : ν2 u w t n = true) :
    γ (Ω G) (Γ u w t n) := by
  simp only [ν2, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hfacts
  obtain ⟨⟨⟨hdis, hut⟩, hwt⟩, hs⟩ := hfacts
  refine ⟨hdis, ?_⟩
  have pos (s : Nat) (hst : s < t) (hb : n.testBit s = false) :
      (Γ u w t n).1.testBit (η u (7 + s)) = true ∧ (Γ u w t n).1.testBit (η w (7 + s)) = true := by
    have := hs s hst; rw [hb] at this; simpa using this
  have neg (s : Nat) (hst : s < t) (hb : n.testBit s = true) :
      (Γ u w t n).2.testBit (η u (7 + s)) = true ∧ (Γ u w t n).2.testBit (η w (7 + s)) = true := by
    have := hs s hst; rw [hb] at this; simpa using this
  by_cases hA : ∃ s, s < t ∧ Ω G (η u (7 + s)) ≠ n.testBit s
  · obtain ⟨s, hst, hne⟩ := hA
    cases hb : n.testBit s
    · rw [hb] at hne
      exact ⟨η u (7 + s), Or.inl ⟨(pos s hst hb).1, by simpa using hne⟩⟩
    · rw [hb] at hne
      exact ⟨η u (7 + s), Or.inr ⟨(neg s hst hb).1, by simpa using hne⟩⟩
  by_cases hB : ∃ s, s < t ∧ Ω G (η w (7 + s)) ≠ n.testBit s
  · obtain ⟨s, hst, hne⟩ := hB
    cases hb : n.testBit s
    · rw [hb] at hne
      exact ⟨η w (7 + s), Or.inl ⟨(pos s hst hb).2, by simpa using hne⟩⟩
    · rw [hb] at hne
      exact ⟨η w (7 + s), Or.inr ⟨(neg s hst hb).2, by simpa using hne⟩⟩
  push Not at hA hB
  have agree : ∀ s : Nat, (hs' : s < t) →
      (G.Adj ⟨u, by omega⟩ ⟨7 + s, by omega⟩ ↔ G.Adj ⟨w, by omega⟩ ⟨7 + s, by omega⟩) := by
    intro s hs'
    rw [← η8 G u hu s (by omega), ← η8 G w hw s (by omega), hA s hs', hB s hs']
  cases hua : Ω G (η u (7 + t))
  · have hnu : ¬ G.Adj ⟨u, by omega⟩ ⟨7 + t, by omega⟩ := by
      rw [← η8 G u hu t (by omega), hua]; simp
    have hnw : ¬ G.Adj ⟨w, by omega⟩ ⟨7 + t, by omega⟩ := fun h => hnu (hlex t ht agree h)
    have hwa : Ω G (η w (7 + t)) = false := by
      cases hh : Ω G (η w (7 + t))
      · rfl
      · exact absurd ((η8 G w hw t (by omega)).mp hh) hnw
    exact ⟨η w (7 + t), Or.inr ⟨hwt, hwa⟩⟩
  · exact ⟨η u (7 + t), Or.inl ⟨hut, hua⟩⟩

theorem ρ3 (G : SimpleGraph (Fin 24))
    (hs : ν G 1 2 ∧ ν G 2 3 ∧ ν G 3 4 ∧ ν G 5 6) :
    ∀ cl ∈ ρ6, γ (Ω G) cl := by
  have hf := ρ2
  simp only [ο3, List.all_eq_true, List.mem_range] at hf
  intro cl hcl
  simp only [ρ6, List.mem_flatMap, List.mem_map, List.mem_range] at hcl
  obtain ⟨p, hp, t, ht, n, hn, rfl⟩ := hcl
  have hpt := hf p hp t ht n hn
  simp only [ο2, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact α7 G 1 2 (by omega) (by omega) hs.1 t n ht hpt
  · exact α7 G 2 3 (by omega) (by omega) hs.2.1 t n ht hpt
  · exact α7 G 3 4 (by omega) (by omega) hs.2.2.1 t n ht hpt
  · exact α7 G 5 6 (by omega) (by omega) hs.2.2.2 t n ht hpt


/-! The core: a fixed position `m` of `M`, sorted rows, a certificate. -/

def Φ (d3 d4r d4k d5 : List Nat) : List (Nat × Nat) :=
  ε7 ++ ν1 ++ ρ6 ++ d3.map (ο1 true) ++ d4r.map (ο1 false) ++
    d4k.map (ο1 true) ++ d5.map (ο1 false)

def Θ (fm : Nat) (d3 d4r d4k d5 : List Nat) : Nat :=
  fm ||| ((2 ^ (d3.length + d4r.length + d4k.length + d5.length) - 1) <<< 1179)

def α4 (m : Nat) (d3 d4r d4k d5 : List Nat) : Bool :=
  d3.all (ξ0 (Tm m) 3) && d4r.all (ξ0 (Rm m) 4) && d4k.all (ξ0 (2 ^ 24 - 1) 4) &&
    d5.all (ξ0 (2 ^ 24 - 1) 5)

theorem ξ5 (G : SimpleGraph (Fin 24))
    (h0 : ∀ v : Fin 24, G.Adj 0 v ↔ 1 ≤ v.val ∧ v.val ≤ 6) :
    ∀ cl ∈ ν1, γ (Ω G) cl := by
  intro cl hcl
  unfold ν1 at hcl
  rcases List.mem_append.mp hcl with hcl | hcl
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hcl
    rw [List.mem_range] at hk
    exact ξ9 G (i := 0) (j := ⟨1 + k, by omega⟩) (by rw [Fin.lt_def]; simp)
      ((h0 _).mpr (by simp; omega))
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hcl
    rw [List.mem_range] at hk
    exact ο0 G (i := 0) (j := ⟨7 + k, by omega⟩) (by rw [Fin.lt_def]; simp)
      (fun h => by have := (h0 _).mp h; simp at this; omega)

theorem Ξ3 (m : Nat) (d3 d4r d4k d5 : List Nat) (G : SimpleGraph (Fin 24))
    (hK : G.CliqueFree 4) (hI : Gᶜ.CliqueFree 5)
    (h0 : ∀ v : Fin 24, G.Adj 0 v ↔ 1 ≤ v.val ∧ v.val ≤ 6)
    (hblock : ∀ i j : Fin 24, 7 ≤ i.val → i < j →
      (G.Adj i j ↔ η5.testBit ((j.val - 7) * (j.val - 7 - 1) / 2 + (i.val - 7)) = true))
    (htri : ∀ S : Finset (Fin 24), (∀ v ∈ S, (Tm m).testBit v.val = true) → ¬ G.IsNClique 3 S)
    (hind : ∀ S : Finset (Fin 24), (∀ v ∈ S, (Rm m).testBit v.val = true) → ¬ Gᶜ.IsNClique 4 S)
    (hs : ν G 1 2 ∧ ν G 2 3 ∧ ν G 3 4 ∧ ν G 5 6)
    (hd : α4 m d3 d4r d4k d5 = true) {steps fuel fm : Nat} {chunks : List Nat}
    (cert : τ 12 12 4095 255 steps fuel (Θ fm d3 d4r d4k d5) (Φ d3 d4r d4k d5) chunks
      = true) : False := by
  simp only [α4, Bool.and_eq_true, List.all_eq_true] at hd
  obtain ⟨⟨⟨h3, h4r⟩, h4k⟩, h5⟩ := hd
  apply ν0 cert (Ω G)
  intro cl hcl
  simp only [Φ, List.mem_append, List.mem_map] at hcl
  rcases hcl with ((((((hc | hc) | hc) | ⟨V, hV, rfl⟩) | ⟨V, hV, rfl⟩) | ⟨V, hV, rfl⟩) | ⟨V, hV, rfl⟩)
  · exact θ4 G hblock cl hc
  · exact ξ5 G h0 cl hc
  · exact ρ3 G hs cl hc
  · exact ξ1 htri V (h3 V hV)
  · exact κ1 hind V (h4r V hV)
  · exact ξ1 (fun S _ => hK S) V (h4k V hV)
  · exact κ1 (fun S _ => hI S) V (h5 V hV)

end P17Glue

namespace P17Glue

open Finset SimpleGraph OMA.R45

/-! Relabelling (r45-a4). -/

/-- Paley adjacency of block positions, symmetric. -/
def ξ (x y : Nat) : Bool :=
  if x < y then η5.testBit (η x y) else if y < x then η5.testBit (η y x) else false

theorem ξ2 {G H : SimpleGraph (Fin 24)} (e : G ↪g H) {S : Finset (Fin 24)} {k : Nat}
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
  hb : ∀ v w : Fin 24, 7 ≤ v.val → 7 ≤ w.val → (G.Adj v w ↔ ξ (v.val - 7) (w.val - 7) = true)
  hM : ∀ v ∈ M, 7 ≤ v.val
  hc : M.card = 5
  tri : ∀ S : Finset (Fin 24), (∀ v ∈ S, v.val < 5 ∨ v ∈ M) → ¬ G.IsNClique 3 S
  ind : ∀ S : Finset (Fin 24), (∀ v ∈ S, 5 ≤ v.val ∧ v ∉ M) → ¬ Gᶜ.IsNClique 4 S

theorem Θ9 (G : SimpleGraph (Fin 24))
    (h : ∀ i j : Fin 17, i < j → (G.Adj (Fin.natAdd 7 i) (Fin.natAdd 7 j) ↔
      η5.testBit (j.val * (j.val - 1) / 2 + i.val) = true)) :
    ∀ v w : Fin 24, 7 ≤ v.val → 7 ≤ w.val → (G.Adj v w ↔ ξ (v.val - 7) (w.val - 7) = true) := by
  have κ : ∀ v w : Fin 24, 7 ≤ v.val → v.val < w.val →
      (G.Adj v w ↔ η5.testBit (η (v.val - 7) (w.val - 7)) = true) := by
    intro v w hv hvw
    have hh := h ⟨v.val - 7, by omega⟩ ⟨w.val - 7, by omega⟩ (by rw [Fin.lt_def]; simp; omega)
    have e1 : (Fin.natAdd 7 (⟨v.val - 7, by omega⟩ : Fin 17) : Fin 24) = v := Fin.ext (by simp; omega)
    have e2 : (Fin.natAdd 7 (⟨w.val - 7, by omega⟩ : Fin 17) : Fin 24) = w := Fin.ext (by simp; omega)
    rw [e1, e2] at hh
    exact hh
  intro v w hv hw
  rcases lt_trichotomy v.val w.val with hlt | heq | hgt
  · rw [κ v w hv hlt]
    simp [ξ, hlt, show v.val - 7 < w.val - 7 by omega]
  · have : v = w := Fin.ext heq
    subst this
    simp [ξ]
  · rw [G.adj_comm, κ w v hw hgt]
    simp [ξ, show ¬ v.val - 7 < w.val - 7 by omega, show w.val - 7 < v.val - 7 by omega]

theorem τ5 {G : SimpleGraph (Fin 24)}
    (hb : ∀ v w : Fin 24, 7 ≤ v.val → 7 ≤ w.val → (G.Adj v w ↔ ξ (v.val - 7) (w.val - 7) = true)) :
    ∀ i j : Fin 24, 7 ≤ i.val → i < j →
      (G.Adj i j ↔ η5.testBit ((j.val - 7) * (j.val - 7 - 1) / 2 + (i.val - 7)) = true) := by
  intro i j hi hij
  have hlt := Fin.lt_def.mp hij
  rw [hb i j hi (by omega)]
  simp [ξ, show i.val - 7 < j.val - 7 by omega, η]


/-- Relabelling by a permutation that fixes `0` and respects the vertex classes and the block. -/
theorem ξ3 {G : SimpleGraph (Fin 24)} {M : Finset (Fin 24)} (H : Hyp G M)
    (π : Equiv.Perm (Fin 24)) (p0 : π 0 = 0)
    (p16 : ∀ v : Fin 24, (1 ≤ (π v).val ∧ (π v).val ≤ 6) ↔ (1 ≤ v.val ∧ v.val ≤ 6))
    (p5 : ∀ v : Fin 24, (π v).val < 5 ↔ v.val < 5)
    (p7 : ∀ v : Fin 24, 7 ≤ (π v).val ↔ 7 ≤ v.val)
    (ppal : ∀ v w : Fin 24, 7 ≤ v.val → 7 ≤ w.val →
      ξ ((π v).val - 7) ((π w).val - 7) = ξ (v.val - 7) (w.val - 7)) :
    Hyp (G.comap π) (M.map π.symm.toEmbedding) := by
  let iso : G.comap π ≃g G := SimpleGraph.Iso.comap π G
  have memM : ∀ v, v ∈ M.map π.symm.toEmbedding ↔ π v ∈ M := by
    intro v
    rw [Finset.mem_map_equiv]
    simp
  have memL : ∀ v, (v.val < 5 ∨ v ∈ M.map π.symm.toEmbedding) → ((π v).val < 5 ∨ π v ∈ M) := by
    intro v h
    rcases h with h | h
    · exact Or.inl ((p5 v).mpr h)
    · exact Or.inr ((memM v).mp h)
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
    apply H.tri (S.map iso.toEmbedding.toEmbedding) _ (ξ2 iso.toEmbedding hcl)
    intro x hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hx
    exact memL v (hS v hv)
  · intro S hS hcl
    apply H.ind (S.map iso.toEmbedding.toEmbedding) _
      (ξ2 (SimpleGraph.Embedding.complEquiv iso.toEmbedding) hcl)
    intro x hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hx
    change 5 ≤ (π v).val ∧ π v ∉ M
    obtain ⟨h3, hnM⟩ := hS v hv
    refine ⟨?_, fun h => hnM ((memM v).mpr h)⟩
    have := p5 v
    omega

end P17Glue

namespace P17Glue

open Finset SimpleGraph OMA.R45

/-! Sorting the rows of `1, 2` and of `3, 4, 5, 6` (r45-a4). -/

open Classical in
/-- The row of `u` on the block columns `7..14`, column `7` most significant. -/
noncomputable def κ (G : SimpleGraph (Fin 24)) (u : Fin 24) : Nat :=
  (if G.Adj u ⟨7 + 0, by decide⟩ then 128 else 0) +
    (if G.Adj u ⟨7 + 1, by decide⟩ then 64 else 0) +
    (if G.Adj u ⟨7 + 2, by decide⟩ then 32 else 0) +
    (if G.Adj u ⟨7 + 3, by decide⟩ then 16 else 0) +
    (if G.Adj u ⟨7 + 4, by decide⟩ then 8 else 0) +
    (if G.Adj u ⟨7 + 5, by decide⟩ then 4 else 0) +
    (if G.Adj u ⟨7 + 6, by decide⟩ then 2 else 0) +
    (if G.Adj u ⟨7 + 7, by decide⟩ then 1 else 0)

theorem δ (p : Prop) [Decidable p] (c : Nat) : (if p then c else 0) ≤ c := by
  split <;> omega

theorem β {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) (c : Nat) :
    (if p then c else 0) = (if q then c else 0) := by
  by_cases hp : p
  · rw [if_pos hp, if_pos (h.mp hp)]
  · rw [if_neg hp, if_neg (fun hq => hp (h.mpr hq))]

theorem β0 (G : SimpleGraph (Fin 24)) (u w : Fin 24) (h : κ G w ≤ κ G u) : ν G u w := by
  classical
  intro t ht hag hw
  interval_cases t
  · by_contra hu
    have hX : (if G.Adj u ⟨7 + 0, by decide⟩ then 128 else 0) = 0 := if_neg hu
    have hY : (if G.Adj w ⟨7 + 0, by decide⟩ then 128 else 0) = 128 := if_pos hw
    have B1 := δ (G.Adj u ⟨7 + 1, by decide⟩) 64
    have B2 := δ (G.Adj u ⟨7 + 2, by decide⟩) 32
    have B3 := δ (G.Adj u ⟨7 + 3, by decide⟩) 16
    have B4 := δ (G.Adj u ⟨7 + 4, by decide⟩) 8
    have B5 := δ (G.Adj u ⟨7 + 5, by decide⟩) 4
    have B6 := δ (G.Adj u ⟨7 + 6, by decide⟩) 2
    have B7 := δ (G.Adj u ⟨7 + 7, by decide⟩) 1
    unfold κ at h
    omega
  · by_contra hu
    have hX : (if G.Adj u ⟨7 + 1, by decide⟩ then 64 else 0) = 0 := if_neg hu
    have hY : (if G.Adj w ⟨7 + 1, by decide⟩ then 64 else 0) = 64 := if_pos hw
    have E0 := β (hag 0 (by omega)) 128
    have B2 := δ (G.Adj u ⟨7 + 2, by decide⟩) 32
    have B3 := δ (G.Adj u ⟨7 + 3, by decide⟩) 16
    have B4 := δ (G.Adj u ⟨7 + 4, by decide⟩) 8
    have B5 := δ (G.Adj u ⟨7 + 5, by decide⟩) 4
    have B6 := δ (G.Adj u ⟨7 + 6, by decide⟩) 2
    have B7 := δ (G.Adj u ⟨7 + 7, by decide⟩) 1
    unfold κ at h
    omega
  · by_contra hu
    have hX : (if G.Adj u ⟨7 + 2, by decide⟩ then 32 else 0) = 0 := if_neg hu
    have hY : (if G.Adj w ⟨7 + 2, by decide⟩ then 32 else 0) = 32 := if_pos hw
    have E0 := β (hag 0 (by omega)) 128
    have E1 := β (hag 1 (by omega)) 64
    have B3 := δ (G.Adj u ⟨7 + 3, by decide⟩) 16
    have B4 := δ (G.Adj u ⟨7 + 4, by decide⟩) 8
    have B5 := δ (G.Adj u ⟨7 + 5, by decide⟩) 4
    have B6 := δ (G.Adj u ⟨7 + 6, by decide⟩) 2
    have B7 := δ (G.Adj u ⟨7 + 7, by decide⟩) 1
    unfold κ at h
    omega
  · by_contra hu
    have hX : (if G.Adj u ⟨7 + 3, by decide⟩ then 16 else 0) = 0 := if_neg hu
    have hY : (if G.Adj w ⟨7 + 3, by decide⟩ then 16 else 0) = 16 := if_pos hw
    have E0 := β (hag 0 (by omega)) 128
    have E1 := β (hag 1 (by omega)) 64
    have E2 := β (hag 2 (by omega)) 32
    have B4 := δ (G.Adj u ⟨7 + 4, by decide⟩) 8
    have B5 := δ (G.Adj u ⟨7 + 5, by decide⟩) 4
    have B6 := δ (G.Adj u ⟨7 + 6, by decide⟩) 2
    have B7 := δ (G.Adj u ⟨7 + 7, by decide⟩) 1
    unfold κ at h
    omega
  · by_contra hu
    have hX : (if G.Adj u ⟨7 + 4, by decide⟩ then 8 else 0) = 0 := if_neg hu
    have hY : (if G.Adj w ⟨7 + 4, by decide⟩ then 8 else 0) = 8 := if_pos hw
    have E0 := β (hag 0 (by omega)) 128
    have E1 := β (hag 1 (by omega)) 64
    have E2 := β (hag 2 (by omega)) 32
    have E3 := β (hag 3 (by omega)) 16
    have B5 := δ (G.Adj u ⟨7 + 5, by decide⟩) 4
    have B6 := δ (G.Adj u ⟨7 + 6, by decide⟩) 2
    have B7 := δ (G.Adj u ⟨7 + 7, by decide⟩) 1
    unfold κ at h
    omega
  · by_contra hu
    have hX : (if G.Adj u ⟨7 + 5, by decide⟩ then 4 else 0) = 0 := if_neg hu
    have hY : (if G.Adj w ⟨7 + 5, by decide⟩ then 4 else 0) = 4 := if_pos hw
    have E0 := β (hag 0 (by omega)) 128
    have E1 := β (hag 1 (by omega)) 64
    have E2 := β (hag 2 (by omega)) 32
    have E3 := β (hag 3 (by omega)) 16
    have E4 := β (hag 4 (by omega)) 8
    have B6 := δ (G.Adj u ⟨7 + 6, by decide⟩) 2
    have B7 := δ (G.Adj u ⟨7 + 7, by decide⟩) 1
    unfold κ at h
    omega
  · by_contra hu
    have hX : (if G.Adj u ⟨7 + 6, by decide⟩ then 2 else 0) = 0 := if_neg hu
    have hY : (if G.Adj w ⟨7 + 6, by decide⟩ then 2 else 0) = 2 := if_pos hw
    have E0 := β (hag 0 (by omega)) 128
    have E1 := β (hag 1 (by omega)) 64
    have E2 := β (hag 2 (by omega)) 32
    have E3 := β (hag 3 (by omega)) 16
    have E4 := β (hag 4 (by omega)) 8
    have E5 := β (hag 5 (by omega)) 4
    have B7 := δ (G.Adj u ⟨7 + 7, by decide⟩) 1
    unfold κ at h
    omega
  · by_contra hu
    have hX : (if G.Adj u ⟨7 + 7, by decide⟩ then 1 else 0) = 0 := if_neg hu
    have hY : (if G.Adj w ⟨7 + 7, by decide⟩ then 1 else 0) = 1 := if_pos hw
    have E0 := β (hag 0 (by omega)) 128
    have E1 := β (hag 1 (by omega)) 64
    have E2 := β (hag 2 (by omega)) 32
    have E3 := β (hag 3 (by omega)) 16
    have E4 := β (hag 4 (by omega)) 8
    have E5 := β (hag 5 (by omega)) 4
    have E6 := β (hag 6 (by omega)) 2
    unfold κ at h
    omega


/-- A permutation that fixes `0`, the block and the classes `{1..4}`, `{5,6}`, `{0..4}`. -/
structure SwapOK (π : Equiv.Perm (Fin 24)) : Prop where
  p0 : π 0 = 0
  p16 : ∀ v : Fin 24, (1 ≤ (π v).val ∧ (π v).val ≤ 6) ↔ (1 ≤ v.val ∧ v.val ≤ 6)
  p5 : ∀ v : Fin 24, (π v).val < 5 ↔ v.val < 5
  pblk : ∀ v : Fin 24, 7 ≤ v.val → π v = v
  p7 : ∀ v : Fin 24, 7 ≤ (π v).val ↔ 7 ≤ v.val

theorem γ8 (G : SimpleGraph (Fin 24)) (π : Equiv.Perm (Fin 24)) (hπ : SwapOK π) (u : Fin 24) :
    κ (G.comap π) u = κ G (π u) := by
  unfold κ
  have e : ∀ c : Fin 24, 7 ≤ c.val → ∀ k : Nat,
      @ite ℕ ((G.comap π).Adj u c) (Classical.propDecidable _) k 0 =
        @ite ℕ (G.Adj (π u) c) (Classical.propDecidable _) k 0 := by
    intro c hc k
    exact @β _ _ (Classical.propDecidable _) (Classical.propDecidable _)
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


theorem ν3 {G : SimpleGraph (Fin 24)} {M : Finset (Fin 24)} (H : Hyp G M)
    (π : Equiv.Perm (Fin 24)) (hπ : SwapOK π) :
    Hyp (G.comap π) (M.map π.symm.toEmbedding) ∧
      (∀ v, v ∈ M.map π.symm.toEmbedding ↔ v ∈ M) := by
  refine ⟨ξ3 H π hπ.p0 hπ.p16 hπ.p5 hπ.p7 ?_, ?_⟩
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
noncomputable def ε8 (G : SimpleGraph (Fin 24)) (a b : Fin 24) : Equiv.Perm (Fin 24) :=
  if κ G a < κ G b then Equiv.swap a b else Equiv.refl _

theorem θ5 (G : SimpleGraph (Fin 24)) (a b : Fin 24) (h : SwapOK (Equiv.swap a b)) :
    SwapOK (ε8 G a b) := by
  unfold ε8
  split_ifs
  · exact h
  · exact ⟨rfl, fun v => Iff.rfl, fun v => Iff.rfl, fun v _ => rfl, fun v => Iff.rfl⟩

theorem ρ8 (G : SimpleGraph (Fin 24)) (a b : Fin 24) (hab : a ≠ b) (h : SwapOK (Equiv.swap a b)) :
    κ (G.comap (ε8 G a b)) a = max (κ G a) (κ G b) ∧
    κ (G.comap (ε8 G a b)) b = min (κ G a) (κ G b) ∧
    ∀ c : Fin 24, c ≠ a → c ≠ b → κ (G.comap (ε8 G a b)) c = κ G c := by
  rw [γ8 G _ (θ5 G a b h), γ8 G _ (θ5 G a b h)]
  unfold ε8
  split_ifs with hlt
  · refine ⟨by rw [Equiv.swap_apply_left]; omega, by rw [Equiv.swap_apply_right]; omega, ?_⟩
    intro c hca hcb
    rw [γ8 G _ h, Equiv.swap_apply_of_ne_of_ne hca hcb]
  · refine ⟨by simp only [Equiv.refl_apply]; omega, by simp only [Equiv.refl_apply]; omega, ?_⟩
    intro c _ _
    rw [γ8 G _ ⟨rfl, fun v => Iff.rfl, fun v => Iff.rfl, fun v _ => rfl, fun v => Iff.rfl⟩]
    rfl

theorem θ6 : SwapOK (Equiv.swap (1 : Fin 24) 2) := ⟨by decide, by decide, by decide, by decide, by decide⟩
theorem ο4 : SwapOK (Equiv.swap (2 : Fin 24) 3) := ⟨by decide, by decide, by decide, by decide, by decide⟩
theorem ψ0 : SwapOK (Equiv.swap (3 : Fin 24) 4) := ⟨by decide, by decide, by decide, by decide, by decide⟩
theorem ψ1 : SwapOK (Equiv.swap (5 : Fin 24) 6) := ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- One comparator: a relabelled graph with the same block set and keys `max`/`min` at `a`/`b`. -/
theorem υ {G : SimpleGraph (Fin 24)} {M : Finset (Fin 24)} (H : Hyp G M) (a b : Fin 24)
    (hab : a ≠ b) (h : SwapOK (Equiv.swap a b)) :
    ∃ G' M', Hyp G' M' ∧ (∀ v, v ∈ M' ↔ v ∈ M) ∧
      κ G' a = max (κ G a) (κ G b) ∧ κ G' b = min (κ G a) (κ G b) ∧
      ∀ c : Fin 24, c ≠ a → c ≠ b → κ G' c = κ G c := by
  obtain ⟨H', hM'⟩ := ν3 H (ε8 G a b) (θ5 G a b h)
  exact ⟨_, _, H', hM', ρ8 G a b hab h⟩


theorem τ6 {G : SimpleGraph (Fin 24)} {M : Finset (Fin 24)} (H : Hyp G M) :
    ∃ G' M', Hyp G' M' ∧ (∀ v, v ∈ M' ↔ v ∈ M) ∧
      ν G' 1 2 ∧ ν G' 2 3 ∧ ν G' 3 4 ∧ ν G' 5 6 := by
  obtain ⟨G1, M1, H1, m1, a1, b1, c1⟩ := υ H 1 2 (by decide) θ6
  obtain ⟨G2, M2, H2, m2, a2, b2, c2⟩ := υ H1 2 3 (by decide) ο4
  obtain ⟨G3, M3, H3, m3, a3, b3, c3⟩ := υ H2 3 4 (by decide) ψ0
  obtain ⟨G4, M4, H4, m4, a4, b4, c4⟩ := υ H3 1 2 (by decide) θ6
  obtain ⟨G5, M5, H5, m5, a5, b5, c5⟩ := υ H4 2 3 (by decide) ο4
  obtain ⟨G6, M6, H6, m6, a6, b6, c6⟩ := υ H5 1 2 (by decide) θ6
  obtain ⟨G7, M7, H7, m7, a7, b7, c7⟩ := υ H6 5 6 (by decide) ψ1
  have c1_3 := c1 3 (by decide) (by decide)
  have c1_4 := c1 4 (by decide) (by decide)
  have c1_5 := c1 5 (by decide) (by decide)
  have c1_6 := c1 6 (by decide) (by decide)
  have c2_1 := c2 1 (by decide) (by decide)
  have c2_4 := c2 4 (by decide) (by decide)
  have c2_5 := c2 5 (by decide) (by decide)
  have c2_6 := c2 6 (by decide) (by decide)
  have c3_1 := c3 1 (by decide) (by decide)
  have c3_2 := c3 2 (by decide) (by decide)
  have c3_5 := c3 5 (by decide) (by decide)
  have c3_6 := c3 6 (by decide) (by decide)
  have c4_3 := c4 3 (by decide) (by decide)
  have c4_4 := c4 4 (by decide) (by decide)
  have c4_5 := c4 5 (by decide) (by decide)
  have c4_6 := c4 6 (by decide) (by decide)
  have c5_1 := c5 1 (by decide) (by decide)
  have c5_4 := c5 4 (by decide) (by decide)
  have c5_5 := c5 5 (by decide) (by decide)
  have c5_6 := c5 6 (by decide) (by decide)
  have c6_3 := c6 3 (by decide) (by decide)
  have c6_4 := c6 4 (by decide) (by decide)
  have c6_5 := c6 5 (by decide) (by decide)
  have c6_6 := c6 6 (by decide) (by decide)
  have c7_1 := c7 1 (by decide) (by decide)
  have c7_2 := c7 2 (by decide) (by decide)
  have c7_3 := c7 3 (by decide) (by decide)
  have c7_4 := c7 4 (by decide) (by decide)
  refine ⟨G7, M7, H7, fun v => by rw [m7, m6, m5, m4, m3, m2, m1], ?_, ?_, ?_, ?_⟩
  · exact β0 G7 1 2 (by omega)
  · exact β0 G7 2 3 (by omega)
  · exact β0 G7 3 4 (by omega)
  · exact β0 G7 5 6 (by omega)

end P17Glue

namespace P17Glue

/-- The orbit representatives of this part (triangle-free 5-subsets of the block, side B). -/
def ξ7 : List Nat := [0x493,0x1093,0x2489,0x4093,0x5029,0x9083]

/-- Orbit table in 3 chunks by `mask % 3`; `(mask, k, j)`: the mask is the image of representative `j` under `x ↦ aff k x`. -/
def Ξ0 : List (Nat × Nat × Nat) := [(16653,17,0),(33306,18,0),(66612,19,0),(67665,34,0),(5217,40,0),(10434,41,0),(20868,42,0),(41736,43,0),(83472,44,0),(17541,53,0),(35082,54,0),(70164,55,0),(20625,80,0),(41250,81,0),(82500,82,0),(4293,91,0),(8586,92,0),(17172,93,0),(34344,94,0),(68688,95,0),(70689,101,0),(22593,116,0),(45186,117,0),(90372,118,0),(16773,17,1),(33546,18,1),(67092,19,1),(83985,34,1),(18513,57,1),(37026,58,1),(74052,59,1),(5193,63,1),(10386,64,1),(20772,65,1),(41544,66,1),(83088,67,1),(4677,68,1),(9354,69,1),(18708,70,1),(37416,71,1),(74832,72,1),(17673,76,1),(35346,77,1),(70692,78,1),(69669,101,1),(20673,116,1),(41346,117,1),(82692,118,1),(17553,14,2),(35106,15,2),(70212,16,2),(20613,63,2),(41226,64,2),(82452,65,2),(18693,17,3),(37386,18,3),(74772,19,3),(16713,23,3),(33426,24,3),(66852,25,3),(71745,46,3),(5253,53,3),(10506,54,3),(21012,55,3),(42024,56,3),(84048,57,3),(5157,78,3),(10314,79,3),(20628,80,3),(41256,81,3),(82512,82,3),(66609,89,3),(18753,110,3),(37506,111,3),(75012,112,3),(20553,116,3),(41106,117,3),(82212,118,3),(1317,5,4),(2634,6,4),(5268,7,4),(10536,8,4),(21072,9,4),(42144,10,4),(84288,11,4),(77889,23,4),(66585,27,4),(84033,16,5),(5313,27,5),(10626,28,5),(21252,29,5),(42504,30,5),(85008,31,5),(4389,42,5),(8778,43,5),(17556,44,5),(35112,45,5),(70224,46,5),(66705,67,5),(70209,68,5),(5265,89,5),(10530,90,5),(21060,91,5),(42120,92,5),(84240,93,5),(4197,104,5),(8394,105,5),(16788,106,5),(33576,107,5),(67152,108,5),(66597,119,5)]
def Ξ1 : List (Nat × Nat × Nat) := [(1171,0,0),(4684,2,0),(18736,4,0),(74944,6,0),(18817,7,0),(75268,9,0),(19465,10,0),(77860,12,0),(24649,13,0),(98596,15,0),(66121,16,0),(4306,21,0),(17224,23,0),(68896,25,0),(6721,26,0),(26884,28,0),(107536,30,0),(84001,31,0),(36931,32,0),(8518,36,0),(34072,38,0),(71746,46,0),(12421,47,0),(49684,49,0),(37153,51,0),(18514,57,0),(74056,59,0),(17041,60,0),(68164,62,0),(5257,63,0),(21028,65,0),(84112,67,0),(4645,68,0),(18580,70,0),(74320,72,0),(17569,73,0),(70276,75,0),(9481,76,0),(37924,78,0),(67858,84,0),(20614,86,0),(82456,88,0),(33841,89,0),(12610,97,0),(50440,99,0),(99346,103,0),(67621,104,0),(4171,105,0),(16684,107,0),(66736,109,0),(2401,110,0),(9604,112,0),(38416,114,0),(74881,119,0),(18691,120,0),(74764,122,0),(18457,123,0),(73828,125,0),(16585,126,0),(66340,128,0),(1609,129,0),(6436,131,0),(25744,133,0),(102976,135,0),(4243,0,1),(16972,2,1),(67888,4,1),(4705,5,1),(18820,7,1),(75280,9,1),(19489,10,1),(77956,12,1),(24841,13,1),(99364,15,1),(67657,16,1),(6226,21,1),(24904,23,1),(99616,25,1),(68161,26,1),(5251,27,1),(21004,29,1),(84016,31,1),(36961,32,1),(73798,36,1),(16525,37,1),(66100,39,1),(1129,40,1),(4516,42,1),(18064,44,1),(72256,46,1),(13441,47,1),(53764,49,1),(70210,52,1),(9349,53,1),(37396,55,1),(34066,61,1),(37186,74,1),(20626,80,1),(82504,82,1),(33937,83,1),(16534,86,1),(66136,88,1),(1201,89,1),(4804,91,1),(19216,93,1),(76864,95,1),(22657,96,1),(90628,98,1),(50185,99,1),(68626,103,1),(6181,104,1),(24724,106,1),(98896,108,1),(66721,109,1),(2371,110,1),(9484,112,1),(37936,114,1),(74785,119,1),(18499,120,1),(73996,122,1),(16921,123,1),(67684,125,1),(4297,126,1),(17188,128,1),(68752,130,1),(6433,131,1),(25732,133,1),(102928,135,1),(18706,1,2),(74824,3,2),(18577,4,2),(74308,6,2),(17545,7,2),(70180,9,2),(9289,10,2),(37156,12,2),(16969,17,2),(67876,19,2),(4681,20,2),(18724,22,2),(74896,24,2),(18721,25,2),(74884,27,2),(18697,28,2),(74788,30,2),(18505,31,2),(74020,33,2),(6211,34,2),(24844,36,2),(99376,38,2),(67681,39,2),(4291,40,2),(17164,42,2),(68656,44,2),(6241,45,2),(24964,47,2),(99856,49,2),(68641,50,2),(4261,51,2),(17044,53,2),(68176,55,2),(5281,56,2),(21124,58,2),(84496,60,2),(37921,61,2),(67666,67,2),(16531,0,3),(66124,2,3),(1177,3,3),(4708,5,3),(18832,7,3),(75328,9,3),(19585,10,3),(78340,12,3),(25609,13,3),(102436,15,3),(73801,16,3),(36946,21,3),(5266,27,3),(21064,29,3),(84256,31,3),(37441,32,3),(67633,34,3),(4195,35,3),(16780,37,3),(67120,39,3),(3169,40,3),(12676,42,3),(50704,44,3),(24838,48,3),(99352,50,3),(34081,51,3),(74050,59,3),(17029,60,3),(68116,62,3),(5161,63,3),(20644,65,3),(82576,67,3),(4741,68,3),(18964,70,3),(75856,72,3),(20641,73,3),(82564,75,3),(34057,76,3),(67906,84,3),(12355,85,3),(49420,87,3),(4294,91,3),(17176,93,3),(68704,95,3),(6337,96,3),(25348,98,3),(101392,100,3),(71713,101,3),(66706,103,3),(2341,104,3),(9364,106,3),(37456,108,3),(37906,114,3),(74761,119,3),(18451,120,3),(73804,122,3),(16537,123,3),(66148,125,3),(1225,126,3),(4900,128,3),(19600,130,3),(78400,132,3),(25729,133,3),(102916,135,3),(20521,0,4),(82084,2,4),(33097,3,4),(75010,13,4),(18949,14,4),(75796,16,4),(3265,17,4),(13060,19,4),(52240,21,4),(49414,25,4),(4198,29,4),(16792,31,4),(67168,33,4),(73990,1,5),(16909,2,5),(67636,4,5),(4201,5,5),(16804,7,5),(67216,9,5),(3361,10,5),(13444,12,5),(53776,14,5),(24709,17,5),(98836,19,5),(66601,20,5),(2131,21,5),(8524,23,5),(34096,25,5),(77890,33,5),(18961,34,5),(75844,36,5),(20617,37,5),(82468,39,5),(33865,40,5),(18754,48,5),(75016,50,5),(4678,52,5),(18712,54,5),(74848,56,5),(18625,57,5),(74500,59,5),(17929,60,5),(71716,62,5),(12361,63,5),(49444,65,5),(18694,70,5),(74776,72,5),(18481,73,5),(73924,75,5),(16777,76,5),(67108,78,5),(3145,79,5),(12580,81,5),(50320,83,5),(8521,85,5),(34084,87,5),(74818,95,5),(18565,96,5),(74260,98,5),(17449,99,5),(69796,101,5),(33817,102,5),(6466,110,5),(25864,112,5),(103456,114,5),(75841,115,5),(20611,116,5),(82444,118,5),(4246,121,5),(16984,123,5),(67936,125,5),(4801,126,5),(19204,128,5),(76816,130,5),(22561,131,5),(90244,133,5),(49417,134,5)]
def Ξ2 : List (Nat × Nat × Nat) := [(2342,1,0),(9368,3,0),(37472,5,0),(37634,8,0),(38930,11,0),(49298,14,0),(2153,20,0),(8612,22,0),(34448,24,0),(13442,27,0),(53768,29,0),(73862,33,0),(4259,35,0),(17036,37,0),(68144,39,0),(35873,45,0),(24842,48,0),(99368,50,0),(74306,52,0),(9257,56,0),(37028,58,0),(34082,61,0),(10514,64,0),(42056,66,0),(9290,69,0),(37160,71,0),(35138,74,0),(18962,77,0),(75848,79,0),(33929,83,0),(10307,85,0),(41228,87,0),(67682,90,0),(6305,96,0),(25220,98,0),(100880,100,0),(49673,102,0),(8342,106,0),(33368,108,0),(4802,111,0),(19208,113,0),(76832,115,0),(37382,121,0),(36914,124,0),(33170,127,0),(3218,130,0),(12872,132,0),(51488,134,0),(8486,1,1),(33944,3,1),(9410,6,1),(37640,8,1),(38978,11,1),(49682,14,1),(3113,20,1),(12452,22,1),(49808,24,1),(10502,28,1),(42008,30,1),(73922,33,1),(36899,35,1),(33050,38,1),(2258,41,1),(9032,43,1),(36128,45,1),(26882,48,1),(107528,50,1),(35105,51,1),(18698,54,1),(74792,56,1),(17033,60,1),(68132,62,1),(18593,73,1),(74372,75,1),(10313,79,1),(41252,81,1),(67874,84,1),(8267,85,1),(33068,87,1),(2402,90,1),(9608,92,1),(38432,94,1),(45314,97,1),(100370,100,1),(34313,102,1),(12362,105,1),(49448,107,1),(4742,111,1),(18968,113,1),(75872,115,1),(36998,121,1),(33842,124,1),(8594,127,1),(34376,129,1),(12866,132,1),(51464,134,1),(9353,0,2),(37412,2,2),(37154,5,2),(35090,8,2),(18578,11,2),(74312,13,2),(33938,18,2),(9362,21,2),(37448,23,2),(37442,26,2),(37394,29,2),(37010,32,2),(12422,35,2),(49688,37,2),(8582,41,2),(34328,43,2),(12482,46,2),(49928,48,2),(8522,52,2),(34088,54,2),(10562,57,2),(42248,59,2),(75842,62,2),(33833,66,2),(33062,1,3),(2354,4,3),(9416,6,3),(37664,8,3),(39170,11,3),(51218,14,3),(18473,20,3),(73892,22,3),(2633,26,3),(10532,28,3),(42128,30,3),(74882,33,3),(8390,36,3),(33560,38,3),(6338,41,3),(25352,43,3),(101408,45,3),(12419,47,3),(49676,49,3),(68162,52,3),(37025,58,3),(34058,61,3),(10322,64,3),(41288,66,3),(9482,69,3),(37928,71,3),(41282,74,3),(68114,77,3),(33953,83,3),(24710,86,3),(98840,88,3),(2147,90,3),(8588,92,3),(34352,94,3),(12674,97,3),(50696,99,3),(33353,102,3),(4682,105,3),(18728,107,3),(74912,109,3),(18953,113,3),(75812,115,3),(36902,121,3),(33074,124,3),(2450,127,3),(9800,129,3),(39200,131,3),(51458,134,3),(41042,1,4),(66194,4,4),(37505,12,4),(37898,15,4),(6530,18,4),(26120,20,4),(104480,22,4),(24707,24,4),(98828,26,4),(2099,28,4),(8396,30,4),(33584,32,4),(36995,0,5),(33818,3,5),(8402,6,5),(33608,8,5),(6722,11,5),(26888,13,5),(107552,15,5),(49418,18,5),(4262,22,5),(17048,24,5),(68192,26,5),(38945,32,5),(37922,35,5),(41234,38,5),(67730,41,5),(9377,47,5),(37508,49,5),(2339,51,5),(9356,53,5),(37424,55,5),(37250,58,5),(35858,61,5),(24722,64,5),(98888,66,5),(9347,69,5),(37388,71,5),(36962,74,5),(33554,77,5),(6290,80,5),(25160,82,5),(100640,84,5),(17042,86,5),(68168,88,5),(37409,94,5),(37130,97,5),(34898,100,5),(67634,103,5),(3233,109,5),(12932,111,5),(51728,113,5),(41222,117,5),(2123,120,5),(8492,122,5),(33968,124,5),(9602,127,5),(38408,129,5),(45122,132,5),(98834,135,5)]

def Γ9 (r : Nat) : List (Nat × Nat × Nat) :=
  match r with
  | 0 => Ξ0
  | 1 => Ξ1
  | 2 => Ξ2
  | _ => []

end P17Glue

namespace P17Glue

open Finset SimpleGraph OMA.R45

/-! Orbit step (r45-a4): an affine automorphism `x ↦ a x + b` of the Paley block moves `M` to a representative. -/

def fA (k : Nat) : Nat := [1, 2, 4, 8, 9, 13, 15, 16].getD (k / 17) 1
def fI (k : Nat) : Nat := [1, 9, 13, 15, 2, 4, 8, 16].getD (k / 17) 1
def θ2 (k x : Nat) : Nat := (fA k * x + k % 17) % 17
def η1 (k v : Nat) : Nat := if v < 7 then v else 7 + θ2 k (v - 7)
def ο5 (k v : Nat) : Nat := if v < 7 then v else 7 + (fI k * (v - 7 + 17 - k % 17)) % 17

def θ7 : Bool :=
  (List.range 136).all (fun k =>
    (List.range 24).all (fun v =>
      decide (η1 k v < 24) && decide (ο5 k v < 24) && (ο5 k (η1 k v) == v) && (η1 k (ο5 k v) == v)) &&
    (List.range 17).all (fun x => decide (θ2 k x < 17) &&
      (List.range 17).all (fun y => ξ (θ2 k x) (θ2 k y) == ξ x y)))

def θ3 : θ7 = true := by decide +kernel

theorem ρ9 (k : Nat) (hk : k < 136) (v : Nat) (hv : v < 24) :
    η1 k v < 24 ∧ ο5 k v < 24 ∧ ο5 k (η1 k v) = v ∧ η1 k (ο5 k v) = v := by
  have h := θ3
  simp only [θ7, List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := (h k hk).1 v hv
  exact ⟨h1, h2, h3, h4⟩

theorem Ξ4 (k : Nat) (hk : k < 136) (x : Nat) (hx : x < 17) :
    θ2 k x < 17 ∧ ∀ y, y < 17 → ξ (θ2 k x) (θ2 k y) = ξ x y := by
  have h := θ3
  simp only [θ7, List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at h
  exact (h k hk).2 x hx

def η9 (k : Nat) (hk : k < 136) : Equiv.Perm (Fin 24) where
  toFun v := ⟨η1 k v.val, (ρ9 k hk v.val v.isLt).1⟩
  invFun v := ⟨ο5 k v.val, (ρ9 k hk v.val v.isLt).2.1⟩
  left_inv v := Fin.ext (ρ9 k hk v.val v.isLt).2.2.1
  right_inv v := Fin.ext (ρ9 k hk v.val v.isLt).2.2.2

theorem ρ (k : Nat) (hk : k < 136) (v : Fin 24) : (η9 k hk v).val = η1 k v.val := rfl

theorem κ2 (k v : Nat) (hv : v < 7) : η1 k v = v := by simp [η1, hv]
theorem β3 (k v : Nat) (hv : 7 ≤ v) : η1 k v = 7 + θ2 k (v - 7) := by
  simp [η1, show ¬ v < 7 by omega]

theorem κ3 {G : SimpleGraph (Fin 24)} {M : Finset (Fin 24)} (H : Hyp G M)
    (k : Nat) (hk : k < 136) :
    Hyp (G.comap (η9 k hk)) (M.map (η9 k hk).symm.toEmbedding) := by
  apply ξ3 H (η9 k hk)
  · exact Fin.ext (by rw [ρ]; rfl)
  · intro v
    rw [ρ]
    by_cases hv : v.val < 7
    · rw [κ2 k _ hv]
    · rw [β3 k _ (by omega)]; omega
  · intro v
    rw [ρ]
    by_cases hv : v.val < 7
    · rw [κ2 k _ hv]
    · rw [β3 k _ (by omega)]; omega
  · intro v
    rw [ρ]
    by_cases hv : v.val < 7
    · rw [κ2 k _ hv]
    · rw [β3 k _ (by omega)]; omega
  · intro v w hv hw
    rw [ρ, ρ, β3 k _ hv, β3 k _ hw]
    simp only [Nat.add_sub_cancel_left]
    exact (Ξ4 k hk (v.val - 7) (by omega)).2 (w.val - 7) (by omega)

/-! The mask of `M`. -/

noncomputable def θ (M : Finset (Fin 24)) : Nat := ∑ i ∈ M.image (fun v => v.val - 7), 2 ^ i

theorem Ψ (M : Finset (Fin 24)) (i : Nat) :
    (θ M).testBit i = true ↔ i ∈ M.image (fun v => v.val - 7) := by
  rw [← Nat.mem_bitIndices, ← List.mem_toFinset, θ, Finset.toFinset_bitIndices_sum_two_pow]

theorem ε {M : Finset (Fin 24)} (hM : ∀ v ∈ M, 7 ≤ v.val) (v : Fin 24) (hv : 7 ≤ v.val) :
    v ∈ M ↔ (θ M).testBit (v.val - 7) = true := by
  rw [Ψ]
  constructor
  · intro h; exact Finset.mem_image.mpr ⟨v, h, rfl⟩
  · intro h
    obtain ⟨w, hw, hwv⟩ := Finset.mem_image.mp h
    have := hM w hw
    have : w = v := Fin.ext (by omega)
    exact this ▸ hw

theorem α8 {M : Finset (Fin 24)} (i : Nat) (h : (θ M).testBit i = true) : i < 17 := by
  rw [Ψ] at h
  obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp h
  have := w.isLt
  omega

/-! The decided case split over all masks. -/


def ο6 (m : Nat) : Bool :=
  match (Γ9 (m % 3)).find? (fun e => e.1 == m) with
  | some e => decide (e.2.1 < 136) && decide (e.2.2 < 6) &&
      (List.range 17).all (fun x => m.testBit (θ2 e.2.1 x) == (ξ7.getD e.2.2 0).testBit x)
  | none => false

def τ7 (a0 a1 a2 a3 a4 : Nat) : Nat := 2 ^ a0 + 2 ^ a1 + 2 ^ a2 + 2 ^ a3 + 2 ^ a4

/-- `x` closes a Paley triangle with two elements of `l`. -/
def η6 (l : List Nat) (x : Nat) : Bool := l.any (fun y => l.any (fun z => ξ y z && ξ y x && ξ z x))

theorem ο7 {l : List Nat} {x : Nat} (h : η6 l x = true) :
    ∃ y ∈ l, ∃ z ∈ l, ξ y z = true ∧ ξ y x = true ∧ ξ z x = true := by
  obtain ⟨y, hy, h1⟩ := List.any_eq_true.mp h
  obtain ⟨z, hz, h2⟩ := List.any_eq_true.mp h1
  simp only [Bool.and_eq_true] at h2
  exact ⟨y, hy, z, hz, h2.1.1, h2.1.2, h2.2⟩

/-! The split (r45-a2): two properties of `M`, read off the block positions of its elements. -/

/-- Some element of `l` has three neighbours in `l` (counted with multiplicity; `l` has no repeats). -/
def ψ6 (l : List Nat) : Bool := l.any (fun x => decide (3 ≤ (l.filter (ξ x)).length))

/-- Some element of `l` has no neighbour in `l`. -/
def ψ2 (l : List Nat) : Bool := l.any (fun x => l.all (fun y => !(ξ x y)))

theorem τ0 {G : SimpleGraph (Fin 24)} {M : Finset (Fin 24)} (H : Hyp G M) (l : List Nat)
    (hbits : ∀ x ∈ l, (θ M).testBit x = true) (hnd : l.Nodup) (h : ψ6 l = true) :
    (∃ x ∈ M, ∃ y ∈ M, ∃ z ∈ M, ∃ w ∈ M, y ≠ z ∧ y ≠ w ∧ z ≠ w ∧ G.Adj x y ∧ G.Adj x z ∧ G.Adj x w) := by
  obtain ⟨x, hx, h1⟩ := List.any_eq_true.mp h
  have h3 : 3 ≤ (l.filter (ξ x)).length := of_decide_eq_true h1
  have hcard : 2 < (l.filter (ξ x)).toFinset.card := by
    rw [List.toFinset_card_of_nodup (hnd.filter _)]; omega
  obtain ⟨y, hy, z, hz, w, hw, hyz, hyw, hzw⟩ := Finset.two_lt_card.mp hcard
  simp only [List.mem_toFinset, List.mem_filter] at hy hz hw
  obtain ⟨hy, pxy⟩ := hy
  obtain ⟨hz, pxz⟩ := hz
  obtain ⟨hw, pxw⟩ := hw
  have lx : x < 17 := α8 x (hbits x hx)
  have ly : y < 17 := α8 y (hbits y hy)
  have lz : z < 17 := α8 z (hbits z hz)
  have lw : w < 17 := α8 w (hbits w hw)
  let X : Fin 24 := ⟨7 + x, by omega⟩
  let Y : Fin 24 := ⟨7 + y, by omega⟩
  let Z : Fin 24 := ⟨7 + z, by omega⟩
  let W : Fin 24 := ⟨7 + w, by omega⟩
  have mX : X ∈ M := (ε H.hM X (by simp [X])).mpr (by simpa [X] using hbits x hx)
  have mY : Y ∈ M := (ε H.hM Y (by simp [Y])).mpr (by simpa [Y] using hbits y hy)
  have mZ : Z ∈ M := (ε H.hM Z (by simp [Z])).mpr (by simpa [Z] using hbits z hz)
  have mW : W ∈ M := (ε H.hM W (by simp [W])).mpr (by simpa [W] using hbits w hw)
  refine ⟨X, mX, Y, mY, Z, mZ, W, mW, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e; have := congrArg Fin.val e; simp [Y, Z] at this; omega
  · intro e; have := congrArg Fin.val e; simp [Y, W] at this; omega
  · intro e; have := congrArg Fin.val e; simp [Z, W] at this; omega
  · exact (H.hb X Y (by simp [X]) (by simp [Y])).mpr (by simpa [X, Y] using pxy)
  · exact (H.hb X Z (by simp [X]) (by simp [Z])).mpr (by simpa [X, Z] using pxz)
  · exact (H.hb X W (by simp [X]) (by simp [W])).mpr (by simpa [X, W] using pxw)

theorem ρ4 {G : SimpleGraph (Fin 24)} {M : Finset (Fin 24)} (H : Hyp G M) (l : List Nat)
    (hbits : ∀ x ∈ l, (θ M).testBit x = true)
    (hconv : ∀ i, (θ M).testBit i = true → i ∈ l) (h : (∃ x ∈ M, ∀ y ∈ M, ¬ G.Adj x y)) :
    ψ2 l = true := by
  obtain ⟨x, hx, hall⟩ := h
  have hx7 := H.hM x hx
  have xl : x.val - 7 ∈ l := hconv _ ((ε H.hM x hx7).mp hx)
  refine List.any_eq_true.mpr ⟨x.val - 7, xl, List.all_eq_true.mpr (fun y hyl => ?_)⟩
  have ly : y < 17 := α8 y (hbits y hyl)
  let Y : Fin 24 := ⟨7 + y, by omega⟩
  have hY7 : 7 ≤ Y.val := by simp [Y]
  have mY : Y ∈ M := (ε H.hM Y hY7).mpr (by simpa [Y] using hbits y hyl)
  have hna := hall Y mY
  cases hp : ξ (x.val - 7) y
  · rfl
  · exact absurd ((H.hb x Y hx7 hY7).mpr (by simpa [Y] using hp)) hna

def ο8 (l : List Nat) (m : Nat) : Bool := ψ6 l || !(ψ2 l) || ο6 m

/-- Increasing 5-tuples with smallest element `a0`, pruned at the first Paley triangle. -/
def ψ (a0 : Nat) : Bool :=
  (List.range' (a0 + 1) (16 - a0)).all fun a1 =>
  (List.range' (a1 + 1) (16 - a1)).all fun a2 => η6 [a0, a1] a2 ||
  (List.range' (a2 + 1) (16 - a2)).all fun a3 => η6 [a0, a1, a2] a3 ||
  (List.range' (a3 + 1) (16 - a3)).all fun a4 => η6 [a0, a1, a2, a3] a4 ||
    ο8 [a0, a1, a2, a3, a4] (τ7 a0 a1 a2 a3 a4)

def Δ0 : ψ 0 = true := by decide +kernel
def Δ1 : ψ 1 = true := by decide +kernel
def Δ2 : ψ 2 = true := by decide +kernel
def Δ3 : ψ 3 = true := by decide +kernel
def Δ4 : ψ 4 = true := by decide +kernel
def Δ5 : ψ 5 = true := by decide +kernel
def Δ6 : ψ 6 = true := by decide +kernel
def Δ7 : ψ 7 = true := by decide +kernel
def Δ8 : ψ 8 = true := by decide +kernel
def Δ9 : ψ 9 = true := by decide +kernel
def Θ0 : ψ 10 = true := by decide +kernel
def Θ1 : ψ 11 = true := by decide +kernel
def Θ2 : ψ 12 = true := by decide +kernel
def Θ3 : ψ 13 = true := by decide +kernel
def Θ4 : ψ 14 = true := by decide +kernel
def Θ5 : ψ 15 = true := by decide +kernel
def Θ6 : ψ 16 = true := by decide +kernel

theorem ψ3 (a0 : Nat) (h : a0 < 17) : ψ a0 = true := by
  interval_cases a0
  exacts [Δ0, Δ1, Δ2, Δ3, Δ4, Δ5, Δ6, Δ7, Δ8, Δ9, Θ0, Θ1, Θ2, Θ3, Θ4, Θ5, Θ6]

theorem τ1 (P : Nat → Prop)
    (hP : ∀ x y z, P x → P y → P z → ξ x y = true → ξ x z = true → ξ y z = true → False)
    (a0 a1 a2 a3 a4 : Nat) (h1 : a0 < a1) (h2 : a1 < a2) (h3 : a2 < a3)
    (h4 : a3 < a4) (h5 : a4 < 17)
    (p0 : P a0) (p1 : P a1) (p2 : P a2) (p3 : P a3) (p4 : P a4) :
    ο8 [a0, a1, a2, a3, a4] (τ7 a0 a1 a2 a3 a4) = true := by
  have tri : ∀ (l : List Nat) (x : Nat), (∀ y ∈ l, P y) → P x → η6 l x = true → False := by
    intro l x hl hx ht
    obtain ⟨y, hy, z, hz, hyz, hyx, hzx⟩ := ο7 ht
    exact hP y z x (hl y hy) (hl z hz) hx hyz hyx hzx
  have h := ψ3 a0 (by omega)
  simp only [ψ, List.all_eq_true, List.mem_range'_1, Bool.or_eq_true] at h
  have g1 := h a1 ⟨by omega, by omega⟩
  rcases g1 a2 ⟨by omega, by omega⟩ with t | g2
  · exact (tri _ _ (by simp [p0, p1]) p2 t).elim
  rcases g2 a3 ⟨by omega, by omega⟩ with t | g3
  · exact (tri _ _ (by simp [p0, p1, p2]) p3 t).elim
  rcases g3 a4 ⟨by omega, by omega⟩ with t | g4
  · exact (tri _ _ (by simp [p0, p1, p2, p3]) p4 t).elim
  exact g4

theorem τ2 {M : Finset (Fin 24)} (hM : ∀ v ∈ M, 7 ≤ v.val) (hc : M.card = 5) :
    ∃ a0 a1 a2 a3 a4 : Nat, a0 < a1 ∧ a1 < a2 ∧ a2 < a3 ∧ a3 < a4 ∧
      a4 < 17 ∧ θ M = τ7 a0 a1 a2 a3 a4 ∧
      (∀ x ∈ [a0, a1, a2, a3, a4], (θ M).testBit x = true) ∧
      (∀ i, (θ M).testBit i = true → i ∈ [a0, a1, a2, a3, a4]) := by
  set N := M.image (fun v : Fin 24 => v.val - 7) with hNdef
  have hN : N.card = 5 := by
    rw [hNdef, Finset.card_image_of_injOn, hc]
    intro v hv w hw hvw
    have := hM v hv; have := hM w hw
    exact Fin.ext (by simp only at hvw; omega)
  have hlt : ∀ i ∈ N, i < 17 := by
    intro i hi
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hi
    have := w.isLt; omega
  have hlen : (N.sort).length = 5 := by rw [Finset.length_sort, hN]
  have hpw := (Finset.sortedLT_sort N).pairwise
  have ht : (N.sort).toFinset = N := by rw [Finset.sort_toFinset]
  have hmask : θ M = ((N.sort).map (fun i => 2 ^ i)).sum := by
    rw [← List.sum_toFinset _ hpw.nodup, ht]
    rfl
  have hmem : ∀ i ∈ N.sort, i < 17 := fun i hi => hlt i ((Finset.mem_sort _).mp hi)
  have hbit : ∀ i ∈ N.sort, (θ M).testBit i = true :=
    fun i hi => (Ψ M i).mpr ((Finset.mem_sort _).mp hi)
  have hconv : ∀ i, (θ M).testBit i = true → i ∈ N.sort :=
    fun i h => (Finset.mem_sort _).mpr ((Ψ M i).mp h)
  generalize N.sort = l at hlen hpw hmask hmem hbit hconv
  rcases l with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, l⟩⟩⟩⟩⟩⟩ <;>
    simp only [List.length_cons, List.length_nil] at hlen <;> try omega
  refine ⟨a0, a1, a2, a3, a4, ?_, ?_, ?_, ?_, hmem a4 (by simp), ?_, hbit, hconv⟩
  · exact List.rel_of_pairwise_cons hpw (by simp)
  · exact List.rel_of_pairwise_cons hpw.of_cons (by simp)
  · exact List.rel_of_pairwise_cons hpw.of_cons.of_cons (by simp)
  · exact List.rel_of_pairwise_cons hpw.of_cons.of_cons.of_cons (by simp)
  · rw [hmask]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, τ7]
    ring

/-- Some affine automorphism maps `M` to a representative of this side. -/
theorem τ3 {G : SimpleGraph (Fin 24)} {M : Finset (Fin 24)} (H : Hyp G M)
    (hsplit : ¬ (∃ x ∈ M, ∃ y ∈ M, ∃ z ∈ M, ∃ w ∈ M, y ≠ z ∧ y ≠ w ∧ z ≠ w ∧ G.Adj x y ∧ G.Adj x z ∧ G.Adj x w) ∧ (∃ x ∈ M, ∀ y ∈ M, ¬ G.Adj x y)) :
    ∃ k, ∃ hk : k < 136, ∃ j, j < 6 ∧
      ∀ x, x < 17 → (θ M).testBit (θ2 k x) = (ξ7.getD j 0).testBit x := by
  obtain ⟨a0, a1, a2, a3, a4, h1, h2, h3, h4, h5, hm, hbits, hconv⟩ := τ2 H.hM H.hc
  have hP : ∀ x y z, (θ M).testBit x = true → (θ M).testBit y = true →
      (θ M).testBit z = true → ξ x y = true → ξ x z = true → ξ y z = true → False := by
    intro x y z hx hy hz pxy pxz pyz
    have lx := α8 x hx; have ly := α8 y hy; have lz := α8 z hz
    let X : Fin 24 := ⟨7 + x, by omega⟩
    let Y : Fin 24 := ⟨7 + y, by omega⟩
    let Z : Fin 24 := ⟨7 + z, by omega⟩
    have mX : X ∈ M := (ε H.hM X (by simp [X])).mpr (by simpa [X] using hx)
    have mY : Y ∈ M := (ε H.hM Y (by simp [Y])).mpr (by simpa [Y] using hy)
    have mZ : Z ∈ M := (ε H.hM Z (by simp [Z])).mpr (by simpa [Z] using hz)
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
  have ho := τ1 (fun x => (θ M).testBit x = true) hP a0 a1 a2 a3 a4
    h1 h2 h3 h4 h5 (hbits a0 (by simp)) (hbits a1 (by simp)) (hbits a2 (by simp))
    (hbits a3 (by simp)) (hbits a4 (by simp))
  have hnd : [a0, a1, a2, a3, a4].Nodup := by
    refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_,
      List.nodup_cons.mpr ⟨?_, List.nodup_singleton _⟩⟩⟩⟩ <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] <;> omega
  have e1 : ψ6 [a0, a1, a2, a3, a4] = false := by
    cases h : ψ6 [a0, a1, a2, a3, a4]
    · rfl
    · exact absurd (τ0 H _ hbits hnd h) hsplit.1
  have e2 : ψ2 [a0, a1, a2, a3, a4] = true := ρ4 H _ hbits hconv hsplit.2
  have hside : ο6 (τ7 a0 a1 a2 a3 a4) = true := by simpa [ο8, e1, e2] using ho
  rw [← hm] at hside
  unfold ο6 at hside
  split at hside
  · rename_i e _
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, beq_iff_eq] at hside
    exact ⟨e.2.1, hside.1.1, e.2.2, hside.1.2, hside.2⟩
  · cases hside

/-- After the orbit step `M` is exactly the representative `r`. -/
theorem τ4 {G : SimpleGraph (Fin 24)} {M : Finset (Fin 24)} (H : Hyp G M)
    (hsplit : ¬ (∃ x ∈ M, ∃ y ∈ M, ∃ z ∈ M, ∃ w ∈ M, y ≠ z ∧ y ≠ w ∧ z ≠ w ∧ G.Adj x y ∧ G.Adj x z ∧ G.Adj x w) ∧ (∃ x ∈ M, ∀ y ∈ M, ¬ G.Adj x y)) :
    ∃ j, j < 6 ∧ ∃ G' M', Hyp G' M' ∧
      ∀ v : Fin 24, v ∈ M' ↔ 7 ≤ v.val ∧ (ξ7.getD j 0).testBit (v.val - 7) = true := by
  obtain ⟨k, hk, j, hj, hfix⟩ := τ3 H hsplit
  refine ⟨j, hj, _, _, κ3 H k hk, ?_⟩
  intro v
  rw [Finset.mem_map_equiv, Equiv.symm_symm]
  by_cases hv : 7 ≤ v.val
  · have h7 : 7 ≤ (η9 k hk v).val := by rw [ρ, β3 k _ hv]; omega
    rw [ε H.hM _ h7, ρ, β3 k _ hv, Nat.add_sub_cancel_left,
      hfix (v.val - 7) (by omega)]
    simp [hv]
  · have hlo : η9 k hk v = v := Fin.ext (by rw [ρ, κ2 k _ (by omega)])
    rw [hlo]
    constructor
    · intro h; exact absurd (H.hM _ h) hv
    · intro h; exact absurd h.1 hv


end P17Glue

namespace P17Glue

open Finset SimpleGraph OMA.R45

theorem ε5 (m : Nat)
    (htm : ∀ v, v < 24 → (Tm m).testBit v = true → v < 5 ∨ (7 ≤ v ∧ m.testBit (v - 7) = true))
    (hrm : ∀ v, v < 24 → (Rm m).testBit v = true → 5 ≤ v ∧ ¬ (7 ≤ v ∧ m.testBit (v - 7) = true))
    {G : SimpleGraph (Fin 24)} {M : Finset (Fin 24)} (H : Hyp G M)
    (hrep : ∀ v : Fin 24, v ∈ M ↔ 7 ≤ v.val ∧ m.testBit (v.val - 7) = true)
    (hs : ν G 1 2 ∧ ν G 2 3 ∧ ν G 3 4 ∧ ν G 5 6)
    (d3 d4r d4k d5 : List Nat) (hd : α4 m d3 d4r d4k d5 = true) {steps fuel fm : Nat}
    {chunks : List Nat}
    (cert : τ 12 12 4095 255 steps fuel (Θ fm d3 d4r d4k d5) (Φ d3 d4r d4k d5)
      chunks = true) : False := by
  have memT : ∀ v : Fin 24, (Tm m).testBit v.val = true → v.val < 5 ∨ v ∈ M := by
    intro v hv
    rcases htm v.val v.isLt hv with h | h
    · exact Or.inl h
    · exact Or.inr ((hrep v).mpr h)
  apply Ξ3 m d3 d4r d4k d5 G H.hK H.hI H.h0 (τ5 H.hb) _ _ hs hd cert
  · intro S hS
    apply H.tri S
    intro v hv
    exact memT v (hS v hv)
  · intro S hS
    apply H.ind S
    intro v hv
    obtain ⟨h3, hn⟩ := hrm v.val v.isLt (hS v hv)
    exact ⟨h3, fun hm => hn ((hrep v).mp hm)⟩


-- params: depth 12 tokBits 12 tokMask 4095 perChunkM1 255 steps 349 chainFuel 113 nfixed 1179
def ξ6 : Nat := 0x18000008080b0000000000000000000000000000000000000000000000000000000000004556000000000000000000000000000000000000000000000000000000000000088c00000000000000000000000000000000000000000000000000000000000000880003fffffffffffffffffffffffffffff7fffff
def ε9 : List Nat := [0x7,0xb,0x13,0xd,0x15,0x19,0x182,0x882,0x184,0x884,0x20104,0x188,0x888,0x20108,0x20110]
def δ1 : List Nat := [0x100460,0x200460,0x41060,0x82060,0x240060,0x480060,0x9220,0x81220,0x801220,0x108220,0x208220,0x90220,0x210220,0x810220,0x12420,0x102420,0x108420,0x208420,0x210420,0x410420,0x49020,0x409020,0x841020,0x481020,0x92020,0x812020,0x842020,0x902020,0x248020,0x490020,0x9240,0x81240,0x801240,0x108240,0x208240,0x90240,0x210240,0x810240,0x12440,0x102440,0x108440,0x208440,0x408440,0x210440,0x410440,0x49040,0x409040,0x841040,0x481040,0x92040,0x812040,0x902040,0x248040,0x490040]
def δ2 : List Nat := [0x63,0x65,0x69,0x71,0x2a2,0x80a2,0x100a2,0x1000a2,0x8000a2,0x622,0x2222,0x20222,0x40222,0x1422,0x3022,0x11022,0x201022,0x220022,0x642,0x2242,0x20242,0x88042,0x400282,0x18082,0x808082,0x500082,0xc00082,0x22202,0x44402,0x406002,0x2a002,0x222002,0x54002,0x444002,0xa8002,0x70002,0xe0002,0x2a0002,0x1c0002,0x80a4,0x100a4,0x8000a4,0x324,0x10124,0x200124,0x800124,0x1424,0x11024,0x201024,0xa024,0x88024,0x30024,0x50024,0x220024,0xc0024,0x344,0x10144,0x800144,0xa44,0x2244,0x20244,0x400244,0x1444,0x800444,0x3044,0x11044,0x18044,0x808044,0x30044,0x50044,0x220044,0x500044,0xa00044,0xc00044,0x400284,0x18084,0x808084,0x110084,0x500084,0xc00084,0x704,0x1504,0x800504,0x11104,0x201104,0xa00104,0x44404,0x3804,0xa804,0x15004,0x111004,0x406004,0x222004,0x444004,0xc04004,0x38004,0x70004,0x2a0004,0x328,0x10128,0x200128,0x800128,0x628,0x2228,0x20228,0x400228,0x1428,0x201028,0xa028,0x88028,0x808028,0x30028,0x50028,0x220028,0xc0028,0x500028,0xc00028,0x348,0x10148,0x800148,0x648,0xa48,0x2248,0x20248,0x40248,0x400248,0x1448,0x201048,0xa048,0x88048,0x808048,0x30048,0x50048,0x220048,0xc0048,0xa00048,0xc00048,0x708,0x1508,0x800508,0x11108,0x201108,0xa00108,0xe08,0x40608,0x2a08,0x22208,0x402208,0x60208,0x1c08,0x5408,0x44408,0xc0408,0x3808,0x101808,0xa808,0x88808,0x7008,0x203008,0xe008,0x406008,0x2a008,0x222008,0x444008,0xc04008,0x38008,0xa8008,0x70008,0xe0008,0x2a0008,0x1c0008,0x540008,0x270,0x630,0x20230,0x40230,0x400230,0x1430,0x800430,0x11030,0x201030,0x18030,0x30030,0x220030,0xa00030,0x650,0xa50,0x20250,0x400250,0x1450,0x800450,0x8850,0x100850,0x11050,0x201050,0x808050,0x30050,0x220050,0x500050,0xa00050,0xc00050,0x710,0x1510,0x800510,0x11110,0x201110,0xe10,0x2a10,0x22210,0x60210,0x1c10,0x80c10,0x5410,0x44410,0x804410,0x880410,0x3810,0x101810,0x88810,0x180810,0x15010,0x111010,0x406010,0x2a010,0x222010,0x602010,0x1c010,0x80c010,0x444010,0x38010,0xa8010,0x888010,0x70010,0xe0010,0x2a0010,0x540010,0xa80010,0xe00010,0x660,0x2260,0x400260,0x1460,0x3060,0x11060,0x18060,0x88060,0xc0060,0xa00060,0x4002a0,0x88a0,0x180a0,0x1100a0,0x720,0x1520,0x11120,0x201120,0xa00120,0xe20,0x40620,0x2a20,0x22220,0x402220,0x60220,0x440220,0x1c20,0x5420,0x44420,0x804420,0xc0420,0x880420,0x3820,0x101820,0xa820,0x88820,0x203020,0x15020,0x111020,0x301020,0xe020,0x222020,0x602020,0x1c020,0x80c020,0x38020,0xa8020,0x888020,0x150020,0x1c0020,0xa80020,0x700020,0xe00020,0x180c0,0x740,0x1540,0x11140,0xe40,0x40640,0x22240,0x402240,0x440240,0x1c40,0x5440,0xc0440,0x880440,0x3840,0x101840,0xa840,0x88840,0x7040,0x203040,0x15040,0x111040,0x301040,0xe040,0x602040,0x1c040,0x54040,0x38040,0xa8040,0x888040,0x70040,0x150040,0x2a0040,0x1c0040,0x380040,0xa80040,0x700040,0xe00040]
def η0 : List Nat := [0x9e,0x11e,0x21e,0x81e,0x2001e,0x20001e,0x90e,0x820e,0x1020e,0x80020e,0x156,0x916,0x8116,0x100116,0x1216,0x10216,0x2426,0x946,0x40906,0x400906,0x9206,0x810206,0x12406,0x408406,0x410406,0x420406,0x15a,0x211a,0x81002a,0x4210a,0x8210a,0x40810a,0x48010a,0x80120a,0x21020a,0x40840a,0x801052,0x82112,0x102112,0x108212,0x90212,0x210212,0x810212,0x420412,0x4922,0x40922,0x400922,0x420822,0x4942,0x40942,0x400942,0x42142,0x82142,0x420442,0x820842,0x821042,0xbc,0xdc,0x209c,0x2009c,0x4009c,0x20009c,0x1021c,0x20021c,0x80021c,0x82001c,0x200ac,0x2082c,0x42002c,0x82002c,0x200cc,0x400cc,0x41004c,0x248c,0x2048c,0x20048c,0x2108c,0x4108c,0x8108c,0x4208c,0x24008c,0x920c,0x80120c,0x21020c,0x81020c,0x90020c,0x40840c,0x21040c,0x21080c,0x82080c,0x82100c,0x200b4,0x200d4,0x20494,0x200494,0x21094,0x42094,0x240094,0x108114,0x408114,0x801214,0x208214,0x210214,0x810214,0x900214,0x208414,0x210414,0x204a4,0x210a4,0x420a4,0x4924,0x40924,0x400924,0x24824,0x420824,0x820824,0x204c4,0x210c4,0x820c4,0x240c4,0x4944,0x40944,0x400944,0x82144,0x48144,0x108144,0x408144,0x820844,0x4b8,0x10b8,0x200b8,0x400b8,0x800b8,0x2000b8,0x40138,0x400138,0x408038,0x820038,0x4d8,0x10d8,0x200d8,0x400d8,0x410058,0x2498,0x20498,0x200498,0x21098,0x41098,0x81098,0x42098,0x82098,0x24098,0x240098,0x82118,0x208218,0x210218,0x408418,0x92018,0x812018,0x920018,0x204a8,0x2004a8,0x210a8,0x410a8,0x810a8,0x420a8,0x820a8,0x240a8,0x840a8,0x2040a8,0x2400a8,0x40928,0x42128,0x82128,0x102128,0x48128,0x108128,0x408128,0x480128,0x210828,0x420828,0x820828,0x204c8,0x2004c8,0x210c8,0x810c8,0x420c8,0x820c8,0x240c8,0x840c8,0x2040c8,0x2400c8,0x4948,0x40948,0x42148,0x82148,0x102148,0x84148,0x48148,0x108148,0x408148,0x420848,0x820848,0x24b0,0x204b0,0x2004b0,0x210b0,0x410b0,0x810b0,0x420b0,0x820b0,0x240b0,0x840b0,0x2040b0,0x4930,0x40930,0x400930,0x42130,0x82130,0x102130,0x84130,0x104130,0x48130,0x108130,0x480130,0x204d0,0x2004d0,0x210d0,0x820d0,0x240d0,0x840d0,0x2040d0,0x2400d0,0x42150,0x82150,0x102150,0x104150,0x48150,0x480150,0x210e0,0x240e0,0x840e0,0x4960,0x40960,0x400960,0x104160,0x24860,0x420860,0x124060]
def ν4 : List Nat := [
0x2240e521700000e00502902500c06405e02720c20d0dc20c00005305200f21821721800006805305c00c06106001508507e05407822f08c08808d06d06a0080a80a91fc1e61f91f50cc25d0ef0e709b09c2611e600000e00a01501400f0540510131ef1f50c01f500007102107506e04704a0460202170df0e121a21300000e00a01501400f0540510132132170d821700007102107506e04708408004a05a05904d08307d03c0c60c82042060c722000002b01a05401305601f06405e02705102001402302201b02902500c00f00e00a0190170081e51fa08e0d80d90dc0b121922020d1ef32108e00000c00501a01800e05504f01720c21432408e00007102107506e04708408004a08307d03c06606303f04d0c60c82041dc0c70e51dd1dd00006e04707507204b0290b60c80ce1da0b600000722f0a90a900000122f0a80a80000a70a30a60a50a20a408e09009422f22f00008a08b0a70a700008908b0a60a600008808b0a40a400008908a0a50a500008808a0a30a30000880890a20a2,
0x2d01602e03301204103902f03d03801106603700603e03a01805e05b0040a63260e82a61820b01b71b83182901a013d28d2900000a600603002d00428b1931a02fb18200005605001e03603502c02b02303402d0161821db3290d209e11331c1cc19c1c93021c900004f01705805503405b0a70a60a532432711318226c18200002c08c08908d05605000306305d01e0a602204a0480420101db0e80d209e1131112941181192a532900004104003603502c05605001e02d0a70a60a506103306706504c0480420102272240d209e11331c29b26a16c1891902ea18200002e0b01ab29b00003000403202d00b00e00c00529a29b13829a00000302506405d0260a611111229531c00006005c00c03202d00b11313b29b11300003502c04104003603f03801d1ab1cc1cf31c1ab0000a80a70a30a60a50a20a409109523009100002001402208207c0311821532e42e40000650610330480420101ac1c731332800004602004a08207c0311831542e418300004104003603502c06606303f227,
0x5e00404103902f03e03a01806605b0370a51c71d13132c80ea1a92af2b016509827a17b13d27f27f0000a508c08a08d03000403202d00b00e2750e92cf2d116527500002d0a70a60a506706504c19326a1d13282f100002e03502206506103302f01203f03801d06405d0260a50410400360af1932f31881891792f528218e19300004804201003d03805404f01105a05904d2ea2f12f31912f300006502f03606405d0260a516c16216a28219300008c08b08d06003202d00b0ea1a92fd1a000002d0a70a60a502e03301204103902f03d0380111821a226a0af09509616217917b2f118200007306d03108c08908d00606002d0a502e03301204103902f03d0380113262900e81820b01b71b83181931a01a92af2750af09617917b2f118200008c08a08d00400b0a700e0e92af2b01652af00002e06103306706504c0480430110a70af1891902c82c800003603502c07306d0312241db32632900002e03301204103902f03d0380110b01b71b81a23181a200007306d03108c08908d034,
0x2603603502c06305d01e0a602204a04804201026c1661902d32040b90c709e1ee2051111122900c02951cc2941181192a52a500006103306706504c04804201008c08b08d06005e05b00400b0a700e1c71d13132c80ea1a92d02b01652c800003503302203f03805604f07106a01d0760740592f31882f52f62f719218800000e00502902500c06405e0271e41e50c31ed00007106e01e00d03f03c02107406b0392010c60b70c51ee20100008007f02308607905c0190170081ed2011de1e732120100007a00d08307d03c07406b05405101307206c02702301b02c02401c05605001e03a03900600302507306d03108c08908d03402d01602e06106706504c03502203302f01203f03801d06405d0260a50410400360b90c71ed1ee1e90b62200c00c41fd1e109b29a3290d209e20f1131111121821c92f13260e82a62750af0951a01c71d12c827f2f31881792f528218e1ed00008c08a08d0e927f27f00002d0a628b1a01a000006103306706504c04804201008c08b08d06000b0a700e,
0x6d0310a902f02d0a608c08b08d05b0a72d015f0962310fd2610e725e0fb28b1a00ea2b42b400007506e04704400d07406b03905e00406201606605b03703e03a0180c80b81ee2c82d02d82d917e2c800006006706504c04704200b1661902d32c80002c831d31d00008607a00d08307d03c07406b0390140120090540510132011de0b90c71ee1ea2200c01ea00006301f06405e02702b02303603502c05605001e03a03900608c08908d06704c06504704200b04a04602006000c08607905c0c20c31db2002020d229a20f0e831d16619016c2d31f82a513b13c16e31d00005e00406203e03a01808c08b08d06605b0370a704d04c04104801004904201607506a04307006f01b2d02d82b417e0ea2c71d031331531d1c531d00006008606706504c04704208408004a08304d00303c03700b07d07a00d0a504103902f16616e19027d2d32040b90c709e11d11127c28117b16e00005b0a70a506006706504c04700b08408007a00d08307d03c07406b039059057040003025054051013064,
0x1901700817117c17d2ef2ef00007f01808407b0450490420161a51bd1be3151bd00006301f02702401c02b02303603502c05605001e08906508c08b08d05e06201607b00e03e01803c00b06605b03706000c08607905c04007d07a00d0a606405d0260a700500303a03900603002d0040a51ea0c20c31db1e12002020d229a20f0e82b426a27529b1a22c82681ac0ea2fc3041a51a41bc2fe2d117f2f326c2c713b13c1572932ca13717727917700003203c03700b0a700e00c00503002d0040a504d04503e03a01804904201627b2c213827917f17e2ec17f00005c00c0610600151741852f32f300003000403200b03402d01601a01800e2cf2d12d617d2d100008c08a08d03000403202d00b00e0e92cf2d11652c800002e08a08408004a04602007a00d08307d03c07406b03900306006502d0a608c08b08d05e05b00400b0a700e0af0951880e931d2c82041f80b90c709e1ee1112b416616c28b1a00ea2fc2b01a42b400005e0040060a30a50a20a406b06900222f06a0080a8088073,
0x6301f02702401c02b02303404904201604104003603502c08408004a04602005605001e07d00d01901700800302506405d00c08607905c03202d00b0a508107a0260a600e06005e05b0040a71772010c20c31e120020231f32029a2272242041f80d20b93211111122f331b26a29b3281a229513b13c27b2961651661bd2c013b00002e02f03606005c00c0260a70a503202d00b0a602b01a05705302905504f0170af19316216a09513b09626d29b28e1a81c31c431b31b00002e2f30af1882f300002d0a70a60a526a2f32f300005601f0540510130220200142012200c10c01f720100007707606820822022000009d09e09e00006301f06402702b02303404904201604104003603502c08408004a04602005605001e07d00d01901700800302506000c08607905c03202d00b0a508107a0260a605e05b0040a70c20c320020231f32029a22722429b2041f80d20b93211a211111232831c13b13c27b2962f32ef1bd2c02f300006706504c1d132832800000c00500f00a01a01800e,
0x2420fd13100006b00222f06a0080a200608c08808d07806907306d0310a907a0a70a60a503302f01207b07900508707f0700480430110a80a407106c01f0a304c04a0352310fd2612420f90e713625e26f10217218b25425210910200006301e06405d0260a703603502c2fd2c92ca1cc2c900002204a0480420101531542ea2ea00000a00900604103902f05e00406605b0370a703e03a0181b51b82c02c717e2fd0000a708c08b08d03000403202d00b00e2bb0ea2fb2fd1a41a400006405d0260a504104003603b03800812314328212b1472a812b0000a80a70a30a60a50a20a409523023000006103306706504c04804301114312d1482aa14300006b06900202f06d06a0081311232a912300002e0a80a30a60a50a20a405c00302506405d0260a70b03281a21ab23014b14914a2ca1fe00006506103305405101331b2201fe0c031b00006301f06405e02703603502c0c20c320231b00008407b04d04503a08307d03c1f41f30c71f100003e03a07f07b01808307d03c1f11f20c71f2,
0x2ff1592ef1842be2ff00001f05405107a00d08307d03c02001402302207706f07206c02702c02401c05605001e00302503402d01606103306706504c04804301108606000a00900604103902f01b01a0150130100040a72201de0c10c00b90c71f71fd1ff0b60c43291e10d22d109e2c814914a2eb2ea2c91c71d13191ae1a908f1b51b81592ef1842be1de00003c03704704200b0a704d2c22c315915900005601f05405101305805503402302201b18b2200c10c03271fd32700006301f06405e02702401c02c02b02303402d0160c20c31e120031f18b00008c08b08d06301f06405e02702401c02c02b02304704200b08408004a04602007a00d08307d03c00305905704007406b0390540510130ea08f0c20c31e12002d109e2ff2041f80b90c71492051ee1020c02ea08f00008605601f05405101307d07a00d02001402302201b07706f06107206c02702c02401c0032201de0c10c00b91f71fd1ff0b60c41e12d109e2ea14910208f00006d06a0080a90a80a206b06900222f13108f,
0x8d07306d03102f02e0080a90a80a60a40a22c80e725e0fb1a40b01de23a1de00005601f05405101302c02401c07706f06107206c0272f82200c10c01e11ff0c42f800006301f06405e02702c02401c0c20c31e12f800006301f06405e02702401c02b02305601e03402d01603a00602507506e04704400307403906f0120a70a30a60a408303c05405101306b00222f07906a0080a90a80a208707806904e08102608505003502c04104003607603f03801d07306d03102905305200f07d07a00d0a53271de0c20c31e12001db2d12c80d22eb20f09e14a2ff3190c80b81491ee1ec2310c70c00fd14c24213613528328414614715a2ab2f81281812812ab00008408004a04602007a00d08307d03c00307406b03905905704005405101306103306706504c0480430110862041f80b90c71491ee2050c02ea2c91c71d13191021ae31900000a00900603301204103902f03d03801106706504c06008c08b08d03c03704704200b01b01a0150130100040a71b51b71b82fd3181d11a90ea2fe,
0xd08408004a0b80b92040b900006b00222f06d06a0080a90a802f08707807606904e0a30a60a50a20a402e06405d0260a72310fd2612420fb13613511b12b2330b03281ab2ca0fb00006000c08607905c08102607d07a00d0a502c02401c02905604f01d1741752832811321282ac11b00004904201603502c08408004a04602005605001e00d08307d03c0190170740030250a70a30a60a406b00222f06a02f08707806907306d03103903b0380080a90a80a204104003608607905c08107a0260a518b3202272242041f80d20b90c73211ee14914a2310fd2612420fb13625e0f324111b12b1471752831f800008207c0310a30a20a404002e0260a70a60a52a223311b0b01ab26d11b00001f05405101302001402302201b07706f06107206c02708408004a05605001e07d07a00d03a03900605c00302506b06900222f06d06a0080a80a902f0a70a30a60a50a20a42200c10c01f71fd1ff2d10b60c43292040d20b920f09e14b14914a2310fd2611de3271fe12b0fb2331fd00008c088,
0xd22241db32719600000602503603502c03000400e00c07b07900503200b05305200f06008c08b08d04904208404a08307d03c03906605b03703e03a01803402d01608001c08707807101d06d06a0080a908607606904e22f0a70a30a60a50a205404f0110a80a406506103320f09e14a2ff22412b1a22332bf2fb1711722c11c031a1a90ea3202040c71962c717e2c61ca1331362ad24212f1002342551061960000a708207d03208107a0260a508007f02305705302902c02401c05604f01d0a62702892831ca1411322911ca00003402d0163272c82eb1a42ff2ff00006301f06405e02702b02301e03a0060250030a70a300222f03402d01606d06a02e08707807606904e0080a90a80a60a40a207506e04707406b03908303c07908102608507a05007c03102c02401c05305200f05604f01d08207d0320a50291fd0c20c32002d11f82c81db0d220f09e14a0b91492310fb0fd2eb1a42420b013613523a11b3192ab0c81ee0c714c2832842881321812ac2891282ac00004704407d07a,
0x8307d03c05905704005405101301c08707806907106a01d02208607b08107e04b04802a0a706305e01f0a608408004a20f09e14a14b2c82241a22fb2c11c031a0ea1a91a83202040c72050c01341331362802ad15315412f1262cd2cc2981ce14b00008107a0260a505704e02428311b13413400008001c08707806907106a01d02101e00d0a508607b02906405e0270a61331362ad28012f12612829928000004103902f03d03801108c08b08d01301005e05b00406f06b01206706504c06003c03700b3272c81a41b83180ea2fa2fc1ec1d11a90b62fe1592c80000010070080a90a80a50a30a20ad0ae2350b70000080a90a80a60a40a200a00601401200923009723a1b51b619619600006805a08608406708507e05422b22c0e422b00007506e04704400d08708607707406b03908307d03c0e10d022e2120e00c500007106e01e00d03f03c02107406b0390c60b70c51ee0c600006405e07206c02a02701307706f0610c30c40bf1ff0bf00002b02305605001e03603502c2002d1196,
0x5305200f07d07a00d0a502b02901a01901700801500e08c08908d0130a20fd2612420f90e70fa1361352832841812811402a71271250e823f18100003301204103902f00a00900603d08c08b08d06b07203703603502c03e03a01807106c01f0130100040a702302201b1b71b81b53000ea1972bd2bc1cc17e2cb2be18618600007507204b04802a06f06b0120e60e22110e600008307d03c08407b04507506e04704b04802a06f06b0120e02160e10e221122100008608406706504c06001507706f06107106e02108307d03c03202d00b04d04503a02c07206c02714b22c22922b21c2210df0e031e2151db0dd14b00006805306101505101308507e05404b04802a01a01800e08707705605001e0030080a90a80a60a40a206000c08607905c00a0060140120090c521f21821c0d80e40e221422e2ac3270d209e14909719623a1741751b51b614b14b00003603502c2241db32732700003a03900602505c03603502c03000403202d00b05305200f04f01108c08b08d060029049042016,
0x2d00b03f03c02102c0d12230c50e121721231e0de1db22300007406b03905a05904d04003e02b07106e0210d021222a2230df32722300003f02108307d03c08408004a0de0e02260d000004704407d07a02101e00d08408004a0d00d10cf2260d10000070910ab2d11312d100009009409109100000702e03202d00b02c05d01e05e01f06606303f03a0390060ab0b70942300af2d114b14c21714a31e1db0d30da0e520f2d100002b01a05705302905001e05605101f06606303f03a03900621d21e3270d20d90e520f14a00005d02606405e02700a00903a00606606303f02500301a01800e08407b04504c04a03508107e02a08c08a08d06b03402d01608307d03c02e0790080a90a808207c0310a30a60a50a20a403301204103902f06f01b07407003e03d0370100a70d50dc20e20f09e0e514a1492212140e62162250e331f2111dd1d60e91ee1a42eb0c70b014c23a2f91812311b71b818618718a2c414c00006b00222f06d06a0a90a800608801208707807606904e081026085050,
0x302507908207c03103402d02e04d04c04104801004700b04904201601b01a0150c631b2f80b920031f2d109e1d61dc1dd0aa0ac0c01ee09029a2080c70940e81111121142ae2a62750af09524f2d218f2d52d32d71840c700008c08a08d0a70a60a20a406b06900222f06d0080a900601204d04c04104003608107a0260a508708007504307106a01d0a80a304a0e92850962310fd2610f90fa27618f18e28315b15524f24e0fc24f00006605b0370a506103306706507407003e03a01804804303d0380110a80a307306c0300a204d04c0412ee27618919014413d24d24c24810b27600004103903302f01206b03b03800803700a00900607407003e03a01801301000407202202001403603502c07106c01f0a517b1791502f027617614413d27827713f18c28528500003c00b06605b03d0370100610600152d22d92d41852d200008107e02a02701308407b0450e30d72160d700006405d08107a0260860840670d50d622c0d600004b0440260e60d40d400007506e04707406b039032,
0x1ef1d83210d81d91da0ca0c91f421e00000500300a00900607506e04701901700806900206f06b01204b04802a02c05001e05605101f0c60b91f21f11e31e80c83211df1ec0c91db0d20d90a00d200002c02405001e05605101f02001c00700600500309b20a0d20d91d80c60b91e01e30a10a100000c00501a01800f00e00a0190170081d81e41f01ef3211d800002c01c05704e02405605101f0bf20009b1e11e20c120000006106001508507e05405101308708607702b01a05705302902500c05504f01720f20d21d21e14a21c22b0e40d822e2001da1fa1fb1e532420000002c02b02300102e0c631b2f80b92002d10aa0ac09013b09420000008e0c631b14a14a0000570530291da1fb08e08e00006106006f06b03302f01201b01a01506405e02703a03900608407b04506606303f05705302902500c05605101f02c02401c0d40d60d721c21121021b20c0dc20f2160e50c71fb1e50c109e1e120f00002c02b02301204a00105405101307406b03907707606808307d03c08c08908d,
0x1c0d70df20a20a00003603502c0d70df22422400002c02b0230d70df22222200007106e03f03c02121e07406b0390d10df0de2120df00005602401c06106001506f06b0120d102c0d705405101306305e07106c01f0770760680c10c01e11f909c09e09d1ec09f3231d61db0d80da0db22d32300005106d06a00805e0770760680b13230b222d3230000d721e0c60b92270bf2f831b2230c600003a03900607506e04706900206f06b01204b04802a03502c03202d00b03c21e0410400360d71f11e90c81df1ec0c92021d731e0b322722700006b0d102c0d707106e02121e1d71db0df1d700021e06f06b0120d104d04503a07206c0270d40d70d02112150dd0d700021e0d10d100006f06b01206106001b01a01507206c02704d04500500303a03900a00900603b03800821820021e0d40d60d721121c21b0dd20c1d82150c60b91e31e91e81d532221e00002502b05705300c00501a01800f00e00a01901700805405101301502908107e04b04802a08407b04520d21d21e0a10d21e41f0,
0x3902f04104003606405d0260a71b81cf2ca2a700006103306704c0650480430111c71d119e30919e00002d0a70a60a506508c08b08d06603706201622205e05b00420a03e03a0182f426a15118426719e0ea3173163111bc2f400000708922208c08808d06d06a0a203b0380190170080a80a907407003e0910ab29f0e82a72a82401440e724225c25b1082a800006d06a01901703b03800807407003e29f29d29e14429f00003000403202d00b22421e20a00e00c0052e52e71712d700000102e02d0a508c08908d0aa0ac2a32710e818400008c08a08d03000403202d00b22421e20a00e0c60e92e52e715115100002e08c08a08d04801104904301722204704200b20a21e01b01a0150af18d0e918f2f22f42e81842f400006706504d04c04106605b03720a19018f2ee18f00004a03504d04c04103f03801d18718d18f2de18d00004801004904201607506a04307006f01b2d52d72e118718700003000403202d00b22420a21e00e00c0052a32a41382a300020a0c60c600002c024,
0x70a90a30a60a50a20a404604500a02005204801004904201607706f06103e03a0180710370800df05a05904d0850820580a71050910ab23229f1ba1a61a72873012b33031c81bc2b72b21691912ce1c800007802407d07a00d0a606405f0280a50600c611010f29328711728700003b03801901706d06a00807407003e10b3063053071cb2480000200df05205604f01d1a61a730e10b0000010aa0921050000a70a30a60a50a20a409623109600000600500306b0d107303007202704d04c04102c0d70df0480430110a807106c01f0a203503302213712424824710b12926324610512900005e00406201622206605b03720a03e03a0182e62ed2ee17e2ed00003000403401622203202d00b22420a21e01a01800e3103143121bb31400004d04c04103a01807407003e05e05b00420a07506a04308c08b08d29e1d03151bc1cb31130f0ea31500004201622220a04904301708c08b08d31530b0ea31500006605b03720a08c08b08d03d01103f03801d0350330223170ea30830d1c629e,
0x600c606405e0270a61b31b41b12bf1700972310fd2421362811151161172991360000ae0940940000010070080a90a80a50a30a20ad0ae0900aa0ab2350ae00002e00100706008607905c03200b00e00c0040050030a306b06d06a0080a90a80a200222f00607806902d07a0a70a60a502f08707306c0300a40950af2d715126a0aa0ab13129f26e1741752c11b12bf1700972310fd25d2420eb0f01362b126f0f21af25a26f00006b06906d06a0080a80a900222f02f0a30a20a40650360a606405d0260a506005c02902500c03202d00b0a71c80972310fd25d0eb2b10f223311c11a26e2821b41732c126e00000906b0d10060030a90a30a60a50a20a403000400f00e04604500a02005207b07900503202d00b02902500c04801004904201607006f01b03e03a01807106605b0370800df05a05904d0850820580a71601641702322bf09a1b91ba1a61a71b22c11732871c83012b33031c51bc2b72c71691912ce1c800002d0a70a60a502e09126a0ac26a0000010070aa0ab131131000,
0xc07b0790051b320e1b12bf17117213620e00003200b22421e02902506005c00e00c03002d0040a707b07900500309420a0190170082220060590570400d703905405101303d0370100ae0120d12c13121731741712bf1b21b009928609c20e3211d52a82d71512281630d82d416120e00007802407d07a00d0a600e0600c606405e0270a511010f29311511728628600004a0460220200140df00a00900607506e04704904201622220a05405101307406b0390d10940ae08307d03c21e21a21920e0e13200d821226f0e020e0000080a90a80a60a40a203200b00e00c00503002d0040940ae0a704604500a04801104901707506a04307006f01b23a30a2c11712bf1ba30930b30f1c51b300001501405305200f05404f0111bf1c030a30a00005e01f06603f06305d01e03a0390060c20cd0bb1e91b40000570530290c605a05904d04b04802a1fb2060c920600002505c00c03002d0040060050030ae0940a70a30a406b00222f06d06a0080a90a80a208707806907d07a00d0a500e029,
0x6904e23a1b91c02bf1722b81af1aa2922911351b900003403101922422204a0460200df07506e04721e06607406b0390d132521a0c50e10b52120b500002b02901a0c61fa2020ce00004802a07507204b04402606f06b0120c90ce0bc1ec0bc00002401c03603502c0df0d703402d01620a2222241e12021db31f20200006101506805305001e05605101f08507e05401a01803a03908406708708607707507204b02903002d0040940ae0a700600300c07b07900507802407d07a00d0a500e0600c606405e0270a61b41f91fc1f50ba0c10cc1f01e920720929f0ce20e31219819b19a2bf17017117219932011010f28111511729919a00020a09c3203200000060d108c08b08d0941d50ea31419900004904201620a01901700822204a0460200df32032121a32000003200b22421e02902506005c00e00c00508c08b08d03002d0040940ae0a700607b04904201620a01901700822204a0460200df2c13121731741710ea2bf19419928609c32032121a31200003002d0040940ae0a700e,
0xa30a506b00222f06d06a0080a908c08808d01207606904e03d03804804301104f0a80a60a40a205a05904d1a11a72310fd25d2420e70f113526226323c10d1a700000306b07306d0310090d115c1642a82e316016000001a01800f04c03508408004d04503a07a02608107e02a0610150c606f01204a0df07506e04707406b03901c08307d03c21e03200b02902506005c00e00c00506405f02803002d0040940ae0080a90a800a0060a70a30a60a50a20a40030090d119a0ce0bf0bc1f01ef2032041f30be0ca1f91ec29f0b51d51991dc1512d73140e12b121210e0e00eb1b12c11731741712e22bf1b223a1b523115c1602a81b100007b0060050030820a70a30a60a50a20a40790090d11b21b02b823115e1602a81b200000e00c03002d0040060050030ae0940a70a30a60a50a20a41b91b12bf1700972311b100006b06900222f06d06a0080a80a90fd0eb25d0eb0000080a90a80a40a200e00a05305200f03002d0040940ae07b0790050820a70870800df07106a05604f01d0a6076,
0x8908c08808d0ae0a70a30a50030d10a60a40080a80a90a21d50e80e72d724823115c23924010b15c00006d06a03b0380190170080a80a907407003e25d25c25b10825d0000220200140df05405101321910b0d810b00006b06900222f06d06a20a08c08808d0a60a40080a80a90a20220200140df0540510130fd0eb25d09c0e72392402482190d824800003301204103902f03d0380111b71b830830800008407b04d04503a07a02608107e02a0610600150c603302f06f06606303f00608904a0df0120ae07506e04705405101306b0390d108307d03c21e0a60a40a208c08808d06d06a03b0380190170080a80a907407003e0bf0bc1f41f30be0ca1f91eb1ec0cd0b529f1d50e81dc1d61512d70e10d82120e016015d2a81a72390e725d25c25b10815d0000250d720a07901c03302f01201e0a50a301d0a80a60a40a204c04a0350480420100940ae0a715d09c15e10e0eb2311b70fe23623b1832e41cd2c515d00002c02408007801c22f0810a30fe0ff0ec24b0fe0000090d10520a7,
0x6f06b0120d11fa0ae09421e0fd0eb0f009c2710f22642122110d02f40c506c00003301204103902f07306d0340310191fa1f607403e07006f01b03d0370100940a61b71b81952a12a014414228f28f0000060d108407b04508107e02a08c08908d03302f01208207c0340191fa07306d0311f608707f0700bf0bc1d51f42a30ca0e81eb2a22a02a11450ca0000940ae00702e0080a90a80a60a40a21fa0912300ab1310af23a1b123923900002b02901a01800e0c61fa1f00bf1fa00005705302905605001e0610600150c603a03900608507e05408608406720a1f608908808c08b08d0a80a60a40a215c15d1fb2023231b40ba1f91e90cc25d29f20711009c3200e80e70ea2392390001f602407822f08107a0260a20eb10f1100ed0ef24411000005305200f0c61f51f61f600005705302920a05605001e0610600150c603a03900608507e05408406708708607702407822f08107a0260a215d1fb2023231b40ba1f91e90cc20720929f30825d15c3200eb10f1100ed0ef24415c000006,
0x27e18d0001fa0ae02f06506405d0260a703f03801d03603502c18d29c19e15614f1582a72ca30d1cc18d00007306d0340310191fa1f607403e07006f01b03d0370102a12a014414229c29c00008b02e20a1fa0ae0a80a70a40a308c08a08d0ea1870af19d09c18d2490e919d00002407822f0a70a30a60a20a404103903302f01207306d0340310191fa1f607403e07006f01b03d0370100ae0a50eb0ed0ef23119d17b1792a12a014414227e19d0000a70a30a60a20a40ae02407822f0311f60a501401200905404f04804303d03801105a05904d15106c2310921870ed0ef19d2721782dd2dc2db19118700003606405d0260a407406b0390d10600c606507506e04708207d03222421e08408004a0df19e19d3152582120f70f80e126622619d00020a02d0a51fa0ae0a80a70a40a307406b0390d107506e04721e03f03801d04a0df09c27118724919e3152121630e12de16818700021e1fa0940d00c531531500030828f28f00006900222f1f600620a02d0a502f07306c030224074039,
0x4a0df30802c23e25913a1d43152582120f710c0e12662261d400008406708708607707506a0431d31d430f1d40000600c606706500d0a60a204b0440260a404d04c04103b0380081f60f710c23d25730a1d030610c00003502c04104003603f03801d1cc1cf30d02c00005302920a03a0060610600150c61fa1f608507e05408808c08908d0860670940a70a30a60a50a202407822f0ae07406b0390d10590570d707506e04721e08408004a0df08207c0312240a906506405d0260a403502c04104003603f03801d0ca1fb2023231b41e91d51f925d2a30cc0e70e820728f19d18d15106c2672310ed0ef09214419e3152122280e12132262650f82581cc1cf30d14400007306d0340191fa0311f607403e07006f01b01401200903d0370100ae0a505404f04804301105a05904d2a12a027214414217827e2dd2dc19114400002e0a70a30a60a20a404103903301203801102f07306d0340310191fa1f607403e07006f01b03d0370100ae0a50af18d0eb23117b1792db14f2a12a0144142,
0x22f15106c2eb2382670ed0ef1d423800008c08b08d07406b0d107506e04721e08408004a0df0a70a403301204103900602f0ae02407822f07a0a50a30a208605c07b07900505e05b0040940a60ea0d02120e12260922310961b71b81941951840ed0ef19b2c023813c13928d23800008605c07b07900505e05b0040940ae0a71751722c02c000008606706504c07d21e0a40c604d0400d704801004704200b0940ae0a706405d0260a306106001519f1d119b2530f723716d16b2c52c325118519b0000a603c03700b0940ae0a70400d702902500c0260a50a30a226b2c212c1732372370000ae09216309200007506e04721e06103306706504c06f06b0120d104804201020a0940d03150e11c71d12113130d00000590570400d70540510132281630d816300003000403401622203202d00b22421e20a0ae01a01800e2e52eb2e717d2eb0000390120d103d0380111631612db1630000a60a208107a02902500c06405d0260a407406b0390d10600c607506e04708207d03222421e084080,
0x5101f0060d125d0cb0e72040bc07c1fb2020e80c12a31d507c00007b04508606708408004a06305e01f1f42072040c22040000530291fa1f602e08b07406b0d105905704004103903302f01203d03801108c08a08d0060a80a40a30250d700e02422f08107a0260a200b20a09421e0a708605c07b0790050600c605e05b0040ae0a50bc1fb2023231b41d52a32380af07c0ea0d021222821310106909617b1792db0e914d2492b909c11f1980ed2442ba13c13915227a07c00006b06900222f1f606d06a0080a80a920a0fd0eb26109c0690000740390d10590570400d707506e04721e08408004a0df08207c03122406b06900222f1f606d06a0080a80a920a2c03152122280e12132261012651d40fd0eb26109c07c0000940ae03903302f01202422f04104003620a03d0380110a301901722206d06a0080a80a907006f01b0961d417b1790ed10a09c24c25f2611041d400008707806922f0c61011e610100006103306706504c0480430111c71d13092c00000940ae0a70a60a5024078,
0x1400f03202d00b0ae0a512a17216f2792e313818027b1800000821f60800df01e0a50a30a22742e412a23612a0001f60940a70a60a508c08a08d04804301104704200b20a0ae21e0610600151780eb09c2670e915118f2ed2f22e818518f00003d03701020a08c08a08d06b0d10940ae0a60a503806a0a701c04103902f07003e07607405905504f0171fa03503302204e22f05605001e0a409617829717b2e90e91642672b52b60ec1b81cb1d20f530c1c60ee2561780000ae0730a506a0a707606b0d108708507a0500a61512eb1642732b613012e1ad1a31af29729700003302f01400906f06b01207306d0311f617914e17817a2e31780000100940ae0a60a50110a80a70a40a300f0220200140150c602101e00d0a226924a13e13f0f52430f500006103306706504c04804201020a09405e1c71d131305e00005e00406603706205b01622220a09403e03a0183113173161bc05e00003a03900605405101307c1e92060c007c0001f608307e03d0880570530290c61fa08c08908d056,
0x2242220060030d10250d708107a0260a208605c07b00507905b0940ae0a70a60a508307d03c21e02e06103306706504c04804301105e0b520625d0cb2040bc3201fb2020ed0eb0ef0c01b421a32132520b19e2a311f24413c13912026c0e014d0af1891581902dc26c00003002d0040a50940ae0062eb27909309616314d14d0000ae10509309300004a0460220200140df04821a2190b421a00003a0390060540510131e92060c02060000610600150c603302f0121fa1f620a22222403a0390061f91eb0b518b1e90b50000610600c603a0d108407b04504a0df1fa05405107506e0470890590570400d708307d03c21e08c08b08d02e01c22f0a30a20a403301204103902f03b0380081f600a0090060a60130100040940a701501400f00e00c00503202d00b0ae0a514407c1f91eb1d61b40ce0bf0bc1e91d51f41dc25d2a30d80c50e10e82280e005e0ea18f0af1052d71512670eb0ec2311b71b83061b51802692be13e17127b05e00007b07908703000407306d0311f600e00c005015,
0x1107506a0490430171fa07006f01b30930f30b1c530f0000610150680600530c608507e05405605001e0bd1f91fc0cc0ba2040ce0bc0cc00006301e06405d0260bb0bd0ce0bd00002e0610600c603a0d11fa0540510890590570400d701c22f04103903302f01203d03720a08c08a08d03b0380081f603202d00b0940a600a00900600e00c00501501400f0130100040ae0a526c26a0af1ba1f91eb0b51d61b40ce0bf0ca1e91991d525d3062a30d80e822828a0eb0ec09617b1792e90f50e91bf2da28e17613813e2780f500008307e03d0570530290c605405101303200b00e00c00503002d0040940a604604500a04801107506a0490430171fa07006f01b2060cb2040bc1fb0c022419930630a28e13828c1ba30930f30b1c51ba00003b0380190171fa06d06a0081f607407003e3063053071cb3060000340310191fa2242221f60940ae04103903301202f03d03801121a3203250eb09617b17914f2db22400007e03d0570530290c602407822f0540510130170080340310191fa1f6,
0xcc07e1ec1ec0000610600150c607e1f91f90000cc08307e03d02500c0570530290c60540510130870860771fa1f602e0940ae0010072060cb2040bc1e51fb2020c01b420925d1010b00950af26a0aa0ab13119a07e00000108808b02e08c08908d07406b0390590570400d70300040cc05405100600307b07900501901722206d06a0080a80a90120d103202d00b0ae0a507d07a00d0a307006f01b02500c00e0290c602a0270130a22390aa0ac0f513705a20b3211d50e71990ea2492a30d00af0e821222827915106c2130d817017117225f26110112227b25010413a0f40f62451010000190170081fa1f622221a3213210000060050030d120b11e2a320b0000060880cc08b00307406b0390d10590570400d70a80a70a40a307506e04721e05405101308c08a08d02204a0df0480430111d50e71990ea2a30d011e2122282490e10d80e92de1671682dc24900003f03807106a05604f01d0760740592de2e02df1922de00004a02005a05204605604f01d30630f1c11c230e05a000048,
0x23907502e03e1ec2a30df07e20b0e713107403a1292a300004003e02b0191ec10703e00003e03a0180191ec10303a00007407003e0191ec10807400003b03800820b0590e70a80a91ec2601ec00001901700822220b0e70a80a91ec25f0190000092a30d11311ec1211ec0002390aa0b50cc1ec0ce02e0ca1ec00023902e1d50aa2a32a300013123902e0aa20b20b0001ec1310aa1ed02e0cc2390f513100002e2390ac02e0000012390aa0aa0001ec1ed13123923900002e0940ae0010071ed0b00950af26a0aa0ab1311b11310000590570400d70d82280590000b508c08808d1fa0e70e700007506e04721e0df0e107500005405101307e1d50d80d80001ed1fa1ec1f603925d1fa00004a0df1f90b50bc1dc0df0000060b50d10cc0bf1d51d500003a0390060cc0bf1e90390000ce0bc0bc0000ce0bf0bf0001f90ce0ce0001f91b41f90000c61f91ed1ed0000120d10cc0b507e1d607e0000cc07e0b50b500006f06b012]

def Θ7 : ∀ v, v < 24 → (Tm 0x493).testBit v = true → v < 5 ∨ (7 ≤ v ∧ (0x493 : Nat).testBit (v - 7) = true) := by decide
def Θ8 : ∀ v, v < 24 → (Rm 0x493).testBit v = true → 5 ≤ v ∧ ¬ (7 ≤ v ∧ (0x493 : Nat).testBit (v - 7) = true) := by decide
def ψ4 : α4 0x493 ε9 δ1 δ2 η0 = true := by decide +kernel
def ψ5 : τ 12 12 4095 255 349 113 (Θ ξ6 ε9 δ1 δ2 η0) (Φ ε9 δ1 δ2 η0) ν4 = true := by
  decide +kernel

-- params: depth 12 tokBits 12 tokMask 4095 perChunkM1 255 steps 1318 chainFuel 50 nfixed 1179
def ν5 : Nat := 0x100000000000000000000000081b0000000000000000000000000000000000000000000000040005000400150556000000000000000000000000000000000000000000000000000000000000088c00000000000000000000000000000000000000000000000000000008000008880003fffffffffffffffffffffffffffffffffff
def δ3 : List Nat := [0x7,0xb,0x13,0xd,0x15,0x19,0x182,0x882,0x184,0x884,0x80804,0x188,0x888,0x80808,0x80810]
def β4 : List Nat := [0x42060,0x102060,0x108060,0x410060,0x420060,0x240060,0x9220,0x801220,0x108220,0x208220,0x810220,0x12420,0x102420,0x208420,0x408420,0x210420,0x410420,0x120420,0x420420,0x49020,0x409020,0x821020,0x841020,0x812020,0x902020,0x248020,0x920020,0x9240,0x801240,0x108240,0x208240,0x210240,0x810240,0x900240,0x12440,0x102440,0x108440,0x208440,0x408440,0x210440,0x410440,0x120440,0x420440,0x49040,0x409040,0x821040,0x841040,0x842040,0x248040,0x920040]
def β5 : List Nat := [0x63,0x65,0x69,0x71,0x2a2,0x80a2,0x100a2,0x1000a2,0x8000a2,0x622,0x2222,0x1422,0x80422,0x3022,0x101022,0x201022,0xa022,0x180022,0x642,0x2242,0x1442,0x40442,0x80442,0x88042,0x180042,0x400282,0x18082,0x808082,0x110082,0x500082,0xc00082,0x60202,0xc0402,0x880402,0x15002,0x602002,0x444002,0xa8002,0xe0002,0x1c0002,0x380002,0x2a4,0x80a4,0x100a4,0x1000a4,0x8000a4,0x2224,0x1424,0x80424,0x3024,0x101024,0x201024,0xa024,0x88024,0x30024,0x180024,0xc00024,0x10144,0x800144,0xc44,0x1444,0x80444,0x800444,0x3044,0x11044,0x101044,0x88044,0x30044,0x180044,0x400284,0x18084,0x110084,0x500084,0xc00084,0x704,0x20304,0x1504,0x800504,0x11104,0x201104,0x30104,0x220104,0xa00104,0x2a04,0x440204,0x44404,0xc0404,0x880404,0x3804,0x101804,0xa804,0x15004,0xe004,0x406004,0x2a004,0x222004,0x602004,0x80c004,0x54004,0x444004,0xc04004,0x38004,0xa8004,0x888004,0x70004,0x150004,0xe0004,0x1c0004,0x540004,0x380004,0xa80004,0xe00004,0x328,0x10128,0x800128,0x628,0x2228,0x20228,0x1428,0x80428,0x800428,0x3028,0x101028,0x201028,0xa028,0x88028,0x220028,0x180028,0xa00028,0xc00028,0x800148,0x648,0xa48,0x2248,0xc48,0x1448,0x800448,0x18048,0x808048,0x500048,0xa00048,0xc00048,0xc00088,0x708,0x20308,0x1508,0x800508,0x11108,0x201108,0x30108,0x220108,0xa00108,0xe08,0x40608,0x2a08,0x22208,0x402208,0x60208,0x440208,0x1c08,0x5408,0x44408,0x804408,0xc0408,0x880408,0x3808,0x101808,0xa808,0x7008,0x15008,0xe008,0x406008,0x2a008,0x222008,0x602008,0x444008,0xc04008,0xa8008,0x888008,0x70008,0xe0008,0x2a0008,0x1c0008,0x540008,0x380008,0xa80008,0x700008,0xe00008,0x330,0x10130,0x800130,0x630,0xa30,0x2230,0x20230,0x400230,0x1430,0x80430,0x800430,0x3030,0x101030,0x201030,0xa030,0x18030,0x88030,0x808030,0x110030,0x180030,0xa00030,0xc00030,0x800150,0xc50,0x1450,0x40450,0x800450,0x8850,0x100850,0x201050,0x18050,0x808050,0x110050,0x440050,0x500050,0xa00050,0xc00050,0xc00090,0x710,0x20310,0x1510,0x800510,0x11110,0x201110,0x30110,0x220110,0xa00110,0xe10,0x40610,0x2a10,0x22210,0x402210,0x60210,0x440210,0x1c10,0x5410,0x44410,0x804410,0xc0410,0x880410,0x3810,0x101810,0xa810,0x7010,0x203010,0x15010,0x301010,0xe010,0x406010,0x2a010,0x222010,0x602010,0x80c010,0x444010,0xc04010,0xa8010,0x888010,0x70010,0xe0010,0x2a0010,0x1c0010,0x540010,0x380010,0xa80010,0x700010,0xe00010,0x2e0,0x660,0x2260,0x1460,0x800460,0x3060,0x101060,0xa060,0x808060,0xa00060,0xc00060,0x8001a0,0xaa0,0x8080a0,0xc000a0,0x720,0x800520,0x11120,0xa00120,0xe20,0x40620,0x402220,0x60220,0x1c20,0x5420,0x804420,0x880420,0x3820,0x7020,0x203020,0x111020,0x301020,0x2a020,0x80c020,0xc04020,0x38020,0x888020,0x540020,0xa80020,0xe00020,0x8001c0,0x8080c0,0xc000c0,0x740,0x800540,0xa00140,0xe40,0x40640,0x22240,0x402240,0x440240,0x1c40,0x80c40,0x804440,0x880440,0xa840,0x203040,0x111040,0x301040,0xe040,0x406040,0x602040,0x1c040,0x80c040,0xc04040,0x38040,0x888040,0x70040,0x540040,0xa80040,0x700040,0xe00040]
def δ4 : List Nat := [0x5e,0x9e,0x11e,0x21e,0x41e,0x81e,0x101e,0x201e,0x80001e,0x90e,0x120e,0x80020e,0x240e,0x1080e,0x80080e,0x80200e,0x916,0x2116,0x8116,0x80116,0x100116,0x1216,0x800216,0x2416,0x8416,0x20416,0x800816,0x1226,0x2426,0x946,0x40906,0x400906,0x102106,0x108106,0x9206,0x801206,0x204206,0x108206,0x208206,0x810206,0x900206,0x12406,0x102406,0x108406,0x410406,0x15a,0x105a,0x91a,0x211a,0x811a,0x4011a,0x8011a,0x10011a,0x121a,0x8021a,0x20021a,0x80021a,0x80201a,0x214a,0x4090a,0x40090a,0x4210a,0x8210a,0x10210a,0x10810a,0x920a,0x80120a,0x10820a,0x9020a,0x1240a,0x10240a,0x40840a,0x21040a,0x41040a,0x12040a,0x42040a,0x4900a,0x40900a,0x952,0x40912,0x400912,0x42112,0x82112,0x102112,0x108112,0x408112,0x480112,0x9212,0x81212,0x801212,0x108212,0x208212,0x810212,0x900212,0x12412,0x102412,0x408412,0x410412,0x410812,0x92012,0x490012,0x4922,0x40922,0x400922,0x4942,0x400942,0x81242,0xbc,0xdc,0x40005c,0x49c,0x109c,0x209c,0x409c,0x2009c,0x4009c,0x8009c,0x20009c,0x121c,0x421c,0x821c,0x10021c,0x20021c,0x80021c,0x841c,0x41001c,0x81001c,0x42001c,0x82001c,0x10cc,0x124c,0x248c,0x2048c,0x20048c,0x2108c,0x4108c,0x8108c,0x4208c,0x920c,0x8120c,0x80120c,0x21020c,0x10240c,0x10840c,0x20840c,0x12040c,0x42040c,0x41080c,0x81080c,0x42080c,0x82080c,0x24080c,0x82100c,0x84200c,0x90200c,0x4154,0x40154,0x48054,0x2494,0x20494,0x200494,0x21094,0x41094,0x81094,0x42094,0x82094,0x24094,0x42114,0x82114,0x102114,0x104114,0x480114,0x9214,0x81214,0x801214,0x90214,0x810214,0x900214,0x102414,0x108414,0x120414,0x840814,0x92014,0x812014,0x902014,0x24a4,0x204a4,0x2004a4,0x210a4,0x410a4,0x810a4,0x2040a4,0x4924,0x40924,0x400924,0x81224,0x84224,0x204224,0x24824,0x204824,0x210824,0x410824,0x420824,0x820824,0x240824,0x840824,0x204c4,0x2004c4,0x210c4,0x810c4,0x400944,0x108144,0x80138,0x408038,0x10d8,0x20d8,0x200d8,0x400d8,0x800d8,0x2000d8,0x40158,0x80158,0x400158,0x1258,0x410058,0x810058,0x2498,0x20498,0x200498,0x21098,0x41098,0x81098,0x42098,0x82098,0x84098,0x204098,0x240098,0x102118,0x104118,0x9218,0x81218,0x801218,0x104218,0x108218,0x208218,0x90218,0x210218,0x810218,0x900218,0x108418,0x408418,0x410418,0x810818,0x820818,0x920018,0x24a8,0x204a8,0x2004a8,0x210a8,0x410a8,0x810a8,0x420a8,0x820a8,0x840a8,0x2040a8,0x4928,0x40928,0x400928,0x42128,0x82128,0x84128,0x480128,0x24828,0x210828,0x410828,0x420828,0x820828,0x240828,0x840828,0x490028,0x24c8,0x204c8,0x2004c8,0x410c8,0x810c8,0x420c8,0x820c8,0x840c8,0x2040c8,0x2400c8,0x4948,0x40948,0x400948,0x480148,0x81248,0x210848,0x410848,0x810848,0x420848,0x820848,0x4170,0x24b0,0x204b0,0x2004b0,0x210b0,0x410b0,0x810b0,0x420b0,0x820b0,0x840b0,0x2040b0,0x2400b0,0x4930,0x40930,0x400930,0x42130,0x102130,0x84130,0x104130,0x48130,0x108130,0x408130,0x480130,0x24830,0x210830,0x410830,0x820830,0x240830,0x840830,0x490030,0x2004d0,0x210d0,0x410d0,0x810d0,0x420d0,0x820d0,0x240d0,0x840d0,0x2040d0,0x2400d0,0x4950,0x40950,0x400950,0x102150,0x84150,0x104150,0x108150,0x408150,0x480150,0x810850,0x840850,0x490050,0x420e0,0x840e0,0x2040e0,0x4960,0x40960,0x400960,0x84160,0x104160,0x480160,0x24860,0x204860]
def κ4 : List Nat := [
0x7b0860da0da00002707b0820d90d900002705e0650d80d800001f05e0640d70d700001f0510570d60d600000d07b07e0d50d500000d01f0220d40d40000590830860d30d30000400640670d20d200005507f0860d10d100002b07f0820d00d000003d07e0840cf0cf00003307e0830ce0ce00002206f0720cd0cd00002203d0400cc0cc00003106d0740cb0cb0000310520590ca0ca00002806d0730c90c900002805f0650c80c800002006d0720c70c700002005f0640c60c60000130520550c50c500001302802b0c40c400002707b0820c30c300001f05e0640c20c200001f0510570c10c100000d07b07e0c00c000000d01f0220bf0bf0000670be0be0000740bd0bd0000730bc0bc0000570bb0bb0000550ba0ba00003e0b90b90000470b80b80000470b70b70000070b60b60000010b50b50000470b40b40000070b30b30000010b20b20000070b10b10000010b00b000008b08c0af0af00008a08c0ae0ae00008a08b0ad0ad00008908c0ac0ac00008908b0ab0ab00008908a0aa0aa,
0x10c10c00003b04604e10b10b00003003a04210a10a00006a07908810910900004f06a07710810800002504f05810710700001d07908110610600001d02502d10510500000206a06c10410400005b10310300004b10210200004610110100003b10010000000e0ff0ff0000120fe0fe0000060fd0fd00005b0fc0fc0000230fb0fb0000610fa0fa0000540f90f90000150f80f80000460f70f700000e0f60f60000120f50f50000060f40f40000790f30f300004f0f20f20000250f10f100001d0f00f00000020ef0ef00008c08d08e0ee08e00008b08d08e0ed0ed00008a08d08e0ec0ec00008908d08e0eb0eb0000590830860ea0ea0000400640670e90e900003e07f0840e80e800003d07e0840e70e700003307e0830e60e600002206f0720e50e500002203d0400e40e400003106d0740e30e30000310520590e20e200002806d0730e10e100002805f0650e00e000002006d0720df0df00002005f0640de0de0000200520570dd0dd0000130520550dc0dc00001302802b0db0db000051,
0x14014000003a06c07513f13f00000901201413e13e00005d07a08713d13d00002f05d06613c13c00002602f03713b13b00000c05d06113a13a00000c02602a13913900000507a07c13813800000500c00e13713700000302f03013613600000300500613513500006a07908813413400004f06a07713304f00002504f05813202500001d02502d13113100000206a06c13013000005b12f12f00003712e12e00004b12d12d00005412c12c00002a12b12b00001512a12a00007c12912900004612812800000e12712700000a12612600007a12512500002612412400008812312300005b12212200003712112100004b12012000002311f11f00006111e11e00005411d11d00001511c11c00004611b11b00000e11a11a00001211911900007911811800004f11711700002511611600001d11511500000211411400005b06806911311300004e05a05b11211200004204d04e11111100003604b04d11011000003f07107510f10f00006207007810e10e00001b02a02c10d10d00004607c085,
0xe17217200000a17117100001217017000000916f16f00000616e16e00007a16d16d00008816c16c00008716b16b00005b16a16a00006616916900004b16816800002316716700006116616600005416516500001516416400007c16316300004616216200000e16116100003016016000001215f15f00000615e15e00007a15d15d00002615c15c00000315b15b00007808708815a15a00006808508715915900005b06806915815800005a07507715715700004e05a05b15615600004204d04e15515500004105805a15415400003704104215315300004b08108515215200003604b04d15115100002d03603715015000007108008814f14f00003f07107514e14e00002c03f04114d14d00002408008114c14c00006207007814b14b00003406206614a14a00002303403614914900001c07007114814800001c02302414714700001b02a02c14614600001402102314514500000f05305414414400000f01401514314300004607c08514214200003b04604e14114100001903b03f,
0x4d04e19f19f00003704104219e19e00004b08108519d19d00003604b04d19c19c00007108008819b19b00003f07107519a19a00006207007819919900003406206619819800002303403619719700001c07007119619600001c02302419519500001b02a02c19419400001501b01c19319300001402102319219200000f05305419119100000f01401519019000004607c08518f18f00003b04604e18e18e00001907c08018d18d00001903b03f18c18c00000e01901b18b18b00000a00e00f18a18a00003a06c07518918900003003a04218818800001206c07018718700001203003418618600000901201418518500000603a03b18418400000600900a18318300005d07a08718218200002f05d06618118100002602f03718018000000c05d06117f17f00000c02602a17e17e00000507a07c17d17d00000500c00e17c17c00000302f03017b17b00000300500617a17a00006a07908817917900008817817800008717717700007717617600008117517500002d17417400007c173173,
0x900a1d61d600005d07a0871d51d500002f05d0661d402f00002602f0371d31d300000c05d0611d21d200000c02602a1d11d100000507a07c1d01d000000500c00e1cf1cf00000302f0301ce1ce0000030050061cd1cd00006a0790881cc1cc0000881cb1cb0000871ca1ca0000771c91c90000751c81c80000581c71c70000811c61c600002d1c51c50000611c41c40000531c31c30000211c21c200007c1c11c100003b1c01c000000e1bf1bf00000a1be1be00007a1bd1bd0000881bc1bc0000871bb1bb00005b1ba1ba0000581b91b90000811b81b800004b1b71b700002d1b61b60000231b51b50000611b41b40000541b31b30000151b21b200007c1b11b10000461b01b000000e1af1af00006c1ae1ae0000301ad1ad0000121ac1ac0000091ab1ab0000061aa1aa00007a1a91a90000261a81a80000031a71a70000780870881a61a60000690770781a51a50000680850871a41a400005b0680691a31a300005a0750771a21a200004e05a05b1a11a100004d0660681a01a0000042,
0x20320300001520220200007c20120100000e2002000000121ff1ff0000061fe1fe0000021fd1fd0000780870881fc1fc0000690770781fb1fb0000680850871fa1fa00005b0680691f91f900005a0750771f81f800004e05a05b1f704e00004d0660681f606600004204d04e1f51f50000370410421f41f400004b0810851f31f300003604b04d1f21f20000710800881f11f100003f0710751f01f00000240800811ef1ef0000620700781ee1ee0000340620661ed1ed0000230340361ec1ec00001c0700711eb1eb00001c0230241ea1ea0000540610691e91e900001b02a02c1e81e80000150610621e71e700001501b01c1e61e60000140210231e51e500000f0530541e405300000f0140151e31e300004607c0851e21e200003b04604e1e11e100001907c0801e01e000001903b03f1df1df00000e01901b1de1de00000a00e00f1dd1dd00003a06c0751dc1dc00003003a0421db1db00001206c0701da1da0000120300341d91d90000090120141d81d800000603a03b1d71d7000006,
0x6c07522f22f00001206c07022e22e00001203003422d22d00000603a03b22c22c00000600900a22b00900005d07a08722a22a00000507a07c22900500000300500622822800006a07908822722700001d07908122601d00000107907a22500100007808708822422400006808508722322300005a07507722222200004b08108522122100002d03603722022000007108008821f21f00002408008121e21e00002303403621d21d00005406106921c21c00002a05405821b21b00001506106221a21a00001501b01c21921900000f01401521821800004607c08521721700001907c08021621600000e01901b21521500000a00e00f21421400003003a04221321300001206c07021221200000603a03b21121100000600900a21021000005d07a08720f20f00000c02602a20e02600000507a07c20d20d00000300500620c20c00006a07908820b20b00001d07908120a20a00000200700920920900000107907a208208000088207207000087206206000081205205000023204204000054,
0xab0ad07f2542540000aa0ab0ad07d2532530000aa0ab0ad0292522520000aa0ab0ad0132512510000aa0ab0ad07b2502500000aa0ab0ad00d24f24f0000aa0ab0ad00824e24e0000aa0ab0ac0ad0ae0af24d24d0000aa0ab0ac0ad0ae0af24c24c0000aa0ab0ac0ad0ae0af24b24b0000aa0ab0ac0ad0ae0af24a24a0000aa0ab0ac0ad0ae0af2492490000aa0ab0ac0ad0ae0af2482480000aa0ab0ac0ad0ae0af2472470000aa0ab0ac0ad0ae0af2462460000aa0ab0ac0ad0ae0af24524500007808708824408700006907707824307700006808508724208500005a07507724107500003704104224024000004b08108523f04b00002d03603723e03600007108008823d08000002408008123c23c00002402c02d23b23b00006207007823a07000001c07007123901c00001c02302423802300005406106923705400002a05405823602a00001506106223501500001402102323423400004607c08523304600001907c08023201900000a04604723104700000a00e00f23000f00003a,
0xd27a27a0000ab0ac0af0502792790000ab0ac0af0442782780000ab0ac0af0392772770000ab0ac0af01e2762760000ab0ac0af0112752750000ab0ac0af0082742740000ab0ac0af2732730000ab0ac0af2722720000aa02806d0732712710000aa0200520572702700000aa01305205526f26f0000aa01302802b26e26e0000aa05107b08626d26d0000aa02707b08226c26c0000aa01f05e06426b26b0000aa01f05105726a26a0000aa01805e0632692690000aa00d07b07e2682680000aa00d01f0222672670000aa01e0500572662660000aa0110500552652650000aa00806b06e2642640000aa00803903c2632630000aa0082622620000aa0132612610000aa00d2602600000aa0ac0ae07d25f25f0000aa0ac0ae03125e25e0000aa0ac0ae02025d25d0000aa0ac0ae01325c25c0000aa0ac0ae07b25b25b0000aa0ac0ae00d25a25a0000aa0ac0ae0502592590000aa0ac0ae0442582580000aa0ac0ae01e2572570000aa0ac0ae0112562560000aa0ac0ae0082552550000aa,
0x5105729f29f0000ac00d07b07e29e29e0000ac00d04504829d29d0000ac00d01f02229c29c0000ac04406b07629b29b0000ac01e06b07229a29a0000ac01e0500572992990000ac0110500552982980000ac0110440492972970000ac01103903e2962960000ac00806b06e2952950000ac00803903c2942940000ac0082932930000ab02206f0722922920000ab02203d0402912910000ab03106d0742902900000ab03105205928f28f0000ab02806d07328e28e0000ab02805f06528d28d0000ab02006d07228c28c0000ab01305205528b28b0000ab01302802b28a28a0000ab02704504c2892890000ab01f0510572882880000ab00d07b07e2872870000ab00d01f0222862860000ab01e0500572852850000ab0110500552842840000ab0110440492832830000ab01103903e2822820000ab00806b06e2812810000ab00803903c2802800000ab01127f27f0000ab0ac0af07f27e27e0000ab0ac0af07b27d27d0000ab0ac0af05e27c27c0000ab0ac0af04527b27b0000ab0ac0af,
0x832c52c50000ad0ae0af0742c42c40000ad0ae0af0822c32c30000ad0ae0af0732c22c20000ad0ae0af0202c12c10000ad0ae0af07b2c02c00000ad0ae0af05e2bf2bf0000ad0ae0af0512be2be0000ad0ae0af01f2bd2bd0000ad0ae0af0182bc2bc0000ad0ae0af00d2bb2bb0000ad0ae0af05c2ba2ba0000ad0ae0af0432b92b90000ad0ae0af0382b82b80000ad0ae0af02e2b72b70000ad0ae0af0162b62b60000ad0ae0af0102b52b50000ad0ae0af00b2b42b40000ad0ae0af0042b32b30000ad0ae0af2b22b20000ad0ae0af2b12b10000ad0ae0af2b02b000000d0450482af2af00000806b06e2ae2ae00000801701a2ad2ad00000806b06e2ac2ac00000803903c2ab2ab00000801701a2aa2aa0000ac04c0730762a92a90000ac02b04904c2a82a80000ac02906e0732a72a70000ac02806d0732a62a60000ac02006d0722a52a50000ac0130520552a42a40000ac01302802b2a32a30000ac05107b0862a22a20000ac02707b0822a12a10000ac01f05e0642a02a00000ac01f,
0x352eb2eb0000ae0100430492ea2ea0000ae01003803e2e92e90000ae00b0430482e82e80000ae00b03803d2e72e70000ae00b02e0332e62e60000ae00405c05f2e52e50000ae00402e0312e42e40000ae0040100132e32e30000ae0402e22e20000ae0392e12e10000ae0172e02e00000ad05507f0862df0ad0000ad03e07f0842de2de0000ad03307e0832dd2dd0000ad03c0600672dc2dc0000ad03207d0832db2db0000ad03206e0742da2da0000ad02907d0822d92d90000ad02906e0732d82d80000ad03106d0742d72d70000ad0310520592d62d60000ad02005f0642d52d50000ad0200520572d42d40000ad0130520552d32d30000ad02705e0652d22d20000ad00d07b07e2d12d10000ad00d0450482d02d00000ad00d01f0222cf2cf0000ad01003803e2ce2ce0000ad00b0430482cd2cd0000ad00b03803d2cc2cc0000ad00b02e0332cb2cb0000ad00405c05f2ca2ca0000ad00402e0312c92c90000ad0040100132c82c80000ad00d2c72c70000ad00b2c62c60000ad0ae0af,
0x3c07d08431231200003c06006731131100003207d08331031000003206e07430f30f00002906e07330e30e00002906006530d30d00001a06006330c30c00001a03203530b30b00001805e06330a30a00001804504a30930900000d04504830830800000806b06e30730700000803903c30630600000801701a30530500001605c06330430400000b04304830330300000b03803d30230200000b02e03330130100000405c05f30030000000402e0312ff2ff0000040100132fe2fe0000ae05507f0862fd07f0000ae02b07f0822fc2fc0000ae02b04904c2fb2fb0000ae03c07d0842fa2fa0000ae0310520592f92f90000ae0200520572f82f80000ae0130520552f72f70000ae05107b0862f62f60000ae02707b0822f52f50000ae02704504c2f42f40000ae00d07b07e2f32f30000ae00d0450482f22f20000ae00d01f0222f12f10000ae04406b0762f02f00000ae0170500562ef2ef0000ae0110500552ee2ee0000ae0110440492ed2ed0000ae01103903e2ec2ec0000ae01602e,
0x8233c33c0000af02705e06533b05e0000af02704504c33a33a0000af01f05e06433901f0000af01f0510573383380000af0180510563370180000af00d07b07e33607e0000af00d0450483353350000af00d01f0223343340000af0170500563333330000af0110500553323320000af03805c0673313310000af01605c0633303300000af01604304a32f32f0000af01004304932e32e0000af01003803e32d32d0000af00b04304832c32c0000af00b03803d32b32b0000af00b02e03332a32a0000af00405c05f3293290000af00402e0313283280000af0040100133273270000af0823263260000af0733253250000af00d3243240000af06b3233230000af0443223220000af0393213210000af05c3203200000af04331f31f0000af03831e31e0000af02e31d31d0000af01031c31c0000af00b31b31b0000af07231a31a0000af04431931900001e05005731831800000806b06e31731700000b04304831631600000b02e03331531500000405c05f31431400000402e031313313,
0x1605c06336536500001604304a36436400001004304936336300001003803e36236200000b04304836136100000b03803d36036000000405c05f35f35f00000402e03135e35e00000401001335d35d00004c07307635c35c00003c07d08435b35b00003c06006735a35a00003207d08335935900003206e07435835800002906e07335735700002906006535635600001a03203535535500004406b07635435400001704404a35335300001104404935235200001103903e35135100000806b06e35035000000803903c34f34f00000801701a34e34e00001605c06334d34d00001604304a34c34c00001004304934b34b00001003803e34a34a00000b04304834934900000b03803d34834800000b02e03334734700000405c05f34634600000402e0313453450000040100133443440000af0590830863433430000af03207d0833423420000af02907d0823413410000af02806d07334006d0000af02006d07233f33f0000af02005205733e33e0000af05107b08633d07b0000af02707b,
0xb02e03339039000000405c05f38f05f00004c07307638e38e00003c07d08438d38d00003c06006738c38c00003207d08338b38b00002906e07338a38a00002906006538938900001a03203538838800004406b07638738700001e06b07238638600001e05005738538500001e03904038438400001705005638338300001704404a38238200001105005538138100001103903e38038000000806b06e37f37f00000803903c37e37e00000801701a37d37d00003805c06737c37c00001605c06337b37b00001604304a37a37a00001004304937937900001003803e37837800000b04304837737700000b03803d37637600000b02e03337537500000405c05f37437400000402e03137337300000401001337201300001737137100003207d08337037000003206e07436f07400002907d08236e36e00002906e07336d36d00002906006536c36c00000d04504836b36b00004406b07636a36a00000806b06e36936900000803903c36836800000801701a36736700003805c067366366000,
0x1e23871780001bb1d51fa3871bb00017817919b1a63651790000050d70d700022120520500020f2232050c72162013ab0d700020a21e2052050000d70de0e922c0e900004b2053a62050000c20c60d22110c20001cb1cc1f11fc3971cb00020720b21f22401620700001a0600633af3af00001a0320353ae03500004406b0763ad0760000170500563ac01700001704404a3ab3ab00000806b06e3aa06e00000803903c3a903c00000801701a3a83a800001605c0633a701600001604304a3a63a600001003803e3a503e00004c0730763a404c00003c07d0843a307d00002907d0823a202900004406b0763a13a100001e06b0723a001e00001e05005739f05700001705005639e39e00001704404a39d39d00001105005539c05500000806b06e39b39b00000803903c39a39a00000801701a39939900003805c06739806700001605c06339739700001604304a39639600001602e03539502e00001004304939439400001003803e39339300000b04304839239200000b03803d391391000,
0xb60970b73750ed36436319318507e09a3640000b637534936317f1723463750003413421803420000b60b71903493750000b60970ed15c31c34118509a33c31c0001c41d23a13760000973753763771f537700039b3a10b83a100001e1b81ca1d51fa1fc3a11ca0001bc01e01e00009737437b1e01b80001a91b808e01e01e00020f22322401d01d0000b61a62082080000b60970970000b50b60930b20b308f0b00b124e0b600016b20820a20b0c222301d2080002060e917301d01d00022a0852060762060000e923c04b0d70e00e30361730000a416b16b00016b20d2162170a536a23c04b2053ab0c22012060e00e303616b0000e90df0850192013a636a0000cb21f2240c216b22120516c0e90df0e522a08501905400f3a60d61730a836a1a416b0000c70cb0c92200cb00034d34618d16b0000b517d15d3461a40000a60a80a800036936a0b736a0001730ed3461730001821a41a616b0c220a0a42050e922a08517736a1a600023c20520500020f22322416b35416b0001b11d0,
0x2221ca15a05737408e3631ca0000b609714f3960b83990983632c409a33c18017e3473630000b60970ed15c3410b736318509a33c3630000970b63623931e61eb1ea3a10983641501ce34217a17b2c40ed15c31e18907436d2c314f2b22c212912e2d714f0002c33180ec12e12b2db3010b32c30000970b62b10b20251313183180000970b61df1f03a10983751e61ea3641501db34217a2c43290ed15c06d19918936236200033c07e17e3420003420b81d804c1502c433c07e17e1500000973940b81f534231c0b737537500009737437b37c1df37400009705737737b1e805700008e1b90570570001a81b60570570000973761ee1fb1c43933940551e106637315a1a815a0001c408e3771c40000b60973940550b81d209834236415a0000b609737637708e3a11a802f0983643420b839604c3941ea1d81502c433c07e17e3760000b617a17b3452c40000970b60ed15c33c17a17b31d3281df31e18915014f2b22c22c412e15000012313414f15a30414f0002c32c515312e1502e2150,
0xe10e30360e100017d17a17c07e3420000970b609809b3231700ed34436c0000b609731e1891883230741ee0b718532e32300007b2c415b07b0000b607b3461a415c34236c1b907b00018217f07e07b0000b63461a40ed07e07b36c19136c0000973773741e73780133791e101300009708e3773741e71bf0131bf0000bf0a420a20b0a70c20cb0cd20921a0a90bf0000a808521601d3a82100bf0a620a0bf0000e90df0e501522c0e80d90000d50d90da02a0da00001d0a41fd0a701d0000a81fe0bf0a620a01d0000cb0a820b0a80000852002022030c508500006e20b21f2240160850000cb06e21406e0000360e60ea02a39700005f06d17905f00033833f1763380000b609717d17a17c09a07e3060000b60973282b317b13713813509a2f330500030630730514e3070000b609709a34205f00009705f1b43923900663900001b41d21e71e93811b400009739706705f1df05f00020801d0c220a21e2210a42050e90df0e536a22a08501901505400f0cb0c83a60d622022c0a80ca026,
0xe20dd07502a0e60e42050e60000970b60c20cc21c2242140c138401c2013860e10700e20dd07507702a0e60e423c04b39001709818117b18032935f1b41bb0ed05f1c71c533819c19734b07700038737f0b801700007606d0bb23b0d80170ba01c01c00007507703e0d822e0d80000e90bb0770bb00023b3973a604623b0000700e202a0750e403e21023406d0002010e10703860dd3860000b609732835e1aa0ed38609802f1d332917f1d633f06d1743860000b60971991d632734b0b709e0a01d60000970b60a30a00a00002010470da0a62010000b60e10700e20dd02a07535e0e41741740000971ec1f23791aa0000b619918934a1d60000970b61d738409809a1ce17a17b3283840003781dc38737f0b838400009737837e3841e53780001fe2010da0470000700e20dd0e20000e106e0760470760001aa1cd1d61d737e1d700034f34e18c18400018318415e34f15e00020c21021103c2100000970e10700dd0e207502a3913910000db0e00700700002400360e40dd02a0dd0000df,
0xb635f3611661660000970b63790f33141d71ad2b332813713818618826826c0fa10d10526926b1401492ce1860000b62a02ca1781663ab3610ed31400013713826826c25b0fa1051cb1bb1c62a02a00000970b62b331412525b1cb1781780000970b61611633610ed0b93a62343790f303527d2873801cb1bb0fa1782e527c13a1692cb27d0000b616019f1a03660ed0b90352342ab0003503540b73540000b62aa17b17a0951351362c92aa0000970b62da1d709a1ad3802b32e40961362aa0001381352503800001db1d938008e1ad0b90352341ad0000970b62da2460940b00b13792481351362ac0f327d1cb1bb1782b32e517c13a2872cb0fa18127c2da0002aa2ab2ac10f2ac0000b20b308f3070b00b11143792482da0001040ef2ac3790000970c20cd21a2150d12172db35824a2da0b837a3791eb1ea31a1741753571212d92d813437a0000b60b718534b2db00009724a2da0b813437a3792db1eb1ea17531a2da0002100da1ca0460803a621000022c0090a62102100000e1070,
0x970b62460940b00b12ac3790f32aa2aa0000b617d18216d35f16d0000970b609810d2460b00b124706e06e00020a0a40a50e620121021000021c21a06e06e0002050da07622f0c10e120a0092280a406e20106e0001ca0872270e92050c12112ac1a02050000da22f0e11fe22807607600022f22e0e822f0000970b61ca0800872270e920504b0d70700e20dd07502a3903783790f338508e3ab35115e09924813513631312516324d1cb1bb1c61b12e513a35216127d2cb19c1a001f1a00003541840b73533521963520001791633541630000970b635109909b2482b31353510000171c93853813831ea3850003a608e0173781c91f038337800013b3541871893513510000b60971600b72ab27435e0ed3a63ab3790f312413b13613c2a01d709f13b0001782a02a00000970b62c92b71371351ad3152a01241240001660ed0b93a63ab2341860351601600000b208f2470b010d0000970b62460b00b12ac2473790f31862c92b71371351ad3152a012418600013b13613c186186000,
0xeb0ec2620f31040ef26413404f35e1c907717d17c2c02d11bb1c611e2a62bf1d118132a11e0000b609709c0770770001cb1c92f61c90000b617b17a11635e1d00ed37a35e0000b624817b17a11635e1d00ed37a1180f325b0f30002db37a24a1791761c334337a0000b602f1d33600b20b308f3070b00b12ac16d3ab08e0eb0ec38e1aa2621302a624817b17a35e0ed37a18718934a1aa0001040f426413404f2a62f52f61311c91c325f2a71061072662a60001cb1d02a62a51052a60001300902641041300000970b62460940b00b12ac09526c17d17c2da3a608e0961351363130ec2b00ed27d36018e3600000b60961371382d10960000b609709c2b332913713813518217f2d126c0000b617b17a0951351362c90950001181143790f325b26c1cb38e38a0b838e0000970b617b17a3281160001160f126c26c0000a516d1bd1180f324d16d0000b609737838508e3ab16d2aa0b20b308f3070b00b11181142ac3792550f30b825325024d0b718517a1cb1bb1b132e3291e317f32c1b1,
0x10d0b72460b01021020001020b839a39b3991f01020001023221020000b60ed3483453443461983480000970b62b12723670b72b927812f12812d10110310227010200036736936819a3670000970b607b0983a139d1ae1bc1eb1f006707d0b816e3351de0a134832131f18e1de0000b61720ed34934818e3480000b609709d3271900a10a10000b632316e0ed17034416e00036c33518a18b1723673350000b609707e32c18f3350000970b636c09d3270b719033536c00004c3a11ae1bc15b30639d1e834207b07b00039939d0b839d0000b63061a417d17c33c34715c30600015b2c415b0000b61a434515d15c33c3060001811801a433c1a40000971a91a81a70290b839604c1f00671d230607b04c0001ca0800872071ca0000cb20d2162172100c20cd21c21a2140c12110761ca0800872270e904b0d70700e20dd07502a39006e1b13600cb0000970b63601d709a1ce1163600000970b61aa11e0943600951b41d530609c3053600000970b60b20b308f3070b00b12ac13016d3ab08e,
0x2b80000b60972b62b60000b60972b52b50000b60972b42b40000b60972b32b30000b60972462460000971d81ed33a0671f40670000970b617b2c431d15d3700b718532e1e31ed32c32017f2c40001a91a809a3062c415d15c3263060000970b609a1cd1ce11609a00030812c12a2613091462591a91a80290b82f42fb1d830900039b0b82582ed1d82f41b925910811226426314e2590001de15b1a739b0b82582f02481042ae0eb1010fe2612610003081de15b1a739b0b82582f02482f21040532642ae04f10325930800012730a3081de15b1a739b0b82582f02482f21040532642ae04f10325930a0001ab1ae1d82f02ed14b14830c2f00001a91a81a73061a700012814114207b26310f2642ae04f0eb0fd0910fe2a914b14830a30a00009726510711239d1a91a80290b83962a92a81eb2a90003a139d2561eb39d0000ff0fd2600fd00010910410f0912682ad0ff10f0000970b60942b10ec2fe1373013023031552b10002fe2ff30014a2fe00039a39b3991f039b0000970b6098367,
0x1963650970000970b60a20a20000970b609f09f0000970b609e09e0000970b609d09d0000970b609c09c0000970b609b09b0000970b60990990000970b60980980000b609409400009702e02e00009739439400009739239200009737b37b0000b63663660000b63653650000b63613610000b635d35d0000b634d34d0000b634c34c0000b634b34b0000b634a34a0000b63493490000b63443440000970b63313310000970b63303300000970b632f32f0000970b632e32e0000b609732d32d0000970b632c32c0000b609732b32b0000b609732a32a0000970b63293290000b60973283280000b60973273270000b609731f31f0000b609731e31e0000b609731d31d0000b609731b31b0000972eb2eb0000972ea2ea0000972e92e90000972e82e80000972e72e70000972e62e60000972e52e50000972e42e40000972e32e30000b62cd2cd0000b62cc2cc0000b62cb2cb0000b62ca2ca0000b62c92c90000b62c82c80000b62c62c60000b60972ba2ba0000b60972b92b90000b60972b8,
0xbd0e50360bd00021121a0870750be0750000dc02a02a0000190e10700e202a02a00021921820c01900500f3a80190000c00c80d30d12022032000dc0dc0000c80c32112110000c30d12122120000c30c820c20c00021b21a0c80c800021b34a0c30c30000d30c021b21b00021d34a0d30d30000c20d121d21d00021a0c20c20000d10c02192190000d10c021a21a0000d10c021821800034a0c00d10d021b0d100034a0ce0cf0c02130c00000cb34a34a00020b22421f0a40c20e62211ca0da22f22c0092280d90e80e739722d0230150ea0160bf20420d0c40c52200262221bf0133481022b10b20b308f0b00b113030639b0b82c434a34a00036e3490b707409734434a18e34a00007436d18007400034b34934c19334900015d15c36e0b731f1bc36e00006702e31d18136536619a1bc1b91e832c19019132e1d82482be10404f2641bc00006732e19019232c1dd0971bc1b61e81f432f31e18c2e00ec30a2c13090670002e02e131714e2e000012812d2c12c10003263251bc1bc000199,
0x20c21821937d37e37e0001001201470b838d1ba05539e2991ea1000000d321121821a1f91ba04e38c1ba0002b90b72741473923941e314700026d14714700034a21d21921831030b14c14c0000c234a21d21812015215131012000020c2110c00c80d10c321d2192181c21be2992b305315e09924829c1360f80f626f11914730b14700013713813526d1091c81c229929a1f80532e72e814126d0002742950b71cb1c82b92fa1411c800021121834a0d30c20b82740b736b1c12b313813526d1092951cb1c838d1ba1b729938d0000c821121834a1c11e11b038d1c10000c80c320c21821115e17118a36b36b0000c00c826a1351362700f70f62af1003712f82780b82941c004e1f52f91000000b72742801be18e2b32f800021920c2f837137e0b83923941e337100021221121820c37f37e1f037e0000c80d30c21151b01ba1b72f82f80000d10c03923941b211500009409824711700021221821921120c0c20d30b20b308f3070b00b11171152ac0f00f226626600021b21221d0bc,
0x18a18416118400021221d21831230f13f30f00021a0c321221821921120c0c20d30bd0800872270750e93af0be0160e204b2340090053ab2662460b00b13792ac0f00f21173920870003920951f339200037109a2481351f329f17c17127b35b1f300009c2b329f0000c234a21d2180b81ba29f1b71f31f238b1f30000c82b932c27b0b41201d21cf0f72e527015827b00037d1260b412011b37117c17124a35b39432c3710000b71713611710000c320c2182110c82b32761d71812ca1582703710f71be27b24a0b73710000c811b14131211b0002b90b735b1622761372e831639412624a1260000c80c320c2182112b32c91d713624827600021a21821b0d318118019c35628816a1620000c821121834a17d18e16235b35b0000c221821121920c09837d1002b90b72743943922e81c21be1372762b31681843920000531e32993941c239400021221b21831215715430e30e00021a34a21121831131213d3120000d321a2112180b41001221581563111000000c20b81ba2991b737e37d,
0xd30d10c025524a1912a21161cf25a11a11d11c2d337f00032911602f1160000c82110d10c321221820c1d709a3293271ee1ac1d837f1ee0000d30c02ac0f92a22a20000c20d10c02ac0fb0f82672670000d10c00c82ac0f80f628b2a20000b00d10c334a21d2181170952481351362ca2c813d11913e31008f0000b120c2110b02192182122ac2ac0002460b10b10002460b00b000008f2462460000c80d10c30f40f528a28b10728a0000d10c021a21821b1901643561f50001f509517e17f2a209a29f26c1371381351d21fa2f329f0000c20d10c80c337e3312991051060fb2981ac2a21040f429528e28a1eb1ee1963302a20002482a21351e22b32a20000d30c00c820c2182110d10c31f91b32ba32913d13c13a1d71e22e62f333113530f24a1191902c83310000d30c20c00c820c2182110d10c309827437e1901912792841b30fb0f50f829c1d71ac3271f50000c80c320c2182110661f52ba32933113d13c1d71e22f313513e2c92c818819701f3310000c80c020c21921121817c,
0x2a0870eb0ed27f2041ff0d427f0002460d32190c820c0c02122ac0b00c20c30d10ef0f528a0a40a52842831940fc35307602a0870eb0ed27f2041ff0d428a0000c00d30c80d10c32ac0b10b02462740b83501652a209f2c91040f40f528a2812752841941071f818909b09d2810000b10b028011229b1eb3332b61f82b814014d14e2711f80000b12460b00c20d12ac10b28025a2b32c809b1891882812c910813613c1492840fb10e26b2c900013713525a25a0000c80c320c2182111d709909f09f0000c20d12ac0b029d10b11211128b28f0fb28529c19c1e532e10b00021820c21121921235034e34f19a3500000d10c021820c21919019316434e19300013a1372ca2ca0000c80d10c037f37e1af1b232708f0001e31dd32737f0002ac2460b021221821921120c17e17f1f51ee29e28a2a208f0b20b309030724837f2d325a1e31dd32729e0000c80d30d10c011a11d11c2d32d30000c00d321a21821b19116535629e0000c00c80b12460b029d25a29e10c11a09210c0000b00b10c8,
0x2a19419a0870eb2772842790fb1ac0b804e37e29f32d1b529f00020c0c30c20d132e3191ac1b529c1ac0000d32460b02ac20c0c30c20d11080f21070a40a52781122822770fb29532e3191ac1b529c2770000b10b00b81e12952b31dc25a2950000b10b02782890b837e08e27229316f0d42af04b2780002460d30d12ac0b10b00c21221080fc2782830b80fb37e1ba2951b73321da29c1da0000c20d10b00c82ac0d32840fb37d2782b90f70b412011b27030e1221220000c20d10b00c82ac0d327f0fb1ff2793912782b90b40011eb0f712011b27030e1220010000da0010050010000da22f2280e10da0000c20d102a00522a0870e90ed20435d0050000b00c30c820c0c02120b837d04e37e0761eb02a00100508739108e39100024620c0d32ac0b10b00c21080f20a40a51eb0fc2780b837e2951ba1b733229c1da1ff0000c30c80c02ac0b021821221920c07602a0870eb0ed27208e37e0170b832e3821eb1eb0002460d30c820c0c02122ac0b00c20c30d12842830f20fc0a40a5076,
0x29e0b10b024624b2bb0f80f62a229f17b24911f32a1d02f12f31f21ec13432c2f22641a31591092d527e19d2a20000d30c00c82ac29e2460b10b00c20d111a24b2bb0f80f90f617b09132a10426413404f2f32651d011f3272f11ec09100021221821921120c29e0d10d32ac0c00c82460b10b008f2c80b20b32662553071300a40b832c0b72d30f80f90f62a21df1a31a111a0911ee1042f226414104f2dc26514b14b00021a2110d30c30c80c02ac29e21821221920c24b2d31a31a135a32b16a07602a0870eb0ed27308e0173821f02d30002ac21a2112180d30c30c80c021221920c29e0f62a22491a31a135a32b16a1df07638202a0870ed08e31b1df0000d10c00c82ac0f80f625129f0000b029e0d10c021a21b2181172b413913a1372c811c14330d2c80000b029e0d10c021a21b21809810d24708f2b413913a1372c811c14330d18400018429e29e0000b029e09810d24719308f29f29e0000d10c22ac0b10b024620c2192182120c00c80c32810b71912a228a0011da076354353,
0x21921120c0b12460b029e0c00c80c32ac1870b20b33071302bb24811a0f424909e00009a09c0a217b09e17b00018535835800021221821921120c2460b00b129e0c00c80c32ac1870b20b330713024a1852bb24811a0f424917b0000b029e1172b42b313718700029e0b832c0b735809c09e09e0000d10c321221d21817b15f1873583580000d10c334a21d2181cf1d21d132918118219938926c1840a218515f3590a200029e0a209e0a20000b209526c26c0000b00b10c80d10c32ac2460940b313024a1921852481040f40f528c2a31051840000d10c021a21821b1e31b23893890001842c82c800014b09a2c82c80000c00d121b21821a2c81cf1d21d137f3273891b22c800021221821921120c0b12460b02c80b20b33071300912c80000911160910000b00b12462ac0d10c229e0c30c80c00d32a211d11c29f2510f427a17b32a1d310c29c1051060fb2a12651d01081162641821342541160001f21ec10c3271d010c0000b12460b00d10c32ac2510920f52510000c00c82ac0c20d1,
0x2b31a31372cd1b30000b029e2ec1172b31371352cf2cb1491512ea15600021221821921120c0b12460b00c00c20d129e0b20b32553071300532ec11c11f2cf2ec0002ee2ed2ec1562ec00021221821921120c0b124629e0c02ac0c20d10b018732b0b20b32553071300b832c1a12d624b2cf0f811f25624b0000c80d30d10c011a11d11c2d62d42ed1512d60000c821221821921120c0b124629e0c00d10c32ac0b01d71dd33432a1f21ec3552900b23071302bb24811c0f525629000029e2460c80d10c32ac0b01172b41372ca2761991040f40f529028c29711029000029e0b30b42b42ea14335500021821921d0c20d11971921671953551920000c00c81dd1af37e1dd0000c80d10c32ac2460b029e09e1480b22b31371381352d12481821040f40f53291e71e92a41072a31e811329706632818028e1960182bc1a21402cc28e0000b011211329628d1f41803281130000c80d10c32ac0b10b02460940b31302552481e30531040f40f529826425610704f1482a32ef1e8148000212218,
0x21921a20c2120b10b02180c30c20d32ac24635c1961a234d3790f00f22880f200015f24a24a00029e0b10b021121820c0c30c821b21a1b319827417b18035609d1d73292521172b31872ca1381351e71e92cf2ea0b80661fa24a0b41452cd07f19f2cc1401542d22fc13c1e82eb24a0001dc0b41452ea2ea00021821d34a0d10c21dc11f1493101dc0000c30c80c034a21d21821220c2ac2ea1201511410763102e902a1dc0873870eb08e0ed0ec2451dc00021221821921120c0c20b10b02460c30d10c02ac29e0b20b32553071301d82492cf13111f2522561050f50f82862520000b00c30c00c80c20d12ac29e11a11c2492560f40f60fb28624900021221821921120c0b124629e0c00d10c32ac0b028e1dd33409d0b20b32553071301e52bb24811c0f525609d0000b029e1172b42ca09d0000b00b109827409f09b09d2740000d10c315f35835015f0000b10b01b309827409f09b09d1b30000b10d30c00b029e17b29028e3281d91db24b1560b81f206637e24a3291b30b30b433e117,
0x2ac26e2870f90f626f28700029e2462872861062870000d30c014411d30e30e0000c20d10c02ac29e0fb0f82860fb0000c80d10c32ac2460f40f526e26f10726e00021221821921120c2460c32ac0b10d10c00b029e0b20b32553071302481040f52641342d111c2561e31e53342bd0002cc21221120c0c32ac0b10b029e0c80c02460c20d121d21921809809a17d1d013d0b20b33071302481040f40f526413404f2d12c011a11c25c26f10726e1312bd1e51ef1b51ec38813d0000b02cc29e1170961351362e402f1d32e513d13a2dd19818005e13d0002cc1d01cf3421d00002c81922cc2cc00024a0b71852cc2cc0002cc09817b2cc00021121820c0c30c82cc1d709b29009d1982cc00021221821921120c0b12460b029e0c20d12cc0b20b310d25530713028e0b81d832c2492ec0532cf2d01db13111f3282ee1981801582d22cc0000b00c820c0c021234a21d21829e0c31172b31371381352cf2cd0b41201511410762cb3102cc02a19819e0870ec0f20ed2c62c70a41fd2cc00021b,
0x2481040f426413404f0ad2542d12c026510611a1d50f929226e1a51a201f2912de1ec10a15325e2650000c80c320c2182112cc17a15e15e00013d0fb25613d0002561442560000b02460b120c2112192182121491170b330713014414400029e13e14430d2cf14514914c14900021a21b21813913a14330d30d0000d10c313613e11930f13e0002560b23342560003341e33340002cc28717d1e31e30002ac2462cc34a21d2180c30c80c021221920c29e0992872b41dd2e31381352482cf2d10ef18d18f0a42cd0b415111b31007635302a0870ec0ed2c628700029e0d30c00c82ac13913730e2e326e1dd27a0f90f626f2870002cc29e0c20d11b22b413913730e28717d18f09932c3340b81b537e3340002cc0b10b01172472560b317d2552bd1d82560000d10c32ac0f50fb0fb0000c00c20d129e11c11f2cf1440000b02cc29e0d10c31170961351362862b41dd1b22e313e11930f1e30000d10c01e31b237e1b200013930e28626e2870fb2860000d10c011c14330f2860000d30c00c8,
0x35907638202a0870ed08e31b3240a41fd34a00021221821921120c29e15e0d10c32ac0d30c00c80b119209a0b024614813a1170b32553071302482bb1040f511d11a26424c26e1341e513125425710625400015e2cc19229e0b20961351362b52b42e413a1ed2e513a00015e09a1921481b20b22b514800009809a09a0002cc09a17d1d01d51d209a0000b024619215e29e2ac0c00d10c31b50f50f824827a1d21d13892b50b20901d200015e2cc29e1d50b213e0961d500021221821921120c0d10c015e29e2460b10b01170b330713011c2482d11041342641d500021221821120c0c32ac0b10b019229e15e2460c00c80c20d121a21924c02f1170b32663071302481040f426413404f2542d12c010611a1d526e13125d1b51ea37b1b500015e2cc29e0b20961351362e402f1d32e538913a2b402f0000fb1921920002cc15e29e13d0fb14425624c09809a17d1d02650b20961351362862e42b402f1d33890fb00021221821921120c0c30b10b02460c80d30c02ac15e29e1170b3307130,
0x10d0d124730e30d24700010d30e0c00d111c0d100009a10d29e2b410d0002cc09a1b209a0000c30b02cc09a1922752cc00013e2ac0c30d10f50c300013e15e09924813e00024730e13e13e0002cc0b009a2472470002cc09a10d10d0002cc09a15e0990990002cc17d1db2cc0000b009a29e2460b11920fb2cc15e30e0d10c20c020c2112192182121d50961170b32553071300b81d811c11f32e2d118e19c13432d2641db10410832a2672980531db00030e15e2cc29e0b213e0960960002cc30e17d24c30e0000b019209a29e15e0d10d30c00c82ac09910d2472b51b22b413913730e26e27a0f80f90f626f30e00021121820c0c30c834a1d724c24c0000c80c00d315e29e0b02460b120c21121921821209a2ac0d10c319213a1b22b524c0b20b30f50f825530713024f05311d11a2f724c00009a0b10b02cc0fb29e13a1170b32550b832c18e19c32b32a1db13a0000c315e29e09a20c2192120c00c821821d34a2cc0fb2541dd07e1e21e032c0b719c35b]

def ψ7 : ∀ v, v < 24 → (Tm 0x1093).testBit v = true → v < 5 ∨ (7 ≤ v ∧ (0x1093 : Nat).testBit (v - 7) = true) := by decide
def ψ8 : ∀ v, v < 24 → (Rm 0x1093).testBit v = true → 5 ≤ v ∧ ¬ (7 ≤ v ∧ (0x1093 : Nat).testBit (v - 7) = true) := by decide
def τ8 : α4 0x1093 δ3 β4 β5 δ4 = true := by decide +kernel
def τ9 : τ 12 12 4095 255 1318 50 (Θ ν5 δ3 β4 β5 δ4) (Φ δ3 β4 β5 δ4) κ4 = true := by
  decide +kernel

-- params: depth 12 tokBits 12 tokMask 4095 perChunkM1 255 steps 484 chainFuel 137 nfixed 1179
def ν6 : Nat := 0x20000000002027000000000000000000000000000000000000000000000000000000000001111600000000000000000000000000000000000000000000000000000000000000fc00000000000000000000000000000000000000000000000000000000000000a80003fffffffffffffffffffffffffffffffffff
def δ5 : List Nat := [0x7,0xb,0x13,0xd,0x15,0x19,0x100082,0x4402,0x100084,0x4404,0x100088,0x4408,0x100090,0x4410]
def β6 : List Nat := [0x40920,0x400920,0x42120,0x82120,0x48120,0x408120,0x480120,0x9220,0x81220,0x801220,0x208220,0x210220,0x810220,0x210820,0x410820,0x810820,0x240820,0x49020,0x409020,0x841020,0x481020,0x92020,0x812020,0x842020,0x248020,0x490020,0x40940,0x400940,0x42140,0x82140,0x48140,0x408140,0x480140,0x9240,0x81240,0x801240,0x208240,0x90240,0x210240,0x810240,0x210840,0x410840,0x240840,0x840840,0x49040,0x409040,0x841040,0x481040,0x92040,0x842040,0x248040,0x490040]
def β7 : List Nat := [0x63,0x65,0x69,0x71,0x8a2,0x100a2,0x4000a2,0x8000a2,0x1122,0x40222,0x1822,0x80822,0x5022,0x201022,0x44022,0x804022,0xc0022,0x880022,0x1442,0x40442,0x800442,0x3042,0x11042,0x201042,0xa042,0x402042,0xc0042,0x440042,0x280042,0x600042,0x382,0x10182,0x800182,0xa82,0x400282,0x8882,0x18082,0x808082,0xc00082,0x1502,0x201102,0x40602,0x22202,0x60202,0x1c02,0x80c02,0xc0402,0x880402,0x3802,0x7002,0x15002,0xe002,0x2a002,0x602002,0x54002,0x444002,0xa8002,0x2a0002,0x100a4,0x324,0x1124,0x10124,0x800124,0xa24,0x40224,0x1824,0x804024,0xc0024,0x10144,0x40444,0x800444,0x100844,0x201044,0xa044,0x18044,0x808044,0x50044,0xc0044,0x440044,0x280044,0x500044,0x384,0x10184,0x800184,0xa84,0x400284,0x8884,0x18084,0x808084,0xc00084,0x704,0x20304,0x1504,0x800504,0x11104,0x201104,0x30104,0xa00104,0xe04,0x40604,0x2a04,0x402204,0x60204,0x440204,0xc0404,0x3804,0x101804,0x180804,0x7004,0x111004,0xe004,0x406004,0x1c004,0x80c004,0x54004,0x444004,0xc04004,0x38004,0x888004,0x150004,0xe0004,0x1c0004,0x540004,0x700004,0xe00004,0x100a8,0x328,0x1128,0x10128,0x800128,0xa28,0x40228,0x400228,0x1828,0x8828,0x80828,0x100828,0x5028,0x11028,0x44028,0x804028,0x18028,0x808028,0x110028,0xc0028,0x880028,0xc00028,0x348,0x10148,0x800148,0xa48,0x400248,0x1448,0x40448,0x800448,0x8848,0x100848,0x3048,0x11048,0x201048,0xa048,0x402048,0x18048,0x808048,0x50048,0x110048,0x440048,0xc00048,0x800188,0xa88,0x400288,0x808088,0xc00088,0x708,0x20308,0x1508,0x800508,0x11108,0x201108,0x30108,0x220108,0xa00108,0xe08,0x40608,0x2a08,0x22208,0x402208,0x60208,0x1c08,0x80c08,0xc0408,0x880408,0x101808,0xa808,0x180808,0x7008,0x203008,0x15008,0x111008,0x301008,0xe008,0x406008,0x2a008,0x222008,0x1c008,0x80c008,0x54008,0x444008,0xc04008,0x38008,0xa8008,0x70008,0x150008,0xe0008,0x2a0008,0x1c0008,0x540008,0x380008,0x700008,0xe00008,0x1070,0x40070,0x100b0,0x4000b0,0x330,0x1130,0x800130,0xa30,0x40230,0x400230,0x1830,0x80830,0x5030,0x11030,0x44030,0x804030,0x808030,0x50030,0xc0030,0x880030,0x350,0x10150,0xa50,0x400250,0x1450,0x40450,0x8850,0x100850,0x3050,0x11050,0x201050,0xa050,0x402050,0x18050,0x808050,0x50050,0x110050,0xc0050,0x440050,0x500050,0xc00050,0x10190,0x400290,0x18090,0xc00090,0x710,0x20310,0x1510,0x11110,0x201110,0x30110,0x220110,0xe10,0x40610,0x2a10,0x22210,0x402210,0x60210,0x440210,0x1c10,0x80c10,0xc0410,0x880410,0x3810,0x101810,0xa810,0x88810,0x180810,0x7010,0x203010,0x15010,0x111010,0x301010,0xe010,0x406010,0x2a010,0x222010,0x602010,0x1c010,0x80c010,0x54010,0x444010,0xc04010,0x38010,0xa8010,0x888010,0x70010,0x150010,0xe0010,0x2a0010,0x1c0010,0x540010,0x380010,0x700010,0x360,0x40260,0x1860,0x18060,0x50060,0xc0060,0x440060,0xc00060,0x3a0,0x101a0,0x8001a0,0xaa0,0x88a0,0x180a0,0x8080a0,0x1100a0,0xc000a0,0x720,0x20320,0x1520,0x800520,0x11120,0x201120,0x30120,0x220120,0xa00120,0x40620,0x2a20,0x402220,0x60220,0x440220,0xc0420,0x101820,0xa820,0x88820,0x180820,0x203020,0x301020,0x1c020,0x80c020,0x54020,0x444020,0x38020,0x888020,0x70020,0x2a0020,0x1c0020,0x540020,0x380020,0x700020,0xe00020,0x101c0,0xac0,0x4002c0,0x5000c0,0x740,0x20340,0x1540,0x11140,0x201140,0xa00140,0x402240,0x60240,0x440240,0xc0440,0x3840,0x101840,0xa840,0x88840,0x180840,0x203040,0x15040,0x111040,0x406040,0x602040,0x54040,0x444040,0xc04040,0xa8040,0x888040,0x70040,0x150040,0x540040,0xa80040,0x700040,0xe00040]
def δ6 : List Nat := [0x9e,0x11e,0x21e,0x41e,0x81e,0x101e,0x1001e,0x10001e,0x80001e,0x10010e,0x10020e,0x80020e,0x1080e,0x80080e,0x90000e,0x100116,0x1216,0x10816,0x900016,0x408026,0x4906,0x40906,0x400906,0x102106,0x108106,0x801206,0x104206,0x810206,0x900206,0x410406,0x410806,0x810806,0x820806,0x240806,0x840806,0x841006,0x92006,0x15a,0x25a,0x91a,0x411a,0x4011a,0x8011a,0x10011a,0x40011a,0x121a,0x421a,0x821a,0x1021a,0x10021a,0x80021a,0x481a,0x10801a,0x40801a,0x41001a,0x90001a,0x1202a,0x10402a,0x10802a,0x10014a,0x8024a,0x10024a,0x4090a,0x40090a,0x10210a,0x10410a,0x4810a,0x10810a,0x40810a,0x48010a,0x920a,0x8120a,0x80120a,0x8420a,0x10420a,0x10820a,0x20820a,0x9020a,0x81020a,0x90020a,0x10840a,0x41040a,0x41080a,0x81080a,0x84080a,0x40900a,0x84100a,0x48100a,0x81200a,0x84200a,0x90200a,0x92000a,0x952,0x100152,0x4912,0x40912,0x400912,0x82112,0x102112,0x84112,0x104112,0x48112,0x108112,0x408112,0x480112,0x9212,0x81212,0x801212,0x108212,0x208212,0x90212,0x810212,0x900212,0x12412,0x108412,0x410812,0x810812,0x49012,0x841012,0x812012,0x108122,0x108222,0x900222,0x12422,0x102422,0x108422,0x210422,0x120422,0x420422,0x124022,0x104142,0x108142,0x104242,0x900242,0x120442,0xdc,0x15c,0x49c,0x109c,0x409c,0x4009c,0x91c,0x411c,0x40011c,0x121c,0x94c,0x80024c,0x2108c,0x4108c,0x8108c,0x490c,0x4090c,0x40090c,0x10210c,0x10410c,0x4810c,0x10810c,0x40810c,0x920c,0x80120c,0x10820c,0x20820c,0x81020c,0x21094,0x41094,0x81094,0x42094,0x82094,0x84094,0x4914,0x40914,0x400914,0x48114,0x801214,0x810214,0x900214,0x24a4,0x204a4,0x2004a4,0x410a4,0x810a4,0x820a4,0x840a4,0x2400a4,0x108124,0x108424,0x408424,0x210424,0x120424,0x204c4,0x210c4,0x810c4,0x2400c4,0x4944,0x104144,0x108144,0x104244,0x108444,0x124044,0x20b8,0x40b8,0x938,0x8138,0x8238,0x800238,0x4d8,0x40d8,0x200d8,0x800d8,0x2000d8,0x958,0x2158,0x80158,0x800258,0x2498,0x20498,0x200498,0x21098,0x41098,0x81098,0x42098,0x82098,0x84098,0x204098,0x240098,0x4918,0x40918,0x400918,0x42118,0x82118,0x84118,0x48118,0x108118,0x408118,0x480118,0x801218,0x84218,0x204218,0x108218,0x208218,0x210218,0x810218,0x408418,0x210818,0x840818,0x812018,0x200e8,0x2000e8,0x24a8,0x204a8,0x2004a8,0x210a8,0x410a8,0x810a8,0x240a8,0x2040a8,0x4928,0x102128,0x104128,0x108128,0x102428,0x108428,0x408428,0x210428,0x410428,0x120428,0x124028,0x24c8,0x204c8,0x2004c8,0x820c8,0x240c8,0x840c8,0x2040c8,0x4948,0x102148,0x104148,0x84248,0x108248,0x900248,0x204848,0x2000f0,0x24b0,0x204b0,0x2004b0,0x410b0,0x240b0,0x840b0,0x2040b0,0x2400b0,0x108130,0x900230,0x12430,0x108430,0x408430,0x410430,0x24d0,0x204d0,0x2004d0,0x210d0,0x410d0,0x420d0,0x240d0,0x840d0,0x2040d0,0x2400d0,0x104150,0x104250,0x108250,0x120450,0x820850,0x204e0,0x240e0,0x104260,0x102460,0x120460,0x420460,0x24860,0x124060]
def κ5 : List Nat := [
0x900700203002f00305405300f04702106706404002208407e03d08508104b07a05d08808707807606b04425925a25b0d80da2542582622640e40a324d3b22450c30c524b2392520b825400005d00c06206101503e0390112362440b424500006201506906105403e03904904401106806604d04e04603b05905203123d09f2212442450b40b524d22523f3b124d00002201f07e07b00d08107901d0b90bb22e22100006100c08707a05d07e07b00d2362390bb23d00006401f06505e02702d02501d0a33b20bc0bd22d09f0a10a300003b00604203007506c03a07406d03122123a23d23e3b23b200006003c06706404001d00702301404b04702104c04902b08407f03e07c07a00502a02600c0c20ca22c24124209f0c70c92342350a10a30a300006b04406f04807607304c02a02600c0d20e10e525a0e100004f2760aa0aa0000a90a50a80a70a40a608f09209827627600008b08c0a90a900008a08c0a80a800008908c0a60a600008a08b0a70a700008908b0a50a500008908a0a40a4,
0x13813d32e32e00002600102d02501d27605705001e0aa0eb10510a2ee0eb00007726e0580730a90a60a51e91e62ac0dd00003702f02a02600c03302e00b0a814614431931900005802d02605705001e0aa0a518b18817a2b924a00005802602d05705001e0aa0a61e61d71e32dc26b0000a90a50a80a70a40a60930992770ec00006c06a00227608607b0510aa0ec1082f02f000008806c26e08207b0270a518d17d2c40df00007306e08207d0290a508826e2c82c918d2c800003100403502e0160193823850af38200007206f02204702104d08508104b07306e02908407d03c07e07b00d03f02600104e04603b05a05804106502706405e01f03703602c02402d02501d03502e0160e10d12540df26426e26f0db0dd0d526b25326027122b24d0bd0bc24a24622322d3ae26e00000300100900700203c0390083b222022822b0b222b00000600503002f00303102e00409f2202312323ad22000006e00807206b01e04b0470210cd0d12640d100000e00502a02606100c05e027065060029,
0x3981cf1d33a21cf0000aa0a90a50a80a70a40a604f0ae09227d0ac1c400002c02403703602d03502e0162102153a421500002600102d02501d05705001e1c41eb1ed3981eb00006c00208807906a08607b0513a31c51ec1ee39939900007503a07006c01203e0380102171fc1fa3a33a300005701f08607b0510aa0a608508104b08808007104a0430162e22e62172143a521700000300200102101d00727608806c26e08607b0510aa0a63641040df0dd1d62c810912a1ea1d92e612a00007302602d05705101f0aa0720a600908106e06b0080a908207b0270a50032ac1d71e32e22ab1d81893592c417912a0000530090a80a70a40a90a608607b0510aa0a504f00307a18217c27d2a72c50ac1d617b09209a0981d60000a50a80a70a405802602d01d00727602105305705101f0a900906c26e06e06b0080a633427c1e61d71e326b1092c818118217c3641d81d92d636400003702f02a02600c03302e00b32e0920980ec14612a14433433400004f02600102d02501d05705001e0ac120,
0xd02630d000004f0b00981c40b000007505a07807706906003c06706404002302101405b04705405300f08407f03e04c04902b04804500d08808007126e07a00108107901d2760a90a50a80a70a40a604f2722740dc0e42632652620e30e20d426d33510610b33427c26b1f40b01eb1f400005705001e0aa0a602a00c03702f02603302e00b2153a22dc1f21f43a11f40000090070030020012760530aa0a90a50a80a70a40a604f2f012a3a71071042c833418227c33527d0b03a233500004f07306e0290a405400f05b05304704804300b0ac16129412d15015133533500026e07505a07807706906705c03813616016133616100002101d00727605300908607b0510aa0a90a60a507a0df3a71c41cf0981092c818217c2c52a717b09a0993a700004f0730a90a60a507505a07807706906705c0380b03a22ac21d21f3a73a700005a04105805402a03d03800b2192093a23a20000730720a90a608108207b0270a500305705001e02a04103d03800b3992ac1eb2152ab1892c41791c4099,
0x1e04203704103f02c07526e05905603522a0c122f22d0b60b724c2482263b40d800006505e08207b04c0450270870850680d80d90d72730d900002201f04804507e07b00d08508104b0d30d40d526f0d500002a02606105d00c06505e02725a25b0d825a00002d02607206b0570500aa06c26e07806905805402a07707505a04003901e06405e02201f00d0a506118817a2ba2b917d1c01ac1be2b82fc2c22bc0f32b900004203003b03a0060590520310aa11110f2fc2fc00004003907206b01e08807906a07506c03a08207b0270c10b60b723023e0be0c100002100708107901d08207d02922c22e0c10c100002d02502100708107901d08207d02922a33422d22c22e0c122900007a07900300202602500108207b02722a2282290be22a00004003907206b01e08807906a07506c03a08207b0273340b60b723023e0be33400002a02606105d00c05e02706506002907006c01226e04b04702104c04902b25a25b0d80da25d2640e226400003c00803e01104003901e0230210140cc0ce,
0x3b04e04d04203102e0043513501761a41bb36f0b300000e00506105d00c06505f02819519816537d16500003d03800b0b00a907206f0220a507526e3502cb18c1ef00000600503002f00303102e0040b01c61ef1f03911c600000600500301301000416419336e0b400005701e0560170550500110aa0a602402301c2dc3a82d820b2d800001900e0560500170aa0ab0f82f81b700003703602d02c02403502e0161b71b23851b200004603b04e0590520312602253b124f00007206f02202a02600c05405300f07306e0292510c42352400c025100007505a07807706906706404024f2510ca25100004003907206b01e07707505a0b80b60b73af24f0b800007707505a0b40b83af24f0b800006e00807606b04404b0470210b30b82420b800003c00803e0390110230210140b20b42410b400026e06c03a07507103f05605101822623e2493af3af00004003907206b01e07705a04203704103f02c07526e0590560350b60b724f24c2482263b40d700005804f02d02501d04003907206b,
0x2a02600c19716519700003502e0160b005001705605101803002f0033a43a83a91f03a900005701e0aa0a60560500170b002402301c01b02b0280130d41f32dc3a821520b1ce39a1f300006105d00c05c0b01c71f338f1f300003d03800b0b00a905605101807507104102c03f07306d0280d43501c63a92132121d039d0d400003501602e03f36d38536c17136d00003000306605d02f04e04d04204a04501805c03f19419a1bb38b36d17136d00005701e0aa0a605605001702402301c02b02801303d03800b04b03602e0b00a903000306605d02f04e04d04204a04501805c03f2dc3a821520b39a1d03500b321634519419a1bb38b36d1710d400005701e0aa0560500172760b002402301c01901502b02801301b0a90a50a80a70a40a606105d00e00c00505f05c0040992772a12d32dc3a82d809021520b0b10fb39a1ce24927b14512214232824900006906105406301605c01b1ad0b238736d16f24900000e0150130100040b00a917e18334c0b200004804303d03800b0b00a9046,
0x3ab36d36d00003800b0b00a904705202005705101f0aa03b03a00604003d0220a61973500b31cd36b3ab36136d1c634f2e82e21b710f2eb2e800004d04b03603302e00b0b004204103703000306605d02f08207b0270a906305c01607c00508808007107a07306d02821521634f1b919419a3673871961b616737e34f00005001e08d08908e04d04b0360150570520200aa08307d03207c03b08407e03d0a62d32dc2d80e62160fb2f33ac0fa0f92ec36d00004107526e08d08b08e03b07306d02818a18c0e817f37e36100005905203105f05c0040b006806604d3ab3a021b3ab00003b04107507306d02800307a07e07b00d05705001e0aa0a602401c04d04b07026e01508207f02b03102e0040b00a90360340233ad36d17f18a18c37e1641673611c62d32dc2d821520b2160ff0fb36b34d1ef1b036b0000570520200130100040b002402301c39b39020b39b00008807108102408007206d0202142111d139c1d100007507104103f02c07306d0282131d021239d1d000036d1f336d000,
0x34a2041c91cc2e62e01152e000000805b05304704404a04301604d04b03601908307d0320040b00a90a80a703b07c08407e03d0a41443312fd3481a834a3863ab2160af0f93ac2ff0fa12b12c29934a00005b04e07707505a0490430100b00a907206b01e0a50233313611bd1be3ab3532ba1863310000a603c03900803e0380100b00a904e04603b05b05304707026e07606b0440a529f3583521141a81872bb33100007507103f04e07604406e06b0080a604704600a2131d42de2d611314400002a02606105d00e00c00506505f02814414512214233112200005802a06906105406505f02806305c0160191ac1ad37d3750af37d00001b0b00a90a505705001e0aa0a602402301c03102e0041d01d11ce2e80992a12dc20b35a3ad24935a00005300f05802a06906105408d08b08e01506505f0280490430100b003e0390110a904e04603b36d0b31a61ac1ad38e0e818337d35335a1a435a00004306306001a05b05a04e01c01b01503e0380100b00a934638e1bd1a935238e0000471cd,
0xe621120b0ff0fb2f30ab2f71102e61871cd3ab2160f93ac2d50fa1132cd1bd31d2ad1672d800007606f04804500d0a507006c0122cd2bd0b41a02cd00000f08d08b08e0490430100b00a907026e02307206f0220a50b31cc2890e831d1bd3531871862cb1870000560570aa0a501902402301c0550520132af2b00af1ae37a31d0000430aa0a50a40a604f08d08a08e0380b00a90a80a704d04204603b04e0590520313461bd27d0ac2fd0e72893021bb1a417637f28900005b05a04e07526e0490430100b00a80720a402315f13431d28912f28900005304706906805b05a04e08407d03c0a907c00507a05f05c0041a81bf1bd36a1961673701bd00007507103f04e03a07606b04408607b0510aa0a608507c0462131d41ca2de2e61152e60000b00a80a70a40a90a505001e27608d08908e08108002402301c07026e01505705202001905905603503403001204b04702100900f08607b0510aa04804500d0a608507c0460992772a12d32dc2d80900e621120b0ff0fb2f30ab2f7110122,
0x32410c1082e514420a2e10fc1182fa14400008d08b08e00307a08607b0510aa0a51440e81641673472c514400008707a06605d02f07b0a90a60a503102e00400600500334e19b19a2a836f19314400005f0040b00a906305c01601934e3750af34e00004305c0b00a906906805b3463471bf34700005405300f00c06e00807606b0440a60470570520200aa3240fa2021c72d62de1440f12f332400004f05705001e0aa02d02508107902101d08207b0270a806c06a06e06b0080a40090070022760ac09028e13d13e13c32413b09128c10732400001903502e01607a00c04f05705001e08102101d0aa0a608607b0510a808807906c06a06e06b0080a40090070022761c43a90b139b35a3ae2e01972d81c61c81c70fa0ac09028e13e13c28832510c13b09128c10728800000b0b00a90a80a70ec3001220fa00005001e08d08908e08108002402301c07026e01505705202001905905603503403001204d04b03603b08307d03203c03900807c04704600a0860aa0a90a60a507a2d32dc2d8,
0x520200aa0ee10d2f311b00008d08b08e1bf0e811834734700006605d02f03100403502e01601934e19a36f3740af1bf00003502e04a04306305c0160b006806604d3a43a53a621b3a600008808108002406d02007a04003907206b01e0a626e07507103f0560510180aa21421139c1c82db2dd10111d2fa30900005804107707505a04a01601907306d02803a08108002407a07206b01e08807906c06a00227606105401c01b01505f05c0040b006405e01f0780700620490440110a608d08b08e03d03806906805b06605d02f04804303302e00b0a704e04d04221921d21c3a50b11d039d1ca1442111c82dd10c1083240ec0fa12220a2063a02e311b2d711f3253470e836134e30a1bf19a30b30915e11f00008707a06605d02f0860830590aa0a511834e19b19a2d132500000307a08607b0510aa0a51641672c511800004f27605705001e08607b0510aa0a408107901d0ac09009128e29213e32400008807906c06a00227608202706906105407e07b00d0a602c02a01b0560510180aa,
0x8107901d05a05804108207b0270a73500fa0ac09009128e28013d13e1ba31828000003502e01611f1d03ae21e00004804300b0a906906805b05f05c0040b036a2cd11535121e3923a02b211500001c01b01506906105401301005f05c0040b020620a3903a02b211500004e04703d03800b0b008407d03c0a905405300f17616d35036a20236a00007c0460850570520200aa1150f72f30f70000570520200aa08503502e01601b03d03800b0b00a904a0450180a503f1b72f30f72b23ae1ce0f23502bf1712b200008b08d08908e0450a50e80e62b22b20000a90a50a80a70a40a608705d07c07a00505f05c00432427e09314712414332827e00007900127600307a07e07b00d0a510611b1441641672be36100007e07b00d0a503002f00600500303102e00419b2be19419336f14400008705d07c07a00505f05c00419b19637019b00007507104103f02c07306d02808207b0270a603a21321239d2e51ca3250000570510aa02201f00d0a60690610542e22df20a2e200000e00c005057,
0xd00a12200a222000002a02600c05e02706506002900301401200905405300f04c04902b08508104b06706404007506c03a26e2702350bd0bf16423b2402800c724b0f70ca23e2d424f25f0d02200a22d400005805402a2700d50d925a2680d024f24f00002c01b05805402a04904401106206101501400f06405e01f00e05905203108d08b08e27006605d02f06301605f05c00401925e0d50d925a2672680d00cf2662610d62d40b13a61da3b10e838219a3873830af2d40000150130100b000c08d08c08e03100403502e01627005605001a00804a0440170a608500f0570520200aa1153a61de3901cc1c70e93ad3ae1c22da2d42d91d536a2cd1b70f02f32d40000190800570520200aa0ab0f52f31c200001c0150130100040b001b0590560352702063093901ce3b41c211528811500007006c01226e04904401127025d0cf2200a225e00002f00304203a03027025825e0d02700000420410370d50d925a2700d027000003d03800b0b00a904f27605705001e0510aa0a50a402d025,
0x1000402402307107001c07206b01e0a50af3811ae1af2ba2ba00003d03800b08c06105d00e00c0050b00a90a80a705f05c00408d08a08e3933000e91451422fd3280e714500007a03702603000306605d02f03d03804e04208d08c08e04804300b01908507c04603502e0162700b007b0a904d04b03606c07206b01e0a616719919419a3973503931bb0e93513630b12003a434b2161c61cb2dd39700001301003102e0042700b003001203602306606203402200d06405e01f0a606139e39f1f920d20e2df2e30fd36300001301003102e2700040b003403001201c01b06206101501906305e0180a91e039739e39f3431f92062070af36339700000f00e00a27001605806906105401906002906505e02706705c0380b001301000402302101406c07507103f02201f00d0730a90a60a502a0b11fd3a934420920a0af3973693663563811a71cb1b52bc2ac0fc39700008d08c08e06106705c0380b00e91e03971e000008508104b04e06706404024b2250ca0a200007506c03a26e27025f,
0x5603527008d08b08e07a08807906a27624b24e0c43092350bf23b3901cc1c71ce3b40e822216727e2d410c22200000827604700904a0430160190a50a40a60040b00a90a80a700600500327734809016d16838609a0af2782ff14022200003102e04106506002907607304c01401200908508104b04e05b05304707206f02204904401100f06201506405e01f27001906906105405f05c0040b03ad2240bf0cb23b24b2252430c40cf2222660d63a62880b120a3a022500006401f06505e02708508104b02a02600c04804500d0bc0bd24b2350ba0ba00003000303702f02606505e0272322370bd23700003102e00408d08b08e27007526e04107607304c3ad0e83820a22412262240cb24100004006706003c02302101404c04902b02d02a02600c06405e01f05705001e0aa04500d07606f04807807006226e0870850680a50a80a70a40a62760160a901901c01b0150130100040b00ca0c22410c72232350d62f90ba0c626a2733970992770901451e02ba3440b120639e241000019013,
0xca0c224b24723b3ae0c70e82230d62f926a0cf26024138210c1013240ec1212221671642810cb0000b00390a90a60a504203a03009914129f1a122200007506c03a08508104b05b05a04e07206f02202a02600c04904401106506002906206101401200901500f00e00a0130100040b023e0c624b24e0c424f2350cf0bf26626123b0cb2221de2d409927e1cc1fd3900cb00007a00308807906a27616716428110c2d42d400007b0a70a50a408705d07c07a00505f05c0043240931212811471241433282810000a50a80a70a40a627600903a03c0390080a927709012114116816935827e0000b00a90a50a80a70a40a609a27814100000600503002f00303102e0041401411213271210002700193a60b122222200003d03800b03a2760a90a50a80a70a40a607a0b03500fa1690900912802781671c609a0cb00001c01b01522220622200007304c07606f04802a02600c0cb0c62350c600008508104b05b05a04e07206f02202a0260650600290140120090130100040b000f00c01b059,
0x1d535519a36f0af2c02bf1bd2da00005f00406305c0160b00a90193703550af35500027001901c0150690610540130100040b001b3a62880b120620a3901bf1ce1bf00003002f00600500303102e00419419336f19300004006706003c08504b08108002401401200903501627004c02b02a02600c02d06405e01f07807006226e04904401104603b03d03803302e04804300b04e04d0420ca0c224b24723b3ae0c72352230d626a0cf2603932411983723713731bb24100000e00506105d00c05f05c00419519837019800008d08b08e00e00c00501301000401c01b0150cb0e81952413811a924100008d08c08e03d03800b0b01e00e93933930000040160b00a90193433440b124100006c03a07705a07507103f26e09f0d025f27226c0b809f00002c01b05805402a04006706003c08504b08108002401401200903502e01604c02b08d08b08e02d06405e01f05705001e0aa07807006204904401104e04603b27008807906a27607526e0b007a0032200d50d925a2672680d02370ba0cb,
0x2662610bf0d623b2de3a62880b121e21e00004107526e2760a90a50a80a70a40a603b00603a07306d0281e51e82de0fa0900912781f71ca39d2de00001502b02801300c04e07606b0440a61de1bf39a1c71d42de2de00000e00c00504e04603b07606b0440a61f11ff2de1bf00002a02600c08407e03d03f02c04103502e0162702da2350c52482243ae2da00006506002908207f02b0140120090bf0c823b2da00007506c03a08508104b05b05a04e06f02202a02604904401106506002906206101401200906405e01f0150130040100b00a900f00a00e00c00501902402307107001c07206d02024123e0c624b24e0c424f2350cf1970bf2662610cb23b0d619b1932812800f71bf1de2da39033d0b11fd1f12c00af1ae1af37c2c00000160b00a90440170a60560510aa04a0450180a508507c04633e1c22d92c02bf2001bd2c000008d08c08e00f00c03501627001b0500440170a606906105408506605d02f03102e0040190560510aa04a0450180a50e91cc1c73ae1ce1c22da2d920a,
0x5d07c07a00505f05c00414712414332832800006905401c01b0620610150560500170130100040b00a901922520a20634e0b21aa38a34c0af22500004006706003c08504b08108002401401200903502e27004c04902b02a02600c02d06405e01f07807006226e05f00406305c0160190ca0c224b24723b3ae0c72352230d626a3733893703750af1850000690540620150610550500111ad1aa18538938900004804303d03803302e00b04e04d0423733723711bb37300001301003102e0042700b003602306606203404203a03005705106405e01f07707505a07826e07206b01e0a639e39f20d20e1fb3aa2e321d1032dd3aa00008807906a27606404006706003c08508104b01401200904c04902b02a02600c04804303d03803302e00b04e04d0422c019b19819328110c21e0ca0c224b23b0c72353733723711bb2de00007506c03a05b05a04e08508104b07206f02204904401102a02600c06206101500f06506002906405e01f01401200901927023e0c624e24b24f0c40f70cf235,
0x1f833d32300027001907507103f01c01b01505b05a04e05405300f06e06b00803502e06305c01607006c01206806604d0490430100b00a92120fa19e3a62880b12131d020621c2023593743751a01bc35319e00004107526e0151e51e81de39d19e19e00003102e05f05c01301000406606203436f37036e1b136e00003b00f00e00a03102e0042700100b007006c01401200906e06b0080a91db1fd3ad1c333d1a019e35919e00004107526e03b0170a60a503102e0042700190570520200aa0160b00a901b08007e07b00d0a41432121e51e839d0b11db29e3ad0ab1c32f333e0f20f528f21200007306d02808d08c08e03502e0162700170a90a60a50190570520200aa07e07b00d0a401b39d0e93ae1d029e0ab1c22f328f0f239d00027001907507104103f02c07306d02803502e06305c01603a05601706606203400d0a80a60a401c01b0150550500110aa0a53a62880b12132121d039d37d3743751ca2252b71b12861172b621200001901c01b0150130100040af1a936e143000087,
0x2e01627004c04902b02a02600c02d06405e01f0ca0c224b24723b3ae0c72352233930d639300007506c03a0380a90a708508104b07206f02202a02600c06506002900f00e04700a04804300b0b00a805b05a04d04204e04603b05905203123e1690c630224e24b0c42350bf12227e1fd1fe31b12915f15e14e33239a00027606c05b05a04e08508104b07206f02204904401102a02600c06206101500f06506002906405e01f01401203b03a00a00900601a03803c0390080170a60a50160b00a90a80a701904102c07507103f07306d0280a42de09927709012114118523e0c624e24b24f0c40cf2352662610bf1220d623b32836e0af19d19c38819e29f30235832339a0b129e3010ab11d11c0ad15815929330100001501400f02a02b02801339c0fa1cc2011df39a39a00001500e03e0380100b00a903102e00427002307026e08d08c08e07206d02018317e3523ad1e11e20e939c39c00027001905405300f07e07b00d0a80150140120090100b00a93a62880b13092020fa3231831c9,
0x8802d08b08d08c08e06405e01f05705001e0aa07807006226e04904401104e04603b03102e27000404203a0b003002f00307c07a00507b0a924b2470c60c73ae2272230e80e90d62f926a0cf26038239f3aa3431fb0991c819419634b1940000a80a70a427604006003c08504b08108002401400903502e01604c02b06c08d08b08e02d06405e01f04904404e04603b27003401204203a03007526e01106705c0380b006b0a90a60a50780700622c00cb09927709012114115e0ca0c239324b24723b0c63ae0c716a0e822329b0d626a0cf38926038222219f1a11013493562a220f34900007506c03a0380a90a708508104b07206f02202a02600c06506002901401200904704804300b0b00a805b05a04d04204e04603b05905203123e16939a0c630224e24b0c42350bf12223b27e2013921cd31b12915f15e14e33215e00001301003102e05f05c0040b006606203439039139220e39200001501400f0130100040b01cc20139020100004006706003c08504b081080024014012009035,
0x760440a902307706908808707807206b01e0a608607f0550500aa0a507026e2510ca23e0c60c424f2350cf3a50bf2662611e81db0d63ad0e838228109927709012114116819f3880af3831bc3532a03601e10f71c01c12dd2d02b10ff28100007a00308807906a27619716716428110c21e28100006704006c03a07206f02204e02a02600c04904401106506002906206101501400f06405e01f08d08c08e04107526e03502e01627007a00308807906a2763921942510ca23e1ca0c60c424f1d42350cf0bf2662610d61b70e91e51e83ae1d014e19716716428110c21e14e0000a50a40a627603a01b0040a903d03800b0a701904e04603b04a0430160b00a809927709012212132814139d1690af16f2ff30a0ad14e31e14e00004a03502e01627008b0430470a701a0170080a527601908d08908e0040b00a90570520200aa00d0a80a60a43a52881d03ae0e834616d11f09927734838829b0901222010af0e61213432f32861b71b700019711f11f00008504b08108002404c02b035016,
0xb005a05804101908207b02701301000408103001203603402301f0a90a60a50b11ff1f73950e93a93442190af2e53811d219f1b02a521900008707a06105d00c08407e03d07506c03a07206f02206906805b04b04702104904401107306e02901501400f03f02c04103503201a2702392360c523e0c60c425024f2420cf0c02612482243b30c500007006c01401200906506002908508104b02a02600c07206f0222da30134928123c23b0c60bf24b2350c428100008504b08108002404c04902b03502e02d08b08d08c08e05705001e0aa04a0430160b00a907807026e04e04603b01927001301000403001203602306606203401c01b01506405e02201f00d0a506114e0b11ff28124b2470c73953ae2230e80e90d62f93a534426a2600af38238119f1b01b11a92c22bc0fd28100006704006c03a06f02202a02600c01104a01606506002906206101501400f07503b06405e01f03102e08d08b08e2700a80a70a427600903403001201a01700801905f05c00406806604d0490430100b0,
0x1bc11400001903a00604a0430160b00a904104e03b08507c04c0450270a608407d03c0a504704600a0570520200aa36e0af3a90b11ff1f73a53541e51a41a31a52e40f62ca0f11132f33a900003a04a0430160b00a904104e03b08507c04c0450270a608407d03c0a504704600a0570520200aa3921d41ca3a93a53541e51a41a31a52e40f62ca0f11132f33a900004e04603b0570520200aa0f61142f30f600003502e06305c01608108002406804d06606203402201f00d0a60490430100b00a901c01b0151d03253743752111bc1b12df3532063a900002a02600c06706404007206f02207506c03a2352190ca0c423e21900008504b08108002403502e01627007503a08806c01202d08607b0510aa06405e01f07807006226e04904401104e04603b08d08b08e24b2470c63ae23e22723c2232fb0d626a0cf2602190e818537319821900027008d08c08e01301000401901c01b0150160b00a93822193920e934339e3630af20634421900004e04603b03a00604a04308d08c08e270016,
0x3583481710e83ae34800000900f02201f07e07b00d0a508108002416816b2bc2be1b33a900019736136100000907e07b02201f00d0a60810800242011c92e12df21135300006506002901200904c02b05b05304b02106704007506c07206f04904401106206101501400f06405e04e03a04a08108002403502e01627007a02201f00d0a608d08b08e0430b00080a90472190bf23b0c72432420ca23e24f0c40cf11b2662610d63a93533921d41ca2f33a51d03252113ae1c82df2e20e820134734634816d2f300004108d08c08e04c0450270a603502e27004a0430160b00a904e08508407d03c0a504704600a0570520200aa1e50e92e43ae0f61d02cc35417617716d2ca0f11132f32f300008003f01b08407e03d0a517217116f2cc2cc00004e04603a00604a01603b03102e08d08b08e27001905f05c00406804d0660620340490430100b00a902301502201f00d0a60b11ff1f73a51db3ad0e83821140af3831bc1b13531e11de2df35300004a0430b00a906305c01606806604d354387,
0x18c3a035921721f35900000a00903b03a00603c0390080a919c19d3580b200008d08c08e03102e0042700b000a00900601a0170080a93a60e93ad2e209a1c919c3572e200007e07b02201f00d0a608502300f00e00a01a0170082e22e12df1d51e10b31a20b23882e200002a08207b0270a601a01700808504704600a04a0430160b00a91df2012e53571d51a33542e200008d08c08e03100403502e01627003f01b03c03900803d03800b0b00a93483a60e93ad3ae2e21cd3a917116f3583502011cd0002191cd1cd0000b000909a1c93462e200001a0170080a904702201f00d0a60230210142e23572011cd2df0b32030b21cd00004700900f04a0430160b000d0a90a508502a08207b0270a616d16816b3542a31d51df2e52e20000b003502e01627008c08d08b08e35334609a3a53ae0e90e834821934800001b07e07b00d0a61d11ce2e13a500000903a03c0390080a916816935834600001a01700804a04301604738838616d21900003c0390080a903f08d08b08e03502e0162703a9,
0x26626123b0d63610993590b13a61fe09a09c1f60b225100001903a00f00e00a03d00b02201f00d0a601c01b01502303e0380100b00a91fe0af36e09b3461691fd3502df1a91e13521fe00008d08b08e03102e00427000e07e07b02201f00d0a608507c04602304a04301601504e03e0380100b00a91fe2190e83ad1da2e12df2001e10b33541831763521fe00000900600f00e04700a00d0a504a0450180a902a08507c04608207b0270a636e17e1fe19c1a21a32a33621df2002e51fe00001a01700800f00e04704600a02201f00d0a60230150100b00a93883571fd1fe2df0b31e118333d1fe00008d08c08e03102e00427007e07b00d0a608500f00a00e01a0170080e93ad1da2e11d50b31a217e38817e0000190b027003502e06305c08d08c08e06806604d04a04301600f00e00a02201f00d02c02a01b02d0270a90a60a53921cd36e0af2e23530b209a3a53ae3743750e91bc3863591a22a32bc2081882a635900003c03903b07526e05f05c00406e06b0080a90b007807706935817f,
0x406605d02f38238319a39f00001905f05c01301003102e0042700b00660620343a60b13a039e39f20e20e00006105d00c06706404025b2640e426400007707505a26e2702720d70d700002c01b05805407e07b00d06505e02702a02600c09e09f2200d50d925a2672680d023c23d0ba0bb0bd23526700003002f00302507a07900127608504b08108002403502e01627007503a08806c01208607b0510aa04c02b02a02600c02d06405e01f07807006226e04904401104e04603b2320c52da2811051062f325124b2470c63ae23e22723c3932fb0c72352230d626a0cf26036338137319823c00007a00302608207b0270a51671641662c438100008d08b08e27001301000401901c01b0150160b00a90991850e838238134336339e0af2063443630000160a90190130100040340300120b00b13440af38119f09a09b38100006704007506c03a07206f02202a02600c04904401106506002906206101500f01401206405e01f0192700b000a0090062510ca23e0c60c424f23511b0cf0bf,
0xe239e39e00005804f02d02501d04003907206b01e04203704103f02c07506c03a08807906a26926722a0c122f22d0eb0b60b724c24823e2302212f00a00a000000e00c07c07a00600500307e07b00d26709f2332342310bb26700000108101d08807906a27600e00c07c07a00600500307e07b00d10610b10c0ed26709f2332342310bb0ed00005804f02d02501d0570500aa04003907206b01e07927604203704103f02c07506c03a26922a0c122f22d0eb2ee0b60b70ed24c24823e0a02210ed00007001c07503f08808007126e08407f03e26926c26d0e326900008407e04003d02207001200600508705d08508104b04c04902b00307a07900127605905603527008c08d08b08e0a50a80a70a402d02607206b01e0a608806c26e07b0a90d70d00a02640d50e00de25d25725c26f0e220e39f17a17917b39e1f41063b43340e90e827c1e31d72dd1ea1d93420a000027006605d02f01906305c01638239f19a0af38739f00002600307a08207b0270a517a17917b2c439e00027005f05c,
0x1ca1c93ae3501df1de1ce2ea1d53541671642be0f22fa0fe0f82e72da00001904a0430160b001a0a90a60a504704600a36e1440af0f23542a91a335400003100403502e01626927001907b0180a90a60a50be3ad3ae2da1db14036e19b1931440af2a80f21d12a40be00007a07e00d07b0560512690aa01802300e02b0280130a90a50a80a70a600c01900500300a00900601a0170080a41671642be2782a81d10f22fa2a40fe0f80af2f12790ee0ad14014828a14000001902402301c01b02b0280130ab1190f22f10f200003b00e03d03800b0b00a91db1da3501db00003b04107a00308207b0270a517f18a36e1671642c42da00008c08d08b08e0180a60a50160b00a901902402301c01b02b0280130e90e839236e1931440b10af2a433e0ab1190f22f10be00000600503002f0032690be2312320c52da0c500007e00d08207b02702a02600c0bb0be2350be00008407e04003d02207006c01226e00600500308707a05d08508104b26904c04902b0d02640d50e00de25d25725c26f39f,
0x3450af1af29c0fe0f80e62f10f800003a00903403001203d00b03e0380100b002c02a01b07001c08207d0290a608807108108002407206d0200a91ca1c91f93503522081af2ea2142113681af00001b03d03800b0b00a91ce1d03500f200007a00307e00d08207b0270a503702f02605a05804101903100408d08c08e03502e0162700560510182690aa03a03403001202300e03d03800b0b00a902b0280130a602a2da39f3541671641182be2c41991ba3851db0af39234d0e93ae0f21402fa1ca1f90fe0f83502e71df14000001908207b0270a503502e01627026903702f02636e19b1930af2c438519935400005905203127008c08d08b08e03b03a00a00900601907b0270a501604103d03800b0b00a908507c04602a08207d0290a60be2da3b10e90e839236e19b1930b11f71f60af2c433e18a3543502001df2ea2da00008d08c08e03a00903502e01627003d03800b0b00a902a01501b08207d02908507a00307e07b00d0a50560510182690aa02300e02b0280130a62da1db3920e9,
0x7306e0290a633518b18835e1e61e91dd2e91dd00002d02108108207d0290a61e31dc1e42ea09e00026927025505833518b0d800006c00207706a04f26e26927025525609e0d50d825a0d025500002d02502101d00727606c03a07707505a26e27026907c00508707a05d03302e00b08207b0270a503702f0260ed0a010a10939e25f2720d50d90d80b825a0c52342390ba2370f214038119b1981933712c41990ed00006506002901401200904c04902b05b05304b04702106706404007206f0222690bf23b0c72432420ca0c43af14000002a00c06506002901401200905405300f04c02b04b04702106704004904401106206101506405e01f27026901908207b0270a504103702f02603502e0162350bf19723b2400c72420ca3af24f0cf2660d61403a60b13920f836e19b1933540af2c418a1990f23740f200007a00307e00d08207b02703702f02605a05804108b03501626902e2700b00190a90a60a502300e08d08908e02b0280131671641182be2c41991ba0f23ae0e839f1b2385,
0x1631701880991dd1091072c117d17c2cb1161122c60af1e91e31dc1e42ed35720b2cb0000570aa0a60a507206b01e0a907726e2aa35f1e91e900009e1dd1dd00004f05601705701e05505001102402301c0ea0ae3783793771ae3780000b00990ea09e1dd0ea00001d00205101f0aa00727605705005905603526927008d08c08e01e02d0210810080a908207b0270a60090b01091072ef0ea3761883790d83b40e93401e31dc1e433f2e517c09a0ea00025505905603526927008d08c08e01a0170080a901900902107306d0280a505705001e00e00a05405300f02201f00d0a61f40df3b40e92a537633f0af1d81dc2c73981122022df3760000090210b002701f0a90a60a502d17c18109a2a62a51e32a500027026906804d0660620340490430102553823871bc1b138438700005f00406305c0162692550193833870af38700005905603526927008c08d08b08e01e0a902d08102108207d0290a51dd3b40e90e83401881891812c91dd00026927025502d05705001e0a905807726e053,
0xc40c323e0b900004f2760500aa0a70a50a40ae0920ac09027f27f00026925527008c08d08b08e06305c03502e06605d02f0a50a80a70a40a62760160b00a90193ae0e90e83920b13963941f527709009233e36e0af2e300004f02504203704103f02c03a07b08407e03d06201507001200600500308705d08504b04401106706003c04c04902b04e04603b07a00108101d08807906a27625505905603526908d08908e0a90a50a80a70a402d02607206b0570500aa07806906c26e07707505a05805402a04003901e27006405e02201f00d0a606109f0c122f22d0d70b60b70d024c24823e2302640bb0bc0d50e00de24425d25725c26f0b520e0dc0e223f2cb10610b10c2ee22924a3b40e62b927c1e31d72dd2dc21f1d921d2092db2fc2e32df0f32ee0002702551f424a24a00008d08b08e05501326927025502502a0b001d00700227605101f06c26e00907206f02201501400f00e00a0570520200aa0a501902d02108108207f02b0a601a0170080a902402301c2f03780e83b03350d8,
0xb21912c10b200008107901d0570a508607b0510aa08d08908e2f111b35330519118d2b02fb0e62b00000a408607b0510aa0a507a00108807906c06a00206b0a90a80a707707505a2842c513913f1900b230521d30500005601826902402301c07b05108607f0550aa0a50340300122af2fb2fa11918d2c52d019f2f100008107901d07c08826e05f05c0042550b007206b01e0a907807706919118018d3a035f21f18d00002308d08908e02b0280130560aa0a50190fe0e62f12af0ab2af00002d02c08108002407d02908207b0270a60092102112ea2e51c935c00008d08c08e27606305c02e0160b006806605d02f04f01904a0440170a905905603508507c04604d04b0360860aa0a50a408101d07a07900105705001e0a72e30e91063920b139639421b1f533e0ae0920ac1b00af35c3801a51b828413e1393121a500005903105702005505201303603402337f37b37a1b01b00000160b00a901936e33e0af33e00006605d02f23823723800001f00d07206f04003d02207506c03a0b9,
0x7206b01e0a607503f07107001c07807706903e0380100a905f05c0042550b003b2882dd21320c21f3523a017f21f0000560172690080a602402301c00f0550500110aa0a500b0b00a90a80a72ae2f82d21191cc2b630037d2d200025502101d00727607807706908607b0560510182690aa08102402301c08207f02b0a526710935c35e1c02d035d2ae2fb2fa1891192ce18900002308d08908e02b0a50fe0e62ae2ae00007206b07503f07107001c04003901e0490440110a903b27005f05c0042550b007807706935f21320c35d35b17f3ab3a021f35d00002d04107206b04003901e0a907507103f18818a35f35d2132d000007b05605101826902402301c08607f0550aa0a508108808707c05705007206b01e0a905f05c0042550b00780770692af2fb2fa1192d01891c118035e35f3a021f35e00004f00300207a00101905905603502d02c08002408207b0270a602100727600908107901d05705101f0aa0a50ae0921c427f1b00ac1041060af3802b021021135c3252e51091c9305,
0x12529500004f08607b0510aa00300100900700205705001e0a708207d0290a402d02501d0ac0ee29213713a31229513d2f400008101d07a07900105705001e0a713e1393120ee0000190b13a53923a500006105d00e00500c06505f02810e10d0ee2f410e00003502e01608d08b08e2702692550190b000300207a07900127607e07b00d0a606105d00e00500c06505f0283ae0e81a53a60b13921bc0991c61c81c727f1041062e110e10d0ee2f42e100001903502e06305c01606804d06606203407a00108101d08807906a27607606b0440a60a502402301c07526e04e03e0380100b00a90b236e0af3743751bc1b121110610b10c0f721f2bb2a020b18c1d43521bc00000900706c06a0030020010a50a80a70a427602d02c02301c08108002408207d0290a60490440110a904b0470211891071081042770901223282d221020b2112ea35b20421100002a04104804303d03800b08808707807706905b05a04e0860aa0a70a50a421f2d218418a2d030b30a1c11c015f2842d2000269270,
0x7707505a30f1a20ad29515715215533028f3001261fd32032121d1a200001200901501400f07e07b00d0a414a14f28f14132809530300000912816b1a236e3031681fd2a31a200001900a0090060170a90a80a70b00af19c30409a3a51a200000f00e00a16b1a21b016b00001a0170080a708207d0290a508108002430c2c91b31280000a90a701a0170080a80090b030331f1683a509a30300001908102408807108007206d0200ad15715a1283301570000b000d0a90a60a509a2a32a30000290a80a60a402c02a01b2702692551fd2871df2083a628700000f00e00a1fd2011fd00005a04105805402a03d03800b0a715d15330a30a00008607b0510aa0a419f12132829219f00005701e05601726901902d0550500110800a708508103403001207b0510860830590aa0a502304d04b03604c04902b0a43122953103380af13012f36e30f1722842c515c13119f2fb2d10fe11e29a19f00001902301c02d02c08108002401301000407d02908207b0270a40090ad154156157326295291,
0x31a1e50000a40b003c0080a72702692550270a90a60a504102d04003901e0a815827a1fd19d14109a2a327d3a530d3a635f1881282a62951e51e332212800006906105405807707505a0270a60a506e0080a704102d06c01207206b01e06405e01f0a903e0380100b00a807807006219f1ad1ba1be2a630e1e51e314b35f36531c20f35f00003c0390080a703b00603a09527d30d19d16936e19d00004203003b03a00603102e00414c12614932727d00005405300f0b005a05801a0170080a804103f02c04003901e0a727d1a616809a2a31a73a51fd2871ba18831f29515831115800000a00900616819c36e1680000b00270a90a60a527026925502a09a2a33a52a63a61df1a700002d2702692551881b21880000aa0a90a50a80a70a40a602302101402d27026925527d19f16b1a71a21881b227d00007e07b00d0a412212132828f28f00007e07b00d0a41a212212132828f1a200005505001101901b01507107001c07206d02007e07b00d0a400b0b00a90a703a03c03906e06b0080a8,
0x5402a05b05304b04702106704007506c03a04904401106206101501400f06405e01f0a90a50a80a70a40a601a0170082690190b009f2202672382352360d50d91090c80c70bd0bf25a2682432420d00ca23e24f0cf2662610d628f31f2e128727a19d38809a0af09b09d0bd0000b00270a90a60a502c02a01b27026925516816b14109a2a327d28730a2a61df2083a628700004003901e0a703703602d0590560352702691881b430a31129515b13033c30a00005a05804103f02c0560500172691ba1b438a1b40000b027026925503c03901a0170080a805402a08407e03d0a405a05804107306e0290a607526e0510aa0a51281ac16814109a27d3a53a616b2a31a71fd2871df32031f15330a1e81572991ba18a2e91012b331f00005405300f1a616b16b0000a90a50a80a40a60b003c0390080a727025505805402a04103f02c05605001726927a19d1fd14109a2a327d3a530d3a61e51841ac1b438a1ac0000270a90a60290a70a50a404105805402a03d03800b0b00a82a62821e5153,
0x2a02600c0650600290a90a50a80a70a40a62350bf29628f10e27731b12116814128f00028f30314814109528f00000a0090060130100041251483261480000a70080a90a60a508202708607b0510aa0a405a05804105b05304703d03804804300b0b00a804e04d04227729d1213281221fd29129231915d15131a31b21a31b00008208607b0510aa05a05802f0260a90a50a708307d0320a404b03603d03800b0b00a804e04d04103704203a03004c0450270a60bd10e27712132812214129129216815d14627a2961fd11e31931a21a2181fb2e429600002d02501d26908407e04003d02207006c01226e00600500308707a05d08508104b22a0c122d2ee0d70d02640d50e00de25d25725c26f3872ee00027625505804f02d02501d10a26722a0c122f22d0eb09d00002d02501d26908407e04003d02207006c01226e00600500308707a05d08508104b0bd22a0c122d2ee0d70d02640d50e00de25d25725c26f3870bd00025502605d00c01d00727608207f04c02b027065060029058,
0xd0a504d04b0360b914024724b3ae0c62242271852fb16c0e62f41a816e1a611a0ab10d2f72bd11e2fb00008002408508102e01602d04108806405e06706003c08607b07807006226e08b08d08908e04904401104e04603b2702692550b002105705101f05b04705405300f01900e00c0050590560350aa04804500d0a504d04b03628f0b914024724b3ae0c62232242270d60c21852fb26a0e80e60cf26038215d0ec0951483331bb16c16838c1a816e1a611a0ab10d2f72bd11e38c0000590310550520130aa0360340232f52f211a11a00003904103704d04208202904c0450270a504e06806e06b0080a708407d06706003c0a40880870781a130d1b91bb2c92c317810010230e2982971621bb00004203003b03a00603102e00427025508d08a08e14c1493273330e733300004203006e06b03c0390080a707506c03a16a1a130e30d14d1a100001401200914a1481480001410950950000860510aa08207b0270a405402a05a05804102603d03800b12132829229115315d12332915d,
0x2692552700c20bf2242483ae06500006e06b03c03900804203003a00608002408504b03502e01627002d04106405e01f26925507807006226e08806c0490440110a70a408207d02908607b0510aa0a504e04603b08107901d05805702005905203108d08a08e2a330e1b530d14c1491260b914024724b3ae0c62232240d618526a17816a0cf2832c92c526013e17533b3320e733200002a02600c05405300f04c04902b04b0470210670640402352400c71262420ca12600007705a26e07507103f0560500172691be18c1b538a1b500004203003b00603a05905203114c14912633212600002a02600c05405300f04c02b04b04702106706404004904401106206101506e06b03c0390080a804203003b00603a0590520311682fb2352400c710e2420ca16b24f2a30cf1fd26632121332014c1491263322a300026e07507103f2702692551e82133a621300008002408508102e01627004108826e26925508607b05102108d08908e05b04705405300f01900e00c0050590560350aa048045,
0x32f0e71272fe27b0e91da3921b20000aa05605101826901907507103f04103b07306d0280a429033a0ab11d13212b2930730000560510180aa0a403f0170a90a80a70191572900ab11a0f42ec3040af2cc36e15700001901b08407e03d0a60b13921d11d01ce2ec2ec00006e06b07006c01203c03904c02b05b05304b04702106704026904904401106206101501400f06405e01f0560510180aa0a401a0170080a701902402301c08808007108407f03e0a503f30e1b51a030d16a0c71402432420ca3af24f0cf2662610d633015729030c0ab1191b611a2cf0f407f00003502e01625527001a0172690080a708808008d08a08e04108407d03c0a507206d02007306e02901907507103f0560510180aa0a43ae2e13883071b60e71322ca3302940ad11d29033000002a02600c08002408508104b03502e01627004106c2692552350b924724b3ae0c622416a18516a00000300100900706c06a0020a90a50a80a70a40a613713a13b27733233200006703c06506002904103f02c03502e016,
0x2232240d618526a0e80cf1522fd0e93931e73923950b139500008d08a08e04a01604800b04904301001c01b0150e732d32c32a32b15215200004e06806705c03813313532d32d00002100727605805408705d01401200904f08607b0510aa01d07a00108807906a0a90a80a40a602a02600c07206b01e0a708002403502e01627004126925508102d08207d0290a509d2ee09f2202672380d50d910925a2680d00c52390ba06523b38c0ac33214129216813e13913f27707f10e23516a0b93132473ae2241851741732c914100004c02b05b05304b04702106704904401106206101501400f06405e01f03502e01625527001a01700826901903a07206b04003901e0a70c714010e2432420ca3af24f0cf2662610d61573ae2e13880af36e1691b33133111b210e00008108002408207d0290a51881b32c91b300008808007108202908407d03c27026902c02a01b07807706905f05c00425501905705202008a00f0a90a50a80a70a40a608d08c08e00e1b62c92ca1b21ab2f41c03830730ad,
0x16d1a41771762ca1fd00004e04603b08407d03c0a536e19b1a42ca1a400005b05304704600a1a816d1a31b016d00003c0390080a605b0530472d51fd2050b32d500006e06b03c0390a426e07507103f01a01700826928c28b13415933728b0000b02550030020010a90a50a80a70a40a62760992ee09f23814110416b27709014100025508107901d27614126710b14100000900706c06a00300200127610710810416b16b00005804f02d02501d22a0c122f22d2ee0eb2ee00005825508707a05d01401200902a02600c05405300f04c02b04b04702106706404026904904401106206101503b00604203003a07406d03109f2200d50d925a2680d00c52390ba06523b3952352400c72420ca3af24f0cf26616b10f1110ef2f616b00006e06b03c0390080a62b516b0fa1fd2d62d521316b00006e06b03c0390080a52b52b41b52b500008002408508104b03502e27002d04106405e01f07807006226e08b0490440110a90a80a708d08c08e26925504e04a0430160b00190b914024724b3ae,
0x5405300f16c1a63391a600000900706c06a00206e06b0080a413a13b28c28c00008107902d02501d08207b0270a733913e13d31833900005705001e02200d06405e01f0a706133931431712e33900037319837300002a02605405304c02b04b04706704026904904406206106405e01f00900202100705701e02d02508107901d2760550500110aa0a401501400f00d0a90a80a700e00c0052352401970c72420ca3af24f0cf2662610d60ef28b13a13c28e10a10b2851c60af16801c28d14f3061c71f139224000002401c0230560500172690aa1190fe2f801c00001908202908407d03c0a504a0430162692550411ba36e19b1a40af2c92ca38618a0af00007a00308202908407d03c0a505a05804105705101f0a71671642c92ca1881ba3161ba0000500aa0a80a60a42851fd28500003b00604203003a07406d03110f1110ef2f60ef00002100705705001e0aa0a408107901d27605b05a06e06b0080a604804300b0b00a908504e08407d03c0a528b13c28e10b2d521321c2d61fd351,
0x23e2300d02640d50e00de25d25725c26f39f20e0dc0e217a17b1793341f427c3b41d71e30e80e91d92dd2d610b1d82c934118126900006c08826e07b0a91d91ea3421d900005805402a07a05d01401200908002408508104b06405e01f03502e01626925527007006208808707826e04104904401107b0a708d08b08e09f2202380d50d925a2680d00c52390ba06523b16609332812109719b3150b914022324724b0d63ae26a2752240cf1523733080e826800002a02600c07e07b00d0a723519712231531500007a16719b19b00008108002402d03502e0162692552700b91402472233ae22300004f08002408504b03502e01604108806405e01f07807006226e04904401104e04603b07a00308d08b08e02608607b05127026925506605d02f05705001e0aa0a402d02508107901d27608207d0290a50ac0902400b914024724b3ae0c62232242270d626a0cf2603731671640e816638d38219a28c1a631828e10a10b2c916600008107902d02501d08207b0270a713e13d318318000021,
0x18e00026909209200004f2690ae0ae00009f26926900025502d02501d04003901e03a00604e04603b06405e01f04904401106206101523109f0c122d0b90b623a23f0bc0b524409f00000e00c07c07a00600500307e07b00d2332342310bb23100025500e00c07c07a00600500307e07b00d18f1412ee09f2332342310bb18f00004f02602507a08108807908607b0a402101d27600300106c06a05705101f0aa0a506e06b0080a70090070020ae09227f0ac10410510613f1911920ee2f429210913713a13b2c130e18f18f0000a408607b0510aa0a507a00108807906c06a00900700206e06b0080a72842c513913f09618f19013a30e13f00000700200105804f02503903f02c04204103707503a08806a08407e04003d02207006c01226e00600508705d08504b06706003c04c04902b07a0032550a80a70a405905603526927002602d08b08d08c08e07201e06e06b0080a608107901d27600908207d0290a501f0a90211410ed10710810426822a0c122f22d0b60b70eb0d72480b924c,
0x8604f18e0ae0aa0a70a50a426907a28407a00007a07900127609010607a00007a07900109226913926900009227626909009000004f0920ac04f00009218f26909426900007a07900118f26918e]

def ψ9 : ∀ v, v < 24 → (Tm 0x2489).testBit v = true → v < 5 ∨ (7 ≤ v ∧ (0x2489 : Nat).testBit (v - 7) = true) := by decide
def Γ0 : ∀ v, v < 24 → (Rm 0x2489).testBit v = true → 5 ≤ v ∧ ¬ (7 ≤ v ∧ (0x2489 : Nat).testBit (v - 7) = true) := by decide
def υ0 : α4 0x2489 δ5 β6 β7 δ6 = true := by decide +kernel
def υ1 : τ 12 12 4095 255 484 137 (Θ ν6 δ5 β6 β7 δ6) (Φ δ5 β6 β7 δ6) κ5 = true := by
  decide +kernel

-- params: depth 12 tokBits 12 tokMask 4095 perChunkM1 255 steps 1424 chainFuel 73 nfixed 1179
def ν7 : Nat := 0x88b0000000000000000000000000000000000000000000000000001000004000556000000000000000000000000000000000000000000000000000000000000088c00000000000000000000000000000000000000000000000000000000000008880003fffffffffffffffffffffffffffffffffff
def δ7 : List Nat := [0x7,0xb,0x13,0xd,0x15,0x19,0x182,0x882,0x184,0x884,0x200104,0x188,0x888,0x200108,0x190,0x200110]
def β8 : List Nat := [0x42060,0x48060,0x108060,0x480060,0x9220,0x81220,0x108220,0x90220,0x810220,0x900220,0x12420,0x102420,0x108420,0x408420,0x410420,0x120420,0x420420,0x49020,0x409020,0x421020,0x821020,0x481020,0x92020,0x812020,0x842020,0x902020,0x490020,0x920020,0x9240,0x81240,0x801240,0x108240,0x90240,0x810240,0x900240,0x12440,0x102440,0x108440,0x408440,0x410440,0x120440,0x420440,0x49040,0x409040,0x421040,0x821040,0x841040,0x481040,0x92040,0x812040,0x842040,0x902040,0x490040,0x920040]
def β9 : List Nat := [0x63,0x65,0x69,0x71,0x2a2,0x80a2,0x100a2,0x1000a2,0x8000a2,0x1422,0x80422,0x800422,0x3022,0x101022,0x201022,0x402022,0x140022,0xa00022,0x642,0x11042,0x400282,0x18082,0x808082,0x110082,0x500082,0xc00082,0x60202,0x44402,0x804402,0xc0402,0x7002,0x203002,0x15002,0x301002,0xe002,0x406002,0x222002,0x602002,0x54002,0x444002,0xa8002,0x888002,0xe0002,0x2a0002,0xa80002,0x2a4,0x100a4,0x1000a4,0x8000a4,0x324,0x1124,0x10124,0x800124,0x624,0x2224,0x1424,0x3024,0x11024,0x101024,0x201024,0x402024,0x30024,0x180024,0x880024,0x500024,0xa00024,0x344,0x1144,0x10144,0x800144,0xa44,0x400244,0x800444,0x8844,0x100844,0x3044,0x11044,0x101044,0x22044,0x402044,0x18044,0x808044,0x110044,0xa0044,0x180044,0x880044,0x500044,0xc00044,0x400284,0x18084,0x808084,0x110084,0x500084,0xc00084,0x704,0x20304,0x1504,0x800504,0x11104,0x30104,0x2a04,0x440204,0x1c04,0x5404,0x44404,0xc0404,0x101804,0xa804,0x180804,0x7004,0x203004,0x15004,0x111004,0x301004,0xe004,0x406004,0x2a004,0x602004,0x1c004,0x54004,0x444004,0x38004,0xa8004,0x70004,0x150004,0xe0004,0x1c0004,0xa80004,0x328,0x1128,0x10128,0x800128,0x628,0x400228,0x1428,0x40428,0x800428,0x100828,0x3028,0x11028,0x101028,0x201028,0x402028,0x18028,0x808028,0x30028,0x110028,0x180028,0x880028,0x500028,0xa00028,0xc00028,0x348,0x10148,0x800148,0xa48,0x400248,0x1448,0x800448,0x8848,0x100848,0x3048,0x101048,0x22048,0x402048,0x18048,0x808048,0x110048,0x180048,0x880048,0x500048,0xc00048,0x808088,0xc00088,0x708,0x20308,0x1508,0x800508,0x11108,0x30108,0xe08,0x2a08,0x22208,0x402208,0x60208,0x440208,0x1c08,0x80c08,0x5408,0x44408,0x804408,0xc0408,0x880408,0x101808,0xa808,0x88808,0x180808,0x7008,0x203008,0x15008,0x301008,0xe008,0x406008,0x2a008,0x222008,0x602008,0x80c008,0x54008,0x444008,0xc04008,0x38008,0xa8008,0x888008,0x70008,0xe0008,0x2a0008,0x1c0008,0x380008,0xa80008,0x700008,0xe00008,0x1130,0x800130,0x630,0x2230,0x1430,0x40430,0x80430,0x800430,0x3030,0x11030,0x101030,0x201030,0x402030,0x180030,0x500030,0xa00030,0xc00030,0x350,0x10150,0xa50,0x400250,0x800450,0x8850,0x100850,0x3050,0x101050,0x18050,0x808050,0x110050,0x880050,0x500050,0xc00050,0xc00090,0x710,0x20310,0x1510,0x800510,0x11110,0x30110,0xe10,0x40610,0x2a10,0x22210,0x402210,0x60210,0x440210,0x1c10,0x80c10,0x5410,0x44410,0x804410,0xc0410,0x880410,0x3810,0x101810,0xa810,0x88810,0x180810,0x7010,0x203010,0x15010,0x111010,0x301010,0xe010,0x406010,0x2a010,0x222010,0x602010,0x80c010,0x54010,0x444010,0xc04010,0x38010,0xa8010,0x888010,0x70010,0x150010,0xe0010,0x2a0010,0x1c0010,0x540010,0x380010,0xa80010,0x700010,0xe00010,0x660,0x1460,0x80460,0x800460,0x3060,0x11060,0x18060,0x808060,0x110060,0x500060,0xc00060,0x8001a0,0x180a0,0x8080a0,0x1100a0,0x5000a0,0xc000a0,0x20320,0x1520,0x800520,0x11120,0x201120,0xa00120,0x40620,0x22220,0x402220,0x440220,0x1c20,0x5420,0x804420,0xc0420,0x880420,0x3820,0x101820,0x7020,0x203020,0x111020,0x301020,0x406020,0x2a020,0x80c020,0xc04020,0x38020,0xa8020,0x888020,0x70020,0x150020,0x540020,0xa80020,0xe00020,0x180c0,0xc000c0,0x740,0x1540,0x800540,0x11140,0xe40,0x40640,0x22240,0x402240,0x60240,0x440240,0x1c40,0x80c40,0x5440,0x804440,0xc0440,0x880440,0x3840,0x101840,0xa840,0x88840,0x180840,0x7040,0x203040,0x111040,0xe040,0x406040,0x2a040,0x602040,0x1c040,0x80c040,0xc04040,0x38040,0xa8040,0x888040,0x1c0040,0x540040,0x380040,0xa80040,0x700040,0xe00040]
def δ8 : List Nat := [0x3e,0x9e,0x11e,0x21e,0x81e,0x101e,0x1001e,0x10001e,0x20001e,0x40001e,0x80001e,0x90e,0x1020e,0x10020e,0x20020e,0x80020e,0x240e,0x40040e,0x20080e,0x40080e,0x80080e,0x40100e,0x80100e,0x80200e,0x2400e,0x81000e,0x82000e,0x48000e,0x90000e,0x916,0x2116,0x100116,0x100216,0x800216,0x400416,0x800816,0x401016,0x801016,0x802016,0x946,0x10846,0x4906,0x40906,0x400906,0x102106,0x108106,0x9206,0x801206,0x84206,0x108206,0x810206,0x900206,0x12406,0x408406,0x410406,0x420406,0x810806,0x421006,0x821006,0x481006,0x812006,0x842006,0x902006,0x920006,0x15a,0x91a,0x211a,0x8011a,0x10011a,0x40011a,0x121a,0x10021a,0x40041a,0x40101a,0x80101a,0x81001a,0x414a,0x814a,0x1044a,0x490a,0x40090a,0x8210a,0x10210a,0x10810a,0x40810a,0x48010a,0x920a,0x10420a,0x10820a,0x81020a,0x90020a,0x40840a,0x41040a,0x42040a,0x41080a,0x81080a,0x40900a,0x48100a,0x90200a,0x92000a,0x932,0x4912,0x40912,0x400912,0x42112,0x82112,0x102112,0x104112,0x108112,0x408112,0x480112,0x810212,0x900212,0x12412,0x410412,0x420412,0x810812,0x902012,0x4922,0x40922,0x400922,0x102122,0x204822,0x210822,0x4942,0x40942,0x400942,0x84142,0x108142,0x210242,0x208442,0x210442,0x24842,0xbc,0x803c,0x10003c,0xdc,0x49c,0x109c,0x209c,0x2009c,0x8009c,0x20009c,0x121c,0x80021c,0x40101c,0x80101c,0x81001c,0x90001c,0x20ac,0x800ac,0x2000ac,0x10022c,0x10802c,0x40802c,0x2000cc,0x41004c,0x248c,0x2048c,0x20048c,0x2108c,0x4108c,0x8108c,0x8208c,0x24008c,0x920c,0x8120c,0x80120c,0x9020c,0x21020c,0x81020c,0x90020c,0x10840c,0x40840c,0x21040c,0x41040c,0x12040c,0x42040c,0x81080c,0x40900c,0x82100c,0x84100c,0x84200c,0x90200c,0x800b4,0x2000b4,0x2494,0x20494,0x200494,0x21094,0x41094,0x81094,0x204094,0x102114,0x9214,0x81214,0x801214,0x900214,0x120414,0x420414,0x420814,0x409014,0x902014,0x920014,0x2004a4,0x820a4,0x840a4,0x2040a4,0x2400a4,0x4924,0x40924,0x400924,0x102124,0x204224,0x208224,0x210224,0x24824,0x204824,0x210824,0x420824,0x240824,0x124024,0x248024,0x2004c4,0x2040c4,0x2400c4,0x4944,0x40944,0x400944,0x42144,0x82144,0x84144,0x210844,0x40b8,0x200b8,0x400b8,0x800b8,0x2000b8,0x40138,0x100138,0x400138,0x400838,0x408038,0x410038,0x810038,0x4d8,0x10258,0x2498,0x20498,0x200498,0x21098,0x41098,0x81098,0x42098,0x82098,0x84098,0x204098,0x82118,0x102118,0x408118,0x480118,0x9218,0x801218,0x108218,0x208218,0x210218,0x810218,0x900218,0x408418,0x410418,0x210818,0x409018,0x481018,0x920018,0x24a8,0x2004a8,0x210a8,0x410a8,0x810a8,0x420a8,0x820a8,0x240a8,0x840a8,0x2040a8,0x2400a8,0x4928,0x40928,0x400928,0x102128,0x84128,0x104128,0x48128,0x108128,0x408128,0x480128,0x210228,0x204828,0x410828,0x420828,0x248028,0x24c8,0x204c8,0x2004c8,0x410c8,0x240c8,0x840c8,0x2040c8,0x2400c8,0x4948,0x40948,0x400948,0x42148,0x104148,0x48148,0x408148,0x480148,0x208448,0x810848,0x420848,0x2004b0,0x420b0,0x820b0,0x840b0,0x2040b0,0x2400b0,0x4930,0x40930,0x400930,0x82130,0x102130,0x84130,0x104130,0x48130,0x108130,0x408130,0x480130,0x204830,0x210830,0x820830,0x124030,0x24d0,0x204d0,0x2004d0,0x210d0,0x410d0,0x810d0,0x820d0,0x240d0,0x840d0,0x2040d0,0x2400d0,0x40950,0x48150,0x240850,0x240e0,0x840e0,0x2040e0,0x2400e0,0x4960,0x84160,0x24860,0x204860,0x210860,0x240860,0x840860]
def κ6 : List Nat := [
0xd30d300001f0510570d20d200000d07b07e0d10d100000d0450480d00d000000d01f0220cf0cf0000590830860ce0ce00004c0730760cd0cd00005507f0860cc0cc00003e07f0840cb0cb00002b07f0820ca0ca00002b04904c0c90c900004806f0760c80c800003307e0830c70c700003306f0740c60c600002206f0720c50c500002203d0400c40c400003106d0740c30c30000310520590c20c200002806d0730c10c100002006d0720c00c00000200520570bf0bf0000130520550be0be00001302802b0bd0bd00005107b0860bc0bc00002707b0820bb0bb00002704504c0ba0ba00001f0510570b90b900000d0450480b80b800000d01f0220b70b70000760b60b60000570b50b50000400b40b400003e0b30b300005d0b20b20000010b10b100005d0b00b00000070af0070000010ae0ae00005d0ad0ad0000070ac0ac0000010ab0ab0000070aa0aa0000010a90a900008b08c0a80a800008a08c0a70a700008a08b0a60a600008908c0a50a500008908b0a40a400008908a0a30a3,
0x10310300006a07908810210200004f06a07710110100002504f05810010000001d0790810ff0ff00001d02502d0fe0fe00000206a06c0fd0fd00002a0fc0fc0000060fb0fb0000870fa0fa00005a0f90f90000700f80f80000610f70f70000540f60f60000150f50f500007c0f40f40000460f30f300000e0f20f20000790f10f100004f0f00f00000250ef0ef00001d0ee0ee0000020ed0ed00008c08d08e0ec08e00008b08d08e0eb0eb00008a08d08e0ea0ea00008908d08e0e90e90000590830860e80e800004c0730760e70e700005507f0860e60e600003e07f0840e50e500002b07f0820e40e400002b04904c0e30e300004806f0760e20e200003d07e0840e10e100003307e0830e00e000003306f0740df0df00002206f0720de0de00002203d0400dd0dd00003106d0740dc0dc0000310520590db0db00002806d0730da0da00002006d0720d90d90000200520570d80d80000130520550d70d700001302802b0d60d600005107b0860d50d500002707b0820d40d400002704504c,
0x2d13913900007013813800003413713700005413613600002a13513500001513413400005313313300002113213200007c13113100006c13013000000912f12f00007a12e12e00002612d12d00000c12c12c00000312b12b00008712a12a00007712912900008512812800005b12712700003712612600007012512500006112412400005412312300002a12212200001512112100000e12012000001211f11f00000611e11e00007a11d11d00002611c11c00000c11b11b00000311a11a00007911911900004f11811800002511711700000211611600006808508711511500004d06606811411400004204d04e11311300004b08108511211200003604b04d11111100003f07107511011000002c03f04110f10f00006207007810e10e00003406206610d10d00001c07007110c10c00001c02302410b10b00005406106910a10a00001b02a02c10910900001506106210810800001501b01c10710700003b04604e10610600001907c08010510500001903b03f10410400003003a042,
0x4204d04e16616600004105805a16516500003704104216416400003604b04d16316300002d03603716216200003f07107516116100002c03f04116016000002402c02d15f15f00006207007815e15e00002303403615d15d00001c07007115c15c00001c02302415b15b00005406106915a15a00002a05405815915900001b02a02c15815800001506106215715700001501b01c15615600004705305b15515500001402102315415400000f05305415315300003b04604e15215200001903b03f15115100000e01901b15015000000a00e00f14f14f00003a06c07514e14e00000901201414d14d00002602f03714c14c00000c02602a14b14b00000507a07c14a14a00000500c00e14914900000302f03014814800000300500614714700006a07908814614600004f06a07714514500002504f05814414400001d07908114314300001d02502d14214200000206a06c14114100008814014000007713f13f00008513e13e00005b13d13d00004d13c13c00005813b13b00008113a13a,
0x1a01a000001203003419f19f00000901201419e19e00000600900a19d19d00002602f03719c19c00000c02602a19b19b00000507a07c19a19a00000500c00e19919900000302f03019819800000300500619719700006a07908819619600001d07908119519500008819419400007719319300008519219200005b19119100005819019000008118f18f00002d18e18e00007018d18d00003418c18c00005418b18b00001518a18a00005318918900002118818800007c18718700000e18618600006c18518500000918418400007a18318300002618218200000318118100008818018000008717f17f00007717e17e00008517d17d00005b17c17c00005817b17b00003717a17a00008117917900002d17817800007017717700006117617600005417517500002a17417400001517317300005317217200007c17117100003b17017000000e16f16f00006c16e16e00000616d16d00007a16c16c00002616b16b00000c16a16a00000316916900006808508716816800004e05a05b167167,
0x1cd1cd0000461cc1cc00003b1cb1cb00000e1ca1ca0000121c91c90000061c81c800007a1c71c700000c1c61c60000780870881c51c50000690770781c41c40000680850871c31c300005b0680691c21c200004e05a05b1c11c100004d0660681c01c000004204d04e1bf1bf0000370410421be1be00004b0810851bd1bd00003604b04d1bc1bc00002d0360371bb1bb0000710800881ba1ba00003f0710751b91b900002c03f0411b81b80000240800811b71b70000620700781b61b60000340620661b51b50000230340361b41b400001c0700711b31b300001c0230241b21b20000540610691b11b100001b02a02c1b01b00000150610621af1af00001501b01c1ae1ae00004705305b1ad1ad00002104704b1ac1ac0000140210231ab1ab00000f0530541aa1aa00004607c0851a91a900003b04604e1a81a800001907c0801a71a700001903b03f1a61a600000e01901b1a51a500000a0460471a41a400000a00e00f1a31a300003a06c0751a21a200003003a0421a11a100001206c070,
0x20020000004705305b1ff1ff00002104704b1fe1fe0000140210231fd1fd00000f0530541fc1fc00000f0140151fb1fb00004607c0851fa1fa00003b04604e1f91f900001907c0801f81f800001903b03f1f71f700000e01901b1f61f600000a0460471f51f500000a00e00f1f41f400003a06c0751f31f300003003a0421f21f200001206c0701f11f10000120300341f01f00000090120141ef1ef00000603a03b1ee1ee00000600900a1ed1ed00002602f0371ec1ec00000c02602a1eb1eb00000507a07c1ea1ea00000500c00e1e91e900000302f0301e81e80000030050061e71e700006a0790881e61e60000881e51e50000771e41e40000851e31e30000581e21e20000811e11e100002d1e01e00000541df1df0000151de1de0000531dd1dd0000211dc1dc00007c1db1db00006c1da1da0000091d91d90000261d81d80000031d71d70000881d61d60000871d51d50000771d41d400005b1d31d30000701d21d20000611d11d10000541d01d000002a1cf1cf0000151ce1ce00007c,
0x7a07c22e22e00000500c00e22d22d00000302f03022c02f00006a07908822b22b00004f06a07722a04f00002504f05822922900001d07908122822800001d02502d22722700000107907a22600100008822522500007722422400005822322300008122222200002d22122100002a22022000001521f21f00007c21e21e00004621d21d00000e21c21c00000621b21b00007808708821a21a00006907707821921900006808508721821800005b06806921721700005a07507721621600004e05a05b21521500004d06606821406600004204d04e21321300004105805a21221200003704104221121100004b08108521021000003604b04d20f20f00002d03603720e20e00007108008820d20d00003f07107520c20c00002c03f04120b20b00002408008120a20a00006207007820920900003406206620820800002303403620720700001c07007120620600001c02302420520500005406106920420400002a05405820320300001b02a02c20220200001506106220120100001501b01c,
0x25925900003a06c07525825800003003a04225725700001206c07025625600001203003425525500000603a03b25425400000600900a25300900000c02602a25202600000507a07c25100500000500c00e25025000000300500624f24f00006a07908824e24e00001d02502d24d24d00007808708824c24c00006808508724b24b00005a07507724a24a00004105805a24924900003704104224824800004b08108524724700003604b04d24624600002d03603724524500007108008824424400002408008124324300002303403624224200001c07007124124100005406106924024000002a05405823f23f00001506106223e23e00001501b01c23d23d00000f05305423c23c00000f01401523b23b00004607c08523a23a00003b04604e23923900001907c08023823800000e01901b23723700000a00e00f23623600003a06c07523523500001206c07023423400001203003423323300000603a03b23223200005d07a08723123100000c05d06123023000000c02602a22f22f000005,
0xa50a60a70a827f27f0000a30a40a50a60a70a827e27e0000a30a40a50a60a70a827d27d0000a30a40a50a60a70a827c27c0000a30a40a50a60a70a827b27b0000a30a40a50a60a70a827a27a0000a30a40a50a60a70a82792790000a30a40a50a60a70a82782780000a30a40a50a60a70a827727700007808708827608700006907707827507700006808508727408500005b06806927327300005a07507727207500004e05a05b27104e00004b08108527004b00003604b04d26f03600002d03603726e03700007108008826d08000002408008126c26c00002402c02d26b26b00006207007826a07000002303403626903400001c07007126801c00001c02302426726700002a05405826605400001506106226501500001501b01c26426400004705305b26304700002104704b26226200001402102326126100000f05305426000f00000f01401525f25f00004607c08525e04600003b04604e25d03b00001907c08025c01900000e01901b25b00e00000a04604725a00a00000a00e00f,
0x2a40000a30110500552a32a30000a300806b06e2a22a20000a300803903c2a12a10000a300801701a2a02a00000a302929f29f0000a300829e29e0000a30a50a707f29d29d0000a30a50a707e29c29c0000a30a50a706f29b29b0000a30a50a707d29a29a0000a30a50a706d2992990000a30a50a707b2982980000a30a50a70512972970000a30a50a70502962960000a30a50a70112952950000a30a50a70082942940000a30a40a60862932930000a30a40a60762922920000a30a40a60832912910000a30a40a60822902900000a30a40a603528f28f0000a30a40a607f28e28e0000a30a40a607e28d28d0000a30a40a606f28c28c0000a30a40a607d28b28b0000a30a40a606e28a28a0000a30a40a60602892890000a30a40a606d2882880000a30a40a60132872870000a30a40a607b2862860000a30a40a605e2852850000a30a40a60512842840000a30a40a60272832830000a30a40a60082822820000a30a40a50a60a70a82812810000a30a40a50a60a70a82802800000a30a4,
0x110500552c92c90000a40110440492c82c80000a400806b06e2c72c70000a400801701a2c62c60000a40282c52c50000a401e2c42c40000a40172c32c30000a40a50a80822c22c20000a40a50a807e2c12c10000a40a50a806f2c02c00000a40a50a806d2bf2bf0000a40a50a80512be2be0000a40a50a800d2bd2bd0000a40a50a806b2bc2bc0000a40a50a80502bb2bb0000a40a50a80442ba2ba0000a40a50a80112b92b90000a40a50a80082b82b80000a40a50a82b72b70000a30590830862b62b60000a305507f0862b52b50000a303e07f0842b42b40000a302b07f0822b32b30000a304806f0762b22b20000a303307e0832b12b10000a303306f0742b02b00000a302907d0822af2af0000a303106d0742ae2ae0000a302806d0732ad2ad0000a302006d0722ac2ac0000a301302802b2ab2ab0000a305107b0862aa2aa0000a302707b0822a92a90000a301f0510572a82a80000a301804504a2a72a70000a300d07b07e2a62a60000a300d01f0222a52a50000a301e0500572a4,
0x803903c2ee2ee00000801701a2ed2ed0000a505507f0862ec2ec0000a502907d0822eb2eb0000a503106d0742ea2ea0000a502806d0732e92e90000a501302802b2e82e80000a505107b0862e72e70000a502707b0822e62e60000a504406b0762e52e50000a501e06b0722e42e40000a501e0500572e32e30000a50170500562e22e20000a50110500552e12e10000a50110440492e02e00000a501103903e2df2df0000a500806b06e2de2de0000a500803903c2dd2dd0000a500801701a2dc2dc0000a50082db2db0000a40590830862da0a40000a405507f0862d92d90000a404806f0762d82d80000a402206f0722d72d70000a402907d0822d62d60000a402906e0732d52d50000a403106d0742d42d40000a402806d0732d32d30000a402006d0722d22d20000a405107b0862d12d10000a402707b0822d02d00000a401f0510572cf2cf0000a40180510562ce2ce0000a400d01f0222cd2cd0000a404406b0762cc2cc0000a401e06b0722cb2cb0000a401e0500572ca2ca0000a4,
0x3180000a600b02e0333173170000a600405c05f3163160000a600402e0313153150000a60040100133143140000a60733133130000a605c3123120000a60723113110000a60573103100000a605130f30f0000a605c30e30e0000a604330d30d0000a601030c30c0000a60a70a808630b30b0000a60a70a808230a30a0000a60a70a807e3093090000a60a70a806f3083080000a60a70a807b3073070000a60a70a800d3063060000a60a70a805c3053050000a60a70a80433043040000a60a70a802e3033030000a60a70a80103023020000a60a70a800b3013010000a60a70a80043003000000a60a70a82ff2ff0000a60a70a82fe2fe0000a60a70a82fd2fd0000a60a70a82fc2fc00001a0320352fb2fb00002805f0652fa2fa00002005f0642f92f900002705e0652f82f800001e0500572f72f700001704404a2f62f600000806b06e2f52f500000803903c2f42f400000801701a2f32f30000290600652f22f200001a0600632f12f10000110500552f02f000000806b06e2ef2ef000,
0x33d0520000a705107b08633c33c0000a700d07b07e33b33b0000a700d04504833a0450000a700d01f0223393390000a70110500553383380000a701605c0633373370000a700b0430483363360000a700b03803d3353350000a700b02e0333343340000a700405c05f3333330000a700402e0313323320000a70040100133313310000a705c3303300000a704332f32f0000a605507f08632e0a60000a603e07f08432d32d0000a603d07e08432c32c0000a603307e08332b32b0000a602206f07232a32a0000a602907d0823293290000a603106d0743283280000a60310520593273270000a602806d0733263260000a602805f0653253250000a602006d0723243240000a60200520573233230000a605107b0863223220000a602707b0823213210000a602705e0653203200000a602704504c31f31f0000a600d07b07e31e31e0000a600d04504831d31d0000a600d01f02231c31c0000a603805c06731b31b0000a601004304931a31a0000a600b0430483193190000a600b03803d318,
0x3683680000a806b3673670000a80503663660000a80393653650000a805c3643640000a80433633630000a80383623620000a802e3613610000a801636036000002906006535f35f00001704404a35e35e00001104404935d35d00001103903e35c35c00000806b06e35b35b00000803903c35a35a00000801701a35935900003805c06735835800001605c06335735700000405c05f35635600004006406735535500003505605935435400003c06006735335300003206e07435235200002906006535135100001a06006335035000001a03203534f34f00002705e06534e34e00001f05e06434d34d00001805e06334c34c00001105005534b34b00000806b06e34a34a00000803903c34934900000801701a34834800003805c06734734700001605c06334634600001604304a34534500001004304934434400000405c05f3433430000a70590830863423420000a705507f08634107f0000a702206f0723403400000a703206e07433f33f0000a703106d07433e33e0000a7031052059,
0x4938f38f00001003803e38e38e00000b04304838d38d00000b03803d38c38c00000b02e03338b38b00000405c05f38a38a0000040100133893890000a80590830863883880000a804806f07638706f0000a802206f0723863860000a80290600653853850000a802806d07338406d0000a802006d0723833830000a805107b08638207b0000a802707b0823813810000a802705e0653803800000a801f05e06437f01f0000a801f05105737e37e0000a800d07b07e37d07e0000a800d01f02237c37c0000a804406b07637b37b0000a801e06b07237a37a0000a80110500553793790000a80110440493783780000a801605c0633773770000a801604304a3763760000a80100430493753750000a801003803e3743740000a800b0430483733730000a800b03803d3723720000a800b02e0333713710000a800405c05f3703700000a800402e03136f36f0000a800401001336e36e0000a802736d36d0000a800436c36c0000a808236b36b0000a807336a36a0000a80723693690000a806e,
0x3ba00001604304a3b93b90000100430493b83b800001003803e3b703e00000405c05f3b63b600003206e0743b507400002907d0823b43b400002005f0643b306400004406b0763b23b200001e06b0723b13b100001e0390403b03b00000170500563af3af00001103903e3ae3ae00000806b06e3ad3ad00000803903c3ac3ac00000801701a3ab3ab00003805c0673aa3aa00001605c0633a93a900001604304a3a83a800001602e0353a73a700000b03803d3a63a600000405c05f3a53a500000402e0313a43a40000040100133a33a30000400640673a23a200003206e0743a13a100002906e0733a03a000001a06006339f39f00002705e06539e02700004406b07639d39d00001e06b07239c39c00001e05005739b39b00001e03904039a39a00001705005639939900001704404a39839800001105005539739700000806b06e39639600000803903c39539500000801701a39439400003805c06739339300001605c06339239200001604304a39139100001602e035390390000010043,
0x22b24424c01622500003c07d0843e303c00003c0600673e20670000290600653e106500001a0600633e03e000001a0320353df03500001704404a3de3de00000801701a3dd3dd00003805c0673dc05c00001605c0633db01600001604304a3da3da00001602e0353d902e00003c0600673d83d800001e0390403d701e00000803903c3d63d600003805c0673d53d500001605c0633d43d400001604304a3d33d300001602e0353d23d20000100430493d101000000b0430483d03d000000b03803d3cf3cf00000b02e0333ce3ce00000405c05f3cd05f00000402e0313cc3cc0000040100133cb0130000350560593ca05600003207d0833c93c90000290600653c83c800001a0600633c73c700004406b0763c607600001e06b0723c53c500001e0500573c405700001e0390403c33c30000170500563c23c200001704404a3c13c10000110500553c00550000110440493bf3bf00000806b06e3be06e00000803903c3bd3bd00000801701a3bc3bc00003805c0673bb3bb00001605c0633ba,
0x3a918739f18318f2181ab37637520006f19b06d20b01e2580750d206f00020d19607d22524323124b0c80cd23e2400be1cd3771b71bd1793c51d51870b017f39d17f0001bd1b72271793911790001f81fa1cd3c11cd00020d19607d09622524308708024e0843e31a71b73831db1f81fa3a537a01608e0eb3b938a23a3e300008420d19607d22524308708024e3a937a0163920eb3e300019620d2250012280c03c523a1cd08e0cd37722918f0b90b52320750b437a00020d19607d09622524308708024e0b01c337a37b1b71e31fa2183a80d318f0840012280c03c523a08e0cd3de2290260b50dd07508400024301608e0eb3b636722e0840000ae19537a07d0002382430c02430000012283c50c00c508e2363e01ba00037a38319a3770000d30e32560d300008708024e3a909619620d3771f820a37018719a1a905f09737a37b18f1e30d80750dd0540d30e325618700008708024e1941961ba1c53a91960003d40163ba08e1e600008708024e1e51e620d21a3d420d00008708024e225,
0x3573581510da0000ae0930ac35935a1601611513261490000962fc2fe0ab0ac14534a2fe00023612014914f1503481200000b209636136f1bf3632173c20571e01fe06d3bd20c0da0000963613b93bc1f53610000961f73c33bd2051f503e3632331bf3613610000960dc0d30db0540d025607517f1e60103d23ce1f61e60001e63d51f71e60002080660100100000963703cc01320817f0000ae09619a39f0c80cd23f0c22380dc19604b0d303708024e22f24420d06f1cd17f06d20a1e120e3d206f0000d90da0dc0370dc0002442432440000a20a00a20000d90de0460e70540d225401917924739f0b50b424a1790000b622b24409e3da17900004601900522e23823a21e3de2380000b50bf21e0b50001ea0b106f0000b20b10970b019a3700b10000c00c20be2420c200023a2470c039f00020d1963771bd1b717f3e307d09622524308024e0c80cd22f23f1790c00b923623206f17139f36c3a804617f00018f0eb0b50b407539f00020d1963771bd1b707d09608708024e3980b019a,
0xc80cd23f0c22380dc0870b019a24e0ae3a519604b0d30370db0540d022f09f0a00802443da2560752360ea3561e61623271601612f632432635d1631672d232700039f0c80cd23f0c22380dc04b0d30370db0750540d025622f24e09f19619a0870b00ae3a50802443da0ea3562360a01e616209308f0aa0a90ac08e09622135e3591671662d206f3281983272940b11e709b3270001dc1d91dd01f0570b232700008f0aa0ac32732818914614127b1d91dd33c32800019019c3272d20000ae09308f0aa0a90ac2a135c2f62a010410f1102d22d32880ff19019c1461452af32332716216200015b15c3242f60000ae09308f0aa0a90ac0ea11e1e62a135c1032a02ed15c0e92a22f60fd1060911e60000ae09308f0a910410f1100912d310319c2d410300015115235e1e60000ab0ad3563573581513560003da0b00ae3a50eb0960c80cd23f0c20dc0d30370db0540d022f09f0a02322210752363a23921b81e608e3640b20da0660763b93631e420c1c10573bd1dc2fe0ea1490ab0ad356,
0x3a83a71c017f00004b39f0c80cd23f0c22380dc08024e17f1951b71bd18f3a819500039f0c80cd23f0c22380dc19604b0d308024e2443da2210370db0540d025608722f17f39c1710eb3a30070920ab0ac08f0a90aa28217f0003a53a33a41b53a300039f0c80cd23f0c22380dc08024e24404b3da0d30370db0540d02560750870ae0b019a0963a50eb32717f0da0ab0ad3563050ea0102fc3ce1ca17f00039f0c80cd23f0c22380dc24e04b0d30370db0540d02560ae0b019a32717f2440800871960da3a509622f09f0a03da0752360930ac08f0a90aa35d3480ea1e635e3591621671662d206f32414614112232512432329427b1e709b1840da0001ed1f433b32300008f0aa0ac12214232318927b1ed1f433b1220003243261423240000ae0930ac2323490ea1e61622f616016135d3261671662d235d00034934a16134900039f0c80cd23f0c22380dc08024e24404b3da0870b019a0ae3a50eb0960d30370db0540d022f09f0a023223608e3272fc0ab0ac34834934a16132700039f,
0x38e09723e0b039338e0002151f339505706e1fe3950000960970993950001a61a539f0c80cd23f0c22380dc08024e24404b3da0870d30373a30eb0961950db0540d022f09f0a02322363950b019739323e38e1b21b301f36837220a1ee1f21f30993cc06e08e1ee0000dc24e08008704b0d30373a30eb0c20db0540d009f0a02322363950b03930961e908e3853623681f336800023e1e93d41d12012040551e900005f3d41f63d40000b21e905f1e90000eb3950b009608e3623681e51e420c07b3c21900b21eb38538500039f0c80cd23f0c22380dc08024e24404b3da0870d30373a30eb0db0540d022f09f0a02322363950b039323e19709619525609c3861fb1fc01308e3b80551fe0b209901f01f0000960dc04b0d30370db0540d025624e0cd0c822f37220a1ef1f309901338608e1fe07638600004b08024e37c07e20a2101e13d320a00019709639f0c80cd23f0c222f2441ed1f409c07e1cd09c0000ac0ab3483493490000dc0d30db0540d02560753a317f1a51a63a63a30003a9,
0x5400f1e30d43dd0801e30002580750d20de0000dd0de0cf2580cf0002443c209e0962622380dc0d80d60870d30750dd21f0552001ef3812181e305f1e300038119a19719907e38100009636f19819c38106d19638100009e09f0d40e40a025621b0dc26200039f0cd0c822f09e09f23f0c23da2672210d40e40a025621b0dc26700039f0c80cd23f0c223622f2440b62620363dd0e026726b00e0d626700039f0cd0c822f2440b63de0d326b0b600009e24426c04b2223da3da0000cd0c822f0763b920c38e00039f0c80cd23f0c22380dc08024e24404b3da0870d30373a30eb0961950db0540d022f09f0a02322212361a51a61ee1a419d38e3683623633951eb1eb0000dc0d30db0540d02561ca08e3d43cc0103680000dc24e08008704b0d30373a30960db3623631f92132153cc3723680570b20971eb0b03801eb0002101e038136800019018e07b37e1e13720000dc24e08008704b0d30373a30eb0960c20db0540d009f0a02322363733721f92133cc08e39507e20a20d1e11b23c5,
0x20c36738e0000cf39f0c80cd22f23f0c209e09f2570d104b0d303724426c3de0872381e338e38e0000cf39f0c80cd22f23f0c209e09f2570d104b0d303724426c3de0872380963951e33b91f720b36036000008e3683d01e30003601f23950b039f0cd0c822f09e09f2440cf23f0c22570d126c04b3de2380870d30373a30eb1950961e30b236437023e1971993b838020018e20a3600003950b039f0cd0c822f09e09f2440cf23f0c22570d126c04b3de2380870d30373a30eb0963cc08e1e30b236437023e1971993b809920038037119c3600000b039f0cd0c822f09e09f2440cf23f0c22570d126c04b3de2380870d30373a30eb0db1952672360961f92132153cc08e1e30b23701eb19736039537220b3803950000e10d12580d10002440dc23800e0df0e10d125725700023600e21c2593dd00e00039f0cd0c822f09e09f23f0c223624409638e1f92132153c220c20b06e1fe0572670cf1e30dc00e21c2593dd1e30000cf0de1e32560e52380d80d60541e30000cf09e09f2362440d2,
0x3b92063691ac3a118e3621c10b01ea3d50db2561952fe3880ea1ec3560931491e632830a32512a2fe0001441263283280003bd3c31fd3c30003951eb39f0c80cd23f0c20cf2670b923222f09e09f2442570d126c04b3de2380870d30373a30eb09638e0d02583cc3620db2561952360b23bd3c33601cd3611ed1fd3630760103b81c11bf1e41dc2332fe07b3663900ea1851b83561493610001eb39f0c80cd23f0c20cf2670b923222f09e09f2442570d126c04b3de2380870d30373a30eb09638e0d02583cc3620db2561952363950b23bd3c33601fd3630760133b81c11bf1e51da1e41dc2332fe07b3663900ea1851b83561493950000963bb37023e0b003e0973bd3c31fd39500039f0c80cd23f0c20cf2670b923222f09e09f2442570d126c04b3de2380870d30373a30eb09638e0d02583cc3621eb1a83911eb00008e3683cf3cc0003bd3c31fe36000039f0cd0c822f09e09f2440cf23f0c22570d126c04b3de2380870d30373a30eb0db09636009738e1f92132153cc08e3663c2193,
0x12014714a2fc30e0941d51d133b30118a19b18b38f32019214c3223341651f23351f200039f0c80cd23f0c223622f2440930ac08f2f00ea34834a14515c34b2f00000aa0a935a35929e1610e92a22ed10110c2f02f000008f0aa0a90ac39f0c80cd23f0c223622f2443490ea35a35929e1610e92a22ed2ee1101e700039f0c80cd22f23f0c209e09f2572362440960cf2670b92320d123826c04b0873de0d30d00372562583a30db38e3cc1eb3953613bb23e03e3c30971e70b009b1853050930ac3490ea2fe1ec35918e35d03e00009639f0cd0c822f23f0c22360cf2670b923238e09e09f2570d123826c04b0872443de0d30370d02583cc3613bb23e03e3c30970b030509308f0aa0ac3951eb1e709b3d50db3a318427b2fe1dd2fe0000960ab0ad30530500039f0c80cd23f0c223622f2440931493490ea1ec00009639f0cd0c822f23f0c22360cf2670b923238e09e09f2570d123826c04b0872443de0d30370d02583cc3613bb23e03e3c30973951eb1e709b1983a31850eb1f53631fd,
0x3b805536e1f91f52041df3d81df0002011de3d41de00009e3a431713c13734413700024439f0c80cd22f23f0c209e09f25703e2200d300e0d626208504b2560d20de1f215b01c3560ea0ad0ab21f23609608e36c0eb18b3013d41ca2011d130036e34614715118d34731839d3962321c119e30f18b00018a18b39718b00008e0962780aa0a91f209739f0cd0c822f23f0c203e22026209e09f2570d308524400e2363a536c2b71ca0e93012ed2ef1af1b110110c2c936c00009e09f00e01c3560ea0ad0ab09609721f25f13613f13d34434515b3993a530d3351c01b53043191761b133008e36c1f91f53d615b0003302173c23792062002053403300000ea09e0963a413731531730315117634733533032f06633500009608e36c1ca1cb33533500009e0962fc30d08e1c236c3971ca1af30130d00034434515b0eb30d19139739918d18a1b232a39900039f0c80cd22f23f0c209e09f25703e2200d326204b0de24400e0d62560d221f25f01c0850960b03a50eb2f00ab0ad3563053160ea,
0xe90f40fa2f90850000de0c80cd23f0c200e2200d601c0d32780a90960972793562c32c40eb18d3a42c30003a93aa1a62c40000960972780a92790c80cd23f0c200e2200d625f2360aa1af1b61b53a40eb1a83b81ab3b01701a63a713c12014b1342c42c32ed0e92c30000aa0a92ee0e92f42c410410f10b2ab2c40000aa0a92ef2ee1102ee00031731913c13c0003ab3ac1a63b80001a81a43ac1a80000c80cd23f0c223639d3961a43a40002780a90961f23a40972791f200009608f2782780001f239f0c80cd22f23f0c209e09f25703e2200d326204b0de24400e0d62560d221f01c0852360ab0ad3560ea15b3b812013431634431413e1b61b531513c1483a40eb39d39619219119e3223a40000960ab2780aa0a924439f0c80cd22f23f0c209e09f03e00e2572200d601c2620d308504b0de3560ea1f20972560d221f25f18b2fc0eb3a51df1741af1b13b80e92f42f310410f2c53b80000aa0a939f0c80cd23f0c223622f2442ed2ef10110c2c93b800009e3a525f0963011371b51de,
0x9727936800008e1e33683cc3ce2133cc00021c21f0d621c0000ce0ca0cb2492490000ce2332420b70bb23f2420000bc0cc0ce2330ce00009e09f2780a909624439f03e0c80cd23f0c223625700e0d601c07025f0fa2201f20850d326204b0de1d117116f0eb2c40b00972791a83b80ad35619d0981cf1201343021de37307e1fa2183331cf0000960970980d601c0702200d304b0de2780a92793560ea0eb21f25623f0c22363013191de13e37830231e13814814d31735224824517a1cf3600552151cf00008e1cf36d1cf00024439f0c803e09e09f0cd23f0c200e2572360d60fa2200d326204b0d80de21f0851f225f07001c38f1a41d13963971a81931d100003e0d639f0c821f1f225f09e0960b02f01993050ad3560ea2fc30c30e1341d13011d10000d60d70540d600001c25f3dd0fa00024439f0c803e09e09f0cd23f0c200e2572362780aa0a90962200d30d626208501c25f21f04b0de1f22c30b02f019a1993052c40ad3560eb0ea2fc30e1d11d530113434413e2810ff1022ef,
0x22d2360960972780a923f0f00cd23a2390bb0ed2123c82bb19336720d2cd3962131f33c92e71fe0ff2e31f30000a93603bd0ee1fe2e33960000dc0960970c30c622d2780a92bb19336720d2363961ad1aa2562ba3bd1f41fb0133782e11da1ab19e0f52e72cd0ff2cd0002041fc2033c83c80000c30c622d2372360a92bb1933963671ad20d1f320c2ba2e73bc1121021fb2cb3781ab2ba0002780c623f0c30cd23a0bb0ed2390f00cf0d104b0d022d2360960970a91e53d02ce2122bb1933961aa1ad37321200004b0d30a92162123671941851932d10ff1022ca2e418e1e136b2120000c30c622d2360960972780aa0a93bd3651c12bb1e41dd3671941851b92d109827a2ce10213014714812b1052e52f42ae1132ce0000c30c622d2360961931c13963731aa1c10002780c623f0c30cd23a0bb0ed2390f022d2360960970a91e53603bd0ee1ff1fe2e31e50000cf0d104b0d30370d00c30c622d2360960972780a92132153ce2bb1933671e51da3c92e71fe0ff2e31e50002780a9096093,
0xbb2490a90960972790ab22d2372360aa2bb2e11931901890f53a02b81751d93012bd12016d3002bd0002610090d70aa0a91d01ca1ce2bb2e11931901892b82c71d91dc10210c2e32e72c62e20fe20d2022d606d1a71ca0003d03d42010100133d21f63d40003d03cf3ce2133d00002610090d70aa0a93c120d1da1e42e72bb1021931892c71c10000c30c622d23606e3c51dc3c10000c30c622d2372360aa0a92ed2ee1f30000c30c622d2372360aa0a90ce39f2280b60cd0b912e12b12d2323672ed2ee3660000f10ef0ed2a93670000c30c622d2372360960973683560dc27821c0ea0cf0d104b0d30d00370db3a33cc0eb2772fc0e91f30ce39f2220f10cd0b90ef2320ed21036536021321505636620c1933670560000ce39f0cf0d104b0c30c622d2370960970763c13d020c1e43653661c13650000c30b92320ce39f0dc2560c622d2372362780aa0962100763c120d2062021f60132e61da2100003602132150560572022101fe2eb2100000cf0dc0d104b0d30370db0d00c623e0c3,
0x960972790ab2610e326b0370c30c622d2370d00e20e02580090870d73a33d437733f0f91dc05723f0cd23a2392490bb1f305602e0f00ed1c12e30ee0e30000ce05703e2280570000960970c30c622d2372362780aa0a906e3bc2b82db20c1893bd2dd2bb2392320f90cd0ce0b922703e0f90000c30c622d2361e41dd06e33f0000962610e326b0e20370e00870d02580093d43a30d72780a90972793560c60c32370aa08e02e36623f0cd23a2392490bb1f30ed0f01ca1cc2bd1c909a1e41dd2de2b810218918418827a2d112f13014819637733f2073770000c623f0cd2780a90960972790ad0ab0c322d2372360aa2bb1931901893a02c717517c1023013732e712021833309a0000c623f0c30cd23a0bb0960972362780a91cc1c809a2bb1931901893a017517c3731cc0000960972780aa0a91e41dd2de2b81021891842d109a1961a437b09a0002610090d70960972780aa0a92bd1e41e21dd2de2b81021891841880982d12cf1963770fe1e12e62bd0002780c30c623f0cd2391f323a,
0x1e40e30001fe1e11e00762e61da0e30000960c30c60d30e70260d10870d02580cf22724d26b0372372360970e30353cc0e020c0e000022d2370260540f905600e0d80340260000e722d2370dc0e202600e0d30000d30e70e70000a908f2790ab2780c30c622d23723603726b24d2271f30560d00e20e00e30672560870350ce21e39f03e2220f10d73a30cd0b90eb0ef0ed2103653601fe2150570e000022d23702600e0540db0560000c623f0c30cd23a0bb24924022724d26b0372360d00e20e00e325808706721b0560670000a90ae0922790ab27800008f0aa0aa00008f0a90a900008f27809208f0000c30c622d23723606e3bc3bd20c20c00024d0c30c622d2392322210cd09f23f2270b922700026b0c30c622d2372392320cd3de23f2210b92210002610090d733f0870c30c622d2372362781d91dc05724023f0cd2393c10160eb3923931b81b93a018918418837e3a00000c30c623f0cd2391f323a0bb0a90f00ed2e30ff0ee2e73c120d3c100022d23702600e0d60f90002780a9,
0xaa0a90e70c30c60260cf0d00d30d103726b23623708e03524d02e2271f30ed1dc3680ad2562580b30b00962be1da1c81c92de2e110e11f0942852be0000c30c60e70260d00d323612f13014714833135211f11f0000aa27a12f27b1891842be2be0000a908f3680ad0b01dd1d91dc27a2e31470fe0ff31619a1973722d01dc00008f0aa0a91f30f00c30c622d2372360ab0ac3491182942961dd20c00008f0aa0a90e00b00e70c30c60260cf26b0d30d108724d0d02560372580963d43a32271f322d23723620c3a00350e92f42f311010f1042ac0ab0ac34929e0ea2ac00008f0e70c30c60260cf03724d26b0d30d10873a32362370d02562580963d422720c0e00b03a00350eb0d71f322d3683560ea2fc0e323f0cd23a0bb0ed3c52ac1da1ed0ee2e91e02ac00008f3680ad0b027a1301472ad31613919a1972ac3722d00ff2ac0000a93681e41e21ff2e52e91131ed27a1301471482ae3c500036809427a27a0000a908f3c52e40ee0ee00008f0d10cf0ce39f2220f10b90ed0e30573c5,
0xf01182961e20000b21d71d83801d80000070960960000aa0a90ae0070920ab0ac28200700008f0aa0a90c30c60d30e70260d02560d70cf2271f30d108725824d26b03722d2372360963a33d40e00b01c90b23050930ac34936427b0350e90ea29e0d70000e00b00e70c30c60260cf03724d26b0d30d10873a30960d025823703e02e0ce3cc0eb24036436400008f0c60c323722d2360e70260cf2273491f327b0ce39f2280f11190cd0b90ef1170ed1162a927b00008f0aa0c60c323722d2360e70260cf2273490ac1f30d023f0f01180cd23a0bb0ed11618927b1dd1d929727b0001891842841890000a908f0aa0e00b00e70c30c60260cf26b0d30d108724d0d02560372580963d43a30d72271f322d2372362ac08e02e3de0b60b30350ce23f0f00bb0ed20c3680ad3561dc2be1d31e41e22de1021c927a12f14727b31618918419a2d11c90000a908f0aa3680ad0b00960e70c30c60260cf2271f31c81c911f09428510e2e00f32e80fe18827b1321332a81c90001891882cf18800008f,
0x12d00019018e31009500008f00722803726b24d0540d102e39f0c80cd23f0b90ed0ef3680ad00136714a14028319018e39b0b00940953162830000073682831850943a43262830002492422420000960070e722924d0370db0540dc26b0d102e03e0770750d02563d43a30e00d718118218312d0930f027b1830000dc2290370db0540d107707524d26b35612e12b12d32112d00022b2250ce24922424124202e02e0000cf0d80542290000dc0e70db0750540e10f003e2250ce24922424124202e0f000000703e2492420c30c60d722d09f03e00022b0f00f00000f00c22290c10cd23a2492420f00000aa0a908f22b0ce0c224439f22e2280c80cd0b92362483491191171163672ed2ee0c200022b04f0ce22b0000070960aa0a908f0dc0db0770750e70540d02563d40cf3a30ac0ab0c30c60e00d722723623722d0b01811821f33490353cc0eb1d82941e20e324023f0f01180272960ed1161e428436a1930f000000708f0540ce0e339f0ef0cd0e300000708f0a90540cf0ab1e21e0057,
0x8f10110100008f10010000008f0ff0ff00008f0fe0fe00008f0fd0fd00008f0f10f100008f0ef0ef00008f0ed0ed0000070903680ad1473431410000a90aa08f0ab0ac1410902a20fd0900000c00bf0c424a27700022f21f0bd0d50000e70d10e20540e80e60000e60e80d52550e80000d10540e60d52560d100018e0e722b2280c00c52380d30260d102600008f0960070e70dc22903726b24d0db0750770543a30d00d12563d402e03e18324239f2280010c80cd0c023f2480c20b93682333560b33cc0eb0ea2770f10ef0ed1ed13014714827d19018e39b0b019c3053030b20662083bf18e0000aa0073680ad03726b24d0540d102e0c80cd23f27d18f2d02d618519d1ac31639d0b027d00003726b24d0540d102e39c2fd3111e013b27d27d00013a13929019639c32619a39c00031131019331100008f0aa00722803726b24d0540d102e39f0c80cd23f0b90eb0ea2770ed0ef0f100128313913b09512d2fd1e11e02e62c22eb1ed0e30b11ed0000aa00736818f2d02d61850941ac39d,
0x9633633600009633433400009633333300009633233200009633133100000731b31b00000731a31a0000073193190000073173170000073163160000073153150000073143140000073123120000070963043040000070963023020000070963013010000070962ff2ff0000aa2fb0aa0000a92f70a90000a90aa2f52f50000a90aa2f42f40000a90aa2f32f30000aa2f22f20000aa2f12f10000a90aa2ed2ed0000a92e52e50000a92e42e40000a92e12e10000a92e02e00000a92df2df0000aa0a92de2de0000a90aa2dc2dc0000aa2d52d50000a92cc2cc0000a92cb2cb0000a92ca2ca0000a92c92c90000a92c82c80000aa0a92c72c70000a92bc2bc0000a92bb2bb0000a92b92b90000aa0a92b82b80000a92b72b70000aa2af2af0000a92a42a40000a92a32a30000aa0a92a22a20000a90aa2a12a10000a90aa2a02a00000aa29f29f0000aa29a29a0000a92962960000a92952950000aa0a92942940000aa28b28b0000aa28a28a0000aa2892890000a927927900008f102102000,
0x2d02a80fe28b0000071421440ac3221aa28b0ff1022a42d510028b0000b018e0e60050191490ab0ad3123120002352310e618e2380262440050973b227918016e34711a11c11d3211860001bf1c03aa3890000c80b823438d1ae1a538938d0000c80b82340eb38d18a18638918a0000c80b823538b38c38d1bf38d0000ab0ad34334634715134700008f1f308f00008f3673670000073680070000071cf1cf0000072c32c30000072c42c400008f2ee2ee0000961de0960000072f02f000000730530500000717f17f00009600709d09d0000960070990990000960070980980000960070970970000070940940000963bb3bb0000963ba3ba0000963b63b60000073aa3aa0000073a93a90000073a83a80000073a73a70000073a53a500000739339300000739239200000739139100000739039000000738d38d00000738c38c00000738b38b00000738a38a000007389389000007096375375000007096374374000007096373373000007096371371000096007370370000096337337000,
0x3af1ad3ab0000ce2492420c70d323f0c30bb2340d300018e0e22590e60192552310ce2492420c723d21f23c0352310000e201525518e2540e600501924402623809e0a22310160d52772222470c80b802f2340c918a17f38d38c18616b1781b83b023100023518e0e601902609e2442310162380e22590e71861b91a63ad16c1693120ea1413470070ac1351311431462a23261020fd1011442d02a80fe18600032131e13513500018e0e22590e60053b23b13ad1ac3ad00002609e18e0e22590e60053aa0b03b03ac1861ac18600002609e18e0e601917f2350e22590051b01aa38c1b93aa0b03b03ac1861ac38c00002609e18e0e601917f1a51b02442310160e225900507438c0ea3123b23b11ac38c0002310e618e23802624414134738c38c00038c09727938c00000702609e0e618e16c16931228b32113114632638c0001a51b023518e0e601902609e2442310162380e22593891860b019816c3aa1b93120ea14134728b31f3213201681aa0000070ac14414228b1462a21020fd101,
0x2470bf24a0b039316a0070ac2942953bb1fc27c0f51081072f137300022f22d0bd0c12340bb1a624122b2300ba2470bf24a0b039316c16a0070900ac2072941fb1ef1fd37130633920819714337032b3091fa16304537000022f22d0bd0c12340bb1a624122b2300ba2470bf24a0b039316c16a0070900ac1252a210e3732072941fb1ef1fd33914315d32b37300022f22d0bd0c12340bb1a624122b2300ba2470bf24a0b039316c16a0070900b21f71c61c73713091e82071433392070000070ac2a210110222f22d0bd0c12340bb1a624122b2300ba2470bf24a0b039316c16a0903730b21f71c61c73713092ec1e81281d30453730000070ac2a21011022942e11fc1ff3732e017c0a42d91131772df3082163730000072953380ac10e1292a23bb0003b63bb3ba1f71f70000900ac34d35114234d0000f810c10e2f110e0000972791a600009e0ab3472ff0ea2ff00039238a3931a639300018e0e22590e60050190070ac35a35935b16135b0000d302609e18e0e22590e60050193a83ab,
0x17e3751b437821a2810ff2d70f51081072f12d70002802de1251f433137800024110110e2e12130003741481470ab30122f22d0bd0c12340bb24122b2300ba2470bf24a34711d0972132012040663421b51b439317715228121a37b2bc17c10127e3420000ff1022cb1520001e83753420002180663420660000970ab30122f22d0bd0c124122b2302340bb0ba2470bf24a3470ad23b1f73053331ce1d01b51f61f43022b93792dc12510e1c410728c2130000ab30122f22d0bd0c12340bb24122b2300ba2470bf24a34711d0ad31e09419f1a109732c1e83191271661522131f73331ce3743781f93740000972012043743781f92130522130000971c030539320120417c3791e800022f22d0c10bd2340bb0ba2470bf24a24122b2300071a60900b039316a16c1e819831e14312831c31d1bc12800022f22d0bd0c12340bb1a624122b2300ba2470bf24a0b039316c16a0070903730b21f71c61c73713091e814312833904520f1e800037022f22d0bd23b3731a60c124122b2302340bb0ba,
0x16331c31c0000972c72b82131fc2c700022f22d0bd0c12340bb24122b2300ba2470bf24a34711d0ab0b039316c1e831714831e09420000022f22d0bd23b0c12412301fb1ce2012003c71ce00009722f22d0bd0c124122b2302340bb0ba2470bf24a3470ab23b3022b912510e28c0f51081072f128c0001c317d39317d0000ab30122f22d0bd0c12340bb24122b2300ba2470bf24a34711d0ad23b3741470f61291273191bf1c032c3053933161650b22012041a42131e81772c737828c28a19c21a14d30a2d53312021091f42dc1e80000ad1470ab1c03161a43052011e830219c14d3291e80003741481470ab30122f22d0bd0c12340bb24122b2300ba2470bf24a34711d0ad23b3420b03053933160b22012040662132d72f20f617717e30237530b12514d1a421a2b02892e51140f60003012042010b237828c21a12507f0f600010022d22f0bd0c12340bb0ba2470bf23b2300f610a2f22f200023022f22d0c10bd23b0b22012042132340bb24122b0ba2470bf24a34711d0ab2e127e17c,
0xbf24a34711d0ab23b3053930b216a1751ef3022b937912510e20421929b0f51081072f11750003050b222b2470bf24a3470ad0ab20120920833414817d21821733b2bb1ef1012de1ef00022b2470bf24a39333612716631b1a22bc37b10210117d29317d0001801a23221a200022f22d0bd0c124122b2301ae1af1733921730000ab22f22d0c10bd2340bb0ba2470bf24a24122b2303011ce2000971ab1d01c43791b61773931b600024a22b17e1c43931c400022d22f0bd0c12340bb0ba2470bf23b2301d03c81d00002000ab3011ce22f22d0bd0c12340bb24122b2300ba2470bf24a34711d23b28c2c719e1ab1e831714831c31e31917d1ab0001f42000ab3011ce28c23022f22d0c10bd23b2c71ab15209719e0982340bb24122b0ba2470bf24a34711d1e81b517d3053192041272132bc21a07f29a33c14d1e80002000ab3011ce28c23022f22d0c10bd23b2c71ab15209719e0982340bb24122b0ba2470bf24a34711d1f41fc09d2131a42cc2cb31911112731c2b12b62f21f4000148,
0x2e72ec1f12e700022b21a1d61f71d60002411c41772d92d900022f22d0bd0c12340bb1b11a624122b2300ba2470bf24a0b039316c16a23b00712834d09014614515e31e1983703381d027c2f22a30f51081072f115e00033807f0b21c71f733800024a22b1d433807f0b21d61f737900022f22d0c10bd2340bb0ba2470bf24a24122b2301b61731750b01b10972bb1011271d43792091d21f71b100024a22b2191d41f71d40001750b00971b61b117322f22d0c10bd2340bb0ba2470bf24a23b24122b2302c92bb10e1272191d41f72bb0001750b00971b61b122f22d0bd0c124122b2302340bb0ba2470bf24a3470ab2de3021ce29312912729b3362f21ff2bb1270001750b00972de3021fd2e40ff1ce2bc1c51b61b117322f22d0bd0c12340bb24122b2300ba2470bf24a34711d0a62931252f229b2930001750b00971b61b117322f22d0bd0c124122b2302340bb0ba2470bf24a3470ab23b3022b93791251d029b0f51081072f13020001b617322f22d0bd0c12340bb24122b2300ba247,
0x17700015921322f22d0c10bd2340bb0ba2470bf24a23b24122b2301f01d01d40f534d11b1210071a62a30ac0b010e2f13932a216a16c1462c01c41770a612100022d23022f0c10bd2412340bb0ba2470bf1f01d41d015921324a23b22b0ad1570071a62a30ac0b010e3932a216a16c1462f12c01c41770a60f500022f22d0bd23b0c12412300f51081072f12f100015921322f22d0c10bd2340bb0ba2470bf24a23b24122b23027e0ad1570071a62962a30ac0900b00b210e3931f72a216a1c61c714607f33c1f00993711981f000022d23022f0c10bd2412340bb0ba2470bf15927e1c421324a23b22b34d11b1211a62962a30b00b210e3931f727f16a16c17c1c61c71082d82c111527e0000c10bd2340bb0ba2470bf24a24122b34734d00734d00021322d22f0bd0c12340bb0ba2470bf22b23012315a15914134e15900022f22d0c10bd2340bb0ba2470bf24a23b24122b2301b10071a60ac0b039316a16c15e2a21020fd10110e2d92e73081ce1d02132ec0b21c71f721300024a1d41d6,
0x23d0000d10a00e42560e400018e0dc0c023d23b08008704b0d60cf25f21c3e023d0000c10c023b0ce23f0bb0cd23224f21d0a008700e18e04b0d60cf22925f21c0650ce00024f23b0c00c10ce23f0cd0bb23221d0a023d2130460050d000e00e0000dc0d304603b00a21d03c21d0000ce23f0bb0c023d23b21321b0dc0c324f24f0002562580e50800d618e00921b24f3dd21b00004604b0d60cf0d60000c023d2130dc0d300e04603b0e10c30000d40d10a00000c021322b23409e09f0a00c10ce0bb23f0c100021322b09e09f2572250d40d10c10002130c02340a10ce0bb23f0c00000c00c10c32450c000022b23409e09f0a00a10dc2250d40d10a100022d22f2300c10bd22b2412340bb0ba2470bf24a2132f234711b2130001212f210115921322f22d0c10bd2340bb0ba2470bf24a24122b2300071a60ac0900b02a239314616a16c34c2c01ce1d03382f200023424112515715634c34c0000070ac2a214624122b24a1a60b03930901772c01d41d637933c1f12c00002411c41770a6,
0x13f35228614714833e2813a43143163151b51380000e423a24420d33e1ea33e0001cd1ea1ea00033e33133320833e0000e422523a19617119a3a43a400028e31a3141a91a900025718e0dc0e404b0cf0d625f0800c02b11080f22b42ae1100aa18c28e31a2871a918c00018e0dc0e404b0d824e0870800de35613d13f0ad0ab2290d62562f80cf25f2a92a614c1651083552b415f2921141f11100aa28618c31a1c31921a93a52860000dc18e0e404b0de0d624e08708028f1b51b418c2c406418c00031728f1ae28f00029128e28619f2860001f10e41a02801961f10000e420d29d2981f11f10000dc0e424e08718e2a71101a01962921c31921a93a52920000e428128e28620d1a02801a00000ad0ce2a914c1653523551543520003541380ce2aa2a610a13800014814d3520ce0000ad2b52a61483542b110d2b316015f35535400010810a2b52b50000c02492132380e80e60e404e2570e12502570000bd0be23f0c00002130c00ce23d2380e80e60e404e2570e125023d0000dc23d0e4,
0x35035316035300023d2490c023a0c92132570dc0e424e09f23f2280b92361380c200718e04b0cf0870800de35612c12e2290d62560ed24425f3e00e92f82af0f10ea2320961472a62862b509600021323d2570dc0e424e09f2490c023a0c923f2361380c200714c0f108708018e04b0de35612e0cf12c0ad24418c10d33e2b50961ea33233133320809600018e0dc0e404b0cf0d624e08708029d29c0960960000dc0e424e08708018e04b0de0073560ad0d80cf0d613f13d33e1a928129d3a40963163011af33e00021323d2570dc0e424e09f2490c023a0c923f2361380c200714c0f108024408718e04b0cf0d625f3e00e90de35612e0ea12c0ad2280b92320d82b12b513f13d16535518c15f18c0000f13672af14814d2b310810d2b12af0000dc0e424e09f2280b923208024408718e04b0cf0d625f3e022922508f0ef0e91380070ac3490ea11729f1380000dc0e408718e04b2290d625624e09f2280b922523208f0ed0802440cf25f3e00e92f80f10d80de0ab0ad35612c0ea12e138,
0x1f520d1102280ea1602813a41960ad0ab11410d1c330531620912029d14d1c30000b01c32cc1c30000e420d0ad0ab14a13e1402ae2ad11410d14b2b210a2193331f616015f3551600000b20e40800cf25f2f30de2f410f10411008724922523a2442de0763970b03051f52e51142ae2992811ea2e92ea21120e01e1f50000e41963a42d42d319c2990000e414a1402ad2ae14c2ae0000b22de0e42181f52bf19628114a1402991f50000e42802bf1403a42812bf0002bc2b70eb19318d39739700024408e1ba0761fe0760000b20973050b00b20000ad0ab2193053370b01f62060972b93011af1f60002092192ec2190000ad0ed0f12282442af35314d1542a635510a1652aa14d00023d2570dc0e424e2492250c023a0c923f23624421309f2280b92322ed0ef0960960002ed2ee2ed00023d2570dc0e421324e09f2490c023a0c923f2361380c200708708018e04b0de35612e2440cf0d625f3e00ea12c0ad2280b92322562290e90f10ed2f82af09635314d1542a635510a1652aa096000,
0x4b2290d62560ed0de0b40e924b0c90ef2f80f70f12af14c2b111410d2c83a428d16f1991a31a53942c80000ad0ab3163150b01b51c02c82c80001e721323e2492440c023624c2400ab1cf2280b92322ed2570dc0e408718e04b2290d62560ed0de0b40e924b0c90ef2f80f70f11201472a61200000dc0e424e08708018e04b0de35614a13e1402ae2ad11414b2b214a00021323d2492440c023623a0c923f2570dc18e0e422508008704b0d60cf0de25f3e00962f00ab1cf2280b92322ed1e71e70002491a62f02f000009623d2570dc0e40802492440c023608718e04b0cf0d625f3e00de22523a0c923f2131e70ab1cf2281c30b91e70000071e71e700023d2490f12282570dc0e408718e04b2290802440c02360cf0d625f3e00e90962f30de2f410f1042fa1100d824e23a0c923f2133560ea1f520d1602811963a42d31c32992d41be1bb39a3b00eb1c300021323d2490c02570dc0e423a0c923f18e04b0d60d80802442360870cf25f3e00960e92292f30de2f410f1042fa0f124e356,
0xbd0be2770a20e72232220d224900022b09e09e0000c822b22b0000fa0c50c60c82460c80002131e723e2402490c025724424b24c2360dc18e0c90e424e04b0d60cf0de22925f3560070ac0fa09f2280b92912322ed0b43490e90ef11729f0fa0003561e723e25718e0dc0e404b0cf0d625f0de0800c023624924c2442130fa2f00fa0003560071e723e2570dc18e0e404b0de0c023624924c2442402130b92320b43490ea2910001e723e2570dc18e0e404b0de0cf24e08708035629112c12e2c83560001e721323e2492440c023624c2400ab1cf2280b92322ed2570dc0e408718e04b2290d62560ed0de0b40e924b0c90ef2f80f724e0803560ad0cf25f2f32f411010414a1202c814b1343672ad14814e2913163153141b52910001e723e2570dc0e408718e04b2290d625624024924c2131cf2280b92440c02362322ed0ed0de0b40e924b0c90ef2f80f12b310d0cf24e3a42902911be19c32d2c32910001201e721323e2492440c023624c2400ab1cf2280b92322ed2570dc0e408718e,
0x15111d11c11a18a38d0be05431317817b1522cb2a91000fe2ca1610000e40dc0e80e604e0e10540d42500470fd2f52cb0fb0fe2ad2cb00024222b2470c42340c90dc0e42380050462493da0be0e72230d225423135b09438d0eb3ab3ad1b31b93ae3ae00024522b24424723524c0fa38d3933913901c038d0000b824422b24c2350c934711c11a0ad0ab0b009439332016b0940000c42470dc0e424422b24c2350b80c92423da0d22540460e20e70052380071a635b0ac0900b039316916b16c1351431462a21020fd1012d00fe2a40a91440fc3202a515a35b0002422340dc0e424c0c82440070900460e20e72380be32113514428b3221c41350000c90c42452450002472340c90c90000c42422472470002350fa0c40c40000b80c82352350000b80c82342340000fa2420b70b82470b80000e40dc0dc0000c82420e42250e40002420c824c24c0002422442440000fa2420c72420000c80dc2620462490d30a12380d300009e22b09f0e80540d42620a22620000fa09e22b24909f238046,
0x2470e60e424222e1792470000e60c424722b2423da2470000e80e62350e600024c23509e22e22b04e27305c2350000e42340dc2470fa24509e0c80b80c924224422b24c2353ae0e80e604e0472730e50e12640d305422e0d40be38d18a2551493a93a70b03890972791610ab0ad3472ff16e1c41800ea11a11c11d08e09835f3221f730715521830422e0002340e40fa24722b0dc0b80c924209e2442453ae0e60e804e0e10e50d322e18a38d0be0542502642730471530b009416916b16c2c43aa0073b41b90ac0901490ea31f14414228b0fd2a214632231e1721582a034f1642a110f1042d31490001020fd1012d02a40fe0fd0000070900ac3213201461682a231f1020fd1011ad2d131f0002340e422b2350c90b824c2442420c83ae0e60e804e0e10d322e38d0be0542730470972790ad3470ea11a11c11d35f16116e1c41803213221b015331e1530002342450fa2470dc0b823524c24222b24409e0e40c40c93ae0e60e827304e0972790ad0ab0e10d322e3470ea3580e5264357161,
0x0]

def Γ1 : ∀ v, v < 24 → (Tm 0x4093).testBit v = true → v < 5 ∨ (7 ≤ v ∧ (0x4093 : Nat).testBit (v - 7) = true) := by decide
def Γ2 : ∀ v, v < 24 → (Rm 0x4093).testBit v = true → 5 ≤ v ∧ ¬ (7 ≤ v ∧ (0x4093 : Nat).testBit (v - 7) = true) := by decide
def υ2 : α4 0x4093 δ7 β8 β9 δ8 = true := by decide +kernel
def υ3 : τ 12 12 4095 255 1424 73 (Θ ν7 δ7 β8 β9 δ8) (Φ δ7 β8 β9 δ8) κ6 = true := by
  decide +kernel

-- params: depth 12 tokBits 12 tokMask 4095 perChunkM1 255 steps 1101 chainFuel 45 nfixed 1179
def ν8 : Nat := 0x11155600000000000000000000000000000000000000000000000000000000000008dc0000000000000000000000000000000000000000000000000000000000080aa80000fffffffffffffffffffffffffffffffffff
def δ9 : List Nat := [0x7,0xb,0x13,0xd,0x15,0x19,0x1402,0x80402,0x201002,0x280002,0x1404,0x80404,0x201004,0x280004,0x1408,0x80408,0x201008,0x280008,0x1410,0x80410,0x201010,0x280010]
def γ0 : List Nat := []
def γ1 : List Nat := [0x382,0x10182,0x800182,0xa82,0x400282,0x8882,0x100882,0x18082,0x808082,0x110082,0x500082,0xc00082,0x220102,0x40602,0x22202,0x60202,0x44402,0x804402,0x3802,0x7002,0x15002,0xe002,0x406002,0x2a002,0x222002,0x602002,0x444002,0xa8002,0x70002,0xe0002,0x1c0002,0x384,0x10184,0x800184,0xa84,0x400284,0x8884,0x100884,0x18084,0x808084,0x110084,0x500084,0xc00084,0x704,0x20304,0x800504,0xe04,0x40604,0x22204,0x60204,0x44404,0x804404,0x3804,0x7004,0x15004,0xe004,0x406004,0x2a004,0x222004,0x602004,0x54004,0x444004,0xa8004,0x70004,0xe0004,0x1c0004,0xa88,0x400288,0x8888,0x100888,0x18088,0x808088,0x110088,0x500088,0xc00088,0x708,0x20308,0x800508,0x11108,0x30108,0x220108,0xa00108,0xe08,0x40608,0x2a08,0x22208,0x402208,0x60208,0x440208,0x44408,0x804408,0x101808,0xa808,0x88808,0x180808,0x7008,0x15008,0x111008,0xe008,0x406008,0x2a008,0x222008,0x602008,0x1c008,0x80c008,0x54008,0x444008,0xc04008,0x38008,0xa8008,0x888008,0x70008,0x150008,0xe0008,0x1c0008,0x540008,0x700008,0xe00008,0x710,0x20310,0x800510,0x11110,0x30110,0x220110,0xa00110,0xe10,0x40610,0x2a10,0x22210,0x402210,0x60210,0x440210,0x44410,0x804410,0x3810,0x101810,0x88810,0x180810,0x7010,0x15010,0x111010,0xe010,0x406010,0x2a010,0x222010,0x602010,0x1c010,0x80c010,0x54010,0x444010,0xc04010,0x38010,0xa8010,0x888010,0x70010,0x150010,0xe0010,0x1c0010,0x540010,0x700010,0xe00010]
def ε0 : List Nat := [0x9e,0x11e,0x21e,0x41e,0x81e,0x101e,0x201e,0x8001e,0x10001e,0x20001e,0x80001e,0x40010e,0x120e,0x1020e,0x8020e,0x10020e,0x20020e,0x80020e,0x2040e,0x10040e,0x20040e,0x40040e,0x20080e,0x8100e,0x40100e,0x80100e,0x2400e,0x9000e,0x916,0x8116,0x40116,0x80116,0x100116,0x400116,0x80216,0x100216,0x200216,0x800216,0x20416,0x200416,0x400416,0x200816,0x81016,0x401016,0x24016,0x4906,0x40906,0x400906,0x42106,0x108106,0x408106,0x480106,0x9206,0x801206,0x84206,0x204206,0x108206,0x208206,0x90206,0x210206,0x810206,0x900206,0x210406,0x410406,0x420406,0x204806,0x210806,0x410806,0x810806,0x820806,0x840806,0x409006,0x812006,0x124006,0x490006,0x920006,0x8011a,0x121a,0x1021a,0x8021a,0x20021a,0x80021a,0x10041a,0x40041a,0x1081a,0x20081a,0x80081a,0x901a,0x80101a,0x9001a,0x81001a,0x48001a,0x90001a,0x40090a,0x10810a,0x40810a,0x920a,0x8120a,0x80120a,0x10420a,0x20420a,0x10820a,0x20820a,0x9020a,0x21020a,0x81020a,0x90020a,0x10240a,0x20840a,0x21040a,0x41040a,0x12040a,0x42040a,0x2480a,0x20480a,0x21080a,0x41080a,0x81080a,0x42080a,0x82080a,0x24080a,0x42100a,0x82100a,0x84100a,0x48100a,0x9200a,0x81200a,0x84200a,0x49000a,0x40912,0x400912,0x42112,0x82112,0x102112,0x84112,0x104112,0x48112,0x108112,0x480112,0x9212,0x81212,0x801212,0x84212,0x204212,0x108212,0x208212,0x90212,0x210212,0x810212,0x900212,0x12412,0x102412,0x208412,0x210412,0x410412,0x24812,0x210812,0x410812,0x810812,0x820812,0x840812,0x821012,0x841012,0x481012,0x92012,0x812012,0x842012,0x124012,0x248012,0x490012,0x920012,0x49c,0x109c,0x8009c,0x91c,0x411c,0x811c,0x4011c,0x8011c,0x10011c,0x40011c,0x121c,0x10021c,0x20021c,0x80021c,0x10041c,0x40041c,0x1081c,0x20081c,0x901c,0x80101c,0x10801c,0x82001c,0x84001c,0x2048c,0x20048c,0x8108c,0x490c,0x4090c,0x40090c,0x4210c,0x8210c,0x10210c,0x8410c,0x4810c,0x10810c,0x40810c,0x48010c,0x920c,0x8120c,0x80120c,0x10420c,0x20420c,0x10820c,0x20820c,0x9020c,0x81020c,0x90020c,0x1240c,0x10240c,0x10840c,0x20840c,0x40840c,0x21040c,0x12040c,0x42040c,0x2480c,0x20480c,0x41080c,0x81080c,0x82080c,0x4900c,0x40900c,0x42100c,0x82100c,0x84100c,0x48100c,0x9200c,0x84200c,0x90200c,0x12400c,0x20494,0x200494,0x81094,0x4914,0x40914,0x400914,0x42114,0x82114,0x102114,0x84114,0x104114,0x48114,0x108114,0x408114,0x480114,0x81214,0x801214,0x104214,0x204214,0x108214,0x208214,0x90214,0x210214,0x810214,0x900214,0x12414,0x102414,0x108414,0x208414,0x210414,0x120414,0x420414,0x204814,0x820814,0x240814,0x49014,0x821014,0x841014,0x481014,0x2498,0x20498,0x200498,0x21098,0x41098,0x81098,0x42098,0x82098,0x24098,0x84098,0x204098,0x240098,0x4918,0x40918,0x400918,0x84118,0x108118,0x480118,0x81218,0x801218,0x104218,0x90218,0x108418,0x24818,0x420818]
def κ7 : List Nat := [
0x3f0710750d20d20000620700780d10d10000340620660d00d00000230340360cf0cf00001c0700710ce0ce00001c0230240cd0cd00001b02a02c0cc0cc00001501b01c0cb0cb00000f0140150ca0ca00001907c0800c90c900001903b03f0c80c800003003a0420c70c70000120300340c60c600000603a03b0c50c500002f05d0660c40c400006a0790880c30c300004f06a0770c20c200002504f0580c10c100001d0790810c00c000001d02502d0bf0bf00000704f0530be0be00000701d0210bd0bd00000206a06c0bc0bc0000020070090bb0bb00000107907a0ba0ba0000010250260b90b90000010020030b80b80000680b70b70000610b60b60000460b504600000e0b400e0000680b30b30000610b20b20000460b10b100000e0b00b00000680af0af0000610ae0ae0000460ad0ad00000e0ac0ac0000680ab0ab0000610aa0aa0000460a90a900000e0a80a800008b08c0a70a700008a08c0a608a00008a08b0a50a500008908c0a40a400008908b0a30a300008908a0a20a2,
0x4f0530fd00700000701d0210fc0fc00000206a06c0fb0020000020070090fa0fa00004e05a05b0f90f900004204d04e0f80f80000370410420f70f700003604b04d0f60f600003f0710750f50f500002c03f0410f40f40000620700780f30f30000340620660f20f20000230340360f10f100001c0700710f00f000001c0230240ef0ef00001b02a02c0ee0ee00001501b01c0ed0ed00000f0140150ec0ec00001907c0800eb0eb00001903b03f0ea0ea00003003a0420e90e90000120300340e80e800000603a03b0e70e700000600900a0e60e600000507a07c0e50e500000302f0300e40e40000030050060e30e300006a0790880e20e200004f06a0770e10e100002504f0580e00e000001d0790810df0df00001d02502d0de0de00000704f0530dd0dd00000701d0210dc0dc00000206a06c0db0db0000020070090da0da00000107907a0d90010000010250260d80d80000010020030d70d700004e05a05b0d60d600004204d04e0d50d50000370410420d40d400003604b04d0d30d3,
0x12812800003704104212712700004b08108512612600003604b04d12512500002d03603712412400007108008812312300003f07107512212200002c03f04112112100002408008112012000002402c02d11f11f00006207007811e11e00003406206611d11d00002303403611c11c00001c07007111b11b00001c02302411a11a00002a05405811911900001b02a02c11811800001501b01c11711700004705305b11611600002104704b11511500001402102311411400000f05305411311300001907c08011211200001903b03f11111100003a06c07511011000003003a04210f10f00001206c07010e10e00001203003410d10d00000901201410c10c00000603a03b10b10b00000600900a10a10a00005d07a08710910900002f05d06610810800002602f03710710700000c02602a10610600000507a07c10510500000302f03010410400000300500610310300006a07908810210200004f06a07710104f00002504f05810010000001d0790810ff01d00001d02502d0fe0fe000007,
0x3704104215215200004b08108515108500003604b04d15003600002d03603714f02d00007108008814e08000003f07107514d14d00002c03f04114c02c00002408008114b14b00002402c02d14a14a00006207007814907000003406206614806600002303403614714700001c07007114601c00001c02302414514500002a05405814405400001b02a02c14314300001501b01c14201500004705305b14104700002104704b14014000000f05305413f00f00000f01401513e01400001907c08013d01900001903b03f13c13c00003a06c07513b13b00003003a04213a13a00001206c07013913900001203003413813800000901201413713700000603a03b13613600000600900a13500a00005d07a08713413400002f05d06613302f00002602f03713202600000c02602a13100c00000507a07c13000500000302f03012f12f00000300500612e12e00007808708812d12d00006907707812c12c00005a07507712b12b00004e05a05b12a12a00004204d04e12912900004105805a,
0x1751750000a20a30a504c1741740000a20a30a50351731730000a20a30a507e1721720000a20a30a506f1711710000a20a30a50481701700000a20a30a506016f16f0000a20a30a506d16e16e0000a20a30a505f16d16d0000a20a30a505216c16c0000a20a30a503116b16b0000a20a30a507b16a16a0000a20a30a505e1691690000a20a30a50511681680000a20a30a50451671670000a20a30a50271661660000a20a30a500d1651650000a20a30a506b1641640000a20a30a40a508a0a71631630000a20a30a40a508a0a71621620000a20a30a40a508a0a71611610000a20a30a40a508a0a71601600000a20a30a40a508a0a715f15f0000a20a30a40a508a0a715e15e0000a20a30a40a508a0a715d15d0000a20a30a40a508a0a715c15c0000a20a30a40a508a0a715b15b0000a20a30a40a508a0a715a15a0000a20a30a40a508a0a715915900007808708815808700006907707815707700005a07507715607500004e05a05b15504e00004204d04e15404d00004105805a153153,
0xa203106d0741991990000a202806d0731981980000a202805f0651971970000a205107b0861961960000a202707b0821951950000a202705e0651941940000a202704504c1931930000a201f05e0641921920000a201f0510571911910000a201805e0631901900000a201804504a18f18f0000a200d07b07e18e18e0000a200d01f02218d18d0000a204406b07618c18c0000a201e06b07218b18b0000a201e05005718a18a0000a201103903e1891890000a200806b06e1881880000a200803903c1871870000a200801701a1861860000a20a408a0351851850000a20a408a06f1841840000a20a408a0481831830000a20a408a0601821820000a20a408a06d1811810000a20a408a05f1801800000a20a408a03117f17f0000a20a408a07b17e17e0000a20a408a05e17d17d0000a20a408a05117c17c0000a20a408a04517b17b0000a20a408a06b17a17a0000a20a408a0501791790000a20a408a0441781780000a20a408a0391771770000a20a408a01e1761760000a20a408a008,
0x571be1be0000a301805e0631bd1bd0000a30180510561bc1bc0000a300d07b07e1bb1bb0000a300d0450481ba1ba0000a300d01f0221b91b90000a301e06b0721b81b80000a301e0500571b71b70000a300806b06e1b61b60000a30a40a70861b51b50000a30a40a70761b41b40000a30a40a70821b31b30000a30a40a704c1b21b20000a30a40a707e1b11b10000a30a40a70221b01b00000a30a40a707d1af1af0000a30a40a70601ae1ae0000a30a40a70291ad1ad0000a30a40a706d1ac1ac0000a30a40a70521ab1ab0000a30a40a707b1aa1aa0000a30a40a705e1a91a90000a30a40a70451a81a80000a30a40a70271a71a70000a30a40a700d1a61a60000a30a40a70441a51a50000a20590830861a41a40000a204c0730761a31a30000a20350560591a21a20000a202b07f0821a11a10000a202206f0721a01a00000a203c07d08419f19f0000a203207d08319e19e0000a202907d08219d19d0000a202906e07319c19c0000a202906006519b19b0000a201a06006319a19a000,
0xa401e0500571e21e20000a401e0390401e11e10000a40170500561e01e00000a401704404a1df1df0000a40110500551de1de0000a40110440491dd1dd0000a401103903e1dc1dc0000a400806b06e1db1db0000a400803903c1da1da0000a304c0730761d91d90000a303e07f0841d81d80000a302b07f0821d71d70000a302b04904c1d61d60000a304806f0761d51d50000a303d07e0841d41d40000a303307e0831d31d30000a303306f0741d21d20000a303c0600671d11d10000a303207d0831d01d00000a303206e0741cf1cf0000a302907d0821ce1ce0000a302906e0731cd1cd0000a30290600651cc1cc0000a301a0600631cb1cb0000a301a0320351ca1ca0000a303106d0741c91c90000a30310520591c81c80000a302806d0731c71c70000a302805f0651c61c60000a302005f0641c51c50000a30130520551c41c40000a305107b0861c31c30000a302707b0821c21c20000a302705e0651c11c10000a302704504c1c01c00000a301f05e0641bf1bf0000a301f051,
0xa70082072070000a508a0a70432062060000a508a0a700b2052050000a508a0a70042042040000a40590830862032030000a404c0730762022020000a40400640672012010000a40350560592002000000a403e07f0841ff1ff0000a402b07f0821fe1fe0000a402b04904c1fd1fd0000a404806f0761fc1fc0000a403d07e0841fb1fb0000a403307e0831fa1fa0000a403c07d0841f91f90000a403207d0831f81f80000a402907d0821f71f70000a402906e0731f61f60000a40290600651f51f50000a401a0320351f41f40000a402806d0731f31f30000a402805f0651f21f20000a402005f0641f11f10000a40130520551f01f00000a401302802b1ef1ef0000a405107b0861ee1ee0000a402707b0821ed1ed0000a402705e0651ec1ec0000a402704504c1eb1eb0000a401f05e0641ea1ea0000a401f0510571e91e90000a401805e0631e81e80000a401804504a1e71e70000a400d07b07e1e61e60000a400d0450481e51e50000a400d01f0221e41e40000a404406b0761e31e3,
0x22c0000a500d07b07e22b22b0000a500d04504822a22a0000a500d01f0222292290000a504406b0762282280000a501e06b0722272270000a501e0500572262260000a501e0390402252250000a501704404a2242240000a50110500552232230000a50110440492222220000a501103903e2212210000a500806b06e2202200000a500803903c21f21f0000a500801701a21e21e0000a500b04304821d21d0000a500405c05f21c21c0000a500402e03121b21b0000a508a0a708421a21a0000a508a0a70832192190000a508a0a70572182180000a508a0a707e2172170000a508a0a70222162160000a508a0a70602152150000a508a0a70292142140000a508a0a706d2132130000a508a0a70522122120000a508a0a707b2112110000a508a0a705e2102100000a508a0a705120f20f0000a508a0a700d20e20e0000a508a0a706b20d20d0000a508a0a705020c20c0000a508a0a704420b20b0000a508a0a703920a20a0000a508a0a701e2092090000a508a0a70172082080000a508a,
0x1103903e25025000008a00806b06e24f24f00008a00803903c24e24e00008a00801701a24d24d00008a00b04304824c24c00008a00405c05f24b24b00008a00402e03124a24a0000a50350560592492490000a505507f08624807f0000a503e07f0842472470000a502b04904c2462460000a504806f0762452450000a503d07e0842442440000a503307e0832432430000a503306f0742422420000a502206f0722412410000a502203d0402402400000a503207d08323f23f0000a502907d08223e23e0000a502906e07323d0730000a501a06006323c23c0000a501a03203523b23b0000a503106d07423a23a0000a50310520592392390000a502805f0652382380000a502006d0722372370000a502005f0642362360000a50200520572352350000a50130520552342340000a501302802b2332330000a505107b0862322320000a502707b0822312310000a502704504c2302300000a501f05e06422f22f0000a501f05105722e22e0000a501805e06322d22d0000a501805105622c,
0x27503d0000a700b02e0332740330000a700405c05f27305f0000a700402e0312722720000a700401001327101300008a04806f07627027000008a03d07e08426f26f00008a03307e08326e26e00008a02203d04026d26d00008a03c06006726c26c00008a03207d08326b26b00008a01a06006326a26a00008a03106d07426926900008a03105205926805900008a02805f06526726700008a02005f06426626600008a02005205726526500008a01305205526426400008a01302802b26326300008a05107b08626226200008a02707b08226126100008a02705e06526005e00008a02704504c25f25f00008a01f05e06425e01f00008a01f05105725d25d00008a01805e06325c25c00008a01805105625b25b00008a00d07b07e25a25a00008a00d04504825925900008a04406b07625825800008a01e06b07225707200008a01e05005725625600008a01e03904025525500008a01705005625425400008a01704404a25325300008a01105005525225200008a01104404925125100008a,
0x16400016410204f0201880bd0be18b1b70df0de0fe2312310000dc0dd18b22e0bf0c00fe1c20200000bb0bc16418810204f0dc0dd18b22e0bf0c00fe0fc1ce0520000da0db08f0bb0bc1880570002622610e02610000da0db2202880000fa0960da0db2200fa00009308d08e09515a0350000ab0c41a51a50000bd0bb1bf1b90aa28900008d15915900006e1630ba0c00c31b80a70000010df0e222706e00010212312d0160320000a703206e0742890740000a701a03203528801a0000a70200520572872870000a702704504c2862860000a70180510562850180000a700d07b07e28407e0000a700d0450482832830000a704406b0762820760000a701e05005728101e0000a701704404a2800170000a700806b06e27f27f0000a700803903c27e03c0000a700801701a27d27d0000a703805c06727c05c0000a701605c06327b0160000a701604304a27a27a0000a701602e0352792790000a70100430492782780000a701003803e27703e0000a700b0430482762760000a700b03803d,
0x1323611c20e0000961f60ac0ae0ec2101b72660b310910818c0fc1d51d312c11e0c622e15f1d614514711f27915f0000a80aa2310fc00020e22900c0fc0b110522a0ad0af2101b72661081f60a80aa1f21f60001d51d312c11e0c620f1d600f11f1f71f608008527a1f600005f0b310822a2720ad0af15c1b72660a80361471d527811e0fc0000b00b205f0960000ad0af1802310000962322110051342310b00b122b0ac0ae21012c1b71d50a80aa1802110000a90ab1801b700005f0b20b312c22b0ac15c0a80a91d523100010510909e05f0b60b713425a2620ac07715c0a80a91fc09600009308d08e0950570961b61b60001b70e20e12311b61b60001b60bc0521b60001681b61b80fc0070bf0c02260dc0de19d1b60000be0bb16816800010204f2322310001b61b80fc1b80001961680c004f00710018a1b80dc0de01d23e1680000c30c21960520000521b71b70002310c30c21641b70071002200dc0dd22719101d0bf1c21b70001c316801d0e006e1b71950bf1b700010204f1c3,
0x3620e0a918c0ad0af2662670de02000009115c20e00020e00e0b600c0200af17b0a909115c02000017d05e0ab0de1eb18b0bf02000015f22e20e0bf18b0df0de1b803327210600523825a0ac20e00002f02605e1b800026410603302f0261621eb0ab20e0001f61e50a80aa1c62640000bb1880dc18b0bf0c020e00e04600515f22e26402f0331061f618c0ad2361680aa1fc1fa0700c60c71ff13c2791201171d71ff00016d1cc0a81141151fc2780701680000a90ab1c61f60000ae0af25922e00001f1620aa0ab18c0ad2362641261151b11ce1062640002761061b21d902614a10e1fa0321d70c62640000b20b327615f00027202f02609605f0b310909e18c0ad0fc15c1d50c51101d420e0000a90ab1f209e00009c15b0bb0bc07e09e21118818b0dd0bf0c020e2110000e20e12112110000df0dc2111880e109e00000e00509e07e07e00015f0b60b713402f20e0a807e15c0ac0ad25920e0000b010507e07e0001fa0c70d31fb18c1fc14d0ad0af07707025b2640ed20e0b00b2272,
0xb727209605f0260360b325d0dc0de1b80ae0af09e09e00009e0bf1cc1700a90ab1f109e0000a80aa1f11cc00009e19d1700c00a80aa1f109e00025d02701f04709e0ae0af1f51700aa25d00025f17b00e00515f22e25a2620ac0200331062380de23602715312611504c2191cc1100f70aa21a1fc0752190001b21d915310e11027805c0701681fc0aa1530000c10bf18a02700002f0261b81620de0ee0aa01f23625c14713c05c11002010604c1d90c10bf18a0200001261151631cd0c00c118a04c0002761d21260c61631fd0c00c118a02000027202f02609605f0b31600ad0af0fc2671d50de10e01f27814717b0000a90ab17b27215c02f0260ad1f225f0c10bf0de18a25f00000e00515f22e25a16d0ac17b00007f1eb07f0001eb0a90ab09115c00e15f22e16d1eb00017b0ad0af1eb27200e15f1e50a80aa16d1eb0000261b81eb0de0c10bf18a1eb0000460b727220e09605f04d0a80a90b31091d510e11012c01307f03d0150f00f325c07f0001ff0201ff0000200460b7272026,
0xde00719d0bd0be1be0fe00001d0fe1c201d00009915909a0b80b90ba02f02f00012f09c07e02f02f00002f0b01051bb1aa1c20aa1341071ec02600c03302f00002f1071081a71c105f02600c0aa0c41341fa02f00010310412f02f12f00002f00e04600515f1ed26402610603302f00027202f02609605f1ec1090aa0c41d302f00012e12f27212f0000010900d81950010001b609915909a07f1b600007f09421b07f0000970e40e324a12e07e10310421b21b00020424a0b00b102f24b0ae0af21d24a00009709c07e2040b01050980ac0e522b0970002040ac0ad2112040002110b60b724c21100009605f21d0b321100008e05707f07f00021110310407f07f00007f12e12f27207f0001ff0c30bc0c217e0df07f27202f02609605f0b31b80e01eb1910360bd25d07f00000e0460051e615f22e0a80aa09116d07f00027220e02f1b80a80a90960ae0af1701b800017e0520051340e027220e09605f1b80a80a90b30ae0af17017e0001ff0e20e107f1ff00007f0bb09e07f000219046,
0x170de19d0bd0be1be2082891b90b312c0a80aa2280ad0af1971be00002f01d0990b011309d2070a020800002f20922701701700002f09901d0350951230320b60b70170b109d2080a815c0ad0e725822507712b01801700002f1e61e50870a925815c0ad20800002f01d0990df06e20903512d1230950322080b60b70eb0170b109d23615c0ae0af0a80a918306e00014b14a1ed09500015902f1aa1c208514b0350e022612c12b1192252891bb0f40aa25325424d0af00f16f2831160350001590351c30c20be19c03500002f12c12b1192251bb0e70a80aa1971a90af08725803500001d09915915900001d09909900002f09303508d0b80b90ba00109500201d10201d0001b602f02f00002f09308d0b80b90ba00109500201d10202f00010010204f1640c20be0fe16a0df0e22260dd0e019c1020000da0db0fe0fe00006e1001000000fa0db0e11950521960de0be2260071001cd1000002270dc0de0fe1950fa0000020fa0020000fe04f1640c20be19c0e00de2260fe00006e227288,
0xde0801e80cb2651a827a0d61211d826500002f08526504704e24d2550f426500001d02f09909b15b0351ef1ef00009901d2081ef2040b128301721d0ac0ae24b1ef0000ad0af0fc0170170000b60b72832830000d70da0db1be1ef0a01ef00009901d0b02040d70da0db2081be0a020800009901d02f09d0350b00350000a00180a000002f09901d0180b00960b71a820b0a90ad15c0180001a60b606e0181bb1ba12d0a90ab2282310180000aa0fc1ec22814305412d0181c211f01800015901d0991a62830a80aa0b72311a922812d11e1aa1c21c322208511f1240c20be22403319c0ef0f40ee04d26d1a600002f01d0990b11152070a00a000009901d05f1a90b10aa0ab1ba06e00020806e0351ef1ef00001d0991ef0b605f1a90b10aa0ab1ba1ef00001d0991a60a80aa1c11a912811f12403d1bd0330cb0661521ef1ef00002f01d09900e04609d2830b103500001d0990b312c2280ad0af0171970fc00e04615f06e00001d0990b60b715f1970001a61ba00e0b61b701700015906e,
0x18306e0000ae0af18319f0002362380de1a800001d09915927606e1bb15e1260ac0ae2892360df0de19d06e00001d09902f1590a80aa15c1c10ac0ad0e710725813b13908707703d25126f12a1210e80eb1ab2490c20be0e019c06e00001d09909605f0b31091081bb2720a80fc13815c0130ac11e2450e600015b26526500001d0990e62040d70da0db26526500001d09926515c0a80a906e0b709605f1ba0b326500001d0991e51a80b60b309606e06e00015909901d02f0ac0ad0e719f25826510905f0b60870772641ed1ee1070c20be27219c15202d0de25526500002f09901d1aa1c208708010606e2530b30eb27a24412126500009901d02f1590b709606e0b31091082451aa27212c08504d1c32550c20be0de19c19f00001d15902f0b00b11052831aa1c21bb06e0170a80aa1ec2650ac0e60e70e321d0db24512c1c30c20be19c0e00de19f08525625504e0e600001d09902f15f1a81430d625319f0eb19f00015909901d1800ae21d0d70da0db24512c11e1c30c20be19c1810e0,
0xb01060961f61c10b60b719f0aa16700001d0991671c210710611f1bb22a0a80b115c0e62720eb0b613a22c03d1281670001051260e60171671061f616700009901d16a19510510905f0940ae18e0aa1c110601722912609400016922f0aa12018e22d0ee0940000df0de19509800015900108e00100009901d09420410509816a0e50e500001d0991be0d70e32040b00b11050171bb0fc24b21d0ae0e300001d0940da0db1be1be00015906e0b00b11051c21bb1070a80aa0170fc1f228309b13b1390ca1f00352451812080e91be1c30c219c0e00f42491be00001d09912812c05c1be00002f2502550e80df2432080000ac0ae18003500009901d02d14a08514027916318211f1810df0ae2411f000015901d0990bd0be0ca1cc1f002d0540330ca00002f15924f1401cc0720bd0df0de19d09b00001d09912111b03e18100002f01d09927625814313925327a25127811b0ed24528300001d0990b60b72760170000e60b60b719706e06e00006e1061c21f61c11c00aa12619f1a80ac0ad,
0x1472510e816b0cf0d31fd1c20000df0de19d19d00001d0991c22760b12182180001592180ac1691bb1262892360df0dc0de19d2180000a80aa16d16900001d09902f15e0a80aa16d1c11691620ad1070da0db0e70332700660870772510e82422181aa00a13624e2180001591261232891bd16f19b0cb1160e00de1fe21802d2180000b01061c21f61c11c01260aa1a80ac0ad1831c200016a23b16a00009901d23b0b021c0ac0ad24c23b00009901d2762050b10ac21c23b00009901d0ae1ae20516a00001d09902f23b0ae0af24c0011ae27622916512625816a0e21650000b01061f61c119f0aa1ae00001d09915927603d16522912611512a0aa1c30be1ae1af0871650002651971970000e30e50010980940e219719700016723b0b21091971bb0fc0a80aa01703519700016922f0aa0ab23b1061c21c012623b0001bb1ba12623b00009901d02f0ae0af0171670dd0e01661931071060a922922a11f0b11150e627215c0b71380eb25123b0f21670000b20b322a01700001d099167229,
0x15902f1f61c61af10627603315e1260a81c50bd19d21602d1472511f500a2591ed1ec0db0872701af00002f1f71f50190872532580f01f50000aa0ab1831f600001d09902f1c610627603315e1f61af2580db0f32592511381af00002f09901d1af03d1101211ef25106601c0161af0001361521ec1ed0871af00002f01d0991591691620662511f62700870771630df0eb25314d03d11012a2412421b51150e80be2591af00a1f600002f0e20f01632530191f60001f61c61830a81c60000f30f22421ef0001ef19719700009901d19700e04615f16a00115d19700009901d2180ae0af1ae15e2760a80aa0b11c11070331231c211515d09815b15d00015901d0990db15d2700be1c312803d1361a91aa08715d00015b00a13616515b0000da0db15d27000a1a91aa08715d00015902f2891bf19d2162291c202d1470db0e72512702400e81212431bd0eb0cb2531fe0801c200015909912628919d21622902d1470db2702411231bd0cb1fe0190870321230000dc19d19d00002f21622902d,
0x2f24d24d00009924c24c00009924b24b00001d21d21d00002f20d20d00002f20c20c00002f20b20b00002f20a20a00002f20920900002f20720700001d09920620600001d09920420400002f1e31e300002f1e21e200002f1e11e100002f1e01e000002f1df1df00002f1de1de00002f1dd1dd00002f1dc1dc00002f1db1db00002f1da1da00002f17a17a00002f17917900002f17817800002f17717700002f17617600002f17517500002f15a15a0001590c30c30001590c20c20001590c10c10001590c00c00001590bf0bf0001590be0be0001590bd0bd0001590bc0bc0001590bb0bb0001590ba0ba0001590b90b90001590b80b80000a90ab16d21c00009901d02f27603303d13811012a2050ac0ae21c1690011ad2162510ed2530191b11262360980f10db23a0190000f90f823921600002f24e2500ec1ad0000980f60db23a1af00009901d20515e0011af0a80aa0ad0af16d20500001d0990b00b12760b000002f15918407224f0c202d0da1911b20bd1151ad18400001d099,
0x20d01300a09f24f1060dc0da1a81911261150bd1ce18400010d10e10c20d1af23a2131062360f813600a1ad07418420d0000e10dd24f00a01321310e08e00008e0b80b90ba0010010000e20db05205200013907001c1e525c0b805715900015902702700015920e20e00009901d15f15f00009901d09609600015905205200015905705700002f1a502f0001592892890001590a70a700009903203200009901d02f0a10a100009901d02f09f09f00015909209200015909109100015908f08f00015908e08e00002f07607600002f01e01e00002f27f27f00002f03c03c00002f27d27d00009901d05c05c00001d09901601600001d09927a27a00001d09927927900009901d27827800009901d03e03e00009901d27627600009901d03d03d00009901d03303300001d09905f05f00001d09927227200009901d01301300002f25825800002f07207200002f25625600002f25525500002f25425400002f25325300002f25225200002f25125100002f25025000002f24f24f00002f24e24e,
0x2120000c21841840001b309f1061a82381261150de1ce0bd0be1911610db16100005f01307708710d2122721191a82381260de1b325602d1b300027615e01903d0ac05f12a0772122870000e10dd0e02381291062761b11b100009f01310e10c22012900015e01903d05f01312912a12107708710c0331b123c1260ed28726302d1b100005218416118400016101903d05f12a07721216100008e01303e00a09f11012912a10623a1611a82380771150f716220d1ad1f616100010d10e11710c23a20d1832510ec0ed23c08e0001af0f82362502551260e81910bd1d01ce0cf1061fd09f02d27220d00027616027810d10e11710c1af23a27a0f80802502551fb0e814a0d21911fd0bd0d11cb1840001fc0c21d708e18405227616027820d1d70001381371d71d70001d70e10dd24f1d700005224f0dc0da2360721911450bd09927627a12011711f1d70cf0cd1f41d70001251261152791ce11f09900008e05225818418400018401901321310e18400013600a09f019019000019104019000,
0x11f27615e03d03312a0cc1381bc2511101ef1bc0001c609f0ba0c00c315a1c51061072760331261382510f20f324318b0df0d700019709f09f0001840d718400026f15c1e50ae0af22e24c1f60d70db0572580b90ba26419713c26d0e911814d05c11010f23a0d70002530161e80f411f1181211981c52760c20d20ce0bd1d111610c1c411800026d09501626d00016921c1e51e50002590db2580770700871ee1ed0c20be16e19819d10e1100e027803e13c1522530990f423524011913c0000ac0ad1f625924c0d70db0570e72580b90ba2640952530eb26d0160700872511ed26f0e815226e26f00011f1181211c52400bd19d26d00008014d09526f26d0df0950000a80a91e518400013b13909f20405f01315c00107710d10e10c0ac0ad25127216001903d1ef12a1211ab0be19d16f1cb0dd0cb2561fd02d0190001061190a120c2070dd01900009f01910609f00019f1e523b13b1390011841b121219f0002122872120000ac0ad18318400016127810e1841d910611909f21205f077,
0x131290e810d10e1062421c80000981c81270a127210d1240132092251450ea2531c800013813a01310c0a103c0a100012712811027213801310c0a127f2070770dd20c12700010410603313813a25101303d10e10c1281ef1920bd0d31cf1c80c21c800008f24c1f60010571c615a1782591061070a927615e03313813a25103d1281210d70910bb0bc22c1621cb1c52140c019d1cb0001261152171cb0e20cb2581dc0770d61de1cb0002291c51100d31c921400021722b0871101db1ac00a2170000f31ef1881100dc0dd22c2290eb12622b22c00021c15c0f200a0d72390bb0dd1750d70000ac0ae23b21c00117808f0000c10b90bf1361360001360ac0ae23b21c00117813600024c1f600108f15a1782640a91c520e09113600a16d16c1bc18a21423023e0df0e217618d25807314a0cc1e007705c01612213600012612023027a10414a1e10d416b0f225124613813910e0742300000e00de18a18a00011516c27616c0000dc0dd19126400011311416c2780e113925816c000106107,
0x18600019719f19f0000c30bc1971841d71d70001d719f1d700003d12812121623923c0f605e05e00025525014705e0000ed0ec23c23c0000e20db0e113a03d1281212162390f62551472500ed0ec23c13a00015213a1840bc0b81e314d07525b2620ee08705e13a0001151162360dc0de19d0f60c323919c0e11160000c10b90bf15a1cb18a23810610727615e0330d11151162361b02160df0f61472390e123a2891791870c30d419e1b00000bb28918410e11013a03e2890000d10bb18413813a03d12812121623c2500ed0d100016f1790bc0d11841dd1380d10001e31880e10271790f607707523905c12a1790001c60b90bf08f24c1f60010571782590a91361c50bb0bc1cb17518800a1372510130f311416f1f60000dc0dd0271cb0001cb0b80ba1841971c61c60001c60ac0ae23b16921c00119f1d71c600024c1f60011c609f05f1c81830a801915c2580db0e10520981ac1f311010e01313827210412420922514a0ea2531c60000a915c1c81c80001c80da0db0e725813b139250,
0xf009911f11a1202342761ce1132340000c012518918900017707001c1592101df1040c92470c60c718918b1880dc1890000f50f018918900016b1c90f60f811010e03218b0e20f02472470001dd1a80c617721011607708714d1df0c916b0f618b0e20e12621770001cf14d0751df0c916b1c90f60f811010e23618b2780e20e112624725b0f017700003e1c91cf1d20c51131772161cf00013b1391dd0c61a811603e1c91cf1d20c511317721612500011010e03e03e0001071a812511c2781a800011710627615e03311605e13a0dd1881160001a82380e00de18b1760e221a2761b227811714a27a1170001161261cd23212b03d05c03e11708722d21a0f521a00018413b13919f0ba0c005715a1dd0d01151a82381c018a1250be1d918400010610727615e03d1b912812111521623c2501150001041d90be18a2381941060d003d1d21100d00001860dc0dd09223618d18b1920c90ec0d02502520f82160f507717305c11f12b12a1d91d900017518800a0e105f20e0770c92521860f0,
0x10420226924f0f60dd23520c11f0541b22020000e11f620c2020542020001b42130bc0e105221300015f1d50c30bc0c21ba1f621c23726612014301514d2670130e011d10c11a23a0f82500e81910bf0bd1fd0cf0cd1ca21c00027a11a1200131391471e72720c910f1200000df0dc0de0f626723a14310d10401315a0141390b926a1e70ef0ce1a121c0000e10521f600012d11e01313901c27a1220c91e715f0001e71df0b81e70000c90c81d40c900015f0b01f60b00001f60ad0af23b16921c0011841f60001b01d71fc1841840001840bb0b805715a00a18400018919d23600a00a00009913b1391251dd1a80c60cd1df0801fb1fa0c515c16b00a0f81f725502d00a00023409909900007707001c01f1df0161470cd11f11a0991d60990001dd1a80c60cd0771df14d0801cf1fb0c516b0f825525014a2610e21880dd0ec20f15e1131061ce28612607700018b1760e20e12341dd1a80c627607726225b14b2340000770752101cf0770000f50f025025207527600007001c159147016,
0x18e0980e218d0bd2272260761d52200c20dd14d27a11211f1ce22600014301514d2671fd20a0f40cf0cd0f81a214d00012d11e1ce27811f01527a22600022722512c0f92262270001031091ba0bc0b81d505711e22b2780df0e201522918b27a1df11f0bf0cd1d61df00016020b0a90ab10303522a0570b80b90ba1971600000ae0af20b10322a0570b80b90ba1971cc00020405f0010b31ef1ef0002020ae0af16020b0a90ab10910815c2721ef0152131cc1ef0002510131ef11e1ef00025327a0eb0ea2432440f21211222512451471cc0bf1c70bc1f61cc0002020a80aa0fc15c03520b1091082721cb25327a0eb0ea2441222450db0f025113814717d1cc01f0bb0bf0c019d2020001430151f22510130b91cb0cc11e05720e2450bb0f019a1cb0002020a90ab1b703523120b10910827221325101311e2450e20e10f01722432530ba0f11430271f22020000151472531f10eb0c01722130001600ad15c20220200021c21312d12c11e01301401527a1220c91e71df1380b80b92721ba,
0xb60001ef0b12060011df1cc1601620ad0fc0ab18516000018527818500002f1031051ba0bb0bc0b81e305721022b1390df0e22781dd2291a00c611411c0c01d027800015a02f0b80b90ba1ba10b10a05c07510e2780140152150160320dc0da1721d426618d0e21470bd1ce1f411f0d20c92251990f802f0000761d528813b0750c21f617c2200dd07500027a10310b10a15a02f05c0b80ba1850761d528813b0750c21f617c2200dd18500010e2780140152150320dc0dd0ec1d42662211470f817f0590c80541852670ee1850001ba0bc0b81d51e305721013927811b22d27a0ee14326727a0002060ad0af24b2060000011cc1600ad0fc1b71df1df0001df25c1df0002641031ba0bb0bc0b81d51e305712c11e27801401513917525c0dd0ee20f26705425c00015a0b80b90ba1ba10b10a2230761d52880c21f60982272200dd26414d0bd27a11211f1ce26400012c11e2780142070dd0ec2232230001df15a0b80b90ba1ba10b10a2261df0002260da28820721f12c00f0f920c226000,
0x14012c1d527f0c213b1ee27f0000960bb0bc0b81d505715a17a12c10320f0e10dd18817a0000960b70460b622d1110bb0bc0b81d505715a12d12c1032320df0e226618b0850361400c01f91f80c718b0000960b60b70461ba10310b10a15a03d03c0b90ba01414003e2662880981110000960e10dd0f91881ba10310b20a22d0000bb0bc0b81881880000b71620160160000460b709622b01a1ba0bb0bc0b81d505715a21010517a05c11112b22d0160ee26714a2660df0dc2321880e10160000b60b704604e04d13b17a1db0e11400592660f617a0000b70460b610310b10a05c04e04d16021f0dc0dd0ec26622522125214010d11a14501a01a0000460f90f80591600000960b70b604622b15a0b80b90ba0c41ba10b10a05c04e04d00e0da21f0f90f805922b0000b70460b609826618d0851400bd1f800e0000960b70460b61031051ba0bb0bc0b805721022b0df0e22661a017a0850361400c013b1f91f80c722b0000b70460960960000b60b70b70000b60460460000b000e0b6096160,
0xf212417f20902d0f200009605715a22a1032790000b70460960b610310b10a15a0b90ba1f213b2452880e10f309822210d0f504e04d02c25627908511211a0a70f300009620a03d0f50541432540f500009610e2220f30f213b03e03d03c01413b0000b60460b704e04d02c26905903213b0e01e81980cb0d21d813b0000b70461b71621620000460b71620a80aa1801620000961701621620000460b70b609617416205c1ba11110310b10a04e04d15a2280b90ba0c410e22223c0ec1122151d41402660de0f119d26717f0be02c0c82001620000960b60b70460bb0bc0b818c1d505715a0e20e110310523221012b05c04e04d13b0591db1401372662520f105c0000961740bc0b818c1d505715a0e20e112d12c1032321740000960b61ba11110310a04e15a0b922812c11e20c2220dd0e00ed20717421e14011f01e1740000961d52281f62280000460b70ad0af0fc1b724b00101601600001627f0160000960b60460b718b04e04d16017a1ba10310b10a15a21f0ba0dc0dd26620c085,
0x1e10540d403d1d31100c31d51e20002040010e90571751930bb1750000962040b10b70b80ba1931d319d0db0e90c40bd23a1ea03e1380e900005f0b10460b30962040010b715a0b80b90ba22810e12d1100132220c90ec0ed18f0db13724f26a01c0c90000b60b70462041400141372661e419d0bd13700005f0b30b30002040010010000b10460b705f05f0000b10462042040000b12070b100001624b0012072070000b704609621d0ac0ae24b24b0000b60460b72880ac2790a90aa0b80b90ba1f219710310b10a0f209827d0ea22411203c1ce14014a2072540dd2070000b70461f12090bd11f1ce1ce0000b604704e03c03c0000b621f20a0dd04e02c2562540851400eb16327d11227d0000da0e721f0f20000460b60960b71620ae2790b80b90ba19710310b10a0a90aa0f31f217015e1430f20da28821f2070320e90141d403e0d504d17f2880000980f20f20000960aa0ab1700aa0000960a80a91700a90000b70960460f31f217015e18e18d1430e20bd0d324510e0322221d31ce,
0xb70460b80b90ba1f21ab1ab0000460b120405f0960b31d80981ac1950e224512c1100eb03d0dd1ab0c20be19c1ab0000b30962040460b10b60010e00eb2450e21f61ac1c724912803d25608514a2622541392761ac0000b609604e05403d03d0000960b10460b600120c04e05403d10f1212720362550ea0f724924900005f0b609612c11020c04e05403d0eb00000105f0b60b104620c25610803627220c0000b305f0960b70b60010b10462040da0db0e724510e12d12c1100132440df0eb17009b01c13924d1e81400470cb2561ab1d80e00c20d61a31d80000b30960b104617015e1d40540d61ab1700000012040960b322a0da0db0571880b90ba1971970000b10b70460ac0ae15c1b70a82320ae00005f2040010b30960f11ba0bc0b818c1d50570e20e112d12c2322320000b10012040460b70b605f0c910910827204d0362660dc0de2671e21751e10b80ba0e91931370db03e25023a0f10f10000012040571930bb0c519d1e10c01e100000124e1751750000960b30c10b90bf1e2,
0x1ee1e60541820000b70af0b604605f0911b70b32040010b10ad0df0e226603614027210d10410f0132271451241d61920da24d0ee0ed2330ee0000af1941920ee0cd1901920000960b10b70460b605f0010911b70b30ad0af0fc20415e24315a0b80b90ba1ba12d10d10f0130140150ef2660850360e80e22271241d60ce0da19200e0cf15e0000af0010fc0b718224f0bd1391a01e80ce0ce0000fc20409100118e0da26b0f80e82210e80002040960fc0010b70df0dc0de09817224d0db0320ef17124f1a11390ce1e80ef0000b60b70460af0b10910ad2040960fc05f2720362660df1af17212d12d00005f0b10b60ad0b70460af2040910961091082720362660df0f62432430000af0460b70ad1b71b70000ad0b104615c15c0000910460b70fc0fc0000910af0af0000910ad0ad0000ae0910910000b10460b30a90aa15c1970910910000b60b10012040460b705f1ab05715a0911080bb0bc27204d0361f10bf0c01f219d0e10eb2561c90470c71da0910002040010e10dd1880e1000,
0xb92040c40130910011370ba0b80b60df0dc0f609819d0db0bd0be24f1a41390f924e04e1ee1e90850f60000130fc0b90b80ba0af0ad1371370001af0460b10130130000ba0960b90b81af1af0000b80b31b70fc0961ba0960000e11940c40c40000e10ba0ba0000e10b90b90000e10b80b80000010b62040460961b70b30fc05f0b10910ad0b70af05715a10910827204d0362660df0dc0de0f626723f0e11ba1e210c1950130c00c31381d51e412c01421626c0e10000961b70fc0b30ad0b105f0bc0e11d523912c0e100015e1941940000b70af15c0460ad2040b60b105f00111e05715a10910827204d0362660dc0de2671940bb0c519b2010bf1940000960b30af1b70fc1ba1941e21940000b10ad0460af0b60b70961b70fc0b32040b80b90ba1ba0ee1af01311e2660851451630321d50c21f61820dd0da19611e0002040dc0981820db11e00005f11e10d1af1af0000b60af0460b70ad0b12040911af2722660361af0000ad0af0010b70b60fc13718224f0bd0be1391ec1ea085,
0xf40b82040da0f40000f40131370af0b726a0f40000911f80b80f60bd1910b800020a0460f40f400020a0910f90910001fa0af0460b70ad26704600004e10410f00120a20a0000c41fa0541fa0000c40b604e04e0001f80850c40ba0362030c400027209610f10f0002720961041040001f80be1f80001f80bd0bd0000360460b12722720000850fc0ba0c40361fa1fa0000850c40ba1370361f81f80002660131450130002660b60360360002660b60850850000f60af0460b70ad266266]

def Γ3 : ∀ v, v < 24 → (Tm 0x5029).testBit v = true → v < 5 ∨ (7 ≤ v ∧ (0x5029 : Nat).testBit (v - 7) = true) := by decide
def Γ4 : ∀ v, v < 24 → (Rm 0x5029).testBit v = true → 5 ≤ v ∧ ¬ (7 ≤ v ∧ (0x5029 : Nat).testBit (v - 7) = true) := by decide
def υ4 : α4 0x5029 δ9 γ0 γ1 ε0 = true := by decide +kernel
def υ5 : τ 12 12 4095 255 1101 45 (Θ ν8 δ9 γ0 γ1 ε0) (Φ δ9 γ0 γ1 ε0) κ7 = true := by
  decide +kernel

-- params: depth 12 tokBits 12 tokMask 4095 perChunkM1 255 steps 1379 chainFuel 54 nfixed 1179
def ν9 : Nat := 0x80008080b0000000000000000000000000000000000000000000000000000000000044556000000000000000000000000000000000000000000000000000000000000088c00000000000000000000000000000000000000000000000000000000000008880003fffffffffffffffffffffffffffffffffff
def ε1 : List Nat := [0x7,0xb,0x13,0xd,0x15,0x19,0x182,0x400082,0x184,0x400084,0x404004,0x188,0x400088,0x404008,0x400090,0x404010]
def γ2 : List Nat := [0x8460,0x20460,0x20860,0x21060,0x42060,0x9220,0x108220,0x208220,0x810220,0x12420,0x102420,0x108420,0x208420,0x210420,0x120420,0x810820,0x820820,0x240820,0x49020,0x821020,0x841020,0x812020,0x842020,0x248020,0x920020,0x9240,0x801240,0x108240,0x208240,0x210240,0x810240,0x900240,0x12440,0x102440,0x108440,0x208440,0x210440,0x120440,0x210840,0x820840,0x240840,0x840840,0x49040,0x812040,0x842040,0x902040,0x248040]
def γ3 : List Nat := [0x63,0x65,0x69,0x71,0x2a2,0x1000a2,0x8000a2,0x622,0x2222,0x20222,0x40222,0x201022,0x6022,0x202022,0x44022,0x804022,0x140022,0x300022,0xa00022,0xa82,0x8882,0x100882,0x18082,0x808082,0x110082,0x22202,0x1c02,0x80c02,0x5402,0x44402,0xc0402,0x880402,0x3802,0x7002,0xe002,0x2a002,0x54002,0xa8002,0xe0002,0x2a0002,0x1c0002,0x380002,0x100064,0x8000a4,0x2224,0x40224,0x100824,0x201024,0x6024,0x202024,0x44024,0x804024,0x140024,0xa00024,0x644,0x2244,0x800444,0x8844,0x6044,0x402044,0x44044,0x140044,0x440044,0x300044,0xc00044,0xa84,0x8884,0x100884,0x18084,0x808084,0x110084,0x704,0x20304,0x1504,0x11104,0x201104,0x30104,0x220104,0x440204,0x1c04,0x44404,0x804404,0xc0404,0x3804,0x7004,0x203004,0x15004,0x301004,0xe004,0x602004,0xa8004,0xe0004,0x2a0004,0x10128,0x800128,0xa28,0x2228,0x40228,0x6028,0x202028,0x44028,0x804028,0x140028,0x300028,0xa00028,0x10148,0x800148,0xa48,0xc48,0x40448,0x8848,0x100848,0x402048,0x18048,0x808048,0x110048,0x440048,0x500048,0xc00048,0x708,0x20308,0x1508,0x800508,0x11108,0x201108,0x30108,0x220108,0xa00108,0x402208,0x440208,0x1c08,0x80c08,0x5408,0x44408,0x804408,0x3808,0x101808,0x88808,0x180808,0x7008,0x15008,0xe008,0x2a008,0x222008,0x602008,0x1c008,0x80c008,0x54008,0x38008,0xa8008,0xe0008,0x2a0008,0x540008,0x380008,0xa80008,0x700008,0xe00008,0x10130,0x800130,0xa30,0x2230,0x40230,0x100830,0x6030,0x202030,0x44030,0x804030,0x140030,0x300030,0xa00030,0x800150,0xa50,0x400250,0xc50,0x40450,0x800450,0x8850,0x100850,0x6050,0xa050,0x202050,0x402050,0x44050,0x18050,0x808050,0x50050,0x110050,0x440050,0x300050,0x500050,0xc00050,0x710,0x20310,0x1510,0x800510,0x11110,0x201110,0x30110,0x220110,0xa00110,0x402210,0x440210,0x1c10,0x80c10,0x44410,0xc0410,0x3810,0x101810,0xa810,0x88810,0x180810,0x7010,0x203010,0xe010,0x2a010,0x222010,0x602010,0x1c010,0x80c010,0x54010,0xa8010,0x70010,0xe0010,0x2a0010,0x540010,0x380010,0xa80010,0x700010,0xe00010,0xa60,0x2260,0x40260,0x800460,0x8860,0x100860,0x11060,0x18060,0x808060,0x50060,0x110060,0xa00060,0x180a0,0x8080a0,0x1100a0,0x720,0x800520,0x11120,0x30120,0xa00120,0xe20,0x40620,0x2a20,0x60220,0x80c20,0x804420,0x880420,0x3820,0x101820,0xa820,0x203020,0x15020,0x111020,0x301020,0x222020,0x602020,0x1c020,0x80c020,0x54020,0xc04020,0x38020,0x888020,0x70020,0x150020,0x2a0020,0x380020,0xa80020,0xe00020,0x8001c0,0x8080c0,0xc000c0,0x800540,0x11140,0xa00140,0xe40,0x40640,0x2a40,0x22240,0x402240,0x60240,0x440240,0x1c40,0x804440,0xa840,0x7040,0x203040,0x111040,0x301040,0x80c040,0xc04040,0x38040,0x888040,0x150040,0xa80040,0xe00040]
def ε2 : List Nat := [0x5e,0x9e,0x11e,0x21e,0x41e,0x401e,0x40001e,0x80001e,0x40010e,0x40040e,0x400116,0x800216,0x802016,0x410016,0x400146,0x100246,0x400906,0x102106,0x408106,0x208206,0x408406,0x842006,0x13a,0x15a,0x205a,0x40005a,0x411a,0x4011a,0x10011a,0x421a,0x80021a,0x21001a,0x81001a,0x84001a,0x40014a,0x124a,0x10024a,0x20024a,0x42004a,0x4090a,0x40090a,0x4210a,0x4810a,0x10810a,0x40810a,0x10820a,0x20820a,0x81020a,0x90020a,0x1240a,0x10840a,0x20840a,0x40840a,0x41040a,0x42040a,0x41080a,0x81080a,0x42080a,0x82080a,0x24080a,0x84080a,0x82100a,0x84200a,0x90200a,0x24800a,0x92000a,0x2152,0x100152,0x400152,0x100252,0x200252,0x4912,0x40912,0x400912,0x42112,0x102112,0x104112,0x48112,0x108112,0x408112,0x480112,0x104212,0x108212,0x208212,0x210212,0x810212,0x900212,0x12412,0x208412,0x408412,0x410412,0x120412,0x210812,0x410812,0x810812,0x240812,0x840812,0x409012,0x841012,0x812012,0x842012,0x902012,0x248012,0x400922,0x408122,0x410822,0x4942,0x400942,0x42142,0x82142,0x102142,0x84142,0x104142,0x480142,0x81242,0x84242,0x104242,0x204242,0x420442,0x421042,0xbc,0xdc,0x49c,0x409c,0x2009c,0x4009c,0x20009c,0x121c,0x421c,0x821c,0x1021c,0x10021c,0x20021c,0x81001c,0x40ac,0x2048c,0x20048c,0x2108c,0x20408c,0x24008c,0x10420c,0x20420c,0x20820c,0x21020c,0x81020c,0x1240c,0x10240c,0x10840c,0x20840c,0x21040c,0x41040c,0x81080c,0x200494,0x21094,0x41094,0x42094,0x24094,0x204094,0x240094,0x102114,0x104114,0x9214,0x801214,0x108214,0x208214,0x210214,0x810214,0x900214,0x408414,0x410814,0x409014,0x812014,0x420a4,0x240a4,0x840a4,0x400924,0x42124,0x408124,0x410424,0x420424,0x421024,0x490024,0x204c4,0x420c4,0x820c4,0x240c4,0x840c4,0x2040c4,0x2400c4,0x400944,0x102144,0x408144,0x81244,0x421044,0x4b8,0x40b8,0x400b8,0x938,0x4138,0x8138,0x10438,0x4d8,0x20d8,0x40d8,0x200d8,0x2000d8,0x2498,0x20498,0x200498,0x21098,0x41098,0x42098,0x24098,0x84098,0x204098,0x240098,0x4918,0x102118,0x104118,0x108118,0x801218,0x108218,0x90218,0x210218,0x810218,0x102418,0x108418,0x210418,0x210818,0x820818,0x812018,0x248018,0x24a8,0x204a8,0x2004a8,0x210a8,0x410a8,0x810a8,0x240a8,0x840a8,0x2040a8,0x4928,0x400928,0x84128,0x408128,0x480128,0x408428,0x410428,0x420428,0x410828,0x420828,0x409028,0x421028,0x481028,0x490028,0x24c8,0x204c8,0x2004c8,0x210c8,0x410c8,0x810c8,0x420c8,0x820c8,0x240c8,0x840c8,0x2040c8,0x2400c8,0x102148,0x84148,0x408148,0x408448,0x410448,0x420448,0x420848,0x409048,0x421048,0x490048,0x24b0,0x204b0,0x2004b0,0x210b0,0x810b0,0x420b0,0x820b0,0x240b0,0x840b0,0x2040b0,0x2400b0,0x4930,0x400930,0x42130,0x82130,0x84130,0x104130,0x48130,0x108130,0x408130,0x480130,0x410430,0x409030,0x421030,0x481030,0x124030,0x490030,0x24d0,0x2004d0,0x210d0,0x410d0,0x420d0,0x820d0,0x240d0,0x840d0,0x2040d0,0x2400d0,0x4950,0x400950,0x42150,0x82150,0x104150,0x408150,0x480150,0x81250,0x421050,0x24e0,0x810e0,0x820e0,0x240e0,0x840e0,0x84160,0x480160,0x84260]
def κ8 : List Nat := [
0x2802b0d40d400005107b0860d30d300002707b0820d20d200002705e0650d10d100001f05e0640d00d000001f0510570cf0cf00000d07b07e0ce0ce00000d01f0220cd0cd0000590830860cc0cc0000400640670cb0cb00003e07f0840ca0ca00002b07f0820c90c900003d07e0840c80c800003307e0830c70c700002203d0400c60c600003c0600670c50c500003207d0830c40c400002907d0820c30c30000310520590c20c200002805f0650c10c100002005f0640c00c00000200520570bf0bf0000130520550be0be00001302802b0bd0bd00002707b0820bc0bc00001f05e0640bb0bb00001f0510570ba0ba00000d01f0220b90b900003e0b80b80000330b70b70000320b60b60000310b50b50000200b40b40000710b30b300006a0b20b20000710b10b100006a0b00b00000010af0af0000710ae0ae00006a0ad0ad0000010ac0ac00006a0ab0ab0000010aa0aa00008b08c0a90a900008a08c0a80a800008a08b0a70a700008908c0a60a600008908b0a50a500008908a0a40a4,
0x10410400000f01401510310300004607c08510210200003b04604e10110100001903b03f10010000000e01901b0ff0ff00000a0460470fe0fe00000a00e00f0fd0fd0000120300340fc0fc00002504f0580fb0fb00001d0790810fa0fa00001d02502d0f90f900000704f0530f80f800000701d0210f70f70000020070090f60f60000870f50f50000690f40f400005a0f30f30000800f20f200003f0f10f10000620f00f000001c0ef0ef0000610ee0ee00003a0ed0ed0000300ec0ec0000120eb0eb0000060ea0ea0000790e90e900004f0e80e80000020e70e700008c08d08e0e608e00008b08d08e0e50e500008a08d08e0e40e400008908d08e0e30e30000400640670e20e200005507f0860e10e100003e07f0840e00e000002b07f0820df0df00002203d0400de0de00003c07d0840dd0dd00003c0600670dc0dc00003207d0830db0db0000290600650da0da0000310520590d90d900002805f0650d80d800002005f0640d70d70000200520570d60d60000130520550d50d5000013,
0x13713700000f01401513613600003b04604e13513500001907c08013413400001903b03f13313300000a00e00f13213200003a06c07513113100002f05d06613013000002602f03712f12f00000c05d06112e12e00000c02602a12d12d00000500c00e12c12c00000302f03012b12b00000300500612a12a00002504f05812912900001d07908112812800001d02502d12712700000704f05312600700000701d02112512500000200700912400200008812312300006912212200007512112100005a12012000003f11f11f00007011e11e00001c11d11d00002111c11c00007c11b11b00001211a11a00000611911900008711811800005a11711700008011611600003f11511500006211411400001c11311300006111211200005311111100003a11011000001210f10f00007910e10e00005b06806910c10c00004e05a05b10b10b00004d06606810a10a00004204d04e10910900003604b04d10810800002c03f04110710700002303403610610600001c02302410510500001501b01c,
0x1401516a16a00001907c08016916900001903b03f16816800000e01901b16716700000a04604716616600000a00e00f16516500003a06c07516416400001206c07016316300005d07a08716216200002f05d06616116100002602f03716016000000c05d06115f15f00000c02602a15e15e00000507a07c15d15d00000500c00e15c15c00000302f03015b15b00000300500615a15a00008815915900007715815800007515715700005815615600008115515500002d15415400007015315300005315215200002115115100003b15015000000a14f14f00000914e14e00007a14d14d00002614c14c00008714b14b00006914a14a00005a14914900008014814800003f14714700006214614600001c14514500003a14414400001214314300000914214200007a14114100002614014000004d06606813f13f00004204d04e13e13e00003604b04d13d13d00006207007813c13c00001c02302413b13b00005406106913a13a00001b02a02c13913900001506106213813800001501b01c,
0x6919f19f00007519e19e00005819d19d00004119c19c00008119b19b00002d19a19a00003f19919900007019819800006219719700002319619600001c19519500005319419400002119319300007c19219200003b19119100000a19019000006c18f18f00000918e18e00007a18d18d00008718c18c00006918b18b00005a18a18a00008018918900003f18818800006218718700001c18618600005318518500003a18418400001218318300000918218200007a18118100002618018000007808708817f17f00006907707817e17e00006808508717d17d00005b06806917c17c00005a07507717b17b00004d06606817a17a00004204d04e17917900003604b04d17817800002d03603717717700002c03f04117617600002408008117517500002402c02d17417400006207007817317300003406206617217200002303403617117100001c02302417017000001b02a02c16f16f00001501b01c16e16e00004705305b16d16d00002104704b16c16c00000f05305416b16b00000f,
0x211cc1cc00007c1cb1cb00003a1ca1ca0000121c91c90000091c81c80000780870881c71c70000690770781c60770000680850871c51c500005b0680691c41c400005a0750771c31c300004d0660681c21c200004204d04e1c104e0000370410421c01c000003604b04d1bf1bf00002c03f0411be1be0000240800811bd1bd00002402c02d1bc1bc0000620700781bb1bb0000340620661ba1ba0000230340361b91b900001c0230241b81b80000150610621b71b700001501b01c1b61b600004705305b1b51b500002104704b1b41b40000140210231b31b300000f0530541b21b200000f0140151b11b100003b04604e1b01b000001903b03f1af1af00000a0460471ae1ae00000a00e00f1ad1ad00003a06c0751ac1ac00001206c0701ab1ab00005d07a0871aa1aa00002f05d0661a91a900002602f0371a81a800000c05d0611a71a700000c02602a1a61a600000507a07c1a51a500000500c00e1a41a400000302f0301a31a30000030050061a21a20000881a11a10000771a01a0,
0x1d0790811f901d00000107907a1f80010000780870881f71f70000680850871f61f600005b0680691f51f500004d0660681f406600004105805a1f31f30000370410421f21f200004b0810851f11f100002d0360371f01f00000710800881ef1ef00002c03f0411ee03f0000240800811ed1ed00002402c02d1ec1ec0000620700781eb1eb0000340620661ea1ea0000540610691e91e900002a0540581e81e800001b02a02c1e71e70000150610621e61e60000140210231e51e500000f0530541e405300000f0140151e31e300004607c0851e204600001907c0801e11e100000a0460471e004700003003a0421df1df0000090120141de1de00000603a03b1dd1dd00000600900a1dc1dc00005d07a0871db1db00002602f0371da02f00000c02602a1d91d900000507a07c1d81d80000030050061d71d700002504f0581d604f00001d0790811d51d500001d02502d1d41d40000871d31d30000581d21d20000411d11d10000811d01d000002d1cf1cf00002a1ce1ce0000531cd1cd,
0xa40a60a807f21f21f0000a40a60a807b21e21e0000a40a60a806b21d21d0000a40a50a706d21c21c0000a40a50a706b21b21b0000a40a50a60a70a80a921a21a0000a40a50a60a70a80a92192190000a40a50a60a70a80a92182180000a40a50a60a70a80a92172170000a40a50a60a70a80a92162160000a40a50a60a70a80a92152150000a40a50a60a70a80a92142140000a40a50a60a70a80a921321300007808708821208700006808508721108500004105805a21021000004b08108520f04b00002d03603720e03700007108008820d08000002408008120c20c00005406106920b05400002a05405820a02a00001506106220906200001501b01c20801c00001402102320720700001907c08020601900000a00e00f20500f00003a06c07520420400003003a04220320300001206c07020220200001203003420120100000901201420020000000603a03b1ff1ff00000600900a1fe1fe00005d07a0871fd1fd00000c02602a1fc02600000507a07c1fb00500006a0790881fa1fa,
0xa502005f0642462460000a50200520572452450000a501302802b2442440000a505107b0862432430000a502707b0822422420000a501f05e0642412410000a501f0510572402400000a501e06b07223f23f0000a501e05005723e23e0000a501e03904023d23d0000a501103903e23c23c0000a500806b06e23b23b0000a500803903c23a23a0000a50742392390000a505e2382380000a50512372370000a500d2362360000a506b2352350000a50a60a90842342340000a50a60a90822332330000a50a60a90652322320000a50a60a907b2312310000a50a60a90182302300000a50a60a905022f22f0000a50a60a903922e22e0000a50a60a901722d22d0000a50a60a922c22c0000a50a60a922b22b0000a50a60a922a22a0000a50a60a92292290000a403e07f0842282280000a402006d0722272270000a401f05e0642262260000a401e06b0722252250000a40110500552242240000a400806b06e2232230000a40512222220000a406b2212210000a40a60a8073220220000,
0xa602006d07226c26c0000a602005f06426b26b0000a601302802b26a26a0000a605107b0862692690000a602707b0822682680000a602705e0652672670000a601f05e0642662660000a601f0510572652650000a60180510562642640000a604406b0762632630000a601e06b0722622620000a601e0500572612610000a601e0390402602600000a601705005625f25f0000a601105005525e25e0000a601103903e25d25d0000a600806b06e25c25c0000a600803903c25b25b0000a600801701a25a25a0000a605e2592590000a60512582580000a606b2572570000a60502562560000a60112552550000a50590830862540a50000a50400640672532530000a505507f0862522520000a503e07f0842512510000a503307e0832502500000a503c07d08424f24f0000a503c06006724e24e0000a503207d08324d24d0000a503206e07424c24c0000a502907d08224b24b0000a502906e07324a24a0000a503106d0742492490000a502806d0732482480000a502006d072247247,
0x2942940000a70a80a90182932930000a70a80a900d2922920000a70a80a905c2912910000a70a80a90382902900000a70a80a902e28f28f0000a70a80a901628e28e0000a70a80a900428d28d0000a70a80a928c28c0000a70a80a928b28b00003306f07428a28a00003106d07428928900001805e06328828800001805105628728700001804504a28628600000d04504828528500004406b07628428400001705005628328300001704404a28228200001105005528128100001104404928028000001103903e27f27f00000806b06e27e27e00000801701a27d27d00002906e07327c27c00001e06b07227b27b00000806b06e27a27a0000a60400640672790a60000a605507f0862782780000a603e07f0842772770000a602b07f0822762760000a603d07e0842752750000a602206f0722742740000a603c07d08427303c0000a603c0600672722720000a602907d0822712710000a602906e0732702700000a602906006526f26f0000a603105205926e26e0000a602806d07326d26d,
0x2b90000a802705e0652b82b80000a801f05e0642b72b70000a801f0510572b62b60000a800d07b07e2b52b50000a800d01f0222b42b40000a80170500562b32b30000a80110500552b22b20000a803805c0672b12b10000a801605c0632b02b00000a801602e0352af2af0000a801003803e2ae2ae0000a800b03803d2ad2ad0000a800b02e0332ac2ac0000a800405c05f2ab2ab0000a702907d0822aa2aa0000a702806d0732a92a90000a702805f0652a82a80000a702005f0642a72a70000a70200520572a62a60000a70130520552a52a50000a701302802b2a42a40000a702707b0822a32a30000a702705e0652a22a20000a701f05e0642a12a10000a701805e0632a02a00000a701805105629f29f0000a703805c06729e29e0000a701605c06329d29d0000a700b02e03329c29c0000a700405c05f29b29b0000a700402e03129a29a0000a70162992990000a70a80a90822982980000a70a80a905e2972970000a70a80a90512962960000a70a80a90272952950000a70a80a901f,
0x2e42e40000a900405c05f2e32e30000a900402e0312e22e20000a90040100132e12e10000a905c2e02e00000a902e2df2df0000a90162de2de0000a90102dd2dd0000a90042dc2dc0000a90282db2db0000a901e2da2da0000a90172d92d90000a90082d82d80000a90382d72d70000a90162d62d60000a90042d52d500003306f0742d42d400000d0450482d32d300001e06b0722d22d20000110500552d12d100000806b06e2d02d000003805c0672cf2cf00001605c0632ce2ce00001604304a2cd2cd00001602e0352cc2cc0000100430492cb2cb00001003803e2ca2ca00000402e0312c92c900004c0730762c82c800003306f0742c72c700003106d0742c62c600002806d0732c52c500001e06b0722c42c400001103903e2c32c300000806b06e2c22c200001604304a2c12c100001602e0352c02c000001003803e2bf2bf0000a802b07f0822be2be0000a802206f0722bd2bd0000a802906e0732bc2bc0000a802006d0722bb2bb0000a805107b0862ba2ba0000a802707b0822b9,
0x30b00002806d07330a30a00002006d07230930900004406b07630830800001e06b07230730700001704404a30630600000806b06e30530500000801701a30430400001605c06330330300001604304a30230200001602e03530130100000b04304830030000000b03803d2ff2ff00000b02e0332fe2fe00000405c05f2fd2fd00000402e0312fc2fc0000040100132fb2fb0000a90400640672fa2fa0000a902b07f0822f907f0000a903207d0832f807d0000a90290600652f70650000a902805f0652f62f60000a90200520572f52f50000a90130520552f42f40000a902707b0822f307b0000a902705e0652f205e0000a902704504c2f12f10000a901f0510572f001f0000a900d07b07e2ef07e0000a901e0500572ee2ee0000a90170500562ed2ed0000a90110500552ec2ec0000a900801701a2eb2eb0000a903805c0672ea2ea0000a901605c0632e92e90000a901604304a2e82e80000a901602e0352e72e70000a901003803e2e62e60000a900b03803d2e52e50000a900b02e033,
0x1103903e33533500000806b06e33433400000801701a33333300003805c06733233200001605c06333133100001604304a33033000001602e03532f32f00001004304932e32e00001003803e32d32d00000b04304832c32c00000b02e03332b32b00000405c05f32a32a00000402e03132932900000401001332832800004c07307632732700003306f07432632600002206f07232532500003206e07432403200003106d07432332300002806d07332232200002006d07232132100001e06b07232032000001704404a31f31f00001105005531e31e00003805c06731d31d00001605c06331c31c00001604304a31b31b00001602e03531a31a00001004304931931900001003803e31831800000b04304831731700000b03803d31631600000b02e03331531500000405c05f31431400000402e03131331300000401001331231200004c07307631131100004806f07631031000003306f07430f30f00002206f07230e30e00003206e07430d30d00002906e07330c30c00003106d07430b,
0x160cb0000bb0c00cb1dd0bb0000b20b31a11c734b0b200001804504a35d04a00004406b07635c07600001704404a35b35b00001604304a35a01600001602e03535902e00001004304935835800000b04304835735700000401001335635600003306f07435506f00000d04504835435400004406b07635335300001e06b07235201e00001705005635105600001104404935001100001103903e34f03900000806b06e34e06e00000801701a34d01a00003805c06734c06700001605c06334b34b00001604304a34a34a00001602e03534934900001004304934834800001003803e34734700000b03803d34634600000b02e03334534500000405c05f34405f00000401001334334300004c07307634204c00003505605934134100004806f07634034000003306f07433f33f00002206f07233e02200002806d07333d33d00004406b07633c33c00001e06b07233b33b00001e05005733a05700001e03904033933900001705005633833800001704404a337337000011044049336336000,
0x33106e0b32e92de17e16117a18531714216509809a2dc2dc00009716115b16009905e1a81a634533100033133232a1af32a00008e32819733133232a1af19700031331531a15c1650973252ec33606e08e3281951972e933600032d32e3281b03280000b32e92e728e1bb1c233608e28c0e411f11d2bf33600017317e18519f2df06e1ba0772ec2ec00019719f2ec19f0001850b306e08e19933218500001e06e3531b406e0003312eb2ed1851850000ac08f2150aa3250002fb30130300021b3220e52fb2fc3012fe1673220003032ff2fd2fb1722fb0001671682ff2ff00030230317a30300032232632732032515c3220003260321653260001781773273270003213223231773220000cf0cd0540cf0000a00a10af0001aa0d70d70000af0920ac0ad08f0aa0ab21b21b00020c0cb0cb0000800870cb0e20800000461f11f60c01f10000b00b115917f31c17f00014b16217d30817d0001a509715d1622e30d70000b00b117f2e90d00001d51ed0cb0cb0000d00d70e21ff0e200004b1d0,
0x28c09411912b29a1190000ac0ad08f2d00aa0ab11b1272250f90fa2332d00002a929811b11b00006e0b334a05601a1b506e00009918118007b3220000de1ff2030d60d41cd1d23220b00b10962ff0e514231a2de2fd14015b0b333606e1420000190d60d40541cd1d22010de3220b00b10962ff0e51422fd1402b331331515c01900016115b33606e0b311f2e90ac0ad08f1bb0772d00aa0ab2b30071291222232a20f60902b300001635835701c3580002fb3032ff2fc2ff00015d1621412fd2fd0000b30773490561a91970000d60d41d20d40000992dc32a18118007b3360001a71a93452dc0000a01201200001201dc1dd0c51200000c10af1f00d60c20541e81f30de3570c52102031c81e50d43220b00b10963030e53361972dc14216115b1601201a71a934512000006e0b31bb0772de11f0ac0ad2d02b31201291221112a211a1200002b22b311d2b30002d02d21252d00002b22c310d1112d011100028c28e0e411f11d2bf11f00009732506e28c0b30e42de28e11f11d2bf142000,
0x1d50e927b2c80000f60e727a0e70002c72c52c81352c700012f12d2c72c700021b0e51451473180d300021b0960930972152150001271281252aa2aa00015d15c07e3570001b71ba1bb33f0a300009605f06734b1af05f00009608e34318705f06734b1af3480000963473483431b03430000dd09e09f0a10a20a30b404b3571d31ca0dc0b40000dd0e20b41d30b40000d30dd0dd0000dd2000e10dd0000df0e00e12100e10001e31de1e50b91de00002f1d802f0001d80bc1d80000bc0c30c91de0bc0001d81db0c11d80001d902f0c71f11d81db0c00c21ed1f30c51e51cc0e20cf3560800851fd3580b032b08e0191420620540d411902f0001191ff11900009632832a1b71ba32b32b00021b08e1191190002001fe0d40b00000dd2001fe0b03563560000cb1cc1cc0001cc0d31cc0000ce0d20d302a0d30000dd2001fe1cc3561cc0000db0dd2030dd0002001cd0e10b000021b0960960000b021b21b0000962ff0e506e0971811802fd14032215a15b1192d0163164318119000093,
0x1d80bc1f11cb35b1d80000dd02e0bc1f108002e0001cf1d41f002e02e0001eb0bb0c11cf1d41f002e1eb0000dd1eb0bd0be1f31e91f50c80c60cb1eb0000dd1de1eb1e61ea0b60c408e1d033d0c61d11eb0001ec0bc1e11ef0c10bd33d1de1ea08e0b61ef00009621b0a307f2dd16f17408e19119c2e133d16619e23b16031503200f17400009621b2e008e19119c2e333d1671661ac19e32531503200f32500017823b15b16005e32500009621b0973252140aa0ab23f23b0f723b00009621b17417831531e03f07f2e02e31911e700009621b1aa0a307f2dd19c07f00009621b2e62ea0a303f00014a15f31e31e0000dc0d32070d300030930a17430a00017214630b1870001870a30a30001752002000001ec03f1e70c61ec0003333371ae0e10001e11ed14830920000021b0960971a215b09b1c50001aa1c51c718c33c1aa0002392490e514f30d0d10000d10da1fe0da0000dd0b71fd0870760b70000e20b50b70370d10da1fe0b70000b70b600f0b70000d80b50370b50000fa2c82c8,
0x1a805e2cd00009621b28f29c1a91a815e15f05e29c00021b29b0942cd29b00009621b2cd0992cd00021b09612a13129b16128f1a92b02ab2b11af29b00021b29d29b29e16829b00021b0962cd16113f29112d1a71a92ac2cd00009621b28f1a91a82912b815f12d29c2cd00009621b13012b12f09409913f2cc2a215e2e41a91a82b82a20001a61a72b82cc00009621b2952a21a81a615f2e42a20001611602a213f0002cd2ce2cc13f2ce00008f0ab0ab00008f0aa0aa00009621b08f21408f00021b09609933433400021b09609d1511522f53340001f133c33b3341b433c00034305f1b71ba1bb06f06f0001f117a16130631300021b3133140ca31c31b17a31400021b31231417231400021b1671683160ca00021b31331a3151673130001f01f11f10000bc0c71f21f00c80ca0bb1e61f00000c40c70cc0530c70000dd1f10cb0bb1db1f71d30761d700019119c19e1ef1eb02e0bb1d81d41ce1d70660470c41ce0001d11ce0c81ce00004a35b1d71d70000dd1f11db1cb35b1d40000dd,
0x21b15a15b2e72e41bc15e15f2b42a81322a800009621b0991a215a15b2e21a200009621b1d715a15b1632e22e41a515e2b51321362a42a40000dd1f02b81602a315515914d2941d719a0da1d70000d80da0da00021b0962e415c2e209b2b800008f0aa0ab0f70f80f622512712812510310300009621b10309921610300009621b15a15b16309c2b81031a61a42bc2e11b110300009621b0aa0ab0fd2b92b51a813813a2e72241bc1032741030000dd0ab19b1a527426c0fd0fd0002cc2b82b80000021a91a82b82b800009621b08f0aa0ab2e22e72e41a515e15f2b92a81bc0912740fd00200009621b1a309c2e209c0000aa0ab08f0020902230f609000021b0932a207e09300021b07e15a15b09429a12a07e00021b0960992ac12d12e12c29128f29a1a915d15c2ab1a51a407e07e00009621b1f01f11611602a829115d15c1aa1a707e29100021b0ad0ae0932a229b29b00021b29b12e2ac15a15b09429a12a29b00021b0960992ac2ac00009629c1611602cd2ac1a61a705e2ac0001a9,
0x2190b10930ac0901032231250072252c40f90fa13f2182180002181a31a221800009621b2ba15a15b1631642702bb1a51361322e71a91a81b91bf2e90d02762e817e21a10610524d21816c1342a621800009621b1af1b82e613200009621b0dd1f12b42b61321362a517e1a61a91c42e415e16b24b15515914d2a707611208e34013600009621b2ea2e91af1a600009621b2e22e11b92b42bb1322bb0000ab09621b1a61a42702e11b12700001f00dd0ab09b1a61a72701b22962b617e19b2972ba1182ba0000ab21b0962a02701c52b81a929f29215c15e15f09b2f609b00009621b0dd13913229329f17e17b2ea1af2e32bb35719b29f0001f01f121b0961611602a105e2bd1aa1393572ba29f1c509d1c416d2f11c500009621b1a82b81612a12a02bd13911229329f0b90c61bc1be17b1dd2b60222ea0bf18b2a00000dd2bd2b519b2bd0001f01f12a02971391aa2b52a00001f01f121b11810e2a02a109f11617835b3020e52a10000ab1f02201a81a61a22a41182a82b813f13f000096,
0xab2272270000ab0aa2252250000ab0aa2232230000aa0ab2212210000ab0aa21d21d0000ab21c21c0000ab2192190000dd0870870000dd0850850000dd04b04b0000dd20c20c0000dd1fd1fd0000dd0050050000dd1fa1fa0000dd01d01d0000dd0010010001f01f71f70001f01ed1ed0001f01e11e10001f01db1db0001f01d51d50001f00dd1d31d30001f00dd1cb1cb0000dd1a11a10000dd19b19b0000dd1921920000dd18d18d0001f018c18c0001f01891890000dd1551550001f014b14b0001f01481480000dd1231230001f01161160001f010e10e00008f0fb0fb00008f0fa0fa00008f0f90f900008f0f80f800008f0f70f700008f0f60f60001f00f50f50001f00f20f200008f1f00e90e900008f0e80e80000c60b81e60b800021b15a15b09412a12b29a29a0000dd1f108f0aa0ab1b41ae1b533b26208e0f90fa0b735b0160051fd0da03714c0d924b2100dc1511522f515a24201f18e04a1820e71820001f01f11ec1e10bd1de1e61ea0b70b700021b0960aa0ab08f09729b,
0x2e02e000021b0962dd2dd00021b0962d72d700021b0962d62d600021b0962d52d50001f12c12c10000962b12b10000962b02b00000962af2af0000962ae2ae0000962ad2ad00021b29929900021b09629029000021b09628e28e00021b09628d28d00021b09628b28b0000ab28a28a0000ab2892890000aa0ab2842840000aa2832830000aa2822820000aa2812810000aa2802800000aa27f27f0000aa0ab27e27e0000aa27d27d0000ab27c27c0000aa0ab27b27b0000aa0ab27a27a0000ab26d26d0000aa0ab2632630000aa0ab2622620000aa2612610000aa2602600000aa25f25f0000aa25e25e0000aa25d25d0000ab0aa25c25c0000aa25b25b0000aa25a25a0000aa0ab2572570000aa2562560000aa2552550000ab24c24c0000ab24a24a0000ab2492490000ab2482480000ab2472470000aa23e23e0000aa23d23d0000aa23c23c0000aa23a23a0000ab2392390000aa0ab2352350000aa22f22f0000aa22e22e0000aa22d22d0000ab22c22c0000aa22a22a0000aa229229000,
0xb40b40000961970960000962dc2dc0001f112012000009621b33133100009621b0d70d70001f11f00dd0cb0dd0001f11f00dd0800800000dd17f17f0001f11f017d17d0000960d00d00000dd0b20b200009621b09909900009621b09809800009621b09709700021b0950950000aa08f0910910001f10760760001f135b35b00009606706700009634b34b00009634a34a0000963493490000963473470000963463460000963453450001f104c04c0001f13373370000961f133033000009632f32f00009632d32d0000961f132c32c00009632932900021b31d31d00021b31c31c00021b31b31b00021b31a31a00021b31931900021b31831800021b31731700021b31631600021b3153150001f13113110001f13103100001f130630600021b1f130230200021b30130100021b1f130030000021b2fe2fe00021b2fc2fc00021b0962ea2ea00021b0962e92e900021b0962e62e600021b0962e52e500021b0962e42e400021b0962e32e300021b0962e22e200021b0962e12e100021b096,
0x1c82071fe0d50a202a1dd3140c60e51e61e91fa09721829b0930b30ac2d63300900b113a3411c307719d32d2d71ab17629514e0651622aa2250f90fa0f724b32d0002162950f612727a2c40e30e422129500009c19b1bf19a1a23412e42160f627a0e30ea0ec28934100015a15b14e2e207d1a41b017d2e432d15e1bb0652e400009915a15b14e09c30d24c2b62230f70f826509c0001250072b62b60000f627a24c0ec24c0000992160f62231250072b609900019319418e1ae33413a2160f627a0e30ec0ea28913a00015a15b14e2e21a904e2e332d2d71621b11762aa2b62b72b413a13a00032f04e2d716833415b14e30d33400033c0b33373383331b51fa0000b507635b1fa0800b70bb0800000010051fd09f0e20da1d50370bb0d92100dc2070b80b50b90ba1e90b50001df1dd0b50b50001f11f01741740001f11f01e71e70001f02002000001f10e10e10001f11f01aa1aa0000ab0d10d10001f00ab0aa08f2c80aa0000ab0aa08f0e70e70001f12c72c70000aa2152150001f11f0,
0xf90fa27127100010b1e91f30b90bd1dd0b40000ba0bf1dd10b00025f25e0ef23200033332f1b40e825f25e26110532c00008534a34b3491c234a0000850ba0bf1e11cb1dc0d91fa02a21008e06f04b00009706506500004b0850e20850000b117016e14530e17000034a08e3371ec1e10bd0bf1e61ea26f0e80b90c632c1b21931ad1b10b432923210b25d1050eb2881ad0001ac1c026a1b01c72670eb27f2100d923223200023216115f0d52320002e323215c1600d52320001020f226a2880eb26a0002762680eb1b000025a25b0f20ef27f19c26f2711aa26f00018225b1b004e34908e3331ec1e10bd0bf1ea0e83291820001b41ae1b518218200029b0930ac2232211250e42c40650001822570b334908e0571e90e80b90c61df1dd32918200033c25708e2570001c204e2e32ea15d16831c2e90b32571821820001cb00f0bf3151e90e80e50b90c62fe1df0d500026126010b10b0000f70f826114e0002ea2e515f32d00027a27e0e327e0000a032d0a000032d2101ff0d932d0000dc,
0x18a1b422f25c0f822f00008508e2da22933c19b1930e30b333322d0ef0f10f227f00509f0260d93140e81522ed23e1c30f703c15200030431108e2da2d81932d800034a0b333c18818634731100030d30730e30915c30d00017731a30d15130d0001771783111770000b10d330a16730f30e3101780d300033733304e1b432f32c0e70e81bb2642611a10050d92100dc20727121524b0ae2af2b013032c0000fa10526926e1a11a100008500509f0260aa3142690e519b18d0572611e90f90b90c61dd1df2c621629a2da15515415124b24b00012a12b2c92c60e42c60000ad2712710000ac0902712710000850e928420710828102a21028a27f0ff0f13370e104e26e26e00019319a25a3330f22692680fb25a0000dc2100d91cb0bf1e90b90c60b41df1de27e2b60f70f80f614e27b26419b2690e90f233032f04e0e90000851fd0871d307607600009729b0930ac0902b927a2710e30dc21019e0d90650052b60000f70f80f622526512712819b19a2b92b90002231252b622519b19319a,
0x1ed0000371011092892890000ba0bb1d320c0eb0f00ef2881c80000370da1d30800ba1db01d0a10d906f2100a00dc1e11c80a20a00000800ba01d1db1cb0a10a10000da01d08520c1d30370e20d902a2100dc06f20706f0001f70851db20c0800bb1d30e20da01d0dd03708e0a00a00000da0e20370370001d30da0da0000bb0801d31d30000bb0dd0ba0ba0000bb1f71f70000bb1db1db0000dd0bb0bb0000e20800800000e201d0dd0dd0000e220c20c0000e201d01d0000e21ed0e20000850cf1fd0870760bb1ed1d509e02f1201ed0001db1f707607600008501d20c0dd0bb1db1f70800800000b90ba1e90ba0001a62e31a600030130216d23e24015b1bd0001aa19b1bd34b34b00027a27b0f727b0000aa0e72690f80e827a1320002f41322f40000b130a30e1671b00000f90fa0f727c25c0e33461841be3541b11b025518c0f00eb26727c00008535434504e3540003463471b13460000850973070b12d815234a3110b330633c16d34800522f2ee18b18a0673060000851b8039011,
0x2212230e41252c413b0000bb0da0dd0e21f71db1d301d20c0370800973062571510b330534a0b108e2d622d1c80f127f3050000bb1db1f70dd1d301d20c0370800e213b0652570b334a08e2d40ac0ad22522122311c13b00008020c0bb0ba1d301d08503721528b29a0e42ce0ae09511413710f2cf2d32d413e2d40001db1f70dd08020c0850370bb1d301d0f60fe2c22570b334a08e12721528b29a0e42ce0ae09513b1142272cf13313b00008501d0ba1db2cb2ca1101351150950e12d50950000801f70ac0ad0902252210911270e42c51270000bb1db0801f729b0930ac0902252210911270e42c52c20000da0e201d08520c1d30370800d902a2100dc2073140e51d21d20001db1f70800e20dd0bb03720c01d0da1d30ba1d21dc1dd27b0c60e31e904b09729b0930650ac0f722522111c0e42c21d20000dd1db0800850ba0bb1d320c0da0e21f70bf1e91cd1d20c627b0bd1df0e328428927f0eb0f01c82881051ed15115430c0b13023011781d20001f70dd1db1b0302301313179253,
0x801d301d0da0370e531f31c0b13191e71611792e116e1700962ea3250960001db1f70800dd09608e1912e51a72570b333032f1c209600001d20c03722c0960960000800da1f708e19c19133d3290b304e3301910000bb1f70801d301d0da03703f3252e12e100001d0bb1f70370da0801db1740a31692e12dd1912e100001d0371d30ba31523915c16e15f10a1091081ad2381442531e71e70000370da01d1d30bb1f71db1e71751e70000851db1f70800bb1d30e20da01d20c0dd0370f60fc0652812570fb0b31821ad1ad0001d30dc3173170000da1d30e202a2100dc20731713b0001d30ba01d03708013b0e531f31c0b131931731523916e15f10a10931827f1440eb2383170001d301d16117931d31700008501d31731916e31900020c01d0851d303731a31c31b17a31c00001d20c1d30850372350b131a31f31c17a31f0000bb1db1f71d30e20da0dd08003701d08520c13b3063052350b131a31f17813b0001db0dd1f708003720c01d1d30bb13b0f70652570b334a08e2d40ac0ad,
0x26125e1962370001c30772ea1bd0001f70bb1db0970930930001db0800dd1f70bb2570b32e90a307725e2460000bb1db0f01c83023011782461bd24130415a3040001db0bb0801f723600f27e0f70f80f60fe1272812150f01c823816730230117817a2461bd24130415a2360000801d30bb0e531f29a23823714a2380001db1f708020c0bb1d33171ed26f0e509631f27e0f70f80f60fe1272872812151040f029a23623815f2360000bb1db1f708016731c2fc2d51c82810f80f427e26f15016514f30024e17a26f0000bb01d0371db1f70800dd3023131781792d50a32ea2e91910b33312572d50000ba20c0370f30ed10928728128a1041ed0000ba0bb1d320c2d50eb0f02881ed1052d50001db1f70800bb0dd2810f806525525d1912d50000dd1d301d20c0370801db1f70bb0da1c82810f80fb0f30f40652570b334a08e26f2d519026f0001db16515c1503041c82810f80f323a1650002fe2fc30116515c1501c82810f80f323a2fc0000dd1f70b11b030a17716730f1670000dd1f7,
0x1d20c03708021d0b334a08e19e19825e1890001d301d20c0370800931890ae2990b334a28b08e2990000dd0801d301d20c0371f70bb1db21933c15315708e34a25618a03f2e618630131329900001d20c0850371d30800dd1db1f728e2ce0b30e433c2990f20f118818618927718900001d20c0850371d30dd1db1f70800bb0e531c0b10a02190ad0ae2150932ce33c0e412108e25618a18b2902b11471302c00a00001d301d20c0370800b30b234a08e19e19825e09729b0930ac09021c1471452e60a00000bb33032f1bf1a91a321c2770fa0f50a621c0000ba0ed10121609115a21c21c0001db25d25e0f13303331b525e0000a013b13b0000850801db0dd1f70ba0bb1d21cb0bf1e90c60b41df1f31de27b0e328413b12713b0000bb08003720c01d1d30dd1f71db0e223620727e0f70f80f60fe1272872150932570b334a08e31f23728b23814a14b1460f525212700016728b28e2d61131161150f20f122828b0000bb0f01c82381672d631f0000800e22461670e531f29a2371491bd,
0x3c2d10a31ab1b31142b71140000e21d32070dc2fa2fa00008003720c01d1d32fa0e531c0b112f0b30b234a08e19e19825d2770970930f229b0ac09021c2fa0000850dd0800371f70e201d20c0bb1db1d32190ad0ae2150932ce33c0e412312111e08e22834a0fa0f22622c034b1bc1b812f2be12f00016731c2d62fa2fa0000bb1f72f52fa09729b2fe21915315703f2fa0000dd1db1f70bb0801d301d20c03725c25d33c0a31b308e34a18630230117817a1792fa2fa0001db0801d301d20c0370dd1f70bb26d33c08e18a34a1af18830230117817a17924e16d1663091a62f51530a32f42f50001f70e20850dd0bb1db0371d301d20c09721829b34a2191be1af17f15315726d25110226d00020c0e21d32832812070dc0a016731c07b0a00001d31db0bb20c01d0e21f70ba0370dd0852990ac0ad0901890972d621921817f15315734a2fe03f1be1af33d18818a18430116015b09907b34b07b00016115f2fe2fe0001d301d20c0370800b30b234a08e19e1982d60f20f12772d60001d3,
0x1670e53192e11471681762d117924a1020d516a31e2e01910a32e32721900d50001db1f70bb1aa0a32770a300001d1d31f70bb22b2e00a32e00000dd0801d30da1f70bb01d03716e0d517a2e11702e53251910a32552dc2e10002e52ea1b71a725d2e50000bb16e31e2e116e0000801db1f70dd0371d301d20c0da0e231c0e52fc30d17f15716519c30024f0fa10223d15417124415400025323d16123d00025124f16a24f0000801d301d20c2fa27f18631c0e52fc17717f15716519c3023000f225124f16a1770001db1f70bb0da20c03701d17817a2531a60fa1aa0a32762341c019c1be34919c00016530017a16624e1650001f70dd17730e3091651770000850dd1db0801d301d20c0371f70bb0ba0b119e2190ad0ae2150932ce25c33c0e408e34a2550a31831b31862c02c113012b13d2b71860001d301d20c0371f70bb0b30b234a19e11425b25d0a31b31b12600fa2750ff2d122e32d19e0001681762482d10000dd1db0801f70bb09709329b0ac0902231250072252c40fa0e4277,
0x33c25c26308e1b52562630000370801d301d20c34a08e19121832f0b219827625e1a81a80001d301d20c03712f0b30b234a1911982771450001471481450f20f125114800008013008e1912180b319833032f1bf1c20a62660f31a325e1bf0000ba0bb1d308001d0da20c0370850e21db0eb0f01c810510428500f0dc1790e513008e1ce2180b333032f1bf1c20a62661001a326b0e126b0001d301d20c03734a1300b313000016730230130417817910023d17900008003720c01d1d30bb0ba0d50eb0f01c828810504e34a0b31300e516730230130417817910123d0d500008031c2130b10e42190ad0ae2152c12c013012b13d22613000016730230117817917a23d3040f33040000801db08e04e2180b333032f1bf1c20a62661011a326b0e104e0001f70e201d20c0850dd0bb1db33c09721829b31c2190b12180001f704e0b31be1af33d04e00033032f04e04e0000e20da1f72720a619a1b433004c0b327200020c0e208001d0dd0370bb0a00f80fb0f30f417727d20700f27f1540b1,
0x3453450000dd0ba0bb10b0b41dd1df1f31e928528500008008520c1d30bb0ba0e20da19102a2100dc2070fa0eb0f01c82881051041792850e504e1302850000850ba1d320c0bb08001d28027f0f30ed1011090fa2880f51580e531c2470b10ca0f92482d116f3160fa0000801d301d0f11072450fa1580e531c3190b10ca2d124931d17a0fa0001db1f70e20dd0371d301d20c16730d31c17f1582522431631580000801db1f70e201d20c0dd0372470e516730d30230115817824523e24015a24500001d31c3190b10ca2492471782470000370d919119100008003720c01d1d30bb0ba0e20850d528226b2802070dc15331c1a80b11670f60ed14812f2631450b30f534a08e19133032f2721c21910000800bb1d301d20c0e51672d607b0f30f412f17f15715323c2512fe0fa0f22533023011781530000850371f70e201d20c0bb1db1d331c0b11671482631bf0f50f41451071a80b32190ad0ae0932ce26211e12334b1b821f1a80000dd1db1f70800f90fa0f71450f31a80b32190ad093,
0x2190670b118431c2590e50f01582dc0000dd1db1dc0371d301d1f733c2dc0671be1af33d05f0000801dc1d301d20c08e2180b30b21a005f1a000033809709329b0ac09005f1a31a205f0000bb0dd27b0e31dc1db0e20f81ab3381e90e80c627825f0b41c81053332611933380000dd1db0bf3381e13380001f70ba0dd1db0e20da1dc27b2691320f805725a0f80000370801d301d20c1f71dc0ba0dd0e20da1db2042020dc1fe0d902a34508e2180b30b218f1a02691320f80bf2711e10933382040001db01d09f2852850000da0e20dd1dc1f71db0bb0800ba01d1d30370e32850a12042020d90dc02a0a23451e11dd08e0c62181e918f1a01fa09709329b0ac2710902b928500027b0800e30e30001dc1db0dd1f727b27b0000ba0dd0bb1de1dc0b40bf0c61e91dc0001f70dd1db27b2852850000dd1f71db0800e21d30da0370bb2850c61e90bf1e11cb0d902a2100dc20734508e2181fa1a009709329b0ac09005f1a31a22850000e20da2712b905f00008520c1d301d03734305f1b71ba,
0x1b51b50001dc1db1ab1ac2773373331b51b42782611052610000e327b1c80f127727700026907728d0ad2c428d0001db1dc1f721529a21623112a15d1620d028d2e90e120028d0001f70dd1db0ac09021e12810e2c42c40001f70dd1db09709329b0ac09025821e12810e2c42580001a31a22580001d301d20c03734a0b325833d33d00001d1d31dc1f71db0dd11733c33f33d06732d33d0001f71be1af33d33d0001f71a71a933f33f0000bb1f70800ba0e318a18b18432d12121921d17f0ac22a1572902c71170e411022211700001d20c0850371d30ad0ae2152ce1212b113c12e2ae2ad1b61210001d301d20c21921d0b117f0ac29a31c24315717e2ea17f00009729b2190b131c15732d2ea1b61732e632d0000e32562580971a31a22580000bb1d301d18a18b0671840000da27b0dd1dc0800371f70e220c0bb1db1d301d0ba02a2100dc2071a034a3450b30051cb0bf1e904f0e80c60bd1df05f2dc27c26234b1b834718418a2692dc00003701d0ba1d30e30800bb27b1dc09729b2dc,
0x3130000bb27b1d320c0e30f02882661051050000e21db1f70800da01d2850370dd0bb27b1d320c0e30d92892100dc20704b27f1e90c60b40f028826610504b0000da2850850800ba1db1f70e201d0dd0371dc0bb27b1d320c0e30050260d92100dc20704b3141e904f0e80e50c60b41dd1df1672e930d0d017e1732520f02882661050050002582772770002772572770002850801dc1f71db0dd0e325733c00508e06f2570001d301d20c0370800b334a08e2772770000dd1dc1f71db27b2770e80bf1fa1e12770000bb0dd0e320c27b26928d1c31b51ec1e10bd0bf1e61ea1c80c61512870f12771962770001db1f71d30e20da01d20c0dd0370801dc2100dc0d320719431c2eb0e51511521510000370e30e21db1f72851dc0800d900528120719627e2600f71960001dc1f71db0ba2850aa0e720428500020433d2040000e327b20c01d1d31dc0800ba0dd0bb0372dc0d90051cb0bf1e904f0e80c60bd2831df33d08e2180b30b22582612691c31b51c827728119833d0001dc1db337333,
0x2432e61641640000e320c0da1f71d30e201d0dd08025f2870771b52100d32e916115f1622882870000dd1db0bb0c63351e61e60000971a31a21a30001d31db0bb20c01d0e21f72771aa34b0d70d70000dd0bb0802850e31f71db08531c09709329b0d71a50ac09021615a15b2e330b0c61e90bf1cb06f18d2840650fe0912170d70000dd0ba27b1f70bb10b0b41dd1df0e810528630b18714a25230b00017e1732522860001d30850e320c0da0bb27b03701d1f708028828610c10a2870a525002a17e17c0ee3153100e52880000372850850bb27b0ba20c0e31f71d30e201d0dd0800da2570b334a08e00528404b1cb1920bf1e904f0e80c60bd1df10520728328826421019d10a1b50d315131c2e92301621610e515a0a52db15631c00027b2072651c31b52600f12070000bb1db1d30e20da0dd27b1dc1f72850370e308001d0f90f710827e20700f28128a2100ff27f0f11b526e3130b11672d10d10e53182ea1722070000801db1f70e201d20c0dd0371dc31c2e90e531330d0d017e0a5,
0x1e11fa0001f701d20c0bb1db1d30e20da10b34b19a28d2680fb0fb0000ba0da0851d30801db1f70e201d20c0dd0371dc0bb27b33910b0b41ca1dd1df1f31e90e81c90dc1fe0d902a3140e516730d2e90d016117e2860a50f010626610b0000851db1f70e32850800bb0dd09709329b2581a518d0ac2840650900fe21609115a2172580000dd0bb0ba0da01d08520c1d30370801db27b1e610b0b41ca1dd1df1f31e90e81c90dc1fe0d902a3140e51671642d92321512320000bb1db1f716428d2e91aa16400020c0ba0bb0371dc1db27b1f71d30e201d0dd0801a32570b31ab1ac34a08e1e610b0b41ca1dd1df1f31e90e80dc1fe18e0d93332321510d30771642e91ac00027b0bb0ba0dd08003720c01d1d30d71a32570b31ab1ac34a08e1e610b0b41dd1df1f31e90e81c81c800027b0e31db26109814416722d2d91c80f125d1c80000ba1441432e61440000bb1f71db1dc2872611aa1642ea2e91681672e31470e12610001f70bb0ba16115f16216430f14a1462432e614416400017e173,
0x13b0aa1dc1c81dc00013b0ba1db1f71dc0e71dc00013b1db1f70aa0aa0001db01d28509f13b13b0001c806f1c80001ac06f06f0002851b525725806f0dc06f0001d31fe1ff0dc0dc0000850bb1db1f71d30e20da01d20c0dd0370800e327b0ba1dc0b334a08e2581fa1e904f0e80c60b41ca1dd1df1c90dc1fe0d902a3140e516730d1c31b53373332d90f81b41aa10b14e32c1b50000bb1db1f727b22d1c30f82641aa0ef2e90d02861c300027b2321bb0fb2e90d022d2860ef22d0001db1f71dc0dd0bf1fa]

def Γ5 : ∀ v, v < 24 → (Tm 0x9083).testBit v = true → v < 5 ∨ (7 ≤ v ∧ (0x9083 : Nat).testBit (v - 7) = true) := by decide
def Γ6 : ∀ v, v < 24 → (Rm 0x9083).testBit v = true → 5 ≤ v ∧ ¬ (7 ≤ v ∧ (0x9083 : Nat).testBit (v - 7) = true) := by decide
def υ6 : α4 0x9083 ε1 γ2 γ3 ε2 = true := by decide +kernel
def υ7 : τ 12 12 4095 255 1379 54 (Θ ν9 ε1 γ2 γ3 ε2) (Φ ε1 γ2 γ3 ε2) κ8 = true := by
  decide +kernel


/-- The labelled Paley-17 gluing with four neighbours of the pivot inside `L`, side B of the split. -/
theorem Γ7 : ∀ G : SimpleGraph (Fin 24), G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
    (∀ v : Fin 24, G.Adj 0 v ↔ 1 ≤ v.val ∧ v.val ≤ 6) →
    (∀ i j : Fin 17, i < j →
      (G.Adj (Fin.natAdd 7 i) (Fin.natAdd 7 j) ↔
        (0xd18bd18ba3168c74634668da3d1d1a6b77 : Nat).testBit (j.val*(j.val-1)/2+i.val) = true)) →
    ∀ M : Finset (Fin 24), (∀ v ∈ M, 7 ≤ v.val) → M.card = 5 →
    (∀ S : Finset (Fin 24), (∀ v ∈ S, v.val < 5 ∨ v ∈ M) → ¬ G.IsNClique 3 S) →
    (∀ S : Finset (Fin 24), (∀ v ∈ S, 5 ≤ v.val ∧ v ∉ M) → ¬ Gᶜ.IsNClique 4 S) →
    ¬ (∃ x ∈ M, ∃ y ∈ M, ∃ z ∈ M, ∃ w ∈ M, y ≠ z ∧ y ≠ w ∧ z ≠ w ∧ G.Adj x y ∧ G.Adj x z ∧ G.Adj x w) →
    (∃ x ∈ M, ∀ y ∈ M, ¬ G.Adj x y) →
    False := by
  intro G hK hI h0 hblk M hM hc tri ind hs1 hs2
  have H : Hyp G M := ⟨hK, hI, h0, Θ9 G hblk, hM, hc, tri, ind⟩
  obtain ⟨j, hj, G1, M1, H1, hrep1⟩ := τ4 H ⟨hs1, hs2⟩
  obtain ⟨G2, M2, H2, hm2, s1, s2, s3, s4⟩ := τ6 H1
  have hrep : ∀ v : Fin 24, v ∈ M2 ↔ 7 ≤ v.val ∧ (ξ7.getD j 0).testBit (v.val - 7) = true :=
    fun v => (hm2 v).trans (hrep1 v)
  interval_cases j
  · exact ε5 0x493 Θ7 Θ8 H2 hrep ⟨s1, s2, s3, s4⟩ _ _ _ _ ψ4 ψ5
  · exact ε5 0x1093 ψ7 ψ8 H2 hrep ⟨s1, s2, s3, s4⟩ _ _ _ _ τ8 τ9
  · exact ε5 0x2489 ψ9 Γ0 H2 hrep ⟨s1, s2, s3, s4⟩ _ _ _ _ υ0 υ1
  · exact ε5 0x4093 Γ1 Γ2 H2 hrep ⟨s1, s2, s3, s4⟩ _ _ _ _ υ2 υ3
  · exact ε5 0x5029 Γ3 Γ4 H2 hrep ⟨s1, s2, s3, s4⟩ _ _ _ _ υ4 υ5
  · exact ε5 0x9083 Γ5 Γ6 H2 hrep ⟨s1, s2, s3, s4⟩ _ _ _ _ υ6 υ7

end P17Glue

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2 := P17Glue.Γ7
