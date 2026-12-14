import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1
-- Paley-17 gluing with four pivot neighbours inside L, degree-free, side C of the split on M:
-- generator k4/genK4.py by fleet worker r45-a2 (Pampasgras), adapted from r45-b4 genK3.py and r45-b2 genHG.py;
-- base proof shared/slice-r0-hg/HG.lean by fleet worker r45-a4, checker and clause families by r45-a1.
import Mathlib

-- Resolution checker: Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H3.R1.H4.R1.H2.R1.H1.R1.H1.lean (via LTS Wiki)
-- Clause families, unit clauses and the checker wrapper: adapted by r45-a1 (Pampasgras fleet); the gluing part by r45-a4.
namespace OMA.R45
def γ2 (v : Nat) : Nat := Nat.shiftLeft 1 v
def Ξ5 (a : Nat → Bool) (p n : Nat) : Prop :=
  ∃ v, (p.testBit v = true ∧ a v = true) ∨ (n.testBit v = true ∧ a v = false)
def γ (a : Nat → Bool) (c : Nat × Nat) : Prop :=
  (c.1 &&& c.2 = 0) ∧ Ξ5 a c.1 c.2
private lemma γ7 (v w : Nat) : (γ2 v).testBit w = decide (v = w) := by
  change (1 <<< v).testBit w = decide (v = w)
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
private lemma ο9 (x y w : Nat) :
    (Nat.lor x y).testBit w = (x.testBit w || y.testBit w) :=
  Nat.testBit_or x y w
private lemma γ3 (x y : Nat) : x &&& y = y &&& x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_and, Bool.and_comm]
private lemma ε1 (x y : Nat) : x ||| y = y ||| x := by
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
theorem ξ3 {a : Nat → Bool} {c1 c2 c3 : Nat × Nat}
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
        have hcomm : p2 &&& n1 = n1 &&& p2 := γ3 _ _
        have hsym := η3 h2 h1
          (by rw [γ3]; exact Nat.eq_of_beq_eq_true he2)
          (by rw [hcomm]; exact Nat.ne_of_beq_eq_false he1)
          (by rw [hcomm]; exact Nat.eq_of_beq_eq_true he3)
        rw [ε1 p2 p1, ε1 n2 n1, hcomm] at hsym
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
def ε4 {α : Type} (m : Nat) (cs : List α) : List α :=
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
private lemma κ8 {α : Type} {m : Nat} {cs : List α} {x : α}
    (hx : x ∈ ε4 m cs) : x ∈ cs := by
  rcases α0 cs [] m x hx with h | h
  · exact h
  · cases h
def γ8 {α : Type} : BTree α → Nat → List α → BTree α
  | t, _, [] => t
  | t, idx, c :: cs => γ8 (t.set idx c) (idx + 1) cs
private lemma γ4 {α : Type} {P : α → Prop} :
    ∀ (cs : List α) (t : BTree α) (idx : Nat),
      t.All P → (∀ c ∈ cs, P c) → (γ8 t idx cs).All P
  | [], _t, _, ht, _ => ht
  | c :: cs, t, idx, ht, hcs =>
    γ4 cs (t.set idx c) (idx + 1)
      (t.set_all ht idx c (hcs c List.mem_cons_self))
      (fun x hx => hcs x (List.mem_cons_of_mem c hx))
def β1 (depth : Nat) (cs : List (Nat × Nat)) : Option (BTree (Nat × Nat)) :=
  match cs with
  | [] => none
  | c0 :: _ => some (γ8 (BTree.mkD c0 depth) 0 cs)
private lemma ξ8 {P : (Nat × Nat) → Prop} {depth : Nat} {cs : List (Nat × Nat)}
    {t : BTree (Nat × Nat)} (hcs : ∀ c ∈ cs, P c) (hload : β1 depth cs = some t) :
    t.All P := by
  cases cs with
  | nil => simp [β1] at hload
  | cons c0 rest =>
    simp only [β1, Option.some.injEq] at hload
    subst hload
    exact γ4 (c0 :: rest) (BTree.mkD c0 depth) 0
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
private lemma ε2 {a : Nat → Bool} {bits mask perChunkM1 : Nat}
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
          have hacc' : γ a acc' := ξ3 hacc (t.get_all ht sl) hres
          exact ε2 ht f st1 acc' res st' hacc' h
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
              have hcl : γ a (p, n) := ε2 ht cf st2 (t.get h0) (p, n) st3 (t.get_all ht h0) h3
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
  match β1 depth (ε4 fMask F) with
  | none => false
  | some t => β2 tokBits tokMask perChunkM1 t (.mk 0 0 chunks) steps chainFuel

end OMA.R45

namespace OMA.R45

theorem κ9 {depth tokBits tokMask perChunkM1 steps chainFuel fMask : Nat}
    {F : List (Nat × Nat)} {chunks : List Nat}
    (h : τ depth tokBits tokMask perChunkM1 steps chainFuel fMask F chunks = true)
    (a : Nat → Bool) (hF : ∀ cl ∈ F, γ a cl) : False := by
  unfold τ at h
  cases hload : β1 depth (ε4 fMask F) with
  | none => rw [hload] at h; cases h
  | some t =>
    rw [hload] at h
    exact Ξ steps t _ chainFuel
      (ξ8 (fun cl hcl => hF cl (κ8 hcl)) hload) h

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
  | y :: ys => Nat.lor (γ2 (η x y)) (α1 x ys)

/-- Bits of all pairs of an increasing list. -/
def Δ : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.lor (α1 x xs) (Δ xs)

theorem η2 (x : Nat) (ys : List Nat) (w : Nat) :
    (α1 x ys).testBit w = true ↔ ∃ y ∈ ys, η x y = w := by
  induction ys with
  | nil => simp [α1]
  | cons y ys ih => simp [α1, Nat.testBit_or, γ7, ih]


theorem γ5 : ∀ (L : List Nat), L.Pairwise (· < ·) →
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
      · simp [γ5 zs hpw.2 x hx' y hy' hxy]

theorem θ1 {i j j' : Nat} (hij : i < j) (hjj : j < j') (i' : Nat) : η i j < η i' j' := by
  unfold η
  have h1 : j * (j - 1) / 2 + j ≤ j' * (j' - 1) / 2 := by
    have hm := P17Glue.ρ0 (show j + 1 ≤ j' by omega)
    have hs := P17Glue.θ0 j
    unfold P17Glue.θ8 at hm hs
    simp only [Nat.add_sub_cancel] at hm hs
    omega
  omega

theorem Γ6 {i j i' j' : Nat} (hij : i < j) (hij' : i' < j') (h : η i j = η i' j') : i = i' ∧ j = j' := by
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
    obtain ⟨e1, e2⟩ := Γ6 (Fin.lt_def.mp hlt) (Fin.lt_def.mp hij) he
    have : i' = i := Fin.ext e1
    have : j' = j := Fin.ext e2
    subst_vars
    exact hadj
  · intro h; exact ⟨i, j, hij, rfl, h⟩

end P17Glue

namespace P17Glue

open Finset SimpleGraph OMA.R45

def η5 : Nat := 0xd18bd18ba3168c74634668da3d1d1a6b77

def ε5 : List (Nat × Nat) :=
  (List.range 17).flatMap (fun j => (List.range j).map (fun i =>
    if η5.testBit (η i j) then (γ2 (η (7 + i) (7 + j)), 0) else (0, γ2 (η (7 + i) (7 + j)))))

/-- Units for the pivot `0`: adjacent to `1..6`, non-adjacent to the Paley block `7..23`. -/
def ν0 : List (Nat × Nat) :=
  (List.range 6).map (fun k => (γ2 (η 0 (1 + k)), 0)) ++
    (List.range 17).map (fun k => (0, γ2 (η 0 (7 + k))))

/-- `L = {0,1,2,3,4} ∪ M` and `R = {5,6} ∪ (block \ M)` as vertex masks (`m` = mask of `M` in the block). -/
def Tm (m : Nat) : Nat := 31 ||| (m <<< 7)
def Rm (m : Nat) : Nat := 96 ||| ((m ^^^ (2 ^ 17 - 1)) <<< 7)

/-- Lex clause for the pair `(u, w)`, depth `t`, agreement pattern `n` on the block columns `7..6+t`. -/
def υ7 (u w n : Nat) : Nat → Nat
  | 0 => 0
  | s + 1 => if n.testBit s then υ7 u w n s else υ7 u w n s ||| γ2 (η u (7 + s)) ||| γ2 (η w (7 + s))
def υ8 (u w n : Nat) : Nat → Nat
  | 0 => 0
  | s + 1 => if n.testBit s then υ8 u w n s ||| γ2 (η u (7 + s)) ||| γ2 (η w (7 + s)) else υ8 u w n s
def Γ (u w t n : Nat) : Nat × Nat :=
  (υ7 u w n t ||| γ2 (η u (7 + t)), υ8 u w n t ||| γ2 (η w (7 + t)))

/-- Rows of `1, 2, 3, 4` and of `5, 6` in lexicographic order on the block columns `7..14`. -/
def ρ6 : List (Nat × Nat) :=
  [(1, 2), (2, 3), (3, 4), (5, 6)].flatMap (fun p =>
    (List.range 8).flatMap (fun t => (List.range (2 ^ t)).map (fun n => Γ p.1 p.2 t n)))

theorem ξ9 (G : SimpleGraph (Fin 24)) {i j : Fin 24} (hij : i < j) (h : G.Adj i j) :
    γ (Ω G) (γ2 (η i.val j.val), 0) :=
  ⟨by simp, ⟨η i.val j.val, Or.inl ⟨by rw [γ7]; simp, (θ9 G hij).mpr h⟩⟩⟩

theorem ο0 (G : SimpleGraph (Fin 24)) {i j : Fin 24} (hij : i < j) (h : ¬ G.Adj i j) :
    γ (Ω G) (0, γ2 (η i.val j.val)) := by
  refine ⟨by simp, ⟨η i.val j.val, Or.inr ⟨by rw [γ7]; simp, ?_⟩⟩⟩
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
    ∀ cl ∈ ε5, γ (Ω G) cl := by
  intro cl hcl
  unfold ε5 at hcl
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
def ν9 (allowed k : Nat) (V : Nat) : Bool :=
  ((α2 V).length == k) && (α2 V).all (fun x => allowed.testBit x)

theorem κ0 (G : SimpleGraph (Fin 24)) (allowed k : Nat) (c : Bool)
    (hP : ∀ S : Finset (Fin 24), S.card = k → (∀ v ∈ S, allowed.testBit v.val = true) →
      (∀ x ∈ S, ∀ y ∈ S, x < y → (G.Adj x y ↔ c = true)) → False)
    (V : Nat) (hV : ν9 allowed k V = true) : γ (Ω G) (ο1 c V) := by
  simp only [ν9, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hV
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
    γ5 (α2 V) hpw x.val ((hSmem x).mp hx) y.val ((hSmem y).mp hy) (Fin.lt_def.mp hxy)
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

theorem ξ0 {G : SimpleGraph (Fin 24)} {k allowed : Nat}
    (hno : ∀ S : Finset (Fin 24), (∀ v ∈ S, allowed.testBit v.val = true) → ¬ G.IsNClique k S)
    (V : Nat) (hV : ν9 allowed k V = true) : γ (Ω G) (ο1 true V) := by
  apply κ0 G allowed k true _ V hV
  intro S hcard hall hpairs
  exact hno S hall ⟨α9 (fun x hx y hy hxy => (hpairs x hx y hy hxy).mpr rfl), hcard⟩

theorem κ1 {G : SimpleGraph (Fin 24)} {k allowed : Nat}
    (hno : ∀ S : Finset (Fin 24), (∀ v ∈ S, allowed.testBit v.val = true) → ¬ Gᶜ.IsNClique k S)
    (V : Nat) (hV : ν9 allowed k V = true) : γ (Ω G) (ο1 false V) := by
  apply κ0 G allowed k false _ V hV
  intro S hcard hall hpairs
  refine hno S hall ⟨α9 (fun x hx y hy hxy => ?_), hcard⟩
  rw [SimpleGraph.compl_adj]
  refine ⟨ne_of_lt hxy, fun h => ?_⟩
  have := (hpairs x hx y hy hxy).mp h
  cases this

/-! Symmetry clauses. -/

/-- Row `u` is lexicographically at least row `w` on the block columns `7..14`. -/
def ξ (G : SimpleGraph (Fin 24)) (u w : Fin 24) : Prop :=
  ∀ t : Nat, (ht : t < 8) →
    (∀ s : Nat, (hs : s < t) → (G.Adj u ⟨7 + s, by omega⟩ ↔ G.Adj w ⟨7 + s, by omega⟩)) →
    G.Adj w ⟨7 + t, by omega⟩ → G.Adj u ⟨7 + t, by omega⟩

def ο2 : List (Nat × Nat) := [(1, 2), (2, 3), (3, 4), (5, 6)]

/-- Bit facts about one lex clause, checked by evaluation. -/
def ν1 (u w t n : Nat) : Bool :=
  ((Γ u w t n).1 &&& (Γ u w t n).2 == 0) && (Γ u w t n).1.testBit (η u (7 + t)) &&
    (Γ u w t n).2.testBit (η w (7 + t)) &&
    (List.range t).all (fun s =>
      if n.testBit s then (Γ u w t n).2.testBit (η u (7 + s)) && (Γ u w t n).2.testBit (η w (7 + s))
      else (Γ u w t n).1.testBit (η u (7 + s)) && (Γ u w t n).1.testBit (η w (7 + s)))

def ο3 : Bool :=
  ο2.all (fun p => (List.range 8).all (fun t => (List.range (2 ^ t)).all (fun n => ν1 p.1 p.2 t n)))

def ρ2 : ο3 = true := by decide +kernel

theorem η8 (G : SimpleGraph (Fin 24)) (u : Nat) (hu : u < 7) (s : Nat) (hs : s < 17) :
    Ω G (η u (7 + s)) = true ↔ G.Adj ⟨u, by omega⟩ ⟨7 + s, by omega⟩ :=
  θ9 G (i := ⟨u, by omega⟩) (j := ⟨7 + s, by omega⟩) (by rw [Fin.lt_def]; simp; omega)

theorem α7 (G : SimpleGraph (Fin 24)) (u w : Nat) (hu : u < 7) (hw : w < 7)
    (hlex : ξ G ⟨u, by omega⟩ ⟨w, by omega⟩) (t n : Nat) (ht : t < 8)
    (hfacts : ν1 u w t n = true) :
    γ (Ω G) (Γ u w t n) := by
  simp only [ν1, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hfacts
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
    (hs : ξ G 1 2 ∧ ξ G 2 3 ∧ ξ G 3 4 ∧ ξ G 5 6) :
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
  ε5 ++ ν0 ++ ρ6 ++ d3.map (ο1 true) ++ d4r.map (ο1 false) ++
    d4k.map (ο1 true) ++ d5.map (ο1 false)

def Θ (fm : Nat) (d3 d4r d4k d5 : List Nat) : Nat :=
  fm ||| ((2 ^ (d3.length + d4r.length + d4k.length + d5.length) - 1) <<< 1179)

def α4 (m : Nat) (d3 d4r d4k d5 : List Nat) : Bool :=
  d3.all (ν9 (Tm m) 3) && d4r.all (ν9 (Rm m) 4) && d4k.all (ν9 (2 ^ 24 - 1) 4) &&
    d5.all (ν9 (2 ^ 24 - 1) 5)

theorem ξ4 (G : SimpleGraph (Fin 24))
    (h0 : ∀ v : Fin 24, G.Adj 0 v ↔ 1 ≤ v.val ∧ v.val ≤ 6) :
    ∀ cl ∈ ν0, γ (Ω G) cl := by
  intro cl hcl
  unfold ν0 at hcl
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
    (hs : ξ G 1 2 ∧ ξ G 2 3 ∧ ξ G 3 4 ∧ ξ G 5 6)
    (hd : α4 m d3 d4r d4k d5 = true) {steps fuel fm : Nat} {chunks : List Nat}
    (cert : τ 12 12 4095 255 steps fuel (Θ fm d3 d4r d4k d5) (Φ d3 d4r d4k d5) chunks
      = true) : False := by
  simp only [α4, Bool.and_eq_true, List.all_eq_true] at hd
  obtain ⟨⟨⟨h3, h4r⟩, h4k⟩, h5⟩ := hd
  apply κ9 cert (Ω G)
  intro cl hcl
  simp only [Φ, List.mem_append, List.mem_map] at hcl
  rcases hcl with ((((((hc | hc) | hc) | ⟨V, hV, rfl⟩) | ⟨V, hV, rfl⟩) | ⟨V, hV, rfl⟩) | ⟨V, hV, rfl⟩)
  · exact θ4 G hblock cl hc
  · exact ξ4 G h0 cl hc
  · exact ρ3 G hs cl hc
  · exact ξ0 htri V (h3 V hV)
  · exact κ1 hind V (h4r V hV)
  · exact ξ0 (fun S _ => hK S) V (h4k V hV)
  · exact κ1 (fun S _ => hI S) V (h5 V hV)

end P17Glue

namespace P17Glue

open Finset SimpleGraph OMA.R45

/-! Relabelling (r45-a4). -/

/-- Paley adjacency of block positions, symmetric. -/
def ν (x y : Nat) : Bool :=
  if x < y then η5.testBit (η x y) else if y < x then η5.testBit (η y x) else false

theorem ξ1 {G H : SimpleGraph (Fin 24)} (e : G ↪g H) {S : Finset (Fin 24)} {k : Nat}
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
  hb : ∀ v w : Fin 24, 7 ≤ v.val → 7 ≤ w.val → (G.Adj v w ↔ ν (v.val - 7) (w.val - 7) = true)
  hM : ∀ v ∈ M, 7 ≤ v.val
  hc : M.card = 5
  tri : ∀ S : Finset (Fin 24), (∀ v ∈ S, v.val < 5 ∨ v ∈ M) → ¬ G.IsNClique 3 S
  ind : ∀ S : Finset (Fin 24), (∀ v ∈ S, 5 ≤ v.val ∧ v ∉ M) → ¬ Gᶜ.IsNClique 4 S

theorem Θ9 (G : SimpleGraph (Fin 24))
    (h : ∀ i j : Fin 17, i < j → (G.Adj (Fin.natAdd 7 i) (Fin.natAdd 7 j) ↔
      η5.testBit (j.val * (j.val - 1) / 2 + i.val) = true)) :
    ∀ v w : Fin 24, 7 ≤ v.val → 7 ≤ w.val → (G.Adj v w ↔ ν (v.val - 7) (w.val - 7) = true) := by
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
    simp [ν, hlt, show v.val - 7 < w.val - 7 by omega]
  · have : v = w := Fin.ext heq
    subst this
    simp [ν]
  · rw [G.adj_comm, κ w v hw hgt]
    simp [ν, show ¬ v.val - 7 < w.val - 7 by omega, show w.val - 7 < v.val - 7 by omega]

theorem τ6 {G : SimpleGraph (Fin 24)}
    (hb : ∀ v w : Fin 24, 7 ≤ v.val → 7 ≤ w.val → (G.Adj v w ↔ ν (v.val - 7) (w.val - 7) = true)) :
    ∀ i j : Fin 24, 7 ≤ i.val → i < j →
      (G.Adj i j ↔ η5.testBit ((j.val - 7) * (j.val - 7 - 1) / 2 + (i.val - 7)) = true) := by
  intro i j hi hij
  have hlt := Fin.lt_def.mp hij
  rw [hb i j hi (by omega)]
  simp [ν, show i.val - 7 < j.val - 7 by omega, η]


/-- Relabelling by a permutation that fixes `0` and respects the vertex classes and the block. -/
theorem ξ2 {G : SimpleGraph (Fin 24)} {M : Finset (Fin 24)} (H : Hyp G M)
    (π : Equiv.Perm (Fin 24)) (p0 : π 0 = 0)
    (p16 : ∀ v : Fin 24, (1 ≤ (π v).val ∧ (π v).val ≤ 6) ↔ (1 ≤ v.val ∧ v.val ≤ 6))
    (p5 : ∀ v : Fin 24, (π v).val < 5 ↔ v.val < 5)
    (p7 : ∀ v : Fin 24, 7 ≤ (π v).val ↔ 7 ≤ v.val)
    (ppal : ∀ v w : Fin 24, 7 ≤ v.val → 7 ≤ w.val →
      ν ((π v).val - 7) ((π w).val - 7) = ν (v.val - 7) (w.val - 7)) :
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
    apply H.tri (S.map iso.toEmbedding.toEmbedding) _ (ξ1 iso.toEmbedding hcl)
    intro x hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hx
    exact memL v (hS v hv)
  · intro S hS hcl
    apply H.ind (S.map iso.toEmbedding.toEmbedding) _
      (ξ1 (SimpleGraph.Embedding.complEquiv iso.toEmbedding) hcl)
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

theorem β0 (G : SimpleGraph (Fin 24)) (u w : Fin 24) (h : κ G w ≤ κ G u) : ξ G u w := by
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

theorem γ6 (G : SimpleGraph (Fin 24)) (π : Equiv.Perm (Fin 24)) (hπ : SwapOK π) (u : Fin 24) :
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


theorem ν2 {G : SimpleGraph (Fin 24)} {M : Finset (Fin 24)} (H : Hyp G M)
    (π : Equiv.Perm (Fin 24)) (hπ : SwapOK π) :
    Hyp (G.comap π) (M.map π.symm.toEmbedding) ∧
      (∀ v, v ∈ M.map π.symm.toEmbedding ↔ v ∈ M) := by
  refine ⟨ξ2 H π hπ.p0 hπ.p16 hπ.p5 hπ.p7 ?_, ?_⟩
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
noncomputable def ε6 (G : SimpleGraph (Fin 24)) (a b : Fin 24) : Equiv.Perm (Fin 24) :=
  if κ G a < κ G b then Equiv.swap a b else Equiv.refl _

theorem θ5 (G : SimpleGraph (Fin 24)) (a b : Fin 24) (h : SwapOK (Equiv.swap a b)) :
    SwapOK (ε6 G a b) := by
  unfold ε6
  split_ifs
  · exact h
  · exact ⟨rfl, fun v => Iff.rfl, fun v => Iff.rfl, fun v _ => rfl, fun v => Iff.rfl⟩

theorem ρ8 (G : SimpleGraph (Fin 24)) (a b : Fin 24) (hab : a ≠ b) (h : SwapOK (Equiv.swap a b)) :
    κ (G.comap (ε6 G a b)) a = max (κ G a) (κ G b) ∧
    κ (G.comap (ε6 G a b)) b = min (κ G a) (κ G b) ∧
    ∀ c : Fin 24, c ≠ a → c ≠ b → κ (G.comap (ε6 G a b)) c = κ G c := by
  rw [γ6 G _ (θ5 G a b h), γ6 G _ (θ5 G a b h)]
  unfold ε6
  split_ifs with hlt
  · refine ⟨by rw [Equiv.swap_apply_left]; omega, by rw [Equiv.swap_apply_right]; omega, ?_⟩
    intro c hca hcb
    rw [γ6 G _ h, Equiv.swap_apply_of_ne_of_ne hca hcb]
  · refine ⟨by simp only [Equiv.refl_apply]; omega, by simp only [Equiv.refl_apply]; omega, ?_⟩
    intro c _ _
    rw [γ6 G _ ⟨rfl, fun v => Iff.rfl, fun v => Iff.rfl, fun v _ => rfl, fun v => Iff.rfl⟩]
    rfl

theorem θ6 : SwapOK (Equiv.swap (1 : Fin 24) 2) := ⟨by decide, by decide, by decide, by decide, by decide⟩
theorem ο4 : SwapOK (Equiv.swap (2 : Fin 24) 3) := ⟨by decide, by decide, by decide, by decide, by decide⟩
theorem υ9 : SwapOK (Equiv.swap (3 : Fin 24) 4) := ⟨by decide, by decide, by decide, by decide, by decide⟩
theorem ψ0 : SwapOK (Equiv.swap (5 : Fin 24) 6) := ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- One comparator: a relabelled graph with the same block set and keys `max`/`min` at `a`/`b`. -/
theorem υ {G : SimpleGraph (Fin 24)} {M : Finset (Fin 24)} (H : Hyp G M) (a b : Fin 24)
    (hab : a ≠ b) (h : SwapOK (Equiv.swap a b)) :
    ∃ G' M', Hyp G' M' ∧ (∀ v, v ∈ M' ↔ v ∈ M) ∧
      κ G' a = max (κ G a) (κ G b) ∧ κ G' b = min (κ G a) (κ G b) ∧
      ∀ c : Fin 24, c ≠ a → c ≠ b → κ G' c = κ G c := by
  obtain ⟨H', hM'⟩ := ν2 H (ε6 G a b) (θ5 G a b h)
  exact ⟨_, _, H', hM', ρ8 G a b hab h⟩


theorem τ7 {G : SimpleGraph (Fin 24)} {M : Finset (Fin 24)} (H : Hyp G M) :
    ∃ G' M', Hyp G' M' ∧ (∀ v, v ∈ M' ↔ v ∈ M) ∧
      ξ G' 1 2 ∧ ξ G' 2 3 ∧ ξ G' 3 4 ∧ ξ G' 5 6 := by
  obtain ⟨G1, M1, H1, m1, a1, b1, c1⟩ := υ H 1 2 (by decide) θ6
  obtain ⟨G2, M2, H2, m2, a2, b2, c2⟩ := υ H1 2 3 (by decide) ο4
  obtain ⟨G3, M3, H3, m3, a3, b3, c3⟩ := υ H2 3 4 (by decide) υ9
  obtain ⟨G4, M4, H4, m4, a4, b4, c4⟩ := υ H3 1 2 (by decide) θ6
  obtain ⟨G5, M5, H5, m5, a5, b5, c5⟩ := υ H4 2 3 (by decide) ο4
  obtain ⟨G6, M6, H6, m6, a6, b6, c6⟩ := υ H5 1 2 (by decide) θ6
  obtain ⟨G7, M7, H7, m7, a7, b7, c7⟩ := υ H6 5 6 (by decide) ψ0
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

/-- The orbit representatives of this part (triangle-free 5-subsets of the block, side C). -/
def ξ7 : List Nat := [0x163,0xc13,0x1123,0x20c9,0x8c03,0x9403]

/-- Orbit table in 3 chunks by `mask % 3`; `(mask, k, j)`: the mask is the image of representative `j` under `x ↦ aff k x`. -/
def Ξ0 : List (Nat × Nat × Nat) := [(71685,11,0),(10251,18,0),(20502,19,0),(41004,20,0),(82008,21,0),(50433,32,0),(100866,33,0),(25857,44,0),(51714,45,0),(103428,46,0),(20499,48,0),(40998,49,0),(81996,50,0),(24897,51,0),(49794,52,0),(99588,53,0),(5139,55,0),(10278,56,0),(20556,57,0),(41112,58,0),(82224,59,0),(6405,76,0),(12810,77,0),(25620,78,0),(51240,79,0),(102480,80,0),(16707,82,0),(33414,83,0),(66828,84,0),(25605,85,0),(51210,86,0),(102420,87,0),(16467,89,0),(32934,90,0),(65868,91,0),(32931,102,0),(65862,103,0),(13317,114,0),(26634,115,0),(53268,116,0),(106536,117,0),(81969,124,0),(66753,6,1),(81957,31,1),(2211,35,1),(4422,36,1),(8844,37,1),(17688,38,1),(35376,39,1),(70752,40,1),(12357,47,1),(24714,48,1),(49428,49,1),(98856,50,1),(17445,53,1),(34890,54,1),(69780,55,1),(21009,80,1),(42018,81,1),(84036,82,1),(10371,85,1),(20742,86,1),(41484,87,1),(82968,88,1),(3153,95,1),(6306,96,1),(12612,97,1),(25224,98,1),(50448,99,1),(100896,100,1),(83973,104,1),(67137,129,1),(17937,9,2),(35874,10,2),(71748,11,2),(66693,17,2),(65637,36,2),(37905,55,2),(75810,56,2),(33321,60,2),(66642,61,2),(37953,74,2),(75906,75,2),(34857,79,2),(69714,80,2),(84993,99,2),(82497,118,2),(17457,124,2),(34914,125,2),(69828,126,2),(74817,10,3),(17433,14,3),(34866,15,3),(69732,16,3),(21057,17,3),(42114,18,3),(84228,19,3),(69729,39,3),(68673,50,3),(20997,63,3),(41994,64,3),(83988,65,3),(20517,70,3),(41034,71,3),(82068,72,3),(66657,85,3),(68625,96,3),(16677,116,3),(33354,117,3),(66708,118,3),(19473,119,3),(38946,120,3),(77892,121,3),(66633,125,3),(65745,6,4),(83457,16,4),(53505,29,4),(107010,30,4),(34827,32,4),(69654,33,4),(1617,34,4),(3234,35,4),(6468,36,4),(12936,37,4),(25872,38,4),(51744,39,4),(103488,40,4),(20739,42,4),(41478,43,4),(82956,44,4),(5649,60,4),(11298,61,4),(22596,62,4),(45192,63,4),(90384,64,4),(4365,71,4),(8730,72,4),(17460,73,4),(34920,74,4),(69840,75,4),(24645,91,4),(49290,92,4),(98580,93,4),(1107,95,4),(2214,96,4),(4428,97,4),(8856,98,4),(17712,99,4),(35424,100,4),(70848,101,4),(53265,102,4),(106530,103,4),(32907,105,4),(65814,106,4),(65733,119,4),(71169,129,4),(20493,2,5),(40986,3,5),(81972,4,5),(13377,27,5),(26754,28,5),(53508,29,5),(107016,30,5),(34851,32,5),(69702,33,5),(16977,34,5),(33954,35,5),(67908,36,5),(20769,42,5),(41538,43,5),(83076,44,5),(16965,91,5),(33930,92,5),(67860,93,5),(17697,99,5),(35394,100,5),(70788,101,5),(50193,102,5),(100386,103,5),(8331,105,5),(16662,106,5),(33324,107,5),(66648,108,5),(22533,131,5),(45066,132,5),(90132,133,5)]
def Ξ1 : List (Nat × Nat × Nat) := [(355,0,0),(1420,2,0),(5680,4,0),(22720,6,0),(90880,8,0),(50689,9,0),(24598,13,0),(98392,15,0),(65713,16,0),(65890,23,0),(709,24,0),(2836,26,0),(11344,28,0),(45376,30,0),(65842,35,0),(613,36,0),(2452,38,0),(9808,40,0),(39232,42,0),(66754,61,0),(2437,62,0),(9748,64,0),(38992,66,0),(5170,69,0),(20680,71,0),(82720,73,0),(34369,74,0),(1330,93,0),(5320,95,0),(21280,97,0),(85120,99,0),(39169,100,0),(1306,105,0),(5224,107,0),(20896,109,0),(83584,111,0),(36097,112,0),(72193,119,0),(13315,120,0),(53260,122,0),(65734,126,0),(397,127,0),(1588,129,0),(6352,131,0),(25408,133,0),(101632,135,0),(3091,0,1),(12364,2,1),(49456,4,1),(4870,8,1),(19480,10,1),(77920,12,1),(24769,13,1),(99076,15,1),(67081,16,1),(301,17,1),(1204,19,1),(4816,21,1),(19264,23,1),(77056,25,1),(23041,26,1),(92164,28,1),(53257,29,1),(65686,33,1),(20866,42,1),(83464,44,1),(35857,45,1),(37129,51,1),(16978,57,1),(67912,59,1),(4753,60,1),(19012,62,1),(76048,64,1),(21025,65,1),(84100,67,1),(16933,68,1),(67732,70,1),(4393,71,1),(17572,73,1),(70288,75,1),(9505,76,1),(38020,78,1),(74002,84,1),(69730,90,1),(8389,91,1),(33556,93,1),(53761,102,1),(73750,106,1),(16429,107,1),(65716,109,1),(361,110,1),(1444,112,1),(5776,114,1),(23104,116,1),(92416,118,1),(73921,119,1),(16771,120,1),(67084,122,1),(3097,123,1),(12388,125,1),(49552,127,1),(6406,131,1),(25624,133,1),(102496,135,1),(4387,0,2),(17548,2,2),(70192,4,2),(9313,5,2),(37252,7,2),(24850,13,2),(99400,15,2),(67729,16,2),(4630,19,2),(18520,21,2),(74080,23,2),(17089,24,2),(68356,26,2),(5641,27,2),(22564,29,2),(90256,31,2),(49441,32,2),(49177,34,2),(406,38,2),(1624,40,2),(6496,42,2),(25984,44,2),(103936,46,2),(76801,47,2),(22531,48,2),(90124,50,2),(10561,51,2),(42244,53,2),(41098,58,2),(4426,63,2),(17704,65,2),(70816,67,2),(2641,68,2),(10564,70,2),(42256,72,2),(41482,77,2),(16714,82,2),(66856,84,2),(24589,85,2),(98356,87,2),(65641,88,2),(211,89,2),(844,91,2),(3376,93,2),(13504,95,2),(54016,97,2),(77830,101,2),(67846,103,2),(4621,104,2),(18484,106,2),(73936,108,2),(16801,109,2),(67204,111,2),(3337,112,2),(13348,114,2),(53392,116,2),(70177,119,2),(9283,120,2),(37132,122,2),(17170,128,2),(68680,130,2),(6289,131,2),(25156,133,2),(100624,135,2),(16786,1,3),(67144,3,3),(3217,4,3),(12868,6,3),(51472,8,3),(37126,12,3),(74770,21,3),(18469,22,3),(73876,24,3),(16681,25,3),(66724,27,3),(2377,28,3),(9508,30,3),(38032,32,3),(12550,35,3),(50200,37,3),(16774,41,3),(67096,43,3),(3121,44,3),(12484,46,3),(49936,48,3),(16549,51,3),(66196,53,3),(1321,54,3),(5284,56,3),(21136,58,3),(84544,60,3),(38017,61,3),(73810,67,3),(37897,68,3),(66130,74,3),(1189,75,3),(4756,77,3),(19024,79,3),(76096,81,3),(21121,82,3),(84484,84,3),(4486,87,3),(17944,89,3),(71776,91,3),(12481,92,3),(49924,94,3),(12358,98,3),(49432,100,3),(4690,103,3),(18760,105,3),(75040,107,3),(19009,108,3),(76036,110,3),(21001,111,3),(84004,113,3),(36937,114,3),(49426,123,3),(4390,127,3),(17560,129,3),(70240,131,3),(9409,132,3),(37636,134,3),(71686,1,4),(12301,2,4),(49204,4,4),(838,8,4),(3352,10,4),(13408,12,4),(53632,14,4),(16474,18,4),(65896,20,4),(721,21,4),(2884,23,4),(11536,25,4),(46144,27,4),(69682,46,4),(8293,47,4),(33172,49,4),(4363,51,4),(17452,53,4),(69808,55,4),(8545,56,4),(34180,58,4),(99394,66,4),(67717,67,4),(82465,68,4),(33859,69,4),(17218,77,4),(68872,79,4),(6673,80,4),(26692,82,4),(106768,84,4),(21250,86,4),(85000,88,4),(38929,89,4),(1114,108,4),(4456,110,4),(17824,112,4),(71296,114,4),(11521,115,4),(46084,117,4),(790,121,4),(3160,123,4),(12640,125,4),(50560,127,4),(22534,131,4),(90136,133,4),(49201,134,4),(37891,0,5),(65746,6,5),(421,7,5),(1684,9,5),(6736,11,5),(26944,13,5),(107776,15,5),(84481,16,5),(16666,18,5),(66664,20,5),(2257,21,5),(9028,23,5),(36112,25,5),(9490,38,5),(37960,40,5),(70162,46,5),(9253,47,5),(37012,49,5),(6403,51,5),(25612,53,5),(102448,55,5),(73825,56,5),(16579,57,5),(66316,59,5),(1561,60,5),(6244,62,5),(24976,64,5),(99904,66,5),(68737,67,5),(66145,68,5),(1219,69,5),(4876,71,5),(19504,73,5),(78016,75,5),(24961,76,5),(99844,78,5),(68617,79,5),(6163,80,5),(24652,82,5),(98608,84,5),(21010,86,5),(84040,88,5),(37009,89,5),(9298,95,5),(37192,97,5),(4450,110,5),(17800,112,5),(71200,114,5),(11329,115,5),(45316,117,5),(65701,119,5),(331,120,5),(1324,122,5),(5296,124,5),(21184,126,5),(84736,128,5),(38401,129,5),(98386,135,5)]
def Ξ2 : List (Nat × Nat × Nat) := [(710,1,0),(2840,3,0),(11360,5,0),(45440,7,0),(101378,10,0),(12299,12,0),(49196,14,0),(70661,17,0),(32945,22,0),(1418,25,0),(5672,27,0),(22688,29,0),(90752,31,0),(32921,34,0),(1226,37,0),(4904,39,0),(19616,41,0),(78464,43,0),(75785,47,0),(68105,54,0),(33377,60,0),(4874,63,0),(19496,65,0),(77984,67,0),(2585,68,0),(10340,70,0),(41360,72,0),(68738,75,0),(73889,81,0),(73769,88,0),(665,92,0),(2660,94,0),(10640,96,0),(42560,98,0),(78338,101,0),(653,104,0),(2612,106,0),(10448,108,0),(41792,110,0),(72194,113,0),(82001,118,0),(26630,121,0),(106520,123,0),(32867,125,0),(794,128,0),(3176,130,0),(12704,132,0),(50816,134,0),(6182,1,1),(24728,3,1),(98912,5,1),(2435,7,1),(9740,9,1),(38960,11,1),(49538,14,1),(602,18,1),(2408,20,1),(9632,22,1),(38528,24,1),(46082,27,1),(106514,30,1),(32843,32,1),(66641,34,1),(10433,41,1),(41732,43,1),(71714,46,1),(74258,52,1),(8489,56,1),(33956,58,1),(9506,61,1),(38024,63,1),(42050,66,1),(33866,69,1),(8786,72,1),(35144,74,1),(19010,77,1),(76040,79,1),(37001,83,1),(34865,89,1),(16778,92,1),(67112,94,1),(70721,101,1),(107522,103,1),(36875,105,1),(32858,108,1),(722,111,1),(2888,113,1),(11552,115,1),(46208,117,1),(33542,121,1),(6194,124,1),(24776,126,1),(99104,128,1),(3203,130,1),(12812,132,1),(51248,134,1),(8774,1,2),(35096,3,2),(18626,6,2),(74504,8,2),(12425,12,2),(49700,14,2),(2315,18,2),(9260,20,2),(37040,22,2),(34178,25,2),(11282,28,2),(45128,30,2),(98882,33,2),(98354,35,2),(203,37,2),(812,39,2),(3248,41,2),(12992,43,2),(51968,45,2),(45062,49,2),(21122,52,2),(84488,54,2),(20549,57,2),(82196,59,2),(2213,62,2),(8852,64,2),(35408,66,2),(5282,69,2),(21128,71,2),(84512,73,2),(20741,76,2),(82964,78,2),(8357,81,2),(33428,83,2),(49178,86,2),(422,90,2),(1688,92,2),(6752,94,2),(27008,96,2),(108032,98,2),(38915,100,2),(33923,102,2),(9242,105,2),(36968,107,2),(33602,110,2),(6674,113,2),(26696,115,2),(106784,117,2),(18566,121,2),(74264,123,2),(8585,127,2),(34340,129,2),(12578,132,2),(50312,134,2),(8393,0,3),(33572,2,3),(6434,5,3),(25736,7,3),(102944,9,3),(18563,11,3),(74252,13,3),(37385,20,3),(36938,23,3),(33362,26,3),(4754,29,3),(19016,31,3),(76064,33,3),(6275,34,3),(25100,36,3),(100400,38,3),(8387,40,3),(33548,42,3),(6242,45,3),(24968,47,3),(99872,49,3),(33098,52,3),(2642,55,3),(10568,57,3),(42272,59,3),(76034,62,3),(36905,66,3),(75794,69,3),(33065,73,3),(2378,76,3),(9512,78,3),(38048,80,3),(42242,83,3),(2243,86,3),(8972,88,3),(35888,90,3),(24962,93,3),(99848,95,3),(6179,97,3),(24716,99,3),(98864,101,3),(2345,102,3),(9380,104,3),(37520,106,3),(38018,109,3),(42002,112,3),(73874,115,3),(24713,122,3),(98852,124,3),(2195,126,3),(8780,128,3),(35120,130,3),(18818,133,3),(75272,135,3),(35843,0,4),(24602,3,4),(98408,5,4),(419,7,4),(1676,9,4),(6704,11,4),(26816,13,4),(107264,15,4),(8237,17,4),(32948,19,4),(1442,22,4),(5768,24,4),(23072,26,4),(92288,28,4),(82949,31,4),(75905,41,4),(34841,45,4),(16586,48,4),(66344,50,4),(8726,52,4),(34904,54,4),(17090,57,4),(68360,59,4),(49697,65,4),(67718,70,4),(8609,76,4),(34436,78,4),(13346,81,4),(53384,83,4),(10625,85,4),(42500,87,4),(77858,90,4),(66089,94,4),(81989,104,4),(557,107,4),(2228,109,4),(8912,111,4),(35648,113,4),(23042,116,4),(92168,118,4),(395,120,4),(1580,122,4),(6320,124,4),(25280,126,4),(101120,128,4),(11267,130,4),(45068,132,4),(98402,135,4),(75782,1,5),(32873,5,5),(842,8,5),(3368,10,5),(13472,12,5),(53888,14,5),(8333,17,5),(33332,19,5),(4514,22,5),(18056,24,5),(72224,26,5),(82961,31,5),(4745,37,5),(18980,39,5),(75920,41,5),(35081,45,5),(18506,48,5),(74024,50,5),(12806,52,5),(51224,54,5),(33158,58,5),(3122,61,5),(12488,63,5),(49952,65,5),(2438,70,5),(9752,72,5),(39008,74,5),(49922,77,5),(12326,81,5),(49304,83,5),(10505,85,5),(42020,87,5),(74018,90,5),(4649,94,5),(18596,96,5),(74384,98,5),(69701,104,5),(2225,109,5),(8900,111,5),(35600,113,5),(22658,116,5),(90632,118,5),(662,121,5),(2648,123,5),(10592,125,5),(42368,127,5),(76802,130,5),(49193,134,5)]

def Γ7 (r : Nat) : List (Nat × Nat × Nat) :=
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
      (List.range 17).all (fun y => ν (θ2 k x) (θ2 k y) == ν x y)))

def θ3 : θ7 = true := by decide +kernel

theorem ρ9 (k : Nat) (hk : k < 136) (v : Nat) (hv : v < 24) :
    η1 k v < 24 ∧ ο5 k v < 24 ∧ ο5 k (η1 k v) = v ∧ η1 k (ο5 k v) = v := by
  have h := θ3
  simp only [θ7, List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := (h k hk).1 v hv
  exact ⟨h1, h2, h3, h4⟩

theorem Ξ4 (k : Nat) (hk : k < 136) (x : Nat) (hx : x < 17) :
    θ2 k x < 17 ∧ ∀ y, y < 17 → ν (θ2 k x) (θ2 k y) = ν x y := by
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
  apply ξ2 H (η9 k hk)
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
  match (Γ7 (m % 3)).find? (fun e => e.1 == m) with
  | some e => decide (e.2.1 < 136) && decide (e.2.2 < 6) &&
      (List.range 17).all (fun x => m.testBit (θ2 e.2.1 x) == (ξ7.getD e.2.2 0).testBit x)
  | none => false

def τ8 (a0 a1 a2 a3 a4 : Nat) : Nat := 2 ^ a0 + 2 ^ a1 + 2 ^ a2 + 2 ^ a3 + 2 ^ a4

/-- `x` closes a Paley triangle with two elements of `l`. -/
def η6 (l : List Nat) (x : Nat) : Bool := l.any (fun y => l.any (fun z => ν y z && ν y x && ν z x))

theorem ο7 {l : List Nat} {x : Nat} (h : η6 l x = true) :
    ∃ y ∈ l, ∃ z ∈ l, ν y z = true ∧ ν y x = true ∧ ν z x = true := by
  obtain ⟨y, hy, h1⟩ := List.any_eq_true.mp h
  obtain ⟨z, hz, h2⟩ := List.any_eq_true.mp h1
  simp only [Bool.and_eq_true] at h2
  exact ⟨y, hy, z, hz, h2.1.1, h2.1.2, h2.2⟩

/-! The split (r45-a2): two properties of `M`, read off the block positions of its elements. -/

/-- Some element of `l` has three neighbours in `l` (counted with multiplicity; `l` has no repeats). -/
def ψ6 (l : List Nat) : Bool := l.any (fun x => decide (3 ≤ (l.filter (ν x)).length))

/-- Some element of `l` has no neighbour in `l`. -/
def τ0 (l : List Nat) : Bool := l.any (fun x => l.all (fun y => !(ν x y)))

theorem τ1 {G : SimpleGraph (Fin 24)} {M : Finset (Fin 24)} (H : Hyp G M) (l : List Nat)
    (hbits : ∀ x ∈ l, (θ M).testBit x = true) (hnd : l.Nodup) (h : ψ6 l = true) :
    (∃ x ∈ M, ∃ y ∈ M, ∃ z ∈ M, ∃ w ∈ M, y ≠ z ∧ y ≠ w ∧ z ≠ w ∧ G.Adj x y ∧ G.Adj x z ∧ G.Adj x w) := by
  obtain ⟨x, hx, h1⟩ := List.any_eq_true.mp h
  have h3 : 3 ≤ (l.filter (ν x)).length := of_decide_eq_true h1
  have hcard : 2 < (l.filter (ν x)).toFinset.card := by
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
    (hconv : ∀ i, (θ M).testBit i = true → i ∈ l) (h : τ0 l = true) :
    (∃ x ∈ M, ∀ y ∈ M, ¬ G.Adj x y) := by
  obtain ⟨x, hx, hall⟩ := List.any_eq_true.mp h
  have lx : x < 17 := α8 x (hbits x hx)
  let X : Fin 24 := ⟨7 + x, by omega⟩
  have hX7 : 7 ≤ X.val := by simp [X]
  have mX : X ∈ M := (ε H.hM X hX7).mpr (by simpa [X] using hbits x hx)
  refine ⟨X, mX, fun y hy hadj => ?_⟩
  have hy7 := H.hM y hy
  have yl : y.val - 7 ∈ l := hconv _ ((ε H.hM y hy7).mp hy)
  have hn := (List.all_eq_true.mp hall) (y.val - 7) yl
  have hp : ν (X.val - 7) (y.val - 7) = true := (H.hb X y hX7 hy7).mp hadj
  have hp' : ν x (y.val - 7) = true := by simpa [X] using hp
  rw [hp'] at hn
  exact absurd hn (by decide)

def ο8 (l : List Nat) (m : Nat) : Bool := ψ6 l || τ0 l || ο6 m

/-- Increasing 5-tuples with smallest element `a0`, pruned at the first Paley triangle. -/
def ψ (a0 : Nat) : Bool :=
  (List.range' (a0 + 1) (16 - a0)).all fun a1 =>
  (List.range' (a1 + 1) (16 - a1)).all fun a2 => η6 [a0, a1] a2 ||
  (List.range' (a2 + 1) (16 - a2)).all fun a3 => η6 [a0, a1, a2] a3 ||
  (List.range' (a3 + 1) (16 - a3)).all fun a4 => η6 [a0, a1, a2, a3] a4 ||
    ο8 [a0, a1, a2, a3, a4] (τ8 a0 a1 a2 a3 a4)

def Γ8 : ψ 0 = true := by decide +kernel
def Γ9 : ψ 1 = true := by decide +kernel
def Δ0 : ψ 2 = true := by decide +kernel
def Δ1 : ψ 3 = true := by decide +kernel
def Δ2 : ψ 4 = true := by decide +kernel
def Δ3 : ψ 5 = true := by decide +kernel
def Δ4 : ψ 6 = true := by decide +kernel
def Δ5 : ψ 7 = true := by decide +kernel
def Δ6 : ψ 8 = true := by decide +kernel
def Δ7 : ψ 9 = true := by decide +kernel
def Δ8 : ψ 10 = true := by decide +kernel
def Δ9 : ψ 11 = true := by decide +kernel
def Θ0 : ψ 12 = true := by decide +kernel
def Θ1 : ψ 13 = true := by decide +kernel
def Θ2 : ψ 14 = true := by decide +kernel
def Θ3 : ψ 15 = true := by decide +kernel
def Θ4 : ψ 16 = true := by decide +kernel

theorem ψ1 (a0 : Nat) (h : a0 < 17) : ψ a0 = true := by
  interval_cases a0
  exacts [Γ8, Γ9, Δ0, Δ1, Δ2, Δ3, Δ4, Δ5, Δ6, Δ7, Δ8, Δ9, Θ0, Θ1, Θ2, Θ3, Θ4]

theorem τ2 (P : Nat → Prop)
    (hP : ∀ x y z, P x → P y → P z → ν x y = true → ν x z = true → ν y z = true → False)
    (a0 a1 a2 a3 a4 : Nat) (h1 : a0 < a1) (h2 : a1 < a2) (h3 : a2 < a3)
    (h4 : a3 < a4) (h5 : a4 < 17)
    (p0 : P a0) (p1 : P a1) (p2 : P a2) (p3 : P a3) (p4 : P a4) :
    ο8 [a0, a1, a2, a3, a4] (τ8 a0 a1 a2 a3 a4) = true := by
  have tri : ∀ (l : List Nat) (x : Nat), (∀ y ∈ l, P y) → P x → η6 l x = true → False := by
    intro l x hl hx ht
    obtain ⟨y, hy, z, hz, hyz, hyx, hzx⟩ := ο7 ht
    exact hP y z x (hl y hy) (hl z hz) hx hyz hyx hzx
  have h := ψ1 a0 (by omega)
  simp only [ψ, List.all_eq_true, List.mem_range'_1, Bool.or_eq_true] at h
  have g1 := h a1 ⟨by omega, by omega⟩
  rcases g1 a2 ⟨by omega, by omega⟩ with t | g2
  · exact (tri _ _ (by simp [p0, p1]) p2 t).elim
  rcases g2 a3 ⟨by omega, by omega⟩ with t | g3
  · exact (tri _ _ (by simp [p0, p1, p2]) p3 t).elim
  rcases g3 a4 ⟨by omega, by omega⟩ with t | g4
  · exact (tri _ _ (by simp [p0, p1, p2, p3]) p4 t).elim
  exact g4

theorem τ3 {M : Finset (Fin 24)} (hM : ∀ v ∈ M, 7 ≤ v.val) (hc : M.card = 5) :
    ∃ a0 a1 a2 a3 a4 : Nat, a0 < a1 ∧ a1 < a2 ∧ a2 < a3 ∧ a3 < a4 ∧
      a4 < 17 ∧ θ M = τ8 a0 a1 a2 a3 a4 ∧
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
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, τ8]
    ring

/-- Some affine automorphism maps `M` to a representative of this side. -/
theorem τ4 {G : SimpleGraph (Fin 24)} {M : Finset (Fin 24)} (H : Hyp G M)
    (hsplit : ¬ (∃ x ∈ M, ∃ y ∈ M, ∃ z ∈ M, ∃ w ∈ M, y ≠ z ∧ y ≠ w ∧ z ≠ w ∧ G.Adj x y ∧ G.Adj x z ∧ G.Adj x w) ∧ ¬ (∃ x ∈ M, ∀ y ∈ M, ¬ G.Adj x y)) :
    ∃ k, ∃ hk : k < 136, ∃ j, j < 6 ∧
      ∀ x, x < 17 → (θ M).testBit (θ2 k x) = (ξ7.getD j 0).testBit x := by
  obtain ⟨a0, a1, a2, a3, a4, h1, h2, h3, h4, h5, hm, hbits, hconv⟩ := τ3 H.hM H.hc
  have hP : ∀ x y z, (θ M).testBit x = true → (θ M).testBit y = true →
      (θ M).testBit z = true → ν x y = true → ν x z = true → ν y z = true → False := by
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
  have ho := τ2 (fun x => (θ M).testBit x = true) hP a0 a1 a2 a3 a4
    h1 h2 h3 h4 h5 (hbits a0 (by simp)) (hbits a1 (by simp)) (hbits a2 (by simp))
    (hbits a3 (by simp)) (hbits a4 (by simp))
  have hnd : [a0, a1, a2, a3, a4].Nodup := by
    refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_,
      List.nodup_cons.mpr ⟨?_, List.nodup_singleton _⟩⟩⟩⟩ <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] <;> omega
  have e1 : ψ6 [a0, a1, a2, a3, a4] = false := by
    cases h : ψ6 [a0, a1, a2, a3, a4]
    · rfl
    · exact absurd (τ1 H _ hbits hnd h) hsplit.1
  have e2 : τ0 [a0, a1, a2, a3, a4] = false := by
    cases h : τ0 [a0, a1, a2, a3, a4]
    · rfl
    · exact absurd (ρ4 H _ hbits hconv h) hsplit.2
  have hside : ο6 (τ8 a0 a1 a2 a3 a4) = true := by simpa [ο8, e1, e2] using ho
  rw [← hm] at hside
  unfold ο6 at hside
  split at hside
  · rename_i e _
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, beq_iff_eq] at hside
    exact ⟨e.2.1, hside.1.1, e.2.2, hside.1.2, hside.2⟩
  · cases hside

/-- After the orbit step `M` is exactly the representative `r`. -/
theorem τ5 {G : SimpleGraph (Fin 24)} {M : Finset (Fin 24)} (H : Hyp G M)
    (hsplit : ¬ (∃ x ∈ M, ∃ y ∈ M, ∃ z ∈ M, ∃ w ∈ M, y ≠ z ∧ y ≠ w ∧ z ≠ w ∧ G.Adj x y ∧ G.Adj x z ∧ G.Adj x w) ∧ ¬ (∃ x ∈ M, ∀ y ∈ M, ¬ G.Adj x y)) :
    ∃ j, j < 6 ∧ ∃ G' M', Hyp G' M' ∧
      ∀ v : Fin 24, v ∈ M' ↔ 7 ≤ v.val ∧ (ξ7.getD j 0).testBit (v.val - 7) = true := by
  obtain ⟨k, hk, j, hj, hfix⟩ := τ4 H hsplit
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

theorem ε3 (m : Nat)
    (htm : ∀ v, v < 24 → (Tm m).testBit v = true → v < 5 ∨ (7 ≤ v ∧ m.testBit (v - 7) = true))
    (hrm : ∀ v, v < 24 → (Rm m).testBit v = true → 5 ≤ v ∧ ¬ (7 ≤ v ∧ m.testBit (v - 7) = true))
    {G : SimpleGraph (Fin 24)} {M : Finset (Fin 24)} (H : Hyp G M)
    (hrep : ∀ v : Fin 24, v ∈ M ↔ 7 ≤ v.val ∧ m.testBit (v.val - 7) = true)
    (hs : ξ G 1 2 ∧ ξ G 2 3 ∧ ξ G 3 4 ∧ ξ G 5 6)
    (d3 d4r d4k d5 : List Nat) (hd : α4 m d3 d4r d4k d5 = true) {steps fuel fm : Nat}
    {chunks : List Nat}
    (cert : τ 12 12 4095 255 steps fuel (Θ fm d3 d4r d4k d5) (Φ d3 d4r d4k d5)
      chunks = true) : False := by
  have memT : ∀ v : Fin 24, (Tm m).testBit v.val = true → v.val < 5 ∨ v ∈ M := by
    intro v hv
    rcases htm v.val v.isLt hv with h | h
    · exact Or.inl h
    · exact Or.inr ((hrep v).mpr h)
  apply Ξ3 m d3 d4r d4k d5 G H.hK H.hI H.h0 (τ6 H.hb) _ _ hs hd cert
  · intro S hS
    apply H.tri S
    intro v hv
    exact memT v (hS v hv)
  · intro S hS
    apply H.ind S
    intro v hv
    obtain ⟨h3, hn⟩ := hrm v.val v.isLt (hS v hv)
    exact ⟨h3, fun hm => hn ((hrep v).mp hm)⟩


-- params: depth 12 tokBits 12 tokMask 4095 perChunkM1 255 steps 784 chainFuel 40 nfixed 1179
def ξ5 : Nat := 0x14011556000000000000000000000000000000000000000000000000000000000000888c00000000000000000000000000000000000000000000000000000800000008880000fffffffffffffffffffffffffffffffffff
def ε7 : List Nat := [0x7,0xb,0x13,0xd,0x15,0x19,0x182,0x8082,0x3002,0x184,0x8084,0x1104,0x3004,0xa004,0x188,0x8088,0x1108,0x3008,0xa008,0x1110,0x3010,0xa010]
def γ9 : List Nat := []
def δ0 : List Nat := [0xa82,0x400282,0x100882,0x110082,0x500082,0xc00082,0x40602,0x22202,0x60202,0x1c02,0x80c02,0x5402,0x44402,0x804402,0xc0402,0x880402,0x15002,0x301002,0x406002,0x602002,0x54002,0x444002,0x70002,0xe0002,0x1c0002,0x380002,0xa80002,0x400284,0x100884,0x110084,0x500084,0xc00084,0x704,0x20304,0x800504,0x30104,0x220104,0xa00104,0x2a04,0x402204,0x440204,0x1c04,0x80c04,0x5404,0x44404,0x804404,0xc0404,0x880404,0x88804,0x301004,0x406004,0x222004,0x602004,0x1c004,0x80c004,0x54004,0x444004,0xa8004,0x70004,0x150004,0xe0004,0x1c0004,0x540004,0x380004,0xa80004,0x700004,0x708,0x20308,0x800508,0x30108,0x220108,0xa00108,0xe08,0x40608,0x2a08,0x22208,0x402208,0x60208,0x440208,0x1c08,0x80c08,0x5408,0x44408,0x804408,0xc0408,0x880408,0x101808,0x88808,0x180808,0x15008,0x111008,0x301008,0x406008,0x222008,0x602008,0x1c008,0x80c008,0x54008,0x444008,0xc04008,0x38008,0xa8008,0x888008,0x70008,0x150008,0xe0008,0x2a0008,0x1c0008,0x540008,0x380008,0xa80008,0x700008,0xe00008,0x710,0x20310,0x800510,0x30110,0x220110,0xa00110,0xe10,0x40610,0x2a10,0x22210,0x402210,0x60210,0x440210,0x1c10,0x5410,0x44410,0xc0410,0x880410,0x101810,0x88810,0x180810,0x15010,0x111010,0x301010,0x406010,0x222010,0x602010,0x1c010,0x80c010,0x444010,0xc04010,0x38010,0xa8010,0x888010,0x70010,0x150010,0xe0010,0x2a0010,0x1c0010,0x540010,0x380010,0xa80010,0x700010,0xe00010]
def ε8 : List Nat := [0x9e,0x11e,0x21e,0x101e,0x201e,0x801e,0x1001e,0x10001e,0x210e,0x810e,0x820e,0x1020e,0x20020e,0x240e,0x840e,0x1040e,0x2040e,0x10040e,0x900e,0x1200e,0x80200e,0x40800e,0x9000e,0x916,0x2116,0x4116,0x8116,0x8216,0x2416,0x8416,0x800816,0x9016,0x12016,0x802016,0x4906,0x40906,0x82106,0x84106,0x48106,0x108106,0x408106,0x9206,0x801206,0x108206,0x208206,0x90206,0x810206,0x900206,0x12406,0x102406,0x108406,0x208406,0x408406,0x120406,0x420406,0x810806,0x420806,0x820806,0x840806,0x49006,0x409006,0x421006,0x821006,0x812006,0x842006,0x902006,0x248006,0x490006,0x920006,0x91a,0x211a,0x411a,0x811a,0x8011a,0x10011a,0x40011a,0x1201a,0x80201a,0x490a,0x4090a,0x40090a,0x4210a,0x8210a,0x10210a,0x8410a,0x10410a,0x4810a,0x10810a,0x40810a,0x48010a,0x920a,0x8120a,0x80120a,0x20420a,0x10820a,0x20820a,0x21020a,0x90020a,0x1240a,0x10240a,0x20840a,0x40840a,0x21040a,0x41040a,0x12040a,0x42040a,0x20480a,0x21080a,0x41080a,0x42080a,0x24080a,0x84080a,0x4900a,0x40900a,0x42100a,0x82100a,0x48100a,0x81200a,0x24800a,0x49000a,0x4912,0x40912,0x400912,0x42112,0x82112,0x102112,0x84112,0x104112,0x48112,0x108112,0x408112,0x480112,0x9212,0x81212,0x801212,0x204212,0x208212,0x210212,0x208412,0x210412,0x410412,0x120412,0x420412,0x210812,0x240812,0x49012,0x409012,0x481012,0x92012,0x812012,0x248012,0x490012,0x49c,0x109c,0x209c,0x409c,0x4009c,0x20009c,0x121c,0x421c,0x1021c,0x80021c,0x241c,0x40101c,0x80101c,0x80201c,0x248c,0x2048c,0x20048c,0x2108c,0x4108c,0x8108c,0x4208c,0x8208c,0x8408c,0x20408c,0x24008c,0x8210c,0x920c,0x8120c,0x80120c,0x8420c,0x10420c,0x20420c,0x10820c,0x21020c,0x90020c,0x10240c,0x10840c,0x40840c,0x21040c,0x12040c,0x21080c,0x24080c,0x84080c,0x4900c,0x40900c,0x42100c,0x84100c,0x81200c,0x84200c,0x90200c,0x12400c,0x2494,0x20494,0x200494,0x21094,0x41094,0x81094,0x42094,0x82094,0x24094,0x84094,0x204094,0x240094,0x40914,0x42114,0x82114,0x102114,0x84114,0x104114,0x480114,0x9214,0x81214,0x801214,0x84214,0x104214,0x108214,0x210214,0x810214,0x900214,0x102414,0x408414,0x210814,0x410814,0x810814,0x820814,0x840814,0x409014,0x821014,0x812014,0x842014,0x902014,0x2498,0x20498,0x200498,0x21098,0x41098,0x81098,0x42098,0x82098,0x24098,0x84098,0x204098,0x240098,0x4918,0x40918,0x400918,0x42118,0x82118,0x102118,0x84118,0x104118,0x480118,0x81218,0x801218,0x84218,0x104218,0x90218,0x210218,0x210818,0x812018,0x902018,0x490018]
def ν3 : List Nat := [
0x680850870d00d000005b0680690cf0cf00004e05a05b0ce0ce00004204d04e0cd0cd0000370410420cc0cc00003f0710750cb0cb00002c03f0410ca0ca0000620700780c90c900001c0700710c80c80000540610690c70c700001b02a02c0c60c600004607c0850c50c500003b04604e0c40c400001907c0800c30c300001903b03f0c20c200000e01901b0c10c100000a0460470c00c000000a00e00f0bf0bf00003003a0420be0be0000120300340bd0bd00000603a03b0bc0bc00006a0790880bb0bb00004f06a0770ba0ba00002504f0580b90b900000704f0530b80b800000206a06c0b70b70000020070090b60b60000230b50b50000150b401500000c0b300c0000230b20b20000150b10b100000c0b00b000001d0af0af0000010ae0ae0000230ad0ad0000150ac0ac00000c0ab0ab00001d0aa0aa0000010a90a90000150a80a800001d0a70a70000010a60a600008b08c0a50a500008a08c0a408a00008a08b0a30a300008908c0a20a200008908b0a10a100008908a0a00a0,
0x2f0370fb0fb00000507a07c0fa0fa00000302f0300f90f90000030050060f80f80000690770780f70f70000680850870f60f600005b0680690f50f500005a0750770f40f400004e05a05b0f30f300004204d04e0f20f200004105805a0f10f10000370410420f00f000003604b04d0ef0ef00003f0710750ee0ee00002c03f0410ed0ed0000240800810ec0ec00002402c02d0eb0eb0000620700780ea0ea0000340620660e90e900001c0700710e80e80000540610690e70e700002104704b0e60e600004607c0850e50e500003b04604e0e40e400001907c0800e30e300001903b03f0e20e200000e01901b0e10e100000a0460470e00e000000a00e00f0df0df00003a06c0750de0de00001206c0700dd0dd0000090120140dc0dc00005d07a0870db0db00002f05d0660da0da00002602f0370d90d900000507a07c0d80d800000302f0300d70d70000030050060d60d600006a0790880d507900004f06a0770d404f00002504f0580d302500000704f0530d200700000206a06c0d10d1,
0x12612600006907707812512500006808508712412400005b06806912312300005a07507712212200004e05a05b12112100004d06606812012000004204d04e11f11f00004105805a11e11e00003704104211d11d00004b08108511c11c00003604b04d11b11b00002d03603711a11a00007108008811911900003f07107511811800002c03f04111711700002408008111611600002402c02d11511500006207007811411400003406206611311300001c07007111211200005406106911111100002a05405811011000001b02a02c10f10f00004705305b10e10e00002104704b10d10d00000f05305410c10c00004607c08510b10b00003b04604e10a10a00001907c08010910900001903b03f10810800000e01901b10710700000a04604710610600000a00e00f10510500003a06c07510410400003003a04210310300001206c07010210200001203003410110100000901201410010000000603a03b0ff0ff00000600900a0fe0fe00005d07a0870fd0fd00002f05d0660fc0fc000026,
0x6808508715008500005b06806914f14f00005a07507714e07500004e05a05b14d04e00004d06606814c06600004204d04e14b14b00004105805a14a14a00003704104214914900004b08108514804b00003604b04d14703600002d03603714602d00007108008814508000003f07107514414400002408008114314300002402c02d14214200006207007814107000003406206614014000001c07007113f01c00005406106913e05400002a05405813d02a00001b02a02c13c13c00004705305b13b04700002104704b13a13a00000f05305413900f00004607c08513804600003b04604e13703b00001903b03f13613600000e01901b13500e00000a00e00f13413400003a06c07513313300003003a04213213200001206c07013113100001203003413013000000901201412f12f00000603a03b12e12e00000600900a12d12d00005d07a08712c12c00002f05d06612b02f00002602f03712a02600000507a07c12900500000302f030128128000003005006127127000078087088,
0x8a02b1731730000a00a208a0221721720000a00a208a07d1711710000a00a208a0201701700000a00a208a01316f16f0000a00a208a01f16e16e0000a00a208a01e16d16d0000a00a208a01716c16c0000a00a208a01116b16b0000a00a208a00816a16a0000a00a10a304c1691690000a00a10a30721681680000a00a10a307f1671670000a00a10a302b1661660000a00a10a30221651650000a00a10a30521641640000a00a10a30311631630000a00a10a30281621620000a00a10a30201611610000a00a10a30131601600000a00a10a305e15f15f0000a00a10a302715e15e0000a00a10a301f15d15d0000a00a10a301e15c15c0000a00a10a301115b15b0000a00a10a20a308a0a515a15a0000a00a10a20a308a0a51591590000a00a10a20a308a0a51581580000a00a10a20a308a0a51571570000a00a10a20a308a0a51561560000a00a10a20a308a0a51551550000a00a10a20a308a0a51541540000a00a10a20a308a0a5153153000078087088152087000069077078151077,
0x1980000a00590830861971970000a004c0730761961960000a00400640671951950000a005507f0861941940000a003e07f0841931930000a002b07f0821921920000a003307e0831911910000a003306f0741901900000a002206f07218f18f0000a002203d04018e18e0000a003c07d08418d18d0000a003207d08318c18c0000a003206e07418b18b0000a002907d08218a18a0000a003106d0741891890000a00310520591881880000a002006d0721871870000a002005f0641861860000a00200520571851850000a00130520551841840000a001302802b1831830000a005107b0861821820000a002707b0821811810000a002704504c1801800000a001f05e06417f17f0000a001f05105717e17e0000a000d07b07e17d17d0000a000d01f02217c17c0000a001e06b07217b17b0000a001e05005717a17a0000a001e0390401791790000a001704404a1781780000a00110440491771770000a000803903c1761760000a000801701a1751750000a00a208a07f1741740000a00a2,
0x3106d0741bc1bc0000a10310520591bb1bb0000a102806d0731ba1ba0000a102805f0651b91b90000a102006d0721b81b80000a102005f0641b71b70000a10130520551b61b60000a101302802b1b51b50000a105107b0861b41b40000a102705e0651b31b30000a101f05e0641b21b20000a101f0510571b11b10000a101805e0631b01b00000a100d07b07e1af1af0000a100d0450481ae1ae0000a100d01f0221ad1ad0000a104406b0761ac1ac0000a101e06b0721ab1ab0000a101e0500571aa1aa0000a101e0390401a91a90000a10170500561a81a80000a101704404a1a71a70000a10110500551a61a60000a10110440491a51a50000a101103903e1a41a40000a100806b06e1a31a30000a100803903c1a21a20000a100801701a1a11a10000a10a20a507f1a01a00000a10a20a502b19f19f0000a10a20a506b19e19e0000a10a20a505019d19d0000a10a20a504419c19c0000a10a20a501e19b19b0000a10a20a501719a19a0000a10a20a50111991990000a10a20a5008198,
0x1e11e10000a20310520591e01e00000a202806d0731df1df0000a202805f0651de1de0000a202005f0641dd1dd0000a202705e0651dc1dc0000a201f05e0641db1db0000a201805e0631da1da0000a200d07b07e1d91d90000a200d0450481d81d80000a200d01f0221d71d70000a204406b0761d61d60000a201e06b0721d501e0000a201e0500571d41d40000a201e0390401d31d30000a20170500561d21d20000a201704404a1d11d10000a20110500551d01d00000a20110440491cf1cf0000a201103903e1ce1ce0000a200806b06e1cd1cd0000a200803903c1cc1cc0000a200801701a1cb1cb0000a104c0730761ca1ca0000a10400640671c91c90000a102b07f0821c81c80000a104806f0761c71c70000a103307e0831c61c60000a103306f0741c51c50000a102206f0721c41c40000a102203d0401c31c30000a103c07d0841c21c20000a103c0600671c11c10000a103206e0741c01c00000a102906e0731bf1bf0000a10290600651be1be0000a101a0600631bd1bd0000a1,
0xa300d01f0222052050000a30110440492042040000a303805c0672032030000a301605c0632022020000a301604304a2012010000a30100430492002000000a301003803e1ff1ff0000a300b0430481fe1fe0000a300b03803d1fd1fd0000a300b02e0331fc1fc0000a300405c05f1fb1fb0000a300402e0311fa1fa0000a30040100131f91f90000a308a0a507f1f81f80000a308a0a507e1f71f70000a308a0a506f1f61f60000a308a0a50131f51f50000a308a0a507b1f41f40000a308a0a50271f31f30000a308a0a50181f21f20000a308a0a500d1f11f10000a308a0a505c1f01f00000a308a0a50381ef1ef0000a308a0a50161ee1ee0000a308a0a50101ed1ed0000a308a0a500b1ec1ec0000a308a0a50041eb1eb0000a204c0730761ea1ea0000a20400640671e91e90000a202b07f0821e81e80000a202b04904c1e71e70000a204806f0761e61e60000a202206f0721e51e50000a202203d0401e41e40000a203c0600671e31e30000a20290600651e21e20000a203106d074,
0x3c22a22a00008a03805c06722922900008a01605c06322822800008a01604304a22722700008a01602e03522622600008a01004304922522500008a01003803e22422400008a00b04304822322300008a00b03803d22222200008a00b02e03322122100008a00405c05f22022000008a00402e03121f21f00008a00401001321e21e0000a303505605921d21d0000a305507f08621c21c0000a303e07f08421b21b0000a302b07f08221a21a0000a303d07e0842192190000a303306f0742180740000a302206f0722172170000a302203d0402162160000a303c07d0842152150000a303c0600672142140000a30290600652132130000a30310520592122120000a302805f0652112110000a302006d0722102100000a302005205720f20f0000a301305205520e20e0000a305107b08620d20d0000a302705e06520c20c0000a301f05105720b20b0000a301805e06320a20a0000a30180510562092090000a301804504a2082080000a300d07b07e2072070000a300d045048206206000,
0xa501602e03524e24e0000a501004304924d24d0000a501003803e24c24c0000a500b04304824b24b0000a500b03803d24a03d0000a500b02e0332490330000a500405c05f24805f0000a500402e0312472470000a500401001324601300008a05507f08624524500008a03e07f08424424400008a02b07f08224324300008a03307e08324224200008a02206f07224107200008a03c07d08424007d00008a03207d08323f23f00008a02907d08223e23e00008a02906e07323d23d00008a02906006523c23c00008a02006d07223b23b00008a01305205523a23a00008a05107b08623923900008a02707b08223823800008a02705e06523723700008a01f05105723601f00008a01805105623523500008a01804504a23423400008a00d07b07e23323300008a00d04504823223200008a00d01f02223123100008a04406b07623023000008a01705005622f22f00008a01704404a22e22e00008a01105005522d22d00008a01104404922c22c00008a01103903e22b22b00008a008039,
0x4c1d62250c50e00e418d18d0001ad15515e0a80b91d01b105400f02a05f02912e10e2241fe0e42620001ab0980b71550860001fc22611f0e21fd0550001f005f0da03b1fc05c11f2630001010931fc1ab0da0bb0b70ba17d1aa0a81d005400f02a1f023c1230e01fe0a50002051650930a81ab1d00ba2640000b60b71cd01e13a04c00009215409709200000512c05f12c00004608505f0730000a504c0730762640760000a505507f08626307f0000a502b07f08226202b0000a50290600652610290000a502705e06526005e0000a502704504c25f25f0000a501805105625e0180000a501804504a25d04a0000a500d07b07e25c07e0000a500d04504825b25b0000a504406b07625a06b0000a50170500562590170000a501704404a2582580000a50110500552572570000a50110440492562560000a501103903e25503e0000a500806b06e25406e0000a500803903c25303c0000a500801701a25201a0000a503805c06725105c0000a501605c0632500160000a501604304a24f24f,
0xf524508500008014301e15a0000e20eb1fd12211d11f1fe0f515a01600e13c05f1f30fa0981f300005415a2450b908515924f13c15a0002020e20eb1fd20c11d1f20001fc0da0ef1f02022250e204c06622414424e1ca0001ad1551b20a80980c70fa1d00290540fb1f01fc0da0290001f20a52070861ad0fa0a81ca0a50001010a51fc0d90a50002050860ad0fd0291b20fb0c71fc1d00da0541f01ca0000b60b71c41ab0a80932072050fa0fd0ad1b80bc1ce18d0751331440181d01f20c70eb1c91ca11e1f200011215f15f00015f0d91fc1131012072050861090ad0eb0fb0290b60b71b81c40bc0a81ce18d0751331441d02352260b90f114b1491e71930c515f0001ad1551b20a80c71d01b105400f02a05f02912e10e2241fe0e40290000a52072051090ad0860fd1ca1170fb1fd1fc0e40da2251f007305406624324713c1342621ad15f0a80c71d015f0000b60b71cb1b81c40c126200020c0da2620b60b71b81c40bc0a81ce18d0751331441d01f30b91491920550c51ca1ca000,
0x1190fe0ff1981a209f24c0bc1441321e111900001309c11900010701319e09809c19e00023315a0462282342560870e00e419e1d618e1181190ce21510c10d1aa19e00000c0151ed0ad1f21f20001f20b01990a817c0b60b718f0e80ea1f31f200020a1f310701313400e19822810c0542571f300009820a1f415a1ee10701309a20a00020a11611908620a0001ee20200e1260131a310520a0000851ca20711c11624d1fe0e00e41f21990980a81550b704c20a1f20000fd0fa07301313403b07d1f200018e18f0e80ea1ee20a15a14412607d1c700f13a0ce1d420a0000931990a817c0b60b70bd18f0e80ea1f31151161f22280541ca11824c1fd0e40f422723504c1331ca0001c51a310311b0fe24c24d01303b1ca00013c15a02b1f20001ee20200e0130fe1981a300f1252571f30002051650930a81990850000b10b21ec00c01515f15f00015f08515f0000a51021142072050ad0290b60b71ca1f21f31ee13c15a2430851442240e40f11fe22524510b26305408500004c1cd22500f,
0xb60b70ad01e15a07009d09d00009d1071ee0160e211122201707509d00009a05f11109d10d2000e40ef22222107514b14901725f10f09d00009d19809d00019e1d112f13013109c22124701e0da0d910311a0bb0b70ba17d1d40a81a610c11103c21304e0e02231d10002332310ad18201e15a0701db0b61d11d10000fe21a0e40ef19c2221ff2210bd10410314b1911bc0c30c51d11d100022320007312410d11121c1981a30471040171ff10f0f121a21a0000a819c22320007304610d1111a31a61040c71a41dd0bc0fe0000e40ef2221ff22107510414b1d41a30b910c10d01719c10f1161ba1670c519c0001d71db0a80c71a61d41110750732222320e41db0000bb0b70ba17d1820a81a616710c11111011611c2000e00f52132020eb1820001070fe0ff19e2332310ad1ff0e40e22011ee10b15a0bb0b717d1670a819e00012f13013119803c22101e0b80b60da0d90bb1d418117d04e0c62231a80e011111021319e0001ed1990ad0a817c0b60b70bd18f0e80ea19e1ee15a233098,
0x1e81780c517800000c09903303602d2321e70e00e40cd17612800022a00c0970b01270992311f10b50f801322a0001280990330f909900000512723312700015416d0b00b522a0d60f80f901313400e22e22a0000740a817c0b60b70bd16a17b1c50e010424c03b22c22e0e822e0001570740d817c24c1ce0b70be1041c507400020720511c0fa24d20601304b13a03b0e00e407d0d60000f80f901313400e0d824c1ce1040d617a1d004f00702505402a07423c0e90740000ba0b80c717b1cb0ea0c117f1bc0be0d600003b23d0ba0b817b16a0e80e022e0d800017a1d004f00702502a07523d23d0001560a822a22a00022a2050f80f901303303624d1cf0d812e2320e41792160cd0c40ce1211bb22a00022a0f80f901303303624d1cf11c10d0d812e2320e00e41792150cd0c40ce1211bb22a00024c1ce1210cd0c40ce1bb0d80002071f111c0fa24d20601313a0e00e412e22a22a0000a90ab0d80d615f15f00015f09d15f0001f21ec0b00971190b519b09d09d0001d1098233155231,
0x12c00003d24c0151f800024321c11611c2091c710418a0001221211c72430000b518a12c0e42432082341f804b20800021b11c0fd0fa24d12c13a04e07d12c0001f821c21b04b12124d21b00021500c09921500016d16a0b512d13a01324d22c0fa10a1060e42152150000990b009900011611c24d2082040360f924e2080001421432431f80f011c24d13a03623f24300024523514318a00007514423518c00016d00c1e51e413307501f1e40000c30c10c218a1760f018c0bd08f15715b1670150b50fd1e515801c07011601615b0000b10b21c31c411210212220908f00008f0900900000bb0b70ba08f17a0e702517f0c90900bf0c01770e50e41811790cc1c60e50001c615715b0150b50b016d16e0991c60000b10b215c15815d0b51010f816b1741c612c0fd1c60001750900c10900001780790e317b0b70ba08f17c17a0bf0c10071751780000d108e17b0b708e00022a0b10b215c2051581651001011020f80b50a821704f17a0ba0b80b91b81c00c112816b0e816c17514215a0e0,
0x25b0000b51570b225b0f80fa15d20b07e0bc04b24b15f1231c907e00020f1bf09b05f11312303325b03625b0000f91001020331bf03602611e24b1dc1230bc1c91bf00016d16b0b516b00012110a20e20f0b215f0000f810609e09e00015f0920aa08e21d21d0001780ac0e10df21d21d0000e517b07904f17a0b80b917509015b1540b021d21d0001770ce0cf1760e421d16d16a0b513a22c21d00000c09921514a03d1691e91e313a24b23411f12110a1421431de23809b0f010421d1ba11721d00014f02f24b03311f16900018c14a14a00023901f23514321500004e14a2341df13614a00021500c09917717700017718c1ea23901f23514317700004e14a1ea1ea00003d16915801f0b22080a80c71770e41dd24b12111c21c17700004714f07d1dd0051dd0000b51c504b13a03624423f0330e40f011d11f16916900024b11f12103302d1e70a80bd1c51181042091c500016d16a12c0b513a22d22c0750e422b2150000971541540000b021518a1f818c12c00c2081e52080001d604c,
0x910ae0a90ae00009621d20e09215408e0b01561e40b523a23a00015f0b223a04f17b0b715d0f810221023a00017a0ba0b917b1c407910220b12203d1c30ce1ea22d24523a00523a0000751ea1ea00016d09916e0b717b1e504f17a1e401f0ce0751c71e400015715f0b70ba0c917f17a0e715f00017b07904f17a0b815f15f00015f1c71e616d1e509907501f15f0000ce0cf1791e40ee15f24b04b13a1e324509904e1cc15f00015f1c310d11c1c121c12315f0001c71f50ee21b23a04e1e61e600013603b12e2351e621b00017921b0fa1f503b12e24b1d811c0bc1611f50000a90ab1561720b10b51ed20e0000b015603d0ab15f24317b0921c707910420b20d0b20fa20e1c70002151bf04e14f0471e309b0ce1e30000ae0af15c0ae00003d15f2431c711810420909b0000c70cf1e604e03d15f2431c71181042091bf00024b1e615f07503d1e600014f0771e616900025b14f07702f16924b03303d0fc11b1ea1c90ce25b00007e15816e0bc1e907504e1ea24b0c515f10d11c1c2,
0xbc0c11ce16c1361430131f70fa1360000a90ab1ec1ec0000b00b10971541990a90ab0b519b10c01e13107001c2310d71a41111a60b91fa01719a0750c12221870de19b00010710f1161fa1b51c81200c51a51fa0000161071eb1fa1df09a11b1031d41a51a40ce1a40000bb0b70ba1a61d410c11114023117e13012f13122106e0720da1220f420310c0000d72211401301f00db1df10701601c0720dd0f71941400001eb1f91fa09a0dd10307205c0751df00023a0ac1561720b00b10b50971541990a91df0bb0b70ba0c817c0d722103624d23411112103e1321d91d814319a1071fb1fa0db11b1911a90cd2340001aa1a811b1071fa23400018f0dd0ea0e817c0b60bd1690f41df1fb23411120f1df0001071052021a31112091a203e0bc1df1df0001eb1fb11123424c2091a310d2561ac13a1cc0bc0ce16423400011810420920900013603b12e23424d0f211b21223400018e2220bc1df1eb1fb16113603b11122824d25711b1691bb0ce1690001071051ee1a11421441360ca1df1df,
0x2170bf03602d04f24b17a20f0ba0b90c71231211c01e71c10cd1c100013617a04f00702503d03d0002421790f603d03d00003d0992311f12320f903603303d00016d0b503d03d00003d1f12320f903603303d0001f603d20520603311b03d00021916d0b51d01791790001791f603d0330fc0fb20c1790000361321cf24b03d1ce1f70c403d0000f80f901303312e03603d1ce1cf24b1f70c41f60001f10f80f903303602d2321cf24b2370f30771791f60c41041611b610d1252141790000992311f10f903302f02d2372190002422192420002190991272311f10b50f801321900016d0b52161f12331fa0f804b0f31cf24b1790c41f716121911c21900012d04b1cf24b2300f31790c41f721621911c21600012110a1b61f70001f70fd0fa01321112d0fb23e03302d12d0000f51fa09916d16b0b50e923004b0362422420002301cf24b13303d1ce12110a0c41b623000023123323204b1fa0000ba0c717b0791361360001360991272311f10b50f801313600016d16b0b50ea0e817f186,
0xf02a0541cd1e20750cf2431f805c0b21141c420d00017c2070b707917b2070000910ae0aa0ae00009621d1f91f90002340aa0ad0920ab1ec0b00b10971f91ed1071050b52231f90000e604e1e513101c0701d71ee01a1110b60ec0171a307504712622222321c0f32230000b70ba1d71d409813012f0ff22103c0ef04e22304e0000a819b1a61d411111007001e0bb1660c61a10bf1842021672131f00e614f2230e60000db0f516720010b1670000eb0f12022220f504e2232020001661c80eb10b2022010db0f519416600007001c0160700000ba0b80b901e1a101c0c11ee1830eb19b0002340a819b23400019b1ec09215408e1c119b0001c10ac16b0991571c10001be1570b516e0b60b717b07904f17a01f0b90c725b1701600050f80fa1f41570000b21580b51be17a04f17b0b71550f81022101be0000ba0b80b90c717b07904f07e0330f90fc0fb20b1be10e24b04b2391f425b0fa1611be00003602d02f24b1e207e16f16109e07e00003d0b21582050b50f80f9100102161033,
0x1ab1021f70000b00b11990cb0000b70ba17c17e0a81d000f05406e06e00006e0b00b119906e0000cb1990b22051011001021fc21706e0da0f407522906e00009309415d1551eb0b212e00e1f81ce0cb1cb0bf1f71fe0f50f32290cb0000a90aa08e15416d0b00790ac2070a804f0bb0b70ba17a1d000702500f02a05423d16a23c1ce0bf0f50e91590cc1b41611630f911b20617a0000f80fa15d1b42060b21211f81b40001591800fb0cd1630f80fa15d1b40b211e1f815900017b04f0ea0e817a0b90c717f1860c10bc16c1ce1421431441e812c0c504f00016517c0b20b60b717b04f0e817a0b920701320913400e0bd0be1cd22f1ce0752070000f80fa20720700001313400e1cd22f0751cc1f80ce0bc2432091ba1bc0fb20900016b0a820d0e717b07904f17a22d0b80b900f02a0541cd1e20750cf22b1cc0ee05f00e16c0c21610b21f818a07900001305f0b21141c405f0000b70ba0c917c17a17f0e70e70000f80fa20d20d00020d0bb0b71af20d00017b07904f17a22d20d0b80b9,
0x7f0002580b80b908508500008500f02a0541cd1e20c718f0f70f40250850002051ed11c07f0da0ea0f518f0a80cb0851fe1fc11b0850000f30f10f419618f1870a80c50c10cb1990851fe09311c0941a01eb15a1341cb11c0002031951d62571eb1fb13400e2291cf24d0a812112418f07f0e808722807f0000b10b22052641022050001ed2571eb00e03b1cb1cc2290c20661870e81ee2261170d91622290000ff10a0941ac25712225700001e1cd1d613a1d60000ce0cf19519500017c0b60e90a80bd18f0f70f418e0bc2581cd04c00f1342031eb0ff10a09406b19d1222580000251d41e01442030072580e81611ed0b22580001fd2030b00b11112572030000070ff10a1080e809425821e03b2580002241ef0e800714200e1eb1e00ff10a03609409825f19d11e1e00001d21ee0ca1171081181ba0070000540752290250001d000f0541cd0751ce0bc1870f70f42290e900017c0a81d000f0540cb1f70930941551eb12e00e15d1870f70f422917c0000bf0c11cb15d0001990b2205,
0x3611224f1bd10616800013400e15d04a0001870dd0de1ed21e2241fd0b210100e12e03b11f16104a1081610000b80bf1d01851870540dd0f71f01ed1130bf00018f0dd1ed0b10b216518f00006e1b906e0000851b91b90001b90b80b617e1b90000ee0b91b91b900017e1850bc1e20a818f18e0ea0ee22808f0541d41cc13413a1eb24d10a1061a20930940ee0001cd1cc1331cc0001d01ce00f0751cd1e20001e20da0ea0a80c70cb1f71fc0930fc0fb0941b91eb0c113400e1cb1b900018f0ea1ed0b10b21650ea00007f1e21e200020500f02a0542281e20ee0c718f1e20002051ed0cf2050001d301e1cd1d613a1340ce0cf24d1eb18610610b10a0c51c20cf0000ed0ce0cf18614418f0ee1331cc1d324c13413a1eb24d10a1d30000a80c11991ce0931440941cb1eb1341440000c20e80ed18f1960a80f20cb1991fc0930fc0941fb0ed0000c21eb25724c1330c200018c13313300013400e1cb1ee23512e1cc24c0c22571171181ba0c200022022800e2280001951d60252051ed07f,
0x1b010b0ff24d24c14b08000000e1d219a0541071da09c1d200009c09809c0001fc21721700013200e19f0b21012171651b10dd0de0a82241fd1d003b07511f11d12202a07621700011b1d019902a0540f90fc0fb05e1f019f12e0db1ce1f80cc11f1971fe0f519f0000a80c80c91651d211b11a02a05424d1da03b0461f802b1031161b00980fc11b0001eb21e21f0dc0dd2202171320a80c81651d211b00f02a24d1cb0c414b04b1f81700ff0c01ae1320001d019902a0540950fc0fb01605e10813224c1320000b21131652170a81121d001605421700013c0800c40b21650a81d000f0541582200db2200000bc0a80c80c916511b11a24d02b14b0660360fa1161e91701a70c40c400014308023b0800000b21011582171b10361431221cf17123e1fd0c00f118515800018f0a80cb1fc0bf1610c104a1eb21e21f0dc0dd18b16815a13c0bc0b21580361cf0cd0c51e21e80b91680001990fa0fb02b0bc0001cb00f1d00b90c71681990950fc0fb1b319f0bc1491ce1680000b2113158168,
0x1551ad1b212e0980a815d1ce2240fb1840f10f415e1890cc2240000b61cd1cb0eb1740c30750a80bd1c41fd1901880ca0f40f71c31fb02512209419d0b60001d01e218402a0750ca1732240f10750000b91fd0a815d0c71831b70eb0941ee1ab1120eb0001c41121ee0160eb0ec0540872451920bd1900f40f71fd20c11d1fd0001831920c31920000d71fc1131010c90be0d70000d00b80b91cb1b224f0be1c41121ee0eb0ec1831920c30be00015d0c71831b70eb1ee1081fd1c90de0be1890be0001b21ad0c71b20001741f01b21ad0d00a815d1cf1d018403b05422405c0f311f1fe0d00000b61cb0c324f1d01e21840540be1f01890f71f00000a80bd1c41901120de1fd22411f03b24f24f0001741c41ad1121ee0160ec0541911d00bd1740000a815d1d01840541f00db0f51742250461740000bb0b70ba1b21ad0c915d1d01840541f00db0f51742250460c900006e0d716806e0001680bb0b70ba0801680002170b00b10cb1ed0c80c90dd1d21eb21f10719a1a813c08011111002b,
0x910960ae08d15315300009109609600008d0910910000ae08d08d0000a60a70ae0960150ae00021d1f900c01517a01500017a0920ab22517a00006e0ad1ed21e0b10b213400e2252250000d72252250000860931011001fc1980ef0b82251fe1aa03b12103c2250001fb1131141fc0860d90ef0941fe2621231ad1b10a815d0b91830860000c91fb1fb00020c1fc0da0ef1fb2251fe09403b10610a03c1fb0002240da0d90ef1fb20c2251fe09411d03b10603c20c0000b6]

def Θ5 : ∀ v, v < 24 → (Tm 0x163).testBit v = true → v < 5 ∨ (7 ≤ v ∧ (0x163 : Nat).testBit (v - 7) = true) := by decide
def Θ6 : ∀ v, v < 24 → (Rm 0x163).testBit v = true → 5 ≤ v ∧ ¬ (7 ≤ v ∧ (0x163 : Nat).testBit (v - 7) = true) := by decide
def ψ2 : α4 0x163 ε7 γ9 δ0 ε8 = true := by decide +kernel
def ψ3 : τ 12 12 4095 255 784 40 (Θ ξ5 ε7 γ9 δ0 ε8) (Φ ε7 γ9 δ0 ε8) ν3 = true := by
  decide +kernel

-- params: depth 12 tokBits 12 tokMask 4095 perChunkM1 255 steps 811 chainFuel 47 nfixed 1179
def ξ6 : Nat := 0x1000001001556000000000000000000000000000000000000000000000000000000000000088c00000000000000000000000000000000000000000000000000000800000008880000fffffffffffffffffffffffffffffffffff
def ε9 : List Nat := [0x7,0xb,0x13,0xd,0x15,0x19,0x182,0x882,0x60002,0x184,0x884,0x20104,0x60004,0x188,0x888,0x20108,0x60008,0x190,0x20110,0x60010]
def δ1 : List Nat := []
def δ2 : List Nat := [0x400282,0x18082,0x808082,0x110082,0x500082,0xc00082,0x40602,0x22202,0x5402,0x44402,0x804402,0xc0402,0x880402,0x7002,0x203002,0x15002,0x301002,0xe002,0x406002,0x2a002,0x222002,0x602002,0x54002,0x444002,0x38002,0xa8002,0x2a0002,0x1c0002,0x380002,0xa80002,0x400284,0x18084,0x808084,0x110084,0x500084,0xc00084,0x704,0x1504,0x800504,0x11104,0x201104,0xa00104,0x2a04,0x402204,0x440204,0x5404,0x44404,0x804404,0xc0404,0x3804,0xa804,0x88804,0x7004,0x15004,0x301004,0xe004,0x406004,0x2a004,0x222004,0x602004,0x80c004,0x54004,0x444004,0xa8004,0x888004,0x150004,0x2a0004,0x1c0004,0x540004,0xa80004,0x700004,0x708,0x1508,0x800508,0x11108,0x201108,0xa00108,0xe08,0x40608,0x2a08,0x22208,0x402208,0x440208,0x1c08,0x80c08,0x5408,0x44408,0x804408,0xc0408,0x880408,0x3808,0x101808,0xa808,0x88808,0x180808,0x7008,0x203008,0x15008,0x111008,0x301008,0xe008,0x406008,0x2a008,0x222008,0x602008,0x80c008,0x54008,0x444008,0xc04008,0x38008,0xa8008,0x888008,0x150008,0x2a0008,0x1c0008,0x540008,0x380008,0xa80008,0x700008,0xe00008,0x710,0x1510,0x800510,0x11110,0x201110,0xa00110,0xe10,0x40610,0x2a10,0x22210,0x440210,0x1c10,0x80c10,0x5410,0x44410,0x804410,0xc0410,0x880410,0x3810,0x101810,0xa810,0x88810,0x180810,0x7010,0x203010,0x15010,0x111010,0x301010,0xe010,0x406010,0x2a010,0x222010,0x602010,0x1c010,0x80c010,0x54010,0x444010,0xc04010,0x38010,0xa8010,0x888010,0x150010,0x2a0010,0x540010,0xa80010,0x700010,0xe00010]
def η0 : List Nat := [0x9e,0x11e,0x21e,0x41e,0x81e,0x101e,0x801e,0x1001e,0x2001e,0x10001e,0x20001e,0x80001e,0x90e,0x10020e,0x80020e,0x1040e,0x2040e,0x10040e,0x20040e,0x1080e,0x2080e,0x10200e,0x81000e,0x12000e,0x42000e,0x82000e,0x916,0x8116,0x80116,0x100116,0x1216,0x4216,0x100216,0x200216,0x800216,0x10416,0x10816,0x200816,0x800816,0x120016,0x4906,0x40906,0x400906,0x102106,0x108106,0x84206,0x208206,0x900206,0x12406,0x408406,0x210406,0x120406,0x420406,0x24806,0x204806,0x210806,0x410806,0x810806,0x420806,0x820806,0x409006,0x421006,0x812006,0x91a,0x211a,0x411a,0x811a,0x4011a,0x8011a,0x10011a,0x40011a,0x1041a,0x10041a,0x1201a,0x41001a,0x82001a,0x490a,0x4090a,0x40090a,0x4210a,0x10210a,0x8410a,0x10410a,0x4810a,0x40810a,0x10420a,0x20420a,0x81020a,0x90020a,0x1240a,0x10240a,0x10840a,0x20840a,0x40840a,0x21040a,0x41040a,0x12040a,0x42040a,0x2480a,0x20480a,0x21080a,0x41080a,0x81080a,0x42080a,0x82080a,0x24080a,0x84080a,0x4900a,0x40900a,0x42100a,0x84100a,0x48100a,0x9200a,0x81200a,0x84200a,0x49000a,0x92000a,0x4912,0x40912,0x400912,0x42112,0x82112,0x102112,0x84112,0x104112,0x48112,0x408112,0x480112,0x801212,0x108212,0x208212,0x90212,0x810212,0x900212,0x12412,0x208412,0x408412,0x210412,0x410412,0x120412,0x420412,0x24812,0x210812,0x410812,0x420812,0x820812,0x840812,0x409012,0x421012,0x821012,0x841012,0x124012,0x490012,0x49c,0x109c,0x209c,0x409c,0x2009c,0x4009c,0x8009c,0x20009c,0x821c,0x8021c,0x10021c,0x20021c,0x80021c,0x2041c,0x82001c,0x84001c,0x90001c,0x248c,0x2048c,0x20048c,0x2108c,0x4108c,0x8108c,0x4208c,0x8208c,0x2408c,0x8408c,0x20408c,0x24008c,0x920c,0x8120c,0x80120c,0x10420c,0x20420c,0x9020c,0x81020c,0x90020c,0x1240c,0x10240c,0x20840c,0x40840c,0x21040c,0x41040c,0x12040c,0x42040c,0x2480c,0x20480c,0x21080c,0x81080c,0x82080c,0x24080c,0x84080c,0x40900c,0x42100c,0x82100c,0x48100c,0x81200c,0x84200c,0x90200c,0x12400c,0x92000c,0x2494,0x20494,0x200494,0x21094,0x41094,0x81094,0x42094,0x82094,0x24094,0x84094,0x204094,0x240094,0x42114,0x82114,0x102114,0x84114,0x104114,0x48114,0x108114,0x408114,0x480114,0x9214,0x81214,0x801214,0x84214,0x104214,0x204214,0x108214,0x210214,0x810214,0x900214,0x12414,0x102414,0x208414,0x408414,0x410414,0x120414,0x24814,0x420814,0x820814,0x240814,0x840814,0x49014,0x841014,0x812014,0x842014,0x490014,0x920014,0x2498,0x20498,0x200498,0x21098,0x41098,0x81098,0x42098,0x82098,0x24098,0x84098,0x204098,0x240098,0x82118,0x104118,0x48118,0x480118,0x9218,0x801218,0x12418,0x410418,0x812018,0x842018,0x490018]
def ν4 : List Nat := [
0xce0ce00004e05a05b0cd0cd00004d0660680cc0cc00003604b04d0cb0cb00002d0360370ca0ca00003f0710750c90c900002c03f0410c80c80000620700780c70c70000340620660c60c60000230340360c50c500001c0700710c40c400001c0230240c30c30000540610690c20c200001b02a02c0c10c10000150610620c00c000001501b01c0bf0bf00004607c0850be0be00003b04604e0bd0bd00001907c0800bc0bc00001903b03f0bb0bb00000e01901b0ba0ba0000120300340b90b900000603a03b0b80b800006a0790880b70b700004f06a0770b60b600002504f0580b50b500001d0790810b40b400001d02502d0b30b300000206a06c0b20b20000420b10b100002f0b002f0000010af0af0000420ae0ae00002f0ad0ad0000070ac0070000010ab0ab0000420aa0aa00002f0a90a90000070a80a80000010a70a70000420a60a60000070a50a50000010a40a400008b08c0a30a300008a08c0a208a00008a08b0a10a100008908c0a00a000008908b09f09f00008908a09e09e,
0x690770780f80f80000680850870f70f700005a0750770f60f600004e05a05b0f50f500004d0660680f40f400004105805a0f30f300004b0810850f20f200003604b04d0f10f100003f0710750f00f000002c03f0410ef0ef0000240800810ee0ee0000620700780ed0ed0000340620660ec0ec0000230340360eb0eb00001c0700710ea0ea00001c0230240e90e90000540610690e80e800001b02a02c0e70e700001501b01c0e60e600002104704b0e50e50000140210230e40e400000f0140150e30e300003b04604e0e20e200001907c0800e10e100001903b03f0e00e000000e01901b0df0df00003a06c0750de0de00001206c0700dd0dd0000090120140dc0dc00005d07a0870db0db00000c05d0610da0da00000c02602a0d90d900000507a07c0d80d800000500c00e0d70d70000030050060d60d600006a0790880d507900004f06a0770d404f00002504f0580d302500001d0790810d20d200001d02502d0d10d100000206a06c0d00d00000680850870cf0cf00005b068069,
0x6606812312300004105805a12212200004b08108512112100003604b04d12012000002d03603711f11f00007108008811e11e00003f07107511d11d00002c03f04111c11c00002408008111b11b00006207007811a11a00003406206611911900002303403611811800001c07007111711700001c02302411611600005406106911511500002a05405811411400001b02a02c11311300001506106211211200001501b01c11111100004705305b11011000002104704b10f10f00001402102310e10e00000f05305410d10d00000f01401510c10c00004607c08510b10b00003b04604e10a10a00001907c08010910900001903b03f10810800000e01901b10710700000a04604710610600000a00e00f10510500003a06c07510410400001206c07010310300001203003410210200000901201410110100000603a03b10010000000600900a0ff0ff00005d07a0870fe0fe00000c05d0610fd0fd00000c02602a0fc0fc00000507a07c0fb0fb00000500c00e0fa0fa0000030050060f90f9,
0x14e14e00002c03f04114d02c00002408008114c14c00002402c02d14b14b00006207007814a07000003406206614914900002303403614814800001c07007114701c00001c02302414614600005406106914505400002a05405814402a00001b02a02c14314300001506106214201500001501b01c14114100004705305b14004700002104704b13f13f00001402102313e13e00000f05305413d00f00000f01401513c13c00004607c08513b04600003b04604e13a04e00001907c08013901900001903b03f13813800000e01901b13700e00000a04604713600a00000a00e00f13513500003a06c07513413400001203003413313300000901201413213200000603a03b13113100000600900a13013000005d07a08712f12f00000c05d06112e12e00000c02602a12d02600000507a07c12c00500000500c00e12b12b00000300500612a12a00007808708812912900006907707812812800006808508712712700005b06806912612600005a07507712512500004e05a05b12412400004d,
0x9e09f0a105917017000009e09f0a108216f16f00009e09f0a105516e16e00009e09f0a103216d16d00009e09f0a102916c16c00009e09f0a105f16b16b00009e09f0a105216a16a00009e09f0a103116916900009e09f0a102816816800009e09f0a107b16716700009e09f0a105116616600009e09f0a100816516500009e09f0a00a108a0a316416400009e09f0a00a108a0a316316300009e09f0a00a108a0a316216200009e09f0a00a108a0a316116100009e09f0a00a108a0a316016000009e09f0a00a108a0a315f15f00009e09f0a00a108a0a315e15e00009e09f0a00a108a0a315d15d00009e09f0a00a108a0a315c15c00009e09f0a00a108a0a315b15b00009e09f0a00a108a0a315a15a00009e09f0a00a108a0a315915900007808708815808700006907707815707700006808508715608500005a07507715507500004d06606815406600004105805a15315300004b08108515204b00003604b04d15103600002d03603715003700007108008814f08000003f071075,
0x6f07219519500009e03207d08319419400009e03206e07419319300009e02907d08219219200009e02906e07319119100009e02906006519019000009e01a06006318f18f00009e01a03203518e18e00009e03106d07418d18d00009e03105205918c18c00009e02805f06518b18b00009e02006d07218a18a00009e01302802b18918900009e05107b08618818800009e01f05e06418718700009e01804504a18618600009e01e05005718518500009e01105005518418400009e00806b06e18318300009e00803903c18218200009e00801701a18118100009e0a008a05918018000009e0a008a07d17f17f00009e0a008a06017e17e00009e0a008a02917d17d00009e0a008a02817c17c00009e0a008a07b17b17b00009e0a008a05e17a17a00009e0a008a05117917900009e0a008a01817817800009e0a008a00d17717700009e0a008a05017617600009e0a008a04417517500009e0a008a01e17417400009e0a008a00817317300009e09f0a108317217200009e09f0a1074171171,
0x1ba00009f0310520591b91b900009f02806d0731b81b800009f02805f0651b71b700009f02006d0721b61b600009f02005f0641b51b500009f0200520571b41b400009f0130520551b31b300009f01302802b1b21b200009f05107b0861b11b100009f02707b0821b01b000009f01805e0631af1af00009f0180510561ae1ae00009f01e06b0721ad1ad00009f01e0390401ac1ac00009f0170500561ab1ab00009f01704404a1aa1aa00009f0110500551a91a900009f01103903e1a81a800009f00806b06e1a71a700009f00803903c1a61a600009f00801701a1a51a500009f0a00a30831a41a400009f0a00a30731a31a300009f0a00a302b1a21a200009f0a00a30521a11a100009f0a00a30281a01a000009f0a00a306b19f19f00009f0a00a305019e19e00009f0a00a304419d19d00009f0a00a303919c19c00009f0a00a301e19b19b00009f0a00a301719a19a00009f0a00a301119919900009f0a00a300819819800009e02b07f08219719700009e03306f07419619600009e022,
0x5107b0861de1de0000a002707b0821dd1dd0000a002704504c1dc1dc0000a001f05e0641db1db0000a001f0510571da1da0000a000d07b07e1d91d90000a004406b0761d81d80000a001e06b0721d71d70000a001e0390401d61d60000a00170500561d51d50000a001704404a1d41d40000a00110500551d31d30000a00110440491d21d20000a001103903e1d11d10000a000806b06e1d01d00000a000803903c1cf1cf0000a000801701a1ce1ce00009f0590830861cd09f00009f04c0730761cc1cc00009f03e07f0841cb1cb00009f02b07f0821ca1ca00009f02b04904c1c91c900009f04806f0761c81c800009f03d07e0841c71c700009f03306f0741c61c600009f02206f0721c51c500009f02203d0401c41c400009f03c07d0841c31c300009f03c0600671c21c200009f03207d0831c11c100009f03206e0741c01c000009f02907d0821bf1bf00009f02906e0731be1be00009f0290600651bd1bd00009f01a0600631bc1bc00009f01a0320351bb1bb00009f03106d0741ba,
0x2032030000a108a0a30862022020000a108a0a30842012010000a108a0a30832002000000a108a0a30311ff1ff0000a108a0a307b1fe1fe0000a108a0a305e1fd1fd0000a108a0a30511fc1fc0000a108a0a30451fb1fb0000a108a0a301f1fa1fa0000a108a0a305c1f91f90000a108a0a30431f81f80000a108a0a30381f71f70000a108a0a302e1f61f60000a108a0a30161f51f50000a108a0a30101f41f40000a108a0a300b1f31f30000a108a0a30041f21f20000a004c0730761f11f10000a00350560591f01f00000a003d07e0841ef1ef0000a003307e0831ee1ee0000a003306f0741ed1ed0000a002206f0721ec1ec0000a003c07d0841eb1eb0000a003207d0831ea1ea0000a003206e0741e91e90000a002906e0731e81e80000a00290600651e71e70000a001a0320351e61e60000a003106d0741e51e50000a00310520591e41e40000a002806d0731e31e30000a002805f0651e21e20000a002006d0721e11e10000a002005f0641e01e00000a001302802b1df1df0000a0,
0xa103306f0742272270000a102206f0722262260000a103c07d0842252250000a103c0600672242240000a103207d0832232230000a102907d0822222220000a10290600652212210000a101a0600632202200000a101a03203521f21f0000a103106d07421e21e0000a103105205921d21d0000a102806d07321c21c0000a102805f06521b21b0000a102006d07221a21a0000a102005f0642192190000a10130520552182180000a101302802b2172170000a105107b0862162160000a102707b0822152150000a102704504c2142140000a101805e0632132130000a10180510562122120000a100d07b07e2112110000a100d0450482102100000a100d01f02220f20f0000a103805c06720e20e0000a101605c06320d20d0000a101604304a20c20c0000a101602e03520b20b0000a101004304920a20a0000a101003803e2092090000a100b0430482082080000a100b03803d2072070000a100b02e0332062060000a100405c05f2052050000a100402e0312042040000a1004010013,
0x8224c24c00008a02705e06524b05e00008a01f05105724a24a00008a01805e06324901800008a01805105624824800008a01804504a24724700008a00d07b07e24624600008a00d04504824524500008a00d01f02224424400008a04406b07624324300008a01e06b07224224200008a01e05005724124100008a01e03904024024000008a01705005623f23f00008a01704404a23e23e00008a01105005523d23d00008a01104404923c23c00008a01103903e23b23b00008a03805c06723a23a00008a01605c06323923900008a01604304a23823800008a01602e03523723700008a01004304923623600008a01003803e23523500008a00b04304823423400008a00b03803d23323300008a00b02e03323223200008a00405c05f23123100008a00402e03123023000008a00401001322f22f0000a105908308622e0a10000a103505605922d22d0000a105507f08622c22c0000a103e07f08422b22b0000a102b07f08222a22a0000a104806f0762292290000a103307e083228228000,
0xa300d07b07e27007e0000a300d01f02226f01f0000a304406b07626e06b0000a301e03904026d01e0000a301705005626c0170000a301104404926b26b0000a303805c06726a05c0000a301605c0632690160000a301604304a2682680000a301602e0352672670000a30100430492662660000a301003803e2652650000a300b0430482642640000a300b03803d26303d0000a300b02e0332620330000a300405c05f26105f0000a300402e0312602600000a300401001325f25f00008a05908308625e05900008a04c07307625d25d00008a03e07f08425c25c00008a02b07f08225b25b00008a03d07e08425a25a00008a02203d04025925900008a03c07d08425807d00008a03c06006725725700008a03207d08325625600008a03206e07425525500008a01a03203525401a00008a03105205925305200008a02806d07325225200008a02006d07225107200008a02005f06425025000008a01305205524f24f00008a01302802b24e24e00008a05107b08624d24d00008a02707b,
0xb11f723311d12500f01703e0000ad1f62061710b10fc0fd0fa1f72331b712500f1350c21a11a10000a50a41ce1461460000a50a408d1460b11f72330ae00f13513c2061d50b50a319a0fc0fd0fa05f25f06610c1d41bd0ce14600010711125f0a30000a41f62320ad0ae13513c19a20710711125f1460002750b11f60ad0ae1462750000a50a41cf2331d113c2750000a50a42071a61a810c1460000c30c40bf1951950000a50a41f220313500e1ce2370e90ea18d1a80c30c40bf1952050000a60c90bb18d18d0000a40a50d90d72051f21192030e60e323713826519c1460a601e18e11f0bb0c81681680000da0d720520500001c07001604c0000f00e018d0730000a50a415a1730920a81730000a50a41d01d71d813f1590000be0cf1b51b50000a401914c08005f1d712f12f0000a409619f19f00008d0a50a500008d0a40a400008d09109515908d0000a304c0730762750760000a303e07f08427407f0000a302b07f08227302b0000a302806d07327206d0000a301302802b271013,
0xa50a40ad0ae1ac1a620910e2730000a42060ad0ae20719c0e00b12371910001071131111f41991990001990e02091a10ae0b11f61990000a50a42370b11331491a11cf0e220a23800a04705f2481270f322a1990000a408d0a51992371f50b11a10e22380360662390ed0841072741cf1d61e200a0470b30a305f1330fd11524824419e0f30e40b61912740000a62742740002062080ad0ae12001e0840000a40a51071131112741ce18e1e200a0e42440a31322740000c90bb0c81961b20bf2740000a50a41461f72330ae11d10820603e1e21cf0a60bb1ba1a100013513c0a31e20000c40c927503e0000e90ea0e01461952750a60c90bb0c81961991990000a40a503e1d01991990001990ad1f62061710b10fc0fd0fa1f71b71250c21b91990000a50a41981a10ae1f62061710b110c10510d11d1042331991a90170970990150c202a1e21990002071f710c10510d0751b20171131a10000a40a51a103e0ae2071f70b123200f13513c1d31990a30c211210c0171bd11403e0001f6171,
0x10c1a503e0bb1e51720002352331412350000e20e018605925b0b117217200017223423614117200008d03606608520b1071131111f420a1e71411331142460b701917205f1271720000ad0ae01e12011820a0850000a50a41f62320ad0ae14100e1f42360a311810c1981a513f0c901e1e514e25b0002061f320814114300e1231f423610221110b05f05406608505925b0f30590002740840840001990a60840840001462060ae2070e20e02382370360b108408400008d1460e20e02382371f50360660b11071131111f420a1331e71861140b20c917814600008d0a41b81ba0b30ad12019b1140000b80bb0bd18618600011d11e05c22a1151230f30a11e700014603e0bb0c81e71460000a50a41e70b11f62320ad0ae20911111210c20e0161980541350171e41e51140871bd0590c20f81961e70000a40a51a12352331f713c0150ae01623a0fd11519801710502a1ba1b91e71290c20a11960f81e70001911991990000a40a51991f50e01462750c32731f60b12351cf23313c199000,
0x11912907f07f0000a50a408d2061f30ad0ae14100e2070e20e020818612312005410610b19821100f1022650b114e1e41e50b60540000a508d25f05f10205409720f15b0e40b21941930b40f612f24d0540000a40a508d19f1f62320ad0ae25b14100e1a614e0132070e220812311010605f25f05410219e0970b609d1d019f00010c10525f0130000a50a40b11cf25b20619f19f00019f0fd0fc0fa0130e20e020b1e223406600a05f19f0000a527523314114300e1e201320b10c0e90ea1951bb1bc0c60130000a50a419c19f27523314100e1e220b0e90ea1951a510c10525f19f0000a408d0e20e020b1071e211d23406600a04705f0a311501c19e19f0b619f00008d0a40a51722350e20e005903e0b11cf25b20b1071131111e21f420a23401c14900a04705f1e70fd11519f19e0b603e0000a40ad0ae19c25b0000a50a41f62320ad0ae1411a61f410c03e0000a50a42350b11f60ad0ae2071a620910c2350000a61721720000a40a51722350b114e1381f62320ad0ae1412072090a3,
0x2750000a50a40e90ea18d0722261a50131062061aa2080ae0cd0bd20718c0f52080001071082651161172262260000a50a414807201c19a1ce10713c1f30720000a408d0a51cf25b19c10810020b0971c42061051a51970e90ea1952751d10ef14814913c1d62502440b30b40db0dc1921970000a408d22f14814913c1d62312330b30b40c30db0ef1971970000da0e623122f1491c40000a40a50ad0fa0f90942060da23114922f0e60e30dd20b1082651161961d11930c50c61c418f0bf1930000a518e1930c41930000a50a618d18e1960000a50d70d80d608403e19f0a60541960ad0930fd0fc0fa1f60b123414114300e0130a31bb0bb0c81a023400008d2330e20e023418620b06605c11d1ba0b70b20b61881b90f312421423400007f2320b12330e20e023418603606620c10719604624609b19600009b09709b0000a508d0a301c1332440e41940b40b71e119600020c20b1230ae05c20c0000a40a514114300e0a30131a50c90bb0c81a71e31df08014e0bf1960ea0ed20b20d0ae,
0xa41981a513510703d1a50000a50a41971f70e319800a13503d1071a520d20b18d0bb1230f619d18c0cd20d00010510e03d1f400e1492390e30000a50e60e319618e0dd0c82081050ff09719701e03d10e00e2650181491960000ae10820b1970001f22300b11971f20001931971970001970a62311970000a50720d90da1c423114906622f0e319618e0dd0bb0c817c18b0370cf1922081060ff1f826b0970f210e1fa2310000a516c16d0ae11f01e20800008d0a40a50b40cf19b19d12010f16d0cf00020822f1481331492310db07218d0c92330720000a40a52332061f30ae14113c1f71980f00de0ff1f52111092330000a40a508d10710519813c2330f00de1f520c24401c0e51d71940b42330000a50a41951f31071051a50720000a50a414113c1ce1950002081952080001951492310ed19618d0e40721950000a50a427510710820626511610211701e03719518e0c90bb0c81ad1df0c31950000dc0e420f1950000a50a420b0ae26511811910220d0ed19618d0dc0e41a520f013,
0x18d0f015f0000b12062060000d90ad0fa0fb0f90942060da15f2060000a40a515f1cf00a13503d26410a15f0000a50a40a615f1f703d0de00e13518d1ce15f0000a50a408d10a1081970e626803606600a0461f923a0f018d1bb1ce00e07e1331f410e11a1710b70b20b61641ae0ee12215f1b00b315f00026426800e26800019c0a60d90d90000a50a41cf19c00a01f19c0001a70d90d90002330ae10009720a1052060d90da19b0d90001f701e1a51061050ff10e18903d09726506600e19518d0c90f02390db0da2332330000a50a41981a500a13518d18903d0f012010720b1a50000a40a503614801f1f72651891061981a513009c0c91031a71a70000a41f819d0f50cd0bd18c18900010a10810026809700e20a26410501f0000a408d1960e301e19b1081000b309720a10501f00e19a0bb0c318919b0000a50a419809c20a0000a40a520d0e310a10810009720a10e19809c0e30000a41f420a14923a0f00f518d1aa0cd0bd18c20a0001f70f018d1a510510e03d1f41950e30000a5,
0xb20b60c41171031ae09b0000a50a40fd10c11116d21f0c60f01bc1830c41bc0000a50a403d0fd05c14926510c16d0a61c21d10c61f20000a70a90910952342340002341f22340001f209b1f20000a50a408d0ef2040ad0ae09b0991022032050b125b1f72650a614814901e12018900a04619800e03d10d1ce01c1d00b70b20b60c91d91ab1a90c011b1640db17e17a0dc09b0000a50a41ce18d0f00ed2391ce00000e19518d0f00ed23900e0001682322052050000a42061f60ad0ae1a513804e13123710720e0f00ef07322a0a615f18d1892321d41230da0e60cd0bd1f91f41d518c0701530f525d0ef0000a50a41a61a81062642682661091950c40c30bf1ac1c711f0bc18a0ee0e922a22a0000a50a408d11810220a1061f826426819d0f513515f1091171ce1ac06b0b40cb0751c71800ba0b60730730002070da0e620e20911920e0000a50a410710519a1a620a18d1020f00ea2091070000a50a425b1f70a615f03d1051981a513009c01e10213e2651a50000a50a400e1351ce237,
0xa41691610330a60fd0fc18218e1382671111c215911d04f0f021d23f1240751530761c20000a50a408d1cb0790d004f0f021d23f10d0751c20cc1d80b70b20b61881c200008d0a50a418321e0b70b611e1c31cb10d0c421d1d50f50752431cb0000a408d0a51c905c18e18321e0b70b208e15b10326513e0701d62420b30d20d119218e0000a50a408d0790d004f0f021d10d21f1c21110cc26513e0701d61d80b40b20b618818e0000a50a408d09b15904f0f021d18112426613e1d60b30c30cb1c91c90000a508d0a418321e0b210408e15b1590000a508d0a40b11f209b15918216918321e0b210408e15b1690000a40a508d04f0f021d18112212426626414810d1d616d0b30c30cb1c91690000a40a508d0a61690b80bb0bd08e15b18e1d410401921e0790f00ea19425c0b40b701c1591590000a508d0a40dc0a616916d0b810108e15b09b0000a50a418209b1d10dc21d12512421e2640f010c11121f0dc00004f0f521e24311711a04c0dc0000a50a408d1bc26412421d04f18321e,
0x8d0a41cc0b70b20b60c621e11a11710305f0660dc00f1d30c40c71af0dc0001f21250dc1ae0bb0dc00007904f1880c600008d0a40a518307904f21d1cc00f17623d0b50ea0ed1810bb0bc1d11941920c30c60b90d11871cc0000a51f21241251221cc0470dc2640a610d16d1cc00008d0a50a417623d0b50ea1cc1be1810cd10c10e0ba1d11c50c31cc00008d0a418e09b13f04710a1ff15c0b10661f205f1590fe0790d004f2230a124a1761101251220d10b60b51cc16f0be16f00008d0a50a40fa0fb0f90331690b10b21f21830790d004f0a124a1220d121510a0000a50a408d13c00f18e0f91690b21830790d004f24d23d1760520ea0b50b123f10a0801431e318e00008d0a408e15b1690000a508d0a41ff15c25f0b110a18321e0b210308e15b18e0000a40a50790d004f24d23d0ea18123f0bb0bc14c1d61d11940c510a00010a1ff0b11f209b15925f04f14921d05f1240fd26409b0000fa0332640b110a1f210a00000a1351301c21c20001c20fa0332640b110a1f21c20000a5,
0xe21750190001871480190371c20362402420e20e001c2471870000a50a40d20d11941920a60ca1d60360000a50a40aa1822400bd0f117503700008d0a50a408f1c20aa1822400a60d20d10f11b918824501915c0e821b0fc0190000a40a515e18125a1c20aa18223b0a60e90ec2400371870bd1b901921915c10d1c11bb11b18700003d26412415c0000fd1262640190000a408d1dc1d20b30c718718700008d0a50a408f0e00df0e118225a0bd0191d425a0002600b11331330000a408d0a515c08f13315e1810e00e118223b1880a60bd0e90251942401920ec0360b31d21870c71330000a40c90c41d115e0000a508d0a414813314913c15b05f0fd0fe03d1042291810ba15e0901330000a50a40e00df0e11822402280a60f109f2291242290000a50a408d15c0dc0aa1820a60bb0bd18116f1481332400d20d10f11921750b30471da15c0000a40a525f23b0e92400361d20c716f21a10e1161bb16f00011a1171031af16f00016f13225f0dc0dc0000a50a408d0d008e1830b208e000,
0x1271820aa0f021d18108f0bc1270000a40a61b91700bd0f11751270000a50a403326415c0b116603d10422c1271211c51b41b50ba1d81811d40f00ea01c23b1b50000a40a50a10aa0eb18222c0a61011c022c0000fa0f915c16622600008d0b70b20b60c61341340000a508d0a41330fa0fb0f91b11691671301320d222613f0472421741761d31340b30c50250c72401901c10f50e81062101340000a40a515c00f1761d30250c40c71811d50e114325224e14e0e620f2261af1281262272660aa10e1821c10a622600003315c0b115c00013300a1351301c21330000a50a40e90b11380332670fd0fc1c21820a60c92431f01b912407515310d0761c111e1c20000aa1c20e20e02471c20000a40bb0bd1d424300008d0a50a408f1c20aa1820a60c91f01b907510d1242432240f41240000a508d0a41870330fd0fc01913e15e18125a1c20aa18223b0a60e60e90ec17721921b0251850b31dc0bd16b1b90c010d1b21bb1160e90000a41d41dc14b1dc0000a40190371c20361612401740cb,
0x23b13e11c00001c14e08025c25c0000a516d16110d0b10a111c0ea23b04c01c11e2431b816d0000a50a418122d0bb11e1ba11c0000a50a40aa0f018111c0fd0fc0e20e20000a50e210d22321f1be11e0e20000a50a421d0a122d0e211111e17523e1b80cd0bc0ba1941920cb0d112f1741ef13e13825f0e20000a40a503326415c0b11f221d0a122d11d0e212111c1b81750bc0ba1941c50cb11c0000a50a417604700f1271b50ec0aa0f018116e03315c0b117021d0a60b90e21d117523e13e01c0cb1d716e0000a40fd0fc0ca10c10d17021d0a122d0a60b90e211e1b316e17523e0bc0ba0ed0cc0cb12f1631ef07713802c06d16e0000a50a416d22321f0b911e1841be0ed0ca2211850d10ca0000a50a41820a60b81ba1b912812515c10d16d2252240ec0f411e18423c1bb13e04c0c31d70ec0000fa0fb0f915c2161b500008d0a40a50c60b41850d12261b50fd0fc12710d22216c2210ed1841bc1820a60c81c01bb11e1270000a508d0a40aa0f01bc1812170bc08f1bc0000a508d0a4,
0xc50cb1d212100012110f2231210002661c810e11621f1c80000ba0bf1df0bf0001c61c51c80cb1c800012811721321300025f1ba10311a1172131ba0000a408d08f08f0000a51eb0a50000a51ea1ea0000a51e91e90000a51e81e80000a51e61e60000a41d71d70000a41d61d60000a41d21d20000a51c01c00000a51bf1bf0000a51be1be0000a51bd1bd0000a51921920000a51901900000a41851850000a41841840000a40a51831830000a40a51821820000a40a51811810000a517f17f0000a517d17d0000a516c16c0000a40a51651650000a515d15d0000a415a15a00008d0b70b700008d0b60b600008d0b50b500008d0b40b400008d0b30b300008d0b20b20000a50a41b50e21820a60cd1d817513003315c0b103d2400ea25c11c23b2430f11ba0a111d12904c15c0000a50a41810bb1ba11d1042122400000a50a40fd0fc16d0f40f113e0ea1810bb1ba14e2401a007705f05c1301041fd13000023f08014b24d1a01301a000014e07523f14e00011c07523d24113e13e000240,
0xbc1c70bf0000af23402f1321a203302612b00f2600fb0f92162110981fe1a30ea0df24f0ea0001812480bf0801c61a31e30a61220bc1c71a30000af23402f0fa0fc2601b81be12b00512a10c24d2462171810bc0bb0ba1ee17b1ef0b91531a21a200002f0af23413213c0330fa0fc26009a1b81be00510124d2462171810bc0bb0ba1ef0751531a31320000ea0df0e721721700023402f02f0002340af0af00023415a23400015a0ab0ad0951730920a808e13415a00013418307904f19213400016e0b519219200013513f00a0472410d11920b41d70eb0f00ea18223d0a613213c07005f0330b103d1fc1c60c21e01db0b81920001251041fc1fc0000fa0fd05f05f00018123f14e0bc01c1d623d0a60ed0eb1611ba1900660fa0fb0f90c21c621612812505c0eb00015c13513c00f23d0ea0ed18123f1430bf01312120225f10321311721213500025f26610625f00020211e11d2232250aa20200021f2200eb0fe12824120214c2020000fd1e20132200130001c60a61820aa1c81211c5,
0x22c0001c02210a60ed1821840b90c61bc1c00001c60fc21522222c10d22c00002f2340af03302612e12b13c00f2600f909816921105e0ed24f1840df0b91811c60c11c60002340af02f04c20003312e12b13c00f2601620f91280981692111fd0ed24f1840df0b91811610c80aa18220000002f0af2340fa0fc26021500512a10424c24d20015320000002f2340af1290fb11e26026712b00512a13803324624c09a0fc14b10310421726518104c0c11ec04c0000ea21f0ea00002f0af2340bf0fa0fd0fc26012b00512a00a24609a24d10310421718102b16015305c07720011e21f0aa1820a60bb1ed1b71b20c021f00021f22d10d21f00002f2002010aa20000002f1600d10bd11e2001640aa0b40bc1822011851b70a60750c21ed1600000af04c1f10ce10d22d0aa1820a60cd0bd1b90bd00002f2201bd0ed0cc0ce1ed1840c00ce0000af02f26515313802b26711e02b00002f2340af03302612e12b13c00f2600fb0f92162110981691fe1281251fd0ed24f0df1812480bf0801e30b8,
0x750801822572671e60ed0f41080c81fb22b17d04b10e0d11fa16100023402f00512a17f25624d0b70aa18207d0a60751e90b70000af23402f1830b70b20b61690f926000512a1ea1de0a61820a50aa0752550a50002340af0981691690001b204f0251830b70b200a0250000af23400a0f909816900a00023402f0af26012b00512a00a03317b1d90fd0fc08f21b0f70e824500a00002f0af23422c1830b70b20b61880d21850b300f0330fa0fd0fc2601bf00512a21e09a1d91dd11e10308f26714b2440e610d16c1bd0e70c71811b20ba1b200016a2180ba0e61810e600002f2340af12b00f2601790f909800f0000af23402f1bf1b01010f91ca2600c50051a41bf0002340af02f0fb26012b00512a0331de1d91dd0fc15308f21e21c21a0aa11b1822670c914b1812590e721e0000e108f1810ba08f00007922c22c00022c0b70b20b618822c0000af02f2340ea0b50b31850d120022c0fb0fe26012b00512a03324624d24c0fc1531c010c10d2171810c80c11821ef0aa0bc22d1b611b,
0xa80a70070ab1650a80000ad0a80a80000ad0a70a70000ad0910ad0000ad0070070000ad0ab0ab0002340af0960ad0920ad00002f0af0920a70a91f60920000920a808e0f009200002f2340af02515d0a507904f0b72600fa0fb0f91060330981fe21621116902612e0b20b81820aa0f018101a0801e80b50b30c11850bc1c70d11222150f000002f0a60b81e91610801e42480b50e717d0b800002f0aa0f018101a0bc08014c1e10bc0000af02f1611e90aa]

def Θ7 : ∀ v, v < 24 → (Tm 0xc13).testBit v = true → v < 5 ∨ (7 ≤ v ∧ (0xc13 : Nat).testBit (v - 7) = true) := by decide
def Θ8 : ∀ v, v < 24 → (Rm 0xc13).testBit v = true → 5 ≤ v ∧ ¬ (7 ≤ v ∧ (0xc13 : Nat).testBit (v - 7) = true) := by decide
def ψ4 : α4 0xc13 ε9 δ1 δ2 η0 = true := by decide +kernel
def ψ5 : τ 12 12 4095 255 811 47 (Θ ξ6 ε9 δ1 δ2 η0) (Φ ε9 δ1 δ2 η0) ν4 = true := by
  decide +kernel

-- params: depth 12 tokBits 12 tokMask 4095 perChunkM1 255 steps 1066 chainFuel 46 nfixed 1179
def ν5 : Nat := 0x1000000000000001001151556000000000000000000000000000000000000000000000000000000000000088c00000000000000000000000000000000000008000000000000000800000808880000fffffffffffffffffffffffffffffffffff
def δ3 : List Nat := [0x7,0xb,0x13,0xd,0x15,0x19,0x182,0x8082,0x184,0x8084,0x1104,0x88004,0x188,0x8088,0x1108,0x88008,0x1110,0x88010]
def β4 : List Nat := []
def β5 : List Nat := [0xa82,0x400282,0x100882,0x110082,0x500082,0xc00082,0x40602,0x22202,0x60202,0x1c02,0x80c02,0x5402,0x44402,0x804402,0xc0402,0x880402,0x3802,0x7002,0x203002,0x15002,0x301002,0x406002,0x222002,0x602002,0x54002,0x444002,0x70002,0xe0002,0x2a0002,0x1c0002,0x380002,0xa80002,0x400284,0x100884,0x110084,0x500084,0xc00084,0x704,0x20304,0x800504,0x30104,0x220104,0xa00104,0x2a04,0x402204,0x440204,0x1c04,0x80c04,0x5404,0x44404,0x804404,0xc0404,0x880404,0x3804,0xa804,0x180804,0x7004,0x203004,0x15004,0x301004,0xe004,0x406004,0x2a004,0x602004,0x1c004,0x80c004,0x54004,0x444004,0xc04004,0x150004,0xe0004,0x2a0004,0x1c0004,0x540004,0x380004,0xa80004,0x700004,0x708,0x20308,0x800508,0x30108,0x220108,0xa00108,0xe08,0x40608,0x2a08,0x22208,0x402208,0x60208,0x440208,0x80c08,0x5408,0x44408,0x804408,0xc0408,0x880408,0x3808,0x101808,0xa808,0x180808,0x7008,0x203008,0x15008,0x111008,0x301008,0xe008,0x406008,0x2a008,0x222008,0x602008,0x1c008,0x80c008,0x54008,0x444008,0xc04008,0x38008,0x70008,0x150008,0xe0008,0x2a0008,0x1c0008,0x540008,0x380008,0x700008,0xe00008,0x20310,0x800510,0x30110,0x220110,0xa00110,0xe10,0x40610,0x22210,0x402210,0x60210,0x440210,0x1c10,0x80c10,0x5410,0x44410,0x804410,0xc0410,0x880410,0x3810,0x101810,0xa810,0x180810,0x7010,0x203010,0x15010,0x111010,0x301010,0xe010,0x406010,0x2a010,0x222010,0x602010,0x1c010,0x80c010,0x54010,0x444010,0xc04010,0x38010,0x70010,0x150010,0xe0010,0x2a0010,0x1c0010,0x540010,0x380010,0xa80010,0x700010,0xe00010]
def δ4 : List Nat := [0x9e,0x11e,0x21e,0x41e,0x101e,0x401e,0x801e,0x1001e,0x40001e,0x80001e,0x810e,0x120e,0x420e,0x820e,0x840e,0x900e,0x80100e,0x80200e,0x10800e,0x20800e,0x81000e,0x916,0x2116,0x4116,0x8116,0x80116,0x8216,0x200216,0x800216,0x8416,0x10416,0x400416,0x4816,0x40816,0x9016,0x401016,0x802016,0x48016,0x208016,0x90016,0x420016,0x840016,0x900016,0x4906,0x48106,0x108106,0x408106,0x9206,0x81206,0x801206,0x104206,0x204206,0x108206,0x208206,0x810206,0x900206,0x12406,0x102406,0x108406,0x208406,0x408406,0x410406,0x120406,0x420406,0x24806,0x204806,0x210806,0x410806,0x420806,0x840806,0x49006,0x409006,0x421006,0x821006,0x481006,0x842006,0x124006,0x248006,0x490006,0x920006,0x91a,0x211a,0x411a,0x811a,0x4011a,0x8011a,0x10011a,0x40011a,0x1021a,0x20021a,0x80021a,0x40041a,0x1081a,0x2081a,0x40101a,0x9001a,0x490a,0x4090a,0x40090a,0x4210a,0x8210a,0x10210a,0x8410a,0x10410a,0x4810a,0x10810a,0x40810a,0x48010a,0x920a,0x80120a,0x8420a,0x10420a,0x20420a,0x10820a,0x20820a,0x1240a,0x10240a,0x10840a,0x20840a,0x40840a,0x41040a,0x42040a,0x20480a,0x21080a,0x41080a,0x42080a,0x24080a,0x4900a,0x40900a,0x42100a,0x48100a,0x9200a,0x81200a,0x90200a,0x24800a,0x49000a,0x4912,0x40912,0x400912,0x42112,0x82112,0x102112,0x84112,0x104112,0x48112,0x108112,0x408112,0x480112,0x9212,0x801212,0x204212,0x208212,0x90212,0x210212,0x810212,0x900212,0x12412,0x208412,0x210412,0x410412,0x420412,0x210812,0x410812,0x840812,0x421012,0x841012,0x481012,0x812012,0x248012,0x490012,0x920012,0x49c,0x109c,0x209c,0x409c,0x2009c,0x4009c,0x8009c,0x20009c,0x1021c,0x10021c,0x80021c,0x80081c,0x80101c,0x90001c,0x248c,0x2048c,0x20048c,0x2108c,0x4108c,0x8108c,0x4208c,0x8208c,0x2408c,0x8408c,0x20408c,0x24008c,0x920c,0x8120c,0x80120c,0x8420c,0x20420c,0x10820c,0x20820c,0x21020c,0x81020c,0x90020c,0x1240c,0x10840c,0x20840c,0x40840c,0x41040c,0x2480c,0x20480c,0x81080c,0x42080c,0x82080c,0x84080c,0x4900c,0x40900c,0x42100c,0x82100c,0x84100c,0x48100c,0x9200c,0x81200c,0x84200c,0x90200c,0x12400c,0x24800c,0x49000c,0x92000c,0x2494,0x20494,0x21094,0x41094,0x81094,0x42094,0x82094,0x24094,0x84094,0x204094,0x240094,0x4914,0x40914,0x400914,0x42114,0x82114,0x102114,0x84114,0x104114,0x480114,0x9214,0x81214,0x801214,0x84214,0x104214,0x204214,0x108214,0x208214,0x90214,0x210214,0x810214,0x900214,0x12414,0x102414,0x108414,0x408414,0x210414,0x410414,0x210814,0x410814,0x810814,0x420814,0x820814,0x409014,0x812014,0x902014,0x248014,0x490014,0x920014,0x2498,0x20498,0x200498,0x21098,0x41098,0x81098,0x42098,0x82098,0x24098,0x84098,0x204098,0x240098,0x4918,0x40918,0x400918,0x42118,0x82118,0x102118,0x84118,0x104118,0x480118,0x801218,0x104218,0x204218,0x208218,0x90218,0x210218,0x810218,0x900218,0x208418,0x410418,0x420418,0x210818,0x240818,0x840818,0x812018,0x902018,0x490018,0x920018]
def κ4 : List Nat := [
0x5a05b0d30d300004d0660680d20d200004204d04e0d10d10000370410420d00d000003f0710750cf0cf00002c03f0410ce0ce0000620700780cd0cd0000340620660cc0cc00001c0700710cb0cb0000540610690ca0ca00001b02a02c0c90c90000150610620c80c800001501b01c0c70c700000f0140150c60c600004607c0850c50c500003b04604e0c40c400001907c0800c30c300001903b03f0c20c200000e01901b0c10c100000a0460470c00c000000a00e00f0bf0bf00003003a0420be0be0000120300340bd0bd00000603a03b0bc0bc00006a0790880bb0bb00004f06a0770ba0ba00002504f0580b90b900000704f0530b80b800000206a06c0b70b70000020070090b60b600004b0b50b500000c0b400c00004b0b30b300000c0b20b200001d0b101d0000010b00b000004b0af0af00000c0ae0ae00001d0ad0ad0000010ac0ac00001d0ab0ab0000010aa0aa00008b08c0a90a900008a08c0a808a00008a08b0a70a700008908c0a60a600008908b0a50a500008908a0a40a4,
0xfe0fe00004d0660680fd0fd00004204d04e0fc0fc00004105805a0fb0fb0000710800880fa0fa00003f0710750f90f900002c03f0410f80f80000240800810f70f700002402c02d0f60f60000620700780f50f50000230340360f40f400001c0700710f30f300001c0230240f20f20000540610690f10f100001b02a02c0f00f00000150610620ef0ef00001501b01c0ee0ee00004705305b0ed0ed0000140210230ec0ec00000f0140150eb0eb00004607c0850ea0ea00003b04604e0e90e900001907c0800e80e800001903b03f0e70e700000e01901b0e60e600000a0460470e50e500000a00e00f0e40e400003a06c0750e30e300001206c0700e20e20000090120140e10e100005d07a0870e00e000002f05d0660df0df00002602f0370de0de00000507a07c0dd0dd00000302f0300dc0dc0000030050060db0db00006a0790880da07900004f06a0770d904f00002504f0580d802500000704f0530d700700000206a06c0d60d60000680850870d50d500005b0680690d40d400004e,
0x7108008812812800003f07107512712700002c03f04112612600002408008112512500002402c02d12412400006207007812312300003406206612212200002303403612112100001c07007112012000001c02302411f11f00005406106911e11e00002a05405811d11d00001b02a02c11c11c00001506106211b11b00001501b01c11a11a00004705305b11911900001402102311811800000f05305411711700000f01401511611600004607c08511511500003b04604e11411400001907c08011311300001903b03f11211200000e01901b11111100000a04604711011000003a06c07510f10f00003003a04210e10e00001206c07010d10d00001203003410c10c00000901201410b10b00000603a03b10a10a00000600900a10910900005d07a08710810800002f05d06610710700002602f03710610600000507a07c10510500000302f03010410400000300500610310300006907707810210200006808508710110100005b06806910010000005a0750770ff0ff00004e05a05b,
0x2c02d15315300006207007815207000003406206615115100002303403615015000001c07007114f01c00001c02302414e14e00005406106914d05400002a05405814c02a00001b02a02c14b14b00001506106214a01500001501b01c14914900004705305b14804700001402102314714700000f05305414600f00000f01401514514500004607c08514404600003b04604e14303b00001907c08014201900001903b03f14114100000e01901b14000e00000a04604713f00a00000a00e00f13e13e00003a06c07513d13d00003003a04213c13c00001206c07013b13b00001203003413a13a00000603a03b13913900000600900a13800900005d07a08713713700002f05d06613602f00002602f03713502600000507a07c13400500000302f03013313300007808708813213200006907707813113100005b06806913013000005a07507712f12f00004e05a05b12e12e00004d06606812d12d00004204d04e12c12c00004105805a12b12b00003704104212a12a00002d036037129129,
0xa70821771770000a40a50a70641761760000a40a50a70571751750000a40a50a707f1741740000a40a50a707e1731730000a40a50a70221721720000a40a50a70201711710000a40a50a701f1701700000a40a50a701816f16f0000a40a50a700d16e16e0000a40a50a701e16d16d0000a40a50a60a708a0a916c16c0000a40a50a60a708a0a916b16b0000a40a50a60a708a0a916a16a0000a40a50a60a708a0a91691690000a40a50a60a708a0a91681680000a40a50a60a708a0a91671670000a40a50a60a708a0a91661660000a40a50a60a708a0a91651650000a40a50a60a708a0a91641640000a40a50a60a708a0a916316300007808708816208700006907707816107700006808508716008500005b06806915f15f00005a07507715e07500004e05a05b15d04e00004d06606815c06600004204d04e15b15b00004105805a15a15a00003704104215915900002d03603715803600007108008815708000003f07107515615600002c03f04115502c000024080081154154000024,
0x19c0000a401302802b19b19b0000a405107b08619a19a0000a402707b0821991990000a401f05e0641981980000a401f0510571971970000a401805e0631961960000a40180510561951950000a400d07b07e1941940000a400d0450481931930000a400d01f0221921920000a401e06b0721911910000a401e0500571901900000a401e03904018f18f0000a400801701a18e18e0000a40a608a08618d18d0000a40a608a08418c18c0000a40a608a07418b18b0000a40a608a04c18a18a0000a40a608a0641891890000a40a608a0401881880000a40a608a07f1871870000a40a608a06f1861860000a40a608a0221851850000a40a608a03c1841840000a40a608a01a1831830000a40a608a06d1821820000a40a608a0281811810000a40a608a0201801800000a40a608a07b17f17f0000a40a608a05e17e17e0000a40a608a01f17d17d0000a40a608a04417c17c0000a40a608a01e17b17b0000a40a608a01717a17a0000a40a608a0111791790000a40a608a0081781780000a40a5,
0xa60a90321c01c00000a50a60a90291bf1bf0000a50a60a906d1be1be0000a50a60a907b1bd1bd0000a50a60a905e1bc1bc0000a50a60a90271bb1bb0000a50a60a906b1ba1ba0000a50a60a90501b91b90000a50a60a90441b81b80000a50a60a90391b71b70000a50a60a901e1b61b60000a50a60a90171b51b50000a50a60a90111b41b40000a50a60a90081b31b30000a40590830861b21b20000a404c0730761b11b10000a40400640671b01b00000a40350560591af1af0000a403e07f0841ae1ae0000a404806f0761ad1ad0000a403307e0831ac1ac0000a403306f0741ab1ab0000a402206f0721aa1aa0000a402203d0401a91a90000a403c07d0841a81a80000a403206e0741a71a70000a402906e0731a61a60000a40290600651a51a50000a401a0600631a41a40000a401a0320351a31a30000a403106d0741a21a20000a40310520591a11a10000a402806d0731a01a00000a402006d07219f19f0000a402005f06419e19e0000a402005205719d19d0000a401305205519c,
0x1e51e50000a503306f0741e41e40000a502206f0721e31e30000a502203d0401e21e20000a503c0600671e11e10000a503206e0741e01e00000a502906e0731df1df0000a50290600651de1de0000a501a0600631dd1dd0000a503106d0741dc1dc0000a502806d0731db1db0000a502006d0721da1da0000a502005f0641d91d90000a50200520571d81d80000a50130520551d71d70000a501302802b1d61d60000a501f05e0641d51d50000a501f0510571d41d40000a501805e0631d31d30000a50180510561d21d20000a501804504a1d11d10000a500d07b07e1d01d00000a500d01f0221cf1cf0000a504406b0761ce1ce0000a501e06b0721cd1cd0000a501e0500571cc1cc0000a501e0390401cb1cb0000a50170500561ca1ca0000a501704404a1c91c90000a50110500551c81c80000a50110440491c71c70000a501103903e1c61c60000a500806b06e1c51c50000a500803903c1c41c40000a500801701a1c31c30000a50a60a904c1c21c20000a50a60a906f1c11c10000a5,
0xa604806f0762092090000a603d07e0842082080000a603306f0742072070000a603c07d0842062060000a602906e0732052050000a60290600652042040000a603106d0742032030000a602806d0732022020000a602805f0652012010000a602005f0642002000000a601302802b1ff1ff0000a605107b0861fe1fe0000a602707b0821fd1fd0000a602705e0651fc1fc0000a602704504c1fb1fb0000a601f05e0641fa1fa0000a601805e0631f91f90000a600d07b07e1f81f80000a600d01f0221f71f70000a604406b0761f61f60000a601e06b0721f501e0000a601e0500571f41f40000a601e0390401f31f30000a60170500561f21f20000a601704404a1f11f10000a60110500551f01f00000a60110440491ef1ef0000a601103903e1ee1ee0000a600806b06e1ed1ed0000a600803903c1ec1ec0000a600801701a1eb1eb0000a504c0730761ea1ea0000a50400640671e91e90000a505507f0861e81e80000a502b07f0821e71e70000a502b04904c1e61e60000a504806f076,
0x6422e22e0000a701f05105722d22d0000a701805e06322c22c0000a701804504a22b22b0000a700d07b07e22a22a0000a700d0450482292290000a700d01f0222282280000a703805c0672272270000a701605c0632262260000a701604304a2252250000a701602e0352242240000a70100430492232230000a701003803e2222220000a700b0430482212210000a700b03803d2202200000a700b02e03321f21f0000a700405c05f21e21e0000a700402e03121d21d0000a700401001321c21c0000a708a0a908621b21b0000a708a0a907e21a21a0000a708a0a907d2192190000a708a0a907b2182180000a708a0a90512172170000a708a0a90272162160000a708a0a905c2152150000a708a0a90432142140000a708a0a90382132130000a708a0a902e2122120000a708a0a90162112110000a708a0a90102102100000a708a0a900b20f20f0000a708a0a900420e20e0000a605908308620d20d0000a604c07307620c20c0000a604006406720b20b0000a602b07f08220a20a000,
0x8a01602e03525225200008a01004304925125100008a01003803e25025000008a00b04304824f24f00008a00b03803d24e24e00008a00b02e03324d24d00008a00402e03124c24c00008a00401001324b24b0000a705908308624a0a70000a704c0730762492490000a70400640672482480000a70350560592472470000a705507f0862462460000a703e07f0842452450000a702b07f0822442440000a702b04904c2432430000a704806f0762422420000a703d07e0842412410000a703307e0832402400000a703306f07423f23f0000a702206f07223e23e0000a702203d04023d23d0000a703c07d08423c23c0000a703207d08323b23b0000a703206e07423a23a0000a702907d0822392390000a701a0600632382380000a701a0320352372370000a702806d0732362360000a702006d0722352350000a702005f0642342340000a70200520572332330000a701302802b2322320000a705107b0862312310000a702707b0822302300000a702705e06522f22f0000a701f05e,
0x7f08227727700008a02206f07227607200008a03207d08327527500008a03206e07427427400008a02907d08227327300008a02906e07327227200008a02906006527127100008a02806d07327027000008a02805f06526f26f00008a02006d07226e26e00008a02005205726d05700008a01305205526c26c00008a01302802b26b26b00008a05107b08626a26a00008a02707b08226926900008a02705e06526826800008a02704504c26726700008a01f05e06426626600008a01f05105726526500008a01805e06326426400008a01805105626326300008a01804504a26226200008a00d07b07e26126100008a00d04504826026000008a00d01f02225f25f00008a04406b07625e25e00008a01705005625d25d00008a01704404a25c25c00008a01105005525b25b00008a01104404925a25a00008a01103903e25925900008a00806b06e25825800008a00803903c25725700008a00801701a25625600008a03805c06725525500008a01605c06325425400008a01604304a253253,
0x290000a903106d07429b0740000a902806d07329a0280000a902005f06429905f0000a905107b08629807b0000a902707b0822972970000a902705e06529605e0000a902704504c2952950000a901f05e06429401f0000a901805e0632930180000a90180510562920560000a900d07b07e29107e0000a904406b07629006b0000a901705005628f0170000a901704404a28e04a0000a901105005528d28d0000a901104404928c28c0000a901103903e28b03e0000a900806b06e28a06e0000a900803903c2892890000a900801701a28801a0000a903805c06728705c0000a901605c0632860160000a901604304a2852850000a901602e0352842840000a90100430492832830000a901003803e2822820000a900b0430482812810000a900b03803d28003d0000a900b02e03327f0330000a900405c05f27e27e0000a900402e03127d27d0000a900401001327c01300008a05908308627b27b00008a04c07307627a27a00008a04006406727927900008a05507f08627827800008a02b,
0x190de2852541240fa23603c00001528311f1682850dd01920e16800010810721f0dc09522822a0af0f40f725125314908200009416429f00017223e1021900df21f10c2280db19d0bf0c11eb2a00000ef0f523e0af0f22531a80002a00ac0ad17b1542850b31a81900ba16b1f61da1e30d30c118f1680f916800004f19125e23e2350fe0e618f17a0cf1a80001a82a02a00002a005520f0ae0941642a00000150541f41f01540cb1f20550001ba01e0941540ae28520f0b30150541e304c2a00000ba0b81ba1a809420f0ae1a800027e0160192a100008701516b01e1f61ed1540d313e21120e1be0e70f30c51a82510e51a800008d1631630001f21f00c704c0000bf0c11c30730000ac08d1640aa0830000940dd0e021e21e0000942150e008600004608527e0a900006b28508005900000513727e1370000a90590830862a22a20000a904c0730762a10760000a905507f0862a007f0000a902b07f08229f02b0000a903c07d08429e07d0000a903c06006729d29d0000a902906006529c,
0x15105e05c02c0310000b70cb0cd1d329c00001e0ba1f404704e06e1f312f0cf1ca06500006001e0ba1f404704e15f29d29d00001c15603e0600002110172850e704e2130670000ba0d31ce01900009909b1680002a11d803c16812d11b2121b41502a10001d90160150541ef1f00d41680000b91d811e11712e11d1cb0ce1f205400f02a0291d800000e14914b0131ff11b0b927e1f00542a100022622422512d16b00011a11c1d603c00021f22122012c0840001961980f21d200007929f20e0dd29f0000ac0ad04f2781900f50d41760740000bb1f61be0c51be00029f2140ae03c08401528311f12128521f00e14b0df0dc0de0fc20e0740280952200dd12b26922a27713c10822c0f316b0bb0b70ba19918c1d20ce18c00008421e0dd0e010720e21f00e0de2852541240fa23608400008428500e27e20e1080db29e08400016803c0842a128510801929e20e0db03c00012511f12428307614502a29e0db0dc21c0e10e216b2740ba1501f408400009522a29e00021e0dd0e010720e21f,
0xd122121f1a20e510e1a71bb0b61a20000511a02551002232210f21171aa1c80c70510000e70f81a01a00000f91022550510000d30191c712f10f1320c70640202230af19f0fa0f92462551000640000f30f219f0200000dd0db0e71652312550be0df1021ab06400004e15b03b1f401711e1312211ce0af0d41890df10024c2650db2990000ba0cf1f41f304e29a0000670cb0cf1c606700001e0700160670670000671f404e1f32130c20ce0f90e70f81a00670000b906711e1312212200190af0f91c61aa0c706700006701704e1f32130c20f90f81a006700004a0b31b614715001a28411912c12d0171cc1cb0160ba0d30771f629d00014e01c1491b601e20f0b30ba29b0cb0cf1c81c611706512f06b29b0001ca1c911e1171c30c029b29d06529b00024f06b0af12f07206d2272220f529b0000e90fe19d06d0001b421003e0cb1b51ca14102c0131091c30c629d2830b31151b615402b16c11d0e01722260f21090000b529d29d00009929c1651c61c81b40dc0cf1b514920f24d11d,
0x1f613006013d1f10c729b0f30f50e22632270ff28d0000511b42101090510002002830b31091cd13228d1cc1a211410f01309909b1090001cb03e0d30751f61a200012e1301191cb06429b0c70c61c31320000671aa0d10af1ad29b0000f30f52260640001aa1ab0f40670001d51650cc0c80dc0e21ab0310000bb0b70ba1cc12e1301090311090000b51b60b32002000000670b70ba0cb0cd1f41c904e15f03e1f31fa0c409920010a09d20000001e0642990671f31562111b50f20c71aa0670000d30d10c41f404e15f0672250f20201aa0e70c70c824e1b520000e0670000af06d19f1aa2550e50c60df1a70670001c90c71aa1ad0af2990000f30f50e22112252261560600af1f306415f28d1f41310190640002662550990fc10e22406400029b2111b529d0b51b60b306729a01e07013b0162991f30c20ce0641f404701a0511a20f30fa0f922325524e0af0df02a19d0db17d0b60be2041b20d51ce12f1322460510001a025524e0df02a1a20c71ab0bd0cc1fa1a20001c81c711e12b,
0x14e1472140af1a20c71aa0f30f50e22541920700b61ed28c0001f21eb0b81a20001b42101a21b40001a228c0b51af03e04e03b0131111122212200af0fe0e90571a200003e1f31121270131681ce10e0d10c41dc03e0000b70ba0cd1f404e15f03e1fa11209909d0131af0000b31b60b51af0bb0b70ba0cb0cd1cc12e1301191cb03e1a21f115414101311511116c20f0dd0e02151d20540dc1fe24c13c1a20000d10c41d911511120f1a21f215420d1fe13c1a20001a20541732150e01a20001cd1271281cb03e28d1cc13011920306007515a1f60d10c41af1411a229b0f30f50e22622270af06d1af0000c80c61d91b311100f20f1a20000132021110ce20f22000f1af1b30c61af00013913d13c1f60d10c42032030001a20d10c410915315406014102b20211c0ce2201af0c80c61a41820dd0db26a2690fb0600000f30f51a41760ec1a400029b1720f30ff0f41af1af00004c29b0f30f50e22622270af06d1090001f60601f104c0c229b0f30f50e22622270af06d1a20001a20d328d,
0xf618900018914e14719e1eb0b81890001b60b31252230af0721490151451891eb0e00c61941730db11121c1890000b514e1471f11f21eb0c00c619e0af25324f0f602a27a19e0001920db21c19e1111130e017319e0002070bb0b70ba0cb0cd1d21d90600600000600b514e14715020d1eb0c61920dc0e12740600001b61f428c0b306006000001c07013b1f91d90000f40f20601490152521f913a0600000721490151451f91891eb13a0e00df0c62741940e128c0000f50e21d21d20000af0f421424d15f13a1fa06000020706020700006014e01c01e0600001d928c06001e13b07503e1f30c629b0600000b514720d1aa0c70c61eb0600000af0f225320d00007001501e1861470c61ed28c0000f30e21af15f07025301e0af1471ed0b60c61921d90001d90b514e14715028c1a20b30c71cd1271cb29b1af0700151f62070d120700001e1f401c07013b0b81af03e1d900003e0f40ec1a70bd0cc1fa03e0001aa0c70c81eb1f91891450bd0df25f1a70e103e0000f30f52541af0000b5,
0x1110c720f1eb1451ab0000cc1d91fa0cb0c70b515017e0db0dc19e21c2522121aa1ab1131120f70f60af2441ad1290d11cb17e00019217e0af0df2231932532120b312c1cb2220d10f91ab17e0000cd0cc0c818619e1921940af0d51930cc0000db0e321c22211219e0001921940e00f72541940001aa1ab0af0df0dc2231932150b30d41301cc1860002071891890001890cd01e1ba0b514e1271f62220d428c19e1861890000ff0f90e32531970af28c00018928c0cb01e1ba0b514e1471271ed2220b80ff0f90e32531970af18900028c2432221950ba01e1ed14728c00011212712621c1ba0dd0db0bb0ba19a1021961980f60af24424312512e1cc2430000b80c619522211212721c1ba0dd0db0bb19428c0000ff0f90e319519500019e1891890000b60b71ed01e1472070000cd0cc0c801e1ab1aa1860b514e1470de0af1a227a02a1860000cb0c701e1ba1aa0b514e1471270af1f61ed2222142530c00b31a01cb0ce19e0001890bb01e0b514e1471a21eb0c61aa1860af02a25327a,
0xd31d61c61121ab0001b60b51471501291ab2542520df12900007001520712924d0df0dc0fc1981922220ca1271cc06b12e1290001f92231c71751ab0db0e92221271cd06b0bb0b70ba1ae19a0cf1001a22550751ab00021c1111131122201741cb0fe0c50d319c1ab0000dd0e00fa21c21511111222023e1cb0fe1310d31751750001f90dd0e021c2151101301b31c80b81f90000af2231290b31490151451b60b52530f71f90cb0001f90bb0ba1741cc11312e21c2220e71f90001cd1271282221cb1740f90e721c1102891b32030b61ce1f91f10d51f90000c20ce1a01ce0000601ce06000018901c07013b17e0b60b70bd1ab0cc1eb1b30c70cb1ce0af2230b31101b61cd21c0b51272532220e71ce0001aa1ad0f90ff2542630e00df02a0751ac2521ec1500ce1b62040b31250d52461ce13112705c1ce0002221a91121271260bc0ce1db1ad00020f11111c21c1290af0e91a92220bc0ce1271db0cb00022324f0b30b51b61290001471451b625f0b30af2230cc0000db0dc19e21c1ab,
0x842a100020f24d24f11711e0df0fc06e2271271ba0001f61ba1ed1271310c01c60d119501524d24f0df06d2271950001af21518b0df1950000ba0b81ed12d00013b09913a09d20720e27d0dd0db10e1c61950b512d0ba0d31f609d0001c819712d27e01520f24f1170fe0ed23c12d00012d13106b12d0001b601e1240bb0ba0cf1e81f419501502a27e02813119500020f24d07211e0df19522719500014e01c14907220701e20f0f50e217d0bb0ba11109913a09d1e819727d11e0ff10e22729f0000cb29f0cb00019c14e01c1491b607220701e20f12519e17d0bb11109909d17429f29f0001290b31241252231c719c19c0001880a31122221c60e70fe0c40d319c19c00021c0dd0db0e92441742220de0bb0d50c51271ab1db1ba1c807013b0cc0a31501fa0b61eb1ad0c90a300024d21210e09b22a0a31170a300018815101525220f0de1112322440dd1880002540e00df1001742520bb0d50c515013a01e1fa0b61ab1f419d06d0750db0e52221880cc1831121270ce1db1880000b9,
0x17112e0e721311c00011c1710e71ab03c1d623d12611c0000c10c21aa1c60ba12e1c811c00011c1f10720c10c21aa1c60ba12e1c80720001710e91ab03c1d623d1260720001c721411c10e00010e11c12412623d1c60e90c417111c0001e71c810e1d606d1ab1eb1a20b60751d92550d20d50e00df1001b210e0000c90ce1a91ab0000c00c40c51eb1b31c60c11171aa1a90b70e90fc1d021d10e10e0000b80b91ab1eb1e70c31e70001b60b31241c70d10d10000d11c80b91ab1e70c50d10000d114520f25f11e0db0dc27e21d16810e1c605c0d30751f40d10000d10b80b91ab1eb1e70c30d10001f40751f30d10c41d60ce1eb0b617d0db0dc21d20e1a116810e21305c0fe0fb1312490d10002072a11b601e17d0b31240ba0db0dc0e20e11c71c81f426e21d07202a16810e0151452721c60d10c41a10fb22011711e0292070000b514715012d1c81950bb1ba0151af2a12a10002a106e06b1192a10001271311c62150cf0e00df1eb1a21f125227402a0c00d11b20ed21427a0b32a10f8,
0x4c23d05402a12612e05107625007528c0000af20d2511220001490151451501990af22111912e06e1cb2890cf0751a21990002a023e17225421528c0fa13012225506b2120750dc0de1f21990c919900020d1af23e0510000510600600001b40600600000600cb0600000cb1c80cb0002a10af0f40f20ec21914e01c14901e20f24f24d0ba15b1c81f411704728906e1271c800020d2520b515115b1b62541f30b31250e01c72210d31111c81f411711e0472190a921900029f1281251131cd1b60b70ba0b514e1472a11c80701af23523e0db11711e1971921b32151000bf21424f1d803c2a100029f19529f00020711111220f1c62200151451af1e71b623e1720b515009d12d1c81951310cf21505c1eb1a20df0bf15a25206d0f827a1950000b31241c72211e70c406d1e700009d1c72140d30c406d09d0000b31101721b32890b80bf07506d1f22531ce09d0001ce0cf1ce00009d2070701af11c2070000d10b514711c11c00010e0b311c11c00007225311c1eb1a21f10b80c00751c8,
0x20e24b21f0e20e11a62161141322200e00f82261a60001b82950d312a1cb21600011511016c07b1c30c31321ff1320002280af2512670f40f216b0840e00fb26a16b0000b31211b821428521f14b0df0dc0de0fc21621516522012b0540b61b92170b90d40ed1a52170000550b312111821406b28521f0af14b1560df0dc0de0fc25521307728c0ba0b81c50550001f01b912b16a1ab1c30b60c619228c0001b61cd0bb0b70ba1cc1bd28c15405905513001605500000e13e04a01a1191bd0001bd23e28c25124b0e90dd0db23d25017f17010a13c10c27d28c0000f30640f50e221113019819706b0cd0ff1561f025505428c0000af2512210f40f212e16b2241cb0e010c0cf16c16f1150db20e1bd00011a12011f20f1cd1b60bb0b70ba0b51cc19928c15315400e1bd11a0000a20af2510f421f10c0991651bd0db11320e1bd00023e0760f50e21981971700cd0ff10c10b1f023d21f05400f1120de0a22680a200025124b0e90dd0db23d25017017f11210c13c27d07600012223e17228c,
0xf1b30670000b501921527e0e00df21222415b05c1f306510a0800990670db24b0f21800c40c21c92120001652690b60b70be0bc0f80f61c31ab2501ff0f50670c70670000540850661f42120ba0b80b90dc0de01e1c51c315610d1f30990c22691810dd01900004a28401606604a00020f1a11a10001a10b51b60b312111822121f0af0df0dc0de0fc22006501928406615b2791a100000e14b1562551f325005428c0ba0b80b90190d31c31230c20641ff29901900005510d1230992171b60181cc1bd12f1cb22005614b1542702260e00df1a116b0640e32512280af1a10000bb0b729c1fd1651fe1ef1870d00db00f0c40e11a12730fb1a100016b05400f05c1561ed1f60b60c01651820db16b00016b1f00db24b29b0e10310c70c60bd1a316b0000e70f90f826b2700f215605c0541f029c03119f0bc2700002111b50f91ce0560000ba0b80b90180180001a62111b51220181722280540c10db0560201bd24b01800000e14b1541a605400f27e1b32041100d41b81a600016b0db0dc,
0x2111b501a01600f01712e1cb0560cf0ce0c22132271cd2030e00df10d09e11523c0ed15924c0db0e52181652510870be0f318b0ed0002020ed0870ed00014b1540ed10d1cd0bb0b70ba1cc12e11d0291f01fe0cd06e0a011516c0dd0e024b1762260f21fe00028906e15606e00005400f02902900009909e11529711d1cc07b0b800f1b30ed00020e09e0db1b31650b609e00028500e14b0ed10c09929521611d1cc2160000b312104a00e14b0ed1b90002121b82140af1bc05406728c2242781811000ed2692271b912f06b23a1560f32500ed0000df0dc0de0fc22726928c28c0002241812691f419d1f01540dd0db0e518d2781970bb0f30b60bd1a72780000b80b90d31c31ff1a90c72690000e906d0f81810b91810000c40c50730c00191c40fe0e90fc26c20e0672240f310a1541aa0990b70ba1fe06700021527e0e00df1002240d52690c40730c00191c40f910a1aa0991bc0b71bc0002010b906d19d1ab0db1c31970b62690000d20d40d51b20d50000c40731a90190001800570c0,
0x6b10d29511d1f706d1ca1ab2021ff29c1b70000ba0b92021f700024e1b706d0d31b700025f0db18014124e1f306d0d31800000b51b612104a2891f40ba0b801e1b315600a24e02022700004704e2892890000732271b81c90b50c21f71c40b61c40000c40c01c422700009910d10c04a06e0092270200732140af0fc18524d0b513c1b81b70c42140002142250b50e718524b0f22140000202142250b50e724b1800f20200000af0e90fc06d24b2240ba02002000024e22713c0df24d2270000b31b60b524f0af1b515315416810d1cd0bb0b70ba1cc12e1cb06e0d00090a011516c0e01762480cd06d1ef0c41680001fd1f80d007306d2270e00df1001b20d00000991681141151cb29711d1cc0ba0b80b91c307b0c216800016809e16800007b09b14128907b00009e20211515629705c11d07707b07b0002111b501a0a11cd10d09909b09e1141151cb0560c22270e023c0e524b0201b50000ba0cf1cc1cb12e0a100009b0a109b0001b91b60b52160ed0ed0000ed00e13e01a0ed0001fe,
0x4a29d24f1b814e0af07318524f0000b51b612104a01c06504a00006501e2890ba1f406500029d24f1b814e01c0af06b18010d0991b80001a111b11606d06d0000ed06d06d00016806d06d0001b701724e2081c506d0b51b61f312102000a1b30b80b61f415f2150e00df2240e70f90f821d1ce10a1ca1c91d311d12f0d524910006d00024f1b80af06d0b80d31c31ee0c706d00022524f1b80af0fe0fc06d0ba0b80b90d41c51aa1de12f0f912a2471c50000b51b61851f31210af02022500a0f60f91b31ce0b81ca11d12f2492250000732082080002080b51f30c40c21c920800024f1b82850af0c40c518520815420800024d0ba0b80b91c51b310d12f09909b01728515602c2020730190170000b504e06501715601700024f1b80af0191aa0e906424b0190001c424f1b82852270af0c50191410730e90fc18524b24d15406413c1f81aa0b724d0000b504e1f41c400024f2850af14115602c06d06b10d12f1ca1ab2021ff29c2270002141c422724f1b82850af1801531b7141156,
0x5f11005f0000ba0b801e1a71561f329b0be0ca1d51b10000df0de2150541f40ba0b80b901e1561f30d31ef18a0af0fc16925011806429b0c70ca1dd18a00010810721f0dc09529e0dd20e09600a0000b508320620600000a00e14b20620600020610810721f0dc09529e0dd20e0962060002061690b312122121f0fc0df0dc0de22021509505408506622f27d12b1052a22060000af22120620600020621f0df0de0f42152260850f727720600010612c22026b2260e00df1c40ba0b901e16a1560800fb05c05406627b2060001c41f405c15f1c40000f20f60e726b26b0002112550160540850661f42840ba0b80b91211690af0f20f622112c2200f90e71a01b124b0c50c400a03b20600a00010810721f2840df0dc06615b09529e2550f70fc2282210b325500014901521101610810721f2840df0dc13a26629e0f70830000981640830ae06016400006011a06000011a11b11a00006d1851b60b311806b06504a01c11b01a20f14511b00029d01c14906b24f12306b0000b514e29d185,
0x1722a01710b80c11eb2a00000f90f82360fa00022829e0af0f61130840f90e72360d200027e24c1050db29e20600020605f05f00005f0d205f0000d21490151500162841070d200018a00e14b15400a0d20d20000fa0af2212510b30640f40ec21f10410612c2261d11d40b61a70be0bd1e91ef0d20d20001d50ca0c81d41f01190291d40000b70ba29c1d41f01190291d10001e21cf29b0b722600024b0b312111822121f0fc0df0dc0de2152260541d11920b71aa0640fa2770fa0001d11f01ef0ca0d31b01d10000c60c70c81dd1d100017209821f1040602280db24b20e0640e110511a0e016c0bb19f0bf0c50c31a71ef1d10bd24b0002151760540ca0c81f011a0000df0dc22e0950980001041062280db20e1100290c41f00c60c70c81dd0600000b80b90ca1de0c40002112851220b317208201605404c0ba0b90ca1760df21f10412c2281d52201e90e30bc1a018a00008305f05f00005f2851220b316905f00000e14b00a18a21f1041061211690af2212510640ec1b11f4054029,
0x1da1c400021f0df0dc0de2150950541cf22f1f41260ba0b80ca1d51e90be0bc1dc1e011022f0000820e20e20000e21690af2212a00e20002a021f0df27b2150152a000010410612c1cf2202a00df0dc0de22f2a00002a014901525305c01f0e713913a24c2a000012225114b0f20ec1d40b701e15605c2a00541101f40c42a00001e227b21f16a1041060361cf25012c1d41ee2200b60b71100290c41df04c1f00c900e0bd0e20af26b2511a30ec0e200023e2280e30e20002212950af13c23e2280e20e325025000012c1d40b71da0bc1e90ca0c81f01ee05413c05e1ee0001cf1e30b71cf0001d40b60b71da0c10bc1a31ee0bd2a00000980f40af25127b00021f1041062a00dd0db22829e0af12211322125108400e14b15412c0ec27e05427b0fb0ff16a2260b91d41f00b60b70bd1a716a00024c00e13e12225223e1720f911a2202a01122a00001490151451502150860510df21f2521041062060d20db2a011222005c0f90f813905e02a1a21ce1e20c10c90c719b1e20000fa0840af,
0xf13e0db0572150002150541f40ba0b91ea0d30d41f31b003b0e90fe0572150000e00df10029e21f0db10420604e15f02a05c05e11221c0a90e102b27513a13a0001f40570ba0b80b903b1ea1ec0d32060002831490151452150860df29e21f0db1040fa0fa0000fa15013a05e15902a1f31f41a20cf0b90d31ea0fa0002062521aa11221c0fa18c0f513b05e02a1a21ab29b0c10c71d60fa0001a929b0cf29b00022005c0f90f813905e02a1a21a01731aa0bb1aa0000c10c91a01770bb1a00000f41c42a027b21f1041061cf11a0e00821491501a82520d20db19e21c23e1050f62440f60002101a800e14b15401302b10508200021501521011a20d00e14b15401302b10511a0000df27b21501527b0001690af2a02a00002a02212a00000b51691c40af2211c400010810708221f0b50dc16909529e0f40dd21c0960f400005f12011f2a205f0000e20b51690af2211c410810700a13021f04600e0df0dc29e0f72540540662a22a200022f10410612c1cf1c40ba0ca0c41d51e91100bc,
0x832830de1f302b2110161ce0541a205713e15b00000e14b26e02b08002b0000b528528314e21e00009521e09500029a12712822015b10612421f0f40dc09521e29a0001a00af2210b30f40f615b15b0000f803b15b24c09521e15b0000db0dc24c24c00027b21f10421e20e00e25320d0f70f82440f800029e0dd21e09621e0000db0e320e24c11013c15902905e2970152101220e11541b11f420e00019f2210b30f41691720980f60b511a21f0e010429e0db0e31a020e24c2151101500fb2392100e11a000000e13e1392531aa0f80541a01a21a00000fc0e90fe21f1071040f60de21500e13e1391aa01505419f1a219f00008605e1aa1592521aa0002830b317222804c0c10e30ba19f19f00020e24c13c15905e2972950150540b31100571721540c404c2150000b503b04e0570de00005c2820150f60000f60b31241252210af29a29a00021510700a21f00e13e0dc0de0fc29e2200dd11221c2361af0150542831a20b503b29a1ab1f41f31ea0d329a0000fa0b52150e010013a29e,
0x25c2100090000c117a00e1540361081a427e25b0541a400016c2400c50fc17c03600012612b1dd2471080fc16c17c0c512600028103303615000901310d10b1da1df0c10e50f917a15426121a13c10803d1dd12621a00018f0d30bc1f61f11d21562590e50001ec18f23d0d312e10f17c2331da0e50bc1781fb0090090000f925e03d12e2330e917c2600d30091ec1ec00013c14126017a0e90c117125e00019123e0b70ba10d10f19723d0fe25e0e703d26013d23e00021025c0e71710c10bf1eb1f200f0e70000d608e1910b708e0000940ae20f05f05f00005f00a05f00029a00a00a00018a00a0f400e0b321128525500a00015b1052100160f201518a0b50661692840b310629b18a00014900e0132100002110160f20152100f200021e08321028301306400e13e03b2110161f30541f41a20b90d31ce29b1e60c729b0000950db0dc21f10615b22008412c0af21e0832102830640e102b0160540850661f407f24c0ba0b80b912f13e03b1ea1840d315b0000e315b12c2210af0fe21e,
0x1980070250fe0c818f1390cf1f205402a26f0ea0001f21f01491f20002570ba19107904f22a10812528514900e27e05425b0f30f522c25700019004f0070fe1001910b716e1651980c813927d15013c1f025700f25700013e1392571390001031041661660001dd1910b70ba1921970070252421782580c60bf08f16600e28511f1241d72361d613112f0c90f61f207516600014700f2831f010d0cd23f2421980fd24200007904f1900ba0b80b91dd1dd0001dd1921db14900e14b21015410d1e41e51f10bd0c520a1dd00028511f1241252832401731451eb0c31db10f2410f90fc25c1db0000ca1dc0f91dd25c2850fc1252401dd00014900e14b21015410d10b11f1e01f10c10361dd1081dd0001661ff08f0bd1f100018f0d31f61d91f100e21016610d08f1dc0be1dc0001f12850c711f1241e61f10000c10bc0e51d91d900017222810310423e07904f1900ba0b80b90ca23d23d00021a00918f23d0d310f1f61da0c10bc0e51d923d0000f90090c11a417a1490090001711da0e910d,
0x7417610d1e50ca07400029c1031041240ba1e019110812504f21e28510b14900e27e05425b0f30f50eb23821e00019004f0070250f11910b71980cd2711f014914528525611f1240e60ee23212400005400f02a2712710000ba0b80b919107904f24428310d10b11f1e01df28500e14b1541f116c0c50c31be1e51ef1560ca0bd1dc1d20f925b12600f07d1e000014901514528512d17811f12413b0eb2440f025c25d26402a0fd1c22040d524400029c1d029c0001d011f1242831491451651900ba12d19113b07929523002a0f025d1d000004f0071912580b713b16516500021e28512111814914b15413d19004f0f11910bb0b71981d00cd20a1790c90ee16f1d00000ba0b80b919107904f21823122c25b00f12d1bf13d12b07d13d0000f30f50eb22b22c2371310fc1df23c12b22c00010812510528514900e27e05429c0ba19104f25b0f30f522c29c0001901f004f29c19129c00023d0b328125723d0001662290ea22a12510521e2571212570000790ea1011910b70ba16e165197,
0x17622e0ca0d41e31f610d10f1562821760002450b32710ba0b80b919107904f01500e25b0f30f525d15421b17622e0ca1031e321010d0f500010813021b21b00005400f02a12d1782040750eb0ca25925a1271e30fc13101605c00e11427e00e0001081071310a71310001490151451501eb12d1780eb0e409025d1272840161070150000f90f018f0c20901710be1051031102301c010609000019004f0070250f11912710b71701981030cd1f01f21491450cf25617818f0e60fe17117c0c027100021e24524500024519004f0070250f11912710b71701981030cd1f01f21491450cf25617818f0e60fe17117c0c02450000ba0b80b919107904f2452450002471490151452851eb12d1780eb0e412725d0f90f018f0c217119b1051120c72451e312024500002a0752040ca1e312012812724605c1311270002830c305400f02a12d1782040750eb0ca0d425a2591e31c20fc0f912312010624705c12f24700025b0f30f50eb25d18e00e14b15407410812316c1e30c30c71ff0c300022e,
0x2640c10ee00022d22e13022e00010310d1e31da0c10c100017019810310403302f13302615026426810d0251900ba0ca1e319800005f0ac0ad17b0b508e00717b00023d0070070000f52810b300700700013b1910b70ba1701971031040070f10331981500cd1791ef0ee17a10d23508f0c009200700009209109200025c17a0fe0cf18f17a00007904f1900ba0b80b91f713c14715012d1781eb03313b0700e409010710410612c25d05e03d15a13b00013c22d12e13003d22e0ef25a25b0fd0751f60d30d51e913c00010310413c0e62342330ef12e25a25b03d0fd0751f60d30d51e913c0000e40e618e25d25c0e918f0d30c21f61da07510f03d0e60001081300a72330e40e618e25d25c0fc18f0d30c21f61da07510f03d13c00015314e1f71f70001f713022d10310d2331e31da0e40e60c118e1f70001760ef25a1790fd13c17022d12e03d1411561f71f60bc0d51e91f700010310403310d1e31da0ca0c70e50e923312e11903d1e113c0d30bc1fb13c00010d10f01303d14110d000,
0xd320b24600013309a03310409a0002810b31691671670000f016722810310403302f1330262600251670000f10251002680250001900ba0b90ca1911fc0792610051372010f10bc0fd0fc1b00f10000ee15317019107904f1900b80b918f22d09a22e12e13011903d26c1060c41de0d420907526a2631370f01052300f000003302f02615027e10507e00526c0fd2622670f026c00023b0e426c07520c0d30d51e926c00009c27e27e00010310403302f1330261502770f02632642620fd0f101618f12e03d07520c0d30d51e918f0002330a70e40e912818e18f1da0c218f0001081300a70f10002772682671370fd1081300a72770000b70ba1701901040250f103302f13302626817000015314e1541e30b70ba17019010304f0250f110d2352771980e815300019107904f2771900f00b80b91e322d09a21812e11910503d09c15609f2051e30001031040c110d03318e1e31da02f1330e40ca2331fc12e1301190bc1e11e30000ef0ee0eb1980b60b718e19104f22e10403302f133150,
0xaa0ab0ac0ad01d0b016d0ab00008d0ab0ab00008d0aa0aa0000b208d08d0000b20ad0ad0000b20ac0ac0000b20930b20000b201d01d0000b20b00b00000970b20b20001630aa0ab0b20b20001640b20b50b200017b00c09a0ae0940ad08e1691670b50b50000ac0ae20f0ae00009416716700016925f17d0b30ae0b60b728109419107904f1902650b904704e15f03d2660ef2460330262040ca0d41e510f12f23110810527e16900010710410612127e10511207e24601612f0801c11ea0ca]

def ψ7 : ∀ v, v < 24 → (Tm 0x1123).testBit v = true → v < 5 ∨ (7 ≤ v ∧ (0x1123 : Nat).testBit (v - 7) = true) := by decide
def ψ8 : ∀ v, v < 24 → (Rm 0x1123).testBit v = true → 5 ≤ v ∧ ¬ (7 ≤ v ∧ (0x1123 : Nat).testBit (v - 7) = true) := by decide
def τ9 : α4 0x1123 δ3 β4 β5 δ4 = true := by decide +kernel
def υ0 : τ 12 12 4095 255 1066 46 (Θ ν5 δ3 β4 β5 δ4) (Φ δ3 β4 β5 δ4) κ4 = true := by
  decide +kernel

-- params: depth 12 tokBits 12 tokMask 4095 perChunkM1 255 steps 1757 chainFuel 45 nfixed 1179
def ν6 : Nat := 0x1000000050010150555560000000000000000000000000000000000000000000000000000002800282afc00000000000000000000000000000000000000000000000000000000000808a80000fffffffffffffffffffffffffffffffffff
def δ5 : List Nat := [0x7,0xb,0x13,0xd,0x15,0x19,0x100082,0x4402,0x6002,0x100084,0x4404,0x6004,0x100088,0x4408,0x6008,0x100090,0x4410,0x6010]
def β6 : List Nat := []
def β7 : List Nat := [0x382,0x10182,0x800182,0xa82,0x400282,0x8882,0x18082,0x808082,0xc00082,0x1502,0x201102,0x220102,0x40602,0x22202,0x60202,0x1c02,0x80c02,0xc0402,0x880402,0x3802,0x203002,0x15002,0x2a002,0x222002,0x602002,0x54002,0x444002,0xa8002,0x70002,0xe0002,0x2a0002,0xa80002,0x384,0x10184,0x800184,0xa84,0x400284,0x8884,0x18084,0x808084,0xc00084,0x704,0x20304,0x1504,0x800504,0x11104,0x201104,0x30104,0x220104,0xa00104,0xe04,0x40604,0x2a04,0x22204,0x402204,0x60204,0x1c04,0x80c04,0xc0404,0x880404,0x3804,0x101804,0xa804,0x88804,0x180804,0x203004,0x15004,0x111004,0x301004,0x2a004,0x222004,0x602004,0x1c004,0x80c004,0x54004,0x444004,0xc04004,0x38004,0xa8004,0x888004,0x70004,0x150004,0xe0004,0x2a0004,0x1c0004,0x380004,0xa80004,0x700004,0xa88,0x400288,0x8888,0x18088,0x808088,0xc00088,0x708,0x20308,0x1508,0x800508,0x11108,0x201108,0x30108,0x220108,0xa00108,0xe08,0x40608,0x2a08,0x22208,0x402208,0x60208,0x440208,0x1c08,0x80c08,0xc0408,0x880408,0x3808,0x101808,0xa808,0x88808,0x180808,0x203008,0x15008,0x111008,0x301008,0x2a008,0x222008,0x602008,0x1c008,0x80c008,0x54008,0x444008,0xc04008,0x38008,0xa8008,0x888008,0x70008,0x150008,0xe0008,0x2a0008,0x1c0008,0x540008,0x380008,0xa80008,0x700008,0xe00008,0x710,0x20310,0x1510,0x800510,0x11110,0x201110,0x30110,0x220110,0xa00110,0xe10,0x40610,0x2a10,0x22210,0x402210,0x60210,0x440210,0x1c10,0x80c10,0xc0410,0x880410,0x3810,0x101810,0xa810,0x88810,0x180810,0x203010,0x15010,0x111010,0x301010,0x2a010,0x222010,0x602010,0x1c010,0x80c010,0x54010,0x444010,0xc04010,0x38010,0xa8010,0x888010,0x70010,0x150010,0xe0010,0x2a0010,0x1c0010,0x540010,0x380010,0xa80010,0x700010,0xe00010]
def δ6 : List Nat := [0x9e,0x11e,0x21e,0x41e,0x81e,0x101e,0x201e,0x401e,0x1001e,0x2001e,0x4001e,0x10001e,0x40001e,0x80001e,0x10010e,0x120e,0x420e,0x820e,0x1020e,0x10020e,0x80020e,0x840e,0x10040e,0x20040e,0x40040e,0x480e,0x1080e,0x2080e,0x4080e,0x20080e,0x40080e,0x80080e,0x80100e,0x10400e,0x10800e,0x40800e,0x41000e,0x81000e,0x84000e,0x90000e,0x916,0x40116,0x80116,0x100116,0x400116,0x1216,0x4216,0x10216,0x80216,0x100216,0x800216,0x8416,0x10416,0x100416,0x200416,0x400416,0x4816,0x10816,0x40816,0x200816,0x400816,0x800816,0x9016,0x12016,0x102016,0x108016,0x410016,0x810016,0x900016,0x40906,0x400906,0x102106,0x104106,0x108106,0x480106,0x9206,0x81206,0x801206,0x84206,0x104206,0x204206,0x108206,0x208206,0x90206,0x210206,0x810206,0x900206,0x12406,0x102406,0x108406,0x208406,0x408406,0x210406,0x410406,0x120406,0x420406,0x24806,0x204806,0x210806,0x410806,0x810806,0x420806,0x820806,0x240806,0x840806,0x49006,0x409006,0x421006,0x821006,0x841006,0x812006,0x902006,0x124006,0x248006,0x920006,0x91a,0x211a,0x411a,0x811a,0x4011a,0x8011a,0x10011a,0x40011a,0x121a,0x421a,0x821a,0x1021a,0x10021a,0x20021a,0x80021a,0x2041a,0x10041a,0x40041a,0x481a,0x1081a,0x4081a,0x20081a,0x40081a,0x80081a,0x80101a,0x1201a,0x80201a,0x2401a,0x21001a,0x82001a,0x490a,0x4090a,0x40090a,0x4210a,0x8210a,0x10210a,0x8410a,0x10410a,0x4810a,0x10810a,0x920a,0x8120a,0x80120a,0x8420a,0x10420a,0x20420a,0x10820a,0x20820a,0x9020a,0x21020a,0x81020a,0x90020a,0x1240a,0x10240a,0x10840a,0x20840a,0x40840a,0x21040a,0x12040a,0x42040a,0x2480a,0x20480a,0x21080a,0x41080a,0x81080a,0x42080a,0x82080a,0x24080a,0x84080a,0x4900a,0x40900a,0x42100a,0x82100a,0x84100a,0x48100a,0x81200a,0x84200a,0x90200a,0x12400a,0x24800a,0x92000a,0x4912,0x40912,0x400912,0x42112,0x82112,0x102112,0x84112,0x104112,0x48112,0x108112,0x408112,0x480112,0x9212,0x81212,0x801212,0x84212,0x104212,0x204212,0x108212,0x208212,0x90212,0x210212,0x810212,0x900212,0x12412,0x102412,0x108412,0x210412,0x410412,0x120412,0x24812,0x204812,0x210812,0x410812,0x810812,0x420812,0x820812,0x240812,0x840812,0x421012,0x481012,0x92012,0x812012,0x842012,0x902012,0x124012,0x248012,0x490012,0x920012,0x49c,0x109c,0x209c,0x409c,0x4009c,0x8009c,0x91c,0x211c,0x411c,0x811c,0x4011c,0x10011c,0x40011c,0x121c,0x421c,0x821c,0x1021c,0x8021c,0x20021c,0x80021c,0x1041c,0x40041c,0x1081c,0x40101c,0x248c,0x2048c,0x20048c,0x2108c,0x4108c,0x8108c,0x4208c,0x8208c,0x2408c,0x8408c,0x20408c,0x24008c,0x490c,0x4090c,0x40090c,0x4210c,0x10210c,0x8410c,0x10410c,0x4810c,0x10810c,0x40810c,0x48010c,0x920c,0x8120c,0x80120c,0x8420c,0x10420c,0x20420c,0x20820c,0x21020c,0x81020c,0x90020c,0x1240c,0x10240c,0x10840c,0x20840c,0x40840c,0x21040c,0x41040c,0x12040c,0x42040c,0x2480c,0x20480c,0x21080c,0x41080c,0x81080c,0x42080c,0x82080c,0x24080c,0x84080c,0x4900c,0x40900c,0x42100c,0x82100c,0x48100c,0x84200c,0x90200c,0x12400c,0x24800c,0x49000c,0x92000c,0x2494,0x20494,0x200494,0x21094,0x41094,0x81094,0x42094,0x82094,0x24094,0x84094,0x204094,0x240094,0x4914,0x40914,0x400914,0x42114,0x82114,0x102114,0x84114,0x104114,0x48114,0x108114,0x408114,0x480114,0x9214,0x81214,0x801214,0x84214,0x104214,0x204214,0x108214,0x208214,0x90214,0x210214,0x810214,0x900214,0x12414,0x102414,0x208414,0x408414,0x210414,0x410414,0x120414,0x420414,0x204814,0x210814,0x410814,0x810814,0x420814,0x820814,0x240814,0x840814,0x421014,0x92014,0x812014,0x842014,0x902014,0x248014,0x490014,0x2498,0x20498,0x200498,0x21098,0x41098,0x81098,0x42098,0x82098,0x24098,0x84098,0x204098,0x240098,0x4918,0x40918,0x400918,0x42118,0x82118,0x102118,0x84118,0x104118,0x48118,0x408118,0x480118,0x9218,0x81218,0x801218,0x104218,0x204218,0x208218,0x90218,0x210218,0x810218,0x210418,0x410418,0x210818,0x410818,0x840818,0x481018,0x92018]
def κ5 : List Nat := [
0x4d04e0df0df0000370410420de0de00003604b04d0dd0dd00003f0710750dc0dc00002c03f0410db0db0000620700780da0da0000340620660d90d90000230340360d80d800001b02a02c0d70d70000150610620d60d600000f0140150d50d500004607c0850d40d400003b04604e0d30d300000a0460470d20d200000a00e00f0d10d100003003a0420d00d00000120300340cf0cf00000603a03b0ce0ce00002f05d0660cd0cd00000c05d0610cc0cc00000500c00e0cb0cb00006a0790880ca0ca00001d0790810c90c900001d02502d0c80c800000701d0210c70c700000206a06c0c60c60000020070090c50c500000107907a0c40c40000010250260c30c30000010020030c20c200001c0c101c0000190c001900004f0bf0bf00001c0be0be0000190bd0bd00004f0bc0bc00001c0bb0bb0000190ba0ba00004f0b90b900001c0b80b80000190b70b700004f0b60b600008b08c0b50b500008a08c0b408a00008a08b0b30b300008908c0b20b200008908b0b10b100008908a0b00b0,
0x10a10a00006207007810910900003406206610810800002303403610710700005406106910610600002a05405810510500001b02a02c10410400001506106210310300004705305b10210200002104704b10110100001402102310010000000f0530540ff0ff00000f0140150fe0fe00004607c0850fd0fd00003b04604e0fc0fc00000a0460470fb0fb00000a00e00f0fa0fa00003003a0420f90f900001206c0700f80f80000120300340f70f70000090120140f60f600000603a03b0f50f500000600900a0f40f400005d07a0870f30f300002f05d0660f20f200002602f0370f10f100000c05d0610f00f000000c02602a0ef0ef00000507a07c0ee0ee00000500c00e0ed0ed00000302f0300ec0ec0000030050060eb0eb00006a0790880ea0ea00001d0790810e90e900001d02502d0e80e800000701d0210e70e700000206a06c0e60e60000020070090e50e500000107907a0e40010000010250260e30e30000010020030e20e20000680850870e10e100004d0660680e00e0000042,
0xf01401513413400004607c08513313300003b04604e13213200000a04604713113100000a00e00f13013000003a06c07512f12f00003003a04212e12e00001206c07012d12d00001203003412c12c00000901201412b12b00000603a03b12a12a00000600900a12912900005d07a08712812800002f05d06612712700002602f03712612600000c05d06112512500000c02602a12412400000507a07c12312300000500c00e12212200000302f03012112100000300500612012000006a07908811f11f00001d07908111e01d00001d02502d11d02500000701d02111c00700000206a06c11b00200000200700911a11a00006907707811911900006808508711811800005b06806911711700004e05a05b11611600004d06606811511500004204d04e11411400004105805a11311300003704104211211200004b08108511111100003604b04d11011000002d03603710f10f00007108008810e10e00003f07107510d10d00002c03f04110c10c00002408008110b10b00002402c02d,
0x6c07015f15f00001203003415e15e00000901201415d15d00000603a03b15c15c00000600900a15b15b00005d07a08715a15a00002f05d06615902f00002602f03715802600000c05d06115715700000c02602a15615600000507a07c15500500000500c00e15415400000302f03015315300000300500615215200007808708815115100006907707815015000006808508714f14f00005b06806914e14e00005a07507714d14d00004e05a05b14c14c00004d06606814b14b00004204d04e14a14a00004105805a14914900003704104214814800004b08108514714700003604b04d14614600002d03603714514500007108008814414400003f07107514314300002c03f04114214200002408008114114100002402c02d14014000006207007813f13f00003406206613e13e00002303403613d13d00005406106913c13c00002a05405813b13b00001b02a02c13a13a00001506106213913900004705305b13813800002104704b13713700001402102313613600000f053054135135,
0x1881880000b00b10b20b308a0b51871870000b00b10b20b308a0b51861860000b00b10b20b308a0b51851850000b00b10b20b308a0b518418400007808708818308700006907707818207700006808508718108500005b06806918018000005a07507717f07500004e05a05b17e04e00004d06606817d06600004204d04e17c17c00004105805a17b17b00003704104217a17a00004b08108517904b00003604b04d17803600002d03603717702d00007108008817608000003f07107517517500002c03f04117402c00002408008117317300002402c02d17217200006207007817107000003406206617017000002303403616f16f00005406106916e05400002a05405816d02a00001b02a02c16c16c00001506106216b01500004705305b16a04700002104704b16916900001402102316816800000f05305416700f00000f01401516616600004607c08516504600003b04604e16403b00000a04604716300a00000a00e00f16200e00003a06c07516116100003003a042160160000012,
0xb00b10b30821a91a90000b00b10b30731a81a80000b00b10b30721a71a70000b00b10b30571a61a60000b00b10b30561a51a50000b00b10b307e1a41a40000b00b10b307d1a31a30000b00b10b306e1a21a20000b00b10b30601a11a10000b00b10b303c1a01a00000b00b10b303219f19f0000b00b10b302919e19e0000b00b10b301a19d19d0000b00b10b306d19c19c0000b00b10b305f19b19b0000b00b10b305219a19a0000b00b10b30201991990000b00b10b307b1981980000b00b10b30511971970000b00b10b30271961960000b00b10b301f1951950000b00b10b30181941940000b00b10b300d1931930000b00b10b30501921920000b00b10b20b308a0b51911910000b00b10b20b308a0b51901900000b00b10b20b308a0b518f18f0000b00b10b20b308a0b518e18e0000b00b10b20b308a0b518d18d0000b00b10b20b308a0b518c18c0000b00b10b20b308a0b518b18b0000b00b10b20b308a0b518a18a0000b00b10b20b308a0b51891890000b00b10b20b308a0b5,
0x6b0761ce1ce0000b001e0500571cd1cd0000b00170500561cc1cc0000b00110500551cb1cb0000b000806b06e1ca1ca0000b000803903c1c91c90000b00b208a0861c81c80000b00b208a0821c71c70000b00b208a0731c61c60000b00b208a0571c51c50000b00b208a0551c41c40000b00b208a02b1c31c30000b00b208a0221c21c20000b00b208a07d1c11c10000b00b208a06e1c01c00000b00b208a0601bf1bf0000b00b208a03c1be1be0000b00b208a0291bd1bd0000b00b208a01a1bc1bc0000b00b208a06d1bb1bb0000b00b208a05f1ba1ba0000b00b208a0521b91b90000b00b208a0281b81b80000b00b208a0201b71b70000b00b208a07b1b61b60000b00b208a0511b51b50000b00b208a0451b41b40000b00b208a0271b31b30000b00b208a0181b21b20000b00b208a00d1b11b10000b00b208a06b1b01b00000b00b208a0501af1af0000b00b208a0441ae1ae0000b00b208a0391ad1ad0000b00b208a0081ac1ac0000b00b10b30861ab1ab0000b00b10b30841aa1aa,
0x1f30000b002b07f0821f21f20000b003d07e0841f11f10000b003307e0831f01f00000b003306f0741ef1ef0000b002206f0721ee1ee0000b002203d0401ed1ed0000b003c07d0841ec1ec0000b003c0600671eb1eb0000b003207d0831ea1ea0000b003206e0741e91e90000b002907d0821e81e80000b002906e0731e71e70000b00290600651e61e60000b001a0600631e51e50000b001a0320351e41e40000b003106d0741e31e30000b00310520591e21e20000b002806d0731e11e10000b002805f0651e01e00000b002006d0721df1df0000b002005f0641de1de0000b00200520571dd1dd0000b00130520551dc1dc0000b001302802b1db1db0000b005107b0861da1da0000b002707b0821d91d90000b002705e0651d81d80000b002704504c1d71d70000b001f05e0641d61d60000b001f0510571d51d50000b001805e0631d41d40000b00180510561d31d30000b001804504a1d21d20000b000d07b07e1d11d10000b000d0450481d01d00000b000d01f0221cf1cf0000b0044,
0x806b06e2172170000b100803903c2162160000b100801701a2152150000b10b20b50832142140000b10b20b50652132130000b10b20b50352122120000b10b20b507f2112110000b10b20b502b2102100000b10b20b507e20f20f0000b10b20b507d20e20e0000b10b20b506e20d20d0000b10b20b506020c20c0000b10b20b503c20b20b0000b10b20b502920a20a0000b10b20b501a2092090000b10b20b506d2082080000b10b20b50522072070000b10b20b50312062060000b10b20b507b2052050000b10b20b505e2042040000b10b20b50512032030000b10b20b50272022020000b10b20b501f2012010000b10b20b50182002000000b10b20b500d1ff1ff0000b10b20b506b1fe1fe0000b10b20b50501fd1fd0000b10b20b50441fc1fc0000b10b20b50391fb1fb0000b10b20b501e1fa1fa0000b10b20b50171f91f90000b10b20b50111f81f80000b10b20b50081f71f70000b00590830861f61f60000b00400640671f51f50000b00350560591f41f40000b005507f0861f3,
0x23c23c0000b103c07d08423b23b0000b103c06006723a23a0000b103207d0832392390000b103206e0742382380000b102907d0822372370000b102906e0732362360000b10290600652352350000b101a0600632342340000b101a0320352332330000b103106d0742322320000b10310520592312310000b102805f0652302300000b102006d07222f22f0000b102005f06422e22e0000b102005205722d22d0000b101305205522c22c0000b101302802b22b22b0000b105107b08622a22a0000b102707b0822292290000b102705e0652282280000b102704504c2272270000b101f05e0642262260000b101f0510572252250000b101805e0632242240000b10180510562232230000b101804504a2222220000b100d07b07e2212210000b100d0450482202200000b100d01f02221f21f0000b101e05005721e21e0000b101e03904021d21d0000b101705005621c21c0000b101704404a21b21b0000b101105005521a21a0000b10110440492192190000b101103903e2182180000b1,
0xb201302802b2602600000b205107b08625f25f0000b202707b08225e25e0000b202705e06525d25d0000b202704504c25c25c0000b201f05e06425b25b0000b201f05105725a25a0000b201805e0632592590000b20180510562582580000b201804504a2572570000b200d07b07e2562560000b200d0450482552550000b200d01f0222542540000b204406b0762532530000b201e06b0722522520000b201e0500572512510000b201e0390402502500000b201705005624f24f0000b201704404a24e24e0000b201105005524d24d0000b201104404924c24c0000b201103903e24b24b0000b200806b06e24a24a0000b200803903c2492490000b200801701a2482480000b10590830862470b10000b10400640672462460000b10350560592452450000b105507f0862442440000b103e07f0842432430000b102b07f0822422420000b104806f0762412410000b103d07e0842402400000b103307e08323f23f0000b103306f07423e23e0000b102206f07223d23d0000b102203d040,
0x6b2852850000b308a0b50502842840000b308a0b50392832830000b308a0b501e2822820000b308a0b50172812810000b308a0b50112802800000b308a0b500827f27f0000b308a0b504327e27e0000b308a0b503827d27d0000b308a0b501627c27c0000b308a0b501027b27b0000b308a0b500b27a27a0000b308a0b50042792790000b20590830862782780000b204c0730762772770000b20400640672762760000b20350560592752750000b205507f0862742740000b203e07f0842732730000b202b07f0822722720000b202b04904c2712710000b204806f0762702700000b203306f07426f26f0000b203c07d08426e26e0000b203c06006726d26d0000b203207d08326c26c0000b203206e07426b26b0000b202907d08226a26a0000b202906e0732692690000b20290600652682680000b201a0600632672670000b201a0320352662660000b20310520592652650000b202806d0732642640000b202805f0652632630000b20200520572622620000b2013052055261261000,
0xb300d0450482a92a90000b300d01f0222a82a80000b304406b0762a72a70000b301e06b0722a62a60000b301e0500572a52a50000b301e0390402a42a40000b30170500562a32a30000b301704404a2a22a20000b30110500552a12a10000b301103903e2a02a00000b300806b06e29f29f0000b300803903c29e29e0000b300801701a29d29d0000b303805c06729c29c0000b301605c06329b29b0000b301604304a29a29a0000b301602e0352992990000b30100430492982980000b301003803e2972970000b300b0430482962960000b300b03803d2952950000b300b02e0332942940000b300405c05f2932930000b300402e0312922920000b30040100132912910000b308a0b506f2902900000b308a0b502928f28f0000b308a0b506d28e28e0000b308a0b502828d28d0000b308a0b507b28c28c0000b308a0b505e28b28b0000b308a0b504528a28a0000b308a0b50272892890000b308a0b501f2882880000b308a0b50182872870000b308a0b500d2862860000b308a0b5,
0x830862ce0b30000b304c0730762cd2cd0000b30400640672cc2cc0000b30350560592cb2cb0000b305507f0862ca2ca0000b303e07f0842c92c90000b304806f0762c82c80000b303307e0832c72c70000b303306f0742c62c60000b302206f0722c52c50000b302203d0402c42c40000b303c07d0842c32c30000b303c0600672c22c20000b303207d0832c12c10000b303206e0742c02c00000b302907d0822bf2bf0000b302906e0732be2be0000b30290600652bd2bd0000b301a0600632bc2bc0000b301a0320352bb2bb0000b303106d0742ba2ba0000b30310520592b92b90000b302806d0732b82b80000b302805f0652b72b70000b302006d0722b62b60000b302005f0642b52b50000b30200520572b42b40000b30130520552b32b30000b301302802b2b22b20000b305107b0862b12b10000b302707b0822b02b00000b302705e0652af2af0000b301f05e0642ae2ae0000b301805e0632ad2ad0000b30180510562ac2ac0000b301804504a2ab2ab0000b300d07b07e2aa2aa,
0x2f300008a05107b0862f22f200008a02707b0822f12f100008a02705e0652f02f000008a02704504c2ef2ef00008a01f05e0642ee2ee00008a01f0510572ed2ed00008a01805e0632ec2ec00008a0180510562eb2eb00008a01804504a2ea2ea00008a00d07b07e2e92e900008a00d0450482e82e800008a00d01f0222e72e700008a04406b0762e62e600008a01e06b0722e52e500008a01e0500572e42e400008a01e0390402e32e300008a0170500562e22e200008a01704404a2e12e100008a0110500552e02e000008a0110440492df2df00008a01103903e2de2de00008a00806b06e2dd2dd00008a00803903c2dc2dc00008a00801701a2db2db00008a03805c0672da2da00008a01605c0632d92d900008a01604304a2d82d800008a01602e0352d72d700008a0100430492d62d600008a01003803e2d52d500008a00b0430482d42d400008a00b03803d2d32d300008a00b02e0332d22d200008a00405c05f2d12d100008a00402e0312d02d000008a0040100132cf2cf0000b3059,
0x803903c3173170000b500801701a31601a0000b503805c06731505c0000b501605c0633140160000b501604304a3133130000b501602e0353123120000b50100430493113110000b501003803e3103100000b500b04304830f30f0000b500b03803d30e03d0000b500b02e03330d0330000b500405c05f30c30c0000b500402e03130b30b0000b500401001330a01300008a04c07307630930900008a04006406730830800008a05507f08630707f00008a03e07f08430630600008a02b07f08230530500008a02b04904c30430400008a03306f07430330300008a03c07d08430230200008a03c06006730130100008a03207d08330030000008a03206e0742ff2ff00008a02907d0822fe2fe00008a02906e0732fd2fd00008a0290600652fc2fc00008a01a0600632fb2fb00008a03106d0742fa2fa00008a0310520592f905900008a02806d0732f82f800008a02805f0652f72f700008a02006d0722f62f600008a02005f0642f52f500008a0130520552f42f400008a01302802b2f3,
0x4812112e12c03d2a015c1b90590b71142751d70dd0590000a11961260480000e20e30011d932f0001af08e1af00012012901a06f0000a30a10a30000bf09f18f0bc0bf00019208e1920000c20c30c425e3300000e902b02b0000c20c30c41d90490000e80e72fe02b0000bc0920b90010e92a504c0000b502b04904c3300b50000b504806f07632f0760000b503c07d08432e07d0000b502906e07332d0730000b502906006532c0650000b502806d07332b06d0000b502805f06532a05f0000b502707b08232907b0000b502705e06532805e0000b502704504c3273270000b501f05e06432601f0000b501805e0633250180000b50180510563240560000b500d07b07e32307e0000b500d0450483223220000b500d01f0223213210000b504406b07632006b0000b501e06b07231f01e0000b501e03904031e0390000b501705005631d0170000b501704404a31c04a0000b501105005531b31b0000b501104404931a31a0000b501103903e31903e0000b500806b06e3183180000b5,
0x2cf15d0280000b608d10c10427d29729512c32d1393122cf29c17c00e3132d41331170281dc0b808d0000b618408d0c30c81f90b80db0d71dc1fb21812c31216017a17c2ef3131161171021332c22c313910b2401df0ca08d0001841db1e10b80c61f908d08d0001840b61f90c20c30c40282c929727b10c16615d08d2581b332c17b03d0280001840b612c31202804910b10e0f308d1d80cb0cd23324523f0c70d213c13b1d51d72bd1020280000b60f110c10427d29417c32d1392d629c1181171da0280001840491db1e10f30da1d808d00009a09509a0001840b60b600008d09218418400018409f18400010e10d2c92c90000cb0d324006000006e20032d02912a1201290a001a0473132571330d20d323b32c00012c08432d0002912b20b913b2b30290000bd0be13a2b206e0000be13931201617008400032f0e50e62fd1e82f81680e90052e532f0002dd0471682e62572e51100e80e91f61e80dd0d525432e0001b51da15e15f0e90ea0331d50591041892900cb14d1b903d15c03c,
0x13314614b29b1090f32f806f1002f61731913300c90ca21d2531df0d306f0000b61842c311306f0b71f419d0c70c50d225c0c30de21d06f0000b61841b91bb00f0c60ca1911a31730c71fa2540c30d526006f0000ba0bb09a08d06f0280ec32b02800018432b16615d16832932d0820b81db0c30c80db0d72162540c532b0001840b61f90c225804731313308208200010c10429729532d32d0001840b61f90c20c30c42582570270df1e208223314612c0392c929707517b10c1163090820001840c72540cc0d52591db1701042d208200018423b0c72540cc0d525924317012c32d0330270000b61840b71f90c20c40cb2582540470c73132571330d323b3290001842cf27b15b00a12d12c3132d613332c32b32a0b71f90c20c42570d20d323b32b0000b61dc1e21dd0d832a00010b1012c132b0001161022c32c010e32c00001901c2cf08d00006f0280280000b60280b70b808d1dc10e10d11927d29729c12c13931229517c0ff3132c31330280001840b61f90280c213331304700a258,
0x8d24124100002731717502c31812d2412410000b618432d0b724129b15015132b31b0c20c404e24431114b2992451070ec0cd0d81d62410001841091080f32fa29916017c3111331462410c30c81f71fa0d21732531910ca2410001842411f70c50d225c2410001840c20c425c0d20d323b2410000b618432d29b1091080f32fa2f81bb29916017c0c60ca3111331461911732f61001882c30c71131fa1e20c30cd25c2460df32d0001840b615031b04e31114b2990f11b80c31f821c0b832d0000b618406f1070f10ec0f229b2d12410821b80c30c81b71de16932d1750271f83110b814e21c0270001840b612d12c06b1fe13314e0ca0da0b124c0e00270000b631027d1fb12c1140de0db24527e14e32d00002c16c31003d1390820001840b60b732b0c20c40cb1d41d30cd2412410000b624114b14e2452410000b629a11410227d19d1750d224124512c31131b0472410000b613c15006b2410470850da2742410000b621c21514e0d221b32b0001842992d012c31017502c16017c311,
0x29b05c0390f006617302d32d2152240270de1f411729a2d413300f20524d0ca0d51ef02700025c25e0e10270000b70b80db26032d0001840b60c50c60c22152162170b70b80db2611f826013f02c29b05c1090771bb1bb0001840b60280eb0ed1860c50c22152161f70b70b80db26126004700f02c2d427d0fc31800018418529d0c20f418602800012a1201290a024124100002827c01901c24124100024132b24100032b29d0950f432b0001840b60eb0ed0ee32b17502c31802727b12d12c1fe2990c60ca0f10f21d11d929b0d732d21c32b0001840b631031712c2990f10f204929b32d1391fd03d00f32b00017502c0273183180001843180c50c62152160b70db2643180000b618431829b32d21c0b70b82601f80d712d1d11fe0ca31800013c14e29529a0fc32d0000b618410910829912c1f80b81d32151170c70d529a1d21d11460d20ca21d2641ef0de3180001840b60c20c30c404909a2602641da1d10f10b80da0d52991d423414b11729a0270001840c20c40cb1d109a00009a,
0xd21c414513627b0bb0f72991c40000b601e2011500dd01f05408527e32508d1c40ba11729b1c40000bb0f70f61e43250000b61f824d13632101e05413f01f06400018433027221b0d432600002c16c03d3180000b61141161f402700018427c1bb0ba0bb0b70b82161db0c30c80db21821d13632800010c1042952160001840b60270ba0bb08d01a0a92cf1661683293281bb0b81dc2161860f90ec29718529e0c30ff1db27a10f0842a413d0a90001840c50c22161850db0f11db2160001842001f90c21bb0000b62d01700162d13281e21dc0b80cf20032800011710627a2d413c04701732800018427c01901c31808d1bb1860f70f80f62992d029d3280c30273302021731452010c719d0b70b826002700017202c03931013d02700018402717502c17c3280b70b832d1f826013d0c821d3280000b618421c2150c704522432817320125213d0da1f832800015014e06b0450000b629b2240f306f19113329a21b1170d20e01e23280001840ca0e125306f0000b61843103171fb13e13d,
0x2d11491fd05418030f0a90001840b60ba0eb0ed29a18627a0fb0c50640f10f22892f01490541fd0640000b62991481691f824d13e05405e0640000b80cf1e41690000f70f12890a90000a913013132801901c3181693280001840640c30c81851691690001690ba0bb08d16900029a21c08d1691142d01fb13621d0de0db02716900031031117c1fb00029b2d113e06631125e00018427d2951750f00ef29b2f80f81860c50c624a1fe25216913f3111690000ed0fc29521c0001841c40b821b1fb25e18620206408d27b0ba0eb0f50f413629a1852a421c3301101e41730c72010640001840bb0f729914521c3250c70d521f0640001840d80df20121d17333021c0001840c60cf26417527d25e08d0bb29a02725e0000ba0fc29a25e00018422221b0c221b0000d20d40d31fb08d0ba29a0fc0fd0fb1ec1fb0001840b60bb29a25e0c60c20cf21c1fb0271752951fe10315029b1fb00018620225e0f73251732990d814520125e0001840b62600b73261730800640c20cb1862232221ff202,
0x1860eb0ec08d2d00bb29a29914825e2272021170f31721f60cd0dd22825b13906631121700018401e0ba0eb29a1860c50c62152170b814d1f82ac1391172ad2170000b618408d0bb29a01e1081170f32d02991480a906603617c27e1f80b821521b1f40c70d90df27601e00013d13e01f27e0001840b61fc32731117213d1fa0c90dd1f60a90000b62d129b13913c3111fd18001e00001e1850640640000a917216c27a30f3210ed0f00642d113d0660330640001840c20c31863260eb0ec08d2d00bb29914825e20210316c27a01e0001c408d0bb0f629d3260000ba0281c40001301510270000b61841c417202c16c27a30f32113627b0bb10329b0640c20c30c41861ff0f70f80cc0cb29914822915102728508025f1801ba2da0f51510000ed0ef1e00270001840b61851f80ed2d10660851802510c90d82780640001c41850a91c40001840b60c20c31c42020b81492231c40000b606408d0bb29a0a92992d014825e32711706603605e13e1f80b81f40d90cf0d825b0a90000b60f20a9,
0x541131b90b719d0c70c50d121f07b0001840b625e05e07b1321310541732c32bf1131b90b719d0c70c525a25e0000eb0ed0ee2aa32600008d0990ec2d029912625e12710327a16c32705e06625e0000ba0bb08d06400001c27c3130ba0bb0990ec3280ef0f01b707e0460852d11b70001841660150162d112703b3120361b70b70b81db0c30c80db2501b70001842000c50c22481b700027a2940151270163280000a00a110a10a00032813210a10a0000b621727c1bb3130ba0bb0b70b81dc0983260641db10c10410a1b72d316601a30113010a0001840b617c04e3122d02651480f11850c20c422725f0dd04b1b71b70001840c30c80db18506417c04e2d00170ec0f214d1862d10c60701fe06400025016801a13006406400018400a03b01a1303011db0c306432600010c1042d32960151171023013010001840c80d70db2490c521f1ff1360152981171162da0640001842cf03b2d510c1db0c30db24b09800001901c2172170000270642171c43260982170000b61842170c20c30c4,
0xc522314e01622405424f0c40cc22107b0001840b60b70b81db1dc0c311710224d2171160000b618403d27a15c03b0f007e2d600532c0b70b81db1dc0d70db1161021ff1a00c532c0001840b62000c50c60c224f24e07507b12713f14e32c1900b310e32c0000b629c2341160e00e11e223b0ce07b0001840b631300a03b0462d510d10c07b03d07e0a209820f06424f2481800c70c501622222312713f1493122cd0361162501e20df20f0001840b60c20c30c422322914906400018425e2480c40cb20f20f00018415409807b25e2480c20c40cb22107b0001840c50d222225e00007b32a10b30507f02a07b0000b61841162960f00ff21724f0c20c30c41e02210cc07b00002a0542fc2170000b70b809809800018401906408d2d02990f612612729b1030f327a16c25e0a216007b29a11721700f1300b70b832d26024b0c31300000b61841f41300c50c20d02491300002222240e01300000b61b90b71f43012222240e02170001840b60c20cf24d3010000b61841321311462c305c2bf,
0x2612610000b625f25f0000b625a25a0000b62582580000b62512510000b624f24f0000b624d24d0000b60b10b10000b62452450000b62442440000b62312310000b622d22d0000b622c22c0000b622a22a0000b62252250000b62232230000b621e21e0000b621a21a0000b62072070000b62032030000b61fd1fd0000b61f61f60000b61f41f40000b61f31f30000b61e21e20000b61dd1dd0000b61dc1dc0000b61da1da0000b61d51d50000b61d31d30000b61cd1cd0000b61cc1cc0000b61cb1cb0000b61c81c80000b61c51c50000b61b91b90000b61b51b50000b61ab1ab0000b61a61a60000b61a51a50000b619a19a0000b61971970000b618f18f0001840ca0ca0001840c90c90001840c80c80001840c70c70001840c60c60001840c50c50001840c40c40001840c30c30001840c20c20002c12bf12623c0000b61840b70b81db1dc0c80d70db0ff23c2401460ca2c110b10e1df24000013027c0bb2cf27b20f13213121611611600032c15400e07b0981162d61160000b6184209,
0x3281342d12d21700662d611711624e0992242340c53280000b70b81dc11600001505424f24d0b82d100027a32805424f24d0b83280000a20a40a40002d62d40150ef0000e10e01f60990000c20c30c42292410000bd10a10a00024110a10a00010a1231220933260990ec0ef10a00011601c32827c0ef0f00bb2d10ef00032e1323132d00162d112704631215e1b707e1542d10001700150701800852d007e00a0a20640b70b81dc0ff2ff30010e2d000006424f06400032e3130aa3122d012703b01603d01532e00017015e17c2d11b703d1540aa00013124032e31217016f15e0162d120014e0c50c60c20562452090d01660aa23b03d0c907525232e0001271460161700152d003d15c2003210c516820932e0000b632e0b60000b603c03c0000b60590590000b61841af1af0000b60bf0bf0001840b619219200018433033000018404904900018409109100018409009000018408f08f00018408e08e0000b62782780000b62752750000b62742740000b62652650000b62622620000b6,
0x10b0ba0eb0ed0ee27c01901c01332630c2ad0f229912613d0ef1343011190541800772d22d40fc0fb2d302c16006d1860980c519d1a032d2d20002343061190b81f41940cf11900015702f2d23010003060b81940c50c63012341ef0d623400024d26109a30600027a2a816c0541570ef10021c24d26109a0ef0000b81940c516921c00030606d09821c2950ef07f0853050ef00014a14d29a2ac1170980000fc1130ef07f08507f00008017530630507f11330600012812532632600027901927c0bb2910a432812812512713f3122920f10f20ec0562d02da11410d2b810e18615b15e2d604609822314e14929603d07d13609b2b60ff10b07f30502a10b0000c50c60c210e19c10e00015c17a2f02d00000b70ce24f24800a15b31324e2f014e17b02d2452500dd10e0000b70d424f24824e0471de0001700663132d614e1101142d515c0561860540770c50c60c227a25319010e2b10ff09b1a30c906f0d41de0560000162930f20f00f32921263280c20c30c42280cc0cd1f0328000,
0xc30c43132d427c0002d414e0162931701152d62d40001e01152df2d41701061162452590cd2d400029313914f27a0b11040cd1e00b72592571700dd0df2d61f51101e00000f10f20ec2930970a001a0a500a31314f14e0171db0c20c30c41d80b10cd1db0001f90b70b82311db0de0c82ef17b02d2501db0002f02ef17011011424c1f50e02ef0000ba27c01901c01312c12b2991510eb0ed0ee0f10f209704929b0a013932b27a16c0ac1fd30614e1490b829a18c2151100c80c50d51cf30600005400f2f00ac0ac00009309529d0f41510000ef0930a00a10a31852790c20c30ba1c418627c0f50f401c01313413615132129913e30c29b1031062e02a305418013830f3210000f72d502c33017328220132110f0c70ad1bd32100027a29516c15133014a14c1732992232820f710f0b81c31510002d20a00a10a32790ba0eb0ed0ee27c18601c0c50c60c20130ef30c2ad3010f21fd30611921c1380fb29a0ef00013e13913f29927a1fe0f116c0802f10ef00005407727a24a1340a7301,
0xd40b11e00002922d712e09e1030f310927a2e913a0462ea1e01171012eb3062e714616f03e0751f50c60c225321d1010001da1d50c91f50002d909e06609e00027a1b113a0d722b2130000ec0f80f62922d712e1e000a03b04606603631703d2fb0391350f31411910c40c921a0b81bc0c50d52542fb0002d809e1030f311727a13a30614614b21317003e17a1e025509921d0c30c42301f60d30dd2461e00001f80b81f40dd0df21d21d0000c50c21691f81e000005c17a2d62130c50c61e91690d02182130002550992132590c80b722e21300025725c2550d72550000c20c325c25d0992d600031117016f2d413c05c17a1db3060001db0c20c325c25d0991db0001fc0992130c825125b0750c62521db00019a0b71f432121a0d90d80cf25b2d40000c20cd2593210002932d914b17031109e0000930950a00f70f62922d72db09c00a00e09e1032932d914b17031109c00027a09e09e00032127c27c00030627901927c0bb29112c12b3122921db0930950a001a0f90a518500a00e0c2,
0x1fb0c50c60c21691e92180d01fb0001fb0b71ee2581bc0c40ca0d40540d12572591ef03b0d931721a2191381fb0001fb0c71fd2d81171e21fc17016f25b25a0990d90cd02a25c2180de1fb00031114b14622e0990d90cd24c1fc00003b04606603627d05c03925a14102a1912fe0ca11319c19a1501fd0001881bc0b822c1351382961fb11717016f1e21fd03b04605c1c11500ca19c1fb0001fd25b0cd0991fc1fd0000c80dd22b25c14517a0391fd0001991dd1411171912d80461990000b72581bc0540d20d12592571f003b3210d905c21914b1ee0000c40c90ca1df1ee1de0d11df0001210972920ec2fb0000a00a51011010002fb1011010001011081072932d91fd1b20b70b822c13c14e30f03b06603d03312e1010000c50c60c21e01fd00a1bc24a0b80701f81fd00021d3060700773111fd14e1fd0000451fe21a1440b80cf0b11e506f30600009e14b30f31113c07021a0b80cf1e526f0d621d0000fe27a2e713c21a1fd0b80cf18007724e2482ea1fe16810214431119a14b,
0x2ec1172eb1db10107514c0c61fe2c31441f80000b81b224f0c50c60751691fe0f211012f2e729c16830631114b3060001f70b81b21bc0c51f700021a1351f70c51b22131f70002130b721300000e1fa27b0152ec0f22fb2d72980c51f72481ee0b80fc21a29713512e2942980001b20b821a2981172eb1012980002d829803b14e14c05c29800009c2d731b1092fb1be2d803b0361ee0c70c51fa2501b21400db0b70b822b1fa0001f72480b821a1351382961ee0000fc0fb1172eb1010c50c624a1e90750d01be1be0001b21da0b70b80c90ca1f816f1fa25214007522b2500db1010000c20c41da1b61170462d82fb0002d90540152d106631b2eb04931111314e14c29c31b0001080f12d90492d109c0002792910190bb09c2fb0a01010a500e1fd1fd0001ee1fd1fd0001fd1082932d90540152d131b0c20c414e25f3110461fd0002922d712e09e1030f31091fb1001df1fd1f51b61020462d81fd0000c50c60c22480b70b81e32180d01fd0000ec0f80f62922d712e09e1030f31fb1ee,
0x22c30c13a14e2961b60000eb0f50f41852db0c20c30c416606b2d80472e225f2580850b730c2d920713c10627a1060000fd06b06b00006b0472e225f1170852d906b0000190a52982980002980951850f50f40c20c30c42db00a00e2e10fd06b29800006b1f129706b00029713a14214030f29e2a01380f722c22d0b80c70d81e429700022b0b82571aa0df1052970c70d52542970001e43251152971e512e12f0da23229700016827b0f72d71f402d10518c1050001ec0c70d525425616827b0f81032d908728512f1441aa1aa0000b72570d20d31ec1f100027a2d313a06b06b00006b22b0b70cb2571f10d306b0000b825825717b07506b06b00006b0cb0d31f106b00006b27b3110f828512f14429e1aa1351370df22d3250c706b00016806b2d71702d92d611706b0000f711029728212e12f14106b14c1372312370d80d51c206b0000eb0ed0ee29829800029827a2e913a0462ea0fc0fb2d31f82980001f80c20c309a1b222b0b81f80001f730621a1f813513c1682e71102d717017a,
0x14114028c05e04617a2ea0fc1172d32eb02a09700001517027a2d71240f10f22af0970001fd0ba0971fd0002980930970eb0970000a029829800029801301c0452980001f815d15e15f30b2d712e2181d40950450ed0f21d92d929701513a27a0450000eb0f42db1d40000950ee0f104904500018524824f0eb0ee0f10f20c51d81d92d906f1801d90000c31850eb0ed0ee0f22d921824824f0c51801d42d824e06f0fc0d21d129c0d504522c2180000b80db2182180001060950ed0ee21e0fc0fb2951f80b70b829722c0c30c80db0d72181ed12e11030b29417013c30c1f80001b20c50c224824f16604727a2d31f81f80000b70b822b2970002d829708506b1b21b613a1400b82130c40c929621e01514e30c21e0000c30c82972970002970b71b224f0c50471ee2970002971ee0c51b20b822c2072970001680472622970001b20db21321801514c30c29613c2070000851b20b70b822b06b00013a1422952950000c50c21ee16604727a24f13a0b70b822b0850001b21b60b70b808522b,
0xa11851860c20ed0000ed0ee0970ed00009c01309709700021a09730c0a00a101517018627a2d70c60c213a27b0970003260a00a118621e0c50c60c20fc0fb29527b2d716917021a2d913c15014e11727a1fe2192eb09916607502a26d1bc2680db21a0000f10f22b02d91440701fe27b0000a40a309c32609c0000a00a40a40000a309c09c00001901c0132d300009701327b2d30f10f209c2af27a12409c0002d729409a24d2a92d107706627a2d83110fc0fb2d315c1860c50c616925329829c14c22c0ce1de1ec2d30001091171e91900990d014314423a2b11352980002d91092a92a900012412629429400009a24d1d12982a92970db24b15c17a05e2a90002480c51861d315c11731024b1d21430d322c14c2a92cd1351130652d302a2a900000a15b00e2ea05e0fc17a2d32980000b81d10c524816900a15b0fb2ea1d10001861d315b15c1172482d81d20c70d50362501d10df0ca1ef1d10000c20c30c409a1d122822b0d609a00024f24d0b824d00009730c2d90f22d715e16f01f,
0x25100e0000ec0f60f82922d712612709e0f00f30af24f09e00024f0c50c61691e90d014a24f00014a0c80dd29724e24800a14a0002512502d81171fc0b71de24e09920314314a19031107007516f27614a0002432461412030001fc19c15e17014305e05c17a1fc0002030c824f0de25111324f00011314a2503111a415e17016f0d705e25402a11300003b0362502500002d831124e11715e1700992041a40001f02d81171130d724e09922614631115e1702041130001130b724e0990d20d422623a1411a41ab13511300024d25116f2510001f02d81171fc15e17016f05e25402a11300003b18005c1f000024f0b70d71e31f00ca24f00024f1f41172d800a03b04618005c3021431132b824f00029722824f2030e10e00eb20300022724e14a03b18005c2030003251f00d10d622b0eb0000c20c30c42280cd0cc1f00af0000ba0f40f40000ed0eb0f40930a00a10a31851d40130c20c30c40a71661680af13a1352412972031410472822252e12571101110c70dd1ea0f40000ed0930a0,
0x15014e2b631314517c31217c0000133101fd2920001660152092671380cd31326603615e2ed1b302a2090001402b61441502b51181d70601871fd03d31005c0150f400015c1b51b317b1fd0002971d30ba0bb2b227c0000a01210a61b302615630b0330051241252560cb0cc23010a0000a615330b0a60001d32db0010e200015b15d0130e30000fa0fe1160010000e20e300108e04908e00010a29129100027c0be2912910001fd2d32912910000f42792910a40bb0a309329229100009e29229200009a1281251272920f10f21072d924d0fe27a2a82d114024129200009b00a1422412d103317006624d31107714e1d618819e15b0c81862890c602d25224d0000c70c51d622a06f1d600027d00a03b04607d00a0002d811427d15c1860c50c21a02d10d00ce30f23114e27d0002930f20f00f31092922d729409a00e1001df1981021990c822b2300d80da1e309a0000b724800a15b2d824e1861020d30c61f60cf14a1020000c70c519519814119800009b09d27a00e2d11880650c702a,
0x1d70dd23912814f2a717a00018c19617210a12d12b2e42e52b82370770fd30c2cd14f01700029219610a12d12b2b82370ba0fd2812e22e11281800162920001b331229229200029213912413b0160a001719707712d28529200012c1261860a00a11b300029212d13f18619701615315e16014917c03d0542920001c32921861b51b310a12c17a02d03d2e51490772ee1181d70dd2312450b729200015315e16003d14814919712b2921d30b723119a0dd0fd1d72920000ba0bb2ba1162de2331140dd1d729200027c15315e30917c05400f01626813e0cd0cc23e23f0da1281c32810bb1c30002e02e20bb17c00002a02d2e43090001b51b302a27c0002d327c05905900017c1d30b70b822c14913b29230903d16601505c15005915e1b51b302a0590000f42a62c51260e230b0a410a0590001401453120f40001fd1870fd1d70dd20926517b07504e30930900015e17a1b32090000a02812810000ba0bb0292b31161490f429220903d1fd17c0161700703122f812617b0a025805917c000,
0x12912d12c0a02371332cd0fd1181d80cd2330b71161e20bb11428128302c3090001b33090191fd31227c0ab18619715314913b17c03d0541c301613f30900012012912d0a028101a28517c0ba0bb0ab0771162333210ab00008415e18627c12a03d27c00028431230908415e20918627c12a03d30900030912a12012912d0a001a28517c07507700f01603d1393090001861971b815316014913b30903d30900001c31719714913b3181b82840001b80b71940ba0bb2f31b80002601b80b80ba1941b800012a12012912d0a028508017531705913913b05c28407731700003d31800f2722e00b80bb1d30590000590be01701700029201901c0171b330b17a01700017a10a15318617a00014818619716014913b03d17a13f05c0542e02e40bb1731d32740b817a00017a0fd2f72b613617a0001d70dd17a1381362ab2b60ba17a00017a2330540b70b826117a00012d12b17a0662f71d72e60dd0800772332740b81480000fd1181871d80b70cd2332f700030c17a0fd1182f52f717217a000,
0x2970be31314e1382b52371471750001752812a41401750001261b319b2b50cc14023f31314717500015014e1282b63112391361b30000bd02c1751861970a20a11231222412211b31490cb0cc1941dc2c43173182652602710190dd31323913102c00017b02a03d26500004718004e26803d02a3180002e226101931700004718020c20c00001c15e3122c40000ba0bb1dc1dc0000b80d819423910c1041362c419400012a12012912d0a028531801c08017531728323610c1d30b80dc2731750002810ba0bb10c11628307516125831800031812a1200a002c2810bb10c2a002c0001861970a20a11231222412211491260cb0cc2cd31203301901c3182602630d80542653180000a00a20a20000170bd30930900030904830900001a18619719614913b2cd04831201901c3181b80480001260480a004800016015e3102cd00012a1201290a002c28101a0ba0bb28011615d1681661b53292e50771e11dc2590da01a00001c31028017502c0bb2e51d31730b827202c00030918c19612a120,
0xb71d30bb18a0be12b2331520001dc2062060001860a21b30000a62060190052ea27204702626c2060002602060262060000a60a20a600002f18030b2ea0191340000fd1181340b71dc18719a0191520a41540052ec1212561800cc1b319b1520001d30bb1041dc18a0cb0be2c823312b1341931340000fa0ba0bb10c11618a2de0be17b07504e2722e52df2711731180dd3132c823324513827100012c13e13d2ae2c80001d30b71b817520e14914d14c2970be1ba1610fd2ab2c812b0fa18800f04730f0fa0001872b601913d1362813123132390661280161610000cd0dd23022712b2371282812852a70190770fd1181ba1ba00019719a22c12e12b0fd0be2312a32cb0cd0dd11220c12816104704e20e2e304b20e0002e12e61b42711611722e316100004820c2e120c0001b819722c12c0be1392312a30cd1242301b800013b13c1352972370be0480160171801b800001930c2600771722e50480002e13130fd1181472b50170002652602720190462e12710fd1180dd1e219a114175,
0x1211261271971930651351ef0002810be29722c1491452a62a41441122431ef0dc1ef0001521ba1520000841ba0701d32810b70be22b22c14913a14026528233016f04b0332ea0151ba0000ba0bb10c07011616601532126616f2e52e30750700000a115e0a530b1ba0001ba15d15e2c420e30b0be15c0841d32660ba0bb0cd2b32670150331241251352350840000b708429722c0331490f40152c505c1500840001ba2060701d308403317016f2ea2e70470e21ba0000841242970840001041dc1b10cb0700000cd0cc0fa07030c1ba02a1663300462ea0ba0bb10c11626616f2e52e30751ba0002ea2ec1182ea0001040e220e0002561b10461042e12ec1181ba0000700152e51b11681040e20700000a00a61521520001520cd0cc0fa16130c30b17015200015400525616100012512823f0fa00020615202602f25d15200030b03300508412425622b0cb1520002710a01b31210a61520cd2060fa02630b0330051241252562300cb27100027225d15a0fa00002a05425d206000152206,
0x15d2e20ba0bb11615e0cd26701503c13513b13c2353090002e017c0bb1731d32740b81520000a00a61892710001520b80d81d30ba0bb10c1042712662660002660192d30be26c30b23315312b1862660001892c82de11807504e2e626c00026c1532660e304715b30b1892c82df1182660001531602de15300026c2662e702a0542060cc0da2690752de0a01891540fa30c26c0001b12e70cb0cc03619a2672e807711819b13c1502902e700000f0471b12e80cb0cc11819a25919b07713c15029026c00001c15e27127100027100f1682e727100026617016f2592e70cc0da02a2690752e30a01891540fa30c27100015d15e26615e0000a01b312118900027101c1521891520001890a01b312118900026c0ba0bb1041dc0701160cb15d15e2660cd0dd2671d00151181892c82b313b13c1352351890001d30b71ef26c2810be29722c14913a14503d2822a407516f16811220e30326c00012112612718622922b22815d15e15f0be0cd2e501726c04b26c00002a16601520e2680cd0cc1ef,
0x15c05c1490731d52a80c820e19620e0000e80e72db0ba0bb2b207300005407718007613814c2651600731260760001b31282fe05407718030f14714c1601261d81f52ae0ea1182e61b30000e80e91961da0c806f2261d800001630c0192fe0002291491261b31b30001b32c41b30002291cd0e80e92b02290000c80c922922900026516000f0541b31d50c80c90c71522212680d61b30000e80e90e702b2fc2aa1031cb0b81d30ba2f301904631301614e1b30000bd1b31851231201221861971941940001940c71cd0e80e90e72b02aa1491262652c416000f0542172fe1031cb0b81d30ba2f301904631301614e19400003d0331601600001940c91cd0e80e90e72b01ac14912600f03d0331601940001da2210e91d50c82291491262652c41520b80d61941d31d83180bb1182df1940001cb0bb1d30b709026009101915b2db1520000b80d80d61942333183111311940000a01b31201b30001b51af0a01b32711201b50000c20c30c41da0e90ea1d50c730902c2661b518f2712e415201c,
0x2cd30400012d12b06f14912426516000f0542fe1283041d50c80c90c71522390d83040000e80e90e702b23c1071101cb3040b80461d32f30ba30400006f0772fe12820a1cd0e80e90e72bf06f0000c80c90c723720a00030506f1f51d50ea0c80c90c71b02371282fe2351800da20a15215b02d30b06f0000e80e90e71da2bf0c90ca1282fe18006f2530d422e20814701931306f0003050e91da0c90ca2523050001f52e50ea3050001861970a20a13051860000e213513b13c22920e0be2fe07718028f15d15b3053050003051f51d50ea0c81b02e62281180da2ad1cb0bb3050000e80e91d81962af1da13d1470c80ca30b3131b025217310902d30530500020a0e80e90e71d81961da28f1470c80ca31325217228f0001f51d50ea0c80c72e52e620a02d1181723122c820a0002d30e30731d50c80c729724820e0001b30be2d30e320e2291491261402652cd16030b05415c05c31015015f0e20e80e90e72fc2aa2dd2db1032c90e20001f52a80ea0e22b60ba0e200012814114407630c,
0x22f14c1472c324e0002b202914930f2c914e14722e24e0000471800462482590c70da0d91cd2320e802b12d14d0292651de0001d70be2d32fd0e80e906e2b21da1491400c90ca0d41de24e0d118004e23d05c15023d0001f51d50ea0c90c70d824800f0471ae2391411442b62fd00013513830f1ae0001d71d50c70d823312b1382d33132480471d70000e90e71da0ca0d41d710d1ae07504e2531d70001b01ce0771102fe2ba1501d70002de2dc01c04724e1ae0002ca0b71d30ba0bb2b91cb2b30be2450d81cd0e80e91101da0ca0d41d71ce1ae0de10d04e1ad0de0002fd20e20e00020e2c42ca0b71d32450ba0bb2b91cb0d81cd0e91101da2df0ca0d404e1ce2de10d20e00009019a2ca0000be2d30e320e1241421402cd16030b05415c05c1282ca1d52b40c70902480b720e0000e90e72ca2db0bb2ca0003040be2d30e320e1491241402652cd16030b05415c05c31015015f06f0e80e72fd2db2dc10d2fd0001f51d50ea0c72c52dd24800106f0002c43043040003042d320e312149,
0xe10b71d30ba0bb1cb1b101901c2d330b0be12b0262f30e81d50c70d82331d50001b130b02f25930c0da0d60d913c15023e1b10001541b12571ae0d40d21da1610e90d61d52590c80d802f23903312813b2351b10001802590d61611b10c910425403631203306e1b10000901870191540052bd0bb1dc1160e11802590da0d923215014d1f00e10002571f502f2590d60e11610e100031203313c06e0e81041f52e81b11180d619b1f50001d311624e1ae2ea02f3120330be13b13c2970c80d71cd1b10e80e71032bd2bd0002ec2ea1032e92ea0001802ec1091082ba15014d1f024e00018512109109100020e0de24e0b70b80901871cb1dc0190910910003050472db0e70911d50c70910002e13050e80e90e71071da2db0c90ca00f1ae2bb23c14414122f3050001f51d50ea2ea0c70540770911ae3051b02dd0dc1681c924c1140dd19f3050001d30ba0bb1cb23d1870191de25724e1d52fd0c70d831323313824e0000e80e90e71da0c90ca0e12590540771ae1b010d24e0be12d313,
0x2d326e27000027007702f2083120192700002fe13c2f12ec01901c30b0262f02600e80c81cd2700001031091082c62f10000be2d32f11572ec1031091081ca2c60e713b1cd2970c815700015707718002f15a1901ae0330ea10913b13c2e92970010d71a12700e015700014d1442430c91cd0e80e90e71071ca23c1091352ec26515a2f12f100023212d15014d2d326e14418d05c30c04e1540052ea2ea00002f15a13418d2141100c91cd18d0002fe31202f26e0000ba0bb1cb1160cf1b509123312b1351382d33130471802672fe0d615023e0910000be2d30910ce18723215415014d1441f02c91ae1ca2390e70c91cd0910001c90e71cd0c919413809104718004e26726e0d60050fa30c0910001ae31116605415426730c0d60fa0910002382391441940001ca1c910d1c90002b32450be1b50001b51861860001941861860001860911860000910a01892711da0910001d52ca0b71d30ba0bb2b91cb2b30be2450d80d91cd0e90e71101da0ca0d41ce1b410d04718004e30225b04b1da,
0x2381ae00f24824a0190751872490ce23800004704e2482490190ce1872380002332380be14415014d2c90fc1b02c900027018512124b27000022f0ba0bb1cb1160cf1b524b0ce1c90e71cd0c919412b2d324800f0471ae24b00023319419400018723201912d15014d2480fc1f000f1b01ae2c923314424b0001cc0b70b81cb24b22f22c10722f0001ad15014d0fc24a1b000f0470ea1092e11ae25319c1cd0e71071a10991070000c90dd1f61942391071143132cc14719c00007707505c0fc0002320d01390770752491ad0e30472ec2e11090fc19c1ad00024a19000f0470ea1091ae2530dd0e01cd0e80e71071a123c1281390000be12d12b2320d020813924a1900470ea3132530dd1cd22f0e80e710714723c22f0000770752fe24913915b2f12ec1390001872080752491ad0470fc2e120800001901c2d312d2322080d007524b24b0000a01210a60911cc0b70b81cb27027000027022c0be2cb1071081cd0c815701901c30b2600262700003122ec02f1570002ea0d015727012d150,
0xa810d0001b02530ea2520c80c920a0dd2362351f61442df2ad2af0bb10d0e82de2e316810d0001091151cb2df0d617026f2df0001cd2520e81682af1091cb2de0b810d1cc25200030c2fe0190a40be16905e28b17b02a05c14c14d0db04728a3111ae11816823601f0c81411cd2b00e80db0002482492970db0db00015b15c2482492970db1690001b51691b50001070a00a20a430b02602f30c15012514e32216904e2ec1cd0e82f02f11cb0cf23e23226d0ce1690000c80c926826926a08023e1cb0bb2f12ec2ec0000cf0d623e23e00028a3271691cd0c80c926926a0803130be14031128816f1690000e80e71102f02f11cb0cf1692321c90ce16900000f04732232200018510710700022f0ba0bb1cb1160cf1b51b50001cc2ac0b70b80be22c22f0002380bb1cc0b724b22f0471070be19c30f13c2fe2ad0771091b010700014e14c2ad0fc1091b019c0002d310710700024a0770752490d023215014d05c22f00000f05424a0752490d023215014d05c24b0001cb0b80cf1cc0ba2c9,
0x802642ee02a1032862120000b80cf1cc0ba0bb21221200007e02a00f26a26a00015a00521201c1730802f60ea2b12aa1041a92f31492652120000181270fa2332120d61310262683222120001af0a22f21cd2ed0c80c92eb0ba0bb1cb1160cf2780051732f427516f27800007e27815416f2f42780002eb1cc01c1731720b82722eb0000e90e72f20051c92eb1cc01c0b70b82612f20000ba1c91b90ce1c90001b518f1af0a20a422f30c15012712514e30b0262ec0e80e72f01ca1091cb0b80cf1cc2321c90ce2ec0001cd2ed2ec0360a830f0ae2ec00002f15a2f20e91cd0c92780cf1cb2740bb01c2eb22f0001b522f1b50002c822f0ba0bb19a2b30ce13d1c92b40e722f0000a01851850001271260db0540771801ae26b17b26924a1b02530ea2ae15b0e32c80c81cd0e828d2af0ba1091cc1cb0b82c800018c2350e80990e02c82df2c80002893270e81461cd2ae0c80c90dd2351f62df2ae0000a20a415a0a802b2691cd0c826900010d24a20d02f14d26b20b0d026b00010d0a20a4,
0x1cd2ed0c80c92eb0ba0bb1cb1160cf19412b1382d327516f0363112eb0002ec0bd1231222782c92780001092c92c90002c92a81cd1e10c80c91ac2b00ea1b007707508001612731220a00f04716030f1322c90002492480d00ce0b800120a0b11dc1cb1311502ab3132f12c611403630820a0002b12aa0010fe1cc1cb1040cf2b012614923f1602650d600f0542682b00001ac1ca00f0470ea30f1a31311ac0000e80e90e72b02b11ac12614900f1602a80001cd0c80c91910ea1b01ca07515f2a80b80cf1cc20a0ba0bb1312de10c1e10ce24900f04730f1e10001cb2732110fe0d02a820a1362a80002c928c0e91cd0c80c926a2c90002c91cb0bb2ac28719c08032224a2c90000b80cf1cc0bb2c91cd0c920a13132224a2480802c900020a23912620a0000e80e90e72b02b11ac1262c93221312c90000a21091090002120e80e90e72b02b128c1ca14912615a0052652f01091cb0b80cf1cc2330ba1312f332201c26701823e1501090001cd0c80c926a15a0052121cb0bb1cc2870b7173,
0x15014d0fc1540002e32dc16826f0002e51c016813f00030b01316f1702e530c0752e30f50f92b92ba15005f00012d12b1a21a200015f05f26401323312d12b1a223300023312512813f24122a2211901490cb0cc07726526323300001915b15c2dc2db10c26400030b01330c0be0540771802e502d2640b72232241ae0cd2332330001211271262280cd0cc1e90f71122de15317b07515c05f26f05405f0000c50a60c50000a60a21210a60000c502f0c500002f1540051613300cb0cc02603312512423002f00030b02602f25d30c0cd0cc0fa02f0001211271260a422830c0cc05415a2560c500018f15d08f0a20a40c525f12715a30c08f0002e41ca15f2e017c0bb0f72d31731e90be2740cd0b82241e51271251502f108f0001210c52e41ca15f2e017c0bb0f72d30be12b2bb15d00015d15f2dd15f00025f1732e22580ba0bb1161ca0000a625f15a00530c30b02625d0cd0cc0fa0c500008f0c50c61ca0c60003091853090001860c50c61852eb18500027812012127018f1af0a62f2,
0x29f31a1371540000bb10c2802a015412e2450002e32d32810bb10c2802a015412e19000012a12929e29d10c2e30000a115f2641a22800130bb0bd12929d0b10001c00a115f2641a22e00130bb0bd12929d2b90002b90bd12312012224122a2211261490cb0cc26323325f1c015a25d1560260332330002e41ca1c00000a215f2642e02610bb0b81e52242f115023300026531808f0a226416026305426300020625c30f1ae14e23a2390df08f00008f0c52332b92b90002b912112712620222817b0cd1e90f711226f2de2b90001542e31901c000f0472e60b10f510c0f92b91e91501ae0cd2bb1a11441181a32b90001430f71152de17b2770d30cd0cc0fa1850b12311440b72450b100014d1ae2c21850001eb0d30df2311501ae1a10d30001e90cd14317b2770df1eb1ec1181430002de0bb1430be2bb2cb1ae14300031131014c1432cb1430000770751612de2e32dc0f700f1e90cd25d02d1723120333210be1242972e30000f50f92b92ba15014d0fc16100013f07526f0f50f92b92ba,
0x2e52e63131a018e0ba0bb1041161532233031ae14c1152c218e00018b0b70b80dc26001717b14c18e18e0000f510c0f918b2fa0b70b802d2601a00001c02f52000b70b80dc1dc2db00f0473131540171ae14c1a023a0f50f90cd1e21e200022a12301719a1ec0f501700012814e22a1540002f50801732e52f50003302051721231282e52fe0772f50000a00a11c01e901901c13f2450f510c29d2a31381352a23222dd0770803301c11721182f51c100017b0753302e517313f0002002810b70b81dc1e90001e70e81e91e70002330a02b90b131a15413f1e924517b0753302e51732002810b70b81dc1e900010c0f928129d2a31e91381350cd2a23222dd0770801bf1c11181e90002de2dc0bb00f04729d2a31ae24500001c13f28107510c26f13f0000bd0be2d30a301313f07707526f0f50f91871e90b73211540001a21900bd2d32452db00f04715431a13f1680770750fc28303d0f50f913c2d431a00028003e31a0f717b0751e925c2850df14423b1ae1372a531a00012e12f1542a6,
0x1f00000da2062590b60770b60002a52a62821501680fc2dd2630001c10bd0be2d32631c10002630a00a10a31c00131a12411441412a62630001401422a52a62821501680fc2dd1a100025826326300026315f2640132630001c026320412412614014205f0fc1f02652dd2e625c00f1ff0cb0cc22e0dd2311ae1a119f11526300024120222829714414117b0cd0da2b63250f518a26f2040000a20c502f2581262972580001c12041c10001e50a220425f15a00508201c0161271251283122210260cc25d2040000c52631230172050cc15a20420400018f25f15a0822fe2040170cc0820001251282412211490cb0cc26125d0b80822580820001e215f2641e51e500018e30318f2e42e01730bb2740b80da1a01e51271251502f11e50002631a03030cc0172fe0772e51731722723030001231222210170002242280b712426004826512314922a3030000b80da2241a000012712512824122a2211490cb0cc26326300017c18e12512815424122a2213131490cc31818e000016054077180,
0x30f0332e52dd2e614702d2422d30e32551ec2b42b513814c11511809919f23a0df2420000ba0f50fd18b1ec0dc1ec00012d12b2b62c00ba1152bc2420002421282fe0540771802e52dd2e61682350191722d306d12d23500031231302d14723512d12b2b62c00ba1152bc23500029721018b0da0ba2352b41ae23500023712b2d305f29724226418b0da0ba0bb2592062b31801ae2420000bd0be2d30b512115d0c505f2642cc2971f12422370da0822592060771801ae2e63111ab1370fd2b42cc0001281441412b60ba0f52db0472e10fd1f122b2300da1f100012414014226533004625c2311281440fc2c52b62e61040f50fd2cc1ec1150dc0df1e42cc0000600dd23123f08f0cc2310000cd0dd08f1a60dd00023b2390df2a60000a01f00b51401422a52a62a41500f510c2b52e22db0fc00f0472e61ae1181a30b50002972422370da0b513708201317c3110a51802590b500015f1c00b608200017c31031104e3180002a52a613513812f2a410c2e22653182630b50b50001441412a6,
0x2db0ba0bb2b228015f1a11c01370000e31c000f0471ae2a52441370b808231113700027f19e0e313a1401421c023b26326500f0470dc2802553250df0dc00023912012a1290a023529e27f29d0f50f90bb32a28001c15f16816632932900002912115d0c518a12b18819e00f04712430f2422a62392e60cd1181e62390002d331218a0bb0f72db2cb2bb00f0471ae18a00018a07516126f2de18a0002e503616f2e618a1180da1e618a0000a02352d32810ba0bb2b30292b228014915f2a01c026326514533016132f0290000e81c12cc1c10002cc05f2cc00005f0a02e32352d32810bb10c2802a015f26f12f1c007528505f00012d12b29f23500012012115d0c523512424205f05f00005f04704e2dd2dc16105f00005f12d12b2c01881a30f700f30f2a62e62900fd10411619d05f0002d305f3123132642a62e623a1ec05f0000770751612fe26f2de14e0bb0f72cb2a60002e52dd02d00f25523a1371a32392a61180cd0df12f1eb2ba0f923a0002b423114c23a0001282fe054077180,
0x19e0cb0cc32a1e60bb11829d2a213132a00019e1881bd13502a1ff19e0002a32230bb1160da00000f0471ae1ff19e13b19e0000da0a00a10a31c01e901c2d313f2450f51870cb2822dc30b16104720416100013e13d2fe2820541732562820000da0a20c502f25f12715a2fe0da0001e215f2b30e315b2b418f2e42e017c17217318c2741241260da1a01e61502f10da00000f0472b430b2040772a62fe30f1252b40002e52e602d0fd2f820400012712613d2fe19e0771ae2e62b40fd2b40002dd1bd1722dc0771272fe2b30002e417c1721720000bd0be2d31372582041882db0ba0bb2b32b21381261423182dc15f1c01420000e31c000f0472310750dc26f1611271262042040003113101541422040dc0002e52e61681183111e61540cc2041ff1242310003290bd0be2d313712115d0c52dc0e300f0472310dc0f50f91612ba2e512f1683102ba00017b07518c2552e61241401422310fd2b614423100026f2de3100bb12f1422e12b80fd0dc0002dd1610752dc2dc0000a01f00dc137,
0xa00a31e91c001c2d313f2450f51870da0b70cb25e2821382dc0a71870001560c502f25f12715a2fe1a00001c02f52000b70b81dd1dc0fd2db2e10471560000a20a115f1561251242fe18c1720771802e60fd1182b71720001a02411561261560001281a02fe1e721f1472200d21dc3170481803131a00000cb0cc22e1dc1473170481803131e700022a2211490cb0d51601dc31700f2dc1560002050a20a115f12312201724122a0cb0d51261491dd1dc31716026500f2601d40192050002050a01e91c001c13f2450f50da1dd0b725e0cb13324122113b2050001231220172412050cb0cc0d51261dd1dc0fd0261c02f52e12db04720500015a25d1560260330260001e71c11c10001c11e80e91611c10002ba1611610001421611610001612f11610002f10a00a21231220172412050cc12615a25d1560260332f10001bd18f1c00a115f1231220172e017c2410cb0cc0191262611e61a02f11502f100032a0a112312224122a1261492651601bd00f1bd0001e21e901c13f2450f50f90da,
0x2be2c01240f70f903330f1f22a60b82e516802d2de15325c13f0d218b1dd0ba2a60002d30a51721dd0ba18b0b81f322c0f71ae2bb1660000a02352d32810ba0bb1162801f20820820001871f11870001f10bd12012a1290a023529e27f29d0f50bb1dd2800cb15f1681662541f10001a11f11f10001450a512c12d12b2352c42be2c015d1f11240f70f900f0331531f10002203171e71610a02352812dc0ba0bb12e2802b22631451450001210c52dc16100001c2d312c12d12b23502f2c013f0f70f92de3170001c015d0a02200000471721dd0ba0fd2812e10c51e70000be2d30a51a112115d02f2dc0471721dd0ba0fd2e11a10000b70d22571720000a01c01a12db0472e10fd1dd0b70d22571a10000ba0bb2802b21a11a10000e31f10a00a515f0130a500012115d0a62dc1f10001870bd0be2d32580a20a115f0e317c2dc2db1260ba0bb2b21870001722581c01f11241261402dc21f3220cb0cc15422e2580002411f11f10000a00a31f01c00132411a11720002051871870001721a0,
0x1c15f0f925c1f61803212a40002a40a50bd12929d2a40000da0f529e2a428313814004e13f04a2a40001dd0b70d20da0190802f80da0002e30a522031726f2db00f0471721ae1dd29f0f512f29e2e30000e92a30a101d1c01f02051e90a301c2d313f2450f51dd0b70cb25e2821382dc0a72a30001f12352e32d30a522026f2db0471722e11dd0fd2a30000bd2e32e30002db2570470da0000ba0bb10c1dd1162800d201c15f26f25704e26f0002410a113b1491c02212650cb0cc25d1dd0771800fd2e601d00018f01d0e92442440002440da1f02352a32a10bb24400022a2352a12440bb0f70b82a31f40bd0cd2d30a52590771802e61720fd1dd2440001ab0da2352a10bb0f72a31f60bd1441410cd2d328522d2db0770b70e325901d0002251412a30da0ba0da0000bc0941920c20c30c401d19200011a0e82a501d0251ab0ea01d00004902504c2a51ab0e711f1e829f0c711a22511a00001d00702524100209629f0e50250000ea0e604904900008212115d0c516100f04716612d12b,
0x3e00024113b1492212650cb0cc1dd20625d0f518029e1ae29e0002352552a62a60002a60e81292a60002cd12f18c1c71491381292813210bb15f28012900001c2d32801290bb29d1290002810ba0bb2801f21162a00b60f91c61f60773213210000bd1441412d329f2851380770753182a703915f11004b2d613800017b02a12f26503e13c13501c05c29f27f18017014416831204a03914612f00012a12e12f2dc29f0471ae12f0001a913b1492cd2cd0002e30da1f02a62a60002a613b1492a42651c72a600018c17b2a626503e13c1350fc27f2e51682a600012a12f2a61a82a60001910da0da0001ca15f17c2e02d30bb0bd12929d2550001ca25a1ca0002652cd2cd0002552cd15f2803100f707504e15c2fa3110f513829e2cd0002550ba0bb2801f21162a001c0b60f91c61f60773212550002552d30bd12929d2550002812db0bd14000f0471722e11ae30f2551102c114b09922e2550002e31a913b1492a40da0002a41c01c515f17317c2a40002652a40ba0bb1dd2801162a00d2,
0xba18b0000e91f11f10001f11f41f100018715610c15f1c517c2e01730bb0f72740b80d51f40cd2241251282211f40000bd0be2d315018725826415f0131870001502411441411a715000012414021f1a70cb0cc15022e1500002051561122411282fe0540771802dd2e61ae15b0fd11828e1852bc2b710c10c0001241261492dc16000f1120001f112012115d2dc00f0471ae0a00be12d2c00f71121e726415f30b1531f10003171e71e70000a52d31721dd0ba0fd2e10a00000a02442440002442a32440002a32a62a30002a60a11ca2012a60001380be1e901901c2450e802a13b1492651c71730802012f81360ba02820100029e13f2450f50f91dd1f60b70cd25e22414f24500003e0e824302a13b1492651c71381e92d30801332dd32213800020217b02a04b26528313c0f92281f60cd02a00014d14c29f2852a72271351ae07711009932225b04b03630004b00024113b1492212650cc0d525d1f32431800f725c1f60df24300029e1f01e901c2d313f24513303e0f51491dd2270d2,
0x6d1231220172410cb0d51261491dc16026500f2602db0192640001122411282282fe0cd0540771801f62dd2e60f70f911515b2de18506d17b06d0002f52000b70b81dd1f31dc1d40f700f0471f61ae3130cd2bb1541262281d40002641231220172412430cb0d514915f31026515c2602640002d325815f1120e30132412dd2db2641280fc0ba14d2b82640002431281502002fe0b70b82970541801f31dc1261ae0f72bb2580001502581500001201210f50e82be0f50002be1ca15f17c2e02d30bb0f70be12b2bb2be00016100f0471ae24612d2c02be1101241492e603d0752be0002d30e317209931331214e14c2fe0fc1702e631011017b1f623c25c0cd0df14724624600014412414914030f03d26514e07525c22e2e60991100990002be1a914414400015d16100f0471ae18b0a52d31661721dd0ba0f52e123012414930f2c314e1442c22c01150f500029722b2570d525416831114e14c2302c20991152300000be12d2c00f70f91f30b818b15f15b15330b18b00031717218b1dd,
0x1411472fe2231561800b70b815f31304822a0001201211610470a00be12d12b1e72c015f15b0f70f930b15315b0001ab1231282cb1ab0000e32251412230b70b81f31dc22c0f713d2cb2cb00012116100f04718b0e30be12d12b2fe2c00771102e60e30002d30e317219a22c22d0ba0b81411a50e30001a614116612b18b18b0001f11c51f10000f51c50e825e1c50001031c81ca15f17c2e00191730f72621f60b70cb0cd0172d30be25e22415425e0002bb15f15c0be06d1231220172410d51261491f31600f700f2172c71031030000731231220172410cb0d514931026515c26015c0002d31120e30730730002460be2bb2bb0000d21231220172410cb0cc0d51261492061f31dc2650330f725d0662bb1ae2bb0002281241261492dc26500f04725c1ff1ae0d20d51f31dc0f72bb0d20002411282fe2280771800cd2e61f61102280002431231282d31442002fe2970540771801262dd1ae2462460001412260cc21f1241351441440002641c01c51c815f17317c1c50002640be1d415f,
0x9209f0bf29109f00009209f09f0000bf0920920000b908e0bf1920c40bf0003090e60e50c60c20c30c40c70c40001c10c72440c700024424124400022a0a60a22410e92050c51a018f25a25f0be1501732410000bd2052050002410c50a402f1c812715a30c2410001231220172411910cc1260262410001201210a602f0a60001f118f1ab0e91a615b22a123128]

def ψ9 : ∀ v, v < 24 → (Tm 0x20c9).testBit v = true → v < 5 ∨ (7 ≤ v ∧ (0x20c9 : Nat).testBit (v - 7) = true) := by decide
def Γ0 : ∀ v, v < 24 → (Rm 0x20c9).testBit v = true → 5 ≤ v ∧ ¬ (7 ≤ v ∧ (0x20c9 : Nat).testBit (v - 7) = true) := by decide
def υ1 : α4 0x20c9 δ5 β6 β7 δ6 = true := by decide +kernel
def υ2 : τ 12 12 4095 255 1757 45 (Θ ν6 δ5 β6 β7 δ6) (Φ δ5 β6 β7 δ6) κ5 = true := by
  decide +kernel

-- params: depth 12 tokBits 12 tokMask 4095 perChunkM1 255 steps 598 chainFuel 51 nfixed 1179
def ν7 : Nat := 0x1000001010556000000000000000000000000000000000000000000000000000000000000008c00000000000000000000000000000000000000000000000000000000080008880000fffffffffffffffffffffffffffffffffff
def δ7 : List Nat := [0x7,0xb,0x13,0xd,0x15,0x19,0x182,0x400082,0x60002,0x184,0x400084,0x20104,0x60004,0x440004,0x188,0x400088,0x20108,0x60008,0x440008,0x20110,0x60010,0x440010]
def β8 : List Nat := []
def β9 : List Nat := [0xa82,0x8882,0x100882,0x18082,0x808082,0x110082,0x40602,0x2a02,0x22202,0x1c02,0x80c02,0x5402,0x44402,0x804402,0xc0402,0x3802,0x7002,0x203002,0x301002,0xe002,0x2a002,0x222002,0x54002,0x38002,0xa8002,0x2a0002,0x1c0002,0xa80002,0xa84,0x8884,0x100884,0x18084,0x808084,0x110084,0x704,0x1504,0x800504,0x11104,0x201104,0xa00104,0x40604,0x22204,0x402204,0x1c04,0x80c04,0x44404,0xc0404,0x3804,0xa804,0x88804,0x7004,0x203004,0x15004,0x301004,0xe004,0x406004,0x2a004,0x222004,0x602004,0x80c004,0xa8004,0x150004,0x2a0004,0x1c0004,0xa80004,0x700004,0x708,0x1508,0x800508,0x11108,0x201108,0xa00108,0xe08,0x2a08,0x22208,0x402208,0x1c08,0x80c08,0x5408,0x44408,0xc0408,0x880408,0x3808,0x101808,0xa808,0x88808,0x180808,0x7008,0x15008,0x111008,0x301008,0xe008,0x406008,0x2a008,0x222008,0x602008,0x1c008,0x80c008,0xc04008,0x38008,0xa8008,0x2a0008,0x1c0008,0x380008,0x700008,0xe00008,0x710,0x1510,0x800510,0x11110,0x201110,0xa00110,0x22210,0x402210,0x1c10,0x80c10,0x5410,0x44410,0xc0410,0x880410,0x3810,0x101810,0xa810,0x88810,0x180810,0x7010,0x15010,0x111010,0x301010,0x406010,0x2a010,0x222010,0x602010,0x1c010,0x80c010,0x54010,0xc04010,0x38010,0xa8010,0x888010,0x2a0010,0x1c0010,0xa80010,0x700010,0xe00010]
def δ8 : List Nat := [0x9e,0x11e,0x21e,0x2001e,0x4001e,0x40001e,0x40010e,0x20020e,0x240e,0x40040e,0x40800e,0x41000e,0x12000e,0x42000e,0x82000e,0x40116,0x80116,0x100116,0x400116,0x200216,0x400416,0x410016,0x420016,0x400906,0x42106,0x102106,0x408106,0x480106,0x9206,0x108406,0x208406,0x408406,0x410406,0x120406,0x420406,0x204806,0x420806,0x49006,0x409006,0x421006,0x841006,0x812006,0x124006,0x411a,0x811a,0x4011a,0x8011a,0x40011a,0x421a,0x821a,0x2081a,0x82001a,0x84001a,0x490a,0x4090a,0x40090a,0x4210a,0x8210a,0x10210a,0x8410a,0x10410a,0x4810a,0x40810a,0x48010a,0x920a,0x8120a,0x80120a,0x8420a,0x20420a,0x10820a,0x20820a,0x9020a,0x1240a,0x42040a,0x2480a,0x41080a,0x42080a,0x82080a,0x24080a,0x84080a,0x40900a,0x82100a,0x84100a,0x81200a,0x84200a,0x24800a,0x49000a,0x92000a,0x4912,0x40912,0x400912,0x42112,0x82112,0x102112,0x84112,0x104112,0x48112,0x108112,0x408112,0x480112,0x9212,0x81212,0x84212,0x204212,0x208212,0x810212,0x12412,0x210412,0x410412,0x420412,0x24812,0x204812,0x210812,0x810812,0x420812,0x820812,0x840812,0x409012,0x841012,0x812012,0x842012,0x920012,0x49c,0x109c,0x2009c,0x4009c,0x8009c,0x8021c,0x20801c,0x82001c,0x84001c,0x248c,0x2048c,0x2108c,0x4108c,0x8108c,0x4208c,0x8208c,0x2408c,0x24008c,0x920c,0x80120c,0x8420c,0x20420c,0x81020c,0x90020c,0x1240c,0x10240c,0x10840c,0x40840c,0x21040c,0x12040c,0x42040c,0x2480c,0x42080c,0x82080c,0x84080c,0x4900c,0x42100c,0x82100c,0x81200c,0x24800c,0x92000c,0x2494,0x20494,0x200494,0x21094,0x41094,0x81094,0x42094,0x82094,0x24094,0x84094,0x240094,0x4914,0x40914,0x42114,0x102114,0x48114,0x108114,0x9214,0x81214,0x84214,0x104214,0x204214,0x108214,0x208214,0x810214,0x900214,0x120414,0x420414,0x204814,0x210814,0x420814,0x820814,0x840814,0x421014,0x821014,0x812014,0x842014,0x490014,0x920014,0x2498,0x20498,0x200498,0x21098,0x41098,0x81098,0x42098,0x82098,0x24098,0x84098,0x240098,0x4918,0x40918,0x82118,0x102118,0x84118,0x104118,0x48118,0x108118,0x204218,0x90218,0x810218,0x900218,0x840818,0x812018]
def κ6 : List Nat := [
0x4e05a05b0cd0cd00004d0660680cc0cc00003604b04d0cb0cb00002d0360370ca0ca00002c03f0410c90c90000340620660c80c80000230340360c70c700001c0230240c60c60000540610690c50c50000150610620c40c400001501b01c0c30c300000f0140150c20c200003b04604e0c10c100001907c0800c00c000001903b03f0bf0bf00000e01901b0be0be00000a0460470bd0bd00000a00e00f0bc0bc0000120300340bb0bb0000090120140ba0ba00000603a03b0b90b900002504f0580b80b800001d0790810b70b700001d02502d0b60b600000704f0530b50b500000701d0210b40b40000020070090b30b30000750b20b20000420b10b100002f0b002f0000750af0af0000420ae0ae00002f0ad0ad00006a0ac0ac0000010ab0ab0000750aa0aa0000420a90a900002f0a80a800006a0a70a70000010a60a60000420a50a500006a0a40a40000010a30a300008b08c0a20a200008a08c0a108a00008a08b0a00a000008908c09f09f00008908b09e09e00008908a09d09d,
0x2602a0f80f800000507a07c0f70f700000500c00e0f60f60000030050060f50f50000690770780f40f40000680850870f30f300004e05a05b0f20f200004d0660680f10f100004105805a0f00f000003604b04d0ef0ef0000240800810ee0ee0000620700780ed0ed0000340620660ec0ec0000230340360eb0eb00001c0700710ea0ea00001c0230240e90e90000540610690e80e800001b02a02c0e70e70000150610620e60e600001501b01c0e50e500002104704b0e40e40000140210230e30e300000f0140150e20e200003b04604e0e10e100001903b03f0e00e000000a0460470df0df00000a00e00f0de0de00001206c0700dd0dd0000120300340dc0dc00000603a03b0db03a00005d07a0870da0da00000c05d0610d90d900000c02602a0d80d800000507a07c0d70d700000500c00e0d60d60000030050060d50d500002504f0580d404f00001d0790810d307900001d02502d0d20d200000704f0530d100700000701d0210d00d00000020070090cf0020000680850870ce0ce,
0x12312300005d07a08712212200000c05d06112112100000c02602a12002600000507a07c11f00500000500c00e11e11e00000300500611d11d00007808708811c11c00006907707811b11b00005b06806911a11a00004e05a05b11911900004d06606811811800003604b04d11711700002d03603711611600007108008811511500002408008111411400002402c02d11311300006207007811211200003406206611111100002303403611011000001c07007110f10f00001c02302410e10e00005406106910d10d00002a05405810c10c00001b02a02c10b10b00001501b01c10a10a00004705305b10910900002104704b10810800001402102310710700000f05305410610600000f01401510510500004607c08510410400003b04604e10310300001903b03f10210200000e01901b10110100000a04604710010000000a00e00f0ff0ff00001206c0700fe0fe0000120300340fd0fd0000090120140fc0fc00000600900a0fb0fb00005d07a0870fa0fa00000c05d0610f90f900000c,
0x9d09e0a006b14a14a00009d09e09f0a008a0a214914900009d09e09f0a008a0a214814800009d09e09f0a008a0a214714700009d09e09f0a008a0a214614600009d09e09f0a008a0a214514500009d09e09f0a008a0a214414400007808708814308700006907707814207700006808508714108500004e05a05b14004e00004d06606813f06600004b08108513e04b00003604b04d13d03600002d03603713c03700007108008813b08000002c03f04113a03f00002408008113913900002402c02d13813800006207007813707000003406206613613600002303403613513500001c07007113401c00005406106913305400002a05405813202a00001b02a02c13113100001501b01c13001500004705305b12f04700002104704b12e12e00001402102312d12d00000f05305412c00f00000f01401512b12b00004607c08512a04600003b04604e12903b00001903b03f12812800000e01901b12700e00000a04604712600a00000a00e00f12512500001206c070124124000012030034,
0x1716f16f00009d03505605916e09d00009d02b07f08216d16d00009d03d07e08416c16c00009d03306f07416b16b00009d02206f07216a16a00009d02203d04016916900009d03206e07416816800009d01a06006316716700009d03106d07416616600009d03105205916516500009d02806d07316416400009d02006d07216316300009d02005f06416216200009d02005205716116100009d00d01f02216016000009d04406b07615f15f00009d01e06b07215e15e00009d01105005515d15d00009d01103903e15c15c00009d00806b06e15b15b00009d09f08a07415a15a00009d09f08a07315915900009d09f08a06d15815800009d09f08a05e15715700009d09f08a06b15615600009d09f08a05015515500009d09f08a04415415400009d09f08a03915315300009d09e0a008315215200009d09e0a007415115100009d09e0a005915015000009d09e0a007314f14f00009d09e0a007214e14e00009d09e0a006d14d14d00009d09e0a001314c14c00009d09e0a005e14b14b000,
0x9e03c07d08419319300009e03c06006719219200009e03207d08319119100009e03206e07419019000009e02906e07318f18f00009e01a03203518e18e00009e03106d07418d18d00009e01302802b18c18c00009e02704504c18b18b00009e01f05e06418a18a00009e01f05105718918900009e01805e06318818800009e01804504a18718700009e00d07b07e18618600009e00d04504818518500009e00d01f02218418400009e04406b07618318300009e01e06b07218218200009e01e03904018118100009e01705005618018000009e01704404a17f17f00009e01105005517e17e00009e01104404917d17d00009e01103903e17c17c00009e00806b06e17b17b00009e00803903c17a17a00009e00801701a17917900009e09f0a208417817800009e09f0a208317717700009e09f0a203217617600009e09f0a201f17517500009e09f0a201817417400009e09f0a206b17317300009e09f0a204417217200009e09f0a203917117100009e09f0a201e17017000009e09f0a2,
0x7d0841b81b800009f03207d0831b71b700009f03206e0741b61b600009f02907d0821b51b500009f0290600651b41b400009f01a0600631b31b300009f01a0320351b21b200009f03106d0741b11b100009f02806d0731b01b000009f02805f0651af1af00009f01302802b1ae1ae00009f02707b0821ad1ad00009f01f05e0641ac1ac00009f01805e0631ab1ab00009f01804504a1aa1aa00009f00d0450481a91a900009f00d01f0221a81a800009f04406b0761a71a700009f01e06b0721a61a600009f01e0500571a51a500009f01e0390401a41a400009f0170500561a31a300009f01704404a1a21a200009f0110500551a11a100009f0110440491a01a000009f01103903e19f19f00009f00806b06e19e19e00009f00803903c19d19d00009f00801701a19c19c00009e05908308619b09e00009e04c07307619a19a00009e04006406719919900009e03e07f08419819800009e02b07f08219719700009e03d07e08419619600009e03307e08319519500009e02206f072194194,
0x1dd0000a003106d0741dc1dc0000a00310520591db1db0000a002805f0651da1da0000a002006d0721d90720000a00200520571d81d80000a00130520551d71d70000a001302802b1d61d60000a005107b0861d51d50000a002707b0821d41d40000a001805e0631d31d30000a001804504a1d21d20000a000d07b07e1d11d10000a000d01f0221d01d00000a003805c0671cf1cf0000a001602e0351ce1ce0000a00100430491cd1cd0000a001003803e1cc1cc0000a000b0430481cb1cb0000a000b03803d1ca1ca0000a000b02e0331c91c90000a000402e0311c81c80000a00040100131c71c70000a008a0a20841c61c60000a008a0a20831c51c50000a008a0a20641c41c40000a008a0a20451c31c30000a008a0a20431c21c20000a008a0a20381c11c10000a008a0a202e1c01c00000a008a0a200b1bf1bf0000a008a0a20041be1be00009f0590830861bd1bd00009f03e07f0841bc1bc00009f02b07f0821bb1bb00009f03d07e0841ba1ba00009f02206f0721b91b900009f03c,
0x3105205920105200008a05107b08620020000008a02707b0821ff1ff00008a01f05e0641fe01f00008a01f0510571fd1fd00008a01805e0631fc1fc00008a0180510561fb1fb00008a01804504a1fa1fa00008a00d0450481f900d00008a00d01f0221f81f800008a01e0500571f71f700008a01e0390401f61f600008a0110500551f51f500008a01103903e1f41f400008a00803903c1f31f300008a00801701a1f21f200008a03805c0671f11f100008a01604304a1f01f000008a01602e0351ef1ef00008a0100430491ee1ee00008a01003803e1ed1ed00008a00b0430481ec1ec00008a00b03803d1eb1eb00008a00b02e0331ea1ea00008a00405c05f1e91e900008a00402e0311e81e800008a0040100131e71e70000a00590830861e60a00000a00400640671e51e50000a002b07f0821e41e40000a003307e0831e31e30000a003306f0741e21e20000a002203d0401e11e10000a003c07d0841e01e00000a003207d0831df1df0000a003206e0741de1de0000a001a0320351dd,
0x22607f0000a203c07d08422507d0000a205107b08622407b0000a202707b0822232230000a202704504c2222220000a201805e06322105e0000a201e05005722001e0000a201e03904021f0390000a201705005621e0170000a201704404a21d04a0000a201105005521c21c0000a201104404921b21b0000a200803903c21a0080000a200801701a21901a0000a203805c06721805c0000a201604304a2172170000a201602e0352162160000a20100430492152150000a201003803e21403e0000a200b0430482132130000a200b03803d21203d0000a200b02e0332110330000a200405c05f21005f0000a200402e03120f20f0000a200401001320e01300008a05908308620d05900008a04c07307620c20c00008a03e07f08420b20b00008a02b07f08220a20a00008a03307e08320907e00008a03306f07420820800008a03c07d08420720700008a03207d08320620600008a03206e07420520500008a02906006520420400008a01a06006320320300008a03106d07420220200008a,
0xe10c21cd1600e31610000940ac0a30a408d1a72151c212d0e10f219e2050b50bd0e41611610000940ac0a30a40d80d90d61e812803b1ef1a72152170e512d1141e419e0ee0bd16216200008d0a30a40940ac1101810cb0b41a717a19e03b04e12e1051e801e0d61091ca1cb0e11090000940ac0aa04a1ca1ea09a1cc0fd11110a1050961cf0da0f403f05e01a05401705910c08511c1e00da00009408d0a30a412803f1e80d51460b317917a0bf0c91b003f0000940ac0ea0ed1ef1cf01511111811b21b21c04e09a0000ac0940d90d61cf1e81111281cc1ef0e504a0000940ac12512b1e80d60d71ca1e00ed1cf1111182151e00000ac0941cc1ee1050df1e01e00000ac09411511c1cf0ed0d91cc1ca1ea0fd10512509609a10404a22203f11c0000a40a30ac1451560920a715600008d0a40a400008d0a30a30000940ac08d14408d0000940ac0a60a81c01c00000ac0940940000ab0ac0910a60a708d0a30a414a0ac0000af11c05c02b00002f0050950ad0f720f0a20000a202b07f082,
0xd70d52001ff0f020000008d0a40a30ac0940b60b70b41ad1b51bb0b90c61661790d61051001bf09c1bf00008d0a30a40940ac1491820870b60b70b41ad1b517b0b910516603d0e112509c1c21001740000a30a40940ac08d1c00ad0ae1c11710aa0a515a1ea16f17411011118318205c0cd0b70870771bd1ea0000ac09411805c08707707003e0fd0961651e80d60d70d50e01ea0591ef1310f01ff1ea0000ac09409810000809b1650000a30940ac16f0fd11010f09603917410500812e1721c20cd0c10e10f21651740000940ac03d1740d60e11cb1740000940a41e816600e0b90bf1741740000940a30a40ac03e07001c1241ef0e01e81660b90bf0c11ab16f17d1aa0c400a16b0080e51c71010fb18516f0000a40a30b10b21560a60a81c00ad0ae1731170b10000a40a30940ac0da15a0a510917c0bb0c80c71811a61161171621ea1611cc20521501512d1ef19e0e90c21691170000940a30a403b12e1e819e2050d50c20e31602050000940a30a40ac16103b12e1e819e2050d5,
0x11b10118018e0b51010000a30ac09417217f06603610f05c03903e1131230fb1d51720000940ac0a30ad0ae1c11710aa0a51be0ae0000a30a40ac09416503e13612313505c0391181161d517e1661be0bf0c10fb17f1be0000a40ac0a30d60d50e116b1cb1cd10d16817d17e0cd17e0000a40a30c30c21680e31f801512b19c1680000a40a31660bf0c117d1721be1be0000ac0941010fb03d00812b0fb0000940ac0a30a41be1c700a13116b0bc0c41b319e01c1be00008d0a40d80d90e20e52041682031310b40c201c1b91310000a308d0a40ac0941871141d51660b90c117d18b0b61ac0c416b1850d91011e90981d50000d60d70d51d41d10f010d1d51d50000a41871660d50e10e01d21870000b90bf0c11871870000940ac0fd11011109603905c03613503717410f1651650000a40ac0940a31651721c20c10e116616500016520c1650000a40a32001a70cd0c11661b00e10e00c920c09d0f020c0000a40940ac0a30870771bf2001661be0b90c110418a1a007b2230c410c184200,
0x19f0bb0c81ee1ce10e1841891990c30c211a1671c20e411a0000940e50ee1ee1e720a0e41250872041ee0000a40a30ac09417e1c80f70f50f603d1c90d81a31640ca1a416303613503e19f11210f0bb0c81ce18a0e50ee1071ee1df0e41a30000a41511661660000ac0940a40a307d17117e1c81660f70f50f603d1c91a316600008d0a30940ac1a303e13512b1a419d0b41a30000ac09408d0a311210f05c1ce1360540e519f1e712500e19d0b50ba0bc1a31860c01a30000940a30ac0a410117e1c81660f70f50f60b90bf0c103d1c90d907d03e11210f05c1ce0660e51a21e700e07d0000940a308d13612313501512b1e91a219c0460b40bc07d17518510807d0000ac0940d60e01c91ce0f910f05c03e13617e0000ac0940a308d1010d60d70d50e01c91ce10b11510f15203e0b713612313517005c11b17e0a01080f00081df1e412b0e31f81010000ac09408d0a41c81660bf0c117210000810103e0fe10f09609b1ce18e1e70e90b40bc0e516a1010000ac0940a308d13612b05c03d,
0xac09408d0a40a31e90e40d60d50e10e01c91ce10b10a07f12313501c1a41f00b60b414f19d0f00471fb14f0000a40a309419f0c71821a41140360371f007f13907f0000940ac0a30a41c81031830cb1821a40361351c221b10717b1de0bd0e41630e40000a30940ac08d1ec1c80f61021031c91ce0d90e51e713613501c1e91a42170b70b404600a1b81e90000a30940ac19f1e70c71a403621321700e1e70000ac0a30940d60d50e10e01c90931ce0f90f610a05f01319f0c71a40361ec1f000e1ec0000ac09408d0a313612301c05f1461f000a0b319d05f0000940ac1c10aa1711710000a31660a51711a31710000940ac0a41a314914e0d60e01c91ce0f910a05c03e1361a30000940ac1c80f70f50f603d1c90d80d911a14e14e00008d0a314e13512b1a419d0b414e0000ac0940a303e19f0bb0c80c71a403603714e1071de0e21e712500e19d0bd0bc1a21860c014e0000a40a309418414e0bc0be1ee19d1671250e21e714e00008d0a40a30940ac1640b80ca1a416303613503703e,
0x1f70f61030472132130000a60a81ea0a60001ea0ae1ea0000ae1eb0ae0001710af1eb1eb00014f0aa1250a51eb1eb0000a40a308d0ac0941ed1361231f10f40d91c91eb12b01501a1c818d0d50b90bf0c114619c0930b51831501191eb0000f61020ff01a01a0000b90bf0c11aa1aa0000a40a30940ac1ed0ea0ed1ce1f11020661c818d0d60bf0c11c91eb1a210a00e0131ed0000940ac0a30a40e51ed19f0dd0ea0ed1ce1f11020661c80d60d71c91eb10a05421501311912500e21c19d1f00930f90ba0c20df14b16c2070ce0871a712500009413610b1f11eb0d90e50000a41491510a514f14f00014f0e514f0001820e50e50000940e513610b1f11eb0d90e50000940a30ac1ed19f0bb0c80c71a40360e30d60e51c81ce1020e50000a30940ac1c91eb0f90f61c80d509318a1e91de0e31690c30c218819d10a1250130e30000ac0940a30a40e40d60d51c91eb10b1ed19f0bb0c71821a40361e917b1de0c20e31601820000940ac1051082151e90000a308d13512b1a419d0b410b000,
0x13501c05c02b0f911b03d12b02a0b40c619c19c0000a408d0a315e0790d20d01e30a015b0e80b52041a502a02a0000940ac08d0a30a403e1120fe10f05c0870771f515e0790d20d015b0b50b30c21a515508e16b0370e820a1d30e91d30000940ac08d0a30a410b03e19f1120fe10f05c0870771f71f515e1a40790d20d003715b20a0b50b30c20e915508e16b1d30e810b00008d0a30a40b40c615b18e0d00070021071051f51d00e21f50001f70c71f70000ac09413610b05c03d0f910b0000a40a30940ac15e1a40790d20d013503703e19f11210f0c805c19908710720a1dd0e91f70000a40a31510a51481f71dc0e103a15f0cb15e1a40d003613515b19f0ba1541510000ac0940a30a40f60f503d10b03e19f0bb0c715e0d01de15b1070c21841f70000a40a30af1510a51532132130000ac0940a40a308d21319f0bb0c708e15e1a40d00361de15b0c21541dc0f610319421510721300008d0a30e108f1540bd15400008d0a40a30940ac13510b1a40cb0b415f15b19d0e10f20d01dc,
0x5c1970f911b1131d81e10de11b0000a408d0a30940ac0d20d00ef0eb15b1f315f0b30bd12b08e14608f0330f50f810a1d60660000a30661470a51530e10e10000a40a30ac0941840af19412401c21610220f1dc0e103a0e015f1fa0cb00a15e1f20d00e100008d0a30a40940ac19f0bb0c708e15e1a40790d01de15b0c212e1541dc0f610319421510719400012e04b20612e0000a40a30940ac0e819d03e19f0bb0c715e0d01de15b1050fc1070c21841840000940ac0a408d0a307012401c05c0f903312b19d0b40b315e08e1460d00f51f21dc0e019d0000940ac08d0a30a40e907012405c02b0f911b03312b19d0b40b315e08e0790a01e30f20e815f1570cc0e80000940ac0a40a303e19f11210f0c80c705c21619915e1a40871070790d20d01381dd20a0e90e90002131510660660000a30ac09410b0a519c09e03e11205c0660771a01a10cd0660000ac09408d0a30a413612313505c02b0f911b03d12b02a0b70b415209e15b0790cd00201f15f0f309e0000ac09408d0a31d3136,
0x15e0b40c10000920a70a70001c00950ac0920920000ad02f1c01c00000950ad0ad0000b10940ac0950950000b102f02f0000b10a60b10000ac0a30a61451560ad0920a71530a60000a30e10a91530a50dc1530000a40a308d1c30dc1361231351f60d00ef0eb15b1f315f0b40b30bd12b1ac08e08f1461a80c40f518d14c0fe0dc00008d0a30a40940ac1f40dc0eb0ec1f615e0360370b60b70b415b0e21e503e2150901030dc0000a40ac0941e510710e19019118e02b0c60871bb1e50000ac0940a40a308d1c31f40dc0eb0ec1f615e0b60b70b415b0e211b20f0460901e510710e21618e1391380c61bb1c30000a41051900af1121e51e50001050fc1d01050000940ac0a408d0a303e2150af18d1900b909010807209000000a0461b70460000940ac0f60f70f51771911d004b10010721511b0000940ac0a308d0a407012401c2160661f615e12d0b60b70b41f31761b21b70070020c60bf04b11b0f60f70f51001c30df0f11641fc0e71d01071131971c30000a40940ac18d0af02b10f,
0x2160d000215e0b71771b711412d0721f80de18d0000950b10940ac02f0ad09208d0a71c00a30a40f70f51020971aa2160b308015b1770d00b715e0460000b10940ac0ad0921c00a30a408d02f0a720f18d11d11e0330ef15b1900d000215e0b70461e90720df0de00d19000008d0a71c00a30a40b40bd15e15f0ef0ef0000ad02f0a51470a91241240000920a40a31c00a708d0940b10ac09502f0ad12419520f00511d0990900b415e0790eb20b1240000a308d02f1c00920a70ad0a415b0d000215e0b70460900fc0fe19009000002f0950ac0940b10920a71c00a30a408d0ad0f60f70f50330971aa02612111e0b30b915b0d015e0b60b71af1ae1950c41950000950940ac0b10920a70a408d02f0ad1c00a307012401c2160c10f60f70f510203302612b1aa0b315b1b21760d00070020c910015e1b40b70c61771950c515d0ec0e201f1e104b1132221240001c009208d0a308e1461aa0000b10950940ac0ad02f0a71c00a30a408d20f11e0330f905c0af18d0bf0c11aa15f00a0ef1b2,
0x18d18d00018d08018d0001c40800800000920a308d1c00a40a70800b40b315e08e0790d20d01aa0800000940b10ac0950e60f50971aa1aa0000b10ad0940ac02f0951c009208d0a320f00511d09911e1c520603307e0fa00a0f80e608f0bc0bd1a90e60000ad0a71dc1da0fe0e61d60e600009208d0a71c00a30a415b0d000715e0b60b70c70cb15f0df0800800000940ac1210af0801bc17807002b0800000b10ad02f0940ac0a208019821610f0800000950a70b11c00a30ad02f0940ac1dc0f60f70331e202612111e0e205215d00f1b41b80c50801962161021210000950b10ad02f0940ac09208d0a71c00a30a40a91480af1c40f51020971aa2160b30bb01c08015b1bc0d00b715e1c40000b102f0ad0940ac0951c009208d0a30a70a420f00511e0330f90f81c40b30ef08e08f14d1c40000920a708d1c00a30a415b0d015e0b60b70c70cb18f1b81bc15c19a12d0700ec1081c41c40000b10940ac0921c00a30a408d0ad02f0a71470a91480af04620f18d19000511d11e0ef01c15b,
0x15e08e0790d21aa0ef0eb08f15811d11e1460330f50fe0f81d60b30001490af0af0000b20a40a71491490001470b20b20000a70a41c009208d0a30b102f0ad0940ac09518d1490af1480a51470a91950790d20d00eb15b0b30ef08e1b108f00511d11e1c61460330f70fe0f81d614700008d0a71c00a302f0a409215e0b60b70b415b1b60070021951950000ac09402f0ad0b112211e12b20f19519500002f0950ac0b10940ad0330f90f80f605c20f12211d1770991150900fe12d1f80de0e21d710618e0bf0c618c12200009208d0a40b10a702f0940ac0950ad1c00a31480a91471c507915e0b70c70cb0b415f15b0f20df20200511e1782080331ba0f70fa0e21db15d1060c519214800009208d0a40b10a702f0940ac0950ad1c00a316d04f0d215e0b70c70cb0b415f15b0df20200511e1c52080331ba0f70fa0e21db15d1060c51921c50000921c00a308d0a40b102f0a71aa15b0d015e0b60b70c715916d0260e220816d0000a70a41c008d0a30920b40b315e08e0d01aa1aa000124,
0x10a0950b60c721608d1970c70000940950f809500021614911521600021609410a10a00011e0ac0940ad02f0330940001280ac09402f0ad2162160000a50b111e11e0000a51471281280000b20a70df0ad02f0940ac0951c00a30b30c708d0af0a515b0020d020220f0a90f715c1931980e21071050a500015e15b0df0df00015e0a40a31c00a715f15e00000515e0cb15e00000515e0c70c70000050a50a50000ac0940b10b60b20a70a40950ad02f0d008d0b30070021b600520f0f60f70f503317709702612b00f1591fd11b1390e71fb0050000b114708d0ad02f0940ac14900512817721611500500015e08d0b708d00015e08d0b60b60000d00a40a31c00a715e15e00015b09200200200015b09200700700015b0920d00d00000b30a40a31c00a715b15b0001c009208d0a30b20a70a40b102f0ad0940ac1490950b40b3]

def Γ1 : ∀ v, v < 24 → (Tm 0x8c03).testBit v = true → v < 5 ∨ (7 ≤ v ∧ (0x8c03 : Nat).testBit (v - 7) = true) := by decide
def Γ2 : ∀ v, v < 24 → (Rm 0x8c03).testBit v = true → 5 ≤ v ∧ ¬ (7 ≤ v ∧ (0x8c03 : Nat).testBit (v - 7) = true) := by decide
def υ3 : α4 0x8c03 δ7 β8 β9 δ8 = true := by decide +kernel
def υ4 : τ 12 12 4095 255 598 51 (Θ ν7 δ7 β8 β9 δ8) (Φ δ7 β8 β9 δ8) κ6 = true := by
  decide +kernel

-- params: depth 12 tokBits 12 tokMask 4095 perChunkM1 255 steps 1140 chainFuel 43 nfixed 1179
def ν8 : Nat := 0x1000001015556000000000000000000000000000000000000000000000000000000000000088c00000000000000000000000000000000000000000000000000000000000808880000fffffffffffffffffffffffffffffffffff
def δ9 : List Nat := [0x7,0xb,0x13,0xd,0x15,0x19,0x182,0x400082,0xa0002,0x184,0x400084,0x20104,0xa0004,0x188,0x400088,0x20108,0xa0008,0x20110,0xa0010]
def γ0 : List Nat := []
def γ1 : List Nat := [0xa82,0x8882,0x100882,0x18082,0x808082,0x110082,0x40602,0x22202,0x60202,0x1c02,0x80c02,0x5402,0x44402,0x804402,0xc0402,0x880402,0x3802,0x7002,0x203002,0x15002,0x301002,0xe002,0x2a002,0x222002,0x54002,0x70002,0x1c0002,0x380002,0xa80002,0xa84,0x8884,0x100884,0x18084,0x808084,0x110084,0x704,0x1504,0x800504,0x11104,0x201104,0xa00104,0x2a04,0x402204,0x440204,0x1c04,0x80c04,0x5404,0x44404,0x804404,0xc0404,0x880404,0x3804,0x101804,0x88804,0x180804,0x7004,0x203004,0x15004,0xe004,0x406004,0x2a004,0x222004,0x602004,0x1c004,0x54004,0x444004,0xc04004,0x888004,0x70004,0x150004,0x1c0004,0x540004,0x380004,0xa80004,0x700004,0xa88,0x708,0x1508,0x800508,0x11108,0x201108,0xa00108,0xe08,0x40608,0x22208,0x402208,0x60208,0x440208,0x1c08,0x80c08,0x5408,0x44408,0x804408,0xc0408,0x880408,0x3808,0x101808,0xa808,0x88808,0x180808,0x7008,0x203008,0x15008,0x111008,0x301008,0xe008,0x406008,0x2a008,0x222008,0x602008,0x1c008,0x80c008,0x444008,0xc04008,0x38008,0x888008,0x70008,0x1c0008,0x540008,0x380008,0xa80008,0x700008,0xe00008,0x710,0x1510,0x800510,0x11110,0x201110,0xe10,0x40610,0x22210,0x402210,0x60210,0x440210,0x1c10,0x80c10,0x5410,0x44410,0x804410,0xc0410,0x880410,0x3810,0x101810,0x88810,0x7010,0x203010,0x15010,0x111010,0x301010,0xe010,0x406010,0x2a010,0x222010,0x602010,0x1c010,0x80c010,0x444010,0xc04010,0x38010,0x888010,0x70010,0x1c0010,0x540010,0x380010,0xa80010,0x700010,0xe00010]
def ε0 : List Nat := [0x9e,0x11e,0x21e,0x1001e,0x2001e,0x40001e,0x80001e,0x40010e,0x20020e,0x240e,0x2080e,0x40100e,0x2400e,0x20400e,0x41000e,0x42000e,0x82000e,0x24000e,0x84000e,0x2116,0x40116,0x100116,0x400116,0x4216,0x80216,0x100216,0x800216,0x400416,0x20816,0x208016,0x90016,0x820016,0x400906,0x42106,0x102106,0x408106,0x480106,0x9206,0x81206,0x801206,0x108206,0x208206,0x210206,0x810206,0x900206,0x12406,0x208406,0x408406,0x210406,0x410406,0x120406,0x420406,0x24806,0x204806,0x210806,0x420806,0x820806,0x240806,0x840806,0x49006,0x409006,0x421006,0x821006,0x841006,0x481006,0x248006,0x920006,0x91a,0x211a,0x411a,0x811a,0x4011a,0x8011a,0x10011a,0x40011a,0x121a,0x821a,0x8021a,0x10021a,0x1041a,0x2081a,0x9001a,0x21001a,0x82001a,0x490a,0x4090a,0x40090a,0x4210a,0x8210a,0x10210a,0x8410a,0x10410a,0x4810a,0x10810a,0x40810a,0x48010a,0x920a,0x8120a,0x80120a,0x8420a,0x20420a,0x10820a,0x20820a,0x9020a,0x1240a,0x10840a,0x20840a,0x40840a,0x21040a,0x41040a,0x12040a,0x42040a,0x2480a,0x21080a,0x81080a,0x42080a,0x82080a,0x24080a,0x84080a,0x4900a,0x40900a,0x42100a,0x82100a,0x84100a,0x48100a,0x9200a,0x81200a,0x84200a,0x12400a,0x92000a,0x4912,0x40912,0x400912,0x42112,0x82112,0x102112,0x84112,0x104112,0x48112,0x108112,0x408112,0x480112,0x9212,0x81212,0x801212,0x204212,0x208212,0x90212,0x102412,0x210412,0x410412,0x120412,0x420412,0x24812,0x210812,0x810812,0x420812,0x820812,0x840812,0x821012,0x841012,0x812012,0x842012,0x920012,0x49c,0x209c,0x2009c,0x4009c,0x8009c,0x20009c,0x821c,0x1021c,0x8021c,0x10021c,0x20021c,0x80021c,0x12001c,0x82001c,0x248c,0x2048c,0x2108c,0x4108c,0x8108c,0x4208c,0x8208c,0x2408c,0x8408c,0x20408c,0x24008c,0x920c,0x8120c,0x80120c,0x8420c,0x10420c,0x10820c,0x20820c,0x9020c,0x21020c,0x81020c,0x1240c,0x10240c,0x10840c,0x20840c,0x40840c,0x21040c,0x12040c,0x42040c,0x21080c,0x81080c,0x42080c,0x82080c,0x24080c,0x84080c,0x4900c,0x40900c,0x42100c,0x84100c,0x81200c,0x24800c,0x49000c,0x92000c,0x2494,0x20494,0x21094,0x41094,0x81094,0x42094,0x82094,0x24094,0x84094,0x204094,0x240094,0x4914,0x40914,0x400914,0x82114,0x102114,0x84114,0x104114,0x48114,0x108114,0x9214,0x81214,0x801214,0x84214,0x104214,0x204214,0x108214,0x208214,0x90214,0x210214,0x810214,0x900214,0x12414,0x102414,0x108414,0x210414,0x410414,0x120414,0x420414,0x420814,0x820814,0x821014,0x841014,0x812014,0x902014,0x920014,0x2498,0x20498,0x200498,0x21098,0x41098,0x81098,0x42098,0x82098,0x24098,0x84098,0x204098,0x240098,0x4918,0x40918,0x42118,0x82118,0x102118,0x84118,0x104118,0x48118,0x108118,0x801218,0x204218,0x208218,0x90218,0x210218,0x810218,0x102418,0x210418,0x204818,0x210818,0x810818,0x902018]
def κ7 : List Nat := [
0x680850870cf0cf00005b0680690ce0ce00004e05a05b0cd0cd0000370410420cc0cc00002c03f0410cb0cb0000340620660ca0ca0000230340360c90c900001c0230240c80c80000540610690c70c700001b02a02c0c60c60000150610620c50c500001501b01c0c40c400000f0140150c30c300004607c0850c20c200003b04604e0c10c100001907c0800c00c000001903b03f0bf0bf00000e01901b0be0be00000a0460470bd0bd00000a00e00f0bc0bc00003003a0420bb0bb0000120300340ba0ba00000603a03b0b90b900002504f0580b80b800001d0790810b70b700001d02502d0b60b600000704f0530b50b500000701d0210b40b40000020070090b30b300004d0b204d00002f0b102f00004d0b00b000002f0af0af00006a0ae0ae0000010ad0ad00004d0ac0ac00002f0ab0ab00006a0aa0aa0000010a90a900004d0a80a800006a0a70a70000010a60a600008b08c0a50a500008a08c0a408a00008a08b0a30a300008908c0a20a200008908b0a10a100008908a0a00a0,
0x750770fa0fa00004e05a05b0f90f900004105805a0f80f80000370410420f70f700004b0810850f60f60000710800880f50f500003f0710750f40f400002c03f0410f30f300002402c02d0f20f20000620700780f10f10000340620660f00f00000230340360ef0ef00001c0700710ee0ee00001c0230240ed0ed00001b02a02c0ec0ec0000150610620eb0eb00001501b01c0ea0ea00004705305b0e90e900002104704b0e80e800000f0530540e70e700000f0140150e60e600004607c0850e50e500003b04604e0e40e400001907c0800e30e300001903b03f0e20e200000e01901b0e10e100000a0460470e00e000000a00e00f0df0df00003a06c0750de0de00001206c0700dd0dd0000090120140dc0dc00005d07a0870db0db00000c05d0610da0da00000c02602a0d90d900000507a07c0d80d800000500c00e0d70d70000030050060d60d600002504f0580d504f00001d0790810d407900001d02502d0d30d300000704f0530d20d200000701d0210d10d10000020070090d00d0,
0x12512500007108008812412400003f07107512312300002408008112212200002402c02d12112100006207007812012000003406206611f11f00002303403611e11e00001c07007111d11d00001c02302411c11c00005406106911b11b00002a05405811a11a00001b02a02c11911900001506106211811800001501b01c11711700004705305b11611600002104704b11511500001402102311411400000f05305411311300000f01401511211200004607c08511111100003b04604e11011000001907c08010f10f00001903b03f10e10e00000e01901b10d10d00000a04604710c10c00000a00e00f10b10b00003a06c07510a10a00003003a04210910900001206c07010810800001203003410710700000603a03b10610600000600900a10510500005d07a08710410400000c05d06110310300000c02602a10210200000507a07c10110100000500c00e1001000000030050060ff0ff0000020070090fe0070000690770780fd0fd0000680850870fc0fc00005b0680690fb0fb00005a,
0x3f07107514f14f00002408008114e14e00002402c02d14d14d00006207007814c07000003406206614b06600002303403614a14a00001c07007114901c00001c02302414814800005406106914705400002a05405814602a00001b02a02c14514500001506106214401500001501b01c14314300002104704b14204700000f05305414100f00000f01401514001400004607c08513f04600003b04604e13e03b00001907c08013d01900001903b03f13c13c00000e01901b13b00e00000a04604713a00a00000a00e00f13913900003a06c07513813800003003a04213713700001206c07013613600001203003413513500000603a03b13413400000600900a13300900000c05d06113213200000c02602a13102600000507a07c13000500000500c00e12f12f00000300500612e12e00007808708812d12d00006907707812c12c00006808508712b12b00005b06806912a12a00005a07507712912900004e05a05b12812800003704104212712700004b08108512612600002d036037,
0xa00a208a0511731730000a00a208a0451721720000a00a208a0181711710000a00a208a06b1701700000a00a208a05016f16f0000a00a208a03916e16e0000a00a208a01116d16d0000a00a10a308416c16c0000a00a10a306716b16b0000a00a10a308316a16a0000a00a10a30741691690000a00a10a30731681680000a00a10a30631671670000a00a10a30351661660000a00a10a306f1651650000a00a10a30321641640000a00a10a30131631630000a00a10a305e1621620000a00a10a306b1611610000a00a10a20a308a0a51601600000a00a10a20a308a0a515f15f0000a00a10a20a308a0a515e15e0000a00a10a20a308a0a515d15d0000a00a10a20a308a0a515c15c0000a00a10a20a308a0a515b15b0000a00a10a20a308a0a515a15a00007808708815908700006907707815807700006808508715708500005b06806915615600005a07507715507500004e05a05b15404e00003704104215315300004b08108515204b00002d036037151036000071080088150080,
0x7e0831981980000a003306f0741971970000a002206f0721961960000a002203d0401951950000a003c07d0841941940000a003c0600671931930000a003207d0831921920000a003206e0741911910000a00290600651901900000a001a06006318f18f0000a001a03203518e18e0000a003106d07418d18d0000a003105205918c18c0000a002806d07318b18b0000a002805f06518a18a0000a002006d0721891890000a002005f0641881880000a001302802b1871870000a005107b0861861860000a002707b0821851850000a002705e0651841840000a001f05e0641831830000a001f0510571821820000a000d07b07e1811810000a000d0450481801800000a000d01f02217f17f0000a004406b07617e17e0000a001e06b07217d17d0000a001105005517c17c0000a001103903e17b17b0000a000806b06e17a17a0000a00a208a0831791790000a00a208a04c1781780000a00a208a0641771770000a00a208a0321761760000a00a208a06d1751750000a00a208a07b174174,
0x1bd0000a100d07b07e1bc1bc0000a100d0450481bb1bb0000a100d01f0221ba1ba0000a104406b0761b91b90000a101e06b0721b81b80000a101e0500571b71b70000a101e0390401b61b60000a10170500561b51b50000a101704404a1b41b40000a10110500551b31b30000a10110440491b21b20000a101103903e1b11b10000a100806b06e1b01b00000a100803903c1af1af0000a100801701a1ae1ae0000a10a20a50831ad1ad0000a10a20a50651ac1ac0000a10a20a504c1ab1ab0000a10a20a50321aa1aa0000a10a20a50281a91a90000a10a20a50511a81a80000a10a20a50451a71a70000a10a20a501f1a61a60000a10a20a500d1a51a50000a10a20a506b1a41a40000a10a20a50501a31a30000a10a20a50441a21a20000a10a20a50391a11a10000a10a20a501e1a01a00000a10a20a501719f19f0000a10a20a501119e19e0000a10a20a500819d19d0000a005908308619c19c0000a004006406719b19b0000a004806f07619a19a0000a003d07e0841991990000a0033,
0x110500551e11e10000a20110440491e01e00000a201103903e1df1df0000a200806b06e1de1de0000a200803903c1dd1dd0000a200801701a1dc1dc0000a10590830861db0a10000a10350560591da1da0000a103e07f0841d91d90000a102b07f0821d81d80000a102b04904c1d71d70000a104806f0761d61d60000a103d07e0841d51d50000a103307e0831d41d40000a103306f0741d31d30000a102206f0721d21d20000a102203d0401d11d10000a103c07d0841d01d00000a103c0600671cf1cf0000a103207d0831ce1ce0000a103206e0741cd1cd0000a102907d0821cc1cc0000a10290600651cb1cb0000a101a0320351ca1ca0000a103106d0741c91c90000a10310520591c81c80000a102806d0731c71c70000a102805f0651c61c60000a102006d0721c51c50000a102005f0641c41c40000a10200520571c31c30000a101302802b1c21c20000a102704504c1c11c10000a101f05e0641c01c00000a101f0510571bf1bf0000a101805e0631be1be0000a101804504a1bd,
0x2062060000a308a0a50272052050000a308a0a501f2042040000a308a0a505c2032030000a308a0a50432022020000a308a0a50382012010000a308a0a502e2002000000a308a0a50101ff1ff0000a308a0a50041fe1fe0000a20590830861fd1fd0000a203e07f0841fc1fc0000a202b07f0821fb1fb0000a203d07e0841fa1fa0000a203307e0831f91f90000a203c07d0841f81f80000a203207d0831f71f70000a203206e0741f61f60000a202907d0821f51f50000a20290600651f41f40000a201a0320351f31f30000a203106d0741f21f20000a20310520591f11f10000a202806d0731f01f00000a202805f0651ef1ef0000a20130520551ee1ee0000a202704504c1ed1ed0000a201f05e0641ec1ec0000a201805e0631eb1eb0000a200d07b07e1ea1ea0000a200d0450481e91e90000a200d01f0221e81e80000a204406b0761e71e70000a201e06b0721e61e60000a201e0500571e51e50000a201e0390401e41e40000a20170500561e31e30000a201704404a1e21e20000a2,
0xa302907d08222a22a0000a30290600652292290000a303106d0742282280000a30310520592272270000a302805f0652262260000a302006d0722252250000a302005f0642242240000a30200520572232230000a30130520552222220000a301302802b2212210000a302707b0822202200000a302705e06521f21f0000a302704504c21e21e0000a301f05e06421d21d0000a301f05105721c21c0000a301805105621b21b0000a301804504a21a21a0000a300d07b07e2192190000a300d0450482182180000a300d01f0222172170000a303805c0672162160000a301605c0632152150000a301604304a2142140000a301602e0352132130000a30100430492122120000a301003803e2112110000a300b0430482102100000a300b03803d20f20f0000a300b02e03320e20e0000a300402e03120d20d0000a300401001320c20c0000a308a0a508320b20b0000a308a0a505920a20a0000a308a0a507b2092090000a308a0a505e2082080000a308a0a50512072070000a308a0a5045,
0x5624f24f00008a01804504a24e24e00008a00d07b07e24d24d00008a00d04504824c24c00008a00d01f02224b24b00008a01e05005724a24a00008a01e03904024924900008a01705005624824800008a01704404a24724700008a01105005524624600008a01104404924524500008a00806b06e24424400008a00803903c24324300008a00801701a24224200008a03805c06724124100008a01605c06324024000008a01604304a23f23f00008a01602e03523e23e00008a01004304923d23d00008a01003803e23c23c00008a00b04304823b23b00008a00b03803d23a23a00008a00b02e03323923900008a00402e03123823800008a0040100132372370000a30590830862360a30000a304c0730762352350000a30400640672342340000a302b07f0822332330000a303d07e0842322320000a303306f07423106f0000a302206f0722302300000a302203d04022f22f0000a303c07d08422e22e0000a303c06006722d22d0000a303207d08322c22c0000a303206e07422b22b000,
0xa501103903e27303e0000a500803903c27203c0000a500801701a2712710000a503805c06727005c0000a501605c06326f0160000a501604304a26e26e0000a501602e03526d26d0000a501004304926c26c0000a501003803e26b26b0000a500b04304826a26a0000a500b03803d26903d0000a500b02e0332680330000a500405c05f2672670000a500402e0312662660000a500401001326526500008a05908308626405900008a05507f08626326300008a02b07f08226226200008a03d07e08426126100008a03307e08326026000008a03207d08325f25f00008a03206e07425e25e00008a03106d07425d25d00008a03105205925c25c00008a02806d07325b25b00008a02805f06525a25a00008a02005205725925900008a01305205525825800008a01302802b25725700008a05107b08625625600008a02707b08225525500008a02705e06525425400008a02704504c25325300008a01f05e06425225200008a01f05105725125100008a01805e06325025000008a018051,
0x1d90000870802502500000a60950ae09209615b0920000a70c60be1c71c70000a60ae09509609719d09909d09d0000a60a708d0d008e17a0b308e0000ae0920ab09320d0d60070000ae0920ab20d0d80d62090910000ae0950960970970000950ae03326a04d0ad00010711e11f01f1610000a70a60a90aa1701700000a70a81f21f60bd15a00008d0a70a700008d0a60a60000950ae08d15a08d0000ae0950950000ad0ae0910a90aa08d0a60a71610ae0000a908d15b0a601a00001601801a0070180000a505507f08628507f0000a502907d08228407d0000a50290600652830650000a501a06006328201a0000a502805f06528105f0000a50130520552800130000a502707b08227f07b0000a502705e06527e05e0000a502704504c27d27d0000a501f05e06427c01f0000a501805e06327b0180000a500d07b07e27a07e0000a501e05005727901e0000a501e0390402780390000a50170500562770170000a501704404a27604a0000a50110500552752750000a5011044049274274,
0xa61a01a00000a619f19f0000a619e19e0000a619d19d0000a719a19a0000a71971970000a71961960000a71911910000a718d18d0000a718b18b0000a71891890000a70a617e17e0000a70a617d17d0000a617c17c0000a70a617a17a0000a71751750000a616f16f0000a616e16e0000a616d16d0000a71691690000a71681680000a71651650000a715f15f0000a615b15b00008d0b80b800008d0b70b700008d0b60b600008d0b50b500008d0b40b400008d0b30b30001f51ad0140c91fb0260000ae0950a60a703310210310026600512e09a1e822622409c1ad15e1f91711220ac0f70e60ec17e17b0c80c51671670000a617b17c0cd17b0000a60a70a80c917e0ac2281081d71d812609c00015e1f70ac00a24c1710000a60a70df0e017e24c0a800a1f71e80000a70ae09508d0a60d30790d117a0b40b313203310210310021f26622609c00508f25517424d0c00bc0e11711e814d1320000ae09502613212f2542660980ff1320000a604d1e013607014a2520d000012411d1231d9,
0x23d23d00009523c23c00009523b23b00009523a23a0000952392390000952382380000952372370000ae2162160000ae2152150000ae2142140000ae2132130000ae2122120000ae2112110000ae2102100000ae20f20f0000ae20e20e0000ae20d20d0000ae20c20c0000ae0952032030000ae0952022020000ae0952012010000ae0952002000000ae0951ff1ff0000ae0951fe1fe0000a71f61f60000a71f21f20000a71f01f00000a70a61e71e70000a60a71e61e60000a61e51e50000a61e41e40000a61e31e30000a61e21e20000a61e11e10000a61e01e00000a61df1df0000a70a61de1de0000a61dd1dd0000a61dc1dc0000a71d61d60000a71d31d30000a71d21d20000a71cd1cd0000a71c91c90000a71c51c50000a60a71b91b90000a70a61b81b80000a61b71b70000a61b61b60000a61b51b50000a61b41b40000a61b31b30000a61b21b20000a61b11b10000a70a61b01b00000a61af1af0000a61ae1ae0000a70a61a41a40000a61a31a30000a61a21a20000a61a11a1000,
0xc924825617e0e30fc0ac20a1711010ff10e15c0bb1d91d506f0be0e60ec18720a00022812c12411d2241d812117100010210310009c09c0001711ad15e1f70ac13900a1e809c0e624501c26d2471240ec16809c0000a80c917e0ac0e02282271131cc12426d00e01c09c16d0e617100017124d0a80c917e0ac0fc22722411309c1cc15c2081220bb07026d1fc13c09c0001360091341f51f71dd0a80c90bb17e1e00ac0e02282270a61290bf05c1dc15614d24a0180000950180950000950ae09f0ae0000950ae09e09e0000950ae09b09b0000950ae09a09a0000950ae0990990000950ae0980980000950ae0960960000ae0940940000ae0930930000a608d0900a60000a608d08f08f0000950ae05c05c0000ae0950160160000950ae26e26e0000950ae26d26d0000ae09526c26c0000ae09526b26b0000ae09526a26a0000ae09503d03d0000ae0950330330000ae0952672670000ae0952662660000ae09526526500009524124100009524024000009523f23f00009523e23e000095,
0x16515f1aa0331391f30c81fa1f815f0000df23211911715f1dc13909a15f0001ad1f71241221390092251e81d80000c81d81c21240c10be15f1680f71990e31f908016515f0001f71f91391f900000504624716500003312f13900e1f726d1dc0461652470be0e30e21c91241232322320001aa1650be1c918b12411d1230f71d822f1211f80001651d412416500017b17c0f70cd18b1d90be1d317b0000df0e60ec1aa17c18b0cd0be1d91d31fa0001aa13909a1fa0e61aa0001f71f61aa00508011211315b26d1dc2231020c81221d81aa00000a00924c09a0001fa1ce1cd12426d1ca0190c81f917b0be0f71871fa0001121132221fa0000a80c917e0ac0e022822712c01800512e12f09a0331671081021130fc1c21d81cb17424d0b91240e626d17c13c0c71fa16700017020a08004626d1e21d90bf0bb0a601800002620a0091341f71f80a80bb17e0e00a60bf1dc00e03310310001820a0002661011001ad0330a802617e02a0ac0e025c02600009c03313900e1f51f726d1dc02a0a8,
0xe017d0b60b70c90ec0ec00009612f10003312f00017015b20a0181010ff10008004603306f26d1e21e013910e13615c0bb1d51dd0be07518b2480ec0ec00026622a0a816722a0000922000ab2000000a90aa08e17e0ac16716700022117d0b60b70b417a0d216716700016709601a1670000d30790d117a0b40b50b30eb26d22122808f0bc00525f00a0092210000050461e20090c02421810e100500012411d12320b0050461e22210c00bf18616c0f922100008f18b0cc0c60092420ed2332211d11c311a2210001390091e900900001913c00e26025f00a00915c2551e914d0c30bc08f18b2280cc10810a1e41b11631320eb0eb00015e0ab0ac0920aa08e17e22a22a0001e80b40b50b30bd17d1c81c908f0d30790d10ef12912c1fd0cf1c423326d00e03311311a22122a10812621e22a00012411d1212332330001fd26d12411d23316311a0c31d41fd00001913c1fd17405c00912e0772441fd00017a0d10d217d0b60b71e81e800015f01900e1f70330091aa1e81e800026d1d8005,
0x13623818d00e0b926e22a26d0000d70e02181360000a80bb0ba1a21b211e22a2380d70d82172180e80e41940b71a004b04725f15e00013903b1dd22a00020023826d1390a80bb1dd1a203b26d0000d70d821920000018d2380b913900e1dc1dd0c00be03b1d504a10e26d0002000a90aa08e22a01a1010ff10003326d03300017c15e0ac17e1ad0b40b30bd17d15c08f0d30790ef09817013616d0c31d31ba23326d00e14525726d00017a0d10d217d0b60b71ad1ce10c2180df0e62581f608026d1f317b1ad00013900f01425825800017b0c817b0000a817e0ac20b13417a0d10d20e017d25d25c0b60b70c907702608000f02a26d0a61f410e0bb1d91d506f0c70e617c17c0000a61bc15c0be0981dc0a600009601a01a0000b40b317d0d30790d11341340001340960ff15c09813400017015b1010ff10022c15c10c1381361bb0c30bc1df08f18b0cc13400012f17015b1010ff10003300e26d10e0ec0b40b317d15c0d307913413622020b26b12104611d1d21e00c320b00017a0d10d2,
0x991fe0d613615c15e0b309d1760ae13600017c23800e23e0f40ee20f20f00016d22a22a00022a0a81a21b907b17c23800e03b23e2010f422a00010910e12712909715e0d623813900e04601705402a09507b12d07b00015c0b315e15e00019f0d70d80d617c2101090e00e409715c0b317619213900f0140b705922a1a21b90471291a027511e22a0000c20cf1f11930cd22a0000f10fd1ff20711e1291b805900023813900e23e0f40f50ee20f10e12726e03b04623c0152410fd05902a19f10919f00009719f09518c0b522a07b0cd12d1b919f00020f2110da11f21620f0001ad09726d0d623813900e23e1ba18d19f10f10e16d1a103b1a20c20bd1d51dc0be16d0000b90c10bf1bb1f30bc16d00019f26e0bf0be22a0b30bd1bb19f0000a81a21b903b0461ba10e12712901705402a09507b12d1ba0001a12010bb0cc0f31bb18b0be0bc1dc1ba00010510917c2381ad1390a803c1a203b1ad0000d721020f0e417c00023818d13919d03c0bd03b1a21ad00009715c0b326d10f15e191,
0x1f30000f40ee21621111f1560000d90da0d700a00a0002390d90da0d723815600a2390001ea00a2021a214813c23e26e0ea10d11720c00a0001a12010c10cd0f918c14800000a03b03c10b11220c03e0ea0e623e17601c1480b41e600a0000a81a200a03b03c1a120110b1120bb0cc20c03e1b20ea0e60ca23e18401c0de25e1ea00010912709709910e10b09e19d2710b40b50b313c01915c1ea1560a81a21c11360cc07d1e414d15600018d1560de0dd27d24123c14d0701e61560000bd0bc1b41ea0c01ea00018d18c0de0e724122915611b1a315600022a26a2390da0d723800a03b04603d10912709709907e10e13620f0b50b315c1a50bc18d0de0dd24123c1560701a31a412920f0001761f61f71dd0e60e720f0c20cd18c20f0001b91b412d0c020321518d1560700f526320f0000a81b912912d2031561a30b50b81dd1c10bb13600022a13622a00013610910717c20f20c23813900e23e0ed0ea1f30a81a21b203b0c91a11891960bf0bc1dc13600018d1970be0bc1f31f3000097,
0x1b41af17917900010d1172651d70001791a012511e1d72110c40ed0ee1961790000b70c81b210711711809715c0160bb0851791790001e31e51e10c803b0000a803b1af0c10cd1f11f100010b11311201301300004b15621611f11b2110ed04e0a815a0751a303b0cd0ce1dc1b119b0c819b0001a21b204e1a30b51dc0c80c419604e00013804e04b0a81b90151a30170b50b81191171dc1d72110c90ba0c40ed17f04b00012c11327110d1172672650150150001ea25e0b40b51f11e31e50c004b17904b00017619d1dc0e01122121b20f10c419725e00003b17619d1dc0e01131121a32120cd0f11b11970c41ea0000b50bd1f103b0002021a20e00fb0a815a1761380750b50b317313800013900e23e00a25e1ea03b00a0001f30f40ee20121103b11726e03b0000d60e220103b2021a226e0e00fb0a81171762110b40b50b30ed1821ea0001561f30e220121603b11b2021a20e00a817625e0b50751a325e0001f30a81a203b1a120103c0cc0f310b11218b20c1b20bf0ed0c91dc1960bc,
0x10912709727d15302a14526e10d1170991fe2650d60e40662412670fb11b20720700003304d04d00003302f02f0000330af0b009601a15b0ab20f03300020f23920f0002391b22390001b21091270971a91b20001a913900e09910e10b2711a90002380d70d80d615c0b300a23e2050141de1dc19d10b11311217612301707502a1dd0b90cb1a91a90001b91c70a81971760ee0e02121760001d704a2040f20ed2051ff02a1120171b012920500014514320527d1d700a25f0f220400a00020419d10b11226520400000f0470132041b011e1292752040002140e01b408020925f00f0132561b00fb12d21525f0001b41de1940470b71e61b40000e20e421400a00000a2380d70d80d61b21b20001791451431d71b21b20001b20e20e42141b200020114f1b419b1b20b42141b61e60e011e14e25f26c0471b20001f11b40a80c11f21b400019b0b41b611e21119e0ed0c31951b20001de1af00f01319b0000cb0bf1f01f100023e0e220117917900019b00f0140131f11a204703b0b81d70b5,
0xc118d0ee0f12151cc00004d02f26c01c1a41e61290b60b70b41ae1cc0c812d1b31cb0ce1cc00002f0991fe1f10000d70e423a19b00003304d1371531f126c06614a19b1a901c07526e10d11924b1a900002f24b0b40b51e524b0002390d70d60e00e424b1912110ed0f124024b00020c2392390002390c218d0ee0f124023900002f2071e50b80ce15d0d92391920db0f617723900002f0b62070c10cd1c21e30c820700002f1e60b60b70b41b52070c10cd18d18c1f00fd13c1562401a900004d10912727d19b00004d1af1b110b0c81fe20c13c26e11915d0d923919219118e0f52070000dc0e824b2390000d80e01921b500002f04d10711711e11227d04a12711a13c14f1f10b50cd1af1f10001b51b71f10b41af1f100003304d02f20714813715323912511a11904a13c14314f1b21b51b71f10b419b1b200002f0b50cd19b1b200004d03302f27d10726c06614a01420f0960751a311b11306523900002f1de1e60b40960000b50b80ce1f420f00002f2011480e414800004d02f033,
0x21510f11d1a41b80b60b70b42192032160870f91f51602580f621d0de0dc1910dc0000db0fb21916019c25808720f21900004d02f04a13c14f14e2372150f119217500f0bd1de2150002162150ee0f325b2150000db0fb0f12561750dc0bd0c219219200004d02f1050b70b416b13c14314f2372741a409611f11d00f1250db0fb1922590e81250002162150f90ed2591250000db0da1922190dc21900004d26e10f16b16b00002f04d1e61a00751251e527d0b510510500003302f0b60b70b415611f11d1611a406605408703b1601f50ce0cd0db0f613916b2590f916b00004d03302f26c06601420f1dc0c81b10c118d18c0fb15624015600004d02f10710526c19d01410500004d03302f1f11fe10713900e26c20c06614a20f0960751e51e30c81b10c118d0ee0f12401f100003304d02f10912709727d03614526e10e1f10d620015c1220b31a01b50b72000001b21cc1b200002f03304d1a914810912709727d03619b1f110e10b04a1cc11811e1611a00660b41ae19d0c809e1df237,
0x2f04d25414827411711811221304a2031640f200e0540b40b50b30bd18317f1ee0c514800003313506614a1432402520f214800004d03310f14826e11726c13506625424115325400004d02f00e14327411811226722916405411a0b51a314800004d02f10b10d16404a0b514327411820322905411a1a310f00002f04d20d10b10d21304a00e1432370ee19718d0bd0be1ca17c00002f04d0d720d10d21304a0ea00e1432372190000ad20e0d90da0d720d1f51f500004d02f1f510e21304a0ea00e1432371f500004d03302f14813715317c21914f07526e10f1f526c21106601420325420f0de1a316912c1f500011d11c1691b80b60b70b416a0f52400b00870e71f52581f500002f04d1a409627423711d00e04a21900003314a01409609600002f04d0330ea0e62130b01a411d26c06614324017c00003304d02f14f24006608727411c11d1d31b80b60b70b41901fb0c50b000004d02f0b02021a20a80dc0dc00002f04d0331b226a20017c1481371531f112514a27410711e11f,
0x1930000b50cd1af12d00022c16a0e80b70cf1881f50001f50d80e00e427410b1c919316422c0b40b512d1261c81c41290cf22d19c0fb19300002f0331131151121c80b50ce0cd1b51911930b70f11a01ff14a19300010b11122c10b00020d10b10d1101112131a218d0f522c0e918c0b50cd1af1f50000bd0c11af1a200004d02f2021a20a80db0db0001f50db0db0002620db0db00003302f04d24d20d10b10d21304a23a0bd0c10c21b019d1ca1af1ce0be10612d09709e0db2030662370ea0ee1970db0000db0da1980db00003318d0ee0f423a1531e623a00003323c23a0660da24123a00003302f13c14f2371f014a0b61e61e600003304d0d70d80d619b27413715324d14e26e10d1c911924d00002f13c14f14e1f01e60b614e00004d03302f26e11911712312426c16a06614a0b724b1e607511900004d21917c0d80d60e00e41480fb26226e10d2741c912312422e0a31132620000bd0c21b527400004d02f00e1451431d72742131121640b40b50b31820ed0f226208014e1e6262,
0x2f04d23d26500e09923f10a0ee1690990000331371a21a200002f03303e03914a03900004d02f1a223d24e27519e0ee07500f1971de0c31a200003302f14a09601e0751a200003312d09d10a1081a41371a212d0000331a21531a200002f03c03e0141a400009709d09d0001c91b00bd12d00009d15c0b309d00002f1430142711ef00002f0331a212d1c91c811b11a0651ef16a19812413c1e10661430161a20000c30c41ca13c00003304d02f0b70cf1e514a23d1e124e0ee1971ef0c31d719d1391ef00004d21324e1d713c24e00003302f04d11010c1111a212d1a40d70d80d620e23b16a10d0b70cf2130e22011371532530f21ef17f1970b30ee19d23d01417f00003302f1ef11b11a0651e514a1e10c30c41ca1ef00005400f06506500002f1a31da05400f0c61ef27100e1ef00003302f04d18d18c0fa0fd21620112a1371530a11a30b70cf0751881a41202110ed0dd21325310d0d920e1a400019320e0da0d720d11010c1111a21f50f612d18c0f90e921616412a0b40a11880cf,
0xd60e00e420e0c727509d16422c0b50b312612b1b810810a0392161370750fb17327500003302f1131151121a01b714a0b51ff2751910750770f12412750000b70b41b50c700003304d02f09701720d0d70d80d620e23b1720b319d1131151121a203909906614a01c0141a001e1e20b60b702a0c81f41981b30c71f400002f09d1b019d10801413926519d00004d02f11010c11101720e0da0d712d1e023d0ea0e621323f16414f0c303e1d311d01700003304d02f06601c2032401e212a19318d0f522c0a30e712d0000c00be1d419300003304d02f10d21319306601c1ef0161e223b12a1180d70ea0172110750f41a118d0bf01700002f04d1e023d13c0ea0ee19a19300003304d02f1351370971e023d19311010c03e1081691b00ee0c32131d310d09700020d09b0d726520e1171082131690ee19300019320f20f00004d17f20d0d70d80d620e23b12d1131151121a203920f26509909b20f00002f09b09709b00003302f06614a01401e1a002a0b60b70b420f1981f41b30c520f000,
0x1a30c012a1d522911a19000004d02f1900b30bc07f1a103c03e0bf00910d1e221301c0ea23719000003d03e01403e00003304d1371531ed07f00018818a0b61840000f60e822c0e800002f03d2011a103c03e1390cc2371840ea0e60de21322b11d03e00002f04d20f1e707f20f0001f427511010c1111731180da07f07f00004d02f03912d1e007f07f00002f07f03d03c03e1392370ea0e621316411d0c31d307f00003304d02f13714f0751e21930c418d1d307f1ff09e11d27107f0000ea0dd21324f25011d0f907f21612a07f00002f1ff23710809e09e00002f04d10d2130ea10b0f518d2630391af1a10b30bc11b00901423703900002f04d0b90bf1ca1e20bc01c00923703900003302f04d13714f1e20c00be1ce1e90b311b00002f27103c14f26300003310b0e90a311b20306608707726310b00003320e10d2130390e91910ee0f40f521120111814f07501606608726311800019718d0be0bc1ca19100010b1640f519718d0bc0390000d70d80e020e10b17300003320d0d70d8,
0x1801350c31e019d00011010c11110d10d00004d03302f1a10d70d617320e23b10d2131ef0e21e02010ba13717210d0000f41a11a100004d1af1a120e23b10d2131ef0ed23d1a100002f04d0d91b10ea21323f10d14f03d1a11450cc1781a100004d03323d1b113506614a0c90ba0ca1ec1b100004d0331af0d90da1900e623d1b106614a0c90ca1771af00002f04d20e23b10d1ef2131e023d1ae0ee0cc19a1af0c31af0000e80f40f400002f04d0e920e10d2131ae0b60cc1a114f1e20c61951960f40f400002f1ae1af1a10b307f1ae0000bb07f2010f30f418b0bf1ae0b40bc1961ae00002f04d0d90da1900e90e61b10c90ba0ca1882710cc0bf07f1e203c01c03e23710d0091ae0c30e900003304d02f1af1a10bc13714f1e91e22580c02711d510d27100003304d02f1e014a01c1e21b10b80b60cc1e51a10751b100002f1870bf1af1a10b307f1b100003304d02f22c1900ca1e006601c2032401e20ea0f522b1201b10cc0bf18719000004d02f1841900b80cc1af1a10bc14f0751e2,
0xc90ca1ec1ec00002f04d0af1e00c90ba0ca1800ea15b26b14f1e223f1be0e81881880000af04d02f23d2370e81881be1e214f00e03d1800000c40c01bc1be0000af0ea0e60dd21322b11d15b0000dc0af02f04d20d0070d70d80d620e1021031c012611522c0e023b01a1e015b0ba0ca1171801be0c401a00003302f13506601415c05e0b30bb1531dd01a00004d02f1e02650ba00e1801e20c415b00002f04d01f1e00c90ba0ca1c01c000003313506614a01f01f0000dc0af0af00002f01a15b0ab0dc0dc0000dc1940dc0000db19419400002f04d20f0a81e719419400002f04d03310d20d0d70d80d620e12b11311511209b0b40c91e013514a01e07519423b1720bb1dd0141940000e00e419419400003302f04d1a01b714a0360b81e02650ba09b1ed09b00003304d02f0b60b70b40c91941e00bb13514a07f1ed01e19b02a19400009d19d0e00e422c12612b24f10a1b01b80b412b00003320113714f0752160fb25624f08701611712421122b0ee24f00003302f04d23b19d0b3172,
0x2f0fd1e214f08001c1e026120e0d720d11010c0ff26b03d09415b00e23703d0000dc0af04d10020d0d70d82611d700e19b23b2610000af2130e223c2610ee00e19726513c1122610000af03304d02f0dc0fd11110412620d00701f0d70d80d61e020e0c41971980c01c91242130e20ee23c23d1ff1370e011215c1640b30fd0000dc0af03304d02f12d10010210320d0070d70d80d616a2200c01c905e1e00c41970fd0f82131171ff26b0f11370912500fd00004d0af0e20ee21123d1120e022c0f80000330af0dc1281230a32130f80fd0ee23c2031370870910fd00003306601c05e01612305e00003313506605c05e15305e0000dc02f04d0af20e1930da0d718d20d11010c0ff12d0941e00de0dd0c42112161d312012d0000af0dc03304d02f01a11010c1110ff10020e0d90da0d709418813506614a01c1e22400ea1e41e400002f1bc0b30ba0bb1801e41d00750c01e51870b81e400002f1ec1801bc1870b80cc1e51e40751bc0000c00be1bc1bc0000b60b70b41871d00bf180000,
0x2f03323b23d0131c91c81131290ee00e13923f1de0e20b320115c13723f00002f0af1d72672130540ee1e119713c0ee00002f0bd1de00f1392090130130000dc0af1a820e10010210320d0070d80d612812800002f04d0af12811311511201f2650f10651c80c227419823b0be00e1e312800004d02f0b50b80ce1c60c227419823b0be00e1391dc0f10000f112601f1280b50b80ce1cb12800002f0af0651e12610e00e40c727424f1c312812800004d0af23b23d2091c912421313c0ee1972610000c21980be2092090000af02f04d07507705c1281c80bd0c12741dd23b00f06500004d0af16a22c0c20cf0e01c91c623b05e0b823d1c81292610f11970c620902a0650f100002f0af1e11e313c00e1d720900002f04d0332032160870770e22091e123f1372612610000dc0af0d90da0d720d11010c1110ff09403d1a80bd0c21ce1a80000af03318d18c0de0e720121616413707512a0b31a81a80000af0b50b80ce1ce18a0c203d00004d02f1e71e41e40001e403d1e40000dc0af04d,
0xd627420e23d1021030b80ce1c60070000dc0af1010ff1000ad20e0d90da0d709403d0cf1d31932370ea0e618e23700002f1e62371dc23700004d0af02f18d0de0dd1e626e10e2162111201d32371dc0c60c41871d300013901423723700014300e2371e60000af04d0b40b50b30bd18d0de0dd0f516a0cf18a1e610e26e14300e2370cf0000af03302f2162012111371531e61201141a61d314a0c30c61e11eb0541e60000af03302f0f50f621318410e0cf2012111d41371531e611c0c31a624014a0541e10f50000af03302f0f10e803d18d18c1f51840de0dd0e70f50cf1642131d410e0c32011871531e60c62401e305403d0001e40a822e22e0000af0dc12823b0d90da0d720d11010c1110ff03d0940f118d18c0de0dd0e721616422e12a0b40b30f51bf21321111c22e0000af0bd0c21ce0f10000af0dc03320e10010210320d0070d80d623b0b50b80ce0f11cb26711206626523b00004d23d23b23f09623b0000af0330e00e42741c91c81131291642010b313715c23d0000af04d,
0x20e0931021031c015d1130fb2030661e00ba0ca1621c00000af0f212222c0a31131130000af02f04d21326e0f214f01c19b1e01450c90ba1ab1820b80f20000af02f04d22021f1220fb21326e14f01c19b23c1e01450ed0c90ba15d1820b815d0000dc0af20d1010ff1000940ad20e0d90da1e620d00004d02f10e1e21431e61e00ea0e60ba0ca1bb18f0c31e600002f04d10e1431e00ba0c41bb10e00004d26e10e1872330be0c00bf1d510e00002f04d03318b0b60cc0c61891bb1d61d10f60ba2331e00ea06624023300003304d0de0dd2012162111371201a71d60ba0be0c618718700003304d0af02f0dc16420d1010ff1000940ad20e0d90da1b526e1e210e19318d1d30de0b32011a713716400004d0af1431e626c0ea0dd21316911d1b50000dc0af04d02f0d70d80d60e00e420e09310010210305e1171641b51120c026c1e201c16400003304d0b30bc1a71981350c026c1bd11711700004d0af1c905e26c11222c16424f0b51291c805e0000a80070070000dc0af23720d0070d7,
0xf10026a26a00008e1700330920ab02f04d0aa18b0b30ba0bb17a1e016e0d10d213514a07525118b0000330ab02f04d0aa09218b0d317d0b60c907f1e024914a18b00008e02f0331700ab0aa09218b0d117d0b60b70c91850d00fc18b0000920ab08e0af0aa17004d02f17a0b40b51342281c11e50c30bc1e018b01c0c61e218b0000dc04d02f0ab0331701021031c122610810a0fb26c16f06607505c1c10000af04d03302f0ab1700ad1bb10826c14a0141e52430751e50000af0aa0ab08e0920e50e00e417a0b40b50b313417d08f0d30bc05f05f0001700ab02f03304d0af05f0ad1bb1d610826c14a0141e524307505f0000dc0ab04d03317002f10210300516e2430cc0091ab2670360771e505f0000330ab08e17013715314f25500508705f00500004d03302f0ab1a71c11370cc16e1c10000aa0ab09208e08e00009202f1701700000920aa0aa0000ab0920920000a90ab22e0ab00004d22e2021e722e00002f04d0071e71c01e700004d02f0330dc0af16420d0d70d80d60e00e4,
0x8e04f0e50e00e417a0b40b50b317d08f0d30bc1971e50e110010210300516e2430bf0091e216601c1d70e50000aa18d04f04f0000dc0ab0aa0920b90d204f0fb0f917a0b40b50b30bc1e510010210322604f00017002f0ab04d0b80750770f316e0b90bf25126c11d1081bd0b90000920aa03302f0ab04d0dc0af08e16f0b50b817a0d117d24a14a03626c1e02461ab11d1080c80e61021ca2171140b800017004d02f0af0dc0750770f326c01c26e1e212412319305c1030f300004d08e0dc0af11d10812026e05c12922721b1011000f30a30ad0fc02a00e25a0f300005f18b05f00018b0f926a18b0000af0aa08e0ab09204d02f17026a07f1d907725126c1e00c917d0d117a13422822712012905c26a00003317008e04d0dc0aa0af13501c15c26e0ff22822712312c05c2510000920aa0ab03302f04d16f0b517a0d117d24a0c914a1e01d900017002f0ab07507f16f0b807f0000920330ab08e17002f0aa0af0dc04d0b30ba0bb17a1e00d113514a01c17d25126e0b70751d91dd228,
0x330ab02f08e0af0dc17004d0aa0920e117a0d10d217d0b60b712c24526c0f00e611d10812021d26e21811414f0801021ca21e0c80f71fb24903612c00003308e04d0dc17002f0ab13506614a01c20624a2522470ff10810a0750f005c24912c0e222212c0000aa09202f0ab04d08e0dc0330af0b40b50bd17d0d30ef2451350662062530ff10a1531c805c12c0e10000af0aa0ab0e117e0a81691cb1cb0000aa08e0ab0921cb17a0b30bd08f18d1cb0000920aa03308e04d0dc17002f0ab0af0d10d217d0b60b70b41cb13506614a01c20624a2470ff10a07505c24912c0e22271cb00002f0ab04d08e0dc0af0aa24526c0e611d10812021a2181021121cb1910ce0e319c1cb00008e0af02f17004d0ab0aa0920e50a816905f18d0bd0c10c217a0d10d217d0e126c11d10826e14f1dd1df0c81ca1121140ad2172580e60e100003317008e04d0af13506614a01c25226e0fc12416a0e10000aa0920ab08e0e017a0b30bd08f05f0000af0aa05f1690e50e50001700af02f04d0ab0dc0aa092,
0xcd1351372450f02341df21c21d12a21d0001cb0af1261151ce1df00010810a26b2340001cb0af10c1111ce1dd00002f0ab0af1701cb1dd0c10cd16f1c807507712a12905c0cd0000dc1cb0af04d0ab02f08e1dd1ce1041261241ca0c824c2451df0f00e621d23410a1dd00003317006601c01624c0001cb08e04d02f11611521c22310810a0df24c2341dd26b0141dd00017008e03304d02f0ab0dc15307525324a0f714a22f2451030f023423400017008e0ab02f04d0330aa0dc0af1cb09226e17a1cd0d10d210c11517d1c92250b60c10df2301021031680f716e13715314f07524716f0e30ce2561ac08726e0000aa0af0dc04d02f0ab08e0330b40b30bd17d1c90ef0ff24515c13526e0000aa0ab1cb0ac17e0a826e1cb00003304d08e0ab02f0dc0af0aa12c26e17a0b40bd17d1c90ef0ff24520613526e0000920af03308e04d0dc17002f0ab0aa0d10d217d0b41cd26c13514a01c20624a26e2470ff0752490f70e223522512126e00002f0ab04d0aa24526c0e611211423026c000,
0x17a0d10d20e017d0b71dd22712a1161ce12424c1ca1e00c81dd0000920aa0ab0bd17a0d10d217d0b60b71dd1df0c10c10000ac1cb0af0aa0be0e018d2270c112a1291162241cf0fc0ce19c0c100002f0ab04d0dc1cb0ac0af22f01f10808f2470be10412a16a2270e30be0000ac04d02f0ab1cb0af2650be0df0e622724511624c1ce1240be0000aa0ac02f1971390be1dc0be00003326726506626500008e13909a13900008e1cb04d02f0ab0af0aa0ac21c12a11601f1ce2451240e61ca1970be01f0000aa0ac08e1cb0dc02f17018d0df19722f21c21712a1291021c601f0ce0c51e107507705c22f00002f0ab04d0ac0af0dc10a08f2470e30e219c16a22f0ce1041021c622f00017014f01c23408f0000aa0ac0920ab08e0b30bd18d08f0bd0000aa0ab0ac17e0a826e0ac00026e0ef26e0001cb0af0330dc08e04d0ab02f0920aa21d17a0b40b50b30bd17d0d30ef24513506615c2530ff10a1531c805c12a0ef0000920aa0ab0d10d217d0b70b41dd21d21d0001cb08e0ab02f04d033,
0xd022b22b0001350ab0aa17a17a00009217e0ab0ac0aa0d00af1cb0dc0a802f04d0330c108e0d10e017d2280b70b40c911010c1110ff1e01d01350bb15c1350000920aa0ab0c10a817003302f08e17e1cb16c0d10d20e017d1d90c90750770d00fc0a312a12905c0d00000af0ac1cb2270a31110a30000af0ac0aa09208e17e0c102f0ab0dc0a817a0b40b50b313417d16f0d307922c1bf1c30c010a0bc1861850fb0f90cc16c16e1d110410222600516c0001cb0af0ac12611522c22c00004d0a802f1bf1c308f0c01e20c00000a80ab0aa17e17e0000c10a80a80000ac0aa0af1690c10c10000ab0aa0c117e1dd0c10000ac0af1cb0920ab0aa1dd0b40b50b317d0d30790d113716f26b10c11122c1dd0001cb02f0ab17012a12911616f07f07705c16f0000fb0f911611600004d02f0af1701c80c01e21da14f01c11d12326b26b0000ac0af0dc1cb03317008e19c16a0fb0f910412612424c1161bf08f2340161371530872551370001cb12911622d1160000920aa0ab0ac1cb0af02f04d,
0xcc0bc0e40ab02f16e0e40000aa0c10cc0cc0001021030bc0d31c508e0b31350920af0a80050bc0001020aa0d30d01680aa0001150dc1031030001150dc1021020000bc0d00b41151d21150001c517a0bc0bc0000af17e0e40e400017d09207909200017d0920d30d30001150d00b408e1c51c500008e0af0d00aa0ac2280af0000b40ab0aa17d17d00022b1cb11511500017a0ac0a80c108e0aa0ab0920af13408e00017a0b30b300017a0b40b40001350ac0aa0af]

def Γ3 : ∀ v, v < 24 → (Tm 0x9403).testBit v = true → v < 5 ∨ (7 ≤ v ∧ (0x9403 : Nat).testBit (v - 7) = true) := by decide
def Γ4 : ∀ v, v < 24 → (Rm 0x9403).testBit v = true → 5 ≤ v ∧ ¬ (7 ≤ v ∧ (0x9403 : Nat).testBit (v - 7) = true) := by decide
def υ5 : α4 0x9403 δ9 γ0 γ1 ε0 = true := by decide +kernel
def υ6 : τ 12 12 4095 255 1140 43 (Θ ν8 δ9 γ0 γ1 ε0) (Φ δ9 γ0 γ1 ε0) κ7 = true := by
  decide +kernel


/-- The labelled Paley-17 gluing with four neighbours of the pivot inside `L`, side C of the split. -/
theorem Γ5 : ∀ G : SimpleGraph (Fin 24), G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
    (∀ v : Fin 24, G.Adj 0 v ↔ 1 ≤ v.val ∧ v.val ≤ 6) →
    (∀ i j : Fin 17, i < j →
      (G.Adj (Fin.natAdd 7 i) (Fin.natAdd 7 j) ↔
        (0xd18bd18ba3168c74634668da3d1d1a6b77 : Nat).testBit (j.val*(j.val-1)/2+i.val) = true)) →
    ∀ M : Finset (Fin 24), (∀ v ∈ M, 7 ≤ v.val) → M.card = 5 →
    (∀ S : Finset (Fin 24), (∀ v ∈ S, v.val < 5 ∨ v ∈ M) → ¬ G.IsNClique 3 S) →
    (∀ S : Finset (Fin 24), (∀ v ∈ S, 5 ≤ v.val ∧ v ∉ M) → ¬ Gᶜ.IsNClique 4 S) →
    ¬ (∃ x ∈ M, ∃ y ∈ M, ∃ z ∈ M, ∃ w ∈ M, y ≠ z ∧ y ≠ w ∧ z ≠ w ∧ G.Adj x y ∧ G.Adj x z ∧ G.Adj x w) →
    ¬ (∃ x ∈ M, ∀ y ∈ M, ¬ G.Adj x y) →
    False := by
  intro G hK hI h0 hblk M hM hc tri ind hs1 hs2
  have H : Hyp G M := ⟨hK, hI, h0, Θ9 G hblk, hM, hc, tri, ind⟩
  obtain ⟨j, hj, G1, M1, H1, hrep1⟩ := τ5 H ⟨hs1, hs2⟩
  obtain ⟨G2, M2, H2, hm2, s1, s2, s3, s4⟩ := τ7 H1
  have hrep : ∀ v : Fin 24, v ∈ M2 ↔ 7 ≤ v.val ∧ (ξ7.getD j 0).testBit (v.val - 7) = true :=
    fun v => (hm2 v).trans (hrep1 v)
  interval_cases j
  · exact ε3 0x163 Θ5 Θ6 H2 hrep ⟨s1, s2, s3, s4⟩ _ _ _ _ ψ2 ψ3
  · exact ε3 0xc13 Θ7 Θ8 H2 hrep ⟨s1, s2, s3, s4⟩ _ _ _ _ ψ4 ψ5
  · exact ε3 0x1123 ψ7 ψ8 H2 hrep ⟨s1, s2, s3, s4⟩ _ _ _ _ τ9 υ0
  · exact ε3 0x20c9 ψ9 Γ0 H2 hrep ⟨s1, s2, s3, s4⟩ _ _ _ _ υ1 υ2
  · exact ε3 0x8c03 Γ1 Γ2 H2 hrep ⟨s1, s2, s3, s4⟩ _ _ _ _ υ3 υ4
  · exact ε3 0x9403 Γ3 Γ4 H2 hrep ⟨s1, s2, s3, s4⟩ _ _ _ _ υ5 υ6

end P17Glue

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1.H3 := P17Glue.Γ5
