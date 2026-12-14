import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
-- K = 3 Paley gluing: generator adapted from r45-b4 genK3.py (Pampasgras fleet; degree family removed and four-group split by r45-a3); certificates: r45-b4 degree-free encodings; checker and HG plumbing by r45-a1 / r45-a4 (credit lines below).
import Mathlib

-- Resolution checker: Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H3.R1.H4.R1.H2.R1.H1.R1.H1.lean (via LTS Wiki)
-- Clause families, unit clauses and the checker wrapper: adapted by r45-a1 (Pampasgras fleet); the gluing part by r45-a4.
namespace OMA.R45
def δ0 (v : Nat) : Nat := Nat.shiftLeft 1 v
def Γ7 (a : Nat → Bool) (p n : Nat) : Prop :=
  ∃ v, (p.testBit v = true ∧ a v = true) ∨ (n.testBit v = true ∧ a v = false)
def γ (a : Nat → Bool) (c : Nat × Nat) : Prop :=
  (c.1 &&& c.2 = 0) ∧ Γ7 a c.1 c.2
private lemma δ5 (v w : Nat) : (δ0 v).testBit w = decide (v = w) := by
  change (1 <<< v).testBit w = decide (v = w)
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
private lemma ξ4 (x y w : Nat) :
    (Nat.lor x y).testBit w = (x.testBit w || y.testBit w) :=
  Nat.testBit_or x y w
private lemma δ1 (x y : Nat) : x &&& y = y &&& x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_and, Bool.and_comm]
private lemma δ7 (x y : Nat) : x ||| y = y ||| x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_or, Bool.or_comm]
private lemma β4 {x y : Nat} (h : x &&& y = 0) {v : Nat}
    (hx : x.testBit v = true) : y.testBit v = false := by
  have h0 : (x &&& y).testBit v = false := by rw [h]; simp
  rw [Nat.testBit_and, hx, Bool.true_and] at h0
  exact h0
private lemma β2 :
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
def ε9 : Nat × Nat → Nat × Nat → Option (Nat × Nat)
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
private lemma ε6 {a : Nat → Bool} {c1 c2 : Nat × Nat}
    (h1 : γ a c1) (h2 : γ a c2)
    (hd2 : c1.2 &&& c2.1 = 0) (hd1ne : c1.1 &&& c2.2 ≠ 0)
    (hpow : (c1.1 &&& c2.2) &&& ((c1.1 &&& c2.2) - 1) = 0) :
    γ a ((c1.1 ||| c2.1) ^^^ (c1.1 &&& c2.2), (c1.2 ||| c2.2) ^^^ (c1.1 &&& c2.2)) := by
  set d1 := c1.1 &&& c2.2 with hd1def
  obtain ⟨v, hv⟩ := β2 d1 hd1ne hpow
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
  have hn1v : c1.2.testBit v = false := β4 h1.1 hp1v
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
theorem κ7 {a : Nat → Bool} {c1 c2 c3 : Nat × Nat}
    (h1 : γ a c1) (h2 : γ a c2) (hres : ε9 c1 c2 = some c3) :
    γ a c3 := by
  rcases c1 with ⟨p1, n1⟩
  rcases c2 with ⟨p2, n2⟩
  unfold ε9 at hres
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
        exact ε6 h1 h2 (Nat.eq_of_beq_eq_true he1)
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
        have hcomm : p2 &&& n1 = n1 &&& p2 := δ1 _ _
        have hsym := ε6 h2 h1
          (by rw [δ1]; exact Nat.eq_of_beq_eq_true he2)
          (by rw [hcomm]; exact Nat.ne_of_beq_eq_false he1)
          (by rw [hcomm]; exact Nat.eq_of_beq_eq_true he3)
        rw [δ7 p2 p1, δ7 n2 n1, hcomm] at hsym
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
def Θ {α : Type} : Nat → List α → List α → List α
  | _, [], acc => acc.reverse
  | m, c :: cs, acc =>
    match Nat.beq (Nat.land m 1) 0 with
    | true => Θ (Nat.shiftRight m 1) cs acc
    | false => Θ (Nat.shiftRight m 1) cs (c :: acc)
def ε1 {α : Type} (m : Nat) (cs : List α) : List α :=
  Θ m cs []
private lemma α9 {α : Type} :
    ∀ (cs acc : List α) (m : Nat) (x : α),
      x ∈ Θ m cs acc → x ∈ cs ∨ x ∈ acc
  | [], acc, _, x, hx => by
    simp [Θ] at hx
    exact Or.inr hx
  | c :: cs, acc, m, x, hx => by
    unfold Θ at hx
    cases h : Nat.beq (Nat.land m 1) 0
    · rw [h] at hx
      rcases α9 cs (c :: acc) _ x hx with h1 | h2
      · exact Or.inl (List.mem_cons_of_mem c h1)
      · rcases List.mem_cons.mp h2 with rfl | h3
        · exact Or.inl List.mem_cons_self
        · exact Or.inr h3
    · rw [h] at hx
      rcases α9 cs acc _ x hx with h1 | h2
      · exact Or.inl (List.mem_cons_of_mem c h1)
      · exact Or.inr h2
private lemma θ8 {α : Type} {m : Nat} {cs : List α} {x : α}
    (hx : x ∈ ε1 m cs) : x ∈ cs := by
  rcases α9 cs [] m x hx with h | h
  · exact h
  · cases h
def δ6 {α : Type} : BTree α → Nat → List α → BTree α
  | t, _, [] => t
  | t, idx, c :: cs => δ6 (t.set idx c) (idx + 1) cs
private lemma δ2 {α : Type} {P : α → Prop} :
    ∀ (cs : List α) (t : BTree α) (idx : Nat),
      t.All P → (∀ c ∈ cs, P c) → (δ6 t idx cs).All P
  | [], _t, _, ht, _ => ht
  | c :: cs, t, idx, ht, hcs =>
    δ2 cs (t.set idx c) (idx + 1)
      (t.set_all ht idx c (hcs c List.mem_cons_self))
      (fun x hx => hcs x (List.mem_cons_of_mem c hx))
def γ3 (depth : Nat) (cs : List (Nat × Nat)) : Option (BTree (Nat × Nat)) :=
  match cs with
  | [] => none
  | c0 :: _ => some (δ6 (BTree.mkD c0 depth) 0 cs)
private lemma ν0 {P : (Nat × Nat) → Prop} {depth : Nat} {cs : List (Nat × Nat)}
    {t : BTree (Nat × Nat)} (hcs : ∀ c ∈ cs, P c) (hload : γ3 depth cs = some t) :
    t.All P := by
  cases cs with
  | nil => simp [γ3] at hload
  | cons c0 rest =>
    simp only [γ3, Option.some.injEq] at hload
    subst hload
    exact δ2 (c0 :: rest) (BTree.mkD c0 depth) 0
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
def β5 (bits mask perChunkM1 : Nat) (t : BTree (Nat × Nat)) (st : BitStream)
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
        match ε9 acc (t.get sl) with
        | none => none
        | some acc' => β5 bits mask perChunkM1 t st1 acc' f
private lemma δ8 {a : Nat → Bool} {bits mask perChunkM1 : Nat}
    {t : BTree (Nat × Nat)} (ht : t.All (γ a)) :
    ∀ fuel st acc res st', γ a acc →
      β5 bits mask perChunkM1 t st acc fuel = some (res, st') → γ a res
  | 0, _, _, _, _, _, h => by simp [β5] at h
  | f + 1, st, acc, res, st', hacc, h => by
    unfold β5 at h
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
        cases hres : ε9 acc (t.get sl) with
        | none => rw [hres] at h; cases h
        | some acc' =>
          rw [hres] at h
          have hacc' : γ a acc' := κ7 hacc (t.get_all ht sl) hres
          exact δ8 ht f st1 acc' res st' hacc' h
def γ4 (bits mask perChunkM1 : Nat) (t : BTree (Nat × Nat)) (st : BitStream)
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
            match β5 bits mask perChunkM1 t st2 (t.get h0) chainFuel with
            | none => false
            | some ((p, n), st3) =>
              match Nat.beq p 0, Nat.beq n 0 with
              | true, true => true
              | _, _ => γ4 bits mask perChunkM1 (t.set dst (p, n)) st3 s chainFuel
theorem α5 {a : Nat → Bool} {bits mask perChunkM1 : Nat} :
    ∀ steps t st cf, t.All (γ a) →
      γ4 bits mask perChunkM1 t st steps cf = true → False
  | 0, _, _, _, _, h => by simp [γ4] at h
  | s + 1, t, st, cf, ht, h => by
    unfold γ4 at h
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
            cases h3 : β5 bits mask perChunkM1 t st2 (t.get h0) cf with
            | none => rw [h3] at h; cases h
            | some p3 =>
              rcases p3 with ⟨⟨p, n⟩, st3⟩
              rw [h3] at h
              dsimp only at h
              have hcl : γ a (p, n) := δ8 ht cf st2 (t.get h0) (p, n) st3 (t.get_all ht h0) h3
              cases hb1 : Nat.beq p 0 <;> cases hb2 : Nat.beq n 0
              · rw [hb1, hb2] at h; exact α5 s _ st3 cf (t.set_all ht dst (p, n) hcl) h
              · rw [hb1, hb2] at h; exact α5 s _ st3 cf (t.set_all ht dst (p, n) hcl) h
              · rw [hb1, hb2] at h; exact α5 s _ st3 cf (t.set_all ht dst (p, n) hcl) h
              · have hc1 : p = 0 := Nat.eq_of_beq_eq_true hb1
                have hc2 : n = 0 := Nat.eq_of_beq_eq_true hb2
                obtain ⟨v, hv⟩ := hcl.2
                rw [hc1, hc2] at hv
                simp at hv

def β3 (depth tokBits tokMask perChunkM1 steps chainFuel fMask : Nat)
    (F : List (Nat × Nat)) (chunks : List Nat) : Bool :=
  match γ3 depth (ε1 fMask F) with
  | none => false
  | some t => γ4 tokBits tokMask perChunkM1 t (.mk 0 0 chunks) steps chainFuel

end OMA.R45

namespace OMA.R45

theorem θ9 {depth tokBits tokMask perChunkM1 steps chainFuel fMask : Nat}
    {F : List (Nat × Nat)} {chunks : List Nat}
    (h : β3 depth tokBits tokMask perChunkM1 steps chainFuel fMask F chunks = true)
    (a : Nat → Bool) (hF : ∀ cl ∈ F, γ a cl) : False := by
  unfold β3 at h
  cases hload : γ3 depth (ε1 fMask F) with
  | none => rw [hload] at h; cases h
  | some t =>
    rw [hload] at h
    exact α5 steps t _ chainFuel
      (ν0 (fun cl hcl => hF cl (θ8 hcl)) hload) h

private lemma ε7 {n : Nat} {L : List Nat}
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
def θ0 (j : Nat) : Nat := j*(j-1)/2
theorem η2 (j : Nat) : θ0 (j+1) = θ0 j + j := by
  cases j with
  | zero => decide
  | succ j =>
    change (j+1+1)*(j+1)/2 = (j+1)*j/2+(j+1)
    have h : (j+1+1)*(j+1) = (j+1)*j+2*(j+1) := by ring
    rw [h]
    omega
theorem ξ5 : Monotone θ0 := by
  apply monotone_nat_of_le_succ
  intro j
  rw [η2]
  omega
end P17Glue

namespace P17Glue

open Finset SimpleGraph OMA.R45

/-- Variable of the edge `{i, j}` with `i < j` (graph6 column order). -/
def τ (i j : Nat) : Nat := j * (j - 1) / 2 + i

def β0 (x : Nat) : List Nat → Nat
  | [] => 0
  | y :: ys => Nat.lor (δ0 (τ x y)) (β0 x ys)

/-- Bits of all pairs of an increasing list. -/
def α4 : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.lor (β0 x xs) (α4 xs)

theorem ε5 (x : Nat) (ys : List Nat) (w : Nat) :
    (β0 x ys).testBit w = true ↔ ∃ y ∈ ys, τ x y = w := by
  induction ys with
  | nil => simp [β0]
  | cons y ys ih => simp [β0, Nat.testBit_or, δ5, ih]


theorem δ3 : ∀ (L : List Nat), L.Pairwise (· < ·) →
    ∀ x ∈ L, ∀ y ∈ L, x < y → (α4 L).testBit (τ x y) = true
  | [], _, x, hx, _, _, _ => absurd hx List.not_mem_nil
  | z :: zs, hpw, x, hx, y, hy, hxy => by
    rw [List.pairwise_cons] at hpw
    unfold α4
    rw [ξ4]
    rcases List.mem_cons.mp hx with rfl | hx'
    · rcases List.mem_cons.mp hy with rfl | hy'
      · omega
      · simp [(ε5 x zs _).mpr ⟨y, hy', rfl⟩]
    · have hzx := hpw.1 x hx'
      rcases List.mem_cons.mp hy with rfl | hy'
      · omega
      · simp [δ3 zs hpw.2 x hx' y hy' hxy]

theorem η3 {i j j' : Nat} (hij : i < j) (hjj : j < j') (i' : Nat) : τ i j < τ i' j' := by
  unfold τ
  have h1 : j * (j - 1) / 2 + j ≤ j' * (j' - 1) / 2 := by
    have hm := P17Glue.ξ5 (show j + 1 ≤ j' by omega)
    have hs := P17Glue.η2 j
    unfold P17Glue.θ0 at hm hs
    simp only [Nat.add_sub_cancel] at hm hs
    omega
  omega

theorem τ6 {i j i' j' : Nat} (hij : i < j) (hij' : i' < j') (h : τ i j = τ i' j') : i = i' ∧ j = j' := by
  rcases lt_trichotomy j j' with hj | rfl | hj
  · exact absurd h (ne_of_lt (η3 hij hj i'))
  · unfold τ at h; exact ⟨by omega, rfl⟩
  · exact absurd h.symm (ne_of_lt (η3 hij' hj i))

/-- The edge assignment of a graph on `Fin 24`. -/
noncomputable def α8 (G : SimpleGraph (Fin 24)) (k : Nat) : Bool := by
  classical
  exact decide (∃ i j : Fin 24, i < j ∧ τ i.val j.val = k ∧ G.Adj i j)

theorem θ1 (G : SimpleGraph (Fin 24)) {i j : Fin 24} (hij : i < j) :
    α8 G (τ i.val j.val) = true ↔ G.Adj i j := by
  unfold α8
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨i', j', hlt, he, hadj⟩
    obtain ⟨e1, e2⟩ := τ6 (Fin.lt_def.mp hlt) (Fin.lt_def.mp hij) he
    have : i' = i := Fin.ext e1
    have : j' = j := Fin.ext e2
    subst_vars
    exact hadj
  · intro h; exact ⟨i, j, hij, rfl, h⟩

end P17Glue

namespace P17Glue

open Finset SimpleGraph OMA.R45

def ε8 : Nat := 0xd18bd18ba3168c74634668da3d1d1a6b77

def ε2 : List (Nat × Nat) :=
  (List.range 17).flatMap (fun j => (List.range j).map (fun i =>
    if ε8.testBit (τ i j) then (δ0 (τ (7 + i) (7 + j)), 0) else (0, δ0 (τ (7 + i) (7 + j)))))

/-- Units for the pivot `0`: adjacent to `1..6`, non-adjacent to the Paley block `7..23`. -/
def κ0 : List (Nat × Nat) :=
  (List.range 6).map (fun k => (δ0 (τ 0 (1 + k)), 0)) ++
    (List.range 17).map (fun k => (0, δ0 (τ 0 (7 + k))))

/-- `L = {0,1,2,3} ∪ M` and `R = {4,5,6} ∪ (block \ M)` as vertex masks (`m` = mask of `M` in the block). -/
def Tm (m : Nat) : Nat := 15 ||| (m <<< 7)
def Rm (m : Nat) : Nat := 112 ||| ((m ^^^ (2 ^ 17 - 1)) <<< 7)

/-- Lex clause for the pair `(u, w)`, depth `t`, agreement pattern `n` on the block columns `7..6+t`. -/
def ρ2 (u w n : Nat) : Nat → Nat
  | 0 => 0
  | s + 1 => if n.testBit s then ρ2 u w n s else ρ2 u w n s ||| δ0 (τ u (7 + s)) ||| δ0 (τ w (7 + s))
def ρ3 (u w n : Nat) : Nat → Nat
  | 0 => 0
  | s + 1 => if n.testBit s then ρ3 u w n s ||| δ0 (τ u (7 + s)) ||| δ0 (τ w (7 + s)) else ρ3 u w n s
def α3 (u w t n : Nat) : Nat × Nat :=
  (ρ2 u w n t ||| δ0 (τ u (7 + t)), ρ3 u w n t ||| δ0 (τ w (7 + t)))

/-- Rows of `1, 2, 3` and of `4, 5, 6` in lexicographic order on the block columns `7..14`. -/
def ξ8 : List (Nat × Nat) :=
  [(1, 2), (2, 3), (4, 5), (5, 6)].flatMap (fun p =>
    (List.range 8).flatMap (fun t => (List.range (2 ^ t)).map (fun n => α3 p.1 p.2 t n)))

theorem ν1 (G : SimpleGraph (Fin 24)) {i j : Fin 24} (hij : i < j) (h : G.Adj i j) :
    γ (α8 G) (δ0 (τ i.val j.val), 0) :=
  ⟨by simp, ⟨τ i.val j.val, Or.inl ⟨by rw [δ5]; simp, (θ1 G hij).mpr h⟩⟩⟩

theorem ν2 (G : SimpleGraph (Fin 24)) {i j : Fin 24} (hij : i < j) (h : ¬ G.Adj i j) :
    γ (α8 G) (0, δ0 (τ i.val j.val)) := by
  refine ⟨by simp, ⟨τ i.val j.val, Or.inr ⟨by rw [δ5]; simp, ?_⟩⟩⟩
  cases hv : α8 G (τ i.val j.val)
  · rfl
  · exact absurd ((θ1 G hij).mp hv) h

theorem γ0 {G : SimpleGraph (Fin 24)} {S : Finset (Fin 24)}
    (h : ∀ x ∈ S, ∀ y ∈ S, x < y → G.Adj x y) : G.IsClique (S : Set (Fin 24)) := by
  intro x hx y hy hxy
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · exact h x hx y hy hlt
  · exact (h y hy x hx hgt).symm

theorem η6 (G : SimpleGraph (Fin 24))
    (hblock : ∀ i j : Fin 24, 7 ≤ i.val → i < j →
      (G.Adj i j ↔ ε8.testBit ((j.val - 7) * (j.val - 7 - 1) / 2 + (i.val - 7)) = true)) :
    ∀ cl ∈ ε2, γ (α8 G) cl := by
  intro cl hcl
  unfold ε2 at hcl
  obtain ⟨j, hj, hcl⟩ := List.mem_flatMap.mp hcl
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hcl
  rw [List.mem_range] at hj hi
  let a : Fin 24 := ⟨7 + i, by omega⟩
  let b : Fin 24 := ⟨7 + j, by omega⟩
  have hab : a < b := by rw [Fin.lt_def]; simp [a, b]; omega
  have hb := hblock a b (by simp [a]) hab
  have e1 : (b.val - 7) * (b.val - 7 - 1) / 2 + (a.val - 7) = τ i j := by
    simp [a, b, τ]
  rw [e1] at hb
  split_ifs with ht
  · exact ν1 G hab (hb.mpr ht)
  · exact ν2 G hab (fun h => ht (hb.mp h))

end P17Glue

namespace P17Glue

open Finset SimpleGraph OMA.R45

/-! Explicit input clauses (r45-a4): a clause of a family is given by the vertex mask of its vertex set. -/

/-- The vertices of a vertex mask, increasing. -/
def β1 (V : Nat) : List Nat := (List.range 24).filter (fun x => V.testBit x)

theorem ξ9 (V : Nat) :
    (β1 V).Pairwise (· < ·) ∧ ∀ x ∈ β1 V, x < 24 ∧ V.testBit x = true := by
  refine ⟨List.Pairwise.filter _ List.pairwise_lt_range, ?_⟩
  intro x hx
  simp only [β1, List.mem_filter, List.mem_range] at hx
  exact hx

/-- The clause of the vertex set `V`: not all pairs of colour `c`. -/
def ν3 (c : Bool) (V : Nat) : Nat × Nat :=
  if c then (0, α4 (β1 V)) else (α4 (β1 V), 0)

/-- `V` has `k` vertices, all allowed. -/
def κ3 (allowed k : Nat) (V : Nat) : Bool :=
  ((β1 V).length == k) && (β1 V).all (fun x => allowed.testBit x)

theorem θ2 (G : SimpleGraph (Fin 24)) (allowed k : Nat) (c : Bool)
    (hP : ∀ S : Finset (Fin 24), S.card = k → (∀ v ∈ S, allowed.testBit v.val = true) →
      (∀ x ∈ S, ∀ y ∈ S, x < y → (G.Adj x y ↔ c = true)) → False)
    (V : Nat) (hV : κ3 allowed k V = true) : γ (α8 G) (ν3 c V) := by
  simp only [κ3, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hV
  obtain ⟨hlen, hal⟩ := hV
  obtain ⟨hpw, hmem⟩ := ξ9 V
  have hlt : ∀ x ∈ β1 V, x < 24 := fun x hx => (hmem x hx).1
  obtain ⟨S, hScard, hSmem⟩ := ε7 hpw hlt
  have hcard : S.card = k := by rw [hScard, hlen]
  have hall : ∀ v ∈ S, allowed.testBit v.val = true := fun v hv => hal v.val ((hSmem v).mp hv)
  have hnot : ¬ (∀ x ∈ S, ∀ y ∈ S, x < y → (G.Adj x y ↔ c = true)) := fun h => hP S hcard hall h
  push Not at hnot
  obtain ⟨x, hx, y, hy, hxy, hne⟩ := hnot
  have hbit : (α4 (β1 V)).testBit (τ x.val y.val) = true :=
    δ3 (β1 V) hpw x.val ((hSmem x).mp hx) y.val ((hSmem y).mp hy) (Fin.lt_def.mp hxy)
  have ha := θ1 G hxy
  cases c
  · have hadj : G.Adj x y := by
      rcases hne with ⟨h, _⟩ | ⟨_, h⟩
      · exact h
      · cases h
    show γ (α8 G) (α4 (β1 V), 0)
    exact ⟨by simp, ⟨τ x.val y.val, Or.inl ⟨hbit, ha.mpr hadj⟩⟩⟩
  · have hnadj : ¬ G.Adj x y := by
      rcases hne with ⟨_, h⟩ | ⟨h, _⟩
      · exact absurd rfl h
      · exact h
    show γ (α8 G) (0, α4 (β1 V))
    refine ⟨by simp, ⟨τ x.val y.val, Or.inr ⟨hbit, ?_⟩⟩⟩
    cases hv : α8 G (τ x.val y.val)
    · rfl
    · exact absurd (ha.mp hv) hnadj

theorem κ4 {G : SimpleGraph (Fin 24)} {k allowed : Nat}
    (hno : ∀ S : Finset (Fin 24), (∀ v ∈ S, allowed.testBit v.val = true) → ¬ G.IsNClique k S)
    (V : Nat) (hV : κ3 allowed k V = true) : γ (α8 G) (ν3 true V) := by
  apply θ2 G allowed k true _ V hV
  intro S hcard hall hpairs
  exact hno S hall ⟨γ0 (fun x hx y hy hxy => (hpairs x hx y hy hxy).mpr rfl), hcard⟩

theorem θ3 {G : SimpleGraph (Fin 24)} {k allowed : Nat}
    (hno : ∀ S : Finset (Fin 24), (∀ v ∈ S, allowed.testBit v.val = true) → ¬ Gᶜ.IsNClique k S)
    (V : Nat) (hV : κ3 allowed k V = true) : γ (α8 G) (ν3 false V) := by
  apply θ2 G allowed k false _ V hV
  intro S hcard hall hpairs
  refine hno S hall ⟨γ0 (fun x hx y hy hxy => ?_), hcard⟩
  rw [SimpleGraph.compl_adj]
  refine ⟨ne_of_lt hxy, fun h => ?_⟩
  have := (hpairs x hx y hy hxy).mp h
  cases this

/-! Symmetry clauses. -/

/-- Row `u` is lexicographically at least row `w` on the block columns `7..14`. -/
def Δ (G : SimpleGraph (Fin 24)) (u w : Fin 24) : Prop :=
  ∀ t : Nat, (ht : t < 8) →
    (∀ s : Nat, (hs : s < t) → (G.Adj u ⟨7 + s, by omega⟩ ↔ G.Adj w ⟨7 + s, by omega⟩)) →
    G.Adj w ⟨7 + t, by omega⟩ → G.Adj u ⟨7 + t, by omega⟩

def ν4 : List (Nat × Nat) := [(1, 2), (2, 3), (4, 5), (5, 6)]

/-- Bit facts about one lex clause, checked by evaluation. -/
def κ1 (u w t n : Nat) : Bool :=
  ((α3 u w t n).1 &&& (α3 u w t n).2 == 0) && (α3 u w t n).1.testBit (τ u (7 + t)) &&
    (α3 u w t n).2.testBit (τ w (7 + t)) &&
    (List.range t).all (fun s =>
      if n.testBit s then (α3 u w t n).2.testBit (τ u (7 + s)) && (α3 u w t n).2.testBit (τ w (7 + s))
      else (α3 u w t n).1.testBit (τ u (7 + s)) && (α3 u w t n).1.testBit (τ w (7 + s)))

def ν5 : Bool :=
  ν4.all (fun p => (List.range 8).all (fun t => (List.range (2 ^ t)).all (fun n => κ1 p.1 p.2 t n)))

def ξ6 : ν5 = true := by decide +kernel

theorem η0 (G : SimpleGraph (Fin 24)) (u : Nat) (hu : u < 7) (s : Nat) (hs : s < 17) :
    α8 G (τ u (7 + s)) = true ↔ G.Adj ⟨u, by omega⟩ ⟨7 + s, by omega⟩ :=
  θ1 G (i := ⟨u, by omega⟩) (j := ⟨7 + s, by omega⟩) (by rw [Fin.lt_def]; simp; omega)

theorem β7 (G : SimpleGraph (Fin 24)) (u w : Nat) (hu : u < 7) (hw : w < 7)
    (hlex : Δ G ⟨u, by omega⟩ ⟨w, by omega⟩) (t n : Nat) (ht : t < 8)
    (hfacts : κ1 u w t n = true) :
    γ (α8 G) (α3 u w t n) := by
  simp only [κ1, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hfacts
  obtain ⟨⟨⟨hdis, hut⟩, hwt⟩, hs⟩ := hfacts
  refine ⟨hdis, ?_⟩
  have pos (s : Nat) (hst : s < t) (hb : n.testBit s = false) :
      (α3 u w t n).1.testBit (τ u (7 + s)) = true ∧ (α3 u w t n).1.testBit (τ w (7 + s)) = true := by
    have := hs s hst; rw [hb] at this; simpa using this
  have neg (s : Nat) (hst : s < t) (hb : n.testBit s = true) :
      (α3 u w t n).2.testBit (τ u (7 + s)) = true ∧ (α3 u w t n).2.testBit (τ w (7 + s)) = true := by
    have := hs s hst; rw [hb] at this; simpa using this
  by_cases hA : ∃ s, s < t ∧ α8 G (τ u (7 + s)) ≠ n.testBit s
  · obtain ⟨s, hst, hne⟩ := hA
    cases hb : n.testBit s
    · rw [hb] at hne
      exact ⟨τ u (7 + s), Or.inl ⟨(pos s hst hb).1, by simpa using hne⟩⟩
    · rw [hb] at hne
      exact ⟨τ u (7 + s), Or.inr ⟨(neg s hst hb).1, by simpa using hne⟩⟩
  by_cases hB : ∃ s, s < t ∧ α8 G (τ w (7 + s)) ≠ n.testBit s
  · obtain ⟨s, hst, hne⟩ := hB
    cases hb : n.testBit s
    · rw [hb] at hne
      exact ⟨τ w (7 + s), Or.inl ⟨(pos s hst hb).2, by simpa using hne⟩⟩
    · rw [hb] at hne
      exact ⟨τ w (7 + s), Or.inr ⟨(neg s hst hb).2, by simpa using hne⟩⟩
  push Not at hA hB
  have agree : ∀ s : Nat, (hs' : s < t) →
      (G.Adj ⟨u, by omega⟩ ⟨7 + s, by omega⟩ ↔ G.Adj ⟨w, by omega⟩ ⟨7 + s, by omega⟩) := by
    intro s hs'
    rw [← η0 G u hu s (by omega), ← η0 G w hw s (by omega), hA s hs', hB s hs']
  cases hua : α8 G (τ u (7 + t))
  · have hnu : ¬ G.Adj ⟨u, by omega⟩ ⟨7 + t, by omega⟩ := by
      rw [← η0 G u hu t (by omega), hua]; simp
    have hnw : ¬ G.Adj ⟨w, by omega⟩ ⟨7 + t, by omega⟩ := fun h => hnu (hlex t ht agree h)
    have hwa : α8 G (τ w (7 + t)) = false := by
      cases hh : α8 G (τ w (7 + t))
      · rfl
      · exact absurd ((η0 G w hw t (by omega)).mp hh) hnw
    exact ⟨τ w (7 + t), Or.inr ⟨hwt, hwa⟩⟩
  · exact ⟨τ u (7 + t), Or.inl ⟨hut, hua⟩⟩

theorem ξ7 (G : SimpleGraph (Fin 24))
    (hs : Δ G 1 2 ∧ Δ G 2 3 ∧ Δ G 4 5 ∧ Δ G 5 6) :
    ∀ cl ∈ ξ8, γ (α8 G) cl := by
  have hf := ξ6
  simp only [ν5, List.all_eq_true, List.mem_range] at hf
  intro cl hcl
  simp only [ξ8, List.mem_flatMap, List.mem_map, List.mem_range] at hcl
  obtain ⟨p, hp, t, ht, n, hn, rfl⟩ := hcl
  have hpt := hf p hp t ht n hn
  simp only [ν4, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact β7 G 1 2 (by omega) (by omega) hs.1 t n ht hpt
  · exact β7 G 2 3 (by omega) (by omega) hs.2.1 t n ht hpt
  · exact β7 G 4 5 (by omega) (by omega) hs.2.2.1 t n ht hpt
  · exact β7 G 5 6 (by omega) (by omega) hs.2.2.2 t n ht hpt


/-! The core: a fixed position `m` of `M`, sorted rows, a certificate. -/

def γ2 (d3 d4r d4k d5 : List Nat) : List (Nat × Nat) :=
  ε2 ++ κ0 ++ ξ8 ++ d3.map (ν3 true) ++ d4r.map (ν3 false) ++
    d4k.map (ν3 true) ++ d5.map (ν3 false)

def γ5 (fm : Nat) (d3 d4r d4k d5 : List Nat) : Nat :=
  fm ||| ((2 ^ (d3.length + d4r.length + d4k.length + d5.length) - 1) <<< 1179)

def δ9 (m : Nat) (d3 d4r d4k d5 : List Nat) : Bool :=
  d3.all (κ3 (Tm m) 3) && d4r.all (κ3 (Rm m) 4) && d4k.all (κ3 (2 ^ 24 - 1) 4) &&
    d5.all (κ3 (2 ^ 24 - 1) 5)

theorem κ8 (G : SimpleGraph (Fin 24))
    (h0 : ∀ v : Fin 24, G.Adj 0 v ↔ 1 ≤ v.val ∧ v.val ≤ 6) :
    ∀ cl ∈ κ0, γ (α8 G) cl := by
  intro cl hcl
  unfold κ0 at hcl
  rcases List.mem_append.mp hcl with hcl | hcl
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hcl
    rw [List.mem_range] at hk
    exact ν1 G (i := 0) (j := ⟨1 + k, by omega⟩) (by rw [Fin.lt_def]; simp)
      ((h0 _).mpr (by simp; omega))
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hcl
    rw [List.mem_range] at hk
    exact ν2 G (i := 0) (j := ⟨7 + k, by omega⟩) (by rw [Fin.lt_def]; simp)
      (fun h => by have := (h0 _).mp h; simp at this; omega)

theorem Γ5 (m : Nat) (d3 d4r d4k d5 : List Nat) (G : SimpleGraph (Fin 24))
    (hK : G.CliqueFree 4) (hI : Gᶜ.CliqueFree 5)
    (h0 : ∀ v : Fin 24, G.Adj 0 v ↔ 1 ≤ v.val ∧ v.val ≤ 6)
    (hblock : ∀ i j : Fin 24, 7 ≤ i.val → i < j →
      (G.Adj i j ↔ ε8.testBit ((j.val - 7) * (j.val - 7 - 1) / 2 + (i.val - 7)) = true))
    (htri : ∀ S : Finset (Fin 24), (∀ v ∈ S, (Tm m).testBit v.val = true) → ¬ G.IsNClique 3 S)
    (hind : ∀ S : Finset (Fin 24), (∀ v ∈ S, (Rm m).testBit v.val = true) → ¬ Gᶜ.IsNClique 4 S)
    (hs : Δ G 1 2 ∧ Δ G 2 3 ∧ Δ G 4 5 ∧ Δ G 5 6)
    (hd : δ9 m d3 d4r d4k d5 = true) {steps fuel fm : Nat} {chunks : List Nat}
    (cert : β3 12 12 4095 255 steps fuel (γ5 fm d3 d4r d4k d5) (γ2 d3 d4r d4k d5) chunks
      = true) : False := by
  simp only [δ9, Bool.and_eq_true, List.all_eq_true] at hd
  obtain ⟨⟨⟨h3, h4r⟩, h4k⟩, h5⟩ := hd
  apply θ9 cert (α8 G)
  intro cl hcl
  simp only [γ2, List.mem_append, List.mem_map] at hcl
  rcases hcl with ((((((hc | hc) | hc) | ⟨V, hV, rfl⟩) | ⟨V, hV, rfl⟩) | ⟨V, hV, rfl⟩) | ⟨V, hV, rfl⟩)
  · exact η6 G hblock cl hc
  · exact κ8 G h0 cl hc
  · exact ξ7 G hs cl hc
  · exact κ4 htri V (h3 V hV)
  · exact θ3 hind V (h4r V hV)
  · exact κ4 (fun S _ => hK S) V (h4k V hV)
  · exact θ3 (fun S _ => hI S) V (h5 V hV)

end P17Glue

namespace P17Glue

open Finset SimpleGraph OMA.R45

/-! Relabelling (r45-a4). -/

/-- Paley adjacency of block positions, symmetric. -/
def υ (x y : Nat) : Bool :=
  if x < y then ε8.testBit (τ x y) else if y < x then ε8.testBit (τ y x) else false

theorem κ5 {G H : SimpleGraph (Fin 24)} (e : G ↪g H) {S : Finset (Fin 24)} {k : Nat}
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
  hb : ∀ v w : Fin 24, 7 ≤ v.val → 7 ≤ w.val → (G.Adj v w ↔ υ (v.val - 7) (w.val - 7) = true)
  hM : ∀ v ∈ M, 7 ≤ v.val
  hc : M.card = 6
  tri : ∀ S : Finset (Fin 24), (∀ v ∈ S, v.val < 4 ∨ v ∈ M) → ¬ G.IsNClique 3 S
  ind : ∀ S : Finset (Fin 24), (∀ v ∈ S, 4 ≤ v.val ∧ v ∉ M) → ¬ Gᶜ.IsNClique 4 S

theorem Γ2 (G : SimpleGraph (Fin 24))
    (h : ∀ i j : Fin 17, i < j → (G.Adj (Fin.natAdd 7 i) (Fin.natAdd 7 j) ↔
      ε8.testBit (j.val * (j.val - 1) / 2 + i.val) = true)) :
    ∀ v w : Fin 24, 7 ≤ v.val → 7 ≤ w.val → (G.Adj v w ↔ υ (v.val - 7) (w.val - 7) = true) := by
  have Γ : ∀ v w : Fin 24, 7 ≤ v.val → v.val < w.val →
      (G.Adj v w ↔ ε8.testBit (τ (v.val - 7) (w.val - 7)) = true) := by
    intro v w hv hvw
    have hh := h ⟨v.val - 7, by omega⟩ ⟨w.val - 7, by omega⟩ (by rw [Fin.lt_def]; simp; omega)
    have e1 : (Fin.natAdd 7 (⟨v.val - 7, by omega⟩ : Fin 17) : Fin 24) = v := Fin.ext (by simp; omega)
    have e2 : (Fin.natAdd 7 (⟨w.val - 7, by omega⟩ : Fin 17) : Fin 24) = w := Fin.ext (by simp; omega)
    rw [e1, e2] at hh
    exact hh
  intro v w hv hw
  rcases lt_trichotomy v.val w.val with hlt | heq | hgt
  · rw [Γ v w hv hlt]
    simp [υ, hlt, show v.val - 7 < w.val - 7 by omega]
  · have : v = w := Fin.ext heq
    subst this
    simp [υ]
  · rw [G.adj_comm, Γ w v hw hgt]
    simp [υ, show ¬ v.val - 7 < w.val - 7 by omega, show w.val - 7 < v.val - 7 by omega]

theorem ο6 {G : SimpleGraph (Fin 24)}
    (hb : ∀ v w : Fin 24, 7 ≤ v.val → 7 ≤ w.val → (G.Adj v w ↔ υ (v.val - 7) (w.val - 7) = true)) :
    ∀ i j : Fin 24, 7 ≤ i.val → i < j →
      (G.Adj i j ↔ ε8.testBit ((j.val - 7) * (j.val - 7 - 1) / 2 + (i.val - 7)) = true) := by
  intro i j hi hij
  have hlt := Fin.lt_def.mp hij
  rw [hb i j hi (by omega)]
  simp [υ, show i.val - 7 < j.val - 7 by omega, τ]


/-- Relabelling by a permutation that fixes `0` and respects the vertex classes and the block. -/
theorem κ6 {G : SimpleGraph (Fin 24)} {M : Finset (Fin 24)} (H : Hyp G M)
    (π : Equiv.Perm (Fin 24)) (p0 : π 0 = 0)
    (p16 : ∀ v : Fin 24, (1 ≤ (π v).val ∧ (π v).val ≤ 6) ↔ (1 ≤ v.val ∧ v.val ≤ 6))
    (p4 : ∀ v : Fin 24, (π v).val < 4 ↔ v.val < 4)
    (p7 : ∀ v : Fin 24, 7 ≤ (π v).val ↔ 7 ≤ v.val)
    (ppal : ∀ v w : Fin 24, 7 ≤ v.val → 7 ≤ w.val →
      υ ((π v).val - 7) ((π w).val - 7) = υ (v.val - 7) (w.val - 7)) :
    Hyp (G.comap π) (M.map π.symm.toEmbedding) := by
  let iso : G.comap π ≃g G := SimpleGraph.Iso.comap π G
  have hiso : ∀ v, iso v = π v := fun v => rfl
  have memM : ∀ v, v ∈ M.map π.symm.toEmbedding ↔ π v ∈ M := by
    intro v
    rw [Finset.mem_map_equiv]
    simp
  have memL : ∀ v, (v.val < 4 ∨ v ∈ M.map π.symm.toEmbedding) → ((π v).val < 4 ∨ π v ∈ M) := by
    intro v h
    rcases h with h | h
    · exact Or.inl ((p4 v).mpr h)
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
    apply H.tri (S.map iso.toEmbedding.toEmbedding) _ (κ5 iso.toEmbedding hcl)
    intro x hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hx
    exact memL v (hS v hv)
  · intro S hS hcl
    apply H.ind (S.map iso.toEmbedding.toEmbedding) _
      (κ5 (SimpleGraph.Embedding.complEquiv iso.toEmbedding) hcl)
    intro x hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hx
    change 4 ≤ (π v).val ∧ π v ∉ M
    obtain ⟨h3, hnM⟩ := hS v hv
    refine ⟨?_, fun h => hnM ((memM v).mpr h)⟩
    have := p4 v
    omega

end P17Glue

namespace P17Glue

open Finset SimpleGraph OMA.R45

/-! Sorting the rows of `1, 2` and of `3, 4, 5, 6` (r45-a4). -/

open Classical in
/-- The row of `u` on the block columns `7..14`, column `7` most significant. -/
noncomputable def Γ (G : SimpleGraph (Fin 24)) (u : Fin 24) : Nat :=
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

theorem γ1 (G : SimpleGraph (Fin 24)) (u w : Fin 24) (h : Γ G w ≤ Γ G u) : Δ G u w := by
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
    unfold Γ at h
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
    unfold Γ at h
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
    unfold Γ at h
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
    unfold Γ at h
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
    unfold Γ at h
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
    unfold Γ at h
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
    unfold Γ at h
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
    unfold Γ at h
    omega


/-- A permutation that fixes `0`, the block and the classes `{1..3}`, `{4..6}`, `{0..3}`. -/
structure SwapOK (π : Equiv.Perm (Fin 24)) : Prop where
  p0 : π 0 = 0
  p16 : ∀ v : Fin 24, (1 ≤ (π v).val ∧ (π v).val ≤ 6) ↔ (1 ≤ v.val ∧ v.val ≤ 6)
  p4 : ∀ v : Fin 24, (π v).val < 4 ↔ v.val < 4
  pblk : ∀ v : Fin 24, 7 ≤ v.val → π v = v
  p7 : ∀ v : Fin 24, 7 ≤ (π v).val ↔ 7 ≤ v.val

theorem δ4 (G : SimpleGraph (Fin 24)) (π : Equiv.Perm (Fin 24)) (hπ : SwapOK π) (u : Fin 24) :
    Γ (G.comap π) u = Γ G (π u) := by
  unfold Γ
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


theorem κ2 {G : SimpleGraph (Fin 24)} {M : Finset (Fin 24)} (H : Hyp G M)
    (π : Equiv.Perm (Fin 24)) (hπ : SwapOK π) :
    Hyp (G.comap π) (M.map π.symm.toEmbedding) ∧
      (∀ v, v ∈ M.map π.symm.toEmbedding ↔ v ∈ M) := by
  refine ⟨κ6 H π hπ.p0 hπ.p16 hπ.p4 hπ.p7 ?_, ?_⟩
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
noncomputable def ε3 (G : SimpleGraph (Fin 24)) (a b : Fin 24) : Equiv.Perm (Fin 24) :=
  if Γ G a < Γ G b then Equiv.swap a b else Equiv.refl _

theorem η7 (G : SimpleGraph (Fin 24)) (a b : Fin 24) (h : SwapOK (Equiv.swap a b)) :
    SwapOK (ε3 G a b) := by
  unfold ε3
  split_ifs
  · exact h
  · exact ⟨rfl, fun v => Iff.rfl, fun v => Iff.rfl, fun v _ => rfl, fun v => Iff.rfl⟩

theorem ο0 (G : SimpleGraph (Fin 24)) (a b : Fin 24) (hab : a ≠ b) (h : SwapOK (Equiv.swap a b)) :
    Γ (G.comap (ε3 G a b)) a = max (Γ G a) (Γ G b) ∧
    Γ (G.comap (ε3 G a b)) b = min (Γ G a) (Γ G b) ∧
    ∀ c : Fin 24, c ≠ a → c ≠ b → Γ (G.comap (ε3 G a b)) c = Γ G c := by
  rw [δ4 G _ (η7 G a b h), δ4 G _ (η7 G a b h)]
  unfold ε3
  split_ifs with hlt
  · refine ⟨by rw [Equiv.swap_apply_left]; omega, by rw [Equiv.swap_apply_right]; omega, ?_⟩
    intro c hca hcb
    rw [δ4 G _ h, Equiv.swap_apply_of_ne_of_ne hca hcb]
  · refine ⟨by simp only [Equiv.refl_apply]; omega, by simp only [Equiv.refl_apply]; omega, ?_⟩
    intro c _ _
    rw [δ4 G _ ⟨rfl, fun v => Iff.rfl, fun v => Iff.rfl, fun v _ => rfl, fun v => Iff.rfl⟩]
    rfl

theorem ν6 : SwapOK (Equiv.swap (1 : Fin 24) 2) := ⟨by decide, by decide, by decide, by decide, by decide⟩
theorem ρ4 : SwapOK (Equiv.swap (2 : Fin 24) 3) := ⟨by decide, by decide, by decide, by decide, by decide⟩
theorem ν7 : SwapOK (Equiv.swap (4 : Fin 24) 5) := ⟨by decide, by decide, by decide, by decide, by decide⟩
theorem ρ5 : SwapOK (Equiv.swap (5 : Fin 24) 6) := ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- One comparator: a relabelled graph with the same block set and keys `max`/`min` at `a`/`b`. -/
theorem α6 {G : SimpleGraph (Fin 24)} {M : Finset (Fin 24)} (H : Hyp G M) (a b : Fin 24)
    (hab : a ≠ b) (h : SwapOK (Equiv.swap a b)) :
    ∃ G' M', Hyp G' M' ∧ (∀ v, v ∈ M' ↔ v ∈ M) ∧
      Γ G' a = max (Γ G a) (Γ G b) ∧ Γ G' b = min (Γ G a) (Γ G b) ∧
      ∀ c : Fin 24, c ≠ a → c ≠ b → Γ G' c = Γ G c := by
  obtain ⟨H', hM'⟩ := κ2 H (ε3 G a b) (η7 G a b h)
  exact ⟨_, _, H', hM', ο0 G a b hab h⟩


theorem ο7 {G : SimpleGraph (Fin 24)} {M : Finset (Fin 24)} (H : Hyp G M) :
    ∃ G' M', Hyp G' M' ∧ (∀ v, v ∈ M' ↔ v ∈ M) ∧
      Δ G' 1 2 ∧ Δ G' 2 3 ∧ Δ G' 4 5 ∧ Δ G' 5 6 := by
  obtain ⟨G1, M1, H1, m1, a1, b1, c1⟩ := α6 H 1 2 (by decide) ν6
  obtain ⟨G2, M2, H2, m2, a2, b2, c2⟩ := α6 H1 2 3 (by decide) ρ4
  obtain ⟨G3, M3, H3, m3, a3, b3, c3⟩ := α6 H2 1 2 (by decide) ν6
  obtain ⟨G4, M4, H4, m4, a4, b4, c4⟩ := α6 H3 4 5 (by decide) ν7
  obtain ⟨G5, M5, H5, m5, a5, b5, c5⟩ := α6 H4 5 6 (by decide) ρ5
  obtain ⟨G6, M6, H6, m6, a6, b6, c6⟩ := α6 H5 4 5 (by decide) ν7
  have c1_3 := c1 3 (by decide) (by decide)
  have c1_4 := c1 4 (by decide) (by decide)
  have c1_5 := c1 5 (by decide) (by decide)
  have c1_6 := c1 6 (by decide) (by decide)
  have c2_1 := c2 1 (by decide) (by decide)
  have c2_4 := c2 4 (by decide) (by decide)
  have c2_5 := c2 5 (by decide) (by decide)
  have c2_6 := c2 6 (by decide) (by decide)
  have c3_3 := c3 3 (by decide) (by decide)
  have c3_4 := c3 4 (by decide) (by decide)
  have c3_5 := c3 5 (by decide) (by decide)
  have c3_6 := c3 6 (by decide) (by decide)
  have c4_1 := c4 1 (by decide) (by decide)
  have c4_2 := c4 2 (by decide) (by decide)
  have c4_3 := c4 3 (by decide) (by decide)
  have c4_6 := c4 6 (by decide) (by decide)
  have c5_1 := c5 1 (by decide) (by decide)
  have c5_2 := c5 2 (by decide) (by decide)
  have c5_3 := c5 3 (by decide) (by decide)
  have c5_4 := c5 4 (by decide) (by decide)
  have c6_1 := c6 1 (by decide) (by decide)
  have c6_2 := c6 2 (by decide) (by decide)
  have c6_3 := c6 3 (by decide) (by decide)
  have c6_6 := c6 6 (by decide) (by decide)
  refine ⟨G6, M6, H6, fun v => by rw [m6, m5, m4, m3, m2, m1], ?_, ?_, ?_, ?_⟩
  · exact γ1 G6 1 2 (by omega)
  · exact γ1 G6 2 3 (by omega)
  · exact γ1 G6 4 5 (by omega)
  · exact γ1 G6 5 6 (by omega)

end P17Glue

namespace P17Glue

/-- The orbit representatives of this part (triangle-free 6-subsets of the block, split value g1). -/
def κ9 : List Nat := [0x1453,0x2cd,0x45b]

/-- Orbit table in 1 chunks by `mask % 1`; `(mask, k, j)`: the mask is the image of representative `j` under `x ↦ aff k x`. -/
def Γ3 : List (Nat × Nat × Nat) := [(5203,0,0),(10406,1,0),(20812,2,0),(41624,3,0),(83248,4,0),(35425,5,0),(70850,6,0),(10629,7,0),(21258,8,0),(42516,9,0),(85032,10,0),(38993,11,0),(77986,12,0),(24901,13,0),(49802,14,0),(99604,15,0),(68137,16,0),(4493,17,0),(8986,18,0),(17972,19,0),(35944,20,0),(71888,21,0),(12705,22,0),(25410,23,0),(50820,24,0),(101640,25,0),(72209,26,0),(13347,27,0),(26694,28,0),(53388,29,0),(106776,30,0),(82481,31,0),(33891,32,0),(67782,33,0),(82129,34,0),(33187,35,0),(66374,36,0),(1677,37,0),(3354,38,0),(6708,39,0),(13416,40,0),(26832,41,0),(53664,42,0),(107328,43,0),(83585,44,0),(36099,45,0),(72198,46,0),(13325,47,0),(26650,48,0),(53300,49,0),(106600,50,0),(55553,51,0),(111106,52,0),(91141,53,0),(51211,54,0),(102422,55,0),(73773,56,0),(16475,57,0),(32950,58,0),(65900,59,0),(729,60,0),(1458,61,0),(2916,62,0),(5832,63,0),(11664,64,0),(23328,65,0),(46656,66,0),(93312,67,0),(621,68,0),(1242,69,0),(2484,70,0),(4968,71,0),(9936,72,0),(19872,73,0),(39744,74,0),(79488,75,0),(27905,76,0),(55810,77,0),(111620,78,0),(92169,79,0),(53267,80,0),(106534,81,0),(81997,82,0),(32923,83,0),(65846,84,0),(11275,85,0),(22550,86,0),(45100,87,0),(90200,88,0),(49329,89,0),(98658,90,0),(66245,91,0),(1419,92,0),(2838,93,0),(5676,94,0),(11352,95,0),(22704,96,0),(45408,97,0),(90816,98,0),(50561,99,0),(101122,100,0),(71173,101,0),(50721,102,0),(101442,103,0),(71813,104,0),(12555,105,0),(25110,106,0),(50220,107,0),(100440,108,0),(69809,109,0),(8547,110,0),(17094,111,0),(34188,112,0),(68376,113,0),(5681,114,0),(11362,115,0),(22724,116,0),(45448,117,0),(90896,118,0),(75937,119,0),(20803,120,0),(41606,121,0),(83212,122,0),(35353,123,0),(70706,124,0),(10341,125,0),(20682,126,0),(41364,127,0),(82728,128,0),(34385,129,0),(68770,130,0),(6469,131,0),(12938,132,0),(25876,133,0),(51752,134,0),(103504,135,0),(717,0,1),(1434,1,1),(2868,2,1),(5736,3,1),(11472,4,1),(22944,5,1),(45888,6,1),(91776,7,1),(52481,8,1),(104962,9,1),(78853,10,1),(26635,11,1),(53270,12,1),(106540,13,1),(82009,14,1),(32947,15,1),(65894,16,1),(20563,17,1),(41126,18,1),(82252,19,1),(33433,20,1),(66866,21,1),(2661,22,1),(5322,23,1),(10644,24,1),(21288,25,1),(42576,26,1),(85152,27,1),(39233,28,1),(78466,29,1),(25861,30,1),(51722,31,1),(103444,32,1),(75817,33,1),(6533,34,1),(13066,35,1),(26132,36,1),(52264,37,1),(104528,38,1),(77985,39,1),(24899,40,1),(49798,41,1),(99596,42,1),(68121,43,1),(5171,44,1),(10342,45,1),(20684,46,1),(41368,47,1),(82736,48,1),(34401,49,1),(68802,50,1),(82097,51,1),(33123,52,1),(66246,53,1),(1421,54,1),(2842,55,1),(5684,56,1),(11368,57,1),(22736,58,1),(45472,59,1),(90944,60,1),(50817,61,1),(101634,62,1),(72197,63,1),(13323,64,1),(26646,65,1),(53292,66,1),(106584,67,1),(1115,0,2),(2230,1,2),(4460,2,2),(8920,3,2),(17840,4,2),(35680,5,2),(71360,6,2),(11649,7,2),(23298,8,2),(46596,9,2),(93192,10,2),(55313,11,2),(110626,12,2),(90181,13,2),(49291,14,2),(98582,15,2),(66093,16,2),(4429,17,2),(8858,18,2),(17716,19,2),(35432,20,2),(70864,21,2),(10657,22,2),(21314,23,2),(42628,24,2),(85256,25,2),(39441,26,2),(78882,27,2),(26693,28,2),(53386,29,2),(106772,30,2),(82473,31,2),(33875,32,2),(67750,33,2),(69841,34,2),(8611,35,2),(17222,36,2),(34444,37,2),(68888,38,2),(6705,39,2),(13410,40,2),(26820,41,2),(53640,42,2),(107280,43,2),(83489,44,2),(35907,45,2),(71814,46,2),(12557,47,2),(25114,48,2),(50228,49,2),(100456,50,2),(53633,51,2),(107266,52,2),(83461,53,2),(35851,54,2),(71702,55,2),(12333,56,2),(24666,57,2),(49332,58,2),(98664,59,2),(66257,60,2),(1443,61,2),(2886,62,2),(5772,63,2),(11544,64,2),(23088,65,2),(46176,66,2),(92352,67,2),(1581,68,2),(3162,69,2),(6324,70,2),(12648,71,2),(25296,72,2),(50592,73,2),(101184,74,2),(71297,75,2),(11523,76,2),(23046,77,2),(46092,78,2),(92184,79,2),(53297,80,2),(106594,81,2),(82117,82,2),(33163,83,2),(66326,84,2),(11299,85,2),(22598,86,2),(45196,87,2),(90392,88,2),(49713,89,2),(99426,90,2),(67781,91,2),(4491,92,2),(8982,93,2),(17964,94,2),(35928,95,2),(71856,96,2),(12641,97,2),(25282,98,2),(50564,99,2),(101128,100,2),(71185,101,2),(51745,102,2),(103490,103,2),(75909,104,2),(20747,105,2),(41494,106,2),(82988,107,2),(34905,108,2),(69810,109,2),(8549,110,2),(17098,111,2),(34196,112,2),(68392,113,2),(5713,114,2),(11426,115,2),(22852,116,2),(45704,117,2),(91408,118,2),(92289,119,2),(53507,120,2),(107014,121,2),(82957,122,2),(34843,123,2),(69686,124,2),(8301,125,2),(16602,126,2),(33204,127,2),(66408,128,2),(1745,129,2),(3490,130,2),(6980,131,2),(13960,132,2),(27920,133,2),(55840,134,2),(111680,135,2)]

def τ7 (r : Nat) : List (Nat × Nat × Nat) :=
  match r with
  | 0 => Γ3
  | _ => []

end P17Glue

namespace P17Glue

open Finset SimpleGraph OMA.R45

/-! Orbit step (r45-a4): an affine automorphism `x ↦ a x + b` of the Paley block moves `M` to a representative. -/

def fA (k : Nat) : Nat := [1, 2, 4, 8, 9, 13, 15, 16].getD (k / 17) 1
def fI (k : Nat) : Nat := [1, 9, 13, 15, 2, 4, 8, 16].getD (k / 17) 1
def η4 (k x : Nat) : Nat := (fA k * x + k % 17) % 17
def ε4 (k v : Nat) : Nat := if v < 7 then v else 7 + η4 k (v - 7)
def ν8 (k v : Nat) : Nat := if v < 7 then v else 7 + (fI k * (v - 7 + 17 - k % 17)) % 17

def η8 : Bool :=
  (List.range 136).all (fun k =>
    (List.range 24).all (fun v =>
      decide (ε4 k v < 24) && decide (ν8 k v < 24) && (ν8 k (ε4 k v) == v) && (ε4 k (ν8 k v) == v)) &&
    (List.range 17).all (fun x => decide (η4 k x < 17) &&
      (List.range 17).all (fun y => υ (η4 k x) (η4 k y) == υ x y)))

def η5 : η8 = true := by decide +kernel

theorem ο1 (k : Nat) (hk : k < 136) (v : Nat) (hv : v < 24) :
    ε4 k v < 24 ∧ ν8 k v < 24 ∧ ν8 k (ε4 k v) = v ∧ ε4 k (ν8 k v) = v := by
  have h := η5
  simp only [η8, List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := (h k hk).1 v hv
  exact ⟨h1, h2, h3, h4⟩

theorem Γ6 (k : Nat) (hk : k < 136) (x : Nat) (hx : x < 17) :
    η4 k x < 17 ∧ ∀ y, y < 17 → υ (η4 k x) (η4 k y) = υ x y := by
  have h := η5
  simp only [η8, List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at h
  exact (h k hk).2 x hx

def η1 (k : Nat) (hk : k < 136) : Equiv.Perm (Fin 24) where
  toFun v := ⟨ε4 k v.val, (ο1 k hk v.val v.isLt).1⟩
  invFun v := ⟨ν8 k v.val, (ο1 k hk v.val v.isLt).2.1⟩
  left_inv v := Fin.ext (ο1 k hk v.val v.isLt).2.2.1
  right_inv v := Fin.ext (ο1 k hk v.val v.isLt).2.2.2

theorem Ξ (k : Nat) (hk : k < 136) (v : Fin 24) : (η1 k hk v).val = ε4 k v.val := rfl

theorem θ4 (k v : Nat) (hv : v < 7) : ε4 k v = v := by simp [ε4, hv]
theorem γ6 (k v : Nat) (hv : 7 ≤ v) : ε4 k v = 7 + η4 k (v - 7) := by
  simp [ε4, show ¬ v < 7 by omega]

theorem θ5 {G : SimpleGraph (Fin 24)} {M : Finset (Fin 24)} (H : Hyp G M)
    (k : Nat) (hk : k < 136) :
    Hyp (G.comap (η1 k hk)) (M.map (η1 k hk).symm.toEmbedding) := by
  apply κ6 H (η1 k hk)
  · exact Fin.ext (by rw [Ξ]; rfl)
  · intro v
    rw [Ξ]
    by_cases hv : v.val < 7
    · rw [θ4 k _ hv]
    · rw [γ6 k _ (by omega)]; omega
  · intro v
    rw [Ξ]
    by_cases hv : v.val < 7
    · rw [θ4 k _ hv]
    · rw [γ6 k _ (by omega)]; omega
  · intro v
    rw [Ξ]
    by_cases hv : v.val < 7
    · rw [θ4 k _ hv]
    · rw [γ6 k _ (by omega)]; omega
  · intro v w hv hw
    rw [Ξ, Ξ, γ6 k _ hv, γ6 k _ hw]
    simp only [Nat.add_sub_cancel_left]
    exact (Γ6 k hk (v.val - 7) (by omega)).2 (w.val - 7) (by omega)

/-! The mask of `M`. -/

noncomputable def ψ (M : Finset (Fin 24)) : Nat := ∑ i ∈ M.image (fun v => v.val - 7), 2 ^ i

theorem α7 (M : Finset (Fin 24)) (i : Nat) :
    (ψ M).testBit i = true ↔ i ∈ M.image (fun v => v.val - 7) := by
  rw [← Nat.mem_bitIndices, ← List.mem_toFinset, ψ, Finset.toFinset_bitIndices_sum_two_pow]

theorem α2 {M : Finset (Fin 24)} (hM : ∀ v ∈ M, 7 ≤ v.val) (v : Fin 24) (hv : 7 ≤ v.val) :
    v ∈ M ↔ (ψ M).testBit (v.val - 7) = true := by
  rw [α7]
  constructor
  · intro h; exact Finset.mem_image.mpr ⟨v, h, rfl⟩
  · intro h
    obtain ⟨w, hw, hwv⟩ := Finset.mem_image.mp h
    have := hM w hw
    have : w = v := Fin.ext (by omega)
    exact this ▸ hw

theorem θ6 {M : Finset (Fin 24)} (i : Nat) (h : (ψ M).testBit i = true) : i < 17 := by
  rw [α7] at h
  obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp h
  have := w.isLt
  omega

/-! The decided case split over all masks. -/


def ν9 (m : Nat) : Bool :=
  match (τ7 (m % 1)).find? (fun e => e.1 == m) with
  | some e => decide (e.2.1 < 136) && decide (e.2.2 < 3) &&
      (List.range 17).all (fun x => m.testBit (η4 e.2.1 x) == (κ9.getD e.2.2 0).testBit x)
  | none => false

def ο8 (a0 a1 a2 a3 a4 a5 : Nat) : Nat := 2 ^ a0 + 2 ^ a1 + 2 ^ a2 + 2 ^ a3 + 2 ^ a4 + 2 ^ a5

/-- `x` closes a Paley triangle with two elements of `l`. -/
def ε0 (l : List Nat) (x : Nat) : Bool := l.any (fun y => l.any (fun z => υ y z && υ y x && υ z x))

theorem ξ0 {l : List Nat} {x : Nat} (h : ε0 l x = true) :
    ∃ y ∈ l, ∃ z ∈ l, υ y z = true ∧ υ y x = true ∧ υ z x = true := by
  obtain ⟨y, hy, h1⟩ := List.any_eq_true.mp h
  obtain ⟨z, hz, h2⟩ := List.any_eq_true.mp h1
  simp only [Bool.and_eq_true] at h2
  exact ⟨y, hy, z, hz, h2.1.1, h2.1.2, h2.2⟩

/-- `x` has two neighbours `y < z` in `l`. -/
def Γ4 (l : List Nat) (x : Nat) : Bool := l.any (fun y => l.any (fun z => decide (y < z) && υ x y && υ x z))

/-- Every element of `l` has two neighbours in `l`. -/
def ξ1 (l : List Nat) : Bool := l.all (Γ4 l)

/-- `l` contains a closed walk of length five (a 5-cycle, since `l` has no Paley triangle). -/
def τ8 (l : List Nat) : Bool :=
  l.any fun a => l.any fun b => υ a b && (l.any fun c => υ b c && (l.any fun d => υ c d &&
    (l.any fun e => υ d e && υ e a)))

/-- The group of this part. -/
def ρ6 (l : List Nat) : Bool := ξ1 l && τ8 l

def ξ2 (l : List Nat) (m : Nat) : Bool := !(ρ6 l) || ν9 m

theorem τ9 {G : SimpleGraph (Fin 24)} {M : Finset (Fin 24)} (H : Hyp G M) {l : List Nat}
    (hbits : ∀ x ∈ l, (ψ M).testBit x = true) {x : Nat} (hx : x ∈ l) :
    ∃ X : Fin 24, X ∈ M ∧ X.val = 7 + x := by
  have lx : x < 17 := θ6 x (hbits x hx)
  refine ⟨⟨7 + x, by omega⟩, (α2 H.hM _ (by simp)).mpr (by simpa using hbits x hx), rfl⟩

theorem γ7 {G : SimpleGraph (Fin 24)} {M : Finset (Fin 24)} (H : Hyp G M) {l : List Nat}
    (hconv : ∀ i, (ψ M).testBit i = true → i ∈ l) {v : Fin 24} (hv : v ∈ M) : v.val - 7 ∈ l :=
  hconv _ ((α2 H.hM v (H.hM v hv)).mp hv)

theorem β6 {G : SimpleGraph (Fin 24)} {M : Finset (Fin 24)} (H : Hyp G M) {v w : Fin 24}
    (hv : v ∈ M) (hw : w ∈ M) : G.Adj v w ↔ υ (v.val - 7) (w.val - 7) = true :=
  H.hb v w (H.hM v hv) (H.hM w hw)

theorem υ0 {G : SimpleGraph (Fin 24)} {M : Finset (Fin 24)} (H : Hyp G M) {v w : Fin 24}
    (hv : v ∈ M) (hw : w ∈ M) (h : v ≠ w) : v.val - 7 ≠ w.val - 7 := by
  intro e; apply h; have := H.hM v hv; have := H.hM w hw; exact Fin.ext (by omega)

/-- Increasing 6-tuples with smallest element `a0`, pruned at the first Paley triangle. -/
def Ψ (a0 : Nat) : Bool :=
  (List.range' (a0 + 1) (16 - a0)).all fun a1 =>
  (List.range' (a1 + 1) (16 - a1)).all fun a2 => ε0 [a0, a1] a2 ||
  (List.range' (a2 + 1) (16 - a2)).all fun a3 => ε0 [a0, a1, a2] a3 ||
  (List.range' (a3 + 1) (16 - a3)).all fun a4 => ε0 [a0, a1, a2, a3] a4 ||
  (List.range' (a4 + 1) (16 - a4)).all fun a5 => ε0 [a0, a1, a2, a3, a4] a5 ||
    ξ2 [a0, a1, a2, a3, a4, a5] (ο8 a0 a1 a2 a3 a4 a5)

def υ1 : Ψ 0 = true := by decide +kernel
def υ2 : Ψ 1 = true := by decide +kernel
def υ3 : Ψ 2 = true := by decide +kernel
def υ4 : Ψ 3 = true := by decide +kernel
def υ5 : Ψ 4 = true := by decide +kernel
def υ6 : Ψ 5 = true := by decide +kernel
def υ7 : Ψ 6 = true := by decide +kernel
def υ8 : Ψ 7 = true := by decide +kernel
def υ9 : Ψ 8 = true := by decide +kernel
def ψ0 : Ψ 9 = true := by decide +kernel
def ψ1 : Ψ 10 = true := by decide +kernel
def ψ2 : Ψ 11 = true := by decide +kernel
def ψ3 : Ψ 12 = true := by decide +kernel
def ψ4 : Ψ 13 = true := by decide +kernel
def ψ5 : Ψ 14 = true := by decide +kernel
def ψ6 : Ψ 15 = true := by decide +kernel
def ψ7 : Ψ 16 = true := by decide +kernel

theorem ρ7 (a0 : Nat) (h : a0 < 17) : Ψ a0 = true := by
  interval_cases a0
  exacts [υ1, υ2, υ3, υ4, υ5, υ6, υ7, υ8, υ9, ψ0, ψ1, ψ2, ψ3, ψ4, ψ5, ψ6, ψ7]

theorem ο2 (P : Nat → Prop)
    (hP : ∀ x y z, P x → P y → P z → υ x y = true → υ x z = true → υ y z = true → False)
    (a0 a1 a2 a3 a4 a5 : Nat) (h1 : a0 < a1) (h2 : a1 < a2) (h3 : a2 < a3)
    (h4 : a3 < a4) (h5 : a4 < a5) (h6 : a5 < 17)
    (p0 : P a0) (p1 : P a1) (p2 : P a2) (p3 : P a3) (p4 : P a4) (p5 : P a5) :
    ξ2 [a0, a1, a2, a3, a4, a5] (ο8 a0 a1 a2 a3 a4 a5) = true := by
  have tri : ∀ (l : List Nat) (x : Nat), (∀ y ∈ l, P y) → P x → ε0 l x = true → False := by
    intro l x hl hx ht
    obtain ⟨y, hy, z, hz, hyz, hyx, hzx⟩ := ξ0 ht
    exact hP y z x (hl y hy) (hl z hz) hx hyz hyx hzx
  have h := ρ7 a0 (by omega)
  simp only [Ψ, List.all_eq_true, List.mem_range'_1, Bool.or_eq_true] at h
  have g1 := h a1 ⟨by omega, by omega⟩
  rcases g1 a2 ⟨by omega, by omega⟩ with t | g2
  · exact (tri _ _ (by simp [p0, p1]) p2 t).elim
  rcases g2 a3 ⟨by omega, by omega⟩ with t | g3
  · exact (tri _ _ (by simp [p0, p1, p2]) p3 t).elim
  rcases g3 a4 ⟨by omega, by omega⟩ with t | g4
  · exact (tri _ _ (by simp [p0, p1, p2, p3]) p4 t).elim
  rcases g4 a5 ⟨by omega, by omega⟩ with t | g5
  · exact (tri _ _ (by simp [p0, p1, p2, p3, p4]) p5 t).elim
  exact g5

theorem ο3 {M : Finset (Fin 24)} (hM : ∀ v ∈ M, 7 ≤ v.val) (hc : M.card = 6) :
    ∃ a0 a1 a2 a3 a4 a5 : Nat, a0 < a1 ∧ a1 < a2 ∧ a2 < a3 ∧ a3 < a4 ∧ a4 < a5 ∧
      a5 < 17 ∧ ψ M = ο8 a0 a1 a2 a3 a4 a5 ∧
      (∀ x ∈ [a0, a1, a2, a3, a4, a5], (ψ M).testBit x = true) ∧
      (∀ i, (ψ M).testBit i = true → i ∈ [a0, a1, a2, a3, a4, a5]) := by
  set N := M.image (fun v : Fin 24 => v.val - 7) with hNdef
  have hN : N.card = 6 := by
    rw [hNdef, Finset.card_image_of_injOn, hc]
    intro v hv w hw hvw
    have := hM v hv; have := hM w hw
    exact Fin.ext (by simp only at hvw; omega)
  have hlt : ∀ i ∈ N, i < 17 := by
    intro i hi
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hi
    have := w.isLt; omega
  have hlen : (N.sort).length = 6 := by rw [Finset.length_sort, hN]
  have hpw := (Finset.sortedLT_sort N).pairwise
  have ht : (N.sort).toFinset = N := by rw [Finset.sort_toFinset]
  have hmask : ψ M = ((N.sort).map (fun i => 2 ^ i)).sum := by
    rw [← List.sum_toFinset _ hpw.nodup, ht]
    rfl
  have hmem : ∀ i ∈ N.sort, i < 17 := fun i hi => hlt i ((Finset.mem_sort _).mp hi)
  have hbit : ∀ i ∈ N.sort, (ψ M).testBit i = true :=
    fun i hi => (α7 M i).mpr ((Finset.mem_sort _).mp hi)
  have hconv : ∀ i, (ψ M).testBit i = true → i ∈ N.sort :=
    fun i h => (Finset.mem_sort _).mpr ((α7 M i).mp h)
  generalize N.sort = l at hlen hpw hmask hmem hbit hconv
  rcases l with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, l⟩⟩⟩⟩⟩⟩⟩ <;>
    simp only [List.length_cons, List.length_nil] at hlen <;> try omega
  refine ⟨a0, a1, a2, a3, a4, a5, ?_, ?_, ?_, ?_, ?_, hmem a5 (by simp), ?_, hbit, hconv⟩
  · exact List.rel_of_pairwise_cons hpw (by simp)
  · exact List.rel_of_pairwise_cons hpw.of_cons (by simp)
  · exact List.rel_of_pairwise_cons hpw.of_cons.of_cons (by simp)
  · exact List.rel_of_pairwise_cons hpw.of_cons.of_cons.of_cons (by simp)
  · exact List.rel_of_pairwise_cons hpw.of_cons.of_cons.of_cons.of_cons (by simp)
  · rw [hmask]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ο8]
    ring

/-- Some affine automorphism maps `M` to a representative. -/
theorem ο4 {G : SimpleGraph (Fin 24)} {M : Finset (Fin 24)} (H : Hyp G M)
    (hsplit : (∀ x ∈ M, ∃ y ∈ M, ∃ z ∈ M, y ≠ z ∧ G.Adj x y ∧ G.Adj x z)) (hsplit2 : (∃ a ∈ M, ∃ b ∈ M, ∃ c ∈ M, ∃ d ∈ M, ∃ e ∈ M, G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d e ∧ G.Adj e a)) :
    ∃ k, ∃ hk : k < 136, ∃ j, j < 3 ∧
      ∀ x, x < 17 → (ψ M).testBit (η4 k x) = (κ9.getD j 0).testBit x := by
  obtain ⟨a0, a1, a2, a3, a4, a5, h1, h2, h3, h4, h5, h6, hm, hbits, hconv⟩ := ο3 H.hM H.hc
  have hP : ∀ x y z, (ψ M).testBit x = true → (ψ M).testBit y = true →
      (ψ M).testBit z = true → υ x y = true → υ x z = true → υ y z = true → False := by
    intro x y z hx hy hz pxy pxz pyz
    have lx := θ6 x hx; have ly := θ6 y hy; have lz := θ6 z hz
    let X : Fin 24 := ⟨7 + x, by omega⟩
    let Y : Fin 24 := ⟨7 + y, by omega⟩
    let Z : Fin 24 := ⟨7 + z, by omega⟩
    have mX : X ∈ M := (α2 H.hM X (by simp [X])).mpr (by simpa [X] using hx)
    have mY : Y ∈ M := (α2 H.hM Y (by simp [Y])).mpr (by simpa [Y] using hy)
    have mZ : Z ∈ M := (α2 H.hM Z (by simp [Z])).mpr (by simpa [Z] using hz)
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
  have ho := ο2 (fun x => (ψ M).testBit x = true) hP a0 a1 a2 a3 a4 a5
    h1 h2 h3 h4 h5 h6 (hbits a0 (by simp)) (hbits a1 (by simp)) (hbits a2 (by simp))
    (hbits a3 (by simp)) (hbits a4 (by simp)) (hbits a5 (by simp))
  have hg1 : ξ1 [a0, a1, a2, a3, a4, a5] = true := by
    unfold ξ1
    apply List.all_eq_true.mpr
    intro x hxl
    obtain ⟨X, mX, eX⟩ := τ9 H hbits hxl
    obtain ⟨y, hy, z, hz, hyz, axy, axz⟩ := hsplit X mX
    have yl := γ7 H hconv hy
    have zl := γ7 H hconv hz
    have pxy : υ x (y.val - 7) = true := by have := (β6 H mX hy).mp axy; rwa [eX, Nat.add_sub_cancel_left] at this
    have pxz : υ x (z.val - 7) = true := by have := (β6 H mX hz).mp axz; rwa [eX, Nat.add_sub_cancel_left] at this
    have hne := υ0 H hy hz hyz
    unfold Γ4
    apply List.any_eq_true.mpr
    rcases lt_or_gt_of_ne hne with h | h
    · refine ⟨y.val - 7, yl, List.any_eq_true.mpr ⟨z.val - 7, zl, ?_⟩⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨h, pxy⟩, pxz⟩
    · refine ⟨z.val - 7, zl, List.any_eq_true.mpr ⟨y.val - 7, yl, ?_⟩⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨h, pxz⟩, pxy⟩
  have hg2 : τ8 [a0, a1, a2, a3, a4, a5] = true := by
    obtain ⟨A, mA, B, mB, C, mC, D, mD, E, mE, aAB, aBC, aCD, aDE, aEA⟩ := hsplit2
    simp only [τ8, List.any_eq_true, Bool.and_eq_true]
    exact ⟨_, γ7 H hconv mA, _, γ7 H hconv mB, (β6 H mA mB).mp aAB,
      _, γ7 H hconv mC, (β6 H mB mC).mp aBC, _, γ7 H hconv mD, (β6 H mC mD).mp aCD,
      _, γ7 H hconv mE, (β6 H mD mE).mp aDE, (β6 H mE mA).mp aEA⟩
  have hgrp : ρ6 [a0, a1, a2, a3, a4, a5] = true := by
    simp [ρ6, hg1, hg2]
  have hside : ν9 (ο8 a0 a1 a2 a3 a4 a5) = true := by
    unfold ξ2 at ho
    simp only [Bool.or_eq_true] at ho
    rcases ho with hs | hs
    · simp [hgrp] at hs
    · exact hs
  rw [← hm] at hside
  unfold ν9 at hside
  split at hside
  · rename_i e _
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, beq_iff_eq] at hside
    exact ⟨e.2.1, hside.1.1, e.2.2, hside.1.2, hside.2⟩
  · cases hside

/-- After the orbit step `M` is exactly the representative `r`. -/
theorem ο5 {G : SimpleGraph (Fin 24)} {M : Finset (Fin 24)} (H : Hyp G M)
    (hsplit : (∀ x ∈ M, ∃ y ∈ M, ∃ z ∈ M, y ≠ z ∧ G.Adj x y ∧ G.Adj x z)) (hsplit2 : (∃ a ∈ M, ∃ b ∈ M, ∃ c ∈ M, ∃ d ∈ M, ∃ e ∈ M, G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d e ∧ G.Adj e a)) :
    ∃ j, j < 3 ∧ ∃ G' M', Hyp G' M' ∧
      ∀ v : Fin 24, v ∈ M' ↔ 7 ≤ v.val ∧ (κ9.getD j 0).testBit (v.val - 7) = true := by
  obtain ⟨k, hk, j, hj, hfix⟩ := ο4 H hsplit hsplit2
  refine ⟨j, hj, _, _, θ5 H k hk, ?_⟩
  intro v
  rw [Finset.mem_map_equiv, Equiv.symm_symm]
  by_cases hv : 7 ≤ v.val
  · have h7 : 7 ≤ (η1 k hk v).val := by rw [Ξ, γ6 k _ hv]; omega
    rw [α2 H.hM _ h7, Ξ, γ6 k _ hv, Nat.add_sub_cancel_left,
      hfix (v.val - 7) (by omega)]
    simp [hv]
  · have hlo : η1 k hk v = v := Fin.ext (by rw [Ξ, θ4 k _ (by omega)])
    rw [hlo]
    constructor
    · intro h; exact absurd (H.hM _ h) hv
    · intro h; exact absurd h.1 hv


end P17Glue

namespace P17Glue

open Finset SimpleGraph OMA.R45

theorem ξ3 (m : Nat)
    (htm : ∀ v, v < 24 → (Tm m).testBit v = true → v < 4 ∨ (7 ≤ v ∧ m.testBit (v - 7) = true))
    (hrm : ∀ v, v < 24 → (Rm m).testBit v = true → 4 ≤ v ∧ ¬ (7 ≤ v ∧ m.testBit (v - 7) = true))
    {G : SimpleGraph (Fin 24)} {M : Finset (Fin 24)} (H : Hyp G M)
    (hrep : ∀ v : Fin 24, v ∈ M ↔ 7 ≤ v.val ∧ m.testBit (v.val - 7) = true)
    (hs : Δ G 1 2 ∧ Δ G 2 3 ∧ Δ G 4 5 ∧ Δ G 5 6)
    (d3 d4r d4k d5 : List Nat) (hd : δ9 m d3 d4r d4k d5 = true) {steps fuel fm : Nat}
    {chunks : List Nat}
    (cert : β3 12 12 4095 255 steps fuel (γ5 fm d3 d4r d4k d5) (γ2 d3 d4r d4k d5)
      chunks = true) : False := by
  have memT : ∀ v : Fin 24, (Tm m).testBit v.val = true → v.val < 4 ∨ v ∈ M := by
    intro v hv
    rcases htm v.val v.isLt hv with h | h
    · exact Or.inl h
    · exact Or.inr ((hrep v).mpr h)
  apply Γ5 m d3 d4r d4k d5 G H.hK H.hI H.h0 (ο6 H.hb) _ _ hs hd cert
  · intro S hS
    apply H.tri S
    intro v hv
    exact memT v (hS v hv)
  · intro S hS
    apply H.ind S
    intro v hv
    obtain ⟨h3, hn⟩ := hrm v.val v.isLt (hS v hv)
    exact ⟨h3, fun hm => hn ((hrep v).mp hm)⟩


-- params: depth 12 tokBits 12 tokMask 4095 perChunkM1 255 steps 1821 chainFuel 60 nfixed 1179
def Ω : Nat := 0x80000000000000000000000000000000800080008082b0000000000000000000000100000000000000010000000000000001000101036000000000000000000000000000000000000000000000000000000000000000c00000000000000000000000000000000000000000000000000000000000000180003fffffffffffffffffffffffffffffffffff
def θ : List Nat := [0x7,0xb,0xd,0x182,0x882,0x20102,0x2802,0x80802,0x22002,0xa0002,0x184,0x884,0x20104,0x2804,0x80804,0x22004,0xa0004,0x188,0x888,0x20108,0x2808,0x80808,0x22008,0xa0008]
def ε : List Nat := [0x4070,0x10430,0x100430,0x200430,0x400430,0x41030,0x401030,0x801030,0x104030,0x204030,0x240030,0x840030,0x900030,0x10450,0x100450,0x400450,0x41050,0x401050,0x801050,0x104050,0x204050,0x48050,0x408050,0x410050,0x810050,0x240050,0x840050,0x900050,0x9210,0x801210,0x204210,0x108210,0x208210,0x210210,0x810210,0x900210,0x108410,0x208410,0x408410,0x210410,0x410410,0x49010,0x409010,0x841010,0x248010,0x10460,0x100460,0x400460,0x401060,0x204060,0x48060,0x408060,0x410060,0x810060,0x840060,0x9220,0x801220,0x104220,0x204220,0x208220,0x810220,0x900220,0x108420,0x208420,0x408420,0x210420,0x410420,0x49020,0x409020,0x841020,0x248020,0x9240,0x801240,0x104240,0x204240,0x108240,0x208240,0x210240,0x810240,0x900240,0x108440,0x208440,0x408440,0x210440,0x410440,0x409040,0x841040,0x248040]
def η : List Nat := [0x33,0x53,0x63,0x35,0x55,0x65,0x39,0x59,0x69,0x71,0x292,0x8092,0x100092,0x200112,0x800112,0x612,0x2212,0x40212,0x400212,0x80412,0x1812,0x3012,0x101012,0xa012,0x202012,0x404012,0x50012,0xc0012,0x180012,0x600012,0x200122,0x622,0x2222,0x40222,0x3022,0x101022,0xa022,0x202022,0x404022,0x50022,0xc0022,0x280022,0xa42,0xc42,0x40442,0x800442,0x1842,0x8842,0x100842,0x404042,0x28042,0x60042,0x220042,0xc0042,0x140042,0xa00042,0x400282,0x18082,0x808082,0x500082,0xc00082,0x702,0x1502,0x800502,0x11102,0xa00102,0x40602,0x1c02,0x5402,0x44402,0x804402,0xc0402,0x880402,0x7002,0x15002,0x406002,0x602002,0x80c002,0x54002,0x444002,0xc04002,0x70002,0x1c0002,0x380002,0xa80002,0x700002,0xe00002,0x614,0x1414,0x80414,0x40224,0x50024,0xc0024,0x40444,0x140044,0x1504,0x800504,0x1c04,0x5404,0x44404,0xe004,0x406004,0x54004,0x444004,0x318,0x10118,0x618,0x20218,0x40218,0x400218,0x1418,0x80418,0x5018,0x101018,0x50018,0xc0018,0x280018,0x328,0x10128,0x800128,0xa28,0x2228,0x20228,0x40228,0x400228,0x1428,0x3028,0x5028,0x101028,0x201028,0xa028,0x202028,0x404028,0x88028,0x50028,0xc0028,0x280028,0xc48,0x40448,0x800448,0x8848,0x100848,0x5048,0x28048,0x808048,0x60048,0x220048,0x140048,0xa00048,0xc00088,0x1508,0x800508,0x11108,0x201108,0xa00108,0xe08,0x60208,0x1c08,0x5408,0x44408,0x804408,0xc0408,0x880408,0x101808,0x7008,0x15008,0x301008,0xe008,0x406008,0x80c008,0x54008,0x444008,0xc04008,0x888008,0x70008,0x1c0008,0x540008,0xa80008,0xe00008,0x2b0,0x330,0x630,0xa30,0x2230,0x20230,0x40230,0x400230,0x1430,0x11030,0x201030,0xa030,0xc030,0x18030,0x28030,0x88030,0x808030,0x280030,0xa00030,0x650,0x2250,0x20250,0x40250,0x400250,0x1450,0x800450,0x8850,0x3050,0x101050,0x201050,0xa050,0xc050,0x18050,0x28050,0x88050,0x808050,0x220050,0x280050,0xa00050,0xc00050,0x390,0x10190,0x800190,0xa90,0x400290,0x18090,0x808090,0x710,0x20310,0x11110,0x201110,0xa00110,0xe10,0x40610,0x2a10,0x22210,0x402210,0x60210,0x440210,0x5410,0x44410,0x804410,0x880410,0x101810,0x88810,0x203010,0x111010,0x301010,0xe010,0x1c010,0x80c010,0x54010,0xc04010,0x38010,0xa8010,0x888010,0x150010,0x2a0010,0x380010,0xa80010,0x700010,0xe00010,0x360,0x660,0xa60,0x20260,0x40260,0x400260,0x1460,0x800460,0x8860,0x101060,0x201060,0xa060,0x18060,0x808060,0x140060,0x600060,0xa00060,0xc00060,0x3a0,0xaa0,0x4002a0,0x8080a0,0x720,0x20320,0x1520,0x800520,0x11120,0x201120,0xa00120,0xe20,0x40620,0x2a20,0x22220,0x402220,0x60220,0x440220,0x1c20,0x5420,0x804420,0x880420,0x101820,0x88820,0x7020,0x203020,0x15020,0x111020,0x301020,0xe020,0x2a020,0x602020,0x1c020,0x80c020,0xc04020,0x38020,0xa8020,0x888020,0x150020,0xe0020,0x2a0020,0x1c0020,0xa80020,0x700020,0xe00020,0x4002c0,0x8080c0,0xc000c0,0x740,0x20340,0xa00140,0xe40,0x40640,0x2a40,0x402240,0x60240,0x440240,0x1c40,0x80c40,0x5440,0x44440,0x804440,0xc0440,0x880440,0x3840,0x101840,0xa840,0x88840,0x180840,0x203040,0x111040,0x301040,0xe040,0x2a040,0x222040,0x602040,0x1c040,0x80c040,0x54040,0x444040,0xc04040,0x38040,0xa8040,0x888040,0x150040,0x2a0040,0x1c0040,0x540040,0x380040,0xa80040,0x700040,0xe00040]
def κ : List Nat := [0xce,0x208e,0x2008e,0x8008e,0x90e,0x2080e,0x82086,0x82106,0x209a,0x2009a,0x91a,0x2081a,0x42001a,0x82001a,0x4aa,0x800aa,0x92a,0x10012a,0x2082a,0x80082a,0x20ca,0x200ca,0x94a,0x214a,0x4014a,0x8014a,0x1024a,0x1084a,0x2084a,0x12004a,0x248a,0x2048a,0x2108a,0x4208a,0x8208a,0x8408a,0x4090a,0x40090a,0x4210a,0x8210a,0x10210a,0x10810a,0x48010a,0x920a,0x80120a,0x10820a,0x20820a,0x10840a,0x20840a,0x40840a,0x21040a,0x12040a,0x2480a,0x21080a,0x81080a,0x42080a,0x82080a,0x24080a,0x84080a,0x4900a,0x9200a,0x84200a,0x90200a,0x24800a,0x800832,0x20d2,0x952,0x10852,0x20852,0x12052,0x82092,0x24092,0x4912,0x40912,0x400912,0x82112,0x48112,0x108112,0x24812,0x810812,0x420812,0x820812,0x842012,0x902012,0x20e2,0x200e2,0x800e2,0x962,0x2162,0x4162,0x24a2,0x204a2,0x210a2,0x420a2,0x820a2,0x4922,0x40922,0x400922,0x82122,0x102122,0x120422,0x24822,0x420822,0x820822,0x240822,0x842022,0x902022,0x124022,0x204c2,0x210c2,0x810c2,0x820c2,0x240c2,0x4942,0x40942,0x400942,0x42142,0x82142,0x102142,0x84142,0x480142,0x81242,0x84242,0x90242,0x120442,0x24842,0x420842,0x820842,0x481042,0x92042,0x842042,0x920042,0x209c,0x2009c,0x91c,0x2081c,0x20cc,0x94c,0x248c,0x2048c,0x2108c,0x4208c,0x8208c,0x4090c,0x10210c,0x9020c,0x40840c,0x41040c,0x82080c,0x82094,0x24094,0x4914,0x40914,0x400914,0x82114,0x820814,0x204a4,0x210a4,0x820a4,0x240a4,0x4924,0x400924,0x82124,0x810c4,0x820c4,0x42144,0x82144,0x81244,0x20b8,0x400b8,0x800b8,0x800838,0x802038,0x20d8,0x40d8,0x800d8,0x20858,0x2498,0x20498,0x200498,0x21098,0x81098,0x42098,0x82098,0x24098,0x84098,0x204098,0x240098,0x4918,0x40918,0x400918,0x42118,0x82118,0x102118,0x108118,0x480118,0x12418,0x420418,0x24818,0x204818,0x210818,0x810818,0x420818,0x820818,0x240818,0x840818,0x821018,0x812018,0x842018,0x902018,0x124018,0x920018,0x20e8,0x40e8,0x200e8,0x400e8,0x800e8,0x24a8,0x204a8,0x2004a8,0x210a8,0x810a8,0x420a8,0x820a8,0x240a8,0x840a8,0x2040a8,0x2400a8,0x4928,0x40928,0x400928,0x42128,0x82128,0x102128,0x84128,0x104128,0x480128,0x12428,0x102428,0x24828,0x420828,0x820828,0x840828,0x842028,0x490028,0x920028,0x24c8,0x204c8,0x210c8,0x410c8,0x810c8,0x420c8,0x820c8,0x240c8,0x840c8,0x40948,0x42148,0x82148,0x102148,0x84148,0x480148,0x84248,0x90248,0x420848,0x820848,0x840848,0x821048,0x481048,0x812048,0x490048,0x4f0,0x24b0,0x204b0,0x2004b0,0x210b0,0x810b0,0x820b0,0x240b0,0x840b0,0x4930,0x40930,0x400930,0x42130,0x102130,0x84130,0x104130,0x480130,0x24830,0x420830,0x820830,0x24d0,0x204d0,0x210d0,0x410d0,0x420d0,0x820d0,0x240d0,0x840d0,0x4950,0x40950,0x400950,0x42150,0x82150,0x102150,0x84150,0x104150,0x480150,0x24850,0x420850,0x820850,0x24e0,0x204e0,0x210e0,0x810e0,0x420e0,0x820e0,0x240e0,0x840e0,0x4960,0x40960,0x400960,0x42160,0x102160,0x84160,0x104160,0x480160,0x810860]
def Φ : List Nat := [
0xe100005107b0860e00e000002707b0820df0df00002705e0650de0de00001f05e0640dd0dd00001f0510570dc0dc00001805e0630db0db00000d07b07e0da0da00000d01f0220d90d90000860d80d80000840d70d70000670d60d60000820d50d50000730d40d40000720d30d30000400d20d20000630d10d10000560d00d000007e0cf0cf00006f0ce0ce00003d0cd0cd00006d0cc0cc0000520cb0cb0000280ca0ca0000860c90c90000840c80c80000670c70c70000630c60c60000560c50c500007e0c40c400006f0c30c300003d0c20c200006d0c10c100005f0c00c00000520bf0bf0000280be0be00004d0bc0bc0000340bb0bb0000470ba0ba0000140b90b900002f0b80b80000070b70b70000010b60b600004d0b50b50000340b40b40000470b30b30000140b20b200002f0b10b10000070b00b00000010af0af00004d0ae0ae0000340ad0ad0000470ac0ac0000140ab0ab00002f0aa0aa0000070a90a90000010a80a800008a08b0a70a700008908b0a60a600008908a0a50a5,
0x10f00002005f06410e10e00002005205710d10d00005107b08610c10c00002707b08210b10b00002705e06510a10a00001f05e06410910900001f05105710810800001805e06310710700001805105610610600000d07b07e10510500000d01f02210410400004006406710310300003d07e08410210200002206f07210110100002203d04010010000002806d0730ff0ff00002805f0650fe0fe00002006d0720fd0fd00002005f0640fc0fc0000200520570fb0fb00005107b0860fa0fa00002707b0820f90f900001f05e0640f80f800001805e0630f70f70000180510560f60f600000d07b07e0f50f500000d01f0220f40f40000840f30f30000820f20f20000730f10f10000720f00f00000400ef0ef0000630ee0ee00006f0ed0ed00006d0ec0ec0000520eb0eb0000280ea0ea0000400640670e90e900003d07e0840e80e800002206f0720e70e700002203d0400e60e600002806d0730e50e500002805f0650e40e400002006d0720e30e300002005f0640e20e20000200520570e1,
0x14700007114614600005314514500002114414400000f14314300007c14214200003b14114100000a14014000000913f13f00006813e13e00004e13d13d00004113c13c00007113b13b00006213a13a00002313913900005413813800001513713700003a13613600001213513500000613413400005d13313300007813213200005b13113100004e13013000004112f12f00007112e12e00006212d12d00002312c12c00005412b12b00001512a12a00000f12912900004612812800006c12712700003a12612600001212512500000612412400007a12312300005d12212200004f12112100001d12012000000211f11f00008c08d08e11e08e00008b08d08e11d11d00008b08c08e11c11c00008b08c08d11b11b00008a08d08e11a11a00008a08c08e11911900008a08c08d11811800008908d08e11711700008908c08e11611600008908c08d11511500004006406711411400003d07e08411311300002206f07211211200002806d07311111100002805f06511011000002006d07210f,
0xf17617600000507a07c17517500000500c00e17417400005a17317300003b17217200004e17117100004117017000003a16f16f00004616e16e00000e16d16d00000616c16c00007808708816b16b00006907707816a16a00006808508716916900005b06806916816800004e05a05b16716700003704104216616600007108008816516500003f07107516416400002c03f04116316300002408008116216200006207007816116100001c07007116016000001b02a02c15f15f00001501b01c15e15e00004607c08515d15d00003b04604e15c15c00001907c08015b15b00001903b03f15a15a00000e01901b15915900000a00e00f15815800000603a03b15715700005d07a08715615600000c02602a15515500000507a07c15415400000500c00e15315300000300500615215200006a07908815115100004f06a07715004f00001d07908114f14f00001d02502d14e14e00000206a06c14d14d00008714c14c00005a14b14b00004e14a14a000066149149000042148148000036147,
0x1b000005d07a0871af1af00000c05d0611ae1ae00000c02602a1ad1ad00000507a07c1ac1ac00000500c00e1ab1ab00006a0790881aa1aa0000871a91a900005a1a81a80000661a71a70000421a61a60000811a51a50000361a41a400001b1a31a30000531a21a20000211a11a100007c1a01a000003b19f19f00000a19e19e00006819d19d00004e19c19c00004119b19b00004b19a19a00007119919900006219819800002319719700006119619600005419519500001b19419400001519319300000e19219200006c19119100003a19019000003018f18f00001218e18e00000918d18d00007a18c18c00002618b18b00000318a18a00006818918900004e18818800004118718700005418618600001b18518500004618418400000e18318300006c18218200003a18118100003018018000000617f17f00002617e17e00000317d17d00003f07107517c17c00002c03f04117b17b00001c07007117a17a00001c02302417917900001903b03f17817800000e01901b17717700000a00e,
0x1e40000151e31e30000211e21e200007c1e11e100000e1e01e000006c1df1df00003a1de1de0000301dd1dd0000121dc1dc0000061db1db0000871da1da0000681d91d90000811d81d800004b1d71d70000361d61d600002d1d51d50000241d41d40000231d31d30000611d21d200002a1d11d100000e1d01d000006c1cf1cf00003a1ce1ce0000301cd1cd0000121cc1cc0000091cb1cb0000061ca1ca0000031c91c90000021c81c80000780870881c71c70000680850871c61c600005a0750771c51c500004e05a05b1c41c40000370410421c31c300004b0810851c21c20000710800881c11c100003f0710751c01c000002c03f0411bf1bf0000240800811be1be00001c0700711bd1bd00001c0230241bc1bc0000540610691bb1bb00001b02a02c1ba1ba00001501b01c1b91b900000f0530541b81b800004607c0851b71b700003b04604e1b61b600001907c0801b51b500001903b03f1b41b400000e01901b1b31b300000a00e00f1b21b200003003a0421b11b100000600900a1b0,
0x3604b04d21221200002d03603721121100007108008821021000002c03f04120f20f00002408008120e20e00002402c02d20d20d00001c02302420c20c00005406106920b20b00002a05405820a20a00001506106220920900002104704b20820800000f05305420720700004607c08520620600001907c08020520500001903b03f20420400000e01901b20320300003a06c07520220200003003a04220120100001206c0702002000000120300341ff1ff0000090120141fe1fe00000603a03b1fd1fd00000600900a1fc1fc00005d07a0871fb1fb00000c05d0611fa1fa00000c02602a1f91f900000302f0301f81f80000030050061f71f700001d0790811f61f600001d02502d1f51f500000206a06c1f41f40000020070091f31f300000107907a1f21f20000010250261f11f10000010020031f01f00000881ef1ef0000871ee1ee0000681ed1ed0000661ec1ec0000811eb1eb00004b1ea1ea0000361e91e900002d1e81e80000241e71e70000231e61e60000611e51e50000541e4,
0x4b24324300000f05305424224200004607c08524124100001907c08024024000000e01901b23f23f00000a00e00f23e23e00003a06c07523d23d00003003a04223c23c00001206c07023b23b00001203003423a23a00000901201423923900000603a03b23823800000600900a23723700005d07a08723623600000c05d06123523500000c02602a23402600000507a07c23323300000500c00e23223200000302f03023123100000300500623023000001d07908122f22f00000206a06c22e22e00000200700922d22d00000100200322c22c00008822b22b00008722a22a00007822922900005a22822800008122722700002d22622600002322522500006122422400005422322300002122222200007c22122100000e22022000006c21f21f00003a21e21e00003021d21d00000921c21c00000621b21b00000321a21a00007808708821921900006907707821821800006808508721721700005b06806921621600004d06606821521500004105805a21421400004b081085213213000,
0x26e00000f05305426d00f00000f01401526c26c00004607c08526b04600003b04604e26a03b00001907c08026901900001903b03f26826800000e01901b26700e00000a04604726600a00000a00e00f26526500003a06c07526426400003003a04226326300001206c07026226200000901201426126100000603a03b26026000000600900a25f25f00005d07a08725e25e00000302f03025d02f00000300500625c25c00006a07908825b25b00001d07908125a01d00000206a06c25900200007808708825825800006907707825725700006808508725625600004e05a05b25525500004d06606825425400004204d04e25325300004105805a25225200004b08108525125100003604b04d25025000002d03603724f24f00007108008824e24e00002408008124d24d00002402c02d24c24c00006207007824b24b00002303403624a24a00001c02302424924900005406106924824800002a05405824724700001b02a02c24624600001506106224524500001501b01c244244000021047,
0x2990000a60082982980000a60432972970000a60042962960000a60832952950000a60742942940000a60322932930000a60082922920000a602e2912910000a60102902900000a501104404928f28f0000a501004304928e28e0000a50a60a703228d28d0000a50a60a700828c28c0000a50a60a704328b28b0000a50a60a702e28a28a0000a50a60a70102892890000a50a60a728828800007808708828708700006907707828607700006808508728508500005b06806928428400005a07507728307500004e05a05b28204e00004d06606828106600004105805a28028000004b08108527f04b00003604b04d27e03600002d03603727d03700007108008827c08000003f07107527b27b00002c03f04127a02c00002408008127927900002402c02d27827800006207007827707000003406206627627600002303403627527500001c02302427401c00005406106927305400002a05405827202a00001506106227101500004705305b27004700002104704b26f26f00001402102326e,
0x672c12c10000a603207d0832c02c00000a603206e0742bf2bf0000a602907d0822be2be0000a60290600652bd2bd0000a601a0320352bc2bc0000a60310520592bb2bb0000a602805f0652ba2ba0000a602006d0722b92b90000a602005f0642b82b80000a60200520572b72b70000a601f05e0642b601f0000a601f0510572b52b50000a600d07b07e2b42b40000a600d01f0222b32b30000a604406b0762b22b20000a601e0500572b12b10000a60110500552b02b00000a60110440492af2af0000a601103903e2ae2ae0000a600806b06e2ad2ad0000a600803903c2ac2ac0000a601604304a2ab2ab0000a60100430492aa2aa0000a601003803e2a92a90000a600b02e0332a82a80000a600402e0312a72a70000a60040100132a62a60000a60592a52a50000a60322a42a40000a60292a32a30000a60272a22a20000a60442a12a10000a60392a02a00000a601129f29f0000a600829e29e0000a602e29d29d0000a601029c29c0000a607d29b29b0000a603229a29a0000a6050299,
0x3206e0742ee2ee00001a0320352ed2ed0000310520592ec2ec0000110500552eb2eb0000110440492ea2ea00000806b06e2e92e900000803903c2e82e800000801701a2e72e70000100430492e62e600001003803e2e52e500000b02e0332e42e400000402e0312e32e30000040100132e22e20000172e12e10000112e02e00000082df2df0000432de2de00002e2dd2dd0000102dc2dc00005507f0862db2db00003e07f0842da2da00003207d0832d92d900003206e0742d82d800002907d0822d72d700001a0320352d62d600001e0500572d52d500001e0390402d40400000110440492d32d300000806b06e2d22d200000803903c2d12d100000801701a2d02d000001602e0352cf2cf0000100430492ce2ce00002b2cd2cd0000322cc2cc0000292cb2cb0000082ca2ca0000102c92c900007d2c82c80000a60400640672c72c70000a605507f0862c62c60000a603e07f0842c52c50000a602b04904c2c42c40000a602203d0402c32c30000a603c07d0842c22c20000a603c060,
0x4c3193190000a70110500553183180000a700803903c3173170000a70100430493163160000a701003803e3153150000a700b02e0333143140000a700402e0313133130000a70040100133123120000a70083113110000a70103103100000a703230f30f0000a700830e30e0000a702e30d30d0000a701030c30c00005908308630b30b00003e07f08430a30a00002b04904c30930900004806f07630830800003207d08330730700003206e07430630600001a03203530530500003105205930430400002704504c30330300001804504a30230200000d04504830130100004406b07630030000001704404a2ff2ff0000110500552fe2fe0000110440492fd2fd00001103903e2fc2fc00000806b06e2fb2fb00000803903c2fa2fa00000801701a2f92f900001602e0352f82f80000100430492f72f700000b0430482f62f600000b02e0332f52f500000402e0312f42f40000350560592f32f300005507f0862f22f200003e07f0842f12f100003c0600672f02f000003207d0832ef2ef,
0x6e34634600000803903c34534500000801701a34434400003805c06734334300001605c06334234200001604304a34134100001602e03534034000001004304933f33f00001003803e33e33e00000b04304833d33d00000b02e03333c33c00000405c05f33b33b00000402e03133a33a00000401001333933900003233833800004333733700001633633600001033533500007f33433400007d33333300004333233200003833133100001033033000000d04504832f00d00001104404932e32e00001103903e32d32d00001004304932c32c00000b04304832b32b00001104404932a32a00000806b06e32932900000801701a32832800001602e03532732700001004304932632600000b02e03332532500000402e03132432400003207d08332332300001104404932232200000806b06e32132100000803903c32032000000801701a31f31f00001602e03531e31e00001004304931d31d0000a703207d08331c31c0000a702806d07331b31b0000a702006d07231a0720000a7027045,
0x1704404a37237200001105005537137100001104404937037000001103903e36f36f00000806b06e36e36e00000803903c36d36d00000801701a36c36c00003805c06736b06700001605c06336a06300001604304a36936900001602e03536836800001004304936736700001003803e36636600000b04304836536500000b02e03336436400000405c05f36336300000402e03136236200000401001336136100004336036000003835f35f00002e35e35e00001635d35d00001035c35c00005908308635b35b00003505605935a35a00005507f08635935900003e07f08435835800002b07f08235735700003307e08335635600003c07d08435535500003c06006735435400003207d08335335300003206e07435235200002907d08235135100002906006535006500001a06006334f34f00001a03203534e34e00003106d07434d06d00001302802b34c34c00004406b07634b34b00001e05005734a05700001105005534934900001104404934834800001103903e34734700000806b,
0x1602e03539d39d00001004304939c39c00000b04304839b39b00000b02e03339a39a00000405c05f39905f00000402e03139839800000401001339739700000439639600004c07307639504c00002b07f08239407f00004806f07639306f00003307e08339207e00003c07d08439108400003207d08339039000003206e07438f38f00002704504c38e02700001804504a38d38d00004406b07638c38c00001704404a38b38b00001105005538a38a00001104404938938900001103903e38838800000803903c38738700001604304a38638600001602e03538538500001004304938438400001003803e38338300000b04304838238200000b03803d38138100000b02e03338038000000402e03137f37f00000401001337e37e00005908308637d37d00004c07307637c37c00003e07f08437b37b00003c07d08437a37a00003207d08337937900003206e07437837800001a03203537737700001305205537605200001302802b37537500004406b076374374000017050056373373000,
0x6e3c806e00000803903c3c703c00000801701a3c63c600001604304a3c501600001602e0353c402e0000100430493c33c300001003803e3c23c200000b0430483c13c100000b02e0333c003300000402e0313bf0040000040100133be3be00003207d0833bd3bd00003206e0743bc3bc00001a0320353bb3bb00004406b0763ba3ba0000170500563b93b900001704404a3b83b80000110500553b73b70000110440493b63b600001103903e3b53b500000806b06e3b43b400000803903c3b33b300000801701a3b23b200001604304a3b13b100001602e0353b03b00000100430493af3af00001003803e3ae3ae00000b03803d3ad3ad00000b02e0333ac3ac00000402e0313ab3ab0000040100133aa3aa00003207d0833a93a900003206e0743a83a800001a0320353a73a700004406b0763a63a60000170500563a53a500001704404a3a43a40000110500553a33a300001103903e3a23a200000806b06e3a13a100000803903c3a03a000000801701a39f39f00001604304a39e39e000,
0xe02170d32083b42170000f80fc1032380fc0000ef2400f71140fc1032380ef00022725101611400024e0f723d1032272510160ef0001fa1f70ce0e80e505420f0d02170003ba1fa0da0e81f01f70930e509c20f3b11da0001ef0191da1ef0000ef1fb2172191da0ee25e0851ee3ba1da0001070ee10e0ee0002362562581da1da00010e11426010e0000e21f620e21309309c0dd25e0853b11eb10f1120541062600f024e2580c60f708e1d823d0ef0ef0002403cb0c608e1d80f00f000022a2362563cb3cb00001927910f0190000dd01927910e0dd0001070d11eb10e1142600dd00008008710726411422b0ee2362561ef1da2041eb0e21ef0000dd0e20e91fd0e20000d10d620420e0e22040001da1fb2173a61da0001ef2102190d11ef00024024d0fd2400000ee24024d0fc0ee0000ee0f72270fc1032380ee00022b24e2580ee22b00002907d0823ce3ce00004406b0763cd0760000170500563cc01700001704404a3cb3cb0000110500553ca3ca00001103903e3c903e00000806b,
0xc509301622108e1103ab0371d00000e20db21724d1f71fc1fd1d03a01d00000ef0e20db01d25e0853cb0f70fc22f25109c0161da10f1122210542650fe1060a02070e81fd0e40c01d520700024e0c608e1c90d03b220720700020d2030e424e00024e2402400003cb1140fc1da0001070ee10e23625625801d04b2402171141da10101d0000db0de20d0db00024d1f71fc2030d11db1da1d023e39f1da00022f1141140000fd0ec2271da0000e41f91f509309d09e1140970fd24d0000da0e81fd0e420f1f50d10931e81140161100fd2212170002171070ee10e23625625801d04b2400ef01622f0930fd10123e2452480f622a0da0e82021c81f01f33a10ef0002270fd10122124524811022a0e80da1fd2020e30cc0ef0000cc0e51e80cc0001fa20920b1d23a322a00025e08521721700021722a2362562580762170000fc22f24d25109c0f70160ef10f1122652210540fe10624f0a00262172180e01f42020940e81fa21700021708e1e50da0e70e81db20139a0e51f52170001da216,
0x34811c10b0000b20b332c31d11931d0001eb0e21ee1ee00010510c10b02a10c0000e80e61eb0e600017c17a32d32011932d00008f28a0920b10d90000a80a92fb2d211610e0003583550b93580003473450b934700010910e1090000e20dc0dc0000dc0d920b0dc0000ad0ae28f28f00010710a02c10a0000b609137c0910000b40b532a32e11a32a0000b00b23153103121723100003180b131c3131753180003173111731723183130b43180000af0b008f0a80a928c37c0000b80bb0bc37038911d3890000b70b90ba3841ad00035335b3561b83560001aa04c11c11d33337437c0b70b81ad33c3330000631aa04c11d06d3740b806d00038c06f04c1ad04c00011c1a006d06d0000ba0bc35238f11c1aa0001aa1c11c706311d3853860bc06300010f1110cc0cc00025f0800800000262352320fe23500009d09e0a023721b3c60800001ef2401d01d000008001901900020725b08722b1070ee10e23625604b1140fd10124524823e0f62381d022a0da0e81fd2012020e30e520f2141f5,
0x10c0e10191071061d00850540c81042061ee3ba25c00010f11127825e00025e02f02f00022f25c02f21a02f00022f09c09c0001f30f524022f0f60f70f424822f00009c09d09f23023121a00421a00010c01925e10725e00010c0e101910708514c30022e0000dc22e0dc0000db22e09309c0e022e0001ef0e00e00000e00df0da20a0e00001fb09409d0950f509e1ef10c1ef00009108f28a0b40b531622d0000e30e51f51f50000dc1f51f60df22e00009322e22c22d1f31f30001f30961f30000961f10df1f20960001c81f01f31f43a11f30000f50f90fa2470f50000910bb0bc38428400010c0190871070e10000e100200200000210c01908710700200010f11130627815104f30530716016404b2b02ae38c1c50e10000e20e10e32180e30000912622640023883842fa38a2840b610911304b00200010d38a04b1c53071512b216715c30438a00005402a1100b60001050e01f70e11fa1e81111100870b70000e40e51fa2020e81fa0000b70910910001eb1fb0e21050000b90ba1ad,
0x9c09138438337e1b621a0000dc02f09c22f23b23d3a03a22371ff20025c0a021a3a426221f3be3a400025e10f1113a40373a40000e80c82092580c721a0002062053a43a400021a1021002402513a43a40002420fb2433a424c0fe21a1f31f607e21a00009c07e3b007e0000dc22f09c0911dc3be2223312e533237f3851b41b51b339007e0b90ba1b00b638309f2b42cf14a07e00002f0a910e15114d04f2b40f615e0f42f91162b400002f0b80bb0bc37011d09f2e50a910e04f29c29f2eb1172e500002f0ad0f400211629c0000f62eb1170f60002cf2af2e50ae2e500002f09c0ab0ad0f41162fb3072f81652cf00009c0a80aa2e50ab09f1163072f415409f00009c09122f29c2aa1161170ac2cf2d82e51642e50002cf1602d809f00009c09129c2a92aa14a14a0000ab2d02d21600f400009c09102f29c2fe04f10e0f600002f3893313323310000e20e722a1f300009c0911ad37f3903851b533100022f09111c11d3403323311aa1c033200002f04b3ba1eb0e60e222a21a00002f,
0x2882880000dc2022020000dc2012010000dc2002000000dc1ff1ff0000dc1fe1fe0000dc1fd1fd0000dc1fc1fc0000dc1f81f80000dc1f71f70000dc1f41f40000dc1df1df0000dc1de1de0000dc1dd1dd0000dc1dc1dc0000dc1db1db0000dc1cf1cf0000dc1ce1ce0000dc1cd1cd0000dc1cc1cc0000dc1cb1cb0000dc1ca1ca0000dc1c91c90000dc1821820000dc1811810000dc1801800000dc17f17f0000dc17d17d0000dc16c16c0000dc1271270000dc1261260000dc1251250000dc1241240000dc11f11f0000dc02f1ff2090e232a10c0e10191071060850540762ea10426e2751e63bc38900002f22f09c0a032a10f1110ec22632a00009c22f02f2622643be21c3b32ea1ea10910d07732a00002f38932a2ea2ea00009122f09c1b00a80a92ea32c28d0b90ba1ad36711d2ea00009c22f0b00b20b332c32611a32c00009108f28a1b00aa1b000002f0b132a32a00002f0910902ea32a28a1b000002f0ad0ae2fd2ea1172ea00009108f0d90920aa0900d90001841b735307e000,
0x9133933900009109c33733700009109c33633600009109c33533500009122f33033000002f32e32e00009c32b32b00022f32732700022f32532500022f32432400009131631600009131531500009131431400009131331300009131231200002f31131100009130d30d00009130c30c00002f30030000002f2ff2ff00002f2fe2fe00002f2fd2fd00002f2fc2fc00002f2fb2fb00002f2fa2fa00002f2f92f900009c2f82f800009c2f72f700009c2f62f600009c2f52f500009c2f42f400022f2e62e600022f2e42e400022f2e32e300022f2e22e200002f2e12e100002f2e02e000002f2df2df00022f09c2de2de00022f09c2dd2dd00022f09c2dc2dc00002f2ca2ca00009c2c92c90000912ab2ab0000912aa2aa0000912a92a90000912a82a80000912a72a70000912a62a600002f2a12a100002f2a02a000002f29f29f00002f29e29e00009109c29d29d00009122f29729700009122f29629600009129129100009129029000009128b28b00009128a28a00009128928900009109c,
0x3b400002f3b33b300002f3b23b200009c3b13b100009c3b03b000009c3af3af00009c3ae3ae00009c3ad3ad00009c3ac3ac00009c3ab3ab00009c3aa3aa00022f39e39e00022f39d39d00022f39c39c00022f39b39b00022f39a39a00022f05f05f00022f39839800022f39739700022f09c39639600002f38c38c00002f38b38b00002f38738700009109c38638600009109c38538500009c09138438400009109c38338300009109c38238200009109c38138100009109c38038000009109c37f37f00009109c37e37e00009122f06706700009122f36936900009122f36836800009122f36736700009122f36636600009122f36536500009122f36436400022f09136336300009122f36236200022f09136136100009122f09c36036000009122f09c35f35f00009122f09c35e35e00009122f09c35d35d00009122f09c35c35c00009134334300009134234200009134134100009134034000009133f33f00009133e33e00009133d33d00009133c33c00009133b33b00009133a33a000,
0x11c11d3533621a00dc0003853801b92840000b90ba36711d18d3853800271ba22e00002f22e02f00009c28409c00002f0020020000dc1fa1fa00009c10b10b00009c31d31d00002f32d32d00002f10e10e00009109c31009100009102f31831800009c1ad1ad00002f33333300002f09c22f06d22f00002f04c04c00009c22f06306300009c22f08008000009c22f02f0a40a400009c22f02f0a30a300009c22f02f0a20a200009c22f02f0a10a100009c22f02f0a00a000009c22f02f09e09e00022f0dc09b09b00022f0dc09a09a00022f0dc09909900022f0dc09809800022f0dc09709700022f09409400009109209200002f07607600002f01701700002f3ca3ca00002f03e03e00002f06e06e00002f03c03c00002f3c63c600022f09c01601600022f09c02e02e00009c22f3c33c300022f09c3c23c200022f09c3c13c100022f09c03303300022f09c00400400022f09c3be3be00002f3ba3ba00002f3b93b900002f3b83b800002f3b73b700002f3b63b600002f3b53b500002f3b4,
0x3623bc0000a032a3892610a121c2393be32a00008e1df0ec32a0003b33b226425e3890000190dd3b10850dd00000402e0a001910c20300011b11c35c35e27627500027527610927600033f36711b3a30003a32380ff0fd24c25239c39c0002052030e82050003a639f0c523924321839c0e221239c0003a03a22393a300023823c0ff0fd39d24c3a60003a12392370ff0fd24f2433a62060e82033893a22523a320a20b0e221232a10c0e10191071060850540762ea10426e2752263bc11106d2b422e0dc38f3853802841c01c11b31ba3551863150d90a910e1512c22c02be1662be00037c3180b20b331231517617232b3150000b80bb0bc37011d38638238c1b31ba1c01c135702718618d1b02ae0a82b42aa2a62a915c2b40000ab3261162f52a31552b40002d62d81603260002ae0ab0f429e1162ae0002b02af2ae1672ae0000aa0ad0ae2af1b00003100b80bb0bc37011d38638238c1ba1c002738718d06d00022e0dc38538038f1ba1c01c13870d90a910e1512c22c02be166310000,
0x16b0002392432223c32220000aa0ad0ae1472fd1470001322bf0aa0ad0ae1492fd2db00016a16b1321612db1320002b83021571521242d11570002c715a14115c3023020001c61a93821450002c701f1902c70000a92b70d93471c41a83823360001d72121d50763b02222ea1390b90bb37711b11d19718e3363531b91bd1b53821c61270a92b70d91c43471390002930aa0ad0ae2fd1171471481492e92d101f1271270000a90ab0ac2f71451441402b72b70002930aa0ad0ae2ad2922fd12713214701f2ad0002bf2931152ed2ef1652930000653431bf3720003773781bd3770003bc11b1840b80bc09c1a41a73723741b01a61c11821393631371562ed2ee2ef1651390000a90ab0ac2aa13700015629b2af00029b2980a829b0001152d62d915b1622b816913a1562af1560001b319e3651390a80a92ac29813c1151171372cd13900013929729b0ac1390001151171372c913900029829b2e315429b0001371351392b31370003683621841b51b338237919e18400033533e11d1a619f,
0x1ec35a16b15204000033f1d70e220b21535a3491520d90a816a04014e14f2ef2d711504000035819b3513570b935100019f1a035813900009c13211c1a10003683621b537937d1ad1a237d0003b13b220626e0e83ae2801111390e220b2153b02221a11401821843683621b41b53581400000b80bb0bc09c1a41a71321b01a62aa0a829936e2982ac1821151362d62d91641622d501f16802f1820001a219e0523631562ee29904f29900037336c1a237300015919e2aa36c2aa0003613632451562e42962ed1591590001b51b317f19e29b1152d62d91622aa15e2c32b31362aa0002c92aa2a911713d0762aa0000a91400bb0bc1371400001843683620d91b434714000011b1323401521a10a90ab0ac0d92f73471401b42a61b91bc3361a10001bd1c033e1520000b809c3471a613200034016b0b91ad1a13bc1a219e0ed3493591d10d91af0a816a04014e14f2ef2d71151a10001571322b92e91150402d615a0400000ad0ae1472fd15714916a0003532db2931b51be1471571c61a904c,
0x1b137d0b80bb09c1a737311c3471b43613632451b100011b35119c0b80bb0bc09c1a434733f1a01b11c31d716f0e220b1ec3491c51751700b20b33161b10000b117430c31e0b217a17932307217517500011811932417416e32b1740001ae1a01a91a534319b19019c30f0b91a233f1d70e220b1ec34916f0920b131330d17411916e32b19c0000af1700b016f00032911832017117016f31917000032832932d32900016d17816c11916e00d16c00032031f17817800016d17731f16d00006520b1ec3401522fc08f0d92ad0ac13728b1b90b30b530f31331416d30f0000a80a92db2932bd0ad1662fc2d11162fc00033e3473430b90d920b1ec0a80a93401522db2932c10ad0ae1472fd2b811615a2d03430001ad04038133e3471b91ae34034f1ec1ae0001a137d11b35116b16b0001391ad04034716b1af16b00019b19019c0270400003473430d920b1ec0a934016b15216b0001391a91a504013900004033e3473430b90d920b1ec0a934016b15204000019b19c1a82b70400b906520b,
0x1152ef2ee2ed16535b0002fd3002ff1602ff0002d62d92d115a1641622b92b90000ad0ae2c42fd1661162d12c40002db2932bd0aa0ad0ae1662fd2d111603e0000ba19a1a23532b720b1a92db2932bd0aa0ad0ae1662fd2d11161a20001ad04c3531c419a1a21c62b720b2db2932bd0aa0ad0ae1662fd2d11162ad00003e2452ad11b11c35f37335f00017b0b90bb37718e1971933403531521b51453433721bf20b30f2fc1c40d92b72ad2ad0001e91ec0e21ec00033e1c33490d935a38433f1d70e21ec3401521b41bf3571a50920af0b016c32911832031f17c17b31b17b0000921750920000ba1c41a220b1ec35935a1c61521bf2fc35a0000e21e93403533721c61a20001a20ba1c43443491bf2183573721c634900038413733f1b01d70e220b1ec3491a21c52931a20000b80bc09c1a41c333f3571d71a00e220b1ec3491a21c537c17531632930e1181c30000b20b331631600037d0b809c1a73733631b43730002521b11b100014008e0e61ee02e0ec0ed0762760371d124306e16b,
0x1161152ff2e90ae1512ef1840002d22d02d11642d20000b90ba33f1b100011b11c37d09c39c0003a42be2be0002001f435b35b00035b1cf3a435b00039c1ca0ff0fd24f24c32a10c0e10191071061d008505410435b35b0001b110224735b35b00035b3b13b220626e0e83ae2221d12801112121843b035b0001bf11b1840bb09c1a73731a624536618400037306737300013237d1bf1bf0002122150e22120003401521bf1d70762ea11d3bc18e1971931ad04c3531b71c63361271bf0000e220b3581b41bf2db3353571a81a52b70570d90a82bd1482b91152ee2ef1511bf0000ad0ae1661483091480002e82d11152bd0000b91bc1b93533361452db2932bd0aa1662e82d11152db00033e3583470b91bc1b91b51af3362db2932c10ad0ae16614830935800008e0e61ee02e0ec0761d127603724306e1ec35f1a137d11b34015235b35b00035b33e3583471bc1b51af34335b0001b41bf2ad1a81a235b0e21d733f0b93533721451b935b00020b35b1a51a92b703e0b93490d90a82c42b9,
0xf53b82800cd1ca3b52091cc0e20d123d1022352ea1d70fc0fb2572150000ff0fd0bd0d10000f71ca21c0a12350942151d02e11023b823d21e2060ff0fd3b50e80bd2090870d121500021510221e0d72061f63b80d226f2150002360fc0fe0bd2640d72061d83b80d226f21500011110f2260bd0000f509e0f72360f70000bd19319300021510c25f2611931930001930f509e0f72361930001ca3be23a1cc02e3b52631930001d00f51ca2e10163b82060e82152150002150fc0fd0fb2572150002501d702e0e22761d920b2093b50fe3b728007500f1842351d135b0d42150001020ed23d18400026f0851092e100008e02e2763732392433be0160463730003c60ec1db1e10462650e11070e81043731ec0bb0bc0b82e13730001b01372e11841321152d62d82d91652e10000ec0a10e10ec0002e32ef1541320002d21161152e92e12ef1652e10001071100a00670000871ee1ec0ec1db1e01060ed24739c1bf0b90ba37337300034e3531c13521bf0001371840d922d1b03730000a82d2,
0xff25723d1020c823522a0e21d72ea22a0002ea3c32ea00023f2381023b500023923721c3be21c00001910c19326125f25e2643b50d71132000b60fd10d1f626f0942be1ca0fb0a12220d70003893b326819300019301910c0f70a43893b32680a400026125f25e2643b50d71132000fd1f60942be1ca1cc0a10a40a40000a40a30a40000e20e72090fd0003b21931930001932610fd1930000d410f26f3b820621226e10c1d00f50c823d23823c0fd3a72220fd0000f721c39f3a723126e00010926e25f10f10d07710f00010610400f26e00026126e26c10426100021525f26500a10c0e11061043b81d02062120f50e81ca0fb2221d110223d23c0ff2520d41f435b0940d40000d20d40d40000d40b90bb1bf37711b0d40000d43840b811d37d0d40000ba0bc1bf37d11b0d20000b90bb28437711d0cd0001b013724b1152ee2ed2ef1650d40002d62d82d916524b00023535b1d10fe0ff24b2572ea1f31d71d10002261d10d41d10000fc0fd0fb2570fb00021510c0e11061d02e111100f,
0xa80a910e2d204f1511161202f92ff1641600ae2fa2f213e1af2c02c62c51ad1a82f20001ac1af36238511d1af0003343513340001ac1af1be3621571af00010b38f3473443461c038f00011c38538f3801c01c11b318638731538f0000b80bc09c34811c1e100009e10c0191070852ea1e109e0001db09e35b2be1ca08e3be09e00016735b2be1ca08e0fb3be2432512501db10c0e11071061e10541041842221933c624c1e10000f509e1d010c16700035b2be1ca08e0fb3be2222512501db26510c0e11071ee18419324c24737302e23d1ec2bd2220000fe0ff25723d1f31d72bd1ff1ec1673c31931930001930b80bc09c34811c1930002750d910b3473443461c01930000b90bb28411c0d93443461bd3c30000a80a91671670002bd10f0b90bb1bf11b11c3793621b51b73862bd0001370a410f0001670a80aa13224b1152bd0002d22bd1161152ff0ae15c1672ec1670000ba0bc2751bf0a40000b90bb2841bf11c0d70000a42400f50d73b226110f26f3b82060e83b50fb24c2490fe,
0x21a29f26f03629c2ab00023d21f1020bd2360fe0bd00008e37c32e2ab0d10bd23d0fe1022362ab00026421f1130b610d17c09c37e38326f0361b43071540022fa2f415c15a2ab2ab0000a81542f41540001161172d20a82e32e415332e00011c11d3672433a81ff21234817c0000f50f72400f700023021f0fb0ff22631f0000191d00f510223023d0fb0ff0d108710911022637c00010c0e10191d01071060f510208505423023123d1041840fb0ff0e608e0d124c2262520c520b0e20c637c32c2e632132028d0bb0bc09c36711d18400036428d11d1ad28d0000aa0ae2d22ff1163200000b10b40b532e11932031f32117c3210000a90ab0ac2e62f71172e60002d20911160910003643683621b33640001ad29e0910002433a81ff2121ec0cd1e12f237d11d3851ad3803840401b319a19d3830913541862b713e37c1571330a81202d237c00028c0aa13229d1171330001572b128c0aa13313215700009028c28c0000a82d22b11212b10000d918a0a82d211f1211202b513e00038f0d9,
0xd11102641e51132360002332300f523000009e2350941f42e62e60001841db0f72302310fb3be08e37c0bd0ff0d10c324c2641130b610d31f1101e50e20c61f62360c82520c52ab0b90bb36411d16328d0a90ab0ac08f0d928b0b30b528a0aa0902e626f31111a1193241782e60002e62a12431163a81ff2122d32e60001541dd0663a924332c32128d0aa0ad0ae2d22fd11628d00037f15426f3901ac29e0a80aa29d32e1540002d229e11629e0001541ac3041540003040aa0ae2d22a111630400032e29d0a82d22a112130430b15d3040000910d918b0a80a92d21161212fe0ad16326e26f1dd37f1541b71630002fa2a316313c2f316300008437f1dd06626e3a924332c2e632109128d0aa0910001b71b608434526e26f17f1831dd1540a90ab0ac2e62f719a14314413f2b30840001540aa0ad0ae2d22fd11615400032e2c029d1541512d22bf1211bd3042bc15b15400007f2ab0bc36411d37e3831b62ab0001372ab2ab0000b836411d18b37e07f1ac07f0001b02ab32e22d0a817c,
0x1602fe1e50000b80bb0bc1b013724b1161152ee2ed16516016430a18c00018b18c3573570000bb1e11e10001db1e00e10ed1ff00000402e03300e03300008e3a71ff2120c32262361022520c520a20b0e20c61e907f07f00007f11c11d3640b80bb0bc34807f0001580a80a92d211612112029c07f36437c07f0000b809c29e26f07f0000b90ba1ad04b26f10c1db07f29f29c29c00004e2a51e43803201db21e37c11337c00010c0e101904b3853202ff3841b31ba1bb2bb15d2c01c213e2b13200001861bb0651bb0002fe0ad2a42a526f3841c438321e10c1060192a500010911a10810d1db2e400007705411211a00008f11a2881161172d332e2e32e41581580000aa0ad0ae2d32d300011a1190b532532432717711a0000b10b40b53220b500019718e19804e0ae32e29d0a82d211f12012101f2b513a2fe1e43801b918634f04e00028e0a82d211611f12012101f13a2fe2fd04e1e404b11304e0000ad13a1612ee13a00008f0d91330b20b328e0ad32e29d28e0002362270c610c1db,
0x700151110cd1db10c04b3341580a80a910e2d204f14d1162f916037318a1b800018a0b80bc1b838218a0000f53853801ba1b818a2a202715f0ba3012a40ae18a00029e2b01b81b80000333853801b30330000b80bc29e3821b20330003643610b80bc29e3821b237300011c11d3343611a03340000f523a23b1ff23510124922502e1ff0000f535b2be1ca08e0fb2032491ff0000f52e623a23b2391ff09435b2be1ca08e0fb0ff2492030370363730e11db2630a111003c0332522e60000f51f40e71ff1ff0000f50f710c0191d00f500023a23b2391ff1ff0001ff2352442452be0fc1ca08e0ff2032470370363730e10331db1101ff0001110761db25110c3733730003730193730000e10771db0eb0330001012491ff1ff00007f2be1ca08e0331ff0ec0371101113c60e108727b0a21131ff0002300ff07f0330371e507f0000e70e81f60e70001ff1101111ec0770e10873a70eb2631cc2521131021e50e21f61d518c36411b1bf0b90ba3571371b024b22d1161150a82ee2ed04f,
0x2e21e015e2f51e00000ba0bc37111b1bf35234e1f615215200037136f1c437100037034811b3700000f525c2403b50fb24c0fe0ff25723d10223535b3a41f308e1e60041db10c0e110704b1ee0152d23463c32dd21234711b11c27518036f3610bc38d1b418000010f0a41b024b1161152dd2dd0000b80d93460003483470ba1b63463443611993470000a80a910e04f2d21161152f92eb1602d200002e08e2be23025c0fb25c0000f535b2be2be0002350942301f40e725c25c0000f523623d25c1db0bd25c0000ff2262361022520c520a20b0e21f61e615f0700151111db10c10604b1b824336423600018636436400018a0bb28436411d3640003341580a80a910e04f14d2d23731162f916018a18a0000f52120d73342a60a90ab13708f2890ba0bc07e1aa0b21bf0d93853803101c01c13181861860000330a80aa32e29d3063052f50b80bc16016415338b2a92a61b42a60002d23730331162f92fb16012418a13112b30103300012414d2a61240003a71b82121b80001071101db15f,
0x700151120ed0000f51f52050940970fb0981e308e1041040000e32050f50ed23b23d1cf0e52111d50fe2572581021041dc03c3be3ca02c03b2600751072ea10c11a2501ee2bd1040000f52613be3c23ca25f26500a02c10a07510c1042ea1ee2501931040000f50e31f52050ff24c1d524f0e50e42032002e432a2192760ec10c0e126500a0191d00761040ed1061d71e924739c1e13401b133a3531b50ed0000f539f3a024c23d0ff1e30002050e308e1dc2e40ff0e51d51dc0001f52050f50e323b23d1cf03c0e51d50fe25810209902c3c609b1e61dc1e31041dc00001902c0f202c0002051f41f51f50002050f51f409709832a06e0e12e40002050f53a223d2380c13971f43a20002050e30e30001fc1fd1f72052e420500022a2e41cd2e40002e627601c2611ff1cd1cd0000f518023123c35b2be1ca08e1cd0fb25024f0fe0ff2572581021f31e60eb1e02d20e12621cd0003463c31e01e00000f50151070671db02a0eb0eb0001521371b03702061ea0e824b1161153052de1282f4,
0x1091ee11a23710810d0a01ee0000e31051021001d81d80000f50e32532392372420fb1d51d81051090ed11a3ca1050000e31e81050f21050000e31ee10510c1de0f32bd1d82450fc2530001f539b0c023f39e39d0c625439a0002050c00bf2480c00001f539b39a25325010039b0000f51f523523139a2310000e31041f81fa1f90e81fb2131111110001f50f51112352311c939a1110001f52050f51010c70fb0c03981dc23c24f0c20ff1111092292241121110000e30f51e80e610c0a021f1111110000f51f52380c20c723f39e39d2540c70001f52050f50fb0c039824a23c24f0c20ff2482581dc1090ed11a3ca1dc0000f50e308e1012370fb3be1d50ff1010000e30f51ee1e80e610c1011d50fc0fb2381002452bd26026411110100003c3c22612bd0000e30f51dc1d80fc0fb2582381010f12452622643c21010000f510911a10810d25f2600a003c2381ee0002051fa0e41fb1fa0000f52050e323b1cf0e51d51f90fe2572581dc1090ed11a3ca3be0000e31e80e60f21dc000109,
0x35d35c09c1ad1b91bc3793821451b51c436d0d917d0a80a914824b29a1151960000e30f51d521a0f21020190b704b1d30e11071060f105423b10401625024302e2bd3c62761960a411b11c35d35c09c1ad1b91bc3793821451b51c436d0d917d0a80a914824b29a1151960001c41812b72980a814824b29a1151c40000f50ad0ae1471482fd2e814901f2b813414800008f3462980aa2a72a815329800009028c2980b20b311528f24b2980000a40b90bb1bf0a40001f52050a433d3413841b333b33a1a70a40001f52050fe3622480d233d3411b91b336133b19619600023f10411b11c1010d72762ea1dc2431040003613661b61b43861010002ea3622501dc0001f52053751bf33c33a1b21040001f50bb0bc33d3411ba1941b33753750001f52530bb0bc33f25300011b11c09c1ad3623791b51b73863620000f50a008023f1d30000f50e32401052371d010c1de03c2bd26125f26f23a23b1d318c25311b11c1ad21a37721a0000191d01d00001f51bf1b12530000fe0ff2581050000f5,
0x1621652e015e3082c31302c30002dc2e00a82e00001f52051bf33c33a1b22f10000e30f53561d70fc0fb10035e2372450192bd10c1de3560000f52ea23b23907603c0e12643560000e30f52051f527626101c1e635e1d51d70162402493b50f20ea0670870150d73391371a03560b81b024b1161153053061601641652f10870000e30f535c26101c35e3861d73600162401023b519406738201519400009c1ad1bf35c0000ba0bc1bf1be0000f50fb10023723f3c635e00011b11c0f10f10000f535e27626101c0f10fb10023723f3c60f10000e30f51d73600161882402493b53660670d70150f10000e30f509c1ad35e1d51d72ea36023a23b2392491880f13773830e126435e0000f50fc0fb10024524823723f2ea3c235c3ca2542561de10a07505435e37936810c1b51c11be1b904c14518836d0d917d0a80a914824b29a11535e0000f50e339a1c91ce08e1d81ee1e81961960000f51960fc0fb10024524823723f2bd1de10a10c0190b704b1d00173c601605426125402e0a411b11c,
0x1602c50002a92c50a80a91512e82fb1172c50001c01c535911c1883861c50000a80aa24b1161222f52f83062f013815e1652a92c61c51380002a10aa24b11613012f1263032a10002e81172fb2f91642a10000f538111c3801ab2fa1373861c01ba02718f17d1b022d24b0a81162a12a013022d0000ba0bc1883853871ba0d90a80a92e81172a42a32fa1662fa0002e72e82e91642e80003673661881ab0001b31921ab1b236c1b20003823800bc3800002051f533933035911d1921c53813810000f52050e310c1de2bd11321b2230cc10d2621ea2ea2230001f50f523d3a63a60000e31962132581960000f52c32580c42560c02382580002400c60c52582480c32580001020c90c023f2480c62560000f523a23b2393a83420000e30f51c91ce08e1ee1e81ea0f11be1940873562f10b80bb1b013724b1161152c32ea23a23b2390760e126425f0b70f318c2402c30000f50e31f52051d70fc0fb10024825425623724523f3ca2bd07500f1de10a0cc26802e1a41a71a634233b1b32ed2ef,
0xe126425f0b70f318c2402230000e31d71d90fc1d90002313423a62232230002232c22230000f52c22400c40c93b52482470fe2c20001f50f50e339d0c52570fc24f2500fe1ed2371e81ea2ea27626101c1e63c62c22c20000e32050f52c210c08021f0cc2c20002051f51d00b70c42201d30d70e110710638b36617e11d38019219514c3390ba0bc1891aa06323f3151382c22c10d915116902f2c20002051f51881be2f13393300b81b411d38b38b00011c1871811880271880002051f536611d38019219533914c1aa06323f17e17e0000f504c38719114c0000bc1893150d917e0a82f911611724b2c814216614c2ba17e0002fb2f91642f90003860271ba3870000ba0bc3873153150000a91373460ba0bc38731523f0002050f50c10c323723f3a80c52482470fc2502230191ed1d03332230001090ed1ed2ea1ed0000e32051f51e81ea0b72ea0162201d32762611e60e11060d722f33322d1c536611d3801921952c52a10a91373460ba0bc3153330002c50ab0ad13824b1162fb2f9,
0x1f524724039e39d2502470000f51f50c92422482473a90fe2503b539e2470000f50e31ce08e1ee1e83831de0191d00b704b1021d30e11071060542462460000f52b83b52461040fb2460001f50e301623a3c225002e35e2433c61c43622531be2f135c33d3410b80bb1a41a71b31b013724b1161152e02ed2ef12c12d15b2b82b80000fc35c09c1ad11b2753683791bd1b91bc1b514504c1c436d0d917d0a80a914824b29a1151c40000f50fb35e2370fc35c09c1ad11b2753683791bd1b91bc1b514504c1c436d0d917d0a80a914824b29a11535e0001f50e311c2531be2f133d0b80bb1a41a71b21b013724b1161152e02ed2ef12c12d15b2b80fc0002502540fc25000026135635e25023a0000f510c1de2bd3c211323701c0150671de0000f523a23b2391cc25311b11c24435638304b26f10c03c1de38300027601c02e35600009c1ad3783683771c01c138337a1de1d010c3830002402441022440000f50e32231c91ce08e1ee1e81ea0f11be2f11940873561d92ea23a23b239076,
0x2050940970fb0982bd3a13980bf24f2570fe2bd0000f52050e31ce1d51050ff23b2bd26f0cc3b400a2613ba1d72bd0000f50e121f26f00026f04700a10d0470000e32131d72ea2e10470d81d70000e31ee2bd02c3b226126f2ea3b81d72bd0002051112012020e521409b1110000e30f52051f539f1f90940970fb09805f1ce08e1d52231ee1050ff0fe1d21e80f223b2480ea0191eb04b2bd1d30670e110619e09b0163c61d725023a39c25309b0000e31f51e62ea1dc1d72501be35c34110e3c602e33b1b519e3530bb13724b19e0001f520533a33b1a733b0000f50e319f1b31b519e3663530b81a41b034b24b1911161152e012512a12c2b324b0001f520537b1bf33a0b919f19e13736619934b0d90a810e04f2df0f42d02eb13b10e0001161152df2df0000b80bb34b1c11c019937b37b0002051f53a13420bf39725720905f05f0001f50f52051960940970fb0980992233a639f24010239f0000f50e31ce1d51021052230001961fb2231960000f522339b1c924622300039b24739b,
0xc70c70000f52051f50c70943890970a121c0c70000e31f50f51f90e83ad1fb2130dd0d60663b10c71c92e80c70001f52050f50c739639821d0c70000f51cc2ea2502e82e80000f52e823d2381ce2e80000f53c221f1ce2373b52411021b211b3792e81370b90bb3772e80001233260aa0ad0ae2e82fd1172e80003262d62d816416514630a3260001152e80aa1232ef1230000ba0bc3793783681c13790001f52051a30bc33c33a1b21b20001f533733d3411a31a30000e30fb0ff1d51ce0000f50e31f52052142bd1f92311c91ce21b3bb0800cc3ab0cb0770371100770001f50e30f51130d03b12131d30541070803b502a0670800000cf0ce1d00e11021d31d300001926800e1131130002051f50470363bb3ab3ac00e3bb0000f51091ee11a10810d0a021b21b0000f51f50e32313420c12373a72ea0473b539e21324010911a0850d823100004b0363bd2400000f52403b53b50000f52502413a73b53a70002762610ed01c3bb0ed0001f52050fb3980bf0c124f2570fe0c10000f51f5,
0x23c23c0001f52053ae3aa3b726803b26010a2800540753b610c2121d018510a0000f51853a03a923c1850000e30f51f52051cf1d41d90ff2ea07624f09a10235137738411d3653691b31ba18534c1850001f52050bc37911b35133a1b73510001112001110000772002022282000002051f50f50ed1fa0e409421921809721b0e80fb0981e31cf32a0ff10c24f24c0191d004b3b23b93b810726100f1d72121d93ae3aa09a3b03c12801022281590ba0bc37911b35134e33a1b522800037738413711d37d3653690b81a41a71b31b03743631591c10a82af2991590000f50b90bb37711d18e3823873770000e31f52050f52110ed3ae3aa26803b3b12130e81f90940970fb0981e31cf1ce0ed0002050e30e52110ed0770770000770c70770000f52051f50c71133b02641fb10c1071060460543b10ce1f920a0943b20970fb0c11ce1d723b0c70000e31f526325f3b31f90e81fb2132043b10661fb0000e31f50e126425f3b31f90e81fb2132043b10662640000e31f52050cc3ab3aa0e1264,
0x942180e809721b0fb0983a01cf1d40ff24f1d90e80001a01d91ea10a27626101c2401d90000e31e71ea08e0161ea0000f50e31f520504b10a1e708e3c60ec02e04725f1e91e101610c2513621b135333a1a01b51b73861a000027626101c35608e3b32cc04b04b0002053a00bf0be2523a00000e32050f51cf1d41d60ff02e2252260d50ca0671d004b0a00151060cd14b04b0001f520514b37911b33933e1b614b0001f53a313733f2e911b36138019f3662552f52e72ca2d111714114b2ec14b0000a81321151172cb2f51552f50001f52050f50e33ab3bd0a01d00e110723c0151cf1d40ff06e24f0cd0ba1372e92d90a81321151172cc2cc0002e72ca2d12d91171412e32d90001152e72ee12e2e70000aa2d31152e72e912e2e90002ca2d91171512ee2d90003803861b33800000ba0bc37911b11d3380ba0001f52050f50e32123ab3bd2400a01d00e110701523c1cf1d41d90ff06e24f2250cd3670ba0bc37911b11d3382400002051f536711b11d3393803861b33670000f53a03a9,
0x2032030002081fe1f531d31d0000f50a10a10000f50a00a00000f52051f50970970001f50940940002083b83b80002081fe3b63b60002081f53b13b10001f53b03b00001f51fe2083af3af0001fe2051f53aa3aa0001fe3a23a20002081f539e39e0001f539d39d0001f52051fe3973970002081fe3483480002081f53413410001f53403400001fe1f520833f33f0001f520833d33d0001f533c33c0002051f533a33a0001f51fe2053393390001fe2da2da0002081fe1f52ce2ce0001f52912910001f51fe2902900000f523d23d0000f523b23b0000f52392390000f52382380000f52372370000e32110e30000e320e20e0000e320d20d0000e31eb1eb0000e31e81e80000e31e71e70000e30e81e21e20000e31d51d50000e31d41d40000f51cf1cf0000f50e81cb1cb0000e81291290002050e50e50002050e40e40002050ca0ca0002050bf0bf0002050be0be0002051fe1f537911b33933e1b63790000e80e32082080000e81fe1fe0001f52050f50e311120e20c20d0e51fa0e4202,
0x1e808e0673ce3c608501533d1290bb1f90bc0bb00011c11b0bb2840bb0001b10bc0bc0001bd0b80bb0bc3480bc00029034033a1bd1b52f81bd0000a90ab0ac2ce1161292f612900011b3403391b41b53661992f80a90ab0ac2901161292f62900002f80aa2d32df2f80002c02bf1511652912f81162f800011b11c10111b0003410bc33d1b311b11c10133d00034033c3391b31b300028411c34033c1b933d00033f0bb28411c33d3411b934100033f11b11c10133f0001cf1ce0ff1fa0e424f24c09421921b0cd04735608e2263b80d50ca0461cf0000700473c604700001911301c25e10c3aa1df0cd00020e20d1d40e51fa2021cf0940ff21b24f0cd1d40000cd0700472033c60361e73b60cd0000471e23b604700008e2263aa3b60d504607000027626101c35608e2260d50671d00700150cd3791372e93052ee2ed2ef1650cd0001151173053061601641652da3050002081fe2e92e90002083753750001fe2081e11e10002081fe2d32d30000f50670670001f51fe2081b11b10000f5,
0x2392370363973970000361cb03600003623723700003623923900003639d20e20d0e51fa0e420209409721821b3a20fb0be0bf0cd23b2492520c81d010c0a00a13c62250d13aa1df03600039d2011f80e30940970e50e40be3a20fb2192182493a539e2522510c839d0003a639d3b524439739d00039e39d25039d0001cf2302383b521b0971f81fa20d03611301c25e3aa27b1e203c08e0360000361e208e3c60360003b03b10360360000fb1cf1cf0001d41cf1cf0001cf0e50e31ce1d523b23d1050fe10225723521b26f1cf0000bb01911325e2780f226f26f0000bb3af0bb0001f93af3b00363af0001e21e808e0673ce3c63ca0851eb0542ea1dc2501b13751f91291b51f900037533c1b33401b93750001e134033a1b41b537a19929508f34631d28c0aa1322911151b50000a82df2d32942951512950002762613b0]

theorem τ3 : ∀ v, v < 24 → (Tm 0x1453).testBit v = true → v < 4 ∨ (7 ≤ v ∧ (0x1453 : Nat).testBit (v - 7) = true) := by decide
theorem τ4 : ∀ v, v < 24 → (Rm 0x1453).testBit v = true → 4 ≤ v ∧ ¬ (7 ≤ v ∧ (0x1453 : Nat).testBit (v - 7) = true) := by decide
def ο9 : δ9 0x1453 θ ε η κ = true := by decide +kernel
def ρ0 : β3 12 12 4095 255 1821 60 (γ5 Ω θ ε η κ) (γ2 θ ε η κ) Φ = true := by
  decide +kernel

-- params: depth 12 tokBits 12 tokMask 4095 perChunkM1 255 steps 594 chainFuel 119 nfixed 1179
def θ7 : Nat := 0x8000ab000000000000000000000000000000000000000000000000000400040004045e000000000000000000000000000000000000000000000000000000000020002c00000000000000000000000000000000000000000000000000000000000008280003fffffffffffffffffffffffffffffffffff
def γ8 : List Nat := [0x7,0xb,0xd,0x282,0x10082,0x4402,0x6002,0x284,0x10084,0x604,0x2204,0x4404,0x6004,0x14004,0x288,0x10088,0x608,0x2208,0x4408,0x6008,0x14008]
def β8 : List Nat := [0x80070,0x100070,0x200070,0x40130,0x80130,0x100130,0x200830,0x800830,0x208030,0x120030,0x420030,0x240030,0x840030,0x900030,0x80150,0x100150,0x200850,0x800850,0x81050,0x208050,0x120050,0x240050,0x840050,0x900050,0x40910,0x400910,0x48110,0x108110,0x408110,0x480110,0x420810,0x820810,0x240810,0x840810,0x49010,0x409010,0x421010,0x821010,0x841010,0x481010,0x248010,0x920010,0x80160,0x100160,0x200860,0x801060,0x120060,0x420060,0x240060,0x900060,0x40920,0x48120,0x108120,0x408120,0x480120,0x420820,0x820820,0x240820,0x840820,0x409020,0x421020,0x821020,0x841020,0x481020,0x248020,0x920020,0x40940,0x400940,0x48140,0x108140,0x408140,0x480140,0x420840,0x820840,0x240840,0x840840,0x409040,0x421040,0x821040,0x841040,0x481040,0x248040,0x920040]
def β9 : List Nat := [0x53,0x35,0x55,0x65,0x39,0x59,0x69,0x71,0x804012,0x800442,0x800182,0x100882,0x808082,0xc00082,0x880402,0xa80002,0x194,0x8094,0x100094,0x400094,0x1114,0x800114,0x80814,0x3014,0x5014,0x101014,0x201014,0x22014,0x44014,0x804014,0x60014,0x140014,0x600014,0x20064,0x324,0x20124,0xa24,0x20224,0x400224,0x80824,0x5024,0x101024,0x201024,0x22024,0x44024,0x804024,0x60024,0x220024,0xc0024,0x140024,0x600024,0x20244,0x1444,0x100844,0x5044,0x201044,0xc044,0x404044,0x18044,0x28044,0x50044,0x220044,0x600044,0x800184,0x100884,0x808084,0x500084,0xc00084,0x20304,0x220104,0xa00104,0x60204,0x440204,0x80c04,0xc0404,0x88804,0x180804,0x203004,0x301004,0x222004,0x602004,0x1c004,0x80c004,0xc04004,0x38004,0xa8004,0x2a0004,0x380004,0xa80004,0x700004,0x318,0x1118,0xa18,0x40218,0x40418,0x80818,0x5018,0x101018,0x44018,0x804018,0xc0018,0x140018,0x880018,0x328,0x10128,0x20128,0x800128,0xa28,0x20228,0x40228,0x400228,0x80828,0x5028,0x22028,0xc028,0x44028,0x404028,0x804028,0x18028,0x50028,0x110028,0x60028,0x220028,0xc0028,0x880028,0x500028,0x20248,0xc48,0x40448,0x8848,0x100848,0x201048,0x404048,0x18048,0x28048,0x110048,0x220048,0x600048,0x1508,0x800508,0x201108,0x30108,0x220108,0x440208,0x80c08,0xc0408,0x880408,0x88808,0x180808,0x203008,0x111008,0x222008,0x602008,0x80c008,0xc04008,0x38008,0x888008,0x150008,0x2a0008,0x1c0008,0x380008,0xa80008,0x1b0,0x330,0x1130,0x20130,0x800130,0xa30,0x40230,0x1830,0x8830,0x80830,0x5030,0x101030,0x22030,0x44030,0x404030,0x804030,0x28030,0x808030,0x60030,0x220030,0xc0030,0x140030,0x440030,0x880030,0xc00030,0x550,0x1150,0x20150,0x800150,0xc50,0x40450,0x1850,0x8850,0x5050,0x404050,0x28050,0x808050,0x60050,0x440050,0xc00050,0x390,0x10190,0x800190,0x400290,0x8890,0x100890,0x18090,0x500090,0xc00090,0x20310,0x1510,0x800510,0x11110,0x30110,0x220110,0xa00110,0xe10,0x2a10,0x402210,0x60210,0x440210,0x5410,0x44410,0x804410,0xc0410,0x3810,0x101810,0xa810,0x88810,0x180810,0x7010,0x15010,0x111010,0x301010,0xe010,0x406010,0x2a010,0x222010,0x80c010,0x54010,0x444010,0xc04010,0x38010,0xa8010,0x888010,0x70010,0xe0010,0x2a0010,0x1c0010,0x540010,0x700010,0xe00010,0x1160,0x20160,0x800160,0xa60,0x20260,0x400260,0xc60,0x1460,0x40460,0x1860,0x8860,0x5060,0x804060,0x28060,0x808060,0x60060,0x440060,0x500060,0x600060,0xc00060,0x8001a0,0x4002a0,0x88a0,0x180a0,0x8080a0,0xc000a0,0x720,0x20320,0x1520,0x800520,0x11120,0x201120,0x30120,0x220120,0xa00120,0xe20,0x2a20,0x22220,0x402220,0x60220,0x440220,0x1c20,0x5420,0x44420,0x804420,0xc0420,0x3820,0x101820,0xa820,0x88820,0x180820,0x7020,0x15020,0x406020,0x2a020,0x222020,0x80c020,0x54020,0x444020,0xc04020,0x38020,0xa8020,0x888020,0x70020,0x150020,0xe0020,0x2a0020,0x1c0020,0x540020,0xa80020,0x700020,0xe00020,0x8001c0,0x4002c0,0x8080c0,0x20340,0x1540,0x800540,0x30140,0x220140,0xa00140,0xe40,0x40640,0x60240,0x440240,0x1c40,0x5440,0x44440,0x804440,0x101840,0xa840,0x88840,0x180840,0xe040,0x2a040,0x222040,0x80c040,0x54040,0x444040,0xc04040,0x38040,0xa8040,0x888040,0x70040,0xe0040,0x2a0040,0x540040,0x700040,0xe00040]
def γ9 : List Nat := [0x420e,0x1020e,0x41000e,0x4146,0x10246,0x400906,0x104106,0x408106,0x90206,0x810206,0x410406,0x90212,0x210212,0x810212,0x12412,0x203c,0xdc,0x409c,0x20009c,0x421c,0x80021c,0x481c,0x20ac,0x40ac,0x422c,0x482c,0x10402c,0x40cc,0x400cc,0x424c,0x80024c,0x84004c,0x248c,0x2048c,0x4108c,0x4208c,0x2408c,0x8408c,0x20408c,0x490c,0x4090c,0x4810c,0x920c,0x80120c,0x10420c,0x20420c,0x10820c,0x20820c,0x90020c,0x1240c,0x10240c,0x12040c,0x42040c,0x2480c,0x42080c,0x84080c,0x40900c,0x42100c,0x82100c,0x84100c,0x81200c,0x12400c,0x92000c,0x810034,0x4d4,0x40d4,0x104054,0x2494,0x20494,0x21094,0x9214,0x81214,0x84214,0x104214,0x204214,0x208214,0x90214,0x210214,0x810214,0x12414,0x208414,0x408414,0x210414,0x410414,0x120414,0x410814,0x812014,0x902014,0x4e4,0x20e4,0x40e4,0x100264,0x24a4,0x204a4,0x2004a4,0x240a4,0x840a4,0x2040a4,0x104124,0x9224,0x84224,0x104224,0x204224,0x208224,0x90224,0x210224,0x810224,0x900224,0x12424,0x108424,0x408424,0x210424,0x410424,0x120424,0x24824,0x92024,0x812024,0x902024,0x24c4,0x410c4,0x420c4,0x240c4,0x840c4,0x2040c4,0x4944,0x42144,0x84144,0x104144,0x81244,0x84244,0x104244,0x204244,0x210244,0x810244,0x900244,0x12444,0x92044,0x812044,0x4b8,0x20b8,0x40b8,0x800b8,0x12038,0x102038,0x810038,0x4d8,0x20d8,0x400d8,0x2000d8,0x810058,0x2498,0x20498,0x200498,0x81098,0x24098,0x84098,0x204098,0x4918,0x42118,0x102118,0x801218,0x84218,0x104218,0x204218,0x208218,0x210218,0x810218,0x12418,0x102418,0x208418,0x408418,0x210418,0x410418,0x204818,0x410818,0x810818,0x92018,0x812018,0x902018,0x20e8,0x2000e8,0x24a8,0x204a8,0x2004a8,0x810a8,0x420a8,0x820a8,0x240a8,0x840a8,0x2040a8,0x4928,0x801228,0x104228,0x208228,0x210228,0x810228,0x408428,0x210428,0x410428,0x210828,0x810828,0x812028,0x902028,0x24c8,0x204c8,0x2004c8,0x210c8,0x410c8,0x420c8,0x820c8,0x240c8,0x840c8,0x2040c8,0x4948,0x82148,0x84148,0x104148,0x801248,0x84248,0x104248,0x90248,0x210248,0x810248,0x900248,0x812048,0x902048,0x24b0,0x204b0,0x2004b0,0x210b0,0x420b0,0x820b0,0x840b0,0x2040b0,0x84230,0x204230,0x208230,0x90230,0x210230,0x810230,0x12430,0x102430,0x210430,0x204830,0x92030,0x812030,0x24d0,0x204d0,0x2004d0,0x810d0,0x820d0,0x240d0,0x840d0,0x2040d0,0x84250,0x104250,0x204250,0x90250,0x210250,0x810250,0x12450,0x102450,0x210450,0x92050,0x812050,0x24e0,0x2004e0,0x820e0,0x840e0,0x2040e0,0x104260,0x204260,0x90260,0x210260,0x810260]
def η9 : List Nat := [
0x1b31140e70eb22922a23a3890f222635b00000e00c07c07a00508307e03302f2272280e70f720c10800001301003102e05f05c00406606203435a35b35c24235b00005405300f08407e03d07707505a26426710927510300008807906a0d30fd1df1ca00008807906a1ca0d20d30fd1df0d200007d03207e03308608305905405300f10310810c26410c00003000303702606605d02f25625925a0d20d200007d03207e03308608305905405300f0d90df0e31f10e300006c00207706a04f05705001e02d02502101d00708207b02703c0390080360420670640401ca0d30fd1da1de0d51dd1db37b0d21d21d410b0d200009609709f0a00fd00005400f05b05304707606f04826426710a26700006e00807201e07606b04404b0470210fd10010126626600003000303702606605d02f25625925a1ca1ca00003000303702606605d02f06505e0271e01e41e51ca37a1ca00006e00807201e07606b04404b0470210d30d60d71f30d300008a08b0a70a700008908b0a60a600008908a0a50a5,
0x3308808007108207b02708d08c08e04808508104b04003d02207506c03a05b05a04e05605101822922a22735c1b31b10de2001b038a1140cc2030dc1eb20737738a00000309a1b01b000003000303702606602f07900107c00508707a08407e03d04e04d04206105d05f05c00400c07406f03308808007125625925a0d20e31ca1d91e21e609609f0a01c910910827335d22a35c1b10de20010a25900005f05c00407a08303307e02f22c35c1b30f70e720c35d00000e00505f05c00408d08c08e00c02f03302e00b25737022d1c911420b20c35d1c900007606f04807707505a10a35b27510a00005f05c00407c07a00600500308307e03306505e02703702f0260d922c3822282250f738922b22d00008707a06605d02f08307e03322d22c0f722c00006105d00e00c00505f05c00422a2273820d900008403d07103f06305c01607506003c06706404002302101407a08d08c08e07e08602a02606105d00c05405300f06505e02708307d03203002f00310926d3751d50da0e21f210835b,
0x8207b06505e0270870850680ac0ad08f2c50a80a910f27c10d28328528411c11c00008d08c08a08e00400601905103502e0a706305c01605a05d02f06606203403e03901110e10f2d00ae0b02d329c2d912c15215c2f52d300000202504c04506505e08207b0270870850680ac0ad2c42c52c61652c500003502e06305c01606806604d3333351ab1c900007b02708207f02b0123563580b635600007c04608104b08708506806405f02019f1a91ae3211a900007b02708207f02b01231e3290b635d00006003c0670640400230210140f30fa23b38a00008407e03d06c03a04107103f07707505a05705001e03000303702606605d02f04c04508207b02708508104b04e04d04206706404010925f27327226d2750ff0e71e01e41e51d437937b2032050e20e70000420360670640401d41d20e21d400007900108705d07c00507a05f05c0040e31d91e21e609638a22c0e72281b335c0e700008303308403d07e0420f70f80e721a0e700002a02606105d00e00505f05c00407a00c07406f,
0x6805b07406f0330a704c04902b0660620342ff2dd2de12614f1642b130015c29700001901c02b0280130b00b12ff2ff00000408607f05508200604e04603b06107807006200202508c08a08d08408806a07a07900103e03901103401507406f0330a730935930d0b519e1a21a52880ac0ad2c510e10d29429715014c2f51281242b115000005605106305e01805407706a04f06607406f0330a72a22a42de12614f14a2b129400001b02407107406f0330a702201f00d06602d06505e0271431451462b12a22db14a1832e12a20000160a701902c07107306d0282942892880b00b21462cb28800008c08a08d03d03800b0a701b06106305c01610e10d29429a1431442d929400005a0420560350a705905203101912c12b2b52e90b010d00008d06303502e01605d02f06203404904401108c08b08e06605f05c00411127c1c933533319b1a434e11219537027c00001901c03102e01301006608c08b08e05f05c0040b70b832f32e34319511237027c00000202508a0a508c08908e04c045,
0x29c1282891d03842d22f213d1621632f02c30af2d200008c08a08d04206305c01603e03801006606203410e12b2d92f015c12800008207f02b08408605f04e04207606f04801c01b01501400f04a04306305c08708506905b06806604d06706003c07707505a06107808b08e08c08a08d00403e03801001903403502e0160a73800d00d13702052080e11f51f037431331409c1c91ae1ad1ab0f324f1501901961132942972b810e10d2d02f00b012829c2d00000160a70040192892b80b02b800008c08a08d0160a701902c07107306d0282d510e2890b00b21462cb29700000601906305e01803502e0160a70662d60ae0b02de29c14a2d500003102e05f05c0040662d52d614a2d600000202508c08a08d01b02407107403301f00d07206f0220a706604b04702106505e02708207d02902d0ac0ad2c510e2972941431451462b12db2b014a1a02e132718329400005605106305e01805407706a04f06607406f0330a72dd2de12614f14a2b129400005605106305e01805407706a04f069,
0x4d06908808707805705001e03703602d05c0a706604904301004407707505a06107606f04800c01501400f03302e00b07406e03202f25a2742662762770ff26f19528a14a23d15024e3830e438a0970e724f1440f91b12392bd0f11b22bd00005003702f02608207f02b03603402301b01507107001c07206f0220e50972940e31e43801fb1f51fa0dd15000006706404003b01904102c07507103f05f05c00407206f02200603002f00304a04301604401b2970e21ed1fe1ff3100d30dd0b531d1e00e329424e3840e41d00e723d00005304705b05a04e06706003c23d24e0f324e00008605007a0eb0e51b329400006401f06505e02703703602d31c31d1a831d0000810800240361fd1d20e329700005d02f06203406804d06604904401119b1a41ab19534e1950000a701b04a04306305c01606806604d2ff2d22b82931d03133141ab2d200006603003606405e01f19518b19331c2b800002c0b22ff2ff00003502e0a701b04a04301604e04b03606806604d03e03801006405e01f012,
0x8603502e01605304f00703608407d03c06706404005a24e1fa1df0e31bb1141100d12d71dc2180db0fa1c41fa00004904301004407707505a07606f04805405300f07406e03203402f04203e0390113830e438a24f0f923a0f117e1761861bb1b21c13161bb00007a00108807906a1d91df0d31df00004904301004407707505a08707a05d07604806305c01600c08808007107406f03325b0e31fa3830e438a09724f1e60f93141b12000de1fa00008c08b08d08a08e03502e03606706404007707504204807606b04407d03c08407e03d03800f00e00a05a07c00508707a05d00c05505201306305c01607406f03307107001c1141131102d72180fa24f21a1860f90f010510930b0972601c41e21e61b137d3140de1fa1fa00008c08b08d08a08e03502e01603606706404004203825b1141131102d72180fa1c121a18630b25b00004904301004407707505a02f07606f04807406e03201501400f3830e438a09724f1b20f90f123925b00007a05d08808707825b27726627700005d068,
0x8b08d08a08e03502e03606706404005705001e03a03004e04d04203e03801004a04301607a03408708506906805b07b05108607f0550121131102d72180fa0ee21a18623224c0973482d81b317e1651642e32ed0af1bb00008d08a08e03502e01603605705001e02f2bd1102d72180ee0971b22bd00005006605d02f03502e06305c01608c08a08d0e50971b21e52d731410e2bd2bd00008607c07a00507706a04f05701e0500361df0e31bb0eb0e52281930d31de0d50c91d219300000300202602500106605d02f08407d03c06704000a00601201301000403606405f02000e00c00507202207506f03307406e03201501400f1b21d71d81e50e70cb1d41d21050e231d2600b50b638134338a1933211e10dd1c50f60f123919300008607b02708207f02b05304f00703603402307d00f00e00a0060120130100040d137b3801dc1fb0cb2b831d2600b50b63430cb00008c08d08a08e08603502e01607706a04f03605705001e02f1141100d12d71de2180d30ee1b21bb00008c08d08a08e,
0x5f05c00400e00c00503f03b01908407e03d1860e31fa1d80971e01e41e509a36336622b2290f722835c1e11ed0e01fa0000440500e40e524e1d800008d08a08e03502e01603606706404004103704203a03005705007206b01e07707505a1102d72180fa24a23217e0970ee0ef24f1fa00003000303702606605d02f06505e0271e01e41e536617e00008b08d08a08e03502e03606706404004e04d04203a03004a04301603e03808708506906805b03407707505a05705001e05605101800601208607f05501301000407c07a0052bd1131102d72180fa21a24c1862322d834816516417e19324f0ee2dd0ae0af2ed2d422818600006b04407606f04800e00c07c00508707a05d05f05c0040f00f90972271e21e635c19300004404904301007c08707a05d07707505a05f05c00407606f04800e00c0052bd24e0e438309738a1e21e624f35c0f92272bd00008605007c00508707a05d05f05c0040eb0e52280971e21e635c2bd00008c08b08d0501111fa1932bd0e31bb0e52940971bb000,
0x3402304c04902b1e41e50c21d22021fb37f1bb00003603502e06806604d04a04301608508104b0860830592182d71632d824e2490fb1fa00006203406804d07807706906305c0a705705001e02d03702606605d02f06408d08a08e03603502e01627710c25926a27426619527633529e0ff14a26f1bb1fa1df0e30c91e41e53800c224b1102182d73800001d824b24b00007706a04f05701e0500360d31de0d50c91d20c900003000303702606605d02f08606408508104b0490430100360340230e71e01e41e524b0eb3800c224938323124124b00003603402308207f02b1d21fb38038000004901004a04301607507103f03606406305e01802302101407006c01207406e03238338426d0bb1d21d10c236323b2310f123100008405b05a04e0bb0ba0d02070bb00003607101b07206f0221d21d11d00dd1d100004904301005804107707505a03002f00301401200907406e03224e38338a24b24f17e22622f0f124b00003000306605d06301806505e02703702f02a02608303307c07a,
0x3f05405300f04a04501808307e03303002f0030d30971ca1da1de0d50c72021db24e0db0c11ff23a3620f72260c100006301607c01908808007104103f02c05f05c00400600500338526326e26c3822660a022d2250a20ba00006305c01606706404003a03004204103707507103f03b0190ba3850eb10b25e27226d26226622d0a027200004d04b03608108002407103f07d03c08407e03d06700f00e00a05f05c00407c07a00504e04603b08607606f04807707505a27026b25926626d1051090ea1032601d80d93822282380eb0f924f0eb00008a06305c0160a708d08b08e0360340231102d928f1130d22690ba0ba00006706404004e04207507103f04a04306305c01606806604d10b2730d226d34b34c1ab0d200007206f02200c07a02f08307e0332661060d20a020b20d20c0f70d200003702d04d04b03604003905705001e07707505a26f2701fa1bb0d30bb0d40d52080ba00004d04b03402303703602d04c04902b1d22021fb20137f0bb00003702606605d02f06404d04b036,
0x1b20d30971de0d51bf1db0fa0db1c110600008605907d03208307e03305405300f0fb0f20f723a0fb00005c06406806604d08002408508104b04a0430161df20a30c0cd1ab1fd20331310600006305c01608807108108002406704006407a2720e31df20a3612732001fd0d31e610b0cd0ff1cb10c25927200006305c0160810800241e638526b0eb10c1e600008a06305c0160a708d08b08e1102d928f1fa11310c0ea1e600007a05d0880870781e620a0d320a00006305c0160640810800243610c21fd27300008504b08108002404a04306305c01606806604d27126b34b34c1ab0ea00008504b08108002408a0a708d08b08e04a04306305c01606806604d27210c23827126b38511028f11334b34c1ab27200006706404010b0ba0ff0a00c123800005705001e07707505a2660ff2750ff00007a08605907d03208307e03305405300f20d0c13620fb0f20f723a0c100003702603002f00322b22617e36200006c00207706a04f05705001e08604d04b03602101d00708403c07d075071,
0x2381b20970d21ca1bf1db0fa0db1c123800007c07a00503102e0040e31df1ca1cb1e236f1cb00004003901e0fe0ff0ff00002f07a0a025920c20d0fb2720001df2bd34e00008d08a08e06305c0160670640401d81102d91fa0fa1521060000060120130100040a70ae0af29831d00006706404008a0630160a708e08c08b08d02303702d04b03605c05d02f06203406806604d0490440113802721061e60fa3851101142d928f1131110ea10c26926f27025915231d0e31df20a30c19b1a41ab34e19b0000bb31d31d00005705007206b01e07707505a0ee0ef24f15200000303702603502e06505e02705d02f03004a0430160a706806604d0d21b21e01e41e52d737a16315214029d0930941ab31d31d00005705001e07706a04f0d30970d51de0d200006305c01608108002438526b0eb10c38500006706404010b0ff0a01060ba10c25910600008a0160a708e08c08b08d07a02f07706a04f05705001e03602101d00706706404008407d03c04211011428f1131111060e30d210c20d0fb,
0x3353341ae1ad3422f100001901c02c01300408003f08207f02b03e03801008d08b08e0b70b80b930e17016f3413481132e300008d08b08e06305c04a04301606806604d0ea1133353341ab2d800001201c03502e08d08b08e06305c04a04301605605101806906805b0b60b834a1133353343381ad2ec00002c08001b08207f02b08307e0330a70620610150b917016d2b42b215a2b400001901c02c01300408003f08207f02b03e03801008d08a08e2d90b00b10b22bb12a1292ec2f01102d900008d08a08e06305c04a04301608708506906805b07b05108607f0550122f31102d92d81651642e32ed0af2d900004a04303502e06305c01606806604d2f22f12f31632f300004404d04b0360d20c82020ba00007c00507a03000308d08c08e02f06c06a00204d04b03602101d00704a04501808407d03c07507103f0a025820d1cb0fb0c12261141b20a20d30970d21ca1da2021db3760db1ff0c100007c00507a02f03602101d00706706404008407d03c0420ff10b0a02580ba20d0fb1cb,
0xb406905b08708506803002f00306305e0183341ad1ae2d90b30922262de0b300007a08807606b0441b321e0f02d900003702603002f00304c04508207b0270870850680b322b2262e02e216509200007606b04407705705001e08607f0550360340230f021c0ee3422410b300005f05c00404d04b03602107606b04406706003c07506c03a27335c2f12482150f00a40f323312300004a04506305e01806604d06906805b05605303503201a0a704704600a0590520312f92fb1631642b518f2ad1231562cc2cc0000020250270a70a60a50b30b40920ac0ad08f0a80a92790b400006301605f05c00408807108108002400e00c00600500307406e03206706404008407e03d01200903702f02604d04b03603407705a07503c0390080230210140020250270a70a60a527336135c2192001fd22722509b0fb0d80e20f81e822b24824119324f21b0fc2652d90ac0ad08f0a80a92f10b30b42792f100003502e08d08b08e06305c04a04301608708506906805b08607f0552e32d82ec34a113,
0x360340230fe0f01e624f1523422411e600006706003c08407e03d05405300f08607f0550f30f838a23a3421e600005907406e03205405300f0ce0d81f130c00000307c07a00508d08c08e02f06305c00200601208807108108002404e04603b07406f03306706404003e03801c01b01504203a03001301000403502e0160b40a703f0972261e22f11141b20fe3750ac0ae0af31d2001fd19e0de0e229b1f51542bb29c1290fe0002f13622f100008d08c08e02f06301605f05c08807108102403307406e03206706404002a02601b01505400f00c05907e03d07606f04807707505a03900805605101802302101400a00900604904304e04701901c02c0550520100040b402b02801305304f00708003f08407d03c0a71141b23753702001fd0de0d80e21e31f51f11b10ce0f80f927524f0fc33826525c0b537230e17116c0b30b00b10b22aa2982c714d12a1292af0fe00008d08a08e0160b40a70252cc1100b328f0ad0b300004b03604e04d04206706404024824c0fa24c00004a043016,
0x1301008001b08207f02b08d08b08e03100403302e00b0b400e06706003c08407e03d0752733612412472001fd1ee0d30dd35c1f50f230e0a117e17016d3411133443461232121040f821b12300008d08b08e03502e04a04306905b08708506801206206101507606b04406301608007c01905f05c0040b407e07b00d05405300f07707505a06706003c34a11333333524c3341ad1ae0fe1e60b61a229d0f009430c3611ee35c0f22ec33723a24f0f309400007506c03a00a00900606706003c23322e0f30f200008d08c08e06305c01608807108108002407206f02204203c08407e03d06706404000f0210601143752001fd0e20dd30c1c10f30f80fa1b62150ca30c00005a0770390080b405705001e07506c03a02106706003c27521c0fc2ec0ee2332150f309400003000307c07a00507e07b00d08d08c08e02f00c06305c01607406f0330880800710972261e22f13371141b21b13750de20029d00008108807206b01e21921e2730ef2d90970fe00007606b04407707505a08607f055,
0x508e02f06301605c03102e00408807103c03900808008c08b08d03307406e03202302101400900607f01500c01b04901007606f04804300b0b407707505a04708207d02900a06505f06906805b02501901c02b0280130a70fb24c12309722b2261e22f111430c1b237537027530f2000fc1701110de0d826525c3411f51b116d37238a0f933024f16c34021133d1ad2120ad2b40b00b12a92b400006305e01808d08a08e2b42fb2de1102b400008d08a08e04a04501806604d0870850680921102f91631652b42b400008d08a08e04a04505605106305e01806906805b3462f31102dc2dd2de16421200001901c0130100040b40a70b00b12983460000020b40ac31d31d00007606b04408d08c08e06305c01607505a07708807108102408007c01903c03900806705705001e07206f02202101403402303703602d01c01b0150b40f012311430c37527521c2001fd1ee0fc0cf0ee0dd2652412471f52e312300006301603402303703602d08807108102407c01907206f02205f05c01c015,
0x30c00001c0b41df20a2120fb24c30c0b82d80940940000b402c07606b04406301603402303703602d08807108102408007c01906404007206f02205f05c00401c01b01507506706003c08407e03d00f00e00a2b42d80b70b92f10f030c2733612412472001fd1ee0e20dd35c1f521c21b0f30f823430c00003c0390080b40230210140fc2e326521c00008d08c08e06305c01607505a07708807108102408007c01903c03900806705705001e07206f02202101403402303703602d01c01b0150b411430c37527521c2001fd1ee0fc0cf0ee0dd2652412471f52e330c00003702607c07a00508e02f06301607707505a08808007103c03900806f03307406e03202302101401c01500c04901301008c08b08d01b04804300b06806604d04705f05c0040b406506002900a09722b1e22f111430c1b23753702752000fc0de0d82651f51b137230e11116d3301ab16c32f33f2112f100001902c0940b70b931d2b42b400008106706404007a2190fa2731520971b321200003702603000307c07a,
0x8c08e07807706906c06a00204405705001e03002f00303703602d08207b02733f1e52062b40d31142091da0be0d522620136722b00003004e04d04103708d08c08e04208407e03d06404002106703c06007506c03a00f06305e0180ee1ea2052042301141c10f30f80fa2151040ca25f1b637821c33f00005e02702f00301204203a03007606b04408207f02b06706003c08407e03d03603402305405300f06505f02808600e00c00507706a04f07206f0223662262302320f00be36d0f30f80f21fb23a36a0c71e11de0dd23000004204103703602d06706404024a2470fa24a00006003c06706404002101d0070da0e21db0ee00005d02f06806604d0441e52060c82b400002f0971b23622f100004e04d04204904301006703c08407e03d02302101400f0602051c13720f30f82651b60ca37200008407e03d07507103f04e04d04207606f0480e01ff2050e121c00003f03b01b01900e08407e03d1ed1ec0e01ec00006301605f05c00403f03b01b01900e08407e03d36135c1ed1ec0e0,
0x7507606f04800e00c00530c0ee1ea20520422b36a0c23661ed1fb1db22636b23936c12309229d0b732d3491d50d30e11e136b00003c0390080230210140fc34926534900033d29d29d00008d08b08e03e0380490430100b404e11334834918834900008d08c08b08e0130100040b404a0450180060ea1131121c932d3190b529d00001c06606203406305c0160b408d08b08e0b833d1a40ea33511309200003502e0160b408d08b08e33334a11333d00006305e0180600093780ca20e12300008d08c08e04207406e03200c04806305e01800f07506c03a06706003c1141c10ba0f11b121c0cc37821425f10422b00008d08c08e00c06305c01609730c1141b137521c30c00007606b06305c01604407507103f04d04b0360670640400fb24c24a22b2f10f034137230c3610f217e0d30be1ff2020e237200008d08c08e06305c01601c01b01503607506706404011437521c1f53720e20cf1bf21b0fa37200005d02f06806604d04408d08c08e1e52062b40be11434100005d06806604d08d,
0xe31ea2052043662302262460f023000008d08c08e06305c01604206003c06706404008108002402107406e0321143751df0ee0e31c10f30fa24321533f10233f00005d02f06806604d07807706905705001e03702d08d08c08e03604a04301606706404002101d00704208407d03c20a0e31e52060d32090d520136b1141bf3740fa1db1c10db09400004403002f00304c04502706c06a0020be2262f13651da36b00008002408504b08108806706404006f02207206b01e02a02600e00c00505d02f06804d06606203408d08c08e06c06a00203703602d02101d00708407d03c07103f07504203a03004c04502723826b2710c12660940e337221921e0fa0f50ef22922736b1e52061fc2b40d30970d21141da2011db0db1ff1d529d24c23236529d00007406e03201501400f04c04902b0190130100040b40f109223929d36c0b734932d29d00003a04e04d04204103705f02806406505e02703f03b03603402302101d00703002f00306306001a01501400f04c04902b0190130100040b4,
0xcd00008002408508104b26b2710c50c500001b1b921c33f00007606f04808808007507103f08407e03d0f92462450f836b00006605d02f01b07606f04807120a0e321c1e51b90d30f91bd1bd00005d02f06806604d02c02a01b24020a0e321c1e52061f60d336b24000005f05c00407606b04402c02a01b01508007c01907107001c08207f02b23033f0e31ec2f121c35c0f01f61f523724036d24000007c05f05c00408808007507103f01b01900e08407e03d1ee19335c2462452350f833f00006301608108808007103f04006408407e03d02101b01900e06706003c07406e03205f05c00407507c07a00509433f2303750c50e31931d32462450e20c20f80f321523510410235c1d51e20d30c500006b08808007103f08407e03d06404001b01902104e04d04204103706505f02806706003c04407500e00c00507606f0482f10a00f02662462450f80f30fa0c523521520520436a1040be1d51e10e10c500003a04e04d04204103706505e02703002f00308808007107606b0441df0ee,
0x5605104a04501806906805b1de1d50fc26516b0b60b834a11231b31a3191ad16b00003502e0160b40ea34a34a00001300400601908c08b08e03b03e0380100b434932d0b50b720b11216b34816b00005506305e04a04501806906805b30731b3191ad20b00006404d04b03402303703602d04c04902b1cb0c22021fb20136c1cb00005d02f06203406806604d04c04902b03703602d1e51fc2060d236c2011cb00007c07a00503002f00306c06a00204d04b03703602d04c04502724c24a36b20b2400c50ff0a02582261cb17e2f10d30d21da20220136522600008d08c08e06605d06706404007806900c03002f00307406f03306c06a00208808007107707505a0560510181140940cd1bd1e50c50d30ff10b2090a020b0fd2261071da0a226e27537720b00003502e01608007c0190e31df0943730c52630ff1cb09400001b08808007107406f0331b92000de09400001b08807108108002407206f0220cd0c51b933f2001fd0dd0cd0000360670640400420ff0cd0a01bf2f10fa0ee1c1,
0x10f1652f828e0000100b400208c08a08e06305e04a04501807e07b00d0a708708506828e2870ac10f2a52f92a316528e0000100b400206106305e0180a70c528e2870ac1272a524000001206206101506305e0180a70af15a2a50c500008d08a08e00206305e04a04501806108708506804e08407e03d0a71102f30ac2a528b2f912716513d2b319800001901c02c02b02801301b08003f08407e03d0a70b00b10b22e413513a1392b313500001901c0130100040b40b70b834932d34900008d08c08b08e0060120130100040b434a1131123180b50b632d31800005605104a04501805304706906805b01a01700805f05c0040b400e00c07c07a00507e07b00d31a3191a11ad31532f19719831831800006404d04b03402303703602d06505f0280c22021fb20136a20b16b16b00003002f0030971e017e09a12300002101d00706c06a00206505e0271db0ee1da36616b12316b00007606f04800e00c0050d30e11e120b00007706a04f07503c03900802302101401201c08c08b08e06305e,
0x2b0280131cb1231df1271ec21c1f61f536812700005d02f06203406604d07704f06c06a03703602d01d00708407d07503c03902302101400f08c08b05605104a04501806906805304705b05a04e05f05c0b401a01700808507c04600e00c00500200601201301000408d08a08e16b1e51fc2062b40d30d21de1da2011db0db1d50fc26521434934a3181131123070b631a3191ad1a11ac32f31519f1971351272400ac0ae0af2f32d411012700000200601301000408d08a08e0c51270ac0ae2f32d411012700006305e0180a70612a528b1271270000130100040b405502b05a04105805402a04a04506906805b08507c04600a00900606305e0180a706132d3073060b51aa1a33191ad19f13528e25c1982a528b24012730700000200601201301000408d08a08e0ac0ae0af2ee2d411019800006305e01807e07b00d0a708c08a08e07a05d08708506804a0440172a528b2a310f1531652f624000001206305e01807e07b0a708c08a08e08708506804804500d19824028e0af2a528b2a3,
0x5a03c03900800f00e00a08407e03d00601203102e0130100040b408c08b08d0a31b31b10fb0f924a21a24f0fc2e32601092d834c3470b50b630f32d11129d00008e08c08b08d03102e0040b422611311134730f34700004a0430160b405605101806906805b3343381ad22600004a04501801004e04603b06206101503d03800b0b435230a19e1a234734700006305c0160b408d08b08e33534c11334c00004203a03000a00900603c03900825e25c0fc21700006706404004e04d04204103707507103f04c04902b07206f02201c01b0150bb0e22052041ff37f0dd1f512700007c01902408807106706404006b01e07206f02207406e03204103f02c07a01c01b01505405300f08508104b08d08c08e08010c27729d2260fb2172372432460fa0ef0f50f124420d23e23a2660ff2711271142b40c41be0e333f20d00020a2b40e32b400006305c01603a03004e04d0423751df0ee0e31ea20522b0c400007408808007106305c0161270e30c41df20a1d620037512700002c02a01c01b015,
0x1901c02c08002b0280133180b00b10b212a2c731800006305e0a708d08a08e08708506804a0450182952a51101652dc31800003604206706404021821a0fa34900001901c08c08b08d03f01300403e0380100b403b0b70b830e11116f32d33121329d00003c03900808407e03d00f00e00a0fc10926030700006505e02706404000f04703602106706003c07707505a01901c01300408c08b08d03f03e0380100b437a29d0f30fa1b61b821821536b1042753073520b70b830e11116f3311b800008d08b08e04a04505605101806906805b34c2401133523531ad35200004a0430160b43341c924000000601201300408c08b08d03a03e0380100b40b50b630e11116a33130700003f04e03a03b03c03900800f00e00a08407e03d07a00c07606f04807707505a00601203102e00408c08b08d04a0430160b406905b08708506808607f0551bc1c31b529d2130fc2112600a41091b31b10fb0f924a24f2e334c2d83470b50b630f1113341ad1ae34229d00007a00c07606f048042077075,
0x7a34921b0fb0f01b329d00008008507606b04407508c08b06003c06704004a0430160100b402101208605105805402a06906805b04700803702f02600906401f02d01c06305e01808d08a08e06607807e07b00d03503201a07406f0330a708707a05d05304f0070770560500171b827727630729d3490fb1b31be1c60f024021b1131110f30fa34b30a1a92150b63563571a31ad1a135134d19a15115e1b40f231c1831220b12952a50c511010614a14b2a32ad2b115314d18a2da12200006305e01808d08a08e06102507e07b00d0a704c04902b0870850681222952a51101061440ad2a32eb16512200001902c02b02801308c08a08d0b00b22c72e410e1220000020060120b401301000403002f00307a00c08307e0330a70ac0ae0af0932bb1511221212b215100007e07b00d06100e06401f06305e0180a702d02c02401c01b02b02801331816b2962a31831441412a72a515e0b11252c715e00007e07b00d08d08a08e0610630180a706505e02702c3182962a31101442a52e10b216b,
0x7606f07707505a01901c02c01301008c08b08001b07b02704804300b00908207d02900a05f05c0040b408d08a08e04a04501806604d08708506906805b0860830590a712238a1bc1c329d0fc3072602772d937a0fb1b524a2181521b10f924f0b30b70b80b931d30e11117016d33b33016934021132f1ab1ad2a91b82b51102f91631651642b60b300004a04505605101806906805b2dc2dd1642b500001901c02c02b0280130a70b00b10b22a92a900000601203102e00408c08b08d03a00904a04301603e0380100b408708506906805b01902c05505202b02801305304f00708003f08407d03c0a72d834c3470b50b631d30f11116a1693343481ae1ad2b50b30b00b23462aa2c714d12a1292af0b300008d08a08e0560a704a04501806906805b0b31b82ad1102922dc1640b300004a04505605101806906805b2f92fa1642ad00001c06606203402e0160b403201a0590560350a705304f0070b11b815c29c2ad2b514d2b500006305e01808d08a08e2fb2de1101b800007507606b044,
0x1300403b03e0380100b40b70b80b92122771f61df1fd35c30e0e216f17035811311236e30721338a33117000002c02a01b02b02808c08b08e0130100040b40e321c1271f61d431f3071123431f600002c02a01b06402b02808108c08b08e0130100040b42120e321c3720bb1271f60c21d431f21930711234321200008102405f05c01300406706404003608003f08207f02b08d08b08e03b03e0380100b41df1fd35c27330e0e221817016f0fb2123581131b830721338a33121200007503f08407e03d08807108102408007c01907206f02202a02600c01c01501b02b02801326b26d1093071d10e32001fd1ee0d30dd1e31f51d037c1d00001271d11d100005f05c0130100040b408c08b08e37030e1121b800008d08c08e08807c01907206f02207406e03206706404002a02600c01c01b01505405300f01301000404c04902b08108002407507103f1141270e31df2001fd1ee0d30dd0d80e21e31f51f136e37f2170b326b26d3070b300003f04e03c03900800f00e06505e03a03600c,
0x19f3532952791ad1a33182a53512a314419f00003b07406e03206706003c05405300f00a04904301005908504701a01700801200308607f05506505e0270583071d42130d80f338a1f121135f0c316b17316c35615e34d0b61673593661851670000060120130100040b41a935615e0b50b630e16b00005605101806906805b05805402a07e07b00d3531ad1a315e35115e0000160b40a710629310600001301004c04902b07406e03205a04e03b05906706003c00a01205605101806906805b05304701a01700805f05c0040b400e00c00505803702f02607e07b00d12736e37f0d83072072130c30f321130a0b63531ad1a134d1681a931035619718519a35116b15119700008500c07e07b00d03702f02617316835635119a15e1511680000100b408504708202b08607f05501a01700806906805b05402a05803702f02606505e02700307e07b00d30a17316c35835934d1ad1a318519a36615116715e35130a00001901c02c08102405f05c06706404003f08008207f02b08d08c08b08e,
0x4b08107c07a00508d08b01901c02c04a0430160b402801308008202b08c08a08e06905b08708506801208607f0550b31d00c01df2001fd1ee35c0d30dd0e20c21e31f52180fb2372492192281701932401030fe0f21130b00b10b20a134b2c712a30110f19734c3521ad1ae0b63590b300006403c03900803602106008100f08407e03d0e321c0bb1271d40c20fc2182150fb0c02191ce1090c000008807108002405f05c00407206f02206706404003602a02600c08104b07c07a00508d08b08e04a0430160b406905b08708506808607f0550121df2001fd35c2730d30dd0e22181e30fb2492280fe1932400f21130a134b27834c1ad1ae1033523590b60fe00007707505a03c0390082751030fc1030000780770020250100040b40120560510180a70a606906805b01901c02b02801308207b0270a50802761971060ac0ad08f0a80a916719f3430b63532781ad0aa0ab31828628111527800000608507c0460560510270a60a506906805b05805402a06305e01807e07b00d0a70610b5,
0x7006204e02c08d08a08e06505e02706607806107406f0330a734b1c91111a930d35231b20f1951ad2493503590fa1991751a518812c0b22ff1102e114a14b1442b11c900005605101804f05405a03d03800b0b40a72a428b11f12612c29a12c0000060120130100040b40b50b634335200006305e01806906805b05605001702631b1951ad35020f17520f00000200601201301000408d08a08e0ac0ae0af2ee1102d60b300005605101804f08c08a08d0160a70b420f2a428b11f10e2932d520f00001902c08d08a08e06505e04c04502704f08708506808607b0510a70b00b22ff1102d62e12e02c511f1652a820f00003000906c07406e03220f20e2100f120e00008d08c08e06305e01803900803602106706003c07406e03207506c03a1141d41bb3630fc2182150f30f12331bb00005705004003901e07707505a0d30d50d42080d400006605d02f06906105405705001e0b320a2b40e321c2971e51f80d529700008807102405f05c00407206f02206704006402a02600c01b015036,
0x2c08d08a08e0b22ff2a21102a200006305c03502e0160b433533319533300001901c01301008d08b08e03102e05f05c0040b40b70b834311332e32f19514400003604203a0300670640403641442182320fa36400008102408808007106704006407403300c08d08c08e07606f04808607707505a0fb2432460fa1520c20f61b11140e10d120814400008102408808007106704006405e01f07403300c08d08c08e07606f04808607707505a3500fb2432460fa1523640f61b11140e10d120836400003606706404004224a21817e0fa1c135000004508604a04301604203a03007706a04f03c03900808407e03d07206f02206502806305e01802f07c07a00501901c01301008d08b08e03102e05f05c0040b41bb3760d137425e2171de0fc1090dd20b37e20e3630a11b20fb2280b31c90b70b834311332e32f1951c900008d08b08e06305c03502e0160b41c91133353331951c900004a0430160b408c08b08206301806906805b08508104b05605001708607f05506706404005d00c026,
0x9f2722660ff26f2700bb0d41e51e41e00e22052642432460fa1520c20f611422b1b12160cc26400004c04502704203a03003c03900806505f02800e00c00506305e01807707505a04805405300f08608007108108806706404007406f0331bb37925e2170fc37e20e20b1e13630a12080cc2640d126e21921e0fa0f60c426400007a00108101d08807906a07206b01e21f2232240ef22400006807806903602d06605d03702602f00306706404004e04d04c04502708606c00204203a03007707505a03c03900808407e03d06f02206305e01807a00108101d08807906a07206b01e27725a2742660ff27626f0bb0d41e51e41e00e22053641bb3790d125425e2172080fc1090dd20b20e3503630fb2d521f2232240ef27400000c07c07a00507406f03308e08b04a04506305e06906805b08208607f05506101507807006205605101808c08a08d04f03502e0160b40a71c90a11b12280f60b31443331131113522d031931b1a91951ad30d3591a21a52a228b2a410e11f2d529c1282d5000,
0xb535219633c18e35910e2dc2912de1631591562ab33c00004a04506305e05605101806906805b2c02c22c11643590002262bf2bf00000200601203502e0160b40a70130100040ac0ae0af29c28f2ee12e12e00006206101508607f0551901a235919000005605108c08a08d05404804506305e01807e07b00d0a70870850682a429010e1362bf2c22a31652bf00003502e06305c0160b431231419531200006706003c07406e03206c03a07507206f02200c0da0d81eb1c509b09c0f51b109d09d00008d08c08e06301605f05c0040810800240c436111437537026b3070c400003b01907507103f08d08c08e05f05c00408108002436b23624535c1140c437026b3070c400002f04207a07900106003c06706404002101d0070e327426422b0ff10b25920c21a2530a00f30fa22120c00003702d04d04b03606706404002f26f2702180bb0fa1520d43621b222b00002d04b03606605d03702603002f00304e04d04208102408808007106704006407406f03308d08c08e00c01b0480fb224,
0x2ff2e411016100006305c01608c01301000401501200902302101404003d07403307707505a07206f02200f01902c08d08a08e07306d06505f02807836111436e09d1f01e81f20dc0de09b1c52080f52141361610b00b22ff1102e82e714b2e800001901c02c01301008d08b08e05f05c0040b407306d0280780b70b80b934311332f33e19613600008b06305c04a04301606905b08708506804704e05605101805a05408c08a08d03800b0b408407e03d0a702201f00d08107901d3121113353341951ad1ae19012e33c16c1711612262902a413e13610e29a2b32be14e16100000608e08c08a08d06305e05605101806805b07807706906105402201f00d07406f0330a706606203403703602d04c04902b0b53521962ab11010e2c22c116416615b2be2b115c16130016100004a04501a06305e01806806604d05b05304704600a0590520310a72dc2912de1631591562ab2ab00000607807206d02002108c08a08d04a04501a06305e01806806604d05b05304704600a0590520310a72bf,
0x1e41e02053792400000670640400fa15219800007a0971b31b300006703c03900804203a03007c00507807706908407e03b01907507103f01c01b01508e07a00c01301004a04301601200902302101404003d02208c08b08d05b05a04e05f05c0040b400606502706405e01f03703602d24c24a21834922b0fa0fc2321520971e20c42772761093072e836b23624521623e35c1361981141b309d1b131236e3741e81f20dc1112071612ba21419532f0b533a3391a834900004c04502702503502e0160b40a706603606405e01f09b2e02140ad29c14a1482df21400003502e0160b40a702506505e08207b02708708506809b29c0ad2e12e216509b00006806604d04b03606405e01f1631622df09b00004a04301604c0450270252f22e00ad21400008e08c08a08d05606305e01801606105406906805b02201f00d04a04401700202508101d08207b0270a507a07900111010e2ba2c22b915b1640ad08f2be2f60a80a914e0902811172ba00001901c02c02b02801308d08a08e0b00b10b2,
0x26f2703490fb3611141b31982492432191c00f01030d40e21c71e20dd1e321627a2102330f321510526d3742052070d83771b421900001901c02c08e08c08a08d01301000401501400f07406e03203002f00304e04d04204c0450270a12400b70b80b931d2a927a11010e2b936e1f00d81e020537927a00003f03b01907504a04505605101801606706003c05b05304702502108207b02701a01700807a07900130726221b2f92fa2b90f31590ad2152fd2f414c2b900004a04506305e01806905b08708506808605107705a07800202508207b02707906a0730a70a60a507506c03a08808007103e0380100b408d08b08e2dc2de1641652b51fa2fe24f0ad08f14b38a0a80a927928111a27a19c1a733135611327a00005f00406305c01603f03b01937037530726221600006301601908108002405f05c00407c07a00536123724335c1981e209736100008e08504b08002408106706404008c08b08d03702603002f00304e04d04204c0450271141b30a11982492431c02400d40e2111312,
0x1df21e0e321e00008508104b08808707807606b0442492520f025200006806604d03703602d07606b04408808508104b21824d24710c0f021e2713743410ee21e00003c03900804b04702107606b04408808707808403602d04103704203a03008207b0270ec23c0f02520fb0c62472041ea3670c600006105d00c22a22c22a00004003901e1520ed0ed00003402303702d04d04b0360f309f20d2722660ff26926f27029721920d00006706404004203a0300010962240f31df0fb0fa1980e324a2320981af17e0f300009f20d20d00002d02506706004203a03007e03d08407d03c05405300f02101d00706605d02f05705001e0962242222211df0fb0f30e32323740e00db0ee1f11db1e50d50f300004103704203a03008207b0271c12041ea36737400003702d03608d08c08e08504b08002408107606b04406404008807c07a00507206f02202a02600c06c03a06706002108407d03c07507103f04a04301604d04205b05a04e07406e03205605101800920c1df20a09609f2722660ff,
0x7103c03900802301402108d08c08e03501603f03b01903102e00421b2450fc26521521e37420a0cf3673361143731ed36f0a30a433600007507103b08102404107206f02207406e03201501400f04903102e00408d08c08b08e01004a0430160b401208207b02705605101805304705b05a04e05805402a01a01700803702f02601901c02c02b02801303f08001b08407e03d0a71b81ff1ed1fd1fe0d30dd0d81f01f135a35f2e30a434a36f1131123033340b61a933b2263381a11ac1a333619a1512a50b00b10b22c712912a1252b333600006305e0180a708d08a08e2a52901102cc2ad2a500006305c04a04308108804e04603b07206f02207406e03201501400f01301000408d08c08b08e0160b43753601d31d61ef0dd0d81f035a0a41b834a1131123041b800001901c0130100040b40b70b83431b81b800004103703a03004e04d04204c0450271c12041ea20536536700006003c0640400670210da0e20cf1cf0cf00008407d03c0640400670210e33743410db0e20cf1cf374000,
0x200601201301000408d08a08e0ac0ae0af2f32d41102340000060120130100040b40b50b632d0c600006305e0182ad2fb2ad00006006305e01805304f00708600f0ca3781dc21c0c71b633600002101d00707d03c08407e03d0660690610540861e30962211df0f40e33670ee0e01c21f80c726e00007803608808007108508104b03c03900808407e03d02100e00a04203a03008d08c08e06305e01806000f09f0a00a12660ff21d21810c26e2713360ec0f82152340a321b3411e31df0ee0c61ea1143780ca21c1b61e300008d08c08e06301605f05c0041e30c61143753701ec1e300008d08c08e08108806706404007206f02202a02600c03002f00304e04d04204c0450271ee1141d31d60d40e20dd1e31e02053651e300006301605f05c00408007c0193753701ee1ee00003502e01605f05c00408007c0190e31df20a1e13733701ee21b00008d08c08e08108807206f02207406e03202a02600e00c00501501400f02b0280131141d31d60d40dd0d81e31e11f03681e1000075,
0x6d02005a05407406f03303d03800b0b40a706604106505e0271a61a732217216e2b129a18714935514900008607b08108002405705101f0a702d06505e04c0450270870850682a81a62a61473553541ae2a800008d08b06305e04a04501806905b06806604d08208607f05506101507807006208c08a08e34a1131120c631b3191ad1a91ab3083421a21a51262343742ad10f30800001901c02c02b02801308d08a08e00203000906c03102e0040b407406e0320a704704600a0b00b10b22e411021e1371260ac1321311332992ae19d12600006505e02702d07e00d08607b0510a70542fc19213f2a32a812612600008102408808007107206f02205705101f0a705415f1602b02a612613f00007806606107406f0330a713f13c1372b113700006505f07306d0280782ca2cb13f21e00001901c0130100040b40b70b832d34400008d08b08e01903102e05f05c0040b406611334a0b734434518734500001901c0130100040b40c63650b70b832d3740000180a708c08b08e34a28b112365,
0x3d02208002408106305c01621826e10c23322026b2712550ec0f80a022e21526632d0fc21034517b1792752ad1103682b10e00dc1df20a1fd1d337525500007707505b05a04e07606f0482082070e12b100005300f05805402a06703c06007707505a04e03b08d08c08a08e06e03202b02801303002f00301c06305e04301604a04501801b06905b06604d08708506808607f05506101507807006207406f0330a71f81f11f70da0ca2082071cd11410f0d30d83681e02ae1f52c23602c017d1641631652ed15a15d2b136800004103703a04e04207502b07606f04803603402301b01901c02c08b08d08c08a08e06305e04a04501806905b06604d08708506808607f05508206101507807006200906c03006d03107406e0320a704704600a1df0ee2041ea2053361141d50c736d0e120b1fb1f53080b70b80b934431d2a91132ad11010f2c52c22c01641631652ed2b715a15d14917817b1792ac2ae1562ae00008202707e07b00d0a70542a814931e2a316e149000081024088080071072,
0x4103f02c06505f0281dc0f320d09f3853611f81f11f70da2082070d30d820b2031ba0fb2432462370ed0fa0f51b124436a0d800000c05424c24a36b2301b11ba0a00e51ba00001b01900e05f05c0040542030fb24c2f136b0a02350e535c1ba20300008102408807108007c01907206f02205f05c00400c2432462370ed0f535c1b120300008407e04003d02208002406706003c02302101408508104b2b10e00dc1df20a2031fd0da1f21ca24c0fb2493610ed1b336100001c01501b01900e04904305f05c08c08b08d0130100040b407c07a00500a00900636b23e23535f32d38211130e1e21e71ca0970990a10a31ca00006203406806604d03703602d07606b04407807706902101d06c06a00205304f00708407d03c22a0ed2520fb24224d2470f02512550e50a00962212201df1dc0f40e30db3671dc00009f0a00a000004405008508104b2660e40e52711030e500003603a06a00208504b07901d00a0090060210130100040b403c03900806c03007707505a08d08a08e08407e040,
0x4901004a04306305c0160b408506905b06806604d0fb2432462371b30fa0f50f13820e30e02441bc23e1ea2052040c611137108309e1cc1cd10426538317c3133141891ad1ab2b62b600009c09e09e00003b00506706003c00a0090060810800241cd1c810430725c26b2b62b600001901c02c02b02801308c08a08d0b00b10b23462e42c510e08300008c08a08e04a04506305e01806905b06604d0870850680860830590a735910f2f92fb1641631652b62b600002c01b08008207d02904804300b0b40470b917d18232731117c17c00004804300b06305c01601b01900e37137526137100000a03b06706003c1cc1cd1041cc00008508104d04b03627127010c27000000c1b109720700008102408807107c01907206f02201c01b0150130100040b408c08b08d08008207f02b1c10fb2432462370f523e32d1111823291bf0000360420670640401bf1c10fa1c100006906105300f05805402a06003c07707505b05a04e07406e03208102408807108007c01906706404007206f02200c,
0x1906404007206f02206e03205f05c00404103f01c01b01505405300f08c08b08d03607407506706003c02302101404904301002c1e51fc0d41c11db0fb2432462370fa0f50f138224423e23a0c61111941d20e91d51042653833171890b905819400004c04902b08535d32818918900008607f05505001107a32a31717731700002b02805505201302c31f3200b905832000004800e00c0052b40cc25719400003607405908108002407506706003c05800a00900605306505e02701a0170080031d210c0e90e826b1d534a10419425c18f38931517405800006605d02f09730e20a1e50e330e0000440810800241980a00e424324c0fb19800007406f03301c01501b01900e07c07a00504904308c08b08d0230210140130100040b406007006c0120971b02b624c2f136b0e30de23e2351e20c638311126530e0e61e909e30e00008102408807108007c01906404007206f02207406e03205f00408407e03d02c03f01c01b01503a03004e04204103708c08b08d03b06706003c023021014,
0x30e1df0e30e01ea20520421c0e11940e91b20fb2432462370fa0f50f138224423e23a08335910e1570cc25726126026637810425f21c00008c08a08e06706003c02302101400f00e00900608407e03d08108002404a04506305e01806604d08708506906805b05905203104700a04e04603b00202508207b02707a00108807906a06e06b00801905304f0070560500170a510f25d10426526025c10926b2f92fb1631651642e91561572ef0ad08f12011d0a80a928111711a09127d0aa11827e15700003a00603f03b01907507406e03225d2621d51d42ad10226725d00001003d03800b0620610152d12ef15a2ef00003603401d00708102408807108007c01906404007206f02207406e03205f05c00404103f01c01b01505405300f08c08b08d03b06706003c02302101404904301002c0d41fb1c11db0fb2432462370fa0f50f138224423e23a0c61113170e93201cd1042653831890b90580e900004404800e00c0050c80cc2570e900005d02f06606203401d00708102408807108007c,
0xbf0ce0c71e02ae1e237835a1fd2001f50dd1fd00004d04b06606203403702d07606b04403608d08c08e07807706908108002403a06c08407e03d03c03900806000f02100906706404007206f02206305e01807507103f1b922a0ed0a02522660fb2482422470e40f021811425110c2b426e26b2332100f80ec2150ca1b61b71b40e20dd3781ff1b400002a01c01501900e00c01b08c08b08d07704f06c06a00203404d04b03600702d02501d08407d08808007107406e03205405300f07506706003c02302101404904301002c20d38519821c23723f23e2352070d91b11b90c61df0d30d41110e31de1da1fb2021db1dd0db1c10fb2463170f123a2582660ba1d51042653831890b90581b900007c07a00525810c25925800007406f03308808007136b24c0fb0f624623700008407e03d03004e04d04203707602f08102408807108007c06404007206f02207406e03205f05c00404103f02c01c01505405308c08a08d04800c00501b01900f00e00a06305e01806706003c07506c03a361,
0x31705831700006400702d02501d03004e04d04205f06505e02703603403b00303a07706a04f06706003c08108002402302101400a0090060380100b408b01a01700801901c02c02b02801300103f08c08a08e03e0390110c21cb1df0ee1db1dd0e31ea20536a3661d21fb20b1ed1cd17417a17810c1de10426b26525c3481121890b931513d0b00b10b23462e42c511d13910f2f517400008c08a08e04a04501804e04700103c0390080a735910f1572f92f313d13411d2a013d00005f05c00407c07a00509712335c0e31e21cb0001cb0e31df19319300008708506804422a2500e425000004406806604d2b41fd0bc22a0ed0e425224d0fb1fd00004d04b06606203403702d03607606b04407806903a06c08407e03d03900800a00900602106706003c08d08b08e07707505a02c05005908603002f00307c07a00506305e01801301000408102408808007101c01b01507206f02220d22a0ed2520fb2482422472180f010c25126b26e2332100f80ec22e2150c610411327534a0b92a90d8,
0x8605008c08a08e07c07a00508108805505201306706404007206f02203002f00304e04d04201c01b0152582661fd35c20d22a0ed2520fb21824224d24710c0f026b2511e32332100ec22e2150c610411327534a0b92a90d82ad0c70bf10f20a1e21d31d61e13690e20dd1e02051f535936900006806604d04431735c22a24d0e435c00001900e01c01b01504904301002101403603402306706003c07c07a00505f05c00438524c23723519823e38326526910410c1743620e31df20a1e235c35c00007508802101d00708407d03c0d30d40971d51d61db0db17400000e08807102c02a01c01b01506404007406e03205405300f05d02f06203406806604d07704f06c06a00203703602d01d00705505201308407d01903b08108002406706003c02302101408c08b08e03e0380100b403f0fb25038523724323524619823f23e0fa0c60f123a19317420a0e31231e51fc2060d30d41de1da1d22011db36910c0db1ed1cd26b10426531718911234a34818031700002c08c08b08e0b934a112,
0x140da0e235e1f20da00004e04d04207504901007606f0480430b403602301400f01c01b04704600a06306001a06603406101507807006206906805b07306e02905605101836709f08c08a08e2051d535f0e130520b1fb1f01f51a919d3251a41a21a51ad32631a1262342ad36510f12600036703907506c03a0d30990bd1eb09900009f04904303e0380103670b404e04603b1e333233119e1e300036709f09f00006804d07606b04402d02502101d00707807706906c06a00207e03d08407d03c05405300f0660860962240f31df0fb22a0e324d0ed0f02222212512200f43670e00ee0db1f11c20c736700009f1b43690bf22a20d3850d92370bf0000ed0a01e320d3851980bf00006203406806604d03702d07606b04403607807706908108002407506c03a03c0390080130100040b400a0090062520fb24224d2470e40f021825110c1e326b2333450ec32d22e1e300006203406806603703602d07606b04408002407806903a06c03900800a00900602106003c08d08b07707505a02c,
0x9f3671141e12ae0992a91e100020a3410e334100006305c01609f03b01907507103f01301000436702402301c01b01507206f0220da2a93751ed1ff35a1f91f50dd2a900007503b03702603002f00304e04d04207604801400f01c0430160130100040b408b02c02407101b08d08c08a08e04a04506301809f36708708506906805b06608607f05506505e02706101507807006207206f0220a702d04b04702107306e0291d51cd35a1e11e41e02050e11f01f536012618d32d31d11336934a0b917f18117d2a92ad11010f3592c02c23681651641872ed35515a15d2b01471582cd2a900001909f08d08b08e03b03e0380103670b40b734a11318d33118d00001201c09f08d08b08e0b60b834a1131261260000e31e11e100036709f08d08c08e03702603002f00304e04d04234521b0c63443412ae34a1e33701140990da1e41e020512634400006301605f05c00409f3753701ee1ec37000008c08b08e0750043670b41121d512620b30212600006003c06706404003e038010367023021,
0x6305e01806604d08708506906805b03502e0160a708607b0510b409f22a36731d34334611237b3812c02c216316516429c2fe3802fe00008e08c08a08d22a09f03502e01636710f10e1282d738100002c07107306d0280b919132437b00007206f02207406e03201501400f0f50f12390f500004203a03025e37b25e00004904322a07c07a0050ed01301000409f20d36738324c0fb2283813072172bd1df0e337b0c92bd0000ed22a09f20d36709737b1b32bd2bd00003702603002f00308207b0270e31d41e41e037b37b00022a20d20d0000ed22a22a00036709f0780770690ed0a02660ff2700dd20d1981d83852760ed00006203406806604d03702d07606b04406903607803a06c08108002408407e03900800a00900606703c07705a06006305c01609f00f02104003d07206f02207507103f2520fb24224d2470f00e425121826e21d10c23321026b0f80ec22e2151042753443411e10ca2ae3752a91b61b70dc0dd1ff0dd00009f3671df2ae0e32ae0000992a92a900008d08c08e,
0x1111a42fe0b531b3191ae1ab1ad19e31a2d328c0ae0af2ee29b15515429c1a400006305e04a04506203408708506906805b05605101820d22a36700601201301000409f03502e0160b40a706603606405f0200b631b3191a41ae1ad31a2d328c0ae0af2ee15529c14a1482c81a400008104b08808007106c03a07501c08c08b08d06305e04a04506203408708506906805b05605101820d22a36700601201301000409f03502e0160b40a706603606405f02024e2490c20f52462331c538620b1d11880b60b833311131b3191a41ae1ad31a2d328c0ae0af2ee15529c14a1482c818800002c07107306d0280b21462cb15500001908c08b08d06305e04a04508708506604d06906805b04e05605101809f20d22a36700601203e03801004203007506c03a03502e0160b40a707306d02802c2fe0b50b733311131b3191ae1ab1ad18831a2d328c0ae0af29b15415529c2cb0b218800001807b0a701908102408808007107206d02028b28c0b015f1602c928c00001301000408c08b08e04a045,
0x280a51d137b33311115511c0ac0ad08f2c511d0a80a910e2de2dd2b514f16415b2492802db14e28111711a11b28209115500000601211c0b50b634611c00006305e04a04501806806604d31b31911c1ab11c00001908c08a08e0b02ff10f15515500003502e0160b40180a700601203001301000409f38129c28b0ae0af1402ee11c00001301000409f03502e0160b40a704a04506305e01806806604d34331d3462b838129c2c02c216334600001901c01301000409f0b408c08b08e0b70b834311237b37b00004c04502737911c1a41a400022a02f0ed3621b236200007c07a0050ed08808007107705a22a04a04301609f20d3670750fb22818823b24624f2313841c51d11a41a400007406e0320230210140f10f523b23b00007604800c0ed07406f03307705a07506c03a01901c20b0e11b136b0f624f2331a40b70b82fe1a400008c08b08d06305e04a04508708506604d06906805b04e04603b05605101820d22a36700601201300409f03e03801004203a03003502e0160b40a7333,
0x9f22a03003502e0160b40a70ae0af2ee19b14029c19b00001901c02c01301009f08c08b08d05f05c22a03102e0043670b40b70b80b934319611132f32e19532f00007306d06505f02807832432319619600001901c02c01301000409f0b408c08b08e07306d06505f0280781551d12f72930b70b80b934311232432319629300022a36708c08b08d33329311129300000200108e08c08a08d05605004a04401706305e01822a06906805b0ac2c511d10f10e2f72f62de1642f700000601201301000436709f22a03003502e0160b40a73812930ae0af2ee19b14029c29300004a04309f03502e0160b40a706806604d04b03606405e01f37b2932f22b829c1631622c329300036709f22a03502e0160b40a706603606405e01f19b29c14a1482c337b00001902c08c08a08e07306d06505f0280780b00b22ff10f2cb2ca14b1d100036708b00202508c08a08d06305e22a05605101807704f06805b06906105404b04c04502201f00d08101d08207b02707a00108807906a08507c04607306d,
0x24f0e325e0bb1e41e01053070e22051c51a420b0e132f27c2072d01ce1d109c3810ac0ad2c510e10f2dd2de16414d3002ea15c2de00022a36720d09f0b42d238119b37b38100003004e04d04204103707c07a00508808007107705a06c03a09f20d07507606f04800c0ed08608b01902c22a36708c08a08d07306d06505f0280781df0ee0e31ea2052040bb0c90e725e3073620fb23b22824624f23324b1c520b0e11b11a42931270d132f33311128b0b00b22ff2792d610e2cb2ca14b12700000104f00202508c08a08d05903106604203606505f02822a0570520200270a70a60a500609f0ac08f2c511d11f0a80a910e2e914a12b1482e72e52a12790b53521962790000260ed04102d04003901e0a71751841832a12a100000204f08c08a08d05605101828b0ac2c511f10e2dd28b00004a04506305e01806806604d09f03003502e0160b40a719b2d72c02c228b16335218b29c28b00008c08a08d06305e01803502e01606622a36709f10e2de2d714a1282d7000006012013010004367,
0x24124c24a2f13880e325f2171b31e229410509d24f0f923e2271b12393840de1d01f20e21eb0731950b02ff1431451462e610e2c82be14a0ac2bc1d000001901c02c01301009f07107306d02808c08b08d03102e0040b40b70b80b934319133e11130f2b807300008b06305c22a04a04308708506906805b36703502e0160b40a708c08a08d03404202f0ed03e0390113121113353341951ae1ad1902c219b28f29c10e13813b13037b2f519500000202508c08a08d06305e0180ac0ad2e010e2c215b2c200002301402101301000409f1f21cf36e1f200036709f22a05605101804b02104e04706906105405304f00705a02201f00d08407d03c0a708107901d1c433c2c11f317116c15b14d13e2be2af14e15b00004c04502722a2e009b2e000007c07a00508808007107705a03702603002f00308407d03c06706404004e04d04207507606f04809f0b400f3670ed00202508d08c08a08e05605106305e01822a06906805b05304f00704c04902b03503201a0660620340fb23b2281b3246,
0x1901c0130100040b40a70bc1cb0c21df0ee1dd0e320536a1ea1d21fb20b1ed1cd36610c0e81de0fc26b25c2f01202f310f3590ae0af2d413112f0930950b70b829836a00009f01a0170080a708c08b08e05300a0560510180b434a29f11218f18c31a09509500000202508c08a08e06305e04a04501808708506808207b02707a00108101d08807906a07206b01e0a50ac0ad08f2c511e1200a80a910f2fb2f916528111711911a09027f12000001901c02c02801308003f07f02b08c08a08e03801009f03e03901100202507a07900108207b0270a50b00b10b22e413a1392ce10f2f02f50ac08f0900a80a91172812f000006606203403703602d0ed09f36720d22a04103f02c27710c25926a26f2661032bd38a1270970e71d034e0e312324b2442bd00003603402322a04c04502707c07a08407d03c07705a07604801c00e00500c0ed01501400f04a04301609f20d36707406f03306704007506c03a01901b02407107206d08c08a08d06405f02002201f00d06600203102e0041b02de,
0x9a1df0ee0e333f1c30bb3780760d42081570ae0af12f2d436110e1df00036720d09f08c08a08d35915710e1570000060120130100043670090030ed0b401a0170080a70ae0af2d413112f09329f0c634f12f0003670ed09709a09a00004e07707505a08d08c08b08e09f04a04401703102e0043670b404704600a1c30761d520830731b1111120ea34f32e19d34f0003670090c61780c600005920d08108002407505a03c03900800a00904e03f04a04501808a09f08c08b08e0160b40a707706a04f00601210c0e826b2752f30fc0cf25c1c31bc37610f36134a1122893650761de31b0b50b631d31d00006305e04a04505605101806906805b31b31931a1ad31b00007606f04800c0ed0d30e11b107600009f0060123673650b50b60bf36500001901c36720d09f22a07707505a00c0ed0b70b831d3593612081b10d336100006402d02501d04e04d05f02804203a03003603402303f03b06505e02722a05920d07706a04f03c03900808108002400a09f08c08a08e0060123670090030ed,
0x201901c38324c24e0fb2432460fa0f136a07e1c31bc1eb0762080cc1d530726b1d60e320410e0ac1df0b219e0b70b808338300008d08c08b08e05c22a01020d04a04301609f06206101503102e0043670b408708506804e04603b31b11111232c32b0ea34b1a232e1ae13519e19e0000060120b50b60830b200001901c02c02b02801308c08a08d08008207b0273590b00b10b22e410e13a2c610e00008c08a08d0020251df3590ad08f10e0a80a907c35900004400c0ed04801b01900f00e00a06305e01806706003c07506c03a0c81b10cc26126037810425f0cc00007508c08a08e03c03900800a00900608108002406305e04a04501808708506604d06906805b08207b02705905203107a07900101907c0170a51d510f0fc30725c26b2fb2f91651631642812e91170900910aa11627b07c0003670ed08407e03d0ee2071b30e007e00004e07506c03a1c31eb0761eb00003703602d09f06502722a20d04e06305e01807707505a00601201301000436708c08a08d31d26f0eb217389,
0x202508207b02707a00108101d08807906a07206b01e0a510f2fb2f92f312d1650ad08f11e0a80a928111711911a09027f10f00000208a09f08c08b08e0060120130100040b40a70ac0ae0af2f310f05a34a1122cf0b50b62980b600005605104a04501806906805b01a01700806305c0160a70530b408607f05508707a05d31a31918f1ad28d31529e1420932cf1532cf00001901c0130100040b40a70b70b829805a00001900e02c02a01b01509f02101402401c03603402306706003c05405300f07707505a05920d0ed36722a2bd38523723523f23e0d92582663832652682690e610410c23a2750e824c3732301cb06000006004402f0ed03502e01609f06c06a0021b10ca0ce0760c82001b20cc3731da37300004b02105b05304705902f0ed1f31f40d40ce1b20ce00004408808007102f0ed0760c82001b20e320000036700c02f0ed07406f0330881741b11b20e30de1d61b100004904301009f20d36707106706404022a07406e03204e03f07705a075081080024088042041037,
0x4030705f05c0040060050030ff06305e01822a09f20d3672580ed04103f02c10b3820d92252370a238722d26c0670000ff2582580003070ff0ff00005d02f06203406806604d07807706903702d06c06a00201d00708407d03f00e02a01b0150ed09f08807106706404007406e03207503605405300f03c03900805920d02302101400a00900608108002401901c02c22a36727006020a0e31e51fc2060d30d40972092011da1db0db1ff26a38524c2372351c123f23e0d90fb2582432462662b40fa0f11d51d223a0fc3070e826525c26b2f00b610f3650b70b80b91bf30700006606203403703602d27710c26a26f0bb26a00001900e02a01b0150ed04c04906706404022a07503603c03900805920d02302101400a00900608102436701c02c08003f03e03801009f0b408207f02b08c08b08e38523723523f23e0d936c36d25824c24e2432662b40fa1d51d20fc3070e826525c26b2f00b610f3653740b80b918218034832911224c00008c08a08e06305e04a04501809f078087085068,
0x27725a10c27700006605d02f0ff06725a25a000067277277000067064]

theorem ψ8 : ∀ v, v < 24 → (Tm 0x2cd).testBit v = true → v < 4 ∨ (7 ≤ v ∧ (0x2cd : Nat).testBit (v - 7) = true) := by decide
theorem ψ9 : ∀ v, v < 24 → (Rm 0x2cd).testBit v = true → 4 ≤ v ∧ ¬ (7 ≤ v ∧ (0x2cd : Nat).testBit (v - 7) = true) := by decide
def ρ8 : δ9 0x2cd γ8 β8 β9 γ9 = true := by decide +kernel
def ρ9 : β3 12 12 4095 255 594 119 (γ5 θ7 γ8 β8 β9 γ9) (γ2 γ8 β8 β9 γ9) η9 = true := by
  decide +kernel

-- params: depth 12 tokBits 12 tokMask 4095 perChunkM1 255 steps 2407 chainFuel 64 nfixed 1179
def α1 : Nat := 0x800000008000000080008080b000000000000000000000010000000000000001000000000000000100010102e000000000000000000000000000000000000000000000000000000000002022c00000000000000000000000000000000000000000000040000000400000004580003fffffffffffffffffffffffffffffffffff
def ο : List Nat := [0x7,0xb,0xd,0x182,0x882,0x502,0x20102,0xc02,0x2802,0x22002,0x184,0x884,0x504,0x20104,0xc04,0x2804,0x22004,0x188,0x888,0x508,0x20108,0xc08,0x2808,0x22008]
def ν : List Nat := [0x84030,0x104030,0x204030,0x48030,0x208030,0x408030,0x210030,0x410030,0x240030,0x840030,0x480030,0x900030,0x84050,0x104050,0x408050,0x210050,0x410050,0x240050,0x840050,0x480050,0x9210,0x81210,0x84210,0x104210,0x204210,0x108210,0x90210,0x210210,0x810210,0x49010,0x409010,0x841010,0x481010,0x248010,0x490010,0x84060,0x104060,0x204060,0x48060,0x210060,0x410060,0x810060,0x240060,0x840060,0x480060,0x900060,0x9220,0x81220,0x801220,0x104220,0x204220,0x108220,0x208220,0x210220,0x900220,0x49020,0x409020,0x841020,0x481020,0x248020,0x490020,0x84240,0x104240,0x204240,0x90240,0x210240,0x810240,0x49040,0x409040,0x841040,0x481040,0x248040,0x490040]
def ξ : List Nat := [0x33,0x53,0x63,0x35,0x55,0x65,0x39,0x59,0x69,0x71,0x292,0x8092,0x10092,0x100092,0x800092,0xa12,0x40212,0x5012,0x44012,0x88012,0xc0012,0x500012,0x322,0x1122,0x200122,0x800122,0x622,0xa22,0x2222,0x20222,0x40222,0x400222,0x1422,0x800422,0x3022,0x101022,0xa022,0x44022,0x404022,0x110022,0x220022,0xc0022,0x180022,0x500022,0xc00022,0x642,0xa42,0x20242,0x40242,0x400242,0x1442,0x800442,0x8842,0x80842,0x3042,0x11042,0x101042,0xa042,0x202042,0x44042,0x404042,0x808042,0x30042,0x50042,0x110042,0x220042,0xc0042,0x180042,0x280042,0x500042,0xa00042,0xc00042,0x400282,0x18082,0x808082,0x110082,0x500082,0xc00082,0x11102,0xa00102,0x402202,0x60202,0x440202,0x44402,0x804402,0xc0402,0x880402,0x101802,0x180802,0x111002,0xe002,0x406002,0x602002,0x1c002,0x54002,0x444002,0xc04002,0x38002,0x70002,0x150002,0xe0002,0x2a0002,0x1c0002,0x540002,0x380002,0xa80002,0x700002,0xe00002,0x294,0x8094,0x10094,0x100094,0x800094,0x1114,0x20214,0x40214,0x44014,0xc0014,0x800124,0x1424,0x80424,0x1824,0xa024,0x808024,0x30024,0x220024,0xc00024,0x644,0xa44,0x20244,0x1444,0x80444,0x800444,0x80844,0x30044,0x220044,0xc00044,0x400284,0x18084,0x808084,0x500084,0xc00084,0x11104,0x60204,0x440204,0x5404,0x44404,0x804404,0xc0404,0x180804,0x7004,0xe004,0x406004,0x54004,0x444004,0xc04004,0xa8004,0x70004,0xe0004,0x2a0004,0x1c0004,0x540004,0x380004,0x700004,0x800118,0x5018,0x44018,0x328,0x10128,0x800128,0x100828,0x220028,0x500028,0xc00028,0x3048,0x201048,0x220048,0xc00088,0x5408,0x44408,0xc0408,0x880408,0x180808,0x7008,0xe008,0x406008,0x602008,0x80c008,0x444008,0xc04008,0x888008,0xe0008,0x2a0008,0x1c0008,0x540008,0x700008,0xe00008,0x2b0,0x330,0x630,0xa30,0x2230,0x20230,0x40230,0x400230,0x5030,0x11030,0x101030,0x201030,0xc030,0x88030,0x180030,0x280030,0x650,0xa50,0x2250,0x20250,0x40250,0x400250,0x5050,0x11050,0x101050,0x201050,0x88050,0x280050,0x390,0x10190,0x800190,0xa90,0x400290,0x8890,0x100890,0x18090,0x808090,0x110090,0xc00090,0x710,0x20310,0x11110,0x201110,0xa00110,0xe10,0x40610,0x2a10,0x22210,0x402210,0x60210,0x440210,0x1c10,0x80c10,0x5410,0x804410,0xc0410,0x880410,0x101810,0x88810,0x7010,0x203010,0x15010,0x111010,0x301010,0xe010,0x406010,0x1c010,0x80c010,0x54010,0x444010,0xc04010,0x38010,0xa8010,0x888010,0x150010,0x2a0010,0x1c0010,0x540010,0x380010,0xa80010,0x700010,0xe00010,0x360,0x660,0xa60,0x2260,0x20260,0x40260,0x400260,0x5060,0x11060,0x201060,0xc060,0x18060,0x88060,0x808060,0xaa0,0x4002a0,0x720,0x20320,0x11120,0x201120,0xa00120,0xe20,0x40620,0x2a20,0x22220,0x402220,0x60220,0x440220,0x5420,0x804420,0x880420,0x101820,0x88820,0x180820,0x7020,0x203020,0x15020,0x111020,0x301020,0xe020,0x1c020,0x80c020,0x54020,0xc04020,0x38020,0xa8020,0x888020,0x2a0020,0x1c0020,0x380020,0xa80020,0x700020,0xe00020,0xac0,0x740,0x20340,0xe40,0x40640,0x2a40,0x22240,0x402240,0x60240,0x440240,0x5440,0x804440,0x101840,0x88840,0x180840,0x7040,0x203040,0x15040,0x111040,0x301040,0xe040,0x1c040,0x80c040,0x54040,0xc04040,0x38040,0xa8040,0x888040,0x70040,0x150040,0xe0040,0x2a0040,0x1c0040,0x540040,0x380040,0xa80040,0x700040,0xe00040]
def ρ : List Nat := [0x11e,0x81e,0xae,0xce,0x14e,0x84e,0x48e,0x108e,0x208e,0x2008e,0x90e,0x210e,0x496,0x20096,0x40096,0x916,0x2116,0x20816,0x12016,0x4a6,0x400a6,0x926,0x2126,0x20826,0x946,0x4846,0x20846,0x2486,0x20486,0x200486,0x21086,0x81086,0x82086,0x24086,0x204086,0x4906,0x40906,0x400906,0x42106,0x82106,0x102106,0x108106,0x408106,0x801206,0x104206,0x108206,0x208206,0x810206,0x900206,0x420406,0x24806,0x420806,0x820806,0x91a,0x211a,0x2081a,0x20aa,0x200aa,0x4ca,0x20ca,0x200ca,0x94a,0x214a,0x414a,0x4014a,0x40014a,0x248a,0x2048a,0x20048a,0x2108a,0x4208a,0x8208a,0x2408a,0x20408a,0x24008a,0x490a,0x40090a,0x4210a,0x8210a,0x10210a,0x90020a,0x2480a,0x24080a,0x20b2,0x932,0x2132,0x4132,0x20832,0x4d2,0x952,0x2152,0x20452,0x2492,0x20492,0x200492,0x21092,0x24092,0x4912,0x40912,0x400912,0x42112,0x82112,0x102112,0x108112,0x408112,0x12412,0x102412,0x208412,0x408412,0x210412,0x410412,0x120412,0x420412,0x24812,0x204812,0x210812,0x410812,0x810812,0x420812,0x820812,0x240812,0x840812,0x821012,0x842012,0x920012,0x4e2,0x20e2,0x200e2,0x962,0x2162,0x24a2,0x204a2,0x2004a2,0x210a2,0x420a2,0x820a2,0x240a2,0x840a2,0x2040a2,0x2400a2,0x4922,0x40922,0x400922,0x42122,0x82122,0x102122,0x84122,0x104122,0x48122,0x108122,0x408122,0x480122,0x108422,0x408422,0x410422,0x420422,0x24822,0x204822,0x210822,0x410822,0x810822,0x420822,0x820822,0x240822,0x840822,0x842022,0x124022,0x920022,0x24c2,0x204c2,0x2004c2,0x210c2,0x420c2,0x820c2,0x240c2,0x4942,0x40942,0x400942,0x42142,0x82142,0x102142,0x84142,0x104142,0x48142,0x108142,0x408142,0x480142,0x12442,0x408442,0x410442,0x420442,0x24842,0x204842,0x210842,0x810842,0x820842,0x240842,0x920042,0x209c,0x91c,0x4cc,0x248c,0x2048c,0x8208c,0x490c,0x81080c,0x82080c,0x20b4,0x200b4,0x934,0x2134,0x2434,0x20834,0x200834,0x42034,0x4d4,0x954,0x2154,0x2494,0x20494,0x200494,0x4914,0x40914,0x400914,0x42114,0x82114,0x102114,0x408114,0x480114,0x12414,0x102414,0x120414,0x420414,0x24814,0x210814,0x410814,0x420814,0x820814,0x812014,0x902014,0x920014,0x40e4,0x200e4,0x400e4,0x964,0x40164,0x24a4,0x204a4,0x2004a4,0x210a4,0x810a4,0x420a4,0x820a4,0x240a4,0x840a4,0x2040a4,0x2400a4,0x4924,0x40924,0x400924,0x42124,0x82124,0x102124,0x104124,0x24824,0x420824,0x409024,0x24c4,0x204c4,0x420c4,0x820c4,0x240c4,0x2400c4,0x4944,0x40944,0x400944,0x42144,0x82144,0x102144,0x104144,0x48144,0x108144,0x408144,0x102444,0x408444,0x24844,0x420844,0x820844,0x4b8,0x20b8,0x40b8,0x200b8,0x400b8,0x938,0x2138,0x400138,0x20838,0x40838,0x42038,0x958,0x2498,0x20498,0x200498,0x42098,0x24098,0x204098,0x4918,0x40918,0x400918,0x42118,0x82118,0x102118,0x120418,0x420418,0x24818,0x420818,0x4e8,0x400e8,0x968,0x4168,0x24a8,0x204a8,0x2004a8,0x210a8,0x420a8,0x820a8,0x240a8,0x840a8,0x2040a8,0x2400a8,0x4928,0x40928,0x400928,0x82128,0x102128,0x24828,0x420828,0x24c8,0x204c8,0x2004c8,0x420c8,0x820c8,0x840c8,0x2040c8,0x4948,0x40948,0x400948,0x102148,0x48148,0x408148,0x408448,0x420848,0x820848,0x4f0,0x20f0,0x970,0x2170,0x24b0,0x204b0,0x420b0,0x240b0,0x2040b0,0x2400b0,0x4930,0x40930,0x400930,0x42130,0x82130,0x102130,0x104130,0x408130,0x480130,0x12430,0x102430,0x120430,0x420430,0x24830,0x420830,0x820830,0x240830,0x840830,0x842030,0x124030,0x24d0,0x204d0,0x420d0,0x4950,0x40950,0x400950,0x42150,0x82150,0x102150,0x104150,0x12450,0x120450,0x420450,0x24850,0x420850,0x820850,0x840850,0x24e0,0x204e0,0x2004e0,0x210e0,0x410e0,0x420e0,0x820e0,0x240e0,0x840e0,0x2040e0,0x2400e0,0x4960,0x40960,0x400960,0x102160,0x84160,0x104160,0x408160,0x480160,0x408460,0x410460,0x420460,0x24860,0x204860,0x210860,0x810860,0x420860,0x820860,0x812060]
def α0 : List Nat := [
0x4806f0760e30e300003d07e0840e20e200002206f0720e10e100002203d0400e00e000002707b0820df0df00002705e0650de0de00002704504c0dd0dd00001f0510570dc0dc00001805e0630db0db0000180510560da0da00001804504a0d90d900000d0450480d80d800000d01f0220d70d70000760d60d60000840d50d50000670d40d40000730d30d30000650d20d20000720d10d10000560d00d000004a0cf0cf0000860ce0ce0000760cd0cd0000840cc0cc0000670cb0cb0000730ca0ca0000650c90c90000720c80c80000640c70c70000400c60c60000630c50c50000560c40c400004a0c30c30000340c20c20000140c10c100000a0c00c000002f0bf0bf0000050be0be0000070bd0bd0000010bc0bc0000340bb0bb0000140ba0ba00000a0b90b900002f0b80b80000050b70b70000070b60b60000010b50b50000340b40b40000140b30b300000a0b20b200002f0b10b10000050b00b00000070af0af0000010ae0ae00008a08b0ad0ad00008908b0ac0ac00008908a0ab0ab,
0x11200008a08d08e11111100008a08c08e11011000008a08c08d10f10f00008908d08e10e10e00008908c08e10d10d00008908c08d10c10c00004c07307610b04c00004006406710a10a00004806f07610910900003d07e08410810800002206f07210710700002203d04010610600002707b08210510500002705e06510410400002704504c10304500001805e06310210200001805105610110100001804504a10010000004c0730760ff0ff0000400640670fe0fe00004806f0760fd0fd00003d07e0840fc0fc00002206f0720fb0fb00002203d0400fa0fa00005107b0860f90f900002705e0650f80f800001f05e0640f70f700001f0510570f60f600001805e0630f50f50000180510560f40f400000d07b07e0f30f300000d0450480f20f200000d01f0220f10f10000860f00f00000760ef0ef0000840ee0ee0000670ed0ed0000820ec0ec0000730eb0eb0000650ea0ea0000400e90e90000630e80e80000560e70e700004a0e60e600004c0730760e50e50000400640670e40e4000,
0x15000005b14f14f00004e14e14e00006614d14d00005814c14c00004114b14b00003714a14a00008114914900007114814800003f14714700006214614600002314514500005414414400002a14314300001514214200004714114100002114014000007c13f13f00000e13e13e00006c13d13d00003a13c13c00003013b13b00000913a13a00000613913900008813813800007713713700005b13613600004e13513500006613413400005813313300007113213200003f13113100002313013000005412f12f00001512e12e00007c12d12d00000e12c12c00006c12b12b00003a12a12a00003012912900001212812800000912712700000612612600007a12512500005d12412400000c12312300000312212200007712112100004e12012000004b11f11f00003f11e11e00001b11d11d00003a11c11c00000911b11b00007911a11a00004f11911900002511811800001d11711700000211611600008c08d08e11508e00008b08d08e11411400008b08c08e11311300008b08c08d112,
0x17e00000c17d17d00007917c17c00004f17b17b00002517a17a00001d17917900000217817800007808708817717700006907707817617600006808508717517500005b06806917417400005a07507717317300004e05a05b17217200004d06606817117100004204d04e17017000004105805a16f16f00003704104216e16e00002d03603716d16d00007108008816c16c00003f07107516b16b00002c03f04116a16a00002402c02d16916900006207007816816800001c07007116716700001c02302416616600002a05405816516500004705305b16416400000f05305416316300004607c08516216200003b04604e16116100001907c08016016000001903b03f15f15f00003a06c07515e15e00003003a04215d15d00001206c07015c15c00005d07a08715b15b00000c02602a15a15a00006a07908815915900004f06a07715815800002504f05815715700001d07908115615600001d02502d15515500000206a06c154154000088153153000087152152000077151151000068150,
0x7a1b01b00000690770781af1af00005b0680691ae1ae00005a0750771ad1ad00004e05a05b1ac1ac00004d0660681ab1ab00004204d04e1aa1aa0000370410421a91a900003604b04d1a81a80000710800881a71a700003f0710751a61a600002c03f0411a51a500001c0700711a41a400001c0230241a31a300001501b01c1a21a200004705305b1a11a100003b04604e1a01a000001907c08019f19f00001903b03f19e19e00000e01901b19d19d00003a06c07519c19c00003003a04219b19b00000c02602a19a19a00006a07908819919900004f06a07719819800001d07908119719700001d02502d19619600000206a06c19519500008819419400006619319300003719219200004719119100007c19019000004618f18f00000e18e18e00003018d18d00000918c18c00000618b18b00008818a18a00006618918900003718818800008118718700002318618600000f18518500004618418400000e18318300007a18218200004e18118100003f18018000003a17f17f00003017e,
0x6c1e61e600003a1e51e50000301e41e40000121e31e30000091e21e20000061e11e10000681e01e000005b1df1df00004b1de1de0000241dd1dd0000611dc1dc0000541db1db00002a1da1da00001b1d91d900006c1d81d800003a1d71d70000301d61d60000121d51d50000091d41d40000061d31d30000031d21d20000021d11d10000780870881d01d00000690770781cf1cf00005a0750771ce1ce00004e05a05b1cd1cd00004d0660681cc1cc00004204d04e1cb1cb00004b0810851ca1ca0000710800881c91c900003f0710751c81c80000240800811c71c70000620700781c61c600001c0700711c51c500001c0230241c41c400001501b01c1c31c300004705305b1c21c200004607c0851c11c100003b04604e1c01c000001903b03f1bf1bf00000e01901b1be1be00006a0790881bd1bd0000661bc1bc0000611bb1bb0000151ba1ba0000881b91b90000771b81b80000661b71b70000531b61b600007a1b51b50000261b41b40000031b31b300003f1b21b200001b1b11b1000,
0x2d21321300001c07007121221200001c02302421121100005406106921021000002a05405820f20f00001b02a02c20e20e00001506106220d20d00001501b01c20c20c00002104704b20b20b00000f05305420a20a00004607c08520920900003b04604e20820800001907c08020720700000e01901b20620600000a04604720520500000a00e00f20420400003a06c07520320300003003a04220220200001206c0702012010000120300342002000000090120141ff1ff00000603a03b1fe1fe00000600900a1fd1fd00005d07a0871fc1fc00000c05d0611fb1fb00000c02602a1fa1fa00000302f0301f91f90000030050061f81f800006a0790881f71f700002504f0581f604f00001d0790811f501d00001d02502d1f41f400000704f0531f31f300000701d0211f21f200000206a06c1f11f10000020070091f01f000000107907a1ef0010000010250261ee1ee0000010020031ed1ed0000681ec1ec00004b1eb1eb0000611ea1ea0000541e91e900002a1e81e800001b1e71e7000,
0xf05305424224200004607c08524104600001907c08024024000000e01901b23f23f00003a06c07523e23e00003003a04223d23d00001206c07023c23c00001203003423b23b00000901201423a23a00000603a03b23923900000600900a23823800005d07a08723723700000c05d06123623600000c02602a23502600000302f03023423400000300500623323300000206a06c23206a00000200700923123100008123023000004b22f22f00002d22e22e00002422d22d00006122c22c00002a22b22b00001b22a22a00006c22922900003a22822800003022722700001222622600000922522500000622422400000322322300007808708822222200006907707822122100006808508722022000005b06806921f21f00005a07507721e21e00004e05a05b21d21d00004d06606821c21c00004105805a21b21b00004b08108521a21a00003604b04d21921900002d03603721821800007108008821721700003f07107521621600002c03f04121521500002408008121421400002402c,
0x2d26d26d00001c02302426c01c00005406106926b05400002a05405826a02a00001b02a02c26926900001506106226806200001501b01c26726700004705305b26604700002104704b26526500000f05305426400f00001907c08026301900000e01901b26200e00003a06c07526126100003003a04226026000001206c07025f25f00001203003425e25e00000901201425d25d00000603a03b25c25c00000600900a25b00a00000302f03025a02f00000300500625925900000200700925825800007808708825725700006907707825625600006808508725525500005b06806925425400004e05a05b25325300004d06606825225200004b08108525125100003604b04d25025000002d03603724f24f00007108008824e24e00002c03f04124d24d00002408008124c24c00002402c02d24b24b00001c02302424a24a00005406106924924900002a05405824824800001b02a02c24724700001506106224624600001501b01c24524500004705305b24424400002104704b243243000,
0x100132992990000ab0322982980000ab01a2972970000ab0082962960000ab0322952950000ab0112942940000ab0082932930000ab0382922920000ab0042912910000ab02b2902900000ab03228f28f0000ab01128e28e0000ab00828d28d0000ab03828c28c0000ab02e28b28b0000ab00428a28a0000ab0ac0ad0112892890000ab0ac0ad0082882880000ab0ac0ad02e2872870000ab0ac0ad0102862860000ab0ac0ad00b2852850000ab0ac0ad0042842840000ab0ac0ad2832830000ab0ac0ad2822820000ab0ac0ad2812810000ab0ac0ad2802800000ab0ac0ad27f27f0000ab0ac0ad27e27e00007808708827d08700006907707827c07700006808508727b08500005b06806927a27a00005a07507727907500004e05a05b27804e00004d06606827706600004204d04e27627600004105805a27527500003704104227427400004b08108527304b00003604b04d27203600002d03603727102d00007108008827008000002c03f04126f03f00002408008126e26e00002402c,
0xac00402e0312c12c10000ac0040100132c02c00000ac06b2bf2bf0000ac0392be2be0000ac0172bd2bd0000ac0112bc2bc0000ac0082bb2bb0000ac02e2ba2ba0000ac0102b92b90000ac0042b82b80000ac02e2b72b70000ac0102b62b60000ac0322b52b50000ac0112b42b40000ac0082b32b30000ab03207d0832b20ab0000ab03206e0742b12b10000ab01a0320352b02b00000ab03106d0742af2af0000ab05107b0862ae2ae0000ab02707b0822ad2ad0000ab01f05e0642ac01f0000ab01f0510572ab2ab0000ab0180510562aa0180000ab00d07b07e2a900d0000ab01e06b0722a82a80000ab01e0500572a72a70000ab0110500552a62a60000ab0110440492a52a50000ab01103903e2a42a40000ab00806b06e2a32a30000ab00803903c2a22a20000ab00801701a2a12a10000ab01605c0632a02a00000ab01602e03529f29f0000ab01004304929e29e0000ab00b04304829d29d0000ab00b02e03329c29c0000ab00405c05f29b29b0000ab00402e03129a29a0000ab004,
0x2806d0732ec2ec00002805f0652eb2eb00002006d0722ea2ea00002005f0642e92e90000130520552e82e800001302802b2e72e700001e06b0722e62e600001e0500572e52e50000110500552e42e40000110440492e32e300001103903e2e22e200000806b06e2e12e100000803903c2e02e000000801701a2df2df00001602e0352de2de00000b02e0332dd2dd00000405c05f2dc2dc00000402e0312db2db0000040100132da2da0000312d92d90000112d82d80000082d72d70000042d62d60000322d52d50000172d42d40000112d32d30000082d22d20000102d12d10000ac03c0600672d02d00000ac01a0320352cf2cf0000ac05107b0862ce07b0000ac0110500552cd2cd0000ac0110440492cc2cc0000ac01103903e2cb2cb0000ac00806b06e2ca2ca0000ac00801701a2c92c90000ac03805c0672c82c80000ac01605c0632c72c70000ac01602e0352c62c60000ac0100430492c52c50000ac01003803e2c42c40000ac00b02e0332c32c30000ac00405c05f2c22c2000,
0x31931900002806d07331831800002006d07231731700002005205731631600004406b07631531500001e06b07231431400001e05005731331300001e03904031231200001705005631131100001704404a31031000001105005530f30f00001104404930e30e00001103903e30d30d00000806b06e30c30c00000803903c30b30b00000801701a30a30a00003805c06730930900001605c06330830800001604304a30730700001602e03530630600001004304930530500001003803e30430400000b02e03330330300000405c05f30230200000402e0313013010000040100133003000000112ff2ff0000082fe2fe00002e2fd2fd0000102fc2fc0000042fb2fb0000590830862fa2fa00003e07f0842f92f900003307e0832f807e00003c07d0842f72f700003c0600672f62f600003207d0832f52f500003206e0742f42f400002907d0822f32f300002906e0732f22f20000290600652f12f100001a0600632f02f000001a0320352ef2ef00003106d0742ee2ee0000310520592ed2ed,
0x5908308634334300003c06006734234200003207d08334134100002907d08234034000002906006533f33f00001a06006333e33e00001a03203533d33d00003106d07433c33c00002806d07333b33b00002006d07233a33a00001302802b33933900004406b07633833800001e06b07233733700001e05005733633600001e03904033533500001705005633433400001704404a33333300001105005533233200001104404933133100001103903e33033000000806b06e32f32f00000803903c32e32e00000801701a32d32d00001602e03532c32c00001004304932b32b00001003803e32a32a00000b02e03332932900000405c05f32832800000402e03132732700000401001332632600005908308632532500003505605932432400003e07f08432332300003c07d08432232200003c06006732132100003207d08332032000003206e07431f31f00002907d08231e31e00002906e07331d31d00002906006531c31c00001a06006331b31b00001a03203531a31a00003106d074,
0x37300000837237200003837137100002e37037000001636f36f00005908308636e08600005507f08636d36d00002b07f08236c36c00003207d08336b36b00003206e07436a36a00002906e07336936900002906006536836800001a03203536736700003106d07436636600003105205936536500001305205536436400001302802b36336300004406b07636236200001e06b07236136100001105005536036000001104404935f35f00001103903e35e35e00000806b06e35d35d00000803903c35c35c00000801701a35b35b00000405c05f35a35a00000402e03135935900000401001335835800001135735700000835635600000435535500003e35435400006035335300003235235200001335135100001135035000000834f34f00002e34e34e00001034d34d0000ad03207d08334c34c0000ad02907d08234b34b0000ad00801701a34a34a0000ad0100430493493490000ad00402e0313483480000ad0040100133473470000ad0043463460000ad0083453450000ad010344344,
0x39e00003207d08339d39d00003206e07439c39c00001a03203539b39b00002006d07239a39a00001305205539939900001e06b07239839800001e05005739705700001e03904039639600001705005639539500001105005539439400001104404939339300001103903e39239200000806b06e39139100000803903c39039000000801701a38f38f00003805c06738e38e00001602e03538d38d00001004304938c38c00001003803e38b38b00000402e03138a38a00000401001338938900002206f07238838800003206e07438738700001a03203538638600001705005638538500001105005538438400001104404938338300001103903e38238200000806b06e38138100000803903c38038000000801701a37f37f00003805c06737e37e00001605c06337d37d00001604304a37c37c00001602e03537b37b00001004304937a37a00001003803e37937900000b04304837837800000b02e03337737700000405c05f37637600000402e031375375000004010013374374000039373,
0x3ce00001a0320353cd3cd0000110500553cc3cc0000110440493cb3cb00000806b06e3ca3ca00000803903c3c93c900000801701a3c83c800003805c0673c73c700001605c0633c63c600001604304a3c53c500001602e0353c43c40000100430493c33c300001003803e3c23c200000b02e0333c13c100000405c05f3c03c000000402e0313bf3bf0000040100133be3be0000173bd3bd0000083bc3bc0000383bb3bb0000043ba3ba00003206e0743b93b900001a0320353b83b800003106d0743b73b70000310520593b63b60000110500553b53b50000110440493b43b400001103903e3b33b300000806b06e3b23b200000803903c3b13b100000801701a3b03b000001605c0633af3af00001602e0353ae3ae00001003803e3ad3ad00000405c05f3ac3ac00000402e0313ab3ab0000040100133aa3aa0000083a93a900003e3a83a800003c3a73a70000323a63a600006b3a53a50000113a43a40000083a33a30000383a23a200002e3a13a10000163a03a000001039f39f00000439e,
0x3fa00003c0600673f93f900003207d0833f83f800003206e0743f73f700001a0320353f63f600003106d0743f53f50000310520593f43f40000130520553f33f300001302802b3f23f200004406b0763f13f100001e06b0723f03f00000170500563ef3ef0000110500553ee3ee0000110440493ed3ed00001103903e3ec3ec00000806b06e3eb3eb00000803903c3ea3ea00000801701a3e93e900003805c0673e83e800001605c0633e73e700001602e0353e63e600001003803e3e53e500000402e0313e43e40000040100133e33e30000113e23e20000083e13e10000103e03e00000043df3df00003207d0833de3de00003206e0743dd3dd00002006d0723dc3dc00001e06b0723db3db00001e0390403da3da0000110500553d93d900000806b06e3d83d800000803903c3d73d700000801701a3d63d600001605c0633d53d500001604304a3d43d40000100430493d33d300001003803e3d23d200000405c05f3d13d100000402e0313d03d00000040100133cf3cf00003206e0743ce,
0x1a03203542403500003106d07442306d00002806d07342207300002006d07242142100004406b07642007600001e06b07241f01e00001705005641e01700001704404a41d41d00001105005541c41c00000806b06e41b41b00000803903c41a03c00000801701a41941900003805c06741806700001605c06341701600001604304a41641600001602e03541502e00001004304941441400001003803e41303e00000b03803d41203d00000b02e03341103300000405c05f41005f00000402e03140f40f00000401001340e40e00003c07d08440d40d00003207d08340c40c00003206e07440b40b00001a03203540a40a00003106d07440940900003105205940805200001302802b40740700001705005640640600001105005540540500001104404940440400001103903e40340300000806b06e40240200000803903c40140100000801701a40040000001003803e3ff3ff00000402e0313fe3fe0000040100133fd3fd0000350560593fc3fc00003e07f0843fb3fb00003c07d0843fa,
0x10908300024b24d0fe42a0000c70c924b0c70000b60b90ba38935811008200010210a1e518700035d3601ad1af37e38b11137e00038911019236319200011118718a39a39a0000af0b20b332630010e1d00000b508f0ae0af2881bd0000bc1141133a13a10000bc11411339f39f0000bc3c23d21141f70000be0960960003b23b01c517c0000bc0bf0961ca0960000b81ca1ca0000b519719917c3613610000bc0b60b90ba3472220000bc0b50b73481ca0000b80bb1ca10f3833843821ac38400035c35f1aa1ca00035b35c1a51a50003743891110bd0000b60b90ba3743891110950000fd0ff0ef0ef0000bc0bd0950b50b608f0ae0af2880bc0000d00cf21d1c70003dc1c71ca3d43dc0001f72172223e73e70001fc2203ed0e30c320c3db0003dc3db0be3dc0002230a42230001b91bd1c91d03c63c60000c80cd21a02b00010904c0ef22b0ef00002b07f08242a07f00003207d08342907d00003206e07442806e00002907d08242742700002906006542606500001a060063425425000,
0xbc3bb3bb0000bc3ba3ba0000bc3af3af0000bc3ae3ae0000bc3ad3ad0000bc3ac3ac0000bc3ab3ab0000bc3aa3aa0000bc3a23a20000bc3a03a00000bc39e39e0000bc3493490000bc3483480000bc3473470000bc3463460000bc3443440000bc2c82c80000bc2c72c70000bc2c62c60000bc2c52c50000bc2c42c40000bc2c32c30000bc2c22c20000bc2c12c10000bc2c02c00000bc2ba2ba0000bc2b92b90000bc2b82b80000bc2b72b70000bc2b62b60000bc2872870000bc2862860000bc2852850000bc2842840000bc2812810000bc28028000037937a1aa2520002502520fe2500000f30f10f22510f30002332392383c91040000bc0980970980000bc3d00c03de3d83c63de0000451041050850450000cc0cb3ec23706d0000bc3be3bf0c236d0001fb20d21040526d00004c04526125f22903e26900026903f26d10603f00008636d0bb08600038b38c18138b0000b90ba3643991103990000462510fe0f722823d06d0f700007527504c0750002492542560fd249000085087,
0x2611070000573981ad3980001a740e40f23b1a700023823924038310f0cc0cb25725524923f07604724641c1a700037f38019e38300010235910011004500010203c03e25d0a500010200a25c0a50a623823903c0a600004510203f1020000a50a62240a500008e1eb03e01c02e41d25041d0002742600452740001a61a437910100010904c22b22b0000a009f0a00000fc0462570fd23f00023f2400fc24000025800a38a10000010010210200010110227a1020000b83833821aa1aa00039c1a739c00039b39d1a71a700027606603610a06600034736b36a36721e0000b60b938936b00036b3671a73670000ba36736a1a43470003473480c234800021b21e21d0e521b0002372360fc2370000bc3dc0bc0000bc0990990000bc0970970000bc3d53d50000bc3d43d40000bc3d33d30000bc3d23d20000bc3d13d10000bc3d03d00000bc3cf3cf0000bc3c73c70000bc3c53c50000bc3c43c40000bc3c33c30000bc3c23c20000bc3c13c10000bc3c03c00000bc3bf3bf0000bc3be3be000,
0x1731c20000b922209823100030d3051610f50003c33be3c21c00f90000952880c00c13be3cf1140f40000ae0b00b13010f600032e32d2d711e0f800008022a10809c0001020f325d0a740e22506a0002552570ff25500009a09d09d0000f309c1f009d1f106a09d0000f30f80f30000f82490f60f80000f40f90f624c0f60000f80f52470f80001d106a2313eb06a0002182190e52180002df2e216b1ed00000e28800e00009709900e00000e0191080190001022742614091ee0000b129a29a0000e30e22091f20001024014022611f300010225d18c36b18c0001161191172ab2ab0000ae0b029a29a0001ab1a801f01f0000011f83ab0dc0001591582ae21100010225d25800a3cf2580003470db3b82890b70b83480c02b30011f83590d90000c10c23b93b81c53b80000b42ef2f41670db0000bb3473470000d90da0db21f0da0000b70902840b021200020c2112120e120c0001f01f21f30dc1f00000011ed1ee0df00100023823910403c114106000091092284098092000102107106,
0x1e21e20001021e11e10000f31d81d80000f31d71d70000f31d61d60000f31d51d50000f31d41d40000f31d31d30000f31d21d20000f31b31b300010218b18b00010213d13d00010213c13c00010213b13b00010213a13a0001021391390000f312b12b0000f312a12a0000f31291290000f31281280000f31271270000f31261260000f312212200022a22d10722d0001020a309d3dc27425c40f1050000f323c39d16731a24a2450fb0f100009d02642a3c13c41c31c30000af0b20b32990f200009d0a32370670fe24a24c03e0ee0620833dc0000a309d0f302e40f23924021d0000fd0ff0262760000b70b92880360000a33d33d21c03d30001020b80bb2880b909818d19b39218d0000fa0fe22c39500009d1c81c03c53d61143c500004c10903f02a3943951a43940000f331f31923809a00009d0a30a300009a09d00109d0000f323b23c23a31f39d0000f303e40e23939b0000f310e12803e40e2390570000b00b22881d10003c33c21cb3c300028630416115f2c52a11c21a42cd2a3,
0x34e00009d34d34d0000a33463460000a332c32c0000a332b32b0000a332a32a0000a33293290000a33283280000a33273270000a332632600009d30930900009d30830800009d30730700009d30630600009d30530500009d30430400009d30330300009d30230200009d30130100009d30030000009d0a32fd2fd00009d0a32fc2fc00009d0a32fb2fb0000a32d62d600009d2d12d10000a32ba2ba0000a32b92b90000a32b82b800009d2b72b700009d2b62b600009d29229200009d2912910000a328128100009d28028000010226126100010226026000010225f25f00010225e25e00010225d25d00010225c25c00010200a00a00010202f02f0001022592590000f323e23e0000f323d23d0000f323c23c0000f323b23b0000f323a23a0000f32392390000f32382380000f32342340000f32332330001020f32292290001020f32282280001020f32272270001020f32262260000f31022252250000f31022242240001021e61e60001021e51e50001021e41e40001021e31e3000102,
0x9d09b09b0000a309d06706700009d0a301601600009d0a341641600009d0a302e02e00009d0a34144140000a309d03e03e00009d0a303d03d00009d0a30330330000a309d05f05f00009d0a340f40f00009d0a340e40e0000a33ff3ff0000a33fe3fe0000a33fd3fd00009d3e83e800009d3e63e600009d3e53e500009d3e43e400009d3e33e300009d0a33e03e000009d0a33df3df0000a33d53d50000a33d43d40000a33d23d20000a33d13d10000a33d03d00000a33cf3cf00009d3c73c700009d3c43c400009d3c23c200009d3c13c100009d3c03c000009d3bf3bf00009d3be3be00009d0a33bb3bb00009d0a33ba3ba00009d3a23a200009d3a03a000009d39e39e0000a338e38e0000a338d38d0000a338c38c0000a338a38a0000a338938900009d37d37d00009d37c37c00009d37b37b00009d37a37a00009d37937900009d37837800009d37737700009d37637600009d37537500009d3743740000a309d37137100009d0a337037000009d0a336f36f0000a335535500009d34e,
0x1fd2040d82040003be3c22390f300023824041939b00010710910804b09d00009d0a339b0a300009d0a305705700009d3c33c300009d1c21c200009d0f50f500009d0f90f90000a309d0f40f400009d0f60f60000a309d06a06a0000a318c18c0000f310610600009d0f30a31a71a70000a309d0a50a50000f30a309d0a60a60000a309d41d41d00009d1011010001021001020000a321e21e0000a336b36b00009d2522520000f31041040000a309d3de3de00009d36d36d0000a309d0f32692690000a338b38b0001020f70f70000a30820820000a309d37e37e0000a319219200009d0a31d01d000009d3a13a100009d39f39f00009d0a31f71f70000a309d0bd0bd0000a309d0950950000a30bc0bc00009d3e73e70000f30a310209d22322300009d3c63c60000a30f309d1020aa0aa0000a30f310209d0a90a90000a30f309d1020a80a80000a30f310209d0a70a70000a309d0a40a40000f309d0a20a20000f309d0a10a10000f309d0a00a00000f309d09f09f0000f309d09e09e000,
0xba4293690000b70b83753fb00035c36c3fc0000b50b635c36c1a500011311436d0f90be0c017c19a0000ca23e3f72760c82430ca0000c60ca3f72762430ca00023c2291003541021131143b83be3c20be0c01bf3b00ca0002542563460ae2820b50b70b810210200011111034735442936c0b50b737435400035b35d1a636c00021801d1f40ca23c23e2293fb06d23724e2100fe3fc3f62432252420da10025434611111034735442936c1a519a1a90b537706d00036c36936c0000b60b93744290003691993672523690000be0bf3d02540002560ae0af2822bb0b50b70c034634600008f28125600006627426910902d1ea10a10000021320020d0e41f40ca23e2370cb0d80000ca3f72760262430fb0ca0002382392403e92050003cf3d00c20de0000c00df3d80df0000c03d73c50df0003d03de0be3de0001131143b80f90da0000a30ed25f06209d0dd00040f3e408e3da0001c41bf3da1c40003cf3d33d30001eb1ec10a0d70000da0dd2130d720e2130000de0df0dd2200dd000205,
0x2ad10a2ad00019a0e20e101d19a0002130d803200a25c0193a81e42180e421021c0e519a19a00019a23e2760c82533f30c424a19a0002370c619a23c23a2762513fa1a50963b42bc1111103fb3fc0b90ba37636435f1ae19a0003692bc11419a36d2430be3b419a0002560ae0af3a725f2292762432513fa1a50962822bb0b80c00c12222bc2980b42bc0003f523c23e2293543a708f2810961131143b836d3a80c01bf3b03a80000ae0af32f32e32d16b3a70001f40e53f20d722e2692ad00021306d0e42100ca1e421c0e50320320002131e11fe1f22060d806d0e42100ca1e421c0e50320ce00003223e2760c82532510c40ce24a1a536909610211311436d0c03b03b23b11c80320002370c603223c23a2762513fa1a50963b41021111103fb3fc0b90ba37636035f1ae0320001131143b43b40001a52ad1a50003b40c03b03b23a71c83b40003bf3c00c21cc3b43b400021308f17817a36111611811a2ad2ad00036910211311419a36d2430be0c03a73b01bf0320001111101a53fb3fc,
0x26910709d04e04b26501c3de0de0c20c00f93d93d81b83de00036408f0c63fb2983640000ae0af28925d2250950f43520b83640002bb32f32d3640c00c11672223520b80bb28928900029825d1d00f42980003fa2980b20b32b80923270c015d3d83d63c51c52c42980002bb32f32d0c00c11672222863520bb2980003640b21270923fa0002bb32f32d0c00c113716736d2cd1b63640000b00b13270c600021319a21b2021e53f43f524923c23e2290fe09d0321a50ae0af2bc3510002bc00a0193a72bc0002133511e30c70e11172bc06626902d02a3373361372bc0002bc2540de2250c02bb2bc00020d0c524e24b0fc0c92421f42bc0c70c70003512ad1020e10661f42693f203f42a3a73f622535100008f2811111103fb34742937936c1a50001020952540de1111103520c03470b81bd36c3792bc0002ad3512560c710200a0193a72ad0000661002690c51e80c70c70001131143b836d3c20be0c01bf3b00320001111103474293510b735b35d3601011983510001f43f242a0c51ea,
0x11733733613711d0001022543641112670951d00de0c01bd3fb0f40ae0c63640002131e735300a3a708f2810961111100df3fb11d06625e26902d1873783763751933780000b918e37e3770bb37800021337818706211d2890b20b309232a11c11d0000b00b11221253fa28432c19018e18b11d00d11d00022e2302693fa2890b228418f18e37837800021336406625e1002693d30951d002d02a0c10c21871c10be0961b41b51ca08f3a722534b39811111035335219335300039639839800019619734b34b0001bd1c10ae0b12812871110bb2521c10000f40360b83fb1ca39a1c434c3d41c11c100010225411111036436400029820e0e53de3de0003de21c2190e43de0003f523c23e2292370cb0fe2101003f23f422002642a0cc2513c51143de00a25c01909d3a71ea08f28110a09611111022e2300df2693fa2890b228418f18e3783de0000b00b11252c13410c20b32c03fa0000f90c21c33c50000e20e101d29800020e2101000e53f23f410225422042a1111100cc25136403f1e7,
0x2be2bd00008f25611111034f0b70b809029a21200035034f0ba34f00006a11d11d0002131fe3741f22052063740002132022002182980e421c2103ed3ed0002133f523e22935121b1e53f409d2490fe2bc20c2153f224842a0fc2512121e70e111d11311436d0f90be0c00c23b23c41c511d0003a708f09621211311436d0f90c00c23b23c41c52120003640df25e2122b81d00f40b02120000321a50ae0af2bc2bc0003513ec20c3510002131fe1f22063512002180e421c2103ed37400023c23a3eb3a50003ec3ed3ee2533ed00035123c23a3f735100006a36935135100035123e22828111311436d0be0c03a53b03b11c83510002561020af06625e3d30950c12832810002133ec0321e31a53460951d00ae0be0bf2961ca3510002332340ce37837800021335120c3de21b2022151e53f43f524923c23e2290fe3f209d02642a0fc2513c51143780e111d00a0193a708f28111137518e3770bb2523780003743750bb37500036406625e2693d30951d003f02d02a0c10c21c109608f0ae,
0x23d3e33740f300037823d22725011d0f30f30002130f323809e3ea1fe0f300006a0f33933e30f30002133743e409e3780002130011f01f10c90c90003780a63a53ed0c90c90000c923d22725011d3c70c90002132ad2382402053ea20c21b1fe3ee24937d1021131143a30be0bf3b63b71ce1cf3c73c700011111034f0b50b70b83663651011af37d37d00021306a0f33933ec21b1e53ee2490fe24f0ff3f22291f421509d0e10da2ad2ad00021320c1e30da1d00de2540c02bb3930002131fe1f23ec2061e30da1d00de2540c02bb0f30000ae0c611d0003740c90c900021311d2382392402053eb3ea20c21522921b1e509d3ee2493c63a62121020ae06626903f02d02a0c90e11173373361370c90001131143a30be0bf3b63b73a61ce0c10f33a60003a43a30c13a30002121020ae3a725e00f0c90c900011111034f0b50b70b836637b1013c60001020661002693d30c902d0c10c22480fc2bd0be0961ca0b63981971a834c0bc3c60c90000bb1a83931a80002821ca1c43d42bd1c011e,
0x2963820001111103f10b80bb38234d1a90b636338338200034e0b50b637f3803831a63663f100021309b0a609e3e323b23c2263e40821e420221811d0e00e43f020a21c24a0e53f120e3ef25311b11311439e3a03a21bf0e00002131022540de1110c02bb1bd0af0b211b3fb09211b0002130f31f91f83780a61b01b00001b023b23c23a3f71b00001b023d22725011d39323824037a1b00002131b920c37a1021131143b83a03c33c20dc1bf37a0001111101aa34736a37937a3591a037a0002131b910211311439f0c10c20dc3b90be1c53c81b90001111101aa36a34d3590ba0b73831b90000b50b637f38036a1a636a00006a3e33933930002133e42382392403f73e622920c3e51e521509d2ad37d10225606625e0ae2693d308203f02d02a0c10c22bd0be0963ab1ca3981971a834c0bc1c91b03cd3f81b91b000039f3a10c237d0001111102ad0b80bb34d3820b61a93833632ad00034e3520b62ad0000bb1aa1aa0002332343e437800009b0a63a50f30f30002130f32022003ec239,
0xe020534d3500002133501e411d34d34d00034d23c23a3e924a2450fb34d0003ec06a23d22809d34d34d00034d11311439f36d0c10be3b03b11bf34d00028125411111021c34d3753fb0ba35b35c19e34d0000b508f0af3a70f426721c00021c2190e421900035023b23c3e624a2450fb3500003ec06a23e23d22837d3e609d28124d1111100ff34e0b50b608f35034f35b35c3a71a31a22431a622a38835000034d34e0bb34e0002062170e20e00002131b01e22041ff0e01b00002130e01f93780a61040e000010623b23c23a2263e40822392401042960662743d30c12831111103f10b838137f3801a61040002562830af28300011d2962960001131143a10bf0c23aa0c03ca1043c81c81040001022540de1111100c03f11bd2bb0b80bb0f23832960002133e32382392403e51e538222725029610211311439f0c10c20dc0be3c81061bf1060001111101aa3592960b60ba34d2960000b50b735935900037f3803831a636629600037d3e621538210234625625e0be0bf0ae0af0821ca,
0x34e35b00034e23b23c3f534e00040e25c0a603e23423e3f534e0002131e11fe1f240e23b3a50d835b00011b34d34d0002132382392333ea3a51e50a539e0002133ca25c0190a623434d3dc23e3f520229839e34d00021323c3f51e421802e0c824a34d0003dc23e2763f52532183f30e421039e0003dc03e02e25e3dc00021339e21b2021e53ca23b23c3f53ca00040e3f325e24940f0dd23d3ca0002131e11fe1f220639e23320511b0002131b023b23c23a40f3f71e439e00040e25e40f23d2343ec1b00002230c90c90000c93a20c90002131b01e62012033501e22043a21f939f2392403e523b23c3e62170e20cc1fb0463e80fd2463a200021309b0a609e3e339f23b23c23a2261e408211d11b11311439e0be0c03ca3a222809d0a82453c81bf1c53b33a20003a21bf3c824a2450fa3a200035034d35000021334d1f939f2392403e523b23c3e62170e20cc1fb0463e80fd24634d0003e33e423b39f00021309b0a609e3e309f34d0a73ea2172280e209d0a10a834d0002131f81e109b,
0x40200a1ee40909d06600f04c1c703f35b0002980d80d80003f90cf0cf0000cf0a63a506a4021f322921b3eb3ee2422440fd0cf0002340cf0cf0002132022182191f32980e425d26d4040473f90000cf3f522940225d00a1ee09d40300f21b4050cf0002131fe1f21f320625d2254033f73f622824e2373f80fc3f90fe20926d22d0cf0470cf00010d0c90c90000c939e0c900039e02f2590a423323440f39e00035b39e39e0002131a21e620120339e2382392332403e523b23c41b1e23ea1f93e62170e20cc1fb0463e80fd24639e00021339e1f91f839f39e00009b0a61b023c23a41b0a739e0002133ca23823923324039e1f91a21a20002131a21e21ff03c11b26123c41b1a200021334d0a511b1e520c1e33f625041404e41c2493f920d1fc0e21a200023b23c3f734d0002133e50a51e511b00021339e09e20439e0002133ca1f91f834e39f1e33ca00021309b0a63ca2041ff39f3e31e423b40f3ca0002133a540e1e311b3ca3ca0002130011f01f139e35b35b00021334d2001e335b,
0x3df27425e2392400a33fd23b20c3e63df00021309b0a63e22041fe3e02010e02051b023a3e10a73e000021309e3df3e20003a502b3e040e20c2053e00002130011f01f102b2082080002080a63a540e3e220520c2080002132332342082000d834e1fe20800025f25d40202b0002133f920840f00a4021f325f1fe34e20800006627425e40434e40320820800022335b35b00002b35b35b0002130cf09b3eb0a620120335b35b00021335b23823909e3ea20435b00035b2043fd3e322635b00035b23a2263ea40322835b00006a3e540122835b0002131f91f83780a63fe25e2273fd3e420c2392403e60cf00009b0a63eb3eb0002133eb23823909e2041fe3ea3eb0002133eb2041ff3fd3e32263eb0002133a506a4021f32291fe3eb09f3eb0002130011f01f102b02b00021302b2382392332242053eb3ea20c22921b1fe2024021ee25d09d40500f02b0002130cf20c20002b02b00021335b0a63a506a4021f34002291fe0803f523d22725040c0ff02b24f02b0002132340d81fe3f5229,
0x2510bb25218e00029819a20e0e52193f523c23e2293f22373a702642a0fe0fc2513c511425611111042937c3c500021310021b2021e53f43f524923c23e2290fe09d2111990951d02bb22500f1160662693d303f02d0c10c23523f21f41e80e13520000261c30fc2511c10be0961b41b51ca34b39811111035235d0bb1983603520001022541111100f43520b811600032f32e16b32d03f2690662540de2bb0c02bb00025e25d2673a708f0961a519921542a3f21990001140322153f20263c50fc2512110001a51022151113f21c20262510fc19900029819a20e0e52193f523c23e2293f223702642a0fe0cb0fc1002513c511410225411111042937c25d2251d03520f40b81000000ba4294290001993753fb35d35c1011a037c37c0002130b508f35d35c0af1161951ad19932f21119900009d26721c3a70df3753fb3d02b80b90c20b21d11c232d32f1671c200010c0c90c90000c92080c900035b20820800020802f2590a423323440f2080002083df2080002133e01f91f83780a63fe,
0x33117031a16b31f3c10000b40f12810000c10c23b81123ce3c41c53a400024a2450fb2450000af0b22fb2fb00032e0c731a0b41703312c900016b15f16a31f3390b40c70000540870f018e00010904c03f02d02a4210e724a4210002370fe05f2510ee08708304c1ea1e80e40e51de1ba00021320810d39e2233a20011f01f11ba3a200018e0a63a53ed3c73741ba2382392402053ea20c21b3c63a62560ae0af30b30a11e1ba00021306a3f50f623e22935121b1e53f409d2490fe1ba20c1e30321d00c71ba0001ba1d02bb32f32e1131143a616b36d2440be0c00f93b22c91c51ba00025e2673a708f0962811131143a63a42420c21ba3c11ba0002122812422441110fc1c224e28100023d22725011d3c73c70002332340ce0f618e18e00021318e20c2001e30d83f521b1e523c23e2293f423703209d0fe1a50af0c700a0193a718e0000c72bb0e122501d3f63f824e0c700021335200a25c0193c521b2023f43f524923c23e2290fe09d3a721108f1a52562151113f237502618e0fc377,
0x2302ff00016b15f33833c1703c10002134021f322921b1fe2022760522512430770fc10a02622f1c203f09c2c92fb00010d08e2fd10d0002fd02f2590a423323440f2fd0002fd0a62fb2fd0003c12382392402fb23b2500a527426111d3522fc4142ff2fe30a2651671663372fb00025d26739b3520002fb23c01c0f13f830a30b30c16b2fb0000af0b20b33263f800030a0c70c700003c06e2610ce0000ae0b00b13260b30f10f100025e26721d01c0000a527426121d11d03f26704c2ff2fc2fe30a2651671663372fb0002fb3c123d23b40e06a25e25f11d32f09a32d2673c100026701c10726700016b16730d09a0000f63c13c10002332340f63c100a25c0192fd2fd00009a23c23a24503506625e2fd0af0b20b332b3013301702fd00032e32d28116b33139d1702fd0003dc23e2fd2fc32e32d1c216b15f24d09a02e0b417006633109a0000af0b32fc2fc00032e32d16b16a15f3181c200025e25f3a72fd0b43000b232f32e32d16b2fd00040f06627425e40e23c23a2fb245281330,
0x2762981f340322520c20d0d40e401d1f40d50e50850870831de04c00f0fb03f0264063c51193341190002370fe2fe2614022253430d303f27533411940540620c3430000d304c1f42650d10d300033c34332103f1740d32651f40d134300008f0900960f42ff00021333c32117404e2650d12181ee1fe1f22064063431671663373430003043321193430000752ff3433313321741740001671663383371741753203432303430000b41713312ff00016b15f3c133c2650b40d133730011733c0002fb22519a03f2fe2762510fc02622d3c531e31a16e0b43302fe0002292692fe2fe0002fc42a24c2ff2293c519a0b431e33016e19a00031d31e31c17731e00031f32c32015919a00009d2fe00f2ff3343331721743212ff0002fc2292762510fc0263c531a31b0b417133033116e04731d3341732fc0002523300b416731f3c500016b16a15f31825200009d00f2fe2ff31a33331b1712fc0002132650d110a21801d0854090d51fe2fe0003c13303210b416716633c338337160174320343,
0x33931116f15834031415616f00009a16a15f3143391663390002430ff0fd24b24233c31031117233c00009a15f31531917033c0002250a717400032e2c92c90002132c91c23ff1191ff4012c90002131f91f83fe1190002131fe2023fe1c20002130011f04014022022290f803f08040c22d11a2ff23a2450c72c900034134016e22d0004000f80f800025f25d2262673430af0b20b33002fb00032f32d09a16b22832e3430002132332341d20f609b1f01f102b3f83c53c500021334323c23a1d52812762453f919a3c50662744043314033301203c50002132281d740319a0002370fe2510fc02631e2fb19a2613303c516e31a3c50002130d340903f1fe1f219a27526d4050e404f1de0e519a0004022fb2612fb0002ff1192373430fe0662741c22252c92292762510fc0263c531e1571180e51de0e12fe07733433222d0b431a34300021310a02d0d220d4034071fe2fe00009d0d300f02d0d11173353373361732c90004022292762512430fc0261c203f22d2c91c200021323e2281d7,
0x22926933a02d33a00025e25f22626711d3430af0b20b308f09030432709615d09234300017411a11a00021309c23b2271d611d2fb3f82ff22d11a26132f33c34315804e03f3320b416833611a00032e11a11a00021311a1f12012033ff11a0001fc11a11a0001f02043fe22d00011a1c211940111a0000011f30f803f08040c22d11a11a0000f62fb3f809c09c00021309c27426132f1fc1f12012031193fd2040e040003f04c04e4051213320b41683362ff23a28109c00015934108504b33f3361553360002132c91194022041ff3fd1fc0000011f04022c900032e09c09c00021309c1f12012033ff09c0002c906609c22a1fc09c0002131fc2041ff3fd1fc0002133391f83fd1d533c22934032d03f08010824b0c716f1d740d1fc21a0e41fc0000e50e31fa24b00016b15f3193400000b417033122a00004c34303f33c0002134021f32291fe0f809f03f0800c71083390002130011f04021f32291d70f803f0801080c723a16f09c00016f2ff16f0000c70a809c0c700033c0fa24222a,
0x2a70af0b20b31d008f0903013021d524509617140509213d11c13b3183c016d2cb3a421540703f14c1ac0ba0bb1601a41a32a814c00038f3861111600002c52cb1c02cb00031e24a32132217517731f0b416d2a714d13b2fe11821508f0902ff0960912450923a41602862312a12a31a42a70000e52fe1de0e12fe0002130522240f81d524518615714c08f4070962153c03a40c02862880ba2a70001ac0ba0bb2a22a31ad1a62a73861861860002a62a52a41ac1ac0000de1143bf3c00c21cc2cc3c00000f40be25436d1140f80000b50b70b83fb38a11122400016a16e31a31f32024a1592ff24a0002133c500a25c0190a62242341d20f609b1f01f140102b0f80af0b20b308f09030133009615d0923c50003c533b3c500021311a2382391d32400f125d3f833a30b30a16b16a15f30c1d822933b3c106602d0d63380d133711f33b0003c14092652180d13c100011d33a22733a0003433f80f111d33a2270f100030b30a16b32f30c2290f10000ae0b00b111d0f132630606616616731f,
0xb50b73fb0bd10f34724a0002370fe24a22926909d03f02d00f0d12fe21820c1c70d017b0b50b73fb0bd10f34724a0002762510fc24a02631e24a0002132240f823c1d52a627619a2612370d30f714b0fc31e0260f70001860662742a60952ff15215200021315223e1d719a27629820c20d0d40e401d1f40d50e50870831de0d300f0fb03f0d002623639a31f15932017b0b50b83fb0ab1821520002130f43fc09617b1781792ab17b00014a14d31c39a0002132370fe32111822926909d03f02d00f0d110a01d14d2fe20c0d01c70d515232039a0f43fc09617b1781792ab1520000b50b70b83fb39a0ab39a00040340521b2fe0002762510fc32202617731e31f11814d2fe11800021323c1d52763f919a40323721b1fe0fe2510fc2a70262a60002132240f823c1d528124527619a2370fe3212510fc32202617717531e31f16d18615708f0963c00c02880360ba18c0981860000af0b213a08f09009213a0000920960920002132c91f326122921b1fe2021d72762370fe2432510fc026,
0x20c2a70002a22a31ad1a638511110f35638500030c30b17316b30a2452ff1592a732024c0fa0fe2472550fa0000b417030f30e2490fe42a24c2a72a70002130af0b20b31d008f09030123a1d52450960922fe13d11c13b07710a22e22e00022e0fa0fe24622e00022e2460fd0fc25122e0003021713153c022f2cb4043a421540703f22e2a822e0002132332341d20f609b1f01f102b15215200021315200a25c0192c91f340022921b1fe2021d720c2152764052370e50770fe2432511de0fc0e10261d92a831e36615711e16e31a15200032132217717531f0b416d37e1a31571570000b50b70b83fb11110f3663651ad1af38e3660001ac0ba1a31a300008f09037e37e00037e0ba29e2a41811a136037e0002130af0b20b308f09030130209217113d11c31816d37e0b90ba0f22a80001a337e29e2a418137e0000bb1601a41a32a81a300014c22513a15215200015224a1520000f70662742a60952ff24a24a00021324a1d719a29820c20020d0d40e401d0d50870830d300f03f0d017b,
0x770fe0d230f05200030f17316b31130f00031531417231130f16630f00030d3120b41661171563110e11581dc1da3850d20b50b70b802a38a2b10ab1081940d200030b30c30a16b3b700021325e25f2262672a71192171f01d422d1c22190aa10710909d0a922804e30b20f1d830c17316b30a2470ff22f0fe24931330f1454060000e50e320f20e40620f0000aa0a80aa0000011191190002134004022162170e01f11d84010e209f22830c30b16b30a1d90a80a92170000af0b20b33002a70000f422e0fa0fa0002130fa1f12012031d819a3ff2742242910f823a24530c30b30a16b0fa0000af0b21d008f23a2452910b90ba0f229100029111110f3562910002913832910002131f02041ff3fd22e0002130011f91f83fd1d51d03fb0f40be0bf36d3ab1120f40000b50b83fb35910f3fb0002134021f326122921b1fe2021d70fa0fa00021322e3d123a1d50fa3fd0fa0002a70f80f40660be0bf36d1141123d33b63b73b81cf20c3d12fe0773d10000b50b73fb3660bd10f0773472fe,
0x25e22611909e11c1f017d00021322e35611c0011f91193fd06627420c20124b2b030b30a3b715f09a22926910903f02d02a0d110a1c721a3950e21de3940b50b70b835910f17d37b37710122b22c2af39a22c0003940b90ba36b1112941aa0b42af3790b639400037937b1a63790002a32931113903941ad3940000af0b20b308f09030d09215d2b60c23b82b71122b00003d32b61142b600021309e1f12c91f32293b70af0b20b308f09030d09211c11c00021323c1d53b73fd0af00108f0903800b90ba0f235600035638038137f1a63800001740fa0fa0002130fa0ae0f608f23b2271d609611922d1d03a926702b40a1f12030e03fe0fa0000953562801141120de3a90c03a900011110f35635600029a2b00ab19f19f0000b70b829a1d000021340622e0fa23d23b2272501d60951d01192ff0521f12012031d83ff0ff0fd26124f22b24724804e30f40530d3122210b41660e431131012111f3853840b50b72b12b00bd1a40fa0002131fc1f326122921b1fe1c20ff0fd05224f247248,
0x21534737900011e1203a42c53d32c01c01140c03c92920000b90ba0f20f200038111110f35735d0bb1a438d38d00029237f3811a638100021313a30b30a3b716b15f23c1d82290d62930002130d60011f911924b3fd1ee06622720c09d04c00f02d0d110a21a3951de22c3792930b835929510f0d600029311110f39821e1a829300021309e0d303f3f94091ee06602d09d0d60d110a00f01d3952fe1de20c1c722c0b72270d600037911c0b70b82952af10f3670b70000b90ba36b1111aa0b63792af3790003fc29310f11c0000b417030e22c0002132003f93f900017d0ae0b00b108f1d038c17d00021338c25e25f11909e1f12c938c00021322e22c38c2272501d61193fe1f12c92293800b90ba29a36b1aa11138c00021330611c0011f91193fd06627420c20137b3d31142b72803c311110f34735538c18438c0000c23b82b711237b00021309e1f12c92293800b90ba0f229931f16711c00021323b23c1d53fd0013800b90ba0f229928122c00017d22e22c35611c22711917d000213,
0x3c50fa3c50001520a60fa0fa0002130fa2382391d32401f70fa00017d25d22e2930ae0b00b108f0961d018c1f71f70002132b60011f91193fd06627422720c2011d537b1f73d31142b72803c31cb11110f3553471843491f700021309e1f13f91ee2302b62290d340909d03f06622700f2fe20c37b1c73d33fc11410f2802b60002b639211e2b600011e20c31f2272500ff0fd2481cd0c10c23b82c11123c93c81bf11e0001f71cd1141120de0c01bf3b01cd0003cb3cc1cd1cd00030631f16b31f0002fe40329204732240425012030711e3573831aa29a11e00011110f35734735700030438132211110f22740938d20c34736c3923920002fe38d00f08010838d0000b90ba18c28409818c00030631f1673220000b330429220c1410c10c23b82c11123c93c81bf2b60001f72b62c01c01412c51410002fe40304740412030525030629229200021323b23c1d53062fe40304700f40410710910808037931f16b16c3220462300fd0fe2462300000b30f229238d38102d11110f407357,
0x6621b3d10d309d03f00f1c73180004032fe21b04700f3d110916d00021323c1d52764032fe25121b04700f0fc1090263193180002132c91f326122921b1fe2762432510fc0263192a73d139d0002130c91d52452fe07710a22f4041de3190b42e62d83190003190b239d32031a16c3190000c93013192ed1583190000c90b42e41512e12e60b216d3182e60000c93c50c90003a23c53c500010d3c53c50003c50fa3c50000fa02f2590a423323440f0fa0000fa0a603d0fa00021340a2382391d335222e1fc03d03d00021303d0011193fd2741d50a303d00021309e1f13f91ee0a31d52fe04700f10903d07724606703d00021303c2742611191fc09e1f11fc00021340a23b1d515240f01c1d72743ff40300140a00021340e06a25e25f26701c1d622d40a40b2160e01f13fe40a00023b23a40f0a727403c1520002132332341d209b1f01f102b0fa00a25c0191f32c94001d720c2372fe0ed0770fa00021340f40e27423c1d52762fe4031d72370fe05f2510540830ee0fa0002233c53c5,
0x2a721722d1d60f62fb2fb0004062fb2fb0000c92134022174001f12030ae0b00b10f60e02db1d621700022e39d4014010002132912281d74014010001192270f60f439d00021339d1f12012031d83fd3ff0e027440029129100029123b2502a70ff0fd24f2472483d10ae08f0961d03a92910000c92e030f3d10000c90f62242912e02df2d71472910002134021f326122921b1fe20239d39d0003d123b2272502a70ff0fd24724839d0ae08f0961d03a939d0000c92ff2e115809a31139d0000f639d2a73d13d100023a24535639d0002130c92332341d20f609b1f01f13f902b0d323739d0fe00a25c0192c91f340022921b1fe20c2152762fe0e52432510771de0fc3660e10261d93192a72d731e2e615731a3400d30002130c91d719a20c1d52a72e12e02df16b0d30002370fe39d39d00039d2250d339d0002133182742611ee2240d31fe1f203f27520f26d0e41de27623c2a70f80d30000c92133181fe1f24032061d52a72e12e02df16b3180000c93182a72e116d20c2df16b1862e0,
0xaf0b208f09030109213b3800000c92370fe05f2510ee0fc08702604c14d2e139a31a32016c2fb0000af0b230130214d14d0000fa2230d30d30000d30a62fb0d30002132fb2382391d32403802fb00021339525e25d11938c09e3801f038000022e3953950003951893950000c92131890011f91193fd06627422720c2011d52b00ae0b00b12db1890002b03b730a30b22909a15f0d62b00002130c909e1f13f91ee2930ae0b00b108f2ee0961d018c0d130623b2272504090c63072290ff0fd24f0fe1892ef39220c1734032ed21b1890000c90b31411640c22ed28721b04f1aa18818929810f3681dc1890002130c916b1673263041d52fe40304700f21b1092ed1510d10000c92933f82e130a30b16b2930002130c938c3563800011f91193fd06627422720c2012b024b3b730a30b22926909a15f10902d2ee0d110a22c1de39539500021309e3801f12294023800000ae0b00b108f38c38c00038c1d038c0003b70af08f0900f23803800001742fb2fb00021340125e25f226267119,
0x1d824e2f40fc09a2ef1d90e12140e22f51e515909d2db2dd0f51423100002134163101d80ff0fd24f24801e30f30d3121453100002130c924b2f409a31031124905f0dd1501ec1e514e2f63100000c92133033d124e0fc1d82f409a2df1d90e12141dd0e22f50fe1e52490ee0e91493133121730e90000b422c30d22c0000ff0fd2473d10000c921341630309a2e12031d80ff0fd24f2483d13030002130c93103112490dd1e514e2e030300001731114f3110002130c92332341d20f609b1f01f12fb25c0191e139a23e1d727629825332424d2452a72e12e017316b2df20c20e1d90e50fb2192432511de0e42101e02e42e531e0b41553202ed30313f13e10831e0000c902e3802e12e017316b2df32420c20e0b416e2e40e521f0e42f101d1772f33240000c92371053dc0fe0ed02e23c23a14d0662762e12510ee0fc08702604c39a31a32016c39a0002130c940f01c06627440e23c23a1d52452762fb1d72532983802e12812e01ed17316b20e2e43240e521f16e0e42f101d1772f32fb,
0x16b14838130941b04c10f1762652ed10721b2983fc1e730900021d41606630d0000c92130fc24630d03f3252ee2022192980e51da0eb0ec0800eb00016b16c1483090eb1762483253250002130c921d0e82741e40ee2ee08316b0543090e71762ed21b1db29830d00013a09003c09227413c0ce30d23c0ce00030e23e23d0f640f01c38040e23a2450a741b30a30c41914838000021315240e06a2a725f26701c2501d630e30e0000c92133161f02041d403c0aa41b4191071090a924e04b04e2474270f024905f30e0ae0b00b12db30e00030b14e14b30e31c14630e0003100ae0b00b13002143163160000c92133160011f82db3160002130c93d11d824e2f40db0fc1671681d93020e12140e221b1fe1e52ed09d1731422cf0f91122b51b72c82c22c71bf2140000c92c12b50c02b50000c10c22cf2c12c31be2cf0002130c94194163162f41f12031d809f0ff0e024f2de31716631600016716830730824901704e27a14f10a04b1450ee31625524f3160002130c922c0e90011f83103d1,
0xdb20c2071ee16d2070000c92d833220c0472df07516b3300750000b433204707522a3302fd00021323c1d52764044040000c94040ae0b00b111d3262f40662741682fe3280540771094040000c92d72e12d80b41301670db4044040002134041fe1f22064040000c91ee2fe40304700f21b2154041071091084071de08002d2e532c1584040000d308e2fd31e31e00031e30731e0003070a43070000a63073070002133802382391d32403523073070000c921314723b2501d60a341404e41c2490fe24f0ff1d830531a0ae0b00b12ee32230731b14e16830430700016b1673043220000c930a30b09a22c15f2ee31a0000af0b330430514e3050000c92130ce3090a327421d0eb0ae0b00b131a1473043221661671d82ee2ea21814700030a30b1470eb00023c2813b70ae0b00b108f31a1d03093090003090b90ba2993090000af0b20b308f0f20ce0b11d03063090a330427414721d0ce0000c921323c1d52da0011f01f10eb0460ff0fd24630d03f3092022192980e51da3090000c92ee,
0x2e22d60000af0b22d62d60000c94001f02042d62d60002130c902b4001f12030e02d640000022e3f83ff22e0002131f31f12012033fd3ff1d327417411d0f43ff0002131f31d322a1f30000c922a0ae0b02d60013f916d22a0000c92130471f911919a1ee06620c0db33033122a1612ee2ef16b22a0002130c92d709e2e13f91ee4040750db16716820c4032fe21b21504700f0e540710703f02d3332d932c1621582f501d2202e52f11550470000753301730750000b42fd3301734040002130c91740f40ae0b00b11f30011f91f82db1f30000c92d70f41192270f40002130011f83fd19a0002131f316d2021f30000c92d70f40f40002132332341d209b1f01f13f902b22f22f0000c921340400a25c0194021f340022921b1fe1d720c2764052370770fe10a22f19a2d70b00b12ed2f417617334222f0000c90af0b20b32e832b16419a0002133f816d2071d540419a0fe2374040000c90ae0b00b111d3262f42741680db32820c2fe07705409d16d0000c92d72e12ff1581592fd2f5075,
0x11218d3ba3ba0000c93d32b411321f0000c10c22880362870ba1921920000b422e22e0000c922e2982e21ed20e16e1730e52e421f0e42f121a1772f322e0002130c921b1d72e42371760fe05f2510fc0ee0260870830731e814a0e52f11de1ea0e122e00008f0900921be0002130af0b20b308f0960f21be0b11d02d61fe1f22063fc3a410f2860bb3863871a42d60000c92ee29c29f19d2d60000c921319d21b1d72ed2371760fe05f2510fc0ee0260870830732c61e819d0002981ba25342122f19d0000c915a1632e72ed04f29c0002c10c22860bb29a29c29f19d29f0000c916b16c1482f90e701d1510e42ed21022f0001e81f40e11e80000c90e52e71de1690e12e91ea2c60002130c909009213b1be1fe1f22e21ba12a1be0000c92ee13d15e42104c1092e224925321b0fe05f2e41631641762e31de0e11e81ea2e72e91692c10c22c02cb1be0002c12c62c31be2c10000fa22310e22f0fa00022f0a62d622f0000c921322e25e25f25d26711911d2d632f32d2d716b1671f01ff1c2,
0x8600011010f38f39037519e3750002130901be12713d20c1e31d503e1d73fc11010f38f39037519e13b0002130c912a2371053dc0fe0ed03523c0661e413b2762ee13d15e04c1092e21e802a21b2e70e72e41651361762c62c10c22c02cb13d0002130c91d712a2e212a0002130c940f01c0662741e440e23c23a1d52452762d619d1fe1f22060db3a43d31131ed0ae0b008f2c00960c03b33b01bf19d0000c92e11ed1ed0000c92132870ae0b00b108f2f419d0db1681e01d72152370e50fe05f2511301de0ee2e90e10831ea19d0000c919d2ef29f1e015a2152e719d0002130c92e122e3ba1280db1671e021b1d72152370e50fe1301de2e515808f0900960912872870000c92981ba20e2530e54211e00e41de21a0fb2f523615305f1080771e70e71e00000c92201e02f505f1531ea1081e00002130c921b1d72152370e50fe05f1de2511300fc0ee2e50260871730731922312a128d2a21802870000c93ba1581592e42f521b01d2980e42103ba0000c908f09621f0c10c22b3287113,
0x2102190e401d2f52f316e0fb00008f0900960fb0fb0002130c920c1e31d52df03e16b1d72e00970000c92130973dc23e1d712a2762982e01ed1be2531731612e42e32100e41de0fb2361d90e802e0e70770661e91090fb0000c923c23a27624503506625e13d1390910970542982e01731612e42e32101df0e40e71de1e90fb1092360774250970002130c921b1d72e42370fe0ed2510fc0ee08708304c0541e80e70e512f0990ba28e38b1100540001d10c00c10992860930990000940930930001be13d13d0000af0b20b308f0960f213b13b00013b0b11d019413b00021319420c1e31d503e3751d73fc1940002130c908606625e1e429c2ee29f16b16c19403e3751d73fc2982f920e01d0e50e42201940000c923c23a2762452432982f901d0e42102202ed0e516420e3a42c02c42c51c01940002130c921b1d72ed2371760fe0ed2510ee08708304c2c61e824300021302e10524d23e1d70ff24529837535d3fc35c1d920e1ad1a60fb0e538f24324c1dd21906e07d0e4194210220086,
0x1081e91530002370ee0fe0ed0831de1ea0e41b10002131e42000860b90ba29a28409819b17e35e03e0002130c92021d73902ee0db2373dc1762150fe0ed23c0e51302762511de0ee0e12e90831ea3dc0002130c92e116715c2df0fb15815919e21b2021d72fa2373dc01d0fe2e51300fb0000c929820e0e52192f501d2200e419e0002130c921b2022ed3900000c908f0901be0960910fb1d128d2a10c011000e39019e0fb0000c90b92310980c10c22b33bf1120fb0000c928d2a12a21802a20000fb0ae0b00b108f0961d02992c32c30002132c320c1e31d503e3751d73fc2c30002130c922f3dc1d72980863751e435d28f3fc35c1a60bb1a920e2862900c10c215a34534a2c31b12c30000b90ba2992990002130c923c23a2762450350661e42ee2432981232530e710922f2ef29f20e15a2e722f00004c10902a1090000c92370fe0ed2510fc0ee12308329f1ea16b16c0e42f901d1230000c92432ef29f21515a2e72430000c92e10970fb0fb0000c90fb1581592e421b04f2982e00e5,
0xae0b00b108f2e72ed2f414317629f2c62c60000c92e12e415817608f0902f109614a21f19221f0000c90af0b20b313a08f0b13b003f2c52981402c429f15a1632e72e804f3b00000c916b16c1482f904c09d01d2650e410a1ea2c40000c92ee2180e42ea14010710a1ea1400002130c920239029c2ee16417329f16c14809d07e1e73a42c02c42c51c02c50000c90e107e01d07e0002130c921d30d0661e404629c2ee0fc0ee29f2460fe0ed08708304c1091e80170e52c61df1762ed3b00002130c940f40e0662741e423c23a1d51522450a71d741b4192980801081e73a43d31133b30db1ed0b12ef1482f40800000af0b20b308f2c00960c03b33b01bf3b30002132332341d209b1f01f119d19d00021319d00a25c0191e113b36019d0000c92c30b40fb0ae0b012208f0961d03dc29803e2ee0db16716820c19e20e1250e515335e37535d28f35c1ad0bb19c1a63600182101732f63600000b90ba42929a28410f09835e19b35e0000c923c23a2762450350661b12530e71091511532ed,
0x3cf3d23d90c01bf1ce3c83b21123d20002131131bb0c023134517f11010f37117f0002842c23831831bb2851bb0000c009834538310f2310000c91e71ea2f01ea0000c92ee2ea2182a20002130c921d30d0661e40462f40fc0ee16716812e0870832cf2c104c1093d31bc1e80172c22c70e51df0c01bf2ed2d01732d00000c92e11671682df19203f1081e70e10e321801d1de2f50ff0fd1592481be12d0ee18e08504c18e0000c921d30d0660460ee08708304c1091e80170e51df1de0e12e51ea1581732f608f0902a20960912311921920000c92c61081ed0ae0b00b108f2991d02860e121801d1f42f42f52e716c15a29f2860001e71ea2463a42860bb34729a10f3832860002132022180e424600024623f23f0000c92e11261582e421b2981ed1e71ed0000c908f0900962c012609126e1d128d0c010f00e3831260000c90ba28e36b11026e00010710826e1080002992880c00c12c02c00002130c921d30d0661e40460fc0ee2460fe0ed08708304c1091e80170e51df1de0e11ea21f,
0x3f04c04e3620bb41b23c41c2490333990af0b20b308f0902993723fc0bb0000c92e12e02df16b3990001e720e1070330e51eb2480e40ea1ec0330000c926513a1072e12e01e716b2df0bb0000ae0b00b108f0961d00bb41b23c41c2493623620003620f23723fc1e720e1070330e51eb2480e40ea1ec3620000c93622993723fc20c20e2e80e52ee21936200011010f3723720000c91372e82101db2460e40fc01d1382f52e80000c921336220c2000db3620000c93622ee2192460e521020e3993fc11010f3723620002130b90ba39929a2840981a117e35f3990000c92131671681372f010703304b1db07d2ed04613821919e19f0b939929a28409829b1af1ae17e3623620000c92131e71ea0db2f00652192102480fc04613819f0b939929a28409829b1af1ae17e3622f00003fc19f10f1aa19f00026518c1071e73fc11010f3833703890bb0bb0002130a303c23c1d53b023f0fe0ed2861300b405718e0ae0b008f0961d018c2d010800f2a21671681ea0e10e32981de0fd12e2cf17f,
0x1d007e1e529835e2420b329c29f16b16c2f901d0e42200e520e3fc11010f38f3911012420000c916941941604e0172420fd0fc2e81380db19e2420000dd09d24906210a07e07e0001b70b329c29f16c07e1443d113207e0000c90e71e92ed1761441440000c91b71690e71e92ed1761441b70000c93d124e1320fc2ef1d91690000c94160e704b1440ee2572550fd1dc1da2eb0e541d2e916914529f1440000c90e129801d1f43902f517617316c2c81b715a1422e71b70002c12cf3c31b71b70002c22c72c81bf2c80002130c92381d32403520a54142742611e504e29841c2490fe24f0ff37f0e80af0b21be12912b2ee0e80000c92e12e039920c20e0e50ea0e80851ec0e401d07f1261592f52f316e0e80000c90b416819e2f113814b07f07f00003f1e70ea1071ec1eb0e40ea0000c90ae0b00b108f2ee1d012b1372ed2101db0e40fc01d1382f50f229a35d35c1a619c1ad37f2ae18a37f00010f3721a71aa29a29a00021301c0802382391d32400bb0bb0002133d22742611e521d298,
0x9e0bb0000011f00e80e80002130bb23d23b2501d60e80e80002130e840e06a25e25f1e326704f0e800021304f0ae0b024208f1fe1f22060961d035e3fc11010f38f39110104f0000c921304f1e52981eb3990af0b20b31be2e213c04f00020e0e51d94160dd24905f0621ec1070e41eb1eb0003d11d924e0fc1d90004160e704e0dd0000dd03c09d24906210a04f04f00004f0af0b21271be04f0000c92e12551581591e90b41342e421b04f2982e021016e2f104f0000c92f501d0e11690e71e92e42e51451e90000c908f0900962c02550b428e1d10c00c13be2b41122550000c91491694160e704b1e90ee2572550fd1dc1da0e541d0e414228e28d11010f39c1aa2550000c90ba42928e10f28e0000c916716815c0db1421450913732e534814f1420001be2c015c2c00000c90e10e329801d41d2f53d113816c17712b0fc0ee2df1be0911491623730ba42934810f14228e1490000c928d2a111010f1803733730000b90ba42909834818501f29d3480002130c90ae0b00b108f2ee096,
0x38a0b51bd37225427f1130b50000962880360b835938a11038a00013a2581eb1bc00021323b23c1d523f0820fe1bf13a2582601eb30d0662741de1b20e10e41fb26000003c41b2611bf00013a2581eb0663ad2600003ad2603ad0000ed1081b238b1fb1e73a43d31133aa3ad1bf3ae3af1bc3ad0000e10e221a38b00038b1bd0be0bf3ab1131123cf3bb3c43a41b21b20000962880b835911010f38b3863871a438b0001eb1bd0be0bf2543ab1131eb0000962880360b80451eb00008f0900962883910000c00c13aa2581132580000c90ae0b00b12db28e0000bb0a10a10002130a123d23b25040e06a25f1e32671eb1fe1f22063913990af0b20b308f0901be28e1273fc3720a10000ae0b008f0961d035e3fc11010f38f39110139100021309f0a50aa4191e50a90a00a21eb1eb00021301c40f40e1520662741e423c23a1d51d72450a741941b1080a82de0a11f22063990af0b20b31be12a0a10002130a00a10a10000c90ae0b00b12db1f22062de3a41483d32f41133b32de0002131d3,
0x27e25e01c3a423d23b2504293aa27e0000c940e08223b3fb3720a127e1131123cf3bc27e0000c00c13cf3cf0000be0bf3ab3bf1120a10002131e41d640f1d60002130a11f91f824b28e0b90b90002130b934725e1e301c23d23b2503a43aa4290b90000c94290af0b20b32da42900003638a0b60ba42935810f4290000c00c10f93aa1123aa00038a1bd38a0000be0bf2543ab1133a400021340e23b23c23a1d51523da3fb2450a70821d706627437241938b1081e73a43473d31133aa3440be0c01bd3470002382392403520b90b90002132600a32741e538b1fb0e421a1bc20c0b929e0b90000c90b50af0b20b308f0900922db2dc29937215d17134728c28a29e1a029e0000c92130db2f71cc0b50b60ba09636b1100d91131123bc0b50000c913a0db2f71cc1eb0b60b90ba04536b0b81102a535a1ab0b90002130c00c10de1130dc3ac0bf1cc2cc1cc0000c92f71611702ee2ef16b2f70000c92f62f71752f70000c90821bc27f0b50af0b20b32da1bc0000c00c10de3aa11327f0000c9,
0x3871a43890000bb27e27e00027e1d409f27e0000a727e27e0002132002130000c92b32b30000c92e32e30000c92e52e50000c92e02e00000c92e22e20000c92d52d50000c92d12d10000c92d42d40000c92df2df0002132012010002131ff1ff0002131fd1fd0002131e41e40002131e61e60002131e11e10002131e31e30002131e21e20000c92e72e70000c92ea2ea0000c92ed2ed00021309e09e00021309f09f0000c92db2db0000c92da2da0000c928b28b0000c92fa2fa0000c928f28f0000c92f12f10000c92f22f20000c92ec2ec0000c92e42e40000c92d32d30002131f11f10000c92f32f30000c92f52f50002132022020002132032030002131e51e50002131fe1fe0002131d71d70002131d41d40002131d81d80002131d31d30002131d51d50000c92f42f40000c92ee2ee0000c90db0db0000c92d22d20000c92e12e10002131d21d20002131f81f80002131f91f90000e80b90b90002130b91e22041ff1d427e24b20b0e11fb0e41e51d703c0b90000bb1d628e27e27e000,
0xea24f04e0002650a31e52983992e016b17315e2fd19e1591be32c12d1e70fc32912c32900023b23c23f21d0fe03f18e2611e504c2983992651e71072650004040ed1081ed15c13018e18e0000ae0b00b111d08f3260662741e40961d003c0a52f418c23b23c23f1671680fe0ed2d01081ea0e10e32981de0fd12e2cf17f3d317f00002f2590a423323440f0a400019d0a606a19d0000b91f11e62012031d83bb2041f81d30e01d613a23a40e06a25e26701c23d2500ff0fd0763d124f24801e0fe0dd04b41d28b1272e02df16b2090b60963bd0c00c122206a00038439c2091102090002b31131122ca3bd0f91c53bd0000af0b21271be1270002e028f0b41702e32090000ae0b00b108f0961d035e38428b39c11028b00020941d0e20e41dc41d00027e1f928e1bc2383bb41b1e23bb00013a23a40e25e01c3a423d2504293aa1bc0000a741b13a00023823924035241b0821bc13a2580662740ef04c25003f3890be0bf3ab1131123bb3c43ce1c83bb0002880361bd0b835911010f38936f,
0x28e34725e1e301c3a423d23b2504293aa34700040e34715220b1d70e10e41fb3470001d51e332f27e1fd27e0003f840e1d515227e1d72041f22063990db0ae0b03261d50002382391d324035209e3f81f924b28e0a50a50000a51ff1e203c2743a41290a50000a706627403c0a523b23c1d523f0822580fe1b23ad38b30d1fb1de0e40a50003a40a71e538b1fb0e421a12920c0db29e2f73311cc1eb0360b60ba04536b0b81912a50a700008227f38a12900003c0a51d508227f1eb0a70000011f01f132f1921d60a71920001d319219200025e25f25d26701c11d12932f32d16b32e2e01e532f0000af0b23271be1291290003f840e23b23c23a15224540f0a71d72744192981081e73990db0ae0b03260a70002382392403523f819219200017f2e119219200019220c0973991e519200004e06627403c0a540423b23c23f0fe0ed18e0e60460ee0871091731e41921920003303321731730000db16716815c13019219200032939b1bf03c03f23c2691e504e29839941c20e2490e50fe033,
0x32e32d16b32e0000ae0b00b108f2ee0961d01941940000770b30f219419400032a06608723e1d72762530772452a029935e0db20c0770003753fc28f35d35c19e1a615b16c2972a033e1932a00000e710907710a01602d12433f33e34216a0770002371050fe0ed0e62510ee08708304c1091e80e70e51df1de2ed0e11361b132b3dc08700002e33d10513116732a32a0001922332341d21d601c40f09b3f840e0662741f01f123c27610840f0001081fe1f22063990db0ae0b03261080003282e10731d72983992e013516b3331081e71080002370fe05f2510fc0ee02608707310903f02d1730b41671301ba3333351610730000ae0b00b13262ee0db1683281ba1d725319e4211250870770f03280002370fe2510fc0ee02608707303f3dc2981ba1ba00019232f1920000a52011e61d80ef1d613a23a1d440e25e32f11d1f81bc32f0002382391d324035209e41b3f80821f925828e1eb06627404c0ef03f2503890be0bf3ab1131123d33c43ce1c50ef0000a51d63470a500027e1f824b,
0x23823924009e1f928e1e21e20000a422339e20837a1ff1e21041e20000a434d37a37a0000a422339e2083f722725037a37a00039e0a42082233f63f720c2291043e525d2581e52153f808239109d1eb00f06604c03f02d1733372f21553f70002231581733341671730000a420839e2230011f01f13a53ed3c73741273c70002230a420839e1021743f523e22935121b1e53f409d1372bb2670aa32e12712700022320839e3f82bb11311436d0be0c02b32bb0000b00b12ed2ee1371370000a420839e2232382392402053f73ea20c22921b1e53c63ee3a610221206625e0ae0af04c1092e103f17313716733410200039e2232230002080a439e39e0000a420820800031e0a40a40000fa08e0a41d00a400019d1d01d000040f00a25c0190a61e12332341d209b1f01f112a1d01d000015e25e25f1e302e10523e1d724506e1d012732e1d00002022131e402e10523e2451d032e0af0b20b31be12a12a0000ae0b008f0961d008635e1d000019432e0af0b20b31be33015d15e2ee15e0002e1,
0x2e70000a43a80d83a80000a420839e2233de3a83a80000a43f41371370000a409b1f91f83783780000011f01f13273270000a43d51fe1f22060d832732700022339e2080a406d0e43273270002080a422339e0ca1e411d3990af0b20b31be3272e215d32700022339e2080a43d52022131e43de11d3990af0b20b31be3272e215d3d50000a420839e2233f523c23e2292370fe3263f825e25d2671e332d0af0b20b308f1be32709612b15d2e221b1e52112e409d2b82bf1640622cb1c61c53d53d50002232082e132d32e16716b1e52e232d00039e3f82ff2e10f806627404c10903f1733f800039e2240f80f800020839e2230a40ae0b011d25e3f83260db20c3de21b3f41373260002230a61e61e60003c71e61e60000a422339e2081e22012031e63502043bf23924009e3e523f3e70cb0e21fb1e600022339e2080a41e22041f80f31e200022339e2080a41e23bf1ff2133e428e23d23b2272503931e20000a420839e39f3e31e423b22611d2243f808227f2880be0bf2543bf1143bf000,
0x1e10011f03a53ed3ee2a73023020001e13021fe1f22063990db0ae0b03003020003db23d3023020001e10a43023ec20c3990db0ae0b03003020001e10a421b3022e109a2df20c2153f33f224924f0fe3020001e10a40ae0b00b13002ee0db16820c3023f32493020001e10a40f63f52d22e123e09a2df20c2d33ec0b416821b2153f43f224924442a3081581592fa01d3db2e52f11553db0000a41e12382392402053ea20c21b1fe3ee24910e0ae0b00b12ee3903221763083ee0000a41e12d22d30b310e00039e10e1e11e10002081e62332343780011f01f132700a25c0191e11e41e100022339e2080a42e72022131e42192182463de2982101721e40000963990b32e22e42e31721720000ae0b00b108f32c0961ce09600039e20827636925611311436d0c017c3b23b13b51ce1ce0000a420839e23c23a2262762450c80c42492533b42ba0c22b91671302ea27600022320839e0a43f523c23e2292373a70fe3a821b3f413732e0b20b31be12b2ee15d3301e32112e41a52153f22e7133,
0xa62332330002230a62030a60001e10e31f120120323923b0f61f82030000a43401f91f83e41f80000a41e12da2040e02523e92d423a2a73ec2d32e023e0b43403400000a41e12452a73ec2e02df23e24d25225200023c2452450000a423d23b3e523b0000a41e13e32da23b23c23a2810f624530c2e230a16b2da0000a41e12382392403ea3e51f91f823c28e2da3b72390000a41e139e2083021fa0e31f91f83e428e39f23d23b22725020c1ff1e32a73a40da09538a3cf0e30001e10a42d22041ff39f3e32da20221924623b23c23a0e50e32100f62450cd20e3ef3b72530e30001e10a43a52a72d21fe1f22063990ae0b00f630023d0db3e52132d20001e10a409f3e32d221328e2d20001e12382392403ea1f91f824b28e16e1ff20b0e11fa2da30a30b15f16b16a2ec1fa0000af0b20b32da2da0000a434d22c2503f616e20c3e516e0001e131a22c0af0b22db22c0001e10a43f620c21516e0af0b32d116e0000a41e130a30b2d509a16e2f216e0000a409e2041fe3ea3ea0000a4,
0x20c0002e20df0df0002e242a42a0001fe2e22e20000f60012341e12331f01f10a63780a41f20d82063990af0b20b33011be2e215d2e20000010f61e10a439e1f13782081f02332340a642a20c2130d83f521b1e523c23e2293f42a72370322e12df0db0fe16b16c32232315815424c2513f60c50c322520d2200e12f51f40d72f304c03f14a0df36d0c10bf1b31b507b1b61b83dd0df00022339e0be0df0df0000f61c80c11b62cd0c10002233d63d83d71c81c80001f13782e429842a42a0000010f62341e12331f01f142a2190e520e3990af0b20b33012e22e317042a0002341e12330a61f11f00f60010a43f523c23e2a72372e13990cb20e21042a42a0002340a42331f11f01e10010f621b2023f43f524923c23e2a72e142a2152df0db3222e41582e40001f10a42332341e13780010f61f00e53f242a3082e40b41671683061592fa01d2202e52f115542a0001e11581763223083080003781f11f10003781f01f00003780010010002341e12330f60f60000a63783780000a6234234,
0x16b1f10f61e322342a0df33016b0002df2e116b16b0002a71f01f121320c0db1f10002a720c0f61f00012df2df0002a70010f61f11f02e12e10002e22331e12a72a70002e223c2e200042a2081e542a0002130a41f12332e22343f52e200042a0a62341f11f03780a40d842a00042a2081e31e300042a21321300042a20c]

theorem Γ0 : ∀ v, v < 24 → (Tm 0x45b).testBit v = true → v < 4 ∨ (7 ≤ v ∧ (0x45b : Nat).testBit (v - 7) = true) := by decide
theorem Γ1 : ∀ v, v < 24 → (Rm 0x45b).testBit v = true → 4 ≤ v ∧ ¬ (7 ≤ v ∧ (0x45b : Nat).testBit (v - 7) = true) := by decide
def τ0 : δ9 0x45b ο ν ξ ρ = true := by decide +kernel
def τ1 : β3 12 12 4095 255 2407 64 (γ5 α1 ο ν ξ ρ) (γ2 ο ν ξ ρ) α0 = true := by
  decide +kernel


/-- The labelled Paley-17 gluing with three neighbours of the pivot inside `L` (part g1). -/
theorem τ5 : ∀ G : SimpleGraph (Fin 24), G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
    (∀ v : Fin 24, G.Adj 0 v ↔ 1 ≤ v.val ∧ v.val ≤ 6) →
    (∀ i j : Fin 17, i < j →
      (G.Adj (Fin.natAdd 7 i) (Fin.natAdd 7 j) ↔
        (0xd18bd18ba3168c74634668da3d1d1a6b77 : Nat).testBit (j.val*(j.val-1)/2+i.val) = true)) →
    ∀ M : Finset (Fin 24), (∀ v ∈ M, 7 ≤ v.val) → M.card = 6 →
    (∀ S : Finset (Fin 24), (∀ v ∈ S, v.val < 4 ∨ v ∈ M) → ¬ G.IsNClique 3 S) →
    (∀ S : Finset (Fin 24), (∀ v ∈ S, 4 ≤ v.val ∧ v ∉ M) → ¬ Gᶜ.IsNClique 4 S) →
    (∀ x ∈ M, ∃ y ∈ M, ∃ z ∈ M, y ≠ z ∧ G.Adj x y ∧ G.Adj x z) → (∃ a ∈ M, ∃ b ∈ M, ∃ c ∈ M, ∃ d ∈ M, ∃ e ∈ M, G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d e ∧ G.Adj e a) →
    False := by
  intro G hK hI h0 hblk M hM hc tri ind hsplit hsplit2
  have H : Hyp G M := ⟨hK, hI, h0, Γ2 G hblk, hM, hc, tri, ind⟩
  obtain ⟨j, hj, G1, M1, H1, hrep1⟩ := ο5 H hsplit hsplit2
  obtain ⟨G2, M2, H2, hm2, s1, s2, s3, s4⟩ := ο7 H1
  have hrep : ∀ v : Fin 24, v ∈ M2 ↔ 7 ≤ v.val ∧ (κ9.getD j 0).testBit (v.val - 7) = true :=
    fun v => (hm2 v).trans (hrep1 v)
  interval_cases j
  · exact ξ3 0x1453 τ3 τ4 H2 hrep ⟨s1, s2, s3, s4⟩ _ _ _ _ ο9 ρ0
  · exact ξ3 0x2cd ψ8 ψ9 H2 hrep ⟨s1, s2, s3, s4⟩ _ _ _ _ ρ8 ρ9
  · exact ξ3 0x45b Γ0 Γ1 H2 hrep ⟨s1, s2, s3, s4⟩ _ _ _ _ τ0 τ1

end P17Glue

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := P17Glue.τ5
