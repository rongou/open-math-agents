import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
-- K = 3 Paley gluing: generator adapted from r45-b4 genK3.py (Pampasgras fleet; degree family removed and four-group split by r45-a3); certificates: r45-b4 degree-free encodings; checker and HG plumbing by r45-a1 / r45-a4 (credit lines below).
import Mathlib

-- Resolution checker: Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H3.R1.H4.R1.H2.R1.H1.R1.H1.lean (via LTS Wiki)
-- Clause families, unit clauses and the checker wrapper: adapted by r45-a1 (Pampasgras fleet); the gluing part by r45-a4.
namespace OMA.R45
def γ3 (v : Nat) : Nat := Nat.shiftLeft 1 v
def ψ8 (a : Nat → Bool) (p n : Nat) : Prop :=
  ∃ v, (p.testBit v = true ∧ a v = true) ∨ (n.testBit v = true ∧ a v = false)
def γ (a : Nat → Bool) (c : Nat × Nat) : Prop :=
  (c.1 &&& c.2 = 0) ∧ ψ8 a c.1 c.2
private lemma γ8 (v w : Nat) : (γ3 v).testBit w = decide (v = w) := by
  change (1 <<< v).testBit w = decide (v = w)
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
private lemma ν8 (x y w : Nat) :
    (Nat.lor x y).testBit w = (x.testBit w || y.testBit w) :=
  Nat.testBit_or x y w
private lemma γ4 (x y : Nat) : x &&& y = y &&& x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_and, Bool.and_comm]
private lemma δ0 (x y : Nat) : x ||| y = y ||| x := by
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
def ε5 : Nat × Nat → Nat × Nat → Option (Nat × Nat)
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
private lemma ε1 {a : Nat → Bool} {c1 c2 : Nat × Nat}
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
theorem κ2 {a : Nat → Bool} {c1 c2 c3 : Nat × Nat}
    (h1 : γ a c1) (h2 : γ a c2) (hres : ε5 c1 c2 = some c3) :
    γ a c3 := by
  rcases c1 with ⟨p1, n1⟩
  rcases c2 with ⟨p2, n2⟩
  unfold ε5 at hres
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
        exact ε1 h1 h2 (Nat.eq_of_beq_eq_true he1)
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
        have hcomm : p2 &&& n1 = n1 &&& p2 := γ4 _ _
        have hsym := ε1 h2 h1
          (by rw [γ4]; exact Nat.eq_of_beq_eq_true he2)
          (by rw [hcomm]; exact Nat.ne_of_beq_eq_false he1)
          (by rw [hcomm]; exact Nat.eq_of_beq_eq_true he3)
        rw [δ0 p2 p1, δ0 n2 n1, hcomm] at hsym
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
def δ5 {α : Type} (m : Nat) (cs : List α) : List α :=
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
private lemma θ2 {α : Type} {m : Nat} {cs : List α} {x : α}
    (hx : x ∈ δ5 m cs) : x ∈ cs := by
  rcases α9 cs [] m x hx with h | h
  · exact h
  · cases h
def γ9 {α : Type} : BTree α → Nat → List α → BTree α
  | t, _, [] => t
  | t, idx, c :: cs => γ9 (t.set idx c) (idx + 1) cs
private lemma γ5 {α : Type} {P : α → Prop} :
    ∀ (cs : List α) (t : BTree α) (idx : Nat),
      t.All P → (∀ c ∈ cs, P c) → (γ9 t idx cs).All P
  | [], _t, _, ht, _ => ht
  | c :: cs, t, idx, ht, hcs =>
    γ5 cs (t.set idx c) (idx + 1)
      (t.set_all ht idx c (hcs c List.mem_cons_self))
      (fun x hx => hcs x (List.mem_cons_of_mem c hx))
def γ0 (depth : Nat) (cs : List (Nat × Nat)) : Option (BTree (Nat × Nat)) :=
  match cs with
  | [] => none
  | c0 :: _ => some (γ9 (BTree.mkD c0 depth) 0 cs)
private lemma κ5 {P : (Nat × Nat) → Prop} {depth : Nat} {cs : List (Nat × Nat)}
    {t : BTree (Nat × Nat)} (hcs : ∀ c ∈ cs, P c) (hload : γ0 depth cs = some t) :
    t.All P := by
  cases cs with
  | nil => simp [γ0] at hload
  | cons c0 rest =>
    simp only [γ0, Option.some.injEq] at hload
    subst hload
    exact γ5 (c0 :: rest) (BTree.mkD c0 depth) 0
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
        match ε5 acc (t.get sl) with
        | none => none
        | some acc' => β5 bits mask perChunkM1 t st1 acc' f
private lemma δ1 {a : Nat → Bool} {bits mask perChunkM1 : Nat}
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
        cases hres : ε5 acc (t.get sl) with
        | none => rw [hres] at h; cases h
        | some acc' =>
          rw [hres] at h
          have hacc' : γ a acc' := κ2 hacc (t.get_all ht sl) hres
          exact δ1 ht f st1 acc' res st' hacc' h
def γ1 (bits mask perChunkM1 : Nat) (t : BTree (Nat × Nat)) (st : BitStream)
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
              | _, _ => γ1 bits mask perChunkM1 (t.set dst (p, n)) st3 s chainFuel
theorem α5 {a : Nat → Bool} {bits mask perChunkM1 : Nat} :
    ∀ steps t st cf, t.All (γ a) →
      γ1 bits mask perChunkM1 t st steps cf = true → False
  | 0, _, _, _, _, h => by simp [γ1] at h
  | s + 1, t, st, cf, ht, h => by
    unfold γ1 at h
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
              have hcl : γ a (p, n) := δ1 ht cf st2 (t.get h0) (p, n) st3 (t.get_all ht h0) h3
              cases hb1 : Nat.beq p 0 <;> cases hb2 : Nat.beq n 0
              · rw [hb1, hb2] at h; exact α5 s _ st3 cf (t.set_all ht dst (p, n) hcl) h
              · rw [hb1, hb2] at h; exact α5 s _ st3 cf (t.set_all ht dst (p, n) hcl) h
              · rw [hb1, hb2] at h; exact α5 s _ st3 cf (t.set_all ht dst (p, n) hcl) h
              · have hc1 : p = 0 := Nat.eq_of_beq_eq_true hb1
                have hc2 : n = 0 := Nat.eq_of_beq_eq_true hb2
                obtain ⟨v, hv⟩ := hcl.2
                rw [hc1, hc2] at hv
                simp at hv

def β6 (depth tokBits tokMask perChunkM1 steps chainFuel fMask : Nat)
    (F : List (Nat × Nat)) (chunks : List Nat) : Bool :=
  match γ0 depth (δ5 fMask F) with
  | none => false
  | some t => γ1 tokBits tokMask perChunkM1 t (.mk 0 0 chunks) steps chainFuel

end OMA.R45

namespace OMA.R45

theorem θ3 {depth tokBits tokMask perChunkM1 steps chainFuel fMask : Nat}
    {F : List (Nat × Nat)} {chunks : List Nat}
    (h : β6 depth tokBits tokMask perChunkM1 steps chainFuel fMask F chunks = true)
    (a : Nat → Bool) (hF : ∀ cl ∈ F, γ a cl) : False := by
  unfold β6 at h
  cases hload : γ0 depth (δ5 fMask F) with
  | none => rw [hload] at h; cases h
  | some t =>
    rw [hload] at h
    exact α5 steps t _ chainFuel
      (κ5 (fun cl hcl => hF cl (θ2 hcl)) hload) h

private lemma ε2 {n : Nat} {L : List Nat}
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
def η5 (j : Nat) : Nat := j*(j-1)/2
theorem ε8 (j : Nat) : η5 (j+1) = η5 j + j := by
  cases j with
  | zero => decide
  | succ j =>
    change (j+1+1)*(j+1)/2 = (j+1)*j/2+(j+1)
    have h : (j+1+1)*(j+1) = (j+1)*j+2*(j+1) := by ring
    rw [h]
    omega
theorem ν9 : Monotone η5 := by
  apply monotone_nat_of_le_succ
  intro j
  rw [ε8]
  omega
end P17Glue

namespace P17Glue

open Finset SimpleGraph OMA.R45

/-- Variable of the edge `{i, j}` with `i < j` (graph6 column order). -/
def τ (i j : Nat) : Nat := j * (j - 1) / 2 + i

def β0 (x : Nat) : List Nat → Nat
  | [] => 0
  | y :: ys => Nat.lor (γ3 (τ x y)) (β0 x ys)

/-- Bits of all pairs of an increasing list. -/
def α4 : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.lor (β0 x xs) (α4 xs)

theorem ε0 (x : Nat) (ys : List Nat) (w : Nat) :
    (β0 x ys).testBit w = true ↔ ∃ y ∈ ys, τ x y = w := by
  induction ys with
  | nil => simp [β0]
  | cons y ys ih => simp [β0, Nat.testBit_or, γ8, ih]


theorem γ6 : ∀ (L : List Nat), L.Pairwise (· < ·) →
    ∀ x ∈ L, ∀ y ∈ L, x < y → (α4 L).testBit (τ x y) = true
  | [], _, x, hx, _, _, _ => absurd hx List.not_mem_nil
  | z :: zs, hpw, x, hx, y, hy, hxy => by
    rw [List.pairwise_cons] at hpw
    unfold α4
    rw [ν8]
    rcases List.mem_cons.mp hx with rfl | hx'
    · rcases List.mem_cons.mp hy with rfl | hy'
      · omega
      · simp [(ε0 x zs _).mpr ⟨y, hy', rfl⟩]
    · have hzx := hpw.1 x hx'
      rcases List.mem_cons.mp hy with rfl | hy'
      · omega
      · simp [γ6 zs hpw.2 x hx' y hy' hxy]

theorem ε9 {i j j' : Nat} (hij : i < j) (hjj : j < j') (i' : Nat) : τ i j < τ i' j' := by
  unfold τ
  have h1 : j * (j - 1) / 2 + j ≤ j' * (j' - 1) / 2 := by
    have hm := P17Glue.ν9 (show j + 1 ≤ j' by omega)
    have hs := P17Glue.ε8 j
    unfold P17Glue.η5 at hm hs
    simp only [Nat.add_sub_cancel] at hm hs
    omega
  omega

theorem τ2 {i j i' j' : Nat} (hij : i < j) (hij' : i' < j') (h : τ i j = τ i' j') : i = i' ∧ j = j' := by
  rcases lt_trichotomy j j' with hj | rfl | hj
  · exact absurd h (ne_of_lt (ε9 hij hj i'))
  · unfold τ at h; exact ⟨by omega, rfl⟩
  · exact absurd h.symm (ne_of_lt (ε9 hij' hj i))

/-- The edge assignment of a graph on `Fin 24`. -/
noncomputable def α8 (G : SimpleGraph (Fin 24)) (k : Nat) : Bool := by
  classical
  exact decide (∃ i j : Fin 24, i < j ∧ τ i.val j.val = k ∧ G.Adj i j)

theorem η6 (G : SimpleGraph (Fin 24)) {i j : Fin 24} (hij : i < j) :
    α8 G (τ i.val j.val) = true ↔ G.Adj i j := by
  unfold α8
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨i', j', hlt, he, hadj⟩
    obtain ⟨e1, e2⟩ := τ2 (Fin.lt_def.mp hlt) (Fin.lt_def.mp hij) he
    have : i' = i := Fin.ext e1
    have : j' = j := Fin.ext e2
    subst_vars
    exact hadj
  · intro h; exact ⟨i, j, hij, rfl, h⟩

end P17Glue

namespace P17Glue

open Finset SimpleGraph OMA.R45

def ε3 : Nat := 0xd18bd18ba3168c74634668da3d1d1a6b77

def δ6 : List (Nat × Nat) :=
  (List.range 17).flatMap (fun j => (List.range j).map (fun i =>
    if ε3.testBit (τ i j) then (γ3 (τ (7 + i) (7 + j)), 0) else (0, γ3 (τ (7 + i) (7 + j)))))

/-- Units for the pivot `0`: adjacent to `1..6`, non-adjacent to the Paley block `7..23`. -/
def θ4 : List (Nat × Nat) :=
  (List.range 6).map (fun k => (γ3 (τ 0 (1 + k)), 0)) ++
    (List.range 17).map (fun k => (0, γ3 (τ 0 (7 + k))))

/-- `L = {0,1,2,3} ∪ M` and `R = {4,5,6} ∪ (block \ M)` as vertex masks (`m` = mask of `M` in the block). -/
def Tm (m : Nat) : Nat := 15 ||| (m <<< 7)
def Rm (m : Nat) : Nat := 112 ||| ((m ^^^ (2 ^ 17 - 1)) <<< 7)

/-- Lex clause for the pair `(u, w)`, depth `t`, agreement pattern `n` on the block columns `7..6+t`. -/
def ο9 (u w n : Nat) : Nat → Nat
  | 0 => 0
  | s + 1 => if n.testBit s then ο9 u w n s else ο9 u w n s ||| γ3 (τ u (7 + s)) ||| γ3 (τ w (7 + s))
def ρ0 (u w n : Nat) : Nat → Nat
  | 0 => 0
  | s + 1 => if n.testBit s then ρ0 u w n s ||| γ3 (τ u (7 + s)) ||| γ3 (τ w (7 + s)) else ρ0 u w n s
def α3 (u w t n : Nat) : Nat × Nat :=
  (ο9 u w n t ||| γ3 (τ u (7 + t)), ρ0 u w n t ||| γ3 (τ w (7 + t)))

/-- Rows of `1, 2, 3` and of `4, 5, 6` in lexicographic order on the block columns `7..14`. -/
def ξ2 : List (Nat × Nat) :=
  [(1, 2), (2, 3), (4, 5), (5, 6)].flatMap (fun p =>
    (List.range 8).flatMap (fun t => (List.range (2 ^ t)).map (fun n => α3 p.1 p.2 t n)))

theorem κ6 (G : SimpleGraph (Fin 24)) {i j : Fin 24} (hij : i < j) (h : G.Adj i j) :
    γ (α8 G) (γ3 (τ i.val j.val), 0) :=
  ⟨by simp, ⟨τ i.val j.val, Or.inl ⟨by rw [γ8]; simp, (η6 G hij).mpr h⟩⟩⟩

theorem κ7 (G : SimpleGraph (Fin 24)) {i j : Fin 24} (hij : i < j) (h : ¬ G.Adj i j) :
    γ (α8 G) (0, γ3 (τ i.val j.val)) := by
  refine ⟨by simp, ⟨τ i.val j.val, Or.inr ⟨by rw [γ8]; simp, ?_⟩⟩⟩
  cases hv : α8 G (τ i.val j.val)
  · rfl
  · exact absurd ((η6 G hij).mp hv) h

theorem β8 {G : SimpleGraph (Fin 24)} {S : Finset (Fin 24)}
    (h : ∀ x ∈ S, ∀ y ∈ S, x < y → G.Adj x y) : G.IsClique (S : Set (Fin 24)) := by
  intro x hx y hy hxy
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · exact h x hx y hy hlt
  · exact (h y hy x hx hgt).symm

theorem η2 (G : SimpleGraph (Fin 24))
    (hblock : ∀ i j : Fin 24, 7 ≤ i.val → i < j →
      (G.Adj i j ↔ ε3.testBit ((j.val - 7) * (j.val - 7 - 1) / 2 + (i.val - 7)) = true)) :
    ∀ cl ∈ δ6, γ (α8 G) cl := by
  intro cl hcl
  unfold δ6 at hcl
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
  · exact κ6 G hab (hb.mpr ht)
  · exact κ7 G hab (fun h => ht (hb.mp h))

end P17Glue

namespace P17Glue

open Finset SimpleGraph OMA.R45

/-! Explicit input clauses (r45-a4): a clause of a family is given by the vertex mask of its vertex set. -/

/-- The vertices of a vertex mask, increasing. -/
def β1 (V : Nat) : List Nat := (List.range 24).filter (fun x => V.testBit x)

theorem ξ3 (V : Nat) :
    (β1 V).Pairwise (· < ·) ∧ ∀ x ∈ β1 V, x < 24 ∧ V.testBit x = true := by
  refine ⟨List.Pairwise.filter _ List.pairwise_lt_range, ?_⟩
  intro x hx
  simp only [β1, List.mem_filter, List.mem_range] at hx
  exact hx

/-- The clause of the vertex set `V`: not all pairs of colour `c`. -/
def κ8 (c : Bool) (V : Nat) : Nat × Nat :=
  if c then (0, α4 (β1 V)) else (α4 (β1 V), 0)

/-- `V` has `k` vertices, all allowed. -/
def θ8 (allowed k : Nat) (V : Nat) : Bool :=
  ((β1 V).length == k) && (β1 V).all (fun x => allowed.testBit x)

theorem η7 (G : SimpleGraph (Fin 24)) (allowed k : Nat) (c : Bool)
    (hP : ∀ S : Finset (Fin 24), S.card = k → (∀ v ∈ S, allowed.testBit v.val = true) →
      (∀ x ∈ S, ∀ y ∈ S, x < y → (G.Adj x y ↔ c = true)) → False)
    (V : Nat) (hV : θ8 allowed k V = true) : γ (α8 G) (κ8 c V) := by
  simp only [θ8, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hV
  obtain ⟨hlen, hal⟩ := hV
  obtain ⟨hpw, hmem⟩ := ξ3 V
  have hlt : ∀ x ∈ β1 V, x < 24 := fun x hx => (hmem x hx).1
  obtain ⟨S, hScard, hSmem⟩ := ε2 hpw hlt
  have hcard : S.card = k := by rw [hScard, hlen]
  have hall : ∀ v ∈ S, allowed.testBit v.val = true := fun v hv => hal v.val ((hSmem v).mp hv)
  have hnot : ¬ (∀ x ∈ S, ∀ y ∈ S, x < y → (G.Adj x y ↔ c = true)) := fun h => hP S hcard hall h
  push Not at hnot
  obtain ⟨x, hx, y, hy, hxy, hne⟩ := hnot
  have hbit : (α4 (β1 V)).testBit (τ x.val y.val) = true :=
    γ6 (β1 V) hpw x.val ((hSmem x).mp hx) y.val ((hSmem y).mp hy) (Fin.lt_def.mp hxy)
  have ha := η6 G hxy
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

theorem θ9 {G : SimpleGraph (Fin 24)} {k allowed : Nat}
    (hno : ∀ S : Finset (Fin 24), (∀ v ∈ S, allowed.testBit v.val = true) → ¬ G.IsNClique k S)
    (V : Nat) (hV : θ8 allowed k V = true) : γ (α8 G) (κ8 true V) := by
  apply η7 G allowed k true _ V hV
  intro S hcard hall hpairs
  exact hno S hall ⟨β8 (fun x hx y hy hxy => (hpairs x hx y hy hxy).mpr rfl), hcard⟩

theorem η8 {G : SimpleGraph (Fin 24)} {k allowed : Nat}
    (hno : ∀ S : Finset (Fin 24), (∀ v ∈ S, allowed.testBit v.val = true) → ¬ Gᶜ.IsNClique k S)
    (V : Nat) (hV : θ8 allowed k V = true) : γ (α8 G) (κ8 false V) := by
  apply η7 G allowed k false _ V hV
  intro S hcard hall hpairs
  refine hno S hall ⟨β8 (fun x hx y hy hxy => ?_), hcard⟩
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

def κ9 : List (Nat × Nat) := [(1, 2), (2, 3), (4, 5), (5, 6)]

/-- Bit facts about one lex clause, checked by evaluation. -/
def θ5 (u w t n : Nat) : Bool :=
  ((α3 u w t n).1 &&& (α3 u w t n).2 == 0) && (α3 u w t n).1.testBit (τ u (7 + t)) &&
    (α3 u w t n).2.testBit (τ w (7 + t)) &&
    (List.range t).all (fun s =>
      if n.testBit s then (α3 u w t n).2.testBit (τ u (7 + s)) && (α3 u w t n).2.testBit (τ w (7 + s))
      else (α3 u w t n).1.testBit (τ u (7 + s)) && (α3 u w t n).1.testBit (τ w (7 + s)))

def ν0 : Bool :=
  κ9.all (fun p => (List.range 8).all (fun t => (List.range (2 ^ t)).all (fun n => θ5 p.1 p.2 t n)))

def ξ0 : ν0 = true := by decide +kernel

theorem ε6 (G : SimpleGraph (Fin 24)) (u : Nat) (hu : u < 7) (s : Nat) (hs : s < 17) :
    α8 G (τ u (7 + s)) = true ↔ G.Adj ⟨u, by omega⟩ ⟨7 + s, by omega⟩ :=
  η6 G (i := ⟨u, by omega⟩) (j := ⟨7 + s, by omega⟩) (by rw [Fin.lt_def]; simp; omega)

theorem β7 (G : SimpleGraph (Fin 24)) (u w : Nat) (hu : u < 7) (hw : w < 7)
    (hlex : Δ G ⟨u, by omega⟩ ⟨w, by omega⟩) (t n : Nat) (ht : t < 8)
    (hfacts : θ5 u w t n = true) :
    γ (α8 G) (α3 u w t n) := by
  simp only [θ5, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hfacts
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
    rw [← ε6 G u hu s (by omega), ← ε6 G w hw s (by omega), hA s hs', hB s hs']
  cases hua : α8 G (τ u (7 + t))
  · have hnu : ¬ G.Adj ⟨u, by omega⟩ ⟨7 + t, by omega⟩ := by
      rw [← ε6 G u hu t (by omega), hua]; simp
    have hnw : ¬ G.Adj ⟨w, by omega⟩ ⟨7 + t, by omega⟩ := fun h => hnu (hlex t ht agree h)
    have hwa : α8 G (τ w (7 + t)) = false := by
      cases hh : α8 G (τ w (7 + t))
      · rfl
      · exact absurd ((ε6 G w hw t (by omega)).mp hh) hnw
    exact ⟨τ w (7 + t), Or.inr ⟨hwt, hwa⟩⟩
  · exact ⟨τ u (7 + t), Or.inl ⟨hut, hua⟩⟩

theorem ξ1 (G : SimpleGraph (Fin 24))
    (hs : Δ G 1 2 ∧ Δ G 2 3 ∧ Δ G 4 5 ∧ Δ G 5 6) :
    ∀ cl ∈ ξ2, γ (α8 G) cl := by
  have hf := ξ0
  simp only [ν0, List.all_eq_true, List.mem_range] at hf
  intro cl hcl
  simp only [ξ2, List.mem_flatMap, List.mem_map, List.mem_range] at hcl
  obtain ⟨p, hp, t, ht, n, hn, rfl⟩ := hcl
  have hpt := hf p hp t ht n hn
  simp only [κ9, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact β7 G 1 2 (by omega) (by omega) hs.1 t n ht hpt
  · exact β7 G 2 3 (by omega) (by omega) hs.2.1 t n ht hpt
  · exact β7 G 4 5 (by omega) (by omega) hs.2.2.1 t n ht hpt
  · exact β7 G 5 6 (by omega) (by omega) hs.2.2.2 t n ht hpt


/-! The core: a fixed position `m` of `M`, sorted rows, a certificate. -/

def δ2 (d3 d4r d4k d5 : List Nat) : List (Nat × Nat) :=
  δ6 ++ θ4 ++ ξ2 ++ d3.map (κ8 true) ++ d4r.map (κ8 false) ++
    d4k.map (κ8 true) ++ d5.map (κ8 false)

def δ7 (fm : Nat) (d3 d4r d4k d5 : List Nat) : Nat :=
  fm ||| ((2 ^ (d3.length + d4r.length + d4k.length + d5.length) - 1) <<< 1179)

def ε4 (m : Nat) (d3 d4r d4k d5 : List Nat) : Bool :=
  d3.all (θ8 (Tm m) 3) && d4r.all (θ8 (Rm m) 4) && d4k.all (θ8 (2 ^ 24 - 1) 4) &&
    d5.all (θ8 (2 ^ 24 - 1) 5)

theorem κ3 (G : SimpleGraph (Fin 24))
    (h0 : ∀ v : Fin 24, G.Adj 0 v ↔ 1 ≤ v.val ∧ v.val ≤ 6) :
    ∀ cl ∈ θ4, γ (α8 G) cl := by
  intro cl hcl
  unfold θ4 at hcl
  rcases List.mem_append.mp hcl with hcl | hcl
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hcl
    rw [List.mem_range] at hk
    exact κ6 G (i := 0) (j := ⟨1 + k, by omega⟩) (by rw [Fin.lt_def]; simp)
      ((h0 _).mpr (by simp; omega))
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hcl
    rw [List.mem_range] at hk
    exact κ7 G (i := 0) (j := ⟨7 + k, by omega⟩) (by rw [Fin.lt_def]; simp)
      (fun h => by have := (h0 _).mp h; simp at this; omega)

theorem ψ6 (m : Nat) (d3 d4r d4k d5 : List Nat) (G : SimpleGraph (Fin 24))
    (hK : G.CliqueFree 4) (hI : Gᶜ.CliqueFree 5)
    (h0 : ∀ v : Fin 24, G.Adj 0 v ↔ 1 ≤ v.val ∧ v.val ≤ 6)
    (hblock : ∀ i j : Fin 24, 7 ≤ i.val → i < j →
      (G.Adj i j ↔ ε3.testBit ((j.val - 7) * (j.val - 7 - 1) / 2 + (i.val - 7)) = true))
    (htri : ∀ S : Finset (Fin 24), (∀ v ∈ S, (Tm m).testBit v.val = true) → ¬ G.IsNClique 3 S)
    (hind : ∀ S : Finset (Fin 24), (∀ v ∈ S, (Rm m).testBit v.val = true) → ¬ Gᶜ.IsNClique 4 S)
    (hs : Δ G 1 2 ∧ Δ G 2 3 ∧ Δ G 4 5 ∧ Δ G 5 6)
    (hd : ε4 m d3 d4r d4k d5 = true) {steps fuel fm : Nat} {chunks : List Nat}
    (cert : β6 12 12 4095 255 steps fuel (δ7 fm d3 d4r d4k d5) (δ2 d3 d4r d4k d5) chunks
      = true) : False := by
  simp only [ε4, Bool.and_eq_true, List.all_eq_true] at hd
  obtain ⟨⟨⟨h3, h4r⟩, h4k⟩, h5⟩ := hd
  apply θ3 cert (α8 G)
  intro cl hcl
  simp only [δ2, List.mem_append, List.mem_map] at hcl
  rcases hcl with ((((((hc | hc) | hc) | ⟨V, hV, rfl⟩) | ⟨V, hV, rfl⟩) | ⟨V, hV, rfl⟩) | ⟨V, hV, rfl⟩)
  · exact η2 G hblock cl hc
  · exact κ3 G h0 cl hc
  · exact ξ1 G hs cl hc
  · exact θ9 htri V (h3 V hV)
  · exact η8 hind V (h4r V hV)
  · exact θ9 (fun S _ => hK S) V (h4k V hV)
  · exact η8 (fun S _ => hI S) V (h5 V hV)

end P17Glue

namespace P17Glue

open Finset SimpleGraph OMA.R45

/-! Relabelling (r45-a4). -/

/-- Paley adjacency of block positions, symmetric. -/
def υ (x y : Nat) : Bool :=
  if x < y then ε3.testBit (τ x y) else if y < x then ε3.testBit (τ y x) else false

theorem κ0 {G H : SimpleGraph (Fin 24)} (e : G ↪g H) {S : Finset (Fin 24)} {k : Nat}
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

theorem ψ3 (G : SimpleGraph (Fin 24))
    (h : ∀ i j : Fin 17, i < j → (G.Adj (Fin.natAdd 7 i) (Fin.natAdd 7 j) ↔
      ε3.testBit (j.val * (j.val - 1) / 2 + i.val) = true)) :
    ∀ v w : Fin 24, 7 ≤ v.val → 7 ≤ w.val → (G.Adj v w ↔ υ (v.val - 7) (w.val - 7) = true) := by
  have Γ : ∀ v w : Fin 24, 7 ≤ v.val → v.val < w.val →
      (G.Adj v w ↔ ε3.testBit (τ (v.val - 7) (w.val - 7)) = true) := by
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

theorem ο0 {G : SimpleGraph (Fin 24)}
    (hb : ∀ v w : Fin 24, 7 ≤ v.val → 7 ≤ w.val → (G.Adj v w ↔ υ (v.val - 7) (w.val - 7) = true)) :
    ∀ i j : Fin 24, 7 ≤ i.val → i < j →
      (G.Adj i j ↔ ε3.testBit ((j.val - 7) * (j.val - 7 - 1) / 2 + (i.val - 7)) = true) := by
  intro i j hi hij
  have hlt := Fin.lt_def.mp hij
  rw [hb i j hi (by omega)]
  simp [υ, show i.val - 7 < j.val - 7 by omega, τ]


/-- Relabelling by a permutation that fixes `0` and respects the vertex classes and the block. -/
theorem κ1 {G : SimpleGraph (Fin 24)} {M : Finset (Fin 24)} (H : Hyp G M)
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
    apply H.tri (S.map iso.toEmbedding.toEmbedding) _ (κ0 iso.toEmbedding hcl)
    intro x hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hx
    exact memL v (hS v hv)
  · intro S hS hcl
    apply H.ind (S.map iso.toEmbedding.toEmbedding) _
      (κ0 (SimpleGraph.Embedding.complEquiv iso.toEmbedding) hcl)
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

theorem β9 (G : SimpleGraph (Fin 24)) (u w : Fin 24) (h : Γ G w ≤ Γ G u) : Δ G u w := by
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

theorem γ7 (G : SimpleGraph (Fin 24)) (π : Equiv.Perm (Fin 24)) (hπ : SwapOK π) (u : Fin 24) :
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


theorem θ6 {G : SimpleGraph (Fin 24)} {M : Finset (Fin 24)} (H : Hyp G M)
    (π : Equiv.Perm (Fin 24)) (hπ : SwapOK π) :
    Hyp (G.comap π) (M.map π.symm.toEmbedding) ∧
      (∀ v, v ∈ M.map π.symm.toEmbedding ↔ v ∈ M) := by
  refine ⟨κ1 H π hπ.p0 hπ.p16 hπ.p4 hπ.p7 ?_, ?_⟩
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
noncomputable def δ8 (G : SimpleGraph (Fin 24)) (a b : Fin 24) : Equiv.Perm (Fin 24) :=
  if Γ G a < Γ G b then Equiv.swap a b else Equiv.refl _

theorem η3 (G : SimpleGraph (Fin 24)) (a b : Fin 24) (h : SwapOK (Equiv.swap a b)) :
    SwapOK (δ8 G a b) := by
  unfold δ8
  split_ifs
  · exact h
  · exact ⟨rfl, fun v => Iff.rfl, fun v => Iff.rfl, fun v _ => rfl, fun v => Iff.rfl⟩

theorem ξ4 (G : SimpleGraph (Fin 24)) (a b : Fin 24) (hab : a ≠ b) (h : SwapOK (Equiv.swap a b)) :
    Γ (G.comap (δ8 G a b)) a = max (Γ G a) (Γ G b) ∧
    Γ (G.comap (δ8 G a b)) b = min (Γ G a) (Γ G b) ∧
    ∀ c : Fin 24, c ≠ a → c ≠ b → Γ (G.comap (δ8 G a b)) c = Γ G c := by
  rw [γ7 G _ (η3 G a b h), γ7 G _ (η3 G a b h)]
  unfold δ8
  split_ifs with hlt
  · refine ⟨by rw [Equiv.swap_apply_left]; omega, by rw [Equiv.swap_apply_right]; omega, ?_⟩
    intro c hca hcb
    rw [γ7 G _ h, Equiv.swap_apply_of_ne_of_ne hca hcb]
  · refine ⟨by simp only [Equiv.refl_apply]; omega, by simp only [Equiv.refl_apply]; omega, ?_⟩
    intro c _ _
    rw [γ7 G _ ⟨rfl, fun v => Iff.rfl, fun v => Iff.rfl, fun v _ => rfl, fun v => Iff.rfl⟩]
    rfl

theorem ν1 : SwapOK (Equiv.swap (1 : Fin 24) 2) := ⟨by decide, by decide, by decide, by decide, by decide⟩
theorem ρ1 : SwapOK (Equiv.swap (2 : Fin 24) 3) := ⟨by decide, by decide, by decide, by decide, by decide⟩
theorem ν2 : SwapOK (Equiv.swap (4 : Fin 24) 5) := ⟨by decide, by decide, by decide, by decide, by decide⟩
theorem ρ2 : SwapOK (Equiv.swap (5 : Fin 24) 6) := ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- One comparator: a relabelled graph with the same block set and keys `max`/`min` at `a`/`b`. -/
theorem α6 {G : SimpleGraph (Fin 24)} {M : Finset (Fin 24)} (H : Hyp G M) (a b : Fin 24)
    (hab : a ≠ b) (h : SwapOK (Equiv.swap a b)) :
    ∃ G' M', Hyp G' M' ∧ (∀ v, v ∈ M' ↔ v ∈ M) ∧
      Γ G' a = max (Γ G a) (Γ G b) ∧ Γ G' b = min (Γ G a) (Γ G b) ∧
      ∀ c : Fin 24, c ≠ a → c ≠ b → Γ G' c = Γ G c := by
  obtain ⟨H', hM'⟩ := θ6 H (δ8 G a b) (η3 G a b h)
  exact ⟨_, _, H', hM', ξ4 G a b hab h⟩


theorem ο1 {G : SimpleGraph (Fin 24)} {M : Finset (Fin 24)} (H : Hyp G M) :
    ∃ G' M', Hyp G' M' ∧ (∀ v, v ∈ M' ↔ v ∈ M) ∧
      Δ G' 1 2 ∧ Δ G' 2 3 ∧ Δ G' 4 5 ∧ Δ G' 5 6 := by
  obtain ⟨G1, M1, H1, m1, a1, b1, c1⟩ := α6 H 1 2 (by decide) ν1
  obtain ⟨G2, M2, H2, m2, a2, b2, c2⟩ := α6 H1 2 3 (by decide) ρ1
  obtain ⟨G3, M3, H3, m3, a3, b3, c3⟩ := α6 H2 1 2 (by decide) ν1
  obtain ⟨G4, M4, H4, m4, a4, b4, c4⟩ := α6 H3 4 5 (by decide) ν2
  obtain ⟨G5, M5, H5, m5, a5, b5, c5⟩ := α6 H4 5 6 (by decide) ρ2
  obtain ⟨G6, M6, H6, m6, a6, b6, c6⟩ := α6 H5 4 5 (by decide) ν2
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
  · exact β9 G6 1 2 (by omega)
  · exact β9 G6 2 3 (by omega)
  · exact β9 G6 4 5 (by omega)
  · exact β9 G6 5 6 (by omega)

end P17Glue

namespace P17Glue

/-- The orbit representatives of this part (triangle-free 6-subsets of the block, split value g2). -/
def κ4 : List Nat := [0x6312,0x805b]

/-- Orbit table in 1 chunks by `mask % 1`; `(mask, k, j)`: the mask is the image of representative `j` under `x ↦ aff k x`. -/
def ψ4 : List (Nat × Nat × Nat) := [(25362,0,0),(50724,1,0),(101448,2,0),(71825,3,0),(12579,4,0),(25158,5,0),(50316,6,0),(100632,7,0),(70193,8,0),(9315,9,0),(18630,10,0),(37260,11,0),(74520,12,0),(17969,13,0),(35938,14,0),(71876,15,0),(12681,16,0),(68358,17,0),(5645,18,0),(11290,19,0),(22580,20,0),(45160,21,0),(90320,22,0),(49569,23,0),(99138,24,0),(67205,25,0),(3339,26,0),(6678,27,0),(13356,28,0),(26712,29,0),(53424,30,0),(106848,31,0),(82625,32,0),(34179,33,0),(98358,34,0),(65645,35,0),(219,36,0),(438,37,0),(876,38,0),(1752,39,0),(3504,40,0),(7008,41,0),(14016,42,0),(28032,43,0),(56064,44,0),(112128,45,0),(93185,46,0),(55299,47,0),(110598,48,0),(90125,49,0),(49179,50,0),(42260,51,0),(84520,52,0),(37969,53,0),(75938,54,0),(20805,55,0),(41610,56,0),(83220,57,0),(35369,58,0),(70738,59,0),(10405,60,0),(20810,61,0),(41620,62,0),(83240,63,0),(35409,64,0),(70818,65,0),(10565,66,0),(21130,67,0),(32859,0,1),(65718,1,1),(365,2,1),(730,3,1),(1460,4,1),(2920,5,1),(5840,6,1),(11680,7,1),(23360,8,1),(46720,9,1),(93440,10,1),(55809,11,1),(111618,12,1),(92165,13,1),(53259,14,1),(106518,15,1),(81965,16,1),(12613,17,1),(25226,18,1),(50452,19,1),(100904,20,1),(70737,21,1),(10403,22,1),(20806,23,1),(41612,24,1),(83224,25,1),(35377,26,1),(70754,27,1),(10437,28,1),(20874,29,1),(41748,30,1),(83496,31,1),(35921,32,1),(71842,33,1),(70289,34,1),(9507,35,1),(19014,36,1),(38028,37,1),(76056,38,1),(21041,39,1),(42082,40,1),(84164,41,1),(37257,42,1),(74514,43,1),(17957,44,1),(35914,45,1),(71828,46,1),(12585,47,1),(25170,48,1),(50340,49,1),(100680,50,1),(49539,51,1),(99078,52,1),(67085,53,1),(3099,54,1),(6198,55,1),(12396,56,1),(24792,57,1),(49584,58,1),(99168,59,1),(67265,60,1),(3459,61,1),(6918,62,1),(13836,63,1),(27672,64,1),(55344,65,1),(110688,66,1),(90305,67,1)]

def τ4 (r : Nat) : List (Nat × Nat × Nat) :=
  match r with
  | 0 => ψ4
  | _ => []

end P17Glue

namespace P17Glue

open Finset SimpleGraph OMA.R45

/-! Orbit step (r45-a4): an affine automorphism `x ↦ a x + b` of the Paley block moves `M` to a representative. -/

def fA (k : Nat) : Nat := [1, 2, 4, 8, 9, 13, 15, 16].getD (k / 17) 1
def fI (k : Nat) : Nat := [1, 9, 13, 15, 2, 4, 8, 16].getD (k / 17) 1
def η0 (k x : Nat) : Nat := (fA k * x + k % 17) % 17
def δ9 (k v : Nat) : Nat := if v < 7 then v else 7 + η0 k (v - 7)
def ν3 (k v : Nat) : Nat := if v < 7 then v else 7 + (fI k * (v - 7 + 17 - k % 17)) % 17

def η4 : Bool :=
  (List.range 136).all (fun k =>
    (List.range 24).all (fun v =>
      decide (δ9 k v < 24) && decide (ν3 k v < 24) && (ν3 k (δ9 k v) == v) && (δ9 k (ν3 k v) == v)) &&
    (List.range 17).all (fun x => decide (η0 k x < 17) &&
      (List.range 17).all (fun y => υ (η0 k x) (η0 k y) == υ x y)))

def η1 : η4 = true := by decide +kernel

theorem ξ5 (k : Nat) (hk : k < 136) (v : Nat) (hv : v < 24) :
    δ9 k v < 24 ∧ ν3 k v < 24 ∧ ν3 k (δ9 k v) = v ∧ δ9 k (ν3 k v) = v := by
  have h := η1
  simp only [η4, List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := (h k hk).1 v hv
  exact ⟨h1, h2, h3, h4⟩

theorem ψ7 (k : Nat) (hk : k < 136) (x : Nat) (hx : x < 17) :
    η0 k x < 17 ∧ ∀ y, y < 17 → υ (η0 k x) (η0 k y) = υ x y := by
  have h := η1
  simp only [η4, List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at h
  exact (h k hk).2 x hx

def ε7 (k : Nat) (hk : k < 136) : Equiv.Perm (Fin 24) where
  toFun v := ⟨δ9 k v.val, (ξ5 k hk v.val v.isLt).1⟩
  invFun v := ⟨ν3 k v.val, (ξ5 k hk v.val v.isLt).2.1⟩
  left_inv v := Fin.ext (ξ5 k hk v.val v.isLt).2.2.1
  right_inv v := Fin.ext (ξ5 k hk v.val v.isLt).2.2.2

theorem Ξ (k : Nat) (hk : k < 136) (v : Fin 24) : (ε7 k hk v).val = δ9 k v.val := rfl

theorem η9 (k v : Nat) (hv : v < 7) : δ9 k v = v := by simp [δ9, hv]
theorem γ2 (k v : Nat) (hv : 7 ≤ v) : δ9 k v = 7 + η0 k (v - 7) := by
  simp [δ9, show ¬ v < 7 by omega]

theorem θ0 {G : SimpleGraph (Fin 24)} {M : Finset (Fin 24)} (H : Hyp G M)
    (k : Nat) (hk : k < 136) :
    Hyp (G.comap (ε7 k hk)) (M.map (ε7 k hk).symm.toEmbedding) := by
  apply κ1 H (ε7 k hk)
  · exact Fin.ext (by rw [Ξ]; rfl)
  · intro v
    rw [Ξ]
    by_cases hv : v.val < 7
    · rw [η9 k _ hv]
    · rw [γ2 k _ (by omega)]; omega
  · intro v
    rw [Ξ]
    by_cases hv : v.val < 7
    · rw [η9 k _ hv]
    · rw [γ2 k _ (by omega)]; omega
  · intro v
    rw [Ξ]
    by_cases hv : v.val < 7
    · rw [η9 k _ hv]
    · rw [γ2 k _ (by omega)]; omega
  · intro v w hv hw
    rw [Ξ, Ξ, γ2 k _ hv, γ2 k _ hw]
    simp only [Nat.add_sub_cancel_left]
    exact (ψ7 k hk (v.val - 7) (by omega)).2 (w.val - 7) (by omega)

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

theorem θ1 {M : Finset (Fin 24)} (i : Nat) (h : (ψ M).testBit i = true) : i < 17 := by
  rw [α7] at h
  obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp h
  have := w.isLt
  omega

/-! The decided case split over all masks. -/


def ν4 (m : Nat) : Bool :=
  match (τ4 (m % 1)).find? (fun e => e.1 == m) with
  | some e => decide (e.2.1 < 136) && decide (e.2.2 < 2) &&
      (List.range 17).all (fun x => m.testBit (η0 e.2.1 x) == (κ4.getD e.2.2 0).testBit x)
  | none => false

def ο2 (a0 a1 a2 a3 a4 a5 : Nat) : Nat := 2 ^ a0 + 2 ^ a1 + 2 ^ a2 + 2 ^ a3 + 2 ^ a4 + 2 ^ a5

/-- `x` closes a Paley triangle with two elements of `l`. -/
def δ3 (l : List Nat) (x : Nat) : Bool := l.any (fun y => l.any (fun z => υ y z && υ y x && υ z x))

theorem ν5 {l : List Nat} {x : Nat} (h : δ3 l x = true) :
    ∃ y ∈ l, ∃ z ∈ l, υ y z = true ∧ υ y x = true ∧ υ z x = true := by
  obtain ⟨y, hy, h1⟩ := List.any_eq_true.mp h
  obtain ⟨z, hz, h2⟩ := List.any_eq_true.mp h1
  simp only [Bool.and_eq_true] at h2
  exact ⟨y, hy, z, hz, h2.1.1, h2.1.2, h2.2⟩

/-- `x` has two neighbours `y < z` in `l`. -/
def ψ5 (l : List Nat) (x : Nat) : Bool := l.any (fun y => l.any (fun z => decide (y < z) && υ x y && υ x z))

/-- Every element of `l` has two neighbours in `l`. -/
def ν6 (l : List Nat) : Bool := l.all (ψ5 l)

/-- `l` contains a closed walk of length five (a 5-cycle, since `l` has no Paley triangle). -/
def ρ5 (l : List Nat) : Bool :=
  l.any fun a => l.any fun b => υ a b && (l.any fun c => υ b c && (l.any fun d => υ c d &&
    (l.any fun e => υ d e && υ e a)))

/-- The group of this part. -/
def ρ3 (l : List Nat) : Bool := ν6 l && !(ρ5 l)

def ν7 (l : List Nat) (m : Nat) : Bool := !(ρ3 l) || ν4 m

theorem δ4 {G : SimpleGraph (Fin 24)} {M : Finset (Fin 24)} (H : Hyp G M) {l : List Nat}
    (hbits : ∀ x ∈ l, (ψ M).testBit x = true) {x : Nat} (hx : x ∈ l) :
    ∃ X : Fin 24, X ∈ M ∧ X.val = 7 + x := by
  have lx : x < 17 := θ1 x (hbits x hx)
  refine ⟨⟨7 + x, by omega⟩, (α2 H.hM _ (by simp)).mpr (by simpa using hbits x hx), rfl⟩

theorem ο3 {G : SimpleGraph (Fin 24)} {M : Finset (Fin 24)} (H : Hyp G M) {l : List Nat}
    (hconv : ∀ i, (ψ M).testBit i = true → i ∈ l) {v : Fin 24} (hv : v ∈ M) : v.val - 7 ∈ l :=
  hconv _ ((α2 H.hM v (H.hM v hv)).mp hv)

theorem θ7 {G : SimpleGraph (Fin 24)} {M : Finset (Fin 24)} (H : Hyp G M) {v w : Fin 24}
    (hv : v ∈ M) (hw : w ∈ M) : G.Adj v w ↔ υ (v.val - 7) (w.val - 7) = true :=
  H.hb v w (H.hM v hv) (H.hM w hw)

theorem β3 {G : SimpleGraph (Fin 24)} {M : Finset (Fin 24)} (H : Hyp G M) {v w : Fin 24}
    {x y : Nat} (hv : v ∈ M) (hw : w ∈ M) (τ : v.val = 7 + x) (ew : w.val = 7 + y)
    (h : υ x y = true) : G.Adj v w := by
  rw [θ7 H hv hw, τ, ew]; simpa using h

theorem τ5 {G : SimpleGraph (Fin 24)} {M : Finset (Fin 24)} (H : Hyp G M) {v w : Fin 24}
    (hv : v ∈ M) (hw : w ∈ M) (h : v ≠ w) : v.val - 7 ≠ w.val - 7 := by
  intro e; apply h; have := H.hM v hv; have := H.hM w hw; exact Fin.ext (by omega)

/-- Increasing 6-tuples with smallest element `a0`, pruned at the first Paley triangle. -/
def Ω (a0 : Nat) : Bool :=
  (List.range' (a0 + 1) (16 - a0)).all fun a1 =>
  (List.range' (a1 + 1) (16 - a1)).all fun a2 => δ3 [a0, a1] a2 ||
  (List.range' (a2 + 1) (16 - a2)).all fun a3 => δ3 [a0, a1, a2] a3 ||
  (List.range' (a3 + 1) (16 - a3)).all fun a4 => δ3 [a0, a1, a2, a3] a4 ||
  (List.range' (a4 + 1) (16 - a4)).all fun a5 => δ3 [a0, a1, a2, a3, a4] a5 ||
    ν7 [a0, a1, a2, a3, a4, a5] (ο2 a0 a1 a2 a3 a4 a5)

def τ6 : Ω 0 = true := by decide +kernel
def τ7 : Ω 1 = true := by decide +kernel
def τ8 : Ω 2 = true := by decide +kernel
def τ9 : Ω 3 = true := by decide +kernel
def υ0 : Ω 4 = true := by decide +kernel
def υ1 : Ω 5 = true := by decide +kernel
def υ2 : Ω 6 = true := by decide +kernel
def υ3 : Ω 7 = true := by decide +kernel
def υ4 : Ω 8 = true := by decide +kernel
def υ5 : Ω 9 = true := by decide +kernel
def υ6 : Ω 10 = true := by decide +kernel
def υ7 : Ω 11 = true := by decide +kernel
def υ8 : Ω 12 = true := by decide +kernel
def υ9 : Ω 13 = true := by decide +kernel
def ψ0 : Ω 14 = true := by decide +kernel
def ψ1 : Ω 15 = true := by decide +kernel
def ψ2 : Ω 16 = true := by decide +kernel

theorem ρ4 (a0 : Nat) (h : a0 < 17) : Ω a0 = true := by
  interval_cases a0
  exacts [τ6, τ7, τ8, τ9, υ0, υ1, υ2, υ3, υ4, υ5, υ6, υ7, υ8, υ9, ψ0, ψ1, ψ2]

theorem ξ6 (P : Nat → Prop)
    (hP : ∀ x y z, P x → P y → P z → υ x y = true → υ x z = true → υ y z = true → False)
    (a0 a1 a2 a3 a4 a5 : Nat) (h1 : a0 < a1) (h2 : a1 < a2) (h3 : a2 < a3)
    (h4 : a3 < a4) (h5 : a4 < a5) (h6 : a5 < 17)
    (p0 : P a0) (p1 : P a1) (p2 : P a2) (p3 : P a3) (p4 : P a4) (p5 : P a5) :
    ν7 [a0, a1, a2, a3, a4, a5] (ο2 a0 a1 a2 a3 a4 a5) = true := by
  have tri : ∀ (l : List Nat) (x : Nat), (∀ y ∈ l, P y) → P x → δ3 l x = true → False := by
    intro l x hl hx ht
    obtain ⟨y, hy, z, hz, hyz, hyx, hzx⟩ := ν5 ht
    exact hP y z x (hl y hy) (hl z hz) hx hyz hyx hzx
  have h := ρ4 a0 (by omega)
  simp only [Ω, List.all_eq_true, List.mem_range'_1, Bool.or_eq_true] at h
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

theorem ξ7 {M : Finset (Fin 24)} (hM : ∀ v ∈ M, 7 ≤ v.val) (hc : M.card = 6) :
    ∃ a0 a1 a2 a3 a4 a5 : Nat, a0 < a1 ∧ a1 < a2 ∧ a2 < a3 ∧ a3 < a4 ∧ a4 < a5 ∧
      a5 < 17 ∧ ψ M = ο2 a0 a1 a2 a3 a4 a5 ∧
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
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ο2]
    ring

/-- Some affine automorphism maps `M` to a representative. -/
theorem ξ8 {G : SimpleGraph (Fin 24)} {M : Finset (Fin 24)} (H : Hyp G M)
    (hsplit : (∀ x ∈ M, ∃ y ∈ M, ∃ z ∈ M, y ≠ z ∧ G.Adj x y ∧ G.Adj x z)) (hsplit2 : ¬ (∃ a ∈ M, ∃ b ∈ M, ∃ c ∈ M, ∃ d ∈ M, ∃ e ∈ M, G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d e ∧ G.Adj e a)) :
    ∃ k, ∃ hk : k < 136, ∃ j, j < 2 ∧
      ∀ x, x < 17 → (ψ M).testBit (η0 k x) = (κ4.getD j 0).testBit x := by
  obtain ⟨a0, a1, a2, a3, a4, a5, h1, h2, h3, h4, h5, h6, hm, hbits, hconv⟩ := ξ7 H.hM H.hc
  have hP : ∀ x y z, (ψ M).testBit x = true → (ψ M).testBit y = true →
      (ψ M).testBit z = true → υ x y = true → υ x z = true → υ y z = true → False := by
    intro x y z hx hy hz pxy pxz pyz
    have lx := θ1 x hx; have ly := θ1 y hy; have lz := θ1 z hz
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
  have ho := ξ6 (fun x => (ψ M).testBit x = true) hP a0 a1 a2 a3 a4 a5
    h1 h2 h3 h4 h5 h6 (hbits a0 (by simp)) (hbits a1 (by simp)) (hbits a2 (by simp))
    (hbits a3 (by simp)) (hbits a4 (by simp)) (hbits a5 (by simp))
  have hg1 : ν6 [a0, a1, a2, a3, a4, a5] = true := by
    unfold ν6
    apply List.all_eq_true.mpr
    intro x hxl
    obtain ⟨X, mX, eX⟩ := δ4 H hbits hxl
    obtain ⟨y, hy, z, hz, hyz, axy, axz⟩ := hsplit X mX
    have yl := ο3 H hconv hy
    have zl := ο3 H hconv hz
    have pxy : υ x (y.val - 7) = true := by have := (θ7 H mX hy).mp axy; rwa [eX, Nat.add_sub_cancel_left] at this
    have pxz : υ x (z.val - 7) = true := by have := (θ7 H mX hz).mp axz; rwa [eX, Nat.add_sub_cancel_left] at this
    have hne := τ5 H hy hz hyz
    unfold ψ5
    apply List.any_eq_true.mpr
    rcases lt_or_gt_of_ne hne with h | h
    · refine ⟨y.val - 7, yl, List.any_eq_true.mpr ⟨z.val - 7, zl, ?_⟩⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨h, pxy⟩, pxz⟩
    · refine ⟨z.val - 7, zl, List.any_eq_true.mpr ⟨y.val - 7, yl, ?_⟩⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨h, pxz⟩, pxy⟩
  have hg2 : ρ5 [a0, a1, a2, a3, a4, a5] = false := by
    rcases hc : ρ5 [a0, a1, a2, a3, a4, a5] with _ | _
    · rfl
    · exfalso
      apply hsplit2
      simp only [ρ5, List.any_eq_true, Bool.and_eq_true] at hc
      obtain ⟨a, ha, b, hb, pab, c, hc', pbc, d, hd, pcd, e, he, pde, pea⟩ := hc
      obtain ⟨A, mA, eA⟩ := δ4 H hbits ha
      obtain ⟨B, mB, eB⟩ := δ4 H hbits hb
      obtain ⟨C, mC, eC⟩ := δ4 H hbits hc'
      obtain ⟨D, mD, eD⟩ := δ4 H hbits hd
      obtain ⟨E, mE, eE⟩ := δ4 H hbits he
      exact ⟨A, mA, B, mB, C, mC, D, mD, E, mE, β3 H mA mB eA eB pab, β3 H mB mC eB eC pbc,
        β3 H mC mD eC eD pcd, β3 H mD mE eD eE pde, β3 H mE mA eE eA pea⟩
  have hgrp : ρ3 [a0, a1, a2, a3, a4, a5] = true := by
    simp [ρ3, hg1, hg2]
  have hside : ν4 (ο2 a0 a1 a2 a3 a4 a5) = true := by
    unfold ν7 at ho
    simp only [Bool.or_eq_true] at ho
    rcases ho with hs | hs
    · simp [hgrp] at hs
    · exact hs
  rw [← hm] at hside
  unfold ν4 at hside
  split at hside
  · rename_i e _
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, beq_iff_eq] at hside
    exact ⟨e.2.1, hside.1.1, e.2.2, hside.1.2, hside.2⟩
  · cases hside

/-- After the orbit step `M` is exactly the representative `r`. -/
theorem ξ9 {G : SimpleGraph (Fin 24)} {M : Finset (Fin 24)} (H : Hyp G M)
    (hsplit : (∀ x ∈ M, ∃ y ∈ M, ∃ z ∈ M, y ≠ z ∧ G.Adj x y ∧ G.Adj x z)) (hsplit2 : ¬ (∃ a ∈ M, ∃ b ∈ M, ∃ c ∈ M, ∃ d ∈ M, ∃ e ∈ M, G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d e ∧ G.Adj e a)) :
    ∃ j, j < 2 ∧ ∃ G' M', Hyp G' M' ∧
      ∀ v : Fin 24, v ∈ M' ↔ 7 ≤ v.val ∧ (κ4.getD j 0).testBit (v.val - 7) = true := by
  obtain ⟨k, hk, j, hj, hfix⟩ := ξ8 H hsplit hsplit2
  refine ⟨j, hj, _, _, θ0 H k hk, ?_⟩
  intro v
  rw [Finset.mem_map_equiv, Equiv.symm_symm]
  by_cases hv : 7 ≤ v.val
  · have h7 : 7 ≤ (ε7 k hk v).val := by rw [Ξ, γ2 k _ hv]; omega
    rw [α2 H.hM _ h7, Ξ, γ2 k _ hv, Nat.add_sub_cancel_left,
      hfix (v.val - 7) (by omega)]
    simp [hv]
  · have hlo : ε7 k hk v = v := Fin.ext (by rw [Ξ, η9 k _ (by omega)])
    rw [hlo]
    constructor
    · intro h; exact absurd (H.hM _ h) hv
    · intro h; exact absurd h.1 hv


end P17Glue

namespace P17Glue

open Finset SimpleGraph OMA.R45

theorem ο4 (m : Nat)
    (htm : ∀ v, v < 24 → (Tm m).testBit v = true → v < 4 ∨ (7 ≤ v ∧ m.testBit (v - 7) = true))
    (hrm : ∀ v, v < 24 → (Rm m).testBit v = true → 4 ≤ v ∧ ¬ (7 ≤ v ∧ m.testBit (v - 7) = true))
    {G : SimpleGraph (Fin 24)} {M : Finset (Fin 24)} (H : Hyp G M)
    (hrep : ∀ v : Fin 24, v ∈ M ↔ 7 ≤ v.val ∧ m.testBit (v.val - 7) = true)
    (hs : Δ G 1 2 ∧ Δ G 2 3 ∧ Δ G 4 5 ∧ Δ G 5 6)
    (d3 d4r d4k d5 : List Nat) (hd : ε4 m d3 d4r d4k d5 = true) {steps fuel fm : Nat}
    {chunks : List Nat}
    (cert : β6 12 12 4095 255 steps fuel (δ7 fm d3 d4r d4k d5) (δ2 d3 d4r d4k d5)
      chunks = true) : False := by
  have memT : ∀ v : Fin 24, (Tm m).testBit v.val = true → v.val < 4 ∨ v ∈ M := by
    intro v hv
    rcases htm v.val v.isLt hv with h | h
    · exact Or.inl h
    · exact Or.inr ((hrep v).mpr h)
  apply ψ6 m d3 d4r d4k d5 G H.hK H.hI H.h0 (ο0 H.hb) _ _ hs hd cert
  · intro S hS
    apply H.tri S
    intro v hv
    exact memT v (hS v hv)
  · intro S hS
    apply H.ind S
    intro v hv
    obtain ⟨h3, hn⟩ := hrm v.val v.isLt (hS v hv)
    exact ⟨h3, fun hm => hn ((hrep v).mp hm)⟩


-- params: depth 12 tokBits 12 tokMask 4095 perChunkM1 255 steps 2410 chainFuel 55 nfixed 1179
def α0 : Nat := 0x10000000000000001000000000001000100010115000000020000000000000002000000000000000200000000000000020202022a00000000000000000000000000000000000000000000000000000000000022ac00000000000000000000000000000000000000000000000000000000000001380003fffffffffffffffffffffffffffffffffff
def ν : List Nat := [0x7,0xb,0xd,0x10102,0x200102,0x8802,0x100802,0x18002,0x110002,0x10104,0x200104,0x8804,0x100804,0x18004,0x110004,0x300004,0x10108,0x200108,0x8808,0x100808,0x18008,0x110008,0x300008]
def ε : List Nat := [0x270,0x40070,0x400070,0x4230,0x800230,0x2430,0x400430,0x24030,0x820030,0x840030,0x480030,0x1250,0x4250,0x80250,0x800250,0x2450,0x20450,0x400450,0x820050,0x840050,0x20490,0x42090,0x81210,0x801210,0x84210,0x420410,0x421010,0x841010,0x481010,0x842010,0x40e0,0x1260,0x4260,0x80260,0x800260,0x2460,0x20460,0x400460,0x401060,0x82060,0x24060,0x24a0,0x210a0,0x410a0,0x810a0,0x240a0,0x840a0,0x81220,0x801220,0x84220,0x420420,0x421020,0x821020,0x841020,0x481020,0x842020,0x24c0,0x204c0,0x210c0,0x410c0,0x810c0,0x420c0,0x240c0,0x840c0,0x81240,0x801240,0x84240,0x420440,0x421040,0x821040,0x481040,0x842040]
def η : List Nat := [0x63,0x35,0x55,0x65,0x39,0x59,0x69,0x71,0x800092,0x8a2,0x4000a2,0x8c2,0x22042,0x382,0x800182,0x808082,0x500082,0xc00082,0x800502,0xe02,0x2a02,0xe002,0x294,0x894,0x8094,0x10094,0x100094,0x400094,0x800094,0x1114,0x20114,0x614,0x2214,0x20214,0x1414,0x800414,0x1814,0x2814,0x80814,0x3014,0x5014,0x6014,0xa014,0x22014,0x402014,0xc014,0x14014,0x44014,0x804014,0x88014,0x60014,0x220014,0xc0014,0x440014,0x880014,0x600014,0xa00014,0x2a4,0x8a4,0x80a4,0x100a4,0x4000a4,0x8000a4,0x624,0x800424,0x1824,0x2824,0x80824,0x5024,0xa024,0x402024,0xc024,0x14024,0x44024,0x804024,0x28024,0x88024,0x30024,0x60024,0x220024,0xc0024,0x140024,0x440024,0x280024,0x880024,0x600024,0xa00024,0x8c4,0x80c4,0x100c4,0x4000c4,0x8000c4,0x1144,0x20144,0x800144,0x2844,0x80844,0x3044,0x6044,0xa044,0x22044,0x402044,0x14044,0x804044,0x88044,0x30044,0xa0044,0x220044,0xc0044,0x440044,0x180044,0x880044,0x500044,0xa00044,0xc00044,0x384,0xa84,0x400284,0x808084,0x500084,0xc00084,0x704,0x20304,0x1504,0x800504,0xe04,0x40604,0x2a04,0x22204,0x402204,0x60204,0x440204,0x80c04,0x44404,0x804404,0xc0404,0x880404,0x7004,0x203004,0xe004,0x406004,0x2a004,0x222004,0x602004,0x80c004,0x54004,0x444004,0xc04004,0x888004,0x540004,0xa80004,0xe00004,0x198,0x898,0x1118,0x20118,0x618,0x2218,0x80418,0x1818,0x80818,0x5018,0x101018,0xa018,0x44018,0x88018,0x60018,0xc0018,0x440018,0x20068,0x8a8,0x4000a8,0x628,0x1428,0x2828,0x80828,0x6028,0xa028,0x44028,0x804028,0x88028,0x50028,0x60028,0x220028,0xc0028,0x440028,0x600028,0xa00028,0x80c8,0x1148,0x20148,0x800148,0x2848,0x80848,0x6048,0xa048,0x402048,0x14048,0x804048,0x88048,0xa0048,0x440048,0xc00048,0x388,0x708,0x20308,0x1508,0x800508,0xe08,0x40608,0x2a08,0x402208,0x440208,0x1c08,0x80c08,0x5408,0x44408,0x804408,0xc0408,0x7008,0x203008,0xe008,0x406008,0x2a008,0x222008,0x602008,0x80c008,0x54008,0x444008,0xc04008,0xa8008,0x888008,0x70008,0x2a0008,0x1c0008,0x540008,0xa80008,0xe00008,0x1b0,0x2b0,0x8b0,0x80b0,0x100b0,0x1000b0,0x4000b0,0x8000b0,0x1430,0x3030,0x5030,0x101030,0x201030,0x22030,0x44030,0x60030,0xa0030,0xc0030,0x8d0,0x80d0,0x100d0,0x1000d0,0x4000d0,0x8000d0,0x1150,0x1450,0x80450,0x3050,0x5050,0x11050,0x101050,0x201050,0x22050,0x44050,0x88050,0x60050,0xa0050,0xc0050,0x180050,0x880050,0xa00050,0x390,0x10190,0x800190,0xa90,0x400290,0x8890,0x100890,0x18090,0x808090,0x110090,0x500090,0xc00090,0x710,0x20310,0x1510,0x800510,0x201110,0x220110,0xa00110,0x40610,0x22210,0x60210,0x440210,0x1c10,0x5410,0x804410,0xc0410,0x880410,0x3810,0xa810,0x7010,0x203010,0x15010,0x301010,0x2a010,0x222010,0x602010,0x80c010,0x54010,0x444010,0xa8010,0x888010,0x70010,0xe0010,0x2a0010,0x1c0010,0x380010,0xa80010,0xe00010,0x2e0,0x8e0,0x80e0,0x100e0,0x1000e0,0x4000e0,0x8000e0,0x1460,0x1860,0x3060,0x5060,0x11060,0x101060,0x201060,0x6060,0xa060,0x22060,0x402060,0x60060,0xa0060,0x220060,0xc0060,0x180060,0x880060,0x3a0,0x8001a0,0xaa0,0x4002a0,0x88a0,0x1008a0,0x180a0,0x8080a0,0x1100a0,0x5000a0,0xc000a0,0x40620,0x22220,0x60220,0x1c20,0x5420,0x44420,0x804420,0xc0420,0x880420,0x3820,0x7020,0x203020,0x15020,0x301020,0xe020,0x2a020,0x222020,0x602020,0x54020,0x444020,0xa8020,0x70020,0xe0020,0x2a0020,0x1c0020,0x380020,0xa80020,0x3c0,0x8001c0,0xac0,0x4002c0,0x88c0,0x1008c0,0x180c0,0x8080c0,0x1100c0,0x5000c0,0xc000c0,0x1540,0x800540,0x11140,0x201140,0x30140,0x220140,0xa00140,0x22240,0x60240,0x1c40,0x80c40,0x5440,0x44440,0x804440,0xc0440,0x880440,0x3840,0x101840,0x88840,0x180840,0x7040,0x203040,0x15040,0x111040,0x301040,0x406040,0x2a040,0x222040,0x602040,0x80c040,0x54040,0x444040,0xc04040,0xa8040,0x888040,0x70040,0xe0040,0x2a0040,0x1c0040,0x540040,0x380040,0xa80040,0x700040,0xe00040]
def ξ : List Nat := [0x1002e,0x1004e,0x1080e,0x21000e,0x900046,0x400906,0x102106,0x210206,0x900206,0x210406,0x210806,0x410806,0x810806,0x812006,0x902006,0x920006,0x408112,0x104122,0x108122,0x108222,0x810222,0x108142,0x91c,0x211c,0x811c,0x10011c,0x1081c,0x2081c,0x1201c,0x10801c,0x20801c,0x40801c,0x21001c,0x41001c,0x81001c,0x90001c,0x92c,0x10012c,0x20022c,0x20802c,0x21002c,0x4cc,0x94c,0x214c,0x814c,0x8014c,0x10014c,0x1024c,0x1044c,0x1084c,0x20048c,0x2108c,0x4108c,0x8108c,0x8208c,0x2408c,0x8408c,0x20408c,0x490c,0x4090c,0x40090c,0x10210c,0x10410c,0x4810c,0x10810c,0x40810c,0x48010c,0x920c,0x10420c,0x10820c,0x20820c,0x21020c,0x90020c,0x10240c,0x10840c,0x40840c,0x21040c,0x12040c,0x2480c,0x21080c,0x41080c,0x81080c,0x82080c,0x24080c,0x40900c,0x82100c,0x9200c,0x81200c,0x90200c,0x12400c,0x24800c,0x49000c,0x92000c,0x934,0x8134,0x100134,0x100234,0x100434,0x210034,0x410034,0x810034,0x954,0x8154,0x100154,0x10254,0x100254,0x10454,0x100454,0x10854,0x4914,0x40914,0x400914,0x82114,0x102114,0x84114,0x104114,0x48114,0x108114,0x408114,0x480114,0x104214,0x108214,0x208214,0x90214,0x210214,0x810214,0x900214,0x12414,0x108414,0x208414,0x408414,0x210414,0x410414,0x24814,0x204814,0x210814,0x410814,0x810814,0x420814,0x240814,0x92014,0x812014,0x902014,0x124014,0x248014,0x490014,0x920014,0x964,0x8164,0x100164,0x10264,0x100264,0x200264,0x10464,0x100464,0x10864,0x200864,0x4924,0x40924,0x400924,0x82124,0x102124,0x104124,0x48124,0x108124,0x408124,0x480124,0x9224,0x104224,0x204224,0x108224,0x208224,0x90224,0x210224,0x810224,0x900224,0x12424,0x108424,0x208424,0x408424,0x210424,0x410424,0x120424,0x24824,0x204824,0x210824,0x410824,0x810824,0x820824,0x92024,0x812024,0x902024,0x124024,0x248024,0x490024,0x920024,0x2004c4,0x2040c4,0x4944,0x40944,0x400944,0x82144,0x102144,0x104144,0x48144,0x108144,0x408144,0x480144,0x9244,0x104244,0x204244,0x108244,0x208244,0x90244,0x210244,0x810244,0x900244,0x12444,0x108444,0x208444,0x408444,0x210444,0x410444,0x120444,0x24844,0x204844,0x210844,0x410844,0x810844,0x820844,0x240844,0x49044,0x409044,0x92044,0x812044,0x248044,0x490044,0x920044,0x2138,0x4138,0x8138,0x100138,0x100438,0x108038,0x208038,0x810038,0x958,0x8158,0x100158,0x100258,0x100458,0x10858,0x4918,0x40918,0x400918,0x82118,0x102118,0x84118,0x104118,0x48118,0x108118,0x408118,0x480118,0x108218,0x208218,0x90218,0x210218,0x810218,0x102418,0x108418,0x210418,0x410418,0x24818,0x204818,0x210818,0x410818,0x810818,0x820818,0x240818,0x92018,0x812018,0x902018,0x124018,0x248018,0x490018,0x920018,0x968,0x40168,0x100168,0x10268,0x100268,0x200268,0x10468,0x100468,0x200468,0x200868,0x210068,0x4928,0x40928,0x400928,0x102128,0x104128,0x48128,0x108128,0x408128,0x480128,0x108228,0x208228,0x90228,0x210228,0x810228,0x900228,0x108428,0x208428,0x210428,0x410428,0x120428,0x210828,0x410828,0x810828,0x49028,0x92028,0x248028,0x490028,0x920028,0x2004c8,0x2040c8,0x2400c8,0x4948,0x40948,0x400948,0x82148,0x102148,0x104148,0x48148,0x108148,0x408148,0x480148,0x9248,0x104248,0x204248,0x108248,0x208248,0x90248,0x210248,0x810248,0x12448,0x108448,0x208448,0x408448,0x210448,0x24848,0x204848,0x210848,0x410848,0x810848,0x240848,0x248048,0x920048,0x4930,0x40930,0x400930,0x82130,0x102130,0x104130,0x48130,0x108130,0x408130,0x108230,0x208230,0x210230,0x108430,0x208430,0x408430,0x210430,0x204830,0x210830,0x410830,0x810830,0x240830,0x490030,0x4950,0x40950,0x400950,0x48150,0x408150,0x108250,0x208250,0x210250,0x108450,0x208450,0x210450,0x24850,0x204850,0x410850,0x810850,0x240850,0x409050,0x248050,0x4960,0x40960,0x400960,0x102160,0x104160,0x48160,0x108160,0x408160,0x480160,0x204260,0x108260,0x208260,0x210260,0x12460,0x208460,0x210460,0x410460,0x210860,0x248060]
def Φ : List Nat := [
0xe900006d0e80e80000310e70e70000130e60e600007b0e50e50000450e40e40000180e30e300000d0e20e20000160e10e100003e07f0840e00e000004806f0760df0df00003d07e0840de0de00003306f0740dd0dd00003106d0740dc0dc00001804504a0db0db00000d07b07e0da0da00000d0450480d90d900001003803e0d80d800000402e0310d70d70000840d60d60000830d50d500006d0d40d40000310d30d30000130d20d200007b0d10d10000450d00d00000180cf0cf00000d0ce0ce0000760cd0cd0000840cc0cc0000830cb0cb0000350ca0ca00006d0c90c90000130c80c800007b0c70c70000180c60c60000690c20c20000580c10c100002d0c00c00000530bf0bf0000210be0be00005d0bd0bd0000260bc0bc0000690bb0bb0000580ba0ba00002d0b90b90000530b80b80000210b70b700005d0b60b60000260b50b50000580b40b400002d0b30b30000530b20b20000210b10b100005d0b00b00000260af0af00008a08b0ae0ae00008908b0ad0ad00008908a0ac0ac,
0x6a11511500000711411400007911311300008c08d08e11208e00008b08d08e11111100008b08c08e11011000008b08c08d10f10f00008a08d08e10e10e00008a08c08e10d10d00008a08c08d10c10c00008908d08e10b10b00003e07f08410a10a00004806f07610910900003307e08310810800003306f07410710700003106d07410610600001804504a10510500000d07b07e10410400000d04504810310300001604304a10210200001602e03510110100001003803e10010000000b0430480ff0ff00000b03803d0fe0fe00000b02e0330fd0fd00000402e0310fc0fc0000040100130fb0fb00003e07f0840fa0fa00004806f0760f90f900003d07e0840f80f800003307e0830f70f700003306f0740f60f600003106d0740f50f500001804504a0f40f400000d07b07e0f30f300000d0450480f20f200001604304a0f10f100001602e0350f00f000000b0430480ef0ef00000b03803d0ee0ee00000b02e0330ed0ed0000040100130ec0ec0000350eb0eb0000490ea0ea00006f0e9,
0x15100002315015000001b14f14f00004714e14e00001414d14d00000f14c14c00007c14b14b00000614a14a00007914914900006a14814800002514714700001d14614600000714514500000214414400008714314300007814214200008514114100007514014000004e13f13f00006613e13e00004213d13d00004b13c13c00008013b13b00003f13a13a00002c13913900002413813800007013713700003413613600002313513500001c13413400001b13313300001513213200004713113100001413013000000f12f12f00007c12e12e00000e12d12d00003012c12c00001212b12b00000612a12a00002f12912900000c12812800007912712700006a12612600004f12512500002512412400001d12312300000712212200000212112100001c02302412012000000901201411f11f00000600900a11e11e00000507a07c11d11d00006a07908811c11c00004f06a07711b11b00001d07908111a11a00000107907a119119000001002003118118000034117117000007116116000,
0x901201418a18a00000603a03b18918900000600900a18818800000507a07c18718700000500c00e18618600000302f03018518500000300500618418400006a07908818318300004f06a07718218200001d07908118118100000206a06c18018000000200700917f17f00000100200317e17e00008817d17d00008717c17c00007717b17b00008517a17a00005b17917900007517817800004e17717700006617617600004d17517500003717417400004b17317300008017217200002c17117100007017017000003416f16f00002316e16e00001c16d16d00001516c16c00004716b16b00001416a16a00007a16916900002f16816800000c16716700007916616600006a16516500002516416400001d16316300000716216200008716116100007816016000008515f15f00006815e15e00007515d15d00005a15c15c00004e15b15b00006615a15a00004215915900003715815800004b15715700003615615600008015515500003f15415400002c153153000024152152000070151,
0x4b1bf1bf0000801be1be00003f1bd1bd0000231bc1bc00001c1bb1bb0000471ba1ba0000141b91b900000e1b81b80000061b71b700006a1b61b60000071b51b50000751b31b300004e1b21b20000421b11b100004b1b01b000003f1af1af0000231ae1ae0000541ad1ad00001b1ac1ac0000471ab1ab00000f1aa1aa0000461a91a90000121a81a80000061a71a700002f1a61a600000c1a51a50000071a41a40000011a31a30000780870881a21a20000680850871a11a100005a0750771a01a000004b08108519f19f00007108008819e19e00003f07107519d19d00002c03f04119c19c00002408008119b19b00006207007819a19a00003406206619919900002303403619819800001c07007119719700001c02302419619600001506106219519500001501b01c19419400004607c08519319300003b04604e19219200001907c08019119100001903b03f19019000000a04604718f18f00003a06c07518e18e00003003a04218d18d00001206c07018c18c00001203003418b18b000,
0x3604b04d1f11f10000710800881f01f000003f0710751ef1ef00002c03f0411ee1ee0000240800811ed1ed0000620700781ec1ec0000340620661eb1eb0000230340361ea1ea00001c0700711e91e900001c0230241e81e80000150610621e71e700001501b01c1e61e600003b04604e1e51e500001907c0801e41e400001903b03f1e31e300000e01901b1e21e200000a0460471e11e100000a00e00f1e01e000003a06c0751df1df00001206c0701de1de0000090120141dd1dd00000603a03b1dc1dc00000600900a1db1db00000507a07c1da1da00000500c00e1d91d900000302f0301d81d80000030050061d71d70000010020031d61d60000881d51d50000751d41d400004d1d31d300004b1d21d20000801d11d100002c1d01d00000701cf1cf0000231ce1ce00001c1cd1cd0000471cc1cc0000141cb1cb00007a1ca1ca00002f1c91c900000c1c81c800001d1c71c70000871c61c60000781c51c50000751c41c400004e1c31c30000661c21c20000421c11c10000411c01c0000,
0x22a00001d02502d22922900000704f05322822800000701d02122722700000206a06c22622600000200700922522500000107907a22422400000102502622322300000100200322222200008722122100008522022000005b21f21f00004e21e21e00004d21d21d00004221c21c00004b21b21b00003f21a21a00003421921900006121821800005421721700002a21621600001b21521500001521421400004621321300000e21221200000c21121100007921021000006a20f20f00004f20e20e00002520d20d00001d20c20c00000720b20b00004e20a20a00004d20920900004220820800003f20720700003420620600006120520500005420420400001b20320300001520220200000e20120100007920020000006a1ff1ff00004f1fe1fe0000251fd1fd00001d1fc1fc0000071fb1fb0000021fa1fa0000011f91f90000780870881f81f80000680850871f71f700005a0750771f61f600004e05a05b1f51f500004d0660681f41f40000370410421f31f300004b0810851f21f2000,
0x1d25525500000725425400000225325300007808708825225200006808508725125100005b06806925025000004e05a05b24f24f00004d06606824e24e00004204d04e24d24d00003704104224c24c00004b08108524b24b00003604b04d24a24a00003f07107524924900002c03f04124824800002408008124724700006207007824624600003406206624524500002303403624424400005406106924324300001b02a02c24224200001506106224124100001501b01c24024000001402102323f23f00000f01401523e23e00004607c08523d23d00003b04604e23c23c00001907c08023b23b00000e01901b23a23a00000a00e00f23923900003a06c07523823800003003a04223723700001203003423623600000603a03b23523500005d07a08723423400002f05d06623323300000c05d06123223200000507a07c23123100000500c00e23023000000302f03022f22f00000300500622e22e00006a07908822d22d00004f06a07722c22c00002504f05822b22b00001d07908122a,
0x7828728700003406206628628600002303403628528500001c02302428428400005406106928328300001b02a02c28228200001506106228128100001501b01c28028000000f01401527f27f00004607c08527e27e00003b04604e27d27d00001907c08027c27c00001903b03f27b27b00000e01901b27a27a00000a00e00f27927900003003a04227827800001203003427727700000603a03b27627600006a07908827527500004f06a07727427400002504f05827327300001d07908127227200001d02502d27127100000704f05327027000000701d02126f26f00000206a06c26e26e00000200700926d26d00000107907a26c26c00000100200326b26b00008526a26a00005b26926900004e26826800006626726700004d26626600004226526500007026426400003426326300002326226200001c26126100006126026000005425f25f00002a25e25e00001b25d25d00001525c25c00000f25b25b00000e25a25a00007925925900006a25825800004f257257000025256256000,
0x2b20000150610622b101500001501b01c2b02b000004705305b2af04700002104704b2ae2ae00000f0530542ad00f00000f0140152ac01400004607c0852ab04600003b04604e2aa03b00001907c0802a901900001903b03f2a82a800000e01901b2a700e00000a0460472a600a00000a00e00f2a52a500003003a0422a42a40000120300342a32a300005d07a0872a22a200002f05d0662a102f00002602f0372a002600000c05d06129f29f00000c02602a29e29e00000507a07c29d00500000500c00e29c29c00006a07908829b29b00004f06a07729a04f00002504f05829929900001d07908129801d00001d02502d29702d00000704f05329600700000701d02129529500000206a06c29406c00000200700929329300000107907a29200100000100200329129100006808508729029000005b06806928f28f00004e05a05b28e28e00004d06606828d28d00004204d04e28c28c00003704104228b28b00003604b04d28a28a00003f07107528928900002c03f041288288000062070,
0x1e0500572da2da0000170500562d92d900001e06b0722d82d80000ac0590830862d72d70000ac05507f0862d62d60000ac02b07f0822d52d50000ac02907d0822d42d40000ac02906e0732d32d30000ac0290600652d22d20000ac02805f0652d12d10000ac05107b0862d02d00000ac02705e0652cf2cf0000ac0110500552ce2ce0000ac00806b06e2cd2cd0000ac0862cc2cc0000ac0ad0ae0652cb0ad0000ac0ad0ae0292ca2ca0000ac0ad0ae2c92c90000ac0ad0ae2c82c80000780870882c70870000690770782c60770000680850872c508500005b0680692c42c400005a0750772c307500004e05a05b2c204e00004d0660682c106600004204d04e2c02c00000370410422bf2bf00004b0810852be04b00003604b04d2bd0360000710800882bc08000003f0710752bb2bb00002c03f0412ba02c0000240800812b92b90000620700782b80700000340620662b72b70000230340362b62b600001c0700712b501c0000540610692b405400002a0540582b302a00001b02a02c2b2,
0xae01e0390403073070000ae0170500563063060000ae0110500553053050000ae00806b06e3043040000ae00803903c3033030000ae00801701a3023020000ae01605c0633013010000ae01604304a3003000000ae01602e0352ff02e0000ae0100430492fe2fe0000ae00b0430482fd2fd0000ae00b03803d2fc2fc0000ae00b02e0332fb2fb0000ae00405c05f2fa2fa0000ae0292f92f90000ae0282f82f80000ae0272f72f70000ae0502f62f60000ae0442f52f50000ae01e2f42f40000ae0112f32f30000ae0082f22f20000ae0042f12f10000ae0652f02f00000ae0642ef2ef0000ae05e2ee2ee0000ae0502ed2ed0000ae0082ec2ec0000ae0862eb2eb0000ae0822ea2ea0000ae0732e92e90000ae0652e82e80000ae0722e72e70000ae0642e62e60000ae0572e52e50000ae02b2e42e40000ae0322e32e30000ae0292e22e20000ae0502e12e10000ae01e2e02e00000ae0112df2df0000ae0082de2de00001e0500572dd2dd00002707b0822dc2dc00001f0510572db2db000,
0x5133133100002733033000005032f32f00001e32e32e00000832d32d00008232c32c00007332b32b00006532a32a00005232932900005132832800005032732700001e3263260000083253250000ae0590830863240ae0000ae04c0730763233230000ae0400640673223220000ae0350560593213210000ae05507f0863203200000ae02b07f08231f31f0000ae02b04904c31e31e0000ae03307e08331d07e0000ae02206f07231c31c0000ae03c06006731b31b0000ae03207d08331a31a0000ae02907d0823193190000ae02906e0733183180000ae0290600653173170000ae01a0320353163160000ae0310520593153150000ae02805f0653143140000ae02006d0723133130000ae0200520573123120000ae0130520553113110000ae05107b0863103100000ae02705e06530f30f0000ae01f05e06430e30e0000ae01f05105730d30d0000ae01805105630c30c0000ae00d01f02230b30b0000ae04406b07630a30a0000ae01e06b0723093090000ae01e050057308308000,
0x2735e35e00005035d35d00001e35c35c00000835b35b00005908308635a35a00004c07307635935900004006406735835800003505605935735700005507f08635635600002b07f08235535500002b04904c35435400003c06006735335300003206e07435235200002907d08235135100002906e07335035000002906006534f34f00001a06006334e34e00001a03203534d34d00002806d07334c34c00002805f06534b34b00002006d07234a34a00002005f06434934900002005205734834800001302802b34734700005107b08634634600002707b08234534500002705e06534434400002704504c34334300001f05e06434234200001f05105734134100001805105634034000004406b07633f33f00001e06b07233e33e00001e05005733d33d00001e03904033c33c00001705005633b33b00001704404a33a33a00001105005533933900001104404933833800000806b06e33733700000803903c33633600000801701a335335000029334334000052333333000028332332,
0x8308638b38b00004c07307638a38a00004006406738938900003505605938838800005507f08638738700002b07f08238638600002b04904c38538500003207d08338438400002907d08238338300002906e07338238200002906006538138100001a06006338038000001a03203537f37f00003105205937e37e00002806d07337d37d00002805f06537c37c00002006d07237b37b00002005f06437a37a00002005205737937900001302802b37837800005107b08637737700002707b08237637600002705e06537537500002704504c37437400001f05e06437337300001f05105737237200001805e06337137100001805105637037000000d01f02236f36f00004406b07636e36e00001e06b07236d36d00001e05005736c36c00001e03904036b36b00001705005636a36a00001105005536936900001104404936836800000806b06e36736700000803903c36636600000801701a36536500006036436400002936336300005236236200002836136100005e36036000005135f35f,
0x3b63b60000590830863b53b500004c0730763b43b40000400640673b33b300002b07f0823b23b200002b04904c3b13b100002206f0723b03b000002203d0403af3af00003c0600673ae3ae00003207d0833ad3ad00002907d0823ac3ac00002906e0733ab3ab0000290600653aa3aa00001a0600633a93a900001a0320353a83a80000310520593a73a700002806d0733a63a600002805f0653a53a500002006d0723a43a400002005f0643a33a30000200520573a23a200001302802b3a13a100005107b0863a03a000002707b08239f39f00002705e06539e39e00002704504c39d39d00001f05e06439c39c00001f05105739b39b00001805e06339a39a00001805105639939900000d01f02239839800004406b07639739700001e06b07239639600001e05005739539500001e03904039439400001705005639339300001105005539239200001104404939139100000806b06e39039000000803903c38f38f00000801701a38e38e00001605c06338d38d00000405c05f38c38c000059,
0x830863e53e500004c0730763e43e40000400640673e33e30000350560593e23e200005507f0863e107f00002b07f0823e03e000002b04904c3df3df00003c0600673de3de00003207d0833dd3dd00002907d0823dc3dc00002906e0733db3db0000290600653da3da00001a0600633d93d900001a0320353d83d800002806d0733d73d700002805f0653d63d60000200520573d53d50000130520553d43d400002707b0823d33d300002705e0653d23d200002704504c3d13d100001f05e0643d03d000001f0510573cf3cf00004406b0763ce3ce00001e06b0723cd3cd00001e0500573cc3cc00001e0390403cb3cb0000170500563ca3ca00001704404a3c93c90000110500553c83c80000110440493c73c700000806b06e3c63c600000803903c3c53c500000801701a3c43c40000293c33c30000523c23c20000513c13c10000503c03c000001e3bf3bf0000083be3be0000823bd3bd0000643bc3bc0000573bb3bb0000523ba3ba0000503b93b900001e3b83b80000173b73b7000011,
0x1104404941341300000806b06e41241200000803903c41141100000801701a41041000003805c06740f05c00001605c06340e01600000405c05f40d40d00005908308640c40c00004c07307640b40b00004006406740a40a00002b04904c40940900002203d04040803d00002907d08240740700002906e07340640600002906006540540500003105205940403100002806d07340340300002805f06540240200002005f06440140100002005205740040000005107b0863ff3ff00002707b0823fe3fe00002705e0653fd3fd00002704504c3fc3fc00001f05e0643fb3fb00001f0510573fa3fa00004406b0763f93f900001e06b0723f83f800001e0500573f73f700001e0390403f63f60000170500563f53f50000110500553f43f400000806b06e3f33f300000803903c3f23f200000801701a3f13f10000653f03f00000603ef3ef00005f3ee3ee0000523ed3ed0000283ec3ec00005e3eb3eb0000513ea3ea0000273e93e90000503e83e80000393e73e70000083e63e6000059,
0x5f06543e43e00002006d07243d43d00002005f06443c43c00002005205743b43b00002705e06543a43a00001f05e06443943900001f05105743843800001e06b07243743700001e05005743643600001e03904043543500001705005643443400001105005543343300001104404943243200000806b06e43143100000803903c43043000000801701a42f42f00005908308642e42e00004006406742d42d00003c06006742c42c00002907d08242b42b00002906e07342a42a00002906006542942900001a06006342842800001a03203542742700002805f06542642600002006d07242542500002005f06442442400002005205742342300001302802b42242200002707b08242142100002705e06542042000002704504c41f04500001f05e06441e41e00001f05105741d41d00001805e06341c41c00001805105641b41b00000d01f02241a00d00004406b07641941900001e06b07241841800001e05005741741700001e039040416416000017050056415415000011050055414414,
0x46906700002906006546806500002806d07346706d00002805f06546605f00002005f06446546500001302802b46446400002705e06546302700001f05e06446201f00001f05105746105700001805e06346046000004406b07645f07600001e06b07245e01e00001e05005745d05000001e03904045c45c00001705005645b01700001105005545a45a00000806b06e45906e00000803903c45803c00000801701a45745700004006406745645600002206f07245506f00003c06006745445400002907d08245307d00002906e07345245200001a06006345145100001a03203545003500002805f06544f44f00002005f06444e44e00002005205744d44d00002705e06544c44c00001f05e06444b44b00001f05105744a44a00001e06b07244944900001e03904044844800000806b06e44744700000803903c44644600000801701a44544500004c07307644404c00003c06006744344300002907d08244244200002906e07344144100002906006544044000001a06006343f43f000028,
0x24024123e34e05e00022222334335918c01300000e2bb10602b0002c003610a1000a300129b25926c27227501e2590000b60bb3080200003aa38010e46600019719431c19400031f3200ba31f0000b919631f0280000b60bb3053080ae19846700017d18319e1a238d17d00041e4241db2760002782760f52780004124104111ef0730000be42c1104164181b34690003cf3d51db42c00042c0be3bb28342d1101113bc3bc00046942d41e1df42d0000603f211141242842c1ef42c0003f33f23f11ef3f20000bc4291103d23d61d70600000be0bf3bb46942d41e1df3bb0001101113bb3bb0003da4291100290000be0c03da4291104680000401114124180be0400003f33f70be04000041841e4241d74690000bf0c13da4291100640002252262221fa4310f00002222110da21100000101d29b25901e0f10000192b90801060ff00125901e0fb0000fb2b00fe0ff2c00ff0002752002000000a30e10e10000e10f00f11011022660e100009926c27220022422a22d437200000040064067,
0x3a539e1882470002470ee38e3930b824700035b35d0b824700010c1550ed3ac34518a0ee0000b50ba35d3931530ef00010d16e2e71701780ed0b54633070c11f53e40ec0003543473551930ed0000b916e17335416e0000e10990a600a03b26d27710a0f003c0da0d108e2142120c82a40000e10671021050f12a42a310a0670002c003606626606706700028928c0f90a30000e10990990000a30ff0e10e10000e10ed0e10000ec0ed0ed0000ed0ee0ef28c0ed00027a2800ec0ec0002470fc0ff0ff00000e2a80fe24700029c0051040050000fc0fd29c0fd0000a30a409909a0010004494181103220003223012fa1e32fa00000101d29b21021000022422a22d2104492100000b60bb46702030619b46700010541b04e41b0000da0e024123e35323f00035335822723f0d80d80002342512520df0db24324733d2340000de0e005e2350002352382380002382370dc2380000da0d924b2300000d722e0d700023023122e0da22e0003d61db3d222222f0d70d70000b50b90ba308463000,
0x544170bd2312a200009910421105401541741d10a1d74232a803b10522f00001d23727610941d4231d72310000190461052370000ff1021012a32c01002a30000bc0bd31725200034434b1840fc0000071093aa2c400004f0542c410910900029902d4170ee0000bc0bd3170be0bf42c11041d4231d71770003f22f21110ec00016e4172f20bf16e0000b60bb39539239319642e00010d10e32c32b32a1a232a0001113f63f81d416e0000e141b26d2784570f80fa2802470000e10a50e541b0000b73ac3aa19b0b638e1be0003df3da3db3dc1f83df0001ba3d13df1dd3df0000990e126d2770f00da0d109b20f22323222e0c90dc08e2090e601501421446503c02d20c06527324710d16e0d741b0be0c01d24291be0c21d20001ce1101d23df1d200041542b3e61be1be0000bc0bd0600d70bf11010f1a642e3ed1da0d700009941b0b50ba4630bf0c10c20294292281103483410ec1891f630741b0000990ed01317017734c1933451843093071f61d41df1ef41b41b0000ef2470b63aa,
0x1ff1ff0000990e11fe1fe0000990e11fd1fd0000990e11fc1fc0000990e11fb1fb0000990e11fa1fa0000990e11f91f90000e11b61b60000e11b51b50000991a41a40000991a31a30000e11491490000e11481480000e11471470000e11461460000e11451450000e11441440000991271270000991261260000991251250000991241240000991231230000991221220000991211210000e11151150000e11141140000991131130000b50b90ba34834118914a18836645f0000e12722750f10f10000e141b08e2540c60c70a727c03b0000e141b27227501e41b0003d63d21d73d60000e109926b26c1f90c726b0000930940940001ea1f20452c002b4270450002a803b1052a800009906309416318012133e06b00030e30f0b90440000b60bb09430d1630180000b50b618431406300009418017f3900510000994622252264472224610000990d10d022d23d0d446200009933e33d22c04b0000b70b91811633ac1630001d71dd42201d00001d04b2b91022b900022f2a20851051030ff,
0xb60fc0720000ff10110521d0f000034834118809900034f35117c17c0000992102100000990130130000990e10f00e10000992112110000e10fb0fb0000e12002000000e10ab0ab0000e10aa0aa0000e10a90a90000e10a80a80000e10a70a70000e10a60a60000e10a50a50000e10a40a40000990e10a20a20000990e10a10a10000990e10a00a00000990e109f09f0000990e109e09e0000990e109d09d0000990e109c09c0000990e109b09b0000990e109a09a0000e12752750000e12742740000e12732730000e12722720000e12712710000e12702700000e126f26f0000e126e26e0000e126d26d0000e126c26c0000e12582580000e12572570000e12562560000e12552550000e12542540000e125325300009922d22d00009922c22c00009922b22b00009922a22a00009922922900009922822800009922722700009922622600009922522500009922422400009922322300009922222200009920f20f00009920e20e00009920d20d00009920c20c00009920b20b0000990e1,
0xa745800022e2330dc2330000394593c62233db00800011010f3e64590000be0bf3080110003073030be3070001e11e53030550003d10ed0b718c35045b00023e1fb20b0e00390dc24c24d3d10ed0db18c3590561062b621c01f03c2712073810f415705600001c29b4571042030a805600020f1ff06e03900024c24d0ed0db18c24934a33e1843d100036029106c0ba3750ed34534315115019334a2910003413460b919f34306c0000b60bb33d3393460b719b19815037f29100010c10d35f3600bb3600002b00aa28125c28046046000020022a2100f31040e501425c0aa26f27009d2281fb4364360000ff1011021002c01000000970950970002a32912a300006c2912910003ce3d11de3ce0000da0d922d23d21d0dc45d0002482420de0d922d23d2510dc44e0f02480000bf0c231745e0003cc3ca3c81e82530000bc0bd3d62931102930001db1dc3030a50004263174201db2930002232240da26b2320a40ff1011052c00660260fe44c2112110000a525329326d26e06e06c06c000,
0xa60a70a846428046400000e2b02b206d10a2bb45300027c27e0f405f00000529e29f05f29e00002a0540270820004384392830a500034133d22e09934830318928f00027428301e01f07707700027428328f0f928300039544a10d3d200029500720b44a05500012218a09523300007f3e51ea3e50001f21f13e54550000950930950000be42c3cf0004552252272282e122e2242330dc0da23e0e024d06c3cf3d50993481893033d33d73e40553d50001df3d23d31f83d30000b70b90ed01318c19619f3183022ea1f03d50000c04584633cf3d50b70ed0a518c18934c3cf0004550c04584630b73502de22423335134f1a24550003db0222de2e12503da1ec1f83053dc18a22a4550b745500033e19719a3063421ef2383c54550002242333dc3da1f80220000c00c13084580003db45801a01a00001a2242333dc3da1f801a0002de2e11fe0502721fc33e2503da1ec1f83053dc18a19a2103420e51fa01a0002432500df2500000c21f63da2333c523823409b3dc0da1f03c423a09c0a6,
0x33c18e2df0000b50b933c04b18e0560000dc21d2190e005605925007b45b0b50b939504b16418c0940114584593db3da2df1ec07b0003430b50b939534204b16419a0940114584593db3da2df1ec07b0003443433451a134300010c36036000006c45b0830b905900022805636006c0830b70b938338119b0b636505600010d36035d36218436000010c06c0830b70b91570560ed35919a05600033d3d10b50830002802890fa0860004532370324560870c722d43123909c0c90870002300da0d922d2102510dd0ff10110224d0f00852c04564560001520f50e808729b08001f0271011021000e31fc2bf0262030fe0db0cf08201421d2202140e023c24f08610c04915634134818408700009c2011520001521563571560000860b50b605208600004910d3d235b0b708600033933d33b19604900022722a1fc44244400038137c3751880520002720f105f0fb4651011002b70320001040e527205f29e4530e346445001501f2b602d1014530001000a60a70a80e6280450000027015100,
0x10a70e80d445b1333430380b934204b1a216037716000010d10c37037713319b19e3b013300045b10d10c07b29129918436245b00045b0b50b904b18c18036933809416001134945918f2de45b0000be0bf3cf3f710f40e00010d10c2910b518436107b00036935b18a2910000872750e52374560860e30f40ff0800012101060c71521ff0a72e92020e041f0db23a0a02272910d42e900021510308529129100024d23c0dc41f00001f02728a29902c20d36003c20a0db23a0dc0a02282910830b90ed1961981503882910000e60fa2b02b710301f0272c01fc29944920d36007b23923a0db20a0e024141f0382e941a0be0bf0114630b73443453501a22e90000bc0bd3ef3da0be3e33d30942e90b916439b2e90003443452e91a22e90000b50b634403800011010f42d3ef0be3ef00005641f0b617e18405234f0930b718a35815b40f0bc0bd2e806311010f1d73eb41f00041a0be0bf3124171e11db1102fe3d03cd1ec40f0004593c43c63c51ef41a0002df0b735033618e41f00004b,
0x23729b01e0d406e1fc22c00744a45b00022522222643100100027526e0e50c32102380e043d0000ff1011020e32c020303c0f228928c0f536400023821c0fd35b0b50b63643ae20507243d13d0fd0000b70b80fd0b63b339c3a31890fd00039535c20e04e1fc0990fd0fd0002150a80e320313300035b43d0b643d0000ed34c18c34c0000a643d1042150a80e320343d0000f129b0f310620321c0e30f403c21528c10337f08513a3ae43d00013343d05910d10c0fd18518437e05900035b36a0b713a3940fd00009d1fb35f0000b50b61843a508000005908320b1fb0b70b903c0ed28c19619818c38834c35918418915705701f29915e20529340e4593d53043031f605900043d06c43d00022820e09d05016027113300010d43d0e50f30c72b92030e308021513343d00027227543d10c35f3720b90012b910405402a21500f1051be0360a40fd43d00000110405402a21501f35e0e32902820f90010002370fb0320e32902030f90010000e50f32b92372032e92812050e30e60ff0802b0,
0xe327a2822800860f529e0fa28c2054320c50000c50c32252382222264540c409a33828943122a26f4370c40000322252382264543382002510f30df27a28220529e0c50000de0e02413380003380cf21145620309a0f30f227503229003200045b0cf43d3380c30e32374562030f30f227503229005500026e43d43d00022523822244645b00026d27803c43d0000a407b07b00045b43d07b0c309b26d2782232240d10da2b90f129b23201e0f80fa0c506e27144428122c05544007b0002252222260010c526f27029b04f43705022a22902d29507d07b00027526e43d0e50f30860c32362100f42380cb0cc28c43d00045b27526e2741ff0e52b923729b0d422e4492271fc44705700745b00045b07b45b00007b2382222262de0e520005f0d60e00a60e82bb2361050d52c007b0002b929b01e4491fc2de0003382b929b36201e07b26f07b0000d10e52003380002b92374560f129b0f30e815236200022e2240d12b923729b01e0d406e1fc22c00744a07b00026d0e109b22e2240d12b9,
0xb42da2dd10b0b30002d12d22cf11e2cf0000b60910af0b01182cf0910000930980b638d38c0980000943b804a3b609512a0982f10980000be0c02f22f902604a00041e41d0c23b60000be1e83c43b70001101113b63b73b81e83b80003ae38c19038c0000bb1253ae38d38c1903e10000644680293f727611140400039339038f19d2e500039b3a212a3a20000b70b839b3a21882e400010010a2100040001040fe2100c500043143726f4320000e52b92372102210ff1000fe0e30c508627a2822800f50e80fa28c43220320546502708226f2164080bc0bd1e52de09418204910d35b3950b72210000b818236718200010c0040b50b61e52523500be27611039a2e41dd1cf0443e40631e11e500018c19717039a39a0000b70b82e540510f3db41c2e418a1e530f3591d718f3141e50001cf1de1e941c41c00018c17039c1e50000be0bf2762e51102e50001dc1e51d93fc2fb1c13fc00041a0be0bf4172531104080000490b83353361540040000b50b60522de00026d26e0e10e10000f3,
0x11900010110625811800033510d1191011180361190000a42582e51190001011181180000b20a42581060362d312010d3ae3a939019d0b20000b62cf2cf0002362140dd1250000c823b42f0b20a42581060360b32d334f10d3ae3a93aa19d19025e3a419b1962d71251190900b02d12cf2cf0000b411411911a1190002d42d50b111f1142db1140003a012118d2d10900b411a2cc2d62d71172d700011a11c1132d811a0000b02d12d211e11d0922dc1142d10000b70b82e437210e2d300010103611834f0b70b82e437210e0b200029c0a62d02142120c829c0000df0dd0f02d000021f2170df39900039c3a31883e10003723791883720002b92372102201010df2140c843323b22b25021742f26f1181200b50b634f0b70b82e410e3723791880980003350b70b82e436c10e12000033533633719d33500010d2e43e13a20b909808f1211273993771961480910b41201181192d01180001151201200000b20b411b2d30b40002ce1201200001151142cd1150002d92da1201200000af0b3,
0x3153b71f13c71f10000c206406400030c17f09318a1e23013203200003213c91f43200001e21e41e307e3203cb1ea1e200030c3101e430c00039a18e35418f34b0900c21a73112d730c3101e40900003123113b73110001dc1db3c52d700011010f3ed3ea1a71a70000644683122e630d1a70900000bc0bd4282e842400042410d34f0b70b83580b217d18e3770b200035937d18f0b200019d19037d29c0002e43a93823ae19d42400011010f41e0be4064074281f042800010c34f0b70b83581591543eb0bc0bd2e811010f41e0be4064074281f03eb00041e4241d741e00041a0be0bf4171102e63cd3cb1ec1ef3c73211f43eb00002705229e21610c1e525034f0b70b83581591543ee41a0be0bf4171102e63cd3cb1ec1ef3c73211f41e50000bc0bd2e811010f3ee3eb1d73ee0004080bc0bd1e51e500028320402705229e2164080bc0bd1e52cf00001f05728311900008e25c4320fa2740860f427d09829c0c843323b22b25039942f26f1180362d31190b52cf0980001190ba0bb0b2,
0xb818233510c1820001e31bd40340300011926f2cf1d33e609028320429e4080bc0bd4282cf0000bf0c10c23e63e600009041728329e1f40004240be0bf1f43e327633a3cd1d31ef1d300009418014633a0b818233510c33a00030d39b1d710d31233533c18f19033a33a0000b70b914618138314600018017f1213371800004633cd2533c941c1d522b1fe1d34670b210c3352e60b71d30000bd4633cd3cb2531ec1f81ef22b1fe3c71f44670b210c3352e00b71f40004240bd3c63c53c41ef4240004243d93de1ee42400025022122100011010f4284293e60263e60000b50b62cf1e520532022b2161d60bf0c10c24294241102cf0000902530bc0bd4240be3e31d61d71d91da1e330f3ff08018517e1c110d0932fb02e2e616c14f19b3861d600031406318739e37630f10d1d62e60961461d60003de3d91ef1bd1e340342400011010f3ed3ea1d71db3f43f31de0900000b210c3eb34f0260b70b82e435816716916815442409035918f34b0643201a73200001f12d7320320000312,
0x2170004083fc0b73e139636c39419a1451540943063083051e821700039038e38f19d3fc0002d329c12010d2e514f0002e539038f1a02e50000b50b634f10d3a93ae15429c29c0000f40ca28c3e600008e2022010e620400008627a4320e808e0c50000e30f408e2660ca12500020022a0f30c50040152b01051252202200000980e50e32b923721022008627a2822801012d00f54320e80fa28c2032212cf02a21708228314f0933e60b50b60802040bc0bd3fc22000020411010f1d33f40161eb1e71ec3f91f73ff1dd1674104111ee40320400008039e0800001671682fb16700040d05c0161e30160000bf0c10c24291d300009416c10d10c40820411010f2ed0bf0c10c24293e60004242530bf2040000b80ba0bb3aa40800017e18016c10d10c12735e3770ba14f0003350490b816c0000b517e17e0000930940b50b63fc3fc0003fc30f0963fc0001851840630801d74201104240be3e33fc1e316c30137814f3fc00004409609100008f17e09117e00009418018204910c127377182,
0x13c13538515431e2cf0bc0bd2520963012310631cd1111e14092310000be0c04241b01ae31e31e0003ae38f0b63a400018612d3b33940b612d0003963b03a41861860001a019d18e39b39c21f2990b619a33b06412d12d0003793a22990643bd0b70b836c10e14c39639439818e3a200033510d39038f40819d18e3bd12d0b913c1233aa0930940951a23003053063fa30c1e91114253bd00039c3981a212d09802030645831f12d0000bd46830d3121d70980001321353983bd0002d312010d39038f1a03a23921353a20000b50b617e0933790802992d345e2210bc0bd2520960be2760631101111da3bd3790002cf0be4241101ae4142210000c145e45e0000bc0bd09630f0960000be0c042431f1b03003000001e81ed31f31f0000ee3f71112cf00010d10e34f32c0b70b818737937900021421210010a0a40f129b2b90f32040cc3e60cb28928827b0c528c4310e82290cd26f27025d10521708514f00014f21f2990642170b50b629c0800b70b810e37221700021710d10e3353270b8,
0x3f41c500045e34f35305e22b22915d1723521850963220be0c03173193181f83190003cc11010f32242d3f41ec32200039b0b50b608029920d2e434f21f00033504c0b736918639415d39b00010d10c37836904c3bd00004c0b804c0003a43901a004c0000b538637818737800004c26f1fc38810d10c13212b32b39819619837f38800038516f16d32c34d20e0b70b818a38831e0b53b038800004b33c15d31e0000b617e35809315d09641a0be0bf30d1a71dd2e73cb3f41c43b000032b3350b50b608034f20d38500005020e29904c0b523110c32c33532b04c00004c32c32b3353aa0b604c00010d10c12b35e04c0000b73e118619a32b00016f16d34d3570b832c0000cc3e60c500008e2660ca21700008627a2822800c50f50e80fa22928c08e44104c26f2702173a23b010d10e23132b32c38517a18c3743a20000b50b90ba36c23100032c38517a38500012d0b70b93a423133539013c12313518e09431e0953b00643bd3b00002992cf3b60bf1104243b00000b617e45e08034f093,
0x2711fd05020e2990642ea37010d32c37000038540810c13212b3983701963700002ea10d10c4082313690802ea0000800b608000021f2ea0b50b617e34f0930b70b84251850963f510f3ca2d70be0c01ed3dc2ea0003350b70b837241a33b0bc0bd09417246841e14718030d1102ea1d81d13e22ea0003883bd21f2eb2eb0003b03350b70b836931e2291fc05020e29933b06417241a0bd09446841e18030d1101d82eb3e21d12eb0002e13f510f41a0000b50b617e3780933190b70b832241a0963b020e2990270643001fc3f510f3ca2d70be0c01ed3dc3b000030d2d73121872eb1f01d14182d70003f53f41e83f73f500011926f1fc3b03b000018518442520e11926f1fc41a0bc0bd30c06310f1d71da3fe41a00041a0be0bf3121a71e11eb41a00035815b2fe2e63cd1ec1eb0000bc0bd2e830c00035a35717242500022b22920d02730018535a3571723220000963003000003000bf1d31103c63c51f63000003220be0c03004123c61103000001c530f4291df1103c53000001ec1c5,
0xdf0dd0de24b23d2512364322742ea27126f25543027d0c828744022b3254083702d721f3ba3ca2f23880be0b94182762171ec3053260000bc3ca3ca0000112f23880000bd42941e0be3ca0001101113b93ba0bc1d71da3fe3ba0000bf0c10c21d340511121f0000b73963e133d19a1a23b21241390940114581320c21d34051112d70003053083061e813200010d10e2de3250b832732500043527d0c843c2872ea00042f26f27027927f4340fa22b25020e3e62650642360f50e022a2ea10d10e2313260b634f0b70b83723260003353260b73260004083703922ea2312eb0941481453902ea0002f63b82eb0002170b718a36c39d14e2ea0003903aa19a2170002d322040837039039539219a0b93aa3a20000b508037000010d10e1202310b634f2200002100f129b0de0e00f31062362402c02bf0dc1032142040cc0cb0c528928827b26506d06d0002200de0e03382362400dc14f1031040fe0852b92370a40f129b0f31063a20f41252170c52022012040fa0e828c28e37014f0002eb,
0x1200000b50ba3353601200003ee3aa10d3ee00032604f2bb1052c03b03220de0e033823624021411843243122920c26f05728725637905f2d322042e3a91200b517e45e09339c0961851843ad3a319b3ad0002cf0be0c04241101ae41439c0003dc3c41ed42400012039c09442416e0be0c02f21103dc3c41ed1200003e62210bf4242f21104240000f30cc0c52793792d312022042e39c0942210bf4242f211037900012318039c39c0002751180e511800020022a0e54322583220002742704313b00003a20e505027520c43228700025843243122a22920c0de0e03382403a22d327905f0f33a200022042e4083703aa3950b93a20001062c02bf1052b032632600032620027227505f0de0e03380f54324310e821526522920c2700643a220e43425d0f22903b93b210d10e23140a33534f0b63260000b70b837240a0001101113b90bd46840a3fa4001dc3b90003ca3b23b20004083703b20b73963e136c19a14e3913b20003353880b91353a13b23911933b20000f30e525d0f4326215,
0x1ed1e342b3dd1c71d806b30f0b50b90ba23133d10c3e300011010f42b3ec1da3ec0003e310f3fb4011d73e30003e31a802809116317e2e618010c3733e300009309406b0910910001d71da1e33fb0443d91b92e82e605e02802800002819b02800010c12a23137c2e80004220be0bf1a71a82e810d10c2311b51d730f12b12a3a11b500040135e1b506b1b50000b60bb09416336c10c1453350ef0001a82e810d10c0ef35e23135e0003352e80b52e800010d10c0ef3ac3733141811870940ef0000b740a2e610c1a80000180440180003da11010f42b1da4014221ed1a80454220001d40bf0c13c611010f41042b1ed1f03f81d40001a73c60be3f73cd3cb1b91d44141d40000ff1011022c03ad0000a406d1043603600003ad08e0e520027227505f0de0e03380e80f523624021404f0dc2040e61190a828620c02d2700271fd0641a73603c60be3f73cd3cb1b91d44143600003c63c53c41ef3c60000113d53d50000bd4681200b70b840a3601452e60940b63600001203ee0b60bb335360,
0x42f22b27f0fa1d43e620c23643c0e014840a14e10e1450930940b50b60963b118a1480001481c70b609433518012710d39f1480000b523109410e14839014800034f10d3ab3ac18312e0930943a109618c1c70002d31d41d40000df0de24b23d25143c24b0004343e622b2502362200e00c81b53ab3ac19e1831a234e09309412e0963a118c1d400032208e43243122a22920c26f41d0de0e03383b02d32153e32201b53ab3ac19e1831a234e09309409618712b3a112b0000e50e805f32200041b08e43243122a22941d0de3382d32152201b53ab3ac1a245e0ef0be0c04242f91103e30001050661061183e31180003e308e3b03224324310de0e033822920c26f24041d2d342322042e1b545e39c0ef0be0c04242f91103e30004173f71110ef00027905f0f341d0002d322042e1b545e2520be4231d741d3fa1114230004234001114230000b50b90ba3951b50000e50e320027205f4500de0e03380f50e62702362402860500dc20c02d4321d40bc0bd0ef1b522b1fd3e30be3ec3de3d9,
0x1040852ae04700a0fe0a406d06d0000fe3ad0fe0002100f106d0de0e00f311923624026f0dc0a727a20142f06d00001400f2a51000a429506d14f0f30e52100de0e02360dc2043b00cb45a05028536000027205f0570a727014f00008e2540014300a728927d0f406d00014f2a83ad0a406d3601041090152792790001182bb2b202b2c012b2752740f30e525d26008e0f42792790001ad27927d43027900014843e24b21821543442f22b27f0fa3e62360e00c822a3b812e0b70b840a14e10e14514c0933530b50112f53972eb3c615d1f51ad2fc1ad0003b139d18a3530001ba12e0b60bb33510d3ab39219a12e0000b50b90ba23138810e1ba00045e34f3f541410d3ab3ac19e18312e0933a118c39d37119f15b3252fa1ec4124191ba12e0000be0c02f932500027126f25543042f0ab2150df0de23d25143e22b3252e41b53ab3ac1a205215d1513533b114143e00014827126f25542f0ab2150df0de23d25143e22b3252e41b53ab3ac1831a20940521871513a114800024b218215434,
0x3ac36118719138e3610003350b617e45e34f23f23509322b19d3521850962201103c63cc0be4230004153e84141bb22000009e0e541b27227504f05727027328345309e00008e3b009e3b909e0003b93b24363b900043623b23d0db4360000da0e02143b200010a36026f09d12b0db0c623d0e03380c72754320f522922020e29910904f04e06410610526525d0f22903b93b210d10e23140a34f3350b63b90002d32201b539c0f229043a2563ac4232bb3e33ab1831a209309409618718c3a122000042342e45e0ef0be0c042432511042300025d28210542342e43a2c045e26010639c3a239c00023b23a0da12b0004314300a82752582890c71060c62c023b10509f21536000009c09e43143028927d0f409e00027901400f2a51000a429545614f08e2544314300a728927d0f445600014f0e514f0004562100f10e00c70f308e2021520e64560001031040fe0852ae04700a4560a42100f10c70f308e1521190a726f27900022523822222609a2a30e106d06d00027906d06d000360103,
0x27226f28a0c70fa0a70f508e10c1fc1ff2890e60e50e73583420e32b92b721915b18a1881853e10dc42522e22b20e40f0bc0bd30c06310f1d71da3fe40f00009a26b26c0002a30a40a626c0e63b21031040852b90f129b1193e10fa1060e820e10d21d28912542518534034617212500008e10e0c729043920c2e43e110926c00027f14d0f30f226c2750f129014e2a30a40a60f51043b20a910a1a91a90001a922322e0fc10d10c43920c2e43e11091a900009d1a91a90001a909e20f10641b2592bf10e3531a900020c02d43908e10c20932235834204f20f2bb18818e0e31451fd3ed0bf0c10c20633da1a911010f2fe32342b1de1e90453fb1a90003610b70b840a14d14e10c14509339c0b50b634235818818e1853d015535a22b3ed0bf0c10c20633da1a91103ec2fe3234101e914500035722b3ed0bf0c10c20633da3011101e442b3d00003d011010f2203ed3ea1d73ed00030c3113c61db1e10be3d02fe2e71ec3d000004b33c39217839c0003610b523133510c36100042310d10c,
0x39b00035d36929932b2172350000b50b617e03809330027126f23508029920d2e412d34f10c3bd19619837f12d00010d40f2353191723832350000b70b834240f18418537e40f00005746520e29930037018510d4250b823f3521a03000002291fc05720e29937010d03834f1850b84250380004353b94350003b93603b900036026e2890f43600000f92780f427a0a60a726508e0c70f11043b225d10a1052c010620f0c936022e3600000e60e83b229b10426500027026d41d0f40a62890f53b93b90003b908e0e60e83b229b1043b90000c70f11043b210a0e625426510620f0c922e3b943220c3b90000fa2722750f10f91043b210a2a80fc27026d41d0f40e625d08e2541052c010620f0c922e4353b920c43500012508e2040e60ea05f27c2c004e09b02b45a2234572732830fc29510d10c2e43810fc00043044322322e2830fc12510d0802992bf45a10625620f44112500010926045a12500040f26d26e27809b0fa22322e2900fc44310c40f00040f05f27d0fa40f0000a6125271,
0x15834d1580002c43ac1a206700023140a08007234f3510bb36c18119b09434d3062ed1981bb3051bb00010d0670800800002d314523139c07210d3ab3ac1371873a145600006734f3510bb1a21a136c39718119b09434d1981760640ef3063051e839c00010d3ab3ac1373913a119306700010e1b53ab3ac19e1a215f34e3b11371450000c909e22e3720000e805704f42300008e39b2722750f12900f52650e810420920204f20f3b20dc10a22e2bb4560e30670a809e27020c02d1451fd37242310c3350b70b814d39c33500023140a42310d3ac35d38e1910bb19b37a4230000b50b617e09337234f10d10c3ac1873a137a1961983a83720000b70b83721a93720000f30fa20239b00028e27d28c0f527526e2890c70f30a608e1ff2020e60e50e70e33b22b929b2b72191030dc2c022e27939b0e700012d33b04c39b0b918639419d15d36a39b00010d3350b70b833b2df38531e04b3771a233b0002291fc05720e29933b06417241a34609417f33b0003422df38500004c23510c39b385,
0x18f0983f501145830511142a0291ec32700017f18a0943053f501145811142a0291ec0800003923a018a39900010d10e09945a0ea22c3990ea0002310a93660b70b836c0a90000b64350a900036536736619d36600008e2020ea25904e02b10645a45720f2732831fe2950dc24444310d10c42e2e41b538137200045f09935034f3511a24430000b70b80990990000cc0fa2023350000e73350e700033526d26e09b22e2a527e0cc0fa0f82023350000f527728d0fa4430f108e2091042650dc2a50392a500043927e0a63353350000c739b4390003350c70c62722750f12900f51044434393b227022920c24a43a2820a942325637222c20f1062591451090641bb10e3704081580b714e3e139639119a3350003901581261370670940b915313215800023140a08034f3510b60bb36c32719b22e34d1bb1983691bb0002d314523139c14500039c0b634f10d3ab3ac1371873a139c0004561090641bb10e37040814d3901581261370670940b91531321bb00014d14e39114d000390067153,
0x1f54651d02711f50001c50943ca1642991f501317715e1f50004590be0bf42d4181c51c500042c3d61d13021d100016d1720ed3560ba16d0001e34111cd1d13e007f0c11d10000652991f53ef16d42c3d63021e34111cd1d01d13e01d00001ef1ee1e33d71e30002814652710652993ef42c3d63e43e40000fd3903a415d0fd0001f53e43651721713833e400015115034a39c3e41893433e40000bc0bd3d63d60003073041c41ef3f139c0000b507207200011010f3ef0bd0c23e83ef0000be0bf42c42c0003023041ef14b0000ba16406c0941890114583074593043d33e40000ed0b90ba16417134806c0941890114581323074591f51f63e41f500010d10c0fd0ea00009a1f91f90000b70b80ea1361360000b50b64354350000983e129502d06408004f2bb39239910518a14b2593423a713613600006e0803270bc0bd0603d646811004401d0800003f501145811142a02942b1f832700016139929900704f04e06406e08032719a39718f0983f501145811142a02942b1f8098000391,
0x3d20b50b607210d10c2e43813d20001f50b70b80993d23d200036610c0190b90ba1b51641710941f501110f3f21f500034f3503511a201900042c3d63021e33031f50b90ba28f1f500034335018e1f500026e2740f31190a72032710f427d0fa2810273e73e70003e70b50b607210d10c2e43813e70003e70b70b80993d23e70003e710d10c1b535d3810bb3e70003e71711b53430ed35018c3e70001f511010f3e70bc0bd40542d0be3e70003e83e70bf1af3023e700042c3d61f51f50001721713511710003653021e31f50ed0b90ba28f1f500015115035028f0ba1f50000390dc1f50db24d0e00e706e15e27526e0190e515e00029b2bb01c10a01c00010606e21d26e0e415e0002400e041f1f51f500022722823e20b1fb0e003941f0dc0db1f51080001f51d010545720703c0f82a821c04e2722750f127c1081060f90f60a81d21f50001d22901d200021a21543d0e21d000020345721a21503c43d1031040f40852b92370f129b28e27d10606e0ea0990720fd3e40e616d3651d1110,
0xdb0761ff01e27127241b1723d20001720e00e70f90f433527817200024d1f51720f80fa2021720002840fa27827b0a60e841b0001f50f80fa2852811720f510441b00e17116607245f36634f3510bb34719b19134817200034d34019914a3473470002371060e817102c16607236617202708517c17200045f34f3510bb1a21723953a619b14a34017200017242534019914a34717200010d10c1b53823833811a216600017c1b534f3511a11a23b417c00017c0b90ba34134842517618b34e35619117c00002c16602c0000992e410d17100016610d10c1b53823833811a21660000723661661b534f3510bb1a239514615019b09434734018914b0bf46916600017134e34d0bb17434035118d1661a209414b0bf46916600014b30314b00020a2780f41f50000dc41f0e00e73e707600a21d10607600027526e4390f42893e70002402150e010310410724941f21a00a0660f13e701e0e80e927127a3d23d20003d22784430fa10d10c2812e41b53823833811a23d20000f427d0fa281027,
0x19b19134800800006e4572752890860f80e90002400e02490dc0e929500700a10621c15e0e326e01e1fc17100800800020720345c0f827215e0000e301726e27827328301e0e827244316600800006e45727526e2030f30e900001c0570570000e905705700015e20c1fc01e27526e2741ff0f30e50570dc08623729910900724424a0f410601f0e00db21c28121503c10327d0ea0723d20081103ca1c505700022c1fe20e0dc0e90db24f0760e006e0e73e70e90002402150e010310410741f21a0362370f10850502711d00e92072030f80e900033526e2780e90fa28117210d1662e40e90000723d21720b90ba01a0bc0bd3d611010f3f01720000114583f201a10f01a0000f30f40a727d0fa28102717210d10c2e41b53810b60bb35d3350000723d20b90ba1b516409401145801a11010f3e84050c217200006e1d003c43d2030f427d0ea0723d21b50081103ef2811c50943ca1641d00003d60080080003430ed01918a3d20000b90ba01145800802200800015e2950073d215e0003d2,
0xbc0943d614711010f3ec24700001145802211010f41042b1af1ac1ed03d03d0000223db0220000d70643d511010f3e83e800010d10c23140a3ac35d0b61291873a837a19b35d00035d38e0bb13a19b38935d0003ec01d3e93ec0000e81062751ff0e50f30dc2b927f0860500e60e30f42991090072192b00640e041f0573d63f53df0c04633d210d10c40837023523500011010f3ca3f505700005710500829b04f20f1040dc41b29500a01414f10a26e2782c03721d227a2800e60080000f90f60f827e28a1d21d20000170eb2732832770fa0e627e0f93720e041f3f010d10c2e41b542e3813720000723d20b90ba1b501a0bc0bd0943d616411010f4053f00be0bf2a23f00004572472402030e020703c0f82a821c27227527c0f90f60a81d241b0000db41f0e03b20e710a3e72a82470f927c2802652470000e929500700a1060080080000081fe0170502842720fa41b2890080000080db0761ff21d01e0e82712721fc41b1710e30172782830f80fa16620207245f36634f3510bb347,
0xe03380e73e70e40f93622132041043b236200009c0a635f0a70390dc0e20390000e625033824124e24c0db1331031040e20852b90f129b3620862051062740f401f21c0ea2711fc0990652e92990ba0bb3ef45e17742c3c83cc0c01e83ce3f11bf0e20000e624224c0db0e023e0e73e70f40f92650a20e60003430e60e60000e629b04f01c10410541b0e60000e81062752740e50f32b90860e60e600045a20e2991090641604652810e60570aa2193d61030e021d0db0ea0723d22e10ba0e60002711fc0651602812190e61600000502711fc16021920245a45a0000e00a041f0e60db0aa2b71601030b80ba0ea01916000022722823e0e041f0db1331031040e20852b90f129b3620861060e92740f42c00ea03c07209928c0fd0593e40ba0e63430ed16d3d118c36533f17915705034300022322e2240da23224724700010824724700000826f27026d41d0a623529b04f20f01c1040e50500dc10501727529502d0362470f52402030a30e00f941f29035d0723d20b90ba2313e807003d,
0x17d1703563e70003e715938f3033e23481f63043e70001541593571590003d34111cf1d53e015600045828f3d33ff00017d17035534800010d10c40837029135b37713117d36e2910000720993183180003180b90ba34134801145828f1894593d338f30417d1703563180003e73180bb40834434b45e17b1791893e211010f4593f40be1ab1dd27630a3ff1f831800015634134801145828f1894593d338f31817d1703553180001711192724281ee0720902834643620b90ba1b517434835735a1913620003e73620bb15c45e3e21104594170be36200042c3030e43e200010d10c1b53a43821401ee0000720900900000900b90ba1b501145828f4593d330417d1703560900003e73620bb34434b45e18909042c3030e40900000e41ee1f33e20e40003d34033f33e21c10e40003621563620000bc0bd3d642842800001145936236200038336717d3e700039545828f3d331817d1703553620000a424724700024709b3622470003622002100e53620000da36236200003923912b0db23c,
0x34800034e0820be46335134f0bb15a02035719b34e0000e43030820001591540bb34e34e0003e70e545327228311902a0641ee40e1553ff10d10c37035b40a3e700036202a0820641ee2831553e710d10c40837036935b0b73e139419a13f36e3e70000720993e73e700011010f4593f40be2764161ec1b23f915500042c3e73e70002274284280004280e545327228311902a1ee40e4593ff10d10c37040a35b4280000720993e20b90ba23134145828f3ff1f618c4033563021553ff0003180bb34434b45e1893e23e20001f631836935b17031800015938f3e217045e3551613180003673041593033e21f61f600036202a0822834284280003182721ee42810d10c37040a35b4280000720994284280003d63ca1101ee00040e4593e74280003e70b90ba34142818c17d3563e70003453044281560bb0c134434b3e21893e700017d35534518c3450003673041591563e20c142800042829107209931840e4593e73180003e70ba0bb34434b45e1893e23e70003e70b92313ff15930438f,
0x24f41f1ff3ff15e0004650460e527227c11901f45c01e0770f502a2862902884283ff1fb06402910d10c40823140a1be29c36c3ff0003633ff2270640293ff00010d10c23140a3633630000bc0bd3d606011010f0be0bf3e94001d742800040e4593ff3ff00042826f27041d1fb11946545c0f502a28628820a0641ee02910d10c40837035c40a36938e19646500007240b0b70b80994580113080291f311010f1b04113f91b30290003dc4551ed1f83f93d81c21f30002e22e315940b3031f31b31b210f3f940b0000be01146335134f19b15a34d40b0003031f30b94634584553e54683d340b1ed1c23d81f300036936c19619834d2e30000ba0bb34f2e200034f2e215a1f32e31f300003c0e928827b20a0f50f928042842800042834e4280003e71fc11946507702a0641ee1553480721560e534e0b70b84580113080293dc4551f81c640b34e00034e35b36717b17036934e00010d10c37035b40a3480000723480b70b84580113080293dc1561ed3f33d81c215600034e35b367231348,
0x3660b50b638124700007245d0b70b82e410e36d42532c36b17435519d18e1a23713550002e236610e3903a433118e45d00006d08e45d08e0002470ff1000fe3ad10110201501445d0362140e929e45d00029e09b43d21129e0000e33ff27a2802032820db0f00dc22c1ff0f529100502629e2110e828328d35f0a122729c29e00029c10d10c40837036946536736e13129c00019a39a46500009946541c0bc0bd3ca29c1103cf29c00025311010f3f415e3f31ec41c41c0000be1ab2763f91ec15e00015e2912910000f30f227229001f3ff00012b0db23d23c3b20e900009c35f36403c0e90db2882890f00f50dc0a328c22c22d2803b20a122729121602a3ff2054530872370b80ba0bb4281772531104591f40be2910000272834093632720e52912910002912372910000994651550bc0bd29c3cf11010f1ab3e94091dd4090000290490b50b631729c0000ba0bb31702900025345915540e0462720e51550004280490b50b645e4650000ba0bb45e42800022322e2242323b215e0db0f0,
0x27a0fa0f520a3ff2702d315910c23141c0b617e37845e09331709618418c37d2610003f32cf10f0be0c01b03f43173f91ec31700017a41c09412312636d41c0003f310f2cf2ed3f40be0c01b00291ec3f941c00042845e36936c19a13c36e17a0003552cf0be0c04553e53da1ed1f83d84123f91b43f30000722e22e315910e38f1590003ff10c0820b70b82d32832de36d1260944580110e410f4053f34071f83ff0003553da3dc0e41f84113f31110e40000820b537838338218c1403743a417a08200031214012609408210f2ec0be0bf2cf4632833833811a20820003550820be2cf4632833833811a20820000722910b82e410e42532c1753683ff0002e23123c11b517442529100035134f1a23c100036739010e3120000bf0c10c23da3550001f50fa28127f35510c2470b70b829e0b50b617e12837538909318813f1e00bc0bd3d62f010f27f00029c1e13f21dc10f1e00000be3121e01e12fd1e10003f21113c13c24111dc1dc0000bf0c10c23f23da10f29c00036d36b14029e000,
0x3d400007245d0b70b82e410e42536b36d18d19d3403400000f314214200014200725444d0a72272291fc15227a2320f444c27d25639b0fa0e02812490db24d33310c2470b70b82e416229e16b0930b50b612837518832c1e12fd0bc0bd3d640510f1420003f211110f3c20ee4551b82fd2fd0000bf0c10c235540510f32c0000723330b70b82e416210e32c09436b36d29c19d1323330003662e210e1b539533333135134f3c118918119b09434d14b29c1992f63051cb33300014224623e24043920244b4540db1f527b20a2291fc24a2820f544c2993ff2702d315910c23117a0b617e37845e0931351373f909637b18414200017a3f909412312636d17a0002cf0be0c03f910f1ae3f43f90004553da3dc1ed1f83d84123f91b43f90000e02490db24d14214200026109c35f0f52662630f42820a122744a44b29925720521f31704910c14236736e1311420001421260520940ba2532ed10f1420003702de10e3170000490ba0bb04c05210e04900022323244b44c2271fc29925627f261,
0x44b44c22916b0002c044604600e0d10cf22423b09b09c0a644600044620022400409b0f34361524460000d10f129b4464460001031040ce0852b92372100f129b1062c04460ce00016b22e23912b09b0db0f323c2014462540a74460000d422c1ff2490db0cf16b0d224623e44b2291fc24a44c29925613716b0001372780f80fa2021370000f34392021371370001372540a727a27d0f41370004541f520a27a0f51742702d315910c23117a0b617e37845e0931373f937d09618413700017410c08240a0b70b828332c2de36d1261370940113084583050e41ae1740000722910b82e42d310e4252831741750523681991740002402490e024900014226d27809b0f80fa22323228120228027744b44c0e00f52271fc29925624932c0db24d3d433310c2470b72e416229e16b16a0930b50b61282fe0bc0bd3d62f010f16b0002fd0be0ee1cc1cb2fe2fe00034010c2470b70b829e0b50b617e12838909313f3d40bc0bd3d62f010f3d40002fd1e00be1880ee30d1111dd1db3f63f83d41b3,
0xba1c138e39213433c0001651780940113072ec1c11bd1114271c10000990561540b62de10e3ac1873a13491981963a815400015436732f1540000b90ba0563410560000523831a232f00010e32f38e0ba0bb1543ac0d819b15400044c17310c3020b537813038238318c14137430200030213113036830200036733c0b90ba1393023933020001651780940113072ec3021bd30200038314136837418c33c00009933c0b50b637010e37838218c34237417317300020210e36717833c0b917336837418c33c00040832f2020002bb2022bb0004460151521050d001c00e4622100f120222e23923c09b0e00f34392011ff44725b0a72020000d40d21ff4392780f80fa2022020000f343925d0f427d28c0f543900008506610a1372a81520002b92950d120022409b0f31520a613743603610a1054612bb2bb00024644644600044613704600e0d10cf22423b09b09c0a644600010629b01c0d10cf22423b24009b09c0d24361370001050d001c2b000e2b246221016b33824123c0d2246000,
0x19b38418509640e3f511110f4114101e31e300037a37318437a00036513a38f33c0ba36916f38b37e19133c0003812710830bb4281da3ca2521110be4003fa1d733c0003f540e11110f3034101e31da00036c3691960830003833811910bb13e37e38100009932e10e3652c80b90ba3410833410000ed34519633e2c800040832e38e33919632e00023244b44c2271fc02a25e2d30b32303d210c33c1da1150bb2c839a17d38611500036c36a1381150000bb4280220bc0bd0943d60ad08f10f0b02c81152c800038317d1da1da0000b617e12812945e0930223d61a51a62fb33c0003f50ef10f0be0c002202200036513813a19136c0bb4280dd0bc0bd3d631410f1a61da40c1da0000ef39c0be0dd0001b523110e23000005500521109b0e303203200007b0a40ce0ce0000ce2300ce0002bb2300da0d922d20022421023d25141f0dd09b09c0f30a635f4360d409f0a70040d204f25801c2280f51050cf44d20620903602d0fa0f428b30226015410c2de33c13113036823000036733c0b9,
0x36b00010c10e3d21b53410000f80fa25c1e300034122d20022422a0dc0d40f309c35f24844b44824525c25024e0fa44d0df20720802a25f2051e311533c09936532e32f0b90ba23433c00033e27108317b17935932f00038332f19b33e33e00010c10e09932e1150000d10da2492402420dc0d40e041f34127526a0f40f92033410000f325c2030fa0f420827d28e0f511535f3412271fc0633410000dd0b50b617e0930ed40a34545e06320537a38013806300044c02a3be0bc0bd3d625209606310f0be1d73fa0630000ef3f50be11110f3be3be00010c10e0ed3453e138d1960ed00032d23140a3650830bb4280dd20505225e34513813a2ef3073f51c01c310f3ce3c70dd0000bd3ca2521110be2ef2ef00035034534500044c3d202a25e13813a38317d1910dd0bc0bd3d625231410f0be1d73fa0dd00010c10e32d0b739415d15b33f32d00044b24320544d02a1e334110c33c34100033c0b70b836936a18a13a37739419116f37e33c0000b50b617e37031709310e27140a45e46637a,
0x2c800010e40833d33906c0b946519619834c3aa3591891951571a107e40e14b34c0003ca1c81c91ca07e07e0000220460d122d20022422a0dc1e309b09c44935f44b44824c2452072080f325024e0f425c44a0df28e02a20531f0460001da0b50b617e09335410c2de27137a40a46645e13b19638418509640e3f511110f3bf4100c031f31f0000993aa46610e2de27137a19619b35438717935400011532e25e36518b13b13a27138423108313e4281da2520be3cf10f4003fa1d71da0000b836936a18a13b37725e00036538113b0ba37738738418b18b00009936532e32f0b90ba23432e00033c26d26e27809b2232240d10da2492402320dc0d40e044b44c41f2271fc02a1e326a0f925c20325e34136b0b617e07209312812929c1a50222831fe2470b738913a1d510f3f20be3f83f61ef1b102e0220001dc0be4171113f81cf1d507f1d50003d61a51a62fb1a500029c3551a51a62fb29c0003660b70b836b36d36c18e17d46519d2831fe34636832c13d18f1323d61a63213150ae1e4,
0x1ca40e3f530411110f1b60163c81ec1ca0003ca1111c91ca40c1ca0000b50b637031735410e16827140a38038413b35400010c10e0992344083aa3ac33d1a219f35923400009936523433e32f27140808332f0000b90ba23423400010c10e09940833d3390b94651961983303323aa3591891951571a107e40e14b3390000d10da2493382402422430dc0d441f16925c2032050f426626a0f51e32740f72271fc33f26a0003070b70b840a10c10e3703e133946518a33f3461a133f0003070b50b617e3454660ed13837a30700026923136534513813a0833810bb4282ef3073f51c01c310f3ce3c730700010c10e33740846533926900044d0f70f70000f30f226a1690000f426626a2690f70f51e325c2051690f70001c437031710e16916827138440a1690002c810c1c40b70b836936a18a37719137e13e16f3e11c400036513a3ae0ba42840838117b2711c43ca1111c91ca40c1c400040e3f53043031c41c400036934c13e16f3ae3ae00038437e19134c00009934c3652c80b90ba33d,
0xba19c3ae3ae0002422030f426627d25e0b637031710e16827137a40a38038419b25e00026925e25e00013e0b70b825e33d25e00036533618b13b27138423108312c13e4283c30bc0bd3ca25230f1110be1d740013e0003f511110f3cc0be0c03c33c300033633719d33600010c10e2694080b733d2690000a444745b44504f2a82c044e23a23b0de04f0000d32360e022a44e44d25044e0000fe1040a423721029b0d40de4471691690001692541690000ff01c0a444744925422a0de0e02360dc16900e0a705f2010f344900010310400a1690a720116900007b0ff1000fe3ad1010e301501445b2b60050c40c40000ce0ff1000fe3ad1011020cf0150142b612b03235f03200004600502621116b09b09c35f24835f00026a22d20022a2510dc0d42500f324844d0df24525c20320525f0f42660f535440e2480001ca23432f25e18b3652710832310bb42840817b40e3ca2521110be4003fa1d740e00040e3f530411110f1b60163c81ec40e00033932f25e18b36527108342840817b,
0x36a26f3653f50b90ba12419c36909419701139c19700036a23136a0000523831433f50000dc0d444d25f36726f41d3373f52820860f528c1790b50b637010e37c37518417900026940a23117908318017900040817b17938a17900036c36946538a37d19f19237718009414b0be0bf3cc3f710f1800000f42663340b50b617e37009310e40a45e1c82533f510f3f50003ca1c81c91671c800016c26933437e2311fd36a33400033636a08336a0000bb4283751800942533f510f3360002422030f42663340b50b617e37009310e40a45e3c33ca1c81c916733700026940a2313343710830bb4283c30bd3ca0941111c91210312ee1d733400036a0bb4283713c318009437100033733633417b36a33400025e37a27b28208631721f18226925310f2ed0b840817b3673670000f426627d3fa0b637031710e16827137a40a38038419b37a00016c26937e3653fa3ae1fd3813fa0000b70b836936a18a3771431913e137e16f37e0003653ae3812710830bb4283c33ca2521110be4003fa1d73fa,
0x39b0042c044e23d2010df00a0000de0e039b39b00004f1003ad10145b45400502633825025120022a0df0f31e324120525c05204f00017923a2010524522e80b50b617e37037c09310e2732712821c840a3c345e05200016c2692e82e80002e827427027321f40225310f2ec0b70b80114584064074051f82e80003f52ec4630be2ec0000bc0bd3ca1114023fd1d74020002e80f436926626f37e3710830bb4283c30bd3ca0941111c91210312ee1d72e80002820862e82e80000f426637e3653693f52710830bb4283c30bd3ca0941111c91210312ee1d73690000b90ba19c36934c19916f3b33690001fd37c16c10c28e0862e827021f1970b70b805212409425301145810f4064074051f805200005214338637618a0520003f50b90ba12409425301110f2ec1970002e826f21f1821972530b810f2ed2e80002312e80bb12a3692e80003752e82e800014319a37737d12a12a00021f1823f52530ba10f2ed1970000f426628e0f519728e0000b50b637010e37c37518437c00016c10c37e,
0x2b601f0c828601f0000a40f10a620f3223220001f90c943723912b2120e93b00db10042321b21b0001f90fe1042682100c71690001f922e2242110da0c723227227505f0f50c922c2490a50db2680e810521b01e20f10001521401f0c828608e0000ff01c00e0e80e80000fe1040f12680001f92a32681f900008e2682680000322252382222261fa0c41692682680004492b946120022a0f32011050362ae1010a402d25545b4454472a804e23b2580d344e2360151e325c2680f420327b2820df46025127044f22b1650b50b617e37009310e37840a46545e37d10f18409626800026923140a18042840810f09416316536d16500010f3f43f71ea1e80be1ce42710f00011110f3c010f0001800831800000ff01c0a42954472010000d60d53ad2a82c00a429510546101c46100044910520144900000a08506629f01510a1012a844e0d520023b23d0f34450df25b2010a72010000e00d52360d50000d30d223644e0000de0e02400de00004f00f00a0141000a42540a705f0f327a0f427d,
0x25441f0a40f120c09e2120001f922322e2242110da0c723227227505f0f50c922c2490a50db0c622724a1450a50001451052631010a620f1061450001f92592632140c82630001f90ff01c2b000e2b225d0fb20c1060f20a303b2592900a843a2701bb0542d32301450e00c836d07210d1283ac3ab1873a118c39d13c15f36f14500040a3293b13c135114b36d18109436d00010d29e13c39039d3b118c3b10002e214b2ed14b0001f90bf0c142835545e1102f910d17635132935719132900010e3903ac15f39d3b118c40a0001f90641ee37040a1451bb10e4081580b714e3e139639119a1bb0001f90c840a40a00037007210d37000014d23140a3b440a0003b44082e210d3b400036c2ed14b10d13c3b408e3b40001f932834f3c135132918919134d14b1991b930514b00010e40814d39008e1534631ba3061101ed3e514d0003ac3aa1a208e00008e01f01f0001f901f22d2000f30e52100ff1000e30e908627a0c901f0001f90da0c727227505f0f50e810521b3221001010150e9214,
0x1af1b102e04a00011011142c3f23b600031204c19d18e3951d114611009409504a3b604a0001f943d45c20b27144201f0001690a80a800001f0a80a80000a50a80a80000a822d20022a0f327a0a80001f927409c27a12b0c627a0001f921c12b0c92742d02740001f909d1002d021425c0c82d00001f90a40a62104360042581062c010521543a43822809d09f09d00027126f2550a743a43a0001f90db0c623d0860c921c0001f912b0c90dc2740862581062bf2c021c10509e2150ab2280d928125143a4020541710560b50b62de17745e10e3ba32541743a00019336533e13905605600038333e13b33e00010e1b53903ac1513913a11931930001f931721f4023ba2d710d10e09905633e3654020004082d73883900b908e2d70001f90da0c727227505f0f521222c2490db0c60a80a80000a80ff1001011020e92630a80000a40a620f1060a82390e923c2593380e01050e725d0f90a80001f926310525d0a827009d43b2270a80000a70a80a80001f90c943723912b2120e94310db100,
0x13a0471711b50b33663a50bb14a0bc0bd0943d63bb08f1102ca2c91160b30003b62f60c114a0003a539e14a3a50000bf0c10c23f24204261b70c10000641ee4080403b62f20b732b39413213a13a0001f92f21ba3bb2171ec3052f200020b12f0ee3661d310e3fc1d30000b50b617e07237045e09310d1281293a41a513a3b60ee0be0c04124113d31af1b102e0ee0001f91aa36627325610e1ee4083b62f21ba1d33bb2170403051ec1d30000b709912f10d3983af18618e12f00024731210e3a404c19d18e1d106c11013d1832f20be1aa41800d4161df1aa0000bd09441e1a61830be31a3161ed1830002f22f60bf3a90001f927144222820b14629917124710e3a41b53a904a1500b617745e3b60ee4140be1bc3f215000004c3953921501500002e50b607213a3a93a90003701ee21f3b61460b70b809901130810d3f232b1bc30514600024731210e4083a40ec38818e0be3cf1aa14609500d14600029917124710e3a41b504a0b617e07217745e09312913a3b60ee0be0c04114123d3,
0x1f907529506e20f01c0c945727c0750001f901e45c07520f01c0500c927328327c44045720b0750001f90f80fa0cc2802770cb24d0db2151054570eb2952c001f0eb0001f90fe1031042682b923729b0850f80fa0cc1072812802772c00cb0f524d0db24924001f4264260001f913d2274422732712563703d24264260000c10bc0bd3d61104204261d74260003550c10470b70b832b18639413219d0c10003660400471b52f63a50bb0470004081d33121ba3250402c419a42d3051ec04000010d10e3d22313d200015020e13d13d0001f90b313d44244327325610d37013a0471711b53663a50bb39239514a1961990bd0943d61a63bb18111031631a41e1ed13d00020b12f0ee36631210e04c3a419d18e06c13d4183d618311013d0003b60ec3a90be0bf2992574182f24180001f922820e4422732562303703d210d2e43663a50bb2f60bc0bd0943d61441102f74261d720e0003550c12f62f60001101113553f23f70be3550000641ee0ef0ec0be1d30001f91d344244327325610d370,
0x38e0941442f90ba19c3923a01913a71991af0be01d04419900042731b1af1af0002f92f701d2f90003b63a90b50b60721281293ac32545e3a819e19b4154141e91e631c31c00038e0ec3a90be0bf0ba4154143ac1e919e19b3093a90001f90ee04e4441714422732563d223042e2e445e3a50853d62521100be2a24440003550ef4154141e80850003a53703663a500022722843d17142e1b545e1773b64154174141e81710001f927144244422843d17142e1b545e1773b64154174141e84440001f910a29b08532a20e0ee4422732563d237004c00f42e1b52e43a53660ee0001ee4083fc3550b707301104c0001ee4083fc3b60b70730110c200022720b43d0c20b60ee3e10ee0003e10b73e10001f93fc04c21f0b70991222563963943e10943bc19a19d0c21320c200010d10e09907236643d0001f927144244422820b32a21f3700ee29917132a0003fc04c0b70991711223e139639429909419a19d21f13221f0001f910d32a45f32a0000eb1003ad01443d0eb0000eb2720750eb000,
0x14919e1a23011a40000bc3d61a30510941102f912645f05100025921e0360662b001404c04c0001f910d10e43d07222736643f0b70b828336c43d0004692e43e12992570b604c0c222704c0001f93fc0b50b637045e29946922743f2831770ef3550be0734690000bd3d62521100be2761770001774693b60734690001f90de2490c941f0cd27e0cd0001f90f80fa0cc1e32812802770cb0f524d25a0db2492152401054420cb0001f94442b920c29502d25503610a04e2284422733d21940b70b81a535542b0721293b53a718744200039939301145819e42b4101f01ed30942b0000bc3d61a31a511004439939336c17f1471912f72f81d71a50001a63553a91ba0b60721293ac32545e3a818719b4154143a11e91e61941940000bc0bd3d61a31a61a51101993661a600022843d31c0b70b80991220930443b63131293b53a718722800039939339201145819119e18a42b4100971f01ed3133130000941a504400031c0bc0bd3d61a31a61101a536619931c00017e0721281291a51a5000,
0xb90510001f90dc44124a1361471d300f1b53a50bb1612f63a00941441360001ee1d33903550671ba1d30002954684083900640670b91473270941470001f925904e02b10620f0dc44124a13625646842e1b53a504e0002954080642f60bc0bd3d61a309406046811014401d0184680001f941f24f24d20f0ca10627743d04c1052b02b210a3532b000035342a35300020b0b70b82e41090073701ee3e139645801119a3f211142942a2f31ec42a0001f931220b00f43f1b52832603a53700bb3662f616109439f14420b0001f91a422743f2832603701ee1d33123550671ba31200020c2951a40b70b80993533530001f929e0b537035326013143f3530001f929e2f543f28326009806408029e0001221310943973913b623345818a19a2f54211f21f730e2f50001f92c43121a405143f3b62832601ba08e1a40000b50b617e0721283ac3ab2c445e09314018719e3a118c09639d3b619f3254142fa1e71ec30b4121dd2c40003663120513b60ec0be0bf42c1ab4631a44194133ac1e91ec,
0x2592bf10525d0f92a529024d43c44020c27310e43c0001ae10d10e0722e310e0002e30b70b836c2e30002e22e32e30001b50b50b63700542e445e22f0ef0be1ae4143f41111ae0001b50b70b82e43961090073e10641ee19a0200113051ae1b50003d81b50070644083901580672311b50001b51980bb4282930ef0be1ae4143f41111b50000541b51980bb42822f0ef0be1ae4143f41113d80001ae1ea1e83d81ae0003d62521100be22f22f0001f943b2a800e10a1053b224d0ca2a427e25a0f92a40001f94350f50c927722c20f0c843d10623e21443f10a28326728d2bf43b37024a20c0c00b70b83e136c09843b0001d336600f1b51773551984280ef4140be0c01ae0291f30c000039539219619813534d1980000941771491440bb3a01770001f927e0f92b03b20e010a23e43f2832602814350a910e01c43500004e10501c2b229501c00013622c2952f60b70b83e10982950001d300f1b53a50bb1612f63a00941442f600020c2954684080640510b7080098295000390051067327,
0x23e00026c26d26e27843f23e07b0ff1003ad01405523e00026c1f90fe10326829b1370660f80fa0d444b28128024922743f43f00026c23e0ff1000cf1e30cd23e00026c1f90f129b0f80fa1e30d42812800d224943f23e23e00006d26c26c00042609a26c22426c0002a34264260000a826d26e27809b22322e2242110da2324264260004260eb0ec4260001f90cb0ff1003ad1011020150142141e33b22b62720cd0db0f041f24f0f527e27c0f90ca43d25a0bd38d3b643f28335536c36638e0ec1ba0be0bf4172f42763f702a19b1c21c64083aa0ae15a0ec0000b70b82e43e145801136c02a16115a4043f20641c21c60ae36c0002273b61403b60000b617e38d3e138c38d0003a40b70b80993944582f40111311404114101ed1e81ef3e030a1b21400003a438e0ec19d0be0bf13f41702a3a40000bd3d61a31100160bd0001ee4080ec3b60be42c1ab01141619619b1b335630a13f13f0000f52630f50000cb2720f10cd0db43c0cb0001f92a427c0f50c927720f0c823e21410a2a8106,
0x9a22422223826b09a00009a22422400009a22222200023809a09a0002a32382380001f926c1012252382222260e13b00c40cc20022a0f34320860f40fe43342f4344512502380001f923b4400dc2502454330d225c4330000fe1042100fe00026c25b4470ff10045101545100026c0a42584474470001f926c23b0dc2362ea27126f43027d0c82814402420d226425c26206f44000026c0040d22a80d20003380e00de2360cc0cc0001f92292750cc0c52890cc0001f926c0014322290140fe1040a429b25444722900026c0350d60ff10001501445101400026c0f12540d50d607d2bf0d60001f926c0f30c525b25d45103544502f03500026c1f923722d20022422a09b1690c30f323d09c21c0c90d92511010a42580a60d410100026c0ff1001010152b644b10100012b23d0db23d0001f926c09c21c2400c825c0040d22a821c00026c0d10da2b92370cd23700026c1f922e09b0c72722750fb0cf12b0cd0cd00022e21123223e22e00026c1f923e0c72722750cd0fb0cf]

theorem ρ7 : ∀ v, v < 24 → (Tm 0x6312).testBit v = true → v < 4 ∨ (7 ≤ v ∧ (0x6312 : Nat).testBit (v - 7) = true) := by decide
theorem ρ8 : ∀ v, v < 24 → (Rm 0x6312).testBit v = true → 4 ≤ v ∧ ¬ (7 ≤ v ∧ (0x6312 : Nat).testBit (v - 7) = true) := by decide
def ο5 : ε4 0x6312 ν ε η ξ = true := by decide +kernel
def ο6 : β6 12 12 4095 255 2410 55 (δ7 α0 ν ε η ξ) (δ2 ν ε η ξ) Φ = true := by
  decide +kernel

-- params: depth 12 tokBits 12 tokMask 4095 perChunkM1 255 steps 2807 chainFuel 69 nfixed 1179
def α1 : Nat := 0x8000000080000000800000008000000080828080b000000000000000000000000000000000000000000000000000000100010505e00000000000000000000000000000000000000000000020000000208000a02ac00000000000000000000000000000000000000000000000000000000001005580003fffffffffffffffffffffffffffffffffff
def ο : List Nat := [0x7,0xb,0xd,0x182,0x882,0x400082,0x502,0xc02,0x2802,0x402002,0x184,0x884,0x400084,0x504,0xc04,0x2804,0x402004,0x508,0xc08,0x2808,0x402008]
def θ : List Nat := [0x21030,0x41030,0x81030,0x24030,0x84030,0x48030,0x208030,0x90030,0x210030,0x120030,0x820030,0x240030,0x840030,0x41050,0x84050,0x108050,0x90050,0x210050,0x820050,0x840050,0x9210,0x81210,0x801210,0x84210,0x204210,0x208210,0x90210,0x210210,0x810210,0x49010,0x821010,0x841010,0x124010,0x248010,0x920010,0x9060,0x21060,0x41060,0x81060,0x84060,0x90060,0x210060,0x820060,0x240060,0x840060,0x81220,0x801220,0x104220,0x204220,0x108220,0x208220,0x210220,0x810220,0x900220,0x49020,0x821020,0x841020,0x124020,0x248020,0x920020,0x81240,0x801240,0x84240,0x204240,0x208240,0x90240,0x810240,0x900240,0x49040,0x821040,0x841040,0x124040,0x248040,0x920040]
def κ : List Nat := [0x33,0x53,0x63,0x35,0x55,0x65,0x39,0x59,0x69,0x71,0x292,0x10092,0x100092,0x800092,0x6012,0x202012,0x44012,0x28012,0x622,0xa22,0xc022,0x220022,0x500022,0x642,0xa42,0x4442,0x202042,0x18082,0x110082,0x20302,0x11102,0x30102,0x220102,0x5402,0x44402,0x804402,0xc0402,0x880402,0x222002,0x54002,0x444002,0x70002,0xe0002,0x2a0002,0x314,0x1114,0x800114,0x2214,0x40214,0x1414,0x80414,0x800414,0x6014,0xa014,0x202014,0x44014,0x404014,0x88014,0x30014,0x220014,0xc0014,0x140014,0x180014,0x500014,0x324,0x1124,0x10124,0x800124,0x624,0xa24,0x2224,0x20224,0x400224,0x1424,0x80424,0x800424,0x1824,0x201024,0xa024,0x202024,0x804024,0x28024,0x88024,0x110024,0x220024,0x180024,0x500024,0x600024,0x644,0xa44,0x2244,0x20244,0x40244,0x400244,0x1844,0x8844,0x100844,0x3044,0x5044,0x11044,0x201044,0x6044,0x202044,0x44044,0x404044,0x28044,0x220044,0xc0044,0x180044,0x880044,0x600044,0xa00044,0x20304,0x11104,0x201104,0x30104,0x220104,0xa00104,0x40604,0x22204,0x60204,0x440204,0x5404,0x44404,0x804404,0xc0404,0x880404,0x101804,0x180804,0x7004,0x203004,0xe004,0x2a004,0x222004,0x54004,0x444004,0xc04004,0x38004,0xa8004,0x888004,0x70004,0x150004,0xe0004,0x2a0004,0x1c0004,0x540004,0x380004,0x700004,0xe00004,0x10118,0x800118,0x2218,0x1418,0x80418,0x3018,0x11018,0x6018,0xa018,0x202018,0xc018,0x44018,0x404018,0x804018,0x18018,0x28018,0x88018,0x808018,0x30018,0x220018,0xc0018,0x140018,0x880018,0x500018,0x600018,0x628,0x400228,0x1428,0x80428,0x800428,0x1828,0x8828,0x3028,0xa028,0x202028,0x18028,0x88028,0x808028,0x30028,0x110028,0x180028,0x300028,0x500028,0x600028,0x2248,0x1848,0x100848,0x5048,0x201048,0x6048,0x202048,0x44048,0x404048,0x18048,0x30048,0x110048,0x220048,0xc0048,0x600048,0x20308,0x30108,0x220108,0xa00108,0x40608,0x22208,0x60208,0x440208,0x5408,0x44408,0x804408,0xc0408,0x880408,0x101808,0x88808,0x180808,0x7008,0x203008,0xe008,0x2a008,0x222008,0x54008,0x444008,0xc04008,0x38008,0x70008,0x150008,0xe0008,0x2a0008,0x1c0008,0x540008,0xa80008,0x700008,0xe00008,0x2b0,0x330,0x630,0xa30,0x2230,0x20230,0x40230,0x400230,0x5030,0x101030,0x201030,0x88030,0x808030,0x180030,0x300030,0xa00030,0x650,0xa50,0x2250,0x20250,0x40250,0x400250,0x1850,0x5050,0x101050,0x201050,0xc050,0x44050,0x804050,0x88050,0x808050,0x110050,0x180050,0x880050,0x300050,0xa00050,0x390,0x10190,0x800190,0xa90,0x400290,0x18090,0x808090,0x110090,0x710,0x20310,0x800510,0x11110,0x201110,0xa00110,0xe10,0x40610,0x2a10,0x22210,0x402210,0x60210,0x440210,0x5410,0x44410,0x804410,0xc0410,0x880410,0x101810,0x88810,0x180810,0x7010,0x203010,0x15010,0x111010,0x301010,0xe010,0x1c010,0x80c010,0x54010,0xc04010,0x38010,0xa8010,0x888010,0x150010,0xe0010,0x2a0010,0x1c0010,0x380010,0xa80010,0x700010,0xe00010,0x360,0x660,0xa60,0x2260,0x20260,0x40260,0x400260,0x5060,0x101060,0x201060,0xc060,0x804060,0x18060,0x808060,0x110060,0x300060,0xa00060,0xaa0,0x4002a0,0x88a0,0x1008a0,0x5000a0,0xc000a0,0x720,0x20320,0x11120,0x201120,0x30120,0x220120,0xa00120,0xe20,0x40620,0x2a20,0x22220,0x402220,0x60220,0x440220,0x5420,0x44420,0x804420,0x880420,0x101820,0x88820,0x180820,0x7020,0x203020,0x15020,0x111020,0x301020,0xe020,0x1c020,0x80c020,0x54020,0xc04020,0x38020,0xa8020,0x888020,0x150020,0x2a0020,0x1c0020,0x540020,0x380020,0xa80020,0x700020,0xe00020,0x3c0,0xac0,0x4002c0,0x740,0x20340,0xe40,0x40640,0x2a40,0x22240,0x402240,0x60240,0x440240,0x5440,0x804440,0x880440,0x101840,0x88840,0x180840,0x7040,0x203040,0x15040,0x111040,0x301040,0xe040,0x222040,0x1c040,0x80c040,0x54040,0xc04040,0x38040,0xa8040,0x888040,0x150040,0x2a0040,0x1c0040,0x380040,0xa80040,0x700040,0xe00040]
def ρ : List Nat := [0x11e,0x81e,0xae,0x12e,0x82e,0x40002e,0xce,0x14e,0x48e,0x108e,0x208e,0x90e,0x210e,0x120e,0x10020e,0x20020e,0x40040e,0x40080e,0x156,0x916,0x2116,0x400416,0x400816,0xe6,0x166,0x866,0x20a6,0x40a6,0x400426,0x400826,0x4c6,0x20c6,0x946,0x2146,0x400146,0x400446,0x401046,0x2486,0x20486,0x200486,0x4906,0x40906,0x400906,0x102106,0x9206,0x801206,0x104206,0x90206,0x102406,0x420806,0x91a,0x211a,0xea,0x4aa,0x20aa,0x40aa,0x212a,0x40082a,0x4ca,0x20ca,0x2000ca,0x94a,0x40014a,0x248a,0x2048a,0x490a,0x4090a,0x40090a,0x10210a,0x48010a,0x9020a,0x41080a,0x84080a,0x932,0x2132,0x20832,0x952,0x2152,0x400152,0x400452,0x4912,0x40912,0x400912,0x82112,0x12412,0x410412,0x420412,0x210812,0x410812,0x420812,0x4e2,0x20e2,0x962,0x24a2,0x204a2,0x2004a2,0x420a2,0x820a2,0x240a2,0x4922,0x40922,0x400922,0x410422,0x420422,0x204822,0x410822,0x810822,0x420822,0x240822,0x840822,0x24c2,0x204c2,0x4942,0x40942,0x400942,0x42142,0x102142,0x48142,0x480142,0x408442,0x410442,0x420442,0xdc,0x15c,0x49c,0x209c,0x409c,0x2009c,0x4009c,0x8009c,0x20009c,0x91c,0x211c,0x8011c,0x241c,0x841c,0x40041c,0x481c,0x4081c,0x20081c,0x40081c,0xec,0x4ac,0x10ac,0x20ac,0x40ac,0x200ac,0x400ac,0x2000ac,0x92c,0x412c,0x812c,0x40012c,0x4cc,0x20cc,0x40cc,0x400cc,0x800cc,0x94c,0x214c,0x4014c,0x40014c,0x1084c,0x248c,0x2048c,0x20048c,0x2108c,0x4108c,0x8108c,0x4208c,0x8208c,0x8408c,0x20408c,0x24008c,0x490c,0x4090c,0x40090c,0x4210c,0x8210c,0x10210c,0x8410c,0x40810c,0x48010c,0x80120c,0x10420c,0x20420c,0x20820c,0x9020c,0x21020c,0x81020c,0x90020c,0x40840c,0x41040c,0x20480c,0x41080c,0x42080c,0x84080c,0x40900c,0x81200c,0x4b4,0x20b4,0x200b4,0x400b4,0x800b4,0x2000b4,0x934,0x2134,0x400434,0x10834,0x20834,0x4d4,0x20d4,0x40d4,0x200d4,0x400d4,0x800d4,0x954,0x2154,0x80154,0x2454,0x400454,0x10854,0x2494,0x20494,0x200494,0x21094,0x41094,0x81094,0x42094,0x82094,0x24094,0x84094,0x204094,0x240094,0x4914,0x40914,0x400914,0x42114,0x82114,0x102114,0x48114,0x480114,0x12414,0x102414,0x108414,0x208414,0x408414,0x210414,0x410414,0x120414,0x420414,0x24814,0x204814,0x210814,0x410814,0x810814,0x420814,0x820814,0x240814,0x840814,0x409014,0x421014,0x481014,0x812014,0x842014,0x4e4,0x20e4,0x40e4,0x200e4,0x400e4,0x800e4,0x964,0x100164,0x24a4,0x204a4,0x2004a4,0x210a4,0x410a4,0x810a4,0x420a4,0x820a4,0x240a4,0x840a4,0x2040a4,0x2400a4,0x4924,0x40924,0x400924,0x42124,0x82124,0x102124,0x84124,0x48124,0x408124,0x480124,0x408424,0x204824,0x210824,0x410824,0x420824,0x240824,0x421024,0x481024,0x812024,0x902024,0x24c4,0x204c4,0x2004c4,0x210c4,0x410c4,0x810c4,0x420c4,0x820c4,0x240c4,0x840c4,0x4944,0x40944,0x400944,0x42144,0x82144,0x102144,0x408144,0x480144,0x408444,0x410444,0x420444,0x210844,0x410844,0x810844,0x820844,0x409044,0x812044,0x4b8,0x20b8,0x200b8,0x400b8,0x800b8,0x2000b8,0x938,0x2138,0x400138,0x400438,0x10838,0x20838,0x400838,0x4d8,0x20d8,0x200d8,0x400d8,0x800d8,0x2000d8,0x958,0x2158,0x8158,0x40158,0x400458,0x10858,0x2498,0x20498,0x200498,0x21098,0x41098,0x81098,0x42098,0x82098,0x24098,0x84098,0x204098,0x240098,0x4918,0x40918,0x400918,0x42118,0x82118,0x102118,0x480118,0x12418,0x102418,0x408418,0x410418,0x120418,0x420418,0x24818,0x204818,0x210818,0x410818,0x810818,0x420818,0x820818,0x840818,0x409018,0x481018,0x92018,0x812018,0x842018,0x902018,0x4e8,0x20e8,0x40e8,0x200e8,0x400e8,0x800e8,0x968,0x2168,0x400168,0x410068,0x24a8,0x204a8,0x2004a8,0x210a8,0x410a8,0x810a8,0x420a8,0x820a8,0x240a8,0x840a8,0x2040a8,0x2400a8,0x4928,0x40928,0x400928,0x42128,0x82128,0x102128,0x48128,0x408128,0x480128,0x408428,0x210428,0x410428,0x420428,0x204828,0x210828,0x410828,0x810828,0x420828,0x820828,0x840828,0x409028,0x812028,0x902028,0x24c8,0x204c8,0x2004c8,0x210c8,0x410c8,0x810c8,0x420c8,0x820c8,0x240c8,0x840c8,0x4948,0x40948,0x400948,0x42148,0x82148,0x102148,0x84148,0x104148,0x48148,0x408148,0x480148,0x408448,0x410448,0x120448,0x420848,0x490048,0x4f0,0x970,0x24b0,0x204b0,0x2004b0,0x410b0,0x420b0,0x820b0,0x4930,0x40930,0x400930,0x42130,0x82130,0x102130,0x84130,0x108130,0x408130,0x480130,0x12430,0x102430,0x108430,0x408430,0x410430,0x420430,0x410830,0x420830,0x820830,0x240830,0x840830,0x24d0,0x204d0,0x2004d0,0x210d0,0x410d0,0x810d0,0x240d0,0x840d0,0x4950,0x40950,0x400950,0x42150,0x82150,0x102150,0x84150,0x408150,0x480150,0x12450,0x102450,0x108450,0x408450,0x410450,0x420450,0x210850,0x410850,0x810850,0x820850,0x840850,0x24e0,0x204e0,0x2004e0,0x410e0,0x420e0,0x820e0,0x240e0,0x4960,0x40960,0x400960,0x42160,0x82160,0x102160,0x408160,0x480160,0x410460,0x410860,0x420860,0x840860]
def Ψ : List Nat := [
0x590830860eb0eb0000400640670ea0ea0000350560590e90e900003d07e0840e80e800003307e0830e70e700002203d0400e60e600002707b0820e50e500002705e0650e40e400002704504c0e30e300001f05e0640e20e200001805e0630e10e100001804504a0e00e000000d07b07e0df0df00000d0450480de0de00000d01f0220dd0dd0000840dc0dc0000830db0db0000650da0da00004c0d90d90000570d80d800004a0d70d700003d0d60d60000840d50d50000670d40d40000830d30d30000590d20d20000650d10d100004c0d00d00000640cf0cf0000400ce0ce00004a0cd0cd0000350cc0cc0000480cb0cb00003d0ca0ca0000330c90c90000700c80c80000140c70c700000a0c60c60000050c50c50000700c40c40000140c30c300000a0c20c20000050c10c100006a0c00c00000070bf0bf0000010be0be0000700bd0bd0000140bc0bc00000a0bb0bb0000050ba0ba00006a0b90b90000070b80b80000010b70b700008a08b0b60b600008908b0b50b500008908a0b40b4,
0x8b08c08d11911900008a08d08e11811800008a08c08e11711700008a08c08d11611600008908d08e11511500008908c08e11411400008908c08d11311300005908308611211200004006406711111100003505605911011000003d07e08410f10f00003307e08310e10e00002203d04010d10d00005107b08610c10c00002707b08210b10b00002704504c10a10a00001f05e06410910900001805e06310810800001804504a10710700000d07b07e10610600000d04504810510500005908308610410400004006406710310300003505605910210200003d07e08410110100003307e08310010000002203d0400ff0ff00005107b0860fe0fe00002707b0820fd0fd00002705e0650fc0fc00001f05e0640fb0fb00001f0510570fa0fa00001805e0630f90f90000180510560f80f800000d07b07e0f70f700000d0450480f60f60000840f50f50000670f40f40000830f30f30000650f20f200004c0f10f100004a0f00f00000480ef0ef00003d0ee0ee0000330ed0ed0000220ec0ec000,
0x4e14f14f00006614e14e00003714d14d00004b14c14c00007114b14b00003f14a14a00006214914900002314814800001c14714700007c14614600004614514500000e14414400003a14314300001214214200007a14114100000c14014000000313f13f00004d06606813e13e00004204d04e13d13d00003704104213c13c00003f07107513b13b00002c03f04113a13a00003406206613913900004607c08513813800003b04604e13713700001907c08013613600001903b03f13513500000e01901b13413400002f05d06613313300002602f03713213200000c02602a13113100000302f03013013000002504f05812f12f00001d02502d12e12e00006212d12d00001912c12c00000912b12b00000612a12a00007712912900006612812800002412712700000912612600000612512500003612412400003f12312300006212212200001c12112100007912012000004f11f11f00002511e11e00000211d11d00008c08d08e11c08e00008b08d08e11b11b00008b08c08e11a11a000,
0x4218b18b00001203003418a18a00000603a03b18918900005d07a08718818800002f05d06618718700002602f03718618600000c05d06118518500000c02602a18418400000302f03018318300008718218200007818118100008518018000005b17f17f00004e17e17e00006617d17d00003617c17c00007117b17b00003f17a17a00006217917900001c17817800006117717700002a17617600001b17517500001517417400005317317300002117217200000f17117100006c17017000003a16f16f00003016e16e00001216d16d00000916c16c00000616b16b00007816a16a00007716916900005b16816800006616716700005816616600004b16516500003616416400008016316300006216216200002316116100006116016000000f15f15f00007c15e15e00004615d15d00000e15c15c00006c15b15b00003015a15a00001215915900000915815800000615715700007a15615600002615515500000c15415400000315315300007715215200005b15115100005a150150000,
0x1bd00004e1bc1bc0000661bb1bb0000371ba1ba0000811b91b900004b1b81b80000361b71b700002d1b61b60000801b51b50000711b41b400003f1b31b30000241b21b20000621b11b10000231b01b000001c1af1af00002a1ae1ae0000151ad1ad0000461ac1ac00000e1ab1ab0000121aa1aa00007a1a91a90000261a81a80000780870881a71a70000690770781a61a600005b0680691a51a500005a0750771a41a400004e05a05b1a31a300004d0660681a21a200004204d04e1a11a100004105805a1a01a000003704104219f19f00004b08108519e19e00003604b04d19d19d00002d03603719c19c00007108008819b19b00003f07107519a19a00002c03f04119919900003406206619819800002303403619719700001c02302419619600001506106219519500001501b01c19419400004705305b19319300000f05305419219200004607c08519119100003b04604e19019000001907c08018f18f00001903b03f18e18e00000e01901b18d18d00003a06c07518c18c00003003a,
0x621f41f400001501b01c1f31f300004705305b1f21f200002104704b1f11f100000f0530541f01f000004607c0851ef1ef00003b04604e1ee1ee00001907c0801ed1ed00001903b03f1ec1ec00000e01901b1eb1eb00003a06c0751ea1ea00003003a0421e91e90000120300341e81e800000603a03b1e71e700005d07a0871e61e600002f05d0661e51e500002602f0371e41e400000302f0301e31e30000781e21e200004e1e11e10000661e01e00000581df1df0000371de1de00002d1dd1dd0000711dc1dc00003f1db1db0000621da1da00001c1d91d90000611d81d800001b1d71d70000531d61d600000f1d51d50000121d41d40000781d31d30000771d21d20000691d11d100005b1d01d00000581cf1cf0000371ce1ce0000811cd1cd00004b1cc1cc00002d1cb1cb0000621ca1ca0000231c91c90000151c81c80000211c71c700000f1c61c600007c1c51c50000461c41c400000e1c31c300006c1c21c20000061c11c10000781c01c00000771bf1bf0000851be1be00005a1bd,
0x22b00000102502622a22a00000100200322922900008722822800006922722700008522622600005b22522500005822422400008122322300004b22222200008022122100003f22022000002421f21f00006121e21e00005421d21d00001b21c21c00000f21b21b00006c21a21a00003a21921900003021821800001221721700000921621600000621521500008721421400006921321300005b21221200008121121100004b21021000006120f20f00005420e20e00001b20d20d00006c20c20c00003a20b20b00003020a20a00001220920900000920820800000620720700000320620600000220520500007808708820420400006907707820320300006808508720220200005a07507720120100004e05a05b20020000004d0660681ff1ff00004204d04e1fe1fe00004105805a1fd1fd0000370410421fc1fc00002d0360371fb1fb0000710800881fa1fa00003f0710751f91f900002c03f0411f81f80000340620661f71f70000230340361f61f600001c0230241f51f5000015061,
0x4d06606825525500004204d04e25425400004105805a25325300004b08108525225200003604b04d25125100002d03603725025000007108008824f24f00002c03f04124e24e00002408008124d24d00002402c02d24c24c00001c02302424b24b00005406106924a24a00002a05405824924900001b02a02c24824800001506106224724700001501b01c24624600004705305b24524500002104704b24424400000f05305424324300004607c08524224200003b04604e24124100001907c08024024000001903b03f23f23f00000e01901b23e23e00003a06c07523d23d00003003a04223c23c00001206c07023b23b00001203003423a23a00000901201423923900000603a03b23823800000600900a23723700005d07a08723623600000c05d06123523500000c02602a23423400000507a07c23323300000302f03023223200000300500623123100002504f05823023000001d07908122f22f00001d02502d22e22e00000206a06c22d22d00000200700922c22c00000107907a22b,
0x28600002104704b28528500000f05305428428400004607c08528328300001907c08028228200001903b03f28128100000e01901b28028000003a06c07527f27f00003003a04227e27e00001206c07027d27d00001203003427c27c00000901201427b27b00000603a03b27a27a00000600900a27927900005d07a08727827800002f05d06627727700002602f03727602600000c05d06127527500000c02602a27427400000302f03027327300000300500627227200006a07908827127100004f06a07727004f00000704f05326f26f00000701d02126e01d00000206a06c26d26d00000200700926c26c00008726b26b00006926a26a00005826926900008126826800002d26726700008026626600002426526500006126426400005426326300001b26226200006c26126100003a26026000003025f25f00001225e25e00000925d25d00000625c25c00000325b25b00007808708825a25a00006907707825925900006808508725825800005b06806925725700004e05a05b256256000,
0x1b02a02c2b02b00000150610622af01500001501b01c2ae2ae00004705305b2ad04700002104704b2ac2ac00000f0530542ab00f00004607c0852aa04600001907c0802a901900000e01901b2a800e00003a06c0752a72a700003003a0422a62a600001206c0702a52a50000120300342a42a40000090120142a32a300000603a03b2a22a200000600900a2a100a00000302f0302a002f00000300500629f29f00000206a06c29e06a00000200700929d29d00000100200329c29c00007808708829b29b00006907707829a29a00006808508729929900005b06806929829800005a07507729729700004e05a05b29629600004d06606829529500004105805a29429400004b08108529329300003604b04d29229200002d03603729129100007108008829029000002c03f04128f28f00002408008128e28e00002402c02d28d28d00001c02302428c28c00005406106928b28b00002a05405828a28a00001b02a02c28928900001506106228828800001501b01c28728700004705305b286,
0x2db0000b42da2da0000b406e2d92d90000b406d2d82d80000b40112d72d70000b40082d62d60000b42d52d50000b40b50b606e2d42d40000b40b50b606d2d32d30000b40b50b605e2d22d20000b40b50b60512d12d10000b40b50b600d2d02d00000b40b50b60112cf2cf0000b40b50b60082ce2ce0000b40b50b60102cd2cd0000b40b50b600b2cc2cc0000b40b50b60042cb2cb0000b40b50b62ca2ca0000b40b50b62c92c90000b40b50b62c82c80000b40b50b62c72c70000b40b50b62c62c60000b40b50b62c52c50000b40b50b62c42c40000b40b50b62c32c30000780870882c20870000690770782c10770000680850872c008500005b0680692bf2bf00004e05a05b2be04e00004d0660682bd06600004105805a2bc2bc00004b0810852bb04b00003604b04d2ba03600002d0360372b90370000710800882b808000002c03f0412b703f0000240800812b62b600002402c02d2b52b50000340620662b42b400001c0230242b301c0000540610692b205400002a0540582b102a000,
0x500553073070000b500806b06e3063060000b500803903c3053050000b500801701a3043040000b500402e0313033030000b50040100133023020000b506b3013010000b50083003000000b505c2ff2ff0000b50102fe2fe0000b50042fd2fd0000b506e2fc2fc0000b50112fb2fb0000b50162fa2fa0000b50102f92f90000b50042f82f80000b52f72f70000b50112f62f60000b50082f52f50000b403206e0742f42f40000b40130520552f32f30000b402704504c2f22f20000b40180510562f12f10000b400d07b07e2f02f00000b400d01f0222ef2ef0000b40110500552ee2ee0000b400806b06e2ed2ed0000b400803903c2ec2ec0000b400801701a2eb2eb0000b400405c05f2ea2ea0000b400402e0312e92e90000b40040100132e82e80000b406f2e72e70000b406d2e62e60000b406b2e52e50000b40112e42e40000b40082e32e30000b40102e22e20000b40042e12e10000b406e2e02e00000b406d2df2df0000b40162de2de0000b40102dd2dd0000b42dc2dc0000b42db,
0x803903c33433400000801701a33333300000402e03133233200000401001333133100003c07d08433033000003c06006732f32f00003206e07432e32e00002907d08232d32d00002906e07332c32c00001a06006332b32b00003106d07432a32a00002806d07332932900000806b06e32832800000803903c32732700000801701a32632600001602e03532532500001004304932432400001003803e32332300000405c05f32232200000402e03132132100000401001332032000000831f31f00001031e31e00000431d31d00003206e07431c31c00002906e07331b31b00002906006531a31a00003106d07431931900002806d07331831800001302802b31731700001104404931631600000806b06e31531500000803903c31431400000801701a31331300006d31231200006b31131100001131031000000830f30f00003230e30e00001130d30d00000830c30c0000b503c07d08430b30b0000b502906e07330a30a0000b502704504c3093090000b504406b0763083080000b5011,
0x40100133663660000b60293653650000b606b3643640000b60393633630000b60113623620000b60083613610000b60433603600000b603835f35f0000b601635e35e0000b601035d35d0000b600435c35c0000b606b35b35b0000b601e35a35a0000b60173593590000b60083583580000b605c3573570000b60383563560000b602e3553550000b60163543540000b60103533530000b600b3523520000b60043513510000b63503500000b606e34f34f0000b606034e34e0000b603c34d34d0000b601a34c34c0000b606d34b34b0000b602034a34a0000b60133493490000b60443483480000b60113473470000b60083463460000b605c3453450000b60433443440000b60383433430000b602e3423420000b60163413410000b60103403400000b600433f33f0000b633e33e0000b633d33d00003106d07433c33c00002806d07333b33b00002006d07233a33a00004406b07633933900001e03904033833800001105005533733700001103903e33633600000806b06e335335000,
0x38c00001038b38b00000438a38a0000b602b07f0823893890000b602206f0723883880000b603c07d0843873870000b603206e0743863860000b602906e0733853850000b601a0600633843840000b602806d0733833830000b602006d0723823820000b605107b08638107b0000b602707b0823803800000b602705e06537f05e0000b602704504c37e37e0000b601f05e06437d01f0000b601805e06337c0180000b601805105637b37b0000b600d07b07e37a07e0000b604406b0763793790000b601e06b0723783780000b601704404a3773770000b60110500553763760000b60110440493753750000b601103903e3743740000b600806b06e3733730000b600803903c3723720000b600801701a3713710000b603805c0673703700000b601605c06336f36f0000b601604304a36e36e0000b601004304936d36d0000b601003803e36c36c0000b600b04304836b36b0000b600b03803d36a36a0000b600b02e0333693690000b600405c05f3683680000b600402e0313673670000b6,
0x3106d0743bd3bd0000310520593bc3bc00002806d0733bb3bb00002805f0653ba3ba00002006d0723b93b900002005f0643b83b80000200520573b73b70000130520553b63b600001302802b3b53b500004406b0763b43b400001e0390403b33b30000110500553b23b20000110440493b13b100001103903e3b03b000000806b06e3af3af00000803903c3ae3ae00000801701a3ad3ad00003805c0673ac3ac00001605c0633ab3ab00001604304a3aa3aa00001602e0353a93a90000100430493a83a800001003803e3a73a700000b0430483a63a600000b03803d3a53a500000b02e0333a43a400000405c05f3a33a300000402e0313a23a20000040100133a13a10000293a03a000006d39f39f00001339e39e00004439d39d00001139c39c00000839b39b00004339a39a00003839939900002e39839800001639739700001039639600000439539500003239439400002939339300006d39239200001139139100000839039000005c38f38f00004338e38e00003838d38d00002e38c,
0x3eb00002006d0723ea3ea00004406b0763e93e900001e06b0723e83e800001e0390403e73e700001704404a3e63e60000110500553e53e50000110440493e43e400001103903e3e33e300000806b06e3e23e200000803903c3e13e100000801701a3e03e000003805c0673df3df00001605c0633de3de00001604304a3dd3dd00001602e0353dc3dc0000100430493db3db00001003803e3da3da00000b0430483d93d900000b03803d3d83d800000b02e0333d73d700000405c05f3d63d600000402e0313d53d50000040100133d43d40000503d33d30000083d23d20000433d13d10000383d03d000002e3cf3cf0000163ce3ce0000103cd3cd0000043cc3cc00003e07f0843cb3cb00002b07f0823ca3ca00004806f0763c93c900003306f0743c83c800002206f0723c73c700003c07d0843c63c600003c0600673c53c500003207d0833c43c400003206e0743c33c300002907d0823c23c200002906e0733c13c10000290600653c03c000001a0600633bf3bf00001a0320353be3be000,
0x41900006d41841800006b41741700001141641600000841541500005c41441400004341341300003841241200002e41141100001041041000000440f40f00002b07f08240e40e00002206f07240d40d00003207d08340c40c00002907d08240b40b00002906e07340a40a00002906006540940900003106d07440840800002806d07340740700002006d07240640600004406b07640540500001e06b07240440400001105005540340300001104404940240200001103903e40140100000806b06e40040000000803903c3ff3ff00000801701a3fe3fe00001604304a3fd3fd00001602e0353fc3fc0000100430493fb3fb00001003803e3fa3fa00000b0430483f93f900000b03803d3f83f800000b02e0333f73f700000405c05f3f63f600000402e0313f53f50000040100133f43f400005507f0863f33f300002b07f0823f23f200004806f0763f13f100003306f0743f03f000003c0600673ef3ef00003206e0743ee3ee00002906e0733ed3ed0000290600653ec3ec00001a0600633eb,
0x3c07d08444844800003207d08344744700003206e07444644600002907d08244544500002906e07344444400002906006544344300001a06006344244200001a03203544144100003106d07444044000003105205943f43f00002806d07343e43e00002006d07243d43d00001305205543c43c00001302802b43b43b00004406b07643a43a00001105005543943900001104404943843800001103903e43743700000806b06e43643600000803903c43543500000801701a43443400003805c06743343300001605c06343243200001604304a43143100001602e03543043000001004304942f42f00001003803e42e42e00000b04304842d42d00000b03803d42c42c00000b02e03342b42b00000405c05f42a42a00000402e03142942900000401001342842800002942742700006d42642600003942542500001e42442400001142342300000842242200005c42142100004342042000003841f41f00002e41e41e00001041d41d00000441c41c00006e41b41b00003241a41a000029419,
0x3206e07447647600002907d08247547500002906e07347447400002906006547347300001a06006347247200003106d07447147100002806d07347047000002805f06546f46f00002006d07246e46e00004406b07646d46d00001e06b07246c46c00001e03904046b46b00001105005546a46a00001104404946946900001103903e46846800000806b06e46746700000803903c46646600000801701a46546500003805c06746446400001605c06346346300001604304a46246200001602e03546146100001004304946046000001003803e45f45f00000b04304845e45e00000b03803d45d45d00000b02e03345c45c00000405c05f45b45b00000402e03145a45a00000401001345945900007345845800006b45745700001145645600000845545500004345445400003845345300002e45245200001645145100001045045000000444f44f00005507f08644e44e00003e07f08444d44d00002b07f08244c44c00002b04904c44b44b00004806f07644a44a00002206f072449449000,
0x4a200001103903e4a14a100000806b06e4a04a000000803903c49f49f00000801701a49e49e00001004304949d49d00001003803e49c49c00000b03803d49b49b00000405c05f49a49a00000402e03149949900000401001349849800000849749700000449649600004c07307649504c00003206e07449449400003105205949349300002806d07349249200002006d07249149100004406b07649049000001e06b07248f48f00001e03904048e48e00001705005648d05600001704404a48c48c00001105005548b48b00001104404948a48a00001103903e48948900000806b06e48848800000803903c48748700000801701a48648600001604304a48548500001602e03548448400001004304948348300001003803e48248200000b04304848148100000b03803d48048000000b02e03347f47f00000405c05f47e47e00000402e03147d47d00000401001347c47c00005507f08647b07f00002b07f08247a47a00002206f07247906f00003c07d08447847800003207d083477477000,
0x2907d0824cc08200002906e0734cb4cb0000290600654ca4ca00003106d0744c94c900002806d0734c84c800002006d0724c74c70000200520574c60570000130520554c54c500001302802b4c402b00004406b0764c34c300001e06b0724c24c200001704404a4c14c10000110500554c04c00000110440494bf4bf00001103903e4be4be00000806b06e4bd4bd00000803903c4bc4bc00000801701a4bb4bb00001604304a4ba4ba00001602e0354b94b900000b0430484b84b800000b03803d4b74b700000b02e0334b64b600000405c05f4b54b500000402e0314b44b40000040100134b34b300003c07d0844b24b200003c0600674b106700003207d0834b04b000003206e0744af4af00002906e0734ae4ae00003106d0744ad4ad00002806d0734ac4ac00002006d0724ab4ab0000200520574aa4aa0000130520554a94a900001302802b4a84a800004406b0764a74a700001e06b0724a64a600001e0500574a54a500001704404a4a44a40000110500554a34a30000110440494a2,
0x10c4b308e2290000e10e224d22a0004cf10c10c0000df0e52340df00022922a22b0e522b0000c009509500010c0870aa27d27b4d80ac10c00010710510a2b010a0001060aa2a627b10f0ac4d70af2871020172942962b00f110c00010610b10c02a1060000c011811b35c0bf0000be0bf0c008f0b70b80b92ed0c00000960c136736818703200048248347c1ee4840004404460c644000047d47f4841eb47f00028f2890ff4e100025a0e20ea23d08400022b2332364b523300022324d2520d707d00003c07d0844e103c00003206e0744e006e00002906e0734df4df00002806d0734de06d00004406b0764dd07600001e06b0724dc01e0000110500554db4db0000110440494da4da00001103903e4d903e00000806b06e4d84d800000803903c4d74d700000801701a4d601700001602e0354d50160000100430494d44d400001003803e4d34d300000b03803d4d203d00000405c05f4d105f00000402e0314d04d00000040100134cf4cf00003c07d0844ce4ce00003207d0834cd4cd000,
0x4511061081092b64510003ce0f408e25c2334510002a72a22a62194c93ce00010a07307300007325c0ae2a24d70730000950c010b2b40662a64b308e4d72160730872210762831003ce4510be0290c50c60c808f3401c41c30c30c43c33c11981863a33e215c15d36b07300009511911a4514531b34510000be4400c50c608f4441c31c11fc0290290000c01161173ce3d014a3ce0000950c034f3403a10c10c237218918e09e3e015c0290000c010f0f52930760f021c2b00f14540be0c50c608f1c10734404441fc1fb1cf4491eb4e034f3a10c10c237137218e0730000c30c434f34f0000950c00c84841e21dc4431cf4e03453401950c41983c80730000c01161173d03d11a314314a37b4e00000950c03453423401980740004674664651f908f00009511911a4544844530c70c81fe47645400009542a4284291f70be0004b408e2194d701622110f11200f10b00010722910a0ab4d04b408e10500010610a08510a0001070ab1061080191070004b505f08e1070002b406610a0ab,
0x4b50ac08e4d71500000950ae4b508e0ee4d74e02ae2b02162ac0f10764540be0c50c608f1c51c11500c848442f1dc4424411ff15000025c0ae4d70ae0000292b42b40002b425c0ae4d72b40000951062b40664b308e0ee0f04d70764542b02160be0f10c50c608f1c51c11500c84841e21dc4422b40000950c04404441cf1fc0731161173d03d114315019009907b1411500000c034f3a13a80c10c21903720730004b408e0ee0541120850870761060002290ab4d04b408e02900024d24f0ea20b24e10b10b0000292880ff10028c29310210b10b00010610a0730ab22910b10b0001093ce1111061060001060ab4b50ac08e4d71060001064e008e25c2331060000160f00364e00000c02b62b501c10f0da00e21c08e10b4d70362160764540f10be0c50c608f1c11064404441cb1cf1fc4491eb4e034f3a10c10c237137218e1060000950c84841dc1064e02031cf4431060000950c03400c30c43c33c11981971863a33c737118d1060001061081092b610900010328c102105073451029,
0x42d1c41080004674744761e40ec00010927a20b1050ab0ea2880ac10a1000af4d02992110ec0ef0360ef0004e01024414410000951091500ea25236b28828a20e1031052114512a72a22a64c910a0160f306e03f2a30f20850764410c845711911a48347c1ef1ee0c64784410000950be42e42f1ee4570004580be4410c644100009511911a4524574581e44580001094511080ae10a4510000ff10021136b0001030f42110f50850870761080001090952981031052930ae10010a28a20e0f44d70f52a30854b32b40c70c844111911a4744764531fc4510001092532563ce1502981031052934510ae10010a28a20e4d70f52a30854b32b40c70c84411194674741e44761500000be0c508f1c41c344a44100009548411a0be42f0c50c61c408f2b400028728c0ff4e00001091024e010015015000010928828a1054510ae10a4e010d0542b40660851124e00000f00f12b02b400010908e25e4b310a0004d74e02ac2b50f14e000010a1091090003ce1501500002b41111501500001500ab,
0x44044244a42a47c1ff4311db34333f34419044a0000c01161173cd3cf0c31983ef3ec19f3ec0001c31c444a44a0000950c71f742a4334421ec44200010909510b27a10542c10244108e0ef2a72a62190160ea03f24d25236b0e928b28a20e1030f22110f30850764580be4570c50c60c84671c31c442d4580001194584580001090ab0ac44108e4cf4d82a510b00028228010010500010910210527a45842c28a44136b08e0840ea0ef3ce4580001091050ab28b0ac4410af08e0b04cf10500010909527a42c44108e11a0ef2a62a70164d803f2a34584500c84580001094b44b32a44410001094d34d72a30ef0001092a20ae42c00027c27d27b20910810800010b0e90ef4e044110208423d25236b28828a20e10310521142c1191081080001091082a20ae10800010909510a1084b40160f321a2b64d82a311a4521c80f24580850c848347c1ee1ff4641080002b003f10d1c80000950be4570c50c608f1c842c42d1ee42c0001090952a42a64b31080f40f50852b40c70c80ec1191c80be,
0xc447a3791fa20446344a0000c009544a44242a4291f71e51ff45f4691fc1e928310028a17c33f47a0c12043ec15d3793750c417c00038310b3ec0000950c01163833530c30c41423ee1a119f37e17c0000c50c608f4420000950c03563da0c30c43ee3e21870c11863df28b3d81943541f91ec1f83833830001090950c02b408e11b4b423341c2a42a60660c50c61c14840c84401f71f63ec11644244a3da0c30c43ee3730c118617c44a0000950c010b14344a09919919a17c44a0000ea44224d4420000c013f14117c3ee0c33f405e1853f028a1c33f207e1c517c00001f05e1fc48748e17205e0000c018701f05e1971fc3f448e17c17c0000950c03dc18b1a10993dd1872983de44a0000c10c218e3e010b0000950c034f33d34511817d3da3a23dc18e3ec0001090ef2a72a63ce4c90160ea21703f24d25236b0e928b28a20e1030f22110f30850763ec2b42b40000950c044a2b442a42910b1ff3434311f92b40000951c31c442d2b40000950c042a42933f1ff19034410b0000950c0,
0x19037136e0c60c71fe45942942c1053832a42a625f03e13f0000954b447d11a38300010908e25f4b43ec0000954611051050004664680c73770001090c00953423ec18e1903a924d0ea3ce0ef08e11833d11b45f1fe3753770c41f937933d0001090950c03ec3ce0ea34324d2521fe1fc3a943118d1ec1f93a543e2343ec0001090c00ef08e1183983ff2a400a4b33fa2390c43c33ec0000c009509909709900027a10542c10217c17c0000c009517c1194424691163833ec13f3660c30c43e23ee1861a13ed28a1002833dd3f119417c0000950c00c70c81aa4674760961a91e41e513f1413683801871993dc13f00042a3ec4694690000950c03a33a21981873660960c708f42a0000950c00c10c209608f0c745f44a4611f91f83c90c442a3761f246936d15d4690000c01091a41a63ac3ce0ef08e1184b43fa2a442a0003c342a1f146c37819719c19d3c12343c915e2113890ea1b52530e93c900010028a15c47a3c91be3c900046937915d42a0000951fe1fc46929828315d10037528a,
0x1012820000950c00c13671871831863a337e1161a13df2020000660361110360002392464af0c929a28a0d11b50001090ef4d727d1080cc24f4af2392164411be0000951ee42921b21b0001b50c70c82020cc24d24f3c90ea1051bc24e4774af23946949d0d028a0c91be4410ee21b4d721b0001090950c011b2332161be09603238f1ca1be00048848608021c10f1be0000950c00c10bf36735c18711738f38f0002832981000d128a46900029a27d0d128a1000c928324649d4770001092334410662390d94af0372614c72330001090951081194d347610508e29a26120c1f83c91f32331030e945c06628a4732024772110ea4c71bc2530370d920200009547c11a23344106623b2394691051f842a4d33c90e90cc17c29a1031b51bc2534ba0d90371c81b50000ea25236b21128a47a2021b50c119c1b50000950c03673663681981b50000c00c238918e19010b3aa11619c0000c03e111811639938900024d1b30ea3c900027d2094af42a00011911b4af0ef27d4690000c009510918e,
0x2c90000c00952c52c50001092a72a70001092a62a60001092a52a50001092a42a40001092a32a30001092a22a200010900a00a00010902f02f00010929f29f00010906a06a00010929d29d00010929c29c00010926126100010926026000010925f25f00010925e25e00010925d25d00010925c25c00010925b25b00010921a21a0001092192190001092182180001092172170001092162160001092152150001091d41d400010917017000010916f16f00010916e16e00010916d16d00010916c16c00010916b16b00010912b12b00010912a12a0002890dd0e91bc1d91102bc04e0f138f0000954304311f72574321bc00010920d0e724d0dd0e62190dd0000950c00c133f3681171873f529500011911a2812953c93c90001090ab2a20ae0ae0000953ec4b438311a28044f01c2820173c900009545f4604591fe42c3832950002952921032920000c81f64912800000c50c64552810004d44db04e4db00010228b29829a0f636b2060840a910845817c45800017c23917c000281282280,
0xc038e38e0000c038d38d0000c038c38c0000c038b38b0000c038a38a0000c00953703700000c009536f36f0000c009536e36e0000c009536d36d0000c009536c36c0000c009536a36a0000c00953693690000c00953683680000c00953673670000c00953663660000c00953603600000c009535f35f0000c009535e35e0000c009535d35d0000c009535c35c0000c00953573570000c00953563560000c00953553550000c00953543540000c00953533530000c00953523520000c00953513510000950c03503500000c00953453450000c00953443440000c00953433430000c00953423420000c00953413410000c00953403400000c009533f33f0000953033030000953023020000952ff2ff0000952fe2fe0000952fd2fd0000952fa2fa0000952f92f90000952f82f80000952f72f70000c02ea2ea0000c02e92e90000c02e82e80000c02e22e20000c02e12e10000c02de2de0000c02dd2dd0000c02da2da0000c00952cd2cd0000c00952cc2cc0000c00952cb2cb0000c00952c9,
0x9543043000009542f42f00009542e42e00009542d42d00009542b42b00009542942900009542842800009542142100009542042000009541f41f00009541e41e00009541d41d00009541c41c00009541441400009541341300009541241200009541141100009541041000009540f40f0000c03fd3fd0000c03fc3fc0000c03fb3fb0000c03fa3fa0000c03f93f90000c03f83f80000c03f73f70000c03f63f60000c03f53f50000c03f43f40000c03df3df0000c03de3de0000c03dd3dd0000c03dc3dc0000c03db3db0000c03da3da0000c03d93d90000c03d83d80000c03d73d70000c03d63d60000c03d53d50000c03d43d40000c03d13d10000c03d03d00000c03cf3cf0000c03cd3cd0000c03cc3cc0000c03ac3ac0000c03ab3ab0000c03aa3aa0000c03a93a90000c03a83a80000c03a73a70000c03a63a60000c03a53a50000c03a43a40000c03a33a30000c03a23a20000c03a13a10000c039a39a0000c03993990000c03983980000c03973970000c03963960000c0395395000,
0x290002ae1d910e1bc2210e70eb24824a2430e420c4464441fc0290000e91bc1bc0001090291090001093ce3ce00010910c10c0000950bf0950000c009503203200009548448400009547f47f0001090b30b30001090b20b20001090b10b10001090b00b00001090af0af0001090ad0ad0001090ac0ac0001090ab0ab0001090aa0aa0000c009509e09e0000c009509d09d0000c009509c09c0000c009509b09b0000c009509a09a0000c00950980980000c00950970970000c00950960960000c00940940000c00930930000c00920920000c00910910000c009009000009548548500009548348300009548248200009548148100009548048000009547e47e00009547d47d00009547c47c00009546446400009546346300009546246200009546146100009546046000009545f45f00009545e45e00009545d45d00009545c45c00009545b45b00009545a45a00009545945900009545345300009545245200009545045000009544f44f000095433433000095432432000095431431000,
0x1ee1fe4294290000eb0e50e50002362263ac3444571a223b33d33d0000e720e2431013c615e0e500010b3e136f0002a52a32a44b44d83c928903f2ae10e29521721920c38f4280c50c61ec1ee42f36f0a42580ea2522440e70eb4362490291fc4472040741161170e53cc3d20c14280002572580eb2580000df0e70eb24923524342b0291fc4472040741161170e53d20c101718718636f4070c419a3da36f0000c20c301736d3da1a10e500044c4432040290004404441fc42b0002362520ea0df0000a222a0a20000df23622a22a00021721942e38f0000c70c82950291d938f1f71f443042b2212480eb0e524320c4402950002200e943225724a0e00e72362280a405f38f3700bf0c20c038f0000c00960c000037337137219a0c00000171671983d40bf00037036f18e17a3f63700000c101718737036f3f617a38f0003a23f51170170002212200e70eb43324a2200001100172bc04e2900f11012892890000291ee1fe4290290004944881f70c509629529500002901729038f101,
0x14b0002770c10c242411810b3e23a70c410b0003993fe18e42400010338903f0d92502484c101c42411811639539a0c11901653b33b30000d60c10c209627311b1194204241cc4240003d53d43d61980d600003f2bc11003f0000d610d01c4ba20d38911636f3d53d43d61983890000c10c236f36f0002770c10c236f38911819039d3890002512550ea2510003580c60c74592730003953a11181793d62770004d005f2292290000260a90aa3440a220a3440002730262770fc0260000a90aa27e27c2920ae3ec0ef0a23443440004282a72a64cf4d44db4b42820a404e21911211008504b2360ea34411911a4500c70c83502350c109648f4651f53440000173a31871980963a148f1b02350001161173503500003440172351161173cd3f619834400033f3a30c51871981a20993e415a2350002352360e72360000c10c209636f11634434400033d18e1903440e70eb24920e24310115e3c23c419f3440002212263aa3440003430e52212362263ac42934443133d1a21ec1db34228033d,
0x10700010410228e14b0000a40ab0ac10923b23942a22908e4b44bd2a64bc20b14b0a710b2472461070e94bb08720e10f10226210b00028b10420f4b526b26410f10b0001000ff0af10d10f26814b0004d04cf2a422900010944108e4d005f2a42a60364cf4d711128828f0371000f129910900023c23a2320a40ab0ac25110a10a00022910a4d02a42a62184be10a00008e10a4b32a40b00b128b10e10426b4b520f2140e810a0000b00af0b00003e23ee3ed18629400028f29410228f00022908e10a4b32a52a414b22900010b14b26011101c27314b0002731181163950c10c24242730000d60c10c209627311b11941c4250c61ec48627300014b1160d60c10c20963e127318e11b11941c0c64883710c81ec42e14b0003b43950d611814b0000c10c23b30c44001183e13e219020c3b43b40003a73b11903b300001510e0b00854c320c4b814b2603b310b11811639539a0c10c21904003a70c410b0000d60c10c23e13e21900c43e410b00010d01c4ba20d10b1160d60c10c23e03e214b,
0x1b61ec1f81f91b919c1b90001b92021b90001054631e01b60001b91b647a1b900011811639939a39519039500036f3534cb0c41483822020000c71aa1a84731e020219c4cb3671163580c33f43da16e1a119f37e19c00042043142d1d743100011b11942041f42947500021b1fe21b0001a91a84751a800045e45c1fe45e0001e01f445c4250003953a33a217d4cb00011811639939739518e3970000ac10923b23942a22908e4b44b52a42a60364b74cb1090004cb0af4cb0002640b342527f20b28f0ea24b0e92730e70dc23420e0874244cb2770ec0c84594840c546a2034731de41c11811639939739518e4cb00010d10f0372b60874cb2340e74b727324e4b700026410314b28a1070e70b327324b0e624e4244252612770ec0c845f4594841f90c51e24731fc41c1181163950c10c213f3ff4250000c60c745927700035335735519841c00041c4851ec4850004cb4c703742500011b11941c4840c50c60c848742b4240000e94ba2732730002620b30b30002560df27300024620e0e9,
0x1981be0003a13a319834e0000ef4d71be27d2092a32160e70eb23420e1000ee28300f10603634e07621a1060000161061121112b61060000364540f00760be21c0c50c64421c54474451fc44825617d0f434e36f4c71173a13a33a219834e0001160730c834042f0c31621ff34e34e00017d1160730c84841e21dc43217d00036f4c71173a33a217d17d0003d13d03f41a10c30c43ee4c70004b44414b52a42a603623b23942a0ef17c17c0001b919c2022560eb17c2522614c84c703717c0000ea0df24b0e70eb0dc39920e21239710026b20211b11941f42948520200020245f46445d1f420200045e2021054621fe2020001f31ec1f81f946020243e1b82020002342530e70df19c0001b90d925347519c1b90000371c84ba24624b0e74c717c2611b900025324e0e92530000ea39524b0d739936b17c45828a1072611034b82112b04c819c21b1b94314840c70c81a849019c00045f3770c719c19c0000e70dc2340872b64c81c83990004581034642111e647819c00021b4311b91b9000,
0x1a11ec1ed3870820000e70eb0822462562b00d70d700017d36b24b2560820d72b03440000ea0dc36b0dc00034410a10a00010a0fd0a90aa10a0000fd27428f0f60f70ff2930fd0000fc0fd2780fd00010a0a02060a310a0000a90a210a10a00010a17c10a00010b23617c17c00017c0ab0ae27a17c00010928227a10217c17c00017c08e1bc17c0001062a72a603f2190160ea10817d0e50173cd28b28a20e1030f20e724d2110f32b60851bc1161174561bc00034e1bc2171bc0004563df3de19f19a4074560001981a21873da40519f1a73f24560001000ed36b2832ae0e74d421d21c1122b60851bc1161173cd3f61983cd0003a31981a218709638309918b4563434291ec36d1bc1bc00011911a4560c823545600033f36611a3832803830000c236f11645410036b15e0e70e52342433c23c419f0e500015c20e0e73a50df1903a64540000eb0e924d17d00027d2091084d80e70eb2a321623420e1000ed28300f0761120851be0c236f11615e0e53c23c419f10800001734e1173f63f4,
0x4250c43e81971481963be4250003e53530c84883734251a63574250003d90e73994ce23439726b4240d62770c10c20964cb3e43531900c837242b46c1b04cb0000c43e93e81901911483c64cb0000df2734753952773d94cb3d40c41483ea3d90000c10c20963d91903db3e90c43d90003ff37245e0d73711753d73d916e19d09735a09d45a4591f63d90001ec1f34590d70001763ff3c53a517717700018e1903aa1760000a328514b28410017628e0a30001030ff2640a30001760820c10a30f725319c3951760000d64cb1160820000c10c20f71181163ff0a318e2b03fe0a30003e63e33df3d81950f700029b26b0dc2534242773440d71762560e90570820370c10c20960f70a31183e63e33d83560c418d35b3591f91760003a03ff19f1a03c34030c40a30000d92b04ba0820c10c20960f717611839a3ff1901760003e63e33ff3d80c41763c117600018e1903e63e60001160f718e1903e60f70003e33560c414735b3591f90f70004cb1163513d43d50c50c31421470993dd354141,
0x2060001901913c619100020605f11129b01c0f507d4b54ce0c10c23991173d13d01903d10003bf3991981a23e43990003c43be3c319b3990001160a30c23bf16716a3c34b50003ac3bf18e3bf00001510e10d01c07d0e72342061160a30c14b520600001734e0a30000c21823ff3fe18e4b50004b518e3bf1823a93c219f1820003a73c51794b50004ce0c12062060000173cc34e1174ce0000c22063e33ff1791173ac20600018e1903fe3db1171793bf2060004b70a00fd22a2064b70000a90aa27927b0a20ab22920808e25d0a62322364b44414b52a42a603623b4b70540a327f20b0ea24b4ce4b70003951022862841004cb2110e73994ce23439726b4240d62770c10c20963e637245e0d74624611fe4ce00039526428426208214b4ba3970c10c219c0964241b03530c41483e83c31973950000c846c1f51f61b04301b000010028e4cb2962990820c10c20964250df2734753952b00d92341771483530c846c1f51f61b04303950000c41483e81480000e73994ce234397087424277,
0x18e1901893710973be0c81f348837311a1d90c40be42b4403fe3e409e45d1f711746434516009e00045f4591ec3be0000ea17d3d003f03d2ae01c10e0dd0a33be24d24c01e20c2063973a719f1993c33c41a734211911a2774883710c81f945f0a30003453403421f734200006d01e29101e0001161173e64003da0c40a30003bf0a32343be3a718e3e61763a90df16719f05f3c21821a74003be0000c41984003be1783be0003d10f106d04e08520c29005f10129a0dd4b53d31173bf0a33992340df2061763a70dd0000e70df1763a73a51950a30004003d30c41a43e33d30002914e13d100011004e0f10f02914e103d00003d3d142410f0f511201502a22521d05f0e73d029b2114e106d3d00004ce0a31164ce0000c10c24cb1161173e63d03d00001763ff3a73a51744cb00004b0851114240002bf21d11110e04b20d00024d0e73951102bf21d11110e04b3d100007620c3d124d0e73951100f021d20d03d03d00021c01c10d3950003c13c03c21a73970000c43c33c119819f3ac,
0x964134490bf3a311736135c0c64130003a92a744947c4820c61ec36137148611811718e17b38d3732224490000c70c83613731180c43e33db19044900011b11a27740f18d0c84401f641341246b0c02532911f30d02560e917d2464494130001ee42b41319c41300045f4601ee18d0003a90c60c747c3a90004883610c811811747c2220ea38d24b18e1903bf3a93e41983a90002192534874841ec20137148b18e18d2bf3da1110c41963e72910d02562220e93c72462220002a42174b410a00010a2082080004b70260a90aa27e27c2790a22920ab20a2083ec0a64cf2362a52a32a44b42174ce0c10c20963452080000a323d21925309e1190be0c616d0c848837342b4444401d40c43720c01ce1f71901891a41ed1d93e41101163451a707b1df0f106d2bf16a05f34500018f37219016d1161173db4000c416d0003400c43c33c119f16d0000dd1e71ec37118e18f18d3ff1173400c416d3c309d19807e34520418f00027709e09e00009e3720dd0c84594601ee09e00048842b11a0dd,
0xec0c84384371ee40f0000c10c20963ff18e0bf11b11a40f0c60ec3710c81ec4372220004a04a74ac2432962932504a54a50000e80e62504ac0d025a29949a4130001001042872964a44a70d024824f0e84a40004e01022224131e82981030d42931000d528a25a4ac2500e61dd46b0c10c20963610c60c747c1e800022821e10e1dd0004a44a721a24f0e80d52480d028a0ff0af10e2680bf3f43f50c41974061e80000c10c20964000c436135d0c70bf00011b11a44240f4130003f63f43f519846b00011811736f38a2220000a62220a946b0a60000a00fd22a2322794992220000aa27927b0a249949823a46b0000260a90aa27e27c2790a22920ab49823b23923a0a623649a10a4cf25f25d4b440a0a600040a0c20c33f43d411840a0004130c10170bf1831863a31173f63f40c41972223c740a40646b1102bf34511b11a27740f18d0c83854401dd1e81f701f40a00035c4840c50c60c84883450000770871123c700040a4062b546b0002a703f40a2220001ee20148a48b2bf3a9000,
0x1f11be00034e3a23a20000c81bf48b1bf0003a13a70c236f15e3c23c419f3c20004043723720000be0c64421c544721f0000c41614064040c14040003f435d0c10c70c809608f48f1c93720004962220560560000560c10c209621f35d0c70c808f1c948f2ac3fb4901904013722a61ee1fe47d0560000c41613644040c82ac21f47c40548c0c619037221f0003f435c0c30c40c50c64421c11c54471614062ac21f0561b41eb1b23733881841851403ba05600035e1943f11621593f626a1100562a61d148401f1c90560003ee3d83f11a13f10001ec1ee48c48c0001971611963dc1610004484474451fc4470004d825e4962220bf35c0c50c64421c54880c81be44c4484471fc1be0001b41bf48648b21c21f26a10d1be2a61be00011b11a4420be22200011811738c36f34e4960004990ab0ac23c23a23225149827d3b33b30003b34964d02183b300025e4b32181e826028f4a44134a521a40f22211811738a0c10c23e23b30c43b300022246b3454242bf11222200011b11a40f0c50c6,
0x1be23d2533ce1b54694411412164d74964770c92222433950eb38749b37949d26725e2160000c509635c0c13950000c60c747c26700022227d29a41422200049b0c509635c0c149b0003790c60c735c47c0c12a549b49b0004874861ec1b30be37900022121c10f38700028b28a0d147700011b11a4114144101f74140004af27d29a4770ef1030d125649626128a0eb1000c93630c13a21413953f40c30c42673f503637935c3450c50c62261ef38721c22110f14100048c38714a14f3fd38700011a3790be0c53790001971864064072672670002a40171873f601510d10e26839500009637949b35c3a20990c61433631ee1ec2263ff4860c33953f43630002a32264844900c82260000c249b49b00011b11a4103770c70c842b3790004013ff0bf18e3953fe49b0002a32264840c70c83730c44013fb1904010000472260361122260000d40ea28b29a29817d24b24d24c10049b0ff24349c4414af21a1be2a30560760472ac21f11a3721173c20c30c41613a20c11910961bf379373378,
0x23649d0a42392460a70cb0a400021623d2533ce0ef25f4b449049d2560eb4690be47f14a35f3a201711735c1ee3fd0991873f63c70542bf22610d34548c01c48c00014315a18a3da3fd0000c10c236f11840135f0004013ff36118e2673fe2ae01c10d40100014a0c10c236f11840135f48718e2673fe2ae01c10d14a0003a201711735c35f0c614a1a148744100f3fd10e22114a0000963950c11173a247f00011b11a0be0c50c63774651ec0be0002392172460e746949011b11a44945f4604294900000c70c844042b4443771e44490002674490ac4414840c800f10d10e22147f2221f74900c10c236f09637311815c0c43fb3f81904900000174963a33c74901fe3774801c33680951981871a23e44900001010ff2682220001121102214690000474241124410004490174963c73a34874880c847c3a94490000963951871173a33a30000c144909644900001746b1181173a31981871a23e44960000c10c24494490000ea49c24b2160003b32820a427a1022322360ae0cc2163b3000,
0x4874884861f90a600026626210f49a0002420e70eb0d323e2490cc41939549a41900049a0c30c44000c135c0c64871ec48626610f2ae0af0b349a00049a0c10c21523ae3ad18e49a00035c3f40c62a40b04870b11ec10e48626649a0000c10c21453614000c715236d3761f21520000c30c429429400011811738b0c30c429420800011b11a4112774194151e44190002082322320000a62320a949a2320000260a00fd22a2320a54992320000aa0a249a49a0003b327e27c2920ae49a49a00049a23c23a2324a149a0000df2823d149823b23910a49a49a00049a2582362470cb0a749a00049a40a49f4a025329b0d01012560a70e924649a0000a40e90cd24525825606749e0ea49c19c0df23b10a4b229b4ae2910ff28b40a4db25f15c0df00015c4b415c0000ef4db4db00048c4960c10c236f15715e15c09609742926708f01747d47c47e1f715c00009d1c507e0170000c820148a48b04734500011b11a4124294601b042900026426b10e48c0000ac4cf25f4b440a40a00048c258,
0x3ff15218e11b11a3fe27743526649a43410f45e1d71d700011811739138c3bf19838c0003ff40018e0c43ad15215200049d2962851041020d22992590cf0d141424c2490c949a4190a60c62774700c10c21621173ff3fe18e0cf0003ae1761620000950d64700000963950c11180d641900025149d2962851044a32992590cf0d125049700049f27f27a27e28f4a00ab0ac23b4972604bc21a46f46f00046f41946f00041925149d29610414b4a32992590cf0d125041900047025e2511ca11b11a46f4151620c545a46f0000c60c745a42e42f1fe46f0004974d821a49700026025e4bc21a1ca11b11a4111620c60c742e1fe1fc42f4702422581f90e70eb23e24943244c2044700000ec4150c80c50961e41e50c146f3683513661621620002671ca1ca0002080c509639547c0c11183d53511873d63681ca1ca0004874880c820148448b42410f0af2872631022080002292604bc21a20841949d29610410214b0d22992590cf0d14142493950e70c949a0a62672a40b110e10d42407d419,
0x1122ae05446b4110000d241124a2490d10d20000e70c924d49a41141935c0c64874861ec41100011b11a4112773c00c54174354341f941100045945b1f73c00002422510e70eb0d325823e2490ea0cc28e14c11815111b11a4112774473c04590c81f646e0d30000c51ed4343c00003c035c2a50c61511510003d415214c0001520c415200035c3953f44870c30c42061e71ee1ec3611524864340801ab10f2b021d11203648a3600c815114c36538618a18640b3851631fd37b1510001f61fc3883651843650003e83c035c3950c60a64874882662010c810f2ae21d48b3c000023b21a4970cf2422580e70eb0d323e2490cc0d128e2991d73e83c041035c3950c60a64874882661f910f4342ae21d1bf1d700011b11a4112774101f74334431fc4100003d53ea1971520001181173d53d41981860c33c03c00000961521183d53d41970c43e83e80001520c33d415809936635c0950c811a41146e1f61520003ff40018c0c419a0990973f43fe36635c09a1d911a4341520000c10c209638c,
0x26b10e11221d2160001181173d40c32063990000c10c20963991b01b000022925d14640949c0ce0ce0004114a123a38b29028e4e10ce0ce00027f28f2604110c10c20962b049a41100049a38b49a00023b49c27f28f2601d749c0004bc2a72604bd4a123b4090000ce14c1184094114a11030ff2172994a70d32a646b48c0ce00026041141100023b49c2601d740900021724b40c11b11a2774174354341f91b00000c10c209649a2604a11030ce23b21729924b4a724225839940c11b11a2771b04343be0ce00011811739939900049a23b1d749c49a0001001042841460001020cc28423e0c938b00028e4a649a1181173af3ae0c419a38b3ad24b49a0003ff18e3fe26649a10f0c92ae23e40c11b11a2774174354341f949a00036126740c00023a25121849d2962851041024a34a62992500d124a0e824d1621171463ff18e3fe26610f11240c2b005414e19f4092b00000d34a72962851041024a614c2991180d223a2182504a33f50d14111102273f61981871a214e3b141100026610f,
0x4ca36b4bf1452422580e70eb4cd23e2494b90da2b626b0d61183f53f422a36b0000c10c238e1183e30c43e91903ae14514500004e4c01121102590852660ea0da1022492840e736b36b0003e33e41903e300040039b0c41163e33e419038e00038e0e70eb4cd23e24a2494b90da26626b1022844ca0c10c20f711811639b4ca0000d61183f54ca4ca00024f0844b936b2ae28410e10226638e0000e70eb4cd23e24a2494b94ca01c26b0d611622a3a719f4073ca19a1a73ab4ca0000c419740622a00023122a2310000a90aa0a223123823746f46f00046f27927b0ab38e46f0000ce27e2924a123b23a38e38e00038e4cf2a52a32174bd38e00025f25d4092172161010d52402420e94a70cd2613d10d02490e641238e46b3f53f42271970c40d440626422310e38e00011811738d3d438e0c30c41a13c338e0000c10c20961621170bf11b11a2774124364341f941200022822711222700021629b2901030d42912582470d00cd0e624c2160004a72422580e70eb0d40ea2162491b039946b,
0x2803e90000152644ca1183d43d63e91980c535136711b28047c26400026b0150544bf11208526b0004b610e2490850d926b00026840646c0ea3e726b48c0db0ff2110db0002142590eb46c0000ea0da17d24924c0e74b64b92112ae0ff26241d27746c0c10c209616238e1163e33e63e73561961db3543e700046b1183d43510c30c40c518d3ea0c819746c3861f646c00011b11942141e41d1f741d0003513543561ec3e40002422580e70eb4cd24926b0da4060001033e40840e70eb4cd0f723e24a2492681450da0ce3f522a3d41161643a740619f19a3ca3ab1a72680000c50963951873663681da4120001183d43d61790ce0000842110840000e70eb24a2490da0d90850f70003e44bf04e4c01122590850ea0da2112490e73e40002421454cd2684ca1183d43d61983e90c535136711b28047c3e400038e11b27735118d0c846d1ac1ee4353e90002674884220c811947c18d38e0003f53f422a4ca00022914608e25d4bc2a72a626003f4bd23b20c36b36b00036b28529910336b000,
0x2ae01c01e20c4bd21734340d0db3aa3400c70c84464361f70c50961e40c14443682491871853a43aa00024023e0e72400001161173cc0c10c23e34000c440d0003aa3400c70c84464361f70c50961e40c14443d43682491671603a41670000c30c43af3c30c11861a122a3c11782493aa0e72423aa0000db3a73410c417819419640d0db0001161173da3cc0c30c40c14000db00045918d1db00011911a27744f0c518d4880c83430003413431f91f81db1ec4923410000c10c21621161173e34000c417900008e25d4bd23b20c0db1012642591790ea0da24924c0e74b64b92422622ae4bf41d3a00c10c209616238e1163e33e60c435635b1e10c84603a000046b1183510c518d0c846d1ee35617a17e3dd3a00000eb0e924f26400026b2421450e74cd23e2490854b92b62643e91791181163f522a3a71a119f3f93a015f1790003d41792773510c518d0c848846d1d91ac43417900011b11941e1794220c71c642e4811fe1790000c53951e51793681790004ca1183e90c535111b47c47d,
0x19717a3dc3dd1a117a00018e17a22a17a0003d81441943d53e419711b1193820c842e42f2011ee1fe4931970004940c61c73823820004224274941e44940003a80c31763c63ae1880c13f61181781803dd3c600017622a11817817e3dd1760003a73a81761a117e3f53a80003f522a22a0000ea2500da0d904e08511219500036b27e2922400e919536b0003aa01e4cf2a519519500008e25d4bc01e0002a32a44bc08e21734340d3a011001e1951950003a43a719524a24920d20607620c1950000e70e63a52231950f53ac21121410319500022420c2590762bf42422520d05f0f510e1790e70840ff1603a41981a13f63a61743a40003f53a41743a40003a83d41a13423a416016000034110e4240f03d10f122422324a2063400c70c84464364441e42240000c32062060000e70e622322300001521d05f0e70e62422231790f52143410c30c43c31981a13f63a61743410003403a80c70c81a14363423a409618534100010d11101501e0002ae01c10d3a00002a72a603f3a04cf03d2a3,
0x17828042e1fc49244c1f920443241e0004b611b11941e2674224271e44270002774670c50960c14ca3511184b60003774670c820146a4670002650e824f25a4bb1954b60af0b10b30b300023e4bb26526500026526425924926b0da26500020a19542f2770b20c54423774671ee1ec0c82014341db46a4201c029810010328a2654731fc41c1181163b422a3f536d3a71a126500028e10329942000045945a3c00c81f620f0ec46e0b00af28d0b20b200011b11917847d26a4220c742e42f1fe42f0000961e53950c13681183d518726a0000c50c642217800036b20a23a25122914608e25d01e2a72a626003f4bd19525925a0e823e4bb17836b0000d904e4bf2ae01c10e26610228628439a0c30d83d822a0d63d517826a3dd1a13e411b1194203e60c50c642217800047e47d1ff3e60000c11623e61443d83d800011811622a39b0c10d80003e311811639a3a71901a13f539a0003e33d43e30004c011201c2660d81022502862840d90ff0853c611617a3d43e30d90003e30c13e30000c4,
0x20500009f12012000009f11f11f00009f11e11e00009f11d11d00022b2771db0c84364444461e42320002a30ac27b25d4cf0ac00022b4bc4bd2a74bc00009f22b22b00009f0a823209f0002322310a00a90aa46f0a22072382370ab42f23200020c27c27d27b2090ac10c08e25e4bc2a72a626003f4bd4e01020af42f2422512581670eb0e82400ff24941e44225911811640439642f00036f35125900042f4bf44204e4c02591952403b411636f35142f0003b43a83510c30d83b40002422510eb0e820e1670000af36b2b604b4bb4bf2402510af00010e11226336b0000af22210e0af0004d02a42a603610c4d705f11128f2880371000f129910c00036b0ac20c20c00023b4cf2292a52a40b00b127e20a2924d810e0ef2400e920c2892b603f4bd21734340d0db16705f1030852910f120c00008e4bc2a72a626003f4bd23b20c3e923b0000b32422512580eb0e84cd2404b92492b60da41e27746721220e1450b03e93e90004274670c50960c135111811639822a41246700011b11941e,
0x22b01e01e00022b09f0a10a100022b4c34c300022b4c24c200022b4c04c000022b4bf4bf00022b4be4be00022b4bd4bd00022b4bb4bb00022b4a74a700022b4a64a600022b4a34a300022b4a24a200022b4a14a100022b4a04a000022b49f49f00022b49e49e00022b43a43a00022b43943900022b43843800022b43743700022b43643600022b43543500022b43443400022b42342300022b42242200022b41741700022b41641600022b41541500022b3b23b200022b3b13b100022b3b03b000022b3af3af00022b3ae3ae00022b3ad3ad00022b39c39c00022b39b39b00022b39139100022b39039000022b34834800022b34734700022b34634600022b33e33e00022b31631600022b31531500022b31431400022b31331300022b31131100022b31031000022b30f30f00022b30d30d00022b30c30c00022b2f62f600022b2f52f500022b2d72d700022b2d62d600022b2d52d500022b2c32c300009f23023000009f22f22f00009f22e22e00009f22d22d00009f22c22c00009f205,
0x38000022c22d0c50c643614e00011611736f3cf3f414d0c440714d0004d72a703f06e27d29a0e00de0e411611736f3cf14e14d3de3df40719a0e000022c22d0e40c30c43af0c134f34b0c60e40000c80de43c0de00043c4390c543c0001d220145f0de00011911a4522811bb1ba4634644921f90e000022c22d22b09f4340c10c53493b60c834b1a41693da0e400022d22c0ab0ac4bc08e10c2290e30000e223c2532530000e222c22c0000e222d22d0000e32542580e20e20000e20e422e0e20000e00de0e32480e300025425125400040d2412410000e12312412512410000e00de23e2310002400e10e02580e100027c27b10c10c00022d22c2072380ab0ac4bc08e40d40d00040d27c27b10c40d0004cf2292a521727e20a29234340d2400e92303c322b09f0c14340c53c83664460c840d0004364344351f94340000964363470c809f0000c60c736622b0c109622b0000c30c43af3c33c11863c30003473660c122b0001e51e43684444431871850c824a3c83660c43c800022b178178,
0x4522671ba4500c81f648f4922ac0c504c4661ee14d00028048f0c548f00045047c27d4424500002b51c81c800022c14d16f20f29a2981010ff0ed07621400f21e4411123481f50c843c20120345f43744d0c50961fa1cd0320c137034a1e346b3491851960c336a34c14d00022d22c14e43d1f10960c134b46b0c422b3493b61f61f51a447647d3cb1cd19b18044836e1e11f500022c22d43643a1f11f100022d22c16114e43d1c90c10c21910963463481f134800022c22d10316f27d16114e43d1c90c10c209634643a1f116f00022d34b0c422b3491c91f64761c900022d0c843c2014370c50960c13490c41613b91610000ef16f16f00022c22d1f40c843c2012034370c50960320c11e33493680c30c41871851883b93f519636a34d34c16f1fa09c07e16f00009b1f016f36a36a00022c22d0e414e43d1f40c10c209634643a1f11f400022d22c34b0c422b3493b609f4341f61f51a447603247d3671f41e618318609838019b34c19219336a36e1cc1e14da1f40003803cb1cb1dd0f2,
0x44b0000e20e60ea24a2bc08e2180161c81d01d00000e421c0ed10e20f28a0802b62211030f20850f114d47204c1fb0c816143c20120345f4371d00c544b0321e41d000022d14e43e43d1f11fb0960c136734b1860c43b51fb00022d2a314d4df27d0de14e43e43d1f11fb03247d1e61da44e44d1fd14d0001f52a52a32ae06e0ed10e27d29a28a0f20850f128314d0de0e411611736f3cf4560e400011911a4522811bb4644631fc1f949214d00014d21e1f50f311228300f4d72a704e06e4d427d1f50000802b611104c1f511911a4524500c81f648f1f500016f20f29a2981010ff0762141f50c843c2012034370c503243b1e41f500011611736f4ca04c0000ed10e20f28a0802b647216f11611736f4ca14d00011911a4522671bb4724734641f847200022d22c4bc2a302b4c54be2bc2bc0000e223022e2530e60ea2482470e920a2540e328227a2791020ae0e00e000022c22d0e04bc2a34c54bf0470e00000e208e2180160e02a31c814d0e000014d08010e11200f14d00014d11911a,
0x2540e30ed0ed0001d022f0e82bc20e24a0ed0ed00022c22d0ed4bc2a302b4be2a603f0ed0000e208e2180160ed0802ae21d21c1122b604c45234b0c834f48f43b3c51e41fc4370ed00022d22c0c50c643448f00022c3673661980c33c53ba19f3c500022d22c0c10c21913af3b10c434f00022d14e43e14d34b34b00022c22d34f22b0c30c434b3af0c134b00022d22c4340960c136734f18634f00011911a4524501b70c848f4520000e22bc08e2180161c80800852bc0000851fd11911a4524501b70c81f748f2b610e11200f05428147e0850002a301c2ae06e0ed10e27d29a28a0f20850f128343a11911a4522812801b745f4911fc1f947a46320408500022d44b14e43e43a14d03247d1e61da44d43a0002a70804d710e11200f08000022d44b14e43e14d43a0960320c11e636718644d0c734f1173f44070c41fd0003de3df19a43c00022d22c3b534f34f00043c44d1fd44d00022c22d43643a0c71f243c43a00022c22d1e41fc4364370c714d0000c843c2012034370c543b0321e4,
0x4af27223c23a04f4d02a42a602f4be29700022d22c29f00a4bc04f00022c0e222d0f827927b0fe02622929f00a4bc23823c4ad29700026c2712710002710fa29729a0f91030fc28d27100022c22d27d27f0a102627222929f00a2a24bd4d32a527100010410229010400022c0e222d0a949f0ef23823c3ce0a100022c22d0f827d27f2790fe02622929f00a2a24bd4d32a526c00022c22d0a90ab0ac4cf4bd2a50fe0000fa2862840f60f80000fe0fa0f828e0fa00022c22d0a126c4a026d26d00027126d04f0fe26d00001d26f26c0fa26c00022c22d29c29d06a4bd06a0001c80370162ae00022d22c4363c814d00022c0c10c23ae3b11901d000022c22d14d3c31d02b62b600022c22d2b60c10c23af3ae3b21a42b600022d3b63b51a03b01863bd1a63663673681f72b60000c50c644b1194654661ec1d000011611736f14d44b11911a35014d00044b14e44b00022c22d35c11a44b44014d43e14d0000c50c648f1194654661ec2bc00022d22c4bc2a302b4be2a603f0e30000e223c23a,
0x25e40b0953953f546b3f42673061863c70c40c84073a903f4892630000e222d00a2a22153353c71114aa4e01020461010ca22215610e11202a40e0ff2931550cd4ac24840b00040b40e0c340e00036b1540190463f81102630460000962ca3f90003f83f93f71a13f800022d28f2714ac14b23022e4aa4aa00029711711a2c90b70b80b928429d00001d0fb27d27f29d2792840a90ab0ac4cf3352a52840000261042292842a20ee4d326f0152840000fa29a0fc0fb0000f90fb0fc28d0fc00027d27f0a102627222929f00a2a23354d32a529d00006e0f827927b01d0260a90ab0ac4cf3352a501d00022d0e222929f00a2a22153354ad2a523c23a2542180f301d00022c0e222d4a00260fd4af27223c23a2542184d000a2a221506e2a53c70f326f28f2714ac14b23022e4aa06e0000f427527810126f00022d28f2964ac22e4ab0e628c2480cd27100022d4d328f4ac23022e4a94ab0e62962484d40cd04628e0f30f300011411506a29706a0002712972970000e222d22c2974a00260fd,
0x4073a900022225e40b40b00011b2c90b70b80b94702632630002634ca26300022d22c4ca0f84a00260fd4ca00022c22d4ca0a94a03f927925d0c10ab3950953000c64ca00022c22d0e202625b2723f90c130b04f4bc2a325d4af23a2544be4bf2a72a62ac4ca4ca0000e222d23823c4ad30b00022c0e222d0fb27d27f2614700a93352a300a25d26739549f30623823c3ce0c848403644147000002625b2721043f933529a0c12a300a4703f42673950c43062e60c81d248b0473394831381371ee1ef30b4700002630f827927b25d0460a90ab3353952a530026726300002625b3f93352a522239526730004600022d0e22154ad23c23a25421822222200022c22d0e24a00260fd4af27225b23c23a2542183f90c12632223953f50951861870c63f63003063c72a30c83f43a90c448940703f2630000e222d00a2a22153352a53c711122228f4ac23022e4a94ab0e62960462481000cd28e22200022227504610314b2220001010ff0ca22228e29315610e1120cd02a24840e4a8155222000,
0x2584c32ac4c222f17d0e824a0d40000e222d23a2544be4bf2a62ac3324c233a12433a0000b80bb0bc3312e70001d80b90bd0902e20962ce0c31d80000e22e50901d811d1d80000962e52ce0c40c23f42e50000c11533f40c30c42d42e60c845918d3be45f0c52933041e71011361341542f02d02e71883f61d83844631961272ef1d80002c90b70b80b90fd0fd0000fd0a93f93350c12a300a25d35c2673954663011ee3450fd00002625b2721043f933529a0c12a300a41935c3010c845f1ee3450fd0000f83a93a900022d0e222c3a91950a94a027925d4bc23823c25330b4ac27e2922914a74a625617d3a900022c0e222d02625b27230b4bc2a325d4af23a2544be4bf2a72a603f0472ac1954c04c224a22f0e819500011a2c90b70b80b93a93a900022c22d0f84a00260fd0f800022c22d0460a94a027925d27b0ab2773953003a900002625b27230b3f90c104604600022d22c3a94af25d27b0460460000e225421840b39535c3f50c61861873003063f62a30c83c73a93f44890c403f,
0x1950fb27d27f2612d04701171961e700022d0e222c1960a94bd00a25d49f23823c3ce2534c94c80360374c34c225617d19600022c22d02625b2721044bd29a2a300a4190d62672e70c10c22ce0b70ba3310d40bd19600011b11a1242d000022d0e222c1240a94bd00a25d49f23823c3ce2534c94c80360374c34c225617d12400022c22d02625b2721044bd27729a2a300a0d62e70c10c20962ce0b70ba3310d40bd1240002c90fd0b70b80b94704700000f84a611711a33a19500022c0e222d1950a94a027925d4bc23823c25330b4ac27e2922914a74a625617d4a600022c22d2c90b70b833a0a94a03f927925d0c10ab39535c3000c633a00002625b2723f90c13d51873d627527810033a0001182633a90fb27d27f2610fd11a1d81d800022d0e222c1d80a94bd00a25d49f23823c3ce2534c94c80360374c34c225617d1d800022c22d02625b2721044bd27729a2a300a1032e71d80b70ba3310bd0d41d800022d0e20d423823c3ce2534c94c80360374c34c225617d0d400022d0d433a,
0xf80fb27d27f2610d40d400022d22c0d41142e502625b2721044bd29a2a300a25d10348a1d20d40003301180d60c10c20961d22c52771201d200011b1d22673063732ce0c40bc2dd1d20001ac2773c00c512009032d2ce0bb0bc3203300000c20c33f432d0000b812012000045a3c03c000022c3060c845918d3be2933041012742ac4b012032d33013a1200000e222d23c2540d54c322f2ac4c22ac00011b4192671d248b1ac0000b70ba32132213348a0003060903640c43f40c22ce0bb0bc32048b0000b80b930630600022d0c81d247c48b0474c348448a2542a61ac4c91d20001952e50d42d01960d40001182630d40d400022c0e222d0a94bd00a25d49f23823c3ce2534c94c80360374c34c225617d2e500022c22d02625b2721044bd27729a2a300a25d1032e71360b70ba3310d40bd0d40001360b90bd0902e20962ce0c31360002e50c13f40c30c42d42e60c845918d3be0c529330413513633013600011711a4701950000f84a61141171952633a90f800011326d06a0a829d1d8,
0xe31d52c70c332d1713533521ad3520000c72671d545f45e1d500028b2c814314300028b1434033280fe2791430000e228b27c27b20932e32827227814304f4d02a42a602f4be14300008e11a3503500000fa0fc28b2980f628b0000e222c22d16c4030a932827925d4bc20b2c82922861461024202c80001db3e30c80c42c82c80000262722782770d63c00c10c20c52ce4030000e222d22c27c27b20925e32832e25b27227814304f4bc4be2604e04033082c70c216c3513d63d50c518709916c0000c60c745a35145b0c10c21ff1e52ed0c443c1a62cf37613920332f30813d30800032d2c72e00c60c72670c443c1a645a35145b0c11e54033761d64030000e223c20b4e01a52c72fc0c20c30c83513d63d50c51871a209936d1431ee3741430002752781002780000c60c745a35145b0c10c21ff1e52ed0c443c2cf3751a513919037632b32f3741bd1230e91a500032d2c72e00c60c43513fa0c11901a44024030470fb0000c10c22e329d00026d0a80d40d40000d429729d1140d4000,
0x2db2790c10ab3cc37400028b27d27f4030a92db0c12d32790ab3cc37500028b0ef31f0ae2a72a62a33f403f3f50c41864072d300028b2d342027c27b32e3282722782fc0c60c745a35145b0c10c21ff1e52ed0c43751903742ec1e91fc13c13d3094200002c72fc0c20c30c83513d63d50c51871a209936d18b1ee3742fc00028b0e222d22c4030a93282412790e00fe25d4bc23c20b23229228614610242042000028b27d27f4030a92410e02d32d300022d28b2d326c0ef0ae2a72a64c803f2d300022c0e228b22d2614bd2a300a25d0ac4c832728236f3261352d320a25f4c92d300028b22d22c1040ed29a4c94492a603603735345f4841110c41b61ec1f92d32d30001e735235200028b0e20d41161192050a83523520002c50b70b80b935035235200028b14327d27f4030a92410e035235200022d28b35226c0ef0ae2a72a64c803f35200022c0e228b22d2614bd2a300a25d0ac4c828235220a25f4c935200028b22d1040ed29a4c91032a60360374c34c210d22f21017d0e725620e,
0x21200028b0e20a92410e00ad42c27c27b20900f0ad00028b00f0ab0ae27a00f00028b0e222d0e323c20b3ce4e04d71022a302b1c82ae01610d03600f0f04bf4c021200f00028b22d0fe27a27942c0ef2a72a603f4c842c00011b25c2c70ad0000e222d22c0ad2a32672c747c0c843643e4261e42a747d44603623a2544bf2c70000e222d0c514e0c842323a2ec4c92a74844412c70002a60364842ec00028b0ab25c25c0000e222c22d4bc4bd17823c2a526747c4220c844043e1e40ad00028b22d0e222c27d27f26c0262722780d60c10960fb25b26111b4202dc4364bd2380c82a300a43547c1ee34526c00022c22d22929f00a2a24bd4d32a50fb00028b22c22d25b26111b4bd2a300a2672dc00028b22d0a92410e042026c0ef0ae2a72a64c803f26c00028b22c0e222d26111b4bd2a300a4200c847c0c542323a4c92a603648442000022d14e4264200000e228b2c50b70b80b911d42008e11411737537402627227840327b2fc0c63510c22dc2a300a0ad0fb4d02a637500028b0a9328,
0x40200a2a23352e329d3342a50c30d63d63d53fa27d27b1a218b19f32e13d13c2f21a200028b2294d03cc27d27b2a42a60360c22e00c43fa40219040200028b0a93742db27d27f0c12d32790ab3cc2db00028b26c0ad02627227848a3df09632426c00028b32429f02f25b4d032400022c22d28b0e232402a00a2a204f4bd20b2a50fb26f2093c70770364c04bf25632400028b0e22294d02092a42a60364be4bf23825320b25602b4e04c52ae02a10d02a00022d22c28b0e211b42600a04f4bd42220b2a50c71034233242093240000c13d63d51873df00022c0d60c10c20964220c74192eb2ed3df0b90bd3ee3203232851373243240000b80bb0bc3202eb0002ed0b90bd3202dd3231351982eb3df18e3df0000c43da1901a436d3761f241900028b0e222c22d41920925e2674262c72384be2a61114234360c84260000c526a47d1110002532124be0c526a2a647d4260000e222d22c0d64190c10c22122c72384bc2a32672ce0b80bb0bc32041900022d22c22e2530e64bc2482a3434267,
0x41714e4710961e40904440b911e30a41700022c4590c548f4354162fb1ec1213042fb00028b22c22d27d2612773350b90bd0902f90960c843612000028b0e222d22c28227a27912349e4a049f0b80bc23f24e27d23c2f944948b00022d28b0e222c2974a611827d27f2612e502627227825b2eb48a1034bd2a300a25d32d12011b4202dc39548b2380c843547c1ee3453450002773c00c51202ce0901200001a211411729d29d00029d33a2da0b70b80b928429d00011b33a33a00028b33a27d27f26147033a0002c50b70b80b928429d29d0000e222d22c28b29d0262722784033df27d27b09630b4af2fc23a2540c60c743845a4371fe29d00028b0a925c1230ac33529d2a52a72613513f433433a0c50c614e0c42df1353043331dc29d00028b22c28227a27949e32649f32712312300028b2974a626127d27f2e50262722782eb48a3df0d64030960c22dc2ce1a200011637537500028b0e237526c08e1141172da0b70b80b911d2db0262722783df1a23750001a229f02f4d01a200028b,
0x4cf27e2922174a14a22382532564a84a929128a0ff4a90001200a12fa02627848a37741b41b00028b41b27d27b06e41b00022c22d2eb2772844360b90bd0c82f941b00028b0e222d22c0a90ab0ac10c4cf22921727e2924a123c2532322fa00022c22d28b27227a2794a00a127d0a100028b2fa02627227825b48a12012000022c22d0e228b12027d27b30b4af23a25448b41b0c83774354381ee1fe45a1200000c545a45b1e53770000c60c745a45b1ff1e513648b00022c22d2eb2773c00c514e0c812030b4354341ee1364ad2401200000e223a25443813600028b27f2611201032a300a25d13612000022c28b0a925c48b0b70ba2e10c10962fa2f80c614e4150c827b2f90bd46827f27e28f3213291322fa00046818d20128646a46800022c28b22d28227a27949e4a049f41523f24e27d0c60c73773024161212fa1f91f843e2fa00028b48b0ac4172e72eb25e48b00022c22d28b1204a027b27741741700022c22d28b41727e2924a725425823222e2530ea41700022c22d30b2fb0c8,
0x41846e25428e38b41800028b22c22d26d27f10429a3773c04154360c84684150000e20a828b26d22c22d28227227a2790a149e0a925c4a049f23f24e27d26123c2e511747011b44945f35546129218d4601fe20044043f2564a20d02462910cb10328a29b46a07f0322044610000e222c22d26d10229a09b4154160c61b52460e70c91b60c144a4404611f94610000a826d22c22d3661493683f622836b1e01b64401f91b600022d22c26d0c50960c13660c343b09809b41a42b1e51f946309b0000e214218343b3671e443b00022c22d26d36f3530c335529218d4601fe20044043f1f92563544a21473550000e222d26d10229a3554161b51471493de35500022d22c26d0c509635509809b41a42b1e51f94633550000e226d14218343b3551e435500026d0a80a80000e228b20526d26d0000a829d29d00037529d29d00029d34511411741b2630a14a902627848a28429d00028b28427d27b06e2840002eb22928429f00a2a20b90bd33431e13b3a033328400028b0e20a90ab0ac10c229,
0x26d28b4ac27d27b06e4ac0000e20a826d22d2292a22151dd06e30b4ad14623a2542180f33a001628e4e14ab4ac22e4ac00028b0e20a826d27f1030f44d32a42173a001629028d4a822e2530e60ea0d51dd1dd00026d0a828b11b2631181174a627d27f26119619600028b26d0a80a90ab0ac33a2974a933a00045911726333a0000a826d26333a26300026d0a822c22d28b4a64bd2614590002044592040000a826d4592974a945900026d02627837720420400026d22c22d28b20427d27b30b4af48b4364350c81361ee1fe45a20400026d22c22d2773c04360c820420400022d22c20430b4354341ee1364ad24020400028b26d22c27f10410345f1db1ee29328613610141a2741fc47347a20420400026d0a80a925c45945900022d22c28b45927d27b4a045900028b26d0a822c22d0e227745927e25f2921db0c814e4360960c13511183f51873681f744623c23a4a145900026d22c22d4154a030b1464184364350c820145946a1ee28646045900026d22d0c537745945a2990c81f64a7,
0x31f00028b0e20a826d42c27c20900f00f00008e1ad1ad00026d22c22d28b0a80e245d27c27d20925e1020ed3c31ad39e1182c50b70b80b93281ad0000c136f39c1181ad0000e222c22d28b0a826d1b320a25f2923c34c92a52a72613c74424600c708f0960c146b1182c50b70b80b932845d00026d0a822d22c35345f3664601180c10c22003fa0963af3761a44600000e80e622f0e800028b22c0e222d26d0a81020ed3c31ad44245d3ce1b30c70c808f4760ec0961f728a0c13681871853d71183f43f52a41b300026d0a822c35345f3661180c10c209639b44a2a31053fa1b318e3ad1b300022d22c0a826d4bc2a34c20c70c808f4760ec0961f728a0c13683f41871851183d745d00026d22d22c45f3660c10c20963ae3af1901a436d3762004c200028b22d26d22c0a826129a4bd4c84c91032a30372a60364c24c322f17d2100e725620e0e32462bc45d1ad3533661180c21913fb1ad00026d45e45d45d0003521961960000a826d29d11306a46120433a0262781962974ac1960000a8,
0x3044be2a72a626003f4e039f1182c50b80b92fc32e30839f00022d22c0a832d01e0c43af0c13f540718639f00022d22c28b0e226d23c2533c301e20b1184e02c50b80b92fc32e3083040000a83f439c0c101e00026d28b2eb27740311804704700028b0a80e222d22c01e4bd39f2a325d23832d0e82ce23e0c10903f40b93060c804732e30430726004700028b26d22d0e227f1041031db29310116720e4c30e904723a4c00470000a828b0e222d22c2a52a726132d2ce0c10903f40b93060c830401e23c2533c301e00028b0e222d22c32e30720b28f4be32c23a11e3c330400026d1033be45f1db30420129310127432c12f13a30732f13930700022c0a822d4bd2a332d2ce0c13f439f0c439f0000a80e222d22c28b26d0a90ab2410ac0e04bc4bd23c2a52613c33271182c50b70b92c60b83280c127b3d42c60002c60962c60000a822c3f432d0c139b3270000e228b0a826d28227227a2792070a90ae0e01ad00f11411a2f70b70b80b932732631f32813a1352a327d4d32a72a603f33b,
0x22c22d0a828b26d27227a2790a14a027d2612e511411a0fd1182c50b70b81230fd00011311931f31f00028b0a826d0e231f3080fe02627848a37702f07711411a2f70b80b911d29f00a2a23003353340c60c72772a545a45b48227d27b1fc1e91ff32e13c13d30931f00026d0a84d044f2a42ec0c60c830629f00026d0a829f02f4d002f00022c22d26d0a828b0e202a00a2a204f4bd20b2a50fb26f2093c70770664c04bf25607700028b26d0a80a90ab0ac10c0fe2294cf27e2922a53430fe00028b26d08e2c602627825b48a37730830800026d0e228b22c22d39f00a2a204f4bd23823c25320b2a52613c310330727b2094e012c1182c50b80b92fc32e30830800026d28b0e20a83fa39c0c13df0903b51530b80b911d1551861a019932e32c3bc12f13c2562f132f3344bf1390362f33fc12c12c00028b0a826d2eb2773c04031183fa0470903063070c82851db30700022c22d39b0c209918b18c3bd0470000b930632e0c830730700028b0e204727d27b20925e39f39f00026d28b,
0x4882a726148746d1ee26a00026a19126a00028b22c22d27d27b4a038b00022d26d22c2772fc0464a030b1462994a72542584ad0ea38b24222e28e3c314c3db0c219119100010429a04600022d26d28b22c3df3c00d60c23af0c43530c84882a726148730b1ec3ae37118e2fc0000a828b0e222c22d26d28227227a2790a149e4a049f1d827d23823c25336f3c33533da0fd2923db1a11a33bd3bc19a2563544a21af4a900026d10229a0fd3913b51861993dc0fd0000e222d26d1b51af1b14630fd0000fd4aa4aa0000a826d4aa2974ac4aa0000a826d4a90262784ac4ac00022c0e226d0a822d28b2f702627825b48a1d211411a3090b80b913d27d27b25e4af30b2540462fc0c626745a45b2151bb4aa0674aa0000a828b11804604600026d0a828b4031183a927f26147013d00028b26d0a84a645927d27f2611042a300a25d1031d21d200028b0a826d0a90ab0ac45911411a3090b70b80b93352a52673000c50963950c11183512f700026d0a82c52c91183090000a826d0c526a45a26a,
0xc404629939230b1524a70e828e25423e0cc39200022d26d22c4a00463df0d63900c239000026d0a80c50961110c12a42ec3d44ae2670c80c30c40902d40b92d400028b22d22c0e20a826d28227227a2790a149e0a925c38b4a049f26123823c2532e53c311426311836f3da4a926a18b2923db1a11a33bc2564a22172e71230b72dd2de12112100026d0e20a80463dc3de19f18b1873b50992174ae2e712318b00022d19a1993bb26a0000c50964ae1230900b84a90000b70ba2cb4ae00026d4aa06a4ae4aa0004a94ae4ae0000a826d4ae2974ac4ae0000a828b26d1d826a02627825b3773df4ae4ae00026d0e222d22c28b4ae27d27b4af30b23a2541243b01d03b13d51a14ae00022d22c0c30c43af12400026d28b22d22c2773c00d60c23af0c43530c812411a2fc25d1ed27f28f4af4764ae4741ba4ae00026d3da10318e1903713db1ec1ed2934781ed00026d0a828b4a627f2611241240000a822d22c26d28b0a90ab0ac45911a38b27726a27e2923e31db0c30c40c83af0c13510c5,
0x26d0e222d22c27e2923e32d40e84a123a2473c30ea22e47d00022c28b26d22d0e20a828227227a2790a149e0a925c38b49f4a011b1d823823c2533ce2d426136f3da2e526a3bb25f2923db1a11a33bd3bc2564a20d02172462912672e70cb10328a29b3e53f31a73680c53000b70ba2ea3321283060000a83000904413064840c83000000a836647d3681f736800022d26d1020463dc3de19f1a13b53bb3db2461a72830c93f228a3bb0001211f21210000a826d1f22974ac1f200028b26d11b29902627825b48a1d21142631183df0961241f21f200026d0e222d22c28b1f227d27b30b4af23a2543b01d03b13d51a11f200022d26d28b22c2eb0d60c23af2ce0c741927f30b3ae1901a436d3761f21f20000a828b26d0a90ab38b0ac2eb45911426311829929900022c22d0e226d28b29927e2923e32d40e84a124623a0e93c32302990000e222d22c23c2533c32d40000e20a826d2d43901463920c11243912172673000b70ba48a2dd3210462990bd1323e332928f29900026d22d3d40d6,
0x2921024160c109644a1054401f94160000a80e23f43662170c541641600026d0e218d3664600c12170963471d30000a826d2ff4a81222974ac2ff00026311812200022c28b26d22d0e20a828227227a2790a149e0a925c38b4a049f11b26323823c2533ce2d42c71183da36f26a3bb25f2923db1a11a33bd3bc2564a20d021724624b2912672e70e70cb10328a29b3e53f31a719e3b83682270c514e3000c81d30b72fe2ff1222ff00031f1211210004aa12112100026d12106a3061210000a826d3064a81d82974ac30600026d1a40262783df1244a84a800026d0e222d22c28b4a827d27b30b4af23a2543b01d03b13d51a14a800026d0d60c24a84a800022c28b39427f28f30b0e83ae18e3ad24623e2484a84a800022c26d3da10318e19014b3ad3db2932861012743940e824623e2484a83940000e222c23c25339439319f39400038b1a41a400047d1a41a400022c22d28b0e23901463920c10c21243913af23a1a427f30b4ad3ae24018e3ad1a400026d3da3e31a42863e51a400028b,
0xe228b20a0ed0ed00028b0a826d0ed1020ed00026d0a828b02903d1020160ed4474470000e228b20a29244703d03d00022d22c0963c824622b09f02900022d22c48f4343660c73c80000a826d22d22c14d24621c3b522b2b610e18418624a2214470290c53c80321e644700022d22c4364350c80293661fc1c53691011c302900022c22d48f0e93660c70c844614d14d00036f4d44d400026d22d22c28b0a80e24d427c2091020ed3c33b522b09f1841863d73bd3dc28819a43c1a63b620e0e80e725622f1fb0c836636c0c51ee4384d40000e20a828b22d22c26d0ef2a72a62190e84d41020ed3c33da26a3dc19f1a13b53db1072831004d400028b0a826d0e222d22c20a2923c33db3da1a11a326a3bd3f53bc18c17e24a4d40760ea21722f22b09f4471c20c53c80321e64d400022d22c28b4364351c21f920137b1c20004163453450000a826d2ff11406a1a23453450000e20a828b26d22c22d20428227227a2790a10a925c38b4a049f26123823c2533ce2d42e544935345f1181d3,
0x3b515518632c3bd36712f12e13c4363053383360c81ea2010371392ec2d106d1a61e22d206d00028b26d0a80e222c22d08e11b25b26c1183f90c12122c700a04f17823823c2d43660c70c842243e4461e43f90000a825304f3952122120000a80e222d22c2c735c3952380c60e843423e2c70000a826d28b0e222d22c0a90ab0ad2410ac08e0e010c2eb2294cf20a2a52173c322b09f31d0903350b931d0000a826d0b70ba31d31d0000e226d0a828b28227227a2792070a90ad0ae0e008e17d17d00026d0a828b22d22c0e24d40ed3c34474d70ef2a327c27d20910222b09f0c13f43b51863bd3674360c83661c144148417d1660e82b628320e10117d0000364414410000a816848422f17d1660e720e28310017d00022d0c53663670c81e443e36700022c22d0a828b4360c83664841c11662981c410336d4381651682563b716800022c0760f01701c817b1dc0f11663b637b2031cf0184431812130f41660000e22a621903f0e844744700022c4470c10c20963ae34618e22b3ad246447,
0x28b0a80e214d23022e2530e60ea2482470e92184d000a2a208727b2eb3343350900961243470870003474363470000a826d28b0b911e3352a53c74d327f28f3290f21351c833333500026d28b0e214d00a2a221508727b1462eb33411d14d00022c0e228b26d0a811d0961244363472174d320b0e80292460c23ad3ae18e11d0000a826d28b22d22c0e20c13df1530901560b911d3352a54d327f20b28f0e83c80c30c43c33c12181863c72f40f213c1c832933313511d0003c83671861873b53ba2473c800022c4363c836624614e44b3b543711f24a1861ea2011ee0ea2d113636d22f1933c43c80000e20a826d28b0870900964361243472cd2092170bc0bd4d333427f28f32e32c13c08700022c22d0c70c843643600028b0b80b93343352a508727f28f32e32c13c0870000a826d10326f4d328c3c708703603c10f29300e0f00870000a822d22c26d28b0e24d005f2292a42a621827d27b2092e73c322b09f0c13df1530900b911d32e14d14d0000e206d23824014d14d00022c22d0a8,
0x22c12130c0900b833200028b26d22d0e20a811512236f3da26a3bb29225f3db1a11a33bd3bc2564a20d02172462912e72670cb10328a29b3e53f31a73680c53000b70ba2ea3321283e500019612112100012134512100034511330834500021245f3082323080000a826d2320a902f02623200026d23202627807748a1140872320000a80e228b26d22d22c0ab2410ac0e010c22927e20a29223223200028b22c0e222d26d0a828227227a2792070a90ae0e00ed3c336709634743620935345f4490c234644a0c62924c23ce0ef1d318d45f00026d22c22d10244a1054401f944a00028b0e20c144927d20922b3b508f18636736700022d22c26d44945f3661ec0c50c646544900028b22c22d26d27c25f2924494c918d2a52a746018d00017d2122120000a826d3f911426c0ad02621202f07721200028b11b25b11821217821200022d22c0a80e22c700a04f4bd17823823c2d42a535d0c70c843643e4461e41780000a83952c733e0c12c700026d31d02627848a3f902f0770873f900026d,
0x42a00022d22c1210e20a83150b90bd0902d72d621732d0bf00028b0a822d22c12126d0ab38b0ac3952eb4593a00c30c41242d90b90bd0903200ba3a000028b0e20a83a02a72602194a12173f40bf3a00000a80950c10c240c3ff3a018e3fe3a00000a80953f40c62a53a00a609500026d0a82974ac4ac00012211512200022c0e222d0a828b26d28227227a2790a149e0a938b4a00ae49f26123823c2533ce2d42e511a3b21153e547011835336f3da0fd26a2923543db1af1a11a34a23bc25635400022d22c3320964011023180c236f3af1181691a73b22564a23b115d3b200022c22d1212e930c30e0b70ba1322e83180bd3180000a829215b0c236f1181a74a22564010eb4010000e20a82172673623fa1af18e3711a700022c28b22d1212e930c0b70ba4ae2e81a70990bd39115b2d815b0000b80bb0bc2e82e900022d22c1210c13320b70ba2e80bc0bd31b31c1323320000e20a822d26d2172463f41183da3db1a11a33bd3bc2560d00cb29128a10329b3f31a72dd2ea2e91391a7000,
0x2600000b726d28b0a82c93a911a2614592a300a2e72f82f80000a80b72f81240c10902e10ba2f80000a80b70e222c22d12101e2e223a0bd31c3151320ba31b3122302400e92f800028b0b70a826d0ab38b0ac27745911a2c93951152eb2d92d900026d0b712122c22d2f80c30c41242d90900bd0ba3202d90000b70a822c22d28b26d0bf0ba2f83203f63610c232d0992a41583f54a015a04648a2f80000a80b70c13f42a43f51873f62ea12d3f600026d28b0e20a822d22c28227227a2790a135449e0a938b25c4a049f41626123823c2533ce2d411b2e53e53320963474362172464822ec48447c26735d0e742b1ee46920136d17f3762010000b70b90b700011b1220b80b80000a826d28b25b0a925b00026d22c1210e228b22d3a002627848a0b909009612442a3150bd2d72cf23a0c70c80b800a4594882152614ad0b80001ac2600b800022d22c1210b80b93150b900042a0bf26000028b26d0a84a645927d2611042a31ac1ac00026d12122c0e222d28b0b80bc2eb0902d727b23a42a,
0xa822d22c28b0b728227227a2792070a90ae0e00ed3c345f1191b300f11a17d3130c10c236f1570962fd0ba1f82cd0bc0bd3191f800028b26d0a80c70c846508f4661f827d0ef2a72a649203f1f800022d22c12131931b13231900022c1210a80b72d60bb0bc2fd0932cf12b0c74552fd0000b722d28b26d0a80e222c1212e94ae3660903150c70960bd46508f2d71af27d3130ef13b2193143130000c50c64654661ec17d00008e1b31b300017d45f45f0001191ad1151b31b300012122c22d0b70a81b30c10c236f11839b2d52a30ba2e72e20bd31931b1321b30000b722c1210e228b22d2e944209031530f0960bd2a33102cf2090c71b308f25f2614c91b30000b728b22d1210ba4ae2e84420bd2613124420002014a82010004a84ac11825b4164a80001210b726d26041611b1223a002627848a0900962c34160000b826026000028b22d0e212122c0b726d2d90262783772f811548a09012442a3152d60bd2d72cf23a0c70c826000a45911a2154884ad2612600000a826032d4592a3,
0x2e831b0bd16b0000b70902d72d700012122c22d2d70bc0bd3152d700008e25b39c39c0000a828b0e222d22c26d2c60262783773192d600a2a204f4bd23823c20b2d426110314b16b1183fa39c39c0000b739c0c10902e90ba31b2e80bd39c00028b0e226d39c0472093c039c0000b726d2c53df11516b0ba2860bc0bd31b16b0000b728b26d2cd2e80c70c80c246427b2863da3db19028600026d4761f745b4641ed1ec4e04634640001210e20b726d28b2d52410bb0bc2e93102cf0c216b2090c70933c01261ed16b0000e20a80b726d01e11832d2d60ba48a1152e73312e10bd0c131b12439c23a2d60000b722c1210902d52d612411542a2d600026d0a80b70e22c53df1151242e72410ba3310bd31b23c23a2544be01e3b04bf3b117e01e00022d22c12131c13231b23022e2530e90e624831b00022c22d2a52a34bd31900026d22d22c0e228b12140331520925e0bd31024100026d28b22d0e222c1210a80b70ab2412c60ac0e01154bc4bd23c2a52e730f0ba3313190bd2c60000e226d,
0x22c1210e20a80b709030c0bb0bc30d21726732d36112b0910932cb09912b0002011f82010001f839c1f800039c31c39c0002c30ba2d431c31c00012122c22d0e20b70941304350c10964363472cd23a0bc0bd31c31c0000e222c4ae16b0c50c623c23a2544364354381ee43500022d22c1242d40c10e84ae0c50c648f4364352481ee3c31362d40000e20b70940964363472cd23a0bc0bd31b0940000b722c1210c10922e94ae0942c40c60940000b70902c32c30001212c30962c300026d11939c0fe02627802f37707711a1ff39c00026d0e228b0f100a2a20193c020948745a45b1f71ff36d1ff0000b736d1240c10904ae36d0000b70e22d74ae0c12cd36d0bc0bd19031b3b023c36d0000c64874861ec48700026d2773c04874861ec3c000001900e10f01900026d0a828b0e222d22c2294d044f27d27b2092a42a62180362ec0c60c84761f61f745320b28f0e84741fc48e0370f129610228714b06f1ae1f33c32d70ba16b0c10c20c00f10000a826d4e04534631ec4530000b72e9,
0xa83150bd2cd30d0c721736132d30d0000e226d0b70a80c10900ba16b2e823c3d402627848a3df1151182c92e111a04f16b00028b26d0b70a80ab38b3d41182e13f63d400022c0e222d28b20126d0b70a828227227a2790a149e0a938b25c4a049f26123823c2533ce2e511712b46111514e09643630c2cd2f90c30c411b4002a344148425300022c1210bc0bd30c31b30c0000b726d0c10903324ae0c40c514e17d43611b2bf4a31020de2564384a21c414e0000e20a82462170e72ec48446b4692bf2bf00020126d28b0a811a19539511512b0ba1c81a70c30c43644000c82a344148412b00012126d0b716b0c21a735f4a229230e0bc32331713213a3251a70000a825635f0eb35f00012126d0b70c13324ae0c30c40c61c84a330e0bc32331713213a3251c800022c12131b30e0bd13231730e00028b29225f4a24082582561860eb4a340746929a2690d14a300028b0a80e222d2012462171470e71c825f2ec1021b51af1b11493841c80000a840846b4691862bf4074841c81af35e1c8,
0x3200bd31b23c23a2184a13f527f27e19832a2ea13321800016b09631431400032902627831431400012122c22d0b728b0e226d20132d00a2a245901911711a2c921548711548a0a630b4ad23a25448825e3620c73610c22e92cb3153141370bd31631400022d22c0b726d1212eb3153140bd32031613748800028b26d22d22c1210b727d2612eb0a63150c70bd2cd0a60000e212122d0b70a828b26d32d0ba48a1152c94a645931927f2612e73311030bd31b31223c2542ac0e829328e23e0cd32d0002010a80b711711a2c92c900026d0a828b4884a645931927d2611042e41a22eb11832d1ac2ce27732d0000a822d1210b71152e73110bd1292e42cd2ee3370c71732ce2e400020126d0b728b22c22d0e212111711a2ca1154880bb0bc2eb32132227d27b13e4af23a25431648800022d22c1210b70a83150bd2cd0c70c82ce32d2a52a34884880002010a80b726d0e228b0ab38b0ac45911711a2c91152eb30d0ba3200bd31b23c23a4a127f27e28f32a32913232900022d22c0b71210e2,
0x23a1360e84371fe2001ee30343913313223024a31a3030000b728b26d0a80e20c10904ae0ba0c54354362184a631942042323823a48f2404230002011172182631152180003140c30c44a10962544a10000e212122d0b70a826d28b2ce0ba2c94a645931927f26100a0ac02627848a1031152e73310bd31b31223c2542ac0e829328e23e0cd25400020126d11711a2c940c11502627848a2c900026d28b0a812a4a645931927d00a0ac0262782dc1181222eb1ac2ce2772ce0000a826d1151222e72772ce12200026d28b0a81a21152e72ce4032dc2dc0002010a80b711711a2c911540c0262784af0bb2ce0c60c72a547c00a2a212a0193ff0913fe09718e09a12a0002a52a34002a50000b726d28b22c22d0e212132132213913e32027d27b4af23a2543164af00026d28b0a80ab0ac40c4002a540c0000b70c10900ba4a14a10000a80b726d28b4a14a645927d00a0ac0262780d648a1181152e14a10002011172c91152184a100026d21802627848a21800026d0e20a828b0b70ab38b2eb,
0xad00f1173503e227200028b1160b70ef0964363032cd0c30c43e23e13e02a527d19903e2a72a603f4073e20000b726d0a828b0900ba4350c43f54d70ef44127d2942a30ef00026d0a811604c1024c729428328a1012940000a82a72a603f3f54071863f500028b0a825320127c29203e4da2a72a604e04c11204b04c00020125326d0a811935035000025308e3190ad0ad0002530a826d17d1190ad0ad00026d0a828b22d22c1210b71162c517d1154ae2cb2e709012531530f0960910bd0974c90c335809a17d0000b722d28b2cd0c708f2612e44c910425f4c90002532011161160002534ac2530004ac25b1a24ac0004a120411b1a21a20000b74230964363032cd0c30c41a21a20000b70a826d2014a640c1181171a23191152fe1a200026d26340c11502627848a40c00012128b26d0e20a82f623a2174a645931942000a23824047c48f4a600020122c1210a80e222d28b1172172ca40c1150262784af0bb2f526700a2154004ad26121700022d0e20b722c1210bc0bd31531b0ba23c,
0xc63ef20b0e843748f1ec24823e37131719413109d2cc20b0001033ef3ef00026d0a828b2720ab0ac4cf10c0ac00028b0a826d1162720c13cc0ab0262783df0c100025308e3192fe08e0000b70a825326d1162c511911b26c1150900964363032fe2fe00026d0b71162c511509009630f02627822c2c500027226d28b1162530e222d22c3100ba33c00a04f4bd23c20b26110314b0bc2860c30c43513ef27b2852771db3730c822c0001163ee1983ef18e19f3eb3ed28d3ef00011626d2723513d509918a3510000bc0bd31b0bc0000a80b70e22e73310bd31b23c23a4be2a72a603f33c33b13233c0000a812122d0e225328b22c11620126d2722410bb0bc2e731000a2a204f2094bd01920b2770d62614bb1030c214b2860c41473733710c83be31000026d27228b0a822c1210ab0ac2e730f0ba4bc30f0000b726d1162720900ba4bc0262783df09000026d27228b0a80b722d22c0e20ab0ac2e73314bc0bd23c31b4bc0000e211626d0a828b25320128227227a2792070a936f0ae0e00ed,
0xa827202602600008e25b27202f27200008e0a826d0a90a800008e25b25b00008e25308e0002722532013190ac0260772530002010b71173500c10964363032cd0c30c41982010001982a519800027211626d0ac02627820b00a2a23ff0193fe18e3d53d61981980002720a826d11628b0e22531210b73cc4cf27d27b2093ee2f618a0ba097302]

theorem ρ9 : ∀ v, v < 24 → (Tm 0x805b).testBit v = true → v < 4 ∨ (7 ≤ v ∧ (0x805b : Nat).testBit (v - 7) = true) := by decide
theorem τ0 : ∀ v, v < 24 → (Rm 0x805b).testBit v = true → 4 ≤ v ∧ ¬ (7 ≤ v ∧ (0x805b : Nat).testBit (v - 7) = true) := by decide
def ο7 : ε4 0x805b ο θ κ ρ = true := by decide +kernel
def ο8 : β6 12 12 4095 255 2807 69 (δ7 α1 ο θ κ ρ) (δ2 ο θ κ ρ) Ψ = true := by
  decide +kernel


/-- The labelled Paley-17 gluing with three neighbours of the pivot inside `L` (part g2). -/
theorem τ1 : ∀ G : SimpleGraph (Fin 24), G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
    (∀ v : Fin 24, G.Adj 0 v ↔ 1 ≤ v.val ∧ v.val ≤ 6) →
    (∀ i j : Fin 17, i < j →
      (G.Adj (Fin.natAdd 7 i) (Fin.natAdd 7 j) ↔
        (0xd18bd18ba3168c74634668da3d1d1a6b77 : Nat).testBit (j.val*(j.val-1)/2+i.val) = true)) →
    ∀ M : Finset (Fin 24), (∀ v ∈ M, 7 ≤ v.val) → M.card = 6 →
    (∀ S : Finset (Fin 24), (∀ v ∈ S, v.val < 4 ∨ v ∈ M) → ¬ G.IsNClique 3 S) →
    (∀ S : Finset (Fin 24), (∀ v ∈ S, 4 ≤ v.val ∧ v ∉ M) → ¬ Gᶜ.IsNClique 4 S) →
    (∀ x ∈ M, ∃ y ∈ M, ∃ z ∈ M, y ≠ z ∧ G.Adj x y ∧ G.Adj x z) → ¬ (∃ a ∈ M, ∃ b ∈ M, ∃ c ∈ M, ∃ d ∈ M, ∃ e ∈ M, G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d e ∧ G.Adj e a) →
    False := by
  intro G hK hI h0 hblk M hM hc tri ind hsplit hsplit2
  have H : Hyp G M := ⟨hK, hI, h0, ψ3 G hblk, hM, hc, tri, ind⟩
  obtain ⟨j, hj, G1, M1, H1, hrep1⟩ := ξ9 H hsplit hsplit2
  obtain ⟨G2, M2, H2, hm2, s1, s2, s3, s4⟩ := ο1 H1
  have hrep : ∀ v : Fin 24, v ∈ M2 ↔ 7 ≤ v.val ∧ (κ4.getD j 0).testBit (v.val - 7) = true :=
    fun v => (hm2 v).trans (hrep1 v)
  interval_cases j
  · exact ο4 0x6312 ρ7 ρ8 H2 hrep ⟨s1, s2, s3, s4⟩ _ _ _ _ ο5 ο6
  · exact ο4 0x805b ρ9 τ0 H2 hrep ⟨s1, s2, s3, s4⟩ _ _ _ _ ο7 ο8

end P17Glue

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := P17Glue.τ1
