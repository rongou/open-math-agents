import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
-- K = 3 Paley gluing: generator adapted from r45-b4 genK3.py (Pampasgras fleet; degree family removed and four-group split by r45-a3); certificates: r45-b4 degree-free encodings; checker and HG plumbing by r45-a1 / r45-a4 (credit lines below).
import Mathlib

-- Resolution checker: Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H3.R1.H4.R1.H2.R1.H1.R1.H1.lean (via LTS Wiki)
-- Clause families, unit clauses and the checker wrapper: adapted by r45-a1 (Pampasgras fleet); the gluing part by r45-a4.
namespace OMA.R45
def ε1 (v : Nat) : Nat := Nat.shiftLeft 1 v
def Ξ0 (a : Nat → Bool) (p n : Nat) : Prop :=
  ∃ v, (p.testBit v = true ∧ a v = true) ∨ (n.testBit v = true ∧ a v = false)
def γ (a : Nat → Bool) (c : Nat × Nat) : Prop :=
  (c.1 &&& c.2 = 0) ∧ Ξ0 a c.1 c.2
private lemma ε6 (v w : Nat) : (ε1 v).testBit w = decide (v = w) := by
  change (1 <<< v).testBit w = decide (v = w)
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
private lemma ο7 (x y w : Nat) :
    (Nat.lor x y).testBit w = (x.testBit w || y.testBit w) :=
  Nat.testBit_or x y w
private lemma ε2 (x y : Nat) : x &&& y = y &&& x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_and, Bool.and_comm]
private lemma ε8 (x y : Nat) : x ||| y = y ||| x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_or, Bool.or_comm]
private lemma γ8 {x y : Nat} (h : x &&& y = 0) {v : Nat}
    (hx : x.testBit v = true) : y.testBit v = false := by
  have h0 : (x &&& y).testBit v = false := by rw [h]; simp
  rw [Nat.testBit_and, hx, Bool.true_and] at h0
  exact h0
private lemma γ5 :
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
def θ2 : Nat × Nat → Nat × Nat → Option (Nat × Nat)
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
private lemma η7 {a : Nat → Bool} {c1 c2 : Nat × Nat}
    (h1 : γ a c1) (h2 : γ a c2)
    (hd2 : c1.2 &&& c2.1 = 0) (hd1ne : c1.1 &&& c2.2 ≠ 0)
    (hpow : (c1.1 &&& c2.2) &&& ((c1.1 &&& c2.2) - 1) = 0) :
    γ a ((c1.1 ||| c2.1) ^^^ (c1.1 &&& c2.2), (c1.2 ||| c2.2) ^^^ (c1.1 &&& c2.2)) := by
  set d1 := c1.1 &&& c2.2 with hd1def
  obtain ⟨v, hv⟩ := γ5 d1 hd1ne hpow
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
  have hn1v : c1.2.testBit v = false := γ8 h1.1 hp1v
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
theorem ξ2 {a : Nat → Bool} {c1 c2 c3 : Nat × Nat}
    (h1 : γ a c1) (h2 : γ a c2) (hres : θ2 c1 c2 = some c3) :
    γ a c3 := by
  rcases c1 with ⟨p1, n1⟩
  rcases c2 with ⟨p2, n2⟩
  unfold θ2 at hres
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
        exact η7 h1 h2 (Nat.eq_of_beq_eq_true he1)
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
        have hcomm : p2 &&& n1 = n1 &&& p2 := ε2 _ _
        have hsym := η7 h2 h1
          (by rw [ε2]; exact Nat.eq_of_beq_eq_true he2)
          (by rw [hcomm]; exact Nat.ne_of_beq_eq_false he1)
          (by rw [hcomm]; exact Nat.eq_of_beq_eq_true he3)
        rw [ε8 p2 p1, ε8 n2 n1, hcomm] at hsym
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
def α3 {α : Type} : Nat → List α → List α → List α
  | _, [], acc => acc.reverse
  | m, c :: cs, acc =>
    match Nat.beq (Nat.land m 1) 0 with
    | true => α3 (Nat.shiftRight m 1) cs acc
    | false => α3 (Nat.shiftRight m 1) cs (c :: acc)
def η2 {α : Type} (m : Nat) (cs : List α) : List α :=
  α3 m cs []
private lemma γ2 {α : Type} :
    ∀ (cs acc : List α) (m : Nat) (x : α),
      x ∈ α3 m cs acc → x ∈ cs ∨ x ∈ acc
  | [], acc, _, x, hx => by
    simp [α3] at hx
    exact Or.inr hx
  | c :: cs, acc, m, x, hx => by
    unfold α3 at hx
    cases h : Nat.beq (Nat.land m 1) 0
    · rw [h] at hx
      rcases γ2 cs (c :: acc) _ x hx with h1 | h2
      · exact Or.inl (List.mem_cons_of_mem c h1)
      · rcases List.mem_cons.mp h2 with rfl | h3
        · exact Or.inl List.mem_cons_self
        · exact Or.inr h3
    · rw [h] at hx
      rcases γ2 cs acc _ x hx with h1 | h2
      · exact Or.inl (List.mem_cons_of_mem c h1)
      · exact Or.inr h2
private lemma ν3 {α : Type} {m : Nat} {cs : List α} {x : α}
    (hx : x ∈ η2 m cs) : x ∈ cs := by
  rcases γ2 cs [] m x hx with h | h
  · exact h
  · cases h
def ε7 {α : Type} : BTree α → Nat → List α → BTree α
  | t, _, [] => t
  | t, idx, c :: cs => ε7 (t.set idx c) (idx + 1) cs
private lemma ε3 {α : Type} {P : α → Prop} :
    ∀ (cs : List α) (t : BTree α) (idx : Nat),
      t.All P → (∀ c ∈ cs, P c) → (ε7 t idx cs).All P
  | [], _t, _, ht, _ => ht
  | c :: cs, t, idx, ht, hcs =>
    ε3 cs (t.set idx c) (idx + 1)
      (t.set_all ht idx c (hcs c List.mem_cons_self))
      (fun x hx => hcs x (List.mem_cons_of_mem c hx))
def δ8 (depth : Nat) (cs : List (Nat × Nat)) : Option (BTree (Nat × Nat)) :=
  match cs with
  | [] => none
  | c0 :: _ => some (ε7 (BTree.mkD c0 depth) 0 cs)
private lemma ξ5 {P : (Nat × Nat) → Prop} {depth : Nat} {cs : List (Nat × Nat)}
    {t : BTree (Nat × Nat)} (hcs : ∀ c ∈ cs, P c) (hload : δ8 depth cs = some t) :
    t.All P := by
  cases cs with
  | nil => simp [δ8] at hload
  | cons c0 rest =>
    simp only [δ8, Option.some.injEq] at hload
    subst hload
    exact ε3 (c0 :: rest) (BTree.mkD c0 depth) 0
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
def γ9 (bits mask perChunkM1 : Nat) (t : BTree (Nat × Nat)) (st : BitStream)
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
        match θ2 acc (t.get sl) with
        | none => none
        | some acc' => γ9 bits mask perChunkM1 t st1 acc' f
private lemma ε9 {a : Nat → Bool} {bits mask perChunkM1 : Nat}
    {t : BTree (Nat × Nat)} (ht : t.All (γ a)) :
    ∀ fuel st acc res st', γ a acc →
      γ9 bits mask perChunkM1 t st acc fuel = some (res, st') → γ a res
  | 0, _, _, _, _, _, h => by simp [γ9] at h
  | f + 1, st, acc, res, st', hacc, h => by
    unfold γ9 at h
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
        cases hres : θ2 acc (t.get sl) with
        | none => rw [hres] at h; cases h
        | some acc' =>
          rw [hres] at h
          have hacc' : γ a acc' := ξ2 hacc (t.get_all ht sl) hres
          exact ε9 ht f st1 acc' res st' hacc' h
def δ9 (bits mask perChunkM1 : Nat) (t : BTree (Nat × Nat)) (st : BitStream)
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
            match γ9 bits mask perChunkM1 t st2 (t.get h0) chainFuel with
            | none => false
            | some ((p, n), st3) =>
              match Nat.beq p 0, Nat.beq n 0 with
              | true, true => true
              | _, _ => δ9 bits mask perChunkM1 (t.set dst (p, n)) st3 s chainFuel
theorem β8 {a : Nat → Bool} {bits mask perChunkM1 : Nat} :
    ∀ steps t st cf, t.All (γ a) →
      δ9 bits mask perChunkM1 t st steps cf = true → False
  | 0, _, _, _, _, h => by simp [δ9] at h
  | s + 1, t, st, cf, ht, h => by
    unfold δ9 at h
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
            cases h3 : γ9 bits mask perChunkM1 t st2 (t.get h0) cf with
            | none => rw [h3] at h; cases h
            | some p3 =>
              rcases p3 with ⟨⟨p, n⟩, st3⟩
              rw [h3] at h
              dsimp only at h
              have hcl : γ a (p, n) := ε9 ht cf st2 (t.get h0) (p, n) st3 (t.get_all ht h0) h3
              cases hb1 : Nat.beq p 0 <;> cases hb2 : Nat.beq n 0
              · rw [hb1, hb2] at h; exact β8 s _ st3 cf (t.set_all ht dst (p, n) hcl) h
              · rw [hb1, hb2] at h; exact β8 s _ st3 cf (t.set_all ht dst (p, n) hcl) h
              · rw [hb1, hb2] at h; exact β8 s _ st3 cf (t.set_all ht dst (p, n) hcl) h
              · have hc1 : p = 0 := Nat.eq_of_beq_eq_true hb1
                have hc2 : n = 0 := Nat.eq_of_beq_eq_true hb2
                obtain ⟨v, hv⟩ := hcl.2
                rw [hc1, hc2] at hv
                simp at hv

def α9 (depth tokBits tokMask perChunkM1 steps chainFuel fMask : Nat)
    (F : List (Nat × Nat)) (chunks : List Nat) : Bool :=
  match δ8 depth (η2 fMask F) with
  | none => false
  | some t => δ9 tokBits tokMask perChunkM1 t (.mk 0 0 chunks) steps chainFuel

end OMA.R45

namespace OMA.R45

theorem ν4 {depth tokBits tokMask perChunkM1 steps chainFuel fMask : Nat}
    {F : List (Nat × Nat)} {chunks : List Nat}
    (h : α9 depth tokBits tokMask perChunkM1 steps chainFuel fMask F chunks = true)
    (a : Nat → Bool) (hF : ∀ cl ∈ F, γ a cl) : False := by
  unfold α9 at h
  cases hload : δ8 depth (η2 fMask F) with
  | none => rw [hload] at h; cases h
  | some t =>
    rw [hload] at h
    exact β8 steps t _ chainFuel
      (ξ5 (fun cl hcl => hF cl (ν3 hcl)) hload) h

private lemma η8 {n : Nat} {L : List Nat}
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
def κ4 (j : Nat) : Nat := j*(j-1)/2
theorem θ6 (j : Nat) : κ4 (j+1) = κ4 j + j := by
  cases j with
  | zero => decide
  | succ j =>
    change (j+1+1)*(j+1)/2 = (j+1)*j/2+(j+1)
    have h : (j+1+1)*(j+1) = (j+1)*j+2*(j+1) := by ring
    rw [h]
    omega
theorem ο8 : Monotone κ4 := by
  apply monotone_nat_of_le_succ
  intro j
  rw [θ6]
  omega
end P17Glue

namespace P17Glue

open Finset SimpleGraph OMA.R45

/-- Variable of the edge `{i, j}` with `i < j` (graph6 column order). -/
def Ψ (i j : Nat) : Nat := j * (j - 1) / 2 + i

def γ3 (x : Nat) : List Nat → Nat
  | [] => 0
  | y :: ys => Nat.lor (ε1 (Ψ x y)) (γ3 x ys)

/-- Bits of all pairs of an increasing list. -/
def β7 : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.lor (γ3 x xs) (β7 xs)

theorem η6 (x : Nat) (ys : List Nat) (w : Nat) :
    (γ3 x ys).testBit w = true ↔ ∃ y ∈ ys, Ψ x y = w := by
  induction ys with
  | nil => simp [γ3]
  | cons y ys ih => simp [γ3, Nat.testBit_or, ε6, ih]


theorem ε4 : ∀ (L : List Nat), L.Pairwise (· < ·) →
    ∀ x ∈ L, ∀ y ∈ L, x < y → (β7 L).testBit (Ψ x y) = true
  | [], _, x, hx, _, _, _ => absurd hx List.not_mem_nil
  | z :: zs, hpw, x, hx, y, hy, hxy => by
    rw [List.pairwise_cons] at hpw
    unfold β7
    rw [ο7]
    rcases List.mem_cons.mp hx with rfl | hx'
    · rcases List.mem_cons.mp hy with rfl | hy'
      · omega
      · simp [(η6 x zs _).mpr ⟨y, hy', rfl⟩]
    · have hzx := hpw.1 x hx'
      rcases List.mem_cons.mp hy with rfl | hy'
      · omega
      · simp [ε4 zs hpw.2 x hx' y hy' hxy]

theorem θ7 {i j j' : Nat} (hij : i < j) (hjj : j < j') (i' : Nat) : Ψ i j < Ψ i' j' := by
  unfold Ψ
  have h1 : j * (j - 1) / 2 + j ≤ j' * (j' - 1) / 2 := by
    have hm := P17Glue.ο8 (show j + 1 ≤ j' by omega)
    have hs := P17Glue.θ6 j
    unfold P17Glue.κ4 at hm hs
    simp only [Nat.add_sub_cancel] at hm hs
    omega
  omega

theorem Γ2 {i j i' j' : Nat} (hij : i < j) (hij' : i' < j') (h : Ψ i j = Ψ i' j') : i = i' ∧ j = j' := by
  rcases lt_trichotomy j j' with hj | rfl | hj
  · exact absurd h (ne_of_lt (θ7 hij hj i'))
  · unfold Ψ at h; exact ⟨by omega, rfl⟩
  · exact absurd h.symm (ne_of_lt (θ7 hij' hj i))

/-- The edge assignment of a graph on `Fin 24`. -/
noncomputable def γ1 (G : SimpleGraph (Fin 24)) (k : Nat) : Bool := by
  classical
  exact decide (∃ i j : Fin 24, i < j ∧ Ψ i.val j.val = k ∧ G.Adj i j)

theorem κ5 (G : SimpleGraph (Fin 24)) {i j : Fin 24} (hij : i < j) :
    γ1 G (Ψ i.val j.val) = true ↔ G.Adj i j := by
  unfold γ1
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨i', j', hlt, he, hadj⟩
    obtain ⟨e1, e2⟩ := Γ2 (Fin.lt_def.mp hlt) (Fin.lt_def.mp hij) he
    have : i' = i := Fin.ext e1
    have : j' = j := Fin.ext e2
    subst_vars
    exact hadj
  · intro h; exact ⟨i, j, hij, rfl, h⟩

end P17Glue

namespace P17Glue

open Finset SimpleGraph OMA.R45

def η9 : Nat := 0xd18bd18ba3168c74634668da3d1d1a6b77

def η3 : List (Nat × Nat) :=
  (List.range 17).flatMap (fun j => (List.range j).map (fun i =>
    if η9.testBit (Ψ i j) then (ε1 (Ψ (7 + i) (7 + j)), 0) else (0, ε1 (Ψ (7 + i) (7 + j)))))

/-- Units for the pivot `0`: adjacent to `1..6`, non-adjacent to the Paley block `7..23`. -/
def ν5 : List (Nat × Nat) :=
  (List.range 6).map (fun k => (ε1 (Ψ 0 (1 + k)), 0)) ++
    (List.range 17).map (fun k => (0, ε1 (Ψ 0 (7 + k))))

/-- `L = {0,1,2,3} ∪ M` and `R = {4,5,6} ∪ (block \ M)` as vertex masks (`m` = mask of `M` in the block). -/
def Tm (m : Nat) : Nat := 15 ||| (m <<< 7)
def Rm (m : Nat) : Nat := 112 ||| ((m ^^^ (2 ^ 17 - 1)) <<< 7)

/-- Lex clause for the pair `(u, w)`, depth `t`, agreement pattern `n` on the block columns `7..6+t`. -/
def υ5 (u w n : Nat) : Nat → Nat
  | 0 => 0
  | s + 1 => if n.testBit s then υ5 u w n s else υ5 u w n s ||| ε1 (Ψ u (7 + s)) ||| ε1 (Ψ w (7 + s))
def υ6 (u w n : Nat) : Nat → Nat
  | 0 => 0
  | s + 1 => if n.testBit s then υ6 u w n s ||| ε1 (Ψ u (7 + s)) ||| ε1 (Ψ w (7 + s)) else υ6 u w n s
def β6 (u w t n : Nat) : Nat × Nat :=
  (υ5 u w n t ||| ε1 (Ψ u (7 + t)), υ6 u w n t ||| ε1 (Ψ w (7 + t)))

/-- Rows of `1, 2, 3` and of `4, 5, 6` in lexicographic order on the block columns `7..14`. -/
def ρ2 : List (Nat × Nat) :=
  [(1, 2), (2, 3), (4, 5), (5, 6)].flatMap (fun p =>
    (List.range 8).flatMap (fun t => (List.range (2 ^ t)).map (fun n => β6 p.1 p.2 t n)))

theorem ξ6 (G : SimpleGraph (Fin 24)) {i j : Fin 24} (hij : i < j) (h : G.Adj i j) :
    γ (γ1 G) (ε1 (Ψ i.val j.val), 0) :=
  ⟨by simp, ⟨Ψ i.val j.val, Or.inl ⟨by rw [ε6]; simp, (κ5 G hij).mpr h⟩⟩⟩

theorem ξ7 (G : SimpleGraph (Fin 24)) {i j : Fin 24} (hij : i < j) (h : ¬ G.Adj i j) :
    γ (γ1 G) (0, ε1 (Ψ i.val j.val)) := by
  refine ⟨by simp, ⟨Ψ i.val j.val, Or.inr ⟨by rw [ε6]; simp, ?_⟩⟩⟩
  cases hv : γ1 G (Ψ i.val j.val)
  · rfl
  · exact absurd ((κ5 G hij).mp hv) h

theorem δ6 {G : SimpleGraph (Fin 24)} {S : Finset (Fin 24)}
    (h : ∀ x ∈ S, ∀ y ∈ S, x < y → G.Adj x y) : G.IsClique (S : Set (Fin 24)) := by
  intro x hx y hy hxy
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · exact h x hx y hy hlt
  · exact (h y hy x hx hgt).symm

theorem κ0 (G : SimpleGraph (Fin 24))
    (hblock : ∀ i j : Fin 24, 7 ≤ i.val → i < j →
      (G.Adj i j ↔ η9.testBit ((j.val - 7) * (j.val - 7 - 1) / 2 + (i.val - 7)) = true)) :
    ∀ cl ∈ η3, γ (γ1 G) cl := by
  intro cl hcl
  unfold η3 at hcl
  obtain ⟨j, hj, hcl⟩ := List.mem_flatMap.mp hcl
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hcl
  rw [List.mem_range] at hj hi
  let a : Fin 24 := ⟨7 + i, by omega⟩
  let b : Fin 24 := ⟨7 + j, by omega⟩
  have hab : a < b := by rw [Fin.lt_def]; simp [a, b]; omega
  have hb := hblock a b (by simp [a]) hab
  have e1 : (b.val - 7) * (b.val - 7 - 1) / 2 + (a.val - 7) = Ψ i j := by
    simp [a, b, Ψ]
  rw [e1] at hb
  split_ifs with ht
  · exact ξ6 G hab (hb.mpr ht)
  · exact ξ7 G hab (fun h => ht (hb.mp h))

end P17Glue

namespace P17Glue

open Finset SimpleGraph OMA.R45

/-! Explicit input clauses (r45-a4): a clause of a family is given by the vertex mask of its vertex set. -/

/-- The vertices of a vertex mask, increasing. -/
def γ4 (V : Nat) : List Nat := (List.range 24).filter (fun x => V.testBit x)

theorem ρ3 (V : Nat) :
    (γ4 V).Pairwise (· < ·) ∧ ∀ x ∈ γ4 V, x < 24 ∧ V.testBit x = true := by
  refine ⟨List.Pairwise.filter _ List.pairwise_lt_range, ?_⟩
  intro x hx
  simp only [γ4, List.mem_filter, List.mem_range] at hx
  exact hx

/-- The clause of the vertex set `V`: not all pairs of colour `c`. -/
def ξ8 (c : Bool) (V : Nat) : Nat × Nat :=
  if c then (0, β7 (γ4 V)) else (β7 (γ4 V), 0)

/-- `V` has `k` vertices, all allowed. -/
def ν8 (allowed k : Nat) (V : Nat) : Bool :=
  ((γ4 V).length == k) && (γ4 V).all (fun x => allowed.testBit x)

theorem κ6 (G : SimpleGraph (Fin 24)) (allowed k : Nat) (c : Bool)
    (hP : ∀ S : Finset (Fin 24), S.card = k → (∀ v ∈ S, allowed.testBit v.val = true) →
      (∀ x ∈ S, ∀ y ∈ S, x < y → (G.Adj x y ↔ c = true)) → False)
    (V : Nat) (hV : ν8 allowed k V = true) : γ (γ1 G) (ξ8 c V) := by
  simp only [ν8, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hV
  obtain ⟨hlen, hal⟩ := hV
  obtain ⟨hpw, hmem⟩ := ρ3 V
  have hlt : ∀ x ∈ γ4 V, x < 24 := fun x hx => (hmem x hx).1
  obtain ⟨S, hScard, hSmem⟩ := η8 hpw hlt
  have hcard : S.card = k := by rw [hScard, hlen]
  have hall : ∀ v ∈ S, allowed.testBit v.val = true := fun v hv => hal v.val ((hSmem v).mp hv)
  have hnot : ¬ (∀ x ∈ S, ∀ y ∈ S, x < y → (G.Adj x y ↔ c = true)) := fun h => hP S hcard hall h
  push Not at hnot
  obtain ⟨x, hx, y, hy, hxy, hne⟩ := hnot
  have hbit : (β7 (γ4 V)).testBit (Ψ x.val y.val) = true :=
    ε4 (γ4 V) hpw x.val ((hSmem x).mp hx) y.val ((hSmem y).mp hy) (Fin.lt_def.mp hxy)
  have ha := κ5 G hxy
  cases c
  · have hadj : G.Adj x y := by
      rcases hne with ⟨h, _⟩ | ⟨_, h⟩
      · exact h
      · cases h
    show γ (γ1 G) (β7 (γ4 V), 0)
    exact ⟨by simp, ⟨Ψ x.val y.val, Or.inl ⟨hbit, ha.mpr hadj⟩⟩⟩
  · have hnadj : ¬ G.Adj x y := by
      rcases hne with ⟨_, h⟩ | ⟨h, _⟩
      · exact absurd rfl h
      · exact h
    show γ (γ1 G) (0, β7 (γ4 V))
    refine ⟨by simp, ⟨Ψ x.val y.val, Or.inr ⟨hbit, ?_⟩⟩⟩
    cases hv : γ1 G (Ψ x.val y.val)
    · rfl
    · exact absurd (ha.mp hv) hnadj

theorem ν9 {G : SimpleGraph (Fin 24)} {k allowed : Nat}
    (hno : ∀ S : Finset (Fin 24), (∀ v ∈ S, allowed.testBit v.val = true) → ¬ G.IsNClique k S)
    (V : Nat) (hV : ν8 allowed k V = true) : γ (γ1 G) (ξ8 true V) := by
  apply κ6 G allowed k true _ V hV
  intro S hcard hall hpairs
  exact hno S hall ⟨δ6 (fun x hx y hy hxy => (hpairs x hx y hy hxy).mpr rfl), hcard⟩

theorem κ7 {G : SimpleGraph (Fin 24)} {k allowed : Nat}
    (hno : ∀ S : Finset (Fin 24), (∀ v ∈ S, allowed.testBit v.val = true) → ¬ Gᶜ.IsNClique k S)
    (V : Nat) (hV : ν8 allowed k V = true) : γ (γ1 G) (ξ8 false V) := by
  apply κ6 G allowed k false _ V hV
  intro S hcard hall hpairs
  refine hno S hall ⟨δ6 (fun x hx y hy hxy => ?_), hcard⟩
  rw [SimpleGraph.compl_adj]
  refine ⟨ne_of_lt hxy, fun h => ?_⟩
  have := (hpairs x hx y hy hxy).mp h
  cases this

/-! Symmetry clauses. -/

/-- Row `u` is lexicographically at least row `w` on the block columns `7..14`. -/
def α2 (G : SimpleGraph (Fin 24)) (u w : Fin 24) : Prop :=
  ∀ t : Nat, (ht : t < 8) →
    (∀ s : Nat, (hs : s < t) → (G.Adj u ⟨7 + s, by omega⟩ ↔ G.Adj w ⟨7 + s, by omega⟩)) →
    G.Adj w ⟨7 + t, by omega⟩ → G.Adj u ⟨7 + t, by omega⟩

def ξ9 : List (Nat × Nat) := [(1, 2), (2, 3), (4, 5), (5, 6)]

/-- Bit facts about one lex clause, checked by evaluation. -/
def ν6 (u w t n : Nat) : Bool :=
  ((β6 u w t n).1 &&& (β6 u w t n).2 == 0) && (β6 u w t n).1.testBit (Ψ u (7 + t)) &&
    (β6 u w t n).2.testBit (Ψ w (7 + t)) &&
    (List.range t).all (fun s =>
      if n.testBit s then (β6 u w t n).2.testBit (Ψ u (7 + s)) && (β6 u w t n).2.testBit (Ψ w (7 + s))
      else (β6 u w t n).1.testBit (Ψ u (7 + s)) && (β6 u w t n).1.testBit (Ψ w (7 + s)))

def ο0 : Bool :=
  ξ9.all (fun p => (List.range 8).all (fun t => (List.range (2 ^ t)).all (fun n => ν6 p.1 p.2 t n)))

def ο9 : ο0 = true := by decide +kernel

theorem θ3 (G : SimpleGraph (Fin 24)) (u : Nat) (hu : u < 7) (s : Nat) (hs : s < 17) :
    γ1 G (Ψ u (7 + s)) = true ↔ G.Adj ⟨u, by omega⟩ ⟨7 + s, by omega⟩ :=
  κ5 G (i := ⟨u, by omega⟩) (j := ⟨7 + s, by omega⟩) (by rw [Fin.lt_def]; simp; omega)

theorem δ2 (G : SimpleGraph (Fin 24)) (u w : Nat) (hu : u < 7) (hw : w < 7)
    (hlex : α2 G ⟨u, by omega⟩ ⟨w, by omega⟩) (t n : Nat) (ht : t < 8)
    (hfacts : ν6 u w t n = true) :
    γ (γ1 G) (β6 u w t n) := by
  simp only [ν6, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hfacts
  obtain ⟨⟨⟨hdis, hut⟩, hwt⟩, hs⟩ := hfacts
  refine ⟨hdis, ?_⟩
  have pos (s : Nat) (hst : s < t) (hb : n.testBit s = false) :
      (β6 u w t n).1.testBit (Ψ u (7 + s)) = true ∧ (β6 u w t n).1.testBit (Ψ w (7 + s)) = true := by
    have := hs s hst; rw [hb] at this; simpa using this
  have neg (s : Nat) (hst : s < t) (hb : n.testBit s = true) :
      (β6 u w t n).2.testBit (Ψ u (7 + s)) = true ∧ (β6 u w t n).2.testBit (Ψ w (7 + s)) = true := by
    have := hs s hst; rw [hb] at this; simpa using this
  by_cases hA : ∃ s, s < t ∧ γ1 G (Ψ u (7 + s)) ≠ n.testBit s
  · obtain ⟨s, hst, hne⟩ := hA
    cases hb : n.testBit s
    · rw [hb] at hne
      exact ⟨Ψ u (7 + s), Or.inl ⟨(pos s hst hb).1, by simpa using hne⟩⟩
    · rw [hb] at hne
      exact ⟨Ψ u (7 + s), Or.inr ⟨(neg s hst hb).1, by simpa using hne⟩⟩
  by_cases hB : ∃ s, s < t ∧ γ1 G (Ψ w (7 + s)) ≠ n.testBit s
  · obtain ⟨s, hst, hne⟩ := hB
    cases hb : n.testBit s
    · rw [hb] at hne
      exact ⟨Ψ w (7 + s), Or.inl ⟨(pos s hst hb).2, by simpa using hne⟩⟩
    · rw [hb] at hne
      exact ⟨Ψ w (7 + s), Or.inr ⟨(neg s hst hb).2, by simpa using hne⟩⟩
  push Not at hA hB
  have agree : ∀ s : Nat, (hs' : s < t) →
      (G.Adj ⟨u, by omega⟩ ⟨7 + s, by omega⟩ ↔ G.Adj ⟨w, by omega⟩ ⟨7 + s, by omega⟩) := by
    intro s hs'
    rw [← θ3 G u hu s (by omega), ← θ3 G w hw s (by omega), hA s hs', hB s hs']
  cases hua : γ1 G (Ψ u (7 + t))
  · have hnu : ¬ G.Adj ⟨u, by omega⟩ ⟨7 + t, by omega⟩ := by
      rw [← θ3 G u hu t (by omega), hua]; simp
    have hnw : ¬ G.Adj ⟨w, by omega⟩ ⟨7 + t, by omega⟩ := fun h => hnu (hlex t ht agree h)
    have hwa : γ1 G (Ψ w (7 + t)) = false := by
      cases hh : γ1 G (Ψ w (7 + t))
      · rfl
      · exact absurd ((θ3 G w hw t (by omega)).mp hh) hnw
    exact ⟨Ψ w (7 + t), Or.inr ⟨hwt, hwa⟩⟩
  · exact ⟨Ψ u (7 + t), Or.inl ⟨hut, hua⟩⟩

theorem ρ0 (G : SimpleGraph (Fin 24))
    (hs : α2 G 1 2 ∧ α2 G 2 3 ∧ α2 G 4 5 ∧ α2 G 5 6) :
    ∀ cl ∈ ρ2, γ (γ1 G) cl := by
  have hf := ο9
  simp only [ο0, List.all_eq_true, List.mem_range] at hf
  intro cl hcl
  simp only [ρ2, List.mem_flatMap, List.mem_map, List.mem_range] at hcl
  obtain ⟨p, hp, t, ht, n, hn, rfl⟩ := hcl
  have hpt := hf p hp t ht n hn
  simp only [ξ9, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact δ2 G 1 2 (by omega) (by omega) hs.1 t n ht hpt
  · exact δ2 G 2 3 (by omega) (by omega) hs.2.1 t n ht hpt
  · exact δ2 G 4 5 (by omega) (by omega) hs.2.2.1 t n ht hpt
  · exact δ2 G 5 6 (by omega) (by omega) hs.2.2.2 t n ht hpt


/-! The core: a fixed position `m` of `M`, sorted rows, a certificate. -/

def γ7 (d3 d4r d4k d5 : List Nat) : List (Nat × Nat) :=
  η3 ++ ν5 ++ ρ2 ++ d3.map (ξ8 true) ++ d4r.map (ξ8 false) ++
    d4k.map (ξ8 true) ++ d5.map (ξ8 false)

def γ6 (fm : Nat) (d3 d4r d4k d5 : List Nat) : Nat :=
  fm ||| ((2 ^ (d3.length + d4r.length + d4k.length + d5.length) - 1) <<< 1179)

def δ3 (m : Nat) (d3 d4r d4k d5 : List Nat) : Bool :=
  d3.all (ν8 (Tm m) 3) && d4r.all (ν8 (Rm m) 4) && d4k.all (ν8 (2 ^ 24 - 1) 4) &&
    d5.all (ν8 (2 ^ 24 - 1) 5)

theorem ξ3 (G : SimpleGraph (Fin 24))
    (h0 : ∀ v : Fin 24, G.Adj 0 v ↔ 1 ≤ v.val ∧ v.val ≤ 6) :
    ∀ cl ∈ ν5, γ (γ1 G) cl := by
  intro cl hcl
  unfold ν5 at hcl
  rcases List.mem_append.mp hcl with hcl | hcl
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hcl
    rw [List.mem_range] at hk
    exact ξ6 G (i := 0) (j := ⟨1 + k, by omega⟩) (by rw [Fin.lt_def]; simp)
      ((h0 _).mpr (by simp; omega))
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hcl
    rw [List.mem_range] at hk
    exact ξ7 G (i := 0) (j := ⟨7 + k, by omega⟩) (by rw [Fin.lt_def]; simp)
      (fun h => by have := (h0 _).mp h; simp at this; omega)

theorem Θ8 (m : Nat) (d3 d4r d4k d5 : List Nat) (G : SimpleGraph (Fin 24))
    (hK : G.CliqueFree 4) (hI : Gᶜ.CliqueFree 5)
    (h0 : ∀ v : Fin 24, G.Adj 0 v ↔ 1 ≤ v.val ∧ v.val ≤ 6)
    (hblock : ∀ i j : Fin 24, 7 ≤ i.val → i < j →
      (G.Adj i j ↔ η9.testBit ((j.val - 7) * (j.val - 7 - 1) / 2 + (i.val - 7)) = true))
    (htri : ∀ S : Finset (Fin 24), (∀ v ∈ S, (Tm m).testBit v.val = true) → ¬ G.IsNClique 3 S)
    (hind : ∀ S : Finset (Fin 24), (∀ v ∈ S, (Rm m).testBit v.val = true) → ¬ Gᶜ.IsNClique 4 S)
    (hs : α2 G 1 2 ∧ α2 G 2 3 ∧ α2 G 4 5 ∧ α2 G 5 6)
    (hd : δ3 m d3 d4r d4k d5 = true) {steps fuel fm : Nat} {chunks : List Nat}
    (cert : α9 12 12 4095 255 steps fuel (γ6 fm d3 d4r d4k d5) (γ7 d3 d4r d4k d5) chunks
      = true) : False := by
  simp only [δ3, Bool.and_eq_true, List.all_eq_true] at hd
  obtain ⟨⟨⟨h3, h4r⟩, h4k⟩, h5⟩ := hd
  apply ν4 cert (γ1 G)
  intro cl hcl
  simp only [γ7, List.mem_append, List.mem_map] at hcl
  rcases hcl with ((((((hc | hc) | hc) | ⟨V, hV, rfl⟩) | ⟨V, hV, rfl⟩) | ⟨V, hV, rfl⟩) | ⟨V, hV, rfl⟩)
  · exact κ0 G hblock cl hc
  · exact ξ3 G h0 cl hc
  · exact ρ0 G hs cl hc
  · exact ν9 htri V (h3 V hV)
  · exact κ7 hind V (h4r V hV)
  · exact ν9 (fun S _ => hK S) V (h4k V hV)
  · exact κ7 (fun S _ => hI S) V (h5 V hV)

end P17Glue

namespace P17Glue

open Finset SimpleGraph OMA.R45

/-! Relabelling (r45-a4). -/

/-- Paley adjacency of block positions, symmetric. -/
def α1 (x y : Nat) : Bool :=
  if x < y then η9.testBit (Ψ x y) else if y < x then η9.testBit (Ψ y x) else false

theorem ξ0 {G H : SimpleGraph (Fin 24)} (e : G ↪g H) {S : Finset (Fin 24)} {k : Nat}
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
  hb : ∀ v w : Fin 24, 7 ≤ v.val → 7 ≤ w.val → (G.Adj v w ↔ α1 (v.val - 7) (w.val - 7) = true)
  hM : ∀ v ∈ M, 7 ≤ v.val
  hc : M.card = 6
  tri : ∀ S : Finset (Fin 24), (∀ v ∈ S, v.val < 4 ∨ v ∈ M) → ¬ G.IsNClique 3 S
  ind : ∀ S : Finset (Fin 24), (∀ v ∈ S, 4 ≤ v.val ∧ v ∉ M) → ¬ Gᶜ.IsNClique 4 S

theorem Θ4 (G : SimpleGraph (Fin 24))
    (h : ∀ i j : Fin 17, i < j → (G.Adj (Fin.natAdd 7 i) (Fin.natAdd 7 j) ↔
      η9.testBit (j.val * (j.val - 1) / 2 + i.val) = true)) :
    ∀ v w : Fin 24, 7 ≤ v.val → 7 ≤ w.val → (G.Adj v w ↔ α1 (v.val - 7) (w.val - 7) = true) := by
  have α0 : ∀ v w : Fin 24, 7 ≤ v.val → v.val < w.val →
      (G.Adj v w ↔ η9.testBit (Ψ (v.val - 7) (w.val - 7)) = true) := by
    intro v w hv hvw
    have hh := h ⟨v.val - 7, by omega⟩ ⟨w.val - 7, by omega⟩ (by rw [Fin.lt_def]; simp; omega)
    have e1 : (Fin.natAdd 7 (⟨v.val - 7, by omega⟩ : Fin 17) : Fin 24) = v := Fin.ext (by simp; omega)
    have e2 : (Fin.natAdd 7 (⟨w.val - 7, by omega⟩ : Fin 17) : Fin 24) = w := Fin.ext (by simp; omega)
    rw [e1, e2] at hh
    exact hh
  intro v w hv hw
  rcases lt_trichotomy v.val w.val with hlt | heq | hgt
  · rw [α0 v w hv hlt]
    simp [α1, hlt, show v.val - 7 < w.val - 7 by omega]
  · have : v = w := Fin.ext heq
    subst this
    simp [α1]
  · rw [G.adj_comm, α0 w v hw hgt]
    simp [α1, show ¬ v.val - 7 < w.val - 7 by omega, show w.val - 7 < v.val - 7 by omega]

theorem τ1 {G : SimpleGraph (Fin 24)}
    (hb : ∀ v w : Fin 24, 7 ≤ v.val → 7 ≤ w.val → (G.Adj v w ↔ α1 (v.val - 7) (w.val - 7) = true)) :
    ∀ i j : Fin 24, 7 ≤ i.val → i < j →
      (G.Adj i j ↔ η9.testBit ((j.val - 7) * (j.val - 7 - 1) / 2 + (i.val - 7)) = true) := by
  intro i j hi hij
  have hlt := Fin.lt_def.mp hij
  rw [hb i j hi (by omega)]
  simp [α1, show i.val - 7 < j.val - 7 by omega, Ψ]


/-- Relabelling by a permutation that fixes `0` and respects the vertex classes and the block. -/
theorem ξ1 {G : SimpleGraph (Fin 24)} {M : Finset (Fin 24)} (H : Hyp G M)
    (π : Equiv.Perm (Fin 24)) (p0 : π 0 = 0)
    (p16 : ∀ v : Fin 24, (1 ≤ (π v).val ∧ (π v).val ≤ 6) ↔ (1 ≤ v.val ∧ v.val ≤ 6))
    (p4 : ∀ v : Fin 24, (π v).val < 4 ↔ v.val < 4)
    (p7 : ∀ v : Fin 24, 7 ≤ (π v).val ↔ 7 ≤ v.val)
    (ppal : ∀ v w : Fin 24, 7 ≤ v.val → 7 ≤ w.val →
      α1 ((π v).val - 7) ((π w).val - 7) = α1 (v.val - 7) (w.val - 7)) :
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
    apply H.tri (S.map iso.toEmbedding.toEmbedding) _ (ξ0 iso.toEmbedding hcl)
    intro x hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hx
    exact memL v (hS v hv)
  · intro S hS hcl
    apply H.ind (S.map iso.toEmbedding.toEmbedding) _
      (ξ0 (SimpleGraph.Embedding.complEquiv iso.toEmbedding) hcl)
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
noncomputable def α0 (G : SimpleGraph (Fin 24)) (u : Fin 24) : Nat :=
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

theorem δ7 (G : SimpleGraph (Fin 24)) (u w : Fin 24) (h : α0 G w ≤ α0 G u) : α2 G u w := by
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
    unfold α0 at h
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
    unfold α0 at h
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
    unfold α0 at h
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
    unfold α0 at h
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
    unfold α0 at h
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
    unfold α0 at h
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
    unfold α0 at h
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
    unfold α0 at h
    omega


/-- A permutation that fixes `0`, the block and the classes `{1..3}`, `{4..6}`, `{0..3}`. -/
structure SwapOK (π : Equiv.Perm (Fin 24)) : Prop where
  p0 : π 0 = 0
  p16 : ∀ v : Fin 24, (1 ≤ (π v).val ∧ (π v).val ≤ 6) ↔ (1 ≤ v.val ∧ v.val ≤ 6)
  p4 : ∀ v : Fin 24, (π v).val < 4 ↔ v.val < 4
  pblk : ∀ v : Fin 24, 7 ≤ v.val → π v = v
  p7 : ∀ v : Fin 24, 7 ≤ (π v).val ↔ 7 ≤ v.val

theorem ε5 (G : SimpleGraph (Fin 24)) (π : Equiv.Perm (Fin 24)) (hπ : SwapOK π) (u : Fin 24) :
    α0 (G.comap π) u = α0 G (π u) := by
  unfold α0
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


theorem ν7 {G : SimpleGraph (Fin 24)} {M : Finset (Fin 24)} (H : Hyp G M)
    (π : Equiv.Perm (Fin 24)) (hπ : SwapOK π) :
    Hyp (G.comap π) (M.map π.symm.toEmbedding) ∧
      (∀ v, v ∈ M.map π.symm.toEmbedding ↔ v ∈ M) := by
  refine ⟨ξ1 H π hπ.p0 hπ.p16 hπ.p4 hπ.p7 ?_, ?_⟩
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
noncomputable def η4 (G : SimpleGraph (Fin 24)) (a b : Fin 24) : Equiv.Perm (Fin 24) :=
  if α0 G a < α0 G b then Equiv.swap a b else Equiv.refl _

theorem κ1 (G : SimpleGraph (Fin 24)) (a b : Fin 24) (h : SwapOK (Equiv.swap a b)) :
    SwapOK (η4 G a b) := by
  unfold η4
  split_ifs
  · exact h
  · exact ⟨rfl, fun v => Iff.rfl, fun v => Iff.rfl, fun v _ => rfl, fun v => Iff.rfl⟩

theorem ρ4 (G : SimpleGraph (Fin 24)) (a b : Fin 24) (hab : a ≠ b) (h : SwapOK (Equiv.swap a b)) :
    α0 (G.comap (η4 G a b)) a = max (α0 G a) (α0 G b) ∧
    α0 (G.comap (η4 G a b)) b = min (α0 G a) (α0 G b) ∧
    ∀ c : Fin 24, c ≠ a → c ≠ b → α0 (G.comap (η4 G a b)) c = α0 G c := by
  rw [ε5 G _ (κ1 G a b h), ε5 G _ (κ1 G a b h)]
  unfold η4
  split_ifs with hlt
  · refine ⟨by rw [Equiv.swap_apply_left]; omega, by rw [Equiv.swap_apply_right]; omega, ?_⟩
    intro c hca hcb
    rw [ε5 G _ h, Equiv.swap_apply_of_ne_of_ne hca hcb]
  · refine ⟨by simp only [Equiv.refl_apply]; omega, by simp only [Equiv.refl_apply]; omega, ?_⟩
    intro c _ _
    rw [ε5 G _ ⟨rfl, fun v => Iff.rfl, fun v => Iff.rfl, fun v _ => rfl, fun v => Iff.rfl⟩]
    rfl

theorem ο1 : SwapOK (Equiv.swap (1 : Fin 24) 2) := ⟨by decide, by decide, by decide, by decide, by decide⟩
theorem υ7 : SwapOK (Equiv.swap (2 : Fin 24) 3) := ⟨by decide, by decide, by decide, by decide, by decide⟩
theorem ο2 : SwapOK (Equiv.swap (4 : Fin 24) 5) := ⟨by decide, by decide, by decide, by decide, by decide⟩
theorem υ8 : SwapOK (Equiv.swap (5 : Fin 24) 6) := ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- One comparator: a relabelled graph with the same block set and keys `max`/`min` at `a`/`b`. -/
theorem β9 {G : SimpleGraph (Fin 24)} {M : Finset (Fin 24)} (H : Hyp G M) (a b : Fin 24)
    (hab : a ≠ b) (h : SwapOK (Equiv.swap a b)) :
    ∃ G' M', Hyp G' M' ∧ (∀ v, v ∈ M' ↔ v ∈ M) ∧
      α0 G' a = max (α0 G a) (α0 G b) ∧ α0 G' b = min (α0 G a) (α0 G b) ∧
      ∀ c : Fin 24, c ≠ a → c ≠ b → α0 G' c = α0 G c := by
  obtain ⟨H', hM'⟩ := ν7 H (η4 G a b) (κ1 G a b h)
  exact ⟨_, _, H', hM', ρ4 G a b hab h⟩


theorem τ2 {G : SimpleGraph (Fin 24)} {M : Finset (Fin 24)} (H : Hyp G M) :
    ∃ G' M', Hyp G' M' ∧ (∀ v, v ∈ M' ↔ v ∈ M) ∧
      α2 G' 1 2 ∧ α2 G' 2 3 ∧ α2 G' 4 5 ∧ α2 G' 5 6 := by
  obtain ⟨G1, M1, H1, m1, a1, b1, c1⟩ := β9 H 1 2 (by decide) ο1
  obtain ⟨G2, M2, H2, m2, a2, b2, c2⟩ := β9 H1 2 3 (by decide) υ7
  obtain ⟨G3, M3, H3, m3, a3, b3, c3⟩ := β9 H2 1 2 (by decide) ο1
  obtain ⟨G4, M4, H4, m4, a4, b4, c4⟩ := β9 H3 4 5 (by decide) ο2
  obtain ⟨G5, M5, H5, m5, a5, b5, c5⟩ := β9 H4 5 6 (by decide) υ8
  obtain ⟨G6, M6, H6, m6, a6, b6, c6⟩ := β9 H5 4 5 (by decide) ο2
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
  · exact δ7 G6 1 2 (by omega)
  · exact δ7 G6 2 3 (by omega)
  · exact δ7 G6 4 5 (by omega)
  · exact δ7 G6 5 6 (by omega)

end P17Glue

namespace P17Glue

/-- The orbit representatives of this part (triangle-free 6-subsets of the block, split value g3). -/
def ξ4 : List Nat := [0x91a1,0xc289,0x9452,0x52d,0xc189]

/-- Orbit table in 2 chunks by `mask % 2`; `(mask, k, j)`: the mask is the image of representative `j` under `x ↦ aff k x`. -/
def Θ5 : List (Nat × Nat × Nat) := [(74562,1,0),(36106,3,0),(72212,4,0),(26706,6,0),(53412,7,0),(106824,8,0),(68166,11,0),(10522,13,0),(21044,14,0),(42088,15,0),(84176,16,0),(102918,19,0),(36918,22,0),(73836,23,0),(33202,25,0),(66404,26,0),(3474,28,0),(6948,29,0),(13896,30,0),(27792,31,0),(55584,32,0),(111168,33,0),(103442,35,0),(41110,38,0),(82220,39,0),(66738,41,0),(4810,43,0),(9620,44,0),(19240,45,0),(38480,46,0),(76960,47,0),(45698,49,0),(91396,50,0),(20678,52,0),(41356,53,0),(82712,54,0),(68706,56,0),(12682,58,0),(25364,59,0),(50728,60,0),(101456,61,0),(25222,64,0),(50444,65,0),(100888,66,0),(24902,70,0),(49804,71,0),(99608,72,0),(10438,75,0),(20876,76,0),(41752,77,0),(83504,78,0),(71874,80,0),(25354,82,0),(50708,83,0),(101416,84,0),(33434,86,0),(66868,87,0),(5330,89,0),(10660,90,0),(21320,91,0),(42640,92,0),(85280,93,0),(78978,95,0),(53770,97,0),(107540,98,0),(73894,101,0),(2358,103,0),(4716,104,0),(9432,105,0),(18864,106,0),(37728,107,0),(75456,108,0),(39682,110,0),(79364,111,0),(55314,113,0),(110628,114,0),(98598,117,0),(11338,120,0),(22676,121,0),(45352,122,0),(90704,123,0),(100674,125,0),(18966,128,0),(37932,129,0),(75864,130,0),(41314,132,0),(82628,133,0),(68370,135,0),(99602,1,1),(10390,4,1),(20780,5,1),(41560,6,1),(83120,7,1),(70338,9,1),(19210,11,1),(38420,12,1),(76840,13,1),(45218,15,1),(90436,16,1),(53382,18,1),(106764,19,1),(67686,22,1),(8602,24,1),(17204,25,1),(34408,26,1),(68816,27,1),(13122,29,1),(26244,30,1),(52488,31,1),(104976,32,1),(13386,35,1),(26772,36,1),(53544,37,1),(107088,38,1),(70278,41,1),(18970,43,1),(37940,44,1),(75880,45,1),(41378,47,1),(82756,48,1),(68882,50,1),(2406,52,1),(4812,53,1),(9624,54,1),(19248,55,1),(38496,56,1),(76992,57,1),(45826,59,1),(91652,60,1),(104466,62,1),(49302,65,1),(98604,66,1),(53766,70,1),(107532,71,1),(73830,74,1),(33178,76,1),(66356,77,1),(3282,79,1),(6564,80,1),(13128,81,1),(26256,82,1),(52512,83,1),(105024,84,1),(74434,86,1),(35594,88,1),(71188,89,1),(22610,91,1),(45220,92,1),(90440,93,1),(99618,95,1),(10518,98,1),(21036,99,1),(42072,100,1),(84144,101,1),(8550,104,1),(17100,105,1),(34200,106,1),(68400,107,1),(11458,109,1),(22916,110,1),(45832,111,1),(91664,112,1),(104514,114,1),(49686,117,1),(99372,118,1),(35354,120,1),(70708,121,1),(20690,123,1),(41380,124,1),(82760,125,1),(68898,127,1),(13450,129,1),(26900,130,1),(53800,131,1),(107600,132,1),(74374,135,1),(37970,0,2),(75940,1,2),(41618,3,2),(83236,4,2),(70802,6,2),(21066,8,2),(42132,9,2),(84264,10,2),(74914,12,2),(37514,14,2),(75028,15,2),(12684,17,2),(25368,18,2),(50736,19,2),(101472,20,2),(25350,23,2),(50700,24,2),(101400,25,2),(24774,28,2),(49548,29,2),(99096,30,2),(6342,33,2),(82640,34,2),(68418,36,2),(11530,38,2),(23060,39,2),(46120,40,2),(92240,41,2),(106818,43,2),(68118,46,2),(10330,48,2),(20660,49,2),(41320,50,2),(55554,51,2),(111108,52,2),(102438,55,2),(33078,58,2),(66156,59,2),(2482,61,2),(4964,62,2),(9928,63,2),(19856,64,2),(39712,65,2),(79424,66,2),(2650,1,3),(5300,2,3),(10600,3,3),(21200,4,3),(42400,5,3),(84800,6,3),(77058,8,3),(46090,10,3),(92180,11,3),(106578,13,3),(66198,16,3),(4454,19,3),(8908,20,3),(17816,21,3),(35632,22,3),(71264,23,3),(22914,25,3),(45828,26,3),(91656,27,3),(104482,29,3),(49430,32,3),(98860,33,3),(74386,35,3),(35402,37,3),(70804,38,3),(21074,40,3),(42148,41,3),(84296,42,3),(75042,44,3),(38026,46,3),(76052,47,3),(42066,49,3),(84132,50,3),(49926,53,3),(99852,54,3),(12390,57,3),(24780,58,3),(49560,59,3),(99120,60,3),(6534,63,3),(13068,64,3),(26136,65,3),(52272,66,3),(104544,67,3),(6246,69,3),(12492,70,3),(24984,71,3),(49968,72,3),(99936,73,3),(13062,76,3),(26124,77,3),(52248,78,3),(104496,79,3),(49542,82,3),(99084,83,3),(37962,86,3),(75924,87,3),(41554,89,3),(83108,90,3),(70290,92,3),(19018,94,3),(38036,95,3),(76072,96,3),(42146,98,3),(84292,99,3),(75026,101,3),(53510,103,3),(107020,104,3),(69734,107,3),(16794,109,3),(33588,110,3),(67176,111,3),(6562,113,3),(13124,114,3),(26248,115,3),(52496,116,3),(104992,117,3),(107778,120,3),(75798,123,3),(41050,125,3),(82100,126,3),(66258,128,3),(2890,130,3),(5780,131,3),(11560,132,3),(23120,133,3),(46240,134,3),(92480,135,3),(99090,1,4),(6294,4,4),(12588,5,4),(25176,6,4),(50352,7,4),(100704,8,4),(19206,11,4),(38412,12,4),(76824,13,4),(45154,15,4),(90308,16,4),(106758,19,4),(67638,22,4),(8410,24,4),(16820,25,4),(33640,26,4),(67280,27,4),(6978,29,4),(13956,30,4),(27912,31,4),(55824,32,4),(111648,33,4),(78914,35,4),(53514,37,4),(107028,38,4),(69798,41,4),(17050,43,4),(34100,44,4),(68200,45,4),(10658,47,4),(21316,48,4),(42632,49,4),(85264,50,4),(18758,52,4),(37516,53,4),(75032,54,4),(37986,56,4),(75972,57,4),(41746,59,4),(83492,60,4),(71826,62,4),(25162,64,4),(50324,65,4),(100648,66,4),(21062,70,4),(42124,71,4),(84248,72,4),(74850,74,4),(37258,76,4),(74516,77,4),(35922,79,4),(71844,80,4),(25234,82,4),(50468,83,4),(100936,84,4),(8906,86,4),(17812,87,4),(35624,88,4),(71248,89,4),(22850,91,4),(45700,92,4),(91400,93,4),(103458,95,4),(41238,98,4),(82476,99,4),(67762,101,4),(4278,103,4),(8556,104,4),(17112,105,4),(34224,106,4),(68448,107,4),(11650,109,4),(23300,110,4),(46600,111,4),(93200,112,4),(110658,114,4),(98838,117,4),(35866,120,4),(71732,121,4),(24786,123,4),(49572,124,4),(99144,125,4),(6726,128,4),(13452,129,4),(26904,130,4),(53808,131,4),(107616,132,4),(74502,135,4)]
def Θ6 : List (Nat × Nat × Nat) := [(37281,0,0),(18053,2,0),(13353,5,0),(82577,9,0),(34083,10,0),(5261,12,0),(91265,17,0),(51459,18,0),(74765,20,0),(18459,21,0),(16601,24,0),(1737,27,0),(51721,34,0),(75813,36,0),(20555,37,0),(33369,40,0),(2405,42,0),(22849,48,0),(10339,51,0),(34353,55,0),(6341,57,0),(71841,62,0),(12611,63,0),(70705,67,0),(71761,68,0),(12451,69,0),(68145,73,0),(5219,74,0),(35937,79,0),(12677,81,0),(16717,85,0),(2665,88,0),(39489,94,0),(26885,96,0),(84009,99,0),(36947,100,0),(1179,102,0),(19841,109,0),(27657,112,0),(90185,115,0),(49299,116,0),(66125,118,0),(5669,119,0),(50337,124,0),(70277,126,0),(9483,127,0),(20657,131,0),(34185,134,0),(49801,0,1),(68133,2,1),(5195,3,1),(35169,8,1),(9605,10,1),(22609,14,1),(26691,17,1),(82457,20,1),(33843,21,1),(4301,23,1),(6561,28,1),(78881,33,1),(6693,34,1),(83105,39,1),(35139,40,1),(9485,42,1),(20689,46,1),(34441,49,1),(1203,51,1),(22913,58,1),(52233,61,1),(77861,63,1),(24651,64,1),(66137,67,1),(78977,68,1),(26883,69,1),(83993,72,1),(36915,73,1),(16589,75,1),(1641,78,1),(37217,85,1),(17797,87,1),(11305,90,1),(49809,94,1),(68165,96,1),(5259,97,1),(67673,102,1),(4275,103,1),(5729,108,1),(52257,113,1),(77957,115,1),(24843,116,1),(17677,119,1),(10345,122,1),(34449,126,1),(6725,128,1),(84129,133,1),(37187,134,1),(20809,2,2),(35401,5,2),(10533,7,2),(37457,11,2),(18757,13,2),(18985,16,2),(71873,21,2),(12675,22,2),(71729,26,2),(12387,27,2),(67121,31,2),(3171,32,2),(34209,35,2),(5765,37,2),(53409,42,2),(82565,44,2),(34059,45,2),(5165,47,2),(91145,53,2),(51219,54,2),(73805,56,2),(16539,57,2),(1241,60,2),(27777,67,2),(1325,0,3),(38529,7,3),(23045,9,3),(53289,12,3),(82085,14,3),(33099,15,3),(66649,17,3),(2227,18,3),(11457,24,3),(52241,28,3),(77893,30,3),(24715,31,3),(37193,34,3),(17701,36,3),(10537,39,3),(37521,43,3),(19013,45,3),(21033,48,3),(78017,51,3),(24963,52,3),(68633,55,3),(6195,56,3),(67169,61,3),(3267,62,3),(3123,68,3),(68801,74,3),(6531,75,3),(77921,80,3),(24771,81,3),(67097,84,3),(18981,85,3),(20777,88,3),(35145,91,3),(9509,93,3),(21073,97,3),(37513,100,3),(26755,102,3),(82969,105,3),(34867,106,3),(8397,108,3),(3281,112,3),(78913,118,3),(53889,119,3),(84485,121,3),(37899,122,3),(20525,124,3),(33129,127,3),(1445,129,3),(49545,0,4),(67109,2,4),(3147,3,4),(70337,9,4),(9603,10,4),(22577,14,4),(92225,17,4),(53379,18,4),(82445,20,4),(33819,21,4),(4205,23,4),(3489,28,4),(39457,34,4),(26757,36,4),(82985,39,4),(34899,40,4),(8525,42,4),(5329,46,4),(9379,51,4),(18993,55,4),(20873,58,4),(35913,61,4),(12581,63,4),(70225,67,4),(70801,68,4),(10531,69,4),(37425,73,4),(18629,75,4),(17961,78,4),(12617,81,4),(4453,85,4),(11425,90,4),(51729,94,4),(75845,96,4),(20619,97,4),(33881,100,4),(2139,102,4),(5825,108,4),(55329,113,4),(90245,115,4),(49419,116,4),(66605,118,4),(17933,119,4),(12393,122,4),(67217,126,4),(3363,127,4),(84161,133,4),(37251,134,4)]

def Γ3 (r : Nat) : List (Nat × Nat × Nat) :=
  match r with
  | 0 => Θ5
  | 1 => Θ6
  | _ => []

end P17Glue

namespace P17Glue

open Finset SimpleGraph OMA.R45

/-! Orbit step (r45-a4): an affine automorphism `x ↦ a x + b` of the Paley block moves `M` to a representative. -/

def fA (k : Nat) : Nat := [1, 2, 4, 8, 9, 13, 15, 16].getD (k / 17) 1
def fI (k : Nat) : Nat := [1, 9, 13, 15, 2, 4, 8, 16].getD (k / 17) 1
def θ8 (k x : Nat) : Nat := (fA k * x + k % 17) % 17
def η5 (k v : Nat) : Nat := if v < 7 then v else 7 + θ8 k (v - 7)
def ο3 (k v : Nat) : Nat := if v < 7 then v else 7 + (fI k * (v - 7 + 17 - k % 17)) % 17

def κ2 : Bool :=
  (List.range 136).all (fun k =>
    (List.range 24).all (fun v =>
      decide (η5 k v < 24) && decide (ο3 k v < 24) && (ο3 k (η5 k v) == v) && (η5 k (ο3 k v) == v)) &&
    (List.range 17).all (fun x => decide (θ8 k x < 17) &&
      (List.range 17).all (fun y => α1 (θ8 k x) (θ8 k y) == α1 x y)))

def θ9 : κ2 = true := by decide +kernel

theorem ρ5 (k : Nat) (hk : k < 136) (v : Nat) (hv : v < 24) :
    η5 k v < 24 ∧ ο3 k v < 24 ∧ ο3 k (η5 k v) = v ∧ η5 k (ο3 k v) = v := by
  have h := θ9
  simp only [κ2, List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := (h k hk).1 v hv
  exact ⟨h1, h2, h3, h4⟩

theorem Θ9 (k : Nat) (hk : k < 136) (x : Nat) (hx : x < 17) :
    θ8 k x < 17 ∧ ∀ y, y < 17 → α1 (θ8 k x) (θ8 k y) = α1 x y := by
  have h := θ9
  simp only [κ2, List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at h
  exact (h k hk).2 x hx

def θ4 (k : Nat) (hk : k < 136) : Equiv.Perm (Fin 24) where
  toFun v := ⟨η5 k v.val, (ρ5 k hk v.val v.isLt).1⟩
  invFun v := ⟨ο3 k v.val, (ρ5 k hk v.val v.isLt).2.1⟩
  left_inv v := Fin.ext (ρ5 k hk v.val v.isLt).2.2.1
  right_inv v := Fin.ext (ρ5 k hk v.val v.isLt).2.2.2

theorem α4 (k : Nat) (hk : k < 136) (v : Fin 24) : (θ4 k hk v).val = η5 k v.val := rfl

theorem κ8 (k v : Nat) (hv : v < 7) : η5 k v = v := by simp [η5, hv]
theorem ε0 (k v : Nat) (hv : 7 ≤ v) : η5 k v = 7 + θ8 k (v - 7) := by
  simp [η5, show ¬ v < 7 by omega]

theorem κ9 {G : SimpleGraph (Fin 24)} {M : Finset (Fin 24)} (H : Hyp G M)
    (k : Nat) (hk : k < 136) :
    Hyp (G.comap (θ4 k hk)) (M.map (θ4 k hk).symm.toEmbedding) := by
  apply ξ1 H (θ4 k hk)
  · exact Fin.ext (by rw [α4]; rfl)
  · intro v
    rw [α4]
    by_cases hv : v.val < 7
    · rw [κ8 k _ hv]
    · rw [ε0 k _ (by omega)]; omega
  · intro v
    rw [α4]
    by_cases hv : v.val < 7
    · rw [κ8 k _ hv]
    · rw [ε0 k _ (by omega)]; omega
  · intro v
    rw [α4]
    by_cases hv : v.val < 7
    · rw [κ8 k _ hv]
    · rw [ε0 k _ (by omega)]; omega
  · intro v w hv hw
    rw [α4, α4, ε0 k _ hv, ε0 k _ hw]
    simp only [Nat.add_sub_cancel_left]
    exact (Θ9 k hk (v.val - 7) (by omega)).2 (w.val - 7) (by omega)

/-! The mask of `M`. -/

noncomputable def Ω (M : Finset (Fin 24)) : Nat := ∑ i ∈ M.image (fun v => v.val - 7), 2 ^ i

theorem γ0 (M : Finset (Fin 24)) (i : Nat) :
    (Ω M).testBit i = true ↔ i ∈ M.image (fun v => v.val - 7) := by
  rw [← Nat.mem_bitIndices, ← List.mem_toFinset, Ω, Finset.toFinset_bitIndices_sum_two_pow]

theorem β5 {M : Finset (Fin 24)} (hM : ∀ v ∈ M, 7 ≤ v.val) (v : Fin 24) (hv : 7 ≤ v.val) :
    v ∈ M ↔ (Ω M).testBit (v.val - 7) = true := by
  rw [γ0]
  constructor
  · intro h; exact Finset.mem_image.mpr ⟨v, h, rfl⟩
  · intro h
    obtain ⟨w, hw, hwv⟩ := Finset.mem_image.mp h
    have := hM w hw
    have : w = v := Fin.ext (by omega)
    exact this ▸ hw

theorem ν0 {M : Finset (Fin 24)} (i : Nat) (h : (Ω M).testBit i = true) : i < 17 := by
  rw [γ0] at h
  obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp h
  have := w.isLt
  omega

/-! The decided case split over all masks. -/


def ο4 (m : Nat) : Bool :=
  match (Γ3 (m % 2)).find? (fun e => e.1 == m) with
  | some e => decide (e.2.1 < 136) && decide (e.2.2 < 5) &&
      (List.range 17).all (fun x => m.testBit (θ8 e.2.1 x) == (ξ4.getD e.2.2 0).testBit x)
  | none => false

def τ3 (a0 a1 a2 a3 a4 a5 : Nat) : Nat := 2 ^ a0 + 2 ^ a1 + 2 ^ a2 + 2 ^ a3 + 2 ^ a4 + 2 ^ a5

/-- `x` closes a Paley triangle with two elements of `l`. -/
def η0 (l : List Nat) (x : Nat) : Bool := l.any (fun y => l.any (fun z => α1 y z && α1 y x && α1 z x))

theorem ο5 {l : List Nat} {x : Nat} (h : η0 l x = true) :
    ∃ y ∈ l, ∃ z ∈ l, α1 y z = true ∧ α1 y x = true ∧ α1 z x = true := by
  obtain ⟨y, hy, h1⟩ := List.any_eq_true.mp h
  obtain ⟨z, hz, h2⟩ := List.any_eq_true.mp h1
  simp only [Bool.and_eq_true] at h2
  exact ⟨y, hy, z, hz, h2.1.1, h2.1.2, h2.2⟩

/-- `x` has two neighbours `y < z` in `l`. -/
def Θ7 (l : List Nat) (x : Nat) : Bool := l.any (fun y => l.any (fun z => decide (y < z) && α1 x y && α1 x z))

/-- Every element of `l` has two neighbours in `l`. -/
def ν1 (l : List Nat) : Bool := l.all (Θ7 l)

/-- `l` contains a 4-cycle `a b c d` (`a ≠ c`, `b ≠ d`). -/
def Γ4 (l : List Nat) : Bool :=
  l.any fun a => l.any fun b => α1 a b && (l.any fun c => !(a == c) && (α1 b c &&
    (l.any fun d => !(b == d) && (α1 c d && α1 d a))))

/-- The group of this part. -/
def υ9 (l : List Nat) : Bool := !(ν1 l) && Γ4 l

def ο6 (l : List Nat) (m : Nat) : Bool := !(υ9 l) || ο4 m

theorem τ4 {G : SimpleGraph (Fin 24)} {M : Finset (Fin 24)} (H : Hyp G M) {l : List Nat}
    (hbits : ∀ x ∈ l, (Ω M).testBit x = true) {x : Nat} (hx : x ∈ l) :
    ∃ X : Fin 24, X ∈ M ∧ X.val = 7 + x := by
  have lx : x < 17 := ν0 x (hbits x hx)
  refine ⟨⟨7 + x, by omega⟩, (β5 H.hM _ (by simp)).mpr (by simpa using hbits x hx), rfl⟩

theorem θ0 {G : SimpleGraph (Fin 24)} {M : Finset (Fin 24)} (H : Hyp G M) {l : List Nat}
    (hconv : ∀ i, (Ω M).testBit i = true → i ∈ l) {v : Fin 24} (hv : v ∈ M) : v.val - 7 ∈ l :=
  hconv _ ((β5 H.hM v (H.hM v hv)).mp hv)

theorem η1 {G : SimpleGraph (Fin 24)} {M : Finset (Fin 24)} (H : Hyp G M) {v w : Fin 24}
    (hv : v ∈ M) (hw : w ∈ M) : G.Adj v w ↔ α1 (v.val - 7) (w.val - 7) = true :=
  H.hb v w (H.hM v hv) (H.hM w hw)

theorem ν2 {G : SimpleGraph (Fin 24)} {M : Finset (Fin 24)} (H : Hyp G M) {v w : Fin 24}
    {x y : Nat} (hv : v ∈ M) (hw : w ∈ M) (Ψ : v.val = 7 + x) (ew : w.val = 7 + y)
    (h : α1 x y = true) : G.Adj v w := by
  rw [η1 H hv hw, Ψ, ew]; simpa using h

theorem τ5 {v w : Fin 24} {x y : Nat} (Ψ : v.val = 7 + x) (ew : w.val = 7 + y) (h : x ≠ y) :
    v ≠ w := fun hvw => h (by have := congrArg Fin.val hvw; omega)

theorem τ6 {G : SimpleGraph (Fin 24)} {M : Finset (Fin 24)} (H : Hyp G M) {v w : Fin 24}
    (hv : v ∈ M) (hw : w ∈ M) (h : v ≠ w) : v.val - 7 ≠ w.val - 7 := by
  intro e; apply h; have := H.hM v hv; have := H.hM w hw; exact Fin.ext (by omega)

/-- Increasing 6-tuples with smallest element `a0`, pruned at the first Paley triangle. -/
def β0 (a0 : Nat) : Bool :=
  (List.range' (a0 + 1) (16 - a0)).all fun a1 =>
  (List.range' (a1 + 1) (16 - a1)).all fun a2 => η0 [a0, a1] a2 ||
  (List.range' (a2 + 1) (16 - a2)).all fun a3 => η0 [a0, a1, a2] a3 ||
  (List.range' (a3 + 1) (16 - a3)).all fun a4 => η0 [a0, a1, a2, a3] a4 ||
  (List.range' (a4 + 1) (16 - a4)).all fun a5 => η0 [a0, a1, a2, a3, a4] a5 ||
    ο6 [a0, a1, a2, a3, a4, a5] (τ3 a0 a1 a2 a3 a4 a5)

def Γ5 : β0 0 = true := by decide +kernel
def Γ6 : β0 1 = true := by decide +kernel
def Γ7 : β0 2 = true := by decide +kernel
def Γ8 : β0 3 = true := by decide +kernel
def Γ9 : β0 4 = true := by decide +kernel
def Δ0 : β0 5 = true := by decide +kernel
def Δ1 : β0 6 = true := by decide +kernel
def Δ2 : β0 7 = true := by decide +kernel
def Δ3 : β0 8 = true := by decide +kernel
def Δ4 : β0 9 = true := by decide +kernel
def Δ5 : β0 10 = true := by decide +kernel
def Δ6 : β0 11 = true := by decide +kernel
def Δ7 : β0 12 = true := by decide +kernel
def Δ8 : β0 13 = true := by decide +kernel
def Δ9 : β0 14 = true := by decide +kernel
def Θ0 : β0 15 = true := by decide +kernel
def Θ1 : β0 16 = true := by decide +kernel

theorem ψ0 (a0 : Nat) (h : a0 < 17) : β0 a0 = true := by
  interval_cases a0
  exacts [Γ5, Γ6, Γ7, Γ8, Γ9, Δ0, Δ1, Δ2, Δ3, Δ4, Δ5, Δ6, Δ7, Δ8, Δ9, Θ0, Θ1]

theorem ρ6 (P : Nat → Prop)
    (hP : ∀ x y z, P x → P y → P z → α1 x y = true → α1 x z = true → α1 y z = true → False)
    (a0 a1 a2 a3 a4 a5 : Nat) (h1 : a0 < a1) (h2 : a1 < a2) (h3 : a2 < a3)
    (h4 : a3 < a4) (h5 : a4 < a5) (h6 : a5 < 17)
    (p0 : P a0) (p1 : P a1) (p2 : P a2) (p3 : P a3) (p4 : P a4) (p5 : P a5) :
    ο6 [a0, a1, a2, a3, a4, a5] (τ3 a0 a1 a2 a3 a4 a5) = true := by
  have tri : ∀ (l : List Nat) (x : Nat), (∀ y ∈ l, P y) → P x → η0 l x = true → False := by
    intro l x hl hx ht
    obtain ⟨y, hy, z, hz, hyz, hyx, hzx⟩ := ο5 ht
    exact hP y z x (hl y hy) (hl z hz) hx hyz hyx hzx
  have h := ψ0 a0 (by omega)
  simp only [β0, List.all_eq_true, List.mem_range'_1, Bool.or_eq_true] at h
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

theorem ρ7 {M : Finset (Fin 24)} (hM : ∀ v ∈ M, 7 ≤ v.val) (hc : M.card = 6) :
    ∃ a0 a1 a2 a3 a4 a5 : Nat, a0 < a1 ∧ a1 < a2 ∧ a2 < a3 ∧ a3 < a4 ∧ a4 < a5 ∧
      a5 < 17 ∧ Ω M = τ3 a0 a1 a2 a3 a4 a5 ∧
      (∀ x ∈ [a0, a1, a2, a3, a4, a5], (Ω M).testBit x = true) ∧
      (∀ i, (Ω M).testBit i = true → i ∈ [a0, a1, a2, a3, a4, a5]) := by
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
  have hmask : Ω M = ((N.sort).map (fun i => 2 ^ i)).sum := by
    rw [← List.sum_toFinset _ hpw.nodup, ht]
    rfl
  have hmem : ∀ i ∈ N.sort, i < 17 := fun i hi => hlt i ((Finset.mem_sort _).mp hi)
  have hbit : ∀ i ∈ N.sort, (Ω M).testBit i = true :=
    fun i hi => (γ0 M i).mpr ((Finset.mem_sort _).mp hi)
  have hconv : ∀ i, (Ω M).testBit i = true → i ∈ N.sort :=
    fun i h => (Finset.mem_sort _).mpr ((γ0 M i).mp h)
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
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, τ3]
    ring

/-- Some affine automorphism maps `M` to a representative. -/
theorem ρ8 {G : SimpleGraph (Fin 24)} {M : Finset (Fin 24)} (H : Hyp G M)
    (hsplit : ¬ (∀ x ∈ M, ∃ y ∈ M, ∃ z ∈ M, y ≠ z ∧ G.Adj x y ∧ G.Adj x z)) (hsplit2 : (∃ a ∈ M, ∃ b ∈ M, ∃ c ∈ M, ∃ d ∈ M, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a)) :
    ∃ k, ∃ hk : k < 136, ∃ j, j < 5 ∧
      ∀ x, x < 17 → (Ω M).testBit (θ8 k x) = (ξ4.getD j 0).testBit x := by
  obtain ⟨a0, a1, a2, a3, a4, a5, h1, h2, h3, h4, h5, h6, hm, hbits, hconv⟩ := ρ7 H.hM H.hc
  have hP : ∀ x y z, (Ω M).testBit x = true → (Ω M).testBit y = true →
      (Ω M).testBit z = true → α1 x y = true → α1 x z = true → α1 y z = true → False := by
    intro x y z hx hy hz pxy pxz pyz
    have lx := ν0 x hx; have ly := ν0 y hy; have lz := ν0 z hz
    let X : Fin 24 := ⟨7 + x, by omega⟩
    let Y : Fin 24 := ⟨7 + y, by omega⟩
    let Z : Fin 24 := ⟨7 + z, by omega⟩
    have mX : X ∈ M := (β5 H.hM X (by simp [X])).mpr (by simpa [X] using hx)
    have mY : Y ∈ M := (β5 H.hM Y (by simp [Y])).mpr (by simpa [Y] using hy)
    have mZ : Z ∈ M := (β5 H.hM Z (by simp [Z])).mpr (by simpa [Z] using hz)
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
  have ho := ρ6 (fun x => (Ω M).testBit x = true) hP a0 a1 a2 a3 a4 a5
    h1 h2 h3 h4 h5 h6 (hbits a0 (by simp)) (hbits a1 (by simp)) (hbits a2 (by simp))
    (hbits a3 (by simp)) (hbits a4 (by simp)) (hbits a5 (by simp))
  have hg1 : ν1 [a0, a1, a2, a3, a4, a5] = false := by
    rcases hsp : ν1 [a0, a1, a2, a3, a4, a5] with _ | _
    · rfl
    · exfalso
      apply hsplit
      intro x hx
      have xl := θ0 H hconv hx
      unfold ν1 at hsp
      have hnb := (List.all_eq_true.mp hsp) (x.val - 7) xl
      unfold Θ7 at hnb
      obtain ⟨y, hy, h1⟩ := List.any_eq_true.mp hnb
      obtain ⟨z, hz, h2⟩ := List.any_eq_true.mp h1
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      obtain ⟨⟨hyz, pxy⟩, pxz⟩ := h2
      obtain ⟨Y, mY, eY⟩ := τ4 H hbits hy
      obtain ⟨Z, mZ, eZ⟩ := τ4 H hbits hz
      have ex : x.val = 7 + (x.val - 7) := by have := H.hM x hx; omega
      exact ⟨Y, mY, Z, mZ, τ5 eY eZ (by omega), ν2 H hx mY ex eY pxy,
        ν2 H hx mZ ex eZ pxz⟩
  have hg2 : Γ4 [a0, a1, a2, a3, a4, a5] = true := by
    obtain ⟨A, mA, B, mB, C, mC, D, mD, hAC, hBD, aAB, aBC, aCD, aDA⟩ := hsplit2
    simp only [Γ4, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne]
    exact ⟨_, θ0 H hconv mA, _, θ0 H hconv mB, (η1 H mA mB).mp aAB,
      _, θ0 H hconv mC, τ6 H mA mC hAC, (η1 H mB mC).mp aBC,
      _, θ0 H hconv mD, τ6 H mB mD hBD, (η1 H mC mD).mp aCD, (η1 H mD mA).mp aDA⟩
  have hgrp : υ9 [a0, a1, a2, a3, a4, a5] = true := by
    simp [υ9, hg1, hg2]
  have hside : ο4 (τ3 a0 a1 a2 a3 a4 a5) = true := by
    unfold ο6 at ho
    simp only [Bool.or_eq_true] at ho
    rcases ho with hs | hs
    · simp [hgrp] at hs
    · exact hs
  rw [← hm] at hside
  unfold ο4 at hside
  split at hside
  · rename_i e _
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, beq_iff_eq] at hside
    exact ⟨e.2.1, hside.1.1, e.2.2, hside.1.2, hside.2⟩
  · cases hside

/-- After the orbit step `M` is exactly the representative `r`. -/
theorem ρ9 {G : SimpleGraph (Fin 24)} {M : Finset (Fin 24)} (H : Hyp G M)
    (hsplit : ¬ (∀ x ∈ M, ∃ y ∈ M, ∃ z ∈ M, y ≠ z ∧ G.Adj x y ∧ G.Adj x z)) (hsplit2 : (∃ a ∈ M, ∃ b ∈ M, ∃ c ∈ M, ∃ d ∈ M, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a)) :
    ∃ j, j < 5 ∧ ∃ G' M', Hyp G' M' ∧
      ∀ v : Fin 24, v ∈ M' ↔ 7 ≤ v.val ∧ (ξ4.getD j 0).testBit (v.val - 7) = true := by
  obtain ⟨k, hk, j, hj, hfix⟩ := ρ8 H hsplit hsplit2
  refine ⟨j, hj, _, _, κ9 H k hk, ?_⟩
  intro v
  rw [Finset.mem_map_equiv, Equiv.symm_symm]
  by_cases hv : 7 ≤ v.val
  · have h7 : 7 ≤ (θ4 k hk v).val := by rw [α4, ε0 k _ hv]; omega
    rw [β5 H.hM _ h7, α4, ε0 k _ hv, Nat.add_sub_cancel_left,
      hfix (v.val - 7) (by omega)]
    simp [hv]
  · have hlo : θ4 k hk v = v := Fin.ext (by rw [α4, κ8 k _ (by omega)])
    rw [hlo]
    constructor
    · intro h; exact absurd (H.hM _ h) hv
    · intro h; exact absurd h.1 hv


end P17Glue

namespace P17Glue

open Finset SimpleGraph OMA.R45

theorem θ1 (m : Nat)
    (htm : ∀ v, v < 24 → (Tm m).testBit v = true → v < 4 ∨ (7 ≤ v ∧ m.testBit (v - 7) = true))
    (hrm : ∀ v, v < 24 → (Rm m).testBit v = true → 4 ≤ v ∧ ¬ (7 ≤ v ∧ m.testBit (v - 7) = true))
    {G : SimpleGraph (Fin 24)} {M : Finset (Fin 24)} (H : Hyp G M)
    (hrep : ∀ v : Fin 24, v ∈ M ↔ 7 ≤ v.val ∧ m.testBit (v.val - 7) = true)
    (hs : α2 G 1 2 ∧ α2 G 2 3 ∧ α2 G 4 5 ∧ α2 G 5 6)
    (d3 d4r d4k d5 : List Nat) (hd : δ3 m d3 d4r d4k d5 = true) {steps fuel fm : Nat}
    {chunks : List Nat}
    (cert : α9 12 12 4095 255 steps fuel (γ6 fm d3 d4r d4k d5) (γ7 d3 d4r d4k d5)
      chunks = true) : False := by
  have memT : ∀ v : Fin 24, (Tm m).testBit v.val = true → v.val < 4 ∨ v ∈ M := by
    intro v hv
    rcases htm v.val v.isLt hv with h | h
    · exact Or.inl h
    · exact Or.inr ((hrep v).mpr h)
  apply Θ8 m d3 d4r d4k d5 G H.hK H.hI H.h0 (τ1 H.hb) _ _ hs hd cert
  · intro S hS
    apply H.tri S
    intro v hv
    exact memT v (hS v hv)
  · intro S hS
    apply H.ind S
    intro v hv
    obtain ⟨h3, hn⟩ := hrm v.val v.isLt (hS v hv)
    exact ⟨h3, fun hm => hn ((hrep v).mp hm)⟩


-- params: depth 12 tokBits 12 tokMask 4095 perChunkM1 255 steps 1469 chainFuel 72 nfixed 1179
def β1 : Nat := 0x8088ab00000000000000000000000000000000000000000000000000000000000003360000000000000000000000000000000000000000000000000000000002000abc00000000000000000000000000000000000000000000000000000000000001380003fffffffffffffffffffffffffffffffffff
def τ : List Nat := [0x7,0xb,0xd,0x8082,0x400082,0x5002,0xc002,0x404002,0x8084,0x400084,0x5004,0xc004,0x404004,0x88004,0x8088,0x400088,0x5008,0xc008,0x404008,0x88008]
def ε : List Nat := [0x170,0x930,0x40130,0x100230,0x200230,0x10430,0x20430,0x200430,0x20830,0x240030,0x840030,0x950,0x40150,0x100150,0x100250,0x200250,0x10450,0x20450,0x200450,0x200850,0x820050,0x240050,0x40910,0x42110,0x102110,0x210210,0x810210,0x900210,0x12410,0x102410,0x210410,0x120410,0x210810,0x810810,0x820810,0x240810,0x840810,0x812010,0x842010,0x902010,0x920010,0x960,0x40160,0x100160,0x10260,0x100260,0x200260,0x20460,0x200460,0x240060,0x40920,0x42120,0x102120,0x210220,0x810220,0x900220,0x12420,0x102420,0x210420,0x120420,0x210820,0x810820,0x820820,0x240820,0x840820,0x812020,0x842020,0x902020,0x920020,0x40940,0x42140,0x102140,0x210240,0x810240,0x900240,0x12440,0x102440,0x210440,0x120440,0x210840,0x810840,0x820840,0x240840,0x840840,0x812040,0x842040,0x902040,0x920040]
def η : List Nat := [0x33,0x53,0x35,0x55,0x65,0x39,0x59,0x69,0x71,0x892,0x10092,0x100092,0x800092,0x1442,0x30042,0xa0042,0x382,0x10182,0x800182,0xa82,0x100882,0x702,0x20302,0x1502,0x800502,0x1c02,0x80c02,0x40034,0x40054,0x294,0x894,0x10094,0x100094,0x800094,0x314,0x40214,0x1414,0x40414,0x800414,0x80814,0x22014,0x202014,0x14014,0x804014,0xa0014,0x324,0x10124,0x800124,0xa24,0x40224,0x1424,0x40424,0x800424,0x100824,0x3024,0x50024,0x110024,0x300024,0x500024,0x40444,0x3044,0xa044,0x22044,0x202044,0x402044,0x30044,0x60044,0xa0044,0x140044,0x384,0x10184,0x800184,0xa84,0x100884,0x110084,0x704,0x20304,0x1504,0x800504,0x201104,0x30104,0x220104,0xa00104,0x40604,0x402204,0x60204,0x440204,0x1c04,0x80c04,0x44404,0x804404,0xc0404,0x880404,0x101804,0xa804,0x180804,0x203004,0x301004,0x2a004,0x222004,0x602004,0xe0004,0x2a0004,0x1c0004,0x540004,0x380004,0x700004,0x318,0xa18,0x2218,0x40218,0x1418,0x40418,0x80818,0x11018,0x6018,0x14018,0x44018,0x804018,0xa0018,0x140018,0x300018,0x328,0x10128,0x800128,0xa28,0x40228,0x400228,0x40428,0x100828,0x22028,0x202028,0x402028,0x110028,0xa0028,0x140028,0x300028,0x500028,0x1448,0x80848,0x3048,0x11048,0xa048,0x22048,0x202048,0x804048,0x50048,0xa0048,0x140048,0x440048,0x300048,0x708,0x20308,0x1508,0x800508,0x201108,0x30108,0x220108,0xa00108,0x40608,0x440208,0x1c08,0x80c08,0x44408,0xc0408,0x3808,0x101808,0xa808,0x180808,0x203008,0x301008,0x602008,0x38008,0xe0008,0x2a0008,0x1c0008,0x380008,0xa80008,0x700008,0xe00008,0x800070,0x100b0,0x8000b0,0x800130,0xa30,0x2230,0x40230,0xc30,0x4430,0x800430,0x2830,0x100830,0x202030,0x14030,0x804030,0x808030,0x30030,0x50030,0x110030,0x140030,0x880030,0x300030,0xa00030,0xc00030,0x40250,0x40450,0x800450,0x2850,0x80850,0x100850,0x3050,0x11050,0x22050,0x202050,0x14050,0x44050,0x804050,0x808050,0x30050,0x50050,0x110050,0x140050,0x880050,0x300050,0xa00050,0x10190,0x800190,0xa90,0x8890,0x100890,0x18090,0x808090,0x110090,0xc00090,0x20310,0x800510,0x11110,0x201110,0x30110,0xa00110,0xe10,0x40610,0x2a10,0x22210,0x402210,0x60210,0x440210,0x1c10,0x80c10,0x5410,0x44410,0x804410,0xc0410,0x880410,0x3810,0x101810,0xa810,0x88810,0x180810,0x203010,0x15010,0x111010,0x301010,0xe010,0x406010,0x2a010,0x222010,0x602010,0x1c010,0x80c010,0x54010,0xc04010,0x38010,0x888010,0x70010,0x150010,0xe0010,0x2a0010,0x1c0010,0x380010,0xa80010,0x700010,0xe00010,0x360,0x10160,0xa60,0x2260,0x40260,0x400260,0xc60,0x800460,0x2860,0x100860,0x6060,0x202060,0x402060,0x14060,0x804060,0x808060,0x30060,0x110060,0x140060,0x300060,0x500060,0xa00060,0xc00060,0x3a0,0x8001a0,0xaa0,0x1008a0,0x180a0,0x8080a0,0x1100a0,0xc000a0,0x720,0x20320,0x800520,0x201120,0x30120,0xa00120,0xe20,0x40620,0x2a20,0x22220,0x1c20,0x804420,0xc0420,0x880420,0x3820,0xa820,0x180820,0x203020,0x111020,0x301020,0x406020,0x2a020,0x222020,0x602020,0x1c020,0x80c020,0x54020,0xc04020,0x888020,0x70020,0x150020,0x1c0020,0x540020,0x380020,0xa80020,0x700020,0xe00020,0x101c0,0x1008c0,0x8080c0,0xc000c0,0x800540,0x11140,0x201140,0x30140,0x220140,0xa00140,0x40640,0x2a40,0x22240,0x402240,0x60240,0x440240,0x1c40,0x80c40,0x44440,0x804440,0x880440,0x3840,0x101840,0xa840,0x180840,0x7040,0x203040,0x301040,0xe040,0x406040,0x2a040,0x222040,0x602040,0x80c040,0x54040,0x444040,0xc04040,0x38040,0x888040,0x70040,0x150040,0x2a0040,0x1c0040,0x540040,0x380040,0xa80040,0x700040,0xe00040]
def υ : List Nat := [0x408e,0x820e,0x40800e,0x408026,0x4c6,0x40c6,0x20486,0x24086,0x84086,0x408106,0x801206,0x108206,0x810206,0x408406,0x410406,0x410806,0x810806,0x409006,0x490006,0x408112,0x108212,0x408412,0x410812,0x409012,0x4942,0x108242,0x411c,0x421c,0x841c,0x1041c,0x901c,0x40ac,0x200ac,0x800ac,0x2000ac,0x812c,0x10012c,0x40012c,0x4cc,0x10cc,0x40cc,0x800cc,0x94c,0x814c,0x1084c,0x248c,0x2048c,0x20048c,0x2108c,0x4108c,0x4208c,0x8208c,0x2408c,0x8408c,0x20408c,0x24008c,0x490c,0x4210c,0x10410c,0x4810c,0x10810c,0x40810c,0x80120c,0x10420c,0x20420c,0x81020c,0x90020c,0x4900c,0x40900c,0x84100c,0x9200c,0x81200c,0x24800c,0x200b4,0x800b4,0x2000b4,0x8134,0x9034,0x420034,0x10d4,0x200d4,0x800d4,0x2000d4,0x4154,0x8154,0x8454,0x9054,0x208054,0x20494,0x21094,0x24094,0x84094,0x204094,0x4914,0x84114,0x104114,0x48114,0x108114,0x408114,0x480114,0x9214,0x84214,0x204214,0x208214,0x208414,0x408414,0x410414,0x24814,0x49014,0x409014,0x421014,0x490014,0x4e4,0x10e4,0x200e4,0x800e4,0x2000e4,0x24a4,0x204a4,0x2004a4,0x210a4,0x410a4,0x810a4,0x420a4,0x820a4,0x240a4,0x840a4,0x2040a4,0x2400a4,0x4924,0x400924,0x84124,0x104124,0x108124,0x408124,0x480124,0x9224,0x208224,0x410424,0x420424,0x410824,0x409024,0x421024,0x481024,0x204c4,0x2004c4,0x210c4,0x410c4,0x810c4,0x240c4,0x840c4,0x2040c4,0x2400c4,0x4944,0x400944,0x104144,0x48144,0x108144,0x408144,0x480144,0x9244,0x104244,0x108244,0x208244,0x90244,0x208444,0x410444,0x420444,0x410844,0x420844,0x124044,0x490044,0x8138,0x9038,0x480038,0x4d8,0x10d8,0x40d8,0x200d8,0x800d8,0x2000d8,0x8158,0x9058,0x20498,0x200498,0x21098,0x41098,0x81098,0x42098,0x82098,0x24098,0x84098,0x204098,0x240098,0x4918,0x84118,0x104118,0x108118,0x408118,0x480118,0x84218,0x108218,0x208218,0x420418,0x24818,0x204818,0x420818,0x409018,0x421018,0x481018,0x124018,0x248018,0x4e8,0x10e8,0x40e8,0x200e8,0x800e8,0x2000e8,0x24a8,0x204a8,0x2004a8,0x210a8,0x810a8,0x240a8,0x840a8,0x2040a8,0x2400a8,0x400928,0x104128,0x48128,0x108128,0x480128,0x104228,0x208228,0x420828,0x409028,0x204c8,0x2004c8,0x210c8,0x410c8,0x810c8,0x240c8,0x840c8,0x2040c8,0x2400c8,0x4948,0x400948,0x104148,0x48148,0x108148,0x408148,0x480148,0x9248,0x104248,0x204248,0x108248,0x208248,0x108448,0x408448,0x410448,0x410848,0x409048,0x481048,0x124048,0x248048,0x10f0,0x24b0,0x210b0,0x410b0,0x810b0,0x240b0,0x840b0,0x2040b0,0x84130,0x108130,0x408130,0x480130,0x9230,0x81230,0x408430,0x49030,0x409030,0x421030,0x481030,0x210d0,0x410d0,0x810d0,0x2040d0,0x400950,0x84150,0x108150,0x408150,0x480150,0x9250,0x81250,0x208450,0x408450,0x409050,0x481050,0x204e0,0x210e0,0x410e0,0x810e0,0x820e0,0x840e0,0x2040e0,0x2400e0,0x84160,0x480160,0x9260,0x81260,0x84260,0x409060,0x481060]
def α5 : List Nat := [
0x3c07d0840e10e100003c0600670e00e000003207d0830df0df00002907d0820de0de0000290600650dd0dd0000310520590dc0dc00002805f0650db0db0000130520550da0da00001302802b0d90d900005107b0860d80d800002707b0820d70d700002705e0650d60d60000110500550d50d500001103903e0d40d400000803903c0d30d30000670d20d20000830d10d10000600d00d000005f0cf0cf0000310ce0ce0000280cd0cd00005e0cc0cc0000510cb0cb0000500ca0ca0000390c90c90000080c80c80000840c70c70000670c60c60000320c50c500005f0c40c40000310c30c30000280c20c200005e0c10c10000510c00c00000390bf0bf0000080be0be00004b0bc0bc0000710bb0bb0000240ba0ba00001b0b90b900006a0b80b800001d0b70b700004b0b60b60000710b50b50000240b40b400001b0b30b300006a0b20b200001d0b10b10000710b00b00000240af0af00001b0ae0ae00006a0ad0ad00001d0ac0ac00008a08b0ab0ab00008908b0aa0aa00008908a0a90a9,
0x6710f10f00003207d08310e10e00002907d08210d10d00002906006510c06500003105205910b10b00002805f06510a10a00001305205510910900001302802b10810800005107b08610710700002707b08210610600002705e06510510500001105005510410400001103903e10310300000803903c10210200005908308610110100005507f08610010000003e07f0840ff0ff00002b07f0820fe0fe00003c07d0840fd0fd00003c0600670fc0fc00003207d0830fb0fb00002907d0820fa0fa0000290600650f90f90000310520590f80f800002805f0650f70f70000130520550f60f600001302802b0f50f500005107b0860f40f400002707b0820f30f300002705e0650f20f20000110500550f10f100001103903e0f00f000000803903c0ef0ef0000670ee0ee00005f0ed0ed0000310ec0ec00005e0eb0eb0000510ea0ea0000270e90e90000500e80e80000390e70e70000080e60e60000590830860e50e500005507f0860e40e400003e07f0840e30e300002b07f0820e20e2000,
0x7a14414400002614314300000314214200004d14114100008014014000002c13f13f00006213e13e00003413d13d00004713c13c00007c13b13b00003b13a13a00000e13913900003a13813800000313713700007913613600004f13513500002513413400000713313300000213213200000a04604712f12f00000a00e00f12e12e00000507a07c12d12d00000500c00e12c12c00000302f03012b12b00000300500612a12a00000704f05312912900000200700912812800000107907a12712700000102502612612600000100200312512500004d12412400003712312300000e12212200007912112100004f12012000002511f11f00000711e11e00008c08d08e11d08e00008b08d08e11c11c00008b08c08e11b11b00008b08c08d11a11a00008a08d08e11911900008a08c08e11811800008a08c08d11711700008908c08e11611600008908c08d11511500005908308611408300005507f08611305500003e07f08411211200002b07f08211111100003c07d08411003c00003c060,
0x6917617600001506106217517500004705305b17417400001402102317317300000f05305417217200004607c08517117100003b04604e17017000001907c08016f16f00001903b03f16e16e00000a04604716d16d00000a00e00f16c16c00003a06c07516b16b00003003a04216a16a00001206c07016916900000603a03b16816800005d07a08716716700002f05d06616616600002602f03716516500000c05d06116416400000507a07c16316300000500c00e16216200000302f03016116100000300500616016000002504f05815f15f00000704f05315e15e00000200700915d15d00000107907a15c15c00000102502615b15b00000100200315a15a00005a15915900004d15815800004215715700003715615600007015515500006215415400003415315300002315215200001515115100003b15015000007714f14f00006914e14e00005814d14d00004114c14c00001514b14b00005314a14a00007c14914900003b14814800000e14714700003a146146000009145145000,
0x507a07c1af1af00000500c00e1ae1ae00000302f0301ad1ad0000030050061ac1ac0000691ab1ab0000751aa1aa00005a1a91a900004d1a81a80000411a71a70000801a61a60000621a51a50000341a41a40000231a31a300002a1a21a20000151a11a10000471a01a000000e19f19f00007719e19e00006919d19d00005a19c19c00004d19b19b00005819a19a00007019919900006219819800003419719700005319619600003b19519500006c19419400003a19319300000919219200007a19119100002619019000000318f18f00006918e18e00005a18d18d00004d18c18c00008018b18b00003f18a18a00002c18918900001c18818800002a18718700004718618600003b18518500000e18418400003a18318300001218218200000918118100000318018000006907707817f17f00005b06806917e17e00005a07507717d17d00004e05a05b17c17c00004d06606817b17b00004204d04e17a17a000062070078179179000034062066178178000023034036177177000054061,
0x1e400007c1e31e300003b1e21e200003a1e11e10000881e01e00000871df1df0000691de1de0000851dd1dd00005a1dc1dc0000581db1db0000411da1da0000371d91d90000811d81d80000801d71d700002c1d61d60000621d51d50000531d41d40000141d31d300007c1d21d20000191d11d100000a1d01d000003a1cf1cf0000121ce1ce0000091cd1cd00007a1cc1cc0000791cb1cb0000251ca1ca0000780870881c81c80000690770781c71c70000680850871c61c600005b0680691c51c500004e05a05b1c41c400004d0660681c31c300004204d04e1c21c200002d0360371c11c10000620700781c01c00000540610691bf1bf0000150610621be1be00004705305b1bd1bd0000140210231bc1bc00000f0530541bb1bb00000f0140151ba1ba00003b04604e1b91b900001903b03f1b81b800000a0460471b71b700000a00e00f1b61b600003a06c0751b51b500000603a03b1b41b400005d07a0871b31b300002f05d0661b21b200002602f0371b11b100000c05d0611b01b0000,
0xf05305421421400000f01401521321300004607c08521221200003b04604e21121100001907c08021021000001903b03f20f20f00000e01901b20e20e00000a04604720d20d00000a00e00f20c20c00003a06c07520b20b00003003a04220a20a00001206c07020920900001203003420820800000901201420720700000603a03b20620600000600900a20520500005d07a08720420400002602f03720320300000c05d06120220200000c02602a20120100000507a07c20020000000302f0301ff1ff00006a0790881fe1fe00002504f0581fd1fd00001d0790811fc1fc00001d02502d1fb1fb00000704f0531fa1fa00000701d0211f91f90000020070091f81f800000107907a1f71f70000010250261f61f60000871f51f50000691f41f40000851f31f300005a1f21f20000581f11f10000411f01f00000371ef1ef0000811ee1ee0000801ed1ed00003f1ec1ec00002c1eb1eb0000621ea1ea0000341e91e900002a1e81e80000151e71e70000531e61e60000471e51e50000141e4,
0x24700008824624600008724524500007724424400006924324300005a24224200005824124100003724024000008123f23f00008023e23e00002c23d23d00007023c23c00006223b23b00001c23a23a00005323923900001423823800007c23723700000a23623600006c23523500003a23423400001223323300000923223200002623123100000323023000007808708822f22f00006907707822e22e00006808508722d22d00005b06806922c22c00004e05a05b22b22b00004d06606822a22a00004204d04e22922900004105805a22822800003704104222722700004b08108522622600002d03603722522500007108008822422400002c03f04122322300002408008122222200002402c02d22122100006207007822022000003406206621f21f00002303403621e21e00001c07007121d21d00001c02302421c21c00005406106921b21b00002a05405821a21a00001b02a02c21921900001506106221821800004705305b21721700002104704b216216000014021023215215000,
0x6808508727127100005b06806927027000005a07507726f26f00004e05a05b26e26e00004105805a26d26d00003704104226c26c00004b08108526b26b00007108008826a26a00002c03f04126926900002408008126826800002402c02d26726700006207007826626600003406206626526500002303403626426400001c07007126326300005406106926226200002a05405826126100001506106226026000004705305b25f25f00001402102325e25e00000f01401525d25d00004607c08525c25c00003b04604e25b25b00001907c08025a25a00000a00e00f25925900001203003425825800000901201425725700000603a03b25625600000600900a25525500005d07a08725425400002602f03725325300000c05d06125225200000507a07c25125100000302f03025025000000300500624f24f00006a07908824e24e00002504f05824d24d00001d07908124c24c00001d02502d24b24b00000704f05324a24a00000200700924924900000107907a248248000001002003247,
0x5a29c29c00003704104229b29b00004b08108529a04b00002d03603729903600007108008829808000003f07107529729700002c03f04129602c00002408008129529500006207007829407000003406206629329300002303403629229200001c07007129101c00001c02302429029000005406106928f05400001506106228e01500001501b01c28d28d00004705305b28c04700001402102328b28b00000f05305428a00f00000f01401528928900004607c08528804600001907c08028701900001903b03f28628600000a04604728500a00000a00e00f28400e00003a06c07528328300003003a04228228200001206c07028128100001203003428028000000901201427f27f00000603a03b27e27e00005d07a08727d27d00002f05d06627c02f00002602f03727b02600000c05d06127a27a00000c02602a27902a00000507a07c27800500006a07908827727700001d07908127601d00000704f05327504f000001025026274274000078087088273273000069077078272272000,
0x2c62c60000ab0432c52c50000ab02e2c42c40000ab0162c32c30000ab0222c22c20000ab0282c12c10000ab0202c02c00000ab0182bf2bf0000ab0172be2be00001f0510572bd2bd00000801701a2bc2bc00002206f0722bb2bb00002906e0732ba2ba00002006d0722b92b900001f0510572b82b800001e06b0722b72b70000a904c0730762b60a90000a902206f0722b52b50000a902907d0822b407d0000a902906e0732b32b30000a902806d0732b22b20000a902006d0722b12b10000a902707b0822b02b00000a901f0510572af2af0000a900d07b07e2ae2ae0000a901e06b0722ad2ad0000a901604304a2ac2ac0000a901602e0352ab2ab0000a900402e0312aa2aa0000a90162a92a90000a90042a82a80000a90722a72a70000a90aa0ab0722a62a60000a90aa0ab01f2a52a50000a90aa0ab0162a42a40000780870882a30870000690770782a20770000680850872a108500005b0680692a02a000005a07507729f07500004e05a05b29e04e00004d06606829d066000041058,
0x432ee2ee00002e2ed2ed0000ab0400640672ec2ec0000ab02b07f0822eb07f0000ab02b04904c2ea2ea0000ab03d07e0842e907e0000ab02206f0722e82e80000ab02203d0402e72e70000ab05107b0862e607b0000ab02707b0822e52e50000ab01805e0632e42e40000ab0180510562e32e30000ab00d07b07e2e22e20000ab01e06b0722e12e10000ab01e0500572e02e00000ab01e0390402df2df0000ab0170500562de2de0000ab01103903e2dd0110000ab00801701a2dc2dc0000ab03805c0672db2db0000ab01605c0632da2da0000ab01604304a2d92d90000ab01602e0352d82d80000ab0100430492d72d70000ab01003803e2d62d60000ab00b03803d2d52d50000ab00b02e0332d42d40000ab00405c05f2d32d30000ab00402e0312d22d20000ab0040100132d12d10000ab0292d02d00000ab01e2cf2cf0000ab0082ce2ce0000ab0432cd2cd0000ab0162cc2cc0000ab00b2cb2cb0000ab0042ca2ca0000ab06b2c92c90000ab0502c82c80000ab01e2c72c70000ab05c,
0x3e31f31f00000b04304831e31e00000b03803d31d31d00000b02e03331c31c00000405c05f31b31b00000402e03131a31a00000401001331931900005c31831800004331731700002e31631600000b31531500000431431400004c07307631331300003306f07431231200002206f07231131100002203d04031031000001a03203530f30f00002806d07330e30e00002006d07230d30d00002005f06430c30c00001f05e06430b30b00001805e06330a30a00001804504a30930900000d01f02230830800004406b07630730700001e06b07230630600001e05005730530500001e03904030430400001705005630330300001704404a30230200000801701a30130100001605c06330030000001604304a2ff2ff00001602e0352fe2fe00000b02e0332fd2fd00000402e0312fc2fc0000642fb2fb0000222fa2fa0000202f92f900001e2f82f80000172f72f700005c2f62f60000432f52f500002e2f42f400000b2f32f30000742f22f20000222f12f100001e2f02f000005c2ef2ef000,
0x34a00002005f06434934900002704504c34834800001f05e06434734700001f05105734634600001805105634534500000d01f02234434400004406b07634334300001e06b07234234200001e05005734134100001e03904034034000001705005633f33f00000806b06e33e33e00000801701a33d33d00003805c06733c33c00001605c06333b33b00001604304a33a33a00001602e03533933900000b04304833833800000b03803d33733700000b02e03333633600000405c05f33533500000402e03133433400004806f07633333300003306f07433233200002206f07233133100002906e07333033000003106d07432f32f00002806d07332e32e00001f05e06432d32d00000d01f02232c32c00004406b07632b32b00001e06b07232a32a00001e05005732932900001705005632832800001704404a32732700000806b06e32632600000801701a32532500003805c06732432400001605c06332332300001604304a32232200001602e035321321000010043049320320000010038,
0x437837800004006406737737700003505605937637600004806f07637537500003306f07437437400002206f07237337300003206e07437237200001a06006337137100001a03203537037000003106d07436f36f00001f05e06436e36e00001f05105736d36d00001804504a36c36c00004406b07636b36b00001e06b07236a36a00001e05005736936900001705005636836800001704404a36736700000801701a36636600003805c06736536500001605c06336436400001604304a36336300001602e03536236200001004304936136100001003803e36003e00000b04304835f35f00000b03803d35e35e00000b02e03335d35d00000405c05f35c35c00000402e03135b35b00002235a35a00001e35935900005c35835800004335735700002e35635600001635535500000b35435400000435335300007635235200002235135100001e35035000004c07307634f34f00003505605934e34e00003206e07434d34d00002906e07334c34c00003106d07434b34b00002806d07334a,
0x5200001f05e0643a405e00001f0510573a33a300001805e0633a23a20000180510563a13a100000d01f0223a03a000004406b07639f39f00001e06b07239e39e00001e05005739d39d00001e03904039c39c00001705005639b39b00000806b06e39a39a00000801701a39939900003805c06739839800001605c06339739700001604304a39639600001602e03539539500000b04304839439400000b03803d39339300000b02e03339239200000405c05f39139100000402e03139039000002206f07238f38f00003206e07438e03200001f05e06438d38d00001805105638c38c00004406b07638b38b00001e05005738a38a00001e03904038938900001705005638838800000806b06e38738700003805c06738638600001605c06338538500001604304a38438400001602e03538338300000b04304838238200000b02e03338138100000405c05f38038000000402e03137f37f00000401001337e37e00005c37d37d00004337c37c00002e37b37b00001637a37a00000b379379000,
0x2e00000402e0313cf00400004806f0763ce3ce00002206f0723cd3cd00002006d0723cc3cc00002005f0643cb05f00000d0450483ca3ca00000d01f0223c93c900004406b0763c83c800001e06b0723c701e00001e0500573c605700001704404a3c53c500000806b06e3c406e00001605c0633c33c300000b0430483c23c200000b03803d3c13c100000b02e0333c03c000004806f0763bf3bf00003306f0743be3be00002206f0723bd3bd00002203d0403bc3bc00002006d0723bb3bb00000d0450483ba3ba00000d01f0223b93b900004406b0763b83b800001e06b0723b73b700001e0500573b63b600001704404a3b53b500001605c0633b43b400001604304a3b33b300001602e0353b203500000b0430483b13b100000b03803d3b03b000000b02e0333af3af0000040100133ae01300000b3ad3ad0000400640673ac3ac0000350560593ab05600004806f0763aa3aa00002206f0723a93a900002906e0733a83a800002806d0733a73a700002006d0723a63a60000200520573a5,
0xa30a510506b10f1030a72380f00f126d01700025c0f72160a30a51050eb06b10f1030a723825f0f13d800029c29b10b06b00031b3351193d900038439611c00d0003843820b90180002160f00f126d2160000a30a50a50002572580ef0f826d2160002602620f12620000be3b73b82163b700010f1032382690002690ef0f02652570f80a31050a500424110910b23829b1020040000e700429b00400031b32f3191783db00021b2180d521800024824c09b1cb1f71fc3b72480003063070b630700033a3380b30450000c40cf23707200033b3231193dc00016316714431b0480002371e30c43dd0000b113615c30613600038539711c07600024624e26a27301601600004806f0763dd06f00002206f0723dc02200001804504a3db04a00000d0450483da3da00000d01f0223d901f00004406b0763d804400001704404a3d73d700003805c0673d606700001605c0633d501600001604304a3d43d40000100430493d33d300000b0430483d23d200000b03803d3d103d00000b02e0333d0,
0x3d50b90ba0bb37311b39d3931c41b81710431191580490002cb2ca16204300007638811c39b0631c511900d1583d50000940a007638811c39b0631c511900d1580a00003843881c53880002cc39b0b31bf2cb0630000b90ba0bb37311b39d39c1c41b81710a01192cb2ca1470a00001582cb2cf0b30b63220a00001182ee2ed1581580000da0dc21f2080db0c12272560c616f00021222d22b0cf0e008e2170c60da2562070c10de0002732620de16f14905c0db0cf3b822b0e02170da0dc1e42072031030bf2740a225609b0a02740003b30dc2033b52243b83b800021a1fd09b3b13b30000d70e20e10e32070380d821d08e0d21de1d50f10de00020d0380380002282270e50e20000d70de0e22070d70000e10e32072130d70d83bf1fd21d09b3b321d00022b0e10e32072170d803800022922b0dc22b0000e00e32072170d83d60002002102123b505c0000cc0cf0d220616300020422d22f3b81490001df1c91d20cf16f00000d38b0b911c39417100016316f1711493273270000f7216,
0x14738c00016617a33c33c0001192c41661533dc2d12d616e18300007637511c3843831c33750003751bf1b039b37500039318335a0bc3751c71b53a137500011a18e18338c1830000fc0f02692bd00005c16f1c41c40001c420422f2181493b524624e2220a10a210328928b3cd1802280d91e40be2552690f20f00f126d1c40000d40d31e41800000720db1f13b322821a1fd10910b2590e00c609b3b428927f28b0261ef0f91e42560a11ed22222426c26d0d40c12bd2463270930100763d50941b01b238335d11c1803933a11c419500d0431581191c40000b90ba0bb3733a911b0100000b10b208f15c34211911831130d0b316c3253270000100b10b208f0ac0ad15c2ad12512612715f32715d3262b31191293402bd1481162b12bb12c2bd0003272b032700015f3411191181562f215f00032730d14011833f34934417632700015a15b15c0911251261272b015c0000930a00490100761b01b238335d11c1803933a11c419500d0431191580100000b90ba0bb37311b1803a0010000,
0x38b1bd1a039d3870000b10b208f0ac0ad15c2ad30711732632b15e16d3282b10b312c2b532800009331204735a0b90ba0bb2e83733dc18b11a18a1883932c90321671713871b71302f83211782f80001191170452f80b62f80001641662d532114814c13030e2d11791300000941ad1641671662e22d532116014c16b13030e16700007600d0bc1c33883831b011c11a35a35a00038811c11a3593880000b90ba0bb2e82e80003dc32217b1780003750b90ba0bb37311a18a1883932c90322e83dc31217b1783222d71191a804531200032111911731217f1793452d616b3120003073121643120000b30b40b52e82e80003810322f91192c52c42c61b715317b2d12d632216e0320002f92c809418338b1a02f90002d42c438c14b1471171b72d72f90b62f900018e2c938b0941b22c52c82d40b31643dc2c90001661613dc3470b42c80001192c52c417a1532d62c50001c33810321a01b738c33c0941831191532c92c801117d2c90000450b617a34018300018304533c33c0002d22d42c4,
0x21f38700024e2483540001030c928927f28b2280d921f0ce2bd2561dc0f20f126c2693873870003871d81fc22221509b0a109f3c23543870003350b10b208f0ac0ad15c3553540b70b80952e13540000ba0bb2a635500009335501c3542e833533500035438411c11a3531ae1b63663540003843833851c33840002fd3543833851c335400011c11a35435400038435f11a2fd0000b90ba0bb3a911c3742fd1a83823351381641662f33213350003231192f31473353350003812fd3231192f31473352fd0001381641662d42fd00009413813800035f3741a83740003550b90ba0bb2e83dc2fd09413835f3743541a835500011a38a18e18d38d1820962d516816a1382fc1380002d52d61752d500007635511a3843831c33550003633623551a835500016616132d32d0001191172f32f30003dc1641662fd3211172fd0003cd3c92770800162072483280932f83c50473750b90ba0bb2e83733dc11a3870941641662d43211b11ad1191173a033730f2fa1a81a414c1730b62ea387000387,
0x2560ef2560000f21d92c72c70002c70b10b208f0ac0ad3550950b70b82a62c70000930950b90ba0bb2e837311a30b0b632d0942c711911733d3051742c700032204511930b00030b32132d32d00011911733916616130b30b00038400d11c11a0bc3951c21c337709500008e16f1f41fd0db38700009b09f09f00038708e16f2091f42090000db2280d40e02072090000c80ce20720a0d438700038706b10801529327f28b10b1c41d22220ce0cd2252032273cc0d41fe20909b09f22200009f09d09f00008e1f516f0db1e62280e022200010301529327f28b10b04f1c41d21c908e1f516f0db1e62280e03870003c10ce0de0db2272010c91c90001d205c1d20002042180de00021222b2290003c12743c03c22293c10001fc1fe3cd2740000c93c11f73c10000d70e20e10e30382132071e43ca1c400010a06b10f1c410f0002741c41c40001c40d70e20e10e32132070d81fd09b0a10a21032891e43c11c40000de1c41c40001c41c91d20cf20422f2183540a10a23871c40003870da0dc,
0xa820b3541f40000771f40d13c10db1c921a0a816f09b1ca3c100010611127f11100010f0d70e20d122221f0d100020422d22f3c810f0000d40e320422200008e3b41f416f1d20d70e20e10d82051f40000c13b40e00dd20a2062280dc3b40001e62052070da3b400023710f27d08508724522210206b10801529310b0f23b41d20d70e20e10e320c20d2050d81fd09b0a13c208e1ea0c12370001fa0cd08e38716f1f41f20db0c10c60e020120324226c2072170e33b43b40003b409b3b40000a13b42213af2592241811ed3b40003a832718123f1810000932ef3990b90ba0bb37311b1893943a73a81b73a800038400d11c3951c21c33993990001191182ee2ef2ed17b2ef0000452cc0b333617b17a2db3990000b10b208f0ac0ad15c2ad3551250b838400d11c0bc3951c21c337732511933e15d2a51811ad39918100032915e33e3251180b33113250000b70b82a60b80000ce0cd2030cd00020909f3870c80ce0cd1fa1f92270d80da16f1fe21321f3cc29523f1cb01d2c71fa000255,
0x3b000008e10f0db1db0da0dc1d32270e03280000d70e20c70e30e11d30c700005c20008e1d00c81d00000ce0cd2270c80bf0d41d323700010610724110600025c25125a2560c00c00002371f103c11227f1070473282732620c00c00001f128227e10e06b1111f100010610729c1f100003c11211128927f1c41071d21df04f0db3540a21f10c023b2430f10c00000c01f42390c000008e1f13b80da22b1e40e01f100009b3541fe3540000f10c02380d20cc1f420b0a23540c000008e1f10da0dc0c02080c00001df1491df0000f232832800024832832800032810d03c29b32800011129b02603624010329328927f2bd1c410726d1d204f0f12380d120422d22f0de1fa35410f0c93c23ca0a801c23c1fc20a3c51493280dc2232f83280002f80d92f800010e08300f04f11129c2410f12482480003c11120a227f24e09b1c42481fe24800010327f28b2381c41d23c13c10003c10d120422d22f0de3540a81fa0c93ca0ce20a3c100008e16f0be1e61fa0001f408e3b40d10001630d20cc,
0xe016f00010f1493280db3b00da0dc21e2272030d33bc2132bd00020021209c3c81fe1490001492531e110f2bd32820021209c3c81fe1e100008e2bd20422d22f0de09c3ba3bf1fc2633bc20616f3b00d91e11f53871ea0551e10002691e11f210529b02c10e1e100009310e2e83553dc17811933a33917b10e0001783211780000a310618826314923a1d108e1f52bd14900010f2bd3281d12002123c51d100001923d23a10823a0000c60c12062290db16f3b32bd0002bd10506b23614910f0cc0d02072050da0d93283b014900008e1e316f1493b00db14900009303c1042381021d032816f3b00db0d920422d22f0de10f0bf3b51f521c1ec06529b3500b90ba0bb2e837318a1883553dc2d534e32233a11918800017e17b0b634e1311192f12f016434e0000b10b208f0ac0ad35535500009307600d1c51c30bc05611c11b3513501b03500000930b10b208f0ac0ad0b809300007638400d1c51c311c05610e0002412391050850872431d032816f3b00db1f510f03c00021a2281fd3b0,
0xa710510206b0fd0000fd0ef0fc2540ef00025725d25f24a25e0a12081f10553bd2452450001e126d0f20f323c2450c00a30a510506b2450001e12bd1e10000d70e20e30e12070381d32133ba3bd0001e23bd23b0f228610f2bd0a30c13282002122363ca0a502c1082bd0002380150c820520c3ca3ca0000c60c10c42060c100008e1f50c60c10c42062860003bd06b10a3bd0002860a527e10529b29c23c3bd25326326610e3bd0000f20f325423c00007528329708710410523c06b1e223621e2431e20000c00f30c71e107528329708710410523c06b1e223621e2431e100004608506b10a0550001021032382080001f10752830871042382692040d00cc2071d40da2430000ca0c81d42690002002102123c52360001e127223b2691f13bd0a310506b2361e210f0cc0d020532821e1e100008e1e321e1e20002bd08e21e20009c1fc1fe3bd0de20c0e00dd1e21f010a3bd00024323b10423b00016f21e3b00db22d22f3bf21e0000da0dc21e2083b921e0000de0db3b00da0dc213227,
0xb40b632233a11930b0001333100b40b630b13300030d30430c30831016b31000030530417d30400016416230c30c00030d31130616230d0001180451413363390b31330000b10b208f0ac0ad15c3062ad1331341251262b312911e2b811e0001021030d21800d00000d010210327f3bb3c02f60d632a3b709d1fe3b70002002030c332a00020a0e01802051ff0c32f600020620a0c320a0000cc0d220620a0c33c000008e0cc0d21cf3bb0001f124223405510410529b02c06b3bb08e0cc2361ce1cf0db0da0d41ff0d00e02141fd3c02890d00000930d01f83c31d722122421921722600d3952f60b10b208f15c32a11911730d31116c0b333d0d00000932f52c30b30b40b53312f60001191172f52f500009311c11a3583951c33950002f62f52f417b2f50000b90ba0bb38f37311a2260003bd21222622b0c30c23bb0e02031fe0d409d2073bb0000fc3bd0be0c51ff3bd0002052070c20da3b33bd0000d60cc1f03b31e30e00da2152133bb3b11fe0fc0000f20f323c23b0c00a30a5,
0x1ce1cf0db0b10b208f3550da0e021a15c00d1fd2173c20bc3953c300e3832241c21c33322fb32b17b17a2ec1cf0001191173412fb3111762fb0003320b332611934133d15e33200032b32632f16d3260003323111173320001033bb2333bb00023402c10502c0000dc20009d0d51ce0cf0002141dc0e021400009323630b0db0cf0a61053bb0cc29b1ce1cf0da0e00d42141fd2171ff3c32f52243580180bc2c30b53301ff00009332232117b17a2c30b93811c21c32ec2c300009311c11a3583573561c33580000b331133313f32e33016d33000009305c0c30c22272252033b80e00d421720721309d1fe0d01f124223405523f1040571051e918002c06b11e13330b31011830c0b30b52e800d0bc2b831e14634634714e1e90001461aa12e14600012e16112e0000930943422e12df2cf1aa1aa00009314113c33234d3042b812e0942e12df2cf1aa2b800016012e09009212a12b2aa12e0000ac0ad2b12b51220ae12c12e2bc12e00034634717e2b800014617c34630400033a33914130c,
0x16b3373dc00030d3070b61433133130000b10b208f30d0ac0ad15c1321352ad1251262af1291202ba12000017831c0b31780002681d72263c50460d20af0b533315533300015517931f32031917015500033b3d93241551703201550001641623d931e00031d31c31e17a31c00011911733b2f717f16434533716b3330000af11730d3070b61433130af0003db0af16231d3331700af00009330713e3310b30af2bb0ad0b02a40af0000930ac0af2a40af0000930b40b63202d913e1772da2d81c313e0002ad2a71152bb2b912c2bb0000b10b208f30d0ac0ad15c1171321352ad2a71251261152af2ba1290d200005529b10e3c51d70cc0000c108e2451cc0ca1db1d40dd26e00024123906526f0000d70e21db0e30e10d82072450000fe0f50c00fe0002450ef26e26d26f0f90fa25423b2622650c00cc23b0000fd0d70e20e30e12070380d83b31fd08e1d509b0d20cc0a12340a30cc0001df3540a10fd1cf0fd0000933b72681e908e1d83bb1f124223402c05523f1050cc2361ff05f29b,
0x38411c2b70000b617a34034000031c0b332132332217b3230001020651f01240001061053dd1f010b29212432f31c0b331e0631183033011720630000b10b208f1360ac0ad15c2ad30615f11812534016816a32f32f0001191240b10b208f0ac0ad15c2ad30634115f34012613a14a17c0a92b22b312f12400006304814214331e3440b40b633b34533a30916614a17f3372aa0ad0b02ab2ac2a912412400009309433f06311b3683663671bd0630000933970630630000930b90ba0bb2e836a33b33f11b1762cb33f0000b90ba0bb3a036a11b2b700013913a3373370002aa0ac2b72aa00009012b2aa12c12d2ae2aa0002aa2b22a81232aa00012a12b2aa12b0001252b712111f2b007d1282b70001251261272b01250003dc0cc3be22a3dc00022a20222a00021820220200022f2200e43be0003bf3be22a22a00008e2450ca1cc0cc00022c21b22e3bf08e2451db1d41cc0d30c809c28927f28b1fc3cd1061053c901c2060d90cc3dc3dc0003331201781191173130b53dc17f33f345164,
0x11c37e3801a538000009333e34316d34b3db17b1450960982d32ca1a511c37e33e0000b10b208f1363070ac0ad1181342ad33e12515d15d0002450e20c61f00001f52450e222a0e322022000010f1f51f50000d70db10f1f50dd00010b0830460d63be0d710f1f53be0000cc22a3b03be3be0000db0cc0c60e20c41e31490d600020d20c3bf3b11fe20d0000cc1db0cc0000db0dd0d62050db00026f1043dc3dc0003dc26e1f03dc0001f00cc1db1d40dd1f00000c60c420a20f2110d60e23b032a22709c0ca0d51fc1fe3bf2131e712427f28b1061050630191f023e01c10b3370b10b208f32f15c1193421f00000933231192b714231e3440b40b63383093373d91661760970992ca2d211c1a80183370000933213842d92d811c0bc1c239c17600009309432138411c2b70b40b53422b70000931762cb2b73012dc3371b62ca2b700014a1453032b73372b700017616c1452b71760003013223371763d91760000b90ba0bb36a3a911b3210000932dc3842de1963220000930960982b72ca,
0x18708f15c18700004831b1191421433361871870000931870972ca1af16218700009333834a0b52e23802cb0b91b02da1af0001ae1af2e22e20000930992ca3802ca00034a34c16d34a00035233434c1870b51870001641663363360000933051622cb0b92cc2da18423e1bf3903843681c318739f2d01c81922e518700031c16416231b31b00016c33416616530534a0b533400011c11b3800983523670bb3520000930bc1b93693861ab0980000932ca1840b90bb3aa39a1b73050000932da3053943671841840000931b71c336639218430500009315d0943050b40b630211833a33823e2901393233213842d911c2ca1b72ce1450960982ce00013b11911831c3050b317230130500009333e0b51c116b16931f14533d30123e2903213843222dc11c14d17f1962cf2da3680bc1bc39439f1b61871c82ca07f13b13b00009309609816c33d30123e29013b1393233213383843222dc17e11c14d09a2e42cf3900bc1c139f2e51c81c100016c16d33816c0000930983802ca098000093,
0x3801b82cb0002ca36a30511b3050000930972ca2ca00008f15d15c15d0000933231190453990b90ba0bb2e837333911b17a17b3aa3921c31c22db2db00008e1cc1db0cc1e009c0d52412392443c806e1fc1f821310d14922911e01e32329520d1cc0003dc13c13c0003be1031041f129c07504e2390540dd1082200191f031914913d0c41cc1db09c0d50c80dc1fc1fe1f821322711e3ce20d31c32331b0b33241d631a04533d2f713c13c00015015731a31a00008e3dd3190001490c41cc1db09c0d50c80dc1fc1fe1f821322711e3ce20d31c32331b0b31d630c32415015931a31913d30313d00032431f1753240000152930703be2412392a010d0dd2201f01413be00009318708e1cc1db1490c809c0d50dc1fc1fe1f821322711e3ce3cd29523f2260951d620d31c31b0b330c1523103bf14131a17032431f1541410000932d932015413d2da2d81c33bf0000b615232015200030c2f730c0001191170453100b620d0000c60c40c13b032a22922320d14909c3dd1fc1fe3bf2ce187187,
0x11210227f2820000871f51f50002450e23b00e30e521f2450001f01cc0c60c40c13b032a22922309c0d51fc1fe2351492cb0833dd2952821490002823a924123915d32311934a2cf28200011914314414234c34a39f0b534a00010410b2933a90001023a906b1083482930b633634439f1623212ca39f00009323210215d06b2823231081192cf04814314233634c34a0b53a939f0ba0bb0103212130971af3052820000933842da11c1c539f39f0000933a909732136838411b19419239a3a900007b2e30b90ba0bb1a63a93a900034f34a34a00014f14a34c34c0003a939e3a61ae39e00019418f39e18f0000933942cd34a0b514f2da1b01bf39f2e319439f00009309432138411c2cf0bc39f2cd19e0b63420b514f2de2cf0002cf39e0b40b619e3432de14f2cf0001f11061022320830002350871062350002cb10429310b0830d62cb00009324123910d3dd10829315d32330b2db1192130453990b90ba0bb2e833917a17b2cb30509433d1c11452cb0001421623053050000932cb2e7,
0xf81010c010100023b0fe24d26d2610a10ef0ff0f00c025325428224525f13c26a24608526f1040d604604b05510a10b1022802893840d60000d71f024524500027408e1f33ba0db26e2f60c60c41ef3b032a2230350d51fc1fe1e43843373840003370b10b215c30734211833700009301038411c3a30bc19e1193230b215c30734211838400009320220422f3b11801fc20a0103ba38411c3a30bc19e1193230b215c3073421183ba00011934734234114f1190000930b10b40b62d919e00018f39e3a319e3a300016320220427409c27400010e28029210529b1022891c40d60d600016f10f1630d60d600008e16f16f00016f2002040c416f00009c1801fc1fe20a2292cf15c32311931e3470de16f20c20e0db26e0d63373b016f00010b10e01910e00028010529b10218020a3ba1423443471643470000b630b33801931e31e00008f15c15c0002cf3230b10b23063421182cf0001192cf2cf0002cf0b10b23422cf0000850870dd0541492451f50850000150541040540001f1106,
0x2612580a10a20a402f02e02a27a10502f00002602f10502f0000c009e24d26d2610a10a20ef24f2570ff25427d1f11120ee03d01527d0000c000527d0ed27d0001cd0d32062282270dc1cd0000e00d32040d30002072051f81cd0131cd0002490a224f2500f70f52542570fb09e00009b2492470fa3540d70e21f60e30e109e2072490002770c00c00000c02310c00002642312310002310fe2570f90fa2540a209b3540d70e21f60e30e109e20723100024d0a223123010510627d23100010024d0a10a20a423110610527d2640000f323c0a209b3540d70e21fd0e30e10d82071000000a10a20a200024d2530a10a22580001011000c00f62652642580f726c2530ef25d3b93540a10a20c00000d61011000c02120f62652642580f726c2530ef25d2083b91f13542770870172770000f41002581000000c00f62652642580f726c2530ef25d2081f10553b93540a12122120000d73b93b90000170a50a30dd06b1082382933b92862372002123ca2120000e20e30e11d32132072153b93b9,
0x2da17f1791641663452c22d819f1a11c22c02d61501a10000930b11c51c61c31620563702c21b71a237f2e51920b10000c009311a11b37d37b1c337d0000c00930942be30230111a11b16d37d37c0b13010003092bb2bb0003080b208f15c30d0ac0ad1172bb2bb0000c00933180af0b53080943022be30111a11b16d37d37c0b130800009331b1423081641622da0b139611b2bf3670973080000bc1c51c305611b2c03701b70b10000b13093090001cd1e81cd0001e83b01db1e800009e0930cb1241e31e80d30da0dc21521f2033bc09c1d61fe11e2263183100b40b619e30933a0bc15130a3031662d818c1c31c23771e80000930943032be14a1862dc30300009309e30a2da1421c50942be39b11b30a00031c3201511510000c011711831831631717b3180000b40b633a11830230931b14230900009e0c00543d202e06606600002f09e09e00010009e21624f2530f809e0002562162160000f410027d0a209b24b3540d71f61fb1ca1fd3b61000002532510f827d0000c027d10024d,
0x9309e11a11b0183823782680b91ae18502238b3980801c739b38b0000c009309e0bc1a011a11b3793781ae18539c1a00003911c51c336d3693761ac0bb0523721a01a000036e3910bb1b53713ac1a039100009336a1ac1ad3913721a03910000c004700f3d218000009e0c01800d01041f105500f3d20d000009e0e20e30e11801ce1040d81e62500001df1d50d70e222222200024724f2500a10f80fb2470000ed0f70f52542570fb0fb0000c009e09326d2610ef25725f0ff2542450660670ed1f105501927e3d43d23d310526826a00e29c29b1cd0db20220422d22f22a09c1d72691fc1e32260d921f0dc1d42bb1203180af0b52e20b619e33a30237d1510481431421c62da17f1662d81c23862e50971923660ed0002e31bd19a3662e51912e50000931c51c61c30562d83701771b737f36f1921c02e32e52d117d1a71a216207e1c600009330104831b1431421a13962d911b3670972e22da1b01b31b23812e51902e20000931641662e230f2d816d1b12c12e20000930bc37d0b1397,
0x931c31b935b1c300009303e3651981a80000931a81c33971c300009335f35d35e1c235e0000930180bc3830b90bb3733730000c009337a3831a83830000c009311a11b37937a0b937f00009339b39c1ac1ad35b37f11a1ac0000931ce0bc39c3640b935d35e1c239c0000930c009e3a039336311a11b0183823782681ae0220803a239b1bf39b0000c00930bc3a011a11b39c3783791ae3a00000933640b93a035d1a83a00000933643621c33640000c009309e11a11b37839c1b939c0000c009309e39336311a11b0183823782681b40223980801bf39b1ce0000930b939335f11b3930002500d02292272231ce1dc0d52290000931ce09d1fc1fe1fd0dc1e41a038b36b2d40b90ba35538209419d1611ce00009309716016116100036d36e19d19d0000931ac1ad0972d216016000009319e36c1ac1ad37637037f1bb19d3060941c70970b31612d42d400009e0b215c30611711832b3263403060000930942d82da1661c70000930b90ba3a038239319339300036736b0bb36b0000c0,
0xe221d1df00021d0e103821d0000d70db1df0e40000e50dc1d20e50001df1de0e50e421f21f0001633b80e23d621d3d60001d21f33b83b800009e0c02470f52650f80a724a25e0a10a30a50e90ec29b03610201f2890a70000c009e0e60a70a70000c009e10310407504404e0750000c024728927f28b3da01f00a24c0a70a700009e2470a70a10a70002472012470000c009e2562162490f70f50a12652662602570f80e60ef0fa27006618010428927f28b3d202e10510705500a2012010002292010d70db1df2010001fb3af2022013c009d2f620100009e1f61fb1fd0be0570d51e41fb0000c03ad3af1ef3af0002220db1631ef2291f62013302290003300e20df0e31e43300000931f32000cf1dc0d31e41ac1d72211eb22437f37335e0b91a819319c3a11c336119e1981ba1a435c1ae3302da15c2de2dc15e3300000932d82d92da17b2da00015c2e02dc15e2e00001660b215c2e116600017f1661660000b30b53303111173300000932d82da1661660000932e02e117f0b52da17f,
0x38921a00009336339611b36300026d25f0ef25f0000a724d0a70000c024709e1071021f10551043d201528d06506b29c27e0ea0eb04a24d26d2722670a10ef1db24d00009e1db25425a0041db0002470ff0c73c31e321e1db0db0d91d51db00009e1241db0d30da1d31db00024709e23621e2692041f70db3c31d63c30002470c03da28106f24e0a13d23d200024724d24e0f424e00009e0c024710429c06510805427e3da1040002470c009e10710310404700f29c3da10827e1070002470c028927f28b3da01f04724b0ea1070a126d05503d1070002470c009e0930f20f323c2730750a725a0e40801020e728927f28b0e93da01f04700a24c0e810710b3a90a11df1633d61ef0e51dc2141fd0e01e41e50e31d21951ed01c35e0b939d01836311a0a70000bc39d39d0000c009335e11a11b37935e00009e0b936411b39e05e1c51b039d39d00009339805e1b505e00009337f35e0b91951c303e3651be1950000930183611be36535c19519500009e0c01f10550443d70800800001df21f,
0x932472102232190dc0d31fd1d335e0d40b93651c239619e3611a91a51a335c3851ae1b419719936e1660b30b53112e111713732c35c0000c009e2470931021f10e608729c3b90dd1081f52952920c11d91dd2361ee1fe1d721022322421937f0dc0d32261fd1d335e3651c239619e3611a91a51ba1a335c3851ae1973312e02da0870000b30b531133111733100009303e3651be3650000931b91c235b1c200009e23623723600009e0c00931ee21a0dc2000d51d30d320635d1fe15d1ab37611a11b3793783961ae1850bc3891fe00036c0bc1c536d3693761ad3760001c51bd3711c500009336736c09416136c0000930b90ba0bb37936a09416136e36d1b21ab3921ab00009335d3630b92e83553792ff35f1393002fe17b35d0000930bc2283793640bb2e835538f19b35d2ff1393002fe17b35d0000c01171183143151391390002ff33a1182ff0000c009311a11b3793790000c00930b936411a11b3781ae1853892280000c00932281fd21a35e0b93630bc36411a11b3781ae1b9,
0x25b0f225200f25b0000ef25d25b25b0000f22470f40f20002590ef0ef0000f20a72610f200025d0a72592590002522470f20f200025225d25d0000a72522622520002470a709e0c025d0f225925a2512610e60ef0e804f04700f3d70d800f0000770d70e20e30e12072130380d81fd1e63c20d80002470c009e3541d20a30a80eb0770441031f111228b2931c91e40d30be1da0db0d91ea0770002473b40be2040be00009e2472951f50dd10806b1032933cc1c93b410300024709e0c01082933cc3b40bd0cd1080001e01da0d31e40ce3cc2253cc0001e41e60da1e40000a70f72610f60f825d26c0ef25d0000a72710a700024704e0f20f327127100009e0c024725f0f427d27125c26b0e80f10f826c0e729c1f10ef3b935404e20004e0000c024709e0a13d80a30a505401f0770dd10829029228b2360871f51ee26a0c137f1e01d91dd35c21a0dc2000d51d30d320635537636315d3642000003551ab35500009e36337615d363]

theorem ψ3 : ∀ v, v < 24 → (Tm 0x91a1).testBit v = true → v < 4 ∨ (7 ≤ v ∧ (0x91a1 : Nat).testBit (v - 7) = true) := by decide
theorem ψ4 : ∀ v, v < 24 → (Rm 0x91a1).testBit v = true → 4 ≤ v ∧ ¬ (7 ≤ v ∧ (0x91a1 : Nat).testBit (v - 7) = true) := by decide
def τ7 : δ3 0x91a1 τ ε η υ = true := by decide +kernel
def τ8 : α9 12 12 4095 255 1469 72 (γ6 β1 τ ε η υ) (γ7 τ ε η υ) α5 = true := by
  decide +kernel

-- params: depth 12 tokBits 12 tokMask 4095 perChunkM1 255 steps 1022 chainFuel 59 nfixed 1179
def β2 : Nat := 0x202ab00000000000000000000000000000000000000000000000000000000000004ce0000000000000000000000000000000000000000000000000000000000000aac00000000000000000000000000000000000000000000000000000000000011380003fffffffffffffffffffffffffffffffffff
def ψ : List Nat := [0x7,0xb,0xd,0x10082,0x400082,0x4402,0x14002,0x404002,0x600002,0x10084,0x400084,0x4404,0x14004,0x404004,0x600004,0x10088,0x400088,0x4408,0x14008,0x404008,0x600008]
def θ : List Nat := [0x8130,0x80130,0x8230,0x800230,0x20830,0x9030,0x81030,0x82030,0x950,0x8150,0x80150,0x8250,0x80250,0x800250,0x20850,0x800850,0x21050,0x802050,0x120050,0x40910,0x82110,0x48110,0x108110,0x9210,0x81210,0x801210,0x108210,0x900210,0x820810,0x840810,0x49010,0x821010,0x841010,0x842010,0x920010,0x960,0x80160,0x100160,0x8260,0x80260,0x20860,0x120060,0x40920,0x42120,0x82120,0x102120,0x48120,0x108120,0x9220,0x81220,0x801220,0x108220,0x900220,0x820820,0x840820,0x49020,0x821020,0x841020,0x842020,0x902020,0x920020,0x40940,0x42140,0x82140,0x102140,0x48140,0x108140,0x9240,0x81240,0x801240,0x108240,0x900240,0x820840,0x840840,0x821040,0x920040]
def κ : List Nat := [0x33,0x53,0x63,0x35,0x55,0x65,0x39,0x59,0x69,0x71,0x192,0x292,0x8092,0x100092,0x800092,0x1412,0x40412,0x1812,0x3012,0x5012,0x804012,0x322,0x1122,0x800122,0x2222,0x1822,0x80822,0x202022,0x50022,0x1442,0x40442,0xa042,0x382,0x800182,0xa82,0x8882,0x100882,0x808082,0x702,0x20302,0x1502,0x800502,0x11102,0x201102,0x30102,0x220102,0x60202,0x1c02,0x80c02,0xc0402,0x880402,0x3802,0x88802,0x222002,0xa8002,0x2a0002,0xa80002,0x194,0x294,0x8094,0x100094,0x800094,0x314,0x1114,0x20114,0x800114,0x1814,0x80814,0x5014,0x804014,0x28014,0xa0014,0x880014,0x324,0x1124,0x20124,0x800124,0xa24,0x1824,0x80824,0x5024,0x6024,0xa024,0x202024,0x44024,0x804024,0xa0024,0x880024,0xa00024,0x1444,0x11044,0x202044,0x18044,0x50044,0x384,0x800184,0xa84,0x8884,0x100884,0x808084,0x704,0x20304,0x800504,0x201104,0x30104,0x220104,0xa00104,0xe04,0x440204,0x80c04,0xc0404,0x880404,0x88804,0x180804,0x2a004,0x38004,0xa8004,0xe0004,0x2a0004,0x20118,0x5018,0x28018,0x328,0x1128,0x800128,0x80828,0x18048,0x220108,0x80c08,0x38008,0xa8008,0xe0008,0x2a0008,0x800070,0x1b0,0x1000b0,0x330,0x1130,0x10130,0x20130,0x800130,0x2230,0x40230,0x101030,0x804030,0x808030,0x140030,0x1150,0x20150,0x40250,0x40450,0x800450,0x3050,0x101050,0x202050,0x808050,0x50050,0x60050,0x140050,0xc00050,0x390,0x10190,0x800190,0xa90,0x400290,0x8890,0x100890,0x808090,0x110090,0x500090,0xc00090,0x710,0x20310,0x1510,0x800510,0x11110,0x30110,0x220110,0xa00110,0x40610,0x2a10,0x60210,0xc0410,0x880410,0x3810,0x101810,0x7010,0x301010,0x2a010,0x222010,0x80c010,0x54010,0xc04010,0xa8010,0x888010,0x70010,0xe0010,0x1c0010,0x540010,0xe00010,0x360,0x1160,0x10160,0x20160,0x800160,0x2260,0x40260,0x800460,0x3060,0x101060,0xa060,0x22060,0x18060,0x808060,0x50060,0x60060,0x140060,0xc00060,0x8001a0,0x88a0,0x1008a0,0x8080a0,0x1100a0,0x5000a0,0x20320,0x1520,0x800520,0x11120,0x201120,0x30120,0xa00120,0x40620,0x2a20,0x22220,0x402220,0x60220,0x440220,0x80c20,0xc0420,0x3820,0x101820,0xa820,0x180820,0x7020,0x203020,0xe020,0x2a020,0x1c020,0x80c020,0x54020,0x444020,0xc04020,0xa8020,0x888020,0x150020,0xe0020,0x1c0020,0x540020,0xa80020,0x740,0x20340,0x1540,0x800540,0x201140,0x30140,0x220140,0xa00140,0x40640,0x2a40,0x22240,0x402240,0x60240,0x440240,0x1c40,0x5440,0x44440,0xc0440,0x3840,0x101840,0xa840,0x88840,0x7040,0x203040,0x111040,0x301040,0xe040,0x2a040,0x222040,0x80c040,0x54040,0xa8040,0x888040,0x70040,0x150040,0xe0040,0x1c0040,0x540040]
def Γ : List Nat := [0x48e,0x108e,0x408e,0x40010e,0x40800e,0x41000e,0x10a6,0x40a6,0x4826,0x401026,0x4c6,0x40c6,0x400146,0x401046,0x420046,0x200486,0x41086,0x42086,0x204086,0x240086,0x108106,0x408106,0x9206,0x801206,0x210206,0x810206,0x210406,0x410406,0x210806,0x410806,0x810806,0x409006,0x841006,0x812006,0x490006,0x4ca,0x40044a,0x20048a,0x80120a,0x41040a,0x4b2,0x40b2,0x10832,0x408032,0x210032,0x410032,0x410052,0x2492,0x204092,0x400912,0x408112,0x480112,0x84212,0x204212,0x810212,0x12412,0x410412,0x410812,0x409012,0x421012,0x490012,0x204a2,0x420a2,0x240a2,0x2040a2,0x2400a2,0x204222,0x12422,0x210422,0x410422,0x420422,0x204822,0x410822,0x409022,0x421022,0x490022,0x210c2,0x810c2,0x240c2,0x840c2,0x2040c2,0x4942,0x400942,0x84142,0x104142,0x480142,0x104242,0x204242,0x410442,0x204842,0x410842,0x420842,0x490042,0x40011c,0x40ac,0x40cc,0x20048c,0x2408c,0x8408c,0x20408c,0x40810c,0x48010c,0x40840c,0x41040c,0x42040c,0x24800c,0x4b4,0x8434,0x10434,0x400434,0x408034,0x90034,0x410034,0x408054,0x410054,0x2494,0x200494,0x42094,0x204094,0x240094,0x4914,0x400914,0x84114,0x408114,0x480114,0x204214,0x810214,0x12414,0x208414,0x410414,0x420414,0x410814,0x409014,0x421014,0x248014,0x490014,0x24a4,0x2004a4,0x240a4,0x840a4,0x2040a4,0x2400a4,0x4924,0x400924,0x84124,0x480124,0x210224,0x12424,0x108424,0x210424,0x410424,0x420424,0x410824,0x420824,0x409024,0x481024,0x490024,0x204c4,0x2004c4,0x240c4,0x840c4,0x2040c4,0x4944,0x400944,0x104144,0x480144,0x84244,0x104244,0x210244,0x210444,0x410444,0x420444,0x410844,0x481044,0x490044,0x208038,0x210038,0x410038,0x408118,0x480118,0x410418,0x240a8,0x840a8,0x2040a8,0x410428,0x204c8,0x240c8,0x840c8,0x2040c8,0x4948,0x400948,0x480148,0x410448,0x204b0,0x2004b0,0x840b0,0x210230,0x208430,0x408430,0x210430,0x410430,0x210830,0x410830,0x490030,0x204d0,0x240d0,0x840d0,0x2040d0,0x208250,0x90250,0x210250,0x208450,0x408450,0x410450,0x210850,0x410850,0x490050,0x204e0,0x2004e0,0x210e0,0x240e0,0x840e0,0x2040e0,0x210260,0x410460,0x210860]
def α6 : List Nat := [
0x860de0de00003e07f0840dd0dd00003d07e0840dc0dc00003307e0830db0db00002203d0400da0da00003c07d0840d90d900003207d0830d80d800005107b0860d70d700001f0510570d60d600000d07b07e0d50d500000d0450480d40d400000d01f0220d30d300001e0500570d20d200001e0390400d10d10000110440490d00d000000803903c0cf0cf0000590ce0ce00007f0cd0cd0000330cc0cc00007d0cb0cb0000320ca0ca00007b0c90c90000450c80c800001f0c70c70000440c60c600001e0c50c50000080c40c40000490c30c30000480c20c20000220c10c10000320c00c000007b0bf0bf00001f0be0be0000440bd0bd00001e0bc0bc0000780bb0bb0000710ba0ba00002c0b90b90000190b80b800006a0b70b70000250b60b60000780b50b50000710b40b400002c0b30b30000190b20b200006a0b10b10000250b00b00000780af0af0000710ae0ae00002c0ad0ad0000190ac0ac00006a0ab0ab0000250aa0aa00008a08b0a90a900008908b0a80a800008908a0a70a7,
0x8d10b10b00008908d08e10a10a00008908c08e10910900008908c08d10810800005908308610708600003307e08310610600003c07d08410503c00003207d08310410400005107b08610310300001f05105710210200000d07b07e10110100000d04504810010000000d01f0220ff0ff00001e0500570fe0fe00001e0390400fd0390000110500550fc0fc0000110440490fb0fb00001103903e0fa0fa00000803903c0f90f90000590830860f80f800005507f0860f70f700003e07f0840f60f600003d07e0840f50f500003307e0830f40f400002203d0400f30f300003c07d0840f20f200003207d0830f10f100005107b0860f00f000001f0510570ef0ef00000d07b07e0ee0ee00000d0450480ed0ed00000d01f0220ec0ec00001e0500570eb0eb00001e0390400ea0ea0000110500550e90e90000110440490e80e800001103903e0e70e700000803903c0e60e60000590e50e50000320e40e40000450e30e300001f0e20e20000500e10e10000440e00e00000080df0df000059083,
0x6613d13d00002104704b13c13c00000f01401513b13b00004607c08513a13a00003b04604e13913900000a04604713813800000a00e00f13713700003003a04213613600002f05d06613513500002602f03713413400000c05d06113313300000c02602a13213200000507a07c13113100000500c00e13013000000302f03012f12f00000300500612e12e00001d07908112d12d00000704f05312c12c00000701d02112b12b00000200700912a12a00000107907a12912900000100200312812800002312712700003b12612600000e12512500004112412400006212312300004712212200000f12112100001212012000007a11f11f00000c11e11e00000311d11d00008011c11c00001b11b11b00001511a11a00000f11911900003b11811800000e11711700007911611600004f11511500001d11411400000211311300000111211200008c08d08e11108e00008b08d08e11011000008b08c08e10f10f00008b08c08d10e10e00008a08d08e10d10d00008a08c08e10c10c00008a08c,
0x7517417400000600900a17317300005d07a08717217200002f05d06617117100002602f03717017000000c05d06116f16f00000507a07c16e16e00000302f03016d16d00000300500616c16c00001d07908116b16b00000704f05316a16a00000701d02116916900000200700916816800000107907a16716700000100200316616600004116516500002d16416400006216316300002a16216200000e16116100008716016000008515f15f00004d15e15e00008015d15d00003f15c15c00006215b15b00002315a15a00001c15915900001b15815800004715715700000f15615600000915515500007a15415400002f15315300000c15215200000315115100008515015000004d14f14f00003614e14e00008014d14d00001b14c14c00004714b14b00000f14a14a00007a14914900002f14814800000c14714700000314614600007914514500004f14414400001d14314300000214214200000114114100006808508714014000004d06606813f13f00003604b04d13e13e000034062,
0x91ab1ab00000107907a1aa1aa0000010250261a91a90000010020031a81a80000881a71a700005a1a61a60000421a51a50000411a41a40000811a31a30000621a21a20000541a11a10000151a01a000007c19f19f00003b19e19e00003a19d19d00002f19c19c00000c19b19b00005a19a19a00008119919900008019819800005419719700003a19619600001219519500007a19419400002f19319300002619219200000c19119100000319019000004f18f18f00000118e18e00004d06606818c18c00004204d04e18b18b00003604b04d18a18a00002d03603718918900000a04604718818800002f05d06618718700002d18618600004718518500007a18418400000c18318300000318218200003618118100001b18018000002f17f17f00004d06606817e17e00004204d04e17d17d00003604b04d17c17c00002d03603717b17b00002303403617a17a00004705305b17917900002104704b17817800004607c08517717700003b04604e17617600000a04604717517500003a06c,
0x1d90000151d81d800007c1d71d700003a1d61d60000121d51d500007a1d41d400002f1d31d30000261d21d200000c1d11d10000031d01d00000780870881cf1cf00005a0750771ce1ce00004e05a05b1cd1cd00004204d04e1cc1cc0000370410421cb1cb00004b0810851ca1ca00003604b04d1c91c90000710800881c81c800002c03f0411c71c70000240800811c61c60000340620661c51c50000230340361c41c40000540610691c31c300001501b01c1c21c200000f0530541c11c100000f0140151c01c000004607c0851bf1bf00003b04604e1be1be00003003a0421bd1bd0000090120141bc1bc00000603a03b1bb1bb00005d07a0871ba1ba00002f05d0661b91b900002602f0371b81b800000c02602a1b71b700000507a07c1b61b600000500c00e1b51b500000302f0301b41b40000030050061b31b300006a0790881b21b200004f06a0771b11b100002504f0581b01b000001d0790811af1af00000704f0531ae1ae00000701d0211ad1ad00000206a06c1ac002000002007,
0x4105805a20620600004b08108520520500003604b04d20420400007108008820320300003f07107520220200002c03f04120120100002408008120020000002402c02d1ff1ff0000230340361fe1fe00001c0230241fd1fd0000150610621fc1fc00001501b01c1fb1fb00004705305b1fa1fa0000140210231f91f900000f0530541f81f800000f0140151f71f700003b04604e1f61f600000a0460471f51f500003a06c0751f41f400003003a0421f31f300001206c0701f21f20000120300341f11f10000090120141f01f000000603a03b1ef1ef00005d07a0871ee1ee00002602f0371ed1ed00000c05d0611ec1ec00000c02602a1eb1eb00000507a07c1ea1ea00000500c00e1e91e900000302f0301e81e800004f06a0771e706a00002504f0581e61e600001d0790811e507900000704f0531e400700000701d0211e31e300000107907a1e20010000881e11e100005a1e01e00000421df1df0000411de1de0000811dd1dd00002d1dc1dc0000341db1db0000231da1da0000541d9,
0x423123100005a07507723007700004e05a05b22f04e00004204d04e22e04d00004105805a22d22d00003704104222c22c00004b08108522b08500003604b04d22a03600002c03f04122903f00002408008122822800003406206622706600002303403622622600001c02302422501c00005406106922405400002a05405822302a00001506106222201500001501b01c22122100002104704b22004700001402102321f21f00000f05305421e00f00000f01401521d21d00003b04604e21c03b00001903b03f21b21b00000e01901b21a00e00000a00e00f21921900003a06c07521821800003003a04221721700001206c07021621600001203003421521500000901201421421400000603a03b21321300005d07a08721208700002f05d06621102f00002602f03721002600000c05d06120f20f00000507a07c20e00500000500c00e20d20d00000302f03020c20c00000300500620b20b00006808508720a20a00005a07507720920900004e05a05b20820800004204d04e207207000,
0x2590000a802806d0732582580000a800d07b07e25707e0000a800405c05f2562560000a806d2552550000a80042542540000a704c0730762530a70000a702b07f08225207f0000a703d07e08425103d0000a702206f0722502500000a702907d08224f07d0000a702906e07324e24e0000a702906006524d24d0000a702806d07324c24c0000a702805f06524b24b0000a702707b08224a24a0000a702705e0652492490000a700d07b07e2482480000a700d01f0222472470000a701e06b0722462460000a701e0500572452450000a703805c0672442440000a701605c0632432430000a701003803e2422420000a700b03803d2412410000a700405c05f2402400000a707423f23f0000a706f23e23e0000a706b23d23d0000a701623c23c0000a700423b23b0000a706f23a23a0000a701a2392390000a70162382380000a700b2372370000a70a80a90732362360000a70a80a90722352350000a70a80a906b2342340000a70a80a90162332330000a70a80a900b2322320000a70a80a9,
0x28600001705005628528500001704404a28428400000806b06e28328300000801701a28228200001605c06328128100001604304a28028000001602e03527f27f00000b04304827e27e00000b02e03327d27d00004c07307627c27c00003306f07427b27b00002206f07227a27a00002906e07327927900001a06006327827800003106d07427727700002806d07327627600002805f06527527500001302802b27427400001805e06327327300003805c06727227200001605c06327127100001602e03527027000001003803e26f26f00000402e03126e26e00004c07307626d26d00003306f07426c26c00002206f07226b26b00002906e07326a26a00002806d07326926900001302802b26826800002707b08226726700001805e06326626600001804504a26526500004406b07626426400001e06b07226326300000806b06e26226200001605c06326126100000401001326026000007325f25f00007325e25e00006525d25d00007225c25c00002925b25b00001625a25a000004259,
0x6d0732b22b200002005f0642b12b100001302802b2b02b000002707b0822af07b00001805e0632ae2ae00004406b0762ad2ad00001e06b0722ac2ac00001704404a2ab2ab00000806b06e2aa2aa00000801701a2a92a900003805c0672a82a800001605c0632a72a700001003803e2a62a600000405c05f2a52a50000040100132a42a40000732a32a30000722a22a20000732a12a100004c2a02a000007229f29f00006d29e29e00002829d29d00002029c29c00000429b29b0000a904006406729a29a0000a903106d0742992990000a902806d0732982980000a902006d0722972970000a904406b0762962960000a901e06b0722952950000a901605c0632942940000a901604304a2932930000a901602e0352922920000a900405c05f2912910000a90162902900000a901628f28f0000a906b28e28e00004c07307628d28d00003206e07428c28c00002906e07328b28b00001a06006328a28a00002806d07328928900001805e06328828800001805105628728700004406b076286,
0x2dd2dd00003106d0742dc07400002806d0732db2db00002805f0652da2da00002705e0652d92d90000180510562d801800001804504a2d72d700004406b0762d62d60000170500562d52d500000806b06e2d42d400000801701a2d32d300001605c0632d22d200001604304a2d12d100001602e0352d02d000000405c05f2cf2cf00000402e0312ce2ce00004c0730762cd2cd00004806f0762cc2cc00002206f0722cb2cb00003206e0742ca2ca00002906e0732c92c900003106d0742c82c800002806d0732c72c700002805f0652c62c60000200520572c505700001302802b2c42c400002705e0652c32c300004406b0762c22c200001704404a2c12c100000806b06e2c02c000000801701a2bf2bf00003805c0672be06700001605c0632bd2bd00001604304a2bc2bc00001602e0352bb2bb00000405c05f2ba2ba0000040100132b92b900004c0730762b82b80000400640672b72b700003306f0742b62b600002206f0722b52b500002906e0732b42b400003106d0742b32b3000028,
0x2906e07330806e00002906006530730700002806d07330630600002006d07230530500002005f06430430400002705e06530330300002704504c30230200001f05e06430101f00001605c06330030000001604304a2ff2ff00001602e0352fe2fe00000402e0312fd2fd00004c0730762fc2fc00002906e0732fb2fb0000290600652fa2fa00002806d0732f92f900002805f0652f82f800002006d0722f72f700002005f0642f62f600002705e0652f52f500001604304a2f42f400000405c05f2f32f300000402e0312f22f200002806d0732f12f100004406b0762f004400000806b06e2ef2ef00000801701a2ee01700001605c0632ed2ed00001604304a2ec2ec00001602e0352eb2eb00000402e0312ea2ea00002806d0732e92e900001605c0632e82e800001604304a2e72e700001602e0352e62e600002806d0732e52e500004406b0762e42e400001e06b0722e301e0000732e22e20000652e12e10000642e02e000004c0730762df2df00004806f0762de06f00002906e073,
0x17600010b2a22a20002f22ff1b40c21c70d61a10c200008e0c72a219619515a0da1b72a30b02d12a62a41762a20002bc2bb17e05c0000b10b40b51a73100000ea0eb1e005e0001ea1ee1941940001aa1af0c514d00009b1b61ba1942f31940000a21d62c10000d10d20c51a60c500014914d1502c11490001cc0d10da1b40d60c71a12ff0000c50761c71b70da1c70002f42ff18d18d0001991af1c61ca2f419900009b0ea0eb0a12080730c60bd0e008e0c60001a31af1c61ca2ff0280001961b40da0ce0ca1c13110000d10d21cd0d006008e1a00bc0d31ea1bb2f60600000850390fe04e0730000c50c60850600000a11d41d40000c50c604702900014516716b2ac16b0000b20b32983120002bd2d210d1a70002e82ed1102ed0001a71b21c81cf3001cf00002906006531206500002806d07331106d00002705e06531002700001605c06330f01600001604304a30e30e00001602e03530d02e00000b02e03330c03300000405c05f30b05f00000402e03130a30a00004c073076309076,
0x21d0151d80ed1ef1f22c022121d0002f41c80c208e0c73041c71961950da1b73072390b20b30b42b210b14c2c82c72cc17e17c17d14b2c025008f0902410ae0af2812402441262c000025f13413227b2411242410000ab2502500001762380b10b50942bc2bb17c17d2b714914b2bf1701461471771800aa27723924711913726923900023928b10a23900012b12a2472470000ac26910811b11c27703d24a1362770000901800ac0ad26910811b2371800002332430b80b90ba1332e52321801800000ab0ae0af2431770002a31772bc2bb05c17c17d2b714b2bf1701472c92380ab0ae0af24323800025009025f0ad13223824112423800024e13b23a10810a25f25f00011913713b26013b0000aa24e12b25011913713b2682500000b008f0aa0ab14a2b21612cc1771752ff1770001492ff14b14a2cc14a0002bf24e16609112a12924a2ff0002ff0b02a32df2dd14b2a30002d205c2ff00010d15a17617600030008e2f22f42ff2f40001762a21760000b10b52d215a0002f20c22ff2f4,
0xf21d31df20a0392261d30001b41b809d0ee0f009f1eb1ec1f82f80f11931020000a120a2262151020ff0391db1d91d80e92150000cd2262150661020ff02a0db1a109b0a10390c51c91c40d00c50001b91b41b80d50d73031a11a10000d80db0de1c10db00020a0a120c1d309b0361d10f41d410300f0a40c90cb0cd1bc0cd00019c19b0db0a40000ff1000360360000fb0fa04d20a0001db0f41940a105e20020521d1db0001df1db0f50e71941db0000f419425a10410322605e20020521d25a00019f1d72f30a420a0e81f00e625905e0eb0fe2062c725a22625a00025a15c15924227f28028113f25a0000ac0ad24c12600025a27f28028113f25a0002001dd21d2590000ab14d14d00010910a24225924200010910a12512626127b24213d2420002d215a0b02dd16a16801816a0003001c82f73110d33031b73110002d22d02d117e2d200010910a25a25a0000ae0af28126110914d00004e05e0fb1da1da0000390fe07704e22d0fb14d1940e805e1991f91fe0c50e61b61ba2c1100,
0x27a12b12500023f28a13513f28423f00028a28812a28a0002d61482ce25a0aa0a724c13813a27907f10a12312028815b0002a52b015b2a50002d210d10c2a729b2ca2c22cc16f29b00017e1752ca2ca0000b10b40b52d22a710c31100008e3113001981c810b0b10b40b52d210d2bc2bb14f17d2a82bc0000f410b2cd0b02d22bc2bb05c16516414f2b710b00010d10b2d20b02b22b41751732d710b0002c72cd2c91752cd0002d21a710d05c0f90000b20b32c72b210b0f40000c60d11cc0d10001b61bf0c60ca0000ce2f20bc1b60ce00008e0ce0ca19a1c10da0ce0002050f30eb2080f50000ec0ed2050ec0001f10ec0ed2041f30001f11f30e71f10000fa0ee0fa0000f40ee0f51f30ee0001df0e60f11f32070a20e81fe05e1030fc0731d81000fa0000390fa0f921f03900009b1941b61ba1022151e91ec1df2f30f10f208e1911e82fd0cc0f000e1d92fe0ce1c619a0da00e0000f40ee1e82150000c52150c50002151941d32150001d31df0f40ee1e81d30001f81f70f71df0000f1,
0xc81b40e90000e70e80e92080e70001f70e62c12591da04e0ff0fb1d81d800000e0a10390fa2f700e0002f705e2f700005e0e60e71f705e0002c105e0e80e920805e0001fb2591da05e21d20505e0001030fc0731d81002590001f30ec0f50e81f01f20e62c11ef2f72f70002f725910410110300f2f70000eb05e2061030fe0fc22807321f0281000150ce0ca0d11ba1b41b80d30d61c11600c808e1a02f32f71c81cf14d18d31112029b0b20b31262cd10d15d1592a512515b14817e17c2cf25a0aa15024c07f12327c2791382f700010a12328a1230000b008f2cd0aa10d1672d62d41781791681502d515d15924a07f12a1202791200001cc2bc2f32f71c81cf30014d1a031114f0b008f2cd0aa10d1672d41681601600001602d617516000024c13a17816015024a12a12e27923d10a16000012912d2461500001601502b116000016716609112812924a1670002d60a716716609113a24a12813a00029b0b20b31262cd10d2a512514f1482d614f0002ce25a0aa24c23f10910a12525b,
0x1881880000b80b90ba2e91100442ef18504400025e08f2720940950c523c23c00023c0ad2330b80b90ba2f12e911023c00028b0ae0af25d23324323c0b80b90ba0b510c2f128e10f23c0000b20b30b40c50c500010910a25d25d00013f28d10a28b0000aa0ab28d10910a25e25e00028928d28b13828d00008f09025c27e0af11f25d27527211827200011f11d11e0921721772490b311f00017216f24817200013f10a11e27e28928b13827e00025e27610911711827d27e27213f13f0000ad13413227d10910a26e12e2662650af13925c26f12725c00007d24a12a07d0002d02d117d17017e0672d415700e00010d10c2a12a10002c72db10d0c50001d11d41d01010c40000c402902900009a0a01e01e00000c51e01e000000e0db0dd1cb1cc1bd0d50d71ce1e01c309b09d1b509f1021ee0ec2f31911e00000a10390fa0e71d80ec1f01f20e62c11ef1e00eb0e907722d04e1a60761e00001030fe1dd0e90002061e01030fe0731dd0c60e908e1b52f91e00000d90dc0dd1c00dd0000c6,
0xb70ba2e718900029829729918929900016a0f910d10c0b029d2a02b417529d0002ed2ec1102e62e718c2e70002ec2eb18c2ec0000ec0c10f31a01d61000c10001d10c40ec1d010310102a00f0d203c06e07700f0000391d11d10001af0db1c41cc0d01af0000d61cd0291a60d20fe0fc21f1d10000c41d10a31010c400010403c2171a61030d20000d20d61a80d60001ad1ae1ab0d61ae0002011eb1ff0f32010001ee1ec2151ec0000b70ba0bb18b10f1102e02e12e00002ec2eb18b18a29a18b0002d62d41571b20000b00b12a11672d62d42d51791b10001aa1b51a80d51b50000b43121bf0001be1bf0dd1be0001b20021b10d700200008f09418809509025c2762330b80ba2560b92560002e91101841831822ea18725613012e13107e2560002562580af2560000ac0ae27611d0920930972310992760000442330ac0ad0ae27610a2550bb18810f1102e02e118800025418818800010f1101862e02e00002e201e25518825500010f18601e01e00025818810f1102e22e20002ec017,
0x26310928328612a14024928600010d10c0672ae1741740000602032fc23c1b12cf0b40b515a10d10c0672ae1740600002cf0b300e10d10c16429f2cf0002a12d20b22c72ce2cf1b21712cf0000b00b108f2a10aa1671b12d62d40b20571b10003100602980b60b70940b008f0aa0ab2360600000b80b90ba3120600b008f0aa0ab2360600002d21a710d10c2bb17e1712ab0600001000150601a01c50d30db0c01bb1f82f92031f41e131016a1622b810c0180b21130942980b80b90ba1bf16a0002ed2ec0bb11010f2e618c1872e42980002910bb2982970b91862ec29100017817915705705700008f1451420aa0ab24c16713a2d417815024a12a11326a1130002d21441420180180002b22b42b81752b80000b00b32d210c1621642b51620002d916a0b00b300e10d10c2bb17017b2ac16a0002ed28f2ec11028f0002df0b216a10c2b42b817516a0002b210c2dd2df1781791570572df00029d0b20b32b210c2dd2df1781790571552d917e1892990b82e70b609408f0aa0ab2362d9000,
0xba0bb2e82941101712902bb10d2900002360b923312909312b12a26324a10911628d07b10c01e2d02d117e11600026a2831090930000902330ac09312f11d26e2330000aa27009006f0000b929029411001e2e618701e0001632ce2d317006f16300010d2bd2b91631630002d12d32d51792d30000b20b32c42db2ce06f0952d62d417e17c2ba29115509615500009809609600017116d2ba15415206f17c2560aa0ab12624c12928224713706f00026a28210928200012812924a12900009027011f24c12e13124a2560000ad13427027f10a2700000ae0af11f27111f00010d2c42ba1632c40002032fc23c1b109428616400e0b20b32c72ce1581b206f15117105717c25609025c1220ae0af25d24b24d28013812200013f12624e10a1222801220000aa0ab24c24e1372472560002560aa0ab00e00e00010d10c2a129f16416400000e2d02d117c17d17e2e00672361b215f1570b915107d29012d18623500e0000b40b52561770aa1742d02d117d06715f1572d315117007d12912d,
0x27f2d400026413413226c13400024626226413c26400027128110a2810000740930ae0af27128110a07400012624c26b23d24609310913c26d09300013027f10926d26c26b13e26b00028127f13527f0000ab12624c07412813012b26a10911528707400012b12c26b28710912b00024609312b0740000b02b810c0181130b21130001e816a21619d1d51d62130d41c31c21a02f62fa1f806012216c0b00b108f0aa0ab1672a90b224c16910c2d62d407417e17c1682c615015626316b23e24609312b12200012813026723e10923e0002ac2aa1691690002d52ac2a91692a900010c1442d52d500009416c0b40b52bb1772bd1742d12d317c06f29017016d15415207d26309024012e13124a16c00024023b13510a26e24000012909312b24726311a11712127426300017523312907d09312d24726311a11712127407d0000902330b80b925812e13124a2330001551632bb16c2d310d10c2bd2ad17e16c00016e16c06f29017011f11616c0002bb2d010d2bb0000ab11f11f00011f09011f,
0x2e418c00015e17d0670670002ab29315316d1702c316d0000ba10e10e00029229429318c2930000b80b92e52e910e10e0000f41622b810c0180180000151a21002fa19d1970d42fa0000a10390291d11a60730fe0fc0e10e021f1fa0df0e100009c1e31e30000bc0e70791e31fe0f11e300000f0e70fa0bc0791e31fe0f10fa0000bc0eb18f0bc0000a00a10390290fa1d808e0f50bd0fa00009c1ec0a000f00f00000f0ee1df1eb0f10f21e80f019a2092fb00f0001ea00f1d403902907308e1a60fb0fe21f01c1dd2260c11eb2f900f0001220be0ef1bb1bd19d1f82f92f80db2591002031e11c31a23101130940af2780b31622d210d10c28f0b80b90ba2e510f2f129c1612b52b617b2f90002b929c2b317a29c0002b810c2d20b22d42782780000ab0ae0af2810af00012628a10910a2781380aa09013513326c27800024c26d26a13813800027127327812a27800028527f12b28a28a00009028328512c28500027f13513312828c12b12b0002d62d41780740aa0ad2810af13410923d,
0x19b0c90c807319b00008e1a62f62f80e91eb0ee19b0000870a301f19b1061000ff0850ff0001d00a30a30000c90c801f08501f00030203908702620c19c30319c00022c21704d1a53023020001e81ed1932f51930000150540fc05400020b08705f20b0000cf1af0d61b01cd0d01e31af0000fa1e30a00e11ec1ea1961e300018c19620b05f08719600008720f02f1060870000390291d11a60730fe0fc01c2260a51e80e502e1f81fa2010ee0332032001a02fc0f30d31961960000a51f80ee0ec0a50000f00ef20020530e0a50000a50390291d11a618c0730fe0fc01c2260e51e80f00ef20020530e18c00020b0a505f1e808702f0a61040a50000a520b0a500020d00520b10120b00030a05f02f0a50000a30a60a60000a60a50a60001ea1e90ee1ea0000391d11a60730fe0fc01c22621f0e41e81ed18c18c00018c0ed0e31e92fa21305f18c0002082040f20f31ea2fa01606505f20321319e2fb1001970d31bd0db1980180b10b40b50942d210c10e2940bb2ec10f16d06729218c187,
0xb00942d228f10d18a00010c2d21412d52d50000b20b32b810c2da18a08f1411431440aa13811511211424518a0000942ce2ed14e17e1710bb2ec09529511029618a2e618a0000870a31d41d20861061a11d20001910ee0ec30630600020b1f90391f900008e0c91d00391d62182130f330622d0860fe1dd3060002011fd2f81910ee0ec0f319a03308e0c91d01d60390330000c90c81d40730c900020b30a0330e503921305422d1a10330000f70ff2011fd0392f82f619130a0f321303b19a0c80e51a603b00009e18e0010bf09e0000a00ff0392f61f90f70001fd2000f71fd00019b2f62182133052f60000ee0f10f71f80f700020b0ff0ff00002e30a21b1f90000e72081e61fe1f90a00a10e60f10392052c10e007304e0861e60002c10e91a604e0c82c10000ea0eb20820920619a2fc2080001e60eb0791fe1e600006a0071e618f2fb1e60000eb0f807907900008e1a62f62f80860fe1dd1eb0ee2f600030630522d0861de2f81910ee0ec1dd1d60f33050001eb1dc1de0f31de000,
0x20219106d0d422d19d0fe0da1a31a30001e00a000209a1f61f31ea1e81ed20b0391931940f00860ee1df0f220720921b21b00007304e08608600009a0a01e00fb30e0e321621b03f06d21b0000db0dd1bd1b919319300009a0a01e00e70a11f11f31fe0a20e21f70ea0df2070470e31f30001e00a009a1f902e1ea0a103922804e0e01f61f50e61f60000860fe22822800009a0a00a00000021e01e000000209a09a0000021ae2f80020001af1aa1a81a91b50db0dd0d50d71b91cc19c1e61ec1ea19309e0a003b1c40331f93062f81eb0ee0ec1d203918a1d60f32050c31d50fb0fc04e2f80000c91a60860fe0fc0e90732281de21f0f31001f40540af31018a2bb0b20b32b812611211508f1411430aa24613811418a0000940bb09506f09013828211510912a2871150000ba0bb2ed0bb00009523409500027013810911227f1120000aa2702700002d52b80b02d22bb10d17b29e2cb1612bb00018a0b80b90ba2e51bf10f2d52b80b00941a72bb2ea17117b17f18129518a00018a2d52b8,
0xe30000e31ec0e30001e00a009a22c1ec0e70a11fc0390ee04d0f50e01ec0000a009a1e020b03920a22c21704d0660362210160270e01fb22c0001e01ea1b42010270270001e009a0a00020f320b0390861f31ea1b41b71a321b1be1fa0ed0e321330a1931ba1941ca2f31021912fd0d30da19d0e30001b71b80db1b61ba22d1b70001e009a0a00a120b1ea20b00009a1e00020a00390860fb1f31ea1b41942f30ee0f01df1920f10f22072090e321821321406d2fd1041a403f22d0da0fe02822d0001e01f30e01f61fb1f300009a0a01e01ec0e70a11fc0390ee0860f50e00f300021b1a31a30000a009a1e01a30a120b1ea1a30000390860fb1a31a30001a31fb1ea1fa1a30000e71fb0ee0f51fb00000209a1b41fa1932072041940f30f21df1fa0000a009a1e01fd30a0ef2131fa1000e42191fa00000209a09d1e81b31b41902f21b40001e00e01ea2011a31a300009a0021a309d1e81b31b41902f21a300009a0a00021e00ed0e31fb21821321430a1041931941b61ba1020f62f32fd,
0x1fc1fb0a10390860860001fb0a11fc0e31f31fc0000390a10e31fc0a01e009a20a21704d0660360e02211fb0161fb0000e70390a11e00e30f31fc04d0ee0e00f51fc0000a10390390000e30a009a0a10a10000e30e70e70000e309a00209b]

theorem ψ5 : ∀ v, v < 24 → (Tm 0xc289).testBit v = true → v < 4 ∨ (7 ≤ v ∧ (0xc289 : Nat).testBit (v - 7) = true) := by decide
theorem ψ6 : ∀ v, v < 24 → (Rm 0xc289).testBit v = true → 4 ≤ v ∧ ¬ (7 ≤ v ∧ (0xc289 : Nat).testBit (v - 7) = true) := by decide
def τ9 : δ3 0xc289 ψ θ κ Γ = true := by decide +kernel
def υ0 : α9 12 12 4095 255 1022 59 (γ6 β2 ψ θ κ Γ) (γ7 ψ θ κ Γ) α6 = true := by
  decide +kernel

-- params: depth 12 tokBits 12 tokMask 4095 perChunkM1 255 steps 1577 chainFuel 69 nfixed 1179
def β3 : Nat := 0x800000008088b000000000000000000000000000000000000000000000000000000100010103e000000000000000000000000000000000000000000000000000000000000045c00000000000000000000000000000000000000000000000000000000000000280003fffffffffffffffffffffffffffffffffff
def Δ : List Nat := [0x7,0xd,0x20104,0x2804,0x80804,0x22004,0x402004,0xa0004,0x20108,0x2808,0x80808,0x22008,0x402008,0xa0008]
def ν : List Nat := [0xf0,0x800070,0x4b0,0x10b0,0x40b0,0x400b0,0x100430,0x801030,0x104030,0x810030,0x840030,0x900030,0x4d0,0x10d0,0x40d0,0x400d0,0x10450,0x801050,0x104050,0x810050,0x900050,0x200490,0x41090,0x204090,0x240090,0x9210,0x801210,0x104210,0x204210,0x108210,0x210210,0x810210,0x900210,0x108410,0x208410,0x210410,0x49010,0x841010,0x248010,0x4e0,0x10e0,0x40e0,0x400e0,0x4260,0x801060,0x2004a0,0x410a0,0x2040a0,0x2400a0,0x9220,0x801220,0x104220,0x108220,0x208220,0x210220,0x810220,0x900220,0x108420,0x208420,0x841020,0x248020,0x2004c0,0x410c0,0x2040c0,0x2400c0,0x9240,0x801240,0x104240,0x204240,0x810240,0x900240,0x108440,0x208440,0x841040]
def ξ : List Nat := [0x35,0x55,0x65,0x39,0x59,0x69,0x71,0x382,0x10182,0x800182,0x294,0x8094,0x100094,0x20214,0x1414,0x80414,0x8814,0x3014,0x201014,0xc014,0x44014,0x404014,0x180014,0x280014,0x10124,0x200124,0xa24,0x1824,0x5024,0x44024,0x404024,0x50024,0x140024,0x280024,0x600024,0x20244,0xc44,0x40444,0x800444,0x8844,0x100844,0xa044,0x202044,0x28044,0x60044,0x220044,0x140044,0x300044,0xa00044,0x384,0x10184,0x800184,0xa84,0x400284,0x8884,0x100884,0x808084,0x500084,0xc00084,0x1504,0x800504,0x11104,0x201104,0xe04,0x1c04,0x5404,0x44404,0x804404,0xc0404,0x880404,0x101804,0x7004,0x203004,0x15004,0x54004,0x444004,0xc04004,0x70004,0x150004,0x1c0004,0x540004,0xa80004,0x100098,0x318,0x618,0xa18,0x2218,0x20218,0x1418,0x80418,0x3018,0x101018,0xa018,0xc0018,0x180018,0x328,0x10128,0x200128,0xa28,0x400228,0x1428,0x8828,0x5028,0xc028,0x404028,0x88028,0x50028,0xc0028,0x280028,0x20248,0xc48,0x40448,0x800448,0x100848,0x5048,0xc048,0x808048,0x140048,0x300048,0xa00048,0x10188,0x800188,0x400288,0x8888,0x100888,0x808088,0x500088,0xc00088,0x708,0x1508,0x800508,0x11108,0xa00108,0x1c08,0x5408,0x44408,0x804408,0xc0408,0x880408,0x101808,0x7008,0x15008,0x301008,0xe008,0x1c008,0x80c008,0x54008,0x444008,0xc04008,0x888008,0x70008,0x150008,0x1c0008,0x540008,0x700008,0x2b0,0x200130,0x630,0xa30,0x2230,0x20230,0x40230,0x1430,0x80430,0x201030,0xc030,0x44030,0x88030,0x280030,0x650,0xa50,0x2250,0x20250,0x40250,0x800450,0x8850,0x201050,0xa050,0x44050,0x28050,0x88050,0x808050,0x220050,0x140050,0x280050,0x300050,0xa00050,0x390,0x10190,0x800190,0xa90,0x400290,0x8890,0x100890,0x18090,0x808090,0x110090,0x500090,0xc00090,0x710,0x201110,0x220110,0xa00110,0xe10,0x40610,0x2a10,0x22210,0x60210,0x440210,0x80c10,0x5410,0x44410,0x804410,0xc0410,0x880410,0x101810,0x88810,0x180810,0x7010,0x203010,0x15010,0x111010,0x301010,0xe010,0x222010,0x602010,0x1c010,0x80c010,0x54010,0x444010,0x38010,0xa8010,0x150010,0x2a0010,0x380010,0xa80010,0x700010,0xe00010,0x8000e0,0x200160,0x660,0xa60,0x40260,0x40460,0x8860,0x201060,0xa060,0x202060,0x44060,0x18060,0x220060,0x140060,0x280060,0x300060,0xa00060,0x3a0,0x8001a0,0xaa0,0x4002a0,0x88a0,0x180a0,0x8080a0,0xc000a0,0x720,0x201120,0x220120,0xa00120,0xe20,0x40620,0x2a20,0x60220,0x440220,0x5420,0x44420,0x804420,0xa820,0x88820,0x180820,0x203020,0x15020,0x111020,0x301020,0xe020,0x222020,0x602020,0x1c020,0x80c020,0x54020,0xc04020,0x70020,0x150020,0x2a0020,0x380020,0xa80020,0x700020,0xe00020,0x3c0,0x8080c0,0xc000c0,0x201140,0xa00140,0xe40,0x40640,0x2a40,0x60240,0x440240,0x1c40,0x80c40,0x5440,0x44440,0x804440,0xc0440,0x101840,0xa840,0x88840,0x180840,0x7040,0x203040,0x15040,0x301040,0xe040,0x2a040,0x222040,0x602040,0x80c040,0x54040,0x444040,0xc04040,0x38040,0x150040,0x2a0040,0x380040,0xa80040,0x700040,0xe00040]
def Θ : List Nat := [0x810206,0x209c,0x211c,0x8011c,0x241c,0x2081c,0x1201c,0x80201c,0x2401c,0x20401c,0x42001c,0x82001c,0x200ac,0x2082c,0x12002c,0x10cc,0x20cc,0x40cc,0x200cc,0x400cc,0x800cc,0x94c,0x214c,0x8014c,0x10014c,0x1024c,0x1084c,0x2084c,0x1204c,0x2404c,0x12004c,0x42004c,0x248c,0x2048c,0x2108c,0x4208c,0x8208c,0x2408c,0x8408c,0x490c,0x4090c,0x40090c,0x4210c,0x8210c,0x10210c,0x8410c,0x10410c,0x10810c,0x40810c,0x920c,0x8120c,0x80120c,0x8420c,0x10420c,0x20420c,0x10820c,0x20820c,0x10240c,0x20840c,0x40840c,0x12040c,0x2480c,0x21080c,0x42080c,0x82080c,0x24080c,0x42100c,0x48100c,0x90200c,0x24800c,0x92000c,0x2134,0x4134,0x4834,0x24034,0x420034,0x820034,0x480034,0x20d4,0x200d4,0x800d4,0x954,0x2154,0x4154,0x80154,0x400154,0x10854,0x20494,0x21094,0x24094,0x4914,0x40914,0x400914,0x42114,0x82114,0x102114,0x84114,0x480114,0x12414,0x102414,0x410414,0x120414,0x24814,0x204814,0x210814,0x410814,0x420814,0x820814,0x240814,0x840814,0x421014,0x821014,0x481014,0x92014,0x812014,0x842014,0x902014,0x124014,0x490014,0x20e4,0x2164,0x400164,0x420064,0x24a4,0x204a4,0x210a4,0x810a4,0x420a4,0x820a4,0x240a4,0x4924,0x40924,0x400924,0x42124,0x82124,0x102124,0x84124,0x104124,0x480124,0x12424,0x102424,0x120424,0x420424,0x24824,0x420824,0x820824,0x421024,0x481024,0x902024,0x124024,0x24c4,0x204c4,0x210c4,0x810c4,0x420c4,0x820c4,0x240c4,0x840c4,0x4944,0x40944,0x400944,0x42144,0x82144,0x102144,0x84144,0x104144,0x480144,0x81244,0x90244,0x120444,0x420444,0x24844,0x410844,0x420844,0x820844,0x840844,0x421044,0x821044,0x812044,0x842044,0x124044,0x490044,0x802038,0x24038,0x420038,0x820038,0x20d8,0x958,0x2158,0x4158,0x80158,0x12058,0x20498,0x21098,0x81098,0x24098,0x84098,0x4918,0x40918,0x400918,0x42118,0x82118,0x102118,0x84118,0x480118,0x102418,0x120418,0x420418,0x24818,0x204818,0x210818,0x410818,0x420818,0x820818,0x240818,0x840818,0x421018,0x821018,0x481018,0x842018,0x902018,0x124018,0x20e8,0x968,0x2168,0x10868,0x24a8,0x204a8,0x210a8,0x810a8,0x420a8,0x820a8,0x240a8,0x840a8,0x40928,0x42128,0x82128,0x102128,0x102428,0x120428,0x420428,0x420828,0x820828,0x840828,0x821028,0x481028,0x812028,0x842028,0x902028,0x124028,0x920028,0x24c8,0x204c8,0x210c8,0x810c8,0x420c8,0x820c8,0x240c8,0x4948,0x40948,0x400948,0x42148,0x82148,0x102148,0x84148,0x480148,0x81248,0x84248,0x90248,0x12448,0x24848,0x410848,0x810848,0x420848,0x820848,0x421048,0x92048,0x812048,0x842048,0x920048,0x800f0,0x4930,0x40930,0x400930,0x42130,0x102130,0x84130,0x480130,0x120430,0x420430,0x410830,0x810830,0x420830,0x820830,0x421030,0x210d0,0x820d0,0x4950,0x40950,0x400950,0x42150,0x82150,0x102150,0x84150,0x104150,0x408150,0x480150,0x90250,0x420850,0x421050,0x902050,0x820e0,0x400960,0x82160,0x102160,0x408160,0x480160,0x420460,0x410860,0x92060,0x490060]
def α7 : List Nat := [
0xdd0dd0000160dc0dc00000b0db0db0000040da0da0000400640670d90d900003d07e0840d80d800002203d0400d70d700002805f0650d60d600002005f0640d50d50000200520570d40d400005107b0860d30d300002707b0820d20d200002705e0650d10d100001f0510570d00d000001805e0630cf0cf0000180510560ce0ce00000d07b07e0cd0cd00000d01f0220cc0cc00003805c0670cb0cb00001605c0630ca0ca00000b03803d0c90c900000405c05f0c80c80000860c70c70000820c60c60000560c50c500007e0c40c40000280c30c30000380c20c20000160c10c100000b0c00c00000040bf0bf0000860be0be0000840bd0bd0000820bc0bc0000560bb0bb00007e0ba0ba0000520b90b90000380b80b80000160b70b700000b0b60b60000040b50b500004d0b20b20000700b10b10000340b00b00000470af0af0000140ae0ae00002f0ad0ad00004d0ac0ac0000700ab0ab0000340aa0aa0000470a90a90000140a80a800002f0a70a700008a08b0a60a600008908a0a5089,
0x4f10910900001d10810800000210710700000107907a10610600000102502610510500000100200310410400008c08d08e10308e00008b08d08e10210200008b08c08e10110100008b08c08d10010000008a08d08e0ff0ff00008a08c08e0fe0fe00008a08c08d0fd0fd00003d07e0840fc03d00002005f0640fb0fb0000200520570fa0fa00005107b0860f90f900002707b0820f80f800001805e0630f70f70000180510560f60f600000d07b07e0f50f500000d01f0220f40f400003805c0670f305c00001605c0630f20f200000b03803d0f10f100000405c05f0f00f00000400640670ef0ef00003d07e0840ee0ee00002005f0640ed0ed0000200520570ec0ec00005107b0860eb0eb00002707b0820ea0ea00002705e0650e90e900001f05e0640e80e800001f0510570e70e70000180510560e60e600000d07b07e0e50e500000d01f0220e40e400003805c0670e30e300001605c0630e20e200000b03803d0e10e100000405c05f0e00e000007e0df0df0000180de0de000038,
0x7c08014014000001903b03f13f13f00000e01901b13e13e00000a00e00f13d13d00000600900a13c13c00000c05d06113b13b00000c02602a13a13a00000507a07c13913900000500c00e13813800006a07908813713700004f06a07713613600001d07908113513500000704f05313413400000701d02113313300000206a06c13213200000200700913113100000107907a13013000000102502612f12f00000100200312e12e00008712d12d00006912c12c00005a12b12b00006612a12a00004212912900003612812800006212712700002312612600005312512500002112412400007c12312300003b12212200000a12112100003012012000007811f11f00006811e11e00005a11d11d00004111c11c00007111b11b00003f11a11a00001b11911900000f11811800000911711700005d11611600002611511500006811411400005b11311300007111211200003f11111100002411011000006110f10f00001510e10e00002110d10d00004610c10c00000e10b10b00003010a10a,
0x206a06c17717700000107907a17617600000102502617517500008717417400006917317300005a17217200008117117100002417017000001b16f16f00005316e16e00007c16d16d00003b16c16c00000a16b16b00003016a16a00006816916900004e16816800004116716700004b16616600007116516500002416416400001b16316300002116216200000e16116100006c16016000000915f15f00005d15e15e00002615d15d00000315c15c00005b15b15b00004e15a15a00002315915900005415815800001515715700004615615600000e15515500003015415400001215315300000915215200000615115100000315015000004f14f14f00006808508714e14e00005a07507714d14d00004e05a05b14c14c00004105805a14b14b00003704104214a14a00007108008814914900003f07107514814800002c03f04114714700001b02a02c14614600001506106214514500001501b01c14414400000f05305414314300004607c08514214200003b04604e141141000019,
0x91a71a70000061a61a60000681a51a500004b1a41a400003f1a31a30000241a21a20000611a11a10000461a01a000000e19f19f00003a19e19e00003019d19d00001219c19c00000919b19b00000619a19a00005d19919900000219819800006907707819719700005a07507719619600004e05a05b19519500004105805a19419400003704104219319300004b08108519219200007108008819119100003f07107519019000002c03f04118f18f00002408008118e18e00002402c02d18d18d00001c02302418c18c00005406106918b18b00001b02a02c18a18a00001501b01c18918900000f05305418818800004607c08518718700003b04604e18618600001907c08018518500001903b03f18418400000e01901b18318300000a00e00f18218200005d07a08718118100000c02602a18018000000507a07c17f17f00000500c00e17e17e00000300500617d17d00006a07908817c17c00004f06a07717b17b00001d07908117a17a00000704f05317917900000701d021178178,
0x1501b01c1d71d700004705305b1d61d600002104704b1d51d500000f0530541d41d400004607c0851d31d300003b04604e1d21d200001907c0801d11d100001903b03f1d01d000000e01901b1cf1cf00000a0460471ce1ce00003a06c0751cd1cd00003003a0421cc1cc0000120300341cb1cb0000090120141ca1ca00000603a03b1c91c900000600900a1c81c800005d07a0871c71c700002f05d0661c61c600000c05d0611c51c50000030050061c41c400006a0790881c31c300004f06a0771c204f00002504f0581c11c100001d0790811c01c000001d02502d1bf1bf00000704f0531be1be00000701d0211bd1bd00000206a06c1bc1bc0000020070091bb1bb00000107907a1ba1ba0000010250261b91b90000010020031b81b80000871b71b70000691b61b60000681b51b500005a1b41b40000661b31b30000811b21b200004b1b11b10000361b01b000003f1af1af0000231ae1ae0000611ad1ad0000211ac1ac00007c1ab1ab00003a1aa1aa0000301a91a90000121a81a8,
0x20820800005d07a08720720700002f05d06620602f00000c05d06120520500000300500620420400006a07908820320300001d07908120220200001d02502d20120100000701d02120000700000206a06c1ff1ff0000020070091fe1fe00000107907a1fd1fd0000010020031fc1fc0000871fb1fb0000691fa1fa0000681f91f900005a1f81f80000661f71f700002d1f61f600003f1f51f50000621f41f40000231f31f30000611f21f20000211f11f100003b1f01f000003a1ef1ef0000091ee1ee0000061ed1ed00005d1ec1ec0000791eb1eb0000780870881ea1ea0000690770781e91e90000680850871e81e800005b0680691e71e700004d0660681e61e600004105805a1e51e500003604b04d1e41e400002d0360371e31e300003f0710751e21e200002c03f0411e11e10000240800811e01e000002402c02d1df1df0000620700781de1de0000340620661dd1dd00001c0230241dc1dc0000540610691db1db00002a0540581da1da00001b02a02c1d91d90000150610621d81d8,
0x1903b03f23223200000e01901b23100e00000a04604723000a00000a00e00f22f22f00003a06c07522e22e00003003a04222d22d00000901201422c22c00000603a03b22b22b00000600900a22a22a00005d07a08722922900000c05d06122822800006a07908822722700001d07908122601d00000100200322522500007808708822422400006907707822322300006808508722222200005b06806922122100004d06606822022000004105805a21f21f00003704104221e21e00007108008821d21d00002c03f04121c21c00002408008121b21b00002402c02d21a21a00006207007821921900003406206621821800001c02302421721700005406106921621600002a05405821521500001b02a02c21421400001506106221321300004705305b21221200002104704b21121100001402102321021000001907c08020f20f00001903b03f20e20e00000e01901b20d20d00003a06c07520c20c00003003a04220b20b00000901201420a20a00000603a03b20920900000600900a,
0xa60432602600000a603825f25f0000a602e25e25e0000a601625d25d0000a601025c25c0000a600b25b25b0000a605925a25a0000a60322592590000a602e2582580000a60832572570000a60742562560000a60632552550000a60352542540000a607f2532530000a602b2522520000a60322512510000a60132502500000a604424f24f0000a601124e24e0000a601024d24d00008902707b08224c24c00007808708824b08700006907707824a07700006808508724908500005b06806924824800004d06606824706600004105805a24624600002d03603724503700007108008824408000003f07107524324300002c03f04124202c00002408008124124100006207007824007000003406206623f23f00002303403623e23e00001c02302423d01c00005406106923c05400001b02a02c23b23b00001506106223a01500001501b01c23923900004705305b23804700002104704b23704b00001402102323623600000f05305423500f00003b04604e23404e00001907c080233019,
0x520592882880000a602006d0722872870000a602005f06428605f0000a60130520552852850000a601f05e06428401f0000a601f0510572830570000a601805e0632822820000a60180510562812810000a601804504a2802800000a600d07b07e27f27f0000a600d04504827e27e0000a600d01f02227d27d0000a601e06b07227c27c0000a601e05005727b27b0000a601705005627a27a0000a601704404a2792790000a60110500552782780000a60110440492772770000a601103903e2762760000a600806b06e2752750000a600803903c2742740000a600801701a2732730000a601604304a2722720000a601602e0352712710000a60100430492702700000a601003803e26f26f0000a600b02e03326e26e0000a600402e03126d26d0000a600401001326c26c0000a607426b26b0000a605926a26a0000a60352692690000a602b2682680000a60322672670000a60292662660000a60272652650000a60502642640000a60442632630000a60112622620000a6008261261000,
0x3206e0742b62b600002906e0732b52b50000290600652b42b400001a0600632b32b300001a0320352b22b20000310520592b12b100002806d0732b02b00000130520552af2af00001302802b2ae2ae00004406b0762ad2ad00001704404a2ac2ac0000110500552ab2ab0000110440492aa2aa00001103903e2a92a900000806b06e2a82a800000803903c2a72a700000801701a2a62a600001602e0352a52a500000b02e0332a42a400000402e0312a32a30000292a22a200006b2a12a10000442a02a000001729f29f00001129e29e00000829d29d00004329c29c00002e29b29b00001029a29a00007629929900008329829800007429729700003529629600001a2952950000172942940000112932930000a60590830862920a60000a60400640672912910000a605507f0862902900000a604806f07628f28f0000a603306f07428e28e0000a603c06006728d28d0000a603207d08328c28c0000a603206e07428b28b0000a602906006528a28a0000a601a0320352892890000a6031,
0x40100132e22e20000350560592e12e100005507f0862e02e000004806f0762df2df00003306f0742de2de00003207d0832dd2dd00003206e0742dc2dc00001a0320352db2db00003106d0742da2da0000310520592d92d90000130520552d82d800001302802b2d72d700004406b0762d62d60000170500562d52d500001704404a2d42d40000110500552d32d30000110440492d22d200001103903e2d12d100000806b06e2d02d000000803903c2cf2cf00000801701a2ce2ce00001602e0352cd2cd0000100430492cc2cc00001003803e2cb2cb00000b0430482ca2ca00000b02e0332c92c900000402e0312c82c80000040100132c72c70000742c62c600006b2c52c50000112c42c40000102c32c300004c0730762c22c20000350560592c12c100005507f0862c02c000003e07f0842bf2bf00002b07f0822be2be00002b04904c2bd2bd00004806f0762bc2bc00003307e0832bb2bb00003306f0742ba2ba00003c07d0842b92b900003c0600672b82b800003207d0832b72b7000,
0x1604304a31031000001602e03530f30f00000b04304830e30e00000b02e03330d30d00000402e03130c30c00002b30b30b00004430a30a00001730930900001130830800000830730700001030630600008330530500007430430400003530330300007f30230200004c07307630130100003505605930030000003e07f0842ff2ff00002b07f0822fe2fe00003307e0832fd2fd00003306f0742fc2fc00003c07d0842fb2fb00003207d0832fa2fa00003206e0742f92f900002906e0732f82f800001a0320352f72f700003106d0742f62f60000310520592f52f500002704504c2f42f400000d0450482f32f300004406b0762f22f20000170500562f12f100001704404a2f02f00000110500552ef2ef0000110440492ee2ee00001103903e2ed2ed00000806b06e2ec2ec00000803903c2eb2eb00000801701a2ea2ea00001604304a2e92e900001602e0352e82e80000100430492e72e700001003803e2e62e600000b0430482e52e500000b02e0332e42e400000402e0312e32e3000,
0x3106d07433c33c00003105205933b33b00001305205533a33a00001105005533933900001104404933833800001103903e33733700000803903c33633600001604304a33533500001602e03533433400001004304933333300001003803e33233200000b04304833133100000b02e03333033000000402e03132f32f00000401001332e32e00002932d32d00001132c32c00000832b32b00001032a32a00003505605932932900005507f08632832800003e07f08432732700004806f07632632600003307e08332532500003306f07432432400003c07d08432332300003c06006732206700003207d08332132100003206e07432032000002906e07331f31f00002906006531e06500001a06006331d31d00001a03203531c31c00003106d07431b31b00003105205931a31a00001305205531931900004406b07631831800001704404a31731700001105005531631600001104404931531500001103903e31431400000806b06e31331300000803903c31231200000801701a311311000,
0x806b06e36736700000803903c36636600000801701a36536500004336436400005908308636336300003e07f08436236200002b07f08236136100002b04904c36036000003306f07435f35f00003207d08335e35e00003206e07435d35d00002907d08235c35c00002906e07335b35b00001a03203535a03500001302802b35935900002704504c35835800001804504a35735700000d04504835635600004406b07635535500001704404a35435400001105005535335300001104404935235200001103903e35135100000806b06e35035000000803903c34f34f00000801701a34e34e00001602e03534d01600001004304934c34c00001003803e34b34b00000b04304834a34a00000b02e03334934900000402e03134800400000401001334734700005908308634634600003505605934534500005507f08634434400003e07f08434334300002b07f08234234200004806f07634134100003307e08334007e00003c07d08433f33f00003207d08333e33e00003206e07433d33d000,
0xe320e0e000020321d2240e221d0002250192410fb0fb0000f20f709e22501d1eb1fd20220301e2250002270800870f208700004c07307638c04c00002b04904c38b38b00002906e07338a06e00003106d07438906d00004406b07638804400001e06b07238701e00001105005538638600001104404938538500000806b06e38438400001004304938338300005507f08638238200003306f07438106f00003206e07438038000002704504c37f02700004406b07637e37e00001e06b07237d37d00001705005637c01700001704404a37b37b00001105005537a37a00001104404937937900001103903e37803900000806b06e37737700000803903c37603c00000801701a37501a00001004304937437400000b02e03337302e00003306f07437237200003207d08337137100003206e07437037000002907d08236f08200002906e07336e36e00003106d07436d36d00003105205936c05200004406b07636b36b00001704404a36a36a00001105005536936900001103903e368368000,
0xe50e60e721b3090002b72b21490eb0000a80a92e72cc0ff29f0000fd0ff2a129f0ab11f1482ee2b80a92a100017219535504f0000b13093383393371953090000a20f00da1f208e0f112e1c30001c31bc1bc0000960cb0c90e01a10cb0000f90f62411040001051ef1ee3661050000e50a00e72021050000cb0c91db10600008722e0f509000022e0a012e3771ee12e00010010230930900022e22b0a03770a312e0001023373391721300003523090af19031230900013024c24c00014f17931314f00027c1081332a812f00012e12f09010410510624c24c00013013513727c1da0000ae0b032033d1000d30000b117c0cd32e3471020cd00017f1873383521020cd0000cd0d20d31da0d20001bc04f0d31bc0000e50ea0eb2150e50001fe09a09a0000e00e80962010070e91fc09a20100009a1b909a0001ba1b91b900009a20e1bc09a0001b81b90d21b900009a1bb19836720e0000fb22908521d20e0fb00020e0e02020e820e0000e80ed0ef2090e80001fb20722204420e0000e00e2,
0x24303d03c22803d0000d20ce1c01db0cc1e50000960ca05c0971f502700e00000e2320f12320000bf1f51f50000d20990ce1e80a01061e50270270001c81c91060c90c21981d82430cb22f3770e10db1ea1f523b1f80e61ef0f80f42411f50001b90ed0ca00e1c70bf0d21c40ed0001b90ca0c01c50ed0000f80192410fa0f400f01900037e1e71ce1d20ce0c91d822f1980cb0db1b80f50f42411ce0000a019a12e1b80000b70b80b31f51980000fa0c724123b00001505437a22f0000f10c205422f0fa0bf1041c90a009910400002c23b0f102c00019a1980da0e01ef12e0ee2050ee0000bd0be0bc21f20e00008f1382e31ba0000d90d71d80e80001c11bf0d00d41c90d90d71d80e90000471c11bf0d40c71d304b0000c30c61d30470002e42fc2fd1372fd00009609709f05c0000f005c2320f000004700a04b0fa00a0001e41e60d91fc0002a62a72a81480070000a70aa0ac2ee1fe0002081f10ec2150000e50a01fb0f60f505424c00008f24c08f0002211a41a00ec1a000030920b,
0x1a71f51c909b09c0a31a700009e2020c91ad0f11f50da0db20d0b70cb1f500020208e1ef0b81f500009e0ed1f501900a22c0a024324300020209e00f0ca0bf0971040272431ce1c91e91de19822f0cb0e10db1ef24300009e1bc0d009804b00f0770f122d37d0471c11bf0d40ce1d21d304400f00020209e0e00e50a02070a00000e009e2020ee21d2072220441b81ef1ee36604400009e0ee0b40bd1ef0ee00009e0fb2410e537d1bf1c00c30d10d20ee0bc0bd21e20c2091ef06d37d0000fa04b24104b00037937e0e90980d11c00e80980002020e00e000020209e09e0000961b92022020000f002c0ed2321f51f500000e2480850fa0f801c03d0960ca05c0971f50a00991f50001bc2020d01ec37703d0d11c10e937a03d00000e1bc2021ec0d037707007703d0d108704b0e937900e0000c31c90d11e50d10001bd1be1bb0d00d00002282291ec1ec0000870770c60c71c10980000982022020001ff0e521d2022010e40e72162020001ff09a1ff0000e009f1ec2052070df1ec000087,
0x20209e0fe0ff2940a708f2b229f1a700020420920819a36618b0000e009e20200a01922c0a01a71bc0d01e500f0d80d70d91bf0d618b20521631d0da20920819a36631d0000e009e08e1f21050f131d00020209e0e120c20b2090da08e1ef1ee36e0f10a337021c21f0541cb1e41a90bb0fa2411ce2810fe0ff2ac2950a718b0001fe2fe16f08f1091081072ef2f50ab10b28e09309414f28126427b17028100017b14f14f00009e33410200426a18b28e0b119634b28e00018318215518b31d18b00020232f33033418333400009e0912e310b27125e26e16f16f0000ad0b00b21ce1ce0003523151011ce00009e2e72e614102700009e0a80a92e72e10000e009e2952ac08f1151162e32b31390a82fe2fe0002a62ac0a92ac0002022952e12cd13429500009e2021d81db1ad0f13690e10db1ef0d70000e02052132161a13693690000d70d81c00d80000cf1e51e500009e2020e01aa1c91cc0f100f2090e10dd1f200f00009e0e02020da08e1f20e120c20b36d00f00020209e0ca097099,
0x2ac16f13533410710909309414f34505717016f0002020fe0ff2ac0a708f2cd2810003701cb1e41a91ce2810fe0ff2ac2950a729500009e0e02f620c20b1ef3670f120a0541f20fa1ba0272122110ec21200036b1fc11802702700009e2020270a80a929f2e108f0ff2d202700002709133010e2b234b0fe0270000a71fe2a60fe10e00020209e0b10cd34c3473211560cd00020209e10110230432f3300cd18232133000009e20208f2a60fe1fe34b1011023040b10cd3210af3333380930270002fd28902708f26109334b28b0ab1362ef34b00009e09134b28b0ab0272e202700009e0b119034b34b0000a80a92e12ee08f2e100009e0ae0af35236034c1752fd0000ad0b00b233835210211800009e2020912e316f1420b00b226033310216f00020209e08f2e329f1392fa1a70000e01f91b136b1ba0002020e009e0e13660bd2132161f221d1fb2223680ec0f109036b1cb21b22d2f62481b10fa2f600009e1a71fe2fd1ba11810e10b2ee2f62e30a91372fa2f60002b2294118118000,
0x2fe0000ae0b035e02702700009114f08f2642ac1092640002023633450b00b235333314f3620000ad3340910933630001023183180003180ad33409109331800009308f0930003450b00b231831800033414f34633b34518534500013516210233409108f2ac09310910814f27a27b17017000016200435e3630ae36236119416200009e17617f0040040001620ae0b135e02709114f17a08f12f26413616200009e0041871850270a708f25e0270002612790a902700009e35316f35114f19633425e30308f0a80ab26112f1621620002020ad0b00b231835135319314f19636135933318516f3030a82fa27208f1da26116213500009e2e327214227200009e25c26208f3030000a70aa26216f00020210110231833317c17b34431800029520a21116f29500020216f0ad0b00b235210110233314f34433a17c31334118216f00020216f30534b0fe0ff2960aa0ac10e2cc1342d82e013d1372df16f0001fe2e134b34b0001011023033053041913050001e41a92811fe2e134b1a72fa102,
0x14f08f34433a17117c18512f27a1361930002fd34e35034f1903020000e00ad36315d15e1022fd34b35b0652810b13603591563590001932fd34e35034f1901930002021011023450b00b21ce3143021fc19317437106521133314f17c33a3411821930001b90ca1c71f50d21cd00f1f500009e2020f002c2321ec2432410a00cf0cf0000cf1b90ca1c71f50d21cd00f0cf00031d0cf0cf0000cf0990cf0000f82410fa0f40542410000d80c90cf0cf0000cf0d70c80cf0000c80d60d51bf0c80001c80cf0cf0001cd00f0d80002021e50970990990000c90d80c900009e2020d70ca0cf1bc00f0d91bf1c018b0da08e1700cf0000e020209e1701f42391a80f11ef0e136820517000020209e0e021220502f2070e120e0bc20c1ef21c21f0f10ec0540fa2412950661f91b12811702103701cb0042fe1011023450b00b23151700000ad36315d10200435e3610ae0040001703183622fe0ad00415d35e3610ae17000009e26402735316f3513473031952fe1840a82fa27208f1092792f5142,
0x10e2b230200020209e0a80a929f2d208f2120001fe2e12f730200021f1f60ec1f60000e020209e2052070e10bc1ef21f0f10ec0541f60fa1e40000e020209e00a22c1ee0a320502f2070e120e0bc3711ef21c1e41a90f12810541fe2e830008f1092ac3000000e020209e1280f11ef0e12052132f63681a81280002020e00150541f22120fa0e102f20720c1ef20e0bc21c21f0ec3021281280000e018c0ad36315c15d15e0041020661a92fd34b35c0fe0ff29612a12012801f28218e12800012f1353530ae0b134e18c1623701e41a92812fe18c00020220a21116234b0fe0ff2811fc2960aa0ac10e2cc1341da2e01620000661b116228116200009e35335114f1951943473523611850660163530000e00b00b23520661f91b12812fe20a1351350001011023450b00b212f3701cb1e431512f00020220a21133309114f08f34433a17a17c18512f27a13612f0001cb1e41ce3590000870853593021021933020001933452103701cb1e41ce1930002021931cb3712113050b00b2333091,
0xe01a51a50000e01a11a10000e01991990000e01691690000e015e15e0000e011f11f0000e011e11e0000e011611600009e0f20f200009e0f10f10002020e10e100020209e0dd0dd00020209e0dc0dc00020209e0db0db00020209e0da0da00009e0c20c200009e0c10c100009e0c00c000009e0bf0bf0002020b80b80002020b70b70002020b60b60002020b50b500020209e0b30b30000e02022f620510b0fe0ff2811fc37129620a2110a70aa0ac2a62cc1342d82e013d1372df10b00020209e3001f523f1b02e13712b22ea20a21108f0912cd2e91152f80ab2e210b10c31825d25c25b18910b00009e36720a21136b1fc2943001f523f1182e13052b22ea2fd08f0912e90cd10c28b2e20ab2f600009e2e82f708f0a92f01f50000a70ac2f03000000fe0ff2942960a729400009e2021f50990d80c90d70ca0d90c81bc0d01bf1c018b0da08e3003023020000e02021281e43020e12f62131a836830200009e0e020c1ef3670f120a0150540fa0371ba1f60bc22236b1fc3020fe0ff212,
0x2020a10a100020209d09d00020209c09c00020209b09b00020209709700020209e38338300009e37437400009e02e02e00020209e36436400009e01601600009e34c34c00009e34a34a00009e34934900020233533500020233333300020233233200020233133100020232f32f00020232e32e00020209e32a32a00009e30630600009e2e92e900009e2e82e800009e2e72e700009e2e62e600009e2e52e500009e2e42e400009e2e32e300009e2e22e20002022cd2cd0002022cc2cc0002022cb2cb0002022ca2ca0002022c92c90002022c82c80002022c72c700020209e2c32c300009e29c29c00009e29b29b00009e29a29a00009e26026000009e25f25f00009e25e25e00009e25c25c0002022582580000e02242240000e02232230000e02222220000e02212210000e02202200000e02192190000e02182180000e02162160000e02132130000e02072070000e002f02f0000e02052050000e01fb1fb0000e01fa1fa0000e01f91f90000e01f71f70000e01f41f40000e01f21f2000,
0x2fd2f82660ab25c0b00b133435015d12f0003021a61b30001cc1cb1fc0c91b01891890001893002480f63020d71a60c81890001892e808f1890001b31a90d90f61b00540f41b00002ac2f12f01b20a921c2ea1890f60541fa0f40f521536e1c11bf0be0d91b718900022a30218900000a2480662ea2f12e81342f10002f00a92ea1b21b20001b20f622a3021b20000770541fa0f10ec0bb2461ef1b61c10f80f40c80d91b02362151b22e81ce0822db10910810712f2fd26918d28c18519118e33c35f26b18918a0ab31f26215815c0571b200013714e14226b19019132333e20227411c28a18a18d34927b14f18d00026528a15119728828a00015c15d15e26528d11c20200010212f36312f00020209e1ec1ec00009e23223200009e0ed0ed00020209e1b81b800009e02c02c00009e0f00f000009e2020e024c0e00000e01a01a000009e20229f29f0000e02a12a10000e020209e1c31c300009e10510500009e20212e12e00009e2020a40a400009e2020a30a300009e2020a20a200009e,
0x21b1e50ec0f61fa2230001bc0d005205200005221d1fb3672081e50f60f505405200005221820b0e12942163001c91e50c80b90f61b60520001c121922320c0e11f20f13001e50f62941c91cc1b40520520000bd3681c00e829400020820d36530000036720a2081e50f62480541fa0f10f40ec24621521136b1b336d1c91d30be1c10bc3000bd21c1c10002943001f523f2e11182ea2b230508f2fd0912e927110c26d18518332134a1563000001cc1fc1b30000a23021e500020502f2070970e10e51bc0d01e520c20912f12f00012f0fe0ff1b312f0001890f61b30c836d0d71cc0c91b30002480770541fa0f10ec2461ef0f80f41891890001890c80b91b61890001c90c910b1892c92c813d1382a618900008f2ac1d31fc2982971371890000a70aa0ac2ac2a61d31fc0be3711b61c120a2112150d90bc2cc21c10b1342d82e012310b00018937036d1c91b30f62480770541fa3000f10f40f50ec2152461f523f2e12ea08f09112f1c01b70d912f0000be1b61c10d90bc21c2cd12f115,
0xad0b00b23383380002980ff2931ae2e11fe2b60eb2980002980a70aa2d20ac2980002982971492980002932230a92f311713113c2c82930002b60eb2230000a70aa0ac0072932f31172930000fe1321320002230a70aa0ac2602d22f22f30af1171322610910921320002230a623e2230000a70ac2f22f31320912602600000a60ad0b00b233835535405215f17734a18a15b08f2632610a90a60002e42601460a926615b00035835618a0520000520ae2f40a609125e0a600008f1091072f30a910c2f90ab13728827817f0a60a60001791883492f40002f42f31462f30002670520a91312f42f31460520002e11183052fd05208f1092ec2610ab1370932ee28c22310c18128806715b15834a22300032031c06719006700009122326d13e10c2e505200030232131c18522300015615534a3020000ca0b712f0d71ad2190f51fb1e50000c90b61c920d0b512f0000cf0f21ec12f0cf00012f0e00991e512f0000520ca0b72232193021e51ed1e50000f60541fa1b60f50be1b721900020f,
0x2e613f1a70000fe16f0a81a70a708f2e32e613f16f0002ef2ed13413f2e21a70001ba0a716f2610ae16f0002fa1402e32f51091ba00036a36b36a0001a72481f936b0e11f23000f10a21aa0fa0c90d72130d92941ba22436b00020c20936b0a21b500f0fa0d91ba36b0003680150541f20e120c20b2091ef3670a220a0a400f0fa0c90d70c80d91bf1c022136b1183651b30fe2e11fe21e1f60370bc1fb1a72fa2eb1491402e32da2f511a10911d0bb1a700021e08f1072eb14813f1470cd10110233030417b0b12da09333909421e00011d11a3630940952880940002fd26626128b1750cd0cd0000913302fd0cd28b0ab1482e621e0002212110ec22100036b1b31a82e12120ff3650000072230a71a80000f10901ef1aa22d0e13660c92131ee0d72943680d92221fb1a81cb1c03650fe0ff2120072230a73680002e11fe2fa2f91493650000f62480770541fa0f10f50f42460fb2190c81c90c918b0d90ec1bf1c00bc0be0bd21e21a20c36520a21121536a1b329833836a000132102305,
0x1472ef0aa2f50663621023052e63630b016a09514f33a16a0003622fd26626115d36200009128e1a72e20aa0ab2242fb2e30662e63622fd25f14726615d16734f34f0002eb25f11525f0001023050b00b23332e60003622fd25f26616725f00014013f2fb2eb0871152f82fb0002e22e613f2e20000a82e11a70661a70000fe0ff1a80a80a92cc28e0001cb1fc1b01b135926a0913341022ff0fe0ff1f92240a72fa00025e1fe2ff00008f2ff1f90fe1092fa0ab14428e09314f34526a10226a0000070a80a92aa1f900000a0851f91b11b10000c836d0d71cc0c91ba00000f0fa0c90d70d91bf1c01b10bc1e420e21f21c0ec0041162103711cb2ed08f2ff1ba0fe0070a80a92aa1b10002fa0a80071ba1ba0002ef1a71090072fa0000aa0ac2aa0fe1092ef2ff0002ed0fe0ff2240a70aa0ac2aa2ed0002ff0a70aa2ed2e213f2ed0002e314013f2fa2ff0a82ff00031816f2990070a708f2241151162b41160002c92c813e2240000a80a91a70ff2992cc1491362e02990001a70a708f2e3,
0x10235235435523623e1ae1f405219017731434a15418a37122115f28e08f2d82632610a926300028e26015b28e0003451021580912661cb1fc1b02f30fe0ff1f92240a72f300025e0a70ac1f92f310a2f300037120a21522128e1172fc0a722425e11523f2f82fd0ab26625c15d0b13502660000922610af15f0523542fc0000a80a92f32cc11711700008f2fc37121520a2d81581580001580a91312f31580001a82ec1081071091492f30ac26723f2fd26128c15c15d15e35826506719214605727d1581580001cb1fc1b01f90fe1081071092f30a90ac2672362fd18e2fc26b1461440b126826215d2fc0000ab14814928c18e2622740b104f35527b19218e00009315c15d15e34901606515818e05718e0002672ec0ae0af2f40ab27809315c0160522670003453633450000fe0ff1a80a81342d82e01402d80001ef0f10150541ba1c91a60c90d70d91bf1c00bc1e420e21f21c2fa37120a1ee22134f08f16a1e400016a0fe0ff1a80a81342d82e014016a0001a71a82eb10710913f,
0xa120f0dc02c2322411ba0001ec0a10da0a10000f00993660dc0b81bc0cf20502f2040e10db0da20c0540f61a61ba1ba00009b0cf0cf0001ec0f00cf0e10db2090540da0f60a20cf0001ec0f02163002140ec0da21b0a20f60540f50cf0c81c91ab0d90bc1bf0cf0000f01b61b70be0cf0000f00ca12f1ad1d81db0db3690b80000d01c80b509b09b0000f002c2322410da0d82042092080b83660d03660000f00cf34f34f0000f01ec1ec0000f20f00f00001ec34f34f00021902c2322410a00990d80c90d70c80ca0d91c818b1bc1bf1c036b20502f2070e10bc20e20c1ef21f21c0f101505434f1cb1fc1a91e51b126a3450911022ff0fe0ff1f92240a734f00037120a1ee22134f08f16a34f0001a93591b11e50002190e50e02072190000991e51bc0d021921900036a20502f2072040e120c2192190001e40f62192480770541fa0c80f10f41c92460c90d91bf1c00bc20e21c2f30ad0b00b22633413711cb1fc31510115435405221900020a22133314f34433a17c341182155313341,
0x17d27f27f0003122770b23120000912c60fe1a80a80a91212b226c0cf0a70923120cf0000b10d30d300016b31210010115533e34a18731200024f31218631200026d2e916b2d726e18315531c0cf0000b00b22702b200027126d18516b33e3211002e90001ec16b2fd16b0001ec2e11fe2c62b22e90fd2c82dd1422c60001ec0f01ce3662c508f0910cf2710b82e12e81b02b20fd2c82dd1392c50000f00fe0b82b312d13b2b926e12218326d0b80000a80a91212bd26d13a18326e0b80000f01ec2d70cf1b026e2c62e112126d18318215531c0cf0001a80fd2c82dd1402c60001ec1f90fd0fe2c42c50ab2c50001ec0cf08f1f90fd0fe2c62c40ab0cf0000912e426e0fe0cf11a0b826d18318215517e3110cf0001401212b90b80002c81401212dd0cf0001ec0a71fe1f90fe36600011914614413e2d72d70003490161631ba0000f01a622b0c80f10dd1ad19e0c91a600020920d0e120d0001ec0f002c2322410da0a00990d819a0c90c80d719a00034f1ba34f0000f01ec1ba0e50a0207,
0x31b16e32131c1912c500016b17f32116b00033232a32f16c3120001ec10010132c32a09332c0000912c31530a70ac0922ac2b22ad1482d111b0d327026f19518633931a1000cf0001ec2232e11251212b11530000fd0fe2c32c30000a80aa0ab2230fd0fe2dd27f08f1392c81570001ec2cf2f214114c2d927f0001ec0c91a10c80d91a01590a80aa0ab1a80fd0fe2c608f2cf2f214114c2d91590001ec27f0ae0b00b132010010133e15909132f17f18735515900008f2c41f91a82ac1591531571331312d727d1590001ec0cf08f2c41a82ac0a92e11341212ad14814929016e27f27727619527f0001ec0fd0fe2c42c40001ec19e20c20b0c90cb04c1a11bc0d02110c80d93841ab1bf1a02362c51cb0d30cf08f31211a1341361a82d00fd11a0001ec2d30fd1a82ac0a92e112111a2ad14929016e27f27727619511a00009306727f10032e27f00029028527817f2900000ad3210671810670001ec2fd16e16e0000a80ab1a82d00fd3120001ec2ee0fe1a82ac2ad3121312d714917f17e,
0x2c11430002b00a708f2a82e42e81192a80001ec2ab2f22a914d2b00000fd0fe2a82d32d12bb14c09d0000a80aa0ab1a82f90fe2710000f00c81a11b60c90d42bc23e1ae2712bc0002710a80aa0ab2232f90fe2710002710fd0fe2a82d32d12bb14c2710000a708f2e42c71382a80001ec2d12f22f01482bb0002bb2ab13f2a62712710002711341362a82710000910922712710002d71432a62a60000a90ac22313f0002e52aa2b212b2c227024e27615a2710000ae0b135d3201012c20000a708f2230910a92c22e52b22ba2bb26e14912327126d1832bb0001ec3852202111a538415709d1bf13f0a708f0912c32230a92e12b22bc2c22bb26e14912327126d1832bc0001381432b12c20002bc2c213a2bc0002c42ac2d713f2d111b2bc2ba0ac13f00014813f1472b013f0001ec04f1961960001ec2363852202110cf0cf0000f01ab1b70c81ab0001bc1cd0cb1590001591c91b40c81a11a51570cf08f2c42ac1532d70ac2bc1481362d111b0d332c2c52772762781950cf0000ad16b31a,
0x13b2b413b0000f01ec0cf2bc1c90c90cb1a10d91bf01623f3852202111a415731201600031213f2c43120002c42c308f2c40001ec2ac08f0912b23120ae0b131c10010132f33e35017f3120002703120af10031c3120002c72cb1222ad0002c42ac2ad11b1482d12ac00027109d1a813f2c201608f1342d311b1a438b1ae2c104c0160001ec2ac2aa2ad1ae11b38506e21111b0000912b22700af31c10010133232e01618401600032132031c19131c0001f92a91a42e504c2d22a61221ba09109314f27804c0000f030224e0ad0920671331310af3331ba32711b11f13728029025316417316d05f1ba0000f02542be28f25212d2d716028016418f28732717f3270000f028025517d17328528000016016528016000014714a2542561652540000b02c22c200030224e2520671800af28f27e33316028f00010010132e3023020001ec2f22f011b2a60002a613412b2e52e50002a82c12ab2a912b2c10000a708f0912b22c22700af14326e2c101631c1012c100018316332e2c10002d7143,
0xf50f40db2460fb2052132162140ec11a1591ab1fc0d019b1c81ca0ca0cb1a11b61cc0d41d51ac31515230d31b32417e15200017e09117e00008f17e2570aa0ac2aa0fd0fe2bb17e00032432517c32400031b31a17b31b0001ec18218334e31732916d16c17b33f1da23e25713728b2560a809d25700028c2570a809d2570001ec3851661da28c2572e10fe1da00030c30d30f18330d00009330c30d17e17e0000f01ec10010115232d32b17518034934a23f38522033e32f1871520001ec0ad0b00b231510010115232b3150000af1520523571520000f00161cc1cb1fc19d1b00c91a10c80d91e31f90a80aa0ab2b908f0070fd0fe27f2f922123638b1fc0000f01ec0911452e40fe2b514712d1272b93591221552b90001441452e82b30fe14500009d1f90a708f0912ad31113a13b2bd0a91f90002e41552bf3110000ad0b00b22b23152ad1003332ad00026e26d1551550001231222bf2bf00015517e1821833111550002b32b81471470000a913b2e42ad11e2b32b42b81472ad00013a,
0x2ec0fe0000913101d51a538b23623e1ae24d0a80aa0ab2232f90fe24d00009d24d24d00031030e16331000033933719633900030d1001012f419009135d0b132a32e33223623e1840351900001ec35d35023638522021135535d0000f01ec0920a71ac35d35b23f18038526e2202d72582a50fd35d0001ec19023638532c2202110b133e35509317f32f1900001ec33635518619533b3550001ec0ae2fd23e2f433934433a17f2f40001500b132c23e0351911903431900001ec2361ac3851532202112c41571ac0000f01ec35035d35b09315023f18035638522021133e32f1871500001ec30d09109331b32408f18218331c32919b1ca1ac19617b38434e16d34f2c030d0002c00a80ab28b2c00001ec2c02bb0a92ec28c1372c00000fe2c02561362c00000aa0ac34f2bb2c013412b27434f0002af2c01232c00002bb2a62bb0000fd0fe2bb34f0000ec2160e10e419e0e400034f08e0a10a100019a0dc0a10a10001ec1520e50a020720f0a10a10000f009920d0da1a60f62480770540f1,
0x1300ae31c1001532122590aa0a71fe1292d12d10001ec0fd0ff1531fe15300017f17632f1760001300af31c10015a33933e3321761300001302c51003330910931300001ec1303521300000be0ba2160ba0001b90ed0c10ed0000a11b90ca1c71c51c60d20c91c41cd20d1b41c40001b40b712f1b400019908e1b41b40000f002c2322410d820d0001ec0f00d80a00d80000dc1b41b40001b420f1b400020f20d0e520f0000f01ec0da0e421721a21b0ea19e0a20e10dd0f621624604e1b40770540f80d40f41900ad0b00b233910024d08f38b3103843853522202113261ca1572c427713f1b40002d73283261961882752c42771ae0ac3260000a80ab27527500027727614c1412b11ae0001ec23623e1ae0fe2ba2770a913f19b3841633542d732632819618827627527314838400032831916d32800017c17b3282d70001ec0a80aa0ab2232ba2f919b2d712638416327317817927c32817c2ba0001631653261630001d51a538b23623e0fe13f2770a80aa22338b0001ec0fe09d0a80ab,
0x2de0002dc2da2de13d13d0000a80aa0ab2dc1410001ec0f00c81e71d80c50d436922f0771bf0e10db0f11f82460c30c622a1f00fb0f40b90ec0e52361531f120c20b0d32c921c1411f80001410a80aa0ab2dc14100016c3142761003540b22770ac14c1412d914100034635433b32f33c17b3540001ec18516d18735435400007e33e3461883460000ad2c536010021c21717607e34218021c00019416c0ad2c510017634616c0001ec3162781001251862773520ac16c2dd2dc33a1372172cd16c0000b218633b1860000913342b20ac2242cd2cd0001ec2e11251250002d02ce1481492dd0ac26f1362762781961960003632c51003600001941721953601940000912ca26f27013e18626c26f0000a708f2c92c81382c90001ec0f01cd1c91cc0c82d11d81db22f0c50d43690f10901bf0e10db2460c61f80fb0be0e519e2d10000f01ec02c2322432430000f01ec0c10d001a00a37b1e70c50d40770541bf0f106f0c424623f22d0fb0c30f40e50ba19e1a50e12052132163852151f7118,
0x32f09129f1a80fd10c0aa0ab0ae32f0000b10ae0af3330ae00031c1560b128b0b10002cc2c710c10c0001ec08f33931c32e32f1360b130915609332f0000a80a932f32f0001a828b0fd1361360000aa0ac32f32e0000ab1362d313600032e3331561560000ae0af33933309333900023622c0f427f0000f02161fa0db1bf0001ec1fb2052131a119f0d90ec1bf1a00c60fb0e51c30f42363851181f12da20c1b827f0a90ac13f10c0fd2d92c814c08f2cf19f0001ec2c608f2a132f2120aa0ab2cf25927f12b16e25a27f0000912c60ff2cc2580aa2c60001ec10010231c2fd1b800021c2da32f08f2c62cc0ff2da0001ec2ee2d20ff32f0000ac13f10c0fd2da2d92c81362da0000e10db1fb0e532f1ef2150f41fb0000f01ec2071fb1b80f51fb0000e520c2091ef0d30f423621c27732f2700ac13f10c0fd2da2d92c813632f0000af0b231c10015634633d32f17c32f0001ec0ad17610010231c2fd27700017634617600027708f0912702700000a81411a80fd21c0001ec2e11251212d9,
0x25010810701f27d10f2fd0002502bf2500001ec0fd0ff29e28d0001ec0f028d2e11242de12112a05f05f0001ec0f02ce2d01371482dd28d1fe12a28d00025c0920ff2c925c0002430a90ac25128911010711401f2510003633543540002431d11e80c81e80001c42432430001ec0ed2430c10d001a00a37b1bc1c02430002d11c01d31e80d51c00000d22d11b30c91f819c2d10001ec0e60f60170a022a22c1db18b0da0d91ee0a320502f2070e137120c1ef1a00d321c03919c33d19c00033d0b235213f10233d00034c13f0af31c33e33d15617c33d00033309109314f08f27027813f11313f00010010231c0af35234c0001ec34c3520910933520000f00770540f12461bf27f0e60e600032f0e60ec2110e60002112132180db1f12110001ec21102f2201053852110001f10dc38321b21137121100020f18b0e60e60001ec0ec1f10a01ef12e0bd2071f10000f50f40fb1f13711f10001ec0f002f1050e00f520b0fb0bd1050000f01ec19f02f2182203850e011820b18b1b832f32f000,
0xdc02c0000f002c2322412410000f01d01b911802c2322410c33671180000f01183670f60770541bf0f50fb0be08e2e90dc1180000c80f01ec0a00d70c900f1cf0ba21d2073670a220836700008e1a61cf0001d01ec0f01183770870770c71180001d00c80c80002431d01cf0c91d00002430f01ec0c81e70d41df1dc22f0f109027f37a1bf2460c60c30fb22a0e50be0f41a513d19e0e12052131a138511806f2151f732e2e92dd0fd0ff2e72e10ab2b61180002432122dd2db1491402b61112cf08f0912c82cb26d25814416126e2dd0002431a220f0ec2e90000a732e32e0002db2dd2dc1492dc0001ec0fd0ff28d1fe2e108f2b72b60912e71421492e92e70000a80aa0ab1412b60fd0aa0002430c93690e10db20c20b2092150d30ec1a213d13d00013d0a80aa0ab1412b60fd13d0002fd3633540b22700a90ac13d0fd28d2b708f13909126c33133518313d0002cd13d2dd13713d0001ec10010230b2fd3083520ad16b18017532132031a34925c18119219119408f28d05f15c2512ee,
0x1ec1d037e0870700773790f91dd0a022e0f12050e120c20b20936d0770000f01ec2052132161f23862050000f01ec2431d01250bf1b937e0870700773790f91d71dc0e80a022e0cc19e0f10e10dd1f21250002321251250000f01ec2431251b937e0700773790f61d71dc0e80a022b0cc19e0f10e10dd1f21250002431ec0f00c00150543740f61d71dc0e80a022b0cc19e0e10dd1f21250000c81ec0f10c00901c537e0c00002430f01d00c81ec1e80d21b31e70d41df1dc11800f0bf23238209722f0f10c009022b3693770f60f50e10db27f1bf2460fb1f00e00be2e909c20c20b1a50d30aa29a2c91761961252e12762d51b30001760910921760002762781942760000ad17609310010230617600012212b2d52d91480ac2d62d50001ec29e2ab2a912b2ab0000fd0ff28d29a08f29a0000f00c81ec1c50c90c00150543820f60870fb0a022b0ba19919e0a20dd1ed3820001ec0c80f01d002c0a03671c50c920d00f1cf12f0b50dc1ed00f0000f02410f60770541bf0f50fb0be08e2e9,
0xc222f23222b0db0900f50f40f61fa0e01f00fb2460be2e90ec20c20b09c23e1e61a52d40fd0ff2360a708f29b2a323f1392e12b72e10001ec1fe23629d0a80a92b02360001ec1d028d1fe2e10ab2b72a72f214214c2b11fe0002432c91412dc2d22d62d41f31122ab2d40000f01ec37423623e1f429c2c91412dc2d32aa2d01340912cd09210010230a3070af23e0001ec0fd0ff2ce0a708f1f529c2e40a91462a229c0001ec29d2a00a92ce0002432ce2d01122d00000a90ac2dc2dc0001ec2432f22f01122f000012b14b14d14c3013010001ec0f00c802c0a00d70da0001b31250dd1b30000c80f01d02433670c90cc20d1aa08e0dc20f1a30e40da0dd1a222b0d40f61b60dd00036d0f10901aa1aa0000c81d02431c51db0d41e002c0d23673670002430c80f00c90cc1af1aa0f60f51bf1b60fb1b70be1aa0000f00c81ec1d00150541ad2050c90e10cc1cc20d0f60a020c20b20936d36d0002430d20cc1e00cc0001250b61250000f00c80771b91c50c00b60150542050b60000f00c8,
0xda1250bf37422f1e223223f07027f0f10db22b0e01f01f40f60f50f420c20b09b19b1bf2460fb2e90ec2ec2c91412dc2d42d32aa3012d02f010d13412c0912cd09210010230a1691681662913740001ec08f0ff0fd2a00a92ec0ab2a90ac2f71482ec0001d00c90cc1cd1d60d41d51251aa08e0cb0cb0000f00c81ec1d61e912508e20d1b60f60a00d81a61d60000a708f36408f0001d02430c83641c51c60c90cc1cd1e11ca1460d41e90fd2a32a41383640001d51251aa0fd1461460000973643640000f01ec2431d01dc0fd1e90d41e01d50d209b0e50a022224102c3640e03640000c81e91d41d61251aa1e90001d01dc0d41d41060cc1cc2a32a41381dc0002431d01ec0f01df1e01dc1d50d214609b0b50a020f2410de0e01dc00014608e0cb1460002430c80f00cb0e10db1ad0c920d1a30dc0cb0002160cb2e920d0dc0cb0000f01d01250bf37415923201523f0db0ff2e42e81461381442ae1460001ec0f01d00c82431b31bc1e21ea1e91de0c90d20d41c51d90973690e10da0bf,
0xd40d72431e00d70001db0d72480850c70d70001db1d00d40d40001c50f90c80a019e0f00d70d700019e0c81db1db00019e0c81c51c500006600a0b50f00f92480a00c90cc1cd1cc0dd38007022e0f12050e120c20b19e37219e0001d00f90a00d01d40c90cc1cd1cc02e0b51aa0b30bf1ed0b50000a00660f024819e0e10d802e01520502e0000a00f91cf0d80d80000f00a00c80f91d00852482431c51d40d70d40c71e01d40000f91ec0a00a00000852480f90f90002e10f00850850002e10f00660660002e10f02482480002e100a00a0002e10d03742e10001ec0f02431d00c80cb1c51d41d73690970d40e11e01d50d2]

theorem ψ7 : ∀ v, v < 24 → (Tm 0x9452).testBit v = true → v < 4 ∨ (7 ≤ v ∧ (0x9452 : Nat).testBit (v - 7) = true) := by decide
theorem ψ8 : ∀ v, v < 24 → (Rm 0x9452).testBit v = true → 4 ≤ v ∧ ¬ (7 ≤ v ∧ (0x9452 : Nat).testBit (v - 7) = true) := by decide
def υ1 : δ3 0x9452 Δ ν ξ Θ = true := by decide +kernel
def υ2 : α9 12 12 4095 255 1577 69 (γ6 β3 Δ ν ξ Θ) (γ7 Δ ν ξ Θ) α7 = true := by
  decide +kernel

-- params: depth 12 tokBits 12 tokMask 4095 perChunkM1 255 steps 1287 chainFuel 68 nfixed 1179
def κ3 : Nat := 0x20000000200000002222b000000000000000000000000000000000000000000040000000400000404044e000000000000000000000000000000000000000000000000000000000000022c0000000000000000000000000000000000000000000000000000000000000c280003fffffffffffffffffffffffffffffffffff
def δ4 : List Nat := [0x7,0xb,0xd,0x282,0x8082,0x602,0x20202,0x1402,0x28002,0x284,0x8084,0x604,0x20204,0x1404,0x28004,0x288,0x608,0x20208,0x1408,0x28008]
def δ0 : List Nat := [0x40070,0x100070,0x400070,0x100130,0x400130,0x12030,0x104030,0x210030,0x810030,0x240030,0x840030,0x900030,0x100150,0x400150,0x800850,0x12050,0x84050,0x104050,0x204050,0x210050,0x810050,0x840050,0x480050,0x900050,0x4910,0x400910,0x42110,0x82110,0x102110,0x104110,0x480110,0x204810,0x210810,0x410810,0x810810,0x240810,0x840810,0x92010,0x812010,0x842010,0x902010,0x490010,0x100160,0x400160,0x400860,0x800860,0x84060,0x104060,0x204060,0x210060,0x240060,0x900060,0x4920,0x40920,0x400920,0x42120,0x102120,0x84120,0x104120,0x480120,0x204820,0x210820,0x410820,0x810820,0x240820,0x840820,0x92020,0x812020,0x842020,0x902020,0x490020,0x4940,0x400940,0x42140,0x82140,0x102140,0x84140,0x104140,0x480140,0x204840,0x210840,0x810840,0x240840,0x840840,0x92040,0x812040,0x842040,0x902040,0x490040]
def δ1 : List Nat := [0x33,0x53,0x63,0x35,0x55,0x65,0x39,0x59,0x69,0x71,0x400092,0x1112,0x10112,0xa012,0x18012,0x500012,0x1122,0x1822,0x5022,0x880022,0x500022,0x1142,0x1842,0x5042,0xa042,0x804042,0x88042,0x880042,0x500042,0x110082,0x500082,0xc00082,0x402202,0x440202,0x880402,0xa802,0x203002,0x15002,0x111002,0x301002,0x1c002,0x70002,0xe0002,0x2a0002,0x380002,0x894,0x400094,0x514,0x1114,0x2214,0x40214,0xc14,0x40414,0x5014,0xa014,0x202014,0x402014,0x50014,0xa0014,0x280014,0x880014,0x324,0x524,0x1124,0x10124,0x200124,0x2224,0x40224,0xc24,0x40424,0x1824,0x2824,0x100824,0x5024,0xa024,0x202024,0x804024,0x18024,0x88024,0xa0024,0x280024,0x20144,0x1844,0x100844,0x5044,0xa044,0x22044,0x202044,0x402044,0x804044,0x18044,0x88044,0xa0044,0x280044,0x880044,0x110084,0x500084,0x800504,0x201104,0x30104,0x220104,0x44404,0x804404,0xc0404,0x880404,0x7004,0x203004,0x15004,0x301004,0xe004,0x222004,0x602004,0x1c004,0x80c004,0x888004,0x70004,0x150004,0xe0004,0x2a0004,0x1c0004,0x380004,0xa80004,0x700004,0x40418,0xa018,0x328,0x528,0x200128,0x5028,0x202028,0x18028,0xa0028,0x22048,0x202048,0x804048,0x18048,0x220108,0x804408,0x880408,0xa808,0x203008,0x301008,0xe008,0x2a008,0x222008,0x602008,0x1c008,0x2a0008,0x380008,0x700008,0x1b0,0x8b0,0x8000b0,0x330,0x530,0x1130,0x10130,0x20130,0x200130,0x800130,0x2830,0x80830,0x6030,0x202030,0x402030,0x804030,0xa0030,0xc0030,0x880030,0x550,0x1150,0x10150,0x20150,0x200150,0x800150,0xc50,0x2850,0x80850,0xa050,0x202050,0x50050,0xc0050,0x880050,0xc00050,0x390,0x10190,0x800190,0xa90,0x8890,0x100890,0x808090,0x110090,0x500090,0xc00090,0x710,0x20310,0x1510,0x800510,0x11110,0x201110,0x30110,0x220110,0xa00110,0xe10,0x40610,0x2a10,0x22210,0x402210,0x80c10,0x44410,0x804410,0xc0410,0x880410,0x3810,0x101810,0xa810,0x88810,0x180810,0x7010,0x203010,0xe010,0x406010,0x2a010,0x222010,0x602010,0x54010,0xc04010,0x150010,0xe0010,0x1c0010,0x540010,0x380010,0xa80010,0xe00010,0x360,0x560,0x1160,0x10160,0x20160,0x200160,0x800160,0xc60,0x1860,0x2860,0x80860,0x100860,0x22060,0x202060,0x402060,0x804060,0x50060,0xc0060,0x880060,0xc00060,0x3a0,0x101a0,0x8001a0,0xaa0,0x1008a0,0x180a0,0x8080a0,0x1100a0,0x5000a0,0xc000a0,0x720,0x20320,0x1520,0x800520,0x11120,0x201120,0x30120,0x220120,0xa00120,0x40620,0x2a20,0x402220,0x60220,0x440220,0x1c20,0x80c20,0x5420,0x44420,0x804420,0xc0420,0x880420,0x3820,0x101820,0xa820,0x88820,0x180820,0x203020,0x406020,0x2a020,0x602020,0x1c020,0x80c020,0x54020,0x444020,0xc04020,0xa8020,0x888020,0x70020,0x150020,0xe0020,0x1c0020,0x540020,0xa80020,0xe00020,0x8001c0,0xc000c0,0x740,0x20340,0x1540,0x800540,0x11140,0x201140,0x30140,0x220140,0xa00140,0xe40,0x40640,0x2a40,0x402240,0x1c40,0x80c40,0x44440,0x804440,0xc0440,0x880440,0x3840,0x101840,0xa840,0x88840,0x180840,0x7040,0x203040,0x15040,0xe040,0x406040,0x2a040,0x222040,0x602040,0x1c040,0x80c040,0x54040,0x444040,0xc04040,0xa8040,0x888040,0x70040,0x150040,0xe0040,0x2a0040,0x540040,0x380040,0xa80040,0x700040,0xe00040]
def δ5 : List Nat := [0xae,0x48e,0x90e,0x210e,0x820e,0x840e,0x1096,0x8216,0xe6,0x20a6,0x8226,0x408026,0x810026,0x820026,0x840026,0x20c6,0x200c6,0x8246,0x10246,0x20486,0x81086,0x82086,0x4906,0x408106,0x9206,0x81206,0x108206,0x108406,0x409006,0x4d2,0x401052,0x20492,0x21092,0x9212,0x108212,0x208212,0x108412,0x208412,0x408412,0x120412,0x49012,0x821012,0x481012,0x24a2,0x204a2,0x210a2,0x840a2,0x9222,0x801222,0x84222,0x108222,0x208222,0x210222,0x108422,0x208422,0x481022,0x204c2,0x210c2,0x9242,0x801242,0x84242,0x108242,0x208242,0x90242,0x810242,0x108442,0x208442,0x408442,0x49042,0x481042,0x248042,0xbc,0x821c,0x1021c,0xec,0x20ac,0x200ac,0x822c,0x4cc,0x10cc,0x40cc,0x248c,0x2048c,0x20048c,0x2108c,0x8108c,0x8208c,0x2408c,0x8408c,0x490c,0x8210c,0x4810c,0x48010c,0x920c,0x8120c,0x40840c,0x42040c,0x40900c,0x42100c,0x49000c,0x4b4,0x10b4,0x40b4,0x200b4,0x4d4,0x10d4,0x100254,0x400454,0x2494,0x20494,0x200494,0x21094,0x42094,0x24094,0x9214,0x81214,0x801214,0x84214,0x104214,0x108214,0x208214,0x90214,0x210214,0x810214,0x108414,0x208414,0x408414,0x210414,0x120414,0x420814,0x409014,0x421014,0x821014,0x124014,0x248014,0x920014,0x4e4,0x200e4,0x1264,0x8264,0x100264,0x400464,0x408064,0x24a4,0x204a4,0x2004a4,0x210a4,0x410a4,0x810a4,0x420a4,0x240a4,0x840a4,0x2400a4,0x9224,0x81224,0x801224,0x84224,0x108224,0x208224,0x90224,0x210224,0x810224,0x208424,0x408424,0x24824,0x49024,0x421024,0x24c4,0x204c4,0x2004c4,0x210c4,0x410c4,0x810c4,0x420c4,0x240c4,0x840c4,0x2400c4,0x9244,0x81244,0x801244,0x84244,0x104244,0x108244,0x208244,0x90244,0x210244,0x12444,0x108444,0x208444,0x408444,0x248044,0x4d8,0x10d8,0x81098,0x9218,0x81218,0x801218,0x204218,0x108218,0x208218,0x210218,0x208418,0x821018,0x124018,0x920018,0x4e8,0x10e8,0x24a8,0x204a8,0x2004a8,0x210a8,0x810a8,0x420a8,0x9228,0x801228,0x108228,0x208228,0x208428,0x24c8,0x2004c8,0x210c8,0x810c8,0x240c8,0x81248,0x801248,0x208248,0x420848,0x10f0,0x200f0,0x1270,0x24b0,0x204b0,0x2004b0,0x210b0,0x410b0,0x810b0,0x240b0,0x2040b0,0x9230,0x801230,0x204230,0x108230,0x208230,0x210230,0x108430,0x408430,0x120430,0x420430,0x409030,0x821030,0x24d0,0x204d0,0x2004d0,0x210d0,0x410d0,0x810d0,0x240d0,0x840d0,0x9250,0x81250,0x801250,0x104250,0x108250,0x208250,0x108450,0x208450,0x408450,0x120450,0x420450,0x409050,0x421050,0x24e0,0x204e0,0x2004e0,0x210e0,0x410e0,0x810e0,0x240e0,0x2400e0,0x9260,0x801260,0x104260,0x108260,0x208260,0x108460,0x408460,0x410460,0x120460,0x821060]
def θ5 : List Nat := [
0x2b07f0820e30e300002b04904c0e20e200003c07d0840e10e100003c0600670e00e000002907d0820df0df00002906e0730de0de0000290600650dd0dd00001a0600630dc0dc00004406b0760db0db0000170500560da0da0000110500550d90d90000110440490d80d800001103903e0d70d700000806b06e0d60d600000801701a0d50d50000860d40d40000760d30d30000840d20d20000820d10d10000650d00d00000630cf0cf0000560ce0ce00004a0cd0cd00002b0cc0cc00007d0cb0cb00006b0ca0ca0000500c90c90000860c80c80000840c70c70000670c60c60000820c50c50000650c40c40000560c30c300002b0c20c200006b0c10c10000500c00c00000360bc0bc00000e0bb0bb0000300ba0ba0000060b90b90000020b80b80000360b70b700000e0b60b60000300b50b50000060b40b400001d0b30b30000020b20b20000360b10b100000e0b00b00000300af0af0000060ae0ae00001d0ad0ad0000020ac0ac00008a08b0ab0ab00008908b0aa0aa00008908a0a90a9,
0x2b04904c11111100003c07d08411003c00003c06006710f10f00002907d08210e10e00002906006510d10d00001a06006310c10c00004406b07610b10b00001705005610a10a00001704404a10910900001105005510810800001104404910710700001103903e10610600000806b06e10510500000801701a10410400004c07307610310300005507f08610210200003e07f08410110100002b07f08210010000002b04904c0ff0ff00003c07d0840fe0fe00003c0600670fd0fd00002907d0820fc0fc00002906e0730fb0fb0000290600650fa0fa00001a0600630f90f900004406b0760f80f80000170500560f70f700001704404a0f60f60000110500550f50f500001103903e0f40f400000806b06e0f30f300000803903c0f20f200000801701a0f10f10000860f00f00000670ef0ef0000650ee0ee0000630ed0ed0000560ec0ec00004a0eb0eb00007d0ea0ea00006e0e90e900006b0e80e80000500e70e700004c0730760e60e600005507f0860e50e500003e07f0840e40e4000,
0x5b06806914214200004d06606814114100004204d04e14014000003704104213f13f00002402c02d13e13e00005406106913d13d00002a05405813c13c00001b02a02c13b13b00001506106213a13a00001402102313913900004607c08513813800003a06c07513713700001206c07013613600006a07908813513500004f06a07713413400002504f05813313300007713213200008513113100004b13013000008012f12f00002312e12e00001b12d12d00000f12c12c00000c12b12b00007712a12a00008512912900001b12812800000f12712700000c12612600007712512500002d12412400002312312300002612212200000c12112100006a12012000008c08d08e11f08e00008b08d08e11e11e00008b08c08e11d11d00008b08c08d11c11c00008a08d08e11b11b00008a08c08e11a11a00008a08c08d11911900008908d08e11811800008908c08e11711700008908c08d11611600004c07307611511500005507f08611407f00003e07f08411311300002b07f082112112000,
0x17e00003b04604e17d17d00001907c08017c17c00001903b03f17b17b00002f05d06617a17a00002602f03717917900000c05d06117817800000507a07c17717700004f06a07717617600002504f05817517500008517417400006817317300004d17217200004b17117100002d17017000008016f16f00007016e16e00006216d16d00003416c16c00002316b16b00001b16a16a00005316916900000f16816800002f16716700006816616600004d16516500004b16416400002d16316300008016216200006216116100002316016000001b15f15f00005315e15e00001415d15d00000f15c15c00003b15b15b00000a15a15a00003a15915900001215815800005d15715700002615615600000c15515500000515415400000315315300008515215200006815115100004d15015000004114f14f00007014e14e00006214d14d00002314c14c00001b14b14b00003b14a14a00000a14914900003a14814800001214714700000c14614600000514514500006a144144000007143143000,
0x71ad1ad0000011ac1ac0000690770781ab1ab00005b0680691aa1aa00004d0660681a91a900002402c02d1a81a80000620700781a71a70000340620661a61a60000230340361a51a500001c0230241a41a40000540610691a31a30000150610621a21a20000140210231a11a100004607c0851a01a000001907c08019f19f00002f05d06619e19e00002d19d19d00008019c19c00006219b19b00003419a19a00004d19919900002d19819800006219719700001b19619600005d19519500000519419400000319319300002319219200003b19119100006907707819019000006808508718f18f00005b06806918e18e00004e05a05b18d18d00004d06606818c18c00004204d04e18b18b00004105805a18a18a00003704104218918900004b08108518818800002408008118718700002402c02d18618600006207007818518500003406206618418400001c02302418318300005406106918218200001b02a02c18118100001506106218018000001501b01c17f17f00004607c08517e,
0x1e300000603a03b1e21e200000600900a1e11e100005d07a0871e01e000002f05d0661df1df00002602f0371de1de00000c05d0611dd1dd00000c02602a1dc1dc00000507a07c1db1db00000500c00e1da1da00000302f0301d91d90000030050061d81d800006a0790881d71d700004f06a0771d61d600002504f0581d51d500001d0790811d41d400000704f0531d31d300000701d0211d21d20000020070091d11d100000107907a1d01d00000010250261cf1cf0000010020031ce1ce0000881cd1cd0000851cc1cc00004e1cb1cb0000411ca1ca0000621c91c90000231c81c80000471c71c70000141c61c600000a1c51c500007a1c41c400005d1c31c300002f1c21c20000261c11c100000c1c01c00000051bf1bf0000851be1be00004e1bd1bd00004d1bc1bc0000801bb1bb0000701ba1ba0000621b91b900001c1b81b80000471b71b70000141b61b600007a1b51b500005d1b41b400002f1b31b30000261b21b200000c1b11b10000051b01b00000031af1af0000791ae1ae000,
0x321421400008821321300008521221200004e21121100004121021000008020f20f00007020e20e00006220d20d00003420c20c00005320b20b00004720a20a00001420920900000f20820800000a20720700007a20620600005d20520500002f20420400002620320300000c2022020000052012010000032002000000780870881ff1ff0000680850871fe1fe00005b0680691fd1fd00005a0750771fc1fc00004e05a05b1fb1fb00004204d04e1fa1fa00004105805a1f91f90000710800881f81f800002c03f0411f71f70000620700781f61f60000340620661f51f50000230340361f41f400001c0700711f31f300001c0230241f21f20000150610621f11f100001501b01c1f01f000004705305b1ef1ef00002104704b1ee1ee0000140210231ed1ed00000f0530541ec1ec00000f0140151eb1eb00004607c0851ea1ea00003b04604e1e91e900001907c0801e81e800001903b03f1e71e700000a0460471e61e600001206c0701e51e50000120300341e41e40000090120141e3,
0x23f00002c03f04123e23e00002408008123d23d00002402c02d23c23c00006207007823b23b00002303403623a23a00001c07007123923900001506106223823800004705305b23723700002104704b23623600001402102323523500000f05305423423400000f01401523323300004607c08523223200003b04604e23123100001907c08023023000001903b03f22f22f00000e01901b22e22e00000a04604722d22d00000a00e00f22c22c00003a06c07522b22b00003003a04222a22a00001206c07022922900000901201422822800000603a03b22722700005d07a08722622600002f05d06622522500002602f03722422400000c05d06122322300000c02602a22222200000507a07c22122100000500c00e22022000000302f03021f21f00000300500621e21e00006a07908821d21d00004f06a07721c04f00002504f05821b21b00001d07908121a01d00001d02502d21921900000704f05321800700000200700921721700000107907a216216000001025026215215000001002,
0x2303403626926900001c07007126801c00001c02302426726700001b02a02c26626600001506106226501500001501b01c26426400004705305b26304700002104704b26226200001402102326126100000f05305426000f00000f01401525f25f00004607c08525e04600003b04604e25d03b00001907c08025c01900001903b03f25b25b00000a04604725a00a00000a00e00f25900e00001206c07025825800000901201425725700000603a03b25625600000600900a25525500005d07a08725425400002f05d06625302f00002602f03725202600000c05d06125125100000c02602a25025000000507a07c24f00500000500c00e24e24e00000302f03024d24d00000300500624c24c00006a07908824b24b00000107907a24a00100007808708824924900006808508724824800005a07507724724700004e05a05b24624600004204d04e24524500004105805a24424400003704104224324300004b08108524224200003604b04d24124100007108008824024000003f07107523f,
0xa900d01f0222942940000a901e06b0722932930000a900801701a2922920000a90100430492912910000a900b0430482902900000a900402e03128f28f0000a902728e28e0000a901f28d28d0000a902e28c28c0000a901028b28b0000a908428a0840000a90832892890000a90822882880000a90722872870000a901f2862860000a90102852850000a92842840000a901f2832830000a900b2822820000a90aa0ab0202810aa0000a90aa0ab01f2802800000a90aa0ab01127f27f0000a90aa0ab00827e27e0000a90aa0ab00427d27d0000a90aa0ab27c27c00007808708827b08700006907707827a07700006808508727908500005b06806927827800005a07507727707500004d06606827606600004204d04e27504e00004105805a27427400003704104227327300004b08108527204b00003604b04d27103600007108008827008000003f07107526f26f00002c03f04126e02c00002408008126d26d00002402c02d26c26c00006207007826b07000003406206626a26a000,
0x6d0722bf2bf00002005f0642be2be0000200520572bd2bd00002707b0822bc2bc00002704504c2bb2bb00001f05e0642ba2ba00001f0510572b92b900001804504a2b82b800000d07b07e2b72b700000d01f0222b62b600000b02e0332b52b500000402e0312b42b400004806f0762b32b300002005f0642b22b20000200520572b12b100002705e0652b02b000001f05e0642af2af00001f0510572ae2ae00001804504a2ad2ad00000d07b07e2ac2ac00000d01f0222ab2ab00001604304a2aa2aa00000b02e0332a92a900000402e0312a82a80000040100132a72a700004806f0762a62a600003307e0832a52a500002203d0402a42a40000310520592a32a300002006d0722a22a200002005f0642a12a10000200520572a02a000001f05e06429f29f00001f05105729e29e00000d01f02229d29d00000b02e03329c29c00000402e03129b29b00006f29a29a0000042992990000a902206f0722982980000a90200520572972970000a901f0510572962960000a900d045048295295,
0xb02e0332eb2eb00000405c05f2ea2ea00000402e0312e92e90000040100132e82e800006d2e72e70000512e62e600000b2e52e50000042e42e400002e2e32e30000162e22e200000b2e12e10000042e02e00000ab04c0730762df2df0000ab03306f0742de2de0000ab02206f0722dd2dd0000ab03106d0742dc2dc0000ab02006d0722db2db0000ab00d0450482da2da0000ab00d01f0222d92d90000ab04406b0762d82d80000ab01e0390402d701e0000ab0110440492d60110000ab00801701a2d50170000ab01604304a2d42d40000ab01602e0352d32d30000ab0100430492d22d20000ab00b0430482d12d10000ab00b02e0332d02d00000ab00405c05f2cf2cf0000ab00402e0312ce2ce0000ab0040100132cd2cd0000ab0162cc2cc0000ab00b2cb2cb0000ab0042ca2ca0000ab01f2c92c90000ab02e2c82c80000ab0102c72c70000ab2c62c60000ab0272c52c50000ab01f2c42c40000ab2c32c30000400640672c22c200004806f0762c12c100002203d0402c02c0000020,
0x1804504a31831800000d07b07e31731700000d04504831631600000d01f02231531500003805c06731431400001604304a31331300001602e03531231200001003803e31131100000b04304831031000000b03803d30f30f00000b02e03330e30e00000405c05f30d30d00000402e03130c30c00000401001330b30b00007230a30a00006d30930900005130830800001f30730700000d30630600002e30530500000430430400005908308630330300004006406730230200003505605930130100003307e08330030000003306f0742ff2ff00002206f0722fe2fe00003206e0742fd2fd0000310520592fc2fc00002805f0652fb2fb00002006d0722fa2fa00002005f0642f92f90000200520572f82f800002707b0822f72f700002705e0652f62f600002704504c2f52f500001f05e0642f42f400001f0510572f32f30000180510562f22f200001804504a2f12f100000d07b07e2f02f000000d0450482ef2ef00000d01f0222ee2ee00001602e0352ed2ed00001003803e2ec2ec000,
0x34400001f05e06434334300001f05105734234200001805e06334134100000d07b07e34034000000d04504833f33f00000d01f02233e33e00000b04304833d33d00000b33c33c00000433b33b00004006406733a33a00002006d07233933900002005f06433833800002005205733733700001302802b33633600002705e06533533500002704504c33404c00001f05e06433333300001f05105733233200001805105633133100001804504a33033000000d07b07e32f32f00000d04504832e32e00000d01f02232d32d00003805c06732c32c00001604304a32b32b00001602e03532a32a00001003803e32932900000b04304832832800000b03803d32732700000b02e03332632600000405c05f32532500000402e03132432400000401001332332300003306f07432232200002203d04032132100001a03203532032000002006d07231f31f00002005f06431e31e00002707b08231d08200002705e06531c31c00002704504c31b31b00001f05e06431a31a00001f051057319319000,
0x5737037000002705e06536f36f00001f05e06436e36e00001f05105736d36d00001805e06336c06300000d07b07e36b36b00000d01f02236a36a00001605c06336936900001602e03536836800000b04304836736700000b03803d36636600000b02e03336536500000405c05f36436400000402e03136336300000401001336236200000d36136100002e36036000000b35f35f00003206e07435e06e00001f05e06435d35d00000d07b07e35c35c00000d04504835b35b00001602e03535a35a00000b04304835935900000b02e03335835800000405c05f35735700000401001335635600002005f06435535500001f05e06435435400001f05105735335300000d07b07e35235200000d01f02235135100001003803e35003e00000b04304834f34f00000b02e03334e34e00000405c05f34d34d00000402e03134c34c00000401001334b34b00000b34a34a00000434934900005908308634834800003505605934734700003307e08334634600002005f06434534500002705e065344,
0x3100002806d07339a06d00002006d07239939900002005205739805700001f05e06439701f00001f05105739639600001805105639505600000d07b07e39400d00000d01f02239339300003805c06739206700001602e03539101600000b04304839039000000b03803d38f03d00000b02e03338e38e00000405c05f38d05f00000402e03138c38c00000401001338b38b00003306f07438a06f00002206f07238938900003106d07438838800003105205938738700002006d07238638600002005f06438538500002005205738438400001f05e06438338300001f05105738238200001805105638138100000d07b07e38038000000d04504837f04500000d01f02237e37e00001604304a37d04a00001602e03537c37c00000b04304837b37b00000b03803d37a37a00000b02e03337937900000405c05f37837800000402e03137737700000401001337637600003307e08337537500002206f07237437400003106d07437337300003105205937237200002006d072371371000020052,
0x5f04710825725f24920f2120f90f62090980ff2223682301ec1ef36708e1b20e31ed1e337e2120000e51ed2482300002240980df0e11de1b21f73683680002571e31c638224800010408010510b04710825726d2491ce1cf0df0e31d21d31c638224900010a1ae2490000a00f82320462540cf05f0cf0001d60e50da1f310a0001040d60db1d21ae1ae00010410a1040001e604626d08038610510b1c71ae0001ae0ed0a00ed0001ae0ed0190f823204605f0cf10510b10a21220f0f63692261d00ca0db1cc0ed0001ae0f82320981b51db1e03642260001ae0f81d71f81ff0983691b536900021d0971ae1d71ae0002262482490f80f80002212302320f623200025408510b01900000501904610904600024b08008710c0ed1cd10a0052061ae0a122122605f0ed0002160971ae1d00c11ae00008008710c10a1cd0ed24b2060cf0971ae1d00c120600010910a04710a0002060a10cf0000870801cd1f81ff0cf1cd0000870802132402490ed0ed00003307e08339c07e00003105205939b,
0x11a2f02df0000b60b41d31cc3822f011a2df00033a2d82df17917900004e17218b18c33a33a0000ba0b92dc2de0b62de0001d30b20b31441762f31440002d22d42d117f2d400018817417400004b04617417e18f3381740000a00a124d0a320021e38c24d0001eb11111525825f2611c637e2580001e61cc24925410d1d21d304604704b1c73842540001eb0fc1000c022823323536a0990002171b81d11d21d30461d01d70db0da0d91ae1ea1fe1f025410d0991cc11110c0fc1000c022823323536a1cc0000a00a122422210c10c0000fc1001b60c00000a001638e38c22e0f30001ea04604704b1cc3841cc00010d2611c63850990000a00a102625020338e10c00010c10d10f02c10d0001d30f31d00990da0d90071020f70c01b81b80000f32150991cf1ac0c50f30001d30071020f70c82391ad0f30f300004f0070f30070000ed21221601d21d0970f32170071d31d61d21ad1d136d2170000df1cf10a0d61d60001d61d31d50de1d30000ed0f82320460a00cf10426d08001910510b,
0x1e333533e1d31a33421560001a619734c19700009810a0db10a00021510807f2171c43070e50e40e21f93200002222151eb1e336b3351d30c82440fe1012283070001cc1c40981c40000d80e21b20dd0000dd0dc0e01f70e00001d31cc23023000008e11c11d3493490000b50930b42ce0bc0ba30c10d1ed1c610824d0a61582cd1a635734311d32200021710211908e0b40b204621e1b03962350f93451a51601612f93450000930b90bb2d11a034035211c3450000b20930b50b42cd2ce1a51a635734511d1a50000fe1011b62f000022d2310fe18800021736b1ba1192ee2ef2f01881ba00021730e3171441743223161ba2311011ba0002171cc36b2540b40b615711911a30e3170b314317417c30731623c22d3201430000b60b42ef2f017e15700009809a3350000010a12170992221eb0460a60a737e3931c623538b0010000a121709922204624d0b30930b70b90ba2ce0b40b630e2df0940952df0000b60b421709910c0a12221eb04610d1771561573352df09809a0a60a737e1c4,
0x1b400138b0e62281f334111c11d3492c60bb15717934e0b50bc30c35d1531581591a61a919e01e34f0111662f930219116600008e0930a011911a2c62c60001a82140bb33f3401a03410003433443411a81a800001910d1ed1e321709910c2582620470460a00a122424d2221eb0b80ba2df35734c11e0013351931d32301cc25438232038b10a1b92f02282291b224423e0e60ec08029e32209517911911a3043330b617a30e3220001d30b208f1440ac0ad17911911a30928d0b611729429e29f13d29e0002ee2f32f418217900008e0fe22b0e900a0fc24423e0f72140a02273491020f91560e01c70dd0470f01e33351cc10a1b20e61f31c61082430311c21d31ed1eb0192620570ec19708534c1953563471aa1a31ab33f3462df19c3481442de2db1791982140002db2dd0b62db0002d433a2ce2d00b634800034834719c3470001b41b90980d91d315600010b11510c08700008701901900010d0ea0e90870e900008e15610d0ea0850850000bc0ba21e2150a000a1c73490dd1eb1ed,
0x190461831861871a52f72300000a011911a30e31232317f32000009301908e0b90ba0010b71432ce0010001d301910d1c72171880460a008e29e11911a0010b40b614331633318c0010000ba0b90932ce3383231840010000ba0b90931571792ce0b529e00001910d1ed1e321709910c2582620470460a00a122424d0013351d323025438232008e29e05f2540001ed1e32170990a00a101910d10c25804704622424d2620013351d33822542303202f023e08e2440ec08038b2281cc10a1b20e622b1eb1b429e0931640b932221429e00008e0b329e29e0000a00a11ed1e301910d21709910c2580013352541cc10a04704622424d2621d33822303201b41b20e61f308e2f024405738b2282221eb0931660b734111c11d3492c60bb15734e30c0bc16035d1a61a934f2d216416400001910d1ed1e321709910c2582620460a00a122424d2221eb0010a60a737e1c408e30700100009301910d1ed1e321709910c2582620470460a00a122424d2221eb1d32301cc25438232010a08e2f01b2,
0x10f1131c610f0001e31ed0a02321880992f02441020f01b60ea00f0473900ea0001e31ed1eb0a004621701909910d1c60010a125410c1c422422221e18825830724d0472621c708e2f010a24423e1b01b205609b0e60801d31f61743380b20b314417933911a0560001eb1e30a001910d1c60010a11c41ed21709922225421e18810c2583071c717410a1b20e61f62f023e2442620472241433383380000192170b40b615711931731617417400004601910d00124d0a00a134511a32033832318433800021e1b009b1d30190a01792f82f90b518e18230e3453450000a001910d1c60010a125421e1e31c41ed21709910c2581c710a3071b009b2f024410223e08e26204622424d2221eb0b71433201631430001081070470010001ed1e32170992f023e1b60f915624422222409301910d1c60461eb25410c24d1c421e1882580472621c739610a1b01b209b0011630bb34f11c33f3401a01630000bb34f3521a034f0000e61f31d30b70190460a02303121601631a52fb1ba2f2182163000,
0x19b0e41b50eb08700125725f2613930eb00019b0e40a01c40a300d25025f1120870000970a025826c08e01c0dd23c0871c70800eb1042361880a30a40a60eb0000fc10023501c00026c0dd0871c708700026f08001c1130800000e50e40e31f90e400005610f1c607f19b00008e0e01ff1d60df19b0970981b41b20fa33910d0ee1c125810400126c25701f2352360ff26c0000970983351af25800010d0a005f00a2550a401f1072611070000191c91c307f1072783390000e01e01ff0d61ff0000e50df0e11f919b0002160931c11b50e61f31a80b90bb34a33f3401a01a70000a008e11c11d34a34a0000a00b50b40933492cd2ce0ba1a61a81a80000930a010d0701050a11c926a1792ee2f41d30b61781800980941c10950e60961f33492cd1a82c41a61a719b1a106e06e0000b20b308f0ac0ad0471192ee2f42831821162962ab2af13d24d0000b30b231531931a18204700005610f0f010f0000f02780f000004727810d2780000a010b11502625027439038e03d2450f0000075077,
0xeb10d01910e03c02c27427310407f2511c110c0a338e00d2251b32321b50fa0a40e41b61eb1ed1e30ff2361b73930e61f330606e1570b73242ed1701872f73060000a008e11911a3043060b630600026c34a1ac16b0a008e1d31d21d11d01cf0e41eb05610f19b0ea10e03c07f10d02c2731c901510438e10c22521f0fa0a30a41b60ff2361b73932f611911a3043060b610f0001791570b73241702f62f72f518f2f60002160971b834a00026c08e0a00981d30d90da05610f19b1f310e03c07f10d0db02c27301510438e10c2250fa1b61b70ff1ac0000b50b426c08e0930871d31d21d11d01ac0e40a01eb05610f19b0ea10e03c07f10d02c2731c901510438e10c22521f0c00fa0a30a41b63240ff11a2361b73931a716b16d29e34a3492ce2cf0bc33e3421a316b0000bb34a33f3401a034a0000b50b426c08e0972580a00eb10d01910e03c02c2731042510a31c31c110c38e00d2251b32321b50fa0a40e41b63241eb1ed1e30ff11a1b72eb0e61a71f317f2ed08700025809726c08e,
0x18211611833131829629f17313414213d2c129f00010d01910e03c02c10410c0ff10323901c2740ce1fa2732ec1190ea30c0b50b715031531814b2ec00010d0191ff26c0cb2e60002580462032561ff0cb2560000a000a25500e2c40a420123218839020300010410b0802c40000a00a42012010000462580a010d10e03c02c2561042510a410f20125600038401907f0150a00932030b40b60ea11b2e632632f0b717717e2f40941840952ec18a2c40bb34f2cb11e2ec0000a00932c411c34d34c1a61a92d22c40002c42c533b19d2c40000b60b430e3150b70ea0002ea2e82e416d2030000192580a016b02f0a317037937b1d91de2f73800e210e1b51ed2030992f70001dc1eb0e217000000a2620f01d91de0e21eb1ed37e2f700010408010510b00100a2620662570f01d91de0e21eb1ed37e16b0003793771da0f00000192580a010f1040800f010510b07f26206625739338e24123a2240ff10f0000192580a002f0a338e00d1b31b53790e41eb10f00008e26c34a0a01ac16b10f258,
0x22034a0a033521f1d30d41c61bf10d38c02f1250000b60ad08f2900b40b12222230fa2331002170ff2362342200a00a310739625102f2b538013011a32e3960002332b22942980ac0af13629c2851161270002342202230b01282b22b113d2b200012812612729212800010d01903c10e02c1041c10e20e61f32e61e327407f08e2200571c81b12231c30700b20b308f0ac0ad2ee11911a28631911617629d3090b012614509229d00008f0ad0ac0b30b210d01903c10e27408e02c0ec07f0701042511792f42832ee1161171822862af2ae15f12514213d3312f12c11732ee0002e610d01903c10e02c1040a00a310c25127329f08e3061c30f300d2251b50fa0e41eb1ed1e31b60ff23623724d0f30002e610d01903c10e02c1040a00a310c2512732740f010f1df1b31d91de2f72051ef1e61ee0fa0d40ce09b1b71b51f80ff1030c001c09f2392ec0b20b308f0ac0ad29f2f32f42831761822fa2940b012109009229f0000ad0ac10d01903c10e27407f07002c10425111931531a28614b,
0x3090000b40b632e32f17e32e0002222230fa2331000cd0e41e31eb22034a09a09e09e0001d02260cd0000ad08f22022322234a0a01da1e11e61db0e410b2551041252780773351cf0e61f31f60cd0c411a1bf1193041da0001da1db2551041e12222230fa2331002170ff23623422034a0a007f0ec1252400a31070a425107038006d1c111a1c330436f1191250001e12222230fa2331002170ff23623422017307f26426705725b03c2551c53802550001db1da2222230fa2331002170ff2362342202c108017307f28326710510b05700a10b0000801e12222230fa23310021722034a0a02782c411507702c02625021f03c38c2551c53801730001db0e41e61e11da22022334a0a010428327807733521f1cf0e61f30cd1bf05f38c02f2c10002780e42222230fa2331002170ff23622034a0a00a31070a425107738b3801151c627403c0770000b60b41db1e11da2222230fa2331002170ff23622034a0a01250a310739625117e38032f11a2830002222230fa23310021707f1db0e41e1,
0x16235b11d33f3401a03420000cd22022326a0a038c3241b309a15f16230016200038b0932ce0bc3431a634b11c33e3421a334200034335511c3430000a01c610d0701050a130622322005610e10c0fa2331e31eb0db0c00cd15726a03c02c32a09a38b0ff23608e2742340ec1c10e61f31c90151ed0bb2d30bc33e11d35b38c19121f1b32161910000bb24c03b35c35b1a035b00011c0bc0bb38b0a00a109338c05721f2451b30a335430135c1a61a919f03e3592d418d1713022f91911910000930b90ba2ce38b0000bb0932d335819f11d3402d30002ed2eb15f16d0001e32222230fa2331002160db0cd1571ed2400ff2362201070a038b26a0701c61c906d3991051c12f616d32421600009810a0db1d70db0002222230fa2331002160ff2362200e62f62261d72f60000b50b706e06e0000e40e61f32f61d32ed2eb15f2f60000e40e61f336e0a02f61a82d13002d018f2f600018215f3012d10000bb0b90932d02d10bc1991a93542d000030b30d16d09a0000a011911a32e304309144,
0x3780000e41ff0d91db1d009e1e00a01de37a25102f3791de0000a010d37825620336521f37a0000e40d91d01e01ff0a01d91de3350e20d00cc0a31ee01901537e10e2611de0000e41ff0d91db1d009e1e00cd0a010610c0262500fc1003792281d909f1060001042c408002c26610510637a00a37826a16b3791fa1060001ff0a01c40a310e0a40a63420001de1dc3651bf0000d90e41db1d009e0e21701de3650c00000980d91d30d90000e41c10cd1e01db0c20e20fc01c0c423b1ef1ee1032371883700c20000a00a10e408e1b51ac38e0cd21f00d0a31b50000e42230fa2332340ff1021b71b50d81b500008e0a00561eb1ed1e307f1c634210d10e03c1d31ef26a07027402c1050a110c3060980c022322009e1c10cd0fa1bf0e615723323438c06e1f30ec1b31622ed15700007f11211327407f0001e31ed1eb1c610d1c93420b50b71793420001e31eb0561c610e10d07010510c0a00a13062230fa2330ff1b70c00db0cd15723608e03c02c2742340ec2201c90151ed38b3420bb191,
0x9f1701ee1e00932ea11a2a23251460b538b16118014b1a50bb34f11e35c2cc19f1a50000b50930a030e1611a50bb34f2cb11e16100007f1ff1702e814632832f15214600038b0931801460940962ce2ca2cd19a1460000b718c32d32b14b2e80000b43173170000e41d01db1e02e92ea2e81842ea00011a32e3243250b50b718c32d32b14b2a200007f0700b20b308f3170ac0ad2f811a33332d28d1821171182961322a20b02b32ac1382b30000b632e11b31731617e3170000b32fa2f81762f80000fc1002091de0002242250c40c00000e41ff0d91db1d009e0cd1de0c01c40c207f10e25f2570eb09f21e09b00d1d93652240fc10020909f0000e40d91d01ff1db09e1de0c00c21c410e0eb1e03623642253651d933509f34209f0001de0e41ff0d91db1d009e1e00cd1042c40801051c70eb0c03672251883640c00000d90e41ff1c410c0262501b50c20c20000e40d91d01db1e01ff0a03781de10602625021e37909b1d91de0001042c408027810510825f26200a37816b1ef1ee384,
0xca0000e41ff0a00f30a10ca1c70d80e21cf1703623671bf2450d80000e41ff0a00f30a10ca1c70d81db1e00e21cf0f136236423836200022c22e0f10f10000f40f22330d00002c42781040800e40d00ca0c90d71fc0ca0001ff1e01db1d03780d00000e41ff0a00d90cd1e01db1d009e09f1dc1ec1701ee0eb3780d010c2500fc10001c2280a30f32033762611de3930f30000a01000fc2280a310d01907f00d20120d0f30c40f30000cc0d001907010e11526227800a3840d00000d90e41ff09f1701c70eb0eb0000c20eb0eb0001042c40801c71051c70000d90e41ff09f1701dc1db1d009e1e00cd1c41c007f10e0eb1c71150c01883633621d91c233507e3422090eb0000d90e41ff09f1701c707f1db1d009e0cd0a01883901de20e1021012441880000e40d90cd1ff1db1d009e07f25709f1701c718821e0a03903171de09b1d92031e01dc0eb0c00800702611ee1ec20920e0fe22f2440f90c31f81a50b20b32b32f811a33332d33218220e0000e40d90cd1ff1db1d009e0a0390317,
0xd40ce1bb1bb0002222230fa2330ff23623422005724c0a00a410021707f0ca02f1d90be2581d30d41ff1d42481d40001c61c90e01d900021f0a00be1d30983353601d90be0000a20662222230fa2330ff23623422005724c0a00a421f10021707f0ca10d10e03c02f07025b01624030a24e0be0bf1d31e533530a0001c90c60c41ca24e0002222230fa23310010d02f0a024c2200a421f21703c25b01624007f07010e24e2340ff2363930ca2582e61d21d11eb1b737e0db1c91c10e630a15711911a30532e0b731e30b18430a0001d30b20b314417911911a30a30a00027805700a03b03c3930000a20a01042c408027810526200a3932222232200fa05f2332340660ff05738c2410660002c410408010526227810825725f0a20a003d04e38e22421f39324123a0ff3930000a00a10f40f20d01042c42282350802780a210510825f2622093930a20000a00f30a11042c408027810510825f2572620ca0f40f20d02282352093930ca0000a00f30a10ca2c42781040800d808e0e80e7247,
0x3350a31d70002402261d71d30bf1bb1d70000a22222230fa23310021707f0ff2362342200660ca0a039324807503c0671d925f25702f0701fa1b10a43992400dc1bc0d30d21be2480002222230fa2331002170ff2583690db0cd1b11af3801b10001b71be1d63690002222230fa23310021707f07503c25725f0ff2200ca0a01bc0a42580dc0d31b71be1d61bc0002171f31f61e53690dc3801eb0dc0002222230fa2331000ff2200ca0a038c21f1bc1f31f61e53690dc0771eb1bc0000d31e91bc3881bc0000a22222230fa23310021707f0a02202340ff23639324807506707003c2570ca1d90660bd1fa0a43992401e71fa0001e71fb1e70001f91fb1fc0e61fb0000c31f21e73701e70002222230fa23422021f1d40d31fb1e91fa3721fa0002232220ca1f31f61e51fc0da0c43351cf1d40002740751150750000a22222230fa23310021707f0ff2362342200660ca0a005724c0a421f30a1d40ef0ee25b2730162480be1c61ff0df0e11ca24800021707f2581d31bb1c626c248000217,
0x2200a30a438c1b31271c10e60cd1e31eb1c824007025123615711911a3093040b40b630832632f0b717e31a1841901200ad0b13960b02b412e1302913960000a00e00ca15711a3260b71191d31eb1362a01161172872841201200000b02a02a113d2a00000a02942980ac0af1362902b52851291172a51360000a20660a00a32200a42222230fa23310021707f24826110d0ca26723410e03c2740ec1d71c90e00ff24e1b70db1eb1c824025126923629d15711911a1250b40b614514930832632f0b717c31a18419031114a1282b22942980ac0af1372b52a411729d0002222230fa23423310021707f26726110e03c2740ec2692200a00ad0b11da0b01282a72b412e1280002222230fa23310021707f26110d0ca26723410e03c2740ec1d71c90e00ff1b70db1e31eb2402512692362200a033509e0a30a429d38c1571b311911a1250b40b614514930832632f0b717c31a1841901270ad0b11da0b01282a72b412e12700021710e03c27407f10d0702510ca0a01d70cb0d41eb1e31d3380,
0x1905f09d1d700009d09b09d0003060660a20ca1eb1e32f00f82170fd07f1b61ac10e03c10c02c2740ff1d72370ec0ec00025f25726137e1ac00031e0660a20ca0a01271ac30626c1eb1ed1e32f019b0560f810d10e0fd25102f1c310c1b638e0ff21f23723624d30600031e0660a20ca1271ed2ee1270000e01ff0df1d60981bf1c31c12242250ee12700031e0660ca1e319b05610d10e03c07f10c24e0990f82ee0000660a20ca0a02222232200fa2332340ff10023621707f24826126726910d10e03c2512740ec2401d71c81c924e0e01b71eb1e30db1c10e61272ee21f38c24c03b17915711911a30532e0b731e30b18431e0001d30b20b314417911911a31f32e1790000a20662480ca2222230fa23310021707f26110d10e03c2672342740ec1d724e1271d31c90e00ff1b70db1c10e61f31e31eb1c82402362200a00a329d3960b20b308f2ee1440ac0ad11931f2860b61162942a02ee0002222230fa23310021707f26110d0ca26723410e03c2740ec1d71c90e00ff1b70db2690a0,
0x2562580a00a71b02040a30e11fb00f0ce07f26d1f41f136111911b2e40b40b615415a3332eb18432917b3060ad0b12820b012d29b28b1231230000ca0e01f11ff1d62822a91162820000ca0e01f11ff1d635f2940ac0af2822a911630600025f07f26d00f0b012d2bd2be13d35f00025f00112b12c12d29212d0000b20b308f0470ac0ad11b28d1182ab2af2ae13d2ae0000ca1ed1ff1d61f20d52560e01b40df1b20fa2582e61f11f40a037c3793772641b00010a737c0000a70a30a700001907f25f26a3793610000a20ca0a006631e3063611f41f21ed0d50e01ff0df1d635f2561b21b41f10ee25102f3790660000a005f0ee1b00263770ee00030631e0660a20ca1d735f1eb1e336110d1ac07f21725410121e36a0fe2353610000ca35f1e31eb0a025102f38e21f0a33613610000ca0a00e01ff0df1d61f109835f1bf2502512242250ee35f00030631e0660a20ca0a00ec0e01ff2e60df1d61f50982582561b21b40fa1d71d837702602f0ee1d70001ff1d60980ca0e01f10a01ac07f,
0xf07f0010ce21726d0a32500a720401c10111122d1b01032392e71680ea18333a17f32130e31018b31000016a17f32317f00031231333a33a00025f00125011107f26d00f0b20b308f31a3150ac0ad0b618217828633229611611816816a1342ba31835f14233a2a62fc1511680000ca1ed1f20d50a20e01b41ff0df1b20fa1d606608e2562582e60a025f0010a71b00e11fb00f0ce0800a307f26d1f41f13611f611911b1230b20b308f3323330ac0ad17618228d2e729412b1540b00922e700006611b1190ca1ed1f20d50a20e01b41ff0df1b20fa1d608e2562582e60a025f0010a71b01f11f41232e40b70b62eb1230000b70a00ea31230e16a18332318300031a31931518209600031a31919027d0000ca1ed0e01f11ff1d61f42a929c1162a90000ca1ed1ff1d62581f20d50df1b201c0ea0e01b40fa22d1f11f40ad0b10b90b02a929c1160b90000b10ad09327d28f0b934f0b519431a09617a0b90000a206608e37c0ca1ed2e625f00125011104e1f20d50e01b41ff0df1b20fa1d6,
0x2560df1b20e01b40fa2420a01f41f12e63612580e11fb30f0b614709631a20b2371820ce0d40ff10326d21720923933700102620411133a18116f08216f00030f0b63100a206608e37c0ca1ed1ff1d61f20d52560df1b20e01b40fa2420a01f41f12e63612580e11fb0b520c18b2e916814731431118220907f0013232170a302620411130c27803620a0b90ce10323933a18116f2e70b029713c13d2be11813128814700012f1312ad2aa0ac1310002b60ac0af2a92e70002b62ab1182b60003100a206608e37c0ca1ed1f20d50e01b41ff0df1b20fa2e60e11f11d60a01e91b037b30c20a2040ff00120c20c0003100a206608e37c0ca1ed1f20d51ff0df1b20e01b40fa2421d62582e60e11f10a030f3150b516830e1e920437b00120a2090ff30f0000b50b40ca1ed1ff0e11d61f418b1482e916800001c2422350ff2420000ca1ed1f20d50e01b41ff0df1b20fa1d625809d09c18b0000a206608e37c0ca1ed1ff1d61f20d52560a01f40e01f12e63611b40df1b20fa2580e11fb1f625f,
0xca1f41ed1ff1d60e01f106608e0a22e63612581f20d51b40df1b20e11fb25637c3102bf11911b3370b30b72e52ed0b61873253031822560001ff0e10ca0e01f11d60a029a2e50b62e43251e918237b2780363373370000fa2420660a20b229a2572612092ae0ff23729a0000a00010a302611127803633332d33218229a0003100ca1ed1ff1d60a21f20d506608e2560df1b20e01b40fa2422582e60e11fb1f11f628f0b20b308f04731531a0ac0ad20b2371822862960ce0d410311611812a08026d2bf29a0b02bf0000a206608e37c0ca1ed1f20d51ff0df1b20e01b40fa2421d62582e616f0b728f2c40262041110ea30c1de23228f00016f0b73100a206608e37c0ca1ed1ff1d61f20d52560df1b20e01b40fa2420a01f41f12e63612580e11fb27803620a0ce0d40ff1032172092390010a32040ea30c31220c09d1871862e908214813f2bd0ad0b12a928f0b028f0002e70b02bd2be13d2bd0000ff10323921706611813128828908413f13f0000a206608e37c0ca1ed1ff1d61f20d5,
0x1fb0e01f11d60df1f20d51f40660a20a008e2e61b21b42580fa3612422562202332081000ff37921720a07f2c437b2572612010262041e904c2b70b30b709330c33c0b62c82eb0ba0bc14c3542c71a614c0000a00660ca1f41ed1ff1d60e11fb0e01f108e0a22e63611f20d51b40df1b20fa2562082331002170ff20a07f2572612582c420137902637b1e904c2042342202422bc27c31a31927d18e1822b72b70000b40b530c27c0000a00ca1ed1ff1d60e01f10e108e37b1e909333c1f41fb3792c402604c2b711827c0ac0ad2862b700008e11e11c33c33b0bb33c0000ca1ed1ff0e11d60a00e01f137b1e91f43792c40261fb0d40752b10ad0b11160ae0b02952b71382b70000a02992a81161160002c00b02b12be2b10002942982c01372c000011508013d2b11162992a30ac1412bb2b813b2b10001150800b208f31a31927d0ac0ad1822862941161181260b02ba09029313d1352a32bc14113b2b82bc00011508008e11911b32e2e40b20b333332d1822fc18c04c33018104c0000a0,
0xa31a23720000a22200ca1f414c1ed1ff0e11fb2232220fa2343720662330ff1002171922c420421f07f1f20c30e01f11f61d60df0d50a03793391c11c81150801a211b32e2b23240b50b716532d32b15f1a200011b0802222230fa2420b20b308f33332d0ac0ad15c15515f18229628d3302b233113213311711818c2b02d11421512a62b20000ca0a22222230fa23310021707f1f41ed1ff1d60a00e01f122014c0e11fb2343720660ff1922c42043791c821f1f20c32402421a20b20b308f31a31927d0ac0ad18231f2942860b01260900921a20001ed1ff0e11fb0e01f20d527820a0d410d3391920000930a22200ca1f414c1ed1ff0e11fb2232220fa23437221f1f20c32330ff2420e01f11d60df0d50660a02c42043791c31c11150802b70b50b731a31918c17a18418232809411a09519211e1a201119935a3581961a20002c32d935d1a21a20000bc1a435a2c30000930ca1ed1ff1d62c32c72c91921920000a03793260b62e032411a2b70003793262eb11a3260000ca1ed1ff0e1,
0x11508007f1c833911b32e3251a00b732b1a00000ca1ed0e01f20d53390a032509307f1f11ff1d61f416d38b14d2ce0bb1a011d2cb2cc15f1a00000bb34033d1a01a00000bb0932cc35c19f2cc0000932ca2cd2ce19a2ce0000b518c32d32b15f32b0002c40ca1ed1f20d51ff0df1d60a00e01f137b1c111508007f1c833916e11b32e3253240b50b718c32d32b15f16e0000ca1c81ed0e01f11ff1d61f40a016e0b730c3260b616e0000a20660ca1f41f21ed0e01f61f11ff0e11fb14c2232220fa2340c32330ff1002171923721e21e91d63350a02c420237b0a30d533907f1c80df1c11152b224024222020430d30d0002c42022232220fa2342420b20b32b218e2b20002c40ca1ed1f20d51ff0df1d60a00e01f137b1c111508007f1c81f416516e0b73260b630d30b18030d0000a018e0b40b530b31f32416e16e00031a31918e1822ef32d11a18e00011b32e3240b50b716532d32b15f1650000a20660ca2232220fa2330ff1002171922c420223422014c1ed1ff0e11fb1f40a037221f,
0xad2b629611b32d33233318232d0001922171010660a20ca1ed1f20d51ff1d614c0df30d1bf2252240fa01910d20900121f0e01f136b1d81f40a024c2043771c111104b0a30e11fb0c820b2420a72e00b20b308f0ac0ad2b629611b32d3323331822e000031531a2861821182962ba13d2960000a03772b70b50b737211b11a3152e00b62e00000b70b532d3323331823720000a03262b70b611b3242b70000ca1ed1ff0e007f19210d0cb1c919200007f0a20ca1ed30d1f20d51ff1d614c0df1bf21f24c2252240fa0660a025f2572091de0ff2321920a82c41920001ff0e00ca04620307f10d0cb1c924c00014c0ca1ed1ff1d61f20d51f40660a22222232200fa2331000ff2171922c430d24c20121f3353631d830d0000a20660ca2232220fa2330ff1002171922c420207f1f21ed1ff0e11fb14c2340c32402422200e01f11f61d60df0d51f40a03721e21e933537b0a33391c11c81152b230d16e1a027c18e0b730c2e332e11a30d0002c40ca1ed1f20d51ff0df1d60a00e01f137b1c1,
0x11b11a31531a0b61822fc18c31b31818119200008f0ad0ac0b30b210d0011f11f633333228d1761751822940b012b09009233618414d2ff3360000660ca1f41f21ed1ff1d60e01f114c30d0a20d50df1bf22422521f24c1922170190fa10d0e11fb0c820b23736b1d81011032392090012040a00a33771c111104b3262e03671cb24218f3240b61242eb14f32932c14d1240000b62eb0b410d17d17b14f31632a15415a2c20ac0ad35f2ab11828e2b913314f00032a37710d2b428c0b135f2952ab1411401182c22c200028c29b11728c0003240b60b409337710d00120b0b733333231517a18415e09432909518927e2b40910b129b11712428e12400029c29b0b029b0003770ae0af2b429b1172b40000b60b429428d0b012b0910910000ac0ad29428d28011812b12c2af27e13a1a127f27e00032432332518432400011b11a2e12e20b61812e90b508231c31b18f18f0000a03770fa24232d32611b11a2e12e20b61812e90b508231c31b18f3260003723263240b63260000b20b308f0ac,
0x1716c00027c0930ca30c2c80b60ba0bc2eb3543531a61a91a32c72da14d17d31431400010d07f2610b32bc2bc0002f01010e12091fb1112780363842030003653632203630001042c40800363893640000a20980fd1920660ca08e3641f12032073632242423711e309e36a20700019206608e2070ca0a23641f60fd36322424237109833910d1e01f10a00df0e11f71fb37020b23423724c0ff20923907f0012172040a31c13261112623710000a20980ca06608e36433910d1e01f11f60fd1920a023222022d09b2071013750c71e323a2092241fb0df37407f0010c81f71c12392040a320b11132604b2070000980ca0e03641e309b36400011a06608e0a20980fd11b1920ca0a01f61e033910d20820325f36536607f0012241fb2170a72421010c522d3741f723918f0b20b32f83150b62030000660a20ca0a01f41f21ed0d50e01ff0df1d61f10e11fb14c30d1bf22422521f0fa24224c1922170191010c836b10d20b2371d82091030012392040a33771c111104b3261240b20b3336,
0xd21c91c610d0c60000d40d22780750d200008e2f02170d40d22780751ea0001e91ea1e60e11e600006336e0c423c23c0000fd0660a20ca0a00981dd00e1d81db20826210d01907f10e03c26a07037910508e10c24e00e0001920660a20ca26208e37a22223323424210036d2171fb07f0e11c62620000ca0a20981dd1920a03791ac0010a302637e1112622620000ca0a20981dd19236536a22424237a0001db1d82321b036b1b00001db1d80ca1dd0660a237a10d2080a72321b036b2080000ca0a20981dd0fd1920660a020702f3781e037a10d20800e25f0a737700123220425037520300e00001901507f37a0000a000e25f0a70010a70000ca0981dd0a00e037809e25137a3780001dd1eb0e01dd0002070a20980a037916c0e037809e02f37a02f0000a02073790a20980fd06611b1920ca1f61e03642040a320102f02610d36320323221707f3800d12092611e31b20ff0a83890e124223720a0801fb1f70ce2bc09327c33c3140b716716c31909430b3112c716909517b2c91a11a4,
0x1900b714f2eb32932c14d1cb0000a00a21560fd1012330ca1922f024c06610d2091ce0e01f50010a31ff0df1f60d60e11fb3871c11d63713363240b60b40930a71f123531533333215a1541900942fe09514d27e3292b417b18a0910b129b11728e28b13e1221392921900001920a20ca0f82232251012f00e01ff1f51f11563751560000fe1012351eb1e32f036a2f00001920660ca1d01f51e40e01ce21707f1be1c608e10d10e03c07024e10510c1ce0000ca1921ce21707f0e01eb0fd0a20a01ac10d10e0150701050a310c3802420cd36e0db1b61be0ff1be0000e00fd1012f023536e1ce0001920660a20ca00e1d31c70db1cf1d01dd1ce0df0e61f31f623c08e2f00d12171d00001d31920a20ca0da1cf1d01dd1ce0df1c70d12170992f03071c70001d31920660a20ca0da1f31f00d61e31c70c61cc07f1ac10d01526a07006f0da0001e31f00c61f70d12170992f03070c600007f0d10d41ac27403c0d10000660ca08e0561c707f1c610d10e03c10c24e1c70001ea0c60c721707f,
0x1c620a0e01ff1d60ff1f51f122422236526400024c21707f1561920ca3801042c408026426710525700a0363861f61e51be26700024c2171560fd0a20ca0a00a32011e60db1dd0cd1d82083803800002690a20660a00a320124c21707f1561920ca3771be1f11f51f61ac38810d0702010000ca0a01e31e41ff3771d63770000a20660a00a320124c21707f2321561ce0fd1920ca26a02620426910d20925f0a82222342420ff20a32e0363851f51f137e1e31ff0e11d61fb36304c2bc30b32530c1842690001920a20ca1e60db1dd1d837e0360001560fd1920660a20ca0a01012332f01ff0e124c1fb3390191cb10d08e2090010a33670261112032780361e238224c0000660ca1560fd1011922332f03391cb08e0e01f60d61ff1d61f50a224c0a03770f02083670000e01f60d61ff07f20910d0cb3393390001560fd1012330ca1922f01ff1d60e01f10e11fb0c82373671f60d61f537a1d83750a224c0df2351ce0660a001910d20900120b0a32043873711c10a711104b1cb3363240b6,
0x2172490a736b26c1b41b237b0f005f24210027804b20a20432d1031742472fd11b30c27c0b70961b20000ca10c0e01f61f507f0190460a037232532330c15d14d1852fd2fd0000a007f01910d0010a110c1ff1d60980ca0e01f12201b009b09b0000a007f01910d0010a12170ca1eb1ed1e305625409922021e22410c0a311127804b3823831d31fd1f51f60983650e61b210c0000ca0a237121e21f1e333524e07f2541cc2492490003710a20ca21f1e33351d324e21e1920661ac10d01907010e03c10510c27402c2052000fa2420990d43812280cd1e80ff0db23736937024e0003710a21ff1d621f25821f0001eb1e31ac1ac0000660ca08e21f05607f24e1c624e0000a237121f0ca0e01ff1d61f51f10983353631d821f00006608e0a20ca10d01907010e03c10510c20524e24e0000660ca15624c21707f26708e26437110d10e03c24e10c37100026724c21707f1560fd0a20ca25f1c60e01ff1d61f50982623711d837100006626708e24c21707f1560fd0a20ca1042c4080105209,
0x1032470c826c37710023b0ca0e01f50ee2040fc2220a301c02611104b2ae14d11b0ea1f109333c2783840960b90b52e72c838b0b00bc34f0aa0aa00007f21709b1002490f023110323b0a001910d0010a10fc2222470a30460ca10c0e01f51ff1d60980e11fb0c826c0ee01c1b21d837702611104b2ae3272e432532314d14d00007f21709b1002490f023110323b0a001910d0010a10fc2222470a30460ca10c0e01f51ff1d60980e11fb0c826c0ee01c1b21d837702611104b2ae04e2040b60ea15b32732700010c1ff1d60a007f01910d0010a124923e36809b00010c1ff0e11fb07f2172490f00c82472461030f000007f01910d0010a00a10a30460a62422172220a710c1ff1d60981b21d80ca0e01f11f524926c1b40f005f02620411127804b20a32d10324709b11911b2e52e40b60f00000ea30c27c0b709609b0002222331002220000a007f01910d0010a10a321704609b0a61b22222331001b20000a007f01910d0010a110c1ff1d609809b0a30460a609c1e60ca0e01f11f50df,
0x22a07f0ca0a023e3681ed1ac10d10e03c26a21002c01610200024922b07f0ca10024423e1022280f93681ed1ac10d0e920d20d0001ac1c61ac0000ca1ed07f01910d0561ac05600024924423e0f71ff1d63683680000fc10022810000007f21709b0fc10004e22807f00007f2170a001910d0010a109b0fc22210001c10c1ff1d60980e11fb0ca0e01f11f50462490a31b21d80f023110324723b0c826c3770ee02611104b04e2ae30e11911b2e40b615b2eb32932c18404e0000aa07f21709b1002490f023110323b0a001910d0010a10fc2222470a30460ca10c0e01f51ff1d60980e11fb0c826c0ee01c1b21d837702611104b2ae0df1f72780ce20422f0ea18309633a0b517f30e30e00007f21709b1002490f023110323b0a001910d0010a10fc2222470a30460ca10c0e01f51ff1d60980e11fb0c826c0ee01c1b21d837702611104b2ae0932041f133c14d11b0ea0aa0b72c838b0bc3513533541a30aa00007f01910d0010a00a11b204610c1ff1d60981d80e11fb21724909b0f0231,
0x4a01f0001ff0e12490a01031bd04b26c08e0a10e80e80000e81040800e80002491032311ff0df0e11f71fb0ca0e01f61d607f0a004a2780d40ce04621701904b08039910d1de04b0000d304a08004a0001ff0df0e11f71fb0ca0e01f11f61f507f2490c80c32320f821723f0fa1032453731e61e21a00d40cb27800f2570453730001ff0e11fb1d80c80df1f70c323d0ca0e01f52321f624923f2453731e236d1d61f13652330f51e62170f80d607f0a01c81c910d10725725f20a2c40a41c11152b216e1a027c18e0b730c2e332e11a1a00002490ca22a22b1020fb1032282460f52740e01ff1d61f51f10983352583631d81d800024922b1021032460fb2280f524220d2170f822a22707f0ca0a01eb1ed1e31ac33510d10e03c1d301526a0702741053700db0cd1cf0d40e61c92440c438c0a503b17915711911a30532e0b731f30b14e2740001e61b737037000024922b1021032460fb2280f50ca1e33351d31ed07f1ac10d24220d0f822708e1c90c43701cf1e60db24400020d217249,
0x1c90f51d100701d1d21d336d1c90000fa1c90971d61ad1c90000fa0f52280f50002150fa0fa0001b81c901d01d00034a0070f50f500034a1c90070070001d62152150001d61c90971b81b80001d60971d11d10001d60971d21d20001d61c934a34a0000971ff1d61d60000971c91d321b2150f50f723e0f22282191d21d11ad36d2150000971d31d30001c90970970000a00ca24907f1c924323e3681ed0561ac10d10e03c26a21002c0161c90001d807f2490ca0a00fa24224601f1eb1ed1e30561ac09910d03c2320f801526a0701050a10a30a41c936e1b60ff24538c2111b71c900007f0ca1ed1ac10d07026a0151eb1f51f61c906f1c90001b708e0451b70002472461032460000fc0fa0f80fa0003730ca0e01f60d61ff0df0e11f71f11f51d61d807f2490a02420e823f0f726c2e61b425726136101f2090ff1bd20a]

theorem Θ2 : ∀ v, v < 24 → (Tm 0x52d).testBit v = true → v < 4 ∨ (7 ≤ v ∧ (0x52d : Nat).testBit (v - 7) = true) := by decide
theorem Θ3 : ∀ v, v < 24 → (Rm 0x52d).testBit v = true → 4 ≤ v ∧ ¬ (7 ≤ v ∧ (0x52d : Nat).testBit (v - 7) = true) := by decide
def ψ1 : δ3 0x52d δ4 δ0 δ1 δ5 = true := by decide +kernel
def ψ2 : α9 12 12 4095 255 1287 68 (γ6 κ3 δ4 δ0 δ1 δ5) (γ7 δ4 δ0 δ1 δ5) θ5 = true := by
  decide +kernel

-- params: depth 12 tokBits 12 tokMask 4095 perChunkM1 255 steps 1464 chainFuel 65 nfixed 1179
def β4 : Nat := 0x8000808b0000000000000000000000000000000000000000000000000000000000000016000000000000000000000000000000000000000000000000000000000000008c00000000000000000000000000000000000000000000000000000000000020380003fffffbfffffffffffffffffffffffffffff
def Ξ : List Nat := [0x7,0xb,0xd,0x8082,0x400082,0x4402,0xc002,0x404002,0x600002,0x8084,0x400084,0x4404,0xc004,0x404004,0x600004,0x8088,0x400088,0x4408,0xc008,0x404008,0x600008]
def ο : List Nat := [0x170,0x930,0x80130,0x100130,0x10830,0x20830,0x21030,0x41030,0x81030,0x120030,0x950,0x80150,0x100150,0x1250,0x21050,0x40910,0x42110,0x82110,0x102110,0x81210,0x90210,0x810210,0x900210,0x810810,0x821010,0x841010,0x92010,0x812010,0x920010,0x960,0x80160,0x100160,0x10860,0x20860,0x21060,0x40920,0x42120,0x82120,0x102120,0x81220,0x801220,0x90220,0x810220,0x900220,0x820820,0x821020,0x92020,0x920020,0x40940,0x42140,0x82140,0x102140,0x81240,0x801240,0x90240,0x820840,0x840840,0x821040,0x841040,0x92040,0x842040,0x920040]
def ρ : List Nat := [0x33,0x53,0x63,0x35,0x55,0x65,0x39,0x59,0x69,0x71,0x292,0x10092,0x100092,0x20112,0x1412,0x40412,0x80812,0x11012,0x50012,0x300012,0x322,0x20122,0xa22,0x2222,0x1422,0x40422,0x800422,0x2822,0x8822,0x80822,0x100822,0x3022,0x11022,0x202022,0x402022,0x14022,0x18022,0xa0022,0x140022,0x300022,0xa00022,0x40242,0x1442,0x2842,0x80842,0x11042,0x6042,0xa042,0x44042,0x804042,0x18042,0x50042,0xa0042,0x300042,0x382,0x10182,0x800182,0xa82,0x100882,0x110082,0x702,0x20302,0x1502,0x201102,0x30102,0x220102,0xe02,0x40602,0x402202,0x60202,0x440202,0x1c02,0x80c02,0xc0402,0x101802,0x180802,0x7002,0x15002,0x111002,0x301002,0x2a002,0x38002,0xa8002,0x2a0002,0x380002,0x800124,0x1424,0x40424,0x800424,0x3024,0x11024,0x22024,0xa0024,0x6044,0x402044,0x44044,0x100884,0x110084,0x704,0x20304,0x1504,0x800504,0x30104,0x220104,0xa00104,0x22204,0x80c04,0xc0404,0x7004,0x15004,0x54004,0x2a0004,0x380004,0x1418,0x22018,0x202018,0xa0018,0x328,0x10128,0x20128,0x40228,0x1428,0x40428,0x800428,0x2828,0x80828,0x3028,0x11028,0x202028,0x14028,0xa0028,0xc0028,0x140028,0x300028,0xa00028,0x1448,0x80848,0x6048,0xa048,0x14048,0x44048,0xa0048,0xa88,0x708,0x1508,0x201108,0x220108,0xa00108,0xe08,0x40608,0x2a08,0x60208,0x1c08,0x80c08,0xc0408,0x101808,0x88808,0x180808,0x301008,0x222008,0x38008,0xa8008,0xe0008,0x2a0008,0x380008,0xa80008,0x2070,0x800070,0x8000b0,0x800130,0x2230,0x40230,0x3030,0x22030,0x804030,0x50030,0x880030,0xa00030,0x2250,0x800450,0x2850,0x3050,0x11050,0x22050,0x202050,0x804050,0x808050,0x50050,0x880050,0xa00050,0xc00050,0x390,0x10190,0x800190,0xa90,0x100890,0x18090,0x808090,0x110090,0xc00090,0x20310,0x800510,0x11110,0x30110,0xa00110,0xe10,0x40610,0x2a10,0x22210,0x402210,0x60210,0x1c10,0x80c10,0x804410,0x880410,0x3810,0x88810,0x180810,0x7010,0x203010,0x15010,0x222010,0x80c010,0xc04010,0x888010,0x70010,0xe0010,0x2a0010,0x1c0010,0x380010,0xa80010,0xe00010,0x800160,0x2260,0x40260,0x800460,0x3060,0x804060,0x808060,0x50060,0x880060,0xc00060,0x8001a0,0x8080a0,0xc000a0,0x720,0x20320,0x800520,0x11120,0x30120,0xa00120,0xe20,0x40620,0x2a20,0x22220,0x402220,0x60220,0x440220,0x1c20,0x80c20,0x804420,0x880420,0x3820,0x101820,0x180820,0x7020,0x203020,0x15020,0x111020,0x2a020,0x222020,0x80c020,0x54020,0xc04020,0x38020,0x888020,0x70020,0x150020,0xe0020,0x1c0020,0xa80020,0xe00020,0x800540,0x220140,0xa00140,0xe40,0x40640,0x2a40,0x22240,0x402240,0x60240,0x1c40,0x5440,0x44440,0x804440,0x880440,0x3840,0x101840,0xa840,0x180840,0x7040,0x203040,0x406040,0x2a040,0x222040,0x80c040,0x54040,0xc04040,0x38040,0xa8040,0x888040,0x70040,0x150040,0xe0040,0x2a0040,0x1c0040,0xa80040,0xe00040]
def Φ : List Nat := [0x9e,0x40001e,0x40002e,0xce,0x14e,0x404e,0x48e,0x408e,0x40010e,0x2400e,0x40800e,0x41000e,0x400416,0x4a6,0x40a6,0x10c6,0x40c6,0x4146,0x400446,0x2486,0x41086,0x24086,0x84086,0x204086,0x42106,0x48106,0x408106,0x408406,0x410406,0x420406,0x410806,0x409006,0x841006,0x812006,0x490006,0x42001a,0x48001a,0x4aa,0x10aa,0x40aa,0x40802a,0x4ca,0x10ca,0x40ca,0x414a,0x40044a,0x904a,0x248a,0x2048a,0x20048a,0x8108a,0x8208a,0x2408a,0x8408a,0x20408a,0x490a,0x40090a,0x10410a,0x4810a,0x40810a,0x48010a,0x10420a,0x20420a,0x1240a,0x40840a,0x41040a,0x42040a,0x20480a,0x40900a,0x42100a,0x84100a,0x90200a,0x24800a,0x4b2,0x10b2,0x40b2,0x4132,0x9032,0x401032,0x24032,0x84032,0x204032,0x408032,0x420032,0x480032,0x8152,0x400152,0x204092,0x4912,0x84112,0x104112,0x408112,0x480112,0x84212,0x104212,0x204212,0x108212,0x208212,0x108412,0x408412,0x210412,0x410412,0x420412,0x204812,0x410812,0x420812,0x409012,0x421012,0x481012,0x124012,0x248012,0x490012,0x4e2,0x10e2,0x10462,0x204a2,0x2004a2,0x210a2,0x240a2,0x840a2,0x2040a2,0x2400a2,0x4922,0x400922,0x84122,0x104122,0x408122,0x480122,0x9222,0x84222,0x104222,0x204222,0x108422,0x208422,0x408422,0x410422,0x420422,0x410822,0x49022,0x409022,0x421022,0x481022,0x490022,0x204c2,0x2004c2,0x210c2,0x410c2,0x240c2,0x840c2,0x2040c2,0x2400c2,0x4942,0x400942,0x48142,0x108142,0x408142,0x480142,0x9242,0x84242,0x104242,0x204242,0x108242,0x208242,0x108442,0x208442,0x408442,0x410442,0x420442,0x410842,0x420842,0x49042,0x409042,0x481042,0x490042,0x409c,0x40ac,0x4cc,0x10cc,0x40cc,0x414c,0x2404c,0x20404c,0x248c,0x2408c,0x8408c,0x20408c,0x80120c,0x81020c,0x40840c,0x41040c,0x408414,0x4e4,0x40e4,0x24a4,0x2004a4,0x820a4,0x240a4,0x840a4,0x2040a4,0x2400a4,0x4924,0x84124,0x408124,0x408424,0x204c4,0x2004c4,0x410c4,0x240c4,0x840c4,0x2040c4,0x4944,0x400944,0x108144,0x408144,0x480144,0x9244,0x408444,0x410444,0x49044,0x4b8,0x10b8,0x408038,0x420038,0x480038,0x4158,0x2498,0x20498,0x200498,0x81098,0x42098,0x24098,0x84098,0x204098,0x240098,0x4918,0x400918,0x84118,0x104118,0x408118,0x480118,0x204218,0x208218,0x408418,0x204818,0x421018,0x248018,0x4e8,0x10e8,0x40e8,0x24a8,0x204a8,0x2004a8,0x210a8,0x810a8,0x820a8,0x240a8,0x840a8,0x2040a8,0x2400a8,0x4928,0x480128,0x408428,0x420428,0x481028,0x2004c8,0x410c8,0x810c8,0x240c8,0x840c8,0x2040c8,0x400948,0x104148,0x480148,0x9248,0x204248,0x108448,0x408448,0x410448,0x204848,0x421048,0x204b0,0x2004b0,0x408130,0x208230,0x108430,0x208430,0x408430,0x410430,0x420430,0x204830,0x420830,0x409030,0x124030,0x204d0,0x2004d0,0x2040d0,0x84150,0x108150,0x408150,0x208250,0x208450,0x410450,0x420450,0x204e0,0x2004e0,0x410e0,0x240e0,0x840e0,0x2040e0,0x208260,0x108460,0x208460,0x408460,0x410460,0x409060]
def α8 : List Nat := [
0x803903c0d60d60000330d50d50000320d40d40000290d30d30000500d20d20000440d10d10000080d00d00000590820850cf0cf00002b07e0810ce0ce00002b04904c0cd0cd00003d07d0830cc0cc00003307d0820cb0cb00002907c0810ca0ca00005107a0850c90c900002707a0810c80c800002704504c0c70c700000d0450480c60c60000110500550c50c50000110440490c40c400001103903e0c30c300000803903c0c20c20000330c10c100000d0c00c00000500bf0bf0000440be0be0000080bd0bd0000590bc0bc0000480bb0bb00003d0ba0ba0000330b90b90000320b80b80000290b70b70000500b60b60000440b50b50000080b40b40000770b20b20000710b10b10000240b00b00000190af0af00006a0ae0ae00001d0ad0ad0000770ac0ac0000710ab0ab0000240aa0aa0000190a90a900006a0a80a800001d0a70a70000770a60a60000710a50a50000240a40a40000190a30a300006a0a20a200001d0a10a100008908a0a00a000008808a09f09f00008808909e09e,
0x6910410400004110310300002a10210200004710110100003b10010000000e0ff0ff00002f0fe0fe00004f0fd0fd0000250fc0fc0000020fb0fb00008b08c08d0fa08d00008a08c08d0f90f900008a08b08d0f80f800008a08b08c0f70f700008908c08d0f60f600008908b08d0f50f500008908b08c0f40f400008808c08d0f30f300008808b08d0f20f200008808b08c0f10f10000590820850f008200003e07e0830ef0ef00002b04904c0ee0ee00003d07d0830ed0ed00003307d0820ec0ec00003c07c0830eb03c00003207c0820ea0ea00002704504c0e90e900000d07a07d0e80e800000d0450480e70e70000110500550e60e60000110440490e50e500001103903e0e40e400000803903c0e30e30000590820850e20e200002b04904c0e10e100003307d0820e00e000003207c0820df0df00005107a0850de0de00002707a0810dd0dd00002704504c0dc0dc00000d07a07d0db0db00000d0450480da0da0000110500550d90d90000110440490d80d800001103903e0d70d7000,
0x3b04604e13a13a00000a04604713913900000a00e00f13813800003a06c07513713700003003a04213613600001206c07013513500000603a03b13413400000600900a13313300002f05d06613213200002602f03713113100000c05d06113013000000500c00e12f12f00000302f03012e12e00000300500612d12d00002504f05812c12c00000704f05312b12b00000200700912a12a00000107807912912900000102502612812800000100200312712700006912612600004d12512500004112412400002d12312300007f12212200003f12112100002312012000001c11f11f00002a11e11e00004711d11d00001411c11c00000e11b11b00003a11a11a00008611911900006911811800005a11711700004d11611600002d11511500002c11411400007011311300006211211200002a11111100001511011000005310f10f00004710e10e00002110d10d00001410c10c00007b10b10b00003b10a10a00000e10910900001210810800000910710700002f106106000003105105000,
0x7b16c16c00003b16b16b00000e16a16a00003a16916900002f16816800002616716700000316616600004d16516500006216416400003416316300000e16216200005b06806916116100004d06606816016000002c03f04115f15f00001b02a02c15e15e00001501b01c15d15d00003b04604e15c15c00000a04604715b15b00001203003415a15a00005d07908615915900002f05d06615815800002602f03715715700000507907b15615600000500c00e15515500000302f03015415400000300500615315300002504f05815215200000704f05315115100003f15015000007014f14f00001c14e14e00004d14d14d00003414c14c00002a14b14b00001514a14a00007b14914900003b14814800000e14714700007914614600005b06806914514500004d06606814414400003604b04d14314300002d03603714214200002303403614114100005406106914014000002a05405813f13f00001b02a02c13e13e00001501b01c13d13d00004705305b13c13c00000f05305413b13b000,
0x861a21a20000841a11a10000411a01a000007f19f19f00003419e19e00001519d19d00003a19c19c00001219b19b00007919a19a00007819919900006808408619619600005b06806919519500004d06606819419400004204d04e19319300003604b04d19219200002d03603719119100003406206619019000005406106918f18f00004705305b18e18e00002104704b18d18d00000f05305418c18c00003b04604e18b18b00000a04604718a18a00000a00e00f18918900003003a04218818800000901201418718700000603a03b18618600000600900a18518500005d07908618418400002f05d06618318300000c05d06118218200000500c00e18118100000300500618018000000200700917f17f00004d17e17e00003f17d17d00002c17c17c00002317b17b00001c17a17a00004717917900000e17817800008617717700006917617600005a17517500004e17417400004d17317300002c17217200006217117100002a17017000001516f16f00004716e16e00001416d16d000,
0x4b0800841d11d100007107f0871d01d000002407f0801cf1cf0000340620661ce1ce00001b02a02c1cd1cd0000150610621cc1cc00001501b01c1cb1cb00004705305b1ca1ca00002104704b1c91c900000f0140151c81c800004607b0841c71c700001907b07f1c61c600000a0460471c51c500000a00e00f1c41c400003003a0421c31c300001206c0701c21c20000120300341c11c10000090120141c01c000000603a03b1bf1bf00000600900a1be1be00005d0790861bd1bd00002602f0371bc1bc00000c02602a1bb1bb00000507907b1ba1ba00000302f0301b91b900006a0780871b81b800002504f0581b704f00001d0780801b61b600001d02502d1b51b500000704f0531b40070000020070091b31b30000010780791b21b20000010250261b11b10000010020031b01b00000871af1af0000861ae1ae0000841ad1ad0000411ac1ac0000801ab1ab00007f1aa1aa0000621a91a90000341a81a800002a1a71a70000151a61a60000141a51a500007b1a41a40000121a31a3000,
0x340620661ff1ff0000230340361fe1fe00002a0540581fd02a00001b02a02c1fc1fc0000150610621fb1fb00001501b01c1fa1fa00004705305b1f91f900000f0530541f81f800000f0140151f71f700004607b0841f61f600001907b07f1f51f500000a0460471f41f400000a00e00f1f31f300003a06c0751f21f200003003a0421f11f100001206c0701f01f00000120300341ef1ef0000090120141ee1ee00000603a03b1ed1ed00000600900a1ec1ec00005d0790861eb1eb00002602f0371ea02600000c02602a1e900c00000507907b1e81e800000302f0301e71e70000030050061e61e600006a0780871e51e500001d0780801e401d0000010780791e30010000871e21e20000841e11e10000411e01e00000801df1df00007f1de1de0000151dd1dd00007b1dc1dc00003a1db1db0000121da1da0000791d91d90000770860871d81d80000680840861d71d700005b0680691d61d600004e05a05b1d51d500004d0660681d41d400004204d04e1d31d30000370410421d21d2000,
0x4e22a22a00004105805a22922900003704104222822800004b08008422704b00003604b04d22603600002d03603722502d00007107f08722407f00002c03f04122303f00002407f08022222200003406206622122100002303403622022000001c07007121f01c00001506106221e01500001501b01c21d21d00004705305b21c04700001402102321b21b00000f05305421a00f00000f01401521921900004607b08421804600001907b07f21701900001903b03f21621600000e01901b21500e00000a00e00f21421400003003a04221321300001206c07021221200001203003421121100000901201421021000000603a03b20f20f00000600900a20e20e00005d07908620d20d00002f05d06620c02f00000507907b20b00500007708608720a20a00006808408620920900004e05a05b20820800004204d04e20720700004105805a20620600003704104220520500004b08008420420400002d03603720320300007107f08720220200002c03f04120120100002407f080200200000,
0x9f07425225200009e04c07307625109e00009e02b07e08125025000009e03d07d08324f24f00009e02206f07224e24e00009e02906e07324d24d00009e03106d07424c24c00009e02806d07324b24b00009e02006d07224a24a00009e01e06b07224924900009e01e03904024824800009e01103903e24724700009e01605c06324624600009e01604304a24524500009e01602e03524424400009e00b03803d24324300009e00401001324224200009e06d24124100009e01724024000009e01623f23f00009e00b23e23e00009e01623d23d00009e00423c23c00009e06d23b23b00009e09f0a007323a23a00009e09f0a007223923900009e09f0a003523823800009e09f0a006b23723700009e09f0a001623623600009e09f0a000423523500009e09f0a023423400009e09f0a023323300009e09f0a023223200009e09f0a023123100009e09f0a023023000009e09f0a022f22f00007708608722e08600006808408622d08400004e05a05b22c04e00004d06606822b06600004204d,
0x27c27c00001727b27b00001627a27a00000b27927900000427827800009f04006406727727700009f05507e08527607e00009f03d07d08327527500009f03306f07427427400009f02206f07227327300009f01a06006327227200009f03106d07427127100009f02806d07327027000009f02006d07226f26f00009f01302802b26e26e00009f01805e06326d26d00009f01805105626c26c00009f04406b07626b26b00009f01e06b07226a26a00009f01e03904026926900009f01705005626826800009f00806b06e26726700009f00801701a26626600009f01605c06326526500009f01604304a26426400009f01602e03526326300009f01004304926226200009f00b04304826126100009f00405c05f26026000009f00402e03125f25f00009f00401001325e25e00009f02225d25d00009f06d25c25c00009f01725b25b00009f01625a25a00009f00b25925900009f00425825800009f07225725700009f01625625600009f00b25525500009f00425425400009f076253253000,
0x2ab2ab00000806b06e2aa2aa00000801701a2a92a900003805c0672a82a800001605c0632a72a700001604304a2a62a600001602e0352a52a500000b02e0332a42a400000405c05f2a32a300000402e0312a22a20000282a12a100000b2a02a000000429f29f00004c07307629e29e00004006406729d29d00003505605929c29c00004806f07629b29b00003306f07429a29a00002206f07229929900003206e07429829800002906e07329729700001a06006329629600003106d07429529500002806d07329429400002805f06529306500002006d07229229200002005205729129100001f05e06429029000001f05105728f28f00001805e06328e28e00001805105628d28d00001804504a28c28c00004406b07628b28b00001e06b07228a28a00001705005628928900001704404a28828800000801701a28728700001605c06328628600006b28528500001e28428400007628328300007428228200007228128100006328028000004a27f27f00003527e27e00006f27d27d000022,
0x2806d0732d52d500002006d0722d42d400002005f0642d32d30000200520572d22d200001f05e0642d12d100001f0510572d02d000001805e0632cf2cf0000180510562ce2ce00001804504a2cd04500000d01f0222cc2cc00004406b0762cb2cb00001e06b0722ca2ca00001e0500572c92c900001e0390402c803900000806b06e2c72c700000801701a2c62c600003805c0672c52c500001605c0632c42c400001604304a2c32c300001602e0352c22c200000b03803d2c12c100000b02e0332c02c000000405c05f2bf2bf00000402e0312be2be00004c0730762bd2bd00004806f0762bc2bc00003306f0742bb2bb00002206f0722ba2ba00002203d0402b92b900002906e0732b82b800003106d0742b72b700002806d0732b62b600002006d0722b52b500002005f0642b42b40000200520572b32b300001805e0632b22b20000180510562b12b100001804504a2b02b000000d01f0222af2af00004406b0762ae2ae00001e06b0722ad2ad0000170500562ac2ac00001704404a,
0x30130100001605c06330030000001604304a2ff2ff00001602e0352fe2fe00000b03803d2fd2fd00000405c05f2fc2fc00000402e0312fb2fb00002006d0722fa2fa00001e06b0722f92f900001704404a2f82f800000801701a2f72f700003805c0672f62f600001605c0632f52f500001604304a2f42f400001602e0352f32f30000100430492f22f200000405c05f2f12f10000040100132f02f00000162ef2ef0000042ee2ee00002006d0722ed2ed0000a002806d0732ec2ec0000a002006d0722eb2eb0000a002707a0812ea2ea0000a000d07a07d2e907d0000a001605c0632e82e80000a001604304a2e72e70000a001602e0352e62e60000a00040100132e52e50000a00632e42e40000a00352e32e30000a00172e22e20000a00162e12e10000a000b2e02e00000a00042df2df0000a00162de2de0000a00162dd2dd00004c0730762dc2dc00004806f0762db2db00002206f0722da2da00002203d0402d92d900003206e0742d82d800002906e0732d72d700003106d0742d62d6,
0x1602e03532e32e00001004304932d32d00000b04304832c32c00000b02e03332b32b00000405c05f32a32a00000402e03132932900000401001332832800001632732700000b32632600000432532500004006406732432400003306f07432332300001a06006332232200002006d07232132100001f05e06432032000001805e06331f31f00004406b07631e31e00001e06b07231d31d00001705005631c31c00001704404a31b31b00000806b06e31a31a00000801701a31931900003805c06731831800001605c06331731700001604304a31631600001602e03531531500001003803e31403e00000b04304831331300000405c05f31231200000402e03131131100000401001331031000001730f30f00007630e30e00007430d30d00007230c30c00000b30b30b00000430a30a00002203d04030930900002806d07330830800002006d07230730700000d01f02230630600004406b07630530500001e06b07230430400001e05005730330300000806b06e30230200000801701a,
0x6b07235901e00001e05005735835800001704404a35701700001605c06335635600000405c05f35535500000402e03135435400003505605935305600002206f07235235200003206e07435135100001a06006335006000003106d07434f34f00002806d07334e34e00002006d07234d34d00002005f06434c34c00002005205734b34b00001f05e06434a34a00001e06b07234934900000405c05f34834800000402e03134734700003306f07434603300001a06006334534500002806d07334434400002006d07234334300002005205734234200001805e06334134100000d01f02234000d00004406b07633f07600001705005633e33e00000806b06e33d33d00001605c06333c33c00001604304a33b33b00001602e03533a33a00000b04304833933900000b03803d33833800000405c05f33733700004806f07633633600003106d07433533500002006d07233433400004406b07633333300000801701a33233200003805c06733106700001605c06333033000001604304a32f32f,
0xe2160ed0190000ea0ec21421400002f2210660e506600001636202e0663620002f135f0f62f100033732a0f93330000a90aa0ab2eb2eb0000a90aa0ab24a1e50003690f60192fc3690000b126f26f0000af0b026f26f0001e501d01d00020a17717700009501d1b801d0001eb2091773331770000da0dc00c0720000ab0ac2462460000d12ae0f31990000932372370000c70cd19b0cd0001b91bc0c70010001b21ba1bd3483551981460001561591462f115900000101d0951991b21b634901d0000050460170170002f53000f636900033033c0f91af0001af1b81d01d83561d80001e21e520220a01602200002206f07236906f00002806d07336806d00002006d07236736700002005f06436605f00002005205736505700001f05e06436401f00001605c06336301600001604304a36236200001602e03536102e00000b03803d36003d00000405c05f35f35f00000402e03135e35e00003106d07435d35d00002806d07335c35c00002005f06435b35b00001f05e06435a35a00001e,
0x27127100014514026126100021904734218f00d3381881691880002b52ad2ba12f2ad0000e30e42100e400003c00f22800f0000a30a40a51e51ec00010a1f30d610a0000de21405f05f0002a72c40f31f40001ef1062b202d0000de33032a1f532a00033c3370190360000b00b12392200002192100e721000003622002d0ee0ee0001f31f41ec0da1f30000460050e920f20e0e320e0001f21ed16933516900011012f2420a10a21e51100002472481412470003002ff1603000000d70d61ee0e00000e00de1ef0de0001ef1e71f10d71ef0000db0dd0de02a0de0000e80ea08200f00f0000ef0462142140001f62042091e105f05f00004e0470e304e0000e40e604e0e60000f30f925c25c00008e08f09317f00033c34134517f3450000991d91e81eb35f1d90001741690da1740000721e61e60000df0e00e21f80e000022803c0050460e40ed0e72110ef0000e803c0ef21903c0002f42f31602f400022a2282130e92280000e40e32190ed0000991d91d90000e80ec0ed2130e8000019,
0x1f70900001ef1ff2030992b42b40000a70a809024924900009800f18303333a07f0330000980e518218303333a21d0330000de2002022b50760000e509833b07621d1823393390000a20a52651590000950980e50d709a1da15700009532f32c1fa1fc0e11fc00009820d00f33b07607f0760000980f90f60f32322ea0000de0951591571542ea15400020d0e50e50000de09500f09820d0051d920d0000e60e50e500018418207d07d0000de18419617719600019518f1763363360000950980980000de09501d1b10ca04f0c50cf0c91c10950001b11b21b100035f35e06606600015309109100035f0160190ce00019a0ca0cb19a0000de19a1b21ba1bd34819a0001bc1bb0cb0cb0000c80ca0ce1c00ca0001b01b10c81b10000de1f61e61f30dc0d620509900009909a09a0000de2042031fe0e120300035e35f1ff2e70000de1eb1ff0d71ff0002e72e62e81602e80000d10d20d01f92080000d70d90d82080d700000f2d42d308604700000f04b0842d31690000a10a42642620af190,
0x21b0000e521921900000f0460460000e52122120000e52112110000de20a20a0000de2092090000de2042040000de2022020000de2002000000de1f61f60000de1f51f50000de1eb1eb0000de1e81e80000de00f1e21e20000de00f1e11e10000de00f1df1df0000de00f1de1de0000e51dd1dd0000de00f1dc1dc0000e51da1da00000f1ae1ae00000f1ad1ad00000f1ab1ab00000f1aa1aa0000e51a91a90000e51a81a80000e51a61a60000e51a51a500000f1a41a40000e51a31a30000de1a21a20000de1a11a10000de19f19f0000de00f1981980000e51971970000e517b17b0000e517a17a0000de16c16c0000e514f14f0000e514e14e0000de14914900000f1221220000e51201200000e511f11f0000e511c11c0000de1191190000de10b10b00020d0e30e300020d0d20d200020d0d10d100020d0d00d000020d0bf0bf00020d0be0be00020d0bd0bd00020d0b30b30000950983620660193620001e610a10a0002f72f815b2f80000de1f50761d900020d0950980720da0d709c,
0x2fc0000982fb2fb0000952f62f60000952f52f50000952f22f20000952f02f00000950982ef2ef0000950982ee2ee00020d2e22e20000982e12e10000982e02e00000982df2df0000952de2de00020d2cb2cb00020d2ca2ca00020d2c92c900020d03903900020d2c72c700020d2c62c60000982c52c50000982c42c40000982c32c30000982c22c20000982c12c10000982c02c00000982bf2bf0000982be2be0000952a82a80000952a72a70000952a62a60000952a52a50000952a42a40000952a32a30000952a22a20000950982a02a000009509829f29f00020d28528500020d28428400009527a27a00009527927900009527827800020d25b25b00009825a25a00009825925900009825825800009525625600009525525500009525425400020d24024000009823f23f00009823e23e00009523d23d00009523c23c00020d23323300009823223200000f08608600000f08408400000f04b04b00000f07f07f00000f2222220000e501c01c0000e50150150000e521d21d0000e521b,
0x4e0000983453450000952f42f400020d0ed0ed0000950982f12f100009509833333300009809500f36936900020d1991990000950980de00f14614600000f0170170000950981af1af00009800f1d81d80000980de00f02202200009809520d09d09d00009809520d09c09c00009809520d09b09b00009509709700009509609600009509801601600009509803d03d00009809535f35f00009509835e35e00020d01e01e00020d35835800009835635600009835535500009835435400009534834800009534734700020d33e33e00020d33d33d00009833c33c00009833b33b00009833a33a00009833833800009833733700009506706700009533033000009532f32f00009532e32e00009532d32d00009532c32c00009532b32b00009532932900009532832800009809532732700009509832632600009509832532500020d30f30f00009530b30b00009530a30a00020d30530500020d30430400020d30330300020d30230200020d3013010000982fe2fe0000982fd2fd0000982fc,
0x2bf14a00014a1472e514a0002cc12d2d326f0a62d300017f08f26a0a423f07f2fc0a62462bf10b10910a23e2c124f14b03f3083080002370ac2fc1481472fd23e03f1111092d52fc0002cc2c926a1372d10a52c126923f17d26a0000a10a22cc1272ca2c907f2d126f0a32fb2402fb00032e33032f19415800023308e2322330002320922320000a10a22cc1272492ca2c909207f2d12332fb26f1e52e123300010b10a03922824f2fb2fc1582fb00014914814724f24f0002330932330001401092d32d10002cc2d02d11402cc0000d10d204e0d20001e81eb19a19a0000e40e31790950000a10a226a0160001f40161f40000720da0d71fa1fa0001e81f30d62f81ed1470da0980002cf0840150e72cf00007f2223043040000980950660660000980950ce0ce00009519a19a00009809509a09a0000950982e72e700020d2082080000980e51880e500020d0e40e400000f05f05f0000980951f41f400009532a32a0000980360360000e521021000000f20e20e00009830030000020d04e,
0xad0ae2391f30002e22e32e41832e300008e2a50a30a40a51ec26f2e02b20000922f41580f60f92e02e00002ac1272b22b12b01452ac0000a326f2e111f2fd13e2df1472e016f17016a26e2e00003692df0ac16a24b2e014b2df00012216c2df14814724f2fd1212fd00016c16b16a33827512116c0002ab2ac2a913c2ac00030809223a2a50a30a40a51ec26f2d42f415807f0f60f92e123a0002a72a52a61442a50000a10a22cc12a1272aa2ca1e223a0000f330809214a2f40a90aa0ab1ec23a2eb1582430f924300023215025a14e1102592432430000af0b00b12eb2eb00016f17016a3372e52350b215d10a2ec24315f24300008f1110a62bf1f410910a14e2c12281502c02471500002370b10b215825a03607f16b16a33825903f1111092d51110000a10a22cc1272c92ca12c2d107f1e522024e10a1af15815e0390b20f923a22823919133a23a0002f42f52f40000f62330f914a14a00008e0a10a22cc2491273080000921580af0b00b12eb2fb3082d30a423f17a14a23e13012f,
0x19f34d1780002bd11e2bc2bb1421312aa13926f3450f92552541782550000a10a22ad2bd20012811e1242491992aa2bb09214413926f3450f932e32f19319419227727700033b34533a1943450000a10a22c90f12920a304512a1272c62c90002ad2bd1df12812c2c92c900014635520a1ff1fb08d3470da1b91bc0010e01ee1ad1d10e42100e70e922821d2291e034e0b71d01d81ca27a1012ce0a30a52cf1460002c42c32c21442ce0002bf2d61441322cb2cf0000a10a21010a304512a1272c71010000452ce2cf1450450002d60fe2c72cb12a1011442901010001281320fe0650fe0000a42c32c21432b80000f30f22912780a328627a0a62002bd2ad14211e2a427a0000a10a22bd12812c1992aa2911392910002b62bd2b81392bd0000ca0cb0cb0001f61f51f30d61ed0990da0dc09a1fb02a0d21dc1dd0e704b08404e24323a2b20a10a22ac0a31ec26f2e00a70a824924a1291281270910982f824e0f614914813d30430330630915115222830124d25011d15a09e1612e30f9158,
0xe53120003113123101903120002bd1282aa2ae1392ae0000ad0ae0920a70a82390ae0003170f80f733c3253260b233618133e3360003153163171943170001cf1d017829229912f1382492aa0921750af0b00b13210f80f73251750003270f711711211911807e31831218b1753132681811750000b217119633607e07e00029d13a13411726d11700032732e32f17e3270000f717427226d31218526d0000b217133625303e26c1741740001571461460001460840150e71460001460190ef04620e09b0e42100e72291ef0e01ee1f01dd1e027734e14600034e08e2b82ce0920a30a51ec26f3450f93000f62de1783562dd34e0003002fe3000000a10a22c60a31ec26f2c935608d3471bc34e1d82dd0a70a824924a1270fe0912d812b2d01df2f90f630530215b34e0000923450f82dd0f53002fe2dd0001cf1d02c934734e1bc2c900004512a1272c62c60000f327708e0922550a50a623d1783562860f22770001cf1d01781780002562eb23d0f63002fe23d0003452560f9256000200,
0x1ba1be1bf0c21bf0001c30da0dc1fa1fb1f73480d620509a09b3621dd08d0e73550843550001ba1ef0e009719c3471c11c30001ba1c11c30c31c10001ba19b19c0c319c0001b119a0d71f30cb1ba1bd0011ba0001bb2042093481a10011d00010001d020835f0660840151ef0e709a1d000004620e0e42102082292080001571e11980e42100e70e922801521d1dd22935435609b1cf1d019f1f014608e0922aa0a50a61f41d00002aa0f30f12ce2b82920a32aa00023d2ad0a42aa0000a10a22ad0f30f12c62920a31460001460d10d221404b08404e35f2e735520a1ff1fb2282111ad0da0e30ed03d0011ee2063470cd1bb0c619b19c1750f20f12ae29f2a00a312f1382aa2a90a62002c406f01c1bb0000a10a22bd2ae12c2d22ae00017508e09231233607f1aa3673172000f80f73253261811893321750003361783270f722f0f40f52ee2ef0a93360000a10a20ae31217507f1aa3673172000f80f73253261811893321750003361cf1d01752920a31750000af0b00b13120f8337,
0xca04f0c90c90000cf0c91c10c90001ba0e42100e70e91ca22801521d1dd2290da1ef0e01ee1f01e00b40071b30c50c91c81b80b93521d320032f08e0922de32f00023d2ce2b80a30a51ec26f3003450f60f92de2de0000f30f223d0a30a40a529223d0001d71d41d60cf1d70001ba08d1ca21404b08404e35835b1d600704f0bd0cd0903580001b61b50ca1b60000e42100e902a2291ca0001ba0190ef04620e09b0e42100e72291ef0e01ee1f00151dd1e002a08d0b50b41c91ca1b30c50c91c81b80b93521d320032f08e0922552550002552ce2b80a30a51ec26f3003450f60f92de2550000f325523d0a52550000a10a20ae2912c60a326f3450f90f832e32f19319419232432f0000f30f22912910001ba0be0bd0bf1ca02a0001ba1fa1c33550da0dc09a09b1f702a0900d60d20e32051dd2280e704e35408d3470b51d42050001ba0bf3541d61ce0c43540001ba1bf0970da0dc1fa1fb1f70d62051c509a09b36209c08d1dd0c01fa0001ba0b50b41c51c50001ba0bd0c01c40c0,
0x2532521942520002b62b71312b700028b12529c29811d11c13b28c2bc12d1180e32650af0b126025f27119411c00026426326519426500026f1e52360e30001ba0a128a1281272bd28f2901182e70001ba1571971ca0bf04e1970002550d10d220804b08404e35f2e720a1ff1fb2280da0e30ed03d1ee2060b31ff0001ba0cd0b50b31ad0b30001ba1a219c35b1ad0c40cd0c61a81a504f1cd32f08e0923002a40a50a62bf2c42c507f13a13736728e2000f12a60cd0002a40cf13f0a42a400023d13f28b12d28d28e11813f0001ba28928728b13c28b0001ba2a02bd12f13f28913f0001ba29f2bf29513211828923d0000f12a02bd1022a40001ba0f22a40a50a628e29613511d13328812e3000af26025e25f1903000001592642631943000000cf0a412529529c29813813328e2a41182a40001ba12528b28c12e1250001ba29228a0a312d28f29028c1450cf0000a10a232f0f20f12ae32f0001ba29228a0a312728f29028c14532f0001ba1573580b51d725532f04b0841ad35b255,
0x1ba2792780a312f1382872870001ba34d2022de0a10a20ae27c2c60a326f3451af0f90f80b230a30b32318931a1890001ba1b60c91b83492021f009b09d1f90b600704f0c21d50c40c71a61bf1c12de0a10a20ae27c2c60a326f3451af0f80b232331d31e31a18d3490001831823233230001ba0f30f229228a27c12f27c00008e0922de2de00020806635f1ef08401509a0e709a0002051b60c91b80e02050001ba1ff1c71c61bf0c40b50c60c719d1c81cc04f0da0c21ef0e01ee1f01a01d21970d10d220806635e0d004b08404e22821121935a11d2e70f12ae2a029f0ff0e00002e70a20a50a62bf28e2961332e70002e72b711828b2e700011812f12d2c128c13a11800029f2bf13211829c1180000a30a429f2bf2d21182b70000f211d11d0001ba2b70a20a50a608e28e29609213513311d28812e2650af26025e25f19011d0001ba2e708e09211c0a30a428a26f2b716218728f2901182b700010812e29811d25232231f18518725e1870000b22522520000f80f7325326162162,
0xc91ba3580e42100e70e91ca22801521d1dd22908d0d70c51f31a61c73520b92001d32de0ba0a10a21e00ae2bd2c60a326f3451580f92bd0001b81e80f30f227d2bd11e2bd0001ba0c904e3580d70c50bf1ad1f33580001b80961f31b31c13511f30001ba1b80c70c61c80c23511d21f30000961ba1b800704f0c23511d51c10c70d70001e81b61ba0c909608d3580bf1bf1c704f0c73580001eb1e80660ef0460d42100d40000c90961b81b80000960c90c90000961b61b60003481ba0960960003481eb1eb0003481e81e80000d73483480001f334834800020520420909a1571e10e42100e70e91ca22801521d1dd22908d3493483480003480ca1a71ac0cc3480001ba3480c42dd1a61c20c63480001c71d73483480001ba0c41a60c61bf1c11c01c33480c20b409b1ac1f90b61891ab1cf2dd0f30f22ad2872020a10a212c0a327b12712f2af2dd0002b329412c12c0002dd0a10a22c60a30472d214512c10429e2dd00008e2b82ce0a30a51ec26f2dd2dd0000f30f22870a10a22ad2ad,
0x1530001b81ba1b60e312023c0af0b00b123531d09315315515609432007d1530001eb1e823610c0a90ab2a323c24213214c24c23c0001b81b61ba0a30a426f28a10c2b41302b92af11a11a0003481b810616d29810c10c0001e81b805726228b18512d28e28d1260570001b61ba1b81850af0b00b123531d09315315515609432007d1850001b82360a90aa0ab3072350f52300b232231f1851850001b61ba3481b80a30a426f28a26210616d29810c2620001e82b42b31262620003481b81eb10629810e25233032216e16d26216d0000c90961ba1eb1e81b61b80e70e901521d1a622935f0ce0c61a42021b31c119b0c201f1ac1f01ee0f21230a20a50a608e2460922360a90aa2fa2ed0f41230001b61b812311b29929a29b1431230001ee0a20a52ce1ee0001b61b81e81ee0a12c60a32922b50f11ee0001b61b81e82b82ce0a32922b50f11ee0001e81b61b80af0b00b13343210f71f00001b61b829229412312300004b08405f05f0003480721ef1ee1f00d41da2bd2bd0001eb1b81b6,
0x35f0ce1a420234d2a10000c93480961ba1e81eb1a10c40be12321220f1a306635f0c70c61ef20702619e0151a904f19d1c81cd0c21ac06d0d32021f929f2650f20f12a02a12dc0a30a20a62a71230000960fc1022a02a00000cf0a50a629628e1332652650002650a22650001eb1ba08e0922a711310e28802d2650af25e26025f1902650001b61b80cf0a428b02d29529c29813313c28c0cf00013202d02d0001eb34802d12e02d0000961621530f129f0fc2dc0a229f0002d52d72dc1392dc0001e82a029f0ff29f0001eb1ba1530a20a50a62a729628e10e1332882be1530001b81ba1b61530a128a1281272d728f12b1530001b815328b2be12f2c02db2a01161530001e834829f2be1062be0001e81b81b61ba3480a30a429f2be28a1061530000f21621620001ba1b61b83481e81eb1530a20a50a608e2a729628e09210e1331622881062650af0b00b126025f31d1831620001b81b61ba1530a128a12728f29012b1322981530001e81b808e09216205711a28b15312d28e28d28c145,
0x1a60c30c51d511b00008e2362ed0002360922360001e81b61b80a90aa0ab2fa2ed0f40f40001b61b81e82920a10a408e0922360a90aa0ab23b2fa0f423b0000961ba0c41a60c61b31c10c229b1ac29b0001e81b61b80a20a50a608e2460922360a90aa2fa2ed0f42460001b61b814211b29929a29b14329b0001b61b82922942951421420002bd20405f0e42102283452bd0001ba1231a934b0c43453450001ba3450be3450001e80c90961eb1b61b81ba1da01920e1a420f22934c34d0e71ae1cc1ce2021dd0c62de1b30a10a20ae27c2c60a326f1af3450b20f832331d31e31a18d3450000c91e81b61eb1c71d734c34b0001ba0c41da1da00034b1da1a334a0c61cc1da0001ba1b61b80961e83480e70e901521d1dd1a62293520c62021e21b31bf1c10c22de0b91ac0a10a20260b727c1f92c634b0a32922d60fd2b31161062cb34b0000c91ba1a108d0be1a90001ba0c91e81eb1232a120f06635f1ef34a1d71ae0be1230001eb1b61e834a34c1bf34a0001eb0c91b81e81b60e71ca015,
0x2033623620001ba0c911b20405f1a10e42100c40be2281ee1a10001eb1e80c90d301920e20f1a42290e70150ce2021f01ee2460f229b1ee0001eb3480c90961ba1e806635f2070260860151ae0e71a30c70c604f1cd1c80c21ac1d206d0d32021f91900d30001ba1eb2f50a20a50a608e2a70920f129628e10e13513328802d1730af25f25e2601901900000961eb2f50f20f12dc0fc1021032c02db2a81442f500012b2f52f50001b82f50a328b02d12d29c29828c13c2f50001ba1b61b80a128a12729028f29812b12b0001b81eb08e09233d28b02d29c29813c1732eb24424516014d2f52f50001eb2632641931731940671730001b81b61ba1eb1e80a41ec28a26f2902b30f80f73303250b203333918a33d33d00016e2b32b30001b613212e2902900001b81e829825213c10e2b32b30001eb1ba34833032216e2e831b16816e0002bd3481eb1e80c91b81b61ba0720e11ef00c0663620190ef04620e2002020d50e421022901520f02a1a41f01ee0f224629b23b0a311b0f42ed0a1299,
0x1b81b61ba1e81eb35f0ae0a41ec28a29026f2f42a21582ea2900001eb0ae2bf0f22d50a30ff1002da0a136210d08e2c11152281ac2c02d71432321f42701320af0b00b117f26b34326717917900035f2bd1e80ae2320af0b00b13430f917a3282320002d40a10a436208e1152d517c2d500035f1eb17c2702eb2f423f0f617c0001eb0ae35f15825a0f92700000ae2320af0b125827017c17c0001eb35f0ae2bd1e81582360f92ea0a92322f014e2320001eb1b834812b2bf0a32a528b10528e28d28c1452bf00035f1b80920a436228b0f310d2bf2981322bf0001b81b61ba35f1e828a2d42900f32a209200009208e0a10a20ae0ae00035f1eb1b61b81ba1641581af0f70b232331d31a31e18d1a10001eb35f1b61b82bd1e80af0b00b13333210f71643281640001eb0a10a42a53620001ba1a136234b0c435f35f0001e81eb1ba2a10be21408435f35f0001eb1e80c90d505f0e42a120f06635f1ef1ae34a2a10002bd3481eb1e80720e11ef00c0660bb0ef1a60d50d50001eb1e8200204,
0xa30a42d50f212b09201c0001eb2970a20a50a62321f401c2970001c11d20c714400009635f1b81e81440c71a31bf0e734f04e1e22970f22d50a32320a10fb2cc2970001b61ba1b81420a32320a128a12829e2971392970001e81b835f09604f0562bf1a31bf0e734f04e1e21440f22d50a32320a10fb2cc1440001b835f1eb2920a328b12f2320a12da0f327f27e2801441440001eb35f2a52320f32320001b61b835f2922d53620f32920001e81b82bf07f2120220e734f04e2902bf0002bf0f22d50a32320a12ca2da12f2bf0001eb08e2a52322320002322702320001e81eb35f0ae17907f2122900f23082340a30ff1002700a12cc2d912d2282f40af0b00b13332730161822900001eb35f0ae1581af0f90b203325b2f40001eb0ae35f1ec2700a11e526f2f41580f60f92342340001eb35f2702eb2f423f0f62700001eb35f0ae0a41ec26f2f41580f60f92e11ec0001eb1b812b08e2900a328b1f42a512d13228d29810f2900000ae1eb1b82900e328b1f42a510d132298290000,
0x12b0fc0f22dc01c00001c08607f2120220e704e1f41f40001eb2730a20a50a61f41f40001e81eb35f0ae2b52a50a112b0f23082cc23412d1340ff0392282f40af0b00b13332730161822730001eb35f08e2a52700f32a500034f1e835f0a30a41ec2b53080f32b500001c0922320a112b0f22ca2d42da12f01c0000a30a42d40f212b09209200035f2bd3482002042031df0720e100c34f34f0000ae1b81e81b61ba0962d501e08607f2120221ca21404e0bf00704f0c21d51440c40c71bf35b34f1cc1a134f00035f08d2d52d500035f1ba0c91cb1c71d71ad0e42d51d30c21c80ba1e01db0e92d50001e81b835f1ba0b934f1e21c80c21d50c51a60e720f01c2d52d50000961ba0071c80c51c80001ba0c21d50c51a60e72d51a32d50000a20a523201c00001c2320a112b0f22d52ca2da12f2d50001eb1ba0c40bb1cc1cb1a61c80600c214429e1cb00029e0460e40e720f29e0000962970860840e42100e71a30c704f1ac29e29e00029e0a20a523229e00009601c23212b0fc0f22dc29e,
0x920920000920a20a508e2360920000922822ed0a112b2d42da0ff0920001e834f35f0af0b00b13343430f93430001e834f35f0a90aa0ab3072fa0f630700035f34f1b81b60f30f22832822811432820000ae1e835f1322412360af25c2582540f92410001e834f35f0a90aa0ab2412fa0f62410001e834f35f0af0b00b133425c25c00035f1eb1e81b80f30f22a32a228b1321320000bb0c30bb0001b60ae35f1eb1ba34f0c90221c11a135a0ee04b2220be1c734b1d30c33291580f70f933b33a1921931943240c30001b61b82bd1e80ae0af0b00b13210f73283291633290001ba1b81b601e08621235a35a0001ba1d71ce0c41a10001b80c91ba0220ee04b0e40be1ca1c721220f35d0220000961ba1b81e834f1b60ae01e08607f2120221ca21404e0bf00704f0c21d50c40c71bf34d35b1cc1a102200035f34f1e81b61eb1ba0c909608d34b0c40bb1a61cc1c834c0c21bf1a41440c704f1f404b22221b0e40e71ac2121ec0bb0001ec0a20a52a51ec00001c08e2a50a31ec1ec000096,
0x2121390a20a50a60b125a0f30f22a828e1372a80001e834f35f0af0b00b13340f91723440b10000ae35f25a1590f90f80b230e25a00028201c2b82dc08e1142c32c22411391312c71390000a31141d911400035f1eb0920862120e704e2d20a20a50a62c40f30f22a828e1370920002823082d22592d20001ba0ae35f34f1e81eb0162c41800af0b00b13333340f925834219518f2592610ff1302892590000ae18025a1800001eb0ae1e834f35f0a112b2cc1272380af0b00b126f3333340160ff1820f925d0160000ae1eb1e834818025b33c0930b203318318418222832b0391671661341361541e52382380001e81eb35f0ae0f90f831c30e0b233331f1801800003481e81eb35f0ae0a30a41d926f2cc1692d210710514014533e2740f90f831c30e0b233331f1802d20001b634f1b830c30d30e19230e0001ba31b31931c18e31c0000ae33c0b226b1831820332742281362d927400001626726b18d26b0000ae1ba17f33e0f831b31931c18e33e0000ae25933c33e18f33e000307343,
0x1d21930f91632ed0a30a41141d92dc0f31d900035f1e834f1eb2bd0ae0a10fc0f30762ba0a312f13824932b32a06718618b31f2e832d1631630000ae1b633b33a19416519219332419300034f2bd0ae0b232b25726617b18d32d32b0000ae33b33c33a19433c0000961b81ba2dc0fc1282850fc0001ba1b81b601e08621235b1ca21435b0001b80961ba1b60ae34f0c40be01704b08404e01e0bf21200704f0c20bd0c71442191bf35b1640f41cc2460c12280fd2ed0a30a41421d90f101700034f1b81b61ba0961e835f1eb0ae0a12840f30762ba0a312f13824928a0fd30f0f932c32b33306718118b1fc0fd0000ae18318232b32b0000ae26626809518c32c32c0000ae35f1ba1b833c2e10b20f62f62310f730f32330f0001e81eb2bd0ac14f2f12f62f215c2f60000961b61ba2cc0fb1272842840001e834f1b81b61ba34b34d3520c40be1bf1cc04b35a35a0001e834f1b81b60c91ba09635f1eb08d34b34d3520c41bf1c61a41c41a61cc1f30c70c204f1440920ee04b21b0e40e71ac,
0x5f0e70e70000c61bf1bf0000c60961b30960000c60be0c41a31a30001cc34b0c60c60001ef0c41cc1cc0001ef0c41ce1ce0001ef0c90be1ae1ae0001ef1a934f34a1ef00034c34802634c00034c1ef1ef0001c820234c34c0001ba34b1b80ae0be35f05f2281eb2101b60e10e41a90960c40c91e834f06034c1ae1ce1cc0c61a31b30e70e90c20b821d2291ac1f92de0a10a22992c60a326f1af33c0b20f90f832e32319431e34c00035f0be1e834f1b81b61ba0f30f212c29928a12f2990001b81e81b634f0c40e10961a91ba34b34d1f31bf1f90c70c604f1c80bc0c21441c80000c90960c41ba1eb34b0e11a91bf1c60c70c604f1c81cc0c20601441f90bc06000034b1ba05f0be0be00034b1ba0c40c40001a934f34b34b0000e422822800005f35f0e11a91a900005f21021000005f0e40e40000e105f05f0002bd34835f0720e11ef00c0bb2021de2011d90e100035f1b81ba09634f0c92a835a19f0171c71d71f00f424635b0ee04b21b0e41ca0bd02a21220f0071b322935d0c535c,
0x9631d1cc18d1cc0001cc33c0b21ba34b1b831e1cc0001cc1ba33c0b21b61b831d31d0001cc33c0b21ba0961b831a09600033c0ae0b21ce1cc1b83231cc00033c0be0f833c0000ae0b20b20000a105f2281ae21d33c33c0000a11ae21d0ae34f1eb35f1af0ae0000a30a10a226f0a10001a30a30a30001bf21d2292de05f2101a32c61a30000a20a12de34c0c21cc1bf2991bf00034c0e11f934c0002de0a20a20002de0a10a10000c21a934c0960b734c00021d1a31b81b634f1ae1bf21022805f0be35f2de2de00034f20234f0000c20e40be0e91ac0c20000e90e42292290000e721d21d0001bf1a934f1b61e81b834d34f0000961ba0c20c20001a305f0e90e90001a3]

theorem ψ9 : ∀ v, v < 24 → (Tm 0xc189).testBit v = true → v < 4 ∨ (7 ≤ v ∧ (0xc189 : Nat).testBit (v - 7) = true) := by decide
theorem Γ0 : ∀ v, v < 24 → (Rm 0xc189).testBit v = true → 4 ≤ v ∧ ¬ (7 ≤ v ∧ (0xc189 : Nat).testBit (v - 7) = true) := by decide
def υ3 : δ3 0xc189 Ξ ο ρ Φ = true := by decide +kernel
def υ4 : α9 12 12 4095 255 1464 65 (γ6 β4 Ξ ο ρ Φ) (γ7 Ξ ο ρ Φ) α8 = true := by
  decide +kernel


/-- The labelled Paley-17 gluing with three neighbours of the pivot inside `L` (part g3). -/
theorem Γ1 : ∀ G : SimpleGraph (Fin 24), G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
    (∀ v : Fin 24, G.Adj 0 v ↔ 1 ≤ v.val ∧ v.val ≤ 6) →
    (∀ i j : Fin 17, i < j →
      (G.Adj (Fin.natAdd 7 i) (Fin.natAdd 7 j) ↔
        (0xd18bd18ba3168c74634668da3d1d1a6b77 : Nat).testBit (j.val*(j.val-1)/2+i.val) = true)) →
    ∀ M : Finset (Fin 24), (∀ v ∈ M, 7 ≤ v.val) → M.card = 6 →
    (∀ S : Finset (Fin 24), (∀ v ∈ S, v.val < 4 ∨ v ∈ M) → ¬ G.IsNClique 3 S) →
    (∀ S : Finset (Fin 24), (∀ v ∈ S, 4 ≤ v.val ∧ v ∉ M) → ¬ Gᶜ.IsNClique 4 S) →
    ¬ (∀ x ∈ M, ∃ y ∈ M, ∃ z ∈ M, y ≠ z ∧ G.Adj x y ∧ G.Adj x z) → (∃ a ∈ M, ∃ b ∈ M, ∃ c ∈ M, ∃ d ∈ M, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    False := by
  intro G hK hI h0 hblk M hM hc tri ind hsplit hsplit2
  have H : Hyp G M := ⟨hK, hI, h0, Θ4 G hblk, hM, hc, tri, ind⟩
  obtain ⟨j, hj, G1, M1, H1, hrep1⟩ := ρ9 H hsplit hsplit2
  obtain ⟨G2, M2, H2, hm2, s1, s2, s3, s4⟩ := τ2 H1
  have hrep : ∀ v : Fin 24, v ∈ M2 ↔ 7 ≤ v.val ∧ (ξ4.getD j 0).testBit (v.val - 7) = true :=
    fun v => (hm2 v).trans (hrep1 v)
  interval_cases j
  · exact θ1 0x91a1 ψ3 ψ4 H2 hrep ⟨s1, s2, s3, s4⟩ _ _ _ _ τ7 τ8
  · exact θ1 0xc289 ψ5 ψ6 H2 hrep ⟨s1, s2, s3, s4⟩ _ _ _ _ τ9 υ0
  · exact θ1 0x9452 ψ7 ψ8 H2 hrep ⟨s1, s2, s3, s4⟩ _ _ _ _ υ1 υ2
  · exact θ1 0x52d Θ2 Θ3 H2 hrep ⟨s1, s2, s3, s4⟩ _ _ _ _ ψ1 ψ2
  · exact θ1 0xc189 ψ9 Γ0 H2 hrep ⟨s1, s2, s3, s4⟩ _ _ _ _ υ3 υ4

end P17Glue

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H3 := P17Glue.Γ1
