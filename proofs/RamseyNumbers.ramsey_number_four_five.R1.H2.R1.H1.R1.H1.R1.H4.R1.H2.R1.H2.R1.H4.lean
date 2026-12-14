import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
-- K = 3 Paley gluing: generator adapted from r45-b4 genK3.py (Pampasgras fleet; degree family removed and four-group split by r45-a3); certificates: r45-b4 degree-free encodings; checker and HG plumbing by r45-a1 / r45-a4 (credit lines below).
import Mathlib

-- Resolution checker: Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H3.R1.H4.R1.H2.R1.H1.R1.H1.lean (via LTS Wiki)
-- Clause families, unit clauses and the checker wrapper: adapted by r45-a1 (Pampasgras fleet); the gluing part by r45-a4.
namespace OMA.R45
def η1 (v : Nat) : Nat := Nat.shiftLeft 1 v
def sat (a : Nat → Bool) (p n : Nat) : Prop :=
  ∃ v, (p.testBit v = true ∧ a v = true) ∨ (n.testBit v = true ∧ a v = false)
def γ (a : Nat → Bool) (c : Nat × Nat) : Prop :=
  (c.1 &&& c.2 = 0) ∧ sat a c.1 c.2
private lemma η6 (v w : Nat) : (η1 v).testBit w = decide (v = w) := by
  change (1 <<< v).testBit w = decide (v = w)
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
private lemma υ3 (x y w : Nat) :
    (Nat.lor x y).testBit w = (x.testBit w || y.testBit w) :=
  Nat.testBit_or x y w
private lemma η2 (x y : Nat) : x &&& y = y &&& x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_and, Bool.and_comm]
private lemma η8 (x y : Nat) : x ||| y = y ||| x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_or, Bool.or_comm]
private lemma β3 {x y : Nat} (h : x &&& y = 0) {v : Nat}
    (hx : x.testBit v = true) : y.testBit v = false := by
  have h0 : (x &&& y).testBit v = false := by rw [h]; simp
  rw [Nat.testBit_and, hx, Bool.true_and] at h0
  exact h0
private lemma α5 :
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
def κ4 : Nat × Nat → Nat × Nat → Option (Nat × Nat)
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
private lemma θ7 {a : Nat → Bool} {c1 c2 : Nat × Nat}
    (h1 : γ a c1) (h2 : γ a c2)
    (hd2 : c1.2 &&& c2.1 = 0) (hd1ne : c1.1 &&& c2.2 ≠ 0)
    (hpow : (c1.1 &&& c2.2) &&& ((c1.1 &&& c2.2) - 1) = 0) :
    γ a ((c1.1 ||| c2.1) ^^^ (c1.1 &&& c2.2), (c1.2 ||| c2.2) ^^^ (c1.1 &&& c2.2)) := by
  set d1 := c1.1 &&& c2.2 with hd1def
  obtain ⟨v, hv⟩ := α5 d1 hd1ne hpow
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
  have hn1v : c1.2.testBit v = false := β3 h1.1 hp1v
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
theorem ρ7 {a : Nat → Bool} {c1 c2 c3 : Nat × Nat}
    (h1 : γ a c1) (h2 : γ a c2) (hres : κ4 c1 c2 = some c3) :
    γ a c3 := by
  rcases c1 with ⟨p1, n1⟩
  rcases c2 with ⟨p2, n2⟩
  unfold κ4 at hres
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
        exact θ7 h1 h2 (Nat.eq_of_beq_eq_true he1)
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
        have hcomm : p2 &&& n1 = n1 &&& p2 := η2 _ _
        have hsym := θ7 h2 h1
          (by rw [η2]; exact Nat.eq_of_beq_eq_true he2)
          (by rw [hcomm]; exact Nat.ne_of_beq_eq_false he1)
          (by rw [hcomm]; exact Nat.eq_of_beq_eq_true he3)
        rw [η8 p2 p1, η8 n2 n1, hcomm] at hsym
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
def ρ {α : Type} : Nat → List α → List α → List α
  | _, [], acc => acc.reverse
  | m, c :: cs, acc =>
    match Nat.beq (Nat.land m 1) 0 with
    | true => ρ (Nat.shiftRight m 1) cs acc
    | false => ρ (Nat.shiftRight m 1) cs (c :: acc)
def θ2 {α : Type} (m : Nat) (cs : List α) : List α :=
  ρ m cs []
private lemma α2 {α : Type} :
    ∀ (cs acc : List α) (m : Nat) (x : α),
      x ∈ ρ m cs acc → x ∈ cs ∨ x ∈ acc
  | [], acc, _, x, hx => by
    simp [ρ] at hx
    exact Or.inr hx
  | c :: cs, acc, m, x, hx => by
    unfold ρ at hx
    cases h : Nat.beq (Nat.land m 1) 0
    · rw [h] at hx
      rcases α2 cs (c :: acc) _ x hx with h1 | h2
      · exact Or.inl (List.mem_cons_of_mem c h1)
      · rcases List.mem_cons.mp h2 with rfl | h3
        · exact Or.inl List.mem_cons_self
        · exact Or.inr h3
    · rw [h] at hx
      rcases α2 cs acc _ x hx with h1 | h2
      · exact Or.inl (List.mem_cons_of_mem c h1)
      · exact Or.inr h2
private lemma ο7 {α : Type} {m : Nat} {cs : List α} {x : α}
    (hx : x ∈ θ2 m cs) : x ∈ cs := by
  rcases α2 cs [] m x hx with h | h
  · exact h
  · cases h
def η7 {α : Type} : BTree α → Nat → List α → BTree α
  | t, _, [] => t
  | t, idx, c :: cs => η7 (t.set idx c) (idx + 1) cs
private lemma η3 {α : Type} {P : α → Prop} :
    ∀ (cs : List α) (t : BTree α) (idx : Nat),
      t.All P → (∀ c ∈ cs, P c) → (η7 t idx cs).All P
  | [], _t, _, ht, _ => ht
  | c :: cs, t, idx, ht, hcs =>
    η3 cs (t.set idx c) (idx + 1)
      (t.set_all ht idx c (hcs c List.mem_cons_self))
      (fun x hx => hcs x (List.mem_cons_of_mem c hx))
def ε0 (depth : Nat) (cs : List (Nat × Nat)) : Option (BTree (Nat × Nat)) :=
  match cs with
  | [] => none
  | c0 :: _ => some (η7 (BTree.mkD c0 depth) 0 cs)
private lemma τ1 {P : (Nat × Nat) → Prop} {depth : Nat} {cs : List (Nat × Nat)}
    {t : BTree (Nat × Nat)} (hcs : ∀ c ∈ cs, P c) (hload : ε0 depth cs = some t) :
    t.All P := by
  cases cs with
  | nil => simp [ε0] at hload
  | cons c0 rest =>
    simp only [ε0, Option.some.injEq] at hload
    subst hload
    exact η3 (c0 :: rest) (BTree.mkD c0 depth) 0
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
def β4 (bits mask perChunkM1 : Nat) (t : BTree (Nat × Nat)) (st : BitStream)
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
        match κ4 acc (t.get sl) with
        | none => none
        | some acc' => β4 bits mask perChunkM1 t st1 acc' f
private lemma η9 {a : Nat → Bool} {bits mask perChunkM1 : Nat}
    {t : BTree (Nat × Nat)} (ht : t.All (γ a)) :
    ∀ fuel st acc res st', γ a acc →
      β4 bits mask perChunkM1 t st acc fuel = some (res, st') → γ a res
  | 0, _, _, _, _, _, h => by simp [β4] at h
  | f + 1, st, acc, res, st', hacc, h => by
    unfold β4 at h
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
        cases hres : κ4 acc (t.get sl) with
        | none => rw [hres] at h; cases h
        | some acc' =>
          rw [hres] at h
          have hacc' : γ a acc' := ρ7 hacc (t.get_all ht sl) hres
          exact η9 ht f st1 acc' res st' hacc' h
def ε1 (bits mask perChunkM1 : Nat) (t : BTree (Nat × Nat)) (st : BitStream)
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
            match β4 bits mask perChunkM1 t st2 (t.get h0) chainFuel with
            | none => false
            | some ((p, n), st3) =>
              match Nat.beq p 0, Nat.beq n 0 with
              | true, true => true
              | _, _ => ε1 bits mask perChunkM1 (t.set dst (p, n)) st3 s chainFuel
theorem Φ {a : Nat → Bool} {bits mask perChunkM1 : Nat} :
    ∀ steps t st cf, t.All (γ a) →
      ε1 bits mask perChunkM1 t st steps cf = true → False
  | 0, _, _, _, _, h => by simp [ε1] at h
  | s + 1, t, st, cf, ht, h => by
    unfold ε1 at h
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
            cases h3 : β4 bits mask perChunkM1 t st2 (t.get h0) cf with
            | none => rw [h3] at h; cases h
            | some p3 =>
              rcases p3 with ⟨⟨p, n⟩, st3⟩
              rw [h3] at h
              dsimp only at h
              have hcl : γ a (p, n) := η9 ht cf st2 (t.get h0) (p, n) st3 (t.get_all ht h0) h3
              cases hb1 : Nat.beq p 0 <;> cases hb2 : Nat.beq n 0
              · rw [hb1, hb2] at h; exact Φ s _ st3 cf (t.set_all ht dst (p, n) hcl) h
              · rw [hb1, hb2] at h; exact Φ s _ st3 cf (t.set_all ht dst (p, n) hcl) h
              · rw [hb1, hb2] at h; exact Φ s _ st3 cf (t.set_all ht dst (p, n) hcl) h
              · have hc1 : p = 0 := Nat.eq_of_beq_eq_true hb1
                have hc2 : n = 0 := Nat.eq_of_beq_eq_true hb2
                obtain ⟨v, hv⟩ := hcl.2
                rw [hc1, hc2] at hv
                simp at hv

def η (depth tokBits tokMask perChunkM1 steps chainFuel fMask : Nat)
    (F : List (Nat × Nat)) (chunks : List Nat) : Bool :=
  match ε0 depth (θ2 fMask F) with
  | none => false
  | some t => ε1 tokBits tokMask perChunkM1 t (.mk 0 0 chunks) steps chainFuel

end OMA.R45

namespace OMA.R45

theorem ο8 {depth tokBits tokMask perChunkM1 steps chainFuel fMask : Nat}
    {F : List (Nat × Nat)} {chunks : List Nat}
    (h : η depth tokBits tokMask perChunkM1 steps chainFuel fMask F chunks = true)
    (a : Nat → Bool) (hF : ∀ cl ∈ F, γ a cl) : False := by
  unfold η at h
  cases hload : ε0 depth (θ2 fMask F) with
  | none => rw [hload] at h; cases h
  | some t =>
    rw [hload] at h
    exact Φ steps t _ chainFuel
      (τ1 (fun cl hcl => hF cl (ο7 hcl)) hload) h

private lemma θ8 {n : Nat} {L : List Nat}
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
def ξ5 (j : Nat) : Nat := j*(j-1)/2
theorem ν2 (j : Nat) : ξ5 (j+1) = ξ5 j + j := by
  cases j with
  | zero => decide
  | succ j =>
    change (j+1+1)*(j+1)/2 = (j+1)*j/2+(j+1)
    have h : (j+1+1)*(j+1) = (j+1)*j+2*(j+1) := by ring
    rw [h]
    omega
theorem υ4 : Monotone ξ5 := by
  apply monotone_nat_of_le_succ
  intro j
  rw [ν2]
  omega
end P17Glue

namespace P17Glue

open Finset SimpleGraph OMA.R45

/-- Variable of the edge `{i, j}` with `i < j` (graph6 column order). -/
def ε (i j : Nat) : Nat := j * (j - 1) / 2 + i

def α3 (x : Nat) : List Nat → Nat
  | [] => 0
  | y :: ys => Nat.lor (η1 (ε x y)) (α3 x ys)

/-- Bits of all pairs of an increasing list. -/
def Ξ : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.lor (α3 x xs) (Ξ xs)

theorem θ6 (x : Nat) (ys : List Nat) (w : Nat) :
    (α3 x ys).testBit w = true ↔ ∃ y ∈ ys, ε x y = w := by
  induction ys with
  | nil => simp [α3]
  | cons y ys ih => simp [α3, Nat.testBit_or, η6, ih]


theorem η4 : ∀ (L : List Nat), L.Pairwise (· < ·) →
    ∀ x ∈ L, ∀ y ∈ L, x < y → (Ξ L).testBit (ε x y) = true
  | [], _, x, hx, _, _, _ => absurd hx List.not_mem_nil
  | z :: zs, hpw, x, hx, y, hy, hxy => by
    rw [List.pairwise_cons] at hpw
    unfold Ξ
    rw [υ3]
    rcases List.mem_cons.mp hx with rfl | hx'
    · rcases List.mem_cons.mp hy with rfl | hy'
      · omega
      · simp [(θ6 x zs _).mpr ⟨y, hy', rfl⟩]
    · have hzx := hpw.1 x hx'
      rcases List.mem_cons.mp hy with rfl | hy'
      · omega
      · simp [η4 zs hpw.2 x hx' y hy' hxy]

theorem ν3 {i j j' : Nat} (hij : i < j) (hjj : j < j') (i' : Nat) : ε i j < ε i' j' := by
  unfold ε
  have h1 : j * (j - 1) / 2 + j ≤ j' * (j' - 1) / 2 := by
    have hm := P17Glue.υ4 (show j + 1 ≤ j' by omega)
    have hs := P17Glue.ν2 j
    unfold P17Glue.ξ5 at hm hs
    simp only [Nat.add_sub_cancel] at hm hs
    omega
  omega

theorem Ξ1 {i j i' j' : Nat} (hij : i < j) (hij' : i' < j') (h : ε i j = ε i' j') : i = i' ∧ j = j' := by
  rcases lt_trichotomy j j' with hj | rfl | hj
  · exact absurd h (ne_of_lt (ν3 hij hj i'))
  · unfold ε at h; exact ⟨by omega, rfl⟩
  · exact absurd h.symm (ne_of_lt (ν3 hij' hj i))

/-- The edge assignment of a graph on `Fin 24`. -/
noncomputable def α1 (G : SimpleGraph (Fin 24)) (k : Nat) : Bool := by
  classical
  exact decide (∃ i j : Fin 24, i < j ∧ ε i.val j.val = k ∧ G.Adj i j)

theorem ξ6 (G : SimpleGraph (Fin 24)) {i j : Fin 24} (hij : i < j) :
    α1 G (ε i.val j.val) = true ↔ G.Adj i j := by
  unfold α1
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨i', j', hlt, he, hadj⟩
    obtain ⟨e1, e2⟩ := Ξ1 (Fin.lt_def.mp hlt) (Fin.lt_def.mp hij) he
    have : i' = i := Fin.ext e1
    have : j' = j := Fin.ext e2
    subst_vars
    exact hadj
  · intro h; exact ⟨i, j, hij, rfl, h⟩

end P17Glue

namespace P17Glue

open Finset SimpleGraph OMA.R45

def θ9 : Nat := 0xd18bd18ba3168c74634668da3d1d1a6b77

def θ3 : List (Nat × Nat) :=
  (List.range 17).flatMap (fun j => (List.range j).map (fun i =>
    if θ9.testBit (ε i j) then (η1 (ε (7 + i) (7 + j)), 0) else (0, η1 (ε (7 + i) (7 + j)))))

/-- Units for the pivot `0`: adjacent to `1..6`, non-adjacent to the Paley block `7..23`. -/
def ο9 : List (Nat × Nat) :=
  (List.range 6).map (fun k => (η1 (ε 0 (1 + k)), 0)) ++
    (List.range 17).map (fun k => (0, η1 (ε 0 (7 + k))))

/-- `L = {0,1,2,3} ∪ M` and `R = {4,5,6} ∪ (block \ M)` as vertex masks (`m` = mask of `M` in the block). -/
def Tm (m : Nat) : Nat := 15 ||| (m <<< 7)
def Rm (m : Nat) : Nat := 112 ||| ((m ^^^ (2 ^ 17 - 1)) <<< 7)

/-- Lex clause for the pair `(u, w)`, depth `t`, agreement pattern `n` on the block columns `7..6+t`. -/
def Γ4 (u w n : Nat) : Nat → Nat
  | 0 => 0
  | s + 1 => if n.testBit s then Γ4 u w n s else Γ4 u w n s ||| η1 (ε u (7 + s)) ||| η1 (ε w (7 + s))
def Γ5 (u w n : Nat) : Nat → Nat
  | 0 => 0
  | s + 1 => if n.testBit s then Γ5 u w n s ||| η1 (ε u (7 + s)) ||| η1 (ε w (7 + s)) else Γ5 u w n s
def Θ (u w t n : Nat) : Nat × Nat :=
  (Γ4 u w n t ||| η1 (ε u (7 + t)), Γ5 u w n t ||| η1 (ε w (7 + t)))

/-- Rows of `1, 2, 3` and of `4, 5, 6` in lexicographic order on the block columns `7..14`. -/
def υ7 : List (Nat × Nat) :=
  [(1, 2), (2, 3), (4, 5), (5, 6)].flatMap (fun p =>
    (List.range 8).flatMap (fun t => (List.range (2 ^ t)).map (fun n => Θ p.1 p.2 t n)))

theorem τ2 (G : SimpleGraph (Fin 24)) {i j : Fin 24} (hij : i < j) (h : G.Adj i j) :
    γ (α1 G) (η1 (ε i.val j.val), 0) :=
  ⟨by simp, ⟨ε i.val j.val, Or.inl ⟨by rw [η6]; simp, (ξ6 G hij).mpr h⟩⟩⟩

theorem τ3 (G : SimpleGraph (Fin 24)) {i j : Fin 24} (hij : i < j) (h : ¬ G.Adj i j) :
    γ (α1 G) (0, η1 (ε i.val j.val)) := by
  refine ⟨by simp, ⟨ε i.val j.val, Or.inr ⟨by rw [η6]; simp, ?_⟩⟩⟩
  cases hv : α1 G (ε i.val j.val)
  · rfl
  · exact absurd ((ξ6 G hij).mp hv) h

theorem δ8 {G : SimpleGraph (Fin 24)} {S : Finset (Fin 24)}
    (h : ∀ x ∈ S, ∀ y ∈ S, x < y → G.Adj x y) : G.IsClique (S : Set (Fin 24)) := by
  intro x hx y hy hxy
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · exact h x hx y hy hlt
  · exact (h y hy x hx hgt).symm

theorem ν6 (G : SimpleGraph (Fin 24))
    (hblock : ∀ i j : Fin 24, 7 ≤ i.val → i < j →
      (G.Adj i j ↔ θ9.testBit ((j.val - 7) * (j.val - 7 - 1) / 2 + (i.val - 7)) = true)) :
    ∀ cl ∈ θ3, γ (α1 G) cl := by
  intro cl hcl
  unfold θ3 at hcl
  obtain ⟨j, hj, hcl⟩ := List.mem_flatMap.mp hcl
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hcl
  rw [List.mem_range] at hj hi
  let a : Fin 24 := ⟨7 + i, by omega⟩
  let b : Fin 24 := ⟨7 + j, by omega⟩
  have hab : a < b := by rw [Fin.lt_def]; simp [a, b]; omega
  have hb := hblock a b (by simp [a]) hab
  have e1 : (b.val - 7) * (b.val - 7 - 1) / 2 + (a.val - 7) = ε i j := by
    simp [a, b, ε]
  rw [e1] at hb
  split_ifs with ht
  · exact τ2 G hab (hb.mpr ht)
  · exact τ3 G hab (fun h => ht (hb.mp h))

end P17Glue

namespace P17Glue

open Finset SimpleGraph OMA.R45

/-! Explicit input clauses (r45-a4): a clause of a family is given by the vertex mask of its vertex set. -/

/-- The vertices of a vertex mask, increasing. -/
def α4 (V : Nat) : List Nat := (List.range 24).filter (fun x => V.testBit x)

theorem υ8 (V : Nat) :
    (α4 V).Pairwise (· < ·) ∧ ∀ x ∈ α4 V, x < 24 ∧ V.testBit x = true := by
  refine ⟨List.Pairwise.filter _ List.pairwise_lt_range, ?_⟩
  intro x hx
  simp only [α4, List.mem_filter, List.mem_range] at hx
  exact hx

/-- The clause of the vertex set `V`: not all pairs of colour `c`. -/
def τ4 (c : Bool) (V : Nat) : Nat × Nat :=
  if c then (0, Ξ (α4 V)) else (Ξ (α4 V), 0)

/-- `V` has `k` vertices, all allowed. -/
def ρ3 (allowed k : Nat) (V : Nat) : Bool :=
  ((α4 V).length == k) && (α4 V).all (fun x => allowed.testBit x)

theorem ξ7 (G : SimpleGraph (Fin 24)) (allowed k : Nat) (c : Bool)
    (hP : ∀ S : Finset (Fin 24), S.card = k → (∀ v ∈ S, allowed.testBit v.val = true) →
      (∀ x ∈ S, ∀ y ∈ S, x < y → (G.Adj x y ↔ c = true)) → False)
    (V : Nat) (hV : ρ3 allowed k V = true) : γ (α1 G) (τ4 c V) := by
  simp only [ρ3, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hV
  obtain ⟨hlen, hal⟩ := hV
  obtain ⟨hpw, hmem⟩ := υ8 V
  have hlt : ∀ x ∈ α4 V, x < 24 := fun x hx => (hmem x hx).1
  obtain ⟨S, hScard, hSmem⟩ := θ8 hpw hlt
  have hcard : S.card = k := by rw [hScard, hlen]
  have hall : ∀ v ∈ S, allowed.testBit v.val = true := fun v hv => hal v.val ((hSmem v).mp hv)
  have hnot : ¬ (∀ x ∈ S, ∀ y ∈ S, x < y → (G.Adj x y ↔ c = true)) := fun h => hP S hcard hall h
  push Not at hnot
  obtain ⟨x, hx, y, hy, hxy, hne⟩ := hnot
  have hbit : (Ξ (α4 V)).testBit (ε x.val y.val) = true :=
    η4 (α4 V) hpw x.val ((hSmem x).mp hx) y.val ((hSmem y).mp hy) (Fin.lt_def.mp hxy)
  have ha := ξ6 G hxy
  cases c
  · have hadj : G.Adj x y := by
      rcases hne with ⟨h, _⟩ | ⟨_, h⟩
      · exact h
      · cases h
    show γ (α1 G) (Ξ (α4 V), 0)
    exact ⟨by simp, ⟨ε x.val y.val, Or.inl ⟨hbit, ha.mpr hadj⟩⟩⟩
  · have hnadj : ¬ G.Adj x y := by
      rcases hne with ⟨_, h⟩ | ⟨h, _⟩
      · exact absurd rfl h
      · exact h
    show γ (α1 G) (0, Ξ (α4 V))
    refine ⟨by simp, ⟨ε x.val y.val, Or.inr ⟨hbit, ?_⟩⟩⟩
    cases hv : α1 G (ε x.val y.val)
    · rfl
    · exact absurd (ha.mp hv) hnadj

theorem ρ4 {G : SimpleGraph (Fin 24)} {k allowed : Nat}
    (hno : ∀ S : Finset (Fin 24), (∀ v ∈ S, allowed.testBit v.val = true) → ¬ G.IsNClique k S)
    (V : Nat) (hV : ρ3 allowed k V = true) : γ (α1 G) (τ4 true V) := by
  apply ξ7 G allowed k true _ V hV
  intro S hcard hall hpairs
  exact hno S hall ⟨δ8 (fun x hx y hy hxy => (hpairs x hx y hy hxy).mpr rfl), hcard⟩

theorem ξ8 {G : SimpleGraph (Fin 24)} {k allowed : Nat}
    (hno : ∀ S : Finset (Fin 24), (∀ v ∈ S, allowed.testBit v.val = true) → ¬ Gᶜ.IsNClique k S)
    (V : Nat) (hV : ρ3 allowed k V = true) : γ (α1 G) (τ4 false V) := by
  apply ξ7 G allowed k false _ V hV
  intro S hcard hall hpairs
  refine hno S hall ⟨δ8 (fun x hx y hy hxy => ?_), hcard⟩
  rw [SimpleGraph.compl_adj]
  refine ⟨ne_of_lt hxy, fun h => ?_⟩
  have := (hpairs x hx y hy hxy).mp h
  cases this

/-! Symmetry clauses. -/

/-- Row `u` is lexicographically at least row `w` on the block columns `7..14`. -/
def ο (G : SimpleGraph (Fin 24)) (u w : Fin 24) : Prop :=
  ∀ t : Nat, (ht : t < 8) →
    (∀ s : Nat, (hs : s < t) → (G.Adj u ⟨7 + s, by omega⟩ ↔ G.Adj w ⟨7 + s, by omega⟩)) →
    G.Adj w ⟨7 + t, by omega⟩ → G.Adj u ⟨7 + t, by omega⟩

def τ5 : List (Nat × Nat) := [(1, 2), (2, 3), (4, 5), (5, 6)]

/-- Bit facts about one lex clause, checked by evaluation. -/
def ρ1 (u w t n : Nat) : Bool :=
  ((Θ u w t n).1 &&& (Θ u w t n).2 == 0) && (Θ u w t n).1.testBit (ε u (7 + t)) &&
    (Θ u w t n).2.testBit (ε w (7 + t)) &&
    (List.range t).all (fun s =>
      if n.testBit s then (Θ u w t n).2.testBit (ε u (7 + s)) && (Θ u w t n).2.testBit (ε w (7 + s))
      else (Θ u w t n).1.testBit (ε u (7 + s)) && (Θ u w t n).1.testBit (ε w (7 + s)))

def τ6 : Bool :=
  τ5.all (fun p => (List.range 8).all (fun t => (List.range (2 ^ t)).all (fun n => ρ1 p.1 p.2 t n)))

def υ5 : τ6 = true := by decide +kernel

theorem κ5 (G : SimpleGraph (Fin 24)) (u : Nat) (hu : u < 7) (s : Nat) (hs : s < 17) :
    α1 G (ε u (7 + s)) = true ↔ G.Adj ⟨u, by omega⟩ ⟨7 + s, by omega⟩ :=
  ξ6 G (i := ⟨u, by omega⟩) (j := ⟨7 + s, by omega⟩) (by rw [Fin.lt_def]; simp; omega)

theorem γ5 (G : SimpleGraph (Fin 24)) (u w : Nat) (hu : u < 7) (hw : w < 7)
    (hlex : ο G ⟨u, by omega⟩ ⟨w, by omega⟩) (t n : Nat) (ht : t < 8)
    (hfacts : ρ1 u w t n = true) :
    γ (α1 G) (Θ u w t n) := by
  simp only [ρ1, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hfacts
  obtain ⟨⟨⟨hdis, hut⟩, hwt⟩, hs⟩ := hfacts
  refine ⟨hdis, ?_⟩
  have pos (s : Nat) (hst : s < t) (hb : n.testBit s = false) :
      (Θ u w t n).1.testBit (ε u (7 + s)) = true ∧ (Θ u w t n).1.testBit (ε w (7 + s)) = true := by
    have := hs s hst; rw [hb] at this; simpa using this
  have neg (s : Nat) (hst : s < t) (hb : n.testBit s = true) :
      (Θ u w t n).2.testBit (ε u (7 + s)) = true ∧ (Θ u w t n).2.testBit (ε w (7 + s)) = true := by
    have := hs s hst; rw [hb] at this; simpa using this
  by_cases hA : ∃ s, s < t ∧ α1 G (ε u (7 + s)) ≠ n.testBit s
  · obtain ⟨s, hst, hne⟩ := hA
    cases hb : n.testBit s
    · rw [hb] at hne
      exact ⟨ε u (7 + s), Or.inl ⟨(pos s hst hb).1, by simpa using hne⟩⟩
    · rw [hb] at hne
      exact ⟨ε u (7 + s), Or.inr ⟨(neg s hst hb).1, by simpa using hne⟩⟩
  by_cases hB : ∃ s, s < t ∧ α1 G (ε w (7 + s)) ≠ n.testBit s
  · obtain ⟨s, hst, hne⟩ := hB
    cases hb : n.testBit s
    · rw [hb] at hne
      exact ⟨ε w (7 + s), Or.inl ⟨(pos s hst hb).2, by simpa using hne⟩⟩
    · rw [hb] at hne
      exact ⟨ε w (7 + s), Or.inr ⟨(neg s hst hb).2, by simpa using hne⟩⟩
  push Not at hA hB
  have agree : ∀ s : Nat, (hs' : s < t) →
      (G.Adj ⟨u, by omega⟩ ⟨7 + s, by omega⟩ ↔ G.Adj ⟨w, by omega⟩ ⟨7 + s, by omega⟩) := by
    intro s hs'
    rw [← κ5 G u hu s (by omega), ← κ5 G w hw s (by omega), hA s hs', hB s hs']
  cases hua : α1 G (ε u (7 + t))
  · have hnu : ¬ G.Adj ⟨u, by omega⟩ ⟨7 + t, by omega⟩ := by
      rw [← κ5 G u hu t (by omega), hua]; simp
    have hnw : ¬ G.Adj ⟨w, by omega⟩ ⟨7 + t, by omega⟩ := fun h => hnu (hlex t ht agree h)
    have hwa : α1 G (ε w (7 + t)) = false := by
      cases hh : α1 G (ε w (7 + t))
      · rfl
      · exact absurd ((κ5 G w hw t (by omega)).mp hh) hnw
    exact ⟨ε w (7 + t), Or.inr ⟨hwt, hwa⟩⟩
  · exact ⟨ε u (7 + t), Or.inl ⟨hut, hua⟩⟩

theorem υ6 (G : SimpleGraph (Fin 24))
    (hs : ο G 1 2 ∧ ο G 2 3 ∧ ο G 4 5 ∧ ο G 5 6) :
    ∀ cl ∈ υ7, γ (α1 G) cl := by
  have hf := υ5
  simp only [τ6, List.all_eq_true, List.mem_range] at hf
  intro cl hcl
  simp only [υ7, List.mem_flatMap, List.mem_map, List.mem_range] at hcl
  obtain ⟨p, hp, t, ht, n, hn, rfl⟩ := hcl
  have hpt := hf p hp t ht n hn
  simp only [τ5, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact γ5 G 1 2 (by omega) (by omega) hs.1 t n ht hpt
  · exact γ5 G 2 3 (by omega) (by omega) hs.2.1 t n ht hpt
  · exact γ5 G 4 5 (by omega) (by omega) hs.2.2.1 t n ht hpt
  · exact γ5 G 5 6 (by omega) (by omega) hs.2.2.2 t n ht hpt


/-! The core: a fixed position `m` of `M`, sorted rows, a certificate. -/

def τ (d3 d4r d4k d5 : List Nat) : List (Nat × Nat) :=
  θ3 ++ ο9 ++ υ7 ++ d3.map (τ4 true) ++ d4r.map (τ4 false) ++
    d4k.map (τ4 true) ++ d5.map (τ4 false)

def ξ (fm : Nat) (d3 d4r d4k d5 : List Nat) : Nat :=
  fm ||| ((2 ^ (d3.length + d4r.length + d4k.length + d5.length) - 1) <<< 1179)

def Γ (m : Nat) (d3 d4r d4k d5 : List Nat) : Bool :=
  d3.all (ρ3 (Tm m) 3) && d4r.all (ρ3 (Rm m) 4) && d4k.all (ρ3 (2 ^ 24 - 1) 4) &&
    d5.all (ρ3 (2 ^ 24 - 1) 5)

theorem ρ9 (G : SimpleGraph (Fin 24))
    (h0 : ∀ v : Fin 24, G.Adj 0 v ↔ 1 ≤ v.val ∧ v.val ≤ 6) :
    ∀ cl ∈ ο9, γ (α1 G) cl := by
  intro cl hcl
  unfold ο9 at hcl
  rcases List.mem_append.mp hcl with hcl | hcl
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hcl
    rw [List.mem_range] at hk
    exact τ2 G (i := 0) (j := ⟨1 + k, by omega⟩) (by rw [Fin.lt_def]; simp)
      ((h0 _).mpr (by simp; omega))
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hcl
    rw [List.mem_range] at hk
    exact τ3 G (i := 0) (j := ⟨7 + k, by omega⟩) (by rw [Fin.lt_def]; simp)
      (fun h => by have := (h0 _).mp h; simp at this; omega)

theorem Ω9 (m : Nat) (d3 d4r d4k d5 : List Nat) (G : SimpleGraph (Fin 24))
    (hK : G.CliqueFree 4) (hI : Gᶜ.CliqueFree 5)
    (h0 : ∀ v : Fin 24, G.Adj 0 v ↔ 1 ≤ v.val ∧ v.val ≤ 6)
    (hblock : ∀ i j : Fin 24, 7 ≤ i.val → i < j →
      (G.Adj i j ↔ θ9.testBit ((j.val - 7) * (j.val - 7 - 1) / 2 + (i.val - 7)) = true))
    (htri : ∀ S : Finset (Fin 24), (∀ v ∈ S, (Tm m).testBit v.val = true) → ¬ G.IsNClique 3 S)
    (hind : ∀ S : Finset (Fin 24), (∀ v ∈ S, (Rm m).testBit v.val = true) → ¬ Gᶜ.IsNClique 4 S)
    (hs : ο G 1 2 ∧ ο G 2 3 ∧ ο G 4 5 ∧ ο G 5 6)
    (hd : Γ m d3 d4r d4k d5 = true) {steps fuel fm : Nat} {chunks : List Nat}
    (cert : η 12 12 4095 255 steps fuel (ξ fm d3 d4r d4k d5) (τ d3 d4r d4k d5) chunks
      = true) : False := by
  simp only [Γ, Bool.and_eq_true, List.all_eq_true] at hd
  obtain ⟨⟨⟨h3, h4r⟩, h4k⟩, h5⟩ := hd
  apply ο8 cert (α1 G)
  intro cl hcl
  simp only [τ, List.mem_append, List.mem_map] at hcl
  rcases hcl with ((((((hc | hc) | hc) | ⟨V, hV, rfl⟩) | ⟨V, hV, rfl⟩) | ⟨V, hV, rfl⟩) | ⟨V, hV, rfl⟩)
  · exact ν6 G hblock cl hc
  · exact ρ9 G h0 cl hc
  · exact υ6 G hs cl hc
  · exact ρ4 htri V (h3 V hV)
  · exact ξ8 hind V (h4r V hV)
  · exact ρ4 (fun S _ => hK S) V (h4k V hV)
  · exact ξ8 (fun S _ => hI S) V (h5 V hV)

end P17Glue

namespace P17Glue

open Finset SimpleGraph OMA.R45

/-! Relabelling (r45-a4). -/

/-- Paley adjacency of block positions, symmetric. -/
def ν (x y : Nat) : Bool :=
  if x < y then θ9.testBit (ε x y) else if y < x then θ9.testBit (ε y x) else false

theorem ρ5 {G H : SimpleGraph (Fin 24)} (e : G ↪g H) {S : Finset (Fin 24)} {k : Nat}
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
  hc : M.card = 6
  tri : ∀ S : Finset (Fin 24), (∀ v ∈ S, v.val < 4 ∨ v ∈ M) → ¬ G.IsNClique 3 S
  ind : ∀ S : Finset (Fin 24), (∀ v ∈ S, 4 ≤ v.val ∧ v ∉ M) → ¬ Gᶜ.IsNClique 4 S

theorem Ω3 (G : SimpleGraph (Fin 24))
    (h : ∀ i j : Fin 17, i < j → (G.Adj (Fin.natAdd 7 i) (Fin.natAdd 7 j) ↔
      θ9.testBit (j.val * (j.val - 1) / 2 + i.val) = true)) :
    ∀ v w : Fin 24, 7 ≤ v.val → 7 ≤ w.val → (G.Adj v w ↔ ν (v.val - 7) (w.val - 7) = true) := by
  have κ : ∀ v w : Fin 24, 7 ≤ v.val → v.val < w.val →
      (G.Adj v w ↔ θ9.testBit (ε (v.val - 7) (w.val - 7)) = true) := by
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

theorem ψ5 {G : SimpleGraph (Fin 24)}
    (hb : ∀ v w : Fin 24, 7 ≤ v.val → 7 ≤ w.val → (G.Adj v w ↔ ν (v.val - 7) (w.val - 7) = true)) :
    ∀ i j : Fin 24, 7 ≤ i.val → i < j →
      (G.Adj i j ↔ θ9.testBit ((j.val - 7) * (j.val - 7 - 1) / 2 + (i.val - 7)) = true) := by
  intro i j hi hij
  have hlt := Fin.lt_def.mp hij
  rw [hb i j hi (by omega)]
  simp [ν, show i.val - 7 < j.val - 7 by omega, ε]


/-- Relabelling by a permutation that fixes `0` and respects the vertex classes and the block. -/
theorem ρ6 {G : SimpleGraph (Fin 24)} {M : Finset (Fin 24)} (H : Hyp G M)
    (π : Equiv.Perm (Fin 24)) (p0 : π 0 = 0)
    (p16 : ∀ v : Fin 24, (1 ≤ (π v).val ∧ (π v).val ≤ 6) ↔ (1 ≤ v.val ∧ v.val ≤ 6))
    (p4 : ∀ v : Fin 24, (π v).val < 4 ↔ v.val < 4)
    (p7 : ∀ v : Fin 24, 7 ≤ (π v).val ↔ 7 ≤ v.val)
    (ppal : ∀ v w : Fin 24, 7 ≤ v.val → 7 ≤ w.val →
      ν ((π v).val - 7) ((π w).val - 7) = ν (v.val - 7) (w.val - 7)) :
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
    apply H.tri (S.map iso.toEmbedding.toEmbedding) _ (ρ5 iso.toEmbedding hcl)
    intro x hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hx
    exact memL v (hS v hv)
  · intro S hS hcl
    apply H.ind (S.map iso.toEmbedding.toEmbedding) _
      (ρ5 (SimpleGraph.Embedding.complEquiv iso.toEmbedding) hcl)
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

theorem δ9 (G : SimpleGraph (Fin 24)) (u w : Fin 24) (h : κ G w ≤ κ G u) : ο G u w := by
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


/-- A permutation that fixes `0`, the block and the classes `{1..3}`, `{4..6}`, `{0..3}`. -/
structure SwapOK (π : Equiv.Perm (Fin 24)) : Prop where
  p0 : π 0 = 0
  p16 : ∀ v : Fin 24, (1 ≤ (π v).val ∧ (π v).val ≤ 6) ↔ (1 ≤ v.val ∧ v.val ≤ 6)
  p4 : ∀ v : Fin 24, (π v).val < 4 ↔ v.val < 4
  pblk : ∀ v : Fin 24, 7 ≤ v.val → π v = v
  p7 : ∀ v : Fin 24, 7 ≤ (π v).val ↔ 7 ≤ v.val

theorem η5 (G : SimpleGraph (Fin 24)) (π : Equiv.Perm (Fin 24)) (hπ : SwapOK π) (u : Fin 24) :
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


theorem ρ2 {G : SimpleGraph (Fin 24)} {M : Finset (Fin 24)} (H : Hyp G M)
    (π : Equiv.Perm (Fin 24)) (hπ : SwapOK π) :
    Hyp (G.comap π) (M.map π.symm.toEmbedding) ∧
      (∀ v, v ∈ M.map π.symm.toEmbedding ↔ v ∈ M) := by
  refine ⟨ρ6 H π hπ.p0 hπ.p16 hπ.p4 hπ.p7 ?_, ?_⟩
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
noncomputable def θ4 (G : SimpleGraph (Fin 24)) (a b : Fin 24) : Equiv.Perm (Fin 24) :=
  if κ G a < κ G b then Equiv.swap a b else Equiv.refl _

theorem ν7 (G : SimpleGraph (Fin 24)) (a b : Fin 24) (h : SwapOK (Equiv.swap a b)) :
    SwapOK (θ4 G a b) := by
  unfold θ4
  split_ifs
  · exact h
  · exact ⟨rfl, fun v => Iff.rfl, fun v => Iff.rfl, fun v _ => rfl, fun v => Iff.rfl⟩

theorem υ9 (G : SimpleGraph (Fin 24)) (a b : Fin 24) (hab : a ≠ b) (h : SwapOK (Equiv.swap a b)) :
    κ (G.comap (θ4 G a b)) a = max (κ G a) (κ G b) ∧
    κ (G.comap (θ4 G a b)) b = min (κ G a) (κ G b) ∧
    ∀ c : Fin 24, c ≠ a → c ≠ b → κ (G.comap (θ4 G a b)) c = κ G c := by
  rw [η5 G _ (ν7 G a b h), η5 G _ (ν7 G a b h)]
  unfold θ4
  split_ifs with hlt
  · refine ⟨by rw [Equiv.swap_apply_left]; omega, by rw [Equiv.swap_apply_right]; omega, ?_⟩
    intro c hca hcb
    rw [η5 G _ h, Equiv.swap_apply_of_ne_of_ne hca hcb]
  · refine ⟨by simp only [Equiv.refl_apply]; omega, by simp only [Equiv.refl_apply]; omega, ?_⟩
    intro c _ _
    rw [η5 G _ ⟨rfl, fun v => Iff.rfl, fun v => Iff.rfl, fun v _ => rfl, fun v => Iff.rfl⟩]
    rfl

theorem τ7 : SwapOK (Equiv.swap (1 : Fin 24) 2) := ⟨by decide, by decide, by decide, by decide, by decide⟩
theorem Γ6 : SwapOK (Equiv.swap (2 : Fin 24) 3) := ⟨by decide, by decide, by decide, by decide, by decide⟩
theorem τ8 : SwapOK (Equiv.swap (4 : Fin 24) 5) := ⟨by decide, by decide, by decide, by decide, by decide⟩
theorem Γ7 : SwapOK (Equiv.swap (5 : Fin 24) 6) := ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- One comparator: a relabelled graph with the same block set and keys `max`/`min` at `a`/`b`. -/
theorem Ψ {G : SimpleGraph (Fin 24)} {M : Finset (Fin 24)} (H : Hyp G M) (a b : Fin 24)
    (hab : a ≠ b) (h : SwapOK (Equiv.swap a b)) :
    ∃ G' M', Hyp G' M' ∧ (∀ v, v ∈ M' ↔ v ∈ M) ∧
      κ G' a = max (κ G a) (κ G b) ∧ κ G' b = min (κ G a) (κ G b) ∧
      ∀ c : Fin 24, c ≠ a → c ≠ b → κ G' c = κ G c := by
  obtain ⟨H', hM'⟩ := ρ2 H (θ4 G a b) (ν7 G a b h)
  exact ⟨_, _, H', hM', υ9 G a b hab h⟩


theorem ψ6 {G : SimpleGraph (Fin 24)} {M : Finset (Fin 24)} (H : Hyp G M) :
    ∃ G' M', Hyp G' M' ∧ (∀ v, v ∈ M' ↔ v ∈ M) ∧
      ο G' 1 2 ∧ ο G' 2 3 ∧ ο G' 4 5 ∧ ο G' 5 6 := by
  obtain ⟨G1, M1, H1, m1, a1, b1, c1⟩ := Ψ H 1 2 (by decide) τ7
  obtain ⟨G2, M2, H2, m2, a2, b2, c2⟩ := Ψ H1 2 3 (by decide) Γ6
  obtain ⟨G3, M3, H3, m3, a3, b3, c3⟩ := Ψ H2 1 2 (by decide) τ7
  obtain ⟨G4, M4, H4, m4, a4, b4, c4⟩ := Ψ H3 4 5 (by decide) τ8
  obtain ⟨G5, M5, H5, m5, a5, b5, c5⟩ := Ψ H4 5 6 (by decide) Γ7
  obtain ⟨G6, M6, H6, m6, a6, b6, c6⟩ := Ψ H5 4 5 (by decide) τ8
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
  · exact δ9 G6 1 2 (by omega)
  · exact δ9 G6 2 3 (by omega)
  · exact δ9 G6 4 5 (by omega)
  · exact δ9 G6 5 6 (by omega)

end P17Glue

namespace P17Glue

/-- The orbit representatives of this part (triangle-free 6-subsets of the block, split value g4). -/
def τ0 : List Nat := [0x4cb,0x4d3,0x8d3,0x963,0x969,0x9a3,0x10cb,0x11a5,0x14a5]

/-- Orbit table in 4 chunks by `mask % 4`; `(mask, k, j)`: the mask is the image of representative `j` under `x ↦ aff k x`. -/
def Ω4 : List (Nat × Nat × Nat) := [(4908,2,0),(9816,3,0),(19632,4,0),(39264,5,0),(78528,6,0),(103940,9,0),(90188,13,0),(82228,19,0),(9876,24,0),(19752,25,0),(39504,26,0),(79008,27,0),(107780,30,0),(25412,36,0),(50824,37,0),(101648,38,0),(53516,42,0),(107032,43,0),(34356,49,0),(68712,50,0),(83588,53,0),(53396,58,0),(106792,59,0),(18996,65,0),(37992,66,0),(75984,67,0),(22692,70,0),(45384,71,0),(90768,72,0),(42028,78,0),(84056,79,0),(68372,84,0),(45444,87,0),(90888,88,0),(49708,94,0),(99416,95,0),(17804,99,0),(35608,100,0),(71216,101,0),(66860,107,0),(10596,110,0),(21192,111,0),(42384,112,0),(84768,113,0),(91156,118,0),(102452,124,0),(66380,128,0),(6756,131,0),(13512,132,0),(27024,133,0),(54048,134,0),(108096,135,0),(4940,2,1),(9880,3,1),(19760,4,1),(39520,5,1),(79040,6,1),(108036,9,1),(98612,15,1),(82996,19,1),(34452,24,1),(68904,25,1),(26948,28,1),(53896,29,1),(107792,30,1),(18060,37,1),(36120,38,1),(72240,39,1),(53636,42,1),(107272,43,1),(49716,49,1),(99432,50,1),(37044,58,1),(74088,59,1),(68420,62,1),(23076,65,1),(46152,66,1),(92304,67,1),(18612,70,1),(37224,71,1),(74448,72,1),(71300,75,1),(46116,78,1),(92232,79,1),(45324,87,1),(90648,88,1),(34348,94,1),(68696,95,1),(25284,98,1),(50568,99,1),(101136,100,1),(17708,107,1),(35416,108,1),(70832,109,1),(42372,112,1),(84744,113,1),(90388,118,1),(91148,122,1),(66348,128,1),(6500,131,1),(13000,132,1),(26000,133,1),(52000,134,1),(104000,135,1),(9036,2,2),(18072,3,2),(36144,4,2),(72288,5,2),(54020,8,2),(108040,9,2),(98868,15,2),(83092,19,2),(37524,24,2),(75048,25,2),(76100,28,2),(84516,31,2),(25740,37,2),(51480,38,2),(102960,39,2),(74508,43,2),(71780,46,2),(49956,49,2),(99912,50,2),(9516,56,2),(19032,57,2),(38064,58,2),(76128,59,2),(84740,62,2),(90260,67,2),(84020,70,2),(67220,75,2),(13476,78,2),(26952,79,2),(53904,80,2),(107808,81,2),(37644,87,2),(75288,88,2),(78020,91,2),(99876,94,2),(25164,98,2),(50328,99,2),(100656,100,2),(74388,106,2),(70820,109,2),(42276,112,2),(84552,113,2),(84244,118,2),(90636,122,2),(33580,128,2),(67160,129,2),(12996,132,2),(25992,133,2),(51984,134,2),(103968,135,2),(9612,2,3),(19224,3,3),(38448,4,3),(76896,5,3),(90884,8,3),(49452,14,3),(98904,15,3),(41260,20,3),(82520,21,3),(19220,26,3),(38440,27,3),(76880,28,3),(90756,31,3),(18836,38,3),(37672,39,3),(75344,40,3),(78468,43,3),(103460,46,3),(82508,50,3),(99620,53,3),(21068,57,3),(42136,58,3),(84272,59,3),(75284,64,3),(77988,67,3),(75876,70,3),(82724,73,3),(25748,78,3),(51496,79,3),(102992,80,3),(75020,84,3),(102932,87,3),(74060,91,3),(68196,94,3),(21284,97,3),(42568,98,3),(85136,99,3),(68148,106,3),(20900,109,3),(41800,110,3),(83600,111,3),(53780,116,3),(107560,117,3),(53772,122,3),(107544,123,3),(67124,129,3),(12708,132,3),(25416,133,3),(50832,134,3),(101664,135,3),(9636,2,4),(19272,3,4),(38544,4,4),(77088,5,4),(92420,8,4),(66740,16,4),(41740,20,4),(83480,21,4),(49940,26,4),(99880,27,4),(25228,31,4),(50456,32,4),(100912,33,4),(84116,38,4),(70292,43,4),(38052,46,4),(76104,47,4),(84548,50,4),(99108,53,4),(12876,57,4),(25752,58,4),(51504,59,4),(103008,60,4),(75276,64,4),(77924,67,4),(9868,2,5),(19736,3,5),(39472,4,5),(78944,5,5),(107268,8,5),(49460,14,5),(98920,15,5),(33972,22,5),(67944,23,5),(19268,26,5),(38536,27,5),(77072,28,5),(92292,31,5),(49556,38,5),(99112,39,5),(12940,43,5),(25880,44,5),(51760,45,5),(103520,46,5),(83468,50,5),(34212,53,5),(68424,54,5),(23108,57,5),(46216,58,5),(92432,59,5),(69812,67,5),(92228,70,5),(17588,78,5),(35176,79,5),(70352,80,5),(38532,83,5),(77064,84,5),(99092,87,5),(12620,91,5),(25240,92,5),(50480,93,5),(100960,94,5),(42508,98,5),(85016,99,5),(67764,106,5),(17828,109,5),(35656,110,5),(71312,111,5),(46212,114,5),(92424,115,5),(45580,122,5),(91160,123,5),(67116,129,5),(12644,132,5),(25288,133,5),(50576,134,5),(101152,135,5),(17196,2,6),(34392,3,6),(68784,4,6),(25988,7,6),(51976,8,6),(103952,9,6),(90380,13,6),(82708,19,6),(25236,24,6),(50472,25,6),(100944,26,6),(42252,30,6),(84504,31,6),(90692,36,6),(37164,42,6),(74328,43,6),(70340,46,6),(38436,49,6),(76872,50,6),(75396,53,6),(78884,56,6),(106788,59,6),(18740,65,6),(37480,66,6),(74960,67,6),(22820,70,6),(45640,71,6),(91280,72,6),(74796,78,6),(74084,81,6),(68388,84,6),(37284,87,6),(74568,88,6),(72260,91,6),(53796,94,6),(107592,95,6),(70196,101,6),(49812,106,6),(99624,107,6),(21132,111,6),(42264,112,6),(84528,113,6),(83476,118,6),(99380,124,6),(17228,128,6),(34456,129,6),(68912,130,6),(27012,133,6),(54024,134,6),(108048,135,6),(18068,2,7),(36136,3,7),(72272,4,7),(53892,7,7),(107784,8,7),(82484,14,7),(37428,22,7),(74856,23,7),(74564,26,7),(72228,29,7),(53540,32,7),(107080,33,7),(74028,39,7),(67940,42,7),(19236,45,7),(38472,46,7),(76944,47,7),(91268,50,7),(82700,54,7),(24980,59,7),(49960,60,7),(99920,61,7),(25868,65,7),(51736,66,7),(103472,67,7),(24908,70,7),(49816,71,7),(99632,72,7),(21260,76,7),(42520,77,7),(85040,78,7),(99860,83,7),(67892,87,7),(18852,90,7),(37704,91,7),(75408,92,7),(78980,95,7),(107556,98,7),(37420,104,7),(74840,105,7),(74436,108,7),(71204,111,7),(45348,114,7),(90696,115,7),(90644,123,7),(34092,129,7),(68184,130,7),(21188,133,7),(42376,134,7),(84752,135,7),(21140,2,8),(42280,3,8),(84560,4,8),(84500,9,8),(82580,14,8),(70244,19,8),(37668,22,8),(75336,23,8),(78404,26,8),(102948,29,8),(74316,33,8),(75044,36,8),(76068,39,8),(84260,42,8),(74900,47,8),(74916,50,8),(49932,54,8),(99864,55,8),(24972,59,8),(49944,60,8),(99888,61,8),(25356,65,8),(50712,66,8),(101424,67,8)]
def Ω5 : List (Nat × Nat × Nat) := [(25985,7,0),(76809,10,0),(49305,14,0),(66149,16,0),(20557,17,0),(33385,20,0),(2469,22,0),(26945,28,0),(84489,31,0),(6353,34,0),(72225,39,0),(82993,44,0),(8589,47,0),(20897,51,0),(36105,54,0),(13349,56,0),(82513,60,0),(4749,63,0),(5673,68,0),(50465,73,0),(70789,75,0),(37041,80,0),(17093,82,0),(11361,85,0),(50705,89,0),(71749,91,0),(67761,96,0),(51241,102,0),(73893,104,0),(2649,108,0),(38465,114,0),(22789,116,0),(85121,119,0),(25613,122,0),(73833,125,0),(1689,129,0),(27009,7,1),(85001,10,1),(24653,13,1),(66153,16,1),(20749,17,1),(34921,20,1),(8613,22,1),(6737,26,1),(84513,31,1),(67793,34,1),(13409,40,1),(83473,44,1),(12429,47,1),(53537,51,1),(83077,53,1),(9261,56,1),(17105,60,1),(5769,63,1),(4653,68,1),(17825,73,1),(11529,76,1),(53393,80,1),(82501,82,1),(50225,89,1),(69829,91,1),(6321,96,1),(71201,101,1),(49705,102,1),(67749,104,1),(10593,110,1),(38417,114,1),(22597,116,1),(76929,119,1),(51225,123,1),(73829,125,1),(1625,129,1),(13505,6,2),(85009,10,2),(24717,13,2),(66665,16,2),(20773,17,2),(35113,20,2),(9381,22,2),(19025,26,2),(21129,29,2),(37961,32,2),(68753,34,2),(74849,40,2),(17945,44,2),(12489,47,2),(49449,51,2),(66725,53,2),(21185,60,2),(38409,63,2),(22565,65,2),(21005,68,2),(36969,71,2),(16805,73,2),(3369,76,2),(84545,82,2),(19505,89,2),(24969,92,2),(68681,95,2),(70241,101,2),(37417,102,2),(18597,104,2),(17705,107,2),(10569,110,2),(38033,114,2),(21061,116,2),(76865,119,2),(50201,123,2),(69733,125,2),(3249,130,2),(22721,6,3),(50697,9,3),(71717,11,3),(66737,16,3),(70693,17,3),(33969,22,3),(4805,24,3),(22689,29,3),(50441,32,3),(33945,34,3),(4709,36,3),(19617,41,3),(25865,44,3),(75849,47,3),(24905,51,3),(68169,54,3),(37473,60,3),(18821,62,3),(19497,65,3),(18969,68,3),(20681,71,3),(34377,74,3),(6437,76,3),(74913,81,3),(25733,85,3),(74793,88,3),(17049,92,3),(5321,95,3),(39201,100,3),(17037,104,3),(5225,107,3),(36129,112,3),(13445,114,3),(84049,118,3),(72257,119,3),(84017,124,3),(16781,127,3),(3177,130,3),(2409,0,4),(23105,6,4),(53769,9,4),(84005,11,4),(16685,14,4),(70753,17,4),(35889,22,4),(12485,24,4),(68689,28,4),(38025,34,4),(21029,36,4),(37161,39,4),(17573,41,4),(9513,44,4),(21137,48,4),(24777,51,4),(67145,54,4),(74945,61,4),(19481,65,4),(26817,6,5),(83465,9,5),(12365,12,5),(66769,16,5),(82981,17,5),(8493,20,5),(4817,24,5),(23073,29,5),(53513,32,5),(35865,34,5),(12389,36,5),(67153,40,5),(75969,47,5),(8553,51,5),(5777,55,5),(53793,60,5),(84101,62,5),(17453,65,5),(23057,68,5),(53385,71,5),(82469,73,5),(4397,76,5),(9633,81,5),(24773,85,5),(67113,88,5),(70849,95,5),(38961,100,5),(16941,104,5),(4457,107,5),(11553,112,5),(53777,116,5),(84037,118,5),(71233,119,5),(51249,124,5),(73925,126,5),(3161,130,5),(6497,5,6),(76833,10,6),(49689,14,6),(67685,16,6),(20677,17,6),(34345,20,6),(6309,22,6),(70817,27,6),(37937,32,6),(22673,34,6),(50313,37,6),(70181,39,6),(17585,44,6),(9609,47,6),(18849,51,6),(19721,54,6),(26697,57,6),(82505,60,6),(4685,63,6),(5705,68,6),(51489,73,6),(74885,75,6),(18521,79,6),(17097,82,6),(9321,85,6),(18065,89,6),(13449,92,6),(84113,96,6),(17549,99,6),(35881,102,6),(12453,104,6),(68177,108,6),(37985,114,6),(20869,116,6),(85025,119,6),(24845,122,6),(67689,125,6),(6753,131,6),(4517,0,7),(13473,5,7),(84497,9,7),(20621,12,7),(33897,15,7),(83089,17,7),(9357,20,7),(18641,24,7),(18057,27,7),(13385,30,7),(51465,34,7),(74789,36,7),(16985,40,7),(4809,43,7),(22817,48,7),(75873,51,7),(34329,55,7),(6245,57,7),(68769,62,7),(68193,73,7),(39009,79,7),(24965,81,7),(68649,84,7),(16973,85,7),(4713,88,7),(19745,93,7),(26889,96,7),(84041,99,7),(18609,106,7),(17801,109,7),(11337,112,7),(50321,116,7),(70213,118,7),(38433,119,7),(22661,121,7),(50217,124,7),(69797,126,7),(5297,131,7),(5285,0,8),(38049,5,8),(21125,7,8),(37929,10,8),(20645,12,8),(34089,15,8),(17561,17,8),(9417,20,8),(19601,24,8),(25737,27,8),(74825,30,8),(18761,34,8),(19017,37,8),(21065,40,8),(37449,43,8),(18725,45,8),(18729,48,8),(71777,51,8),(68657,56,8),(68705,62,8)]
def Ω6 : List (Nat × Nat × Nat) := [(2454,1,0),(51970,8,0),(45094,12,0),(98610,15,0),(41114,18,0),(66770,21,0),(4938,23,0),(53890,29,0),(75814,33,0),(12706,35,0),(26758,41,0),(69830,46,0),(17178,48,0),(41794,52,0),(72210,55,0),(26698,57,0),(67910,62,0),(9498,64,0),(11346,69,0),(100930,74,0),(21014,77,0),(74082,81,0),(34186,83,0),(22722,86,0),(101410,90,0),(24854,93,0),(8902,98,0),(102482,103,0),(33430,106,0),(5298,109,0),(76930,115,0),(45578,117,0),(78342,121,0),(51226,123,0),(33190,127,0),(3378,130,0),(2470,1,1),(54018,8,1),(77862,12,1),(49306,14,1),(41498,18,1),(69842,21,1),(17226,23,1),(13474,27,1),(75910,33,1),(9030,36,1),(26818,41,1),(71750,46,1),(24858,48,1),(107074,52,1),(70166,55,1),(18522,57,1),(34210,61,1),(11538,64,1),(9306,69,1),(35650,74,1),(23058,77,1),(106786,81,1),(67862,84,1),(22662,86,1),(100450,90,1),(17174,93,1),(12642,97,1),(99410,103,1),(8854,106,1),(21186,111,1),(76834,115,1),(45194,117,1),(45574,121,1),(102450,124,1),(33174,127,1),(3250,130,1),(4518,1,2),(27010,7,2),(77894,12,2),(49434,14,2),(41546,18,2),(70226,21,2),(18762,23,2),(38050,27,2),(42258,30,2),(75922,33,2),(12870,36,2),(37254,42,2),(35890,45,2),(24978,48,2),(98898,52,2),(4758,55,2),(42370,61,2),(76818,64,2),(45130,66,2),(42010,69,2),(73938,72,2),(33610,74,2),(6738,77,2),(76038,84,2),(18822,86,2),(39010,90,2),(49938,93,2),(12582,97,2),(74834,103,2),(37194,105,2),(35410,108,2),(21138,111,2),(76066,115,2),(42122,117,2),(45318,121,2),(100402,124,2),(16790,127,2),(6498,131,2),(4806,1,3),(45442,7,3),(101394,10,3),(24726,13,3),(20630,19,3),(67938,23,3),(9610,25,3),(45378,30,3),(100882,33,3),(67890,35,3),(9418,37,3),(39234,42,3),(51730,45,3),(41254,49,3),(49810,52,3),(10534,56,3),(74946,61,3),(37642,63,3),(38994,66,3),(37938,69,3),(41362,72,3),(68754,75,3),(12874,77,3),(37510,83,3),(51466,86,3),(37030,90,3),(34098,93,3),(10642,96,3),(78402,101,3),(74054,103,3),(34074,105,3),(10450,108,3),(72258,113,3),(26890,115,3),(26886,121,3),(73926,126,3),(33562,128,3),(6354,131,3),(4818,1,4),(46210,7,4),(107538,10,4),(73878,13,4),(33370,15,4),(20870,19,4),(71778,23,4),(24970,25,4),(12614,30,4),(76050,35,4),(42058,37,4),(74322,40,4),(35146,42,4),(19026,45,4),(42274,49,4),(49554,52,4),(6438,56,4),(37638,63,4),(38962,66,4),(4934,1,5),(53634,7,5),(71718,11,5),(24730,13,5),(69782,19,5),(16986,21,5),(9634,25,5),(46146,30,5),(107026,33,5),(71730,35,5),(24778,37,5),(6470,42,5),(41734,49,5),(17106,52,5),(11554,56,5),(107586,61,5),(74262,64,5),(34906,66,5),(46114,69,5),(106770,72,5),(67734,75,5),(8794,77,5),(19266,82,5),(49546,86,5),(6310,90,5),(21254,97,5),(77922,101,5),(74006,103,5),(33882,105,5),(8914,108,5),(23106,113,5),(107554,117,5),(22790,121,5),(102498,125,5),(33558,128,5),(6322,131,5),(8598,1,6),(12994,6,6),(45190,12,6),(99378,15,6),(41354,18,6),(68690,21,6),(12618,23,6),(21126,29,6),(75874,33,6),(45346,35,6),(100626,38,6),(18582,41,6),(35170,45,6),(19218,48,6),(37698,52,6),(39442,55,6),(53394,58,6),(67878,62,6),(9370,64,6),(11410,69,6),(102978,74,6),(37398,77,6),(37042,80,6),(34194,83,6),(18642,86,6),(36130,90,6),(26898,93,6),(74310,98,6),(35098,100,6),(71762,103,6),(24906,105,6),(10566,110,6),(75970,115,6),(41738,117,6),(77958,121,6),(49690,123,6),(8614,127,6),(13506,132,6),(9034,1,7),(26946,6,7),(75846,11,7),(41242,13,7),(67794,16,7),(70214,19,7),(18714,21,7),(37282,25,7),(36114,28,7),(26770,31,7),(102930,35,7),(37014,38,7),(33970,41,7),(9618,44,7),(45634,49,7),(41350,53,7),(68658,56,7),(12490,58,7),(12934,64,7),(12454,69,7),(10630,75,7),(78018,80,7),(49930,82,7),(33946,86,7),(9426,89,7),(39490,94,7),(53778,97,7),(74022,101,7),(18710,103,7),(37218,107,7),(35602,110,7),(22674,113,7),(100642,117,7),(76866,120,7),(45322,122,7),(100434,125,7),(17046,128,7),(10594,132,7),(10570,1,8),(76098,6,8),(42250,8,8),(75858,11,8),(41290,13,8),(68178,16,8),(35122,18,8),(18834,21,8),(39202,25,8),(51474,28,8),(37158,32,8),(37522,35,8),(38034,38,8),(42130,41,8),(74898,44,8),(37450,46,8),(37458,49,8),(24966,53,8),(12486,58,8),(12678,64,8)]
def Ω7 : List (Nat × Nat × Nat) := [(1227,0,0),(22547,11,0),(37907,32,0),(13379,40,0),(34915,45,0),(33955,61,0),(10507,76,0),(12427,92,0),(4451,97,0),(16715,105,0),(39171,120,0),(16595,126,0),(1235,0,1),(38931,11,1),(37955,32,1),(4515,35,1),(35875,45,1),(35083,54,1),(33931,83,1),(11331,85,1),(8587,92,1),(4427,105,1),(22787,120,1),(16587,126,1),(2259,0,2),(38947,11,2),(6435,35,2),(18627,41,2),(2379,54,2),(38019,83,2),(9411,85,2),(6291,96,2),(22659,120,2),(8395,126,2),(2403,0,3),(12363,12,3),(10315,18,3),(20627,48,3),(5267,55,3),(18755,82,3),(18515,89,3),(37027,102,3),(13443,120,3),(36963,125,3),(36939,12,4),(10435,18,4),(6307,29,4),(3219,55,4),(18819,62,4),(2467,0,5),(35859,10,5),(34891,18,5),(3235,41,5),(20867,48,5),(37131,63,5),(33867,74,5),(3155,89,5),(10627,96,5),(37003,102,5),(11395,120,5),(16779,127,5),(4299,0,6),(22595,11,6),(10563,28,6),(9291,40,6),(33939,61,6),(18699,76,6),(37155,97,6),(5283,109,6),(38979,120,6),(4307,126,6),(37923,10,7),(35107,18,7),(18507,37,7),(20675,52,7),(6467,63,7),(6227,68,7),(5315,74,7),(37011,100,7),(9355,102,7),(8523,127,7),(18579,31,8),(12483,52,8),(6243,57,8),(6339,63,8)]

def Ξ2 (r : Nat) : List (Nat × Nat × Nat) :=
  match r with
  | 0 => Ω4
  | 1 => Ω5
  | 2 => Ω6
  | 3 => Ω7
  | _ => []

end P17Glue

namespace P17Glue

open Finset SimpleGraph OMA.R45

/-! Orbit step (r45-a4): an affine automorphism `x ↦ a x + b` of the Paley block moves `M` to a representative. -/

def fA (k : Nat) : Nat := [1, 2, 4, 8, 9, 13, 15, 16].getD (k / 17) 1
def fI (k : Nat) : Nat := [1, 9, 13, 15, 2, 4, 8, 16].getD (k / 17) 1
def ν4 (k x : Nat) : Nat := (fA k * x + k % 17) % 17
def θ5 (k v : Nat) : Nat := if v < 7 then v else 7 + ν4 k (v - 7)
def τ9 (k v : Nat) : Nat := if v < 7 then v else 7 + (fI k * (v - 7 + 17 - k % 17)) % 17

def ν8 : Bool :=
  (List.range 136).all (fun k =>
    (List.range 24).all (fun v =>
      decide (θ5 k v < 24) && decide (τ9 k v < 24) && (τ9 k (θ5 k v) == v) && (θ5 k (τ9 k v) == v)) &&
    (List.range 17).all (fun x => decide (ν4 k x < 17) &&
      (List.range 17).all (fun y => ν (ν4 k x) (ν4 k y) == ν x y)))

def ν5 : ν8 = true := by decide +kernel

theorem ψ0 (k : Nat) (hk : k < 136) (v : Nat) (hv : v < 24) :
    θ5 k v < 24 ∧ τ9 k v < 24 ∧ τ9 k (θ5 k v) = v ∧ θ5 k (τ9 k v) = v := by
  have h := ν5
  simp only [ν8, List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := (h k hk).1 v hv
  exact ⟨h1, h2, h3, h4⟩

theorem α00 (k : Nat) (hk : k < 136) (x : Nat) (hx : x < 17) :
    ν4 k x < 17 ∧ ∀ y, y < 17 → ν (ν4 k x) (ν4 k y) = ν x y := by
  have h := ν5
  simp only [ν8, List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at h
  exact (h k hk).2 x hx

def κ6 (k : Nat) (hk : k < 136) : Equiv.Perm (Fin 24) where
  toFun v := ⟨θ5 k v.val, (ψ0 k hk v.val v.isLt).1⟩
  invFun v := ⟨τ9 k v.val, (ψ0 k hk v.val v.isLt).2.1⟩
  left_inv v := Fin.ext (ψ0 k hk v.val v.isLt).2.2.1
  right_inv v := Fin.ext (ψ0 k hk v.val v.isLt).2.2.2

theorem υ (k : Nat) (hk : k < 136) (v : Fin 24) : (κ6 k hk v).val = θ5 k v.val := rfl

theorem ξ9 (k v : Nat) (hv : v < 7) : θ5 k v = v := by simp [θ5, hv]
theorem ε2 (k v : Nat) (hv : 7 ≤ v) : θ5 k v = 7 + ν4 k (v - 7) := by
  simp [θ5, show ¬ v < 7 by omega]

theorem ο0 {G : SimpleGraph (Fin 24)} {M : Finset (Fin 24)} (H : Hyp G M)
    (k : Nat) (hk : k < 136) :
    Hyp (G.comap (κ6 k hk)) (M.map (κ6 k hk).symm.toEmbedding) := by
  apply ρ6 H (κ6 k hk)
  · exact Fin.ext (by rw [υ]; rfl)
  · intro v
    rw [υ]
    by_cases hv : v.val < 7
    · rw [ξ9 k _ hv]
    · rw [ε2 k _ (by omega)]; omega
  · intro v
    rw [υ]
    by_cases hv : v.val < 7
    · rw [ξ9 k _ hv]
    · rw [ε2 k _ (by omega)]; omega
  · intro v
    rw [υ]
    by_cases hv : v.val < 7
    · rw [ξ9 k _ hv]
    · rw [ε2 k _ (by omega)]; omega
  · intro v w hv hw
    rw [υ, υ, ε2 k _ hv, ε2 k _ hw]
    simp only [Nat.add_sub_cancel_left]
    exact (α00 k hk (v.val - 7) (by omega)).2 (w.val - 7) (by omega)

/-! The mask of `M`. -/

noncomputable def θ (M : Finset (Fin 24)) : Nat := ∑ i ∈ M.image (fun v => v.val - 7), 2 ^ i

theorem Ω (M : Finset (Fin 24)) (i : Nat) :
    (θ M).testBit i = true ↔ i ∈ M.image (fun v => v.val - 7) := by
  rw [← Nat.mem_bitIndices, ← List.mem_toFinset, θ, Finset.toFinset_bitIndices_sum_two_pow]

theorem Δ {M : Finset (Fin 24)} (hM : ∀ v ∈ M, 7 ≤ v.val) (v : Fin 24) (hv : 7 ≤ v.val) :
    v ∈ M ↔ (θ M).testBit (v.val - 7) = true := by
  rw [Ω]
  constructor
  · intro h; exact Finset.mem_image.mpr ⟨v, h, rfl⟩
  · intro h
    obtain ⟨w, hw, hwv⟩ := Finset.mem_image.mp h
    have := hM w hw
    have : w = v := Fin.ext (by omega)
    exact this ▸ hw

theorem ο1 {M : Finset (Fin 24)} (i : Nat) (h : (θ M).testBit i = true) : i < 17 := by
  rw [Ω] at h
  obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp h
  have := w.isLt
  omega

/-! The decided case split over all masks. -/


def υ0 (m : Nat) : Bool :=
  match (Ξ2 (m % 4)).find? (fun e => e.1 == m) with
  | some e => decide (e.2.1 < 136) && decide (e.2.2 < 9) &&
      (List.range 17).all (fun x => m.testBit (ν4 e.2.1 x) == (τ0.getD e.2.2 0).testBit x)
  | none => false

def ψ7 (a0 a1 a2 a3 a4 a5 : Nat) : Nat := 2 ^ a0 + 2 ^ a1 + 2 ^ a2 + 2 ^ a3 + 2 ^ a4 + 2 ^ a5

/-- `x` closes a Paley triangle with two elements of `l`. -/
def θ0 (l : List Nat) (x : Nat) : Bool := l.any (fun y => l.any (fun z => ν y z && ν y x && ν z x))

theorem υ1 {l : List Nat} {x : Nat} (h : θ0 l x = true) :
    ∃ y ∈ l, ∃ z ∈ l, ν y z = true ∧ ν y x = true ∧ ν z x = true := by
  obtain ⟨y, hy, h1⟩ := List.any_eq_true.mp h
  obtain ⟨z, hz, h2⟩ := List.any_eq_true.mp h1
  simp only [Bool.and_eq_true] at h2
  exact ⟨y, hy, z, hz, h2.1.1, h2.1.2, h2.2⟩

/-- `x` has two neighbours `y < z` in `l`. -/
def Ω8 (l : List Nat) (x : Nat) : Bool := l.any (fun y => l.any (fun z => decide (y < z) && ν x y && ν x z))

/-- Every element of `l` has two neighbours in `l`. -/
def ο2 (l : List Nat) : Bool := l.all (Ω8 l)

/-- `l` contains a 4-cycle `a b c d` (`a ≠ c`, `b ≠ d`). -/
def Θ2 (l : List Nat) : Bool :=
  l.any fun a => l.any fun b => ν a b && (l.any fun c => !(a == c) && (ν b c &&
    (l.any fun d => !(b == d) && (ν c d && ν d a))))

/-- The group of this part. -/
def Γ8 (l : List Nat) : Bool := !(ο2 l) && !(Θ2 l)

def υ2 (l : List Nat) (m : Nat) : Bool := !(Γ8 l) || υ0 m

theorem θ1 {G : SimpleGraph (Fin 24)} {M : Finset (Fin 24)} (H : Hyp G M) {l : List Nat}
    (hbits : ∀ x ∈ l, (θ M).testBit x = true) {x : Nat} (hx : x ∈ l) :
    ∃ X : Fin 24, X ∈ M ∧ X.val = 7 + x := by
  have lx : x < 17 := ο1 x (hbits x hx)
  refine ⟨⟨7 + x, by omega⟩, (Δ H.hM _ (by simp)).mpr (by simpa using hbits x hx), rfl⟩

theorem Ξ3 {G : SimpleGraph (Fin 24)} {M : Finset (Fin 24)} (H : Hyp G M) {l : List Nat}
    (hconv : ∀ i, (θ M).testBit i = true → i ∈ l) {v : Fin 24} (hv : v ∈ M) : v.val - 7 ∈ l :=
  hconv _ ((Δ H.hM v (H.hM v hv)).mp hv)

theorem Θ3 {G : SimpleGraph (Fin 24)} {M : Finset (Fin 24)} (H : Hyp G M) {v w : Fin 24}
    (hv : v ∈ M) (hw : w ∈ M) : G.Adj v w ↔ ν (v.val - 7) (w.val - 7) = true :=
  H.hb v w (H.hM v hv) (H.hM w hw)

theorem α0 {G : SimpleGraph (Fin 24)} {M : Finset (Fin 24)} (H : Hyp G M) {v w : Fin 24}
    {x y : Nat} (hv : v ∈ M) (hw : w ∈ M) (ε : v.val = 7 + x) (ew : w.val = 7 + y)
    (h : ν x y = true) : G.Adj v w := by
  rw [Θ3 H hv hw, ε, ew]; simpa using h

theorem κ0 {v w : Fin 24} {x y : Nat} (ε : v.val = 7 + x) (ew : w.val = 7 + y) (h : x ≠ y) :
    v ≠ w := fun hvw => h (by have := congrArg Fin.val hvw; omega)

/-- Increasing 6-tuples with smallest element `a0`, pruned at the first Paley triangle. -/
def ψ (a0 : Nat) : Bool :=
  (List.range' (a0 + 1) (16 - a0)).all fun a1 =>
  (List.range' (a1 + 1) (16 - a1)).all fun a2 => θ0 [a0, a1] a2 ||
  (List.range' (a2 + 1) (16 - a2)).all fun a3 => θ0 [a0, a1, a2] a3 ||
  (List.range' (a3 + 1) (16 - a3)).all fun a4 => θ0 [a0, a1, a2, a3] a4 ||
  (List.range' (a4 + 1) (16 - a4)).all fun a5 => θ0 [a0, a1, a2, a3, a4] a5 ||
    υ2 [a0, a1, a2, a3, a4, a5] (ψ7 a0 a1 a2 a3 a4 a5)

def Ξ4 : ψ 0 = true := by decide +kernel
def Ξ5 : ψ 1 = true := by decide +kernel
def Ξ6 : ψ 2 = true := by decide +kernel
def Ξ7 : ψ 3 = true := by decide +kernel
def Ξ8 : ψ 4 = true := by decide +kernel
def Ξ9 : ψ 5 = true := by decide +kernel
def Φ0 : ψ 6 = true := by decide +kernel
def Φ1 : ψ 7 = true := by decide +kernel
def Φ2 : ψ 8 = true := by decide +kernel
def Φ3 : ψ 9 = true := by decide +kernel
def Φ4 : ψ 10 = true := by decide +kernel
def Φ5 : ψ 11 = true := by decide +kernel
def Φ6 : ψ 12 = true := by decide +kernel
def Φ7 : ψ 13 = true := by decide +kernel
def Φ8 : ψ 14 = true := by decide +kernel
def Φ9 : ψ 15 = true := by decide +kernel
def Ψ0 : ψ 16 = true := by decide +kernel

theorem Γ9 (a0 : Nat) (h : a0 < 17) : ψ a0 = true := by
  interval_cases a0
  exacts [Ξ4, Ξ5, Ξ6, Ξ7, Ξ8, Ξ9, Φ0, Φ1, Φ2, Φ3, Φ4, Φ5, Φ6, Φ7, Φ8, Φ9, Ψ0]

theorem ψ1 (P : Nat → Prop)
    (hP : ∀ x y z, P x → P y → P z → ν x y = true → ν x z = true → ν y z = true → False)
    (a0 a1 a2 a3 a4 a5 : Nat) (h1 : a0 < a1) (h2 : a1 < a2) (h3 : a2 < a3)
    (h4 : a3 < a4) (h5 : a4 < a5) (h6 : a5 < 17)
    (p0 : P a0) (p1 : P a1) (p2 : P a2) (p3 : P a3) (p4 : P a4) (p5 : P a5) :
    υ2 [a0, a1, a2, a3, a4, a5] (ψ7 a0 a1 a2 a3 a4 a5) = true := by
  have tri : ∀ (l : List Nat) (x : Nat), (∀ y ∈ l, P y) → P x → θ0 l x = true → False := by
    intro l x hl hx ht
    obtain ⟨y, hy, z, hz, hyz, hyx, hzx⟩ := υ1 ht
    exact hP y z x (hl y hy) (hl z hz) hx hyz hyx hzx
  have h := Γ9 a0 (by omega)
  simp only [ψ, List.all_eq_true, List.mem_range'_1, Bool.or_eq_true] at h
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

theorem ψ2 {M : Finset (Fin 24)} (hM : ∀ v ∈ M, 7 ≤ v.val) (hc : M.card = 6) :
    ∃ a0 a1 a2 a3 a4 a5 : Nat, a0 < a1 ∧ a1 < a2 ∧ a2 < a3 ∧ a3 < a4 ∧ a4 < a5 ∧
      a5 < 17 ∧ θ M = ψ7 a0 a1 a2 a3 a4 a5 ∧
      (∀ x ∈ [a0, a1, a2, a3, a4, a5], (θ M).testBit x = true) ∧
      (∀ i, (θ M).testBit i = true → i ∈ [a0, a1, a2, a3, a4, a5]) := by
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
  have hmask : θ M = ((N.sort).map (fun i => 2 ^ i)).sum := by
    rw [← List.sum_toFinset _ hpw.nodup, ht]
    rfl
  have hmem : ∀ i ∈ N.sort, i < 17 := fun i hi => hlt i ((Finset.mem_sort _).mp hi)
  have hbit : ∀ i ∈ N.sort, (θ M).testBit i = true :=
    fun i hi => (Ω M i).mpr ((Finset.mem_sort _).mp hi)
  have hconv : ∀ i, (θ M).testBit i = true → i ∈ N.sort :=
    fun i h => (Finset.mem_sort _).mpr ((Ω M i).mp h)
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
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ψ7]
    ring

/-- Some affine automorphism maps `M` to a representative. -/
theorem ψ3 {G : SimpleGraph (Fin 24)} {M : Finset (Fin 24)} (H : Hyp G M)
    (hsplit : ¬ (∀ x ∈ M, ∃ y ∈ M, ∃ z ∈ M, y ≠ z ∧ G.Adj x y ∧ G.Adj x z)) (hsplit2 : ¬ (∃ a ∈ M, ∃ b ∈ M, ∃ c ∈ M, ∃ d ∈ M, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a)) :
    ∃ k, ∃ hk : k < 136, ∃ j, j < 9 ∧
      ∀ x, x < 17 → (θ M).testBit (ν4 k x) = (τ0.getD j 0).testBit x := by
  obtain ⟨a0, a1, a2, a3, a4, a5, h1, h2, h3, h4, h5, h6, hm, hbits, hconv⟩ := ψ2 H.hM H.hc
  have hP : ∀ x y z, (θ M).testBit x = true → (θ M).testBit y = true →
      (θ M).testBit z = true → ν x y = true → ν x z = true → ν y z = true → False := by
    intro x y z hx hy hz pxy pxz pyz
    have lx := ο1 x hx; have ly := ο1 y hy; have lz := ο1 z hz
    let X : Fin 24 := ⟨7 + x, by omega⟩
    let Y : Fin 24 := ⟨7 + y, by omega⟩
    let Z : Fin 24 := ⟨7 + z, by omega⟩
    have mX : X ∈ M := (Δ H.hM X (by simp [X])).mpr (by simpa [X] using hx)
    have mY : Y ∈ M := (Δ H.hM Y (by simp [Y])).mpr (by simpa [Y] using hy)
    have mZ : Z ∈ M := (Δ H.hM Z (by simp [Z])).mpr (by simpa [Z] using hz)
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
  have ho := ψ1 (fun x => (θ M).testBit x = true) hP a0 a1 a2 a3 a4 a5
    h1 h2 h3 h4 h5 h6 (hbits a0 (by simp)) (hbits a1 (by simp)) (hbits a2 (by simp))
    (hbits a3 (by simp)) (hbits a4 (by simp)) (hbits a5 (by simp))
  have hg1 : ο2 [a0, a1, a2, a3, a4, a5] = false := by
    rcases hsp : ο2 [a0, a1, a2, a3, a4, a5] with _ | _
    · rfl
    · exfalso
      apply hsplit
      intro x hx
      have xl := Ξ3 H hconv hx
      unfold ο2 at hsp
      have hnb := (List.all_eq_true.mp hsp) (x.val - 7) xl
      unfold Ω8 at hnb
      obtain ⟨y, hy, h1⟩ := List.any_eq_true.mp hnb
      obtain ⟨z, hz, h2⟩ := List.any_eq_true.mp h1
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      obtain ⟨⟨hyz, pxy⟩, pxz⟩ := h2
      obtain ⟨Y, mY, eY⟩ := θ1 H hbits hy
      obtain ⟨Z, mZ, eZ⟩ := θ1 H hbits hz
      have ex : x.val = 7 + (x.val - 7) := by have := H.hM x hx; omega
      exact ⟨Y, mY, Z, mZ, κ0 eY eZ (by omega), α0 H hx mY ex eY pxy,
        α0 H hx mZ ex eZ pxz⟩
  have hg2 : Θ2 [a0, a1, a2, a3, a4, a5] = false := by
    rcases hc : Θ2 [a0, a1, a2, a3, a4, a5] with _ | _
    · rfl
    · exfalso
      apply hsplit2
      simp only [Θ2, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at hc
      obtain ⟨a, ha, b, hb, pab, c, hc', hac, pbc, d, hd, hbd, pcd, pda⟩ := hc
      obtain ⟨A, mA, eA⟩ := θ1 H hbits ha
      obtain ⟨B, mB, eB⟩ := θ1 H hbits hb
      obtain ⟨C, mC, eC⟩ := θ1 H hbits hc'
      obtain ⟨D, mD, eD⟩ := θ1 H hbits hd
      exact ⟨A, mA, B, mB, C, mC, D, mD, κ0 eA eC hac, κ0 eB eD hbd,
        α0 H mA mB eA eB pab, α0 H mB mC eB eC pbc, α0 H mC mD eC eD pcd,
        α0 H mD mA eD eA pda⟩
  have hgrp : Γ8 [a0, a1, a2, a3, a4, a5] = true := by
    simp [Γ8, hg1, hg2]
  have hside : υ0 (ψ7 a0 a1 a2 a3 a4 a5) = true := by
    unfold υ2 at ho
    simp only [Bool.or_eq_true] at ho
    rcases ho with hs | hs
    · simp [hgrp] at hs
    · exact hs
  rw [← hm] at hside
  unfold υ0 at hside
  split at hside
  · rename_i e _
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, beq_iff_eq] at hside
    exact ⟨e.2.1, hside.1.1, e.2.2, hside.1.2, hside.2⟩
  · cases hside

/-- After the orbit step `M` is exactly the representative `r`. -/
theorem ψ4 {G : SimpleGraph (Fin 24)} {M : Finset (Fin 24)} (H : Hyp G M)
    (hsplit : ¬ (∀ x ∈ M, ∃ y ∈ M, ∃ z ∈ M, y ≠ z ∧ G.Adj x y ∧ G.Adj x z)) (hsplit2 : ¬ (∃ a ∈ M, ∃ b ∈ M, ∃ c ∈ M, ∃ d ∈ M, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a)) :
    ∃ j, j < 9 ∧ ∃ G' M', Hyp G' M' ∧
      ∀ v : Fin 24, v ∈ M' ↔ 7 ≤ v.val ∧ (τ0.getD j 0).testBit (v.val - 7) = true := by
  obtain ⟨k, hk, j, hj, hfix⟩ := ψ3 H hsplit hsplit2
  refine ⟨j, hj, _, _, ο0 H k hk, ?_⟩
  intro v
  rw [Finset.mem_map_equiv, Equiv.symm_symm]
  by_cases hv : 7 ≤ v.val
  · have h7 : 7 ≤ (κ6 k hk v).val := by rw [υ, ε2 k _ hv]; omega
    rw [Δ H.hM _ h7, υ, ε2 k _ hv, Nat.add_sub_cancel_left,
      hfix (v.val - 7) (by omega)]
    simp [hv]
  · have hlo : κ6 k hk v = v := Fin.ext (by rw [υ, ξ9 k _ (by omega)])
    rw [hlo]
    constructor
    · intro h; exact absurd (H.hM _ h) hv
    · intro h; exact absurd h.1 hv


end P17Glue

namespace P17Glue

open Finset SimpleGraph OMA.R45

theorem α6 (m : Nat)
    (htm : ∀ v, v < 24 → (Tm m).testBit v = true → v < 4 ∨ (7 ≤ v ∧ m.testBit (v - 7) = true))
    (hrm : ∀ v, v < 24 → (Rm m).testBit v = true → 4 ≤ v ∧ ¬ (7 ≤ v ∧ m.testBit (v - 7) = true))
    {G : SimpleGraph (Fin 24)} {M : Finset (Fin 24)} (H : Hyp G M)
    (hrep : ∀ v : Fin 24, v ∈ M ↔ 7 ≤ v.val ∧ m.testBit (v.val - 7) = true)
    (hs : ο G 1 2 ∧ ο G 2 3 ∧ ο G 4 5 ∧ ο G 5 6)
    (d3 d4r d4k d5 : List Nat) (hd : Γ m d3 d4r d4k d5 = true) {steps fuel fm : Nat}
    {chunks : List Nat}
    (cert : η 12 12 4095 255 steps fuel (ξ fm d3 d4r d4k d5) (τ d3 d4r d4k d5)
      chunks = true) : False := by
  have memT : ∀ v : Fin 24, (Tm m).testBit v.val = true → v.val < 4 ∨ v ∈ M := by
    intro v hv
    rcases htm v.val v.isLt hv with h | h
    · exact Or.inl h
    · exact Or.inr ((hrep v).mpr h)
  apply Ω9 m d3 d4r d4k d5 G H.hK H.hI H.h0 (ψ5 H.hb) _ _ hs hd cert
  · intro S hS
    apply H.tri S
    intro v hv
    exact memT v (hS v hv)
  · intro S hS
    apply H.ind S
    intro v hv
    obtain ⟨h3, hn⟩ := hrm v.val v.isLt (hS v hv)
    exact ⟨h3, fun hm => hn ((hrep v).mp hm)⟩


-- params: depth 12 tokBits 12 tokMask 4095 perChunkM1 255 steps 338 chainFuel 114 nfixed 1179
def ο3 : Nat := 0x80028082b000000000000000000000000000000000000000000000000000000000050101e000000000000000000000000000000000000000000000000000000000000022c00000000000000000000000000000000000000000000000000000000000000080003fffffffffffffffffffffffffff7f7fffff
def ε3 : List Nat := [0x7,0xb,0xd,0x182,0x184,0x504,0x20104,0x4404,0x6004,0x22004,0x188,0x508,0x20108,0x4408,0x6008,0x22008]
def γ6 : List Nat := [0x40830,0x400830,0x81030,0x48030,0x108030,0x408030,0x480030,0x900030,0x40850,0x400850,0x800850,0x801050,0x108050,0x90050,0x480050,0x900050,0x9210,0x81210,0x801210,0x108210,0x90210,0x210210,0x810210,0x900210,0x210810,0x410810,0x810810,0x240810,0x840810,0x49010,0x409010,0x841010,0x481010,0x248010,0x490010,0x80260,0x100260,0x40860,0x400860,0x800860,0x41060,0x801060,0x408060,0x240060,0x840060,0x900060,0x9220,0x81220,0x108220,0x208220,0x90220,0x210220,0x810220,0x900220,0x210820,0x410820,0x810820,0x240820,0x840820,0x49020,0x409020,0x841020,0x481020,0x248020,0x490020,0x9240,0x81240,0x801240,0x108240,0x90240,0x810240,0x900240,0x210840,0x410840,0x240840,0x840840,0x49040,0x409040,0x841040,0x481040,0x248040,0x490040]
def γ7 : List Nat := [0x35,0x55,0x65,0x39,0x59,0x69,0x71,0xa042,0x294,0x10094,0x800094,0x20214,0x1414,0x800414,0x201014,0x30014,0x220014,0xa24,0x100824,0x5024,0xc024,0x404024,0x100884,0x500084,0x80c04,0x180804,0xc04004,0xa8004,0xe0004,0x2a0004,0x1c0004,0x298,0x10098,0x800098,0x20218,0x1418,0xa018,0x30018,0x220018,0xc0018,0x328,0x10128,0x200128,0x100828,0x5028,0x202028,0x50028,0x500028,0x2248,0x100848,0xa048,0x88048,0xc0048,0x500048,0x100888,0x18088,0x110088,0x500088,0x2a08,0xc0408,0x3808,0x101808,0x180808,0x203008,0x15008,0x444008,0xc04008,0xa8008,0x150008,0xe0008,0x1c0008,0x540008,0x380008,0x2b0,0x100b0,0x8000b0,0x10130,0xa30,0x20230,0x40230,0x400230,0x1830,0x11030,0x201030,0x18030,0x50030,0xa00030,0xa50,0x2250,0x20250,0x40250,0x400250,0x8850,0x100850,0x11050,0x201050,0x18050,0x808050,0x50050,0xc0050,0xa00050,0x10190,0xa90,0x400290,0x8890,0x100890,0x18090,0x808090,0x110090,0xc00090,0x20310,0x800510,0x11110,0x201110,0x30110,0x220110,0xa00110,0xe10,0x40610,0x2a10,0x402210,0x60210,0x440210,0x1c10,0xc0410,0x3810,0x101810,0xa810,0x88810,0x180810,0x203010,0x15010,0x111010,0x1c010,0x80c010,0x54010,0xc04010,0x38010,0x888010,0x70010,0x150010,0xe0010,0x2a0010,0x1c0010,0x540010,0x380010,0xa80010,0x700010,0xe00010,0x360,0x660,0xa60,0x2260,0x20260,0x40260,0x1860,0x8860,0x80860,0x100860,0x11060,0x18060,0x808060,0x50060,0xa00060,0xc00060,0x101a0,0xaa0,0x4002a0,0x88a0,0x1008a0,0x8080a0,0x720,0x20320,0x800520,0x11120,0x201120,0xa00120,0xe20,0x40620,0x2a20,0x22220,0x402220,0x60220,0x440220,0x1c20,0x80c20,0x804420,0xc0420,0x880420,0x3820,0x101820,0xa820,0x88820,0x180820,0x203020,0x15020,0x111020,0x301020,0xe020,0x406020,0x222020,0x602020,0x1c020,0x80c020,0x54020,0x444020,0xc04020,0x38020,0x888020,0x70020,0x150020,0xe0020,0x2a0020,0x1c0020,0x540020,0x380020,0xa80020,0x700020,0xe00020,0x5000c0,0x740,0x20340,0x800540,0x11140,0xe40,0x40640,0x2a40,0x22240,0x402240,0x60240,0x440240,0x1c40,0x80c40,0x44440,0x804440,0xc0440,0x880440,0x3840,0x101840,0xa840,0x88840,0x7040,0x203040,0x15040,0x111040,0x301040,0xe040,0x406040,0x2a040,0x1c040,0x80c040,0x54040,0x444040,0xc04040,0x38040,0xa8040,0x888040,0x70040,0x150040,0xe0040,0x2a0040,0x1c0040,0x540040,0xa80040,0x700040,0xe00040]
def ε4 : List Nat := [0x14e,0x210e,0x810e,0x4cc,0x10cc,0x414c,0x10014c,0x40014c,0x248c,0x2048c,0x4210c,0x8210c,0x8410c,0x920c,0x20820c,0x9020c,0x21020c,0x81020c,0x9200c,0x4914,0x42114,0x82114,0x102114,0x84114,0x104114,0x4164,0x204a4,0x820a4,0x840a4,0x12424,0x102424,0x821024,0x842024,0x204c4,0x4944,0x400944,0x82144,0x102144,0x104144,0x120444,0x420444,0x821044,0x92044,0x902044,0x4b8,0x42038,0x82038,0x84038,0x20498,0x42098,0x82098,0x24098,0x4918,0x42118,0x82118,0x102118,0x84118,0x104118,0x48118,0x102418,0x120418,0x24818,0x420818,0x124018,0x40e8,0x4168,0x24a8,0x204a8,0x210a8,0x420a8,0x820a8,0x240a8,0x840a8,0x2400a8,0x4928,0x42128,0x82128,0x102128,0x84128,0x104128,0x48128,0x12428,0x120428,0x24828,0x92028,0x124028,0x24c8,0x204c8,0x210c8,0x240c8,0x840c8,0x4948,0x400948,0x42148,0x82148,0x102148,0x104148,0x12448,0x120448,0x420448,0x24848,0x820848,0x124048,0x4f0,0x24b0,0x204b0,0x410b0,0x420b0,0x820b0,0x240b0,0x840b0,0x4930,0x400930,0x42130,0x82130,0x102130,0x104130,0x480130,0x102430,0x120430,0x124030,0x24d0,0x204d0,0x2004d0,0x420d0,0x820d0,0x240d0,0x840d0,0x2040d0,0x42150,0x82150,0x102150,0x84150,0x104150,0x420450,0x24850,0x124050,0x24e0,0x204e0,0x2004e0,0x210e0,0x420e0,0x820e0,0x240e0,0x840e0,0x2040e0,0x4960,0x104160,0x102460]
def ν9 : List Nat := [
0x7a07800505304e01117018b1970920d218d18227a1cf0e91b627517209328027a00003302c01603503402b04a04302502e02d00305404e01727a18c0c517109328127a00008207b03a03c0360100140120090eb2781b619600007106c02705803f05605202806505e03a07406d0460670660591960ca18f1870cc0d119419400007305807607506706505e03a1931960cc19600008407c07b05205100f0de0da0d81f10da00007902508007b02705904505205100f07407104a08207c03b07306a0382a40e50e91c41c10f10ee1ba2a400008407b07c05205100f0c00bb0bc1f10bc00007c00d08002508407904f0560520280c30c70c81870c700008408205603f05905804c07407104a0de0dd20520810220500005202805805603f08207c03b1c71d50ee2a400005202805805603f08207c03b18718f0d02a300002807006d02008207c03b02b03806506203e1a20ed0ee1a319d1012a200006d04607407104a0280ef0f11a20a20000880890a30a30000870890a20870000870880a10a1,
0x1900805404e01705905104522022511c22500001801900804804201704504400a0a823622022411b23600007a08a08808c00e08107c03111010410f23623600007406c04904501f0b70b21c327a00005304e01106f06e01b01401200906c0920931932801ca1b60b21ca00008608507606506203e02101f01403900604003802e16909216b1970d21821961b51b927a16b00004f01e06506203e05501401200908507805b05304e01102202101b18716b0c40d20b517a1770931932801c916b00008307f04902101f01406d04607407104a00f00e00a03503402b03900604003802e02f02c00418d1820d10d319617e18c1b51b927616b00000900201f01c00705504f01e16916b0c416900002e00303502406405b02d06305c0251711751760c617100005404e01709328119300007f07e02207006d02006506203e02a02801a08508306607407104a1890cf0d21861950d318700007706807e06f08608507606506203e08307f04902101f03f03d02a08007b027014012009013010004,
0x10c08d10d10b22a0a411611711823011923820f10710823b13f13513311321a21b14220f00002d04704201102104b04903401d0a30870a12661260ad20e20d21810a14620f20f00004e0690a307506804d03c03701102f00403102c00b00e14721321421f13c24226426512612600000100502f02c0040ab0ac26414700005603f05905804c04a0470290a314714921f21f00001b03202c01603001905705403305104d0070af0b026627127313926600008a08b08908c03210710823b0b013f13f00003c04704c23a23b13723b00001b02101203303001902001e00d0a301501400f0af13513324a21a13f13f00004704106f06c0690080090130100a303208b08908c02f02c00422808e11808f2301140900912152100b010825023500000100502f02c00408b08808c2360a50a622722e10522e00008a08808c05705002c00407206b02f07506804d23622410423422e23511a23600004801704704201101b2252242220a922400001b03c03705304e01105905804c2250a9221223121225,
0x8801800e01900805404e04504400a05104d00701b0480420170a308a08908c04c04903e03701d0f819819a0fa0fc0ba2041fe1e41611000fe22e0a70aa22410411f0a810f22f23311b11908e08f2110af26621910713713624723300001700b0a301802a02801a02902601323b2122110ae12f14325e21100006606404903404c04b04005905104505401704e01105305001301a00906f02d20f12011e11f07d11c23323222b11611411813523b2140ad14711f00004e03c0370110690a307507305821321721414a21400008a08b08908c10710823b23b00002101202000d06205c01e0a306005f01526613513321a21b14213500001901706c06900808607e06f08207d03c22f23011d11822d07d00001900805404e01705104d0070470410090130100a303208b08908c02f02c00420f22f23311922808e11408f0900912152100b010825020f00002307700202902601300101a02206f06c06900805104d00708407d05308a08b08908c02101206402000d06205c01e0a306005f015235,
0x7305807407104a1d51d81d90f11d500007306a03805905804c07409209309a09b1ca1ba1d80b70b700006c03a06e06a01207507305808608407904f19f0b20b11b81d91a70e615f00004704101005100901f05504f01e16c28a16015a15f0c416000005104d00716c16916c00006505e08207b03a07608507805b06c06a03807507305808608407904f1940cc0cd1971771b21a119f0b21ba1d91a70e61a100005905804c04403905304e0110130100041a11d81be2802960920941a100004201104704101027f29b0920941a100003a03c03701106503b05f05b00c0b127e19f0dc0d91b21b200005100901f05504f01e1a119a19f0e119f00005100f05602806705f05206305e0271f11f71f80f91f700007c00d08002508407904f0560520280f40f70f81f70f700005100f05605202807106c0272052332081f11f70fa23300008207c03b07406d04605905804c0ff10020820800008407904f00300907102708207b03a06c04003503f03d02a03903800602807404607006d02002d032,
0x1ad1d329d1a700008b08a08c03c03601004804201707306a03808608407904f19f10928929109f1ba1a70e619f00007106c02702802307406d04604c0440390e815514d0ef09a09c1be09f09f00008207b06505e03a0850d919f0eb0ea1590d900006503b05f0dc0d91560d900005905104904501f03c03601005504f01e00916c1601841832890c415a16000007404607006d02008307f0492081000fe20320800006804d07305807607506708207c03b05e03a06506203e08307f08607e06f02101404604300d00a00605905104904501f03c03601005504f01e0091de20920b0ff0fb1012032001f20f31e30b715f16c1841832890c415a0b700006505e08207b03a0850830660cc0cd19515f00006505e08207b08607608507805b07407104a03a03b01501400f1601940cc0cd1a11971771870d315f0b70b10d91c00b700002b01c05502202101b06a01207606e06005404e01706305c02506105a0160240230010b716d1d50b527a1c91b81cc2810e429e1a80b700005603f05904c075,
0x26e10713109f0ae13825f2440ab12b12c12d21622408f10410310c10d10b21d11122c0aa12023128f00000100502d02f02c0040a30a50a60a721621600005107507206c03013413824b13800002d03c03704704201104c04b0400ad24224314813100002d03c03704704201104c04b0402470ad26a26b14826e00008a08908b01801000402902601300102b02301c03f03e03701d13b1062670ae26326e0ab13a13124724700005002f05705403301813b25f2620ae13b00001801000402902601305604d02324d0ae26326e13b13b00001603303001905104d00724d26013924d00001b03208a08908b01605705403303001905104d0070af0b009f26710624d2622601390dc00003001905705403304d00705905104504804101624a24c13914126726700008a08908c03001905705403305110724a24c13409f00005501e08407904f07e02207701c08307f0490480410160e10e61ce1ad1d329d1ad00006a03807306f03d05501e08407904f07701c08307f0490480410161ba1d00e10e6,
0x1b61f02a11e11df1e42910fb0fc1671f000008407904f04600d04a04302507a0780050280480420170f80f30f61e11612911e100002f02c00405305001302e01203403202105504f01e2972a11e61fb0f52a100002f02c00405305001303202e01202101f01501400f02001e00d1ea2972a11e61f21f00f21f000000900600f00e00a04604300d1e31ea0f31ea00006804d07305807506707c03b06203e08307f04907e06f02101f04300d00a06505e08207b03a08607608507805b06d04607407104a03900604003802e0130100040140120091f72081de20920b0b70ff0fb1012032001f20f31e31601940cc0cd15f1971771870d10d30d91d519f1a71ad1b51b928f09209329609a09e1b628f00001c05504f01e02c01301005d05a00402d03503402b01401200908507106c02702e03f03d02a08901805705002f05304e00100302405b08c08a08808b02307700206305c0250a305f08107c03103206606404b04704201116d0c414c2972962981e02011b615615928f0e809e15c1cf0dc,
0x5403305904505104d00704804101624a24c12e14113925525500000103c03704704201104c2360ab24224313723600001300403c03604704101004c04403923624b24f25225313e23600005107507206c03012e13224b24b00005705403304e01105305008c08a08808b02303201702902601301824c2440ae21624822408f23610410310c0aa22622a0a823600008408506506203e07f07e02204904501f03302c01603503402b04a04302502e02d00305404e0170de1590f01ce1c329c1d20e31af09a2a01ce00008407905504f01e08307f0490f80f52031b600004600d04a04302502400c0280480420171f00bf0df0f30f61e21612911f000006e01207306a03803c0360101e71e929a0df00001200901500f02101f01402001e00d1b61c01c20df1c200006d04607104a0740281001020bf1610bf00000500303903800604804201706505e08207b03a0851ea1e11df1e42910fb0fc16716700004002e01401200900500303903800604804201706505e08207b03a0851d51ad1b51b9,
0x4c04403908207b03a1c21f01b61bc1b42701eb1ef1ee0fc27000001301000406e06a01401200903802e03f03504c04b04004a0430252962a11e71e52701b91d41d60e327000005904505205100f08507406d04604300d08607e06f06105a06606404b03302c01602e02d0030130100040140120092a41c41d51c11590df0ef0e01d129e20729c1af09a09d2962701e51b400000900600f00e04504400a04604300d1b41bb1bc0e01bc00007106c02702807008307f04908207b03a05504f01e05904505205100f07406d03102c00b04604300d03e03b02008607e03503402b00a00900602d00302e08a08908b01703c03701101807306f03d07206b02f0ba0fa1610fe2012031630fc0c41ce2a41c41c10ef2990e00ec1d11d21b41af15109a13726614724410624e2580ae14427027000003c03704704205304e01105905804c24224324414924400008a08908c01b00103c03704704201104c1072550af23623f0ab24224313713700003c03604704101004c23e23f13723f000030019057,
0x15c0932472452440ab0ac25021612c12d12b22408f10410310c10d10b21d11122c0aa12023710300001b03001905705403301401200905200f04d00705905104502c00b04804201706000502408a08808b02307700206305c04a0430250a305f06606404b08107c0310af24a24c13d1401391412512451300ac12c21622408f10310c10d10b21d21c11112022c24500008b08a08908c01b0570540331061072470af24d26224700006003202f02c00404903404c04006606404b06506203e1b61ef1eb0e71cb2972022062071011eb00005d05a00406305e02706606404b03d02a04003f03503302c0162980e72071cf1d429c0e700008207b06505e03a0850eb0ea1591b400003800604c04403904600d04a0430250281b51be0e00e31551ee00001301000406e06a01401200907106c02807006d02008307f04908408506503a06305e02704003f0352a12961e71e50ba0fa1610fe2030de1590ea0e71d41eb00004500a08307a04c04403908207b03a1eb1ef1ee0fc1ef00004500a08307a,
0x3503402b02e02d00304a04302527c1b01c21bc1f01b61ef2961e61e71e52970ba0fa1610fe1631d40b427e1c31d21af0e31d200003f03504c04b04003802e04a0430251d41d61b90e31d400003a06c06f03d07306a03805404e01708407904f07a00508507805b0b10b21d51a71d01ba1ef2810e61b01b30e71b000003a06c01901700807306f03d0920941ac0b10b227c1d027c00001f01c00900205104d00705504f01e1ab1a91ac0e11ac00007702b02301c08407905504f01e00229e09214e16d2a40e60c414c29e00004003802e07106c02702f02c00403f03d02a02804804107006d02008307f04908608507606105a01605504f01e04a04302503503402b2701b41d51ee1eb1670bf1ad1a71b90e82972a11cf15529d0ed1d31570da0c420c29e1030f50f620129e00006e01207306a03802d06506203e04804205404e01703503402b02e00100502f02c00402405b00308c08a08808b02307700206305c0250a305f08107c03103206606404b04a0470291e71e91e01012912a0201,
0x1621ef29720220620710116200007303d08607e06f06e01b07b03a08207c03b08408502f02c05d05a00402e02d00305f05304e0110bf1ff2001fa0f70fc0ff0de1ea1592972981e016229016200002d03208a08908b02307708007b0271d229e0ad0b013110615c0921ac14d14e0e915c00002f02c00407106c02703f03d02a02804804101607006d02008307f04908408608507605504f01e04a04302503503402b1f01b41d51d41ee1eb1670bf1a72970e81cf15529d0ed1d31570de0c420c15c0f50f620115c00006e01207306a03802d00306506203e04804201703503402b08a08908c02e1e71e91e010129120110715c26e15c00001301003206e06a01401200902f02c00407106c02702807006d02008307f04905904505205100f04604300d02e02d00304704203c03701104c04b0401c21bc1f01b61ef2961e61e71e52970ba0fa1d41610fe2031ce1c41c10e01af2592581481f000001301003206e06a01401200902f02c00407106c02702807006d02003e03c03701104904501f,
0x4801900805404e0170590510450af2662541070ab23c24124614123c00001901706c06900808107b03008607e06f26826927214526800004101004a04702902313c25326112326100004c04b04005104506706605906505a03606c06900807506804d14814114b25626913c13c00004600d04a04302502802400c05404e0170f30f61611e22920b100003a06c06f03d07306a03805404e01705501e08407904f08307f04904600d04a04302502802400c28e0b10b21d51d01ba2810e10e61d30e00e31b128e00008b08a08c05404e01704600d04a04302502802400c1b41d51d41ee16210928e29209a1981b60f30f61e228e00000319809c19800007303d08607e06f06e01b03c0370110030bd0bf1ff2001fa28e0f709a19809c28e00006c01401200904904501f05304e01105507f07701c1b60b90ba1e51f32900bd09a16e0930bd00007303d06f06e01b03a03c03601004904501f02b02301c0551ff1fa0b92891f316d0bd0b900002f02c00404903404c04006606404b06506203e15c,
0x850830660fb0fc20a23b00004c04403901301000402b02301c05504f01e06a06800206c02803807006d02008207b03a07f20215f17f27516d0c416a0cf0ba16115d0fe0fc1a420200004201104704101004602e00302301c02a01a05404e01705504f01e02807006d02007f02b04b04903403808207b03a02d03207505106c06900827f2790b31981af16d1862920c41610fe1a41a32020fc15d0cd23c0ad0b013123b1220ae26113212e26920200005404e01701826d1040ae0ae00000212221e12200008a08808c04e0a305100707506804d06c06900822722410421321011911a2301040000040a301801901700804504400a0510480410162100a822f11b11522921000000100502d0a302f02c00408b08808c0a50a60a72102271052270000010230770020800790250a308e1231240a522410c10d10b21e21e00008b08908c26f23b10823c23c00005403305705002f01814726814027326f0ae26f00004d00705205100f03102c00b13914026514000001b03302c01608a08908c001,
0x6505e08207b03a08608507607406d0460cc0cd15f1970bf0d10bf00004901f00904507006d02004604300d00f1b61ef1c12831f319a1a00fe0e019e28300007102704006505e08207b03a08608507606c07404602806005f01507006d02004e01105305001308307f04f01e05504904501f02b04a04302507306a03802e00302d0570540330320fa23b1e82941650cc0cd1971870ba0d11611850fe2802832031630931980c40b527a1c31a30e31ba1af22e0a72241d128523c0b013111228300008607e06f08207c03b1d12330ee1d100006403502e06305c0250a312812912511311210e21d11200004003503d02a03f05705403318e18a16529516500005904505205100f07406d03e03b02004300d07607506708607e06f00907106c02703802e04606005f01502a02801a06505e03a04003503f0570540332a41c41d51c10ef0ec0e01dc1d119a0fa20223b1e82940b31851860cc18e1652951c100004c04003503f03d02a03303001915f16618e18a29429400006505e08207b03a,
0x1401200a00900601301000416c09309517a15017827523c00004600d04a0430250281c419e0e00e31b60f30f61a229500000908b08a08c06c04003503f03d02a05703305404e01702e02d00316519e1d119a0bf1090ba29418e18a2952921e00bf00006505e08207b03a0860850760cc0cd19729400005504f01e04a04302503503402b06505e08207b03a08608507607406d0460f51b60f62011120cc0cd15f1971870d10b116500004003503f03d02a05705403302b18e18a2950b11631a011200007306a03800906505e08207b03a0860850761e919e19a0fb0fc20c1d10001c428309a09b19e00005905104904501f05504f01e1c41c30e11c400004600d04a04302502802400c0e00e31b128300006d04607407104a02400c03f03d02a05404e01702804c04403908307f04902301c02b05504f01e2831001021e20bf18a2921611c117f1a018d16d1630c70930f509709b0bf00005504f01e07006d02007306a0380c40cf17d1a000004300d07406d04607306a0380c20d117d1c1,
0x3202e0122752761b70a700008407905504f01e04a04302503503402b05200f05905104503e03b02007406d04608607e06f07f0480410160f80f51b60f62011120b11811842a30ce0d118b16428c1dd00005404e01702b03e03b0201dd0e22920b11630ce0b100008607e06f02a02801a08207c03b18b1860d00e200002a02801a08207c03b1dd1871860d01dd00005404e01702b07006d0202920b11630cf1dd00005805603f18f11211200003f03d02a05404e01708b08a08c02b02301c05501e07306a03806c08407904f19416528e18a19829210928009b09328316d0c417d0b21dd2a40e616500008608507608307f04906205c01e1dd1d30e21dd00006c1700b50b228000009a19819800007306a03806505e03a1ba0b50ea0b500007306a03808407904f17d1700c817000008608507607306a03808207b03a1dd1ba0eb0b500007306a03808607706817d17009309517000006505e08207b03a07406d04606005f0150cc0cd15f2941870d128e18528e0001c21bc29523c1940bf0bf,
0x29a1e523b0fb1001f529a00006505e08207b03a00a00900608507805b0d60ea0eb1e309e1b30d600003900603a03809309517915d09609709d09e0d628015209700001401200a00600903803a16c09309517a17815d15a0960a71501520d617a00007106c02701401200a00900604003503d02a05805603f05404e01708b08a08c0bf16516c09309a1dd09b0b50950e817a17809609d09e29118e18a18f0a72921090bf00002a02801a08207c03b2910b42821871860d029100005404e01708b08a08c03503406506203e07006606404b02b02a02207406904208307f0492921090a718c0d20b61911cd2821931d32a428200005404e01708b08a08c06a07106c02703503403b02807404607006d02002b03803e0e229210915e0a70fa18c0ce1611000fe23b1a319d0b40b400005200f05905104503e03b02007406d04608507608607e06f03503402b08b08a08c04804201705d05a00403302c01606606404b1811842a30ce0d119718b18c0a710929128828b20729100001301002f02c004,
0x4d02303e03b04300d07404602101f01403503400a00600906a07106c02701901700802b02a02801a07006d02019418118416f0ce0c20d109318218c17809609d0a715015309e0e829f1571c60ed15300005504f01e04600d04a04302502802400c05604d0230f51b60f30f61e20b119416f1dd1e200004304f1791b60d40d51c41da17900005604d02309c19e09b09316c16f28e17900004003503d02a05805603f05501e08407904f08307f04918e18a18f11217919e09c09b2831da0e10e61d318e00006706605906505e03a1d51da0ea1da00009a09c09c00002e02d00600500302f02c00417909a1e01df1af1ae29717900005404e01729217917900005504f01e04a04302503503402b0f51b60f620111211200002b02301c05504f01e03903800608207b03a07106c02708307a04402807406d04617a09716d0c41a017915d2841bc1b50b52800eb0e81bf1550ef17900003805705002f29a1d51d415228428400003c03601001401200906505e03a07406d04606005f0150d61c20df,
0x1000408b08a08c19418118416f0ce0c209318218c1780962860a710918400005200f05905104505604d02303e03b02004300d07406d04602101f01400a00601301000400906e06a01206c1b719418118416f0ce0c20d109318217809628629615a15e1c21b80d71b800000500300a0090061b71bc1ae28e16c0950961781b700001301003206e06a01202f02c00404003802e06c08207b03a08607e06f2961c21b71b828e29716c1e809309e0d70fc2001b700006e06a01201a01502202101b07006d0201e71f41f90fe1f400003d03907e07a01800a00900608207b03a1ec1ed1e30fc1ed00002e02d00600500302f02c00409a1e01df1981af1ae2971e000002e02d00600500302f02c0040bf18e1791e20cd09a1e01df1af1ae2970cd00006505e08207b03a07406d04606005f01515329a1c21bc23c0cc0cd15f2940d118718515c0cd00007102700a00900606c01901700807306a03803f03d02a0b528e0e816c09309517809609d09e0d729f1e91cf29a29a00005200f059051045056,
0x3d02a05805603f18a18f1700ee0ee0000090130100041c21bc19a29619a00005501e08407904f07f09c19e09b2831da1ad0e10e61a41a400008407905504f01e07f07e0220cd28e0f80f51fd0f800005501e08407904f08307f0491ed1f41fc28e09c19e09b2831da0e10e61d328e00003d02a05805603f0090130100041e028e18a18f1700ee1c21bc19a29628e00007106c02702802400c02b02301c07404607006d02005504f01e08307f04903808207c03b0b50e815509e0931b116d16c0ef0ed0c42801d31520ee0ee00003800600500306505e08207b03a08307e07a01806705f05205404e01702807406d04602b02301c04c0440391b51ae0ea0eb1bf1bd0ef1c82811551a00d116d17f09509615500000a0090061b818419a28e16c09309509e17809628e00007306a03808607e06f08207b03a1fc1e92000fc1fc00007106c02702801a02b02a02207006d0200fa1f61fc0fe1fc00005200f05905104505604d02303e03b02004604300d02101f01403503402b00a009006013,
0x1e40fb0fc20c0ba0cc1bc09d0981e400006c08b08a08c0b50d70b21090cc00003e02008207c03b02b02a02208307f04907a00508507805b07406d04604300d06505e03a06e06a01207106c0270ce0d018818d1721770d10c20cc17b1ed1500b50e819907a0000090130100041c21bc1502751500001ed1fc15f1ed00000a00903903806505e08207b03a04804101608608507606c00608b08a08c2771e31e41ef0fb0fc28c20c0d71991090a719900007102706c08b08a08c02b07006d02003903800602803b03600b15f2940fa0d70ff1091630a70fe1b51a227727700005d05a00404804103302c01606606404b28828c28b2070ff00006e01206a0130100041e715e2862940000140120090130100041e515a28615f00007305807607506703e02008207c03b08307f04908607e06f04300d02101f01406505e03a07406d04606005f0150f81f720820920b0fd0ff0fb2032001f21ea0f31a41e019a0ee28f17018215f0cc2940d118520800003b02006506203e06005f0150ce0d2185170,
0x8b08908c14126710814100001901700808b08a08c03302c01604003802e08506505e03a1fc29f10928b0bc1e81a60fb29f0001c21bc09819a1fc1d10980000140120091e519a19a00002f00402e07102706c02b03801207006d02008a08b08908c01b03205705403001903302c01605104d0072840a72761d42961d119c0fa0ba16315d15b0fe23b1f71c31471071082392590af0b024c24a2401391d100004704203c03701104403905905804c04b04005705002f25925813e14914824925900001b03204804205404e0170330300190590510450530af0b025b25c24a14114100004704203c03705304e01105905804c25925825a1490530000010050040ab0ac23923900002d26626c0ad14714700005304e04704203c03701105905804c26c26b26a14926c00004904501f06606404b06506203e1c31d70f01c300001301000401229627415b29600003806c1521e32840df15d0ba28400008b08a08c06c1d11090ba1e300000a00903903800606505e08207b03a08608507606c1e3,
0x1d30e600006505e08207b03a08507805b0ea0eb1b307800005501e08407904f08307f0491a609c19e09b2831da0e10e61d31a600003d05805604c04403904904501f07306a07102706c03f02402b05e08207b03a03b02006705208306606005f01502a02801a01401200908b08a08c02f02c00407f07e02204003802e08506506203e1e007a18a18f1a01c117f18d1830c717d1e40980b50e80b215814f1570ea0eb0ec1c81db1c51c629f1e50df1091482870bc1fd1e81a61011a600007004704101004904501f0df0db29b1f30df00003302c01601301000403802e08506506203e08307f04908c08a08908b03c03704704201104403904b04005905804c05705002f10928b0bc28619c1e81a610120324023d05310810626a26b13e14814924914800000100502d02f02c00408a08908b03c03604704101004c0ab0ac0ad23d10625225312a23d00001b03200103302c01608a08908b0af0b01410ab24025410624000008a08908b02104804201703e03701d04c14110612725b25d12a141,
0x850760cb0ca0c91970cb00001501400e00a01301000400f04604300d05f05b00c06305c02516c18017e2751540e023c1501740c615400003e02008207c03b07701c08304907e02207f0480410160590ce0d016e18d18916428c07700005905804c04501f08307f04908007b0271c11921a018318d0cb05900002300102d02802400c07e02208307f04904a04302503503403302c01602b01e00d03e03b07006d02007306a0382081681751731a60f70f21fd2030f620103d28b1630c10ce0cf17d17500003f03d02b02a02203e03b02018a1880ce03d00007104a07406d04602a02801a0f10ef1c60f100004304804101607106c02707406d04602a02801a29c1a30d429d0b50e80ef1c61a300004600d04a0430250280a20b50e00e31a21a300007306a03807106c02703f03d02a03302c01602802b07006d0201da0eb0e61d41ba0e81cf29c1a21a30ed29c00005504f02001e00d0f50f21f70f200006505e08207b03a0850830660ea0eb1db0eb00005501e08407904f08307f0490e10e6,
0x4605605202802400c05404e01708a04804106105a01606404b08508306601301008207b03a01206005f01502e03800100502d02f02c00408b08908c0590ce0d01831891820d10c228f1971780771ed09c0b51e00e81a50ef0f127b1c71b12a010928c28d1ef20720a29415f2860ff0fc19b1f517115119d0962570ab0ac0ad25026410805900001b03208b08908c03302c01605404e01901700805104d0071060af0b026610825425c25713925700008c08a08908b05310810626f13110600004c04403907106c02703f0eb1be15e1ef29415f0d70fa23b1a51a500004804101600906a07102706c07406d04608b08a08c02828c15a15e0fa0d71001091a20a717109309d0a015e00009c09b0782831d50e609c00007f07e0220f70f21b61fd07707700003e03b02004904502101f01404600d00a0090060431c21bc23c0590ce1831820c228f17815019e1c42951b60d429500001501400f00e00a05f05b00c06305c02515418017e1c423c1501740c623c00008007b07106c06305e027086,
0x2e07306a03807206b02f15f23b1e815d1e929315d00007407104a04302507306a0380d30c517d0d300005404e01704904501f04a04302503828f2a01b61741ef1561830be0c519d15f23b2a000006203e05504f01e03806505e03a06001505f03c0360100d20c415f23b19d0ea1c515627815600006203e05504f01e05f05b00c07306a03808207b06505e03a0860850761b50d20c417409609d09e1021e90fc0fb20c17400006d04607407104a0281001021a210200004904501f04a04302503903800607106c02707406d0461830d30c50be1b509d09e2940fa1000a21b500006505e03a06001503c03601005f08b08a08c0ea1c52781561090be0be00004600d04a0430250281b60f30f61a21b600004704101004a06e06a01207406d04618928a0be1e70a21000be00001301005d05a03202e01208508306602f02c00408407f07e02205404e0171ef2862881e620a2870c017118929218900003e02007c03b04904507f07e02202101f01404300d08607600a00900607106c02707406d,
0x19d0eb0780ea0ef0f11c82a017d17c15d17500008307f0490f70f220320300004600d04a04302507f07e02203503402b1090f70f20f30f61fd2011a31a300002b01c02402300105504f01e07006d02002a02801a06a06800206c06900816c1940cb17516d1680941ac0c416a0cf1860e014c1aa27d06900004600d04a04302505605202a02801a02305404e0171da0e00e31c71c614d2810e00001da0e61da00001501405205100f00e00a07102706c0921750cb29509c0590b518018117e0e818305c1ea1e91090d710900008407904f06305c04a0430250850830660c80c60c519505c00007106c02707404607006d02008307f04903806005f01503c03601008b08a08c0841e90fa1021000ef0ed1da0eb1d319d2a21f52891090b816b10900004904501f04b04005504f01e06c07406d04604c0440390380d31831900c41ea1e90d71020ef0eb1be1520a718300007306a03808207b06505e03a0860850761e90fc0fb20c1e90001ea15f1ea00008307f0491ef15d0f70f220315d000040,
0x6c1ac16a16c0b501a0b201a00000209201e17501a14c01a0001ac01a0b50b50001ac0920cb17516809419401a0e001a00002a02801a0cb07018601a00007006d02001c16a0cf07000006a06800209201e16a16a00009217516809409400005504f01e19401c0c401e0000240230010920cb16816800002b02301c0920cb16d01c00016c0cb0cb00016c19419400009216c16c0001751ac1ac00017509209200017509917500005101501400f00e00a07102706c06505e03a07406d04606705f05207306a04003802e0690921750cb29505918118017e05c1a31ef2031ed09c1e015f0b523b1e90e80d7]

theorem Ψ1 : ∀ v, v < 24 → (Tm 0x4cb).testBit v = true → v < 4 ∨ (7 ≤ v ∧ (0x4cb : Nat).testBit (v - 7) = true) := by decide
theorem Ψ2 : ∀ v, v < 24 → (Rm 0x4cb).testBit v = true → 4 ≤ v ∧ ¬ (7 ≤ v ∧ (0x4cb : Nat).testBit (v - 7) = true) := by decide
def Δ0 : Γ 0x4cb ε3 γ6 γ7 ε4 = true := by decide +kernel
def Δ1 : η 12 12 4095 255 338 114 (ξ ο3 ε3 γ6 γ7 ε4) (τ ε3 γ6 γ7 ε4) ν9 = true := by
  decide +kernel

-- params: depth 12 tokBits 12 tokMask 4095 perChunkM1 255 steps 240 chainFuel 127 nfixed 1179
def ο4 : Nat := 0x8000808ab0000000000000000000000000000000000000000000000000000000000001076000000000000000000000000000000000000000000000000000000000000000c00000000000000000000000000000000000000000000000000000000000000180003ffbfffffffb7ffffdffffffffffdf7fffff
def ε5 : List Nat := [0x7,0xb,0xd,0x182,0x882,0x20102,0x2802,0x6002,0x22002,0x184,0x884,0x20104,0x2804,0x6004,0x22004,0x6008]
def γ8 : List Nat := [0x100430,0x400430,0x401030,0x410030,0x810030,0x240030,0x840030,0x480030,0x900030,0x100450,0x410050,0x810050,0x240050,0x840050,0x900050,0x81210,0x108210,0x210210,0x810210,0x900210,0x108410,0x408410,0x210410,0x410410,0x49010,0x409010,0x841010,0x481010,0x248010,0x490010,0x80260,0x10460,0x100460,0x400460,0x840060,0x9220,0x81220,0x90220,0x210220,0x810220,0x900220,0x108420,0x208420,0x408420,0x210420,0x410420,0x49020,0x841020,0x481020,0x248020,0x490020,0x9240,0x81240,0x801240,0x108240,0x208240,0x90240,0x210240,0x810240,0x900240,0x108440,0x208440,0x408440,0x210440,0x410440,0x409040,0x841040,0x481040,0x248040,0x490040]
def γ9 : List Nat := [0x33,0x53,0x63,0x35,0x55,0x65,0x59,0x69,0x71,0x100092,0x3012,0x180012,0x50022,0x50042,0x500082,0xc00082,0x80c02,0x44402,0x804402,0x180802,0x54002,0x1c0002,0x180014,0x404024,0x404044,0x1504,0x80c04,0x44404,0x804404,0xc0404,0x404048,0x2b0,0x330,0x10130,0x630,0x400230,0x1430,0x80430,0x201030,0x18030,0x88030,0x280030,0x650,0x400250,0x1450,0x80450,0x11050,0x201050,0x18050,0x88050,0x600050,0x10190,0xa90,0x400290,0x8890,0x18090,0x110090,0x500090,0xc00090,0x710,0x20310,0x1510,0x800510,0x11110,0x201110,0x30110,0xe10,0x40610,0x402210,0x440210,0x1c10,0x80c10,0x5410,0xc0410,0x880410,0x101810,0xa810,0x88810,0x203010,0x15010,0x111010,0x301010,0x1c010,0x54010,0x444010,0xc04010,0x38010,0xa8010,0x888010,0x70010,0x150010,0x2a0010,0x1c0010,0x540010,0xe00010,0x360,0x10160,0x660,0x400260,0x8860,0x11060,0x201060,0x18060,0x808060,0x600060,0xc00060,0x4002a0,0x180a0,0xc000a0,0x720,0x800520,0x11120,0x201120,0x30120,0x220120,0xa00120,0xe20,0x40620,0x2a20,0x22220,0x402220,0x440220,0x1c20,0x80c20,0x804420,0x880420,0xa820,0x88820,0x203020,0x15020,0x111020,0x301020,0x2a020,0x222020,0x602020,0x1c020,0x54020,0xc04020,0x38020,0xa8020,0x888020,0x150020,0x2a0020,0x700020,0xe00020,0x740,0x20340,0x1540,0x800540,0xe40,0x40640,0x22240,0x402240,0x60240,0x440240,0x1c40,0x804440,0x880440,0xa840,0x88840,0x15040,0x111040,0x301040,0xe040,0x2a040,0x602040,0x1c040,0x80c040,0x38040,0xa8040,0x888040,0x150040,0xa80040,0x700040,0xe00040]
def ε6 : List Nat := [0xce,0x208e,0x408e,0x926,0x40c6,0x946,0x24086,0x4906,0x400906,0x24806,0x421006,0x40912,0x400912,0x24812,0x840812,0x24a2,0x420a2,0x820a2,0x240a2,0x4922,0x40922,0x102122,0x104122,0x810822,0x204c2,0x420c2,0x820c2,0x240c2,0x4942,0x40942,0x102142,0x104142,0x12442,0x810842,0x4134,0x4154,0x4914,0x840814,0x842014,0x24a4,0x420a4,0x820a4,0x240a4,0x4924,0x82124,0x24c4,0x420c4,0x820c4,0x240c4,0x42144,0x82144,0x102144,0x842044,0x400138,0x204b0,0x210b0,0x420b0,0x240b0,0x4930,0x40930,0x400930,0x42130,0x24830,0x420830,0x124030,0x24d0,0x420d0,0x240d0,0x4950,0x40950,0x42150,0x102150,0x104150,0x24850,0x24e0,0x204e0,0x2004e0,0x210e0,0x420e0,0x240e0,0x40960]
def ξ0 : List Nat := [
0x1051c01af0f31c000001401b0330300190a10a21ad1ad00007406508208107306005b02506b01207003806703c03601011012b14f0bc1351361141d811000007602507d0670bd0af11411000000900700206906600808d0901101251dc09000006d01e06e06802602a02203503402b0e90eb1970d21991f300005102805705503f07e07903b14114b0c514b00006d02007106a04607f07c0480c40c614919300006802607106e04907f0770440c20c813b0b500003503402b03302c0161471211e30d200007d02508007604e0d20d31f10d300005404f01e06d06a02000a00900500300602a02801a0190170080e70ec18618211b1911e419100006802607104906e0440eb0f00b511e11e00007900d08007604e06405d0510e00e61930e600006005b02508007604e0e40e619c1f200005102805705503f07e07903b17317e0da1f100005102805705503f07e07903b19219c0ed19c00005503f05805704b07106e04914b14d0c814d00008408509d09d00008308509c09c00008308409b09b,
0x1bb0f30e70af0d71810e700002800c03502d02402b03302c01603e03b02003f03d02a1601621571b20d91790e700008208107306719f0e61531590960e800004803406306104a06205f03e14814c0c714c00005404f06d06805f05c01e0730720640e70e90e819e0e900006707305f05c01e06005b02507f07c04802802400c04604300d1531590d30950d50d117d1600cf15900006e06d06801e02a02203503402b03303001904804501f07106a04602802400c09d09c09b08608708508801b03c03601003d0390180ae0d617817b1de1700db1601c21a00f70f81d50a81cd1ce10c1d500009d09c03302c01609b06c02d0661a21a61a410f0a61d508c1d500008608708408803302c01609b01702d0f50f61c71a61c20a61c200001b04704101003d03907b07701804504400a07e07803a0a81cd1c910c10d10b1c51c70000130100040870840881c71cd0f61cd00003d03907b07701807e07a03c08608408810c10d1c61d40f507a00003901803f03d02a029026013010004087083088102,
0xdf1191921e810d1a60a60a91cd1070f61c81c910e10e00004704101005204d0110170581cf1d31c310710700001b03d03907b07701803c03608808608408704704101007e07803a04504400a0a81cd10c10d1c80f60f41cf1c510b10d00006e02606d06801e02b0d80d61571d500006e06806005c02607d0820810730eb0ea0b619f0b600006e06d06801e02b1d511e0e70ae0d61570ae00002b07d06005c0260820810730d11570af0d71810e700002b07d06005c0260820810730e70941d51b20ea0d11570af0d71811d500005404f05f05c01e0730720640d40d51800d100008208107319f0e61591b200006e06d06801e06906600802a02203503402b02101f01403302c01606005c02608708308808208107307d0700670380ae0d61dc17817b15716f1b20ea0f319f0e60b618b1d51d500006e06d06801e02800c03502d02407106a04606f06903004804501f0e70ae0d61601620db1df1700e700003503402b02a02203302c01608708308807d06005c0260820810730e80ea199197,
0x1ef00003503402b02a02203302c01611e1911991971ef17a00006d06a02005505102805404e01d0ec1920e119119100002b06d06a02005505102805404e01d17a1570ef0ec1920e11910ef00006203e05f05b01d0700670381b20ef0e218b0ef00006005b02506711e1b20e409515317a00007d06005c0260820810730af0d71810af00006906600811616c15e1dc17917a17900000600307707500515e15f0d315e00001901703a03700803f03d02a1da1db17917900000f00e04504400a00900604604300d16b16c1650cf16c00007d07f04408207b06c07707500504904302501901700800a0090060af16e17a15f0d01da16517a00000600e04404604300d1131151160cf11600008603503402a02203001904502b01f06005c02608208107306b05e07006703807e07903b05a00c05d06205f03e04604300d04805505102805304d01703302c01609b02d03208708408803c03604704101004b0440390ae0f90b61991971e91901d50d11571540d71811770d316a0da1611170940990c7,
0x1ac00001b03c03608708608308801300404704101007b07701804504400a07e07803a08908b1b50a21c01b90f30f21af1b11031011ae1b900002d03201601b09d09c01401901700809b05805004504704101008708308810e0a00a308a0f51a20aa1a10a71a71be1041ba1b10f31b500005204d0110870830881b51be0f31be00001b03d03901803c0370110870860840880a81cd10c1d10f60f51c70f500011e17a1911d517a00002301c02a02203503403303001902101404804501f02802400c04604300d07006703807e07903b02b0d10af15c17817b0931de16f1700ef1600cf16a0da0e811e17a1911570e800006708215f15315a0e81f20e800005f05b05404e01d0730720641ee0e51ef0e20e119e15f00006b01207006703803c03601018918b1ee1ee00006b0670120130100040940ef17a1161ef0e51890981ea0ef00006005b07d0760250820810730e40e519f0e500005f05b01d0820810730e90980e20e619f11600009509809800003503402b02a02203302c0161991971ef,
0x11d1e911d00006e02606d06801e02301c02a02203503402b03001902c01602101404804501f07106a04605502802400c05605303306405d05106205f03e06b0670120130100040e80d80d615c17817b0931de1d916f1700db1731601e00941420c717a1161b61ef0e51890981ea05600002b01f06b01207006703806005c02604808107307206407e07903b05d06201b03205304d08608308803a03703f07d07802708207406500100701901706906600809b06c1571540e518918b0981e50ea12219f19e0ed1560b01b909e09f1ac1be0a20a31ad1b60f21bc1bd0fd1c11000a80a40a51a71a81a51091b600001b02d00e00c00503d03901803c03601001506c06f06a03109b1d20a80f51cd0a610a10c07a1ce0fb1091aa0a800002d01901700809b04504400a0470420110870840880a91cd1cf0a61a710b1cc1d20f61d200002c01603303001909b08708408804504400a0470410101ca1a90f610b1cf1cf00001403203303001909b0a70a91a90a900007206504c0690660080fa0ff1ac,
0x18b11b1861e517f00006005c02602802400c07206407305e04f01301000405705503f03e03b02007f07c04807106a04604300d06b0670120e917511e0ca0ea16019e1960cb1ea17e1f10d917d0db0cf16909a00006005c02608208107206407306b05e07006703807e07903b04f0130100040140120090550510281e00e917511e0ca0ea0e519f19e19618b0950ed0cb1ea16717309a09916700003502b02f02c01301000403402106105e03205f05c01e1991eb14217f1ea1751760d517500006701206b05e05c05900406306104a07f07c04804300d05502804f07307206405d05107106a0461891961ec1f217f19b0df1920cb1801740db17f00006803503402b06005c02607307206404f05505102807f07c04807106a0460cc0d117b0d71800cb19c19219b0ee14200003503402b02a02207907600d07106a04607f07c0480981e011e19119919711d0e00ee19b1e000003503402b02a02207907604604300d07f07c0481160e519919711d0e00df19b1e000000f00a00e03303001918c,
0x1ba00001602d03201b01009d09c09b0140190170080860840871b308908b10d10e1a20a00a30aa08a1a10a71c41cb0f40f400000100701900805304d01708708308809e09f1ac1b31bf0f31b300002800c05f05c01e0240060050031e01611601640d511a15118211e0e515100002b05f05b05404e01d07307206417f15719111a0e20e119e11a0000941e01e000000e00c00600307707500507907600d16709409a1841821850e009a00005f05b05404e01d07307206416709a17f1631ed19111a0e20e119e16700007006703800a00900603a03700818b11b1861e511a00008107505a07e07903b05404f01e07006703807106a04604806306205f03e1640d31f10da0d416a0db11911a0c716400006e06806005c02605d00c08107505a07e07903b0700670380d80d71611640d30da16a16100003503402b02203102c00b02a02801a05d05a00c06005c0261991971ef11d1ed1721610d71ed00006105a03502d02406005c0261631620d716300007006703800a00900603a03700811e0e5,
0xf610b1c91d000000100701901706906600809b06c0a40a51a71a31a810810800006005c07006703808208107307903b07e06e02606d06801e05d08708608803503402a02206205f03e03302c01602b02301c07d0760250eb0e50ea18b19f1590ed0b80d80d61200f917b1780c71d91280bd05610e00006005c07006703808208107308007e07903b06e02606d06801e08708608805d03503402a02203302c01606205f03e02b02301c08908b10e14b0f20eb0e50ea18b19f1590b90ed0d80d60f912017b1781d90c71280f200003503402b02a02203302c01605304d0170860830881991971bb1e80f20f200002d09f0891ba08b0fc10e0a00a000000100709e09f1ac1be09f00001b0010070a21b809e09f1ac1be0a200002d08808608308702f02c00403d03907b07701804504400a07e07803a1ba0fc0a01b00f30f11b81021031011ae1b800003c03601301000403d0390181b01af1021b000005704b05805004503a0370081be1060fc1041ab0fc0000470410100870830881ba1b10f3,
0x1580df0ee0d31530ee00006e06806005c0260730720640eb0ea19e19e00007f07704b04403907e07903b01a01800e01f01402201b03403202103303001908708608802b06005c0260820810730720640801b213b13a0c514c11713910e18f1941951d51e90d10f91570e70d714b1811800b311700006e06d01e02301c02a02207f07c04804f08708608802b06806005c0260c20c01281431491f314b0b40f91210ac0ea1b21b200007f07701a01800e03503402a02202b06005c02608107307206407006703807903b07e05f03e02c01603303005505102804801f04604300d01403205d08608306200103a03705304d03f07d07802708207406502d01901700809b04504400a08708408804704201113b0c513910e1991971d50d11570d71811800d316a0da0b11170f90c71e81e31e91191411901540a20f40990a00df0a10a31ad1560f20f10b709e1ac1b41bf0fe1b710010810d0a91cd1d00a61a710710b0f61cc11700002c01603303001909b08708408804504400a0470410101d01a9,
0xf916f00004b04403906c14d0b21b213a0b200007106e04903f03d02a08708608802b04f05404e01d0390380060c81441da0f91180b40bb1340b200001901700807104804501f1da0b21701da00006703807207005708007604e08207406513614e0be08f12b06c00003503402a02206005c02606b05e08208107306406703807205707006c03d05404e01d05304d01702b1991971d50d11570d71771811800d316a14b0ab11013614e1450bb1e812114500007106e04903f03d02a05304d01708708608802b04f05404e01d0390380061170c814d1441e80f91210ab0bb1340ab00006e04907106a04602a01a05505102805304d01708708608802b03c03701106205f03e05e05d01514b1460c80c61401411e80f91211dd0c713f14b00007406507b06c08208107306205f03e1100b112b14614f0d20c714600008208107307f07c04806205f03e1171100b114f1490c714b00007e06708007604e0b114b1140be0b100005505102807f04807c04300d07106a04606719e1d519c1920d119b,
0x3906e02606d06801e03f03d02a02b02301c1540980971f218d18e0df0e319218c0e11991d51580e601913a0c20c01440d212801900006e06802607d07602501a01800e14c1930190b50c20bd0e715113901900002a02801a0190170081211401e401900007e07903b0c519319300002b02806d06a02012111f0c412100006e04907106a04602a01a05505102805304d0170c80c611f1401411e80e600006c1581580001f20e61f200007b02207f04804904302503503406b01207006703802b07c19819b0e31991d50d116916a15715814615800005c06b01207003808208106e02606d06801e02a02203a03700807306706205f03e06005b02502b02301c0e90ee1450eb0e50ea18918b09515319f0d80d61780b216f1541e512311c0c70bc08f12815400001f15409915400006e04907106a04602a01a05505102808708608802b05204d01106205f03e05e05d01516f0c80c61401411da0f91181e70c713f16f00002101f01407f07704406906600807e0870860881171b216f13b1dc0b8,
0xd71771810d306c16a14601900006e06806005c02607306b05e07003801c00702101f01403c0360100671580eb0ea0e519618b09506c05012713d08f1e211c12700003e03b02000e00a05105000f05404f01e0c313713c0bf05000003503402a02202301c02b03302c0161471431281181d901600007104606d06a02004804501f1b20190ac0c60c413e0ac00000e00a05105000f06e06d01e02a02801a02b02301c04f06005c02608708608806813713c0c20c01401280d21580ee0b41f30ea0f90e51590ac0ac0001241b21931b200006d06a02005404e01d0550510280e91160981580ec0e119211600000e00502802400c06e06802612e1300c212400002800c03f03d02a02402300107104606d06a02004b04403918d1301441240c60c413a0d21580ee1b21b200004904302507f0770440981f20e318e15800002a02203503402b1971990d20d200007104906e06802604b0440390c80c213a18d00007b01807f07704600d04904302505505102800f00e00a05404e01d03503404b044,
0x15d00004904302507f0770440ee11b1f20e318e18e00003903800a00900603a03700818711b1861e511b00006e06806005c02608208107306b05e07006703807e07903b05204d01105d0ee0eb0ea0e519f19618b0ed1e71200ee00002b02301c04f01e05404e01d03903800614d18d1280bf0bb13412b00006700207204c08207406508007604e12612a12b0be12600007205707006703805401d08007604e08208107307f07c04806005b02504604300d02802400c0930941160ac01915914e1360bb0be14f1490bc0ba13015900006005c06e02606d06801e02a02203503402b02802400c03e03b0201461580eb0ea0e51590d80d617817b0c10161300c315900007e07903b08208107307707500506005c02612e0c514f12f0c10c100000e00505d05a00c06005c02612e1310c112e00002a02203503402b06005c02606b05e0820810730700670381971991d50d11570d71771810d314616a14600002a02203503402b06005c02606b05e0820810730700670380191271971991d50d1157,
0x4604302001d00d07f07c0480d30cf0ce17d0cf00004003f03502403102c00b13818d12b14a08e1241121d71d700007104906e06802604504400a07d07602501a01800e19312408e10e0e915017f04c0c80b50c213814c0bd13915105613800002b01c05504c02302a02801a04f01e05404e05f05b01d0820810731281291400bf0bb05011b1911f20e219f04c00002b01c05504c02304f01e05404e01d04904306005b02508107f06317f1281290bf0bb05011b1f20e30e419d17f00007104906e06802604504400a07d0760250c80b50c21380bd17f17f0000770750051501851f215000004904306005b02508107f06315710e1501f20e30e419d10e00000315009615000007104906e06802604504400a07d07602501a01800e18e0c80b50c213814c0bd13917f10e10e00002b01c05504c02304f01e05404e01d06205f03e05e05d0151281290bf0bb0c705013f18e18e00002b1d51570d115700006e02606d06801e02b02301c15d0d80d615c15c00006700208207406515b15d0d3,
0x1340921e100006d06a02002b02a02203900606e06806005c02607006703808208107307e07903b1e10721240c412b18d14308d0930940e119d0951521660eb0ea19e15318b19f0f90ed0f900007205707006703805401d08007604e08208107307f07c04806005b02504604300d02802400c14e1360bb0be14f1490bc0ba13007200004606d02004b04403904501f04f08708608806f06903006a05d06205f03e04a04803503402b07106e0491240c60c414d13a13e1480b40f91df0ad1560dc17c17b0dd0f90001e11241931e100002802400c03e02007e07903b02b02a02207f07c04807707500504604300d06e06802606b0670120130100041260c108d1300930940c30c514314912f0ba1350e119d1520eb11c1891e11e100004904306005b02508107f0631f20e30e419d19d0000061520951520000060d20e90de1520950e100005404e02001d00d0550510280e10de1920de00002802400c00600502e02d00302f02c00415c0931591631611601d712608e0cf09112c11112d1d6111,
0xbf0501151dc15200007704404902507f07c04802804604300d0930941371261521db0d30950cf16e1f20de0d019b1550df15200003903800a00900603a03700816608f0921331131db1db00006e06802606b01207006703803c03601019d09515208f0eb13511c18918b1e215200005505102a02801a03903806e06802606702b02301c00f00e00a0060690660081931791411400e119d0951521660eb05315312808f0921371131dc13700003903800602b02301c0170951660531280e10e100004f01e05404e01d00603a0370080bf0bb0501131db05300007104906e06802607d07602500f00a01a01800e0c80b50c20bd13713917917900007f04807c07b02204604300d05505102806e06802607d07602500f00a01a01800e1f20de19b1980df1920e611f0b50c20bd13713917901700005505102a01a02805304d01714114011f1e811f00013612612b13600007704404902502807f07c04804604300d08d0930941e10d30950cf16e1f219d0d00de15519b0df13600003903800608f,
0x4604300d05505102806e06802607d07602500a00900601a01800e15209411609719e1f219d19b1980df1920e611f14c0b50c20bd13313909a19200006e06802604f01301000415205703f05505102806b06701203e03b02007106a04607f07c0480981750eb19e0ca1890cb1ea17e1731f11690d90db17d19e00006e02606d01e03503402b06815206b01207003806703c03601012608e09411609708f13516a0d80d61db17b1ef19d1580cc18918b11c1e215800006b01207006703803c03601011416916a1d816a00006e02606d06801e02b02a0220d80d61781db00015209519d09717509700007704404315207f07c04816c15e01712608d1db0930940d309516e1f219d0de0c919b01700005505102803903800602b02301c1931791410690930940170951661db05312801700019d01701700002b02301c05404f01e00e06906600808d15d0901280cf0bf0501151dc06900005505102802b02301c05404f01e00e06906600811116c15e0f913615208d15d1261931790901411280cf,
0x7b01807f07704406e04907106a04605e05d01506205f03e12b07208d18d1240930941440c419d09516603a0e91f30d218b1ee0ea16916819f0cd16d16e0dd0db0161710dc0d200000a00903903800603a0370081521861871f003a00019d0de0d219d00007704404315207f07c04805512b08d08e0930940681e10d309516e1f219d0de0c919b19b00003903800603f03d02a06d06801e11609706c08f19e18d13419d1440d20c006800012612b12b00005505102802b02301c04f01e05404e01d06205f03e05e05d01500600502e02d00302f02c00415201715c09315819319216316108e1780d114c1411280bf0bb0c705013f1201821831eb05500002f02c00415204003803202e01204a04803407106e04906005c02603c03701108208107305d07e07903b11b0e91eb1ef18a18819a0f00ea1e619f1200ed12000007104906e06802607d07602500a00900601a01800e1520c80b50c214c0bd13313909a14c00015219d0de1ef0d100002b02a0221db1780d117800007f04807c07b022,
0x3d03509309503500009315c03509409300018d12b03503916303500004b04403907907113a03900009312412b18d03d19d03d00006d06a0201240720c412400007106a0461240720c607100019b07212412400004003f03518d07914a03500003f03d02a18d07914403d00007207918d18d00019b07907207200007912b12b00002800c03502d02403e02007e07903b02b02a02207707500519b09315c1931260c11301320c30c514312f19d16309409507900002419b02f02c00407015c1631611121d616300007009315c11619e09509500015c09309300007015c15c00002802400c19b03e02007e07903b02b02a02207f07c04804604300d03900606b01207003806703c03601016c15e0d21931260c108d1300930940c30c514314919d0ba09513516603a1f318918b11c1e207000019b12419319300019b03f03d02a06d02003900607003806005c02606b06703202e01208208107307e152]

theorem Ψ3 : ∀ v, v < 24 → (Tm 0x4d3).testBit v = true → v < 4 ∨ (7 ≤ v ∧ (0x4d3 : Nat).testBit (v - 7) = true) := by decide
theorem Ψ4 : ∀ v, v < 24 → (Rm 0x4d3).testBit v = true → 4 ≤ v ∧ ¬ (7 ≤ v ∧ (0x4d3 : Nat).testBit (v - 7) = true) := by decide
def Δ2 : Γ 0x4d3 ε5 γ8 γ9 ε6 = true := by decide +kernel
def Δ3 : η 12 12 4095 255 240 127 (ξ ο4 ε5 γ8 γ9 ε6) (τ ε5 γ8 γ9 ε6) ξ0 = true := by
  decide +kernel

-- params: depth 12 tokBits 12 tokMask 4095 perChunkM1 255 steps 102 chainFuel 71 nfixed 1179
def ο5 : Nat := 0x80088b00000000000000000000000000000000000000000000000000000000000010360000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038ffbffffff97defbcf22ffdfafad767fbff
def ε7 : List Nat := []
def δ0 : List Nat := [0x210030,0x810030,0x820030,0x10450,0x100450,0x90050,0x9210,0x81210,0x801210,0x108210,0x208210,0x90210,0x210210,0x810210,0x108410,0x208410,0x408410,0x210410,0x410410,0x120410,0x420410,0x409010,0x421010,0x481010,0x490010,0x810060,0x820060,0x81220,0x801220,0x108220,0x90220,0x810220,0x900220,0x108420,0x208420,0x408420,0x210420,0x410420,0x120420,0x420420,0x409020,0x421020,0x821020,0x481020,0x490020,0x920020,0x81240,0x801240,0x108240,0x208240,0x90240,0x810240,0x900240,0x108440,0x208440,0x408440,0x210440,0x410440,0x120440,0x420440,0x821040,0x481040,0x490040,0x920040]
def δ1 : List Nat := [0x71,0x2b0,0x100b0,0x10130,0x630,0x20230,0x400230,0x1430,0x80430,0x18030,0x110030,0x180030,0xc00030,0x650,0x400250,0x1450,0x11050,0x18050,0x30050,0x390,0x10190,0xa90,0x400290,0x18090,0x710,0x1510,0x11110,0x201110,0x220110,0xe10,0x40610,0x402210,0x440210,0x1c10,0x80c10,0x5410,0xc0410,0x880410,0x15010,0x111010,0x301010,0x1c010,0x38010,0x888010,0xa80010,0x700010,0xe00010,0x660,0x20260,0x400260,0x1460,0x800460,0x11060,0x101060,0x18060,0x4002a0,0x8080a0,0xc000a0,0x720,0x20320,0x800520,0x11120,0xa00120,0xe20,0x40620,0x22220,0x402220,0x60220,0x440220,0x1c20,0x5420,0x804420,0x880420,0x101820,0x111020,0x301020,0x1c020,0xc04020,0x38020,0xa8020,0x888020,0x700020,0xe00020,0x3c0,0x4002c0,0x740,0x20340,0x800540,0xe40,0x40640,0x22240,0x402240,0x60240,0x440240,0x1c40,0x804440,0x880440,0x101840,0x111040,0x301040,0xc04040,0x38040,0x888040,0x2a0040,0x700040,0xe00040]
def ε8 : List Nat := [0x420b0,0x240b0,0x2400b0,0x4930,0x40930,0x400930,0x24d0,0x420d0,0x240d0,0x4950,0x40950,0x400950,0x104150,0x840850,0x24e0,0x420e0,0x240e0,0x4960,0x40960,0x42160,0x840860]
def ξ1 : List Nat := [
0x7d07e0eb0e909507d00001900c05905601b05100205701105c05302f03202d00f12812a0830920cb0d30dc0dd12e09400007006f07103400c05d05603705100205705301100601200f0040bd0820c50c40840940d30dc0c112d0bd00004304002100d03e0e40c40810c400004503503e0c80c50810c50000390200350820800c508200001e00b02201704304002101601400804203e01a00e00d00a0d70e30e412a08b0de12a00002c02b01d01802302201c02a0240130e70d40e607212812800004b01a04c04902002c02b0230b30b512211300006502806c06904404a04302104003f00e06804c02002c02b02303002f06a06403100a00900604b04905905404203e01a05f05e0501130a70aa1081071060960a11220fd13b1150b30b40b212509600006500c06801f06c06203d04304002109909c09d10709900004b01a04c04902005b05402702c02b02309f0a10a410b10000003302f0250030290260111000f80fe11311300002500302901103302f02603202e01011311711913a113,
0x8b0730d20ca0db13113100006500c06801f06c06203d0430400210ac0b00b111f0b100006502806c06904404302103f00e05004a04004c04903002f00600502602500305305100205901a05a05402002c02b0231060b90bc11f11e1200b511611213b0a70f807b0f40a00a210b03f00007707b07b00006502806c0690440400970a70aa0f20a700000a00903002f00606a0640310fc0fd0ec13b13b00005305100205a05402001d0f40720a20bf0bf00002901103302606502806c06904404a04302104003f00e04c04902003002f00600500301701500d04f04d03a05100205305f05e05005d05a03904203e01a02c02b0231171190960ed0a70aa1081071060a10fd0ec0f71031131241290b61110ee1250a90b20bd12210600005901a05a05402002c02b0230b40b61220b600001900c05905601b05100205701105c05302f04e04606e06d05f03202d00f06905a05402002c07d12812a0830920d30dc0dd0721290770eb09412e07f0b60cf12900004c06806e05f06d06b04f05d05a039,
0xdf0e10e213408a0ca06400004c04806806201f06e06d05f12708908a0eb0eb00005c02f05100205705301103202d00f0dd0d30dc12712700005701105303202d00f1180ee1360ee0000570530110b613511813500005b02705901a05a05402002c02b0230a40a00a210b0a400005701105301200f0040ff0ee13513500005b0540270b80b60b600000902f00500306d06104705a05402003600a03b03006b06303506806201f06a0640310061151161120fa03f1310bf07b0fb1000c00c908f0df0e10e208a1340ca0c900005306e06806201f0c30c908a0c900003401f05d05a0390530880950c30c000006701806e06005105905401a0f50f60a00bf00006701806e06005105905401a09910d0790f50f60a00fa00007707907900006d06104704b01a04c04902006b06703802101e00b03703400c0fb09f0a110d0fa09810d00002602500306d06104704402704b04c04902002304301e03d01904203e01a00900700203002f00603102e00803f0bf07b0f80fb0a309f0a10c60c70c0086,
0x8f0df0e10d512b0df00000605a0540200c101208f01200000605b02705905401a02c02b0230940740c101209108d0e709400001e00b04304002104203d01902301d0180650d70e40740860d407400005100205701105300601200f0040d30dc0cb0c112d01200001b01903703406506200c06b0670380830840850e806500002901103202e01005603705d05a03902606502806c06904402105004a04004c0490200fe0ee13a0a80a90ed0b90bc0f11200b50b90000630610050990f90780790790000030020010a406409910d0fa0bf11007806400005100205701105c05306605806e06d05f01a04c04902002c02b02300a00903002f00600500304203d01b00c04b04801905004a04003f0f40ff10110a10f07709f0a110b1351151161120c90ee0641280de1270860830870e506400005401a05905601b00e00a00d00b00504304002105505200804203d01900608d0920de0d60e41320860ca0de00005d03905a05402003600a03b03006b06303506a06403106806201f0060eb09508f,
0x3703400c04304002100e00d00a04203d01906706001802c02b0230660630150a90160140081041050f909b09810710209a0f510b0770790780320f011c07c1380f900006605806e06d05f0a904b04801904c04902002a0240130230b61211261130ae0b51370f303200006e05106b06303506706001805603705d05a03904203d0190430400210b10640320720d10990f61050f50a80a909a1070a900000a0060050030010530510090070020550520080f40fc0f70d10d00d30d20be12c0d100001e01d00104a04700b04c04801f0650750d10d80890d100000a00903002f00500300603102e0081151161120ec1390ec00000500306601506b06303500a00903002f00603102e00807707903f0fc0fd0f71041050780321151160ec13903200005c02f05705301103903404c04806806201f06d06b04f0b611a1180b909403208808908a0e903200005c02f05100205701105303202d00f0120df0dd0d30dc0cb12e03200005d03905a05402003600a03b03503000600500303102e008095,
0x4c04902004403e02706b0670380a904304002103703400c0b61261130ae0b50b712311f0ab1230000660150350630610050a903700c00e00d00a04304002104203d01902602500302c02b02304902006e05f0f903903404c04806806201f06d06b04f11c11d1140ab0af11b11f0ad1221370f810b0a110f0cc07408808908a0e913700005d03905a05402006b06303500500300a0090060680260f905b05602801701500d0160140080c309209508f0e20d50da07e0c20930e00cc1300cc00012f0920920000530f91270c30c300005401a05905601b00600500301701500d04304002104103c01408d0920d50e00cc0e413309200002c02b01d01802201c02302a0240130e70d40e60ce12f12f00004203e04b04901a05f05e05009e09f10e10e00004403e02705f05e05004b01a04c04902002201c02302a0240130a310e09f0a11090f313713700006605806e06d05f04b01a04c04902002c02b0230990f90a410d0bf10a10f07707809f0a10fa10b03207a0f900006b03506100503901f,
0x5a05402000500300a0090060550520080a40ff10112311c11d1141371151160ee0bb0ba11f0cd0480c308f0d50da0ca1320c30000d102201704304002101e00b04103c01405b0c30650e30e40cd0d71330cd0000f90770d11351231230000630610050a900a00903002f0060f907702c02b02301d01805b0560280d102101e00b11413711511607b0ee0de0e70d40930730d705b0000d10770770000530510020f90720f40d10a40d100000a00903002f0060050030f905901b05b02805d05603703a03802b1370fc0fd0f70df0740920c30160a50a60a810c09200001701500d0160140081030ef13801600005c02f05305100200500300a0090060f903102e0080480df0dd0d30470d50da0c112b0df00004c0490200f905f05e05004d04702504403e02708e0760ea0d90900470000570530110f90ff0c30c300005a0540200060f908f0df0c10df00005701105c05302f0f90a40ff10110e13713700003903404c04806806201f06d06b04f08808908a0e904800006e06d05f04b048019,
0x5f05e0500f90490420ea04900005905401a1260f908d0f900004203e01a1260f908b04200004b04901a1260f908c04900000500300a00903002f0060740f90c303102e0080fd0f70fc0d50da0db0c112b0f90000581260b50df07711312f12600004b04901a0631260b312600004c0490200631260b50b500006312611311300006e06d05f0a90b612612600006e0660580a90b61210580000630b60b600006601506b0630350a90f90f70c30fc0fd03700c03903401f00e00d00a04304002104203d01902c02b0230770780d111c11d0ec0ab0af11b11f0ad1220920630000f90f70d10df0740740000d10c30fd0fc0f70df0df0000770d10f70780780000060050030f90c30f70f700003002f0060f90c30fd0fd00000a0090060f90c30fc0fc00005701105c05306601506b0350630610a903002f0f907703905d0560370430400210d1]

theorem Ψ5 : ∀ v, v < 24 → (Tm 0x8d3).testBit v = true → v < 4 ∨ (7 ≤ v ∧ (0x8d3 : Nat).testBit (v - 7) = true) := by decide
theorem Ψ6 : ∀ v, v < 24 → (Rm 0x8d3).testBit v = true → 4 ≤ v ∧ ¬ (7 ≤ v ∧ (0x8d3 : Nat).testBit (v - 7) = true) := by decide
def Δ4 : Γ 0x8d3 ε7 δ0 δ1 ε8 = true := by decide +kernel
def Δ5 : η 12 12 4095 255 102 71 (ξ ο5 ε7 δ0 δ1 ε8) (τ ε7 δ0 δ1 ε8) ξ1 = true := by
  decide +kernel

-- params: depth 12 tokBits 12 tokMask 4095 perChunkM1 255 steps 208 chainFuel 86 nfixed 1179
def ο6 : Nat := 0xab000000000000000000000000000000000000000000000000000000000000005e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038fffffffffffffffff7f7fffbff7f9bdf77
def ε9 : List Nat := []
def δ2 : List Nat := [0x400070,0x800230,0x420030,0x820030,0x480030,0x900030,0x80250,0x800250,0x100450,0x400450,0x400850,0x204050,0x820050,0x480050,0x900050,0x84210,0x104210,0x204210,0x210210,0x810210,0x900210,0x210410,0x410410,0x120410,0x420410,0x24810,0x204810,0x210810,0x410810,0x420810,0x124010,0x490010,0x920010,0x200260,0x800260,0x400860,0x820060,0x480060,0x84220,0x104220,0x204220,0x210220,0x810220,0x900220,0x210420,0x410420,0x120420,0x420420,0x24820,0x204820,0x210820,0x410820,0x420820,0x820820,0x124020,0x490020,0x920020,0x84240,0x104240,0x204240,0x90240,0x210240,0x810240,0x900240,0x210440,0x410440,0x420440,0x204840,0x210840,0x410840,0x810840,0x420840,0x820840,0x124040,0x490040,0x920040]
def δ3 : List Nat := [0x71,0x100b0,0x10130,0xa30,0x20230,0x400230,0x4430,0x100830,0x14030,0x30030,0x110030,0x300030,0x500030,0x10150,0xa50,0x20250,0x400250,0x80850,0x100850,0x14050,0x30050,0x110050,0xa0050,0x220050,0x500050,0x10190,0x400290,0x100890,0x18090,0x808090,0x110090,0x500090,0xc00090,0x20310,0x800510,0x11110,0x30110,0xe10,0x40610,0x2a10,0x22210,0x402210,0x60210,0x440210,0x80c10,0x804410,0x880410,0x101810,0x180810,0x7010,0x15010,0x111010,0x406010,0xc04010,0x38010,0xa8010,0x70010,0x150010,0x1c0010,0x540010,0x380010,0x700010,0xe00010,0x10160,0xa60,0x20260,0x400260,0x100860,0x14060,0x804060,0x30060,0x110060,0x500060,0xc00060,0x101a0,0xaa0,0x4002a0,0x180a0,0x1100a0,0xc000a0,0x20320,0x800520,0x11120,0x30120,0xa00120,0xe20,0x22220,0x402220,0x60220,0x440220,0x80c20,0x804420,0x101820,0x180820,0x203020,0x15020,0x111020,0x406020,0x1c020,0x80c020,0x54020,0x444020,0xc04020,0x38020,0x70020,0x150020,0x2a0020,0x540020,0x380020,0x700020,0xe00020,0xac0,0x4002c0,0x1100c0,0x20340,0x800540,0x11140,0x30140,0xa00140,0xe40,0x40640,0x2a40,0x22240,0x402240,0x60240,0x440240,0x80c40,0x804440,0x880440,0x101840,0xa840,0x180840,0x15040,0x111040,0x301040,0x406040,0x222040,0x1c040,0x54040,0xc04040,0x38040,0x888040,0x70040,0x150040,0x2a0040,0x540040,0x380040,0xa80040,0x700040,0xe00040]
def η0 : List Nat := [0x210b0,0x410b0,0x810b0,0x420b0,0x2400b0,0x42130,0x108130,0x408130,0x409030,0x421030,0x841030,0x842030,0x248030,0x210d0,0x410d0,0x420d0,0x2400d0,0x102150,0x48150,0x841050,0x842050,0x248050,0x210e0,0x410e0,0x420e0,0x820e0,0x2400e0,0x42160,0x48160,0x408160,0x9260,0x49060,0x841060,0x842060,0x248060]
def ξ2 : List Nat := [
0x7c05004405f05e05104903d05203005d05a03705b05602202501e01711f19409a09011211410817e1830a70f418300006c06904204e0900ab0e209000008007f08107106a0280d808d08e0e719400005502105b05602206c06904203d03c0080cc0d00d61560d000006302906a06402a0080070050ce0d314f19000005b05402007c07104702f02701f04e04501e0b50b712b1260870880890ad00005502105b0560220080070050b80be12d0be00003903202c02800f05901205402004505004e03802401d05203005d05a03700700600202501e01705b0560220ad13012e1500c70c91491671611881901231250be15000007a07503502c02801000f00706a06402a15018f1521510d315000005004e03803303200505b0550211671500cc15000005b02007c07104705404e04501e02f02701f0b50b70ad12612b0870880890ad00004904e05b05602211b11f0d019300003903202700302c02800f03503100e19113011912812e18919200006302906a06402a0080070050bb0c012d191,
0x6302906a06402a03d03c00807107902c00f06b06203202807a07503511f0b70c412813012e11e13f0ce0d315610f0910930981001030dc17909100008007f08107c06e06d05f04904e05b0560220d80911150ea0ed0a709100008007f08107c04904e06906402210f0d80910ea0ed0a810f00007107906c02700304304102e0280680610180930980990f910f0dc17510f00006302106402206c06904203d03c0080b90bf0c31320c300007102802700306806101805e05c04302f02e02506c0690420ae19112815018b14213f0c318b00003903200302c02800f02e02507802007104705003804501e02f02701f06302906a06402a03d03c04003b01205d05203007a07403406c02401504e04a02305905601400800700507c05f19015414a1521641920b60b714112613808708912b0bb0c01320b218318818e0b115c15d0cf14f0e909a08c0970e308c00006c06904202f07c07904f0e90ab0900ec0ac0e900003d04306a06402a0e90ee0a90e900006305901309508c0970de09700004e,
0x4903d07503506906402205905601401601501104e07a0740340c312319014a1521541920b712613814108708912b0c01350b108c1940d00901141121081820a80a61090e217817800007104707c07904f03903202c02800f07a0750350a00ac1021001820d000007c07104706600f06b06203207a0750351560a00d310110318208c00007a07403406c05e05c04304e04a02307c18e0b11680d008c15d15609a0d30b100006d0600450710790280270030f715608308d08f0f915600007104707c07904f0280a00ac0e70d300006e06d05f04904e05b0560221150df0e20a715600007802007c04704501e05003804e04a07102700303903202c02800f02f02e02507403407a07503502402301506302906a06402a03d03c00801c01a01006c03703101805e05c0430590560140070060020ca0cb14916715d0910ae19112813012e13f18e18f13718b0ce0d315615a0b118a1420880bd12312300005c05802c02701f02f02e02516014d16418b18b00004e04707c04f02700303902f02e025,
0x220080070051150ed09e0a10a70fd03e00002c03906e05f06004506d05007104707c07904f06600f06b06203202807a0750351901521540df1820d31150f71130821720b70c412f13111918f0df00006b05006e05f06d05d0520301431450e417217200006e05f06d06b05007a07503506200f0670660160590540120d011511318210110c09d18200006000206600f06b06203207a07503502807302a07c07904f00706902206404500604a00c05104903d03e03a00911412412f13118f1190c10c41341351180d108f0d00960df0f31071081700df00008007f08107902802f0780710200d808f0e70ec09f08f00007802007c04705004e03806e06d05f05905401206706601607302a07a07503508007f0810710790280b60b71411450b40ad1390c118f1140d808d08f0e711400004904e0690640220d01140df0e20a811400007107903903202c02800f07a07503508d08f10210018211400000302c00f03903202807c07104704501e04a02303802f02701f06a02a05f05e050044051,
0xa800007802007c07104704e0ca0cb0ed0a200006302106402206c06904203d03c0080a20a80ab1040ab00007802007c07104704a02305003806000206600f06b06203204e06302106402206c06904203d03c0081780df0ca0cb15d1670ae12412f1311700961020ed0a20a80ab10409600007104702c00f03903207503508007f08102807a07403407302a07c07904f04a04900c0a00ac1001021790d80dc18e0c10c413410200007102c00f03903207503502807302a07c07904f04a00c00707a0740340640490930fe0ac1001021790dc0c10c41340db18e09611b09600007a07403405004e0380330320050690630211141811110fe0a20fe00004900c04e04a02306906402210710b0a811400006004506d06b05007106606200f1700f711303e0931010dd17000007104707c07904f03903202806600f0620600020a00ac1021010f20dd17000007802007c04707104e0b60b70ae11f0ae00006600f06b03206203503000d12f1310dd1710dd00006e06d05f04e05402005502105b056,
0x4900c00800700506e06d05f05b05502107802007c07104704a02305003804e07a0740340ab1780a00ac0f910e0d009a0d31551530d40d715914f16c0cc0fe0b60b713814111f18e0d00001690a80fe00007802007c07104705003804e04a02306600f06b0620320ca0cb16715d0ae16912f13110209a00002802700302e02502f0680610180c319112813f0e117516900007c06b05006e06d05f06200f06706601605905401209a16916c0d015315f0c70d000004501e07802007c04707105003804e04a0231140f61110820871790df1780ca0cb09316715d0fe17800006b03206606200f07a07403402802700307302a07c07904f04a04900c1551531810a81911280881780d40d715917800006b03206606200f0280270030a20df15515314a1780df00007802007c07104704a02305003804e0340300090b60b71381410e216f1790000a819217800007302a07c07904f00800700506e06d05f04e05b0550210d40d714f16c0ed0cc0df00006600f06b06203207a07503511a12f13118f,
0x506e06d05f03403000905b05502104e17c15914a15219212f13118f1190c10c413412d14516f0b80e212d00007302a07c07904f04a04900c0d40d715915900006f06007606707e07d06e05601405905401201000800506b06202700303903202c00f03503000d02800704802907302a07c07904f02b02600904a04900c0f810d1160820a609d0870ff0fd1030dd19112813012e0881710dc0db0a31070af1920d40d717b15917b00003903202c02800f15415219219200006200708007f0810640e80e60d80af0af00006b03206606200f07802007c0710470960d009a1021551530fe18209f0a00df10200007802005003804e04a02306e05f05905401206706601606d07c07104706206000203903202c02800f0ca0cb16715d16c0c715f1820f00a00f208217019113012e10210200007802007c0710470b60b708d0fe0ca0cb0ae09a00006b03206600f0621551530e81820fe00007802007c04707104e09f0a008d0e208d00002802700302f02e02506b03206606200f07302a07904f,
0x7601307b07203c00800700504003b0121021070ab0e10a40a91051060fd09b0e100001f02e02503903802f03703101806000206b0620320280270030fc10e1101691801241310880741280e100002f02e02502401d07907302a04003b01205104903d1641610d40c515b18e00007302a07c07904f06e06d05f04a04900c07a07403404e0c10c41451340be18e11f07400002700302803503100e1280dc17317300006f06007606707e07d06e05601405905401200800700506606b06205b05502103400904a04900c03903202c02800f03503000d02f0f810d1160820a609d0fd1011030a10dd17c0c319110713012e1541710e110700002701f02e02502f0630210690640220080070050fc10e1690a81900ec0cd0d114f0d100006606200f1530a80a800004802904f04c02d0760720130a30aa10515400004501e05003804e04a0230f611110b08208712d12d00006b06203903202815515419015500002700302c06600f06b06203207a07503502807302a07c07904f04a04900c008007,
0x6b06000206606202700303903202c02800f1030f21010f90820dd19113012e17312e00007606707e07d06e04c04701205905601405b05502100800700510d11609c0a60a10fd0a700006e06d05f05602205402005b0550210080070051150c60a709e0a10fd0c600007c07904f0ac1540ac00004501e05003804e06d03400905d05203007e06e05f05704a07d07b05e04c04701206c0690420240230150f611110b11508208717c17e16d15e16b0c60d615c0c600007802007c04704501e04a02305004e03807106b06000206606202700303903202c00f02e02503703101803503000d02f0280790ca0cb14915d16718e0e11171070931030f21010820dd0c319112813012e13f08818a17111e0dc09811700002e02503903803703101806206000207e07d06e02f02802700302300a01f02b0260090ab1060fc10e11016918012414614d0880be12812a11718411700006302906a06402a03d03c00800700507104003b0120760720130a40a91040fd09309b10510600006302906a06402a,
0x3202802e02502f0370310180c916616514e1631570ce14d1081540f711311508209e1010dd0c319112813013f11e18a15700005b02005905401202409e09d0eb09e00002402f04f04c02d02a01406a06302905104903d00800700504003b0120ab0eb0ec0aa0a50a41080fd09b10800005905404003b01207d07b05e0c70c516b14e00002e02503903803703101807200402f02701f07d07005306a06302905905401207e0760671170c91660c60ab0f30fc10e11016518014b14d14e0ce0c716311700007b07704102502401d04003b0121651610c516500008308508500006302906a06402a04904500605004e03803d03c00800700503b07d07b05e0340300090590540120240230150ac0a40a91140f31111040fd08209208716b17c0c715c0f30001540c60c600005b05404203b02007d07b05e0c90c816b0c900003902f05004e03803602404f04c02d1661671620d516600005b05402002f02701f12e09e0fc08308512e00007c07104c04701207e0760670ac12e0a009c10d154000,
0x6a06302904501e05004e03807c07902700302c07207000406600f06b06203203503100e07e07606708007f08102804f04c02d02a01403403000904a04900c0ac0a40ed0f61111140d708208514a1521920fa08612f13110218913e0d81190c20bc16f13418900006302906a06402a0080070051730a40a90fd17300002701f02e02503903802f02c02807e07606706000206606b03207c07907304f04c02d02a01401000f00706205104903d03f03a00d0d10fc10e1101690ec10013e12412f1310d70d41901730c20bc08715b15111a13518717300007802007c07102304501e02701f02e02503903802f06000206606b06203207907305103d04003b02404701202c02800f07606707e07d06e04f04c02d02a01404a04900c04e0340300091171570ca0cb16615d14903e0ab0a20ac0fc10e1101690ec12412f1310d415b0c50eb09c10017307413e1460c20bc0be13411f18515700015403e03e00007e06707607201306a06302901f06004506b05006e06d05f06606200f027003039,
0x11111410408208717c15d15c14c0d515219212f13118611a11909916b0cf1180c10bc13e0bc00006302906a06404e04501e03d03c00800700504003b01207201302401f02c06600f06b06203203503000d08007f08102802b02600907e07606704f04c02d02a01404a04900c0d40d61580ac0a40a90ed0f61141040fd08209b0870851050eb0e50d515219212f1311860d811908f16e13e0c20bc13413400002701f02e02502f06000206b03206600f06203503000d0fc10e1690ec12412f13119008715311a18615800007606707e07d06e05905601405b0550210080070050d616316d0cf0cc14f0d600006302106c06904207b07203c0cd0d61580d600007807302200601000800700505b05506906302106e06d05f07c07904f02802700306000206600f06b03206203503000d0d40d214715114f0cc0cd16c0d714a19212412f13111a1860d400002701f02e02502f06000206606b03207907302a01000f00706203503000d1731890fc10e1690ec12412f1310d419008715111a1860d4,
0x17e17b16d19015217d10110c09d12e00007905c05802c17b18209816017b0000ab10410400007807302200601000800700505b05506906302106e06d05f07c07904f02802700306000206600f06b03206203503000d0d60d214715114f0cc0cd16c0d714a19212412f13111a18614700006302906a06402a04501e05004e03803d03c00800504003b01207201303400907902402301502c02806600f06b03207606707e07d06e03503000d06200706c05905601405e05c0431690ac0a40a90bc0f61111141040fd12d08209b08508710508617c09808815c15219212f13113e1461860bd11a1180990cf16810400002701f02e02503903802f06000206b03206600f06203503000d0fc10e11016912412f13108716419015311a18616900002802700302f02e02503703101814a16418016400006302906a06404501e05003803d03c00803400904e04a02401502301f00a04f04c02c06600f06b03203503000d06202806c07d07b05e05905600707907302d02a01407e0760670ac0a40a90f6,
0x6e07606704f04c02d04a02304e02701f02f02e02507807102015407e06f06019014815316d1630d515d0ed0ac0fc10e1210820841250b60c312716300004e04502501701e04d0460181261250d917412500008007f08104e07c07104c04701215407701d07607201306806101806a06302902f02701f1210c30360520d811f0b70b313b1331750bb12b12100003602405004e03903802f04f04c02d13c1411400c203600006703606d06b05004c04701215412105213d1430b312100003500d03400905d05203005805701118618518813605200007e06d07c0710471541211200b712100015715514712e1540ab13415400006004506b05006e06d05f07c07904f04c02d07e0760671540f711311503e08208712f1900d70d516315400002700302c06600f06b06203203503000d02804c02d07c07904f07e07606714a15219212f1311721861190c20c413e12f00006004506b05006d05f05d05207e07d06e02c02803503000d06200f0670660160590540121041540f711311508212e087,
0x5b05502104f04802902f0f811610d09d0a60e81030fd1901720a10a30ec0a600007807302207d06e07e0760670540120590560140070c90d61020d211610d09d0a60e60e600007807302201000f00800700507a07503503605b05506902108007f08106d07c07904f02800315407207000402f02701f06a0630290ab0ad0c90d61020d215114f18f0cc0cd0d81200d714a08905c0830fa0fc0a407500002501704e04501e03903802f05c05d05a0370360f40f60ac1100ef17a05c0000780710200ca0c90c90000230150241460340300090360ad0ae14e15c11c1850ad00007c0710471540cb0ae0ae00015407c04f07906d0ad1291901630d70b01200ad00014603603600007807105b05402015407e07d06e0b60c30b514614600007c07104c04701215407e0760670b70b313e05300002800304501e05004e03807200407d07005305b05502105905401215402f02701f07e07606706a14a0ec0ac0f611111408217908708908312912c0b80b412b0da13e08e12900000206606200f07d,
0x3613a02414614405905404003b01205f05e0510cb18e15d18d11c0c70c516a18e00007c07104707e07606704e04a0231440871380ae0cb13e15d0ce0ce00002502401d14614413a13a00002402301514614413713700005905404003b04c04701215405f05e0510b40b20b314414400002301507607201303403000903602402701f02f14605905401215406a06302906e06d05f1371331850bb11c12b11e0c708808b0ce16c0ce00007c07104c04701207701d07602402301514601b01900b15416514e15c1380b70b313b11d13718c13800004e04a02303403000903602414605905404003b01215405f05e05113818511c0b40b214413800004501e06e06d05f04e04a05905401215407e07602501d0670660160230150241460340300090360531261451380870b413e13a1390750e606b0ae14e15c11c18513900014615406600f06000206b06203203503000d03606d0a608d1010e80f21031901710d30e406b00006f06007d06e07e07606705401205905601406b062032008007005,
0xac11006400001f01e0010f10da0f10001220280270031461540a00830da1150ac0a70f908d0a700006402a06a06302907607201314407c0710471220280270031461540c00bb1330b71770a00830da1150ac0a70f908d06400006e06d05f14612215405b0550210720700041151560a10fa11500002300a02f02701f14602b0260091221370fb0fc0da16e0da00012202501704e04501e03903802f0ab1770830f40f60ac11015d16312917700003703101802502401d07e07d06e04f04c02d04e04a02314603403000903608712213716418019016116d0d515d19318515d00002300a02f02701f14606a06502b1370fb0fc0da17717700015408712208908808900012208708700004e04514601f00102501e01706806101813a0821221260530a00ab0d90f10f417512200006200206d04507e06f06007c0710470f20f70f80a00a000004e04501e14607c07104707614402402301501b01900b13713a1540ce1260b718e16514e11d15c18c15c00007c07104704e04a02303703401b137,
0x12208902f08308900002f0890ab0f102f0000a70ab0ab00013e02f0890710730a70a700007c07904f0d60690d704f0000d613e10210200007907302a02f13e0c107300006e06d05f06905516c06900002f13e13e00002f07107100005b0550211660d20cc0550000690630211660d20cd06900002f02701f14608912b02f0000c912208715408908a1540000080070050c90d214f0d200001000f0070c90d21511510000c90890890000c91551550000780730220d61660d20d20000c91660d60d60001660c90c900012208715402f02701f14607907302a16615c08908a12b0640711591640f10ab13e0c10a716600007e06707607201314406a06302913e1330bb13e00012202501704e04501e03903802f0830a00ab1290f40f61640ac11016400007c07904f04e1460340300090360871221370d715911f18515900007c07104715404f0480290760720131440b70ba13307100007e07606714407907302a12202501704e04501e03903802f06405313913e0c10a70ab0f10830f40f615d,
0x6806501b0170a713713a13901514417613a0000241460ab1440120e01440000240230150ab01210a01500004c04701204e0c909c01200002804f0ac0c90720e70c900015507213913900004b04600e15102f1540480d206902c02800f0ac07607201310204c04701204e17f09410010509c07200004e0ac0ac00004e04501e0ab0890f604e00007706f0171020890f5017000]

theorem Ψ7 : ∀ v, v < 24 → (Tm 0x963).testBit v = true → v < 4 ∨ (7 ≤ v ∧ (0x963 : Nat).testBit (v - 7) = true) := by decide
theorem Ψ8 : ∀ v, v < 24 → (Rm 0x963).testBit v = true → 4 ≤ v ∧ ¬ (7 ≤ v ∧ (0x963 : Nat).testBit (v - 7) = true) := by decide
def Δ6 : Γ 0x963 ε9 δ2 δ3 η0 = true := by decide +kernel
def Δ7 : η 12 12 4095 255 208 86 (ξ ο6 ε9 δ2 δ3 η0) (τ ε9 δ2 δ3 η0) ξ2 = true := by
  decide +kernel

-- params: depth 12 tokBits 12 tokMask 4095 perChunkM1 255 steps 340 chainFuel 38 nfixed 1179
def ξ3 : Nat := 0x8002b000000000000000000000000000000000000000000000000000000000010147e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038ffbfffbffdffadfe7bf7fffffaffcfbfff
def δ4 : List Nat := []
def β5 : List Nat := [0x930,0x80230,0x200230,0x800230,0x204030,0x480030,0x200250,0x800250,0x204050,0x120050,0x4910,0x400910,0x104110,0x480110,0x84210,0x204210,0x90210,0x210210,0x810210,0x900210,0x24810,0x204810,0x810810,0x420810,0x820810,0x490010,0x100160,0x400160,0x200260,0x204060,0x810060,0x420060,0x4920,0x400920,0x84120,0x104120,0x480120,0x84220,0x104220,0x204220,0x210220,0x810220,0x900220,0x204820,0x210820,0x810820,0x820820,0x490020,0x4940,0x400940,0x84140,0x104140,0x480140,0x84240,0x104240,0x204240,0x210240,0x810240,0x900240,0x24840,0x204840,0x810840,0x820840,0x124040,0x490040,0x920040]
def β6 : List Nat := [0x71,0x8000b0,0x330,0x530,0x10130,0x800130,0x630,0xa30,0x400230,0x4430,0x14030,0x804030,0x110030,0xc00030,0xa50,0x20250,0x400250,0x80850,0x14050,0x804050,0x110050,0x880050,0xc00050,0x390,0x800190,0xa90,0x400290,0x100890,0x808090,0x110090,0x500090,0xc00090,0x710,0x20310,0x1510,0x800510,0x11110,0x201110,0x30110,0x220110,0xa00110,0xe10,0x40610,0x2a10,0x22210,0x402210,0x5410,0x804410,0x880410,0x180810,0x15010,0x80c010,0x54010,0xc04010,0x888010,0x150010,0xa80010,0xe00010,0x360,0x10160,0x800160,0xa60,0x20260,0x80860,0x14060,0x804060,0x880060,0xc00060,0x101a0,0xaa0,0x1100a0,0xc000a0,0x720,0x20320,0x800520,0x11120,0x30120,0x220120,0xa00120,0xe20,0x2a20,0x60220,0x804420,0x880420,0x180820,0x15020,0x111020,0x406020,0x1c020,0x80c020,0x54020,0x444020,0xc04020,0x38020,0x888020,0x150020,0x380020,0xa80020,0x700020,0xe00020,0x8001c0,0x20340,0x800540,0x30140,0xa00140,0xe40,0x2a40,0x60240,0x440240,0x80c40,0x804440,0x880440,0x180840,0x15040,0x1c040,0x80c040,0x54040,0xc04040,0xe0040,0x380040,0xa80040,0x700040,0xe00040]
def δ5 : List Nat := [0x24b0,0x204b0,0x2004b0,0x210b0,0x410b0,0x2400b0,0x42130,0x48130,0x9230,0x801230,0x208430,0x841030,0x248030,0x24d0,0x204d0,0x2004d0,0x410d0,0x42150,0x208450,0x408450,0x49050,0x841050,0x24e0,0x204e0,0x2004e0,0x210e0,0x410e0,0x42160,0x12460,0x208460]
def κ7 : List Nat := [
0x430650680ba0ba00002d06f0740b90b900002406f0730b80b80000240540580b70b70000170540560b60b600004806d0770b50b500002206d0730b40b40000220520580b30b30000150520560b20b200001504804b0b10b100001503e0410b00b000003d05e0680af0af00001404704b0ae0ae00001403d0410ad0ad00000805e0610ac0ac0000080140170ab0ab0000660aa0660000730a90a90000560a80a80000520a70a700005e0a60a60000470a50a50000430650680a40a400002d06f0740a30a300002d0610660a20a200002406f0730a10a10000170540560a00a000001702d03009f09f00004806d07709e09e00002206d07309d09d00002205205809c09c00002203e04309b09b00001505205609a09a00001503e04109909900003d05e06809809800001404704b09709700000805e06109609600000801401709509500004d09409400005609309300006d09209200005209109100006809009000005608f08f00006d08e08e00005208d08d00003e08c08c00000808b08b,
0x5d06b0790ec0ec00004605d0690eb0eb00002004604c0ea0ea00001a06b0720e901a0000070460490e80e800000205d05f0e70e70000020070090e60e600000106b06c0e50e50000010020030e40e40000790e30e30000760e20e200004c0e10e10000710e00e00000270df0df0000400de0de00005f0dd0dd00002b0dc0dc0000090db0db0000790da0da00004c0d90d90000710d80d80000270d70d70000160d60d600005f0d50d50000090d40d40000060d30d300006c0d20d20000210d10d10000050d00d00000030cf0cf00006b0ce0ce00007a07b07c0cd07c00004d0740770cc0770000430650680cb06800003004b04d0ca04b00002d06f0740c906f00002406f0730c80c80000170540560c70c700001702d0300c60c600004806d0770c50c500002206d0730c40220000220520580c30520000150520560c20c200001504804b0c10c100001503e0410c003e00003d05e0680bf0bf00001404704b0be01400001403d0410bd0bd00000805e0610bc0610000080140170bb0bb,
0x2a05105911a11a00002102a03211911900000c02102511800c00000506c06e11711700000302a02b11611600000300500611511500005d06b07911411400002004604c11304600000200700911211200000102002111111100007911011000007610f10f00007110e10e00002710d10d00004010c10c00002b10b10b00000910a10a00006c10910900002110810800000310710700006a07807910610600005b07607810510500003b04c04e10410400004207207610310300006307107910210200002703903b10110100001f0710721001000000180250270ff0ff00004004904f0fe0fe00003f06e0760fd0fd00001606e0710fc0fc00000e0160180fb00e00001105f0620fa0fa00001102b02f0f90f90000090110130f80f80000060350360f70f700000600900a0f60f600005106c0780f50f500002a0510590f40f400002102a0320f30f300000c0510550f20f200000c0210250f10f100000506c06e0f00f000000500c00e0ef0ef00000302a02b0ee0ee0000030050060ed0ed,
0x7607814507600004f05b05c14414400003c04404514304500006307107914207100002703903b14103900001f07107214014000001f02702813f13f00001802502713e13e00004004904f13d04000003f06e07613c03f00001606e07113b01600000a03f04013a00a00003505f06713913900002b03503c13813800000901101313713700000600900a13600600005106c07813513500002102a03213403200000506c06e13300500000302a02b13213200000106b06c13100100006a07807913013000005c06906a12f12f00005b07607812e12e00004f05b05c12d12d00003b04c04e12c12c00004207207612b04200002803103212a03100006307107912912900003906306712812800002703903b12712700001f07107212612600001f02702812512500001906206312401900002504a04c12304a00001802502712212200004004904f12112100003f06e07612012000001606e07111f11f00002b03503c11e11e00000901101311d11d00000600900a11c11c00005106c07811b11b,
0x12e1300af11b0000710781100e31050fc11b12e0af0e30000f51050981050000a812611f0930d80fc1001520fc0000c70c209309a0a00db0930000780710e31021060930e30000c70c20a80b20b610a0a80000780711101291300a811000001d05305716505300001202302616416400001003403816301000000b03303716203700000b02902e16102900000405005316016000000402902c15f15f00000400f01215e15e00003707007515d07000001e03703a15c15c00001d06006415b15b00001d05305715a15a00001003403815915900000b03303715815800000405005315715700000402902c15615600000400f01215515500003a05705a15405a00003707007515315300001d05305715215200000d06d07015115100000d01c01e15015000001b03403a14f01b00001003403814e14e00003305005a14d14d00000b03303714c14c00000b02902e14b14b00000405005314a14a00000402902c14914900000400f01214814800006a07807914707800005c06906a14606900005b,
0x861090870820b408900c11905203213e1080291080000860bf06808703213e0820b400c11910802906800007e1150820cf0820000860c20c70140400bd08707e0891150820cf0d200001404b1320140001350d20ea07d10910e0710c70140bd0401090000d20ea07d10908611b1350610bf04003f01410f11716010e0b20ad07e0cf08210e00007d07e1160cf0ed0ee1490cf00011711f0ad1170000e70ea0e40e60960ea00009d09e0ea0ea00000500111b1350871091171601090000e70eb09e0e70001350760780bf1350000e30d21350760bf0d20001060e311b0fc10f0a40ec10207d09a0a00f60da0af11714a07e0d20d200010210611b1290da08f0da0000e311b1060fc10f1400160901141290860b20ad1151161601090bf0e20980a40d20e50f00f31490a40001060e20fd10315a0e200014001611b12004205310e10f0b20b60bf11200110908710f00011b1060fc1400160e30af0ba1111170861601090bf0900e20fd10315a0900000af0900980d209000010610510600011b,
0xd207106810806104001608605213e03910d0b811c0a610c0af1600800f40a30910f50f209d09e1040fe1580990df10c00005209a09c0910df0910000f40f309c0f400012112811d1600d40f60f70960fa0d514e16000016011d11c0850f80d41480d400011d11c0ed0ee0a30f80d41481600000860a61600a512f0a600003913e08612712210d03710d0000ab0ad0ae1211210001571081350d20861090b40b508804a12c05213e03903710d0b20ad12d0d00001350d207110806110906801608607e0820b40b500c11912c0b91210b00d00451570ed0ee0a308e05213e10d0371570000f81370db15508e00001610913515108e10609a1570e01570000821090b50b41190b91210b007e1350d20711080610681400160860d010d0520a215108e1060e215707c08c0d00000b408e09d0d108e0000b400c0ef0f015109d0d11510001090820b411900c0b507e1350d207110806101608606615f12f0a70a20830ef0f00d01510d00000ed0ee1560db0a30a20000a20a309f1020a30001350d2,
0x1320c21320000c20c10c20000ce04b0bb0c613213200003e0c11440c10000ce08608600007d0ea1060e50ec07f0960e608104611b0ce08d0ce00007d0ea0e507f0ec0960e60810b40b504604600010903f13507d0ea0e50ec07f0960e60810b40b504603f00000501603f0bd03f0000711351400c204b0c713500001404b1320400bd04b00008604b0400bd08708911511610715f04b0000ea0e50ec0960e80970980fd01a1061351400e015a1400000861091350d20160710681080610401570d012110c0a60b908a04510b0d30800f40a30ef07c0941560fe0d60990710001350d20160711080611570d010c1090680400a608608a0b904510b0d30800f40a31210b81220ac1280ef1560de09909b1010e00ff1530ef0000ef0f014c09d09e1040ef0000860a20840f60d308b0d30001210ac12801908608a0b81370400a501012f04514d0a20840f60d308b0450001211220800f209a09c1010d714d14d0000f50f209d09e1040d91530f200006111c10a0a60a60001571210d0109135,
0xd80000ce10611b11f0d814a0d800003f0c80b80a910a0b800008613e03907010609a09c0ff1010df15807000003f03913e0f40a309d09e0f10fe1040990700df0700000860ce03f08208713208e0c80d40b30000d400e0ed0b30d40000861020960ed0ee08e0a308e00003f1021550db0960a30dd0dc0bf0770400960000861021391370f91551590f71550000f90f80a30f900003f1391380bf07704013900003f13e0390d40f60f70ed0950a100e0df07000e00003f13202213e0390fd0c110d0910d40f60f70ed09510200e0a10700df1020000ce03f0220c110d0820c50800910f509d09e0920e10910000ea0ec10609110d0000ce0b40c110d0b00b112d0c10000ce0820d41210ac10d1290b80d40000ce0ec07e12110d1020f60b40d40ac0b81290b30000b30b411b0b40000960951021020000e50ec0e60960ec00003f0c50221321440690680ea0fd0fd0000860ce0bf08706808211b0c106800010613213f0e501a0ec0960980e80e60fd09709c15b0df0fd0000ce0b20b310d0c1,
0x603f06f03f00000603f0c80c800009c03f00600a0c20220c50c10df0680d406909100600001b0b40f20b20d10ea0ec10609a09c08d0d709c00003f0860ce01b0b41020890881190f20b21221320c10c808e07e0f409d0f10d114b0d100009c09d0f509d0000860ce01b10208708908900003f0860ce13201b0c10c80b410211b0b504a12c12f12d0af0b008911901a07e08e1510f40f208314909a09c0d70f20000b411b0b512d0b012504a0ea01a0ec10609a09c0ff0d715001a00009e0ea0e501a0ec10609a09c1010b713705a11b0b911a11e03112101b0d701b0001010b61251270d705a05a00003f0860ce10213209e0df0c813711c11d10a15e13700003f10213209e0df0c81370b811b0b711c11d10a1640b70000ea0ec10609c09a1010ff01a13e03913f0df15c0df00003f0860ce1021320821210b30800f40a30700c81370d809d09e0f10fe10409914c0b811b11f0b710a11d15e09e0000ce1271220d714c14c0000ce0820801211060f009a09c0ff1010d80b81271220d714c,
0x820d40c80df0bb0700820000820ce0df0d40c10800820000df0c10c80bb0d40d40000df0c10ce0820820000bb0c80df0df0000bb0c80c10c100003f0060bb0bb00003f0c803203f000]

theorem Ψ9 : ∀ v, v < 24 → (Tm 0x969).testBit v = true → v < 4 ∨ (7 ≤ v ∧ (0x969 : Nat).testBit (v - 7) = true) := by decide
theorem Ω0 : ∀ v, v < 24 → (Rm 0x969).testBit v = true → 4 ≤ v ∧ ¬ (7 ≤ v ∧ (0x969 : Nat).testBit (v - 7) = true) := by decide
def Δ8 : Γ 0x969 δ4 β5 β6 δ5 = true := by decide +kernel
def Δ9 : η 12 12 4095 255 340 38 (ξ ξ3 δ4 β5 β6 δ5) (τ δ4 β5 β6 δ5) κ7 = true := by
  decide +kernel

-- params: depth 12 tokBits 12 tokMask 4095 perChunkM1 255 steps 1106 chainFuel 77 nfixed 1179
def ξ4 : Nat := 0x80888b0000000000000000000000000000000000000000000000000000000001001116000000000000000000000000000000000000000000000000000000000002022c00000000000000000000000000000000000000000000000000000000000000080003ff7ffffffffffffffffffffffffffffffff
def δ6 : List Nat := [0x7,0xb,0xd,0x182,0x8082,0x44002,0x184,0x8084,0x1104,0x5004,0xc004,0x44004,0x188,0x8088,0x1108,0x5008,0xc008,0x44008]
def β7 : List Nat := [0x80230,0x100230,0x200230,0x2430,0x100430,0x200430,0x400430,0x82030,0x102030,0x120030,0x420030,0x480030,0x80250,0x100250,0x200250,0x2450,0x200450,0x420050,0x480050,0x210210,0x810210,0x900210,0x12410,0x102410,0x210410,0x410410,0x120410,0x420410,0x210810,0x410810,0x810810,0x420810,0x820810,0x92010,0x812010,0x902010,0x490010,0x920010,0x80260,0x100260,0x200260,0x100460,0x200460,0x400460,0x82060,0x420060,0x480060,0x90220,0x810220,0x900220,0x102420,0x210420,0x120420,0x420420,0x810820,0x420820,0x820820,0x92020,0x902020,0x490020,0x920020,0x210240,0x810240,0x900240,0x102440,0x210440,0x410440,0x120440,0x420440,0x210840,0x810840,0x420840,0x820840,0x812040,0x902040,0x490040,0x920040]
def β8 : List Nat := [0x33,0x63,0x35,0x55,0x65,0x39,0x59,0x69,0x71,0x100882,0x500082,0x894,0x314,0x200114,0xc14,0x40414,0x800414,0x100814,0x50014,0x300014,0x500014,0x324,0x10124,0x200124,0x800124,0x400224,0x100824,0x18024,0x110024,0x180024,0x500024,0xc00024,0x400244,0xa0044,0x300044,0x400284,0x100884,0x500084,0x704,0x20304,0x220104,0xa00104,0x440204,0xc0404,0x101804,0x88804,0x180804,0x301004,0x2a004,0xa8004,0x888004,0xe0004,0x2a0004,0x1c0004,0x540004,0x380004,0x700004,0x800098,0xc18,0x800418,0x6018,0x22018,0x404018,0xa0018,0xa00018,0x400228,0x1428,0x4428,0x100828,0x18028,0x808028,0x110028,0x880028,0x500028,0xc00028,0x1448,0x80848,0x100848,0x22048,0x202048,0x804048,0xa0048,0x440048,0x300048,0xc00088,0x708,0x20308,0x800508,0x220108,0xa00108,0x60208,0x1c08,0x80c08,0x44408,0x804408,0xc0408,0x880408,0x101808,0x88808,0x180808,0x111008,0x301008,0x406008,0x222008,0xc04008,0x38008,0xa8008,0x888008,0x70008,0xe0008,0x2a0008,0x1c0008,0x540008,0x380008,0xa80008,0x700008,0xe00008,0x800070,0x8000b0,0x800130,0x630,0x20230,0xc30,0x800430,0x2830,0x11030,0x14030,0x804030,0x18030,0x808030,0x30030,0x110030,0x880030,0x500030,0xa00030,0xc00030,0x800450,0x2850,0x11050,0x22050,0x14050,0x804050,0x30050,0x110050,0xa0050,0x880050,0xa00050,0xc00050,0x10190,0x800190,0xa90,0x100890,0x18090,0x808090,0x110090,0x500090,0xc00090,0x710,0x20310,0x1510,0x800510,0x11110,0x30110,0xa00110,0xe10,0x40610,0x22210,0x402210,0x60210,0x440210,0x1c10,0x80c10,0x804410,0x880410,0x3810,0x101810,0x180810,0x7010,0x203010,0x15010,0x111010,0x301010,0x406010,0x2a010,0x222010,0x1c010,0x80c010,0x54010,0xc04010,0x38010,0x888010,0x70010,0x150010,0xe0010,0x1c0010,0x540010,0x380010,0xa80010,0x700010,0xe00010,0xc60,0x800460,0x2860,0x11060,0x14060,0x18060,0x30060,0x110060,0x880060,0xa00060,0xc00060,0x101a0,0x8001a0,0x1008a0,0x180a0,0x8080a0,0x1100a0,0xc000a0,0x720,0x800520,0x11120,0x30120,0xa00120,0xe20,0x40620,0x2a20,0x22220,0x402220,0x440220,0x1c20,0x804420,0x880420,0x3820,0xa820,0x180820,0x203020,0x15020,0x111020,0x301020,0x222020,0x1c020,0x80c020,0x54020,0xc04020,0x38020,0x888020,0x70020,0x150020,0x540020,0xa80020,0x700020,0xe00020,0x1100c0,0xc000c0,0x800540,0x30140,0xe40,0x40640,0x2a40,0x22240,0x440240,0x1c40,0x804440,0xc0440,0x880440,0x3840,0xa840,0x180840,0x203040,0x15040,0x111040,0x301040,0x2a040,0x222040,0x602040,0x1c040,0x54040,0xc04040,0x38040,0x888040,0x70040,0x150040,0x2a0040,0x540040,0x380040,0xa80040,0x700040,0xe00040]
def δ7 : List Nat := [0x810e,0x8126,0x48106,0x4152,0x4922,0x104122,0x104142,0x408142,0x411c,0x421c,0x40041c,0x4101c,0x40101c,0x4cc,0x10cc,0x40cc,0x400cc,0x414c,0x40014c,0x10024c,0x10404c,0x2108c,0x4108c,0x8108c,0x2408c,0x8408c,0x20408c,0x490c,0x40090c,0x8410c,0x10410c,0x48010c,0x80120c,0x81020c,0x90020c,0x81080c,0x4900c,0x40900c,0x49000c,0x4134,0x400134,0x9034,0x21034,0x81034,0x24034,0x84034,0x204034,0x40d4,0x4154,0x4254,0x41094,0x81094,0x24094,0x84094,0x204094,0x4914,0x84114,0x104114,0x48114,0x108114,0x408114,0x9214,0x81214,0x104214,0x204214,0x49014,0x409014,0x421014,0x821014,0x481014,0x124014,0x248014,0x40e4,0x400e4,0x24a4,0x210a4,0x410a4,0x810a4,0x420a4,0x240a4,0x840a4,0x2040a4,0x2400a4,0x4924,0x84124,0x104124,0x9224,0x204824,0x49024,0x2004c4,0x410c4,0x810c4,0x240c4,0x840c4,0x2040c4,0x2400c4,0x4944,0x40944,0x400944,0x84144,0x104144,0x48144,0x108144,0x408144,0x480144,0x9244,0x801244,0x84244,0x104244,0x108244,0x208244,0x108444,0x49044,0x409044,0x481044,0x248044,0x200b8,0x400b8,0x4138,0x24038,0x408038,0x20498,0x41098,0x82098,0x84098,0x4918,0x400918,0x84118,0x104118,0x408118,0x480118,0x9218,0x104218,0x204218,0x208418,0x49018,0x409018,0x124018,0x248018,0x2004a8,0x210a8,0x410a8,0x810a8,0x420a8,0x820a8,0x240a8,0x840a8,0x2040a8,0x2400a8,0x48128,0x49028,0x2004c8,0x210c8,0x410c8,0x810c8,0x240c8,0x840c8,0x2040c8,0x2400c8,0x40948,0x400948,0x84148,0x104148,0x48148,0x108148,0x408148,0x480148,0x801248,0x208448,0x408448,0x240848,0x49048,0x481048,0x248048,0x40f0,0x400170,0x24b0,0x2004b0,0x210b0,0x410b0,0x810b0,0x240b0,0x840b0,0x2040b0,0x2400b0,0x84130,0x104130,0x48130,0x108130,0x408130,0x480130,0x9230,0x81230,0x49030,0x409030,0x24d0,0x210d0,0x410d0,0x810d0,0x420d0,0x240d0,0x840d0,0x2040d0,0x2400d0,0x40950,0x82150,0x84150,0x104150,0x48150,0x108150,0x408150,0x9250,0x81250,0x208450,0x49050,0x409050,0x24e0,0x2004e0,0x210e0,0x410e0,0x810e0,0x420e0,0x820e0,0x240e0,0x840e0,0x2040e0,0x2400e0,0x84160,0x104160,0x48160,0x108160,0x408160,0x9260,0x84260,0x104260,0x49060]
def κ8 : List Nat := [
0x760d70d700005507f0850d60d600002b07f0820d50d500002b04904c0d40d400003207d0830d30d300003206e0740d20d200002907d0820d10d100002906e0730d00d00000290600650cf0cf00003106d0740ce0ce0000310520590cd0cd00002806d0730cc0cc00002805f0650cb0cb0000130520550ca0ca00001302802b0c90c900005107b0850c80c800002707b0820c70c700002705e0650c60c60000760c50c50000740c40c400005f0c30c30000130c20c200005e0c10c10000510c00c00000450bf0bf0000760be0be0000740bd0bd0000590bc0bc0000550bb0bb0000490ba0ba00006d0b90b900005f0b80b80000520b70b70000130b60b600005e0b50b50000510b40b40000450b30b300003f0b20b20000240b10b100001b0b00b000000c0af0af00001d0ae0ae0000010ad0ad00003f0ac0ac0000240ab0ab00001b0aa0aa00000c0a90a900001d0a80a80000010a70a700003f0a60a600001d0a50a50000010a40a400008908a0a30a300008808a0a20a20000880890a10a1,
0x10500008908c08d10410400008908b08d10310300008908b08c10210200008808c08d10110100008808b08c1001000000590830850ff0ff00004c0730760fe0fe00005507f0850fd07f00002b07f0820fc0fc00003207d0830fb0fb00003206e0740fa0fa00002907d0820f90f90000290600650f80f800003106d0740f70f70000310520590f60f600002806d0730f50f500002805f0650f40f40000130520550f30f300005107b0850f20f200002707b0820f10f100002705e0650f00f00000590830850ef0ef00004c0730760ee0ee00005507f0850ed0ed00002b04904c0ec0ec00003207d0830eb0eb00003206e0740ea0ea00002907d0820e90e900003106d0740e80e80000310520590e70e700002805f0650e60e60000130520550e50e500005107b0850e40e400002707b0820e30e300002704504c0e20e20000760e10e10000740e00e00000490df0df00006d0de0de00005f0dd0dd0000520dc0dc00005e0db0db0000510da0da0000450d90d90000590830850d80d800004c073,
0x5b06806913713700005a07507713613600004e05a05b13513500004d06606813413400004204d04e13313300004b08108413213200003604b04d13113100002303403613013000005406106912f12f00004705305b12e12e00002104704b12d12d00000f05305412c12c00003b04604e12b12b00003a06c07512a12a00005d07a08612912900002f05d06612812800000302f03012712700000300500612612600004f06a07712512500000704f05312412400000206a06c12312300006912212200004d12112100006c12012000008711f11f00007711e11e00005b11d11d00005811c11c00002d11b11b00005311a11a00006c11911900007a11811800005d11711700002611611600000311511500007711411400006911311300004111211200005311111100007c11011000003b10f10f00000a10e10e00005d10d10d00000310c10c00000710b10b00004f06a07710a10a00000704f05310910900008b08c08d10808d00008a08c08d10710700008a08b08d10610600008a08b08c105,
0x8416b16b00003604b04d16a16a00002d03603716916900007108008716816800003406206616716700001c07007116616600005406106916516500002a05405816416400004705305b16316300002104704b16216200000f05305416116100004607c08416016000003b04604e15f15f00001907c08015e15e00001903b03f15d15d00000a04604715c15c00000a00e00f15b15b00003003a04215a15a00005d07a08615915900002f05d06615815800000507a07c15715700000302f03015615600000300500615515500006a07908715415400006915315300007515215200004d15115100008015015000006214f14f00003414e14e00005314d14d00004714c14c00000e14b14b00008714a14a00007714914900008414814800005814714700008114614600002d14514500005314414400001914314300000e14214200006c14114100008614014000004d13f13f00007113e13e00003413d13d00001c13c13c00007c13b13b00000a13a13a000079139139000069077078138138000,
0x1a100000507a07c1a01a000000500c00e19f19f00000302f03019e19e00000300500619d19d00006a07908719c19c00004f06a07719b19b00002504f05819a19a00001d07908119919900001d02502d19819800000704f05319719700000200700919619600000107907a19519500000102502619419400008719319300008619219200008419119100004d19019000005818f18f00003718e18e00008018d18d00002c18c18c00003418b18b00002a18a18a00001418918900007c18818800008718718700008618618600007718518500008418418400005818318300003718218200008118118100002d18018000008017f17f00002c17e17e00002a17d17d00001417c17c00007c17b17b00000a17a17a00003017917900000617817800007a17717700007917617600007808608717417400006907707817317300006808408617217200005b06806917117100005a07507717017000004e05a05b16f16f00004d06606816e16e00004204d04e16d16d00003704104216c16c00004b081,
0x2d1cd1cd00002c1cc1cc00002a1cb1cb0000141ca1ca00007c1c91c900000a1c81c80000780860871c71c70000690770781c61c60000680840861c51c500005b0680691c41c400005a0750771c31c300004e05a05b1c21c200004204d04e1c11c100004105805a1c01c00000370410421bf1bf00004b0810841be1be00002d0360371bd1bd0000710800871bc1bc00002c03f0411bb1bb0000240800811ba1ba00002402c02d1b91b90000340620661b81b80000230340361b71b700001c0700711b601c0000540610691b51b500002a0540581b41b400001b02a02c1b31b30000150610621b21b200001501b01c1b11b100004705305b1b01b000000f0530541af1af00000f0140151ae1ae00004607c0841ad1ad00001907c0801ac1ac00000a0460471ab1ab00000a00e00f1aa1aa00003a06c0751a91a900003003a0421a81a800001206c0701a71a70000120300341a61a600000603a03b1a51a500000600900a1a41a400005d07a0861a31a300002602f0371a21a200000c02602a1a1,
0x1fa0000680840861f91f900005a0750771f81f800004105805a1f71f70000370410421f61f600004b0810841f51f500002d0360371f41f40000710800871f31f300002c03f0411f21f20000240800811f11f100002402c02d1f01f00000340620661ef1ef0000540610691ee1ee00002a0540581ed1ed00001b02a02c1ec1ec0000150610621eb1eb00004705305b1ea1ea0000140210231e91e900000f0140151e81e800004607c0841e71e700001907c0801e61e600000a00e00f1e51e500003a06c0751e41e400001206c0701e31e30000120300341e21e20000090120141e11e100000603a03b1e01e000000600900a1df1df00005d07a0861de1de00002602f0371dd1dd00000c02602a1dc00c00000507a07c1db1db0000030050061da1da00006a0790871d91d900002504f0581d81d800001d0790811d701d00001d02502d1d61d600000704f0531d500700000107907a1d40010000010250261d31d30000871d21d20000861d11d10000841d01d00000581cf1cf0000371ce1ce000,
0x801701a2242240000172232230000a101e0390402220a10000a101e2212210000a10a20a301e2200a200007808608721f08600006907707821e07700006808408621d08400005b06806921c21c00005a07507721b07500004d06606821a06600004105805a21921900003704104221821800004b08108421704b00002d03603721603600007108008721508000002c03f04121403f00002402c02d21321300006207007821207000003406206621121100002303403621021000005406106920f05400002a05405820e02a00001b02a02c20d20d00001506106220c01500004705305b20b04700001402102320a20a00000f01401520900f00004607c08420804600003b04604e20704e00001907c08020601900000a00e00f20500e00003a06c07520420400001203003420320300000901201420220200000603a03b20120100000600900a20020000002602f0371ff02600000507a07c1fe00500006a0790871fd1fd00002504f0581fc04f0000780860871fb1fb0000690770781fa,
0x3d25225200001825125100001725025000001624f24f00006324e24e00004a24d24d00003524c24c00004824b24b00003324a24a00002224924900006b2482480000172472470000a304c0730762462460000a302206f0722452450000a302203d0402442440000a302907d08224307d0000a305107b0852422420000a302707b0822412410000a300d07b07e2402400000a304406b07623f23f0000a301705005623e23e0000a301704404a23d23d0000a300806b06e23c23c0000a300801701a23b23b0000a301605c06323a23a0000a301604304a2392390000a301602e0352382380000a300b0430482372370000a300b03803d2362360000a300b02e0332352350000a30562342340000a30512332330000a306b2322320000a30172312310000a30382302300000a301622f22f0000a300b22e22e0000a300422d22d0000a306f22c22c0000a303d22b22b0000a306d22a22a0000a30182292290000a301722822800001e06b072227227000017050056226226000017050056225225,
0x1604304a27d27d00001602e03527c27c00000b04304827b27b00000b03803d27a27a00000405c05f27927900002203d04027827800001a06006327727700000d01f02227627600001705005627527500001704404a27427400000801701a27327300003805c06727227200001605c06327127100001604304a27027000001602e03526f26f00001003803e26e26e00000b04304826d26d00000b03803d26c26c00000b02e03326b26b00000401001326a26a00003826926900001626826800004006406726726700003505605926626600004806f07626526500003307e08326426400003306f07426326300002206f07226226200002203d04026126100001805e06326026000001805105625f25f00000d04504825e25e00000d01f02225d25d00001e06b07225c25c00001e05005725b25b00001e03904025a25a00001705005625925900001704404a25825800000801701a25725700001605c06325625600001604304a25525500001602e03525425400000b04304825325300000b038,
0x2aa0000350560592a905900002206f0722a82a800002203d0402a72a700002005f0642a62a600001805e0632a505e0000180510562a42a400000d01f0222a32a300004406b0762a22a200001e06b0722a12a10000170500562a02a000001704404a29f29f00000806b06e29e29e00000801701a29d29d00001604304a29c29c00001004304929b29b00000b03803d29a29a00000402e03129929900007229829800003529729700001729629600003829529500002e29429400004006406729329300004806f07629229200002206f07229129100002203d04029029000002005205728f28f00001f05e06428e28e00001f05105728d28d00001805105628c28c00001804504a28b28b00000d07b07e28a28a00000d01f02228928900004406b07628828800001e06b07228728700001e05005728628600001e03904028528500001705005628428400001704404a28328300000806b06e28228200000803903c28128100000801701a28028000003805c06727f27f00001605c06327e27e000,
0x352d52d500000b0430482d42d400000b03803d2d32d300000b02e0332d22d200000405c05f2d12d10000040100132d02d000006b2cf2cf0000162ce2ce0000400640672cd2cd00004806f0762cc2cc00002203d0402cb2cb00003c0600672ca2ca00002006d0722c906d00002005f0642c82c800000d07b07e2c707e00004406b0762c62c600001e06b0722c52c500001e0500572c42c400001e0390402c32c30000170500562c22c200001704404a2c12c100000806b06e2c006e00000803903c2bf2bf00003805c0672be2be00001605c0632bd2bd00001604304a2bc2bc00001602e0352bb2bb00000b0430482ba2ba00000b03803d2b92b900000b02e0332b82b800000405c05f2b72b700002203d0402b62b600001e0390402b52b500003805c0672b42b400001605c0632b32b300001604304a2b22b200001602e0352b12b10000100430492b02b000001003803e2af2af00000b0430482ae2ae00000b03803d2ad2ad00000b02e0332ac2ac00000405c05f2ab2ab0000400640672aa,
0x30000001602e0352ff02e0000100430492fe2fe00001003803e2fd03e00000b0430482fc2fc00000b03803d2fb2fb00000b02e0332fa03300000405c05f2f905f0000040100132f82f800002206f0722f706f00002203d0402f62f600002005f0642f52f500000d0450482f42f400000d01f0222f32f300001e06b0722f22f200001e0500572f12f100001e0390402f02f00000170500562ef2ef00001704404a2ee2ee0000110440492ed01100000803903c2ec03c00003805c0672eb2eb00001605c0632ea2ea00001604304a2e92e900001602e0352e82e800001003803e2e72e700000b0430482e62e600000b03803d2e52e500000b02e0332e42e40000040100132e32e300002206f0722e22e200002203d0402e12e100000d0450482e02e000000d01f0222df2df00004406b0762de07600001e06b0722dd2dd00001e0500572dc2dc00001e0390402db2db0000170500562da2da00001704404a2d92d900003805c0672d82d800001605c0632d72d700001604304a2d62d600001602e,
0x801fd0161d20be1d01e70e60e80b90511dd1ac1982e930a0f41ce0f61cf18f2da1980000860801fd0161931d21961ac1ba0cb0ce1a20bd0511c91db1e70f40c32dd0ee18e1f40f60ea1cf18f1e91df0bb0b41a61960001931d20860180e60e80450bd0000860801fd0161931d20401950bd1750180e60e81dd09b0451ad0d72ee18219a0460d22ef0f41961cf0c10e509c1e21960000cb0ce1820450001751c917b0c30180001991950511db1e72dd2d90ee1f41ad0ea0bd0cb1df19a0b50ca1a60bd0000e60e81f41dd2dd05100008d1931d21c91880b930a0001991950ad0ae1392a130b0000162b32bd1070220000162ea2d708d0400000860801fd19319c1bc1c72ea1930000860801fd1d21d91f31fb0161d200002203d04030b03d00001805105630a05600001804504a30904a00000d01f02230801f00001e06b07230701e00001e05005730605700001e03904030530500001705005630401700001704404a30330300003805c06730206700001605c06330101600001604304a300,
0x1de09b0860800cc0ce1bd0452dd0b90be1f01f41c50ea1df1e909c0f00bb0461c93002dd0000c318e0f602e1cf18f0bb0b41a60bb0001930ce0cc1d20751f90ee0011fd1de09b0860801860450e80ea1e60181df30002e09c0460f00c318e0450001a00cc0ce1a21980001d21930011981e60e60e80751a01a30b80450750001d21930011fd1981e60e60e81dd09b1ec1f21f10860752dd0b91991be0d71bd0d21aa1a42d30961c009c0b40f00db09d1cf1ce0f60750001d21930011fd1981e60e60e81dd09b1f208608017f04b0670dd20407504e0db1e20e50bd1880cc0ce1820750002ee2ef1ad1c51830cb0bd0001d21930011981e60860801fd17504b1ad1c50bd04b00000101d0941761951992dd0010001931d20860801fd0161961a31c50d719817504b1c91db17b0f409b0ce1b81bd1bf0ca0c21b519a0512f02e521002a0f61980000752180f60510000d70e60e81dd18209b0ce0d21ac1aa1a42ee04604b0f41ce0f62e802a1cf1992f30e509c1e204b0001931961c50d71a3086,
0xb81921c51c70c51790001d31db0951dd09a0e819919c1f30cc0ce02e1bf18e0362182f01d30000f50fe04618600021004a1d61f01f51f409a02e3000460660161fb1860de17b0c30cb18e0cd18318f01704a0002100dc21904f1790f703601e3051d91f31fb1e41f81f601609c0e708404a1e704a0000dc04f21921004618817903601e3051d91f31e430309c09d1e71790000fa1790e01d91f302e1790002001f60bb30518719c20a0e109403e1e709d1e21790002101790170571e61f30360e80dc0e50fa1e22000da0dc0002101f71ed1d809a1fd2180f60fa04618820100e2fc0331e709d0bb19c1c70960cb1791830cd1790000cc0ce1820bb00009a3052fb0360f60fa00e1fd0001fd0800861d21930010751de1f909b0ee1982dd1ad0be17b0e81ef1f61f40e51ee1880f40510bb2f83052fb21002a0f62100000860801d21930011fd0751de09b1982dd1880f41ad0d71f90ee0be17b0e81ef0e51831ac1751cf2ef0bb0001ad1ac0461882ee1880001931981d20751f90ee0011fd,
0x19c1bc1c72d714a0001540c51540000d703609a18e0ce1ac2d50ee30b0222cc0b115e1072c815400015430b30b00009a0222b40b22cc00013b1392b713900014a1482cc2c60af1480001591721742c62a21060ee0001ad1c51d30ec0000e21e71f90e60e60000ee0e20ec1e30e20002101861770f70360560160de1db1e61e701e3031d61f42ce1982cf01600009a19c1bc2d62ce2d51902ce0002cf0761912cf0002180361d91f31fb09a0160842113000f31e71f502a03d3051f81f60e70160001dd00c0e703d1f703d0002101861770f72180360561d91f31fb18709a01619808421104a3000f31db1dd00c1f502a0e703d1f70560002101861770f70360de1db1e61e717b04a01e3031a31d61f41810660cb09a0ea2f51a21df0cd09c18318f0560560002100461791951a01a31980940cb09a1a20cd0dc1e71d31771871830e80e51e209c09d17700009a3000e11f30dc0001e71f90b81d30000462101861881d304a1790e11e71f90b80b91c71790002101d91f31fb09a3030161e7,
0x1861752e81ce2e91a01ac1ad17b0e70e81cf1872ef0d71832e90000e60162101862e81ce03617518419c1bc1c71870940cb0e80ea09a1db0181c91df0842112e309c2e90f31a71be02a0972f31a12e90001980cc0ce2f21bd1840000e60161752101860f71c91882e82e80002e80cb0cc1c72e80000f70fa2000e62e80bb0c40e71cf1830ca0c01a62e80000e619c1bc1870940e809a1822e82e80000e60162101861e71d02cf0e81ce0f717719c1bc1c709409a1881d31841752e92cf0001a01881880000e81981880bb0b91770000e60161d01f91f51e72101861d91f32cf0ec14a0d70c52ce1771ce18e0e70ce0d21ed1ac1aa1a42d52df1992cf0001980ec0d709a1e72100f70fa1882000ce1d309d1b80950ca19a1770001f91d91f30e60162cf14a1981e72101861e30e51cf2ce0f61880ce1d30b61b82ce0000e62101860161e71e30e51cf1e42cf0ec1d01f91d91f314a0c51980d718e0ce1880f32ce2112ce0001d02101871841750c52cf0000e61ce1f31d91f90ec14a1981542ce,
0x9c00c1500001ad1ac09a0191501392b72be15715d16029f1390001071502b31500001fb1f318603f20d0190b61d00ee1481071502b31480001fb1f309a2b72be14815d2b31480000f70de0e81ce0de0002101860b62130190f71980ec1ad0d71de03f0e60561d60de0e81ce1d60001ad1ac1e617b1f91d60001980952100b609a1860190f70ec2131ad0d71de0d21a409609c1ac03f1f31fb1f901f17b0560002101860b60190f70ec2131981ad0d71de0d21a403f20d0e60560dd0840d91f501f3051ed1f60e701f0002101860e61ce1750e71cf1830c00560000841920c51920000950e62d91f52d51f61ce3051f90001bd18e2f21de0001860050260f70b600009a0e619c1c70cb2d11de1fb09d0e81e21f60e50b61ed1a70961a11a22d32d40cd1c22d10001c71bc19c0e60162101861ce2e32e909a14a2d51d118e2ea2ea0000360cc0ce18418e0ec00017217423f23f00009a0222cc0b00b10b21072cb2ce0001e61f30e82e30001ad1ac1a00be2f21d91f31992d62e80000e6016210,
0x1fb1f300109a0e60162cf0b31e40222cc0b115e1072c82c80001c51981591721741402a21400000191880c20000ce0ca1b82d50001f31d119800109a2100b61860e61d60950162cf2d71c52d61ac0ec0ce0f70fa1b81c92000ba09d1e32d70000e62100b60011d60161fb1f31862d71ac0ec0b80f71c92d700000119c1bc1c71d11f31fb1872d71d10002ea00109a2100b61860e60de0e80191881dd2cf2e92d109c09e1d10001c71bc19c0012100b60e61e61e71d10162e91c92d60f71ad2ea0cb2ea0001d909400119c0010001c71bc19c2100190f718603f21320d0b60e61db1e61e701e1ad0cb0c22d71fb0661ce1d12d50c318e1d10001c701e1ad0cb1be1e71db19c09a2100190f718603f21320d0b60e61870661ce1750180ea2111df0c209c1a72f30971a10c20001e71e61db1c71bc19c09a2100190f718603f21320d0b60e62d617b1870661ce1750180ea0842111df0c209c1a70bf01e0000cb09a0f701e0e11f40660ea0c31e51df18e2fb09c0cd1f718f0da06600009a0d92fc,
0xb00b116824524500009a0221591721742b22461071472c224600010310424a24b1211440000e62100b60161c91880b80ee0000dd1d12d730b1991fb1f319800109a2100b61860e601920d21303f0f72f20ec18d1ad0d719a1de0d21aa1a40b51e31e403e1ce0bc1ed1cf0f32111481390ba1591721740ee1892a213b10606d06e0b12b21462632322c823d27714423e11e12513727118d0000a72391c523f2c80000f32030bc1e31e403e09a23d23f27711911e28d0a812d22d28112b27700024e2c827127710b27700013813428626f0a82c800025924e13724e00010310412124c23f0000aa0ab0ac2902781042320001741591722a21060ee0f726323223f10310412125c24c0ab2630000a70a92632652391030ac27a2630000a91c51031212632630000a90a722d27a12b1c500009a06703e21103e0001d12d730b1fb1f31980012100b61861c51920d719a2d51ac0c20f72181402c81390dd1db1e72d90dd0001d11402d71c50d719a2d52101860b60c20f71980361de0d21a419230b,
0x1d31982e900109a2100b61860e60191880160ec0cc0ce1c90fa1772001fb0b82d51b819a2d00951e309d1880002e900109a2100b61860e61c72ea14a0de0e80191881dd1d32d109c09e1d30000011f31fb14a14a0002100b61860e62e901903f2ea1870de2e90002100b62e90190f718603f21320d00109a0e61981d60ec19917b2f20de08d1fb05f0842112f81e31501f503d09c01f03f00000109a2100b61860e61d11983032e901920d21303f1d60f71990ec2f217b08d0de1fb05f0842112f81e31501f503d09c01f3030001d12100b61862cf1720ec0b90f71db1e61e70190461c93033030002100b61860e61ad0c20be0de1e71720001d119800109a2100b61860e61f31fb2d719930b0dd18d0162cf0ee0f70360ec1ce2f21ac1ad0d72d919a1de00c0d20bc1aa1a41f71cf2e00f32112031541680221591722b210723f2182452cf00006d10310423f24d23f00023122f0a706d0000b00b115e1682a806d1061680001f700c0aa0ab0ac1442852930a726c11511628d11e137246,
0xa81251032852832841352620000a825925c12512500009a0a724d27e27d12813726f28c1152310000aa0ab0ac24425d2852930a71282312930000ac0ab0aa10310426225d26c12325d00010310424d24c27113424d0000b20b10b00aa0ab0ac2442440002101880f70f32110e61860b60161ce1d30361982180ec1ac0011ad2e91721f30d71de1f91992f20d21971fb2d91f51d029600f2472470002470aa0ab0ac2781042852930a712808f2310b00b223624700008f09a0222c223623516d1582bc29f1062310000af1652c22a01062c200009a2472b62310a727e12808f22f2380221771061581652a02470000a709a02223422f15816e10629f17700028328028412e2310000b00b10b22b61072c32cd0ad1582340902802841242b60000a70a927e2351282340002322960b00b10b22cb2b61072960002472962342960002340ad08f2310a723400009a2ce2bc23417123400010310424724700022f2340a70a812528723400024c2471280a72712470001061072972961580ad2ce296,
0x9025810e23924722d15c15f2bf15c00010610715129724700009a0b00b22b92ad1071230002101d31861880f70361980b62180ec1ac0011ad2e91721f30d71de1f91992f20d21971a41aa1fb30309a0e60161ce0e71f71ed1cf0f32112032472df1e317729312310b1d01040ba28418928012e12408f09028e0b00b10b22ad2c310717700008f22f23910610715129728e0000ab0ac25d2852930002101880f70f32110e61860b60161ce1d30361982180ec1ac0011ad2e91721f30d71de1f91992f20d21971fb1231d00ba18926c12510310b28010b00026f27127013426c0001fb1f30a70a917726b26c1280ac2711770000a708f0a92f21fb1f309a1041181152931770ab0ac24428d28e0222c213712823623523716d1770000a708f0a909a27e28c1371770b00b10b22342402372ad1411561512c51770000a708f09a0221772c217700009a29328b27e28c1372930000b32df1f52df0000a710310424c27112824c00009a26228310310425825927113712300028328427e137283000,
0x1151890af2ca2c424216a1622b106e1411d00000012101861880f72180e61f71ed2be0a708f12309a1040a927a1cf0f32111d32e90b60ec1721ad1980360d71de0d21aa1a41ac1f31f91992df1e31ce2f230311e11c1352922652391d02472d90ba22e1181151890af2ca2c416a1622b123806e12814127924110f1452e129200016316f1712ca2ca0000e62101861cf1041d32e90b61880f70ec1720362be0a828728611e2be0002101880f70e61861cf0f32112e90b61d30ec1ad1980360d71de0d21aa1a42181ac0011721f31f91991ed2df1f71042f21fb09a08f09012313a11d28823911e23e16f1712b32be1072be00011d12e12d28611d00008f0901e323b0931890ba11d23e1611632ba29f10611d00008f09028128212b11909109209309300008f0901d32e92101860b61880f70ec1721ad1980360d71de0d21aa1a42181ac0011f31f91990e61ed2df1e31cf0f31041ce2f209a1d00ba18915c28128223b11e23e1632b229f23910713a12b22d13a00015c12e12d28615c00008f,
0xb62180ec1ac0011ad2e91721f30d71de1f91992f20d21971a41aa1fb0e617720d2f81ce1690e71f71ed1cf2df0f31e320319226e29110324c2582591251372711970000e60e71ed1f70a826f27126c1311301281f525826e26a2e110f26e0002890a928528728613629100029129028912a2890000aa0ab0ac25d2901920001860b60f70ec1980361ad0d71de0d21a409a05f1922110b52f81e32f800021018617720d1880f72180360e61ce1040e71690aa0ab0ac2901690002101880f70e61861cf0f32112e90b61d30ec1ad1980360d71de0d21aa1a42181ac0011721f31f91991ed2df1f71042f21971fb30309a2be0a70a908f27a1232921d013312b23826627928f12912d2bf1c522e0af15b11207d1641692c41690001ed1f711211b2e11120001061072b316e15829f2bf0000a708f0a91c522e15b0af2bf07d16c16c0000a708f0a92101880f70f32111d32e91860b60ec1721e31040e61ce0361982181ac0011ad1f30d71de1f91992f20d230309a27b2391d02472d90ba22e118,
0x13502223916e14c00009409a27e08f1c328428309011411112f13728023c13e22f23914c14c00008f09409a0b00b229a22e10613e00023b23c0b00b213e29a23c00009409a2eb2f62e70152e70001e71e61db0b61861971de0d10d019f19d1a21940c80d30941c31c61ab2d40b32d61e001c2d80ba1eb19f0000d10d003e0d00000c70d11a40d10000d30d81ab1a419b0b30940960d00002180361bd1bf18e2f003e0001e71860360b603e0be1ab0d00d21a21de1de0001e71e61db1862180360b61970e61d91fb09a1d319f19d0c70c81a21941c00d21ab0b32d62d41e31e41df1b91ed2d803e1ce1c91cb2f618c18f0f32112032742910a80ab27e13811310d28403e00012928413812f1372651380000a91281292641290001031042730ab27527400026c2730a72730000aa0ac26127500027427527312e2730000361d31ab0d00d21de1d30000360d71de0d20d81a419a0960b31d30002101860b62e91d31981880f70ec1ac1ad1721f31971db1e72d91970002101d31861880f7036198,
0xda02a18f2e50da00009409a2180360e608d1ce2f20c52e50ea1801b920d02a1cb1fb24f0a70a808e0a40a52851042732210ac1001010a12230a622100028528728613628500009424f0aa0ab0ac25210226b27626d12712128524f00008d09409a27310210424f24f00019a09409a1c017808d2eb2f02e50841b920d2ee08400019a09409a1c00d90da08418f2eb1780000940961780980980001e71e61db1862180360b61970e619f0d525303e0ce0d30d81af1b019b1c31c62d909401c1b909a2d40ba2f01ed1e51eb18c18f2d80171f61e01c91cb27409c0f32912110a80ab08f27e2942840a912813e23802222f16716e10629b19b00009409a27e08f12f13713e02222f23916e1061072942940000c70cc0d51a70d500019f1e71e61db1862180360b61970e61a11a21940ce0d30d80941b01c31c609a2d42d61ed1e501c1b90ba1eb2d81f61e00b509c2e718c18f0171c91cb2740f32912110a80ab27e14c12928412f13725325300009409a27e08f1c314c0a912810c27a13e23828c,
0x1f719a1b41c01832d31830002180361f61f41ce3051ce0001862180360b61970d50e61db1e619b0da1a11a21940d30d80941c018309a06617a1cb2e508d18f0170570191f40f30ea2112031fb0db0671e01940001970d50da1a20d30661a419b17a19409409a0e60d81831c01b01a11e71e61db1862180360b620d02a01708d1ce1c91cb0ea0f31fb2112032eb0bf1c61011211380ab0ac28510d1cb00009a0d80d31b027327e1021381380000a909409a25227f10d10d0001042730aa26d26b1211210000170a70a808e2850a40a51042730ac0a10a62242252261011010000a50a410a1092272241012240001970d50da19409409a19b0e61a20d81831c01e61db1862180b60ce1c606620d02a01708d1c92eb0f32110660001970d50da1a20d80ce1c619409409a19b0e61831c01a11e71e61db1862180360b62e508d18f0170190660f31fb2112030670db1e00660000d10d50d500019b1e71e61db1862180360b61970e603e0d30d81af1b019a1c018309409a09809c0841c60ce17a221,
0x24a27e22f12810723814e2af2b016d28300008d10310424a24a00008d0e40e91ed1f700709a28310310425925824a12f1352722830002f10a726226200024924a24b13124a0000cc0d71ad0cc0000261dd1ce1ce0000e40e20e91ea0e90000e41d80070e90070000e40ed0ef1e20e40000e30d30ed0ef1e20e30001c90e20e91ea0d300002a1f71ed1cf2fb1c900002a0e30e41f71ed1cf2fb0e30001970171c90f70d30860f81970000e61970d50d619a09418309a1c90050e70e51dd1e209d1c900009d09c09d0000460191970d50d619a09409a1e61e71c93001c90000f70510f60f00d30000e61970d50d619a09418309a1c01b41940800861d20b61db1e61e709b0f82181ce0ea1e50f00170f42eb1c41c62d40d31a203e0170000d30ce17a0d30000d50d619a0941b408d18e2d20f40000d50d619a09409a1c01b402a18f2e50f00000f00f40f82000f800009a0e70e51dd1e209b09c1ce0f00b60000e61970d50d619a0941831860b61940e71dd1ce1940000c80d60d81a60d60001ed,
0x2310000a708f0a908d0e40e91ed00709a27d14427e12826b11528c1372310b00b10b223423715116e2cd23100008f22f2382391512310000a90a708d0e40e91ed00709a2311f024a27d27e12813726b28c11527d00002619700709a2180e30e90e40d51930cc18319808003e0cd1ac2ef0d21a41aa1ad2032111ce0361ea1ed1f72fb08d2d22e00be1991e112f1fa1920ba1892722622312831f012f0000e41ea0e90070d50cc1831982ef08d0be1fa1f72801031041252592581371352722720000e90070e40d50d61830d50000801970e91ce03602600709a0e30e41931980cc18303e0cd0d21ac1ad1a412f09619912f0000d20cd1aa1a40e40e91f700709a2111df0e81fa0671e11ea1ed2f108d2d90ba1921f018928326228010310414412525925812f13527212f0000e41ea0e91ed00728028412411a12e12c26d28000008d2110e40e91ed1f700709a0a70a908f14412327e22f12810723815114e2b02620000070d20cd1aa2f10e40e91f709a2110671ed1a419226208f1232830a9,
0x2b106e1412330000a708f0a908d12d10e23927b27924712822e22d2380af15f16a2c310e0000e40e91f700709a1fa0670d50cc1831981ea1ed24d2910a808f26c12309011a23e09312d23916f1712ca2b410717100008f09023b09316323909300011a11e28211a00008d10324d12524d00019700709a2180e30f32110e91ce0360260e41ea0d51ed1f70801931980cc18303e0cd0d21ac1ad1aa2ef12f00f0be1fa06708d0592d219912f0000be0e817a0be0000e90e40070d50cc1831980cd1ac2ef0d21a41aa1ad1ea1ed1f708d2e01e10592932720590000e40d50e90070cc1830cd1ad1981ac2ef08d0be1fa1ed0d21a41aa2e00f32032111f709a0a70a908f2310ab0ac24425d27f12823005923713728f28d1260590002ef0af2c229f2bd10605900008f0d50cd1ac2ef0e40e91f700709a2302352c22bd1061070592b416f23000008f0e40e91f700709a16d16e2302b41072300000a708f0a908d2032110e40e91ed1f700709a2312d91f024a2b627e22f12810723814e2af2b016d,
0x2752540000a70a825b2751242571240000e41ea00709a0e30590e81df0d51a019c1c72eb1bc0e91ed1f708d2d22d60b31aa1f01cc1a51a70cf0ba18318a1ca2322951032540a725725925812e2590002562542551342540000e40e91ed1f71ea00708d2d61f023209a2912802b60a808f27e22f12810610723829c29516d2950002eb0c11a92eb0000d51a01c719c0e40e91f700709a1fa06705918508d0c02eb1a50590000d519c0070951c70e40e91f72d81a90960b305900000709a2180e30f32032110e91ce0360260e41ea0d51ed1f71980ec0cc1ac1ad18303e0d21aa1a40be0c01fa06708d2d22e01991e10ba18905920d1cc1922d91710a70a924c08f26c27a1231161152bf22e0af13b13525e2392ca2c416b16a1622b123806e12814127911010f2412e114526c0000a700709a0f32031a40c00e40e91f72111fa06708d0d51ac24c08f0a91ad1ed1232bf22e0af29125f10e23323929f1321311c523813b16c13b00008d1061072bf2972bf00008f09a22e2ca0af2332c416a162,
0x20d1970d50f50050c20e90e40070cc1832d50ce1bf1bd0bb0eb1ea27026f13113313426713400020d1970d50f50050c20e90e40070cc1832d50ce1bf1bd0bb0eb1ea2c11061072b12b216a16d16e2aa2bd0000f504601900519700709a2bd2bb15816e2c12c10001970d50f50050c20e900709a0e419c1c70cb20d1831a20ca0951a709609d09720d0001970d50f50050c20e40e91f71f41dd0bb1c70cb20d1a21bd1bf1822db0bb0001970e91dd1f40d50f50050c20e41f71980cc0bb0ce1bd1bf2db0bb0001970e900709a0f52180eb1ce0f70f60510e30f50000f50f80860f500019700709a2180f70f60510e32180001970d50e900709a0260362181ce0e30f321120312f26c19c1c72eb17a18b18e0c90d41ad2180000d51c720d1ad17a17a0000e90070e40cb0cd18320d00000709a0d519c1c72eb1bc0e30e41ea0e91ed1f71a00950590e81df2591fd2fb1f020d2d917a0cf09918318a1801a52541031022690a70a828517a0000e40e91f700709a2682690ac2690001242540ab,
0x26b23813311e14914b2c22a605e2ab16a14123922a13712625f14b00020d14922c1490001970d50f50050c220d0ce0e90e40070cc1830ca1a611e11925f11e0001970d50f50050c220d0ce0e90e40070cc1830ca1a61ed1f71522ad1411492a414900008f1970d50f50050c220d0ce0e90e40070cc1830ca1a62d519801926011923a2c215822c2a01731330001970d50f50050c220d0ce0cc1bf1bd0e40e91ed1f70070b00b10b22ad2a71052480001970d50f50050c220d0ce0e90e40070cc1830ca1a62d51281272601280000f501919700709a27e27c12827e0001970d520d0cc0f50050c20ce19803e0e90e40071830ca1a62d51bf1bd0bb0eb1ea0460191f709a1df09c0d91c81cf0fa0c008608d2db0b51f01fa2482bd2800a727e27c1281cf0000ab2442bd0ad0ae08f0a708e0a40a50a22bd0001970e90d50f50050c220d0ce0cc1bf0e41f71981bd08d2db1f010310424808f1342bd2442480001970d50f50050c220d0ce0cc1bf1bd0e90e40071831980a70a824825a25b136248,
0x16d1610001970d50f50050c20e90e400720d0cc1830ca1ae1b11980bb0eb1ea1ed2a029d1631612ae16100020d1970d50f50050c20e90e40070cc1832d50bb0e80b81fa0e80000ac0ab0aa0bb0f50191970e40e91ed1f700709a08d10202e2781f01cf0001970e30d520d0cc0f50050c20ce19803e0e90e40071830ca1a62d51bf1bd0bb0191ed1f709a1cf0e809d1fa09e0b80c008d02e0331f018a1250aa0ab0ac2752781021250000f50bb1970e40e91ed00709a0d520d0cc0050c20ce19803e1832d51cf0e81fa0b809d09e0ca1a60e30c008d03300e01902e17e1bd0eb0df0a728012510312500000709a2190e30e300008f20d1970d50f50050c20e90e40070cc1832d51cf0bb0e81fa0b80eb09a09d1e10ce19803e1ea0460191ed08d02e0330df17e02a00e18a0152482c110614b2800901032280df0000bb1970e40e91ed00709a20d0d50f50050c20cc1832d50e81fa0b808d0330460eb1ea1e10df01508f2482c11061f706700e0fa01902e17e0ce0ca1a61bd1980a927e103128,
0x2c11060900a912826b26b00008f09022809000000e28010325c1251970d520d0cc0f50050c20ce19803e0e90e40071830ca1a60bb0eb1ea0461ed09a2fc08d1040e82ba1da0b32ba0001970d50f50050c220d0ce0cc1bf1bd0e90e40071831980a70a825a25c25b13625c0000f50461970e40e91ed00709a0bb0eb1ea2fc08d0e800e0fa08620d0d50050c20cc1832d50ce1bf1bd1f708f1341f02e11610b00b10b22ad1071432ba2b816e13f2a62ba0001970e40bb0eb1ea0f50460e91ed00709a00e2fc1c808d0e800e0001970e30d520d0cc0f50050c20ce19803e0bb0eb0190fa2800860a727e2800001251970d520d0cc0f50050c20ce19803e0e90e40071830ca1a62d51bf1bd0bb0191ed1f709a1cf0e81da0b51fa2bd02e0331f018a2e12bd0000ab0ae0e82441970d50f50050c220d0ce0cc1bd0bb0eb0e40e91ed1c80fa0862bd1611f02e22bd00008f0ae0ae0002c116110616100008e0a50a40a70ad0ae0a20ae0001970e40bb0eb1ea0e91ed1f70072c11071610af2ac2ae2ad,
0x1251bf1bd0e90e40071830bb0191ed1f709a28010325c08f2ba18a26b10402e1f02e117e2482c110609012823813423920423a2c21582a02c20000f50051970d520d1980e90190bb00709a0cc0c20ce03e00e2801032ba18a26b10402e0e41f71ed1bf1bd1f02e117e1830e325c08f2481250fa0862c110609012823813423920423a2c20a912017322b2c20000861970d50f50050c220d0ce0e90e40070cc1830ca1a60bb0eb1ea0461f709a11713706725f2041150d92040001970d50f50050c220d0ce0e90e40070cc1830ca1a61bf22b22c13512a25f22b00000e28010325c1970d520d0cc2ba18a08f0e40e91f71ed0f50050c20ce1bf1bd0190bb00709a19803e26b10402e1f02e124817e0fa0862c11060901282380a91250e31830ca1a62d50eb1ea04617015a05e2292c211522c0d912012000020d1970d50f50050c20e90e40070cc1832d50ce1bf1bd16e16d16a2aa13400025c08f00e0fa0861970d50f50050c220d0ce0cc1bf1bd1980bb0e40e91ed1f70071341f02e117e248,
0x460f10f90fc2020f10000f50460460000460d50fe0f80860460001970d50f50050c220d0ce0cc1bf1bd0e90e40071831980191ed1f70e318a2ef1b32f12e12700ae2012480d50002700ae1970e40bb0eb1ea0f501904600709a0e90050d520d1980cc1830e318a2ef1f71ed0c20ce1bf1b31bd2f12e117e3000ca1a60c020120003c17c03e0fa0862c11072b12b216d1342af13d2010001970e40bb0eb1ea0f501904600709a0e90050d520d1980cc1830e318a2ef1f71ed0c20ce1bf1b31bd2f12e117e3000ca1a60c02002782801040a827026f1312700001970e40e91f71ed0d50f50050c220d0ce0cc1bf1980071830e301918a2ef1b31bd2f12e10aa0ab0ac2752781022780001970e90e40070d520d0cc1830f50050e31980c20ce1bd18a2f10bb0eb1ea04601909a1f01cd3002f10001970d520d0cc0f50050c20ce19803e1bf1bd0e40bb0eb1ea0460e91ed00709a00e0fa0862c20aa0ab0ac2442bd0ae26118a1612fc18a0001970d520d0cc0f50050c20ce19803e00e0fa086,
0x1a304f0e30e60011c914a0cc1b41b32da1560000460f10772110f70700e30e62fb00c09d0fb2022190f000104f09b1e50a01e71ec0b20b020a0540b12cb1f41e23051072b52af14f1662b41fb1561a31c31991ba1be0982d61c30000f10460b20b02110fb20a0700542190b12cb0e30f000104f09b3051070e61c91a110608d2db2982dc1c31c30000f10462110fb20a0702191a92f01a10001a01a31a10cb1a30000f10462110fb2020702190f00771a90bf1ad1c11c20cd1a90001a81a90c41a90000f10460b20b02110fb20a0700542190b12cb2020771232e61562f306f1a91560000f10e32190f000110608d2a819c1bc1a92d62a31ad1c11561552991560000f10700e32190f000105404f1991ba1be2e62d608d2e60000f10e32190f000104f09b0e61c909d0e70e51e209d0000f10b20b00700542190b12cb0f004f1231992e529a1061230000f10b20b00700542190b12cb2a72f61061230000f10700e32190f000105404f2fb1232fb00004607f0ff21107000004607007707f077,
0x1f41ce0f709d1e61e72c32133002e619819c1bc1c72d61ad0cb1bb2db2e51a218f0cd2c30000f10700e30770e61ce0f709d1e71e61f41f62190f000104f09b21c0543052e619819c1bc1c72d61ad0cb1bb2f62db18f1a20cd2c30001c01bf0cd1bb0000f104f0e30e62190f00011c91980cc2db1bb1980000f10ae0700e32190f000104f09b0e61c90772e30e70ea1e71fb14a1980cc1bb0361232b32c32e82e80002e81842e80000f10ae0700e304f0e62190f00011c90e71e72e309b21c05418f2da0bc18c03e3001072bb2bc16d16a2b92c30af2c30000ae2b22b12b316e2b30000460f107004f0e30e62190f00011c92e30ea14a1980cc1bb0e71e709b21c0772130363000fb0f71cd2e62002db0a01e00360001c01bb2da1bb00008f0ae0a80ae0000460f12110fb20a0770f707004f0e30e62190f00011c92fb00c1ec09d1e51c30ea1561231a90ce14a1980cc18f1bb2da2110000f12190f00e317b1870ce0cc1bf0ce0000f10e30e61ec00c2190f015618717d0cc1560000f12190f0,
0x2fe1a11e602e2132001bb0540aa0ab28927510310300007005e2a41531530000ca0cd1a61b72a12a32a81412a30000ca0cd1b81b70af1422a12a02a61732a10000460f10ae0702190f00cc0e300104f09b2d62d40c617b0cd1a203e0fb0770f70a00e61821df0ea1e31fb1e02000ca1b81a61b71bb1e71e61c905408d2f621316a0b00b10b22442b92a72731071041022af13c2502510a712727c13c0000f10ae07021c0e32190f000104f2b31051072bb2bc16e16d16a2aa16a0000f12000700e30c61e72190f000104f09b21c0d90a01c80a00000960970960000f107004f0e30e62190f00011c90770e709d1ce0f70c60002d61c02d60000cc1c70c60cc0000cf0c60cb1a40c60000f107004f0e30e62190f00011c92c30e72e81e71e51df19e2d41c02d62d40000f10e32190f00010cc19c1c72d40cb1ad2d40000f10e32e304f0e62190f00011c90b40bc19819e1ac2da19e0000f107005404f21919a18f2e52d60000b40bc0ca1a61980000f107021c0e32190f00010e605404f0771f6,
0x2fb1fb16a0c60000f104f0e30e62190f00011c91db1dd0e71dd0000ae0f10460702190f00cc2d621c0e30010e605404f07709b2d40c61e61e717b0ca0cd1b71821a61b81a203e0fb0f720009619c0a01e01df0ea1fb1e313c02e0332fe2132111a13052b318c1052a314615322c14107e05e2a41650960000ae0460f11530702190f00cc2d60e32d40c617b0ca0cd1a61b807700104f09b1a203e0f70fb2000a00e61821df0ea1e613c02e21c1b71e71e32fe1a118c1031fb1c92731021e02112b31051891bb1240900a911f09619c22c0af2a029e2c616322c0000ae0460f10702190f00cc2d60e32d40c617b0ca0cd1a61b807700104f09b1a203e0f70fb2000a00e61821df0ea1e613c02e21c1b71e71e32fe1a118c1031fb1c92731021e02112b31051891bb1240900a911f09619c15314122c0af2a029e14d1530000f10460700e305411f11928a25f26012211f0000460f107021c2190f00cc2d60e32d40c617b0cd0ca1b700104f09b1a21e703e0fb0770f70a00e61821df0ea1e313c,
0x1c90f21dd04f0c60f00010331f61b40e509d1ef05f0bf1a80cd1ca1a51a408d0d219c1c72d82d80000f00e60cc1dd0331f41f61a31821a81bd2db1a80000cc1dd0f20c604f1c90010f10e60460f009b0bf0331ce0fb0e51ef09d05f1e209c09f1ca0471b41a30cd1ad1a40110d21a71ca0000f10460f20c604f00109b1dd1c90e60cc0f00330e51e209c1ef09d05f1ce0fb0471b40b418208d0cd0bf1ad0bf0001c90e30f21dd0330e703300000104f1dd09b09b0000012190e60f104f0f21c91c90000f00cc0cc0000f00e30010010000e30e60e60002190f20f10f00f00000f21dd1dd0000f20f10e30e30000f20f102a02a0000f20f104f04f0000f20f12192190000460f207f0ff2030f20000f10460c62e30e621904f02a0f00010cc1a31c909b1b41b32da17d17b0ca0cd1b21a603e0fb03308d0c30c12000330000f10ae07707021904f0540e30f00e60011c921c0cc1dd09b0c60961e61e71a31b41b32da17d17b2fc0ca1bb0cd08d1b21b71ae18203e2f003c0f72130a01c81e00ea,
0x3e09b0000bc0cc1a21a20000bc0cc1bd1bd0000bc0cc1bf1bf00008d2e52e31ac1ac00008d2e519c1dd0f219e19e00008d19c2e51c90bc0bc0000f019c0e30e721904f0c600117b0d91df0ea1fb0cd1e006708d08d0002e509b0f10cc0460c60cd1a203e0fb0ca1b81a60c30c12000cd0000f00e70e32e50f10cc0460f21dd09b00104f1e70c617b0cd1a203e0fb0470ca1b81a609c0d90c108d0d90000e70e31e71e700019c1c90e70e700019c0e32e32e30000f10461c90f20c61dd09b0010e60cc2e504f0f003302a1ce0fb0471e60e509d1ef1e205f09c19918208d0cd2e41ad19c2f40d21a419c00004f09b0f20f10e60461dd1c92e50010330f01e60e51e21ce0fb09d09c09f1e81f41f60b70b41a01a52dc2d31991990000e60e30cc1dd1c92e51f41e61b31ac0ca0cd1b71a22dc1e60000f10f20cc03304f02a2191c019a18f2e52e50000f01dd1c91a01ac2da1ac0000e30f00e60cc17b1820cd1b30001dd1c90e30f00e60cc1a31b41b30332d81e62da17b1820cd0330000cc0e6,
0x2a702a0cd1061060000010331bf1bd0b00b12a72a70000b121902a2db0b00012cb02a0000010b20010000010b10b10000010b00b000000119c2e31e70e33002b310709b0010002ce0ae04f1c904609b2bb2bc16e09b0002db1e002a0c60e30012e32191c90ae3002ce2ce0003000f10e62db1cd2db0001c904f0010462e31e73003000001df0e31fb0e30000460f20470460001c90cc0cd0f118c1c90001df19c0ea1df00009b0460fb0460001a21c92e52e308d1dd2da1c90001bd1a21bf1dd08d1e02db2db0001ac0cd0cd00019e0e71df1df00019e0e71e01e00000bc1a209b0f10cc]

theorem Ω1 : ∀ v, v < 24 → (Tm 0x9a3).testBit v = true → v < 4 ∨ (7 ≤ v ∧ (0x9a3 : Nat).testBit (v - 7) = true) := by decide
theorem Ω2 : ∀ v, v < 24 → (Rm 0x9a3).testBit v = true → 4 ≤ v ∧ ¬ (7 ≤ v ∧ (0x9a3 : Nat).testBit (v - 7) = true) := by decide
def Θ0 : Γ 0x9a3 δ6 β7 β8 δ7 = true := by decide +kernel
def Θ1 : η 12 12 4095 255 1106 77 (ξ ξ4 δ6 β7 β8 δ7) (τ δ6 β7 β8 δ7) κ8 = true := by
  decide +kernel

-- params: depth 12 tokBits 12 tokMask 4095 perChunkM1 255 steps 891 chainFuel 63 nfixed 1179
def κ9 : Nat := 0x8002b000000000000000000000000000000000000000000000000000000000010105600000000000000000000000000000000000000000000000000000000000800ec00000000000000000000000000000000000000000000000000000000000000180003ffffffffffffffff7ffffffffffffffffff
def β9 : List Nat := [0x7,0xb,0xd,0x182,0x502,0x4402,0x80402,0x6002,0x184,0x504,0x4404,0x80404,0x6004,0x188,0x508,0x4408,0x80408,0x6008]
def α7 : List Nat := [0x400070,0x208030,0x408030,0x410030,0x420030,0x840030,0x108050,0x208050,0x408050,0x210050,0x410050,0x120050,0x420050,0x9210,0x801210,0x108210,0x208210,0x210210,0x810210,0x900210,0x210810,0x410810,0x810810,0x420810,0x820810,0x240810,0x840810,0x409010,0x421010,0x821010,0x841010,0x248010,0x920010,0x200260,0x401060,0x208060,0x408060,0x210060,0x410060,0x120060,0x420060,0x840060,0x801220,0x108220,0x208220,0x210220,0x810220,0x900220,0x410820,0x420820,0x820820,0x240820,0x840820,0x409020,0x421020,0x821020,0x841020,0x248020,0x920020,0x801240,0x108240,0x208240,0x210240,0x810240,0x900240,0x210840,0x410840,0x810840,0x420840,0x820840,0x240840,0x840840,0x409040,0x421040,0x821040,0x841040,0x248040,0x920040]
def α8 : List Nat := [0x53,0x63,0x35,0x55,0x65,0x39,0x59,0x69,0x71,0x292,0x800092,0x10122,0x800122,0x8822,0x100822,0xa022,0x402022,0x18022,0x808022,0x110022,0x500022,0x80842,0x8882,0x18082,0x808082,0x110082,0x500082,0xc00082,0x220102,0x402202,0xa802,0x88802,0x222002,0x602002,0x1c002,0x80c002,0x38002,0x540002,0x700002,0x294,0x10094,0x800094,0x614,0x1414,0x800414,0x1814,0x5014,0x11014,0x201014,0x44014,0x30014,0x40224,0x1824,0x5024,0x11024,0x201024,0x18024,0x8844,0x100844,0x18044,0x808044,0x110044,0x500044,0xc00044,0x8884,0x100884,0x18084,0x110084,0x500084,0x20304,0x11104,0x201104,0x220104,0x22204,0x402204,0x60204,0x101804,0x180804,0x203004,0x15004,0x111004,0x301004,0x2a004,0x222004,0x602004,0xe0004,0x2a0004,0x1c0004,0x380004,0x700004,0x298,0x10098,0x800098,0x20218,0x11018,0x30018,0x220018,0xa00018,0x10128,0x800128,0x1828,0x8828,0x402028,0x804028,0x18028,0x808028,0x220028,0x500028,0xa00028,0xc00028,0xa48,0xc48,0x800448,0x8848,0x80848,0x5048,0x18048,0x808048,0x110048,0xc0048,0xc00048,0xa88,0x808088,0xc00088,0x20308,0x11108,0x30108,0x220108,0xa00108,0x2a08,0x22208,0x402208,0x60208,0x1c08,0x3808,0x101808,0xa808,0x88808,0x180808,0x15008,0x111008,0x2a008,0x222008,0x602008,0x80c008,0x444008,0xc04008,0x38008,0x70008,0xe0008,0x2a0008,0x540008,0xa80008,0xe00008,0x800070,0x8000b0,0x800130,0xa30,0x20230,0x40230,0x400230,0x800430,0x1830,0x8830,0x11030,0x201030,0x804030,0x28030,0x808030,0x880030,0xa00030,0xa50,0x20250,0x40250,0x1450,0x800450,0x1850,0x8850,0x11050,0x808050,0xa00050,0xc00050,0x390,0x800190,0xa90,0x400290,0x8890,0x808090,0x110090,0xc00090,0x710,0x20310,0x800510,0x11110,0x201110,0x220110,0xa00110,0xe10,0x40610,0x2a10,0x22210,0x402210,0x60210,0x440210,0x1c10,0xc0410,0x880410,0x3810,0x101810,0xa810,0x88810,0x203010,0x15010,0x111010,0x301010,0x2a010,0x80c010,0x54010,0xc04010,0x38010,0xa8010,0x888010,0x70010,0xa80010,0xe00010,0x800160,0xa60,0x20260,0x40260,0x800460,0x1860,0x11060,0x201060,0x808060,0xa00060,0xc00060,0x8001a0,0xaa0,0x8080a0,0xc000a0,0x20320,0x800520,0x11120,0x30120,0xa00120,0xe20,0x40620,0x2a20,0x22220,0x402220,0x60220,0x440220,0x1c20,0x44420,0x804420,0x880420,0x101820,0xa820,0x88820,0x7020,0x203020,0x15020,0x111020,0x301020,0x80c020,0x54020,0xc04020,0x38020,0x888020,0x70020,0x2a0020,0x540020,0xa80020,0xe00020,0xac0,0xc000c0,0x20340,0x800540,0x11140,0xa00140,0xe40,0x40640,0x22240,0x60240,0x440240,0x1c40,0x804440,0x3840,0x101840,0xa840,0x203040,0x15040,0x111040,0x301040,0x2a040,0x80c040,0xc04040,0x38040,0xa8040,0x888040,0x70040,0x2a0040,0x540040,0xa80040,0x700040,0xe00040]
def γ0 : List Nat := [0x82086,0x84086,0x84106,0x214a,0x10014a,0x40014a,0x41004a,0x490a,0x40090a,0x8210a,0x8410a,0x48010a,0x81080a,0x81200a,0x2432,0x400912,0x42112,0x102112,0x108112,0x408112,0x480112,0x24a2,0x204a2,0x2004a2,0x820a2,0x840a2,0x2400a2,0x84222,0x204222,0x24c2,0x102142,0x108142,0x408142,0x480142,0x108442,0x410442,0x420442,0x481c,0x4ac,0x40ac,0x214c,0x40014c,0x248c,0x2048c,0x20048c,0x2408c,0x8408c,0x20408c,0x80120c,0x20420c,0x81020c,0x41040c,0x81080c,0x82080c,0x82100c,0x84100c,0x81200c,0x2000d4,0x2154,0x40914,0x400914,0x42114,0x82114,0x102114,0x84114,0x104114,0x480114,0x12414,0x102414,0x108414,0x408414,0x210414,0x410414,0x2000e4,0x24a4,0x204a4,0x2004a4,0x210a4,0x840a4,0x4924,0x42124,0x104124,0x108124,0x12424,0x210424,0x410424,0x120424,0x24c4,0x204c4,0x2004c4,0x210c4,0x410c4,0x810c4,0x240c4,0x2040c4,0x102144,0x84144,0x108144,0x408144,0x81244,0x204244,0x208444,0x210444,0x410444,0x120444,0x2438,0x82038,0x200d8,0x2000d8,0x4918,0x40918,0x42118,0x84118,0x104118,0x48118,0x108118,0x408118,0x480118,0x108418,0x208418,0x408418,0x204a8,0x2004a8,0x210a8,0x240a8,0x840a8,0x2040a8,0x480128,0x84228,0x204228,0x12428,0x208428,0x408428,0x24c8,0x210c8,0x2040c8,0x84148,0x108148,0x408148,0x480148,0x81248,0x204248,0x12448,0x102448,0x108448,0x408448,0x410448,0x120448,0x420448,0x24b0,0x204b0,0x2004b0,0x420b0,0x820b0,0x840b0,0x2040b0,0x2400b0,0x42130,0x82130,0x408130,0x480130,0x102430,0x24d0,0x204d0,0x2004d0,0x420d0,0x820d0,0x840d0,0x2040d0,0x42150,0x102150,0x84150,0x108150,0x480150,0x204e0,0x2004e0,0x420e0,0x820e0,0x840e0,0x2040e0,0x102160,0x84160,0x480160,0x208460]
def κ1 : List Nat := [
0xd70000630d60d600006e0d50d500005d0d40d40000580820850d30d30000400630660d20d200003d07d0830d10d100003307d0820d00d000003306e0730cf0cf00002206e0710ce0ce00003c07c0830cd0cd00003c05f0660cc0cc00003207c0820cb0cb00003206d0730ca0ca00002907c0810c90c900002906d0720c80c800002905f0640c70c700005007a0850c60c600002707a0810c50c500002705d0640c40c400001f05d0630c30c300001f0500560c20c200000d07a07d0c10c100000d01f0220c00c00000730bf0bf0000580be0be0000720bd0bd0000640bc0bc0000710bb0bb0000630ba0ba0000560b90b90000830b80b80000730b70b70000720b60b60000710b50b50000630b40b400001c0b20b20000460b10b10000190b00b00000050af0af0000010ae0ae00001c0ad0ad0000460ac0ac0000190ab0ab0000050aa0aa0000010a90a900001c0a80a80000460a70a70000190a60a60000050a50a50000010a40a400008908a0a30a300008808a0a20a20000880890a10a1,
0x8908b08c10310300008808c08d10210200008808b08d1011010000580820851000850000400630660ff0ff00003d07d0830fe0fe00003307d0820fd0fd00003306e0730fc06e00002206e0710fb02200003c07c0830fa0fa00003c05f0660f90f900003207c0820f80f800003206d0730f70f700002907c0810f60f600002906d0720f50f500002905f0640f40f400005007a0850f30f300002707a0810f20f200002705d0640f10f100001f05d0630f00f000001f0500560ef0ef00000d07a07d0ee0ee0000580820850ed0ed0000400630660ec0ec00003d07d0830eb0eb00003307d0820ea0ea00003306e0730e90e900002206e0710e80e800003c07c0830e70e700003c05f0660e60e600003207c0820e50e500003206d0730e40e400002906d0720e30e300005007a0850e20e200002707a0810e10e100002705d0640e00e000001f05d0630df0df00001f0500560de0de00000d07a07d0dd0dd0000830dc0dc0000730db0db0000580da0da0000720d90d90000640d80d80000710d7,
0x13800002a13713700001b13613600000f13513500003a13413400003713313300003f13213200006013113100002a13013000001b12f12f00000f12e12e00007b12d12d00000e12c12c00000612b12b00007812a12a00002512912900000212812800006807607712712700005907407612612600002d03603712512500002407f08012412400002402c02d12312300006106f07712212200003406106512112100002104704b12012000001402102311f11f00001206b06f11e11e00002f05c06511d11d00006907808711c11c00004e06907611b11b00002504e05711a11a00001d07808011911900001d02502d11811800000701d02111711700004711611600007611511500005711411400008011311300002d11211200006f11111100002311011000005210f10f00002110e10e00007910d10d00002610c10c00007810b10b00000210a10a00008b08c08d10908d00008a08c08d10810800008a08b08d10710700008a08b08c10610600008908c08d10510500008908b08d104104000,
0x16b00008016a16a00002d16916900007f16816800006f16716700002116616600000f16516500007916416400002616316300008616216200006516116100003716016000002a15f15f00003015e15e00007815d15d00002515c15c00000215b15b00006807607715a15a00005a06706815915900004d05905a15815800004c06506715715700004204c04d15615600006106f07715515500003406106515415400002303403615315300005306006815215200002a05305715115100001b02a02c15015000001506006114f14f00004705205a14e14e00000f05205314d14d00003003a04214c14c00001206b06f14b14b00001203003414a14a00002f05c06514914900000c05c06014814800000c02602a14714700000302f03014614600004e06907614514500002504e05714414400001d02502d14314300000704e05214214200000701d02114114100008714014000007613f13f00005713e13e00008013d13d00002d13c13c00005213b13b00002113a13a00002d139139000060138,
0x7708608719a19a00006708408619919900005907407619819800004c06506719719700004204c04d19619600003704104219519500002d03603719419400007007f08719319300003f07007419219200002407f08019119100006106f07719019000003406106518f18f00002303403618e18e00002a05305718d18d00001b02a02c18c18c00004705205a18b05a00002104704b18a18a00001402102318918900000f05205318818800000f01401518718700000a00e00f18618600003003a04218518500001206b06f18418400001203003418318300000901201418218200005c07908618118100002f05c06518018000002602f03717f17f00000c02602a17e17e00000302f03017d17d00006907808717c17c00001d07808017b17b00000200700917a17a00008717917900004d17817800005717717700008017617600002d17517500001b17417400004717317300002117217200007b17117100000a17017000000916f16f00008716e16e00008616d16d00007616c16c00006516b,
0x841cf1cf00003b04604d1ce04d00000a00e00f1cd1cd00003a06b0741cc1cc00003003a0421cb1cb00001206b06f1ca1ca0000120300341c91c90000090120141c81c800000603a03b1c71c700000600900a1c61c600005c0790861c51c500002f05c0651c41c400000c05c0601c31c300000c02602a1c21c200000507907b1c11c100000302f0301c01c00000030050061bf1bf0000690780871be1be00002504e0571bd04e00001d0780801bc1bc00000701d0211bb1bb00000206906b1ba1ba0000020070091b91b90000010780791b81b80000010020031b71b70000871b61b60000861b51b50000801b41b400002a1b31b30000211b21b200000f1b11b100007b1b01b000000e1af1af00003a1ae1ae0000301ad1ad0000091ac1ac0000861ab1ab0000841aa1aa0000801a91a90000361a81a800007f1a71a70000601a61a600002a1a51a50000211a41a400000f1a31a300007b1a21a200006b1a11a100003a1a01a000003019f19f00000919e19e00007919d19d00007819c19c000,
0xa00e00f1fd1fd00003a06b0741fc1fc00003003a0421fb1fb00001206b06f1fa1fa0000120300341f91f90000090120141f81f800000603a03b1f71f700000600900a1f61f600005c0790861f51f500002602f0371f41f400000c02602a1f31f300000507907b1f21f200000302f0301f11f10000690780871f01f000001d0780801ef01d0000020070091ee1ee0000010780791ed0010000871ec1ec0000861eb1eb0000801ea1ea0000601e91e900002a1e81e800000f1e71e700007b1e61e600003a1e51e50000301e41e40000091e31e30000791e21e20000770860871e11e10000670840861e01e00000370410421df1df00004b0800841de1de00003604b04c1dd1dd00002d0360371dc1dc00007007f0871db1db00002c03f0411da1da00002407f0801d91d90000230340361d81d80000530600681d71d700002a0530571d61d600001b02a02c1d51d50000150600611d41d400002104704b1d31d30000140210231d21d200000f0520531d11d100000f0140151d01d000004607b,
0x8022822800002303403622703400005306006822605300002a05305722502a00001b02a02c22422400001506006122306100001402102322222200000f05205322100f00000f01401522022000001907b07f21f01900000a00e00f21e00e00003a06b07421d21d00003003a04221c21c00001203003421b21b00000603a03b21a21a00000600900a21900900005c07908621821800000c02602a21702600000507907b21600500000302f03021502f00006907808721421400000200700921321300007708608721221200006708408621121100005907407621021000004c06506720f20f00003704104220e20e00004b08008420d20d00002d03603720c20c00007007f08720b20b00002c03f04120a03f00002407f08020920900005306006820820800002a05305720720700001b02a02c20620600001506006120520500001501b01c20401c00002104704b20304700001402102320220200000f05205320120100004607b08420004600001907b07f1ff1ff00001903b03f1fe1fe000,
0x5625225200001104f05425125100000401001325025000001805d06224f24f00001804504a24e24e00003805b06624d24d00001604304a24c24c00001004304924b24b00000405b05e24a24a00000402e03124924900000401001324824800004406a07524724700001e06a07124624600001e04f05624524500001104f05424424400001103903e24324300000806a06d2422420000132412410000a202b07e0812402400000a202907c08123f23f0000a204406a07523e23e0000a201704404a23d23d0000a201104404923c23c0000a200806a06d23b23b0000a200801701a23a23a0000a20722392390000a206a2382380000a204f2372370000a20112362360000a101704404a2352350000a101604304a2342340000a101004304923323300007708608723208600006807607723107600006708408623008400005907407622f07400004c06506722e06500003704104222d22d00004b08008422c04b00003604b04c22b03600002d03603722a02d00007007f08722907f00002407f,
0x27c00002806c07227b27b00002805e06427a27a00002006c07127927900002005105627827800001305105427727700001302802b27627600004406a07527527500001704f05527427400001704404a27327300001104f05427227200001104404927127100001103903e27027000000806a06d26f26f00000803903c26e26e00001126d26d00005b26c26c0000a302b07e08126b07e0000a303d07d08326a07d0000a303307d0822692690000a303207c08226807c0000a302907c0812672670000a302806c0722662660000a302707a0812652650000a301805d0622642640000a300d07a07d2632630000a301605b0622622620000a301604304a2612610000a301602e0352602600000a300405b05e25f25f0000a300402e03125e25e0000a300401001325d25d0000a306a25c25c0000a301125b25b0000a301625a25a0000a30042592590000a301a25825800003106c07325725700002806c07225625600002005105625525500004406a07525425400001e06a07125325300001e04f,
0x752a82a800001e06a0712a72a700001e04f0562a62a600001e0390402a52a500001704f0552a405500001704404a2a32a300001103903e2a22a200000803903c2a100800000801701a2a02a000005b29f29f00002e29e29e00004929d29d00001329c29c00003105105829b29b00002806c07229a29a00002805e06429906400002005e06329829800001805d06229729700000d04504829629600001e06a07129529500001e04f05629429400001704404a29329300001104f05429229200001605b06229129100001602e03529029000000b04304828f28f00000b03803d28e28e00000b02e03328d28d00000405b05e28c28c00000402e03128b28b00000401001328a28a00003105105828928900002806c07228828800002805e06428728700001302802b28628600001e04f05628528500001704f05528428400001103903e28328300000801701a28228200001604304a28128100000b02e03328028000000405b05e27f27f00000402e03127e27e00000401001327d27d00005b27c,
0x2d300001e06a0712d22d20000110440492d12d100001103903e2d02d000003805b0662cf06600001605b0622ce2ce00001604304a2cd2cd0000100430492cc2cc00001003803e2cb2cb00000405b05e2ca2ca00000402e0312c92c90000040100132c82c800003106c0732c706c0000310510582c62c600002806c0722c507200002006c0712c42c40000200510562c32c30000130510542c22c200001302802b2c12c100001805d0622c005d00000d0450482bf2bf00004406a0752be2be00001e06a0712bd2bd00001e04f0562bc2bc00001704404a2bb2bb00001605b0622ba2ba00000b02e0332b90330000040100132b82b800002006c0712b72b700002005e0632b62b600001302802b2b52b500001805d0622b42b400001804504a2b32b300004406a0752b22b200001605b0622b12b100001604304a2b02b000001602e0352af03500000b02e0332ae2ae00000405b05e2ad2ad00000402e0312ac2ac00002006c0712ab2ab00002005e0632aa2aa0000200510562a92a900004406a,
0xdf0ec1fb0e41e22e90b51bc1d91b42da0630001ec08606a1ea0e804b1b607f19b2de1d90ce1a31d50c82e900009d1e21e20000e40ca0cf0b71a30b70000f00ff21d06a0000df0ec1a004400008607f2140161b61ec2ea0631d90c30ce0d21cb1d502019b0ba1ea0df0ec1a00630000b50b60b720c0200001bc0c30d21b91cb0ca2ea0000162db2ce08d06300008607f2141b61be1db1e12db1b600008607f2141ec1f020b2120161ec00002005e0632ea05e00004406a0752e907500001704404a2e82e800001104f0542e72e700001605b0622e601600001604304a2e52e50000100430492e42e400001003803e2e303e00000405b05e2e22e200000402e0312e102e00004406a0752e02e000001e04f0562df05600001704404a2de2de00001104f0542dd2dd00001103903e2dc03900001605b0622db2db00001604304a2da2da0000100430492d92d900001003803e2d82d800000405b05e2d72d700000402e0312d62d60000040100132d50130000130510542d42d400004406a0752d3,
0x1762bb1760001b62ea08606a07f2141b41d92db1910002b71911761760002111f516d1811992b21810002b717b1912ba1910000af0b00b12bb2bb0002aa2b71062b70001761711082b71710001c51b81dd2db1b40ce0c31c21c00201dd0001c51d90ce0c31d51c00201dd0001ec1b60010632090df0e80ec1fb2060e40b70b61a71dd0ce1a30c81df0cc05d1c305d0002140861ec1b60010631ff2090df0ec1fb0e421d0e82060b70b61a71dd0ce1a30c81df0cc1e01d60c217906a04b07f19c16205d2e92e20052de1b02d205d0001ec1b60010632090e82060ec0df1fb0b70b60e41a71dd0ce1a30c81df0cc1e02141e22e92e900021d0f90091e32e221d0001e01621811992a81620002091ff05d0b01681912b605d0002ba05d0ae15d17a2a005d0001071711762ab2d200008607f21417917c19319a2ba1790000972da09b08d1b02e219c00008606a04b07f2141b41bc1dd2da1dd0000b50b61dc0b600009600101d19c1b81bc2d200100008606a04b1b61ec07f2140160631c51e01ea,
0x161e21ea0f00ff21c0f71e50e009e20c1f21f30970e91bc1931621642b10ae17b15d2a715d00005d0d601d1b51ab0192280f00f42e21f209d09e1f61f70e60f400005d1b52280222240f40ff0f00d620901d1ab1e11c51e21e50e009e20c1f21f30970e91bc1931621642b10ae17b15d2a70f400016416a1082bd1640002b12ad0b02b100020901d16e17c19319a2b11930000af0b12a82be1072be0001e31e50e61e50001b51ab0d60df0ec0192281f705e0f00ff1e50d60001e11e01c52180841b52e01b50001ab0ec0df07f0f00ff0d61e50d60001ab0df0ec1fc0e81e10011e01c504b07f1f320609d0162e008d1b40b507f00004b1ab0df0ec1fc1e10e81fb0b70011e01c50b607f1e219b2e007f0000d90db02d07f0001e11e01c51f52112121ab2d31ab00021407f0861ec1b606a00105d1f521109d1811761ab1c51e02d305d00004b1ea2092e81810001b61910c30d21cb0ca1c72ea1ec17905d1810012141f509d21108606a04b07f0e82080de0b519e0e32062e519b2d71e6171,
0x2240b42db2da0840b400002202a0ef2241c70961ae0ff0841641eb08d2ca2ce1ff0b400009c0d720920d2e51640000cf0ca05d0d502215d2ea09609c0bb1b10f50f722d2241b30ff02008419b0d720920d2e506e00015d2ea05d1641621b40ce0c30d21cb0ca0bd0d502d06e0bf1b10d50000d20c304b22809609c20b2120bd2e51ea0440b40bd0000c30d21c709604620d2ca0440bd00015d1622ea1b40c30d21cb0ca0ce05d16404b22809609c0bd1b11ac0f12b10d90d52060b72e520c20e20f0ec0d500015d1622ea1b40ce0c30d21cb0ca1d01c705d16422204b22809609c0bd0132d91da1c20052db0972b10750b31aa0bd00015d16205d1eb1ea2b12b100004b22809609c1b41d91de2da1b400004b2282ea09609c1db1931b41de2da1620000c30d21cc1930000df0ec1fb0e80b72b10b50c30d20442b10001b41dc0bd2b10000f50f702d16400021c1e50f71e500009c09d0f00ff09e21c1e50f70f40001be2ea2ea0001e115d09c1f000115d00005d1b51ab1e11c50d601d2090f4,
0xc200021200e1a92d10c31641c52d10002121fc0e61f61fa00e1a920d1f009c1ec0cf1c51e01e11b50970ce09d1d42d119e09b0f42281812d10000ce09c0220bb0f41af2e20f40001f60d21931cb1c70ca2ca19e0cf00005d15d2ea09609c0d50220b420b21200e20d1a90c30d21931cb1c70cf0ca0bb1b10f50f722402602a22d0ef0ff0842e519b2ca1f209e1fc1f60e60d50000df0ec1fc00e00005d0d502215d2ea09609c0b40c30c41d91de1dc1a90e80d70660f500e00f1e70ef0e30e42062071f420e0de0980e61e41c12112d62cd08d0b40000d70e80c31de1d90222ea09609c2241e80e31e71fd2010f70de22d0ff1640841e91c12da2ca08d0660000960970981640001de1d909620920d1a92cd1a900005d0d502215d2ea09609c0b40cc0d21d21c61d906e0f50f722402a22d0ef0ff21b0842d81641eb08d0662ca2ce1fe0b40001c609609c22000e00f0130ef1ac06e00005d0d502215d2ea09609c1cc1cb1c70ca0cf1d006e1d91de0b40f522000e1b10130b400002209609c,
0x1e01b820d20b2be18e0af0b00b12a81072b32bd16916610e23812110210c2392bd00021200e2021f220c20d1f011c0a512110d10211510c25510e23f10e0000a50a424824924a1211210002102ea1bc1be0ce1d71b800e11c24b25211512612724d11c00024b23a12312423f24b00020210e11f12024b24b0002ea1bc1be0ce1d71b811c11b25211811723f11c00025224510125200009c02e0220c80ce0bb1b31d52c41071082ab29c0b218918e2a00350ae18e0000af0b12a82a800023823b23e1162380000a41be1bc1b811911c10b24611c0002b32b015b2b30002c116c2c32c22c618e2c20002b429c2c12b815c2c10001071082b429c29d0b129d0000b21841902b42b400009c02e0220c80ce0bb1b31d52be2c41071082ab29c0b218918e2a00350ae2be00007206c2c41942c400021200e1f009c1ec1a92d10e020c0c20d40d21930bd1cb1c70ce0220ca1d006e0f502602a0ef09e1f20972c919d0bd0002d121200e1f009c1ec1c51b509709d09e0f00d41ea0d40000c30c20c01d7,
0x1f202e0220c21b90c80ce0bb1b32400a511d10210c2562400000a50a424924a11d11d00021200e0e020c1f009c1f202e0220c21b90c80ce0bb1b31d520d20b1201012531250a60a711824c1101132540ae0af1632402ad1081672c42400002ad2ac18f2ad0000af0ae16317f2ac1630002531250a72540220f700f2201b90ca0c81df23d0b223c2362c31071780082540002422462471201200000220f700f2201b900e2531250a60a723d2472540b124c1102c32a01072c42361672b423d0000b117318a05a2c32c300024c24e10a24c00011811224c11800025625712512500021200e0e020c1f009c1f202e0220f700f2201be1bc0c21b90c80ce0bb1b31d52ea1d71d41e01b820d20b2022d42bd29d2c20af0b00b12a32b316c2bc16916610e12110f23d24110123725325624b11a2bc00024224624111f2410000a60a723d23d00010223725310f11411323f10f0000a512110210c2561210002ea1bc1be0ce1d41f21d721200e2022d40e020c1f009c02e0220f700f0c21b90c80bb1b3,
0x15318216315f0932ae10825c25b18425c00026707e18218200017d15e17d00007c26918616f1882c62c600018515e1832a215e00026326517e15f2630000a927414514226f2980000f00ff21a2980641430640002742720ad27400020c0f01ad09c0ff21a02e2730aa28c14814928028b10528c00009020c0f01ad09c0ff21a02e0220f700f2201d509128a0ab0ac28127310512d12c12b09226315f26513929529415a1332912640b00b21742b82730000902612642601972640001d518c18d15f05515f00009c02e28c15728a28b15428a00010510427e15415727115700021200e0e020c0f01bc0c21be1b90ca0bb1ad1f009c0ff21a1f202e09f0220f700f2200c81df2ea0ce1d71d41e01b820b2bc0e62102d424011d1221261012502510a60a711b08e08f23523428c15715928929b1052d400009c27f28c10528c00008e2342330ad2340000ab0ac2352350002442431261260000a811111e12224f12200025025111b25000009c0a40a511d10211125011d00021200e0e020c1f009c,
0x18214e13b29614e00002a02d15f0331071771752a61770000aa0ad29026015327827913f15300025e2600b02600002902911492900001041032960ac2872882861552860000ae0900930930000930a90930002090160160000960011be0010000f006a0ff21c0f72132cd09e1f50df0e020c1f30e92cd00009d09e09e0000f006a0ff21c0f721321a0220db1f52111ab09d2ea0ba1d91de1a90e80d71e70e30a02062cd08d1a22d72cd0000ff0f00c20d20ba1ae0ba0000f006a0ff21c0f721321a1e50d70db2e220c1f60e30db0001f020b2121ec09c00e0bd2ea1b50160f00ff12c21a1e51fc2e20e61f612c00009c2281ea0160160001ec0bd2ea1b51f009c0f012c09d09e12c0001ec0220bd2ea1b50f01bc0c21be1b90ca0bb1ad0f700f2200ff21a0c80ce1b321200e0e020c1d51df1d71d41e01b820d1f009c20b0d51f21f309f02e19b2d428c0a929812a12810412925c14529429214115515306412c26317d2c612c0000a909c02e1f30220f700f2201df29529a14112c26317d2c6,
0x7d2bf1962bf0001702bb17000009026925e07c18625e0000901df0ce0c226317d09414e2630000ca0c81df27426e13f1582751580000ce1d41d70c81d529804b22809c2e20052de2011a50d802d0da0ca1df27127f27414d13f26f26f0000ce1d41d70c81d529809002d0ca1df0c222809c0aa14827f13613519214025d15314b17d19426527f0000aa0ce1d41d70c81d529809002d0ca1df22809c27913d25d1531942a30b00b226625f1921801612a21920000902621801611972a32a30000aa0901d509c07e2601461821770af0942ac25d0951060b225825d00026518218200009019407e0b218f26207e0001df17f1941951602a519400009c27129014813627c2710002741522712910ad27100002a02d0ce0c21b90c81d50ca13329813e15614715127413e00013e13c2742780aa13e00010412913313028d13300027426e13b26e00014a14614c27014c00028f28d28e1561560001b92981281280002702711582710000940910940000930740f902a02d0ce0920aa153277177,
0x9d0ce0c20d21cb1c70440ca0b72051c81a30e32061a52e508d2db0bc02d28209013814f12f12e0aa25910810629f29e16b12f00009025a2590b02590002842810ac27d27a14f14f00008d10310513826c1380001a32080a912e28414210513829327a0ac2820000ab0ad2762840000a928228414214200010312f12e28212e00022820d1811cf0001e11931a700013e12c0010972cd1b40c204b22809c19e1a709b1c71cf0cc19c1ab09b00012c0012cd04b22809c0d51b81bc1be2ea0c20ce1e01ab1b91d41d70c80ca1d50160d60e80b50df0ec0632e91a519f1f701c0e30d82e221d20102d0050da2de07402a1b013e29810410328613127c2871280ab29713e0001042861561282860000ca0c219f0ce0c81a50e32010d802d0da0740f902a1d504b22809c1f72e20052de21d01c1d71d429826f1561580aa13a14013f26327714b29800004b02d07402a1560f90050e31f71df0c222828827913d13a26314c13425e17d1942671702662b507d2bf1981071722a913a0001871652b52b5,
0x9d2e808d0bf0ce0ca1d10be0742db1d50bc1c72052080b71a30e31e814309027d1081501372590740000a91441432851031052780ab0ac29314300012c0012cd13e1b40c209c0160440630d20d601600012c0012cd13e1b41a704b22809c1f21ff04609d2e51811e60e80b51fd1a208d0e30e42d720e1ab0e62e500012c0012cd13e1b41a70ce0c204b22809c2221c31c11dd1c21c00d219d0c709d1c81d11cf0e80440b71a32112052080e312f20620e2e508d2db0bc02d1e80be0bf07427d0a91321031052842930ac27a27b2761550c700012c0012cd13e1b41a70ce0c204b22809c09709d1cf0b514f0d21cb1c70442110e812f0ca0b72052081c81a31d10de0e31a02061a52e508d2db0bc02d1e80be0bf0740f922227d0a913210310528426d2930ac27a27b1552220000a91420ad28428313213200009c0901561051082590ab0ad27d27d0002812590ac25900008d10810629f29e16b10800012c0012cd13e1b41a709709c09d1cf0b51ab0d60df0ec06309b03f0e314f0000b509c,
0x19e19f0e40d00000cb0d00d31d10cb0001a80e41a40c90cb1dc1a800020c1a80e30cb1a41a800012c0011dd2180840861b52ea2ca1eb16220d1a91a719d1cf0750bb08d00100009719d19d0001dd08608421812c1eb1f52110751eb00009c1620e80861b52ea0840df0ec1fb0e40b70cf1b40d71de08d1620000c20cf0cf0000220bb0611de1d82d91de0000e80861b52ea0841db1931621de0220d71e908d0df0ec2da1fb2240e40f51e71620001dd0861b52ea12c0010d20e803f1620220d71e90df0ec1f72ca1c11641cc1c60cc2ca0000e80861b52ea0b51d91b40220d71e90df0ec2ce1fb03f0b70b603f0001dd0861b52ea08421812c00120920d1a90c21a70d20ce1cb0201d51c22ce0971eb0750d200012c00109c2cd22813e1b41a704b1dd0b50971cf09d1dd0002e512c0012cd13e1b41a70ce04b2090e82060e32011a30de0c809b1c204b0002e50c712c0012cd13e1b41a70ce04b22809c0161f52111ab09d2e818108d2db1d50bc02d07404b0000740e80740000c20d21cb09c,
0xef0000c21dc0c40c51c41bc1640c50002071fc0eb0e72010ed1fa1ca1c71b71b91ba0c80ca1df19f2d01c70001ca2071fc0eb0e72010ed1f61fa1c70c61bf1a12c81c70001ca1c81c90ca1ca0000dd0e10e22072070001fa1fc0e70eb1f62010ed0c61a12d02c81c71c70001a119e0ca1a10001cb19f2cb0c60000010cb0c90cd0d11d01d10c61c01b909609709c1ea09d2121ec00e1cf02206e0f50f702a0ef21b1ad2dd0d10000010c90cd0d11d10c61b90cb1c01d01cd09c09709d1ea08606a1cf0de1c209a2c81f91f80e41ea0000010c90cd0d11d10c61b90cb1c00971d01cd0751ea09a2c81f91f80e41ea00009c0010c90cd0d11d10c61b90cb1c009709d09e0de1cf0f00220ef0531ea00009c0010c90cd0d11d10c61b90cb1c009709d0d009e0de1ea20d1cf0750f008407500008d09c1e20010cb0c90cd0d11d10c61c009e0de1ea1a80f00220560531ea0000e80df0de2080de0000cb1cb1df0c50cd0000cb0c90cd1df0c90000cb1c21cb0d00cd1c20000c10c51641c21c2000,
0x1bc1be2ea1b80c21e02d31b919f0ca1be0001ee1ca19e2cc1ee0000cb20e0d12070ea1fb0eb2011ee09c1f109d1f80c21641b41c51910220ef02a22d2201e72e71ee00020e0d70470d12070ea1fb1f81f61ee2c82cb2cc04d2cc0000cb0d12070ea1fb20e1f81f61ee0ec20f1a60d71ca19e2c82cb2cc04d0d70000b50cb1a60d12070ea1fb0eb20e1fa0c21641b41c50220660d71e70f50d70000cb0d12070ea1fb20e1f81ee1ca0c619e0ca1e11cc0cc19e0000cb1a60d12070ea1fb0eb20e1f81ee1fa08606a1b61b40c20ce0b51ca0c61a30ca0b50000d12070ea1fb1fa0cb0c90cd0b80c50d00cb0000d12070ea1fb0ec0eb1fa1bc1be2ea0ce0b51a61a600020e0d10ea0ed2010ea0001fa0d10e30e50e720e20e0000d12071fc0e71fa1ee1fa0000d12071fc0eb0e72010ed1f11c71fa0c20c508606a0cb1bc1b41fa00009c0d12071fc0eb0e72010ed1fa09d1c70c20c50cb1bc1b40220ef02a22d2201e72e71fa00009c0f50f722d21b1e403e22d00002a00f0f502a0000f00ef053,
0x3402d0360f20f621c0de0e60fe1640991fc1a92112120e82052e41e71e40e40e60000851be09604e0ca1d60c90ee21c02f21b0fa0fe0ff00f0de1640990e61fc1a92120e82052081e92e72e70000e71fc0ed1fc0000851be21c0fa0e70dc1e30e700009604e0de0ca1640991d60c90ec1a90e61fc0ed0e60000851be21c0fa0e60dc1e30e60000851be09609c21c0fa00902f1f71fb0a00e90ed2010ed0000851be09609c21c0fa0fe00f00921b02f00e0ec0e81f70a01f81e32012e70ec00009c09604e1d60c920709e1a91f500e0de0de0001be0ee0ef0ee0000c90c80ca1e11cc0cc0ca0001d60c91cb1dc0cc0c81e10c80000850c90c21a70ce0ca0c81c01d603906a1d600009609c09c00004e0960960001bc0c21b91ba1b70ca0c806a04e04e0001bc1bb0c91bc0000851b71b91ba0390ca1b70001be0f80fd08500f0850001be1cb1ca03402d0f21ad21c02f0390390001be02a06a0760f30850b91ad06a0001be0bb0220ef02a1ad08502a0000d12071fa20e0ea1f10cb0d70471ee,
0x1fc1ca0fa0fe0e603604e06e06e0001fc1ca1ca0000fa0e604e0ee0fe21c08521b09c0960c21d21d32d91b10c109e1640991fc1a90ec2112120e82051e92e41fc00021b0850e60fa0fe0ee09c09604e0c21d21d32d91b10c120709e1f51a90df09e00021c08506508500021c0360ff21c00021c1be0fe0fe00021c1be0fa0fa0000ee08521b21b0000ee08521c21c0000360ee0ee0000851be0e609c04e03402d0360f60130c21d21d31b22d90360000851be0e609c04e02d0f20f60090341ca1c61ac0130130001be04e09c0960850c91d60ca2e7]

theorem Θ4 : ∀ v, v < 24 → (Tm 0x10cb).testBit v = true → v < 4 ∨ (7 ≤ v ∧ (0x10cb : Nat).testBit (v - 7) = true) := by decide
theorem Θ5 : ∀ v, v < 24 → (Rm 0x10cb).testBit v = true → 4 ≤ v ∧ ¬ (7 ≤ v ∧ (0x10cb : Nat).testBit (v - 7) = true) := by decide
def ψ8 : Γ 0x10cb β9 α7 α8 γ0 = true := by decide +kernel
def ψ9 : η 12 12 4095 255 891 63 (ξ κ9 β9 α7 α8 γ0) (τ β9 α7 α8 γ0) κ1 = true := by
  decide +kernel

-- params: depth 12 tokBits 12 tokMask 4095 perChunkM1 255 steps 374 chainFuel 38 nfixed 1179
def ν0 : Nat := 0x80008b000000000000000000000000000000000000000000000000000000000100011e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038ffdbffffffffffffff6f6bcfff59ffffff
def γ1 : List Nat := []
def α9 : List Nat := [0x930,0x2130,0x40130,0x100130,0x400130,0x100430,0x410030,0x240030,0x100150,0x400150,0x200450,0x400450,0x400910,0x42110,0x102110,0x102410,0x210410,0x410410,0x120410,0x420410,0x210810,0x410810,0x810810,0x420810,0x820810,0x240810,0x840810,0x812010,0x842010,0x902010,0x920010,0x960,0x2160,0x100160,0x400160,0x200460,0x240060,0x40920,0x400920,0x42120,0x102120,0x12420,0x210420,0x410420,0x120420,0x420420,0x210820,0x410820,0x810820,0x420820,0x820820,0x240820,0x840820,0x812020,0x842020,0x902020,0x920020,0x40940,0x400940,0x42140,0x102140,0x12440,0x210440,0x410440,0x120440,0x420440,0x210840,0x810840,0x420840,0x820840,0x240840,0x840840,0x812040,0x842040,0x902040,0x920040]
def β0 : List Nat := [0x71,0x800070,0x8b0,0x8000b0,0x800130,0xc30,0x800430,0x2830,0x100830,0x402030,0x50030,0xa00030,0xc00030,0x800150,0xc50,0x2850,0x100850,0x402050,0x30050,0x140050,0xc00050,0x390,0x10190,0x800190,0xa90,0x8890,0x100890,0x808090,0x500090,0xc00090,0x1510,0x800510,0x11110,0x30110,0xa00110,0x2a10,0x402210,0x440210,0x80c10,0x804410,0x880410,0x3810,0x101810,0xa810,0x180810,0x111010,0x406010,0x2a010,0x222010,0x602010,0xc04010,0x70010,0x150010,0x540010,0xe00010,0x800160,0xc60,0x40460,0x800460,0x2860,0x100860,0x22060,0x402060,0x30060,0x440060,0xa00060,0xc00060,0x8001a0,0xaa0,0x88a0,0x1008a0,0x8080a0,0x5000a0,0xc000a0,0x20320,0x1520,0x800520,0x11120,0x30120,0x220120,0xa00120,0xe20,0x2a20,0x22220,0x402220,0x440220,0x80c20,0x44420,0x804420,0xc0420,0x3820,0x101820,0xa820,0x180820,0x406020,0x2a020,0x222020,0x602020,0x54020,0x444020,0xc04020,0x70020,0x150020,0xe0020,0x1c0020,0x540020,0xa80020,0x700020,0xe00020,0x8001c0,0xc000c0,0x20340,0x800540,0x30140,0xa00140,0xe40,0x2a40,0x22240,0x402240,0x60240,0x440240,0x804440,0x880440,0x3840,0x101840,0xa840,0x180840,0x203040,0x301040,0x406040,0x222040,0x602040,0x80c040,0xc04040,0x888040,0x70040,0x150040,0xe0040,0x1c0040,0x540040,0xe00040]
def γ2 : List Nat := [0x24b0,0x2004b0,0x810b0,0x820b0,0x840b0,0x2040b0,0x9230,0x108230,0x481030,0x810d0,0x2040d0,0x9250,0x84250,0x104250,0x204250,0x208250,0x409050,0x810e0,0x840e0,0x2040e0,0x84160,0x9260,0x90260]
def κ2 : List Nat := [
0x710750ba0ba0000250630680b90b900002505505a0b80b800002b0620690b70b700002b04704e0b60b60000240620680b50b500002405405a0b40b40000130240270b30b300001104504a0b20b20000110300340b10b10000080600630b00b00000080300330af0af00005c0ae0ae0000540ad0ad0000600ac0ac0000450ab0ab0000110aa0aa0000080a90a900004e0760790a80a800004a0720790a70a70000340720770a60a60000270720750a50a50000330710770a40a400003305505c0a30a300002c0710760a20a200002c0630690a10a10000250710750a00a000002506306809f09f00002505505a09e09e00002b06206909d09d00002b04704e09c09c00002406206809b09b00002405405a09a09a00001304704a09909900001104504a09809800001103003409709700000806006309609600006209509500005409409400006009309300004509209200005c09109100006809009000004708f08f00006008e08e00004508d08d00003008c08c00001108b08b00000808a08a,
0x210220ec0ec0000010020030eb0eb00007b0ea0ea00004f0e90e900002f0e80e80000650e70e70000480e60e60000140e50e500000a0e40e400006f0e30e300007b0e20e200007a0e10e10000360e00e00000650df0df0000480de0de0000140dd0dd0000700dc0dc00000a0db0db00006f0da0da00006e0d90d90000070d80d800007c07d07e0d607e00004e0760790d507900004a0720790d40720000340720770d30340000270720750d20d20000330710770d103300003305505c0d005c00002c0710760cf0cf00002c0630690ce0630000250710750cd0cd00002505505a0cc0cc00002b0620690cb0cb00002b04704e0ca0ca0000240620680c906800002405405a0c80c80000130240270c70c700001104504a0c60c60000110300340c50c50000080600630c40600000080300330c30c300004e0760790c20c200004a0720790c10c10000340720770c00c00000270720750bf0bf0000330710770be0be00003305505c0bd0bd00002c0710760bc0bc00002c0630690bb0bb000025,
0x11b11b00000200700911a11a00000106e06f11911900007b11811800007a11711700006a11611600002f11511500006511411400002d11311300004811211200001411111100007011011000003210f10f00000a10e10e00006f10d10d00006d07a07b10c10c00004f06a06c10b10b00003604d04f10a10a00002f03603710910900006607307b10810800005706506d10710700002d05705b10610600001f02d02e10510500001a06506610410400002604904d10310300003c04805010210200001401d01f10110100000f04804910010000000f0140150ff0ff00003b0700780fe0fe0000190700730fd0fd00000a03b03c0fc0fc00003106106a0fb0fb0000120610650fa0fa0000090120140f90f900005206f07a0f80f800002202902f0f70f700000c0220260f60f600000506f0700f50f500000500c00e0f40f400005f06e07b0f30f300004405f06c0f20f200001b06e0740f10f10000070440480f00f000000701b01d0ef0ef0000020070090ee0ee00000106e06f0ed0ed000001,
0x302902a14514500005f06e07b14414400000106e06f14300100006d07a07b14214200005e06c06d14114100005d07807a14014000004f06a06c13f13f00004304f05013e13e00003704204313d13d00003604d04f13c13c00002f03603713b13b00006607307b13a13a00003506606a13913900002803503613802800005706506d13713700002d05705b13613600001f02d02e13502e00001a06506613413400003c04805013313300001401d01f13213200000f04804913113100000f01401513013000003203b04312f03200001907007312e12e00001903203512d12d00000a03b03c12c12c00003106106a12b12b00001206106512a12a00001202a02d12912900000901201412812800000600900a12712700005206f07a12612600002905205b12512500002202902f12412400000c02202612300c00000506f07012212200000500c00e12100e00000302902a12012000005f06e07b11f11f00004405f06c11e04400001b06e07411d01b00000704404811c00700000701b01d,
0x4604b17017000001803a03f16f16f00000d01c01e16e16e00001605105816d16d00000b03803d16c16c00003d06406b16b16b00001c04604c16a16a00000d01c01e16916900001605105816816800001603803f16716700001003803e16601000000b03803d16516500000405105416405400000401001316301300006d07a07b16207a00004f06a06c16106c00004304f05016004300003704204315f04200003604d04f15e15e00002f03603715d15d00004007407815c07800006607307b15b07300002007307415a15a00005706506d15906500002d05705b15805b00001a06506615701a00004905605e15604900001505605715501500003c04805015403c00001401d01f15315300000f04804915200f00000f01401515115100003b07007815003b00001907007314f01900003106106a14e14e00002a03103714d14d00001206106514c14c00001202a02d14b14b00000901201414a14a00000600900a14900600005206f07a14814800002202902f14702200000506f070146005,
0xd70940e100009a03b0c804205c03c0ca0940e804200008e0900f50f709d03a0000420430ca0420000b50b713b1360b10ae00012612e0b50b70281360b11150000ea11807a1441790d908600d12e0b40b71150280ad0ae0b114e12908800d00007f0d90ed08e0d90001181790b00ea07a07314401604100d0c611511003a0c80ca0f815d09608e05c0d71110920b20de00d0000b00b711511500006c05c0c51121110b200d00011817914407a0730160410b01270871100c80ea0ca03a0fd09409a09d0e803a00007a0731440161181790ea03a0ed09608e0f00ee0d717003a0000b413b0b11290870880c81150ca06c05c0c51111150001220b40b712417900008610d04100001616d16807e03a00007a0731440ea0f310810c16d0ea00007a07314411811f13a14201611800002303a04117902300000d01c01e17801c00001703903f17717700001605105817601600001603803f17517500000b03803d17417400001e06406717306400001c053059172053000018053058171018000018,
0x1511530e508b12a13213011101c08b0000850860d708e0960af0b813f13b08d0b60f00e61020320c61670e50fd09709b10a05400005b0d70961170e10d911f08508606009307e0aa0980e60ab13f0de0bd0d900007e0850860600e50c50c60aa15e12a0dd0680870890aa0000890880890000f50f809a09d0f70d700005b1170e10b00d90850861290600ac10e0dc0d70950d90001170e10f310c07f0850860600540e20b00ac12910e0680cb00d05b15d0c505b0000850860ac0b00600b40b713b0b11291110870c50c608815e0681290000f307f08508606010c10816812e13a0b40540b00ac0280f50b108c11110b0c608d1120540000e11401421150ae0b003a0f310810c07f0850860600ac10e1170c80cb00d1670fe09a0940e809c10b1020a31170000dc0d709400d0001420b00ae0e10d90850860600ac10e1170c80cb15d0c51110b10b213c03a0dc0d709503a0001180ea00d1260e108e0f50f809a09d0f70e100011800d1260ae1150ea0d914007a0731440e10dc09d042175110,
0xdf13f0bd13103c0780000b208d0df0df0000601190e10a40a50b00ac1121100b208f0dd1120000a50a40f90ff10116e0530491480150c60530000e10a51071040a40f911910114a00614407307a11814e16d0b00c50f208611a11b0070d816a1440001450630cb00600600014a14d1450c514500006006314506300014c14a14b06314a0000e10a50a40ff1011191221260ad0b417912400c1180b606013f0bd03c0c614a1511530640fa0e516e1190000a00a20a41090a40000601531511050640e509606400009609f0a10f70960000930640f60f409b0640001011050a11050000a50a60a710a0a50000930950ec0f40eb09f16e0ef0ef0000960e50f00981740000e10191191221260b417912400c0b613f0bd13a0ad06017403c0c60e100012612200514810d0ad0ad00013a0f310810c0e216813a0000600d70960800930e50f009817400013308503c00f11217403c0000e111705b0d70960d908e11f13a08508606009305408b0c50c615e03c0e606808d01911213317501900014a,
0xd80ed0f008d0d800013d14a00614e0c50c500013713b0b413d11a02e12a0c30230c60ab11311610f0cb13d0001300c30c515315111101c0c300006c15e04306006802310e0230000af0b813b11a0000e10a50a41011190f90f211a0850861771421180060600640c50c615e0680a80b212a01b08917700013f0fc0bd0a80001190e10a40a51010f911a0850860f20ff0b001b0b10b213c13e1310b512e16b0de0db0a809b1060f70fc0c609206407e07307a17704217700013103c0600c306c0fc00008e16b0900fc0f709d16b0000a50a40f90ff1011280dd13213016901b00001b11f07f0b00f011a0070d816a11a0000e10a50a40f91191010e700108601b11f07f0b00f211a0070d816a0f20000780e10a40a50df0c60e70e50600e70000780e10a50df0e706c0c50df0000780e10a51071190a40600e50e60c50a815e0680e411209a11f1421090f70aa0df09113f0df0000e10a51071040a40f911914405315a07801816f14807a0fc10206009a09c1701530f70c515e06811211f142,
0x14a01c0c306007307a0cc15d0ca03b10f1750730000070051480c80220cb0ca03c06c05c06c0000bf0c00c113c0c10001771080b10b20bf13c1080000430b001b1080010860d81080000d80070d80000430b013201b1281770a80c20d81360850870c310806c15e0600ac12906810e1080000430b012801b0a80d80850871770c20c60ab1081130600ca0ea0880d708e0dd0db09709809b10a1080000430b013001b1280070fc0850c608701c0600ea0d708e0de0dd0980a800017704304413f1410850860bd0c00a813112a1340c608701c06007307a11401604300013215315111101c01c0001770c10c212a13413702e11a01b0d80850860870c50c31650dd0430970980930c60ab1081140600430001770c101b0d80850860ed0f50f80d709a0990ea10310206010804300f0e616c0430000c60ab11110800011a01b0d81650ed0f80d716810816500002e01b0d80850860870c313008d08c0f010210016512c0880c70930ab0ca11316500010b06c0e90930930000c60c715e0c700007f,
0x13913f0b213711a0bc11f06506015115312b08508608708913a09d0d71740ef15300015e08513706501a11401606500015e0b00af13f0b213711a0bc11f0850860600a91140600001770d203407215e15e0000ff1531510e516e0ff0000b00af13f0b213711a0bc11f13a0d70e00b603213912b16709b09d0831090f909709d0000dc0fd0fe16716700011f0960a413a0e00001770c20960a40f310c07f09e0a310910b09c0f50800c70af0ba08a0e01770000c20a40960ea0f307f08510c0a309e10910b09c0f50800860600fb0820061770c11321300840c301c0880c70c70001770c11081690c212512012402e0b81480f10c20000f107f0810f10001770c11081690c21241250b801b0b402e1200f50f80d70ea12c0e300514809414800000612c1300600c302301c0c612c00001b0800f10f00ee09816a0dd0f10001081770c10730be12801b13213000706c0fc0c614a01c0600ea0d70800f10f00ee0980ff0dd1691690001770c113f13c13e0b50b900e12712d13200708506c0fc0c6,
0x1220c112509907f1010f50131250000c10a40d80800da0c10000c10d81221220001250c10c10000d70a407f1301250bb0bc13713a1250000d81251240b812500014a15e03312813001c1300000800a40d70d70000800a40f50f500007f0990d808008000009907f07f00009909e0f00990001010a409909900009e0331011010000d80a40960f310c07f09e0a308010910b0f509c09e0000330a40a40001770cf03303300011a0fc07f0070b201b0d80f30960d800017711a0850860c30b10b20c10fc13313c0790b312e0330a40100960f310c16709e0a310910b09c0fc0000a50a41010a40001331010990f01020de0100100000980990f50990001770cd03315d03300015e14a1771281321300c301c0cd0cf15d0c300014a15e0f91010ff10100015e14a14a00015e0af0b013f12b0b213711a0bc11f0850860870e00601530a50f91010ff11a00015e0b00af]

theorem Θ6 : ∀ v, v < 24 → (Tm 0x11a5).testBit v = true → v < 4 ∨ (7 ≤ v ∧ (0x11a5 : Nat).testBit (v - 7) = true) := by decide
theorem Θ7 : ∀ v, v < 24 → (Rm 0x11a5).testBit v = true → 4 ≤ v ∧ ¬ (7 ≤ v ∧ (0x11a5 : Nat).testBit (v - 7) = true) := by decide
def Γ0 : Γ 0x11a5 γ1 α9 β0 γ2 = true := by decide +kernel
def Γ1 : η 12 12 4095 255 374 38 (ξ ν0 γ1 α9 β0 γ2) (τ γ1 α9 β0 γ2) κ2 = true := by
  decide +kernel

-- params: depth 12 tokBits 12 tokMask 4095 perChunkM1 255 steps 424 chainFuel 37 nfixed 1179
def ν1 : Nat := 0x800283000000000000000000000000000000000000000000000000000000000000004e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038fffff7fffffedefef7ef7fffffffbf7fff
def γ3 : List Nat := []
def β1 : List Nat := [0x200430,0x800830,0x408030,0x810030,0x840030,0x900030,0x950,0x100150,0x200450,0x800850,0x410050,0x810050,0x900050,0x400910,0x48110,0x108110,0x408110,0x12410,0x108410,0x208410,0x408410,0x210410,0x410410,0x410810,0x810810,0x840810,0x812010,0x842010,0x902010,0x248010,0x960,0x2160,0x400160,0x200460,0x400460,0x800860,0x108060,0x408060,0x40920,0x400920,0x42120,0x102120,0x48120,0x108120,0x408120,0x12420,0x102420,0x108420,0x208420,0x408420,0x210420,0x410420,0x810820,0x240820,0x840820,0x812020,0x842020,0x902020,0x248020,0x400940,0x42140,0x102140,0x108140,0x408140,0x108440,0x208440,0x408440,0x210440,0x410440,0x210840,0x410840,0x810840,0x240840,0x840840,0x812040,0x842040,0x902040,0x248040]
def β2 : List Nat := [0x71,0x1b0,0x530,0x10130,0x200130,0xc30,0x2830,0x100830,0xa030,0x402030,0x18030,0x808030,0x50030,0xc0030,0x550,0x10150,0x200150,0xc50,0x40450,0x2850,0xa050,0x402050,0x18050,0x808050,0x50050,0xc00050,0x390,0x10190,0x800190,0x8890,0x100890,0x18090,0x808090,0x500090,0xc00090,0x1510,0x800510,0x11110,0x30110,0xa00110,0x2a10,0x402210,0x440210,0x1c10,0x80c10,0x3810,0xa810,0x180810,0x203010,0xe010,0x406010,0x2a010,0x222010,0x602010,0x80c010,0x54010,0xc04010,0x38010,0x888010,0x70010,0x150010,0x1c0010,0x540010,0xe00010,0x560,0x10160,0x200160,0x800160,0xc60,0x40460,0x8860,0x100860,0xa060,0x402060,0x18060,0x808060,0x50060,0x140060,0x440060,0xc00060,0x3a0,0x101a0,0x8001a0,0x88a0,0x180a0,0x8080a0,0x1100a0,0xc000a0,0x720,0x20320,0x1520,0x800520,0x11120,0x30120,0xa00120,0x2a20,0x402220,0x440220,0x80c20,0x44420,0xc0420,0x880420,0x3820,0x101820,0xa820,0x88820,0x180820,0x203020,0x15020,0xe020,0x406020,0x222020,0x602020,0x1c020,0x80c020,0x54020,0x444020,0xc04020,0x38020,0x888020,0x150020,0x2a0020,0x540020,0x700020,0xe00020,0x1008c0,0x180c0,0x8080c0,0xc000c0,0x740,0x1540,0x800540,0x11140,0x201140,0x220140,0xa00140,0xe40,0x40640,0x1c40,0x44440,0x804440,0xc0440,0x880440,0xa840,0x88840,0x111040,0x2a040,0x602040,0x1c040,0x80c040,0x444040,0xc04040,0x38040,0x888040,0x150040,0x540040,0xa80040,0x700040,0xe00040]
def γ4 : List Nat := [0x204b0,0x210b0,0x810b0,0x840b0,0x2040b0,0x9230,0x801230,0x204230,0x810230,0x24830,0x821030,0x481030,0x210d0,0x240d0,0x840d0,0x2040d0,0x81250,0x801250,0x90250,0x24850,0x821050,0x210e0,0x240e0,0x840e0,0x2040e0,0x9260,0x81260,0x801260,0x820860,0x821060]
def κ3 : List Nat := [
0x640690bc0bc00001e05605b0bb0bb00001e04b04f0ba0ba00001204b04e0b90b90000120260290b80b800001c0620690b70b700001c04a04f0b60b600001c03603c0b50b500001004a04e0b40b400001003603a0b30b30000080620650b20b20000080360390b10b10000690b00b000004f0af0af0000730ae0ae0000640ad0ad0000560ac0ac0000620ab0ab0000100aa0aa0000080a90a900003c05b05e0a80a800004e07507c0a70a700003a07507a0a60a60000290750780a50a500003907307a0a40a40000270730780a30a300002706506a0a20a200002606406a0a10a100002605605c0a00a000001e06406909f09f00001e05605b09e09e00001e04b04f09d09d00001202602909c09c00001c06206909b09b00001c04a04f09a09a00001c03603c09909900000806206509809800007c09709700007809609600006a09509500007309409400005609309300004a09209200000809109100007c09009000007a08f08f00007808e08e00006908d08d00007308c08c00005608b08b,
0x210ed0ed0000130ec0ec0000380eb0eb00000a0ea0ea0000540e90e90000240e80e80000050e70e70000480e60e600003d0e50e50000770e40e400002b0e30e30000670e20e20000210e10e100004c0e00e00000130df0df00000a0de0de0000540dd0dd0000240dc0dc0000050db0db0000010da0da00007f0800810d908100003c05b05e0d805e00004e07507c0d707500003a07507a0d603a0000290750780d502900003907307a0d403900003905705e0d30d30000270730780d20d200002706506a0d106500002705705c0d005c00002606406a0cf0cf00002605605c0ce05600001e0640690cd06900001e05605b0cc0cc00001e04b04f0cb04f00001c0620690ca01c00001c04a04f0c90c900001004a04e0c80c800001003603a0c70c70000080620650c60c600003c05b05e0c50c500004e07507c0c40c400003a07507a0c30c30000290750780c20c200003907307a0c10c100003905705e0c00c00000270730780bf0bf00002606406a0be0be00002605605c0bd0bd00001e,
0x2411a11a00000511911900006e07d07e11811800005106b06d11711700004805105211611600003d05005111511500003503d03e11411400004507707b11311300002b03403511211200006807607e11111100002a03b03d11011000002207607710f10f00005906706e10e10e00003205905d10d10d00002103203410c10c00001a06706810b10b00001a02102210a10a00001405805910910900004204c05210810800001301f02110710700000f01301410610600000a04104210510500000a00e00f10410400003706306b10310300001106306710210200000901101310110100005407007d10010000002402d0350ff0ff00000c0240280fe0fe0000050700720fd0fd00000500c00e0fc0fc00006106f07e0fb0fb00004906106d0fa0fa00001b06f0770f90f900001b02302b0f80f800000704904c0f70f700000701b01f0f60f600000106f0700f50f50000010230240f40f40000010020030f30f300007e0f20f200003d0f10f10000770f00f000002b0ef0ef0000670ee0ee,
0x14a14a00005906706e14914900003205905d14814800001a06706814701a00001a02102214614600001902802a14514500001405805914401400004204c05214305200001f04204514214200001301f02114114100000f04c04d14014000000f01301413f13f00004107207b13e13e00003804104813d13d00001703803b13c13c00000a04104213b13b00003706306b13a13a00001106306713913900000901101313813800005407007d13713700002402d03513613600000c02402813513500000507007213413400000500c00e13313300000302d02e13213200000300500613113100006106f07e13013000002304905012f12f00001b06f07712e12e00001b02302b12d12d00000701b01f12c12c00000106f07012b00100000102302412a12a00000100200312912900007e12812800006b12712700005112612600003d12512500007712412400002b12312300006712212200002112112100004c12012000001f11f11f00003811e11e00000a11d11d00007011c11c00005411b11b,
0x5106b06d17406b00003d05005117317300004507707b17204500002b03403517103500006807607e17007600003b06806b16f16f00002207607716e16e00002202a02b16d16d00005906706e16c06700002103203416b03200002804d05016a04d00001f04204516904200001301f02116816800004107207b16704100003804104816604800001707207616501700001703803b16416400000a00e00f16300f00000603703816216200000600900a16100900005407007d16016000002d05405d15f02d00000c05405815e15e00000c02402815d02400000507007215c00500000500c00e15b15b00000300500615a15a00006106f07e15915900001b06f07715801b00001b02302b15715700000704904c15604900006e07d07e15515500006006d06e15415400005106b06d15315300004705d05f15204700003d05005115115100004507707b15015000002b03403514f14f00006807607e14e14e00003b06806b14d14d00002a03b03d14c14c00002207607714b14b00002202a02b,
0xad0001951340bb12411c01c11c0000b20b712e0860870c601c0ab11f0310001371550b20b712e0860870c601c0ab11f1950000f50f909b07900007d0761590f20fb1111181870f200007d07615912813014e15501512800003107407919507400003007307919407300000d07107419300d00000d04004319219200000d01d02019101d00001505305a19001500001503f04418f18f00001502c03318e02c00000b02c03118d18d00003107407918c18c00001803003318b18b00002504004618a02500000d07107418918900000d04004318818800001505305a18718700001503f04418618600001502c03318518500000b02c03118418400004306606c18306600003107407918218200001803003318118100002507107818007800001605505a17f05500000d07107417e17e00000d01d02017d17d00001505305a17c17c00001503f04417b17b00000b03f04317a17a00000b02c03117917900000402c02f17817800006e07d07e17707d00006006d06e17606d00005f07b07d17507b,
0x7607d13e04512614a12f12204714514c0c50c314818d02404d0c801a0b51030f207908d08310f0f010018710300012a12f0b612f00005c15912208711a12200012615907607d13e04512405c14a0d306b1250c80c30c50b51681220bc0921030f207908d08310f0f01001871220000c10bc13b0c31380c501408f1160a70ed08d09a09d1030fc17d1030001680ed10710a10c18b0ed0001171151160a10a20661041160000810dd0830920910f70920000db0dc0dd0a00dd0000d30c71680d300014612c12d04712314a00013e07d05605c0051680c70c806b05c0000bf0c214112d00012c12d0bf12c00014a1460c214600018f01502c04704700013e07d0320350560050c70c806b12400012615907612813e04514e12e14b15012418f1260000b70bc13414e00007d0cc05e00506b0c913e0001950ad13014e08601713e07b11c0870c601c1681240c70c80b50b612612600013e1500bb13e00001716e06901700008601518f07b07b0001950310011340860bb14b15011c0ad01704118f,
0x1240650cf0ab12612d13512c1460170c113a1510c413d1180a50e20f60550dc0950a10a20ea1180000a508c10110617e05500014910210b10e0e20550e20001490420fb11111808317c0fd0e20dc09c1180000f60fd1000a108b0dc04200008613d11e18f13d0001240171260b614612c0860870c601c0421680c70c81730cf00904d18f0ab0aa14213908808a0ab0000090b612c0860871680c711f0c10b213a11e08804d00012615907607d13e04512405c14a04d0b61240000b70b50b61530b600012604d0c20bf15907607d13e04512405c14a0d30f208d0f60fd10009e10f0f018704d0000a517d0a418510b10e0a31150d309a0f80820830d30000f40d31870d30000f60a20ff1100d30f41851850000e80f10d30d300013f1380df10710110617d17d0000a50a60a71150a500009809b0f60820830f600012615907607d13e04512405c14a12f12204714c1450c30c50b501a1480bc18d02404d0c81030dd08308d0920f70fa09804d0000a709a0ed0920000f207908d00005c124159,
0x1240050c600f0090e118804512614c0c10c313b13813f01a1920bc11d19200014d13c14c0be14c0000050e11240c61680c718804501712605213d0850bb0bc0c21490520001240050c60e118804501b0171260c10c30c514913b0bc18f11d05200005213b0ba13b0000050e11240c61680c718804501715113d0ba08500012401c0690050e100012612d14f12c08614612401718803512302c18800012612c1860a50450ab12d13514f0861461240170cf0650051680c711f0c11181510c408518f0e108c10618809018211610d0a81880001061011240650cf00f0090810dc18810e10509e1880000c108c0a30a40e508c00010a10710c0e11810e10000450860ab1240170550f910f1130f01861860000e609b0830fb0550000fd10009e0e600012612d0c11510ab13512c0a50e608c0900551010f70830850850000a512612d1510c40e10e60a30a40e50e60001240650cf0091010dc10e0a809e0e50e60ea0250e60001240650cf0ab0f609f0dc0ea0950dc00008614211f18f11f000,
0xb41400e009709d0ee0be1400000a90b20b11270a90001051410b30b41531510be0660de0be0000450a30a40940f10f100014e1500010f71080e017a0e000004514e03503906b0750670561371340ac0bd12313700014e0b61551340bb14e0000450390cf03515716d1730751680c60f90a50ed09a1840a30da0870241950c813414b0bb03500007412d17d02400004502413613511a0740740000bf0c217d17d0000f90820fb0f90000790fb0fb00004503917307516d1570350870550f90ed0830fd18409c0f90000da0010da00000112e0b600100008212c0b612f0da08e0da00009b09a09911709a0000240f40fe0e80ff18418400004503903a16803900016d15703512d12314f02c02c00016d1570351951340bb0bd12314f02c0c80001261240170ab0e101b18807818604514c1920c10c30cf0350c80d31600450000e107818618804501b0ab1240171260520cf0350c816004711a0bf0c20d30450000e11240c61680c70c81730c80000ab12608212a1290840f30f50f40da078078,
0x15a15e0c50bb13a13301d13a00004506701c07502d11b0b00af1531540c50af0000690b611b1190bb11b00002d15e0671120a50741950010860871340bd0ff1060a30fe09a0830f802d00008608702d15e14f13518d11a1120a50ff10710c0a30f80e31790ff00006902d15e09a0ff0e90e709e0ff00004509618c0ff0ff0000690451120a515a12d12c0c308608714107408c0651011060ec1890740000fb0820860870830550fd1000a01120fe0e612d14f1350e31791120001500e60e600004506706d0750670000a90690690000690cc04f06d06900004503903506b07506716805616f0a50f90930b60a914202c0e60a900011309a0e60e600014b0fb08210f1130e417b11300004516f0a50fb08203503906b0750670560830550fd10009c0930ef09300004503503906b07506705615703216816f0ed09a0e60f114002c0b617d0c30d30ae0c112516f0000c30c41510c300014612c02c02c00004503903506b07516806705616f0320ed09a0e60f110615700114e1501370870a9141,
0x1620e70f10e70000d203a1571570001680450d20d200007503a03203200007503a16816800003907507500003906916216200003906916416400003906904804800003a03903900003a00d03a00004506905e16201c15b0f414e0b60bc13313111900d00d0000bb0bc0ba1540bc00003a05e01c0c906b01c00004506903a05e0751621640481120a50e70a30a414111511400114b15008608718f13408917913206b0970ee0eb0810f61780f40f400004506911203a05e1620e714100108608713414b16404815018f0a30a41141150a50151950970eb08109d0bd08b0f814f1351091791790000450690a515b10710110609a1890e709e09f10e0e700006911215b03a05e1621641730650490ec0a30a411011414119500114b0150871190bd08914f1200c01810e50150001381200b912000012d08c0c31411410000690450a50751621011060ec1890ec00004502907517307500004506701c0af0c402d02903a17303a00006701c14e11b0b013a1491540c40c400006906701c11b0b00b6,
0x14b02c0470b302c00012314b06904803900116413d14b00012302c13402c0000471230b81230000470750b603a1210470000470d20b603a12312300014b06715703200104816404704700002c0b614b14b00002c0010010000b60d203a02c02c0001641570670d203a0b60450fb0820830550fd10010f0a01870ef0b60000d216403a0750450321680390690b60bc13113314e0a50f10ed10110617d09a17e1360c30dd0df0730c511e0450000c60670670000e71680c60c60000d203a0f90e70e70000d2168039]

theorem Θ8 : ∀ v, v < 24 → (Tm 0x14a5).testBit v = true → v < 4 ∨ (7 ≤ v ∧ (0x14a5 : Nat).testBit (v - 7) = true) := by decide
theorem Θ9 : ∀ v, v < 24 → (Rm 0x14a5).testBit v = true → 4 ≤ v ∧ ¬ (7 ≤ v ∧ (0x14a5 : Nat).testBit (v - 7) = true) := by decide
def Γ2 : Γ 0x14a5 γ3 β1 β2 γ4 = true := by decide +kernel
def Γ3 : η 12 12 4095 255 424 37 (ξ ν1 γ3 β1 β2 γ4) (τ γ3 β1 β2 γ4) κ3 = true := by
  decide +kernel


/-- The labelled Paley-17 gluing with three neighbours of the pivot inside `L` (part g4). -/
theorem Ξ0 : ∀ G : SimpleGraph (Fin 24), G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
    (∀ v : Fin 24, G.Adj 0 v ↔ 1 ≤ v.val ∧ v.val ≤ 6) →
    (∀ i j : Fin 17, i < j →
      (G.Adj (Fin.natAdd 7 i) (Fin.natAdd 7 j) ↔
        (0xd18bd18ba3168c74634668da3d1d1a6b77 : Nat).testBit (j.val*(j.val-1)/2+i.val) = true)) →
    ∀ M : Finset (Fin 24), (∀ v ∈ M, 7 ≤ v.val) → M.card = 6 →
    (∀ S : Finset (Fin 24), (∀ v ∈ S, v.val < 4 ∨ v ∈ M) → ¬ G.IsNClique 3 S) →
    (∀ S : Finset (Fin 24), (∀ v ∈ S, 4 ≤ v.val ∧ v ∉ M) → ¬ Gᶜ.IsNClique 4 S) →
    ¬ (∀ x ∈ M, ∃ y ∈ M, ∃ z ∈ M, y ≠ z ∧ G.Adj x y ∧ G.Adj x z) → ¬ (∃ a ∈ M, ∃ b ∈ M, ∃ c ∈ M, ∃ d ∈ M, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    False := by
  intro G hK hI h0 hblk M hM hc tri ind hsplit hsplit2
  have H : Hyp G M := ⟨hK, hI, h0, Ω3 G hblk, hM, hc, tri, ind⟩
  obtain ⟨j, hj, G1, M1, H1, hrep1⟩ := ψ4 H hsplit hsplit2
  obtain ⟨G2, M2, H2, hm2, s1, s2, s3, s4⟩ := ψ6 H1
  have hrep : ∀ v : Fin 24, v ∈ M2 ↔ 7 ≤ v.val ∧ (τ0.getD j 0).testBit (v.val - 7) = true :=
    fun v => (hm2 v).trans (hrep1 v)
  interval_cases j
  · exact α6 0x4cb Ψ1 Ψ2 H2 hrep ⟨s1, s2, s3, s4⟩ _ _ _ _ Δ0 Δ1
  · exact α6 0x4d3 Ψ3 Ψ4 H2 hrep ⟨s1, s2, s3, s4⟩ _ _ _ _ Δ2 Δ3
  · exact α6 0x8d3 Ψ5 Ψ6 H2 hrep ⟨s1, s2, s3, s4⟩ _ _ _ _ Δ4 Δ5
  · exact α6 0x963 Ψ7 Ψ8 H2 hrep ⟨s1, s2, s3, s4⟩ _ _ _ _ Δ6 Δ7
  · exact α6 0x969 Ψ9 Ω0 H2 hrep ⟨s1, s2, s3, s4⟩ _ _ _ _ Δ8 Δ9
  · exact α6 0x9a3 Ω1 Ω2 H2 hrep ⟨s1, s2, s3, s4⟩ _ _ _ _ Θ0 Θ1
  · exact α6 0x10cb Θ4 Θ5 H2 hrep ⟨s1, s2, s3, s4⟩ _ _ _ _ ψ8 ψ9
  · exact α6 0x11a5 Θ6 Θ7 H2 hrep ⟨s1, s2, s3, s4⟩ _ _ _ _ Γ0 Γ1
  · exact α6 0x14a5 Θ8 Θ9 H2 hrep ⟨s1, s2, s3, s4⟩ _ _ _ _ Γ2 Γ3

end P17Glue

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H4 := P17Glue.Ξ0
