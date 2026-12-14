import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H3_R1_H2_R1
import Mathlib

-- Resolution checker: Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H3.R1.H4.R1.H2.R1.H1.R1.H1.lean (via LTS Wiki)
-- Clause families, unit clauses and the checker wrapper: adapted by r45-a1 (Pampasgras fleet); the gluing part by r45-a4.
-- Adapted to the degree-12 slice (T side {0,1,2,3} + M, |M| = 8, R side {4,5,6}) by r45-c2 (Pampasgras fleet).
namespace OMA.R45
def β9 (v : Nat) : Nat := Nat.shiftLeft 1 v
def υ8 (a : Nat → Bool) (p n : Nat) : Prop :=
  ∃ v, (p.testBit v = true ∧ a v = true) ∨ (n.testBit v = true ∧ a v = false)
def γ (a : Nat → Bool) (c : Nat × Nat) : Prop :=
  (c.1 &&& c.2 = 0) ∧ υ8 a c.1 c.2
private lemma γ5 (v w : Nat) : (β9 v).testBit w = decide (v = w) := by
  change (1 <<< v).testBit w = decide (v = w)
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
private lemma ν9 (x y w : Nat) :
    (Nat.lor x y).testBit w = (x.testBit w || y.testBit w) :=
  Nat.testBit_or x y w
private lemma γ0 (x y : Nat) : x &&& y = y &&& x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_and, Bool.and_comm]
private lemma γ7 (x y : Nat) : x ||| y = y ||| x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_or, Bool.or_comm]
private lemma α0 {x y : Nat} (h : x &&& y = 0) {v : Nat}
    (hx : x.testBit v = true) : y.testBit v = false := by
  have h0 : (x &&& y).testBit v = false := by rw [h]; simp
  rw [Nat.testBit_and, hx, Bool.true_and] at h0
  exact h0
private lemma Ω :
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
def ε2 : Nat × Nat → Nat × Nat → Option (Nat × Nat)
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
private lemma δ7 {a : Nat → Bool} {c1 c2 : Nat × Nat}
    (h1 : γ a c1) (h2 : γ a c2)
    (hd2 : c1.2 &&& c2.1 = 0) (hd1ne : c1.1 &&& c2.2 ≠ 0)
    (hpow : (c1.1 &&& c2.2) &&& ((c1.1 &&& c2.2) - 1) = 0) :
    γ a ((c1.1 ||| c2.1) ^^^ (c1.1 &&& c2.2), (c1.2 ||| c2.2) ^^^ (c1.1 &&& c2.2)) := by
  set d1 := c1.1 &&& c2.2 with hd1def
  obtain ⟨v, hv⟩ := Ω d1 hd1ne hpow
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
  have hn1v : c1.2.testBit v = false := α0 h1.1 hp1v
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
theorem θ9 {a : Nat → Bool} {c1 c2 c3 : Nat × Nat}
    (h1 : γ a c1) (h2 : γ a c2) (hres : ε2 c1 c2 = some c3) :
    γ a c3 := by
  rcases c1 with ⟨p1, n1⟩
  rcases c2 with ⟨p2, n2⟩
  unfold ε2 at hres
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
        exact δ7 h1 h2 (Nat.eq_of_beq_eq_true he1)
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
        have hcomm : p2 &&& n1 = n1 &&& p2 := γ0 _ _
        have hsym := δ7 h2 h1
          (by rw [γ0]; exact Nat.eq_of_beq_eq_true he2)
          (by rw [hcomm]; exact Nat.ne_of_beq_eq_false he1)
          (by rw [hcomm]; exact Nat.eq_of_beq_eq_true he3)
        rw [γ7 p2 p1, γ7 n2 n1, hcomm] at hsym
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
def ν {α : Type} : Nat → List α → List α → List α
  | _, [], acc => acc.reverse
  | m, c :: cs, acc =>
    match Nat.beq (Nat.land m 1) 0 with
    | true => ν (Nat.shiftRight m 1) cs acc
    | false => ν (Nat.shiftRight m 1) cs (c :: acc)
def δ0 {α : Type} (m : Nat) (cs : List α) : List α :=
  ν m cs []
private lemma Θ {α : Type} :
    ∀ (cs acc : List α) (m : Nat) (x : α),
      x ∈ ν m cs acc → x ∈ cs ∨ x ∈ acc
  | [], acc, _, x, hx => by
    simp [ν] at hx
    exact Or.inr hx
  | c :: cs, acc, m, x, hx => by
    unfold ν at hx
    cases h : Nat.beq (Nat.land m 1) 0
    · rw [h] at hx
      rcases Θ cs (c :: acc) _ x hx with h1 | h2
      · exact Or.inl (List.mem_cons_of_mem c h1)
      · rcases List.mem_cons.mp h2 with rfl | h3
        · exact Or.inl List.mem_cons_self
        · exact Or.inr h3
    · rw [h] at hx
      rcases Θ cs acc _ x hx with h1 | h2
      · exact Or.inl (List.mem_cons_of_mem c h1)
      · exact Or.inr h2
private lemma η9 {α : Type} {m : Nat} {cs : List α} {x : α}
    (hx : x ∈ δ0 m cs) : x ∈ cs := by
  rcases Θ cs [] m x hx with h | h
  · exact h
  · cases h
def γ6 {α : Type} : BTree α → Nat → List α → BTree α
  | t, _, [] => t
  | t, idx, c :: cs => γ6 (t.set idx c) (idx + 1) cs
private lemma γ1 {α : Type} {P : α → Prop} :
    ∀ (cs : List α) (t : BTree α) (idx : Nat),
      t.All P → (∀ c ∈ cs, P c) → (γ6 t idx cs).All P
  | [], _t, _, ht, _ => ht
  | c :: cs, t, idx, ht, hcs =>
    γ1 cs (t.set idx c) (idx + 1)
      (t.set_all ht idx c (hcs c List.mem_cons_self))
      (fun x hx => hcs x (List.mem_cons_of_mem c hx))
def β3 (depth : Nat) (cs : List (Nat × Nat)) : Option (BTree (Nat × Nat)) :=
  match cs with
  | [] => none
  | c0 :: _ => some (γ6 (BTree.mkD c0 depth) 0 cs)
private lemma κ2 {P : (Nat × Nat) → Prop} {depth : Nat} {cs : List (Nat × Nat)}
    {t : BTree (Nat × Nat)} (hcs : ∀ c ∈ cs, P c) (hload : β3 depth cs = some t) :
    t.All P := by
  cases cs with
  | nil => simp [β3] at hload
  | cons c0 rest =>
    simp only [β3, Option.some.injEq] at hload
    subst hload
    exact γ1 (c0 :: rest) (BTree.mkD c0 depth) 0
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
def α1 (bits mask perChunkM1 : Nat) (t : BTree (Nat × Nat)) (st : BitStream)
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
        match ε2 acc (t.get sl) with
        | none => none
        | some acc' => α1 bits mask perChunkM1 t st1 acc' f
private lemma γ8 {a : Nat → Bool} {bits mask perChunkM1 : Nat}
    {t : BTree (Nat × Nat)} (ht : t.All (γ a)) :
    ∀ fuel st acc res st', γ a acc →
      α1 bits mask perChunkM1 t st acc fuel = some (res, st') → γ a res
  | 0, _, _, _, _, _, h => by simp [α1] at h
  | f + 1, st, acc, res, st', hacc, h => by
    unfold α1 at h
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
        cases hres : ε2 acc (t.get sl) with
        | none => rw [hres] at h; cases h
        | some acc' =>
          rw [hres] at h
          have hacc' : γ a acc' := θ9 hacc (t.get_all ht sl) hres
          exact γ8 ht f st1 acc' res st' hacc' h
def β4 (bits mask perChunkM1 : Nat) (t : BTree (Nat × Nat)) (st : BitStream)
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
            match α1 bits mask perChunkM1 t st2 (t.get h0) chainFuel with
            | none => false
            | some ((p, n), st3) =>
              match Nat.beq p 0, Nat.beq n 0 with
              | true, true => true
              | _, _ => β4 bits mask perChunkM1 (t.set dst (p, n)) st3 s chainFuel
theorem ψ {a : Nat → Bool} {bits mask perChunkM1 : Nat} :
    ∀ steps t st cf, t.All (γ a) →
      β4 bits mask perChunkM1 t st steps cf = true → False
  | 0, _, _, _, _, h => by simp [β4] at h
  | s + 1, t, st, cf, ht, h => by
    unfold β4 at h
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
            cases h3 : α1 bits mask perChunkM1 t st2 (t.get h0) cf with
            | none => rw [h3] at h; cases h
            | some p3 =>
              rcases p3 with ⟨⟨p, n⟩, st3⟩
              rw [h3] at h
              dsimp only at h
              have hcl : γ a (p, n) := γ8 ht cf st2 (t.get h0) (p, n) st3 (t.get_all ht h0) h3
              cases hb1 : Nat.beq p 0 <;> cases hb2 : Nat.beq n 0
              · rw [hb1, hb2] at h; exact ψ s _ st3 cf (t.set_all ht dst (p, n) hcl) h
              · rw [hb1, hb2] at h; exact ψ s _ st3 cf (t.set_all ht dst (p, n) hcl) h
              · rw [hb1, hb2] at h; exact ψ s _ st3 cf (t.set_all ht dst (p, n) hcl) h
              · have hc1 : p = 0 := Nat.eq_of_beq_eq_true hb1
                have hc2 : n = 0 := Nat.eq_of_beq_eq_true hb2
                obtain ⟨v, hv⟩ := hcl.2
                rw [hc1, hc2] at hv
                simp at hv

def α2 (depth tokBits tokMask perChunkM1 steps chainFuel fMask : Nat)
    (F : List (Nat × Nat)) (chunks : List Nat) : Bool :=
  match β3 depth (δ0 fMask F) with
  | none => false
  | some t => β4 tokBits tokMask perChunkM1 t (.mk 0 0 chunks) steps chainFuel

end OMA.R45

namespace OMA.R45

theorem θ0 {depth tokBits tokMask perChunkM1 steps chainFuel fMask : Nat}
    {F : List (Nat × Nat)} {chunks : List Nat}
    (h : α2 depth tokBits tokMask perChunkM1 steps chainFuel fMask F chunks = true)
    (a : Nat → Bool) (hF : ∀ cl ∈ F, γ a cl) : False := by
  unfold α2 at h
  cases hload : β3 depth (δ0 fMask F) with
  | none => rw [hload] at h; cases h
  | some t =>
    rw [hload] at h
    exact ψ steps t _ chainFuel
      (κ2 (fun cl hcl => hF cl (η9 hcl)) hload) h

private lemma δ8 {n : Nat} {L : List Nat}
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
def η2 (j : Nat) : Nat := j*(j-1)/2
theorem ε4 (j : Nat) : η2 (j+1) = η2 j + j := by
  cases j with
  | zero => decide
  | succ j =>
    change (j+1+1)*(j+1)/2 = (j+1)*j/2+(j+1)
    have h : (j+1+1)*(j+1) = (j+1)*j+2*(j+1) := by ring
    rw [h]
    omega
theorem ξ0 : Monotone η2 := by
  apply monotone_nat_of_le_succ
  intro j
  rw [ε4]
  omega
end P17Glue

namespace P17Glue

open Finset SimpleGraph OMA.R45

/-- Variable of the edge `{i, j}` with `i < j` (graph6 column order). -/
def ε (i j : Nat) : Nat := j * (j - 1) / 2 + i

def Ξ (x : Nat) : List Nat → Nat
  | [] => 0
  | y :: ys => Nat.lor (β9 (ε x y)) (Ξ x ys)

/-- Bits of all pairs of an increasing list. -/
def υ : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.lor (Ξ x xs) (υ xs)

theorem δ6 (x : Nat) (ys : List Nat) (w : Nat) :
    (Ξ x ys).testBit w = true ↔ ∃ y ∈ ys, ε x y = w := by
  induction ys with
  | nil => simp [Ξ]
  | cons y ys ih => simp [Ξ, Nat.testBit_or, γ5, ih]


theorem γ2 : ∀ (L : List Nat), L.Pairwise (· < ·) →
    ∀ x ∈ L, ∀ y ∈ L, x < y → (υ L).testBit (ε x y) = true
  | [], _, x, hx, _, _, _ => absurd hx List.not_mem_nil
  | z :: zs, hpw, x, hx, y, hy, hxy => by
    rw [List.pairwise_cons] at hpw
    unfold υ
    rw [ν9]
    rcases List.mem_cons.mp hx with rfl | hx'
    · rcases List.mem_cons.mp hy with rfl | hy'
      · omega
      · simp [(δ6 x zs _).mpr ⟨y, hy', rfl⟩]
    · have hzx := hpw.1 x hx'
      rcases List.mem_cons.mp hy with rfl | hy'
      · omega
      · simp [γ2 zs hpw.2 x hx' y hy' hxy]

theorem ε5 {i j j' : Nat} (hij : i < j) (hjj : j < j') (i' : Nat) : ε i j < ε i' j' := by
  unfold ε
  have h1 : j * (j - 1) / 2 + j ≤ j' * (j' - 1) / 2 := by
    have hm := P17Glue.ξ0 (show j + 1 ≤ j' by omega)
    have hs := P17Glue.ε4 j
    unfold P17Glue.η2 at hm hs
    simp only [Nat.add_sub_cancel] at hm hs
    omega
  omega

theorem υ2 {i j i' j' : Nat} (hij : i < j) (hij' : i' < j') (h : ε i j = ε i' j') : i = i' ∧ j = j' := by
  rcases lt_trichotomy j j' with hj | rfl | hj
  · exact absurd h (ne_of_lt (ε5 hij hj i'))
  · unfold ε at h; exact ⟨by omega, rfl⟩
  · exact absurd h.symm (ne_of_lt (ε5 hij' hj i))

/-- The edge assignment of a graph on `Fin 24`. -/
noncomputable def Δ (G : SimpleGraph (Fin 24)) (k : Nat) : Bool := by
  classical
  exact decide (∃ i j : Fin 24, i < j ∧ ε i.val j.val = k ∧ G.Adj i j)

theorem η3 (G : SimpleGraph (Fin 24)) {i j : Fin 24} (hij : i < j) :
    Δ G (ε i.val j.val) = true ↔ G.Adj i j := by
  unfold Δ
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨i', j', hlt, he, hadj⟩
    obtain ⟨e1, e2⟩ := υ2 (Fin.lt_def.mp hlt) (Fin.lt_def.mp hij) he
    have : i' = i := Fin.ext e1
    have : j' = j := Fin.ext e2
    subst_vars
    exact hadj
  · intro h; exact ⟨i, j, hij, rfl, h⟩

end P17Glue

namespace P17Glue

open Finset SimpleGraph OMA.R45

def δ9 : Nat := 0xd18bd18ba3168c74634668da3d1d1a6b77

def δ1 : List (Nat × Nat) :=
  (List.range 17).flatMap (fun j => (List.range j).map (fun i =>
    if δ9.testBit (ε i j) then (β9 (ε (7 + i) (7 + j)), 0) else (0, β9 (ε (7 + i) (7 + j)))))

/-- Units for the pivot `0`: adjacent to `1..6`, non-adjacent to the Paley block `7..23`. -/
def θ1 : List (Nat × Nat) :=
  (List.range 6).map (fun k => (β9 (ε 0 (1 + k)), 0)) ++
    (List.range 17).map (fun k => (0, β9 (ε 0 (7 + k))))

/-- `L = {0,1,2} ∪ M` and `R = {3..6} ∪ (block \ M)` as vertex masks (`m` = mask of `M` in the block). -/
def Tm (m : Nat) : Nat := 15 ||| (m <<< 7)
def Rm (m : Nat) : Nat := 112 ||| ((m ^^^ (2 ^ 17 - 1)) <<< 7)

/-- Lex clause for the pair `(u, w)`, depth `t`, agreement pattern `n` on the block columns `7..6+t`. -/
def ρ6 (u w n : Nat) : Nat → Nat
  | 0 => 0
  | s + 1 => if n.testBit s then ρ6 u w n s else ρ6 u w n s ||| β9 (ε u (7 + s)) ||| β9 (ε w (7 + s))
def ρ7 (u w n : Nat) : Nat → Nat
  | 0 => 0
  | s + 1 => if n.testBit s then ρ7 u w n s ||| β9 (ε u (7 + s)) ||| β9 (ε w (7 + s)) else ρ7 u w n s
def τ (u w t n : Nat) : Nat × Nat :=
  (ρ6 u w n t ||| β9 (ε u (7 + t)), ρ7 u w n t ||| β9 (ε w (7 + t)))

/-- Rows of `1, 2` and of `3, 4, 5, 6` in lexicographic order on the block columns `7..14`. -/
def ξ3 : List (Nat × Nat) :=
  [(1, 2), (2, 3), (4, 5), (5, 6)].flatMap (fun p =>
    (List.range 8).flatMap (fun t => (List.range (2 ^ t)).map (fun n => τ p.1 p.2 t n)))

theorem κ3 (G : SimpleGraph (Fin 24)) {i j : Fin 24} (hij : i < j) (h : G.Adj i j) :
    γ (Δ G) (β9 (ε i.val j.val), 0) :=
  ⟨by simp, ⟨ε i.val j.val, Or.inl ⟨by rw [γ5]; simp, (η3 G hij).mpr h⟩⟩⟩

theorem κ4 (G : SimpleGraph (Fin 24)) {i j : Fin 24} (hij : i < j) (h : ¬ G.Adj i j) :
    γ (Δ G) (0, β9 (ε i.val j.val)) := by
  refine ⟨by simp, ⟨ε i.val j.val, Or.inr ⟨by rw [γ5]; simp, ?_⟩⟩⟩
  cases hv : Δ G (ε i.val j.val)
  · rfl
  · exact absurd ((η3 G hij).mp hv) h

theorem β1 {G : SimpleGraph (Fin 24)} {S : Finset (Fin 24)}
    (h : ∀ x ∈ S, ∀ y ∈ S, x < y → G.Adj x y) : G.IsClique (S : Set (Fin 24)) := by
  intro x hx y hy hxy
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · exact h x hx y hy hlt
  · exact (h y hy x hx hgt).symm

theorem ε7 (G : SimpleGraph (Fin 24))
    (hblock : ∀ i j : Fin 24, 7 ≤ i.val → i < j →
      (G.Adj i j ↔ δ9.testBit ((j.val - 7) * (j.val - 7 - 1) / 2 + (i.val - 7)) = true)) :
    ∀ cl ∈ δ1, γ (Δ G) cl := by
  intro cl hcl
  unfold δ1 at hcl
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
  · exact κ3 G hab (hb.mpr ht)
  · exact κ4 G hab (fun h => ht (hb.mp h))

end P17Glue

namespace P17Glue

open Finset SimpleGraph OMA.R45

/-! Explicit input clauses (r45-a4): a clause of a family is given by the vertex mask of its vertex set. -/

/-- The vertices of a vertex mask, increasing. -/
def Ψ (V : Nat) : List Nat := (List.range 24).filter (fun x => V.testBit x)

theorem ξ4 (V : Nat) :
    (Ψ V).Pairwise (· < ·) ∧ ∀ x ∈ Ψ V, x < 24 ∧ V.testBit x = true := by
  refine ⟨List.Pairwise.filter _ List.pairwise_lt_range, ?_⟩
  intro x hx
  simp only [Ψ, List.mem_filter, List.mem_range] at hx
  exact hx

/-- The clause of the vertex set `V`: not all pairs of colour `c`. -/
def κ5 (c : Bool) (V : Nat) : Nat × Nat :=
  if c then (0, υ (Ψ V)) else (υ (Ψ V), 0)

/-- `V` has `k` vertices, all allowed. -/
def θ5 (allowed k : Nat) (V : Nat) : Bool :=
  ((Ψ V).length == k) && (Ψ V).all (fun x => allowed.testBit x)

theorem η4 (G : SimpleGraph (Fin 24)) (allowed k : Nat) (c : Bool)
    (hP : ∀ S : Finset (Fin 24), S.card = k → (∀ v ∈ S, allowed.testBit v.val = true) →
      (∀ x ∈ S, ∀ y ∈ S, x < y → (G.Adj x y ↔ c = true)) → False)
    (V : Nat) (hV : θ5 allowed k V = true) : γ (Δ G) (κ5 c V) := by
  simp only [θ5, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hV
  obtain ⟨hlen, hal⟩ := hV
  obtain ⟨hpw, hmem⟩ := ξ4 V
  have hlt : ∀ x ∈ Ψ V, x < 24 := fun x hx => (hmem x hx).1
  obtain ⟨S, hScard, hSmem⟩ := δ8 hpw hlt
  have hcard : S.card = k := by rw [hScard, hlen]
  have hall : ∀ v ∈ S, allowed.testBit v.val = true := fun v hv => hal v.val ((hSmem v).mp hv)
  have hnot : ¬ (∀ x ∈ S, ∀ y ∈ S, x < y → (G.Adj x y ↔ c = true)) := fun h => hP S hcard hall h
  push Not at hnot
  obtain ⟨x, hx, y, hy, hxy, hne⟩ := hnot
  have hbit : (υ (Ψ V)).testBit (ε x.val y.val) = true :=
    γ2 (Ψ V) hpw x.val ((hSmem x).mp hx) y.val ((hSmem y).mp hy) (Fin.lt_def.mp hxy)
  have ha := η3 G hxy
  cases c
  · have hadj : G.Adj x y := by
      rcases hne with ⟨h, _⟩ | ⟨_, h⟩
      · exact h
      · cases h
    show γ (Δ G) (υ (Ψ V), 0)
    exact ⟨by simp, ⟨ε x.val y.val, Or.inl ⟨hbit, ha.mpr hadj⟩⟩⟩
  · have hnadj : ¬ G.Adj x y := by
      rcases hne with ⟨_, h⟩ | ⟨h, _⟩
      · exact absurd rfl h
      · exact h
    show γ (Δ G) (0, υ (Ψ V))
    refine ⟨by simp, ⟨ε x.val y.val, Or.inr ⟨hbit, ?_⟩⟩⟩
    cases hv : Δ G (ε x.val y.val)
    · rfl
    · exact absurd (ha.mp hv) hnadj

theorem θ6 {G : SimpleGraph (Fin 24)} {k allowed : Nat}
    (hno : ∀ S : Finset (Fin 24), (∀ v ∈ S, allowed.testBit v.val = true) → ¬ G.IsNClique k S)
    (V : Nat) (hV : θ5 allowed k V = true) : γ (Δ G) (κ5 true V) := by
  apply η4 G allowed k true _ V hV
  intro S hcard hall hpairs
  exact hno S hall ⟨β1 (fun x hx y hy hxy => (hpairs x hx y hy hxy).mpr rfl), hcard⟩

theorem η5 {G : SimpleGraph (Fin 24)} {k allowed : Nat}
    (hno : ∀ S : Finset (Fin 24), (∀ v ∈ S, allowed.testBit v.val = true) → ¬ Gᶜ.IsNClique k S)
    (V : Nat) (hV : θ5 allowed k V = true) : γ (Δ G) (κ5 false V) := by
  apply η4 G allowed k false _ V hV
  intro S hcard hall hpairs
  refine hno S hall ⟨β1 (fun x hx y hy hxy => ?_), hcard⟩
  rw [SimpleGraph.compl_adj]
  refine ⟨ne_of_lt hxy, fun h => ?_⟩
  have := (hpairs x hx y hy hxy).mp h
  cases this

/-! Symmetry clauses. -/

/-- Row `u` is lexicographically at least row `w` on the block columns `7..14`. -/
def κ (G : SimpleGraph (Fin 24)) (u w : Fin 24) : Prop :=
  ∀ t : Nat, (ht : t < 8) →
    (∀ s : Nat, (hs : s < t) → (G.Adj u ⟨7 + s, by omega⟩ ↔ G.Adj w ⟨7 + s, by omega⟩)) →
    G.Adj w ⟨7 + t, by omega⟩ → G.Adj u ⟨7 + t, by omega⟩

def κ6 : List (Nat × Nat) := [(1, 2), (2, 3), (4, 5), (5, 6)]

/-- Bit facts about one lex clause, checked by evaluation. -/
def θ2 (u w t n : Nat) : Bool :=
  ((τ u w t n).1 &&& (τ u w t n).2 == 0) && (τ u w t n).1.testBit (ε u (7 + t)) &&
    (τ u w t n).2.testBit (ε w (7 + t)) &&
    (List.range t).all (fun s =>
      if n.testBit s then (τ u w t n).2.testBit (ε u (7 + s)) && (τ u w t n).2.testBit (ε w (7 + s))
      else (τ u w t n).1.testBit (ε u (7 + s)) && (τ u w t n).1.testBit (ε w (7 + s)))

def κ7 : Bool :=
  κ6.all (fun p => (List.range 8).all (fun t => (List.range (2 ^ t)).all (fun n => θ2 p.1 p.2 t n)))

def ξ1 : κ7 = true := by decide +kernel

theorem ε3 (G : SimpleGraph (Fin 24)) (u : Nat) (hu : u < 7) (s : Nat) (hs : s < 17) :
    Δ G (ε u (7 + s)) = true ↔ G.Adj ⟨u, by omega⟩ ⟨7 + s, by omega⟩ :=
  η3 G (i := ⟨u, by omega⟩) (j := ⟨7 + s, by omega⟩) (by rw [Fin.lt_def]; simp; omega)

theorem α4 (G : SimpleGraph (Fin 24)) (u w : Nat) (hu : u < 7) (hw : w < 7)
    (hlex : κ G ⟨u, by omega⟩ ⟨w, by omega⟩) (t n : Nat) (ht : t < 8)
    (hfacts : θ2 u w t n = true) :
    γ (Δ G) (τ u w t n) := by
  simp only [θ2, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hfacts
  obtain ⟨⟨⟨hdis, hut⟩, hwt⟩, hs⟩ := hfacts
  refine ⟨hdis, ?_⟩
  have pos (s : Nat) (hst : s < t) (hb : n.testBit s = false) :
      (τ u w t n).1.testBit (ε u (7 + s)) = true ∧ (τ u w t n).1.testBit (ε w (7 + s)) = true := by
    have := hs s hst; rw [hb] at this; simpa using this
  have neg (s : Nat) (hst : s < t) (hb : n.testBit s = true) :
      (τ u w t n).2.testBit (ε u (7 + s)) = true ∧ (τ u w t n).2.testBit (ε w (7 + s)) = true := by
    have := hs s hst; rw [hb] at this; simpa using this
  by_cases hA : ∃ s, s < t ∧ Δ G (ε u (7 + s)) ≠ n.testBit s
  · obtain ⟨s, hst, hne⟩ := hA
    cases hb : n.testBit s
    · rw [hb] at hne
      exact ⟨ε u (7 + s), Or.inl ⟨(pos s hst hb).1, by simpa using hne⟩⟩
    · rw [hb] at hne
      exact ⟨ε u (7 + s), Or.inr ⟨(neg s hst hb).1, by simpa using hne⟩⟩
  by_cases hB : ∃ s, s < t ∧ Δ G (ε w (7 + s)) ≠ n.testBit s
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
    rw [← ε3 G u hu s (by omega), ← ε3 G w hw s (by omega), hA s hs', hB s hs']
  cases hua : Δ G (ε u (7 + t))
  · have hnu : ¬ G.Adj ⟨u, by omega⟩ ⟨7 + t, by omega⟩ := by
      rw [← ε3 G u hu t (by omega), hua]; simp
    have hnw : ¬ G.Adj ⟨w, by omega⟩ ⟨7 + t, by omega⟩ := fun h => hnu (hlex t ht agree h)
    have hwa : Δ G (ε w (7 + t)) = false := by
      cases hh : Δ G (ε w (7 + t))
      · rfl
      · exact absurd ((ε3 G w hw t (by omega)).mp hh) hnw
    exact ⟨ε w (7 + t), Or.inr ⟨hwt, hwa⟩⟩
  · exact ⟨ε u (7 + t), Or.inl ⟨hut, hua⟩⟩

theorem ξ2 (G : SimpleGraph (Fin 24))
    (hs : κ G 1 2 ∧ κ G 2 3 ∧ κ G 4 5 ∧ κ G 5 6) :
    ∀ cl ∈ ξ3, γ (Δ G) cl := by
  have hf := ξ1
  simp only [κ7, List.all_eq_true, List.mem_range] at hf
  intro cl hcl
  simp only [ξ3, List.mem_flatMap, List.mem_map, List.mem_range] at hcl
  obtain ⟨p, hp, t, ht, n, hn, rfl⟩ := hcl
  have hpt := hf p hp t ht n hn
  simp only [κ6, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact α4 G 1 2 (by omega) (by omega) hs.1 t n ht hpt
  · exact α4 G 2 3 (by omega) (by omega) hs.2.1 t n ht hpt
  · exact α4 G 4 5 (by omega) (by omega) hs.2.2.1 t n ht hpt
  · exact α4 G 5 6 (by omega) (by omega) hs.2.2.2 t n ht hpt

/-! The core: a fixed position `m` of `M`, sorted rows, a certificate. -/

def γ9 (d3 d4r d4k d5 : List Nat) : List (Nat × Nat) :=
  δ1 ++ θ1 ++ ξ3 ++ d3.map (κ5 true) ++ d4r.map (κ5 false) ++
    d4k.map (κ5 true) ++ d5.map (κ5 false)

def δ2 (fm : Nat) (d3 d4r d4k d5 : List Nat) : Nat :=
  fm ||| ((2 ^ (d3.length + d4r.length + d4k.length + d5.length) - 1) <<< 1179)

def ε0 (m : Nat) (d3 d4r d4k d5 : List Nat) : Bool :=
  d3.all (θ5 (Tm m) 3) && d4r.all (θ5 (Rm m) 4) && d4k.all (θ5 (2 ^ 24 - 1) 4) &&
    d5.all (θ5 (2 ^ 24 - 1) 5)

theorem κ0 (G : SimpleGraph (Fin 24))
    (h0 : ∀ v : Fin 24, G.Adj 0 v ↔ 1 ≤ v.val ∧ v.val ≤ 6) :
    ∀ cl ∈ θ1, γ (Δ G) cl := by
  intro cl hcl
  unfold θ1 at hcl
  rcases List.mem_append.mp hcl with hcl | hcl
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hcl
    rw [List.mem_range] at hk
    exact κ3 G (i := 0) (j := ⟨1 + k, by omega⟩) (by rw [Fin.lt_def]; simp)
      ((h0 _).mpr (by simp; omega))
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hcl
    rw [List.mem_range] at hk
    exact κ4 G (i := 0) (j := ⟨7 + k, by omega⟩) (by rw [Fin.lt_def]; simp)
      (fun h => by have := (h0 _).mp h; simp at this; omega)

theorem υ6 (m : Nat) (d3 d4r d4k d5 : List Nat) (G : SimpleGraph (Fin 24))
    (hK : G.CliqueFree 4) (hI : Gᶜ.CliqueFree 5)
    (h0 : ∀ v : Fin 24, G.Adj 0 v ↔ 1 ≤ v.val ∧ v.val ≤ 6)
    (hblock : ∀ i j : Fin 24, 7 ≤ i.val → i < j →
      (G.Adj i j ↔ δ9.testBit ((j.val - 7) * (j.val - 7 - 1) / 2 + (i.val - 7)) = true))
    (htri : ∀ S : Finset (Fin 24), (∀ v ∈ S, (Tm m).testBit v.val = true) → ¬ G.IsNClique 3 S)
    (hind : ∀ S : Finset (Fin 24), (∀ v ∈ S, (Rm m).testBit v.val = true) → ¬ Gᶜ.IsNClique 4 S)
    (hs : κ G 1 2 ∧ κ G 2 3 ∧ κ G 4 5 ∧ κ G 5 6)
    (hd : ε0 m d3 d4r d4k d5 = true) {steps fuel fm : Nat} {chunks : List Nat}
    (cert : α2 12 12 4095 255 steps fuel (δ2 fm d3 d4r d4k d5) (γ9 d3 d4r d4k d5) chunks
      = true) : False := by
  simp only [ε0, Bool.and_eq_true, List.all_eq_true] at hd
  obtain ⟨⟨⟨h3, h4r⟩, h4k⟩, h5⟩ := hd
  apply θ0 cert (Δ G)
  intro cl hcl
  simp only [γ9, List.mem_append, List.mem_map] at hcl
  rcases hcl with ((((((hc | hc) | hc) | ⟨V, hV, rfl⟩) | ⟨V, hV, rfl⟩) | ⟨V, hV, rfl⟩) | ⟨V, hV, rfl⟩)
  · exact ε7 G hblock cl hc
  · exact κ0 G h0 cl hc
  · exact ξ2 G hs cl hc
  · exact θ6 htri V (h3 V hV)
  · exact η5 hind V (h4r V hV)
  · exact θ6 (fun S _ => hK S) V (h4k V hV)
  · exact η5 (fun S _ => hI S) V (h5 V hV)

end P17Glue

namespace P17Glue

open Finset SimpleGraph OMA.R45

/-! Relabelling (r45-a4). -/

/-- Paley adjacency of block positions, symmetric. -/
def ο (x y : Nat) : Bool :=
  if x < y then δ9.testBit (ε x y) else if y < x then δ9.testBit (ε y x) else false

theorem θ7 {G H : SimpleGraph (Fin 24)} (e : G ↪g H) {S : Finset (Fin 24)} {k : Nat}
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
  hb : ∀ v w : Fin 24, 7 ≤ v.val → 7 ≤ w.val → (G.Adj v w ↔ ο (v.val - 7) (w.val - 7) = true)
  hM : ∀ v ∈ M, 7 ≤ v.val
  hc : M.card = 8
  tri : ∀ S : Finset (Fin 24), (∀ v ∈ S, v.val < 4 ∨ v ∈ M) → ¬ G.IsNClique 3 S
  ind : ∀ S : Finset (Fin 24), (∀ v ∈ S, 4 ≤ v.val ∧ v ∉ M) → ¬ Gᶜ.IsNClique 4 S

theorem υ5 (G : SimpleGraph (Fin 24))
    (h : ∀ i j : Fin 17, i < j → (G.Adj (Fin.natAdd 7 i) (Fin.natAdd 7 j) ↔
      δ9.testBit (j.val * (j.val - 1) / 2 + i.val) = true)) :
    ∀ v w : Fin 24, 7 ≤ v.val → 7 ≤ w.val → (G.Adj v w ↔ ο (v.val - 7) (w.val - 7) = true) := by
  have η : ∀ v w : Fin 24, 7 ≤ v.val → v.val < w.val →
      (G.Adj v w ↔ δ9.testBit (ε (v.val - 7) (w.val - 7)) = true) := by
    intro v w hv hvw
    have hh := h ⟨v.val - 7, by omega⟩ ⟨w.val - 7, by omega⟩ (by rw [Fin.lt_def]; simp; omega)
    have e1 : (Fin.natAdd 7 (⟨v.val - 7, by omega⟩ : Fin 17) : Fin 24) = v := Fin.ext (by simp; omega)
    have e2 : (Fin.natAdd 7 (⟨w.val - 7, by omega⟩ : Fin 17) : Fin 24) = w := Fin.ext (by simp; omega)
    rw [e1, e2] at hh
    exact hh
  intro v w hv hw
  rcases lt_trichotomy v.val w.val with hlt | heq | hgt
  · rw [η v w hv hlt]
    simp [ο, hlt, show v.val - 7 < w.val - 7 by omega]
  · have : v = w := Fin.ext heq
    subst this
    simp [ο]
  · rw [G.adj_comm, η w v hw hgt]
    simp [ο, show ¬ v.val - 7 < w.val - 7 by omega, show w.val - 7 < v.val - 7 by omega]

theorem ο5 {G : SimpleGraph (Fin 24)}
    (hb : ∀ v w : Fin 24, 7 ≤ v.val → 7 ≤ w.val → (G.Adj v w ↔ ο (v.val - 7) (w.val - 7) = true)) :
    ∀ i j : Fin 24, 7 ≤ i.val → i < j →
      (G.Adj i j ↔ δ9.testBit ((j.val - 7) * (j.val - 7 - 1) / 2 + (i.val - 7)) = true) := by
  intro i j hi hij
  have hlt := Fin.lt_def.mp hij
  rw [hb i j hi (by omega)]
  simp [ο, show i.val - 7 < j.val - 7 by omega, ε]

/-- Relabelling by a permutation that fixes `0` and respects the vertex classes and the block. -/
theorem θ8 {G : SimpleGraph (Fin 24)} {M : Finset (Fin 24)} (H : Hyp G M)
    (π : Equiv.Perm (Fin 24)) (p0 : π 0 = 0)
    (p16 : ∀ v : Fin 24, (1 ≤ (π v).val ∧ (π v).val ≤ 6) ↔ (1 ≤ v.val ∧ v.val ≤ 6))
    (p3 : ∀ v : Fin 24, (π v).val < 4 ↔ v.val < 4)
    (p7 : ∀ v : Fin 24, 7 ≤ (π v).val ↔ 7 ≤ v.val)
    (ppal : ∀ v w : Fin 24, 7 ≤ v.val → 7 ≤ w.val →
      ο ((π v).val - 7) ((π w).val - 7) = ο (v.val - 7) (w.val - 7)) :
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
    apply H.tri (S.map iso.toEmbedding.toEmbedding) _ (θ7 iso.toEmbedding hcl)
    intro x hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hx
    change (π v).val < 4 ∨ π v ∈ M
    rcases hS v hv with h | h
    · exact Or.inl ((p3 v).mpr h)
    · exact Or.inr ((memM v).mp h)
  · intro S hS hcl
    apply H.ind (S.map iso.toEmbedding.toEmbedding) _
      (θ7 (SimpleGraph.Embedding.complEquiv iso.toEmbedding) hcl)
    intro x hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hx
    change 4 ≤ (π v).val ∧ π v ∉ M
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
noncomputable def η (G : SimpleGraph (Fin 24)) (u : Fin 24) : Nat :=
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

theorem β2 (G : SimpleGraph (Fin 24)) (u w : Fin 24) (h : η G w ≤ η G u) : κ G u w := by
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
    unfold η at h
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
    unfold η at h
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
    unfold η at h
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
    unfold η at h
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
    unfold η at h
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
    unfold η at h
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
    unfold η at h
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
    unfold η at h
    omega

/-- A permutation that fixes `0`, the block and the classes `{1,2}`, `{3..6}`, `{0,1,2}`. -/
structure SwapOK (π : Equiv.Perm (Fin 24)) : Prop where
  p0 : π 0 = 0
  p16 : ∀ v : Fin 24, (1 ≤ (π v).val ∧ (π v).val ≤ 6) ↔ (1 ≤ v.val ∧ v.val ≤ 6)
  p3 : ∀ v : Fin 24, (π v).val < 4 ↔ v.val < 4
  pblk : ∀ v : Fin 24, 7 ≤ v.val → π v = v
  p7 : ∀ v : Fin 24, 7 ≤ (π v).val ↔ 7 ≤ v.val

theorem γ3 (G : SimpleGraph (Fin 24)) (π : Equiv.Perm (Fin 24)) (hπ : SwapOK π) (u : Fin 24) :
    η (G.comap π) u = η G (π u) := by
  unfold η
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

theorem θ3 {G : SimpleGraph (Fin 24)} {M : Finset (Fin 24)} (H : Hyp G M)
    (π : Equiv.Perm (Fin 24)) (hπ : SwapOK π) :
    Hyp (G.comap π) (M.map π.symm.toEmbedding) ∧
      (∀ v, v ∈ M.map π.symm.toEmbedding ↔ v ∈ M) := by
  refine ⟨θ8 H π hπ.p0 hπ.p16 hπ.p3 hπ.p7 ?_, ?_⟩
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
noncomputable def δ3 (G : SimpleGraph (Fin 24)) (a b : Fin 24) : Equiv.Perm (Fin 24) :=
  if η G a < η G b then Equiv.swap a b else Equiv.refl _

theorem ε8 (G : SimpleGraph (Fin 24)) (a b : Fin 24) (h : SwapOK (Equiv.swap a b)) :
    SwapOK (δ3 G a b) := by
  unfold δ3
  split_ifs
  · exact h
  · exact ⟨rfl, fun v => Iff.rfl, fun v => Iff.rfl, fun v _ => rfl, fun v => Iff.rfl⟩

theorem ξ5 (G : SimpleGraph (Fin 24)) (a b : Fin 24) (hab : a ≠ b) (h : SwapOK (Equiv.swap a b)) :
    η (G.comap (δ3 G a b)) a = max (η G a) (η G b) ∧
    η (G.comap (δ3 G a b)) b = min (η G a) (η G b) ∧
    ∀ c : Fin 24, c ≠ a → c ≠ b → η (G.comap (δ3 G a b)) c = η G c := by
  rw [γ3 G _ (ε8 G a b h), γ3 G _ (ε8 G a b h)]
  unfold δ3
  split_ifs with hlt
  · refine ⟨by rw [Equiv.swap_apply_left]; omega, by rw [Equiv.swap_apply_right]; omega, ?_⟩
    intro c hca hcb
    rw [γ3 G _ h, Equiv.swap_apply_of_ne_of_ne hca hcb]
  · refine ⟨by simp only [Equiv.refl_apply]; omega, by simp only [Equiv.refl_apply]; omega, ?_⟩
    intro c _ _
    rw [γ3 G _ ⟨rfl, fun v => Iff.rfl, fun v => Iff.rfl, fun v _ => rfl, fun v => Iff.rfl⟩]
    rfl

theorem κ8 : SwapOK (Equiv.swap (1 : Fin 24) 2) := ⟨by decide, by decide, by decide, by decide, by decide⟩
theorem ρ8 : SwapOK (Equiv.swap (2 : Fin 24) 3) := ⟨by decide, by decide, by decide, by decide, by decide⟩
theorem κ9 : SwapOK (Equiv.swap (4 : Fin 24) 5) := ⟨by decide, by decide, by decide, by decide, by decide⟩
theorem ρ9 : SwapOK (Equiv.swap (5 : Fin 24) 6) := ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- One comparator: a relabelled graph with the same block set and keys `max`/`min` at `a`/`b`. -/
theorem Γ {G : SimpleGraph (Fin 24)} {M : Finset (Fin 24)} (H : Hyp G M) (a b : Fin 24)
    (hab : a ≠ b) (h : SwapOK (Equiv.swap a b)) :
    ∃ G' M', Hyp G' M' ∧ (∀ v, v ∈ M' ↔ v ∈ M) ∧
      η G' a = max (η G a) (η G b) ∧ η G' b = min (η G a) (η G b) ∧
      ∀ c : Fin 24, c ≠ a → c ≠ b → η G' c = η G c := by
  obtain ⟨H', hM'⟩ := θ3 H (δ3 G a b) (ε8 G a b h)
  exact ⟨_, _, H', hM', ξ5 G a b hab h⟩

theorem ο6 {G : SimpleGraph (Fin 24)} {M : Finset (Fin 24)} (H : Hyp G M) :
    ∃ G' M', Hyp G' M' ∧ (∀ v, v ∈ M' ↔ v ∈ M) ∧
      κ G' 1 2 ∧ κ G' 2 3 ∧ κ G' 4 5 ∧ κ G' 5 6 := by
  obtain ⟨G1, M1, H1, m1, a1, b1, c1⟩ := Γ H 1 2 (by decide) κ8
  obtain ⟨G2, M2, H2, m2, a2, b2, c2⟩ := Γ H1 2 3 (by decide) ρ8
  obtain ⟨G3, M3, H3, m3, a3, b3, c3⟩ := Γ H2 1 2 (by decide) κ8
  obtain ⟨G4, M4, H4, m4, a4, b4, c4⟩ := Γ H3 4 5 (by decide) κ9
  obtain ⟨G5, M5, H5, m5, a5, b5, c5⟩ := Γ H4 5 6 (by decide) ρ9
  obtain ⟨G6, M6, H6, m6, a6, b6, c6⟩ := Γ H5 4 5 (by decide) κ9
  refine ⟨G6, M6, H6, fun v => by rw [m6, m5, m4, m3, m2, m1], ?_, ?_, ?_, ?_⟩
  · have e1 := c1 3 (by decide) (by decide); have e2 := c2 1 (by decide) (by decide)
    have e3 := c3 3 (by decide) (by decide)
    have f1 := c4 1 (by decide) (by decide); have f2 := c4 2 (by decide) (by decide)
    have f3 := c4 3 (by decide) (by decide); have g1 := c5 1 (by decide) (by decide)
    have g2 := c5 2 (by decide) (by decide); have g3 := c5 3 (by decide) (by decide)
    have k1 := c6 1 (by decide) (by decide); have k2 := c6 2 (by decide) (by decide)
    have k3 := c6 3 (by decide) (by decide)
    exact β2 G6 1 2 (by omega)
  · have e1 := c1 3 (by decide) (by decide); have e2 := c2 1 (by decide) (by decide)
    have e3 := c3 3 (by decide) (by decide)
    have f1 := c4 1 (by decide) (by decide); have f2 := c4 2 (by decide) (by decide)
    have f3 := c4 3 (by decide) (by decide); have g1 := c5 1 (by decide) (by decide)
    have g2 := c5 2 (by decide) (by decide); have g3 := c5 3 (by decide) (by decide)
    have k1 := c6 1 (by decide) (by decide); have k2 := c6 2 (by decide) (by decide)
    have k3 := c6 3 (by decide) (by decide)
    exact β2 G6 2 3 (by omega)
  · have e6 := c4 6 (by decide) (by decide); have e4 := c5 4 (by decide) (by decide)
    have e6' := c6 6 (by decide) (by decide)
    exact β2 G6 4 5 (by omega)
  · have e6 := c4 6 (by decide) (by decide); have e4 := c5 4 (by decide) (by decide)
    have e6' := c6 6 (by decide) (by decide)
    exact β2 G6 5 6 (by omega)

end P17Glue

namespace P17Glue

/-- The two orbit representatives of the triangle-free 8-subsets. -/
def κ1 : List Nat := [53643,90956]

/-- For every triangle-free 8-subset `m`: an affine map index `k` and a representative index `j`. -/
def τ0 : List (Nat × Nat × Nat) := [(35931,3,0),(13515,4,1),(26955,19,1),(53643,0,0),(38067,23,1),(22739,15,1),(39267,9,1),(11683,10,0),(12653,5,0),(83501,2,0),(21197,25,1),(25997,11,1),(72293,3,1),(22949,30,1),(79013,18,1),(92357,16,0),(84569,22,1),(50841,1,1),(38505,28,1),(76905,14,1),(52521,33,1),(85169,8,1),(55857,14,0),(71377,9,0),(71862,4,0),(27030,5,1),(53910,20,1),(107286,1,0),(76134,24,1),(45478,16,1),(78534,10,1),(23366,11,0),(25306,6,0),(42394,26,1),(51994,12,1),(45898,31,1),(101682,2,1),(77010,29,1),(105042,17,1),(111714,15,0),(54060,6,1),(107820,21,1),(90956,0,1),(46732,12,0),(50612,7,0),(84788,27,1),(103988,13,1),(91796,32,1),(108120,7,1),(93464,13,0),(101224,8,0)]

end P17Glue

namespace P17Glue

open Finset SimpleGraph OMA.R45

/-! Orbit step (r45-a4): an affine automorphism `x ↦ a x + b` of the Paley block moves `M` to a representative. -/

def fA (k : Nat) : Nat := [1, 2, 4, 8, 9, 13, 15, 16].getD (k / 17) 1
def fI (k : Nat) : Nat := [1, 9, 13, 15, 2, 4, 8, 16].getD (k / 17) 1
def ε1 (k x : Nat) : Nat := (fA k * x + k % 17) % 17
def δ5 (k v : Nat) : Nat := if v < 7 then v else 7 + ε1 k (v - 7)
def ν0 (k v : Nat) : Nat := if v < 7 then v else 7 + (fI k * (v - 7 + 17 - k % 17)) % 17

def ε9 : Bool :=
  (List.range 136).all (fun k =>
    (List.range 24).all (fun v =>
      decide (δ5 k v < 24) && decide (ν0 k v < 24) && (ν0 k (δ5 k v) == v) && (δ5 k (ν0 k v) == v)) &&
    (List.range 17).all (fun x => decide (ε1 k x < 17) &&
      (List.range 17).all (fun y => ο (ε1 k x) (ε1 k y) == ο x y)))

def ε6 : ε9 = true := by decide +kernel

theorem ξ6 (k : Nat) (hk : k < 136) (v : Nat) (hv : v < 24) :
    δ5 k v < 24 ∧ ν0 k v < 24 ∧ ν0 k (δ5 k v) = v ∧ δ5 k (ν0 k v) = v := by
  have h := ε6
  simp only [ε9, List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := (h k hk).1 v hv
  exact ⟨h1, h2, h3, h4⟩

theorem υ7 (k : Nat) (hk : k < 136) (x : Nat) (hx : x < 17) :
    ε1 k x < 17 ∧ ∀ y, y < 17 → ο (ε1 k x) (ε1 k y) = ο x y := by
  have h := ε6
  simp only [ε9, List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at h
  exact (h k hk).2 x hx

def δ4 (k : Nat) (hk : k < 136) : Equiv.Perm (Fin 24) where
  toFun v := ⟨δ5 k v.val, (ξ6 k hk v.val v.isLt).1⟩
  invFun v := ⟨ν0 k v.val, (ξ6 k hk v.val v.isLt).2.1⟩
  left_inv v := Fin.ext (ξ6 k hk v.val v.isLt).2.2.1
  right_inv v := Fin.ext (ξ6 k hk v.val v.isLt).2.2.2

theorem θ (k : Nat) (hk : k < 136) (v : Fin 24) : (δ4 k hk v).val = δ5 k v.val := rfl

theorem η6 (k v : Nat) (hv : v < 7) : δ5 k v = v := by simp [δ5, hv]
theorem α5 (k v : Nat) (hv : 7 ≤ v) : δ5 k v = 7 + ε1 k (v - 7) := by
  simp [δ5, show ¬ v < 7 by omega]

theorem γ4 {G : SimpleGraph (Fin 24)} {M : Finset (Fin 24)} (H : Hyp G M)
    (k : Nat) (hk : k < 136) :
    Hyp (G.comap (δ4 k hk)) (M.map (δ4 k hk).symm.toEmbedding) := by
  apply θ8 H (δ4 k hk)
  · exact Fin.ext (by rw [θ]; rfl)
  · intro v
    rw [θ]
    by_cases hv : v.val < 7
    · rw [η6 k _ hv]
    · rw [α5 k _ (by omega)]; omega
  · intro v
    rw [θ]
    by_cases hv : v.val < 7
    · rw [η6 k _ hv]
    · rw [α5 k _ (by omega)]; omega
  · intro v
    rw [θ]
    by_cases hv : v.val < 7
    · rw [η6 k _ hv]
    · rw [α5 k _ (by omega)]; omega
  · intro v w hv hw
    rw [θ, θ, α5 k _ hv, α5 k _ hw]
    simp only [Nat.add_sub_cancel_left]
    exact (υ7 k hk (v.val - 7) (by omega)).2 (w.val - 7) (by omega)

/-! The mask of `M`. -/

noncomputable def ξ (M : Finset (Fin 24)) : Nat := ∑ i ∈ M.image (fun v => v.val - 7), 2 ^ i

theorem α3 (M : Finset (Fin 24)) (i : Nat) :
    (ξ M).testBit i = true ↔ i ∈ M.image (fun v => v.val - 7) := by
  rw [← Nat.mem_bitIndices, ← List.mem_toFinset, ξ, Finset.toFinset_bitIndices_sum_two_pow]

theorem Φ {M : Finset (Fin 24)} (hM : ∀ v ∈ M, 7 ≤ v.val) (v : Fin 24) (hv : 7 ≤ v.val) :
    v ∈ M ↔ (ξ M).testBit (v.val - 7) = true := by
  rw [α3]
  constructor
  · intro h; exact Finset.mem_image.mpr ⟨v, h, rfl⟩
  · intro h
    obtain ⟨w, hw, hwv⟩ := Finset.mem_image.mp h
    have := hM w hw
    have : w = v := Fin.ext (by omega)
    exact this ▸ hw

theorem ν1 {M : Finset (Fin 24)} (i : Nat) (h : (ξ M).testBit i = true) : i < 17 := by
  rw [α3] at h
  obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp h
  have := w.isLt
  omega

/-! The decided case split over all masks. -/

def ν2 (m : Nat) : Bool :=
  match τ0.find? (fun e => e.1 == m) with
  | some e => decide (e.2.1 < 136) && decide (e.2.2 < 2) &&
      (List.range 17).all (fun x => m.testBit (ε1 e.2.1 x) == (κ1.getD e.2.2 0).testBit x)
  | none => false

def ν3 (a0 a1 a2 a3 a4 a5 a6 a7 : Nat) : Nat :=
  2 ^ a0 + 2 ^ a1 + 2 ^ a2 + 2 ^ a3 + 2 ^ a4 + 2 ^ a5 + 2 ^ a6 + 2 ^ a7

/-- `x` closes a Paley triangle with two elements of `l`. -/
def α6 (l : List Nat) (x : Nat) : Bool := l.any (fun y => l.any (fun z => ο y z && ο y x && ο z x))

theorem ν4 {l : List Nat} {x : Nat} (h : α6 l x = true) :
    ∃ y ∈ l, ∃ z ∈ l, ο y z = true ∧ ο y x = true ∧ ο z x = true := by
  obtain ⟨y, hy, h1⟩ := List.any_eq_true.mp h
  obtain ⟨z, hz, h2⟩ := List.any_eq_true.mp h1
  simp only [Bool.and_eq_true] at h2
  exact ⟨y, hy, z, hz, h2.1.1, h2.1.2, h2.2⟩

/-- Increasing 8-tuples starting with `a0 < a1`, pruned at the first Paley triangle; the triangle-free ones
must hit the orbit table. -/
def ρ (a0 a1 : Nat) : Bool :=
  (List.range' (a1 + 1) (16 - a1)).all fun a2 => α6 [a0, a1] a2 ||
  (List.range' (a2 + 1) (16 - a2)).all fun a3 => α6 [a0, a1, a2] a3 ||
  (List.range' (a3 + 1) (16 - a3)).all fun a4 => α6 [a0, a1, a2, a3] a4 ||
  (List.range' (a4 + 1) (16 - a4)).all fun a5 => α6 [a0, a1, a2, a3, a4] a5 ||
  (List.range' (a5 + 1) (16 - a5)).all fun a6 => α6 [a0, a1, a2, a3, a4, a5] a6 ||
  (List.range' (a6 + 1) (16 - a6)).all fun a7 => α6 [a0, a1, a2, a3, a4, a5, a6] a7 ||
    ν2 (ν3 a0 a1 a2 a3 a4 a5 a6 a7)

def τ1 : ρ 0 1 = true := by decide +kernel
def τ2 : ρ 0 2 = true := by decide +kernel
def τ3 : ρ 0 3 = true := by decide +kernel
def τ4 : ρ 0 4 = true := by decide +kernel
def τ5 : ρ 0 5 = true := by decide +kernel
def τ6 : ρ 0 6 = true := by decide +kernel
def τ7 : ρ 0 7 = true := by decide +kernel
def τ8 : ρ 0 8 = true := by decide +kernel
def τ9 : ρ 0 9 = true := by decide +kernel
def ο7 : ρ 0 10 = true := by decide +kernel
def ο8 : ρ 0 11 = true := by decide +kernel
def ο9 : ρ 0 12 = true := by decide +kernel
def ρ0 : ρ 0 13 = true := by decide +kernel
def ρ1 : ρ 0 14 = true := by decide +kernel
def ρ2 : ρ 0 15 = true := by decide +kernel
def ρ3 : ρ 0 16 = true := by decide +kernel

theorem ρ4 (a1 : Nat) (h1 : 0 < a1) (h2 : a1 < 17) : ρ 0 a1 = true := by
  interval_cases a1
  exacts [τ1, τ2, τ3, τ4, τ5, τ6, τ7, τ8, τ9, ο7, ο8, ο9, ρ0, ρ1, ρ2, ρ3]

/-- A sorted 8-tuple whose mask has bit `0` starts at `0`. -/
theorem υ0 (a0 a1 a2 a3 a4 a5 a6 a7 : Nat) (h1 : a0 < a1) (h2 : a1 < a2) (h3 : a2 < a3)
    (h4 : a3 < a4) (h5 : a4 < a5) (h6 : a5 < a6) (h7 : a6 < a7)
    (hb : (ν3 a0 a1 a2 a3 a4 a5 a6 a7).testBit 0 = true) : a0 = 0 := by
  by_contra h0
  have ε : ∀ a, 0 < a → 2 ^ a % 2 = 0 := by
    intro a ha
    obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
    rw [Nat.pow_succ]; omega
  have e0 := ε a0 (by omega); have e1 := ε a1 (by omega); have e2 := ε a2 (by omega)
  have e3 := ε a3 (by omega); have e4 := ε a4 (by omega); have e5 := ε a5 (by omega)
  have e6 := ε a6 (by omega); have e7 := ε a7 (by omega)
  have hm : ν3 a0 a1 a2 a3 a4 a5 a6 a7 % 2 = 0 := by unfold ν3; omega
  rw [Nat.testBit_eq_decide_div_mod_eq] at hb
  simp only [pow_zero, Nat.div_one, decide_eq_true_eq] at hb
  omega

theorem ξ7 (P : Nat → Prop)
    (hP : ∀ x y z, P x → P y → P z → ο x y = true → ο x z = true → ο y z = true → False)
    (a0 a1 a2 a3 a4 a5 a6 a7 : Nat) (h1 : a0 < a1) (h2 : a1 < a2) (h3 : a2 < a3)
    (h4 : a3 < a4) (h5 : a4 < a5) (h6 : a5 < a6) (h7 : a6 < a7) (h8 : a7 < 17) (hz : a0 = 0)
    (p0 : P a0) (p1 : P a1) (p2 : P a2) (p3 : P a3) (p4 : P a4) (p5 : P a5) (p6 : P a6) (p7 : P a7) :
    ν2 (ν3 a0 a1 a2 a3 a4 a5 a6 a7) = true := by
  have tri : ∀ (l : List Nat) (x : Nat), (∀ y ∈ l, P y) → P x → α6 l x = true → False := by
    intro l x hl hx ht
    obtain ⟨y, hy, z, hz, hyz, hyx, hzx⟩ := ν4 ht
    exact hP y z x (hl y hy) (hl z hz) hx hyz hyx hzx
  subst hz
  have g1 := ρ4 a1 h1 (by omega)
  simp only [ρ, List.all_eq_true, List.mem_range'_1, Bool.or_eq_true] at g1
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
  rcases g6 a7 ⟨by omega, by omega⟩ with t | g7
  · exact (tri _ _ (by simp [p0, p1, p2, p3, p4, p5, p6]) p7 t).elim
  exact g7

theorem ξ8 {M : Finset (Fin 24)} (hM : ∀ v ∈ M, 7 ≤ v.val) (hc : M.card = 8) :
    ∃ a0 a1 a2 a3 a4 a5 a6 a7 : Nat, a0 < a1 ∧ a1 < a2 ∧ a2 < a3 ∧ a3 < a4 ∧ a4 < a5 ∧ a5 < a6 ∧
      a6 < a7 ∧ a7 < 17 ∧ ξ M = ν3 a0 a1 a2 a3 a4 a5 a6 a7 ∧
      ∀ x ∈ [a0, a1, a2, a3, a4, a5, a6, a7], (ξ M).testBit x = true := by
  set N := M.image (fun v : Fin 24 => v.val - 7) with hNdef
  have hN : N.card = 8 := by
    rw [hNdef, Finset.card_image_of_injOn, hc]
    intro v hv w hw hvw
    have := hM v hv; have := hM w hw
    exact Fin.ext (by simp only at hvw; omega)
  have hlt : ∀ i ∈ N, i < 17 := by
    intro i hi
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hi
    have := w.isLt; omega
  have hlen : (N.sort).length = 8 := by rw [Finset.length_sort, hN]
  have hpw := (Finset.sortedLT_sort N).pairwise
  have ht : (N.sort).toFinset = N := by rw [Finset.sort_toFinset]
  have hmask : ξ M = ((N.sort).map (fun i => 2 ^ i)).sum := by
    rw [← List.sum_toFinset _ hpw.nodup, ht]
    rfl
  have hmem : ∀ i ∈ N.sort, i < 17 := fun i hi => hlt i ((Finset.mem_sort _).mp hi)
  have hbit : ∀ i ∈ N.sort, (ξ M).testBit i = true :=
    fun i hi => (α3 M i).mpr ((Finset.mem_sort _).mp hi)
  generalize N.sort = l at hlen hpw hmask hmem hbit
  rcases l with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | ⟨a8, l⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp only [List.length_cons, List.length_nil] at hlen <;> try omega
  refine ⟨a0, a1, a2, a3, a4, a5, a6, a7, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hmem a7 (by simp), ?_, ?_⟩
  · exact List.rel_of_pairwise_cons hpw (by simp)
  · exact List.rel_of_pairwise_cons hpw.of_cons (by simp)
  · exact List.rel_of_pairwise_cons hpw.of_cons.of_cons (by simp)
  · exact List.rel_of_pairwise_cons hpw.of_cons.of_cons.of_cons (by simp)
  · exact List.rel_of_pairwise_cons hpw.of_cons.of_cons.of_cons.of_cons (by simp)
  · exact List.rel_of_pairwise_cons hpw.of_cons.of_cons.of_cons.of_cons.of_cons (by simp)
  · exact List.rel_of_pairwise_cons hpw.of_cons.of_cons.of_cons.of_cons.of_cons.of_cons (by simp)
  · rw [hmask]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ν3]
    ring
  · exact hbit

/-- Some affine automorphism maps `M` to a representative. -/
theorem ξ9 {G : SimpleGraph (Fin 24)} {M : Finset (Fin 24)} (H : Hyp G M)
    (hz7 : (⟨7, by decide⟩ : Fin 24) ∈ M) :
    ∃ k, ∃ hk : k < 136, ∃ j, j < 2 ∧
      ∀ x, x < 17 → (ξ M).testBit (ε1 k x) = (κ1.getD j 0).testBit x := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, h1, h2, h3, h4, h5, h6, h7, h8, hm, hbits⟩ := ξ8 H.hM H.hc
  have hP : ∀ x y z, (ξ M).testBit x = true → (ξ M).testBit y = true →
      (ξ M).testBit z = true → ο x y = true → ο x z = true → ο y z = true → False := by
    intro x y z hx hy hz pxy pxz pyz
    have lx := ν1 x hx; have ly := ν1 y hy; have lz := ν1 z hz
    let X : Fin 24 := ⟨7 + x, by omega⟩
    let Y : Fin 24 := ⟨7 + y, by omega⟩
    let Z : Fin 24 := ⟨7 + z, by omega⟩
    have mX : X ∈ M := (Φ H.hM X (by simp [X])).mpr (by simpa [X] using hx)
    have mY : Y ∈ M := (Φ H.hM Y (by simp [Y])).mpr (by simpa [Y] using hy)
    have mZ : Z ∈ M := (Φ H.hM Z (by simp [Z])).mpr (by simpa [Z] using hz)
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
  have hb0 : (ξ M).testBit 0 = true := by
    have := (Φ H.hM ⟨7, by decide⟩ (le_refl _)).mp hz7
    simpa using this
  have hz : a0 = 0 := υ0 a0 a1 a2 a3 a4 a5 a6 a7 h1 h2 h3 h4 h5 h6 h7 (hm ▸ hb0)
  have ho := ξ7 (fun x => (ξ M).testBit x = true) hP a0 a1 a2 a3 a4 a5 a6 a7
    h1 h2 h3 h4 h5 h6 h7 h8 hz (hbits a0 (by simp)) (hbits a1 (by simp)) (hbits a2 (by simp))
    (hbits a3 (by simp)) (hbits a4 (by simp)) (hbits a5 (by simp)) (hbits a6 (by simp)) (hbits a7 (by simp))
  rw [← hm] at ho
  · unfold ν2 at ho
    split at ho
    · rename_i e _
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, beq_iff_eq] at ho
      exact ⟨e.2.1, ho.1.1, e.2.2, ho.1.2, ho.2⟩
    · cases ho

/-- A translation of the block puts block position `0` into `M`. -/
theorem θ4 {G : SimpleGraph (Fin 24)} {M : Finset (Fin 24)} (H : Hyp G M) :
    ∃ G' M', Hyp G' M' ∧ (⟨7, by decide⟩ : Fin 24) ∈ M' := by
  obtain ⟨w, hw⟩ : M.Nonempty := Finset.card_pos.mp (by rw [H.hc]; decide)
  have hw7 := H.hM w hw
  have hk : w.val - 7 < 136 := by have := w.isLt; omega
  refine ⟨_, _, γ4 H (w.val - 7) hk, ?_⟩
  rw [Finset.mem_map_equiv, Equiv.symm_symm]
  have hk17 : w.val - 7 < 17 := by have := w.isLt; omega
  have hd : (w.val - 7) / 17 = 0 := Nat.div_eq_of_lt hk17
  have hα : δ4 (w.val - 7) hk ⟨7, by decide⟩ = w := by
    apply Fin.ext
    rw [θ, α5 _ _ (le_refl 7)]
    simp only [ε1, fA, hd, Nat.sub_self, mul_zero, zero_add, Nat.mod_eq_of_lt hk17]
    omega
  rw [hα]; exact hw

/-- After the orbit step `M` is exactly the representative `r`. -/
theorem ο0 {G : SimpleGraph (Fin 24)} {M : Finset (Fin 24)} (H : Hyp G M)
    (hz7 : (⟨7, by decide⟩ : Fin 24) ∈ M) :
    ∃ j, j < 2 ∧ ∃ G' M', Hyp G' M' ∧
      ∀ v : Fin 24, v ∈ M' ↔ 7 ≤ v.val ∧ (κ1.getD j 0).testBit (v.val - 7) = true := by
  obtain ⟨k, hk, j, hj, hfix⟩ := ξ9 H hz7
  refine ⟨j, hj, _, _, γ4 H k hk, ?_⟩
  intro v
  rw [Finset.mem_map_equiv, Equiv.symm_symm]
  by_cases hv : 7 ≤ v.val
  · have h7 : 7 ≤ (δ4 k hk v).val := by rw [θ, α5 k _ hv]; omega
    rw [Φ H.hM _ h7, θ, α5 k _ hv, Nat.add_sub_cancel_left,
      hfix (v.val - 7) (by omega)]
    simp [hv]
  · have hlo : δ4 k hk v = v := Fin.ext (by rw [θ, η6 k _ (by omega)])
    rw [hlo]
    constructor
    · intro h; exact absurd (H.hM _ h) hv
    · intro h; exact absurd h.1 hv

end P17Glue

namespace P17Glue

open Finset SimpleGraph OMA.R45

theorem ρ5 (m : Nat)
    (htm : ∀ v, v < 24 → (Tm m).testBit v = true → v < 4 ∨ (7 ≤ v ∧ m.testBit (v - 7) = true))
    (hrm : ∀ v, v < 24 → (Rm m).testBit v = true → 4 ≤ v ∧ ¬ (7 ≤ v ∧ m.testBit (v - 7) = true))
    {G : SimpleGraph (Fin 24)} {M : Finset (Fin 24)} (H : Hyp G M)
    (hrep : ∀ v : Fin 24, v ∈ M ↔ 7 ≤ v.val ∧ m.testBit (v.val - 7) = true)
    (hs : κ G 1 2 ∧ κ G 2 3 ∧ κ G 4 5 ∧ κ G 5 6)
    (d3 d4r d4k d5 : List Nat) (hd : ε0 m d3 d4r d4k d5 = true) {steps fuel fm : Nat}
    {chunks : List Nat}
    (cert : α2 12 12 4095 255 steps fuel (δ2 fm d3 d4r d4k d5) (γ9 d3 d4r d4k d5) chunks
      = true) : False := by
  apply υ6 m d3 d4r d4k d5 G H.hK H.hI H.h0 (ο5 H.hb) _ _ hs hd cert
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

def η7 : Nat := 0xc0000000000000000000000000000000000000000000000000000000000000018000070000a3168c5800062c00000008b1600019
def β5 : List Nat := [0x7,0xb,0xd,0x182,0x8082,0x400082,0x502,0x200102,0x4402,0x80402,0xc002,0x404002,0x280002,0x600002,0x184,0x8084,0x400084,0x504,0x200104,0x4404,0x80404,0xc004,0x404004,0x88004,0x280004,0x600004,0x400088,0x508,0x200108,0x4408,0x80408,0xc008,0x404008,0x88008,0x280008,0x600008]
def α7 : List Nat := []
def α8 : List Nat := []
def β6 : List Nat := [0x20008e,0x410e,0x40010e,0x40800e,0x200486,0x84086,0x204086,0x408106,0x480106,0x208406,0x408406,0x20048a,0x8408a,0x20408a,0x8410a,0x40810a,0x48010a,0x20840a,0x40840a,0x20048c,0x8408c,0x20408c,0x8410c,0x40810c,0x48010c]
def η0 : List Nat := [
0x5405400000300701101a00801b01700c01d00d01501401200902400a00f00e00b00401e03302203204a03503602104b02804004605705804302d03005103903b05c03200000100301101201000202402702a02b01f03203503604c03200001b01700c01e01502303206004603200000d01501201000202403803c04c01f00001504b03203c03200000102003302703300001b01700c01e00100301100d01201000201d02202304a06002702a02b04205303200001101501201000201e00300d01b01700c01d04b02b03003302204a03505b03f04205804b00001701e01d02404a02304a00000101a01700802400703203302004f02803300000100701a01700802404802702804b03203304f04b00001300400600a01201000201e01a01700801d00302204b03905d04104305b05703502304b00001a00800f01400902401201000201e00d00301b01700c01d04b04f04503505105b02d03f05804b00001001e01d02402002204804800001e01f02601e00001d01f02501d00001d01e024024,
0x4e04802e04605c04104305a02200001b00c00f01501a01700801d01201000201e00a00d00e00b00402404c03005804204504605705b02e03804d04d00001301000402400600a04e04802c02e04c01f04c00000100701a00800a00e00501e01b01700c01d00600d00f01501401200902402702805704304504905e05802c03803b03005105100000300100701101b01700c01d00f00d01501401200902403502102702803204004604c05803b02d03005104000001200201301000401e00605b05d04103200001101501a01700801d00e00b00401e00a04004605705c04304c00000301101201000202402102a02b04c02100001601901c01301000402402902f03104e06000001601901c01101201000202400303202902f03102002206003503602104c02a02000001b00c00f01501a01700801e01201000201d00a00d00e00b00402402305403c06004204504605f05303902d04d06000001301500601201000202401a01700801e00d00a00e00b00401d04804e04603703904c05f02d043,
0x2f01c01603303300001601c03401600001101501c03e00100701b01a01700802f02400a00e00c00504401e00d00f01401200902201d04803603c03d02302b05202702805004f02d03905e04204505901c00001101501b01700c02f02402b03005002b00001301201000202201d00d00e00b00403e04401e00600a01a01800902f02405502c02e05304205c03703905205200001601901c01301000403e02204401d02902f03105502f00001300404400600a01901201000203e01e00300d01601c02205d03703903a05b03f04205602903104804800000100701a01800902400600d00e00c00504401d02102702805202c02d05605600002201101500e00c00504401d01a01700802400a04802102b03005604f02e02100001c02204702200001902204404400001602203e03e00001601901c00301101301002401500e00b00401e00600a01a01800901d02003403a03d02206004002305104d02a02b01f]

theorem ο1 : ∀ v, v < 24 → (Tm 53643).testBit v = true → v < 4 ∨ (7 ≤ v ∧ (53643 : Nat).testBit (v - 7) = true) := by decide
theorem ο2 : ∀ v, v < 24 → (Rm 53643).testBit v = true → 4 ≤ v ∧ ¬ (7 ≤ v ∧ (53643 : Nat).testBit (v - 7) = true) := by decide
def ν5 : ε0 53643 β5 α7 α8 β6 = true := by decide +kernel
def ν6 : α2 12 12 4095 255 41 44 (δ2 η7 β5 α7 α8 β6) (γ9 β5 α7 α8 β6) η0 = true := by
  decide +kernel

def η8 : Nat := 0x8000000000000000000000000000000080000001813f000000000000000000000000000000000000000000000000000000040006026e0000000000000000000000000000000000000000000000000000000002040afc00000000000000000000000000000000000000000000000000000000000000280003fffffffffffffffffffffffffffffffffff
def β7 : List Nat := [0x7,0xd,0x604,0x2204,0x800404,0xa004,0x202004,0x18004,0x808004,0x110004,0x300004,0xa00004,0x608,0x2208,0x800408,0xa008,0x202008,0x18008,0x808008,0x110008,0x300008,0xa00008]
def α9 : List Nat := [0x4830,0x20830,0x40830,0x41030,0x401030,0x40d0,0x4150,0x40150,0x80150,0x400150,0x4850,0x20850,0x40850,0x400850,0x21090,0x41090,0x81090,0x24090,0x84090,0x4910,0x40910,0x400910,0x84110,0x480110,0x24810,0x420810,0x421010,0x481010,0x40e0,0x400e0,0x4160,0x40160,0x80160,0x420060,0x210a0,0x410a0,0x810a0,0x240a0,0x840a0,0x4920,0x40920,0x400920,0x84120,0x480120,0x24820,0x420820,0x421020,0x481020,0x210c0,0x410c0,0x810c0,0x240c0,0x840c0,0x4940,0x40940,0x400940,0x84140,0x480140,0x24840,0x420840,0x421040,0x481040]
def β0 : List Nat := [0x35,0x55,0x65,0x39,0x59,0x69,0x71,0x382,0x10182,0x800182,0x194,0x894,0x8094,0x10094,0x100094,0x400094,0x514,0x1114,0x20114,0x200114,0xc14,0x4414,0x40414,0x80414,0x2814,0x101014,0x22014,0x402014,0xc014,0x404014,0x28014,0x88014,0x50014,0x60014,0x140014,0x180014,0x600014,0x264,0x2a4,0x8a4,0x100a4,0x4000a4,0x8000a4,0x324,0x1124,0x20124,0x800124,0x400224,0xc24,0x4424,0x2824,0x80824,0x3024,0x5024,0x11024,0x101024,0x201024,0x6024,0x22024,0x402024,0xc024,0x14024,0x44024,0x804024,0x30024,0x50024,0xa0024,0x140024,0x180024,0x280024,0x880024,0x500024,0x600024,0xc00024,0x344,0x1144,0x800144,0xa44,0x20244,0x40244,0x400244,0x1844,0x8844,0x80844,0x3044,0x5044,0x11044,0x101044,0x201044,0x22044,0x402044,0xc044,0x804044,0x28044,0x220044,0x180044,0x880044,0x600044,0x384,0x10184,0x800184,0xa84,0x400284,0x8884,0x100884,0x500084,0xc00084,0x20304,0x1504,0x11104,0x201104,0x30104,0x60204,0x440204,0x1c04,0x80c04,0x5404,0x44404,0xc0404,0x3804,0x101804,0x88804,0x180804,0x7004,0x15004,0x111004,0x406004,0x222004,0x54004,0xc04004,0x70004,0xe0004,0x1c0004,0x540004,0xa80004,0x198,0x10098,0x100098,0x400098,0x518,0x20118,0xc18,0x4418,0x40418,0x80418,0x2818,0x101018,0x22018,0x402018,0xc018,0x28018,0xa0018,0x140018,0x180018,0x100a8,0x8000a8,0x1128,0x20128,0x800128,0xc28,0x4428,0x3028,0x11028,0x101028,0x201028,0x22028,0xc028,0x14028,0x404028,0x30028,0x50028,0xc0028,0x140028,0x880028,0x500028,0x600028,0x348,0x1148,0x800148,0xa48,0x20248,0x40248,0x400248,0x1848,0x8848,0x3048,0x5048,0x11048,0x101048,0x201048,0xc048,0x804048,0x28048,0x30048,0x880048,0x500048,0x388,0x10188,0x800188,0xa88,0x400288,0x100888,0x500088,0xc00088,0x708,0x20308,0x1508,0x800508,0x11108,0x201108,0x30108,0x220108,0x60208,0x440208,0x1c08,0x80c08,0x5408,0x44408,0x804408,0xc0408,0x3808,0x101808,0x180808,0x7008,0x15008,0x111008,0x406008,0x54008,0xc04008,0x70008,0xe0008,0x2a0008,0x1c0008,0x540008,0xe00008,0x1b0,0x8b0,0x1000b0,0x4000b0,0x530,0x1130,0x20130,0x4430,0x80430,0x3030,0x22030,0x402030,0x404030,0xa0030,0xc0030,0x280030,0x500030,0x600030,0x4000d0,0x1150,0x20150,0x1850,0x8850,0x80850,0x5050,0x101050,0x201050,0x402050,0xc050,0x404050,0x28050,0x88050,0x30050,0x180050,0x280050,0x600050,0x390,0x10190,0x800190,0xa90,0x400290,0x8890,0x100890,0x18090,0x808090,0x110090,0x500090,0xc00090,0x710,0x20310,0x1510,0x800510,0x11110,0x201110,0x30110,0x220110,0xa00110,0xe10,0x2a10,0x22210,0x402210,0x440210,0x1c10,0x80c10,0x5410,0x44410,0xc0410,0x880410,0x3810,0x101810,0xa810,0x88810,0x180810,0x7010,0x203010,0x15010,0x111010,0xe010,0x406010,0x2a010,0x222010,0x602010,0x1c010,0x80c010,0x444010,0xc04010,0x38010,0xa8010,0x888010,0xe0010,0x2a0010,0x1c0010,0x540010,0xa80010,0x700010,0x8e0,0x1160,0x20160,0x800160,0x400260,0x1860,0x80860,0x5060,0x11060,0x101060,0x201060,0xc060,0x404060,0x804060,0x30060,0x60060,0xa0060,0x880060,0x600060,0xc00060,0x3a0,0x101a0,0x8001a0,0xaa0,0x88a0,0x1008a0,0x180a0,0x8080a0,0x1100a0,0x5000a0,0xc000a0,0x720,0x20320,0x1520,0x800520,0x11120,0x201120,0x30120,0xa00120,0xe20,0x2a20,0x22220,0x402220,0x440220,0x1c20,0x80c20,0x5420,0x44420,0x804420,0xc0420,0x880420,0x3820,0x101820,0xa820,0x88820,0x180820,0x7020,0x203020,0x15020,0x111020,0x301020,0xe020,0x406020,0x2a020,0x222020,0x602020,0x80c020,0x54020,0x444020,0xc04020,0xa8020,0x888020,0x70020,0xe0020,0x2a0020,0x1c0020,0x540020,0xa80020,0xe00020,0x4002c0,0x88c0,0x1008c0,0x5000c0,0xc000c0,0x20340,0x1540,0x11140,0x201140,0x30140,0x22240,0x60240,0x440240,0x1c40,0x80c40,0xc0440,0x3840,0x101840,0xa840,0x88840,0x180840,0x7040,0x203040,0x15040,0x111040,0x301040,0x2a040,0x80c040,0x444040,0xc04040,0x38040,0xa8040,0x888040,0x70040,0xe0040,0x2a0040,0x540040,0xa80040,0xe00040]
def β8 : List Nat := [0x810206,0x821c,0x80021c,0x80081c,0x901c,0x80201c,0x212c,0x812c,0x822c,0x1022c,0x20022c,0x80022c,0x242c,0x20042c,0x20082c,0x80082c,0x10202c,0x80202c,0x20802c,0x20cc,0x800cc,0x2000cc,0x214c,0x814c,0x244c,0x844c,0x20044c,0x1204c,0x80204c,0x20404c,0x20804c,0x21004c,0x81004c,0x248c,0x2048c,0x20048c,0x2108c,0x4108c,0x8108c,0x4208c,0x8208c,0x2408c,0x8408c,0x20408c,0x490c,0x40090c,0x8210c,0x10210c,0x8410c,0x10410c,0x10810c,0x40810c,0x48010c,0x920c,0x80120c,0x8420c,0x10420c,0x20420c,0x10820c,0x20820c,0x9020c,0x21020c,0x81020c,0x90020c,0x1240c,0x10240c,0x10840c,0x20840c,0x40840c,0x21040c,0x41040c,0x42040c,0x2480c,0x20480c,0x21080c,0x81080c,0x42080c,0x82080c,0x84080c,0x42100c,0x82100c,0x9200c,0x81200c,0x90200c,0x12400c,0x49000c,0x92000c,0x82034,0x210034,0x810034,0x204054,0x408054,0x90054,0x210054,0x810054,0x900054,0x82114,0x102114,0x108114,0x9214,0x81214,0x801214,0x104214,0x204214,0x108214,0x208214,0x210214,0x810214,0x900214,0x12414,0x102414,0x108414,0x208414,0x408414,0x210414,0x120414,0x204814,0x210814,0x410814,0x810814,0x840814,0x49014,0x409014,0x821014,0x92014,0x812014,0x842014,0x902014,0x248014,0x920014,0x2164,0x8264,0x800264,0x2464,0x8464,0x10464,0x12064,0x820064,0x24a4,0x204a4,0x2004a4,0x42124,0x82124,0x102124,0x48124,0x108124,0x408124,0x9224,0x81224,0x801224,0x104224,0x204224,0x108224,0x208224,0x90224,0x210224,0x810224,0x900224,0x12424,0x102424,0x108424,0x208424,0x408424,0x210424,0x410424,0x120424,0x420424,0x210824,0x410824,0x810824,0x820824,0x240824,0x840824,0x49024,0x821024,0x812024,0x842024,0x902024,0x248024,0x24c4,0x204c4,0x2004c4,0x420c4,0x820c4,0x2040c4,0x2400c4,0x42144,0x82144,0x102144,0x104144,0x48144,0x108144,0x408144,0x204244,0x108244,0x208244,0x210244,0x810244,0x900244,0x12444,0x102444,0x108444,0x208444,0x408444,0x210444,0x410444,0x120444,0x420444,0x204844,0x210844,0x810844,0x820844,0x92044,0x812044,0x842044,0x902044,0x248044,0x920044,0x80238,0x200438,0x810058,0x900058,0x42118,0x9218,0x801218,0x108218,0x208218,0x210218,0x810218,0x900218,0x12418,0x102418,0x108418,0x208418,0x408418,0x210418,0x410418,0x204818,0x210818,0x810818,0x240818,0x840818,0x49018,0x812018,0x842018,0x902018,0x248018,0x920018,0x8268,0x800268,0x802068,0x900068,0x24a8,0x2004a8,0x2040a8,0x2400a8,0x42128,0x82128,0x102128,0x48128,0x108128,0x9228,0x801228,0x108228,0x208228,0x210228,0x810228,0x900228,0x12428,0x102428,0x108428,0x208428,0x210428,0x120428,0x210828,0x810828,0x820828,0x240828,0x49028,0x821028,0x812028,0x842028,0x902028,0x124028,0x248028,0x24c8,0x204c8,0x2004c8,0x420c8,0x820c8,0x2040c8,0x2400c8,0x102148,0x104148,0x108148,0x408148,0x104248,0x204248,0x108248,0x208248,0x210248,0x810248,0x900248,0x12448,0x102448,0x108448,0x208448,0x408448,0x210448,0x210848,0x810848,0x820848,0x240848,0x92048,0x812048,0x902048,0x248048,0x920048,0x2004b0,0x108130,0x801230,0x104230,0x204230,0x108230,0x208230,0x90230,0x210230,0x810230,0x900230,0x12430,0x102430,0x208430,0x408430,0x210430,0x120430,0x210830,0x812030,0x842030,0x902030,0x920030,0x24d0,0x420d0,0x102150,0x108150,0x104250,0x108250,0x208250,0x210250,0x810250,0x900250,0x12450,0x102450,0x108450,0x208450,0x408450,0x210450,0x410450,0x210850,0x810850,0x840850,0x92050,0x812050,0x902050,0x248050,0x920050,0x24e0,0x2004e0,0x102160,0x108160,0x408160,0x108260,0x810260,0x900260,0x12460,0x102460,0x108460,0x208460,0x408460,0x210460,0x410460,0x120460,0x812060,0x842060,0x902060,0x248060]
def η1 : List Nat := [
0x42a2132420d842a0000a40a50a500006b04407606f04806105d00c0fe1022a444900005b0530472ab2b04462b000006e06b0080fc44744700006100c06605d02f07406f0332232250df23600009b09d09d00006b00807406e0320da0de0d20d200007606f0480f40af0af00001501400f08607f05528025244223300006b00807403206e02f0fc1000d22020d200004f00705400f05b05304704804300b2182332360d521800004600a04b02104705705202022d23520542344800006e00807606b0440470ce0da0dc20544700000c02f07406f0331f31f40df2aa00003702f02a02600c07406f0332a52a31012a500004700a04e04603b03c03900800e00c00503d03800b2aa2ab0fb2a20f60a40a62ab00004b0210470570520202af25343a44600000704d07406e0321ef1fb0de44500000c02f07406f0332012020df44400007406f03304e04d04203003702f03d03800b00300202602500106505e0270f329626d2720e809b09d2122131ee4090af00008a08b0b00b000008908a0af089,
0x44f00005505201308d08c08b08e08608207f02b05843944e42c44b1061073be3fd0c23be00003407107001c03503201a1f823c0dd44e00001202306206405e01f08c08b08d08202708607b0510580bc0be0bf3cb1063a73a80c244d00001202302201f00d08202708607b05105805402a44b0bc0be3a23a73a81e41e400001501405405300f28044c2332ad23300007406e07d02903000308d08c08e00c02f07206d02003503201a07107001c02401202302201f00d08202708607b05105805402a1004292a110920120243c0dd23c20a3bd44b0bc0be3a23a73a81e444c00008202b08607f0550583b63b80c244b00001202306206405e01f0bc0be0bf3a544a00008d08c08b08e07b07f0121061073bc3bd0bc3bd00001a01703c03900803f03b0190a10d80d922f0a100006b07406e03204b03604e04d04207206d02000907704f06c06a00208607b05108d08c08e00708202908407d03c02602500107507103f01a0170082ab2b00fc1002a52bb2be43c0a526409b21c21640b1091ef429,
0x8e08208605844d32110610839f3a00c23a000008605508403e06905b05a04e08207f00900300601204904401102b0280130b004d05808d08a08e0590520313dd3dc0c20c31eb3fd3db2c90bb1b61b33210b10b24502f13032cf1450b810539132100002b01306505f0280b00622ff32131f3033080b532100007c08207d0290b007e07b00d00f00e00a0b330e35817531f00002b01306505f0280b006238a3080b532000008e08c08a08d04c06508208708506810510331f32032118932100002d05805705101f08c08a08d0b60b832b35b1032ff00007e07b00d00c02d05805705101f08c08a08d3c91b42c94502ff0b60b832b35b1032c900000603002f00300200103102e0040b116e14d16537745000002d05805001e03708e08c08a08d02503102e00405705101f0062c90b60b835414310510312b37732b0b12c90000120110b002b02801308d08a08e44f2ff0b22c938a1052c900004c04506505e08207b0270b00870850682ff3003011892ff00000607c08207b0270b00b10b3301,
0x1ac15e10433a34016844e2e53731731ac00007d02908207f02b05405300f05505201342942c2ad44e43915e00002708c08a08d08607b05106906401f02308207f02b02406305e01802c02a01b07406f03332e1033600b935c0b439815e35a2870f345145100007c08108706405f0200b00b30b70ba30645200002708d08605107e07b00d06906405e01f02305408c08a08e05505201308207f02b32e1033603580b935c0b439815a10443942c44e45100006505f02b02801306238f38a0b518900008207b06505e02708732e32d0ba14500007406e08207d02902f02403503201a10042920220a0dd39f00002d0580520200b000607c05701f08607b05108c08a08d0b60b83050b10b335b32f10332100007d02907b02708207f02b05405300f03002f00307807006207406f03308608305904e04204d03603402307c08108706402008c08d08b08e06505f02805505201305810942941f42c2ad2522a123f0f342f29644e1fb23d3a00bd0c10c43d210610844a3f73f30c23a000008c08d08b,
0x7403000308207b02708c08a08e02f07107001c03503201a0b10b21891cf0e62a141f10444c20223c0dd1cf00008c08a08e07107001c03501a08607f05502f05405300f07406e03215e10444c23c44e0dd4422022ad1001cf00008207f02b07c0810873403be0bd0c10c445244c00008207f02b08c08b08e44d44b3fd1073be00002d05807406f03305405300f08c08b08d05001e05705202008607b0510060050030c00c21ac44d2330f33be2ad44c44e44b1063c73d13ce1cf1ac00007c08706405f02008b02500601208c08a08d07d02908207f02b00900700207806207107001c0130100040b003503201a0360340230bd0c43d210619d3214524510b10b21891ac10333a34016823f23c2e40dd44a23d1ac00006f07401501402a03000308607f05508207b02705300f05400c08c08a08e02f0220b008307e0330361ac0f30e62801a52a144237441f2ad15a20110420239f2c733e1601ac00004e04d03708c08a08e07d02908202b00900700203102e0040b008407f03e04203a030296,
0x2802330bd0c10c44521ac0e63a02a10c241f3212020dd23c2e50b10b21893401043a000008207b02708c08a08e32e3881042e500008d08c08e00f08207d0291092524291ac00007206d02007408607f05503000305405300f02f03503201a07107001c08207b02708c08a08e43c0e64422a12ad41f39f2020dd23c1ac3a032e3881043a000000601208207f02b08c08a08e0b10b23203401043a000002d05800601205705202008607f05508c08a08d0b60b82ff0b10b23633421031ac00007302807206d02002d05808207b02703002f0030743a043e43c1ac1cf0b60b82c741f15e2a10e61cf00007107001c03501a02f06e03207405405300f05505201332d23c0dd2021000e62ad44e4392c700007c08108700601205705202008607f05508c08a08d3be0bd0c10c44524510b10b236334210332d00008607b05705101f08c08a08d32f35b10345100006401f08c08a08d06505e02707807006208207f02b07c0810871cf4510b70ba35c10332d23f42c3be0bd0c10c44521cf000006012,
0x4902b23f23c42841e0dd2b02a123d1022520f329729644e2d00bb0bd3a744d1063ce3cd3dc0c31eb3fc2c92c900008b08e05505206906402008108407f03e05b05a04e00908c08a08d02b02801305f0b00622333f21083cf3d00c33d20c13dc1eb2c91b642a14510331f3032d00b52d000000601202b0280130b00b10b230342a00002306206405f02008c08b08d0be0bf44a3d210623300002d05805705208c08d08b08e06405f07206d02006208701301000408607b05106c06a0020c00c21cf3d11061083f53f60bf0c43e03a81cb3f600000607c05701f08607b05108c08b08d0bb0bd3ca3a81061cf00006f03300f07406e06506002906605d02f06803503201a04c04902b07507103f04e04d04203c2970f32521004282251fd0dd42b2422be0d12bc00008002408508104b04a0430162b72bc0f92b700007604804a04301601b06806604d06f03301501400f07c08108707403000305807b02702f03503201a07107001c00601208207f02b08c08a08e42a1024490f92b11cf2970f3,
0x7406e03204a04301601a04e04d04207507103f03c2ac2b11000f90cf2be2420d145800002d05808c08d08a08e05705206405f02005405300f08706506002908607f0550780700620b60b82bc36310310538c38d2ad0b50ba42834223f45700000607c0b10b34512bc00002801308b08e07c02708c08a08d08607b05106905e01f02308207f02b0b008108706405f0202c92bc45445542a3f21084560b332e1033600b935c0b43150c10c43d22c900002b0280130b008d08a08e02306206405f0201893031050b40b536445600001202306205e01f06405f02008d08b08e0bc0be0bf3cb3f510845500000607c08d08a08e0bb0bd44f3fc18910545400007403307606f04803d03800b04e04d0421011020f62be45300007f02b08207b0270b001244d2d03153010b23fc00008108706405f0200b70ba3642d000007806207107001c06002906505e03503201a03002f00303603402307604800f07406f03306806604d04200607c08c08b08d08605108207b02708407f03e06905b05a04e04c,
0xb82c72c700008207b02707403002f00315e41f0e62a10e600002d05805702007d02907b02708207f02b08c08d08a08e05405300f03002f00307807006205505201308608305908701203603402306405e01f1094583f64560b60b84572bc2b736342941f42c1031052ad2a123f32238b42f0ba0b223d32c32200002d05805702007d02907b02708207f02b08d08b08e05405300f03002f0030780700620550520130860830590360340230c00c23f61cf2b73d142941f42c1082ad2a123f3f342f23323d3f600002801308b08e07c07b02708c08a08d08207f02b0b008108706405f0204544593f242a4561080b332e10345a3150c10c43d245600002306206405e01f0b40b535c45a00001202306206405e01f06505f02808d08b08e0bc0be0bf3cb3f710845900006e00807606b0440fc0fe2b03a000000900707704f06c06a00202602500106105d00e00c00507206d02008d08c08e2a50a526409b0a621c2160a12134532a42a23a02b743c1094574583f62c92c900001400f01c01b015,
0xdd45b00006e00807606b04404b02105b05304704600a00900708708506807704f06c06a00206105d00e00c00502600107302807206d02d05805202008b08d02508c08a08e0130100040b001206205705101f08207f02b07107001c03603402303503201a0ee0f028328427a3a02a50a52c926409b0a629a21c2164530a12a42a221332243e43c2b72c70e64580c00c21cf3d132110619d4571891044540b245b2e40bc0bf3a445234023c23d0dd28300000900700208207d02907916833a2d012d45b00008207b02707807006208714532e23f4520bf0c444b45400001501400f03603402307406e0322ac2b61002c700000607c07b02708207f02b08c08b08e0e62c74574580bb0bd44d3a73fd10745800000607c07b02708d08c08a08e08207f02b0b10b332e10310445a39845700008a08e01202307807006206401f06505e02708c08b08d1891043f60b242a44c0bc0be0bf23f3cb3a610645800008207b02707807006206505f0280b008714532e23f0ba3be3080c43f600002d0580b6,
0x1534033a23c1682f434d0e70ea28532200008c08d08a08e08207d02901301000400900700210310533a3761680e600008108d08a08e01000402b02801306c06a00202c02a01b07206d02003502e01603703602d0b72d010537638a1692b338e0f82ba45800002b02801345a3611dd00000607c08207b08a00504c04504704600a07306e02907806a05806906505e0270b008c08b08d0b10b332e10311345a35e35d0b917636b1271dd1120c20c30910920943a62cc1062cc00003503201a01700802f0dd0d81f42f400000109b09d1ee1ee00007806906a04f07707505a03d03800b00c24c21c24a0af09b09c0d41f312000000c02f00503302e00b03503201a06a07105501105605001708607b0510b008007c0191f31f41130d30dd1121200910920942f22f43024551dd1dd00008c08d08a08e07807006208207f02b08708506810310514518923f44942c2c12c700008202708607b0510b008c08a08d06906505f02832e3021030b936645400007107001c03603402303503201a23c23d,
0x7c2b32b942942c2ad23f45b3224580bb0bd3fc45c00023342a45800002d05805702008d08b08e0550520130c00c21cf3d12331083f332200003502e04a04301604d0f80f925d0ad00006a2a528345309b1f12a500006e06b00800f0a40a54530fc0a70ab2520ad45300003702f02602b01306505f02807001c07507103f06903c03900804804303d03800b04e04d0421ee0a44534580e63222c92722f436136623c2420b90d92a50e90e82962a500001401c01500c06e00807606b04404a04303d03800b05405300f04b04702104d07706a04f05201303502e01608607f02c02a01b08708506808207d02902d05800700200906502705d05701e0550500110b008d08b08e01206206405e01f24e2802851f30fc0fe0eb0d42ad2af25d21c38b0f842d2b325e2c145636c0c00c216815009141e1160923e92f21080bc0bf3cb2a500003300b03502e01602a02600c01c01b01502b0280130e70ea2702853612c900007f02b08207d02907107000900700201301000403300b03502e01601c01b,
0xad2b92b342c45d00008d08a08e02b02801310538a45c45c00007706a04f0a429c09b21c0e800008108702c02a01b03502e04a04301603703602d06806604d06405f0200e60f70b70ba2b30f80f92ba2bf38d45c00002b02801307706902a06505e08207b02708808707845d0a40a50a70f70f60e90f545c36124c25541e41f2c245d00004804303d03800b04e04d0420e90e82960e900002b02801305805402c02a01b04a0430160f536128828745c0eb0ad45c00001400f01c01b01501a0170082802850ec0f500003300b03502e01602c02a01c01b01502b0280130e70ea2872853610f600003302e04804303d03800b04e04d0420f50f70f62be0f700007706a06e00807606b04405304f00707507103f03d03800b09b21c1f10ee0f026629c2a02b845c0f645d00003502e04a04301604e04d04204703c01a07507103f0f80f92be2530d10cf2422a000006c00207704f08807906a08607b05129c29f2a042029c00002c02a01b08808007107d02908207f02b05405300f078070062006,
0x2c138d2c700003702f02600c02801307b02707107007606b04401c01504a04301608502c02a01b08207f02b2d045a0f60e91dd4532722f424e36135f23c0fe2850eb0ad25e2b342c1dd00003702f02602801307001c01504a04301608808007102c02a01b08207f02b1dd2722f436123c2850eb0ad2b92b342c1dd00004204103702c02a01b08207b02703c03900804a0430160880800710a50f50a71dd25529528741f0ed0eb2b92a01dd00007706a06e00807606b04404f00708808007102c02a01b07f08207d02907807006205405300f08c08a08d02b0280130b009b1ee1f121c2830ee0f02662a02b92b342c42923f45b2ad32214510345a3fc23330345e00000607c0bb0bd3fc3fc0000120b245d2a500006a0a40e809b1ee1f12830e800001400f01c01b01503503201a04a04301607507103f04e04d04203c0f72ac2b10cf0ff0f92422be0d10cf00003702f02602801307001c01504a04301608808007102c02a01b08207f02b2a50e80f745c45d1ee2c92722f40e936123c2850eb,
0x8207f02b0860830590342d045a0f60e92c70eb0ad2b12b338a45445327224e36135f0fc0fe25e2ad25d42c42f1f845400006a00706e06b00809b1ee1f11ef0ee2a500004a04301608808007107f02b08207b02707807006202302101402a02600c0f60e92c70eb0ad2b942c41f23f2344542700a50a745400002b06505f07006907306d0280780580550520130b03613661f90b93671644560c245423330445400000607c0bb0bd45445400005101f0570520200b00062fd3050bb45e00002c02a01c01b01502b0280132872853612c700008c08d08a08e07b02707006208108207f02b08808707810310514532e23f0b70ba2c745f42c1892c245f00008c08d08a08e07b02707006207706908108207f02b0880870780e80f70cf2a545e1dd10310514532e23f24c0b70ba2c745f42c1892c21dd00005805402c02a01b08607f05504a04301608708506806405f0202b42b342d0f92b72c138d45f00005805402a02600c08607f05507606b04408708506806405f0202c72b42a342d0fe2b7,
0x6806604d03703602003901108104203a03007806207002302101400f06505f02805601806301706706404003502e01607406e03201c01503f01b08808007100607c08202b0b002d05805705101f08c08b08d03b08407f03e10310538a3762b42a32b316516938b0f80f90fa0b92be2bf2ba25238d37d0b717334023f23c23423233541b31d0cb42e0a70e90ea0f22851411382921ed0bb0bd44d3150c00c23a41061923dc0e900001302d03702a08d08b08e07406d03108307e0330b006405f0200880870782334582db0c01c41be10830a3133d21ed1ed00002f04a04301608307e03301b0ad1f40eb33e1380e900003302e00b0e70e90e700001400f01c01b01503503201a01700800c02f03302e00b2ac2b10ff0fa0a524e24f0e724f00008c08d08a08e08207b02706206101400f01c01b01508706505f02801a01700802a02600c45410310545f32e2b22ac2b10ba38f0fa2a345400004a04301601c01502c02a01b03702f02600c02801307b02706e00807606b04408505405300f04d,
0x6b00809b1ee1f12130ee0a127900006a06e00807606b04404704600a27b0e709b1ee1f10ee0f027a26e00000c00500f00a01b01900e01a01700826e27927b0ec27b00006a00207001207506c03a03d03800b01301000400a00900600500301b01900e01a01700821622a22b09b0d40a40f724f41722721e22e0d822e00001204a04301602c02a01b02b02801308808007108207b0271dd2182a50a40f74540b224f0e70e92d00f62c70eb0ad2b338a22c4530a50a72b941f22c00002a02600c01301501400f08808007107f02b08207b02707006c07306d02824e27036128022c2b942c41f1f915336722c00006e00807606b04405405304b04704d02b02801308607f05500f00e00a08504804300b08207d02902101d00700905705101f0fc0fe2ad2af25d44842f42142d22c25e0d536c21715041c22c00002302101403405705101f08608305900908508207d0292341f841c42f15025e36c42f00008a08e01000405402600c02c02a00300106c06a00205505201304a04301a00806904e,
0x7505a03d03800b23a21b24a0d423a00000601208d08a08e02b02801305805402600c02c02a01b04a04401a01700804b0470210b10b222c22b10538a2790a40f72b42a32b30fd0fa2af22a22b0002a527927900000f0a40e725225d0a70ab22a00007706a04f42f09c0ae21c25d00002500100c03702f02603302e00b2131f32240d342f00005705001e02d02501d09c41a2190ae00004a04301602c01b02a02b02801301501406e00807606b04405405300f04b04702104d05505001102602500100c02f03302e00b2d00ae2182a50a40e70f60f72c70eb0ad2b345338a24e27036128022b0fc0fe2ad2af25d42f4192131f31f40d322b00007503f08808007103c03900805405300f07f05508607b05107006c07306d0282b82b90fb2ad42d4201f915336722b00004a04301607507103f02c02a01b03c03900803d03800b0260250010e80f72790e70f62c70eb0ad4532f42422390d90d42130ae00001a01707507103f03c0390080a50a74530f50ec0ae2b80fb45300006a02602500106e,
0x6207107001c01501400f08c08a08d07e00d08607b05101b01900e06906305e0182790a40e70f723a45324e27042f22a09c2b32542190ea2270b30fc2ad41923f23c2f42321dd10332832f1770b932a22700006505e02706902d05808607f0b005505201308708d08b08e06405f02045a35e0b90e92330fb0c00c23163f30c41083d21dd00001308207f02b0b008d08b08e08706505f0283f23151080c43d30fb00006e06b03c03900807507103f0fc0fb2b80fc00006502801202306405f02007807006208c08b08d05505001105705101f06906105405822745a2d03660b90e94540bc0be0bf2333d223f1064193a42b50c245922700005505202b0280130b00583043030c245400000607c08605108207b0270b00580bb0bd3023010c20e900008c08d08a08e02b02801302306906105406405e01f05505001107807006210310538a1890b40b52b532c41923f22700001b0a522a25445345300004a04401a01700804b04702105405300f0fd0fa2af2ad22a22a00005402a05804f025077,
0x2520a727035e35f0b90e94550ab0ad0eb35d28529217612036b2cc4483bf09111209c0d51f322c00001301000408d08b08e3bf3e01083bf00007001c07507103f05001105505201303e0380102f423c2424194224182cc2cc00003502e01607406e0320880800710ea0f22920ab0000a70ab0a700006a06e00807606b04409b1ee1f12a50ee0f02a04610000a40e82a546000005400f02c02a01b07706a04f06e00807606b04408808007105b05304708207f02b07807006200607c2ad2b314109b1ee1f12a521c2830ee0f02b928442c23f45b3220fc0bb0bd44f14100002801308207f02b0b008d08b08e08108706405f0202333f23151080c10c43d20fc00000f01b01a01700802a02600c08207b0270e72522540ec27035f14114100001a0170080fa0fc0fa00001b03502e04a04301608207f02b07806207107001c0230210142540ea0eb45342c23f23c1dd2f423414100008808007108507606b0442b925e0fe45300002600c02c02a02d02501d03502e01607c054053055050011078,
0xc22cc3063f40bf0c410744b2cc00000607c07b05108c08b08e08607f0550bb0bd3a844d1073fe2cc00007f02b08207b02701234032e0b236b00008d08c08a08e02810310434a34a00002f00c03302e00b09c1f41f30d30fd00007906a08808007103502e01602f21d24309c0d61f412000005201308207f02b05505001107c07a00542225d42c41922146000008d08c08e07906a08808007101b03502e04a04301604d10922e45621d24309b0d70d60a40e70f70ca2540ea0eb1fb45600002a02606105d00c07706a04f06e00807606b04408808007105b04707f02b08207d02907807006205405300f4600f722c2a32a424e09b1ee1f12a527946121c2830ee0f00cf4562b928442c42923f45b2ad32245600000c0e70a524e24e00001405405307c08c08a08d04401703502e04b02106806604e04d04200f02a02606505e08207b06904a01604c04502701c01b01508808007104704600a07306e02906a04804300b00c0fa2ac2ad22b22722c0b332e10345a1410fd0f82af2bf2be4610e7,
0x32f34a00006505f02808607f05506934a2d03663420b934a00008c08a08d00602b02801308105505001100c07a04003d02208207b02703a10344c2270b138a3bb0b746432412f13133c4361523bb00005b05404904401104003d02207a03a08207b02714713a32333c13115243646400008605508403e06905b03a04904401100300200100607c08207f02b0b008d08c08b08e02d01f3423410b91471523231650914630bb0bd1a42c83151061070c03bb3bb00002306206405e01f08c08b08d01507e07b00d0be0bf3cb1061a43a31a400005f05c0130100040b00622e62e40bf46300003c03900807507103f2f40d924246200007e07b00d08607f05505414132834213a22700002c02a01b00f2392032f423900008108705705106405e05406102201f00d0b70ba32b32c13a20832614100001202306206405e01506102201f00d0b20b40b545a32c13720832644c00008108701207c45734a36b0b70ba2cc44c3be0b20bd3f63f600002d05806405f0b005705202006208708c08b08e0c0,
0x4e04603b03e03801008c08b08e3381681360914630bb0bd44d2eb1da1de3b23e31073b200007103f06c03a07707505a03502e04a04301605705101f04d04b0362b82a82c00f80f94352bb3f600008607b05108207d0290583a83b20c23b200002801308706506002900900700204704c02b07c0490430100b004636b3300ba33816813609133f4630bd44d44b2eb19346200001208c08a08d0b245a1451033bb00007806605d02f06405f02003201a07103502e04a04301604d04b03621122543b0dd20b0f80f92bb34a00005f05c06206905406105d01301000401c01503502e04301602600c04e04d04202c02a01b03807606b07306d02804b02108708506807005705202007706c06a00202d02501d04704a04401707507103f0120a40e74310f72b22b52a44300fa2850f50ea0eb0e12702962b30e22b80fe43e2af2c11f943a1fe4601200fd2163f642f2192394622050db2423bb34a0b245a1fe00000607c06505e02708207f02b06908c08a08e08607b05134a0b10b335e3980b9104,
0x202960e42a32a415e43b2b734800006a00607c08c08a08e05501305705202001501400f07406f03308207f02b04e04d04202a02600c0392000f734a3bb3f64603b23480b10b314510420943943a2802b70f33982962a30e420900006906105805402a06405f02008207f02b2b52b443b3982b720900008c08a08e08207f02b2d03fc34810414534020934800006206101c01b01506405f02003502e0160360340232b22b143b0f82b63b200002b02801301501400f02a02600c07406f03303904e04d04234838a2802a30f30e429634800007002b0280550520130b008c08a08e06902508207d02900900700220945b44e2334583613483622cf1040b919d33a46316820900002d0583fc0c00c21cf3fc00001501400f07406f03328044e0f344e00008c08a08d00607006908708207d02900900700207c0130100040b01031450b146220945b3b20b90ba33a1680914600bd2e423346000008605508207f02b0b005844d3163150c246000006506002900900700200607c0490430b004700a,
0x2000000130100040e74300f546000000607c0b10b30e80e800005304705b05a04e03c0390084602842980ed28400004a01707606b04407107001c07706a04f0130100040ef0f028b26a43046000005405300f02101d00707206b05705001e07706a04f0a429c1ee0d20a62ad29d43443326a4340003480e80e800002f01301000403502e01601c01b0151ee1f40e74300ea28520900006405f05705202006906105443b43a2b534800002c02a01b03703602d03502e0162b70e82b32ba0f80e800007f02b08207d02905405300f05505201303407406f03308807906a07107001c08605107e07b00d06901b01900e06305e01842c4292ad4390f51f80e70f326b28b3603580b917735a0e800007704f08807906c06a00206e00807606b04405b04707406f03305505201306906105802a05405300f06405f02008207d02926e4561fe09b1ee1f12a521c21d2162830ee0f02792840a12090e80cf0f73f63480f30f54392b52b42ad43b4292b72a500004e04d04203902a02606105d00c06405f,
0xf72802852a40eb0f10e12aa2960ce0e22b810100000701a01703c03906e06b00807507103f09b1ee1ef0ec0ed0ee2911ef00003206e06b00805d02f07604807406f03302101d00706806604d06405f0200de0da2251600f729c1020d210129d2bf43b43b00002306902d05806506405f02008c08b08d02505705101f01000400707706a04f02b02807d02908207b02705405300f04b04702100905501303405905203102f00303603007606b04407406e0320b006c4342092843482b70e83fc46046623d2334543030b90c00c23663643d110619d3a42e43e016b16c2ba38a42941f2ad2af1b64391f843f2a11601b70fe30f1b916000002c02a01b03703602d03502e0162b32ba0f82ba00008202b08607f05505805402a42c42d2b446600008807906a07107001c08605107e07b00d06906305e01802b02801308207d02901b04b04702104a04301626b28b3603580b935a46238a4291582af0f946500002600c02c02a01b0172a32b30e346200001a01706e06b00807107001c0ec0ee28b,
0x5304f0070a40a60fa0a82ae29e0ac43a2662ae00007403206e06b00806605d02f02101d05705202005304f00710109b1ee1ef0de0da2253bb43b0f70a60fa0a829e29d0ac43a26643b00004f02101d00743b4340a61f00fa34829d43b00007b02707f08207d03602305405300f04b04702105504a04301603405905203107406f03303002f00308807906a07606b04408c08a08d00602b02801300906c07306e0292843482b72ba41f42c42923d2ad2af4390f90f51f843f0f32a126b0fe43b1031450b138a15015333943b00002b02801300903008207d02905905203104f05406907606f04804e04d04205b07c04a0160490430100b001c01b01503408307e03308c08b08d43b0e82d038a46515015133a36837111111c0b91580910e04632471260bd1da2ed2eb1e244a1963da10643b00004700a04e04603b0830320b008407d03c04d1da1de3103b419a1da00005f05c01301000401400f01c01b01506105d00c04a04303503201a01604e04d04206b03807507103f0a40e7431430460,
0x6506002908733a3380ba33800008d08c08b08e08607b05108207f02b0581061073ce3fd0c219a00002306206405e01f08c08b08d0be0bf44a3cb1063da00008202b05807f0550b008607b05105b05304708c08b08d3150c23163ce17d1064650e800002d0580690570520200650600290250090070020130100040b02334584540c00c20b93d133819d1682e445800007e07b00d0490430100b000f00e00a04e04603b08407d03c44a3a32eb1d91de3b446500005501305905203104a01707606b04407107001c43943f2004450ef0f028b43400005405300f04b04702105501304301600c05905203106f04804a01707606b04407107001c2ad2af4390f90f520033944420143f0e04450ef0f028b33900007606b04407507103f03904e04d04207406f03308807906a08607b05106c00907306e0290fe0e52b80e42960f326b43715315033933900002101d05705202005304f0070a41ee0a60fa0a829e29d0ac43a2661f00003b20a42ae1ee2ae0000f73b23b2000023021014057052020,
0x942ae00004f0010550500110b016a33811110d2f227f00005304f02101d00900700205705101f0b016b16a1682fd16a00008504608007c01904a04401727f27d0ef27d00005f05c01301000406105d00c01401c01b01503503201a04a04301606e00807606b04400f04d07406f0332ae1f00f74571ee0e74314301012a42802850fa0f10eb2aa0da0dc2031fb0df1f000003206603702f02601308a06105d00c06505f02804804e04204d04b03600607c00900700208807906a06e00807606b04407406f03308d08c08b08e08207f02b02d05805705101f28446034809b1ef2b72ba0de0da2252243bb43b45738a1041453390fa2a420143d0e02472454580bb0bd3da33816809116026b0ee0f04450f329c1061073fd0c00c23ca45700008202707e07b00d02d05802a05705101f3a73a30c00c21a53ca29c00008202707e07b00d08108705802a02605b0530470670640400550500110b007506c03a00c07206f02219a0e83a73a34650b70ba0c21d317d3432f217414e33d16000008207d,
0x11123d0c23aa0a100006e00802d02500106405f02001d07807006207206b01e0a14600da1f626709b10d3ac45734510f28e3550a100002a02600c1ee2700e728400002d02501d06a06e00807606b04406806604d00107406f03346026709b1f12a50ee0f00a129710d0f33450f50a100003206e06b00800e00c00507604804e04d04203d03800b00102d02501d06101507807006606203407406f0330de0da2200e02470d410d1f620946026745734528628e28d0f31f600001105505201302a02606105d00c05405300f0650600293454392a32a42ad39434500004a01707606b04904401107107001c0ef0f035128b1f200000504604a01707606b04407503f07107001c1f21f60ef0f029128b4581f600005304f00900700208607b05107c16b1684543600b343b00000900700214533816833900008c08a08d00108403e08607f05504904401105b05a04e10310d3733743511874580000130100040b000607c08202708c08a08d07e07b00d00e00c0050912e40b10b332e10335816f092,
0x4301012802852a50f128c2de00008d08c08a08e06105d00c01301000401501400f06506008207d0290871091042de3ac1ee2840e727127b43028036a36c0ba3ac00007c02b02801305805402a02600c3ac0b338a2b42a32ba4623ac00002802b02d05800608607f0b008207b02706905501308c08b08e07406e03204f05705202003603402328a31538a3980c00c20b12b731635f0b90a13f31073ac27b26e0e70de1f609b1113ab44b23d3ac00005705202002d02501d46043a2673ac00006906105405300f0650600292b52ad3940a100008108702801308207f00608c08b08e02b0b006405f0580690610540570520200c10c445228a38a3980b12b70a11072de3f50c22b53f42de00005805402600c02c02a01608207f02b01c01b0152b42a32b32ba4621ee2840e70e137228528a00005701e05505001102402301c46243343228a46200008605108207b02706907706a07406e03206402006505f02804f03603402305805505201336035f0b916c2840a127b26e0e70de1f609b3ac3ae,
0x600290b006505f0280093743720b91112673450c40f12a32a442841e2ad4680c230d3f71b60f100005400f05802806506002904f00705b05304701301000404c04902b0b000904e04603b08607b05108407f03e04203704103f02c03503201a04401704a0430160880800710fa2ad4680c230330d1cc1e13e03141b61794203732952900f10ef4463a00f92b90f100005505201308d08b08e3d03f310846800006a0880800711f14612832b946700008202b07f0b008d08b08e0250130100043152d410819d3e034500008207f02b02c02a01b01a01700800f06506002906105d00c0f53722552870ec2520fa4282a43ab00000f0e70a50fa2520a70a700007c08108807902b02802d05807206d0b008706c06a00201301000408d08b08e08607f0550570520200230210140b30b716d3030c00c24523070c41cb3e01083dd3d12002821f600006105d00c00f06506008207d0290871ee2840e727127b2de24e0fa25236a36c0ba2de00001301000401400f01c01b01503503201a036034023,
0x4700a04e04603b03c03900827a27e0ed27e00004a04401707503f07107001c0ef29128b4583ab00002a02606105d00c06505f0282a32a44260f100002a02606105d00c0650600290fa2a32a442842000008607b05705101f42041c2b741c00003402304d04b03605505201307606f04800e00c00523d2454220e022046a00002302101405405300f08207f02b08108708607b0510690650600290b000900700201301000408d08b08e06405f02006603407807006207406f0331f60a709b3ab0f120028246a0fa2ad46931542a0c10c43600b930d1ca3e01083d228d28e0f328d00002a02606105d00c06002906505e02705405300f08207f02b0b008607b0510692a32a442841e2ad46931542a4463600b946a00002d05805702005505201308d08b08e0c00c23d13f310846900008108705805702005505201308d08b08e0c10c42950c23d13f31084460000600290b006505f02800930d3f71b629500008605508207f02b06904f02d02501d08702a02606105d00c05e02705405300f058,
0x81ee26626a0ee26a00043b0aa0ac27927b3500e71ee0ac00006105d00c05e02706505f0280062791ee2840e727135e3660b127900001501400f0a80f72822790a50a70fa4602ac27900009b27927900001400f06206101502a02600c08c08a08e0650600292822ac2b20fa4202a310439428200006908708607b0510060b90ba4543600b10ac00002602500106e06b0082792130da27900005304f02101d0070570520200a40a60fa0a829d29e0ac26524d43a0a80002a90f70a41ee3500aa0aa00000c00500f00e00a2a22a90fa2a90000a40a60aa0a80aa00005405300f05501302302101405705202008207f02b06f03303407406e0320f73ac2de4202ad35028d4394600f520028209b43a2b72ba42c46b0f344e1f80de28200006a0780700621f128e1f046b00007c08108807906a07206d0200780700620b30b716d2d036528e1f600006e00800104a01707606b04407503f07107001c03e03905505001105b05a04e27b26e0e70da09b10d27e0ef0f01f229128b350352187350000,
0x1f634228f1f600002306208c05408d08b08e08607f05505f05c0040880780870850682820be0bf4523c034228f10925610842d3e22c22c144928200001000607c08607b05108c05408d08b08e05201305f05c0040050690550500110b02e43e00b10b332f28f1092561084223c01130c32f209228200005f05c01301000406906105401c01504a04301605b05a04e02c02a01b03807507103f08708506808202b08607f05508c08a08e4314302b52850eb0e12982b30e22b84492c142c39a10428f00008504b08108002404a04301629428f0eb29400008504b08108002404a04301643b0d80ab2aa2a529428f0eb27900000601202b0280130360340230b10b22c93612aa28c2a543b00008207b06505e02708735f35e0ba0d800006e06b01a01703c03900807507103f0da0d80d92420d900008c08a08d06906105802a05400f05304f00900700208207b02707c1030ac26a0e72892882810aa16b16845435f0b328900008207d06506002908736c36a0ba0aa00005300707706a04f06e06b,
0x3302e00b06905406105d00c01507001c06c00207706a04f04a04301605b05a04e02c02a01b02d05803807507103f04b04702108506808207f02b08c08a08d08607b05107c0810872094314300de0dd0d32b52a428528c23c21621c0fa0eb0e11fe2982b30b60b80e22b84492af2c142c28210332f0b30ba2cc3be0c10c445221600045a1f609128228200006206101505f05c0042b224f43124f00001301000443046e46e0000060260250010bb3bf0911663ac46e00008607b0510b008c08b08d05808207f02b46c2ce3021060c23b646d00008108706405e01f0b00c10c42fe46c0000060bb0953bf3ac00001202306206405e01f0b00bc0be0bf2fe2de00001c01b01503603402303502e01628528c0ea28c00009309509500008108706405e01f0b046b0c10c42fe28d00007b0b008c08b08d44b2ce10646b00008108807906a07206b01e0b00c11ce2f620000000607c08607b0510b005806906505e02708c08b08d0bb0bd30244d0c20c344b3cc1062a200001301000408607f055430,
0x46a24742e47300005202008a08e06408c08b08d05e08207b02706902d05705101f0b023a25d38c10535c29428244b1062cd3cd0c30c02fd47200006a04f07707505a03d03800b00c21821c24a0d90d41f328200008202b08607f0552b72ba42c42d23a23a00000601201c01b01503502e01607706a04f05805505001107c08d08a08e0bb0bc46e28528c0ea0fd0da45621c0b841947046f4710b32822d010547100008c08a08d2091f610345a47100002602500109109516647000001301005f05c00408d08b08e3e03c010846f00006908708607f0550b00c30c43161f600006e06b0080550500112aa0da4192180da00007706a04f05808607b05145622e21c0b832f2090002aa4473ac00000300202602507a07900108207b0270893bf46e09108f3ac16709010a10b10c2c346e00007c08107a0790010b30b72823bf0913ac16728200001c01b01503502e01607706a04f05808607f05505705202028528c0ea2aa0fd45621c0b842d38c2b728200005f05c01301000407406e03503201a,
0x47147322e23a28225d42d41946d0be0bf2c12c20c24722790da45f0b346d00002d05805705101f0b00b60b82fd47200006505e08c08d08b08e08207b02706405f02007c3cc1061083a73f50bd2c20000880780870850682c22c14492c100002d08607b05108a06401f0260250010550500110b005805304f00706002908c08b08d06505e0270784720da0b60b832f10346d2a235c45a1f646f0911660932f20c21cc3d510644b3a620012746d00007c08108705705101f07706a04f07a07905802602500107206b01e0b002b02801307808c08b08d06505e02729428c46d46b0bd0c10c43bf2fd0911cd1c90c21662f63cf1271063a646d00008207b02708c08a08d27932e1030da00007c0810870580b30b70ba46c4720b827945f47200001b03502e04a04301606806604702107406e03200c07606f04804b03604e04d0420670640400da0ea2540f80f92bf2be2af4732180d90de1f32360e024524742e47300005505001100c07403307606f04804e04d0420670640404191f32360df0e0,
0x7c08705806908207b06505e02708c08b08d0b30ba2d046c2942000c20c33cd3a610620000008605102d08c08b08d08207b0274723a80c01063cd20000006908708607b0510b045f0c30c430245f00007c08105705101f0b005304f00705806002906505e02708c08b08d4710bd0c146f2fd1cc0c23d53a610645f0000860510b005806505e08207b02708c08b08d3020c23cc3a710647100002602500105505001107706a05304f00706e06b0080b009116611210e0932f21cd1cc2f022a00008605107e07b00d0b005805406505e0273022f90c21a63cc3c100004702101b02d01d07606b04403502e04a05705107507104d04b03608c08a02503906405e01f04108703e0380b004e04603f03b01904904301006305c01608d08b08e42f25d22a09c2af2542190fe0ea0eb32b2b82931031100cc35c45a3da0911230ba1f646f2ea1de1dc3e43c110812300008c08a08d02403502e04a04301604d04b0362a52940d810314525d22a2580ea0eb29325800008607f05505001102306205807c,
0x8c08a08d14536610322900007606b04402101d00705804f02501501400f07406f03307506c03a04e04d04203942f09c0d90ce0dc21721b23241c0df2a82470cc21b00001400903403001207406e0322282290de22800007606b04402101d00705804f02501501400f07406f03307506c03a04e04d0420390da42f09c0d90ce0dc21721b23241c0df2a82470cc0da00008207b02708c08a08d02101d00705705001e45f0da32e09c0d91032172180d841a2942ba1dd0da00002d0580b60b845f45f00006101506606203407406f03323823e0df23e00006908708607b0510b00c30c430245b0000060120bb0bc46e46e00001c01b01503502e01607406f0330342851f70ea0df1f81f700007807006202d05805705108c08a08d00601206405e01f08722e28223f2580b60b845b32b1031230bb0bc46e47028c46f35c45a0ba1f612300012345f20012300002302101445b23445b00002306205705101f0b005807c05e02706505f02808c08b08d45f0be0bf2fd4710c20bd3a63d310645f000,
0x7506c03a04e04d0420390d90ce0dc21823241c0df2a82470cc0ce00007606b04401501400f04600a05705202007406f03304b04702104e04d04204a04301603907507103f2434731202340d90ce0dc21823222d4230df2af2470f90cc2b812000001a01703c03906e06b00807507103f0ec0ed0ee2910ee00006105d00c07606b04401501400f04600a05705202007406f03304b04702104e04d04204a04301603907507103f0a728427146d2434732341200d90ce0dc21823222d4230df2af2470f90cc2b828400007a07900100c07403307606f04803d03800b04e04d0422141f30df0e00d424712000007906a08808007103502e01601b21d2431200ca0ea25424300007c08108705e01f08c08a08d00c07606f04805b05a01b03502e04a04301604e04204b04702106806604d06706404046d1231f746e23e2280da0b30b70ba21b22923432c1032002180d91f32aa0e00ea2492540f80f92be2af2bf42e46d00003603402401c02302101403503201a23d23b2340dd23400006505f028,
0x5f05c00405802602500108807900905505201306c06a00205304f00706e06b0080b02792d034f0b816628c16d1683043bf0931cb1cc2f00ed00001c01b01503502e04a04301604b04702106806604d05702008d08a08e00901000408107a00105808807900601205505201306c06a00205304f00706e06b0080b00ea0ab2542850f80f92af2bf4232aa1051502282c934d0b71670b816d2430bb0bc3bf3040931cb1cc2f02c900006206908705201308607b0510550500110b00052a80bf0c30c43043a82f218e24300002d05806405e01f05705001e0b00050cc0c00c24523a52f518e2a800006505e02708c08b08d3cc3a61060cc00005505201305806906405f02008c08a08d02406338b0b80b943b22b38d10313f31d2aa00008d08a08e03000908307d03210515115036d22800000c07403307606f04801b03502e04a04301604e04204b04702106806604d06706404047323423e2280ce1f32aa0df0e00ea2472540f80f92be2af2bf42e47300007606b04401501400f07406f033,
0x3e3150c00c23a41061923dc27900002f08d08a08e00902d05800601205505201305304f00700300106c06a00206e06b0080b02c90fd2f41f42aa1051502790b60b82431d20bb0bc3041f646f0911c71cb1cc1651692f01cb00004d04b03601301000404a04300300106c06a00201b03502e01603008608305902308c08b08d07001406e06b00807206d02007d0b007c07a00522b29428c29334d0eb1651692540f81513440cc0be44a1061971942f03072d21d21d200005807c08607f0550b01f622a0cc46f0c20bd3160cc00002d06405e01f08c08b08d3da1f60cc0c03a53cb10622b00008705f05c00404d03600300200101b05705202004a04301604b0470210ba2d00ed34f2931650eb2432544230f92af24300005505205802b02801304b03602c02a01b03502e04a04301606806604d38b0b822b38a2932b32ba0eb0f80f92aa2bf2aa00000601208d08a08e05505201301000405807704f02d07206d0200b006c06a0020bb0bc0ed10538b3760b816c22b42a28c0c03bf3071cb0ed,
0x11022b0bb0bc3bf22a12800000c02f07403201c01b01507503502e04a04301604203a03004b04702106806604d06704005708108706405f02000902b02801000405800300106c00200605505201307706a05304f00706e06b0080b042f1f31cb26d0ea0f20ab2542852780f80f92a72af2bf42e4231ed0b70ba38d12815036134d0b81651692791380bb3043bf1cd1cc0932f01280000550520130b005806908c08b08d06505e0271383042cf0c20c31063a613800007c08202708607b0510580bd1383a73a80c213800008c08b08d03b08407f03e1061923dc13800002306207006405f02000507206b01e0b00be0bf44a19730618e2f627900005505201000405806905300707706a04f00300200106502b02801306405f02003e03901108c08a08d04203a03006301b02408307e03300607c03407001407406e0320b022838b3760b80b916b16c16536638a0e638d37d10317331d13813f33e1ed0bb0bd27944a19619719430f1ed00008202b0b002d05805705101f08c08b08d03b08407f,
0x6c06a00206e06b0080b03041f646f0911cd1cc1681651692f009322c00008108706402008d08a08e06502805f05c00405800900300106c00205505201307706a05304f00706e06b0080b00b70ba38d1053662d034f0b828c1681651693043bf0931cd1cc2f00ed00000601208108706402003002f08d08a08e03502e01605f05c00401c01b01505800900300106c00205505201307706a05304f00706e06b0080b00bb0bc22a0b70ba0ed38d26d1050ea2c734f2850b81681651693bf3040931cd1cc2f022a00005806906505f02808207f02b08c08a08d22a0b80b936634010322a00005505201307705304f00900700300106c06a00206e06b0080b03041f646f0911cd1cc1c71681651692f022a00007806207101c01705001e04600a01b04702103502e04a04301607606b04403002f00304d04b03602d05805705505208c08a08d06c07206d02007001301000402500601223423f23c41c12809c0d90db0cb41a22d2542af0ea0eb0fe26d29322c0b60b833238b1031532d03651f934d,
0x5705001e0b00053a82f518e1a400000200103702601301003102e00403002f00316517234d34e28c1a426d34e00008108706402007c08d08a08e06502805f05c00405800900700300106c06a00208607b05105705001e0b00050b70ba45238d0bd10536634f0b81681651692d13a82f518e2d100005808207b02703002f00308c08b08d00507406e03206007206b01e0b006c03a05304f00707707505a06705c0380c22c23a726d10618e0f22d12f62781cc1ec3c22d100007c08c08b00508108706402008d08a08e06502805f05c00400300200108207f02b0550500110b005822c0bd44b10618e2d40b70ba38d1052d036634f29428c0b81653db2f20c22d400005201308605508d08a08e05806505e02703002f00303502e01601c01b01507f0b013838b1f63161050c23cc26d0ea0ab2852d42d400005806906505f02808207f02b08c08a08d0b80b936634010313800005806906505f02808207f02b08c08a08d0ed22c0b80b936634010322c00005505201307705304f009007003001,
0x8605103002f00308a07406e03201c01b01507103502e04a04301601704b04702106806604d02302d08107f02b08207b02708c08b08d24e1090fa2ad2520ee27047328225d28432f45b26d1030ea0f20ab2542851fa0f80f90cb2af2bf42f16a0be0c00c13db3a710616a00006402008d08b08e06502805f05c00405808207d0293f51083d33c00c209147216a36c16a00007c08605102d05802708c08b08d06506002908202b00e00a05b04705304f00707e07b00d06705c03806202c01b02a02600c03f03b01908407f03e05505001104a0450180b004e04d04200f08307d0320bd0e93020b60c23a71063d53db1d91e11cc2de2f93c20b517f1701dc37337f2fa18615436d3d500000601205001100c02306208607f05501308c08a08d03002f00302d0580570520200b007c0b10b212823a42242d41925d2c11f322a2d40be0bf2d113834238b10341b26d43b2c20b60c23050bd1a434e25d00007406e03201b07103502e0160560510180ea0f20ab2541fa0f841b22841b00008607b051,
0x4702a02600c07a04a04401708207b02707507103f03a04003d02242f2192390d93242051701310db43624215233c3240002cc3be2cc00002100702d02501d00c07c1412172190d92cc1f32163be0bd21600001301000401c01b01503502e01600300100900700222e4604302850ea0fd2122150d922e00008d08c08e05405300f24e1090fa22e2ad2524730ee22e00008e05405300f02a02600c08607b05103002f00308c08a08d03502e01607406e03201c01b01507107506c03a01718624e10916a0fa2ad2520ee27047328225d28432f45b26d1030ea0f20ab2542851fa2780cb3d542f16a00005f05c01000402606905406105d00c01c01503502e04a04301603002f00304e04d04202c02a01b03807507103f07606b04407306d02807000601205201308607f05508c08a08e4604314302702b52a42c128528c0ea0eb0e126d2962b30e22b80fe3ac43e2821f942d1860b10b238b34210418600007b05108d08c08a08e08607f05532f10310445a39a18600008e05405300f02a02600c,
0x4a04301601704b04702106806604d05806908a06506002902b01501405304f00702308202707e07b00d0b008c08b08d00f00e00a08407f03e08307d0320420410370a40e70f727b2a924f22e32424e1090fa2ad2520ee27047328225d46d26d0ea0f20ab2542851fa2780f80f90cb46e2af2bf42f21616a0b80b932e10336a37217a16b0b40912de46c3bf2cc3012f91061d93dc3d71e842f00007c08108706402008a08e06505f02808c08b08d08207f02b02d0580b30b70ba38d2de46c1053662cc1063db0c00c247221600008202708607b0510583a73a80c22cc00005f05c01301000402606905406105d00c01c01503502e04a04301603002f00304e04d04202c02a01b03807507103f07606b04407306d02804b04702107008607f05502d05805705202008c08a08d01207c0810874604314302702b52a42c128528c0fa0ea0eb0e126d0fd2962b30e22b80fe3ac43e2af2821f91fe43a42d0b60b81860b30ba2d038c1032160b23242cc0bd0c10c445232400002d02501d055050011,
0x44f3150bc0fc00002d05806208d08b08e03603402305f05c00405705202008207f02b0c00c24693d10bf23310823d3e23f42c12ba42c3d100008108706408c08d08b08e01301005f05c00401206505e02703603402305808207f02b0570520200c10c43d21061083e03e20bc44a2c13a623d0c242c3f42ba0fc00008207f02b0b002c02a01b08108703502e04a04301606806604d08d08b08e06405f02046a3222330fc3152b32ba0c10c40f80f93d22bf1083f532200008607b05705101f08807906a02d07606b04405405301501400f04707406f03304a04301602c02a01b04c04902b36035b26b0b60f04560e92364202ad2ac2522530f30f94452b342b2342330fc46944500008607b05705101f08807906a02d07606b04405405301501400f04707406f03304a04301602c02a01b04c04902b0cb36035b26b0b60f04562364202ad2ac2522530f30f94452b342b1dd2341dd00005806906505e0270b80b935e0cb00008e05402a02600c03002f00307406e01c01b07107506c03a03502e,
0x4b03607606f04800e00505402b02801307e07b00d0b002a02600c05705001e0bb0bd2c530245b10618c0c23cc3cb12b0be4560b532c23d2450e02201950f14212f92ba17038245600005201308607f05500c00507606f04807e07b00d00f00e00a0490430100b008407d03c04e04603b38b39a2b72c11dd2200e03282301931752eb33b17945600006405f02005505001104d04b03603702f02a02600c07606f04803302e00b0b00540f142437f2451991721700e02e71951dd00006907406e03205405301501400f00607c08207b0270b002d05805705101f08c08d08b08e02504f08607f05506405f02000e00c00507606f04804e04603b05b45a1dd4450b80b932e4560de2364202ad2ac0fc0bb0bd3010c00c23ca1cf10610819d11132244a3fe2b72c14242200e023012646544500003402304d04b03607606f04805407e07b00d0b002b02801300c00501900e02c02a01b05605001723d2450e011c2202f90f14211d11db2b33e832200004f08207f02b0b00123221110914630fc3d1,
0x8c08a08207b02702d05807406e03205405301501400f06205201308607f05508106405f02008d08b08e44510310532e2090b60b80de2364514202ad2ac4562330b538b39a2b72c14554691f61dd0c13d23f51081dd00008607f05506402000507606f04807e00d00f00e00a05705001e08407d03c02a02600c04e04603b02b01308d08b08e06505f02802504904301005b07b0b03161dd2344242200e032823017017538233b2a31793f21083d312b0910922eb09419c2c51dd00008c08b08d04f06402006505f02802500e00c00507606f04805b08407f03e0490430100b004e04603b2c810618c3d23d312b1dd2200e023019c3412eb1791dd00005e03402304b03607606f04800e00c00502b02801302c02a01b03502e04a04305101f05202005705001e04203a03006806604d02602500106706404006305c01603f03b01932c23d2450e02200f14212b32ba0f80f938538c3822a72bf16639b37b17823300000607c08605108c08b08d04f05806502702506206405e01f03402304d,
0x7606f04806505e02704f03605405802502b02801305705001e00e00c00503702f02603302e00b0b00bb0bd3fc3d10be0bf3da3cb23d2451061083400e03a611112122011c0c219d0f14212ba3e91d11d52e73d100002b02d05808c08d08b08e02508607f05505705101f08207d0290100b00093150c00c23ca10610819d3fe2b72c13ed3d133933a2d61503d100004f06405f02000e00c00507606f04804e04603b05b1113d14242200e02301264653d100004d04b03607606f04805405505001100e00c00503702f02603302e00b0b02451210e022011c0f13e71d11d52e73d100008d08a08e05702005201302d07406e03200607c08202b08607f0550b005838b1053633620b645d0de2363d10bb0bd3193153160c231900006206401f02308c08b08d08207f02b06505e0270360580520310860830590b00340be0bf3da3cb23d1063403a61210c23683191a831900001206206401f03603402308c08b08d08207f02b06505e02701d4540bc0be0bf3da3cb23d1063403a610f3d10913d1,
0x3ab3da44d23d2453400e010322011c3723734213582b31730f837125b3ab00008202b02d05808b08e00a08605505705101f08c08a08d07f03e05b05a0490430100b008407d03c04e04603b3150c00c21cf3ca1061081a23fe2b73ed1dd1033ab3730911871252eb3b41de3ab00007b02708207d02900600901301000432e33933a0b11503761dd00008207b0270060130100040b01dd2cd32e3390b10912e42cd00008c08a08207f02b01301000400608708d08b08e05e0b01033ab3720912e42ae3453e00b10c41082cd2cd00001206203402304d04b03608207f02b07606f04808c08a08d04f05407e07b00d05f05c0040b00060bc0bf3da23d46a2453400e010311111c3580912e60b11dd00000601201501400f0a80f71dd0b10b24293d12ac0cf4202363d100005802a05405300f08207d0292b42ad42042923646742900005806906502807406e03206405f0203190b80b945d0e63660de2363644203d10fc3390914633d100000607c06206401f03402304d04b08c08d08b08e08207f,
0x2360f00ef29128b3ab3d10000070a624d0fa24d00001501400f00701202306208c08d08a08e4202ac24d3ab4560b20b40b545a3bb1031052333ab00008c08d08a08e05201307f05500600a08202708607b02d05101f02602500106a05705001e03002f00300e00c00503502e01607606f04808808007104d04b03607237410310538b39a0b11332b72c132e32f0b64563854551f62cd16612c3820f12a12200f80e02b924531e45600001300408d08b08e08106706404003a03e03804e04603b0490430100b00850913e01082cd23d0c13df1b837917937a2eb1c52cd00008605508407f03a05b05a03e0380490430100b004e04603b3163dc1b81eb3792eb17923d00006401f02d08106505e02708605507f03e05b05a0490430100b008407d03c04e04603b3cb0c00c13a63163dc1eb19b2eb33b1792cd00005806900607c03402304d04b03607606f04808c08a08d00e00c00505408208407f03e02b02801307b00d02c02a01b04203a03003502e01608307e0330370b80b93bb2cd0bb0bd,
0x5a04e00e00c00504904401138b1052d035b35426e27e27d16716e0de0f00ef09146329128b0bb0bd3754562d51332d33c93dc1eb1d13c445600008c08d08b08e08207b02702d05808607f05508005705101f04a01603a08503e0380490430100b004e04603b1061083a70c00c23fe2b715f3ed0f91521633e32eb1de1330000230620640b004b03608d08b08e01907606f04800e00c00502b02801302c02a01b03502e04a04306305c01606806604d0be0bf3da2d52342451081a30e02204212b30f80f93e52bf2d500002306206406305c0160b00193ab0be0bf2d52ee1a345600008c08d08b08e01908207b02703502e06305c0160b005806605d02f08607f05505001107a3ab1061081a33a72ec2ee0c21d63fe3e714f3ab00005507e07b00d06901b01900e06305c0160b02d33c90c31db2ee3ab00001208c08d08a08e05806405e01f05705202008207f02b0b245a3bb1031050b832c38c2342b72ba42c3bb00007406e03207606b04a04401707503f07107001c3d127b26e27e27d0de,
0x22045627e0f00ef28b4320f12013d100005702008207f02b03600c05905203104b04702107606b04404e04d04203943a2b72ba42c20c20143f0fa2af0e50fe2963f60e445600007807006206a05705202023623f26e1f128343a34a23a42d00008d08c08e07c08108707807006207706a04f08607f05510924d0f74292a93d10b30b70ba45623623f21c4670cf42d42900001501400f05807406e03201301000408d08a08e00607c04a0440174202ac2523bb4560b82a50de2ec0913764631050bb0bd1ea2d027e2d50ef45600008c08a08d3391033502d02ec00001300408d08a08e05e01f07606b04a04401707503f07107001c06706404004203a03005b05a04904301004e04603b08407f03e01906305c03502e0160b006806604d0913761052d035c27e27d0f00ef29128b3751731872eb1de3dc1a31332ee2ec1ea1ea00005201308d08a08e05101f05705001e07a07900103002f00307406e03207606b04a01707503f07107001c00607c0670640400550b007e07b00d08407f03e05b,
0x4d07403306704002f00304208807906a00907506c03a03f02c03907206f02204102a02600c05505205806902b02801306405f02003002102403503201a0b00de4570e01f80b82474340f338b3432a12a715126b1501741830e433d1441702ec3040c20c33f23062a81b71bb1c130b2ec00000607c0690860510550500110b008c08b08d00e00c00507e07b00d0bb0bd2a80c33ce2f21061d13a32ec00007406e03207606b04a04401707503f07107001c05001108607f05506105d00c05f02005705104203003502e01608001908c08a08d05e01f06706404003a26e27e27d0de0f00ef29128b4324422a42b744338d4353f62a70d20f815f2ec0f11f51ea10335c37515237500006001a06305e01800933732a1501ea00008c08a08e00c07606f04804b03604e04d04205e01f06706404003a1042010e024524732c3431522ec00001202306207c07706a04f07406e03204d04b03606f04800e00507606b04a04401707107001c05505001100c0bc0be0bf3da4522340bd44d21c0de2450e0,
0x7906a07107001c08607b05105505806902801306405f0200b008c08b08e08106506002908207f02b0210340590520310f742d3d137536443a4391032b72ba0f52a82d50de4570b83bb26b28b4370e33040c20c33f23061070c13b13b61bb1f80fa43f44443a00000607c08207b02702d05805705101f0b008607f05503406405f02005905203100e00c00503002f0030170bb0bd19a3a70c00c23ca2fd3fe1c02341f833343f2202a10fa0e32ec0e300004d04b03607606f0481c02454560e01c000002006405e01f00e00c00507606f04807e07b00d04e04d06108407f03e02f00304203a03006505f0280410393333a52200e03a32474341c03b72a12a743d1ad0e41c000006b04407403304d03407606f04800e00c00506405f0200f00f31fb1f80e02204563333bb00007704f06a02d05821c1f12a544e0b832d0c00c23211cf2d500007f02b08207b02704b04702104a04301605f02006405e01f00e00c00506a42042c41f2af2340f933332c2202ec1f144e2a800006e07604803404e,
0x6a08207f02b23623f26e1f128334834a2b742c34a00006906105802a05405300f07807006206a08207f02b43a29f29e0f72b52b42ad0fa44d23623f26e1f128334834a2b742c44d00000c06402006505f02808a08d07704f06a07606b04402500607c08c08b08e03e03808504e04603b0490430100b04202012ab36434843d1032b717421c1f12832a50f03f612b0914630bb0bd44d2cc10719a3e31491de2eb44d00007406e03207604804b03604e04d04202501f06706404007506c03a07206f02200607c02a02600c0550500110b005806908207f02b06505e02708c08b08e0de0e04572452470b812b32c34309117446333d0bb0bd1703da0922f20c20c33fd3a610717400007606b04a04401703502e01607001c03f03b01908808007108407f03e26e27e27d0d24440f00ef3f60f828b27c2b94412ab00005304f0070a629e0fa29e00007606f04807706a04f2a92ab0f710229f29f00029d0f743a2a943a00005705001e02101d0070a60fa43329d29d00005708a08d07406e032088,
0x1b62c62c600006906105405300f06002906505f02800c07706a04f02d0580570520200250120872b52ad42843d0fa20117421c2a50b60b82bc32d36323412b2ff0910b23da2a80ba44d4280000120bc3da3da00007406e03207606f04802d05804b03604e04d0420620870570520200250120de4570e00b60b82452471740b50ba10236312b0912a80bc3da17400001301000400607c0860550b005808207f02b06505e02708c08b08e1f62e40bb0bd3160c23fd3a61072a800002201f00d02a02600c0130100040b03261700920943da0972e40e300000605705108c08a08d02502201f00d02a02600c00f00e00a08407d04603b0490430100550500110b005304705b05a04e06706003c0b12bc35b10312b32609117017509233b09417945b3da2eb2f21e119c1eb3b310200008c08a08d06405e01f00629f43a10317432c0b117400005e01f06405f02000635c3640b143a00001206405e01f08c08a08d0b245a32c10329f00029d29e32100002d05832d0c00c23211cf32d000078070062,
0x36338b2a12a71030fe0e43bb44d32c3331f615115315022033d0e017f24734314422b0bb3043060c20c13fd1c31b61c130b3bb00008700e00c00507606f04804e04d04202201f00d06100f06505f02808407d03c0410ba3342200e02473bb32615b15443d33b1443bb00006c00907206f02208407d03c06104106505f02815315033d33b15b14443d3bb00006505f02807206d02007842633416433400007406e03205805705505201308c08a08d08700e00500c07206d02004b04702107606b04407806505f0280252d50de4570b836338b1034563da3bb0ba4342202013340fa2af0fe16443d12b0912a843400007604806505f02804d04b03606107206f0220780e017443443d2bb15b44933d16443400008807906a08607b0513bb44d26b2c64373bb00004d04b03607606f0482342454560e045600005e01f00e00c00507606f04803002f00300605505201306405f02005808108207f02b08c08b08e00907d0b03da32c3331f62200e017443422b2a10bb0fa3043061500c20c13fd107,
0x3907107001c06602504103e0380490430100b004704600a08407d03c05805a06505e02742042c41f0f14264272af1f82370e515b1643f60f90f343f0e428b1613b022b12b1440912ea1e92eb17633b1ae0c219b3a623700008607f05505705101f0b00813162fd0c11ae00004603b05b05a04d04204e0590520311de1eb1e91ae3d41e900000601301000403006c00907406f0330b001b06306001a08c08b08d0540590560350bb4703e01b71b91b63121bd3b01061953de3b000007606f04807e07b00d04e04d04206106505f0280e032824715b10243d44e00008c08a08d00606405e01f29f43a3bb1030b132c15e00006a07406f0331f12d515e0f32d500007f02b08207b02704b04702104a04301606a43442042c41f2af2340f93da3bb1f144e3bb00007406e03405903105702f00303a08c08a08d06b04403905e01f03006c00e00c00507202207606f04802c02a01b04e04d04206704004100605505201306405f02005808108207f02b03600902403503201a0b00de4571f80b843f,
0x1dd1034583743731871f245035714e16f3763570000fa4202ab2ab00008202708c08a08d08605508407f03e07e07b00d06905b05a05405300f0490430100b002f00e00c00507606f04804e04d04207c32e1034583743733580910b918717b1f22eb11511416f0e04632470bd1da1da00005505201302d3482b72ba34a4284390f51e90b62a51f01f000006e03205806208707f05500605701f08c08a08d00e00500c04b04702104a04301607606b04401b03904e04d04207406f03305905203108807906a07107001c08607b05106505f0280610780662d50de4574560b83da15e0b50ba3bb39a1f60b12bc35b10344e2202372010fa2af0f90fe0e52063f60e42960f343f26b28b4371e922b43d15b1641613b01e900002504103e0380b004904301008c08b08e00607506c03a06505f02807206d02002d12b1440912ea1e93e41071f80bb1d83ae3ad0c01e900006505e0270581ae3a60c21f800007f02b08207b05f07306d02804b02103401b01504406107804a01607406f033059052031,
0x4401707107001c03f03b01905405300f08607f05505001105705101f06706404003002f00307606f04804b03604e04d0420621f027b26e27e27d0de2360f00ef28b27c2ab2ad4424322b72c14354432a13574580e02452473da44d0b529f44300000608c08a08d08605508407f03e05b05a04e44d4280b145035c1033743731f218744d00005805505201303a00908407d03c1dd0b838b15215033b35c00007c0870b30ba44d44d00008a05802201f00d02c01b02a02600c00601301000400900303a03e03901106706003c08c08b08d35c1da1030b82ff3261f617f17042810222b0bb4703e01b61b31b83c33b310642800005505200f00601301000400900303a06a01a01703e03901106e06b0080b007138b1544280bb4703e00e31b61b31b812c2ef3c32f01ab42800002504f22b1ae1f812b18c0e342800000e00500c2202010f145800008607f05506405e01f06937435c0b935c00002302d08108c08a08d08605508407f03e05b05a04e04804500d00e00c0050130100040b40b60b7,
0x6105d00c01501400f0a40e70f727b2712a90a54600fa2ac27100007a07900142f2410a40e70f727b2a924f4600d41012140d910100000f0ee0a54602520fa46000008806a07a07900107606b04408d08c08e05405300f0d421d2140dc10110924e0fa2ad12010100008806a07a07900107606b04408d08c08e05405300f0a70a30d421d2140dc10110924e0fa2ad1200a300001301005f05c00401c01b01506105d00c03502e04a04301604d00f07406f0331014304312852a40ea0eb0fa1fb2030df10100000c03d03803302e04804300b04e04d04209c1f30d40d30d52470d400007900107c07a00500c0d92142211f30a30a20a30000a74600a700007a07900109b1ef2140d924100007901d08002408508104b04a04301621a2412460d721a00002101d00900702500300200101400f06206101c01b01503502e01602a02600c03403001206505e02742f09b1ee1ef26a0ee0d92652642132124293210f72a94432ac2b22b13b20fa0f826e2a32a644423641e42f00007406e03206b04a,
0x1ff0cf0dd0f043c29a2971fd0d40b20b40b52de34638615c15715d33e3270b31633694363bc1f31fb12b0912e60d400006908708607f05508c08b08d0c30c43b83dd1061f300006402006505f0280b002d3063080c01fb00002d08108d08c08a08e08607f05506905e02706505f0280060d40b60b736b1031043740b938738f0b10d400007c0873461200b30ba0d41bc0d400008607f05505834236b0b812000008705505201305806906502806405f0200b008c08b08e08108207f02b0ba38d1620b83313493040c20c33f73061070c13b60d400000607c08d08c08b08e01900505505001106305e0180690bb0bd2cc10610719118e3c53ec0c334900001202306205e01f06405f0200b001508c08b08e07c07e07b00d0bc0be0bf3ee3061bc1070bd3a31bc00004c04902b08505b08207b02702306233f1631624363bc4540be0bf45216200000607c08d08c08b08e07b0bb0bd29c1061073bc3bc00008d08c08a08e02001f0061031043493460b134600008d08c08e109461420236461000,
0x2600c03602303403001204a04301605705101f06a2ac2b22b10fa0ff2a30a62b62a60f946143534626e1f13360d433600023644442034600007606b04407406f03306806604d0f00f32970d400006206101502f07704f06a03503201a07606b04407107001c08708506802302d08108202b08d08c08a08e08607f05506905f02806505e0270062860d442045844420221c1f10dd0f023c29a3360b40b60b73401031043740b938f3870b13360000060583463360b12bc1450b833600008706505f02805505201305815c1200ba1bc1f33363493353310b83360000640200b002d08106505f02808c08b08e3060c00c13f744b10733600001206205e01f0580340590520310640200b002d08106505f02808c08b08e0b20b52de1453861f30b815c3363493060c00c13f744b10715c00002f06105d00c07706a04f07803503201a07606b04407202008706604d06801202306206405e01f03401507008307e03304804500d07c08507406d03108207b02702505f05c0040b023623f22522321c,
0x10314432833b17546100002b02801308c08a08e0a643738a33910428a00002d0580250570520200b60b812b3634370000910a60a600000607c08202707e07b00d05800f00e00a08607f05508407d03c0410bb0bd3bd44a3a73a30c21d93dd3b41ad3bd00005701f08607b0514354372b743500005805402a02600c2b42a32ba46246200006206101505505202b02801305405300f02c02a01b04a04401700c08708506827b2864394382ad2870fa0ef20129a28a2860000130100b006205f05c00408c08b08e2e40bf44a3e21070a600007807006223623f29d00000607c08d08c08b08e08607b05105806906505e0270bb0bd29c1061073ce0c20c33ef28a00008207b08d08c08a08e07606b04404704600a08708506806201505201308607f05506105406906505e02732e1031043470f00d427a29a28643928a3742b50b938734700008807906a07807006208607f05507b06906505e02726b28e28a3743470b92c138734700024d29d29e29e00001400f06206101c01b01503503201a02a,
0x7606f04803502e01604b03604e04d04208808007108407f03e2860d41f12360de3460d20e00f83f62452472b93bd4413bd00005805f05c08a08d01301000406908708c08b08e0570520200b002d08207f02b06405e01f1fd0b84373630912e61033e00c30c41073050c03b623429d32c30500008c08a08e07807006207706a04f1891fb10414523623f21c1f31fd00007704f06a07606b04407807006206605d02f06803503201a02b02801307108c08a08e04a04301646121c1f12830f00d428634715c23f2251fd2a60dd38a20b1040f912016216200002b02801308c08a08e08728a2342a638a1043391200914630ba15c00002d05805705202008c08a08d08708607f0550b60b84373630914631030ba3422a600000607c02d0580b10b33470b60b845134700007406e03207606f04803502e01604b03604e04d04208808007107f03e00607c02d05805705101f08c08a08d04107e07b00d08407d03c00f00e00a2360de3460d20e00f83f62452472b94413bd28a0b10b33470b60b835b,
0x2e11071b61e430c1c21f300005405304f00700f00e00a03000307e07b00d03502e01602c02a01b03f08808007104a04401706705c03808207f02b06806604d07707505a02308301301000408c08b08e07406e03202f2ad0a10fa16b1752a10913580f81002872b82b90ef37c3982971880b434c2de3e01073bd0de11509209446c29c29700006a07107206b01e03503201a02f1f120b3550dd1153bd00005405300f00c4352ad0fa2ab2013b63b600006606105d00c06a05505201307606b04407807105405300f08708506803503201a03002f00323622522326e1f12830dd4390f021120b2ad29a0ff0fa2a13b60ff0000780700620f528e0d428e00002b02801301202306207c07706a04f05806505e08207b02708c08a08e4381620b20b40b52de3bd3050b33b623621c4510b838732e1043b600005806505e02708c08a08e2860b83871451043b600008607b05108c08a08d07706a04f06405e01f07406e03207606f04804d04b0363602bc10321c32c0de0e024528600006a07406e032,
0xb50b91f63601f81031b31b63283b11710c22f21f800002306206405f02008c08b08e0be0bf44a3f51071d800005e01f08d08c08a08e08605106405f02005808207b02732c10310436038d0b835735f3b900005505001105405300f0fa4322ad1f300005201305001108607f05503002f00307406e03207606f04804a04403502e01605405301900e00c00504b03604e04d04204103f04003901e07707505a08c08b08e04f07e07b00d00f02c02a01b01a0170080b029743943244227b26e27e2ab2a12b73580de0e00ef0f817b17716f2452472903572de3531da1882e11071f311109109209446c44f3a31ba1e32ef3570000341f328d11d3b91f300005505202b0280130583f33f20c22e100008108706706404000307506c03a07206b01e0b034c0c10c446c2e13b91b31d82f63b900001301000400908403c08307d0320b004203a0302cc0953e01b63b43101d734c00001301000408c08b08e0910923e009410746c2cc28d00002d06408c08b08e00906306001a0b008028d1f32950c0,
0xbe0bf2de0b92fd0c23f73a61073bd00007706a04f07406e03207606f04804e04d04208605105806908207b02708c08a08e3b91fd21c0de0e01f82473053bd3600b80b932e1042973bd00008c08a08d07e07b00d04100f00e00a08407d03c10314532814417533b3bd00006230528a0b530500007c0870b30ba3053b900005806908207b02708d08c08a08e4510b80b91fd32e1031042971fd00007406e03207606f04804d04b0360de0e02451f800000601207706a04f07406e03207606f04804d04b0360b10b215c28a21c0de0e024515c00005300f08607f08808007107406e03207604804d04b03608b00601206c06a00206d02008c08a08e07206f02205402a0550520130b005806905e0270650600290092ad43944226e2b72b90de0e02451d82e11071f80b10b20a616938e10433d3391803040c20c33a63b11b618000007c08705f02006405e01f08c08a08e1f80b30ba38d32c1041f800006206908605108c08a08d00300907e07b00d06506002906105d00c0580550500110b03b9,
0x19a3db2b912b1000910923762ad15043927b27e3c90ef1e01db1402ef33a00007f02b0b008c08a08e02d05808207d02907706a04f05b05a04e07606f0481893151040c00c233933a1cf0910e821c2490e00e800002d08108c08a08e08207d02907406e03204b04702102b02801308808007106c08407f03e04103f02c04a04401707707505a04e07606f0480b60b718910436b1dd33933a2342ab10009109217c4383f62b91534412900ef1eb19a0e82cc24a1fc0e024a00002306208d08c08b08e05705001e06705c03805807707505b05a04e07607304c0b00be0bf44a1061073c73e60c21ec1eb3181eb00002302d08100608c08a08e3bd0b40b60b732e0b118910436b3392340a632e00008202708d08c08a08e08607b05102b02801306932e10310436034b38a0b935732e00008506808808707807606b04429a29b0f029b00007406e03205505202b01308808007108407f03e01202306206905705101f0b005805f02806505e02708c08b08e1802ab1004394383f62b944115c3bd0bc,
0x1e0b007707505a3f61533e62f61ec16000004f06a02b02805505201302508c08b08e00506c07206b01e0b006705c03807707505a2341f826e21c1f14383311a42cc28312b10718e3f61530912f63e61ec15f00008705805001108c08a08d06405f02005505201307706a04f33a0ba1600b835210344015f3332341f833121c44000001301000406405f02002508207f02b37638d12b2b744044000002502801308207f02b08004a0440170190e812b43844027e2ab15f0ef1ea1f515f00005505001105806906505e02708807108007406e03206305c0160b00190910922f20c20c33a619a2b915f1002ee1ea1910e800008c08a08e00908808007107706a04f07406e03207606f04804e04d0421891043393380911501002b919a2cc21c0de0e01f816024716000008c08a08e33a1890e810423436b33a00008605806505e02708c08b08d08207f02b08808007102507406e03201000400905505201307e07b00d04a04405405300f01b01900e02c01a0170080b00b83743161f60c23a6106,
0x8c08b08d07e07b00d00c00500f00a01b01900e01a0170080b00b32863282c513b17716f1751063c91d11d91db2ef1c600008a08e07c08202708c08b08d00a07e07b00d01b01900e00c00505405300f01a0170080b01451031041890b30e92ce35f1063a329c1d11d91db35817716f17b2ef45000000601202306208c08a08e00907406e03205505202b02801308808007106c08407f03e07206b01e0b004103f02c04a04401706a04f0770b10b245024a4400be0bf15f1891043393380910921502ab1004394383f62b91534412f62900ef1eb1f821c1cf1601c643800008c08b08d04701e0b044a1eb1061362ca1eb00005805001108c08a08d01000405505202505405300f02b0280130b835210315f37638b12b2ad4382ab15f00008d08c08b08e05705101f05808202702507406e03205405300905505201307e07b00d04a04400f00a01b01900e02c01a0170080b015f44a1061073ca0c23cd12b0910921601002ad15043927b27e3c90ef1d91db1402ef15f00006c06705c03807206b,
0x21c1030de0e032c3262470b50ba13b17117f38b0d410515414b1f34394422a127e2b70f80ef42e29119a1b50bc1f63042e10c21b31b61b83b13c310617100008101f07206d0b006405f02008c08b08d07707505a07a04003901e45b1b40c14722c43073f51061ec1b53c61b500008605105808c08b08d06505f02807e07b00d00f01b00c01a0170080b03022c50c21063f73c91ba1bd1b42ef1b400000607c0bb0bd19a19a00008207f02b0550520132341f842c26e46743945000005706405e02201f00d08706105d00c0860510b005808c08b08d00504f08207b02702532b32c3260ba1713022c50c210618e18c3cd09712b19a00008e03002f00303502e01600607c02d05701f08a0870860510b004f05806105d08c08b08d07e00d08207b02700e00c0050251094621f30ff2a42013b62a10f832e0bb0bd4384500b60b835b1031c619a0ba4513023282c518c0c213b1711063c93cd1d112b09710900006405e01f07704f06a08808007132c2de1f821c1f12cc28319a2b919a00007c061,
0x1f06105d00c07706a04f07406e03207606f04804e04d04205b0b40b73743722ce30110619d0c00c244a3a33a83a51d421c27f0de0e024712646514e00002308605508207f02b06908108706505f0280b006405e05808c08b08d05705101f14e0b40b73743720b93093070c10c43083a50c21063ca3070000820270b008c08b08d02502d05807e00d08607b05106405e01f06105d00c2ce30110619d0c00c244a3a33a84633a51d427f3070000120130100040b00bc2890912e430900005705106908708607f08d08b08e05505201302201f00d04a04401707800c07103f04003901e07707505a07302807206d0200b002d35b0b91fb2de0c30c42e13dd1081f343927b27e0d43560ef1b214e2913531883093070c014e00002d05705107706a04f07406e03207606f04805e02201f00d04e04d04206208706105d00c02c02a01b08a08e00f07808607f03002f03502e01604a04401706706404007507103f0120550520130b005800300903a06506002903e03901108c08b08d0b60b82ff35b,
0x7406e03503201a0b008808007130f30b1e71e700008105808c08b08d05b06505f02802201f00d04a04501800f08808007106b00807406e0320b002f45b3040c14722c40c210619c3f73c82fa1ba1e72f030f18f2fa00008605105808c08b08d04f05b08202707e07b00d04a04501802501c01b0150490430100b03022c50c210618c19c3cd3c92fa12b1e22eb30400000607c02d05805705101f08c08a08d0bb0bd1710b60b835b1031c61a700008a06907b0b008c08b08d1450e910314e0b92ce3b410617100008a00607c05708c08b08d01f08607b05102d06906505e0270b01711451891033070bb0bd14e35b0b93b41062cb3ce0c00c33002cb00008202707e07b02d02c02a00f00e00a07706a04f06405e07406e03207606f04806104d04205b02201f00d08407d03c04e04603b01c01b01504a0430160b03a73a32cc0c01e31d921c1112fe2cb0de0e00911a72471263563b44651de17e2ed3b400002308105507f02b0820270b008c08b08d02502d05807e00d08607b05106405e,
0xb005808607f05508c08b08d0340bc2e11b609428911116c16b0b43551f10de0e02472ca30e0c23dd10634c44b11d2ca0000810870c10c42ca2ca00009109209409400008c08d08b08e06506002905201308607f05502503002f00303502e01602201f00d08005304f00701b01900e01a0170080b02ca1061083b11f343944219d2a11b327b0f80943561c216b1772ef2ca00000200100307706a05304f00705505001107206b01e06502900f02a02600c01f00d04a04401701b01900e07507106306001a0b004003d02204103f02c2ca1c70921b316c16b43235530d4462521d327e3560ef17729130c3d91e62ca00002d05805705107706a04f08c08a08d06207406e07606f04802201f00d04d06101b01900c00500f00e00a08403c04e04603b04204103707801200908307d0320b00b60b82ff35b28621c1030b50de0e032624713b17716f17533b0d417918514b2fa0bc2e11f61b63b33101e733b00002f00304203a0300550500490440110b006706003c05b1d01d72f22f13b319c3b3,
0x1e31e63d91da00008607f0550580693dd0c20c331f32030730700007c05705101f08708c08b08d0460050490440111ba0bd14e17135b0ba3b42de10619318e3c41ba00002d05805705108c08d08a08e06405e01f0720780b60b835b10310532c31e14b31e00008c08a08d02b01307306d02802303405705101f03102e00407706a04f14510333b1ba30738a3900b411d35b37716c1ba00007c00508207b0270b311335f1ba1ba00008108706408607b08c08b08d06905705101f06505e0270b00580c10c44523a53601060b93ca3000c233b00005f02800e00c07c08a00508608207b0690810870650270b006405e05808c08b08d05705101f41e4262204502cb0b31a733b14510311336035f0b92ca1ba0c10c43003a50c21063ca2ca00002d08c08b08d06405e01f06105d00c02c02a07e07b00d01b01900f00e00a01a0170080b044f2ce0c010644a3a53a329c2e11d41ba1e33581771752ef1ba00001200907705304f00702307206b01e06a07406e03207606f04804e04d04208207d029,
0x8b08d01308607b05106205806505f0280b030919d4540b92e41113502cc1062cf3ce0bf0c230819d0000914632e400000e00c00506505f05505001106106a07807306d0282204584264322570d41f125f42725700002b02801300e00c00523445042122045000008607f0550230624543740be0bf45245400008207b06505e02741f41e2c141e00008108708605508207f02b06906502805f0200b005805705108c08b08d02506405e01f01d0c10c44523743720b93083060c23ca10619d3a546310f33919d0000120130100040b00bc3093390912e430900006105d05505001107f02b08202706a07807406e03207306d02800e00c00504b02106806604d04707606f04804a04401707507108c08a00601200908d08b08e08108707e00d08607b05105405300f06901c01506502906306001a0b002a01b04103f02c04003d0222ca2a42c143242c41f1ac2340d41f125f0de4274492202af2bf2530e00ef29131e1451031ba0bb0bc2e11b61083070c10c44523583601da17b0b917e30d30c,
0x2e04a04301604204103706806604d08605107e00d05805304f00708207b02701301000400906405e01f0540b230c2a32b32ba4620f80f92bd2bf3ed1513ce3c92cf0c216b3a737615041d1f846a1953ed00008c08d08b08e08207b02702d05806706404005705001e04103f02c02602500106305c0161061083a70c00c23ff3e91e61c83e515100006206908607f08c08d08b08e08202705505001102d02500103702f02605705101f07e07b00d00e00c00506505f02804f05401301000403302e00b0b00300bf0c33dd1061083a72cc3e70c01d11c81d53ed3a322033511111c3762e71513ed00002b02801307606f04800904e04d04206206908607f05508c08b08d08202707e07b00d02d02a02600c05b41e45025738a0e015024733830c0bf0c33dd1063a73a32cc0c01d327f12609146530c00008c08b08d06405e01f08207b02702d2cf1063a53a70c030c00008605107e07b00d05800f00e00a0650600290b03ce3c90c21d930d2cf00000f05505201327b25243935000006904f08c,
0xef0911a23ce3c90c20c33a72cf15041e2b32ba0f80f92bf41d1f846a1952ce00008c00a01908207b02702d05806405e01f02c02a01b03502e04a04308d08b08e06806604d06305c0161061a21a33a70c00c21b23a54502b34620f80f91082bf3e51a200006207800307e07b00d00e00c00508d08b08e0550500110bf1b218441e25714d3a34321d11083e71b200000c02c02a01b08d08b08e05705001e05605101808808007103702f02600907406e0320b02a32b32ba4621083ab3e93eb1841d515030f18400008607b05705101f08136035b0b73ed00006900607c07e00d07b0b002d05808d08b08e0540b93ed0b10b344f1da1453582ce0c00c24621081cf32211c1712ce00000c02c02a01b03502e04a04301604204103706806604d06206908607f08c08d08b08e08207b02705505001104f0260250013ed1da1452a32b32ba4620f80f92bd2bf1510bf0c33dd1061083a72cc3e71111c80920983ed00006505e0270b005808607b0513001510c23ce15100001202600c02c02a01b035,
0xef0911a216700008607f07a07e07b00d0550500110b000e00c0054621f344245025714f44a3a32f21d114f00008607f0550b008d08a08e37431610544a46245014b00005107e00d05806901900f00a00e00c00508207b02708708607f05508c08d08a08e07803002f00900307206f02203502e01601a0170080b001b3ce3c90c20c31db1d91d13cd2cf0ba37410310514b4621f34354502572a115014d33d0f82ef1583cd00005705202005001108607f05507a07900102a02600c04a04401706305c0160b007507104103f02c04003d0222cf36335237427e1671700ef0912ee2911833702cf00008d08a08e02505505201306305c0160b002c04a04401710512b4390912ee27e1400ef2cf00008c08a08d0060120130100040092ce1031453393380b10b245c3764351502ce00000601205201305001107f05507a07900103002f00308704401708605107e00d05806908207b02700902c02a01b03502e04a04301606806604d06405e01f0542ce3ed0b10b236238b35237427e16716e0ba,
0x2d05101f05705001e00601202602500108607f0550870b645135b3540b10b21663742e40ba45100008c08d08a08e10345112c1da23346210545100000601208d08a08e00706a05505201307206f02204a04401702c02a01b01906306001a0b10b238b2e410512a12c4621f34394502570f127e33d0ef17f1f533712c00006208700605201308d08a08e08607f05506105d00c07606f04804e04d0420670640400b50ba4510b138b1054621f34424354502572a42b70e024742e35c4510000860510b008c08b08d08a08e05705001e05402a02600c07e07b00d1da3024512c52a32ba4621061053c938219517032845100000607c02d05801f08c08d08a08e05001e05705202008702a02600c08605107e07b00d0b00540bb0bd2ce0b60b81671da35b2a32ba46210310523338238c0ba1701c62bc3022c52f91951c600000601201308c08b08207b02705808708d08a08e05705202005505001107a07900103002f00304a0440170b10b238b3cd1063a70c214b0ba14f10536335227e16716e,
0x601205201308c08d08a08e08607f05508706105d00c07606f04804e04d0420670640400b10b238b30910310512c4621f34424350ba4502572a42b70e024742e35c25700008607f0550500110870260250013743520ba1662e43090000060122ae0b10b23092ae00002c02a01b08c08a03502e04301604204103706806604d04704a04401707507103f02302201f00d06908607f05505201308d08b08e1da1452b32ba4621030f80f94542bd2bf2530b90ef2912ae0b43564231fb0c33dd3f31082ae00000e00c00503901e04f05705202006706404003b16f09435311146a42342e1194230002ae0ac2ae00005808c08a02600c02c02a01b03502e04a04301604204103706806604d06206905201308607f05508d08b08e1500b80b94511031f51da2a32b32ba4620f80f92bd2bf1510bf0c33f33dd1081510000060120b10b219d1f50000060121453390b10b22e445100008c08a08d0060120550520130094514541031453380b10b245c38b4351501500000060123ed0b10b2454454000,
0x7406e03208108706907e07b00d02c02a01b03502e04301604204103706806604d04704a04401707507103f02306405e01f0b04202ad3500d41f10de1c64700c10c44521e21dd4540b94511f51da3582b32ba4620f80f92bd2bf2530ef2911790b41fb2fe42335000008407f03e00e00c00504e04603b04904401119d37316f17935117900008c08a08d0060121031450b10b245c1dd4351dd00002d05807b05108c02c03502e08d08a08e04204103706806604d05001e05705206405f02006202500102a02600c08607f05503e03808503f01904e04603b04901004800b04a0430160b001c01b0150b60b82573601da1032a32b32ba4620f80f91052bd2bf23338238c3f50b516617039a0913791c51781792eb2e92ed1e21e200001202d05800c02c02a01b01301000408c04301608a08d08b08e04705101f05001e05705202004a04401706208702602500107507103f1510bc2ae0b60b82571da47035b2a32b32ba4623e01030f910510825338523338238c0ef0b50ba16629123d470000,
0x7f05538b3760b910d16c16b38d2f00b71973012d90c21083dd16c00006c00305505201301000403e03906900900700204203a03006405f02008100607c00500a06e06b00808202908307d0320700370110b00b113212e38b37618937d0b916817338d0b72dd0bb0bd2cc18e1902f030e3101971c42d93d40000620692dd0bf0c34682dd00006505f0280b008d08b08e0580370590520312dd3081080c21c43d42dd00008108706405f02008d08b08e0c10c43d23f510831b0000650820870aa11b31b31c0ba31c00000701400a01301000410e11b11734d11b00007b05108607f05507807006224c40b27741523f23e27600001400903403007006c01207406e0322752762770f227700007807706921824c0d923624c00000900202101d00702602500107807006206605d02f07704f06a03503201a07507103f05505201303c05405300f10127109b1ee1ef0ee28e0d926426521329e0f72a933629b10935023623f22526e21c1f14660dd2834672423f64390d12ad33600005405300f06a,
0x21323c0db25100000700200a00900601501400f0ee2642740a40e70a50f70fa2a94602ac26400000200100603002f00302a02600c06502804704600a01301000407606f04800b01b07101c03502e04301604a04401705405300f04e04204b03606806604d07406e03208d08a08e01202306205e01f06405f02007006c00507206b01e26126c26d0a40e72710ea0f72702a941024f22d4300e00d524e25423c0fa0f80f90db2ad2522be2bb2bf0f231c1050930b20b40b514538638d11e2511133832510000550520130693d414546e16c09338b1890b92dd09300000a00505505003e03901106907505a03f03b01906305c01606706404007706a05304f00706e06b0080b011711337f37d0b918811917837b42e1d83bf4681cd1cc0932f009300007c00a00503e03901102d05803b05705001e06706404008c08b08e0bd2cc18e19016c11344f37d0c00c21193e942e10716c00005201301000406900107706a05304f00706405f02006e06b00808107008207b0270110b005808d08b08e086,
0xc03501603102e00402403700f04b04702107406f03307606b04402c07806305e01810512b38c38b0b20b532c23337820c2a40f83770fa20a1432522af32a0f30fe14025f40523300002a02600c0e727b2700a741600000200100600503000302a00c01000401b03502e04301605405304e04204b03606804d07406e03207506c03a07f08608302d05801501400f07606f04807107001c04a04401703702f02606505f02805702008d08a08e05903105505201306606201203406405e01f26426126c26d0a40e72710ea0f72702a924f43024e2540fa0f80f92ad2522be2bb2bf0f22780c62182514154164480b60b82342320e023c0db22441012438c1053683621820b211d32c11d00000607c08607b05100500a05705001e08c08d08a08e06706404008303208407d03c0420b10b332f11311738210410542e36d36f12412400006506002903203702f0260d94120c62240c600008607f05501501400f07606f04804300b02602500107107001c04a0440172184154482342322510e00d5,
0x2c02a01b07107306d02838b10510435436330917017227b27e0bb0bd4030f00ef2204582903701832cf3172b32594272cf00005806908202705401907e07b00d0c20c33a72cf1951a33c92cf00008607b05108d08b08e0190500170590560350b006605d02f3ce1081a33e82cf3171d63170000260250010a42620ee24d24d00000102d02501d07706a04f07406e03201f05001e05701202a02605201307e00d07606b04a04401708700607c00e00c00506405f02004003d02204d04b03604103f02c04908504706306001a07b05108d08b08e01908607f0550620f741609b26226721c0ee0de23335b3543630b217027b27e37430938b4030f00ef0ba0bb0bd2204582903330fa37023424518331a32a1631563371823ce1081a33fe2cf0bf33700005806908207b02705401902402201f00d0c20c33a72cf1951a31983c818200002c02a01b02b0280132b320642141500004a04301607606b0440710f90fe25932a00008d08a08e02505702005505201301206206401f05f05c03606105d,
0x5d02f03302e00b0b03ce1081a33e83e51d11d62e71a300002a02606105d00c07e07b00d08d08a08e0570520202a32a445818940310527b36333700002d0580b60b82cf2cf00002600102d02501d07706a04f01400f01c01b01503502e01622409b26226721c0ee29e0f72ac2b10fa4200f84442220000a40e72710f727b24f22400002500103702f02a02600c03302e00b2132242220d321300002600102d02501d07706a04f07406e03206208705201308607f05508d08a08e41633709b26226721c0ee0de2cf0b50ba38b3741052cf00001205108d08a08e02505702005f05c00406105d00f04b04702107e07b00d04a04301607606b04400e00c00507406f03306405e01f03705905203102b0280130362cf0b235b10512b38c3782ba2a40fa2522af4030f90fe2203170d40f340714323439142120c2cf00007806401f06305e01832a25f40740523441531700005501308d08c08a08e05001e05705202003702f02600607c07e07b00d07606b04a04401700e00c00504003d02204103f,
0x2b01307306505f02806405e01f07206d02007842142742623440740f25f40f00002308105201308607f05508d08a08e16e0b40b738b37410516e00000f07e07b00d00e00c00505702005505201304b02101206204a04301607606b04404704600a0693370fa25240322016e38c38b2b72ba2af0b20b51890f90fe2de3170f027a4541fb4680c316e00000607c07b05108607f05508d08b08e0bb0bd3543ce3fe10845400005806906505e0270b00c20c330035400008d05101f05001e05705202000607c01200200103002f00308607f05507606b04a04401708704103f06505f04b04702108c08a08e00c02c02a01b07107306d02810545435b3543630bb0bd0b216516e27e3740910f00ef0ba29032a3352af1041141a32b325942716e00003502e01604e04206806604d06405f02008407f03e05806908202705405a07e07b00d06705c03808d08b08e0f82be2bf4242344141a30c20c33a719519b3c93e61081a300008607b05108d08b08e01905605001706305c01600e00c005066,
0xf07e07b00d00e00c00506502805404f08d08c08a08e02a01b03502e04301606806604d04a04401706405f02004103f02c04003d02208407f03e05a0fa25240322033511c1110913713561fb10510440f2b32ba0f80f92b02bf0ef4242902343704141251fb00001301005f05c0040120693763780b22c12de4541fb4680c31fb00007606b04a04401704103f04b04702106405f02001301006806604d01203501603102e00402c02a01b02f08d08b08e08607b05127e0f00ef29032a2af35638d3762c12bf0b20f83772de2b31154540942e146c3541083ce35600008d08c08a08e01f00d04003d02201204203a03005a08407f03e00607c07206d0200711051043563700b21731254634140bb0bd2341a342525935600002308101000408d08c08a08e02b01307306d06505f02806405e01f07606b0440780b40b737610510437142142742640f23427e4070f025f37100002c02a01b03502e04a04301603706806604d08307e03306405f0200362b32ba0f80f925b2bf371424121371,
0x3c546c09209625900005806906505f0280c20c33ae3ae00001301000406906505f02808c08b08e02c02a01b03502e04a04301606806604d1d42c14543e04684690c33ae10740f2b30f80f92bf1d400001301000405c00607c06907e07b00d0b005505001106105d00c1b73e02d80bb0bd0c32f93e71d41d400008d06908c08b08e05402f06505f02803300b0b002c02a01b03502e01606405e01f03010816e4684690c33543ae0941071951154262e72b32ba0f83861b71b700000607c08607b0510bb0bd3543ce16e00008d08c08a08e08605100f07e07b00d05410510436042025240335811c1fb00006902a02606105d00c07e07b00d07606f04e04d08a03502e01606505f02808808007507103f01205405b05304700607c08c08b08e04604901004804300b0b006201501400f06706003c08303208207d0290420410372cf16e0b91fb2a32a44581894031f80e02522474200d23461040f81453353383394512b92b80b217b17d0910bb0bd4651071932eb2e90bf1df3fb3fa3f91e81e8,
0x500111d40bc0942d60961083c51d400008105101f05705202008d08b08e1d40c13ca3f41081d400007e00d0b008607b05102d02a02600c08d08b08e05705001e44f2f93ce0c01d31083e91d400003502e04a04306305c01604e04d04203f03b01903e0380100f80f937b2be17837937900008207f02b02c02a01b03502e04a04301606806604d2c13982b30f80f92bf25900000607c07e07b00d0b008d08b08e02d02600c05601705705001e02c02a01b08207f02b0bb0bd16e35444f2f91080c01d31e33e83e92b32b739816e00007606b04a04401701904b04702106305c01602c01b06505f02800607c07e07b00d0b008d08b08e02d02a02600c05705001e2de1d427e0f00ef32a1342af25937b2b34264270bb0bd16e35444f2f91080c01d33e942700001301000408d08c08b08e08607f0550500113e01081073ae3dd3c546c09209642700006806604d03502e01601301000402c02a01b07108d07306d02808c08b08e08607f0550500112c12bf4540f83e02b32591084271073ae3dd,
0x7b05102306205201308d08b08e08607f05501107606b04a04401707a07904b04702105705001e0014032204580fa16e3600e94271d40b40b52de3f346810827e3dd3c50f00ef46c1c932a2af38210d0961d400005001108607f05500100c37f39a10d1142b70911d41d400005806904f05406205001108607f05505c00400102f00c08d08c08b08e03302e00b0b006405f02003601202201f00d0c20c33ae18c1954270b525937f39a3e210d1151142b71081072e74243dc1990bc3c842700001201301000408d08c08b08e08607b0510230090650600290b000f00e00a0073540bc3e01081073dc2c12593890b41b630d17512a42742700006502802a01b04301606405f02004704a04401704103f02c05a04003d02208407f03e0814262b32ba0f94242532340ef29041419b3d93dc0c13dc00004f05407e07b00d02302c02a01b08207f02b05f0280580690650b008c08b08e0b911111c0913584270b416e2593792b33984262b71d40c20c33ae2e210716e0000120100b008d08b08e055,
0xc00501900e08d08b08e05501105601705705001e06202c02a01b08207f02b0fa2524031952f93c916f17710837f3803820b52b32b72de3fd19500000f07e07b00d00e00c00505408d08b08e01301005f05c00406208607f0551d40fa2524032203ae1951d73c81083e03e22de2c10b539a3c800007e07b02201f00d0813c93c80c13c800001201301000400e00c00503702f02608d08b08e03302e04203a03003e03901103d03800b0b00410bc0943e016f0961721082e71d73c32e81441d700002606105d00c05f02807e07b00f02a02201f00d08c08b08e06505e0270052a32a44583f74031f82521393264201073ae3a61130941d400002c01b02a00f03502e01608808007d07f02b08207b02704600a02306208c08b08e06906506002900306c00505b05304707606b0440b007107001c04f0070560510181451fb1d427b2872552520fa4200d23460f82b93953983881760b40b52de4542e14684691070c33543ae3b11b31b91131e12f709418111112a35935900007e00d00e00c005,
0x8a08e07c02b08207d02902306200f00e00a08607f05507e07b00d0b002a1481451041890b33983950b40b51752de3590912e23d046c44f3dd2f91a53590000580690650b000608c08b08e0050c20c33542e20bb0941073ae1132e200004f00705705101f11112a35b35900002d05705101f08d08a08e02505806906505e02700603702f02603102e0040b60b835b10512b0911953590c20c31483a60bb0941d417237714800008c08b08e05b05c0430b006810719c2d82d71481480003d03c835900007c08705f05c0040b30ba37819500000601201000405505201308d08b08e0bb0bc3e03d01083d000007c02d05808607b05108a02500601205201308d08b08e0550500111e80b10b33590b60b836010512b0911953c80bb0bc0943f30961083c509600008607b0510b00814723020c13c800005806900607c05e02702606105d00c02a07e07b00d0b008c08b08e05405300f0650600290c20c33c80bb0bd3a61952a32a44584032521394202f91071e03f819500000f0540b007e07b00d,
0xd0b008607b05102a46c3012f93ce1a51a500005806900608207f02b0620c20c31ec1891950b13981450b52e21ec00008a01200607c07b08c08b08e05b08207f02b06505e02706705c03802300306c07707505a07606b0440b004b0470211041453380b10b20a60bb0bd3a710719c3fd3ef3e60be14d1531ec0921602f717c1ec00006906103502e01607e00d07606f08808007102c02a01b06405e01f04a04401701200607c08b08d08c08a08e08607b05105505201305804f05405b05304707f02b08207d02904804300b0b001501400f0962b52b42ad0fa4200d23464580f84031f80e02b927b28740720f0ef3590b10b228a0bb0bd29c1071481893351051043ce3623383390c218c19c17b17d3fd3f92e91df18c00002d05805705202001301000408d08a08e0b60b843736337610514800008d08c08a08e05505201306905405b05304705f02804604901004804300b0b006201501400f02a0650600291891051043623383390b917b17d0913351933e42e90bf1df1a53f833500008c,
0x7505a03502e01608808007108407f03e02d05802a04104003d02208c08a08e09b26226721c0ee29e0de0f718c4621f32a44584031f80e027b2474392ad4200d234620f2c00f82b94413950b60b835b13914429c33c10434600005202005705101f00636335b0b135b00002504108407f03e06705c03806212b14419539937c0b529c00004f08c08a08e00607c08207d02900729c3391111041890b10b33ed39512a39500008a01200607c08605108c08b08e04e04603f03b01904104901007b02708207d02902306c00300f00e00a04b04702104a01604804300b0b001b0911ec1b91041453380b10b20a60bb0bd29c3ce1073e61de1dc1ad3e43f03f90be15314d1d909233d17c2ed2e915829c00007206f02205705001e0b005433d2f515a33d00006705c03e0380100623e63e30bf3e600007f02b08207d02902306201501400f00601301000400508c08b08e06c07202007306d02802d1891950b13983951452e50b40b517a2de1a50bb0943e01131071b93ad3af0c01b900008202707e,
0x1d11141152e711500001202305101f08d08b08e03405705202003102e0040360ef0bc0be3ca1081a83f43e120c3e100001000402b02801308c08b08e3e04693a91070ef00002d05808d08a02502c03707c08305908607f05503606205705001e02a02600c00601000402b02801308c08b08e0b60b835b10512b1401430911480ef0b339c39a20c0b53822de1702ee3c80bb3e04693a91072ee00006906305c01600607c01b01900e07e07b00d0b00c32ee3ae0bb0bd1db2f92ee00001301000408c08b08e3e03ae1073ae00005705202003102e00403638c37720c0ef0000060120b10b214814800007606b04a04401707107001c0f00ef28b28b00005705001e04b0470210444334562af27e0e527e00002600102d02501d0a424d26226732124d00008605108207b02702600102d02501d11d40b2180d921340a3462a90f70a424d26226732111d0002223460a40f741634600002600102501d06a04f07406e03206105d00c07e07b00d07606f04804e04d04205505201305405300f05b077,
0x4c0b007107001c38a3762b42a32b316516916838b0f80f90b92be2bf30d37d1cc1e11873e53143181e531400005705106405e01f40640724c27300008707a05d27329b29b00008605108202702600102d02501d07706a04f06e03206401f07e07b00d00e00c00505405300f04600a04704a04301602c02a01b08808007106305e01807406f03300601202b02801308c08a08e27611d27740b2180d921340a24d0f72a922241609b26226721c0ee28e0f50de4074032342204580fa2ad27e28b27a2533a00f92b32b941542140532a0f32ee3200b10b233038a10440300008c08a08e05806901207c0621451043910911150c20c31113ae3204590bc0b32593540b532000000607c08207b0270b00870bb0bd3543010ba11100004f00101d05701e05505001103403605203108608305907c11110d10f3ed38237f13d20c39139c0b339100000607c07b05108d08b08e07f05502303408608305903605705001e00e00500c02f03302e00b0b00913e10bb0bd3ce1083fe0be1a840020c3e9092,
0x2706305e01805905203108508808007103702f02607606b0441e53482ba38a10431827323436b2d020d2b52a40fa2af2040f90d920a0dd24522520c33f40940543f1492922720f020d00006502805f05c00402602500108807906a02101d00707606b04408504c04902b04d03604b03503201a04a04301602443d43109b26226b2170f014933f24520d0dd0f920a20d00001301000400300200127726443026131800003002f00300200100f1e526426d2610ab0e724e2520fa1e500002801000405805402c02a01b05505201303504a04301606906804d06405f02008108207f02b01d06505e02706100c06605d02f03302e00b27323426f38a3762b42b32ba38b0f80f90b92bf38d0b734010f09b0e741646040909c2232250d31e500008d08c08a08e1051042d036b26f00007c07a00527d26f27d00002801000405805402600c02c02a01b00300106c06a00900205505201303502e04a04306904206806604d06506002903e03901104f00705304705b05a04e06305c01604902b076073,
0x45620745600008706906105405300f06502805f00402602500108807902101d00707606b04400607c08500c07706a04f08c08b08e04e04603f03b01904901004a0430b006208006305c0160560510180240ba1922b52ad43d4310fa43709b26226b0912e42170f00bb0bd0d91492011f821c2cc10739f3f63e61de1dc2eb2ed0bf1423e540420a19200007406e03204d04b03604a04301610039f2bb0f939f00005505201307a07900101c01b01506505e0270160240560510184391922630e74162854090e124c20a40419200008807906f03302101d00704e04d04200607c06100c03d07706a04f07507103f05601805505201303501a08c08b08e08003b06605d02f03607406e03208202708607b0510580ee0a728b0f509b26b12d0f32170912e42960d90bb0bd0e42a42011f80c821c2422cc4043310dd10714219222520c3e63f61001ea3f03f10c21920000390e43a03f60e400002801308c08a08e06905406100c04702104a04301602403503201a04d04b06605d03604c04902b065,
0x2bf38d0b734010f4184170ca22f41800002d05505201305802a05405300f08207f02b07a07206d02007906a08808007107606b04404a0430160850b60b838b2b42ad42c0fa2b725024e38e26b2b90f00f925e3ec00002d05805708d08a01000405506c06906105405300f07a00108806a07900207606b04406505e02702101d00706605d03201a07206d02007103502e04a04301603002f0030850590520310130b008c08b08e20d0b60b836319210537638b1692b52ad0fa24e09b26326b12d4371290f040927324c2342170d92362250dd2bb38e20b0f80f90ad2a125e4113ec45531b2db44b10712900000607c08c08b08e01907f0b006305e0180620bb0bd2cc1071912df3ec0bf3ec00002403502e04a04301604d04b03620a0f80f92bb2bb00001005505201306906105406502805f05c0043483182b72ba27323445619237638b2b543d43143719200008c08a08e08607f05510419234219200006505e02702602500107706a04f07406e03205421824c0d940941609b26221c0de1f8,
0x2630ab0e724e2520fa41800008d08a08e02d0582732344181052d01220b60b835b41800008207f02b05805402a3401222b436712200002808207f07a00108807902100707606b04408500e00c00504c04902b04d03604e03b07706a04f03503201a05505201306901d04b02400607c01904604a0430160b042142c0f609b26326b2170f00d925e22042b1f824523021c0dd2c70f53620b943a10f12211f0912e40bb0bd2cc1911932ed12200007406f03303d04e04d0420f30c82962c700004a0430160e724e0f62c70eb0ad4530f600002600c02c02a01b03502e05e02706505f02b01305505001108507807a07900107306d02804a0430160880800712a32b30f80f925b40936636124c46641925e23628b1272633670eb29236700002a03708807906a07406f03341625525b26b0f325b00006c06a00202805805402c02a01b05505203502e04a04306904204103706806604d06405f02008108207f02b01d03e03801301000401603f03b0193761693ec38a2b42b32ba38b0f80f90b92bd,
0x2500108807907706a04f07606b04407406e03204704d04b03604a04301604c04902b02c02a01b21824c40942041626209b26b0ee21c0f00de2532450f942b2b342000008d08a08e01000402805805402602c02a01b03504a04301606906804d06405f02006505e02708108207f02b05201305505001101d00e00c00506605d02f03302e00b12911212210537638a2b42a32b32ba38b0f80f90b925b2bf38d4090b724c34042241910f2202250d31120002d012212200002d05805702008d08a08e01000405505201305405300f08807902101d00706505e02708607b05106a0b60b836310537638b3ec2ad16d0fa24e09b4372174090d924c23632f11211200003002f00307a07900100f26426d2630ab0e724e2520fa21900005101f05705001e03002f00307a07900100f2130d92180d640640226d3182630ab0e724e2520fa24400002501d03703602d02c02403502e0162192442400d60d600008207f02b1294183483182b72ba27342c23412900003002f00307a07900100f41826426d,
0x7906a02101d00707606b04408500e00c00504a04301604c04902b04d04b03604e04603b03002f00303200f36b18842119109b26326b2170ee0f00d925e2200f942b4532452302a12c70d025219100006505e05405300f05505001100e00c06605d02f03302e00b02101d00703503201a07507103f03c04e04d04204c04502704301601c01b01500501904604a0440170b00e724e4160fa4092ad2524190ab1132202362250d32170dd2421180c72964080eb11a28546e46c3542cc46818e1911932f319100005805402600c02c02a05201305501102e04204103708505705006706404006505e04c04502705b04e07707505a03f03b06605d02f04b04702107201e03503201a08806b07606f04807a07900104301601c01b01500501904604a0440170b02b42a32b34224190f80f91132bd25b25e38239b4094081871881782252353830dd2600f00f42630eb28546e46c3542cc46818e1911932f318800001202306206405f02008d08a08e1120b20b40b545a38d10511200006505e027026,
0x1132202170f041e1f825e2252a042b0dd25a23011a1182c73970f510535a3520b941e00002d05808a02a02600c07a02801308807906a02101d00707606b04408505d04c02b04604904301002501202306206405e01f08d08b08e0b60b835b1051882a324e25042109b26b2452170f041e3860d925e11642b11a37a12b3f20bc0be0bf3ee3cb10837a00008607f0550b005802b01306505f02808d08b08e1f62f131b3160c23f23d31083f200000607c0050460490440110b00bb0bd2cc18e1932f12f100005405300f05201305501105705001e0050fa2ad42241938211318800002306208d08a08e06405e01f05808607b05105405300f05201305501105705001e0050b40b545a2de1053861910b832f24524e0fa2ad4224193821130d000007a00108807906a02101d00707606b04408504a04301602c02a01b02801304c04902b03002f00300e00c00504d04b03604e04603b03200f09b26326b2170ee0f00d925e0f92b345342142b2a12202452300d02c725224500002801307a001088,
0xab0d32170dd2422bb0c72964080eb28525440c46e0f80f925c2bf3790b40b545a2de46c10544b39b1071784680c32e02fe1982e00000550500110054683e718e46800008c08a08e00504605505001105806901d08207f02b0b012010411311a37f0b80b937910f2de46c2f131546937900000607c4204662b72c11120b10b30d012037a2a02a000002101d0070d921709b0a709c0a700005405305201300e00c00500f06506605d02f03302e00b02100703503201a07507103f01903c04e04d04204a04301604601b04c04502708d08a08e05505001106906305e01801d41e0fa2ad4221132202a00e74162524090ab2362250d32170dd2421180c72964080eb11a25435d10537f0b937938410f1912de2a000007a00108807906a02101d00707606b04409b26326b2170ee0f01f84532a02a000002a02607a02801308807906a00e00c00502101d00707606b04408506605d02f03503201a08004e03b04601904c04902b08d08a08e06305e0180550500110692a324e25042109b26b2450ee,
0x7507103f08307d03503201a02f2801350f32c713d2423960dd20228000008607f05506239a3790b52de19800005405300f04707406f03304a04301602c02a01b08808007102d05808607f05508d08a08e0fa3a02ad2522530f30f92b32b925c4690b60b835b39a1053a000008207f02b08c08a08e36b39810446900002306207706a04f06502707406e03200e00c00501b06305e01802b02801308c08b08e0b40b52de37924c21c4090de1f82202064052ee25c4692e13a910725c00000607c08207b0270b008607f05502d08d08b08e05705101f0bb0bd3543013fe0c01083ca25c00007c08c08b08e08202b08607f0550584680bd44b1073fd3fe0c237900008c08d08b08e08108706405f0202e110710844b0c10c43d246800006505405300f02f06105d00c03300b02101d00703201a07507103c04e04c04502701c01501b02b02801303502e04a04301604206806604d02306208d08a06704008c08b08e03f03b01906906306405e01f0b00240e724e4160fa4092ad25224c236225223,
0x4a04301608808005605101807507103f00f07406e03203002f00306401f06208607f0550b005808c08b08e05f02806505e0270060b60b835b32f1053c82b725e0f92b925a4042422c72521002a13860b53ee1f631b31644b0c21073f73ef0bb3c800007c0bd31b31b00001202306206405e01f08d08b08e0bc0be0bf3cb3ee1083ee00005405301202306206401f05808d08b08e05e02706506002903002f00307c07406e07e07b00d0b007707505a00f00e00a08407f03e08307d0320420410371982ad2d819e0bc0be0bf3c83cb0c21083ef4593f82a10bd1d91002f92c01753993961853c800007c08106405f02008d08b08e0790130100041f62df0bd0c13d210819e3e019e00007f0b008c08b08e44b2df1072df00006205505201300507c05c0b008c08b08e0b52de28040d11339309128d0940bd45b2cc2d81072d800002500706502706605d03501906405e01f06306001a03002f00307107406e03212b12a4092250dd2bb1183863932a120b10039300001500f01407406f033034,
0x2b72c138d3a000006906105405300f05c00406405f02002101d00706505e02703503201a06605d02f2b52ad18937838d0fa2bb24e09b4372174090dd2253c800002c02a01b03502e04a04301606405f02006806604d2b32ba0f80f938d2bf17600002a02606105d00c2a32a41892b900000607c07a00108807902101d07606b04402a02606105d00c06a04f08c08a08e02306206505e02703002f00303502e01605405300f07406e03200707107707505a05505201305605101806705c03801b03b0b10b32e009b26326b2170ee0f03a02a32a42011f821c3c836b1041760b40b545a2de3872a10f82b93792ad0a110028012a20b2c040d40437c2541192c72c000008808007406e03205605101800f07507103f2b925a1004042522422c72b900008504a04301604c04908808004704600a05605101807507103f00f07406e03206506002903002f00306908605508207f02b0b00584692b725e31b0f93972b925a1764042422c72521003942a10b93ee3163150c217600002d07b08d08a085,
0x6906105402105505201303503201a01c01b01506605d02f07403307606f04804e04d0422b91890fa2b52044390dd2852250af0f30f40ee0e429645800006502602500108807706a04f07606b04406e03200e00c00505400f04707406f03304a04301602c02a01b06305e01801202306207900607c08607f05508c08d08b08e08207b02705705101f02d2192732340a72a02c03a021824c40941626209b26b0ee21c0f00de1f82204582070fa2522530f30f92b34532064052ee1e50b20b40b545a25c2de12d0910ef0bb0bd3543fe1071083a73ca0c012d00002d08d08a08e05505201301000406906105802a05405300f08700c08607b05107a00108807906a02101d00707606b04406505e02706605d07803201a07206d02007103502e04a04301603002f0030853a012920d0b60b835b10538b3762b52b42ad3c80fa0ba24e20132f09b26326b4372170f04091f82251270dd2bb38e20b0f80f92a125e3ee19e3a000001202306208d08a08e06405f0200b20b40b545a2de1051763c8379,
0x2de37c2ad43913c1352e210d2ef44b28d1070c22e337c00007c08108706405f02000900302c01a0170080b00bd0c10c446c2e13d22951b61b31aa2ef2ef00007c08705f05c00405505201308c08b08e0912e231128d0bd0c43e23aa1072e200008607f05508c08b08e44b3fe10728d00000503b07c01a01700808407d03c0b004103f02c11311928d09209409a0bd44f2ef3111e631100006506002900705505201306705c03803b39f3942803f612a40d37c11937c00002d07b05102503708605905308307d03208407f03e04700e00a03b01202306202201f00d0b005805401501400f0650600290b60b835b32f12b14309139c2ad39f2d83963f63991361751192df0bc0be0bf4722f80c21bf1df3f84720000490430100b007c08c08b08e08505f2df1f62d62eb0bd1071b039e2df00001301005f05c0040624584373763780b545800005405300f02105505201303503201a01c01b01506605d02f07403307606f04804e04d0420fa2ad2044390dd2852250af0f30f40ee0e4296204000,
0x8502101d00708207b02707706a04f08c08b08e06505f02806933640329b27d26829e0f72a942c2242ac2b22b13b209b26326b0fa0f80f92190f02a32b62a125e27331b3ee2340d621741f0d944421c44b10738635b26f38f0b93f72a300000607c0b10b32e535b00002d05808d08a08e05e01f06405f0200060b60b835b1053f738638d0b138600006208708607f0550b005808207b02706505f0280060b50ba1f63160c23f03f70bb3f700007a0790010a42630ee29e29e00008107901d26829426800008207f02b08808007106100c05c00406505f02807a07900102a01b04103f02101d00707606b04407403306f03d03503201a06605d02f03608c08a08e02d05805605101802c24412d3483182b72ba2730a723442c4562bb4042922042a420143143d09b2632872902170ee0f00f30c90c80dd22520c37c1041291450b60b835b32914042c0000060120b10b212912900000607c02306205405300f05505201301c01400108c08b08e0580820b04580b10b34724691452e50b40b545a,
0xe709b21521d2140dc09d09e2310a00a000007900107c00508707a05d05f05c00427026446021422122609b0e72710a34010a300005705101f02101d0070d921846024109d4060ee26546000008807906a07606b04401301000405405300f01b04a04301604b0470210e727146009c0a321d2730dc28c43024e0fa2ad0362540f92af44846000004a04303502e01604d04b0360eb0ea29303600003002f00300200103502e01b04a04301605405300f04b04702108807906a07606b04426426d3182610ea24e0e72540fa0f92ad2af42f0d909c21844821d0dc26400007a07900121409f42f00002a02600c00600500308707a05d06505f02821509b0e727146010127009c21321e22641027000002a02600600503002f00306505f02803302e00b06105d00c2a321509b0a40e72710f727b42f2a924f46027009c21321e21f4100d322324f0000030010090070022122150d921500001400f06206101c01b01507a00108807903502e04a04301607606b04402a02600c03603402303002f003,
0x7d03c28104204103736d36f18536f00000607c05101f00500a03b05705001e08407d03c28108d08a08e0b10b332b11311711938236f10511700009b2a92242240002810ee0ee0000f72a92a900027110110100005405300f2650e728128100005805402a2650e72882880000e727b27b0000a40f70f700009b27127100009b0e70e700009b0a40a400005300705804f02526507a07900300200108207b02722109b26a2662692150ee09d26326121340a09b00005304f00726507a07900121a0a022109b2662140ee09d22100005405300f26507900107c00508707a05d05f05c0040a40e72710f72811012a90ee22424b21422122640122100008807906a07606b04408706808507c04606405f02001301000401b05426504a04301604b0470210d909c21821d0dc24b23140e28c03643025424e2560f90fa2af44824b00024f21a0a02650a40f72a92240a326500007a07900105705001e02101d00709b2412140d909d2180ee40226526500008806a07a07900107606b04408507c04627b,
0x3760b913a16b10d3541850bd0c10c431b3f43a530013f1082fc3c01e618a0993d818500008202707e07b00d0b002d0f702a02600c05705001e3012f90c01be1d33e918500005705206405f0202a906938c38d0b938d00002d0580520202a905705101f08d08a08e27b09b0b60b838c32b10536f11b11900000607c22427b2a90a409b05805101f06706404000508c08a08e05705001e0b10b346e1851190b811732b42e11310438242e00028127b09b27110128822108d08a08e00505705003901e0690540e726503b06706404031c1451051133823810b913a11935446c42e36d11900002302d08207f02b28822108d08a00505505003e0390112240690540e726503b06704007c0810870570520202a906405e01f08c08b08e0b40b637214510511337f37d0b913a11935442e36d0bd0c10c43f43a510718500022107e07b00d0b002d08c08b08e02a02600c05705001e44f2cc2f90c01071d33e936d00002d0580c00c245e3fd00008202b08607f0552240583fd3fe0c23fe000083032084,
0x3e82cc00002f0260370112240b01d51c42d91d500001407008307d03206e06b0080b003702f0261941973102f01d531000007f02b08207d0290b001431530e19430e00005806908207f02b0650600290b00140c20c331530d19434d00008d08a08e28110101301000402602500106c06a0090070020872710e709b27b2240a42a900607c22100500a05505001106e06b0080b005807726508207f02b28838d10531c34d0b816616916836f0ba2790ed0bb0bd2cc18e1902f22f00c21b13db1690002242a90a408108708d08a08e10122109b06706003c28105f02027127b05804103f02c08207f02b28806906401f06305e0180b002446e1850b70ba38d2de46c32c10531c11b36e3640b81833fd3db2fb0c32fe2fc1a92fc0000560510180b002445e2fb1a92fb00010128822108a0230550130102240a40690540e726505304f00707c0810870570520202a906401f06502702408d08b08e06305e0180b005f05c00427b09b04103f02c00106706003c27128111931c14510518938d0b438b,
0x18d2da0000f70a408207f02b2a927127b2242210230622b72ba23a3983790b40b52de2dc00004b0470210f70a42212a922407606b0440782dc2ba2af23a1890fe21118900027b2710202a90b00a42240f702331b2dc2590b42dc00007b02702f08207f06e03201501400f01b07506505f03502e01604b02106806604e04d04704600a07606f04802d08128127110128822108d08a08e0030ee06c05505001000403e0390110690540e726505304f00704203a03000601202b02801327b0a42a922409b02a0f708307e03307406d0310b008807906a40a27726d4130ea0f229d23225432a2784100f82af2bf2be22d0e042e2fc0b21690b60b731c10512e13218937f37637d0b913a16b1733080bb0bc2db3031d53bf1be31330a1ce13200007c0810870202a906502806405e01f08d08b08e02a0f703705f05c00427127b09b07406f0330b006a2cc0bd0c10c43f53083a51081be1c43c031218d30800022108307e0330b002c01b0f702a02600c0560500172cc34d30e3101d53131e31be1d3,
0x40812e0000570520200690f70a42a927127b22422138d38c2c10b91762de3791ae0000060a42240f70230b144f2590b418d18d00002308207f02b05808607b0510b02882710540e72651ae0b444f3151890c230236d0cb13a44f0000122a90582882710540e72650bc45544f0e90c20cb13a36d44f0002a927106918d1ae2de4550b90e91ae00008207f02b0b00582882710540e72653151890c21ae36d0cb13a1ae00006227108607b0510b00540e72650b545a2de18935430236d13a18d0000062242a927127b22101c0150e702c02a01b0f704a04301609b0a40bb46e4682852b30eb0ad1890000550520132a92240f722104704600a04c0450272881010a442246622d4080ad4532da00007c08108706405f02008d08b07a0ee08c08a08e0a42240f722127b2a92710bd0c10c43d21081a12da10423a46631b2c123a0000060570520200580f72210230620780b007206b01e0052a90a422427127b09b02b02801306a1890b12dc31b3f42c12590c24660b40b52112da2de3ea11346f3a9,
0x14938e10444c33f0b83313060bd0c10c445245200008c08b08e01202306205f0200b006405e01f27100522107726507206b01e1e41073fe0bc0be0bf3063cb18e1a41b13ea30600005426528106505e02728810107c08108707a0ee08d08a08e04b0470212a927127b2210a401b0f70e701204a04301609b04904401122408524e2560fa1322682190ab40923629d2da2dc0b30b70ba2d013110517618d2b72af3790f92de2540b20eb37e1492dc00005705202005801202b0280132a922438c1ae0b80b238a18d00002d05805705101f08c08a08e02c02a01b0f70e72a927127b22122404a04301609b18d0b60b823a32b1042dc12e2b32541980eb4532dc0000f70a42a927127b2212242b72ba1982dc0000060122210550520132242a908c08a08e0b10b212038b10423a00022108c08a08e0f70a408207f02b22401236b23a10418d2b72ba2dc3980b218d00002c02a01b0f702b0280132a922401202318d12e2b338a0b20b41ae18d00004a0430160a42a904c0450272881010f90ad448,
0x39b31b17844b37b10710d3e03f309535446800000607c0e726505405300f0650600292882712810bb0bd0e935436d13a17b36a36d0000ee09b06505e02728810127106602f06105d00c03302e00b09f4092252230d309f00005f05c01301000406505e08207b02710106905401c06105d00c2810a404a04301609b07802c02a01b0f727b28807604404b04702106806604d22122408c08a08e0230622710150e707007306d0282a907206b01e00500607c31843143040940a2b52a42c128528c23622329d0ab0fa4660e10eb2112b343e0fe2af2bf44845230633f36b4691040b40b545a13713e3902de3831133aa0bb0bd36d3543900002a922408c08b08e02b0280550520130582e11073a93aa0c23aa00002d05805705101f2a927b0e72650f70a422122409b08c08a08e2710340860830590b60b832b28f10445a13d39c33f0000122212240580b223a4690b830600027b07a0ee08808507206d0202a908c08a08e2710e70f704c04902b05805505201307c0810870b30b70ba2d013114c,
0x28f0000f709b24e44f44f0000e709b08207f02b28810122126828c41311600002d05808607b05122108c08a08e05705001e00e00c00506505f02b02801327b10105d01c01b01503502e01609b0e727128826544f0b60b832f1041ae38211316f41040c1162772852de0ea18946c45b3c144f00022108c08a08e02305505201000402b0132a906900101d02c02a01b0f705f02827b02e04a0430160a406506002927128804e04d04206605d02f03e03901122403503201a05a26507507103f03c28110136b1044680b425931b44f38b37638a0b910d10f2b33662dc0f80f94122be23622537d0dd1462420c744f00008207f02b2881012210f709b2810954132190ab44f44f00001c01b0150e703502e01609b27728544f0ea09500006905705001e00505d06505f02827128827b1011ae4680b938211311641046800002c02a01b0f703502e04a04304e04206806604d06706404027b27103f03b01922106305c01608c08b08e0010100040a40550520132242a92de36d4682b30f80f92be2bf,
0xfe2af23a00004b04704a0430a407606b04401b0f70e702e01609b0300030ee06505e02728810127106605d02f07103503201a02101d00724e0fa2af0f90fe2540ea26d40923622520b0dd2172dc23a00000601222105806908c08a08e02b02801301005f05c00427b2a909b02c02a01b0f700101d02e04a0430160a404e04d04206506002927128803e03901122406605d02f05a26503503201a03c28110107507103f44f0b10b223a1200b80b910436625938a2b937643138d2b310d10f0f80f92dc2be41237d2362251460dd0c724244f00005f05c01301000406505e08207b02710106105d00c01c0150e728101609b0a407802c02a01b0f707302827b07604406806604d05806928827107726522122403408c08a08e02307406d0312a907206b01e00544f31843143040940a2a42c12852360ab0e12112b343e0fe2bf28f0b80b90cb14a36b46913d1040b43922de38336d1133aa44f00007b0512a927b0e72650f70a422122409b08c08a08e27108608305903432f28f10445a39c13d,
0x28827b27108d08b08e05a26502306706404010545a0cb12045b30211311a3c10c235d1593cc3f21081af0be3ff3ff00001202327108d08a08e3650b20b445a38d10536500022102d0f709b27b08d08a08e0550520130100042a90a405a26500103e0390112241203650b60f610538b37614610d37d36500008d08a08e27107206d02027b07838d10543a3651273650000f708207f02b28810122127721941341300007c08127127b08d08a08e0b30b72d038d10523a00007c08108727127b08d08a08e0f70a42a923a44f0b30b70ba2d043c10517618d43c00005f05c01301000422406505e27108207b02728822101c0150e706105d00c0780a404a04301609b07606b04407206d0202a927b02c02a01b0f705b05a04e26506802101d00701a03c28110107507103f31843143040940a2a42c12852362232110e10eb0fe43c2b32982104522170c50c724243c00022405f05c00427b0a42a909b06505e02728810127106105d00c0f707807606b04404b04702123a3184314092a42362110fa,
0x8e22108108706405f02027b27103a07a0ee03e03901130633f28f36b4692e50b90cb14a1040b42de38e36d2e11071e40c10c446c3d21b81a13a128f00007807006223e23f23e0000e72650690610540f705f05c00427127b0a42a909b2562b543125600006506002927128128810121824c41224c00006506002927128128810135d23429d4122dc3902dc00005505201305f05c00406505e27108207b06605d02f03201a07103f03c28105b0770751010f701c01b0150e703502e04a04301604e04d04200627b2a90a409b02302d22100504601905605001703e03901122404c04502728805a26511643c4224662b72c143131b24e23a41340940a2362250ab2da0dd2420c72982994080eb2542850f80f92be3650b146e3ff1880b40b612011311a11838037d35d14635d00006905a2650670640403f21880b914639b18800008607b0512210f72a922432f1881880002882712210f72a922445a0cb1201883f200008a08607b0510b00050460e705804c04502a0f706505e0272212242a9,
0x35d0d941912e2b72ba2af3790f92540eb3060b30b70ba2d01311492de10537e0b24130002a925627127b22122406930609f18d1982de0b930600002c02a01b0f70e704a04301609b2a925627127b22122406923a12e2b32540eb45337930609f18d1982de0b912e00002302d08207f02b2240b40b639818d00008d08c08a08e28827108607b0512211051040cb32f09f00025635d09f35d00007c08108727127b08d08a08e0a42a92240f72212560b30b70ba2d023a1052c117646618d23a00005f05c01301000406505e08207b02710105d00c01c01528101605b05a04e26502c02a01b03809b07306d02828804b04702106604d22106106807606f04804300b2562240a42a904a01707507103f07c08127b07a0ee08508807206b01e08c08a08e2710e70f704904401131843143040940a2a42c128528c0ab0fa0eb0e12982b30e22b80fe43e2af2bf23e4662082100e00d52dc0a70db24228f0b30b72d013114914c38310444c3230a700006928807726508a02307206d2562a922408c08b,
0x22409b2d038f2af2bf4480f80e00db25420b0ea38e16d09137713013d0940923bf09709700004a0430a407606b04401b0f70e703502e01609b03002f0030ee06405e01f2152711010d60780f90fe2540ea26d4070dc21138f00006505f0282a90a405802509c41005705101f2182150d638f1950b811032b19500007606b04421307406f03306806604d0dc0df2480dc00002b0280550520132242a925605838a38b0b838a00009c2152150000d92182180000ee09b21309c09c0002130d90d90004100d60d60004102132130000ee09b00600503002f00306505f02827128827b10103302e00b06105d00c24c2dc21509c21e21f4100d32234100000f709b06002928106505f02827128827b10101501400f04704600a07606f04804300b07107001c25604a0440170a724e0fa41323e41241023222d0e00d523c2dc0db2dc00008207b02728810128105505004b0470212a92562210a401b0f70e704a04301609b07c08108727127b07a0ee08508d08a08e04904401122401211641340a0ab,
0x26828c03613f25437b3840f80f908f2a72af4480e00db24241414637d09010a10b10c2c337b0002710f708207f02b2880cb27721937217500008d08c08a08e02302d08607f05521806905f02827b06506002928827128100600f00e00a07e07b00d2212151051043260b40b63420b936636a0b117532832800000602200d05705101f2182150d600f0f705808207d0292812880ba0b109f32632b2191540b836c32600008607f05522121805806906505f02828827b2710ba3420b80b93660ba00001206205705101f2182150d606505f02828827b2710580b20b532b3660b80ba00007c08108708d08c08a08e06502828805f05c00427127b09b05802602500105705001e2180d62130b30b70ba17610510436634f0b81663251660002a901209b01b0f70e703502e04a0430160a406806604d17638a0b22de1950970362540f80f92bf17600027104b04702106806604d2562180d907606f04804a04401721301b0f70e707103501607206d02008807906a03102e00402f0ee03427b0a42a9,
0x7505a07406e03228103002f0030ee0e727128826508106405f0202a908c08d08b08e08504521510126828c03646e25445b0f94480e00db2424142982990f226d3c10c13f51071081c539d3f500005505001125600e00c0050e722427b0a409b08106405f0202a905705101f2152180d608c08b08e37b0e937f16f0fb28c46e3541d345b0c13f53a41073a40000540e726517537b13a0fb37b0000f70a408207f02b2242b72ba39839800027122427b2a901c0150e702c02a01b0f704a04303502e01609b0a431b1d346e0fb2852b30eb0ea0ad0fb00008202707e00d0b008607b05122121521802d02a02600c08c08b08e05705001e2563543012f93a80c01d31073e91d30000060122562242a928827b27108c08b08e05808607f0552212180bb0bc2e10fb1070c23b80fb00009b02401b0f70e705c06305e01803502e0430160a404203a03004b0470212562a92180d907606f04804a04401721307507103f08407f10122105a26503e03901122400300202602507a07900108207b027089,
0x2af0f90cd25422d03640e0ae00000608d08607b05108c08a08e0550500112240ee09b2184100d625621322104b04702107107001c04a0430160a408207d02928128801b0e70f706305e0182712151010b13f410517532f1044190ae0ce23e2af15523c0f936c25421940506300005001e21321800f0f70d90690542650e722427b0a409b07c0810870570520202562a906405e01f2150d608c08b08e25939841a2033a423e1f60b917513a1d828c46e3541d30bd0c10c43f43a51073f400006405e01f2152711010d622427b2a90a409b31b4071d327746e1d80000550500112562150d62a90a422427127b09b00300202602507a07900108207b0270890e937f1d81f646f09108f09010a10b10c2c31f600006905001122425600e00c00527b2a927101208605508207f02b0b00583a40b939a0e937f16f3f531b3010bc3163150c23a400008202708607b0510b00583013020c230100022427b09b01b0f70430160a42562180d907606f04804a04401721307103f08407f03e22105b04e077,
0x24240e31b0ad2854143cb2190bb18b37600004a04303502e01609b0a40eb0ea0ad0ad00008407f03e10122109b2810580690f72a92240a406505e02727128808d08b08e4142190ab18b3cb0c20c33143cc1083cb00008607b05122121521808c08b08e02306205705001e25606405e01f27100e00c00502f0ee08307e0330b03a81071d50be0bf3e93cb1d11a03133cb00008207f02b05505001125622408307e0330b000e00c0053151d53e73131d11d500027108207f02b0b027b0a42a922409b05802509c4100860830592212184553153bf1d50c218b3ba18b0000e709b08407f03e10122126828c41440e00005505201322406902c02a01b0f703502e0430160a40374102562a92180d907406f03304a04401721307107001c32f38b38a2593980b92b337b0f80f920e4480df0db23c37b00008d08c08a08e08607b05122121821510510417532f32f0000550500112240ee21825641004b02104a0430160a404421301b0f70e704704600a0d909b06405f02010127b2710d64190ae23e,
0x7507103f08407f03e05b05a04e0490440112132882710f72152212180e70d62650b40b60b73763184314302a42c125928528c0fa0eb0e14072982b323e0e24192b82031040fe4473422af4480b90db2423411873231650cb22718700003a00300200100607c22121521808607b05125608c08b08e0b11521650914630bb0bd0be3a83f110716500005806906505e27128807f02b0b008207b0270540e726502308c08b08e02201f00d0d62150c20c33cc3153f01a60be1073a20be00009b00f0f70d90550520132242a925624e0fa0630ae20337b10538b39837637600008d08a08e02b02801328827b0e709b06405e01f2152711010d610532836123e27728c40710500006906505f02828808d08a08e05401301000402c02a00300200103502e0430160a404e04d0374102562180d903901122407406f03304a04401721305a26504203a03007007507103f27b2a927101c01b0150e708407f03e1012210f70060b936610513a38a2593762b31650f80f92be20e44837d0df0db14617323c,
0x18700627b2a92710690540e726534124e0fa20310525939838d0b11d823e37231b3150b917513a0fb25900001208202b08607f0550b00583010bc3153160c23150000e708202b28827b2a90a409b08607f05505001122425600e00c00526828c37246e1f639a37f0e916f3f53720000690540e72651870b913a1d346c1f60000690542650e722427b2a90a409b1871f60b917513a1d828c46e1d346c1d800000632f1050b110500005f05c01301000406105d00c22401c01508c08a08e04301606405e01f10100f05a04e02c02a01b0380a409b08605507806907606b18727127b04b0470212562a90d905b0f72152180e70d626504a01704904401121307507103f08407f03e2213184314302a42c125928528c0fa1040eb0e14072032982b323e0dc0e23422110b90fe43a2af4481472270db32324216534134100002302d08105f05c01301000427b06105d00c01c01504301606405e01f10102c02a01b0380a409b05022400f08c08a08e07606b08605504b0470212562a90d906904a017,
0x23e3d20693fe3541073a83a800007c0810872562a922406405f02027b27108d08b08e0bd0c10c42e13d21083d200005001e05705202025618700e00c0050872a90a422427127b09b00300202602507a07900108207b02708946c3820e938c16f1d30c446f09108f09010a10b10c2c307900022427b2a90a40e709b06405e01f2152711010d61d346e06927728c23e4071d30000e722427b2a90a409b18731b28c46e46c17b46c00007c08108718706405f02022427b2a90a409b07a07900100900208d08b08e2710e70f72150d600709c0d905705001e2560650600290b00580530bd0c10c431b46c46f3d246e0911c91ca10827744c10e3e930d0c231b00022427b2a90a409b06405e01f2152711010d617b46e06927723e40705300006506002928827128105405300f1f61d336a17b17b0000060a409b01c0150e702c02a01b0f72562a922408c08d08b08e08607f05522121805806906505f02828827b2710bb46e2850ad2b32e11071083b80c20c33d306900009b00f0d90a42240f7256,
0x45b3023cc0c23cc0002562180a42150d62210f709b41c0a924e0fa0ae0a90000130100042a927b0a40ee0e709b05505001122421825621306405e01f2152711010d63184300a928c41940723e0a900001206218705f01301000427b06528806105d01c01504303502e01606405e01f21510108a00f05b05a04e26503402c02a01b0f70a408207b02707804203007606b08608305904b0470212180d904a04401700607507103f2562a922408c08b08e03a03901121308407f03e22100300200108108706705c03827109b04003d0220d600c0e70ee2590b20b52de3a831843143035e2a42c128528c44c0fa0eb0ea0e140710420329813d2b323e0dc0e23882112a70fe39c2af4481f60db0bb2422e11071b83a13b71c70c10c43c23b519f1c70000f709b05705101f2182151870d608c08a08e24e0fa3a846c07932b1043a800004b04702104a0430a401b0f70e703502e01609b03002f0030ee06405e01f2711010d625608c08b08e08607b0512212152182b72ba2af0f92540ea03626d407,
0x9b00f0f70580060120550132242a925608c08a08e0a90570520201872180d604704600a0d907606f04804a04401721307107001c24e0fa2031661c70b82fd0b10b238b10432833222d0e00db23c0700002182150d60a908c08a08e02509c41005001e25602a02600c07c0810872a90a422405f05c00427127b09b01205705102201f00d1870b00540e726532b1041100913cc3821703d60bd0c10c446f3c00bc2fd2f81a62fd00001206208605127107e07b00d0b00580f70540e726501501400f08207d0292812883db0bc0bf3023c12f90c22191a61df3d63d600022427b2a90a40a90e709b06405e01f2152711010d63db46e06927728c23e4073db00008605127107e07b00d0b00580f70540e726508207f02b28845b3023c12f90c22772191a63db3db00004b04702107f05522404a0430a406201b0f70e718703502e01609b03002f0030ee06401f2151010d62560a908d08b08e08607b0510b006505e0272712880582b72ba2af39a0f90b52542de0ea03626d4073d223e3fe069108,
0x8e07f05522408608305904d2c125627128c3180340ea0131c70b822132b10439a39c45a13d07f00000601201b08607f05522123e2180a908c08a08e0b10b238a34210422100007507103f0dc01724203f00004a0440172134480db0170002560fa04b2a92180d905d44844800006806604d05c05d2bf04d00004b0470210fa05d2af04b00007306d02801b27b2a907028821143e43e00007606b04405d2110fe05d00007805e05c0a90dc2112110000380a407009b05b0e20a400020305e0dc0dc00005e23e23e00002c02a01b0f70162b301b00005b05a04e2650eb29805b00000f0a90f70d90fa20320300006405e01f2152713181010d628c40705e00001609b0a40702850e101600003502e01609b2850ea0ea00004a04301609b2850eb0eb00005d0fa0fa0000e709b01328c28c00001c01b0150e701328528500005c2c12c100006105d00c0f705c2a405d0000130100042242a90a427b09b07043001300005f05c00427127b0a42a909b07043105c00027b2a90a4224070318318000,
0x3a14a0a41411872c115214100008207b02728831801b2c107001e4362c100004003d02208e18703f2030d600c33c18700007a2d007f0ee01e13101e00000c0e72d00ee01e12f00c00005705001e21808e1870d621301332501e0000eb2650e701344821323e18708e14a2030d62d00ee03f07f0702c101b0a431828814146401300027128c31805c0e70a90f70132150d608e44c01300021805c2650e707f0f70a92152d00d608e1411410000a908c08a08e14a10408e00005705225607206d02004b2112a907c1870772d043e26538c38e14a14a00007c28c27127b07f2d02d000007c07f0b307c00005805705101f2182151870d60a908c08a]

theorem ο3 : ∀ v, v < 24 → (Tm 90956).testBit v = true → v < 4 ∨ (7 ≤ v ∧ (90956 : Nat).testBit (v - 7) = true) := by decide
theorem ο4 : ∀ v, v < 24 → (Rm 90956).testBit v = true → 4 ≤ v ∧ ¬ (7 ≤ v ∧ (90956 : Nat).testBit (v - 7) = true) := by decide
def ν7 : ε0 90956 β7 α9 β0 β8 = true := by decide +kernel
def ν8 : α2 12 12 4095 255 1253 140 (δ2 η8 β7 α9 β0 β8) (γ9 β7 α9 β0 β8) η1 = true := by
  decide +kernel

/-- The labelled gluing problem of the degree-12 Paley-17 slice has no solution (statement `H2` of
reduction R1.H3.R1.H2.R1). -/
theorem υ1 : ∀ G : SimpleGraph (Fin 24), G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
    (∀ v : Fin 24, G.Adj 0 v ↔ 1 ≤ v.val ∧ v.val ≤ 6) →
    (∀ i j : Fin 17, i < j →
      (G.Adj (Fin.natAdd 7 i) (Fin.natAdd 7 j) ↔
        (0xd18bd18ba3168c74634668da3d1d1a6b77 : Nat).testBit (j.val*(j.val-1)/2+i.val) = true)) →
    ∀ M : Finset (Fin 24), (∀ v ∈ M, 7 ≤ v.val) → M.card = 8 →
    (∀ S : Finset (Fin 24), (∀ v ∈ S, v.val < 4 ∨ v ∈ M) → ¬ G.IsNClique 3 S) →
    (∀ S : Finset (Fin 24), (∀ v ∈ S, 4 ≤ v.val ∧ v ∉ M) → ¬ Gᶜ.IsNClique 4 S) →
    False := by
  intro G hK hI h0 hblk M hM hc tri ind
  have H0 : Hyp G M := ⟨hK, hI, h0, υ5 G hblk, hM, hc, tri, ind⟩
  obtain ⟨G0, M0, H, hz7⟩ := θ4 H0
  obtain ⟨j, hj, G1, M1, H1, hrep1⟩ := ο0 H hz7
  obtain ⟨G2, M2, H2, hm2, s1, s2, s3, s4⟩ := ο6 H1
  have hrep : ∀ v : Fin 24, v ∈ M2 ↔ 7 ≤ v.val ∧ (κ1.getD j 0).testBit (v.val - 7) = true :=
    fun v => (hm2 v).trans (hrep1 v)
  interval_cases j
  · exact ρ5 53643 ο1 ο2 H2 hrep ⟨s1, s2, s3, s4⟩ _ _ _ _ ν5 ν6
  · exact ρ5 90956 ο3 ο4 H2 hrep ⟨s1, s2, s3, s4⟩ _ _ _ _ ν7 ν8

end P17Glue

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H3_R1_H2_R1.H2 :=
  P17Glue.υ1
