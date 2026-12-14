import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
-- Paley-17 gluing with four pivot neighbours inside L, degree-free, side A of the split on M:
-- generator k4/genK4.py by fleet worker r45-a2 (Pampasgras), adapted from r45-b4 genK3.py and r45-b2 genHG.py;
-- base proof shared/slice-r0-hg/HG.lean by fleet worker r45-a4, checker and clause families by r45-a1.
import Mathlib

-- Resolution checker: Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H3.R1.H4.R1.H2.R1.H1.R1.H1.lean (via LTS Wiki)
-- Clause families, unit clauses and the checker wrapper: adapted by r45-a1 (Pampasgras fleet); the gluing part by r45-a4.
namespace OMA.R45
def γ8 (v : Nat) : Nat := Nat.shiftLeft 1 v
def Ψ5 (a : Nat → Bool) (p n : Nat) : Prop :=
  ∃ v, (p.testBit v = true ∧ a v = true) ∨ (n.testBit v = true ∧ a v = false)
def γ (a : Nat → Bool) (c : Nat × Nat) : Prop :=
  (c.1 &&& c.2 = 0) ∧ Ψ5 a c.1 c.2
private lemma δ3 (v w : Nat) : (γ8 v).testBit w = decide (v = w) := by
  change (1 <<< v).testBit w = decide (v = w)
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
private lemma τ3 (x y w : Nat) :
    (Nat.lor x y).testBit w = (x.testBit w || y.testBit w) :=
  Nat.testBit_or x y w
private lemma γ9 (x y : Nat) : x &&& y = y &&& x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_and, Bool.and_comm]
private lemma η1 (x y : Nat) : x ||| y = y ||| x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_or, Bool.or_comm]
private lemma α5 {x y : Nat} (h : x &&& y = 0) {v : Nat}
    (hx : x.testBit v = true) : y.testBit v = false := by
  have h0 : (x &&& y).testBit v = false := by rw [h]; simp
  rw [Nat.testBit_and, hx, Bool.true_and] at h0
  exact h0
private lemma α4 :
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
def θ4 : Nat × Nat → Nat × Nat → Option (Nat × Nat)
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
private lemma θ0 {a : Nat → Bool} {c1 c2 : Nat × Nat}
    (h1 : γ a c1) (h2 : γ a c2)
    (hd2 : c1.2 &&& c2.1 = 0) (hd1ne : c1.1 &&& c2.2 ≠ 0)
    (hpow : (c1.1 &&& c2.2) &&& ((c1.1 &&& c2.2) - 1) = 0) :
    γ a ((c1.1 ||| c2.1) ^^^ (c1.1 &&& c2.2), (c1.2 ||| c2.2) ^^^ (c1.1 &&& c2.2)) := by
  set d1 := c1.1 &&& c2.2 with hd1def
  obtain ⟨v, hv⟩ := α4 d1 hd1ne hpow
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
theorem ο5 {a : Nat → Bool} {c1 c2 c3 : Nat × Nat}
    (h1 : γ a c1) (h2 : γ a c2) (hres : θ4 c1 c2 = some c3) :
    γ a c3 := by
  rcases c1 with ⟨p1, n1⟩
  rcases c2 with ⟨p2, n2⟩
  unfold θ4 at hres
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
        exact θ0 h1 h2 (Nat.eq_of_beq_eq_true he1)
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
        have hcomm : p2 &&& n1 = n1 &&& p2 := γ9 _ _
        have hsym := θ0 h2 h1
          (by rw [γ9]; exact Nat.eq_of_beq_eq_true he2)
          (by rw [hcomm]; exact Nat.ne_of_beq_eq_false he1)
          (by rw [hcomm]; exact Nat.eq_of_beq_eq_true he3)
        rw [η1 p2 p1, η1 n2 n1, hcomm] at hsym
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
def η3 {α : Type} (m : Nat) (cs : List α) : List α :=
  ρ m cs []
private lemma α1 {α : Type} :
    ∀ (cs acc : List α) (m : Nat) (x : α),
      x ∈ ρ m cs acc → x ∈ cs ∨ x ∈ acc
  | [], acc, _, x, hx => by
    simp [ρ] at hx
    exact Or.inr hx
  | c :: cs, acc, m, x, hx => by
    unfold ρ at hx
    cases h : Nat.beq (Nat.land m 1) 0
    · rw [h] at hx
      rcases α1 cs (c :: acc) _ x hx with h1 | h2
      · exact Or.inl (List.mem_cons_of_mem c h1)
      · rcases List.mem_cons.mp h2 with rfl | h3
        · exact Or.inl List.mem_cons_self
        · exact Or.inr h3
    · rw [h] at hx
      rcases α1 cs acc _ x hx with h1 | h2
      · exact Or.inl (List.mem_cons_of_mem c h1)
      · exact Or.inr h2
private lemma ν8 {α : Type} {m : Nat} {cs : List α} {x : α}
    (hx : x ∈ η3 m cs) : x ∈ cs := by
  rcases α1 cs [] m x hx with h | h
  · exact h
  · cases h
def δ4 {α : Type} : BTree α → Nat → List α → BTree α
  | t, _, [] => t
  | t, idx, c :: cs => δ4 (t.set idx c) (idx + 1) cs
private lemma δ0 {α : Type} {P : α → Prop} :
    ∀ (cs : List α) (t : BTree α) (idx : Nat),
      t.All P → (∀ c ∈ cs, P c) → (δ4 t idx cs).All P
  | [], _t, _, ht, _ => ht
  | c :: cs, t, idx, ht, hcs =>
    δ0 cs (t.set idx c) (idx + 1)
      (t.set_all ht idx c (hcs c List.mem_cons_self))
      (fun x hx => hcs x (List.mem_cons_of_mem c hx))
def β1 (depth : Nat) (cs : List (Nat × Nat)) : Option (BTree (Nat × Nat)) :=
  match cs with
  | [] => none
  | c0 :: _ => some (δ4 (BTree.mkD c0 depth) 0 cs)
private lemma ρ0 {P : (Nat × Nat) → Prop} {depth : Nat} {cs : List (Nat × Nat)}
    {t : BTree (Nat × Nat)} (hcs : ∀ c ∈ cs, P c) (hload : β1 depth cs = some t) :
    t.All P := by
  cases cs with
  | nil => simp [β1] at hload
  | cons c0 rest =>
    simp only [β1, Option.some.injEq] at hload
    subst hload
    exact δ0 (c0 :: rest) (BTree.mkD c0 depth) 0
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
        match θ4 acc (t.get sl) with
        | none => none
        | some acc' => α6 bits mask perChunkM1 t st1 acc' f
private lemma η2 {a : Nat → Bool} {bits mask perChunkM1 : Nat}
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
        cases hres : θ4 acc (t.get sl) with
        | none => rw [hres] at h; cases h
        | some acc' =>
          rw [hres] at h
          have hacc' : γ a acc' := ο5 hacc (t.get_all ht sl) hres
          exact η2 ht f st1 acc' res st' hacc' h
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
theorem Ψ {a : Nat → Bool} {bits mask perChunkM1 : Nat} :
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
              have hcl : γ a (p, n) := η2 ht cf st2 (t.get h0) (p, n) st3 (t.get_all ht h0) h3
              cases hb1 : Nat.beq p 0 <;> cases hb2 : Nat.beq n 0
              · rw [hb1, hb2] at h; exact Ψ s _ st3 cf (t.set_all ht dst (p, n) hcl) h
              · rw [hb1, hb2] at h; exact Ψ s _ st3 cf (t.set_all ht dst (p, n) hcl) h
              · rw [hb1, hb2] at h; exact Ψ s _ st3 cf (t.set_all ht dst (p, n) hcl) h
              · have hc1 : p = 0 := Nat.eq_of_beq_eq_true hb1
                have hc2 : n = 0 := Nat.eq_of_beq_eq_true hb2
                obtain ⟨v, hv⟩ := hcl.2
                rw [hc1, hc2] at hv
                simp at hv

def θ (depth tokBits tokMask perChunkM1 steps chainFuel fMask : Nat)
    (F : List (Nat × Nat)) (chunks : List Nat) : Bool :=
  match β1 depth (η3 fMask F) with
  | none => false
  | some t => β2 tokBits tokMask perChunkM1 t (.mk 0 0 chunks) steps chainFuel

end OMA.R45

namespace OMA.R45

theorem ν9 {depth tokBits tokMask perChunkM1 steps chainFuel fMask : Nat}
    {F : List (Nat × Nat)} {chunks : List Nat}
    (h : θ depth tokBits tokMask perChunkM1 steps chainFuel fMask F chunks = true)
    (a : Nat → Bool) (hF : ∀ cl ∈ F, γ a cl) : False := by
  unfold θ at h
  cases hload : β1 depth (η3 fMask F) with
  | none => rw [hload] at h; cases h
  | some t =>
    rw [hload] at h
    exact Ψ steps t _ chainFuel
      (ρ0 (fun cl hcl => hF cl (ν8 hcl)) hload) h

private lemma θ1 {n : Nat} {L : List Nat}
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
def κ5 (j : Nat) : Nat := j*(j-1)/2
theorem θ7 (j : Nat) : κ5 (j+1) = κ5 j + j := by
  cases j with
  | zero => decide
  | succ j =>
    change (j+1+1)*(j+1)/2 = (j+1)*j/2+(j+1)
    have h : (j+1+1)*(j+1) = (j+1)*j+2*(j+1) := by ring
    rw [h]
    omega
theorem τ4 : Monotone κ5 := by
  apply monotone_nat_of_le_succ
  intro j
  rw [θ7]
  omega
end P17Glue

namespace P17Glue

open Finset SimpleGraph OMA.R45

/-- Variable of the edge `{i, j}` with `i < j` (graph6 column order). -/
def ε (i j : Nat) : Nat := j * (j - 1) / 2 + i

def α2 (x : Nat) : List Nat → Nat
  | [] => 0
  | y :: ys => Nat.lor (γ8 (ε x y)) (α2 x ys)

/-- Bits of all pairs of an increasing list. -/
def Ξ : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.lor (α2 x xs) (Ξ xs)

theorem η9 (x : Nat) (ys : List Nat) (w : Nat) :
    (α2 x ys).testBit w = true ↔ ∃ y ∈ ys, ε x y = w := by
  induction ys with
  | nil => simp [α2]
  | cons y ys ih => simp [α2, Nat.testBit_or, δ3, ih]


theorem δ1 : ∀ (L : List Nat), L.Pairwise (· < ·) →
    ∀ x ∈ L, ∀ y ∈ L, x < y → (Ξ L).testBit (ε x y) = true
  | [], _, x, hx, _, _, _ => absurd hx List.not_mem_nil
  | z :: zs, hpw, x, hx, y, hy, hxy => by
    rw [List.pairwise_cons] at hpw
    unfold Ξ
    rw [τ3]
    rcases List.mem_cons.mp hx with rfl | hx'
    · rcases List.mem_cons.mp hy with rfl | hy'
      · omega
      · simp [(η9 x zs _).mpr ⟨y, hy', rfl⟩]
    · have hzx := hpw.1 x hx'
      rcases List.mem_cons.mp hy with rfl | hy'
      · omega
      · simp [δ1 zs hpw.2 x hx' y hy' hxy]

theorem θ8 {i j j' : Nat} (hij : i < j) (hjj : j < j') (i' : Nat) : ε i j < ε i' j' := by
  unfold ε
  have h1 : j * (j - 1) / 2 + j ≤ j' * (j' - 1) / 2 := by
    have hm := P17Glue.τ4 (show j + 1 ≤ j' by omega)
    have hs := P17Glue.θ7 j
    unfold P17Glue.κ5 at hm hs
    simp only [Nat.add_sub_cancel] at hm hs
    omega
  omega

theorem Θ5 {i j i' j' : Nat} (hij : i < j) (hij' : i' < j') (h : ε i j = ε i' j') : i = i' ∧ j = j' := by
  rcases lt_trichotomy j j' with hj | rfl | hj
  · exact absurd h (ne_of_lt (θ8 hij hj i'))
  · unfold ε at h; exact ⟨by omega, rfl⟩
  · exact absurd h.symm (ne_of_lt (θ8 hij' hj i))

/-- The edge assignment of a graph on `Fin 24`. -/
noncomputable def α0 (G : SimpleGraph (Fin 24)) (k : Nat) : Bool := by
  classical
  exact decide (∃ i j : Fin 24, i < j ∧ ε i.val j.val = k ∧ G.Adj i j)

theorem κ6 (G : SimpleGraph (Fin 24)) {i j : Fin 24} (hij : i < j) :
    α0 G (ε i.val j.val) = true ↔ G.Adj i j := by
  unfold α0
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨i', j', hlt, he, hadj⟩
    obtain ⟨e1, e2⟩ := Θ5 (Fin.lt_def.mp hlt) (Fin.lt_def.mp hij) he
    have : i' = i := Fin.ext e1
    have : j' = j := Fin.ext e2
    subst_vars
    exact hadj
  · intro h; exact ⟨i, j, hij, rfl, h⟩

end P17Glue

namespace P17Glue

open Finset SimpleGraph OMA.R45

def θ2 : Nat := 0xd18bd18ba3168c74634668da3d1d1a6b77

def η4 : List (Nat × Nat) :=
  (List.range 17).flatMap (fun j => (List.range j).map (fun i =>
    if θ2.testBit (ε i j) then (γ8 (ε (7 + i) (7 + j)), 0) else (0, γ8 (ε (7 + i) (7 + j)))))

/-- Units for the pivot `0`: adjacent to `1..6`, non-adjacent to the Paley block `7..23`. -/
def ξ0 : List (Nat × Nat) :=
  (List.range 6).map (fun k => (γ8 (ε 0 (1 + k)), 0)) ++
    (List.range 17).map (fun k => (0, γ8 (ε 0 (7 + k))))

/-- `L = {0,1,2,3,4} ∪ M` and `R = {5,6} ∪ (block \ M)` as vertex masks (`m` = mask of `M` in the block). -/
def Tm (m : Nat) : Nat := 31 ||| (m <<< 7)
def Rm (m : Nat) : Nat := 96 ||| ((m ^^^ (2 ^ 17 - 1)) <<< 7)

/-- Lex clause for the pair `(u, w)`, depth `t`, agreement pattern `n` on the block columns `7..6+t`. -/
def Γ3 (u w n : Nat) : Nat → Nat
  | 0 => 0
  | s + 1 => if n.testBit s then Γ3 u w n s else Γ3 u w n s ||| γ8 (ε u (7 + s)) ||| γ8 (ε w (7 + s))
def Γ4 (u w n : Nat) : Nat → Nat
  | 0 => 0
  | s + 1 => if n.testBit s then Γ4 u w n s ||| γ8 (ε u (7 + s)) ||| γ8 (ε w (7 + s)) else Γ4 u w n s
def Θ (u w t n : Nat) : Nat × Nat :=
  (Γ3 u w n t ||| γ8 (ε u (7 + t)), Γ4 u w n t ||| γ8 (ε w (7 + t)))

/-- Rows of `1, 2, 3, 4` and of `5, 6` in lexicographic order on the block columns `7..14`. -/
def τ7 : List (Nat × Nat) :=
  [(1, 2), (2, 3), (3, 4), (5, 6)].flatMap (fun p =>
    (List.range 8).flatMap (fun t => (List.range (2 ^ t)).map (fun n => Θ p.1 p.2 t n)))

theorem ρ2 (G : SimpleGraph (Fin 24)) {i j : Fin 24} (hij : i < j) (h : G.Adj i j) :
    γ (α0 G) (γ8 (ε i.val j.val), 0) :=
  ⟨by simp, ⟨ε i.val j.val, Or.inl ⟨by rw [δ3]; simp, (κ6 G hij).mpr h⟩⟩⟩

theorem ρ3 (G : SimpleGraph (Fin 24)) {i j : Fin 24} (hij : i < j) (h : ¬ G.Adj i j) :
    γ (α0 G) (0, γ8 (ε i.val j.val)) := by
  refine ⟨by simp, ⟨ε i.val j.val, Or.inr ⟨by rw [δ3]; simp, ?_⟩⟩⟩
  cases hv : α0 G (ε i.val j.val)
  · rfl
  · exact absurd ((κ6 G hij).mp hv) h

theorem α9 {G : SimpleGraph (Fin 24)} {S : Finset (Fin 24)}
    (h : ∀ x ∈ S, ∀ y ∈ S, x < y → G.Adj x y) : G.IsClique (S : Set (Fin 24)) := by
  intro x hx y hy hxy
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · exact h x hx y hy hlt
  · exact (h y hy x hx hgt).symm

theorem κ1 (G : SimpleGraph (Fin 24))
    (hblock : ∀ i j : Fin 24, 7 ≤ i.val → i < j →
      (G.Adj i j ↔ θ2.testBit ((j.val - 7) * (j.val - 7 - 1) / 2 + (i.val - 7)) = true)) :
    ∀ cl ∈ η4, γ (α0 G) cl := by
  intro cl hcl
  unfold η4 at hcl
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
  · exact ρ2 G hab (hb.mpr ht)
  · exact ρ3 G hab (fun h => ht (hb.mp h))

end P17Glue

namespace P17Glue

open Finset SimpleGraph OMA.R45

/-! Explicit input clauses (r45-a4): a clause of a family is given by the vertex mask of its vertex set. -/

/-- The vertices of a vertex mask, increasing. -/
def α3 (V : Nat) : List Nat := (List.range 24).filter (fun x => V.testBit x)

theorem τ8 (V : Nat) :
    (α3 V).Pairwise (· < ·) ∧ ∀ x ∈ α3 V, x < 24 ∧ V.testBit x = true := by
  refine ⟨List.Pairwise.filter _ List.pairwise_lt_range, ?_⟩
  intro x hx
  simp only [α3, List.mem_filter, List.mem_range] at hx
  exact hx

/-- The clause of the vertex set `V`: not all pairs of colour `c`. -/
def ρ4 (c : Bool) (V : Nat) : Nat × Nat :=
  if c then (0, Ξ (α3 V)) else (Ξ (α3 V), 0)

/-- `V` has `k` vertices, all allowed. -/
def ο1 (allowed k : Nat) (V : Nat) : Bool :=
  ((α3 V).length == k) && (α3 V).all (fun x => allowed.testBit x)

theorem κ7 (G : SimpleGraph (Fin 24)) (allowed k : Nat) (c : Bool)
    (hP : ∀ S : Finset (Fin 24), S.card = k → (∀ v ∈ S, allowed.testBit v.val = true) →
      (∀ x ∈ S, ∀ y ∈ S, x < y → (G.Adj x y ↔ c = true)) → False)
    (V : Nat) (hV : ο1 allowed k V = true) : γ (α0 G) (ρ4 c V) := by
  simp only [ο1, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hV
  obtain ⟨hlen, hal⟩ := hV
  obtain ⟨hpw, hmem⟩ := τ8 V
  have hlt : ∀ x ∈ α3 V, x < 24 := fun x hx => (hmem x hx).1
  obtain ⟨S, hScard, hSmem⟩ := θ1 hpw hlt
  have hcard : S.card = k := by rw [hScard, hlen]
  have hall : ∀ v ∈ S, allowed.testBit v.val = true := fun v hv => hal v.val ((hSmem v).mp hv)
  have hnot : ¬ (∀ x ∈ S, ∀ y ∈ S, x < y → (G.Adj x y ↔ c = true)) := fun h => hP S hcard hall h
  push Not at hnot
  obtain ⟨x, hx, y, hy, hxy, hne⟩ := hnot
  have hbit : (Ξ (α3 V)).testBit (ε x.val y.val) = true :=
    δ1 (α3 V) hpw x.val ((hSmem x).mp hx) y.val ((hSmem y).mp hy) (Fin.lt_def.mp hxy)
  have ha := κ6 G hxy
  cases c
  · have hadj : G.Adj x y := by
      rcases hne with ⟨h, _⟩ | ⟨_, h⟩
      · exact h
      · cases h
    show γ (α0 G) (Ξ (α3 V), 0)
    exact ⟨by simp, ⟨ε x.val y.val, Or.inl ⟨hbit, ha.mpr hadj⟩⟩⟩
  · have hnadj : ¬ G.Adj x y := by
      rcases hne with ⟨_, h⟩ | ⟨h, _⟩
      · exact absurd rfl h
      · exact h
    show γ (α0 G) (0, Ξ (α3 V))
    refine ⟨by simp, ⟨ε x.val y.val, Or.inr ⟨hbit, ?_⟩⟩⟩
    cases hv : α0 G (ε x.val y.val)
    · rfl
    · exact absurd (ha.mp hv) hnadj

theorem ο2 {G : SimpleGraph (Fin 24)} {k allowed : Nat}
    (hno : ∀ S : Finset (Fin 24), (∀ v ∈ S, allowed.testBit v.val = true) → ¬ G.IsNClique k S)
    (V : Nat) (hV : ο1 allowed k V = true) : γ (α0 G) (ρ4 true V) := by
  apply κ7 G allowed k true _ V hV
  intro S hcard hall hpairs
  exact hno S hall ⟨α9 (fun x hx y hy hxy => (hpairs x hx y hy hxy).mpr rfl), hcard⟩

theorem κ8 {G : SimpleGraph (Fin 24)} {k allowed : Nat}
    (hno : ∀ S : Finset (Fin 24), (∀ v ∈ S, allowed.testBit v.val = true) → ¬ Gᶜ.IsNClique k S)
    (V : Nat) (hV : ο1 allowed k V = true) : γ (α0 G) (ρ4 false V) := by
  apply κ7 G allowed k false _ V hV
  intro S hcard hall hpairs
  refine hno S hall ⟨α9 (fun x hx y hy hxy => ?_), hcard⟩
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

def ρ5 : List (Nat × Nat) := [(1, 2), (2, 3), (3, 4), (5, 6)]

/-- Bit facts about one lex clause, checked by evaluation. -/
def ξ1 (u w t n : Nat) : Bool :=
  ((Θ u w t n).1 &&& (Θ u w t n).2 == 0) && (Θ u w t n).1.testBit (ε u (7 + t)) &&
    (Θ u w t n).2.testBit (ε w (7 + t)) &&
    (List.range t).all (fun s =>
      if n.testBit s then (Θ u w t n).2.testBit (ε u (7 + s)) && (Θ u w t n).2.testBit (ε w (7 + s))
      else (Θ u w t n).1.testBit (ε u (7 + s)) && (Θ u w t n).1.testBit (ε w (7 + s)))

def ρ6 : Bool :=
  ρ5.all (fun p => (List.range 8).all (fun t => (List.range (2 ^ t)).all (fun n => ξ1 p.1 p.2 t n)))

def τ5 : ρ6 = true := by decide +kernel

theorem θ5 (G : SimpleGraph (Fin 24)) (u : Nat) (hu : u < 7) (s : Nat) (hs : s < 17) :
    α0 G (ε u (7 + s)) = true ↔ G.Adj ⟨u, by omega⟩ ⟨7 + s, by omega⟩ :=
  κ6 G (i := ⟨u, by omega⟩) (j := ⟨7 + s, by omega⟩) (by rw [Fin.lt_def]; simp; omega)

theorem α7 (G : SimpleGraph (Fin 24)) (u w : Nat) (hu : u < 7) (hw : w < 7)
    (hlex : ο G ⟨u, by omega⟩ ⟨w, by omega⟩) (t n : Nat) (ht : t < 8)
    (hfacts : ξ1 u w t n = true) :
    γ (α0 G) (Θ u w t n) := by
  simp only [ξ1, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hfacts
  obtain ⟨⟨⟨hdis, hut⟩, hwt⟩, hs⟩ := hfacts
  refine ⟨hdis, ?_⟩
  have pos (s : Nat) (hst : s < t) (hb : n.testBit s = false) :
      (Θ u w t n).1.testBit (ε u (7 + s)) = true ∧ (Θ u w t n).1.testBit (ε w (7 + s)) = true := by
    have := hs s hst; rw [hb] at this; simpa using this
  have neg (s : Nat) (hst : s < t) (hb : n.testBit s = true) :
      (Θ u w t n).2.testBit (ε u (7 + s)) = true ∧ (Θ u w t n).2.testBit (ε w (7 + s)) = true := by
    have := hs s hst; rw [hb] at this; simpa using this
  by_cases hA : ∃ s, s < t ∧ α0 G (ε u (7 + s)) ≠ n.testBit s
  · obtain ⟨s, hst, hne⟩ := hA
    cases hb : n.testBit s
    · rw [hb] at hne
      exact ⟨ε u (7 + s), Or.inl ⟨(pos s hst hb).1, by simpa using hne⟩⟩
    · rw [hb] at hne
      exact ⟨ε u (7 + s), Or.inr ⟨(neg s hst hb).1, by simpa using hne⟩⟩
  by_cases hB : ∃ s, s < t ∧ α0 G (ε w (7 + s)) ≠ n.testBit s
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
    rw [← θ5 G u hu s (by omega), ← θ5 G w hw s (by omega), hA s hs', hB s hs']
  cases hua : α0 G (ε u (7 + t))
  · have hnu : ¬ G.Adj ⟨u, by omega⟩ ⟨7 + t, by omega⟩ := by
      rw [← θ5 G u hu t (by omega), hua]; simp
    have hnw : ¬ G.Adj ⟨w, by omega⟩ ⟨7 + t, by omega⟩ := fun h => hnu (hlex t ht agree h)
    have hwa : α0 G (ε w (7 + t)) = false := by
      cases hh : α0 G (ε w (7 + t))
      · rfl
      · exact absurd ((θ5 G w hw t (by omega)).mp hh) hnw
    exact ⟨ε w (7 + t), Or.inr ⟨hwt, hwa⟩⟩
  · exact ⟨ε u (7 + t), Or.inl ⟨hut, hua⟩⟩

theorem τ6 (G : SimpleGraph (Fin 24))
    (hs : ο G 1 2 ∧ ο G 2 3 ∧ ο G 3 4 ∧ ο G 5 6) :
    ∀ cl ∈ τ7, γ (α0 G) cl := by
  have hf := τ5
  simp only [ρ6, List.all_eq_true, List.mem_range] at hf
  intro cl hcl
  simp only [τ7, List.mem_flatMap, List.mem_map, List.mem_range] at hcl
  obtain ⟨p, hp, t, ht, n, hn, rfl⟩ := hcl
  have hpt := hf p hp t ht n hn
  simp only [ρ5, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact α7 G 1 2 (by omega) (by omega) hs.1 t n ht hpt
  · exact α7 G 2 3 (by omega) (by omega) hs.2.1 t n ht hpt
  · exact α7 G 3 4 (by omega) (by omega) hs.2.2.1 t n ht hpt
  · exact α7 G 5 6 (by omega) (by omega) hs.2.2.2 t n ht hpt


/-! The core: a fixed position `m` of `M`, sorted rows, a certificate. -/

def ψ (d3 d4r d4k d5 : List Nat) : List (Nat × Nat) :=
  η4 ++ ξ0 ++ τ7 ++ d3.map (ρ4 true) ++ d4r.map (ρ4 false) ++
    d4k.map (ρ4 true) ++ d5.map (ρ4 false)

def υ (fm : Nat) (d3 d4r d4k d5 : List Nat) : Nat :=
  fm ||| ((2 ^ (d3.length + d4r.length + d4k.length + d5.length) - 1) <<< 1179)

def Φ (m : Nat) (d3 d4r d4k d5 : List Nat) : Bool :=
  d3.all (ο1 (Tm m) 3) && d4r.all (ο1 (Rm m) 4) && d4k.all (ο1 (2 ^ 24 - 1) 4) &&
    d5.all (ο1 (2 ^ 24 - 1) 5)

theorem ο7 (G : SimpleGraph (Fin 24))
    (h0 : ∀ v : Fin 24, G.Adj 0 v ↔ 1 ≤ v.val ∧ v.val ≤ 6) :
    ∀ cl ∈ ξ0, γ (α0 G) cl := by
  intro cl hcl
  unfold ξ0 at hcl
  rcases List.mem_append.mp hcl with hcl | hcl
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hcl
    rw [List.mem_range] at hk
    exact ρ2 G (i := 0) (j := ⟨1 + k, by omega⟩) (by rw [Fin.lt_def]; simp)
      ((h0 _).mpr (by simp; omega))
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hcl
    rw [List.mem_range] at hk
    exact ρ3 G (i := 0) (j := ⟨7 + k, by omega⟩) (by rw [Fin.lt_def]; simp)
      (fun h => by have := (h0 _).mp h; simp at this; omega)

theorem Ψ3 (m : Nat) (d3 d4r d4k d5 : List Nat) (G : SimpleGraph (Fin 24))
    (hK : G.CliqueFree 4) (hI : Gᶜ.CliqueFree 5)
    (h0 : ∀ v : Fin 24, G.Adj 0 v ↔ 1 ≤ v.val ∧ v.val ≤ 6)
    (hblock : ∀ i j : Fin 24, 7 ≤ i.val → i < j →
      (G.Adj i j ↔ θ2.testBit ((j.val - 7) * (j.val - 7 - 1) / 2 + (i.val - 7)) = true))
    (htri : ∀ S : Finset (Fin 24), (∀ v ∈ S, (Tm m).testBit v.val = true) → ¬ G.IsNClique 3 S)
    (hind : ∀ S : Finset (Fin 24), (∀ v ∈ S, (Rm m).testBit v.val = true) → ¬ Gᶜ.IsNClique 4 S)
    (hs : ο G 1 2 ∧ ο G 2 3 ∧ ο G 3 4 ∧ ο G 5 6)
    (hd : Φ m d3 d4r d4k d5 = true) {steps fuel fm : Nat} {chunks : List Nat}
    (cert : θ 12 12 4095 255 steps fuel (υ fm d3 d4r d4k d5) (ψ d3 d4r d4k d5) chunks
      = true) : False := by
  simp only [Φ, Bool.and_eq_true, List.all_eq_true] at hd
  obtain ⟨⟨⟨h3, h4r⟩, h4k⟩, h5⟩ := hd
  apply ν9 cert (α0 G)
  intro cl hcl
  simp only [ψ, List.mem_append, List.mem_map] at hcl
  rcases hcl with ((((((hc | hc) | hc) | ⟨V, hV, rfl⟩) | ⟨V, hV, rfl⟩) | ⟨V, hV, rfl⟩) | ⟨V, hV, rfl⟩)
  · exact κ1 G hblock cl hc
  · exact ο7 G h0 cl hc
  · exact τ6 G hs cl hc
  · exact ο2 htri V (h3 V hV)
  · exact κ8 hind V (h4r V hV)
  · exact ο2 (fun S _ => hK S) V (h4k V hV)
  · exact κ8 (fun S _ => hI S) V (h5 V hV)

end P17Glue

namespace P17Glue

open Finset SimpleGraph OMA.R45

/-! Relabelling (r45-a4). -/

/-- Paley adjacency of block positions, symmetric. -/
def ν (x y : Nat) : Bool :=
  if x < y then θ2.testBit (ε x y) else if y < x then θ2.testBit (ε y x) else false

theorem ο3 {G H : SimpleGraph (Fin 24)} (e : G ↪g H) {S : Finset (Fin 24)} {k : Nat}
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

theorem Φ7 (G : SimpleGraph (Fin 24))
    (h : ∀ i j : Fin 17, i < j → (G.Adj (Fin.natAdd 7 i) (Fin.natAdd 7 j) ↔
      θ2.testBit (j.val * (j.val - 1) / 2 + i.val) = true)) :
    ∀ v w : Fin 24, 7 ≤ v.val → 7 ≤ w.val → (G.Adj v w ↔ ν (v.val - 7) (w.val - 7) = true) := by
  have η : ∀ v w : Fin 24, 7 ≤ v.val → v.val < w.val →
      (G.Adj v w ↔ θ2.testBit (ε (v.val - 7) (w.val - 7)) = true) := by
    intro v w hv hvw
    have hh := h ⟨v.val - 7, by omega⟩ ⟨w.val - 7, by omega⟩ (by rw [Fin.lt_def]; simp; omega)
    have e1 : (Fin.natAdd 7 (⟨v.val - 7, by omega⟩ : Fin 17) : Fin 24) = v := Fin.ext (by simp; omega)
    have e2 : (Fin.natAdd 7 (⟨w.val - 7, by omega⟩ : Fin 17) : Fin 24) = w := Fin.ext (by simp; omega)
    rw [e1, e2] at hh
    exact hh
  intro v w hv hw
  rcases lt_trichotomy v.val w.val with hlt | heq | hgt
  · rw [η v w hv hlt]
    simp [ν, hlt, show v.val - 7 < w.val - 7 by omega]
  · have : v = w := Fin.ext heq
    subst this
    simp [ν]
  · rw [G.adj_comm, η w v hw hgt]
    simp [ν, show ¬ v.val - 7 < w.val - 7 by omega, show w.val - 7 < v.val - 7 by omega]

theorem υ6 {G : SimpleGraph (Fin 24)}
    (hb : ∀ v w : Fin 24, 7 ≤ v.val → 7 ≤ w.val → (G.Adj v w ↔ ν (v.val - 7) (w.val - 7) = true)) :
    ∀ i j : Fin 24, 7 ≤ i.val → i < j →
      (G.Adj i j ↔ θ2.testBit ((j.val - 7) * (j.val - 7 - 1) / 2 + (i.val - 7)) = true) := by
  intro i j hi hij
  have hlt := Fin.lt_def.mp hij
  rw [hb i j hi (by omega)]
  simp [ν, show i.val - 7 < j.val - 7 by omega, ε]


/-- Relabelling by a permutation that fixes `0` and respects the vertex classes and the block. -/
theorem ο4 {G : SimpleGraph (Fin 24)} {M : Finset (Fin 24)} (H : Hyp G M)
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
    apply H.tri (S.map iso.toEmbedding.toEmbedding) _ (ο3 iso.toEmbedding hcl)
    intro x hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hx
    exact memL v (hS v hv)
  · intro S hS hcl
    apply H.ind (S.map iso.toEmbedding.toEmbedding) _
      (ο3 (SimpleGraph.Embedding.complEquiv iso.toEmbedding) hcl)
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

theorem β0 (G : SimpleGraph (Fin 24)) (u w : Fin 24) (h : η G w ≤ η G u) : ο G u w := by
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


/-- A permutation that fixes `0`, the block and the classes `{1..4}`, `{5,6}`, `{0..4}`. -/
structure SwapOK (π : Equiv.Perm (Fin 24)) : Prop where
  p0 : π 0 = 0
  p16 : ∀ v : Fin 24, (1 ≤ (π v).val ∧ (π v).val ≤ 6) ↔ (1 ≤ v.val ∧ v.val ≤ 6)
  p5 : ∀ v : Fin 24, (π v).val < 5 ↔ v.val < 5
  pblk : ∀ v : Fin 24, 7 ≤ v.val → π v = v
  p7 : ∀ v : Fin 24, 7 ≤ (π v).val ↔ 7 ≤ v.val

theorem δ2 (G : SimpleGraph (Fin 24)) (π : Equiv.Perm (Fin 24)) (hπ : SwapOK π) (u : Fin 24) :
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


theorem ξ2 {G : SimpleGraph (Fin 24)} {M : Finset (Fin 24)} (H : Hyp G M)
    (π : Equiv.Perm (Fin 24)) (hπ : SwapOK π) :
    Hyp (G.comap π) (M.map π.symm.toEmbedding) ∧
      (∀ v, v ∈ M.map π.symm.toEmbedding ↔ v ∈ M) := by
  refine ⟨ο4 H π hπ.p0 hπ.p16 hπ.p5 hπ.p7 ?_, ?_⟩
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
noncomputable def η5 (G : SimpleGraph (Fin 24)) (a b : Fin 24) : Equiv.Perm (Fin 24) :=
  if η G a < η G b then Equiv.swap a b else Equiv.refl _

theorem κ2 (G : SimpleGraph (Fin 24)) (a b : Fin 24) (h : SwapOK (Equiv.swap a b)) :
    SwapOK (η5 G a b) := by
  unfold η5
  split_ifs
  · exact h
  · exact ⟨rfl, fun v => Iff.rfl, fun v => Iff.rfl, fun v _ => rfl, fun v => Iff.rfl⟩

theorem τ9 (G : SimpleGraph (Fin 24)) (a b : Fin 24) (hab : a ≠ b) (h : SwapOK (Equiv.swap a b)) :
    η (G.comap (η5 G a b)) a = max (η G a) (η G b) ∧
    η (G.comap (η5 G a b)) b = min (η G a) (η G b) ∧
    ∀ c : Fin 24, c ≠ a → c ≠ b → η (G.comap (η5 G a b)) c = η G c := by
  rw [δ2 G _ (κ2 G a b h), δ2 G _ (κ2 G a b h)]
  unfold η5
  split_ifs with hlt
  · refine ⟨by rw [Equiv.swap_apply_left]; omega, by rw [Equiv.swap_apply_right]; omega, ?_⟩
    intro c hca hcb
    rw [δ2 G _ h, Equiv.swap_apply_of_ne_of_ne hca hcb]
  · refine ⟨by simp only [Equiv.refl_apply]; omega, by simp only [Equiv.refl_apply]; omega, ?_⟩
    intro c _ _
    rw [δ2 G _ ⟨rfl, fun v => Iff.rfl, fun v => Iff.rfl, fun v _ => rfl, fun v => Iff.rfl⟩]
    rfl

theorem κ3 : SwapOK (Equiv.swap (1 : Fin 24) 2) := ⟨by decide, by decide, by decide, by decide, by decide⟩
theorem ρ7 : SwapOK (Equiv.swap (2 : Fin 24) 3) := ⟨by decide, by decide, by decide, by decide, by decide⟩
theorem Γ5 : SwapOK (Equiv.swap (3 : Fin 24) 4) := ⟨by decide, by decide, by decide, by decide, by decide⟩
theorem Γ6 : SwapOK (Equiv.swap (5 : Fin 24) 6) := ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- One comparator: a relabelled graph with the same block set and keys `max`/`min` at `a`/`b`. -/
theorem Γ {G : SimpleGraph (Fin 24)} {M : Finset (Fin 24)} (H : Hyp G M) (a b : Fin 24)
    (hab : a ≠ b) (h : SwapOK (Equiv.swap a b)) :
    ∃ G' M', Hyp G' M' ∧ (∀ v, v ∈ M' ↔ v ∈ M) ∧
      η G' a = max (η G a) (η G b) ∧ η G' b = min (η G a) (η G b) ∧
      ∀ c : Fin 24, c ≠ a → c ≠ b → η G' c = η G c := by
  obtain ⟨H', hM'⟩ := ξ2 H (η5 G a b) (κ2 G a b h)
  exact ⟨_, _, H', hM', τ9 G a b hab h⟩


theorem υ7 {G : SimpleGraph (Fin 24)} {M : Finset (Fin 24)} (H : Hyp G M) :
    ∃ G' M', Hyp G' M' ∧ (∀ v, v ∈ M' ↔ v ∈ M) ∧
      ο G' 1 2 ∧ ο G' 2 3 ∧ ο G' 3 4 ∧ ο G' 5 6 := by
  obtain ⟨G1, M1, H1, m1, a1, b1, c1⟩ := Γ H 1 2 (by decide) κ3
  obtain ⟨G2, M2, H2, m2, a2, b2, c2⟩ := Γ H1 2 3 (by decide) ρ7
  obtain ⟨G3, M3, H3, m3, a3, b3, c3⟩ := Γ H2 3 4 (by decide) Γ5
  obtain ⟨G4, M4, H4, m4, a4, b4, c4⟩ := Γ H3 1 2 (by decide) κ3
  obtain ⟨G5, M5, H5, m5, a5, b5, c5⟩ := Γ H4 2 3 (by decide) ρ7
  obtain ⟨G6, M6, H6, m6, a6, b6, c6⟩ := Γ H5 1 2 (by decide) κ3
  obtain ⟨G7, M7, H7, m7, a7, b7, c7⟩ := Γ H6 5 6 (by decide) Γ6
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

/-- The orbit representatives of this part (triangle-free 5-subsets of the block, side A). -/
def ο9 : List Nat := [0x8c5,0x210b,0x3025,0x3109,0x401b,0x6103,0x8123,0x840b]

/-- Orbit table in 5 chunks by `mask % 5`; `(mask, k, j)`: the mask is the image of representative `j` under `x ↦ aff k x`. -/
def Φ8 : List (Nat × Nat × Nat) := [(2245,0,0),(4490,1,0),(8980,2,0),(17960,3,0),(35920,4,0),(71840,5,0),(10275,11,0),(20550,12,0),(41100,13,0),(82200,14,0),(9475,30,0),(18950,31,0),(37900,32,0),(75800,33,0),(39425,63,0),(78850,64,0),(2075,96,0),(4150,97,0),(8300,98,0),(16600,99,0),(33200,100,0),(66400,101,0),(1315,107,0),(2630,108,0),(5260,109,0),(10520,110,0),(21040,111,0),(42080,112,0),(84160,113,0),(17925,116,0),(35850,117,0),(71700,118,0),(35905,119,0),(71810,120,0),(8355,126,0),(16710,127,0),(33420,128,0),(66840,129,0),(5665,9,1),(11330,10,1),(22660,11,1),(45320,12,1),(90640,13,1),(69765,16,1),(6225,55,1),(12450,56,1),(24900,57,1),(49800,58,1),(99600,59,1),(67745,75,1),(73765,85,1),(22785,97,1),(45570,98,1),(91140,99,1),(35075,102,1),(70150,103,1),(13345,132,1),(26690,133,1),(53380,134,1),(106760,135,1),(12325,0,2),(24650,1,2),(49300,2,2),(98600,3,2),(20865,12,2),(41730,13,2),(83460,14,2),(4235,52,2),(8470,53,2),(16940,54,2),(33880,55,2),(67760,56,2),(4305,74,2),(8610,75,2),(17220,76,2),(34440,77,2),(68880,78,2),(2465,93,2),(4930,94,2),(9860,95,2),(19720,96,2),(39440,97,2),(78880,98,2),(22545,106,2),(45090,107,2),(90180,108,2),(66085,111,2),(70785,131,2),(32795,37,3),(65590,38,3),(35345,79,3),(70690,80,3),(33155,109,3),(66310,110,3),(16945,119,3),(33890,120,3),(67780,121,3),(1585,39,4),(3170,40,4),(6340,41,4),(12680,42,4),(25360,43,4),(50720,44,4),(101440,45,4),(33185,83,4),(66370,84,4),(36945,108,4),(73890,109,4),(155,123,4),(310,124,4),(620,125,4),(1240,126,4),(2480,127,4),(4960,128,4),(9920,129,4),(19840,130,4),(39680,131,4),(79360,132,4),(24835,0,5),(49670,1,5),(99340,2,5),(205,36,5),(410,37,5),(820,38,5),(1640,39,5),(3280,40,5),(6560,41,5),(13120,42,5),(26240,43,5),(52480,44,5),(104960,45,5),(81945,50,5),(33425,68,5),(66850,69,5),(37185,76,5),(74370,77,5),(65625,89,5),(52225,100,5),(104450,101,5),(1075,120,5),(2150,121,5),(4300,122,5),(8600,123,5),(17200,124,5),(34400,125,5),(68800,126,5),(1165,2,6),(2330,3,6),(4660,4,6),(9320,5,6),(18640,6,6),(37280,7,6),(74560,8,6),(82065,16,6),(33305,34,6),(66610,35,6),(6465,42,6),(12930,43,6),(25860,44,6),(51720,45,6),(103440,46,6),(8515,51,6),(17030,52,6),(34060,53,6),(68120,54,6),(5155,69,6),(10310,70,6),(20620,71,6),(41240,72,6),(82480,73,6),(4485,76,6),(8970,77,6),(17940,78,6),(35880,79,6),(71760,80,6),(67625,88,6),(32915,102,6),(65830,103,6),(50305,134,6),(100610,135,6),(34835,32,7),(69670,33,7),(20745,42,7),(41490,43,7),(82980,44,7),(8485,47,7),(16970,48,7),(33940,49,7),(67880,50,7),(12385,56,7),(24770,57,7),(49540,58,7),(99080,59,7),(67105,68,7),(69825,75,7),(4425,97,7),(8850,98,7),(17700,99,7),(35400,100,7),(70800,101,7),(33035,120,7),(66070,121,7)]
def Φ9 : List (Nat × Nat × Nat) := [(50436,8,0),(82116,19,0),(33161,20,0),(3146,23,0),(50336,27,0),(27656,37,0),(98566,42,0),(66061,43,0),(1051,44,0),(16816,48,0),(81961,51,0),(32851,52,0),(666,55,0),(10656,59,0),(106516,67,0),(20491,68,0),(2856,76,0),(45696,80,0),(103426,83,0),(75781,84,0),(6916,87,0),(110656,91,0),(90241,92,0),(49411,93,0),(49316,104,0),(50196,123,0),(10436,132,0),(33836,2,1),(8546,5,1),(2326,19,1),(37216,23,1),(35586,26,1),(22546,29,1),(73766,35,1),(16461,36,1),(4936,42,1),(78976,46,1),(26881,47,1),(8581,51,1),(41496,64,1),(69826,67,1),(34321,68,1),(12426,71,1),(17676,78,1),(82696,84,1),(65836,88,1),(601,89,1),(9616,93,1),(36916,106,1),(33186,109,1),(3346,112,1),(53536,116,1),(33896,125,1),(9026,128,1),(9496,8,2),(1681,17,2),(26896,21,2),(74246,26,2),(17421,27,2),(66376,33,2),(16651,34,2),(17096,40,2),(45576,46,2),(102466,49,2),(73861,50,2),(17796,59,2),(90376,65,2),(49681,66,2),(69766,69,2),(8461,70,2),(26756,81,2),(82441,85,2),(33811,86,2),(8346,89,2),(106756,101,2),(9601,102,2),(4396,114,2),(70336,118,2),(73826,120,2),(16581,121,2),(12616,127,2),(41996,134,2),(25106,1,3),(16966,6,3),(37256,12,3),(35906,15,3),(66241,17,3),(1411,18,3),(22576,22,3),(6166,29,3),(98656,33,3),(53251,34,3),(436,41,3),(6976,45,3),(111616,49,3),(92161,50,3),(20746,52,3),(68136,60,3),(5201,61,3),(83216,65,3),(35361,66,3),(67746,69,3),(4421,70,3),(70736,74,3),(10401,75,3),(41236,83,3),(65581,85,3),(91,86,3),(1456,90,3),(23296,94,3),(98326,101,3),(3331,102,3),(53296,106,3),(6196,113,3),(99136,117,3),(67201,118,3),(17956,124,3),(100616,130,3),(70161,131,3),(9251,132,3),(16411,0,4),(1736,6,4),(27776,10,4),(102406,15,4),(73741,16,4),(4746,18,4),(75936,22,4),(20801,23,4),(82216,31,4),(33361,32,4),(69681,34,4),(8291,35,4),(100376,50,4),(45096,56,4),(98626,59,4),(66181,60,4),(1291,61,4),(20656,65,4),(6676,70,4),(106816,74,4),(82561,75,4),(34051,76,4),(10266,79,4),(24646,86,4),(2246,91,4),(35936,95,4),(25346,98,4),(70786,103,4),(10501,104,4),(66836,112,4),(2601,113,4),(41616,117,4),(90121,119,4),(49171,120,4),(110596,135,4),(33176,7,5),(3266,10,5),(52256,14,5),(68101,17,5),(5131,18,5),(82096,22,5),(33121,23,5),(2826,26,5),(45216,30,5),(99586,33,5),(75816,54,5),(20561,55,5),(20776,63,5),(10516,72,5),(70676,80,5),(10281,81,5),(716,92,5),(11456,96,5),(33091,102,5),(2586,105,5),(41376,109,5),(68866,112,5),(6661,113,5),(106576,117,5),(82081,118,5),(26116,129,5),(49286,134,5),(72196,11,6),(13321,12,6),(36886,19,6),(32946,22,6),(1426,25,6),(22816,29,6),(8596,38,6),(20676,57,6),(50216,65,6),(49796,83,6),(16716,91,6),(21256,97,6),(2356,106,6),(37696,110,6),(39426,113,6),(53266,116,6),(73816,123,6),(16561,124,6),(11336,130,6),(67606,1,7),(4141,2,7),(66256,6,7),(1441,7,7),(23056,11,7),(33076,19,7),(2466,22,7),(39456,26,7),(53506,29,7),(18756,36,7),(8966,52,7),(24856,64,7),(12556,71,7),(34316,78,7),(12386,81,7),(42116,87,7),(74786,90,7),(18501,91,7),(33046,106,7),(2226,109,7),(35616,113,7),(22786,116,7),(4276,124,7),(68416,128,7),(5761,129,7),(92176,133,7),(53281,134,7)]
def Ψ0 : List (Nat × Nat × Nat) := [(100872,9,0),(66322,21,0),(6292,24,0),(100672,28,0),(3457,34,0),(55312,38,0),(90177,40,0),(2102,45,0),(33632,49,0),(65702,53,0),(1332,56,0),(21312,60,0),(40982,69,0),(32857,71,0),(357,73,0),(5712,77,0),(91392,81,0),(13832,88,0),(98822,94,0),(98632,105,0),(100392,124,0),(20872,133,0),(67672,3,1),(17092,6,1),(66117,17,1),(4652,20,1),(74432,24,1),(71172,27,1),(45092,30,1),(49297,32,1),(32922,37,1),(617,39,1),(9872,43,1),(53762,48,1),(83977,50,1),(17162,52,1),(5187,61,1),(82992,65,1),(68642,69,1),(24852,72,1),(35352,79,1),(10337,81,1),(1202,90,1),(19232,94,1),(73832,107,1),(66372,110,1),(6692,113,1),(107072,117,1),(33827,120,1),(4237,122,1),(67792,126,1),(18052,129,1),(1187,5,2),(18992,9,2),(3362,18,2),(53792,22,2),(84097,24,2),(34842,28,2),(8297,30,2),(33302,35,2),(2137,37,2),(34192,41,2),(5697,43,2),(91152,47,2),(35592,60,2),(11297,62,2),(99362,67,2),(16922,71,2),(53512,82,2),(82977,84,2),(67622,87,2),(16692,90,2),(19202,103,2),(8792,115,2),(33162,122,2),(1577,124,2),(25232,128,2),(83992,135,2),(50212,2,3),(69777,4,3),(33932,7,3),(4657,9,3),(74512,13,3),(71812,16,3),(2822,19,3),(45152,23,3),(49537,25,3),(67077,27,3),(12332,30,3),(106502,35,3),(872,42,3),(13952,46,3),(41492,53,3),(34897,55,3),(8517,57,3),(10402,62,3),(70722,67,3),(8842,71,3),(20802,76,3),(82472,84,3),(182,87,3),(2912,91,3),(46592,95,3),(55297,97,3),(90117,99,3),(6662,103,3),(106592,107,3),(12392,114,3),(35912,125,3),(12577,127,3),(18502,133,3),(32822,1,4),(217,3,4),(3472,7,4),(55552,11,4),(91137,13,4),(9492,19,4),(41602,24,4),(35337,26,4),(10277,28,4),(66722,33,4),(16582,36,4),(12547,47,4),(34177,51,4),(5637,53,4),(90192,57,4),(2582,62,4),(41312,66,4),(13352,71,4),(68102,77,4),(20532,80,4),(49292,87,4),(66097,89,4),(4492,92,4),(71872,96,4),(50692,99,4),(71697,101,4),(21002,105,4),(5202,114,4),(83232,118,4),(98342,121,4),(4147,4,5),(66352,8,5),(6532,11,5),(104512,15,5),(10262,19,5),(66242,24,5),(5652,27,5),(90432,31,5),(26627,47,5),(9477,51,5),(41122,56,5),(33417,58,5),(2597,60,5),(41552,64,5),(35137,66,5),(21032,73,5),(20562,82,5),(24587,86,5),(1432,93,5),(22912,97,5),(66182,103,5),(5172,106,5),(82752,110,5),(13322,114,5),(52232,130,5),(77857,132,5),(98572,135,5),(26642,13,6),(74757,17,6),(73772,20,6),(65892,23,6),(2852,26,6),(45632,30,6),(51457,32,6),(17192,39,6),(20547,48,6),(41352,58,6),(34337,60,6),(6277,62,6),(100432,66,6),(99592,84,6),(24837,85,6),(33432,92,6),(2657,94,6),(42512,98,6),(38977,100,6),(4712,107,6),(75392,111,6),(78852,114,6),(106532,117,6),(9227,120,6),(33122,125,6),(1417,127,6),(22672,131,6),(8282,3,7),(2882,8,7),(46112,12,7),(53377,14,7),(82437,16,7),(66152,20,7),(4932,23,7),(78912,27,7),(107012,30,7),(37512,37,7),(18977,39,7),(17932,53,7),(3107,61,7),(49712,65,7),(67777,67,7),(25112,72,7),(68632,79,7),(24772,82,7),(84232,88,7),(37002,92,7),(16937,94,7),(51217,102,7),(73797,104,7),(66092,107,7),(4452,110,7),(71232,114,7),(45572,117,7),(8552,125,7),(11522,130,7),(106562,135,7)]
def Ψ1 : List (Nat × Nat × Nat) := [(25218,7,0),(70673,10,0),(66658,16,0),(41058,18,0),(1573,22,0),(25168,26,0),(70273,29,0),(13828,36,0),(49283,41,0),(8408,47,0),(333,54,0),(5328,58,0),(85248,62,0),(53258,66,0),(1428,75,0),(22848,79,0),(51713,82,0),(3458,86,0),(55328,90,0),(66573,95,0),(24658,103,0),(66193,106,0),(74498,115,0),(25098,122,0),(69713,125,0),(5218,131,0),(83488,135,0),(16918,1,1),(4273,4,1),(68368,8,1),(100418,15,1),(1163,18,1),(18608,22,1),(17793,25,1),(11273,28,1),(36883,34,1),(2468,41,1),(39488,45,1),(68648,54,1),(20748,63,1),(34913,66,1),(6213,70,1),(99408,74,1),(8838,77,1),(41348,83,1),(32918,87,1),(4808,92,1),(76928,96,1),(102418,101,1),(18458,105,1),(16593,108,1),(1673,111,1),(26768,115,1),(83073,118,1),(16948,124,1),(4513,127,1),(72208,131,1),(4748,7,2),(75968,11,2),(71698,16,2),(13448,20,2),(37123,25,2),(33188,32,2),(8548,39,2),(22788,45,2),(51233,48,2),(67653,51,2),(8898,58,2),(45188,64,2),(34883,68,2),(67688,73,2),(13378,80,2),(4173,88,2),(66768,92,2),(53378,100,2),(76808,105,2),(98578,110,2),(2198,113,2),(35168,117,2),(36913,119,2),(6308,126,2),(100928,130,2),(20998,133,2),(12553,0,3),(8483,5,3),(18628,11,3),(17953,14,3),(11288,21,3),(3083,28,3),(49328,32,3),(81933,36,3),(218,40,3),(3488,44,3),(55808,48,3),(10373,51,3),(34068,59,3),(41608,64,3),(33873,68,3),(35368,73,3),(83208,78,3),(20618,82,3),(728,89,3),(11648,93,3),(49163,100,3),(26648,105,3),(82113,108,3),(3098,112,3),(49568,116,3),(8978,123,3),(50308,129,3),(74008,135,3),(868,5,4),(13888,9,4),(51203,14,4),(2373,17,4),(37968,21,4),(41108,30,4),(66328,38,4),(50188,49,4),(22548,55,4),(49313,58,4),(10328,64,4),(3338,69,4),(53408,73,4),(5133,78,4),(82128,82,4),(12323,85,4),(1123,90,4),(17968,94,4),(12673,97,4),(35393,102,4),(84008,107,4),(33418,111,4),(20808,116,4),(65613,122,4),(55298,134,4),(16588,6,5),(1633,9,5),(26128,13,5),(77953,16,5),(41048,21,5),(1413,25,5),(22608,29,5),(49793,32,5),(65638,35,5),(106508,49,5),(37908,53,5),(10388,62,5),(5258,71,5),(84128,75,5),(35338,79,5),(82248,84,5),(98348,88,5),(358,91,5),(5728,95,5),(91648,99,5),(1293,104,5),(20688,108,5),(34433,111,5),(53288,116,5),(66073,119,5),(13058,128,5),(24643,133,5),(66118,1,6),(36098,10,6),(106568,15,6),(18443,18,6),(16473,21,6),(713,24,6),(11408,28,6),(4298,37,6),(68768,41,6),(82188,50,6),(10338,56,6),(25108,64,6),(69793,67,6),(68113,68,6),(67778,75,6),(24898,82,6),(99348,87,6),(8358,90,6),(10628,96,6),(1178,105,6),(18848,109,6),(19713,112,6),(26633,115,6),(81993,118,6),(36908,122,6),(5668,129,6),(90688,133,6),(33803,0,7),(33128,5,7),(11528,10,7),(16538,18,7),(1233,21,7),(19728,25,7),(26753,28,7),(82953,31,7),(9378,35,7),(75908,41,7),(69778,46,7),(4483,51,7),(71728,55,7),(12428,63,7),(6278,70,7),(100448,74,7),(17158,77,7),(6193,80,7),(99088,84,7),(21058,86,7),(37393,89,7),(67748,96,7),(16523,105,7),(1113,108,7),(17808,112,7),(11393,115,7),(82053,119,7),(2138,123,7),(34208,127,7),(46088,132,7)]
def Ψ2 : List (Nat × Nat × Nat) := [(12609,6,0),(33329,15,0),(20529,17,0),(12584,25,0),(6914,35,0),(110624,39,0),(4204,46,0),(67264,50,0),(2664,57,0),(42624,61,0),(26629,65,0),(81964,70,0),(65714,72,0),(714,74,0),(11424,78,0),(1729,85,0),(27664,89,0),(12329,102,0),(37249,114,0),(12549,121,0),(2609,130,0),(41744,134,0),(8459,0,1),(34184,7,1),(50209,14,1),(9304,21,1),(90184,31,1),(98594,33,1),(65844,38,1),(1234,40,1),(19744,44,1),(107524,49,1),(34324,53,1),(68129,60,1),(10374,62,1),(49704,73,1),(4419,76,1),(70704,80,1),(20674,82,1),(16459,86,1),(2404,91,1),(38464,95,1),(51209,100,1),(9229,104,1),(13384,114,1),(82449,119,1),(67654,121,1),(8474,123,1),(36104,130,1),(66129,4,2),(2374,6,2),(37984,10,2),(35849,15,2),(6724,19,2),(107584,23,2),(69684,29,2),(16594,31,2),(66604,36,2),(4274,38,2),(68384,42,2),(11394,44,2),(4449,57,2),(71184,61,2),(22594,63,2),(33844,72,2),(6689,79,2),(107024,83,2),(33384,91,2),(26689,99,2),(38404,104,2),(49289,109,2),(1099,112,2),(17584,116,2),(66324,123,2),(3154,125,2),(50464,129,2),(10499,132,2),(100424,3,3),(67864,8,3),(9314,10,3),(5644,20,3),(90304,24,3),(99074,26,3),(24664,31,3),(109,39,3),(1744,43,3),(27904,47,3),(82984,54,3),(69794,56,3),(17034,58,3),(20804,63,3),(17684,72,3),(41604,77,3),(10309,81,3),(364,88,3),(5824,92,3),(93184,96,3),(110594,98,3),(13324,104,3),(1549,111,3),(24784,115,3),(4489,122,3),(71824,126,3),(25154,128,3),(37004,134,3),(65644,2,4),(434,4,4),(6944,8,4),(111104,12,4),(18984,20,4),(83204,25,4),(70674,27,4),(20554,29,4),(33164,37,4),(71809,46,4),(25094,48,4),(68354,52,4),(11274,54,4),(5164,63,4),(82624,67,4),(1669,68,4),(26704,72,4),(41064,81,4),(98584,88,4),(8984,93,4),(101384,100,4),(42004,106,4),(16709,110,4),(10404,115,4),(27649,133,4),(67609,3,5),(8294,5,5),(13064,12,5),(20524,20,5),(11304,28,5),(32819,34,5),(78849,46,5),(53254,48,5),(18954,52,5),(82244,57,5),(66834,59,5),(5194,61,5),(83104,65,5),(70274,67,5),(2629,70,5),(42064,74,5),(17669,78,5),(41124,83,5),(77829,85,5),(49174,87,5),(179,90,5),(2864,94,5),(45824,98,5),(10344,107,5),(26644,115,5),(6529,127,5),(104464,131,5),(33059,0,6),(18049,9,6),(53284,14,6),(5704,27,6),(91264,31,6),(102914,33,6),(2149,36,6),(34384,40,6),(75809,47,6),(41094,49,6),(5169,55,6),(82704,59,6),(68674,61,6),(12554,63,6),(33889,74,6),(12449,81,6),(49674,86,6),(4179,89,6),(66864,93,6),(5314,95,6),(85024,99,6),(77954,101,6),(589,104,6),(9424,108,6),(70149,119,6),(18454,121,6),(66244,126,6),(2834,128,6),(45344,132,6),(16564,4,7),(5764,9,7),(92224,13,7),(106754,15,7),(8269,17,7),(9864,24,7),(4689,34,7),(75024,38,7),(37954,40,7),(34889,45,7),(35864,54,7),(67089,60,7),(6214,62,7),(99424,66,7),(3139,69,7),(50224,73,7),(8579,76,7),(49544,83,7),(10529,85,7),(74004,93,7),(33874,95,7),(102434,103,7),(8904,111,7),(91144,118,7),(1069,122,7),(17104,126,7),(23044,131,7)]

def Θ6 (r : Nat) : List (Nat × Nat × Nat) :=
  match r with
  | 0 => Φ8
  | 1 => Φ9
  | 2 => Ψ0
  | 3 => Ψ1
  | 4 => Ψ2
  | _ => []

end P17Glue

namespace P17Glue

open Finset SimpleGraph OMA.R45

/-! Orbit step (r45-a4): an affine automorphism `x ↦ a x + b` of the Paley block moves `M` to a representative. -/

def fA (k : Nat) : Nat := [1, 2, 4, 8, 9, 13, 15, 16].getD (k / 17) 1
def fI (k : Nat) : Nat := [1, 9, 13, 15, 2, 4, 8, 16].getD (k / 17) 1
def θ9 (k x : Nat) : Nat := (fA k * x + k % 17) % 17
def η8 (k v : Nat) : Nat := if v < 7 then v else 7 + θ9 k (v - 7)
def ρ8 (k v : Nat) : Nat := if v < 7 then v else 7 + (fI k * (v - 7 + 17 - k % 17)) % 17

def κ4 : Bool :=
  (List.range 136).all (fun k =>
    (List.range 24).all (fun v =>
      decide (η8 k v < 24) && decide (ρ8 k v < 24) && (ρ8 k (η8 k v) == v) && (η8 k (ρ8 k v) == v)) &&
    (List.range 17).all (fun x => decide (θ9 k x < 17) &&
      (List.range 17).all (fun y => ν (θ9 k x) (θ9 k y) == ν x y)))

def κ0 : κ4 = true := by decide +kernel

theorem υ0 (k : Nat) (hk : k < 136) (v : Nat) (hv : v < 24) :
    η8 k v < 24 ∧ ρ8 k v < 24 ∧ ρ8 k (η8 k v) = v ∧ η8 k (ρ8 k v) = v := by
  have h := κ0
  simp only [κ4, List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := (h k hk).1 v hv
  exact ⟨h1, h2, h3, h4⟩

theorem Ψ4 (k : Nat) (hk : k < 136) (x : Nat) (hx : x < 17) :
    θ9 k x < 17 ∧ ∀ y, y < 17 → ν (θ9 k x) (θ9 k y) = ν x y := by
  have h := κ0
  simp only [κ4, List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at h
  exact (h k hk).2 x hx

def θ6 (k : Nat) (hk : k < 136) : Equiv.Perm (Fin 24) where
  toFun v := ⟨η8 k v.val, (υ0 k hk v.val v.isLt).1⟩
  invFun v := ⟨ρ8 k v.val, (υ0 k hk v.val v.isLt).2.1⟩
  left_inv v := Fin.ext (υ0 k hk v.val v.isLt).2.2.1
  right_inv v := Fin.ext (υ0 k hk v.val v.isLt).2.2.2

theorem τ (k : Nat) (hk : k < 136) (v : Fin 24) : (θ6 k hk v).val = η8 k v.val := rfl

theorem κ9 (k v : Nat) (hv : v < 7) : η8 k v = v := by simp [η8, hv]
theorem β3 (k v : Nat) (hv : 7 ≤ v) : η8 k v = 7 + θ9 k (v - 7) := by
  simp [η8, show ¬ v < 7 by omega]

theorem ν0 {G : SimpleGraph (Fin 24)} {M : Finset (Fin 24)} (H : Hyp G M)
    (k : Nat) (hk : k < 136) :
    Hyp (G.comap (θ6 k hk)) (M.map (θ6 k hk).symm.toEmbedding) := by
  apply ο4 H (θ6 k hk)
  · exact Fin.ext (by rw [τ]; rfl)
  · intro v
    rw [τ]
    by_cases hv : v.val < 7
    · rw [κ9 k _ hv]
    · rw [β3 k _ (by omega)]; omega
  · intro v
    rw [τ]
    by_cases hv : v.val < 7
    · rw [κ9 k _ hv]
    · rw [β3 k _ (by omega)]; omega
  · intro v
    rw [τ]
    by_cases hv : v.val < 7
    · rw [κ9 k _ hv]
    · rw [β3 k _ (by omega)]; omega
  · intro v w hv hw
    rw [τ, τ, β3 k _ hv, β3 k _ hw]
    simp only [Nat.add_sub_cancel_left]
    exact (Ψ4 k hk (v.val - 7) (by omega)).2 (w.val - 7) (by omega)

/-! The mask of `M`. -/

noncomputable def κ (M : Finset (Fin 24)) : Nat := ∑ i ∈ M.image (fun v => v.val - 7), 2 ^ i

theorem Ω (M : Finset (Fin 24)) (i : Nat) :
    (κ M).testBit i = true ↔ i ∈ M.image (fun v => v.val - 7) := by
  rw [← Nat.mem_bitIndices, ← List.mem_toFinset, κ, Finset.toFinset_bitIndices_sum_two_pow]

theorem ξ {M : Finset (Fin 24)} (hM : ∀ v ∈ M, 7 ≤ v.val) (v : Fin 24) (hv : 7 ≤ v.val) :
    v ∈ M ↔ (κ M).testBit (v.val - 7) = true := by
  rw [Ω]
  constructor
  · intro h; exact Finset.mem_image.mpr ⟨v, h, rfl⟩
  · intro h
    obtain ⟨w, hw, hwv⟩ := Finset.mem_image.mp h
    have := hM w hw
    have : w = v := Fin.ext (by omega)
    exact this ▸ hw

theorem ρ9 {M : Finset (Fin 24)} (i : Nat) (h : (κ M).testBit i = true) : i < 17 := by
  rw [Ω] at h
  obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp h
  have := w.isLt
  omega

/-! The decided case split over all masks. -/


def τ0 (m : Nat) : Bool :=
  match (Θ6 (m % 5)).find? (fun e => e.1 == m) with
  | some e => decide (e.2.1 < 136) && decide (e.2.2 < 8) &&
      (List.range 17).all (fun x => m.testBit (θ9 e.2.1 x) == (ο9.getD e.2.2 0).testBit x)
  | none => false

def υ8 (a0 a1 a2 a3 a4 : Nat) : Nat := 2 ^ a0 + 2 ^ a1 + 2 ^ a2 + 2 ^ a3 + 2 ^ a4

/-- `x` closes a Paley triangle with two elements of `l`. -/
def θ3 (l : List Nat) (x : Nat) : Bool := l.any (fun y => l.any (fun z => ν y z && ν y x && ν z x))

theorem τ1 {l : List Nat} {x : Nat} (h : θ3 l x = true) :
    ∃ y ∈ l, ∃ z ∈ l, ν y z = true ∧ ν y x = true ∧ ν z x = true := by
  obtain ⟨y, hy, h1⟩ := List.any_eq_true.mp h
  obtain ⟨z, hz, h2⟩ := List.any_eq_true.mp h1
  simp only [Bool.and_eq_true] at h2
  exact ⟨y, hy, z, hz, h2.1.1, h2.1.2, h2.2⟩

/-! The split (r45-a2): two properties of `M`, read off the block positions of its elements. -/

/-- Some element of `l` has three neighbours in `l` (counted with multiplicity; `l` has no repeats). -/
def Θ7 (l : List Nat) : Bool := l.any (fun x => decide (3 ≤ (l.filter (ν x)).length))

theorem υ1 {G : SimpleGraph (Fin 24)} {M : Finset (Fin 24)} (H : Hyp G M) (l : List Nat)
    (hconv : ∀ i, (κ M).testBit i = true → i ∈ l) (h : (∃ x ∈ M, ∃ y ∈ M, ∃ z ∈ M, ∃ w ∈ M, y ≠ z ∧ y ≠ w ∧ z ≠ w ∧ G.Adj x y ∧ G.Adj x z ∧ G.Adj x w)) :
    Θ7 l = true := by
  obtain ⟨x, hx, y, hy, z, hz, w, hw, hyz, hyw, hzw, axy, axz, axw⟩ := h
  have hx7 := H.hM x hx
  have hy7 := H.hM y hy
  have hz7 := H.hM z hz
  have hw7 := H.hM w hw
  have xl : x.val - 7 ∈ l := hconv _ ((ξ H.hM x hx7).mp hx)
  have yl : y.val - 7 ∈ l := hconv _ ((ξ H.hM y hy7).mp hy)
  have zl : z.val - 7 ∈ l := hconv _ ((ξ H.hM z hz7).mp hz)
  have wl : w.val - 7 ∈ l := hconv _ ((ξ H.hM w hw7).mp hw)
  have pxy : ν (x.val - 7) (y.val - 7) = true := (H.hb x y hx7 hy7).mp axy
  have pxz : ν (x.val - 7) (z.val - 7) = true := (H.hb x z hx7 hz7).mp axz
  have pxw : ν (x.val - 7) (w.val - 7) = true := (H.hb x w hx7 hw7).mp axw
  have nyz : y.val - 7 ≠ z.val - 7 := fun e => hyz (Fin.ext (by omega))
  have nyw : y.val - 7 ≠ w.val - 7 := fun e => hyw (Fin.ext (by omega))
  have nzw : z.val - 7 ≠ w.val - 7 := fun e => hzw (Fin.ext (by omega))
  refine List.any_eq_true.mpr ⟨x.val - 7, xl, decide_eq_true ?_⟩
  have hsub : ({y.val - 7, z.val - 7, w.val - 7} : Finset Nat) ⊆ (l.filter (ν (x.val - 7))).toFinset := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rw [List.mem_toFinset, List.mem_filter]
    rcases ht with rfl | rfl | rfl
    · exact ⟨yl, pxy⟩
    · exact ⟨zl, pxz⟩
    · exact ⟨wl, pxw⟩
  have h3 : ({y.val - 7, z.val - 7, w.val - 7} : Finset Nat).card = 3 :=
    Finset.card_eq_three.mpr ⟨_, _, _, nyz, nyw, nzw, rfl⟩
  calc 3 = ({y.val - 7, z.val - 7, w.val - 7} : Finset Nat).card := h3.symm
    _ ≤ (l.filter (ν (x.val - 7))).toFinset.card := Finset.card_le_card hsub
    _ ≤ (l.filter (ν (x.val - 7))).length := List.toFinset_card_le _

def τ2 (l : List Nat) (m : Nat) : Bool := !(Θ7 l) || τ0 m

/-- Increasing 5-tuples with smallest element `a0`, pruned at the first Paley triangle. -/
def Δ (a0 : Nat) : Bool :=
  (List.range' (a0 + 1) (16 - a0)).all fun a1 =>
  (List.range' (a1 + 1) (16 - a1)).all fun a2 => θ3 [a0, a1] a2 ||
  (List.range' (a2 + 1) (16 - a2)).all fun a3 => θ3 [a0, a1, a2] a3 ||
  (List.range' (a3 + 1) (16 - a3)).all fun a4 => θ3 [a0, a1, a2, a3] a4 ||
    τ2 [a0, a1, a2, a3, a4] (υ8 a0 a1 a2 a3 a4)

def Θ8 : Δ 0 = true := by decide +kernel
def Θ9 : Δ 1 = true := by decide +kernel
def Ξ0 : Δ 2 = true := by decide +kernel
def Ξ1 : Δ 3 = true := by decide +kernel
def Ξ2 : Δ 4 = true := by decide +kernel
def Ξ3 : Δ 5 = true := by decide +kernel
def Ξ4 : Δ 6 = true := by decide +kernel
def Ξ5 : Δ 7 = true := by decide +kernel
def Ξ6 : Δ 8 = true := by decide +kernel
def Ξ7 : Δ 9 = true := by decide +kernel
def Ξ8 : Δ 10 = true := by decide +kernel
def Ξ9 : Δ 11 = true := by decide +kernel
def Φ0 : Δ 12 = true := by decide +kernel
def Φ1 : Δ 13 = true := by decide +kernel
def Φ2 : Δ 14 = true := by decide +kernel
def Φ3 : Δ 15 = true := by decide +kernel
def Φ4 : Δ 16 = true := by decide +kernel

theorem Γ7 (a0 : Nat) (h : a0 < 17) : Δ a0 = true := by
  interval_cases a0
  exacts [Θ8, Θ9, Ξ0, Ξ1, Ξ2, Ξ3, Ξ4, Ξ5, Ξ6, Ξ7, Ξ8, Ξ9, Φ0, Φ1, Φ2, Φ3, Φ4]

theorem υ2 (P : Nat → Prop)
    (hP : ∀ x y z, P x → P y → P z → ν x y = true → ν x z = true → ν y z = true → False)
    (a0 a1 a2 a3 a4 : Nat) (h1 : a0 < a1) (h2 : a1 < a2) (h3 : a2 < a3)
    (h4 : a3 < a4) (h5 : a4 < 17)
    (p0 : P a0) (p1 : P a1) (p2 : P a2) (p3 : P a3) (p4 : P a4) :
    τ2 [a0, a1, a2, a3, a4] (υ8 a0 a1 a2 a3 a4) = true := by
  have tri : ∀ (l : List Nat) (x : Nat), (∀ y ∈ l, P y) → P x → θ3 l x = true → False := by
    intro l x hl hx ht
    obtain ⟨y, hy, z, hz, hyz, hyx, hzx⟩ := τ1 ht
    exact hP y z x (hl y hy) (hl z hz) hx hyz hyx hzx
  have h := Γ7 a0 (by omega)
  simp only [Δ, List.all_eq_true, List.mem_range'_1, Bool.or_eq_true] at h
  have g1 := h a1 ⟨by omega, by omega⟩
  rcases g1 a2 ⟨by omega, by omega⟩ with t | g2
  · exact (tri _ _ (by simp [p0, p1]) p2 t).elim
  rcases g2 a3 ⟨by omega, by omega⟩ with t | g3
  · exact (tri _ _ (by simp [p0, p1, p2]) p3 t).elim
  rcases g3 a4 ⟨by omega, by omega⟩ with t | g4
  · exact (tri _ _ (by simp [p0, p1, p2, p3]) p4 t).elim
  exact g4

theorem υ3 {M : Finset (Fin 24)} (hM : ∀ v ∈ M, 7 ≤ v.val) (hc : M.card = 5) :
    ∃ a0 a1 a2 a3 a4 : Nat, a0 < a1 ∧ a1 < a2 ∧ a2 < a3 ∧ a3 < a4 ∧
      a4 < 17 ∧ κ M = υ8 a0 a1 a2 a3 a4 ∧
      (∀ x ∈ [a0, a1, a2, a3, a4], (κ M).testBit x = true) ∧
      (∀ i, (κ M).testBit i = true → i ∈ [a0, a1, a2, a3, a4]) := by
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
  have hmask : κ M = ((N.sort).map (fun i => 2 ^ i)).sum := by
    rw [← List.sum_toFinset _ hpw.nodup, ht]
    rfl
  have hmem : ∀ i ∈ N.sort, i < 17 := fun i hi => hlt i ((Finset.mem_sort _).mp hi)
  have hbit : ∀ i ∈ N.sort, (κ M).testBit i = true :=
    fun i hi => (Ω M i).mpr ((Finset.mem_sort _).mp hi)
  have hconv : ∀ i, (κ M).testBit i = true → i ∈ N.sort :=
    fun i h => (Finset.mem_sort _).mpr ((Ω M i).mp h)
  generalize N.sort = l at hlen hpw hmask hmem hbit hconv
  rcases l with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, l⟩⟩⟩⟩⟩⟩ <;>
    simp only [List.length_cons, List.length_nil] at hlen <;> try omega
  refine ⟨a0, a1, a2, a3, a4, ?_, ?_, ?_, ?_, hmem a4 (by simp), ?_, hbit, hconv⟩
  · exact List.rel_of_pairwise_cons hpw (by simp)
  · exact List.rel_of_pairwise_cons hpw.of_cons (by simp)
  · exact List.rel_of_pairwise_cons hpw.of_cons.of_cons (by simp)
  · exact List.rel_of_pairwise_cons hpw.of_cons.of_cons.of_cons (by simp)
  · rw [hmask]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, υ8]
    ring

/-- Some affine automorphism maps `M` to a representative of this side. -/
theorem υ4 {G : SimpleGraph (Fin 24)} {M : Finset (Fin 24)} (H : Hyp G M)
    (hsplit : (∃ x ∈ M, ∃ y ∈ M, ∃ z ∈ M, ∃ w ∈ M, y ≠ z ∧ y ≠ w ∧ z ≠ w ∧ G.Adj x y ∧ G.Adj x z ∧ G.Adj x w)) :
    ∃ k, ∃ hk : k < 136, ∃ j, j < 8 ∧
      ∀ x, x < 17 → (κ M).testBit (θ9 k x) = (ο9.getD j 0).testBit x := by
  obtain ⟨a0, a1, a2, a3, a4, h1, h2, h3, h4, h5, hm, hbits, hconv⟩ := υ3 H.hM H.hc
  have hP : ∀ x y z, (κ M).testBit x = true → (κ M).testBit y = true →
      (κ M).testBit z = true → ν x y = true → ν x z = true → ν y z = true → False := by
    intro x y z hx hy hz pxy pxz pyz
    have lx := ρ9 x hx; have ly := ρ9 y hy; have lz := ρ9 z hz
    let X : Fin 24 := ⟨7 + x, by omega⟩
    let Y : Fin 24 := ⟨7 + y, by omega⟩
    let Z : Fin 24 := ⟨7 + z, by omega⟩
    have mX : X ∈ M := (ξ H.hM X (by simp [X])).mpr (by simpa [X] using hx)
    have mY : Y ∈ M := (ξ H.hM Y (by simp [Y])).mpr (by simpa [Y] using hy)
    have mZ : Z ∈ M := (ξ H.hM Z (by simp [Z])).mpr (by simpa [Z] using hz)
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
  have ho := υ2 (fun x => (κ M).testBit x = true) hP a0 a1 a2 a3 a4
    h1 h2 h3 h4 h5 (hbits a0 (by simp)) (hbits a1 (by simp)) (hbits a2 (by simp))
    (hbits a3 (by simp)) (hbits a4 (by simp))
  have e1 : Θ7 [a0, a1, a2, a3, a4] = true := υ1 H _ hconv hsplit
  have hside : τ0 (υ8 a0 a1 a2 a3 a4) = true := by simpa [τ2, e1] using ho
  rw [← hm] at hside
  unfold τ0 at hside
  split at hside
  · rename_i e _
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, beq_iff_eq] at hside
    exact ⟨e.2.1, hside.1.1, e.2.2, hside.1.2, hside.2⟩
  · cases hside

/-- After the orbit step `M` is exactly the representative `r`. -/
theorem υ5 {G : SimpleGraph (Fin 24)} {M : Finset (Fin 24)} (H : Hyp G M)
    (hsplit : (∃ x ∈ M, ∃ y ∈ M, ∃ z ∈ M, ∃ w ∈ M, y ≠ z ∧ y ≠ w ∧ z ≠ w ∧ G.Adj x y ∧ G.Adj x z ∧ G.Adj x w)) :
    ∃ j, j < 8 ∧ ∃ G' M', Hyp G' M' ∧
      ∀ v : Fin 24, v ∈ M' ↔ 7 ≤ v.val ∧ (ο9.getD j 0).testBit (v.val - 7) = true := by
  obtain ⟨k, hk, j, hj, hfix⟩ := υ4 H hsplit
  refine ⟨j, hj, _, _, ν0 H k hk, ?_⟩
  intro v
  rw [Finset.mem_map_equiv, Equiv.symm_symm]
  by_cases hv : 7 ≤ v.val
  · have h7 : 7 ≤ (θ6 k hk v).val := by rw [τ, β3 k _ hv]; omega
    rw [ξ H.hM _ h7, τ, β3 k _ hv, Nat.add_sub_cancel_left,
      hfix (v.val - 7) (by omega)]
    simp [hv]
  · have hlo : θ6 k hk v = v := Fin.ext (by rw [τ, κ9 k _ (by omega)])
    rw [hlo]
    constructor
    · intro h; exact absurd (H.hM _ h) hv
    · intro h; exact absurd h.1 hv


end P17Glue

namespace P17Glue

open Finset SimpleGraph OMA.R45

theorem α8 (m : Nat)
    (htm : ∀ v, v < 24 → (Tm m).testBit v = true → v < 5 ∨ (7 ≤ v ∧ m.testBit (v - 7) = true))
    (hrm : ∀ v, v < 24 → (Rm m).testBit v = true → 5 ≤ v ∧ ¬ (7 ≤ v ∧ m.testBit (v - 7) = true))
    {G : SimpleGraph (Fin 24)} {M : Finset (Fin 24)} (H : Hyp G M)
    (hrep : ∀ v : Fin 24, v ∈ M ↔ 7 ≤ v.val ∧ m.testBit (v.val - 7) = true)
    (hs : ο G 1 2 ∧ ο G 2 3 ∧ ο G 3 4 ∧ ο G 5 6)
    (d3 d4r d4k d5 : List Nat) (hd : Φ m d3 d4r d4k d5 = true) {steps fuel fm : Nat}
    {chunks : List Nat}
    (cert : θ 12 12 4095 255 steps fuel (υ fm d3 d4r d4k d5) (ψ d3 d4r d4k d5)
      chunks = true) : False := by
  have memT : ∀ v : Fin 24, (Tm m).testBit v.val = true → v.val < 5 ∨ v ∈ M := by
    intro v hv
    rcases htm v.val v.isLt hv with h | h
    · exact Or.inl h
    · exact Or.inr ((hrep v).mpr h)
  apply Ψ3 m d3 d4r d4k d5 G H.hK H.hI H.h0 (υ6 H.hb) _ _ hs hd cert
  · intro S hS
    apply H.tri S
    intro v hv
    exact memT v (hS v hv)
  · intro S hS
    apply H.ind S
    intro v hv
    obtain ⟨h3, hn⟩ := hrm v.val v.isLt (hS v hv)
    exact ⟨h3, fun hm => hn ((hrep v).mp hm)⟩


-- params: depth 12 tokBits 12 tokMask 4095 perChunkM1 255 steps 639 chainFuel 37 nfixed 1179
def ο8 : Nat := 0x100015600000000000000000000000000000000000000000000000000000000000008bc00000000000000000000000000000000000000000000000000000800080808280000ffffffff7ffffffffffffffffffffffffff
def η6 : List Nat := [0x7,0xb,0x13,0xd,0x15,0x19,0x282,0x6002,0x44002,0x284,0x2204,0x40204,0x6004,0x44004,0x288,0x2208,0x40208,0x6008,0x44008,0x290,0x2210,0x40210,0x6010,0x44010]
def δ5 : List Nat := []
def δ6 : List Nat := [0x10182,0x800182,0x8882,0x100882,0x18082,0x808082,0x110082,0x500082,0xc00082,0x1502,0x201102,0x220102,0x80c02,0x5402,0x804402,0xc0402,0x880402,0x3802,0x203002,0x15002,0x301002,0x2a002,0x602002,0xa8002,0x70002,0xe0002,0x1c0002,0x380002,0xa80002,0x10184,0x800184,0x8884,0x100884,0x18084,0x808084,0x110084,0x500084,0xc00084,0x704,0x20304,0x1504,0x800504,0x201104,0x30104,0x220104,0xa00104,0x80c04,0x5404,0x804404,0xc0404,0x880404,0x101804,0x180804,0x203004,0x15004,0x301004,0x2a004,0x602004,0x1c004,0x80c004,0xc04004,0x70004,0xe0004,0x2a0004,0x1c0004,0x380004,0xa80004,0xe00004,0x800188,0x8888,0x100888,0x18088,0x808088,0x110088,0x500088,0xc00088,0x708,0x20308,0x1508,0x800508,0x11108,0x201108,0x30108,0x220108,0xa00108,0xe08,0x1c08,0x80c08,0x804408,0xc0408,0x880408,0x3808,0x101808,0xa808,0x180808,0x203008,0x15008,0x111008,0x301008,0x2a008,0x222008,0x602008,0x1c008,0x80c008,0xc04008,0x888008,0x70008,0x150008,0xe0008,0x1c0008,0x540008,0x380008,0xa80008,0x700008,0xe00008,0x1510,0x800510,0x201110,0x220110,0xa00110,0x1c10,0x80c10,0x804410,0xc0410,0x880410,0x3810,0x101810,0xa810,0x180810,0x203010,0x111010,0x301010,0x2a010,0x222010,0x602010,0x1c010,0x80c010,0xc04010,0x38010,0xa8010,0x888010,0x70010,0x150010,0xe0010,0x2a0010,0x1c0010,0x540010,0x380010,0xa80010,0xe00010]
def η7 : List Nat := [0x9e,0x11e,0x21e,0x41e,0x201e,0x4001e,0x40001e,0x420e,0x820e,0x1020e,0x80020e,0x240e,0x840e,0x2040e,0x1080e,0x4800e,0x400116,0x1216,0x4216,0x8216,0x10216,0x800216,0x48016,0x40906,0x400906,0x48106,0x408106,0x9206,0x801206,0x108206,0x208206,0x90206,0x210206,0x810206,0x900206,0x12406,0x102406,0x408406,0x410806,0x820806,0x840806,0x49006,0x812006,0x842006,0x121a,0x421a,0x1021a,0x40101a,0x1201a,0x21001a,0x41001a,0x82001a,0x24001a,0x84001a,0x40090a,0x4210a,0x10810a,0x40810a,0x80120a,0x10820a,0x20820a,0x9020a,0x21020a,0x81020a,0x90020a,0x1240a,0x10240a,0x10840a,0x20840a,0x40840a,0x21040a,0x42040a,0x2480a,0x21080a,0x41080a,0x81080a,0x82080a,0x24080a,0x84080a,0x4900a,0x82100a,0x84100a,0x84200a,0x90200a,0x92000a,0x4912,0x40912,0x42112,0x82112,0x102112,0x48112,0x408112,0x81212,0x801212,0x84212,0x104212,0x204212,0x90212,0x210212,0x810212,0x900212,0x410812,0x240812,0x840812,0x481012,0x842012,0x490012,0x49c,0x409c,0x4009c,0x20009c,0x411c,0x8011c,0x40011c,0x4081c,0x2401c,0x40801c,0x82001c,0x248c,0x2048c,0x20048c,0x2108c,0x4108c,0x8108c,0x4208c,0x8208c,0x2408c,0x8408c,0x20408c,0x24008c,0x40090c,0x4210c,0x8410c,0x4810c,0x10810c,0x40810c,0x48010c,0x8420c,0x10420c,0x20420c,0x10820c,0x20820c,0x81020c,0x90020c,0x1240c,0x10240c,0x10840c,0x20840c,0x40840c,0x21040c,0x2480c,0x21080c,0x41080c,0x82080c,0x24080c,0x4900c,0x82100c,0x48100c,0x84200c,0x12400c,0x24800c,0x92000c,0x2494,0x20494,0x200494,0x21094,0x41094,0x42094,0x82094,0x24094,0x84094,0x204094,0x240094,0x4914,0x42114,0x102114,0x84114,0x104114,0x48114,0x408114,0x480114,0x9214,0x81214,0x84214,0x104214,0x204214,0x108214,0x208214,0x90214,0x210214,0x900214,0x208414,0x210814,0x840814,0x248014,0x920014,0x2498,0x20498,0x200498,0x21098,0x41098,0x81098,0x42098,0x82098,0x24098,0x84098,0x204098,0x240098,0x4918,0x40918,0x82118,0x84118,0x104118,0x48118,0x408118,0x480118,0x84218,0x104218,0x408418]
def ξ3 : List Nat := [
0x4d04e0cf0cf0000370410420ce0ce00003604b04d0cd0cd00006206f0770cc0cc0000230340360cb0cb0000540610690ca0ca00001b02a02c0c90c90000150610620c80c800000f0140150c70c700004607b0840c60c600003b04604e0c50c500001907b07f0c40c400000e01901b0c30c300000a0460470c20c200002f05d0660c10c100000c05d0610c00c000000500c00e0bf0bf00006a0780870be0be00004f06a0760bd0bd00002504f0580bc0bc00001d0780800bb0bb00001d02502d0ba0ba00000704f0530b90b900000701d0210b80b80000010780790b70b70000010250260b60b600003f0b503f00001c0b401c00003a0b303a0000120b20120000020b10b100003f0b00b000001c0af0af00003a0ae0ae0000120ad0ad0000020ac0ac00003f0ab0ab00001c0aa0aa00003a0a90a90000120a80a80000020a70a700003f0a60a600001c0a50a50000020a40a400008a08b0a30a300008908b0a208900008908a0a10a100008808b0a00a000008808a09f09f00008808909e09e,
0xfa0010000770860870f90f90000680840860f80f800005b0680690f70f700004e05a05b0f60f600004d0660680f50f500004204d04e0f40f40000370410420f30f300007007f0870f20f200002407f0800f10f100002402c02d0f00f000006206f0770ef0ef0000230340360ee0ee0000540610690ed0ed00001b02a02c0ec0ec0000150610620eb0eb00004705305b0ea0ea00000f0530540e90e900004607b0840e80e800003b04604e0e70e700001907b07f0e60e600000e01901b0e50e500000a0460470e40e400005d0790860e30e300002f05d0660e20e200002602f0370e10e100000c05d0610e00e000000507907b0df0df00000500c00e0de0de00000302f0300dd0dd0000030050060dc0dc00006a0780870db0db00004f06a0760da0da00002504f0580d90d900001d0780800d80d800001d02502d0d70d700000704f0530d60d600000701d0210d50d50000010780790d40d40000010250260d30d30000680840860d20d200005b0680690d10d100004e05a05b0d00d0000042,
0x5a07407612412400004e05a05b12312300004204d04e12212200004105805a12112100003704104212012000004b08008411f11f00007007f08711e11e00002407f08011d11d00002402c02d11c11c00006206f07711b11b00003406206611a11a00002303403611911900005406106911811800002a05405811711700001b02a02c11611600001506106211511500004705305b11411400001402102311311300000f05305411211200000f01401511111100004607b08411011000003b04604e10f10f00001907b07f10e10e00000a04604710d10d00000a00e00f10c10c00000600900a10b10b00005d07908610a10a00002f05d06610910900002602f03710802600000c05d06110710700000c02602a10610600000507907b10510500000500c00e10410400000302f03010310300000300500610210200006a07808710110100004f06a07610004f00002504f0580ff0ff00001d0780800fe01d00001d02502d0fd0fd00000704f0530fc00700000701d0210fb0fb000001078079,
0x890a314e14e00009e09f0a00a10890a314d14d00009e09f0a00a10890a314c14c00007708608714b08600006808408614a08400005b06806914914900005a07407614807600004e05a05b14704e00004d06606814606600004204d04e14514500004105805a14414400003704104214314300004b08008414204b00003604b04d14103600002d03603714002d00007007f08713f07f00002407f08013e13e00002402c02d13d13d00006206f07713c06f00003406206613b13b00002303403613a13a00005406106913905400002a05405813802a00001506106213701500004705305b13604700001402102313513500000f05305413400f00000f01401513313300004607b08413204600003b04604e13103b00001907b07f13001900000a04604712f00a00000a00e00f12e00e00005d07908612d12d00002f05d06612c02f00000c05d06112b12b00000507907b12a00500000500c00e12912900007708608712812800006907607712712700006808408612612600005b068069125125,
0x2006c07117117100009e01305205517017000009e01302802b16f16f00009e05107a08516e16e00009e02707a08116d16d00009e02705e06516c16c00009e02704504c16b16b00009e01f05e06416a16a00009e01f05105716916900009e00d07a07d16816800009e00d01f02216716700009e01e06b07116616600009e01e03904016516500009e00806b06d16416400009e00803903c16316300009e0a008904016216200009e0a008907a16116100009e0a008902716016000009e0a008901f15f15f00009e0a008901815e15e00009e0a008900d15d15d00009e0a008906b15c15c00009e09f0a104015b15b00009e09f0a102915a15a00009e09f0a103115915900009e09f0a102015815800009e09f0a101315715700009e09f0a107a15615600009e09f0a102715515500009e09f0a101f15415400009e09f0a101815315300009e09f0a00a10890a315215200009e09f0a00a10890a315115100009e09f0a00a10890a315015000009e09f0a00a10890a314f14f00009e09f0a00a1,
0x19619600009f02906006519519500009f01a03203519419400009f03106c07319307300009f02805f06519219200009f02006c07119119100009f02005f06419019000009f02005205718f18f00009f01305205518e18e00009f01302802b18d18d00009f05107a08518c18c00009f02707a08118b18b00009f02705e06518a18a00009f02704504c18918900009f01f05e06418818800009f01f05105718718700009f00d07a07d18618600009f01e06b07118518500009f01e05005718418400009f01103903e18318300009f00806b06d18218200009f0a00a308318118100009f0a00a306718018000009f0a00a308217f17f00009f0a00a307217e17e00009f0a00a306517d17d00009f0a00a302b17c17c00009f0a00a306e17b17b00009f0a00a302717a17a00009f0a00a301817917900009f0a00a300d17817800009e03e07e08317717700009e02b07e08117617600009e02203d04017517500009e03c07c08317417400009e03207c08217317300009e02906d07217217200009e,
0xa10890a305c1ba1ba0000a10890a30381b91b90000a10890a30161b81b80000a10890a30041b71b70000a004c0720751b61b60000a003e07e0831b51b50000a004806e0751b41b40000a003c07c0831b31b30000a003c0600671b21b20000a002906d0721b11b10000a005107a0851b01b00000a002707a0811af1af0000a002705e0651ae1ae0000a002704504c1ad1ad0000a001805e0631ac1ac0000a00180510561ab1ab0000a001804504a1aa1aa0000a000d07a07d1a91a90000a000d0450481a81a80000a001e06b0711a71a70000a001e0390401a61a60000a00110500551a51a50000a00110440491a41a40000a001103903e1a31a30000a000803903c1a21a20000a000801701a1a11a100009f0590820851a009f00009f05507e08519f19f00009f03e07e08319e19e00009f03d07d08319d19d00009f03307d08219c19c00009f02203d04019b19b00009f03c07c08319a19a00009f03c06006719919900009f03207c08219819800009f02907c08119719700009f02906d072,
0x641df1df0000a10200520571de0520000a10130520551dd1dd0000a101302802b1dc1dc0000a105107a0851db1db0000a102707a0811da1da0000a101f05e0641d91d90000a101f0510571d81d80000a101805e0631d71d70000a10180510561d61d60000a101804504a1d51d50000a104406b0751d41d40000a101e06b0711d31d30000a101e0500571d21d20000a101e0390401d11d10000a101704404a1d01d00000a101103903e1cf1cf0000a100806b06d1ce1ce0000a103805c0671cd1cd0000a101605c0631cc1cc0000a101604304a1cb1cb0000a101602e0351ca1ca0000a10100430491c91c90000a101003803e1c81c80000a100b0430481c71c70000a100b03803d1c61c60000a100b02e0331c51c50000a100405c05f1c41c40000a100402e0311c31c30000a10040100131c21c20000a10890a30821c11c10000a10890a30711c01c00000a10890a30351bf1bf0000a10890a303c1be1be0000a10890a306b1bd1bd0000a10890a30441bc1bc0000a10890a30171bb1bb000,
0x8901804504a20320300008900d04504820200d00008900d01f02220120100008904406b07520020000008901e06b0711ff1ff00008901e0390401fe1fe0000890170500561fd1fd00008901704404a1fc1fc0000890110500551fb05500008901103903e1fa1fa00008900801701a1f91f900008903805c0671f81f800008901605c0631f71f700008901604304a1f61f600008901602e0351f51f50000890100430491f41f400008901003803e1f31f300008900b03803d1f21f200008900b02e0331f11f100008900405c05f1f01f000008900402e0311ef1ef0000890040100131ee1ee0000a10590820851ed0a10000a10400640671ec1ec0000a10350560591eb1eb0000a103e07e0831ea07e0000a104806e0751e91e90000a103307d0821e807d0000a102203d0401e71e70000a103c0600671e61e60000a103207c0821e51e50000a102906d0721e40720000a10290600651e31e30000a101a0320351e21e20000a102805f0651e11e10000a102006c0711e01e00000a102005f,
0x22610501e0990920d40d80db1d32260000a302006c0712262260000a30180510562250180000a301804504a22404a0000a304406b0752230750000a301e06b07122201e0000a301e0390402210390000a30170500562200170000a301704404a21f21f0000a301104404921e21e0000a300803903c21d03c0000a300801701a21c01a0000a303805c06721b05c0000a301605c06321a0160000a301604304a2192190000a301602e0352182180000a30100430492172170000a301003803e21603e0000a300b0430482152150000a300b03803d21403d0000a300b02e0332130330000a300405c05f21205f0000a300402e0312112110000a300401001321001300008905908208520f05900008904006406720e20e00008903c07c08320d07c00008902906006520c20c00008902005f06420b20b00008905107a08520a07a00008902705e06520905e00008902704504c20804c00008901f05e06420701f00008901f05105720620600008901805e063205205000089018051056204204,
0x862251bd1ff11e13e21911011f1df11000010510a1df11d11f1cc1bc0840862191ff13e0f90000710160191bc00000512d0711cc0001cc10510a1fc1fc0001fc20000512d0711fc00007f08601607111d11e0050461e01fc0e61fc00009920007f0860511d411e1280161cc00011f1261d301611e0510000921c91c90001cc0e30f80f90930990510aa0ab0e60f120007f0861c91bc1101261c20160af1c900004604b1b71fe10e1101452180161c911a1c90002001ff04b2000000511bd20011e1280460841d005f11005100007f0861b81f610e11e04605f1d41260510000510df0e60e80930991cc1cc0001cc07f0861f71cc0001cc04604b0841ba1261281cb22611d1cc0002251fc1cc01c03f0af0b003e1cc0000200990560512251c410e1102191cc01c03f0aa0ab1f30510001261280752250000460841f005100007f0861f71f01ba0aa0461262190af10e1c205600010510a1c402000009309914d0a30000d40d80db16606c00008c14c09214c00008c14c14c00010510a05f071,
0xab1f31580001b709709700009909b09b0000af0b003e1df0000ad0ae03e1fc00011d11f21911f0001d31941940001fc10510a0931cc0a72001ff13e04b19419400019411d11f2191940001940b011e1df1520f70be0bd16e1940001bc2191231d90ad10321813b02d03e03a1df0f50f71590aa0ab0551500540a51aa1730521141580b80cb19419400015815b0c51580000e40e515d0c70c817315b1900c51730000bb0cb17317300015e0a51591501590001df1ec0e71df0000f50f70eb1eb2041140541e215d0e40c30c91581591ad0cd15900015414e1d90bb0b801203a0f71d816e1140bd15c1fa1531fd0a60541990c00d11b41d90000aa0ab1fa1fa0000ae1231d91d80f712300009914d1ff1bd0b713e04b11e1bb21f0aa0ab11f1d10ae09a1790a50a61771fc00000101d1011d31d30001c90d40d80db1fc1c90001fc00101d1011d31fc0001fc0e80f81df1fc0000f90991df1df0001102250511df1281d311d21f04604b20b1df00001610e11d1df1df00001913e20b225000084,
0x1c313b1041f81c50e01f800000512d1b71f00161040e01091c50050000e21a61760ba0bb1770f10e31c920e18b13b02621817600013a04b21804a1221a60000e20190bb0be0c41a616c13513a07c1a22180b91091700160e90151f20e20000991891890000ea0a30b60b71770f10e61fe13513a10c1b32181af0b91201221b018902a0c21f216f0ec1890000dc0dd0ea0ea0000ea10c1760ba0bb1770f10e31c920e18b13b1202180ea0001a61620b60b70f00f117617600013a04b21821f12210c0000e20190bb0be0c41a613513a01a1a22181ef0b912209c17010c16c07c0e90ea1c70ea0000f10f217116c0001770e31f80151f21a90ec0c90c316f0190000b60b71770e31f80151f21a90ec0bf16f0e20000190ad0ae1fc1b901201c0ab15e1b80a50a60960991830950b60b719e11d03913a1f50f30f40e216d16b1f620516c1c91490d11b01f600009309609600014e01209b1df15809a1b81530930a50a61a30b60b71b50190970df0de16d1561680e110a0c01ca18a0260190000aa,
0x1220000ec0e00f110f11517801800e1780001cd1c410f10f00011a1251262180181861430540bb0be0c420c16c0e90a10180000171c80ad14e21f0930dc0dd1f110a1071091c62180ec0e013b14513a1f004a1250180760f11861780b70bb0be1291a71f00000c90c316f0f10000161cd01513b0e01f11f10000990f10dc0dd21f21f00021f11a0161cd01513b0e01f121f0002181c313b14501621f11510d1c601a0e009d1f021f0000a30b60b71770f11d111921813b14514301611f1ae1150c019d0f10000ae14e1f60991ef0a30b60b71770f10e60f201721813b14513a01621f1ff12507601801700012012217a21914403b0171241bd1d406f0f81f00170000dc0dd1ef1ef00000a12221903b1451ef1ef0002181c314510f21f00a0000930dc0dd1f62181c314510f04a1f600010912201621913b03b1ef1f60001f60a80a91b91f30ae0b001201c1791b80a50a600a1f30001890930dc0dd1760050190bb0be0c416c1f810912201621912b02f1491f21ef05900a0e907c00a000218,
0x1ec0e712d00010e11e17e11617b2150c31261911990cd1140731d210311600008d0d40d30b60b716d08d0000921f31f30001f303a03f0a31f30001b80af0b00a31f50a300017c0a914e09615e0990950a50a61830b60b719e10e11d11e1f52030e701e1c21c41f500003b1451b71f50df0f316d1f50000f60f42041f507613a01e01e00001303b20321e0e70f61262041c40760e30ef15216e0bd1c40001c80a814e09615e0990950a50a61830b60b719e10e11e0de1b707503b21720312610f0f50e01f51c614311617c17c0000df0de1681c60c311618d0de0001b703b20312207506f0762052040f707500012610f0f50e30e00f71f512216816e13b1431160ca17d1220000aa0ab1c80a30001b80aa0ab0a31b80000a31790ad0ae1c80a30000a50a60a30a30001f01500ad14e0a30a30001f40a30930b70991770e61ee03b09c04a10d01a09d0a30000dc0dd1ee03b04a1f417812211511110f0e30f71770bb0c41700b90bc16f0f01750ca18a18819912112011f0a11f40001c61c5122,
0x1cf15b10311d21817100019a13e0ad10b19e0a521911b03f15e0aa0e61dd1711120bf19d13e0001fc15101c0ab15e11b00001203a1fc21900014e15401203a11303e13e0000b80b91691d70001540b819a1141d50f81d711b1b21c013e04b2191b200007f0861fd1b200f1b20000ac0941d318b0ff0fd1d21d200016d0d90d716e0bd0b91b40ac09415601d1011d20070ff1961b400011601203a1df1fc15609b09a1fa10a1531d61d70a50a61b51bc0860841940ef0550541b418a12110603d1b40000d10c01b41b400014e1610ad0ae11611600011601c03f1fc1160001161fc19915e2040a50a619e1510e70991bb11d0391d213504b03c11203d01502a1b21ad0d111600010310210a05c01508413b03d20311f2181060e711e1960521120e70000aa0ab07e1cf15110a0a60d005c1aa08419900012d0aa0ab0ec07e1cf16810310210a0c00bf1921061e711d11f21814511600015e2040a50a607604e14419e1b61b120311f0d100f1ae12d1161bb21910310210a21819913b114159052,
0x1b20a61530ad21901c15e0aa0ab0e61cf1031021dd11303b1aa0d00cf1ab1441af1c919719819c1140c02172151ac01519c00003b14521103b00010611219719700011d11e1e01e00001fc03f11311d11e1e011300011310611219711300003d0151ac0c00c119c11300021813b0161ac11810a0c00c119c03f00001c03f1fc01c00014e09b01203a1df1fa15315300013e1c019a18111b14e09b18b01203a09a1061df1fa03e03d1861d61130c01b21b20000ad21910b19e0a511b03f15e0aa0e61dd11211419d0c01ac08421721501511b00018113d03a03f0ad1af19e1431440cb20417f0aa0ab1031cf1810001c913d0ad2191af1c00aa0ab0e61cf15110310203f14321811d11e1e01c00001c003f1442041c00001fc1511b301c13520404720311f0f80f420506f13b1c01ff11e0991bf1031c000014e09b01203a1df1fa1b51530a513d0001690bd13e1c913d13e00013d14e09b15401203a11d1fa1b51530a513d0000ad21915f1af13d02d1712041441fc1b313513d0000aa0ab,
0xd91df1601dc0b80b910615f1ab02d02a0330b60000b609f09f0001b40d80db09f09f0000b00d60d91df0b80b92000ac0ad0ae21901c16015f02d17110e19f19e0c715e1670aa0ab0ed1cf16a1030c109f09f0001c91b014402a1fc1a91350bf0c718e10510e10b09901a10e0001be0a619e1711c91b014402a15103d0f611820305c1491710001ab15e14402a0ab1fc03d1351121be1be0000a50a619e19e00014e15515401203a0fd11c09b15315a1fa0a50a61211171b51511c90f61861d52000c01250861802000001720bd1df0ac1d315518c0ff1df0001df15a0ae0471df00014e15318c01203a0a50a61c91b515a0000ad21901c1600471ab15e14402a0aa0ab0e603d1cf1021061dc0470001211df0ad21901c1600471ab14402a03d11211715a1df0000a50a619e1c91b01441511b30ab0f604720304700014e09b15301203a0a50a61df1fa1511b50f61c91d519a1141df0000ae1211551210001d21d70b00b000019c0ae0b014e09b15301203a0a50a61fa1b51d61c912118b0b0,
0x21901c09916115f04b07619e15e0aa0ab07e1d700010a1941cc11f08605c0761ab0a50a61a515b1350ab1f907600015603a1d31d70000b816d0d90d716e1d70bd12d12d00012d15603a00110101d1821d800712d0000ac0ad0ae21901c09916110310212d12d00012d1fc15112d00012d03b0aa0ab0ec07e16810a11f0ca1e71061951921120c30521aa0900d017412d00019915e0a619e1510e715100014e01203a1a303a0000d80db0b80b800019a14e01203a1a31d31d218b0d60d90fd1df1540b80b800009b1530a50a61a31a30000ac0ad0ae21901c19a19a00019a1c91af09910310210a1b31431d71e00d90e808e16b0c219a00009914d09900010310210a1431e00e80e608e20315e0c309009103b0a615d1fc1b31331b300021801614313b1fc14300019e15e0aa0ab0e61cf1031020b61d71dd19700e02d1600ec20613a0361aa21711419a1980cf19a00020620100f0541a101f1290f805f1251271e920600014402d20602d00021103300e1291a100e00014402a03d1440000d6,
0x1e213b0661142170660001691660da1660000d50ee1e511211407d0eb2050150660461c11120002172150150150000aa0ab07e07e00009f12d09f00012d0bc0ba1cc12d00018c0d80d70d516e0da1560ac0ad0ae21901c0991611031021cc19e15e0aa0ab07e1cc00010a1cc1bc1cc0000c511d11f2181bc0661bc00004c05e18f1a415e1ab0ab0541aa0c50c21630c50000a50c919b1681060ed1e10e50911f92050c20841a41a81331a400004c0c919b1681060ed1e304c00015e1ab0ab1e60ed0f705404c00d02a04c00003b14905c05400011211419b1ab14405407105e0460f704c05e0000840542150540000a60c919b19b00015603a00110101d1ce1870071560001690da0d60d91661d703603a1541d30fd0fb18c07204f18c0000ac0ad0ae21901c09915f1031021dc1c910a1b003615e0c91671a90ed0542050360000aa0ab0e61651e00a62181430360cc03600019e15e1ab0aa0ab0e61651dc0ce1061440cc04b03617f1dc0001aa04c0c50f815716a0cc0cc0001d70ac0ad0ae,
0x14c0a70a40a40000a70b10ac14e0a700014c08c14c00014c0a70a700014c09214c00014c0ac0ac00014c09814c00014c0b10b100014c0a41f314c0001f30a708d06c1f300009f0b70bb0be06c15206c00011f0b90bc09409903a2191031020ad0ae01c0ef0ab07e10a08416014311d11e1910c40c61aa03b0541fc19905c06f07a1520da1520000d90d70ec1651670a60d00ca1aa1ac08405407a08400015e0a50c408e18d15708f1061640da0ef2042051441491601ad0d70d216a0ef0000ac0941011960940001720fd0fb1551960d904f1db1960001541850d70d504f1721db0da1720001660d70d511f2190ac0941011da0ff0fd18411f00010101d18510100003a21921900014e0ac0ad0ae01c0991031020660aa07e10a11f11f00011f0c40c61ab1aa05411f00008e1570a51ab0541aa11f0d219011f00015e0a50c408e14f18e1571120ee10a06611d11e191066000218016]

def Φ5 : ∀ v, v < 24 → (Tm 0x8c5).testBit v = true → v < 5 ∨ (7 ≤ v ∧ (0x8c5 : Nat).testBit (v - 7) = true) := by decide
def Φ6 : ∀ v, v < 24 → (Rm 0x8c5).testBit v = true → 5 ≤ v ∧ ¬ (7 ≤ v ∧ (0x8c5 : Nat).testBit (v - 7) = true) := by decide
def Γ8 : Φ 0x8c5 η6 δ5 δ6 η7 = true := by decide +kernel
def Γ9 : θ 12 12 4095 255 639 37 (υ ο8 η6 δ5 δ6 η7) (ψ η6 δ5 δ6 η7) ξ3 = true := by
  decide +kernel

-- params: depth 12 tokBits 12 tokMask 4095 perChunkM1 255 steps 1126 chainFuel 51 nfixed 1179
def ξ4 : Nat := 0x1101116000000000000000000000000000000000000000000000000000000000008008c00000000000000000000000000000000000000000000000000000000000000080000fffffffffffffffffffffffffefffffffff
def δ7 : List Nat := [0x7,0xb,0x13,0xd,0x15,0x19,0x182,0x8082,0x100082,0x184,0x8084,0x100084,0x504,0x188,0x8088,0x100088,0x508,0x510]
def β4 : List Nat := []
def β5 : List Nat := [0xa82,0x400282,0xc00082,0x40602,0x2a02,0x22202,0x60202,0x1c02,0x80c02,0x5402,0x44402,0x804402,0xc0402,0x880402,0x3802,0x7002,0x203002,0x15002,0x406002,0x222002,0x602002,0x54002,0x444002,0x70002,0xe0002,0x2a0002,0xa80002,0x20304,0x11104,0x201104,0x30104,0x220104,0xa00104,0x2a04,0x402204,0x440204,0x3804,0x101804,0xa804,0x88804,0x180804,0x7004,0xe004,0x406004,0x2a004,0x602004,0x1c004,0x80c004,0x54004,0x444004,0xc04004,0xa8004,0x888004,0x150004,0xe0004,0x1c0004,0x540004,0x380004,0x700004,0x20308,0x201108,0x30108,0x220108,0xa00108,0xe08,0x40608,0x2a08,0x22208,0x402208,0x60208,0x440208,0x1c08,0x5408,0x44408,0x804408,0xc0408,0x880408,0x3808,0x101808,0xa808,0x88808,0x180808,0x7008,0x203008,0x111008,0x301008,0xe008,0x406008,0x2a008,0x222008,0x602008,0x1c008,0x80c008,0x54008,0x444008,0xc04008,0x38008,0xa8008,0x888008,0x70008,0x150008,0xe0008,0x2a0008,0x1c0008,0x540008,0x380008,0xa80008,0x700008,0xe00008,0xe10,0x40610,0x2a10,0x22210,0x402210,0x60210,0x440210,0x1c10,0x80c10,0x5410,0x44410,0x804410,0xc0410,0x880410,0x3810,0x101810,0xa810,0x88810,0x180810,0x7010,0x203010,0x15010,0x111010,0x301010,0xe010,0x406010,0x2a010,0x222010,0x602010,0x1c010,0x80c010,0x54010,0x444010,0xc04010,0x38010,0xa8010,0x888010,0x70010,0x150010,0xe0010,0x2a0010,0x1c0010,0x540010,0x380010,0xa80010,0x700010,0xe00010]
def δ8 : List Nat := [0x9e,0x11e,0x21e,0x1001e,0x10001e,0x40001e,0x80001e,0x1020e,0x8020e,0x10020e,0x80020e,0x840e,0x1040e,0x10040e,0x40040e,0x40100e,0x4800e,0x20800e,0x40800e,0x41000e,0x42000e,0x82000e,0x84000e,0x90000e,0x4216,0x8216,0x10216,0x100216,0x200216,0x8416,0x10416,0x100416,0x400416,0x20816,0x802016,0x120016,0x820016,0x840016,0x108106,0x9206,0x104206,0x108206,0x208206,0x90206,0x900206,0x102406,0x108406,0x208406,0x408406,0x410406,0x120406,0x420406,0x420806,0x820806,0x49006,0x409006,0x421006,0x821006,0x841006,0x481006,0x842006,0x902006,0x124006,0x248006,0x920006,0x91a,0x211a,0x411a,0x811a,0x4011a,0x8011a,0x10011a,0x40011a,0x421a,0x821a,0x1021a,0x8021a,0x20021a,0x80021a,0x12001a,0x82001a,0x490a,0x4090a,0x40090a,0x4210a,0x8210a,0x10210a,0x8410a,0x10410a,0x4810a,0x10810a,0x40810a,0x48010a,0x920a,0x8120a,0x8420a,0x10420a,0x10820a,0x20820a,0x9020a,0x21020a,0x90020a,0x1240a,0x10240a,0x10840a,0x20840a,0x40840a,0x21040a,0x41040a,0x12040a,0x42040a,0x42080a,0x82080a,0x40900a,0x42100a,0x84100a,0x84200a,0x90200a,0x12400a,0x24800a,0x92000a,0x4912,0x40912,0x400912,0x42112,0x82112,0x102112,0x84112,0x104112,0x48112,0x108112,0x408112,0x480112,0x9212,0x81212,0x801212,0x204212,0x208212,0x90212,0x810212,0x900212,0x12412,0x208412,0x408412,0x410412,0x120412,0x820812,0x840812,0x421012,0x841012,0x812012,0x902012,0x920012,0x49c,0x109c,0x209c,0x409c,0x2009c,0x4009c,0x8009c,0x20009c,0x1081c,0x80081c,0x41001c,0x81001c,0x248c,0x2048c,0x20048c,0x2108c,0x4108c,0x8108c,0x4208c,0x8208c,0x2408c,0x8408c,0x20408c,0x24008c,0x10420c,0x9020c,0x81020c,0x40840c,0x41040c,0x2480c,0x21080c,0x41080c,0x42080c,0x82080c,0x24080c,0x84080c,0x40900c,0x81200c,0x49000c,0x2494,0x20494,0x200494,0x21094,0x41094,0x81094,0x42094,0x82094,0x24094,0x84094,0x204094,0x240094,0x801214,0x84214,0x104214,0x204214,0x208214,0x90214,0x210214,0x102414,0x408414,0x410414,0x24814,0x204814,0x210814,0x410814,0x810814,0x420814,0x820814,0x840814,0x409014,0x821014,0x841014,0x92014,0x812014,0x842014,0x902014,0x124014,0x490014,0x920014,0x2498,0x21098,0x41098,0x81098,0x42098,0x82098,0x24098,0x84098,0x204098,0x240098,0x4918,0x40918,0x400918,0x42118,0x82118,0x84118,0x480118,0x81218,0x801218,0x204218,0x90218,0x210218,0x810218,0x900218,0x210818,0x820818,0x840818,0x812018,0x842018]
def ν1 : List Nat := [
0x5c0600c70c700000c0250290c60c600000302e02f0c50c50000670840860c40c400004c0650670c30c300004104c04d0c20c20000360400410c10c100003e0700740c00c000002b03e0400bf0bf00006106f0770be0be0000330610650bd0bd00001c06f0700bc0bc00001b02902b0bb0bb0000150600610ba0ba00001501b01c0b90b900000f0140150b80b800004507b0840b70b700003a04504d0b60b600001907b07f0b50b500001903a03e0b40b400000e01901b0b30b300000a0450460b20b200000a00e00f0b10b100002f0390410b00b000001202f0330af0af0000090120140ae0ae00000603903a0ad0ad0000690780870ac0ac00000206906b0ab0ab0000020070090aa0070000050a90050000050a80a800004e0a704e00001d0a601d0000010a50a50000050a40a400004e0a30a300001d0a20a20000010a10a100004e0a00a000001d09f09f00000109e09e00008a08b09d09d00008908b09c08900008908a09b09b00008808b09a09a00008808a099099000088089098098,
0xf20f200000a00e00f0f10f100003906b0740f00f000002f0390410ef0ef00001206b06f0ee0ee00001202f0330ed0ed0000090120140ec0ec00000603903a0eb0eb00000600900a0ea0ea00005c0790860e90e900002e05c0650e802e00002502e0360e702500000c05c0600e60e600000302e02f0e50e50000680760770e40e400005a0670680e30e30000590740760e20e200004d05905a0e10e100004104c04d0e00e00000400570590df0df00004a0800840de0de00003504a04c0dd0dd00007007f0870dc0dc00003e0700740db0db00002b03e0400da0da00002407f0800d90d900002402b02c0d80d800006106f0770d70d70000230330350d60d600001c06f0700d50d500001c0230240d40d400001501b01c0d30d300004605205a0d20d200002104604a0d10d10000140210230d00d000000f0520530cf0cf00000f0140150ce0ce00003906b0740cd0cd00001206b06f0cc0cc0000090120140cb0cb00005c0790860ca0ca00002e05c0650c90c900002502e0360c80c800000c,
0x2f03904111c11c00001206b06f11b11b00001202f03311a11a00000901201411911900000603903a11811800000600900a11711700007708608711611600006807607711511500006708408611411400005a06706811311300005907407611211200004d05905a11111100004c06506711011000004104c04d10f10f00004005705910e10e00003604004110d10d00004a08008410c10c00003504a04c10b10b00002c03503610a10a00007007f08710910900003e07007410810800002b03e04010710700002407f08010610600002402b02c10510500006106f07710410400003306106510310300002303303510210200001c06f07010110100001c0230241001000000530600680ff0ff0000290530570fe0fe0000150600610fd0fd00001501b01c0fc0fc00004605205a0fb0fb00002104604a0fa0fa0000140210230f90f900000f0520530f80f800000f0140150f70f700004507b0840f60f600003a04504d0f50f500001907b07f0f40f400001903a03e0f30f300000e01901b,
0x14700009809909a09b08909d14614600007708608714508600006807607714407600006708408614308400005a06706814214200005907407614107400004d05905a14004d00004c06506713f06500004104c04d13e13e00004005705913d13d00003604004113c13c00004a08008413b04a00003504a04c13a03500002c03503613902c00007007f08713807f00003e07007413713700002b03e04013602b00002407f08013513500002402b02c13413400006106f07713306f00003306106513213200002303303513113100001c06f07013001c00001c02302412f12f00005306006812e05300002905305712d02900001b02902b12c12c00001506006112b01500001501b01c12a12a00004605205a12904600002104604a12812800001402102312712700000f05205312600f00000f01401512512500004507b08412404500003a04504d12303a00001907b07f12201900001903a03e12112100000e01901b12000e00000a04504611f00a00000a00e00f11e11e00003906b07411d11d,
0x9809a08905816916900009809a08907e16816800009809a08903116716700009809a08906c16616600009809a08905116516500009809a08902716416400009809a08902016316300009809a08905d16216200009809a08905016116100009809a08902616016000009809a08901f15f15f00009809a08901815e15e00009809909b08515d15d00009809909b08315c15c00009809909b08215b15b00009809909b07315a15a00009809909b07215915900009809909b07115815800009809909b06315715700009809909b03f15615600009809909b06e15515500009809909b06c15415400009809909b05115315300009809909b02715215200009809909b02015115100009809909b07a15015000009809909b05014f14f00009809909b04414e14e00009809909b02614d14d00009809909a09b08909d14c14c00009809909a09b08909d14b14b00009809909a09b08909d14a14a00009809909a09b08909d14914900009809909a09b08909d14814800009809909a09b08909d147,
0x9d06a18e18e00009909a09d04f18d18d00009909a09d04318c18c00009909a09d03818b18b00009909a09d01e18a18a00009909a09d01718918900009909a09d01118818800009909a09d00818718700009805808208518618600009803f06306618518500009803405505818418400009805407e08518318300009803d07e08318218200009804706e07518118100009803c07d08318018000009803207d08217f17f00009803206e07317e17e00009802206e07117d17d00009802203c03f17c17c00009803107c08217b17b00009803106d07317a17a00009803006c07317917900009803005105817817800009802706c07217717700009802006c07117617600009802005e06317517500009802005105617417400009801305105417317300009805007a08517217200009802604404b17117100009801f05d06317017000009801f05005616f16f00009801805005516e16e00009800d01f02216d16d00009801e04f05616c16c00009809a08908316b16b00009809a08908216a16a,
0x1b300009902706c0721b21b200009902705e0641b11b100009902006c0711b01b000009902005e0631af1af0000990200510561ae1ae0000990130510541ad1ad00009901302702a1ac1ac00009905007a0851ab1ab00009902605d0641aa1aa00009902604404b1a91a900009901f05d0631a81a800009901f0500561a71a70000990180500551a61a60000990180440491a51a500009900d0440471a41a400009900d01f0221a31a300009904306a0751a21a200009901e06a0711a11a100009901e04f0561a01a000009901e03803f19f19f00009901704f05519e19e00009901704304919d19d00009901104f05419c19c00009901104304819b19b00009901103803d19a19a00009900806a06d19919900009900803803b19819800009900801701a19719700009909a09d08219619600009909a09d05819519500009909a09d07a19419400009909a09d05d19319300009909a09d04419219200009909a09d02619119100009909a09d01f19019000009909a09d01818f18f00009909a,
0x300510581d71d700009a02706c0721d61d600009a02006c0711d51d500009a02005e0631d41d400009a01302702a1d31d300009a05007a0851d21d200009a02607a0811d11d100009a02604404b1d01d000009a01f05d0631cf1cf00009a01805d0621ce1ce00009a00d07a07d1cd1cd00009a00d0440471cc1cc00009a00d01f0221cb1cb00009a04306a0751ca1ca00009a01e06a0711c901e00009a01e04f0561c805600009a01e03803f1c703f00009a01704f0551c61c600009a0170430491c51c500009a01104f0541c41c400009a0110430481c31c300009a01103803d1c21c200009a00806a06d1c11c100009a00803803b1c01c000009a00801701a1bf1bf0000990580820851be09900009903f0630661bd1bd0000990340550581bc1bc00009905407e0851bb1bb00009903d07e0831ba1ba00009903c07d0831b91b900009903206e0731b81b800009902206e0711b71b700009903107c0821b61b600009903106d0731b51b500009903006c0731b41b40000990300510581b3,
0x1fc1fc00009b02706c0721fb1fb00009b02006c0711fa1fa00009b02607a0811f91f900009b02604404b1f81f800009b0180500551f71f700009b03705b0661f61f600009b01605b0621f51f500009b0160420491f41f400009b01602d0341f31f300009b0100420481f21f200009b01003703d1f11f100009b00b0420471f01f000009b00b03703c1ef1ef00009b00b02d0321ee1ee00009b00405b05e1ed1ed00009b00402d0301ec1ec00009b0040100131eb1eb00009b08909d0811ea1ea00009b08909d0721e91e900009b08909d07c1e81e800009b08909d0281e71e700009b08909d05b1e61e600009b08909d0421e51e500009b08909d0371e41e400009b08909d02d1e31e300009b08909d0161e21e200009b08909d0101e11e100009b08909d00b1e01e000009b08909d0041df1df00009a0580820851de1de00009a05407e0851dd1dd00009a02a07e0811dc1dc00009a03c07d0831db1db00009a03206e0731da1da00009a03b07c0831d91d900009a03107c0821d81d800009a,
0x8902807c08122022000008902806d07221f21f00008902805f06421e21e00008901a05f06221d21d00008901a03103421c21c00008902706c07221b21b00008902006c07121a21a00008901305105421921900008902605d06421821800008902604404b21721700008901f05d06321601f00008901805d06221521500008901805005521421400008901804404921321300008900d07a07d21221200008903705b06621121100008901605b06221021000008901604204920f20f00008901602d03420e20e00008901004204820d20d00008901003703d20c20c00008900b04204720b20b00008900b03703c20a20a00008900b02d03220920900008900405b05e20805e00008900402d03020703000008900401001320620600009b04b07207520520500009b02a07e08120420400009b02206e07120320300009b03b07c08320220200009b03b05f06620120100009b03107c08220020000009b03106d0731ff1ff00009b02806d0721fe1fe00009b02805f0641fd1fd00009b01a031034,
0x8524507a00009d02607a08124424400009d02605d06424305d00009d02604404b24224200009d01805d06224101800009d00d07a07d24007d00009d00d04404723f23f00009d04306a07523e07500009d01704304923d01700009d01104304823c23c00009d01103803d23b23b00009d00806a06d23a06d00009d00803803b23923900009d00801701a23801a00009d03705b06623705b00009d01605b06223601600009d01604204923523500009d01602d03423423400009d01004204823323300009d01003703d23223200009d00b04204723123100009d00b03703c23003c00009d00b02d03222f03200009d00401001322e01300008905808208522d05800008904b07207522c22c00008903405505822b05500008905407e08522a05400008903d07e08322922900008902a07e08122822800008902a04804b22722700008903c07d08322622600008903207d08222522500008902206e07122407100008903b07c08322322300008903107c08222222200008903106d073221221000,
0x9e1e118823c0d600a04503a0832491d90be08100009e1a20c31b40b60b21d91d900009f08d09e1701750070ad1c024900008d09e09f0ac1a20b70c41750830000a004e09e09f0911130f51a018d1df0fa0940f009518e1990ae0b816d0d307615f2102181340ae00004e09109309409400004e09e0a009f1ec0f21f319e0d30d40d50bc17d0a500023c07510401d00004e0c60da1ee1f30f214600004e1f615c0ca08c0000c50c816016000004e1ed1ec0c908e0000a009f09e05603f04d0a20000a81df16c0a30000a009e09f04e08e0a20a316c16c00009104e0a10a41df1df00009f0c00b41d51d50000a007606f0861dd1dd00004e09109100009f0a009e04e04e00008d0a00a000008d09f09f00008d09e09e00008c08d09114608d0000a501d04e1a004e0000a108c14709e09d00011603d03d00010610c23524a0000e911407503d00009d03d07e08324a07e00009d02a07e08124902a00009d03b07c08324807c00009d03107c08224703100009d02805f06424602800009d05007a,
0x9e0a018d18d00009e18c18c00009e18b18b00009e09f18a18a00009e18918900009e18818800009e1871870000a018618600009f1851850000a01841840000a018318300009f17d17d00009f17c17c0000a017817800009f17617600009f1751750000a009f1741740000a01731730000a017217200009f1701700000a009f16f16f0000a016e16e00009f16d16d0000a01691690000a016516500009f1631630000a016116100009f15f15f0000a015d15d00009f15815800009f15715700009f1561560000a015315300009f1511510000a014f14f0000a014a14a00009e14714700008d0ac0ac00008d0ab0ab00008d0070070000a009f09e0fa0fb1a011400009104e09e0a009f1d910f0f51111ec08e0941a018d0c81140950fa14203121801f02c1d900009e0a009109f08d04e1d90931480070ab1c01c10ad0b01741760e22110650761d818d0831121d900008d09f0a009104e0ef0f00eb0951ec0830c81d90ab16f15f1d20351422182111340e00e22342051fa1051d900009104e,
0x1ee1ee00004e1ed1ed00004e1ec1ec00004e1eb1eb00004e0911e61e600004e0911e51e500004e0911e41e400004e0911e31e300004e0911e21e200004e0911e11e100004e0911e01e00000a01de1de0000a01d71d700009f1d409f0000a01d21d200009f1cf1cf00009f1cb1cb00009e1ca09e00009e09f01e01e00009f09e0a005605600009e09f03f03f0000a009e1c61c600009e1c51c50000a009e1c41c400009e1c31c300009e1c21c200009e1c11c100009e1c01c000009e1bf1bf0000a009909900009f1bd1bd0000a01bc1bc0000a01bb1bb00009f1b71b70000a01b31b300009f1b01b000009f1af1af0000a009f1ae1ae0000a01ad1ad0000a01ab1ab00009f1a81a80000a009f1a71a70000a01a61a600009f1a31a300009e1a21a200009e09f1a11a100009e09f0a01a01a000009e09f19f19f0000a009e19e19e00009e19d19d0000a009e19c19c00009e19b19b00009e19a19a00009e19919900009e19819800009e1971970000a019519500009f19019000009e18e18e000,
0xf11d40001740b60ad0b419b0be0ba0bd17d1840d31eb0ea0f11a40a000018c1e50b60e117424a00004504e0f803c00e01505b2101150db0da08324a0ea0951fb01f10a10503523404e00009314801f0070b00351d824a0001a018d0f914219c23b0be0ba04e0931480ad1741760e204e0000ea1eb09501f12f2100d30d517d04e00009104e24a09100009104e09709700009104e09609600009104e09509500009104e09309300009104e09209200004e09009000004e08f08f00009104e05b05b00004e09101601600004e09123523500004e09123423400004e09123323300004e09123223200004e09123123100004e09103c03c00004e09103203200004e09101301300009121121100009121021000009120f20f00009120e20e00009120d20d00009120c20c00009120b20b00009120a20a00009120920900009105e05e00009103003000009120620600004e1f61f600004e1f51f500004e1f41f400004e1f31f300004e1f21f200004e1f11f100004e1f01f000004e1ef1ef00004e,
0x5e0ea0f10ca0c70c909303c1f003012a0e113111611519c0a009f1780bd09f0000b60ad0b41a41bf0b80a000008d1781860b60ac1a211600004e21d0ca0c70c90a000e1161f01ee0e110a1ca11508d1781860b60ac1a21ca0000c20b019b1a20bd0c01ce08d00018d19c0291ca1531780ea0af0c11911ca0000b60ad0b418c19d1ce0451060bd1ea1840da1ca0000f10f81eb1ec19c0d710a1160ad0b41ce0be0ba0bd17e11600003c2090f10f81311eb1ec19c0d710a1160ad1cb1cf0ba0a00001530e30df1e52051520451160c114c1790ac11600001503c0f10f818d14218c1e50b60e11531d400005b21d00e12f01c03c01e0ff0ab19c1cf0be21d0002100db0da21d0b40bf0c017721d0001d41891bf1051060071ce21d1eb0d424a0a021d0000ea0f103c02924424204521d0000930950ea04e0000561c612f1d400004e0c50cd0a00e11f20cb1d41760be19c0f803c1f000e0150d321d0a00000b60ad19b0be0ba1a217d0d31d40ea1ed09511518d14221000e12f1cb1d40000941a4,
0x21124906f0750451d908100009f19b0ef0eb0ec1df1eb0951ec0c90c50e00d61e515f24904a1d909f0000931480c50cd0940f30f119b19b00019b0b60b419d19b00019b0f91a01d710e1120c019d0c21780e10df20519b0001160e11780c219b1a419d0b919b0001f21f41f00d31160001df0940940000ab0ad0b01d70f909f09f00009f0e21781d40e01f209f0001761790e00d61f209f0001741780d61d40001c61e20bf0db0da17724a0001a01a11121d700023918b1e41141d723900009f1a018a0f803c1d42320ec09324a0531c408d1a11011040a00ad0b01d700e1c61e20bf0db0da1771d70001651d70e10651e51d70001a81a30ba0a00000ac0ab0c01d21c613508d00005b1151031a10ab1480c51e31ec1ee03502c1460c71e524a21e0d124a0001d413112f05b1151a10ab0c01bf08d0ec1030931481e30c51d400008d0b60b119b1a30be0ea1ce1df09508d00008d0ea1eb1510d60d420e08d00009314808d0c517820e0e11f21f00d308d0000f923b1d405b09f09f0001ca1df,
0x19c19e0b91d50001f21f40d307f00020a00e12a03020c23c1880650350cc0b81cf0bd0be17e1670000fd1d81672110ca0c720a00e12a12c03020c05d0350cb10e22319e07f1d51d500014206505608d1e31d710216700018c1e50b60c21780e30d22111f51d820a12c05324218d10e1d80000c60d31fd20c10d1321e31d800022918c1e523f0b60c212c1782420e310e21118d0532290002291f41f00c70d321120c14212f0562290001141ca1ca00009f0810930940f30f11d81671481ca0f91a018a1d710e0c008d18913512f13420c2420cb1422232110ca1ca00011622923323f23512a1ca00019b0ca0c70e320a1ee10d22904a0560291910c10bf17819d0b62290002230cb0d122917412a0b418f22900014208406505808400021114208418d1d21120830d10de22319b0000070ab0ad0b01c11d71781790f90e41162110d206f16723c0651670000c90c52111480070ab0b01c11d707606f0860f905618d20c23c1120d60350831d81d80000ef0f00eb0ec1df1eb1ec0c90c50d6081,
0x18d19e0bc2200cb1e120610200e1f31db0d90b517622000021e21f0762200002202280cb2280000c90c50c81611680f51110f01df1a018d06d09507621813401a2151050db1fb1610001ca1870070ae0ae0001d510f0f51111df1ec08e0941a018d0c90c50c80f009506d0762111620e017119e1001eb19c0d60be0ae0ae0000b40bf1b31710c21710001d516107f0941680f30cd09f19d0df14617810d0c20c11a91d500019d0bf0c017719d00019e19d10e1120c22051780e119d0000b60b419d09f0001741780d40bd17312c00018c1e50b60c20e11782290000fd1041ee1ff0d30cf1731670000ef0eb1ec07f0000931481680000c90c50c80e01e51611610001610931481610000ef0f00eb06d1df09508e0451611421622181d90290d61eb0fd03203518a1cb1000b10b801a1f401c0db0d91681540ac16100018d16110e0e21fb1610001d50ef0f00eb06d1df0951ec0c921107606f08620c1d20d60831d50000930941480f30c501a2291d51670c721107f19b2331d801512f0ff1cb,
0x1680eb0ec07f1df1eb0c90e00d61e524904a1d90810000c50cd07f0930940f30f122008108100008104a1352350810001f20cb0811f41f00d30810000e11740d40de1e21f322213410d0352420810000810f91f21160e11741f20001a01a310e1120b81730e10df2050810001f21e10de0d11312221160000b20b11a42200000810930941680f30f10c511612f13118f1e201704a22019b0ca0c716b2231f00b50d10d217419b00021119b1421f21d20f90ac1d719b0000cb0d32221f00ca19b2200001c220c0b80cb1a30f911623c19b04a0ca2231160001612201610001fe2202200002201680f00eb07f06d1df0c909521107606f08618d1d220c1110830d62200000c507f0930940f50f301a13413512f1c220c0b80cc2202200000c80c607f20a0941680f50f301a13512f00e1c220c0300b80cb03517c2231e50de1fe00016107f0930941680f50f30cd01a13413512f1c20b82200c614610d24203503020900e1610002280ca22010e1122422051fe0350d103008300e1cd2200001a0,
0x1f0000f50eb0f318c1e523109309f2350c20f10971630dd0301782290e32111d813207601d1d80001281270ae23f0f71c41881c300f0b60c21642310fc0fd2350810eb0931680c52291d816100009408e0ef08100010f0f51111b31640000070ab0ad1d71991120f010818d09309419e00f0f50970bf23f23c2352061021341d31640b90a50c823f00003f1281271c20ae0f70070ab1d71991120f010818d09309419e00f0f50970b923f18c1e523c2352061021350a51db0c90e00dd0c41851db0000f70810f700011423c0ec0f90930941a00f310e2352421340ae00008123c0ae0b91970f30fc1df23111e08100010f0f51111ec0941a00c90c50f01990be0bc1701970d61001eb0810000b80f70ae10f0f51111df1ec09409511e0c91cc0b21b30bd1750d60dd20d0f700023c0ae0ef0eb1df08e11e0fd2310ae0000930941680f30970c523520613424210e10d18d0a500f2310ae00011423c0ec0f70f91a30f70002390ae2390000ae1c003f0070810ae00016111408108100019b081,
0x1171741cb0b11ea0000d40d30710710001281272320ed0ee2290f61591172061570f20fd05b1e907608618d1c40fe2131e31461f302c0db0d41491ea1ff0c10ca0cb15a2191490000c90c50d61f52190db0d319917d0b821300003c00f18d1c41132130c90c50d61571001f50db0d32191991550b81570000ab0be1702190001a11570be1570001ee0ce0d31ff0e20cd1650ad0b416e2130001341462131001f30db1ff15903c1ee00f11e0ce0cf2191590000fd05b1e907618d08d0fe15a1590c11590001a01a111308d05b00f07603c1e92130001e90f21e90000c50c80e021720d13402c0d62132340db0d31000fc2031340001e52290e022900007518e0f60ac0c019e1890fe13413514c0ca1f50da0db1e91e90001df09409500a11e03c1d81272320fd0ed08e1d800018a0561d81ec22910b1d80000c90c51ed01f0fd0d61eb1d80001db1d81db00016118a05604600f1d81df0940950ef0f007f0c90c50c801f0dd0d61e51eb1110fa10019e0c01711990071d800015f01f0ab07601e,
0x1d80001db18b1e41d81d80001d81721d80001720931f423b17200023b11422904612805623b00009723b0301fd23b0001fd0ac0ab0c01681f719e18f0cd03c0ff19105b0461320762292322060f619413518a0711021f31fd0001ea1680cd1f703c19104622914907605b1100ff14619e1771fd00009e1660b614900005618d12802c0fe2291910f619100000f12505618d1c420612802c2290f61131910fe1f70a010b1f70001912440bf1351c61910000ad0b01781790e21ea0001ee1f30d31f70000f203c00f12505608d2321001011a11f40000c90c50c80e01680070ab1991f41010f223b03c12523b0001971770e20db1f71f41f51131f40000ea17217200014918a05604600f22903c10b0f21ea0c90c50c80e020b1721f520f0fd0ff23b19e01c0c001e1720000db0d320d11901f0d917719e1891971130fe01c0071fd01e0cf0ac1721720000b40bf0c01771770001e31461f30db1ea13205b0ff19e0b40bf0c01771ea0002320ee0fd1ff05b07601e0ab0c019707120d2060e10d1,
0x1271131c408e0b823b23b00023b0e10e20df20d1fd12102b13721b23b0001c620f0bc0d40d317d1fd00023b02b13c2341e31000c51e116f0d623b0002391e314611c18b0cd23b1371c60bc1f420020d20f0d423b00017417d0b50c71d21e60861f400021b22c11e2001cc1740b223b00000f13d07424a2391ec1e314611c18b0cd22c2001740b20b11cc1720000d10de20020000021716f0d10de20018b0000c512816f1171190d62062390002291d41d400023913d07424a1d40ab0c01db11711911c2060300c50d616f1d40001281d01781840b60da0db1c521b1211db0000c20c11d01d00000c50c80e021712800001e09e1270b60c21781d40e020d1d40000e10e20df22c24a00005618d1271131c423908d24a1281ed08e1210c910b1c62140b41af1790bd23900011711c2061280300ab0be0c90c50d617023900008d12811e1211c60b421424a1770f20c61e024a0000e20cd0db2142140001281371c60b41650e20df17712800009e1490b60e21651280000461280560460002391d8,
0x7421711711911c2060320d60fd18519a15c1890002010c90c50dd1f618501f11318d07415c1c30c40c30992010002190bd09e0990c415c0001ec1e320011c1672011f30f21001ef19a0c70b81f61851b91130c418d1cc00f2010002010b20b117c1cc0d311e2062010001740d20e32022011850dc1ff1761040be19a2010001251270561cb0740b80b101e19a0ac10008c15c1f30dc1671670001e518c23b1ec1e31f711c1980070b21911251271322311cf0f20c32351781210e305e07600023c1001f323512113720601d0d41f61740e31910000c90c50dd1f601f23c01d10013723523b00012711905601f01f00010b1021e519a23312512711923105607401e0ab0be0710c90dd1850710001d419f23b1d400023b1e518c0e00e119110219a23312512711923105607401e0710ab23b0001cb0b80ba1981cf0f11321df1eb2091210d320e0710001ec1e314613c1f71721060911f31211370db21b1910000f10f92312331251f70001982000b217417200011410b10c19800717205618d,
0xfd0002010fd2010001972000fd0fd0000fd05618d12711320d1f60d00ca2020fd00000f13d07420b0c60c71f611315a1f12271040fd1990ab0fd00015a0d611c1e315a0001970740961700b01b619700005618d1271131c41f608e0c70c91ef1e30f211c19708d0b40b917d1740e419700000720120009605618d1271131c41f60b80ca0c70c90e316d2021e31740cb11c0b62061cc11e20100000f13d0741700961131f60ca0c70c915b2091d011c0960001ab0990c21d009e11711c0960c003219e0f20960000ac09e0b60c41761751740e41700002000dd20000012711901e1d00ac0990fd00020100f13d07420b0c60c722c1f61130fd12711901e1d00ac09920100020d15a0cc11c1e30320d60fd17018815c0fd00005618d12711320d1c41f60b80ca0c72020cb0d016d20100019f07107100007120107100007611410c1980072012010002011891e313c11c16720d15a18d1c41130b81f60ca0c720217c0d020100000f07420b0c621722c0cc15a0000c90c50c81f611318d00f13d,
0x17c1760b323b00011111223c0750741371c40171c61000bc1d70f600007112723f23f00018a05613d07401e0ac0ab0c007111111207507100019e0f31061df0940950ef1d00990710000ae23f0f71c41881c300f13d0740b60c216423101d0750fc0811120f019e0930970bf1d323f0001d40711d40000710f607100023b1a018a1270f60f60001490f61e518c0b60c22011f601d11511d0741a108d0f60000c90e317820100011411320108e0f60f60001031141101f60ca0c70c91ef0fe0ed0e30e420d20b00f11e1df0300f611c20208d0d01491761370b60b41c514900017b0c20b00c11c30bd1a80ed1f10d70131c50b41771741b10d80f21e20ed00012102b13501302a0f60130001781860b60b40ac1c509e13717b0001e518c23c0b60c21031f60c90e317810300019110b1021e518c23323b0b60c21251271191782310560d20e30741f601e0ff03d0ac0ab1bb1cb0be0b817517b0de23b0000fd1e518c23b0b60c21ec1e31911781321250e305e2311210f201719100011410c201,
0x23f0001d423f23f00023f1d123f0001d10f01d10001f71270ae0f61a018d13d07424a0f00f00002390070ab1990f01080930940971280f523c1021f31460db21b0f00002390f707f1880930941680971020cd14621b23900018a05600f13d07424a01e0ab23907f0930941681cb0f51f70cd0ef23c09721b1021461f70001d118a05600f13d07401e0ab1f51191cb0ef1d10000ef0f31000941eb07f0d60c90c501f0ef0001cf0ef0f00eb07516011119e0ef0000941680f51f70c51e507524209703011210d13219e1f305e1cf0b30e312c1cf0000f61f519e0bc1881021600eb0931cb0b30bb0f90971d31f50001df0941ec0951601cb0bb1600000f31000941eb18807f0d60be0c91851f50001270ae0f61a018d00f13d0741d11d10001d119e10810018e1880ab0f71d10001f50ac0ab0bc1881c31001021d11df0940811ec09503d0c90c50c80992170c30dd1851d10000f50eb2350931351cd1d10bb1d100018e0f01080930940970f520623c01d10223b1f51f30c91f50000d30d40d5,
0x5308c00019f08c08c00006d0751140750001151f608c0ca0c70c910c1ef1800300f80fe11c1872420b80ee19a08c0001c101e09e18e12f0b21152061661f60d709f0001a019e09f03d0ac0bc19a1020f906d1041f608c0c910c21a1e503d0001c101e09e18e0b212f1662060d50d70cc1f601d03d10410b19a1f30d617515c03d0000b40bf0c01d609f0001d409f1d400007f0711b204612102b12f1df0f60f50f319e09f0bf0c01d609f00011d07413708d18d1c611110e1120b40bf2351b20f31b200010d07413718d1c611110e1120f61e523506f0f309407f0c90c80dd2101fb0830d50dc1eb1821000bc1d707f00004612102b1df0f50eb0f31e507509324211210d19e21a0c51680070ab1c110d0000301f321a0d50dc20612f13201e05e0ac0bc0e318321a00021b0c60d817c21a0b90b30bb12f1d321a0001d412102b1371df0f50eb0f31e50932420e010d1f31460db21b1d400004607418d1111e52350e00f307f0941d400004611407523510804600001a06d10804600004623f,
0x11509f1f618701a0ca0c70071091012021ef1f115d0f20fe0b80b10bb1ac09f0000750a50a500008c1091011f10a50a50000a512102b1df0f21ef0c60c70ce21e1f61151a018d1050531e72311140a50000951870070a51151f60ca0c72021ef0d00cb15d0f216f0b108e0e315110b1e50a50001a018d19c10513d0b80f115d1e720221c0c60ca11c1ef1f60f20a51101e518c23c0b203d0a500017d16d0cc16d0000ce0d00cb16d15d0000c50c80d61e716d0ce0f10001141e518c23c09f18d19c13d15d0f117b0070b20b81ab0ea1df1530950d203d0c60d321f21e0cc13201515e21c0bc0d61da1750c30950001bf1c10bc17b0001530d203d0ab0bc0be1ce1751320dd21c03d0001c101e0070b813121c0c50d616d03d00021c2210d521c0000ac0c40b701e1751310d10dd0d421c0f10000ca0c70e31ef15d0f10b715315d0001150f81f61ef0c709f00008c01a01711408c00012102b03d09f0ac0ab1151f60ca0c70c91ef0300f80fe11c18702813208c1d017b17f0e30b820b1c4,
0x9e0b223c11811c1660300db0e020f23c0001e623c13d12823c0000bc0c019a1ee00018b23c18c1310db20e23c00011410b18708e0071e318b0002291e518c23c19a13117b0bc2210b20d117618c0000562141e61e60001e62291e518c23c19a0e013117b0bc2210b20d11761e600011410b18708e0070f21e30c90c80e01281e617713c19a0320b90151fd1e11e60001461e313c13124a1e71e118b0cb1e300011d07421405609f09f0001ff1151f411410b08e09f1461e30f213c1311ee1e71e10ce09f0002291e523c19a0e00e106f1310bc0b91690551e60af0da0ca1f42040d41f40001ff2291e523c19a0e00e11310bc0b90550da1fb0f21551b90c70d30832040de1ff00011411310b08e0f209f1e31ff1ee1310ce1e11ff0000c91281e613c08603109f00001a0171140170000a507413718d1c609f1a10911f11f10001f101a0171141f10001001f12021ac1ef1f100019f1a10c01a10000c70d31f621011306f23c2020000f80f20ff0fe1871f60070ca20215d0b80b10bb1ac1ac,
0x12f0070b21e12331741661d60d40d60d011401316e0bf1fc10a19f1e10000f40f21010c601e1c109e1350070b21051661d619f16e0bf1350000ab1ee1d016e03021b11c0c61461db1e019f12a10b2330c600013512f02a13500001709f18b18b00018b1a018d10010513d07419c24a17b0b800717218b00023c1ee01e09e0b21531720c80e020f22c0db1720001780c218c0cd0db16820f20e0ea17213110b23317200016618c11811410b1e318c0001c51d016e0b217815323c0c30f21b90ac01e1661181ce05323111410b1e323c0001061090751a10741c609f00009f1bf1c61c50070b213d07424a07517411510123c19f19a1050b81d01780c316e18b20e2210da0d122c18b00011c1ce1320532331cb18b18b0000cd0db16e16e0000c50c80e016e22c0db1d00000c21db1781180c50c816e21b0db23c00023c19f2290c00b411418700709f1e60c209e11d0741d021413c17617720e0d809f0001791780e21e60000c80e017720f0db09f00010010523c23c00009f0751151ee1c101e,
0x1b00b41f90000a80a41581fb10515800000508606f07a1c41150b90af1b807a0000a300500500016c0a40a400016c0a10a10001d80a30a30001d816c16c0001d80a80a80000921d81d800009d1470a41d81d80001d823f1d800023f04d23f0001d403a13e04d1df03005618d0c90c50c804a05e16804d0000ff0f50eb10e1121681f80070ab0dd1c10831de1dd0af16800019f1f61150ff1131ef1a113712f18e2061c40d62190ff0001c61a101a18e1a206f2061c40d60d30b90831e21de0f40c21a10000e002b1c61141650e217719f01a1761660d606f20619f0000ab1ee1681000ec01a01a0000b40b50b319f0f401a2341140ea10a1f81140000f40f21b90f400002b13712f21b2061c40e20d616f2190071c102b0001d41f11d40001f124a1f100018b12102b1371df24a07509324a00013511c0ee0931281461c109e0070b21681660cd0930000ab1680cd21b14610219f0c01db1460001e10ab1ee0c619e1d016e0f80ff0fe03021b02811c1461321db23319f10b11c00001e1c109e,
0x1791860b516d0000050bd0c31c31e70000a400512c0d416d1760b10b31bf16d0000a10a80a41eb1021a812c0e320d20b01501606f10115112c0000a400512c1830b50c41c512c0001861830bd1830000a80050a40a10e40d70cd1eb1021901a71a816913c13124220d10f0fb1ef0ed1560fc0d11e21e70d80d10000a10a400520e20912c06f0150531c41690bd16900000501605d0fc13d1a31c60b306f0000050a10a40071bf1c107405605420e06f01617d2140e40d71690af0b01821730b52140000a410117617d0b317d0000a10a80a40d40d81eb1fb1011010000050a108606f0581c40e30e40b91fd20d06f00000513c13105d1c40860b90af17e0e40d70540540000a80a416c1d80050a10c90c50c81ed08f0e90e602e1480070ab1bf1c107407a21021814a13c14a0000a82341f919514a0af0b00dc1b91081011ba1ad0b514a0000a80a41541fb0b50b31071b91b90000a10a40a80e20d50dc1eb1821000b51ae0dc0000a10a40a81151131e50e00dd1580d50dc1eb1f910010e156,
0xab07d03c1e023103211120f0e00dd18521101f1e70861b309909e0b701f0000a10a40051210a820f2170d302c1eb03f1040ad0b01b420f0000a40e00dd1751850ad1850000a312111803a12c1210000a312c11e12812c00000516c1d80a10a40a81af0c90c50c81ed08f1480e90e602e0ab07d23103211313c1282182170860dd09e0910990b00c31851280000a40c40b71750910001d80a416c0a10a81ec02502e0e51ed0ca0c720b2090e313c24205d10f10b13214a1bd1a81af0ad1af0000a40051e71781860b50c41c514a00016c0a10a40a81d814a1ec02502e0e51ed0ca0c712c12c0000a416c0a10a816d0ac0ab1480d10911901a81ba15112c20f20e2011311e712c00012c0d412c0000a40a80a109110210b1941eb1e52421920cb0e313c2211860860c31930910000a10a40a80051901a71a80be0b313120e20912c0150d401605d06f1fa13d11210908d1ba1ba0000051e71c317f0b20b31bf0b30002141480d116d16d0000a40a116d20f20e0e313c24205d10b1321a81e7184,
0x5b1c20151850000a10051210a41921c510f10b1e405b1a80151e71c21e60bc1e60000051210b20b11921c510f10b0b505b1a817f0151e701f0000051b10b60b41c51b10000a812101f0c10c21b11921e710f01505b1b100016c0a10a41210051782010e41e517910f0c005b1c605301f00000512116c0a40a10071111c01e40ad0b010f2011e50e10000a416c0a11d80051210a80c90c51ed08f14802e0070ab1c00ad0b01b31b411512700012720a20a0000a81210051d80a116c0a420a0c90c51ed08f1480e602e0072311c01130ad0b01b320a0001d80a80a100512116c0a41ec02e0e51ed0ca0c720a20b2090e111120f14a13103f19010b1920b60c320120a0000051210071111c01110001210050a116c0a40a81d801f1ec02502e0e51ed0ca0c720a20b2090e112720f11103f02c24210f10b1bd1270001a819310210b13223320f00000512116c0a414a12713203f05b10f1111920b60c32011270000a40ab1ea1110000a416c1d81210a10a80050c90c50c81ed08f1480e90e602e,
0x1210a40a11d816c1740c90c50c81ed08f0e90e602e1b71131ae0fa1c511a01511b2342112101001050e00db10122c24915c0291bb1ad1c60b50db0000a10a80a41210051b51eb2320d62491e71640990b70b51c51c50000a80a41210a11041001e21b51ab1a60ac0b51540db0d520c1b50000051210070ab1c01b50b01b50000a80051211a71ae0070ad1c01ae0000a10a41210051e52350e00dd1e42112491080150531c42331c60bc0ba1001b71b70001d816c0051210a40a80a11ec02502e0e51ed0ca0e11fd1e52350e30861a40c20c31c003f1a80b21021741eb2330d413120e1740000051210a10a40a81c51a90bf0bb03f1a40fc1eb2330d715d13111b2211a400016c0a40052011860b70b51c50860001210050a110f10b05b1a801505314a1c40e30e40ba1fd20d1fd0001210050a10a416c0a81d80a320a11e1271ec02502e0e51ed0ca0c70e11b11c001f1e60860c32011851e51c610f05305b11e0001a819310210b01523308600016c0a10a40051211782010e41e517910f0bc,
0x1d816c0a10a400512108e1ed0250e50ca0c70c922521222620b0cd0e309e20f0ab1ea03f02c24210f10b1bd09e0000051861320ab09e01c1e71c317e0ba09e0001210051921cc10f0ba05b1c31321320000c30c41861860000a112116c0a40a81d80d61271ec02e0e51ed0ca0c70e122521222620b20f0e32282280002281920c30c418622800012116c0a410f10b05b19013202c1e72282011860da0b51842280000a11210a400516c0a81d82330e90e602e03c1e02311ec0320c71130c511a1642490dd0d620d0d60000051e71640990b70b50ac1c31bc0ba1081b81640000a81d81210a116c0a400508e1ed0e50ca0c70c90e122522620b1e011a0e323310b1a81e72011860b70b50ac1c316e0ba17e23300016c0a42331020fc1a81e72011860b70b51a52330000a311e1171c51c50000db1c51c50000a116c1d80a40a81c508e1ed0e50ca0c70c90e120b2090e311a14a1a810210b2331c50000a80a416c1d80a10e90e602e1e02311ec0320c71130c511a08f1ae0fa1c51c50000050a8,
0x3f03520e1760b70b11810d40000a10a40a80051211791760d41011eb0161020151a81c20bd1760001d816c0a301900a0450a10a80a40051211271ec02502e0e51ed0ca0c71e000e0bb1480cd2441940290ac0561c60350b520e2220580cb0e41eb17d1791761020180d81a80151770bd1c20cd00000500a1210a40070ab1c00ad0b01791780e40bb00001900a0a40a81210a10451480bb1901a71a803520e2220cb1eb0cd1e420c10f01501605d0fc0291f00580e30cd0000a80190a40450051210cd0da1fb11210905b18f1420150841771d21c20e30ac0c40ba1810cd0000a10a40a801900a0451021061eb0180cb0652220bb00004500a0050191210a10a80a42252122261e00350650cd1110a21901cb05b19310210b0ba1eb0cb17a1060bb1860b60df1ad1fb1121e00001a91a50bb0bb00000a0450a81941e80ac0c40f81a91ad0c10b117a17a0000190a30450450000190a300a00a0000a31c500e01922811707d01900016c0a11d80a40a809e0e90e602e07d1ec08f0c507d0000a8,
0x1a71a81fa0be0f81011f020e20103511a0a21dc0c10160000a40a80051210a10191760161081061541fa0c010103f20e03503f0000190a104500506514201508420e16a1c40e30bc0b91811760c21760001210190a10050a41e405b06514201508420e1c61c40df0bc1771761e40001210190052200b40b10b215d05b1420150841c61c40e30bc1810b400010f15d15d00012100500a1c01bf0b40b40000051210190450a10a40a800a0b10b217f1a90c103f16b03520e2220da15d1fb1eb1121021ae15d00000501912100a0ac0b51521bf1c608402905b01602810f1062201a70f82200000190a10a81210a400500a0e40d70841eb05b0161020fc10f1a80a01831730b52201bf0d70000450191210a10a40a800500a14c0ac15208405b01610f10802a0d71eb1020fc1b02200b51bf14c0000a80a40cd00a00504515414b0b511b1bf1c62200290fc02a02a0000a80a41210a10e30e40d40b71790c20c11521a90df10f1e415200000500a0b70b51811bf0b10b700000a0051210190a11c0,
0x11510e1b403c07c07e0ac00e0f91502101510d90d90001ed00a0e904508f0a80c502e0c80050191131ae0fa1050311a60351710a21710001ed08f0450e900a0050191210c90a10c502e0a80a40c814d1f81131ae14f0fa03107c0350650a22111710c10e21bc1fb1081bc0000bb1210c901900a02e0e90450c508f0a40a816c1d80a10e00dd21116f0650d20310900dd0001ed1d802e02e0001ed1d80e60e60001ed1d80e90e90000c50a11d816c08f08f0000c90a10a40a81ed1ed0000bb16c0c80c80000bb16c0c50c50000bb16c0c90c90001d80a80a40a116c1ec02502e0e51ed0ca0c70bb2050bb0000a41210190050451532252260350650a205b10f0da1780e30e42051771121081a62050000a80a41860c10bf17816e0b61fb1a51081780001aa1a91861860000df0da1841aa1a91860da0000c10bf1841840000a300e15315300014c0d71531530000b41e410f1531530000a40a80160ac15215415311215300000a0a80a116c0a40cd00501904503f1c6142029016028108106154,
0x2e1b31ed1151b30000a402e0ad0ab0a81b402e0000a402e0ad0a81b31b30000050a40b00a40000050a40ad0ad00000712100a0051c00050000a40ab0ab0000a40070070000dd0a40a40001bc0a40a40000a412100a0051ed0e608f0c502e0a11d816c0a80a30450e91711f014e0d903203100e0902340cf0ce10514f1a31150ac1c00b20b81730a40000a80e902e0450b60c21b01960ac0ac0000cd0050191ed02e0e600a0451210a308f0e90c50c90a10a80a403506511a0a20b60c21b3]

def Δ0 : ∀ v, v < 24 → (Tm 0x210b).testBit v = true → v < 5 ∨ (7 ≤ v ∧ (0x210b : Nat).testBit (v - 7) = true) := by decide
def Δ1 : ∀ v, v < 24 → (Rm 0x210b).testBit v = true → 5 ≤ v ∧ ¬ (7 ≤ v ∧ (0x210b : Nat).testBit (v - 7) = true) := by decide
def υ9 : Φ 0x210b δ7 β4 β5 δ8 = true := by decide +kernel
def ψ0 : θ 12 12 4095 255 1126 51 (υ ξ4 δ7 β4 β5 δ8) (ψ δ7 β4 β5 δ8) ν1 = true := by
  decide +kernel

-- params: depth 12 tokBits 12 tokMask 4095 perChunkM1 255 steps 1061 chainFuel 39 nfixed 1179
def ξ5 : Nat := 0x10000111155600000000000000000000000000000000000000000000000000000000002828ac00000000000000000000000000000000000000000000000000000000000008280000ffffffffffffffbffffffffffffffffffff
def δ9 : List Nat := [0x7,0xb,0x13,0xd,0x15,0x19,0x282,0x100082,0x180002,0x284,0x100084,0x101004,0x180004,0x288,0x100088,0x101008,0x180008,0x100090,0x101010,0x180010]
def β6 : List Nat := []
def β7 : List Nat := [0x10182,0x800182,0x8882,0x18082,0x808082,0xc00082,0x1502,0x201102,0x30102,0x220102,0x1c02,0x80c02,0x5402,0x44402,0x804402,0xc0402,0x880402,0x3802,0x7002,0x203002,0x15002,0xe002,0x406002,0x2a002,0x222002,0x602002,0x54002,0x444002,0x38002,0xa8002,0x70002,0xe0002,0x2a0002,0xa80002,0x800184,0x8884,0x18084,0x808084,0xc00084,0x704,0x20304,0x1504,0x800504,0x11104,0x201104,0x30104,0x220104,0xa00104,0xe04,0x40604,0x2a04,0x22204,0x402204,0x60204,0x440204,0x1c04,0x80c04,0x5404,0x44404,0x804404,0xc0404,0x880404,0x3804,0xa804,0x88804,0x7004,0x203004,0x15004,0xe004,0x406004,0x2a004,0x222004,0x1c004,0x80c004,0x54004,0x444004,0xc04004,0x38004,0xa8004,0x888004,0x70004,0x150004,0xe0004,0x2a0004,0x540004,0xa80004,0x700004,0xe00004,0x708,0x20308,0x1508,0x800508,0x11108,0x201108,0x30108,0x220108,0xa00108,0xe08,0x40608,0x2a08,0x22208,0x402208,0x60208,0x440208,0x1c08,0x80c08,0x5408,0x44408,0x804408,0xc0408,0x880408,0x3808,0xa808,0x88808,0x7008,0x203008,0x15008,0xe008,0x406008,0x2a008,0x222008,0x1c008,0x80c008,0x54008,0xc04008,0x38008,0xa8008,0x888008,0x70008,0x150008,0xe0008,0x2a0008,0x540008,0xa80008,0x700008,0xe00008,0x710,0x20310,0x1510,0x800510,0x30110,0x220110,0xe10,0x40610,0x2a10,0x22210,0x402210,0x60210,0x440210,0x1c10,0x5410,0x44410,0x804410,0xc0410,0x880410,0x3810,0xa810,0x88810,0x7010,0x203010,0x15010,0xe010,0x406010,0x2a010,0x222010,0x1c010,0x80c010,0x54010,0x444010,0xc04010,0x38010,0xa8010,0x888010,0x70010,0x150010,0xe0010,0x2a0010,0x540010,0xa80010,0x700010,0xe00010]
def ε0 : List Nat := [0x9e,0x11e,0x21e,0x41e,0x81e,0x101e,0x1001e,0x8001e,0x10001e,0x20001e,0x40001e,0x10010e,0x120e,0x1020e,0x8020e,0x10020e,0x20020e,0x1040e,0x10040e,0x1080e,0x900e,0x40100e,0x80100e,0x1200e,0x4200e,0x10200e,0x10400e,0x10800e,0x40800e,0x41000e,0x81000e,0x12000e,0x90000e,0x80116,0x100116,0x1216,0x10216,0x80216,0x100216,0x200216,0x100416,0x400416,0x10816,0x200816,0x800816,0x9016,0x102016,0x108016,0x208016,0x210016,0x120016,0x820016,0x900016,0x104106,0x108106,0x9206,0x801206,0x104206,0x108206,0x90206,0x210206,0x810206,0x900206,0x12406,0x102406,0x108406,0x208406,0x210406,0x410406,0x120406,0x204806,0x210806,0x810806,0x820806,0x840806,0x49006,0x409006,0x421006,0x821006,0x841006,0x481006,0x812006,0x842006,0x902006,0x124006,0x248006,0x920006,0x91a,0x4011a,0x8011a,0x10011a,0x40011a,0x121a,0x1021a,0x8021a,0x10021a,0x20021a,0x10041a,0x20081a,0x80081a,0x12001a,0x82001a,0x84001a,0x90001a,0x40090a,0x4210a,0x8210a,0x10210a,0x10410a,0x4810a,0x10810a,0x40810a,0x48010a,0x920a,0x8120a,0x80120a,0x8420a,0x10420a,0x10820a,0x20820a,0x9020a,0x21020a,0x81020a,0x90020a,0x1240a,0x10240a,0x10840a,0x20840a,0x40840a,0x21040a,0x41040a,0x12040a,0x2480a,0x20480a,0x21080a,0x41080a,0x81080a,0x84080a,0x4900a,0x40900a,0x42100a,0x82100a,0x84100a,0x9200a,0x81200a,0x84200a,0x90200a,0x12400a,0x24800a,0x92000a,0x82112,0x102112,0x84112,0x104112,0x48112,0x108112,0x408112,0x480112,0x9212,0x81212,0x801212,0x104212,0x204212,0x108212,0x208212,0x90212,0x210212,0x810212,0x900212,0x12412,0x102412,0x410412,0x120412,0x24812,0x204812,0x810812,0x820812,0x240812,0x840812,0x409012,0x421012,0x841012,0x481012,0x92012,0x812012,0x842012,0x902012,0x124012,0x920012,0x49c,0x109c,0x209c,0x409c,0x2009c,0x4009c,0x8009c,0x20009c,0x91c,0x4011c,0x8011c,0x40011c,0x8021c,0x81001c,0x248c,0x2048c,0x20048c,0x2108c,0x4108c,0x8108c,0x4208c,0x8208c,0x2408c,0x8408c,0x20408c,0x24008c,0x4090c,0x40090c,0x4210c,0x8210c,0x10210c,0x10410c,0x4810c,0x10810c,0x40810c,0x48010c,0x920c,0x8120c,0x80120c,0x20820c,0x9020c,0x21020c,0x10240c,0x10840c,0x20840c,0x40840c,0x21040c,0x41040c,0x12040c,0x21080c,0x41080c,0x81080c,0x42080c,0x82080c,0x84080c,0x4900c,0x40900c,0x42100c,0x81200c,0x90200c,0x12400c,0x92000c,0x2494,0x20494,0x200494,0x21094,0x41094,0x81094,0x82094,0x24094,0x84094,0x204094,0x240094,0x40914,0x400914,0x42114,0x82114,0x102114,0x84114,0x104114,0x48114,0x108114,0x408114,0x480114,0x9214,0x81214,0x801214,0x90214,0x210214,0x810214,0x12414,0x102414,0x108414,0x208414,0x408414,0x410414,0x120414,0x24814,0x210814,0x410814,0x810814,0x820814,0x840814,0x409014,0x821014,0x841014,0x902014,0x124014,0x490014,0x920014,0x2498,0x20498,0x200498,0x21098,0x41098,0x81098,0x42098,0x82098,0x24098,0x84098,0x204098,0x240098,0x4918,0x40918,0x42118,0x82118,0x102118,0x84118,0x104118,0x48118,0x108118,0x408118,0x480118,0x9218,0x81218,0x801218,0x84218,0x208218,0x90218,0x102418,0x410418,0x810818,0x840818,0x409018,0x841018,0x812018,0x902018,0x920018]
def ν2 : List Nat := [
0xd20d200003f0700740d10d100002c03f0410d00d000006106f0770cf0cf0000340610650ce0ce0000230340360cd0cd00001c06f0700cc0cc00001c0230240cb0cb00001b02a02c0ca0ca0000150600610c90c900001501b01c0c80c800000f0140150c70c700004607b0840c60c600003b04604e0c50c500001907b07f0c40c400001903b03f0c30c300000e01901b0c20c200000a0460470c10c100000a00e00f0c00c000002f05c0650bf0bf00002602f0370be0be00000c05c0600bd0bd00000500c00e0bc0bc0000690780870bb0bb00001d0780800ba0ba00001d02502d0b90b900000701d0210b80b80000010780790b70b70000010250260b60b600005a0b50b50000530b405300004f0b30b300005a0b20b20000530b10b100004f0b00b00000020af00200005a0ae0ae0000530ad0ad00004f0ac0ac0000020ab0ab00005a0aa0aa00004f0a90a90000020a80a800008a08b0a70a700008908b0a608900008908a0a50a500008808b0a40a400008808a0a30a30000880890a20a2,
0x230340360fc0fc00001c06f0700fb0fb00001c0230240fa0fa00001b02a02c0f90f90000150600610f80f800001501b01c0f70f700002104704b0f60f60000140210230f50f500000f0140150f40f400004607b0840f30f300003b04604e0f20f200001907b07f0f10f100001903b03f0f00f000000e01901b0ef0ef00000a0460470ee0ee00000a00e00f0ed0ed00003a06b0740ec0ec00003003a0420eb0eb00001206b06f0ea0ea0000120300340e90e90000090120140e80e800000603a03b0e70e700000600900a0e60e600005c0790860e50e500002f05c0650e40e400002602f0370e30e300000c05c0600e20e200000c02602a0e10e100000507907b0e00e000000500c00e0df0df00000302f0300de0de0000030050060dd0dd0000690780870dc07800001d0780800db0db00001d02502d0da0da00000701d0210d90d90000010780790d80010000670840860d70d700004d0650670d60d600004204d04e0d50d50000370410420d40d400003604b04d0d30d300002d036037,
0x4704b12712700001402102312612600000f01401512512500004607b08412412400003b04604e12312300001907b07f12212200001903b03f12112100000e01901b12012000000a04604711f11f00000a00e00f11e11e00003a06b07411d11d00003003a04211c11c00001206b06f11b11b00001203003411a11a00000901201411911900000603a03b11811800000600900a11711700005c07908611611600002f05c06511511500002602f03711411400000c05c06011311300000c02602a11211200000507907b11111100000500c00e11011000000302f03010f10f00000300500610e10e00007708608710d10d00006807607710c10c00006708408610b10b00005907407610a10a00004d06506710910900004204d04e10810800004105705910710700003704104210610600004b08008410510500003604b04d10410400002d03603710310300007007f08710210200003f07007410110100002c03f04110010000002407f0800ff0ff00002402c02d0fe0fe0000340610650fd0fd,
0x15215200000f01401515100f00004607b08415004600003b04604e14f03b00001907b07f14e01900001903b03f14d14d00000e01901b14c00e00000a00e00f14b14b00003a06b07414a14a00003003a04214914900001206b06f14814800001203003414714700000901201414614600000603a03b14514500000600900a14414400002f05c06514302f00002602f03714202600000507907b14100500000500c00e14014000000302f03013f13f00000300500613e13e00007708608713d13d00006807607713c13c00006708408613b13b00005907407613a13a00004d06506713913900004204d04e13813800004105705913713700003704104213613600004b08008413513500003604b04d13413400002d03603713313300007007f08713213200002c03f04113113100002407f08013013000002402c02d12f12f00003406106512e12e00002303403612d12d00001c06f07012c12c00001c02302412b12b00001b02a02c12a12a00001506006112912900001501b01c128128000021,
0x1771770000a20a30a50501761760000a20a30a40a50890a71751750000a20a30a40a50890a71741740000a20a30a40a50890a71731730000a20a30a40a50890a71721720000a20a30a40a50890a71711710000a20a30a40a50890a71701700000a20a30a40a50890a716f16f0000a20a30a40a50890a716e16e0000a20a30a40a50890a716d16d0000a20a30a40a50890a716c16c0000a20a30a40a50890a716b16b00007708608716a08600006807607716907600006708408616808400005907407616707400004d06506716606500004204d04e16504e00004105705916416400003704104216316300004b08008416204b00003604b04d16103600002d03603716002d00007007f08715f07f00003f07007415e15e00002c03f04115d02c00002407f08015c15c00002402c02d15b15b00003406106515a15a00002303403615915900001c06f07015801c00001c02302415715700001b02a02c15615600001506006115501500001501b01c15415400002104704b153047000014021023,
0xa20a408906319b19b0000a20a408905619a19a0000a20a40890541991990000a20a40890221981980000a20a408907c1971970000a20a408905f1961960000a20a40890291951950000a20a408906c1941940000a20a40890521931930000a20a408905d1921920000a20a40890511911910000a20a40890451901900000a20a408902718f18f0000a20a408900d18e18e0000a20a408905018d18d0000a20a408904418c18c0000a20a30a508518b18b0000a20a30a505818a18a0000a20a30a50811891890000a20a30a50721881880000a20a30a50711871870000a20a30a50561861860000a20a30a50551851850000a20a30a50541841840000a20a30a503e1831830000a20a30a502b1821820000a20a30a507d1811810000a20a30a506e1801800000a20a30a502217f17f0000a20a30a502917e17e0000a20a30a505217d17d0000a20a30a502817c17c0000a20a30a505d17b17b0000a20a30a505117a17a0000a20a30a50451791790000a20a30a50271781780000a20a30a500d,
0x661c01c00000a20350550581bf1bf0000a205407e0851be1be0000a203e07e0831bd1bd0000a202b07e0811bc1bc0000a204806e0751bb1bb0000a203d07d0831ba1ba0000a203307d0821b91b90000a203306e0731b81b80000a202206e0711b71b70000a202203d0401b61b60000a203c07c0831b51b50000a203207c0821b41b40000a202907c0811b31b30000a202905f0641b21b20000a201a05f0621b11b10000a20310520581b01b00000a202806c0721af1af0000a202805e0641ae1ae0000a202005e0631ad1ad0000a20200520561ac1ac0000a20130520541ab1ab0000a201302802b1aa1aa0000a205107a0851a91a90000a202707a0811a81a80000a202705d0641a71a70000a202704504c1a61a60000a201f0510561a51a50000a20180510551a41a40000a200d07a07d1a31a30000a200d01f0221a21a20000a201e0500561a11a10000a20170500551a01a00000a20a408908519f19f0000a20a408908219e19e0000a20a408905819d19d0000a20a408906419c19c000,
0xa302705d0641e41e40000a302704504c1e31e30000a301f05d0631e21e20000a301f0510561e11e10000a30180510551e01e00000a301804504a1df1df0000a300d07a07d1de1de0000a300d0450481dd1dd0000a300d01f0221dc1dc0000a304406a0751db1db0000a301e06a0711da1da0000a301e0500561d91d90000a301e0390401d81d80000a30170500551d71d70000a30110500541d61d60000a30110440491d51d50000a301103903e1d41d40000a300806a06d1d31d30000a30a40a70851d21d20000a30a40a70831d11d10000a30a40a70821d01d00000a30a40a70581cf1cf0000a30a40a707c1ce1ce0000a30a40a705f1cd1cd0000a30a40a70521cc1cc0000a30a40a705d1cb1cb0000a30a40a70511ca1ca0000a30a40a70451c91c90000a30a40a70271c81c80000a30a40a700d1c71c70000a30a40a706a1c61c60000a30a40a70501c51c50000a30a40a70441c41c40000a30a40a70391c31c30000a30a40a70081c21c20000a20580820851c11c10000a2040063,
0x1f0222092090000a404406a0752082080000a401e06a0712072070000a401e0500562062060000a401e0390402052050000a40170500552042040000a401704404a2032030000a40110500542022020000a40110440492012010000a30580820852000a30000a30400630661ff1ff0000a30350550581fe1fe0000a305407e0851fd1fd0000a303e07e0831fc1fc0000a302b07e0811fb1fb0000a302b04904c1fa1fa0000a303d07d0831f91f90000a303307d0821f81f80000a303306e0731f71f70000a302206e0711f61f60000a302203d0401f51f50000a303c07c0831f41f40000a302907c0811f31f30000a302906d0721f21f20000a302905f0641f11f10000a301a05f0621f01f00000a301a0320351ef1ef0000a30310520581ee1ee0000a302806c0721ed1ed0000a302805e0641ec1ec0000a302006c0711eb1eb0000a302005e0631ea1ea0000a30200520561e91e90000a30130520541e81e80000a301302802b1e71e70000a305107a0851e61e60000a302707a0811e51e5,
0x22e0000a50890a703822d22d0000a50890a702e22c22c0000a50890a701622b22b0000a50890a701022a22a0000a50890a700b2292290000a50890a70042282280000a40580820852272270000a40350550582262260000a405407e0852252250000a403e07e0832242240000a402b07e0812232230000a402b04904c2222220000a404806e0752212210000a403d07d0832202200000a403306e07321f21f0000a402206e07121e21e0000a403c07c08321d21d0000a403c05f06621c21c0000a403207c08221b21b0000a402907c08121a21a0000a401a05f0622192190000a401a0320352182180000a40310520582172170000a402806c0722162160000a40130520542152150000a401302802b2142140000a405107a0852132130000a402707a0812122120000a402705d0642112110000a402704504c2102100000a401f05d06320f20f0000a401f05105620e20e0000a401805d06220d20d0000a401805105520c20c0000a400d07a07d20b20b0000a400d04504820a20a0000a400d,
0x130520542522520000a502705d0642512510000a502704504c2502500000a501f05d06324f24f0000a500d07a07d24e24e0000a500d04504824d24d0000a500d01f02224c24c0000a504406a07524b24b0000a501e06a07124a24a0000a501e0500562492490000a501e0390402482480000a50170500552472470000a50110500542462460000a50110440492452450000a501103903e2442440000a500806a06d2432430000a500803903c2422420000a503805b0662412410000a501605b0622402400000a501604304a23f23f0000a501602e03523e23e0000a501004304923d23d0000a501003803e23c23c0000a500b04304823b23b0000a500b03803d23a23a0000a500b02e0332392390000a500405b05e2382380000a500402e0312372370000a50040100132362360000a50890a70812352350000a50890a70452342340000a50890a706a2332330000a50890a70442322320000a50890a70392312310000a50890a70082302300000a50890a705b22f22f0000a50890a704322e,
0x27727700008901704404a27627600008901105005427527500008901104404927427400008901103903e27327300008900806a06d27227200008900803903c27127100008903805b06627027000008901605b06226f26f00008901604304a26e26e00008901602e03526d26d00008901004304926c26c00008900b04304826b26b00008900b03803d26a26a00008900b02e03326926900008900405b05e26826800008900402e0312672670000890040100132662660000a50580820852650a50000a50350550582642640000a505407e0852632630000a502b07e0812622620000a503306e0732610730000a502206e0712602600000a502203d04025f25f0000a503c07c08325e25e0000a503207c08225d25d0000a503206d07325c25c0000a502907c08125b25b0000a502906d07225a25a0000a502905f0642592590000a50310520582582580000a502806c0722572570000a502805e0642562560000a502006c0712552550000a502005e0632542540000a50200520562532530000a5,
0xa700b04304829b29b0000a700b03803d29a29a0000a700b02e0332990330000a700405b05e29805e0000a700402e0312972970000a700401001329629600008905808208529529500008904c07207529429400008903505505829329300008905407e08529229200008903d07d08329129100008903307d08229029000008902206e07128f28f00008903c07c08328e28e00008903207c08228d28d00008902907c08128c28c00008902906d07228b28b00008902905f06428a28a00008901a03203528928900008903105205828828800008902806c07228728700008902006c07128628600008902005e06328528500008902005205628428400008901305205428328300008901302802b28228200008902707a08128128100008902705d06428028000008902704504c27f27f00008900d07a07d27e27e00008900d04504827d27d00008900d01f02227c27c00008904406a07527b27b00008901e06a07127a27a00008901e05005627927900008901e039040278278000089017050055,
0x8d08200000829a14b13e00013e13f29713f0000900920dd0de2370850000ac0ad0ae23b0a70000ac08c1730a90580000a70580820852bb2bb0000a705407e0852ba07e0000a702b07e0812b902b0000a703d07d0832b807d0000a702206e0712b72b70000a703c07c0832b607c0000a702907c0812b50290000a702806c0722b40720000a70130520542b30130000a702704504c2b22b20000a701f05d0632b101f0000a701804504a2b00180000a700d07a07d2af07a0000a700d0450482ae2ae0000a700d01f0222ad2ad0000a704406a0752ac0750000a701e06a0712ab01e0000a701e0500562aa0560000a701e0390402a90390000a70170500552a80170000a701704404a2a72a70000a70110500542a62a60000a70110440492a52a50000a701103903e2a403e0000a700803903c2a30080000a700801701a2a201a0000a703805b0662a105b0000a701605b0622a00160000a701604304a29f29f0000a701602e03529e29e0000a701004304929d29d0000a701003803e29c29c000,
0xca0c20c81bd1051be0fa29315902d2a521112c0860751bd0001ac0f20dd0e60f31c01bd0f80ea23a13a1371212432601e71261bd0001dc1de13001f00019d1c11591050f32a51ac12b0c21dc12e0002b80d30cb19d1c11590f31992a52021b00ea12c12b0bc2551de1220aa00020e0b90ba2132ae2ae0000aa0dd2ae1c92b80d32841b001909b2a720c1220c21de2ae0000460842682ae0e20e52391c10d30cd1e31be1d501f12e2ae00022e1c91050d31c12b80001932680bc0e20e51b91dd0d32ae00016c2790aa0aa0000aa0ea0fa27707f23313c2ae03d1560841c801f0aa0002321c91050d31c103d00022f01f0f813323901f0002ae2290840f822f2ae0002750811540192ae1c70840bd0aa21102c0aa00020c2770cb0fe0ff1bc08100015401c29a2ad2291c713a1370bc2331e31e51930ec0d31300ef2701c123f10b0aa00005816b0a80a91ca1ca0000b008f0582340001722320aa0de1732340b00991720002832842880fc2b90000dd0e00df24e0540000530b529b2ba00018d,
0x20c01801f0151591cb22c11514000029d20212b0c81dc01f00021325420e04b15c29b22e1c901820c01f0ca0c80c21ac1931ab1b00f614b0ea0fa0d629315902d29d2b221112c11408607328b0e12540000b92542b80840462682280e21112391e51142540000aa25404b0462842540001c90d31c11b00e525425400001915c2840aa00020c0180c21de1111301162542540000991ca0b10b20a712e12e00008c16b16b00016d0ab16b12e12e0000aa0eb0de0e916c2750b60b721312e20e27910408123b2450191542ad1c712b0bc23f1930ef12e00015704b2a720c27717229b1c910410901522f13c12e0cb1be0f31022681ab24a09b0c512b12118312e00001f0bc0c81ac1be0f312e0002ae1bd0b70ba0bb18d0dd12e04b03629519d2880e509b03b0aa1dd1db13a13c29a22f00e01520c2020c80aa0000c60d51ac1c31050ff12123f0aa00029b22e1c90c61b01ac1930d510509b00e2a71221211d812f12b2b202d26d0fa0fe26212e00021304b15c22e1c92a720c0aa12e0d50d601f,
0x12c12b1871e21051152352390e12350001de1e50ca0b60b920415c00e15415619f02b2252830e50c90c70e81b10f723911512d1e202b0000c019300e19a1de1e50ca0b62040c00000b70ba20619a0000d22882281930360651112680e22391140c00d20000c00b70ba2060c00001de1e50bc0b92060c000014514404619a00e22929a0e10e21370d219f0c00d20000b70ba20603615715b22c19d2021150ce2561e211112d02b0d200012111522f25606511119d07d1de1e50d20d40ff1ac21d0c00c00000332370361470651111212251de1e523e0c90b90ff19b1210000be22c2392370361470650e211126f0f72921990ff19a1ca0b80cb1de2190c919a0001141150be03606522f0e519f0b70ba2060be00029519d26d0e50ff2381111ca1e51de0be0ca2040be0000b70ba2041ac0c41ca0001ca16d0b10b20ab0a70900dd0de14016d0002540b70ba20e14004b03622c2952881150e503b23811107d07a0ff00e1ac20c0c414000029324012100e07d07d00029b1c90c60d719314000e,
0x4b03604721b21a1e30cd0d315b1141372251791dd29e1481080bc12f27225f1ab0f421b0002350932822280e30e414514400e23813c1151161b224d22e25017904613707c0950f42361261eb1de1d10c50d51ab1d00c90c70c806521907c00010810422d1a51ca1370b91e51b20000d228228200000108d1a90b723500009322823700e11529f2380e20e524e1a91301321eb2820000ab0900dd0de0d229b22e1dc1dc00023511422c2392371470e10e211129d2821dd1de0c60ba1931dc00e12b29f1dc0002891b12020c72820c828200020428200e0b92831b20e82820000b60bc1ae1b100020620420202d00e0c72820e80f71b12820000bd0c920228900028911111622823800e0e529f1301321eb1c11e31e21dc2350bd2042350000b90d31e31e30001e21dc0d60ca1e32350000b70ba0bb2041eb0c41eb0000c002b0b70ba0bb23514400e29f2041ca01f1050f614714828922c2080fe0fa1150d725b2621e212628900028819314702d0c60c429d2832021dd2081df2030ea0c907f,
0xe10c26d2040fe0ca1b71790001e62192271e30d61e11e417b1300e51e01a30ca1e200008404605e0d200014914706527005e0e514400e0461a32252890c70c821921900026a26904e1dc0000a717324d24d0001dc24d24d00024d29b1e21a90d20010db2791a504b0360332271141e324d0000902290e50e00e10d209322823814511529a0331370652502701080d20000b719a18d08d0362290330e10e21141152511e200019d1dd0e00df0542351a924d1771111160b70ba0bb0f21a523a10413a1372391e22040c40ca1ed24d00000e15429628912d1e21e200018d0900b71a90db0f12791a52771a415415c0cb2251dd00007c18d0900b60b71a90db0782791a50b82832771de03621b19d1e30d30bf1141791dd29e10b1b124f10019d0001de29f1e512f24c0f90f727514714819d27b0bf10b1a71de00000e15415c1932832250bc0cb1771a40f728300027729f1e512f24c0f727514827b10810924f1de0001781e50f91301322601e500013712f25f24f0f91161a71de0bd24f000,
0x2292390b71472280de20200e1772040c82020001f71141122292390de0e417722f17b2890151f700021926b07e1e61351e10b90b81e40131f713821d0152252890cd0cf2271b814910a22d1f700005e05b14521d0001f722c1f70000de0e317801300014914726c2252890cb0cd0cf1e01ee1321f21f712501314400e21d26e0c50fb1bb1f70000ba19a1e11351271342bb14702d07e02912b14b1e01cc0c407e0001241231100541e623a0930ba0eb1e12391340930002191e61971112190000ba19a1e10361351342bb2190001e61351e10b90b81971780e31071dc21922c2271380cd22d22514501505e1970000dd0de2282382371451440e513819722d05b0e81070651bc19e0cd19700024d0b11121131100581730900ad0ae22e0d22502500001790dd0de2282382371440e528d03614706519a2251e62501e112d13023d1e023f0160c80fa00e1982500000b91e31e41b90c925000028d0e823d12d1e10ba1e319e28d0001792500e31071dc1e20b70ba0bb19a0c60d70361cc1e417b,
0x2c05b2160000de0e30e41a71e70001b91cc04601926e01720c1e71b90001e70dd0de2371e70001901e71a30e50e00ff2381a213b0d30a31e70000bc0c81ee1e80d312b1e91e70002281cc0dd0e01a30bc1cc00011a1341381392a60560d215726b01720c26e01522f10c0e40e51b91fd1e81e71320c212a1a32600dd0fa2361b90000cb0c81e91b90c30bf1ff1b90001fd1e71320c20c31a31ba0dd1072571e700020409812e12e00016d09a2042040002500b20581730900ad0ae0932042040002020541141151341380d21e121d26b0b90ba0b801525126c20620410717817126e15620400022d2041492040001070f01782380e80e51b317800022d2411450e52671a30dd2040000540d220405400020426b25120400023922c2371121470dd0e026c2061a30ba19a1a215c0fa26e2040002891e40b60b90ca20620415c2060000de0e30e425122f17b1120151772892510001161131e60542390b70bb19a0de0e304b15c17724e20426e0c40ca1021af0540001f71151161131e62bb054,
0x21623d2a60e80ea0e924b11d1820e72421dc1171540d220c13d0cb1fd21600009422818200011b12924b22f10c21600021609121518221500018211b11918118200018127413512b0a30170bf07f23310a0ea27326c02c08421118100005604b15c2762740fa0fb24a27400019605604b15c15915226b27601720c22c1cf2300151280eb0bf0e623a09413118113b22f1ec10c0bc0c324a1ba0ff1810001f30b81e90bc18117f0ff18100013512b0a30170bf07f15423322926b10c1290841741960002a618218200018205620e1351fd0a30cd18200004b15c15915226b27601720c22c1cf1b90150e90eb0bf0e60f123c23011d12313112718210324a10c1960b81e91c00c318200018918213b0cc22f18810c18200011a1341382a605615204b15c2761b90e724823c0fa2150000942360e80962301b90001b912412311f21611a1341392a61fd05615204b15c01a26b20c1200150c822f1810e52160000a30bf1e723922c12001701915c07f20e0b80cd1f41fd1291f00c30d121521615a,
0x29b24520c29f25b26f0150862a507511b25b0000f71f81c413e29d23600f1181171221c21fc0b80c10d01ac1d81050f612f25b25b0001fc0d70c41ae1fc00011b11911a07523722c08611826813e14b1631c228a0b80c10f61ac13e0000b60b71fc11b0750862681f81f800023611812223c10119c1fc1f90c81fc0000c30d11af19c00011911a23722c11812213e16319c0bd0bf1f81f800016c0b60b721129b24520c27729f0ef0f709418223614b11b11912b2300f624a1021be0cb0c80cc1f621100007f1540752a511b24500004b08404620e2791821051040e70ef1c12770bf0cd2111be02c0f827021100023b22e04b0840462161820e60e70ef27723f07f24b13a13c24205e11724b00024b01e0ea12b24524b0000dd0e22682160001731c50ad0ae0b60b721310c10c0002150a722e04b08404620e2160911cc11812001723f07f10c0e00f01a322d0bd02c21110c00026810c0e52861a80fe10c0002161cc0dd0de11812026726801723f04e10c07f05b2861290fa23d216000,
0x8426f11a01529d20e00011d11811c22823904614b0de10329f1b924a12b14b00023a10810023929322b11a18904629d15920e19a0b90cb1c10d31fa21013316303920e0001932280c40c20c31221f918900017c10910b23911a11c23a0ec15620c18915600001907f15628715600026013c1d40b60b719c1c10bf1890b80cb1b31be0e818900020e1ff04b18929f1890001800b90ca0d020e1d81d404b1330cc29d29f1b715913226d2620fa1d400019c1d40cb0cc20e1d81af04b0c429f18918000026021119c1d40c80cc1802600000b60b719c26004b04620e2840b80f61b326000029d29f1892600f61b30b820e1f51590c726d1be0fa26000012f13018918900008424520c29f25a0de0eb10416c09427723a1ca0b611d13725717c1020bc0c31ba17c00023911a11c23a0ec29d01522f26f13c1fc1f80e80fa26012f25725a11725a0001c42111fc19c0fa1d41ca2600c81f91301fc0000ca0d01801d40cc2110000840462680840002110dd0de0e10e225b25b00025b08404626825b,
0x29b29d01524a0000ab0822350b60b71a90db0782791a50b821721700024804b15c23229b29f10b24a2a529d14801523313a13c13221d17405b1170bf1451f42262170c321700011b12b24a24a0002481cd11b11923324a14812b2250cb0cd1ef2480002a52270330d30cd0bf2251fa14614801513723313c21d1cd1171cd00011a11c2a52270d30cd0bf2251fa1571332772481001a61a710b24800010c0ab0ac19110c00010c0b10b20a719100e10c00024b2130b70ba0bb19a18d0dd0de1da26722c11a11c29523d23b22e0f703b29329a00e00e0000362a529b1c411b0c61da19312b00e29f1da00011a11c2a52672951051ca00e14d29a2950001590362a52a500024b25b22920c24b0000aa0dd0e70f316c23a0b60b711d11811c1372390e91042751be15420c0cb0c80cc1b61ed0c320c0001560aa0aa00017f01915c0aa1542452281042b904e11823929c11a0aa00020c20e11811c14b2282390ea0460de10323629f2771ca12b1021be0cb0c817f17f00023a20e10810010b239,
0xbf0652270a700022d14a14902c1dc0e31a80e010228714a00022c1dc11a1542a61dc0001730b10b221723917300023909f23900003e1820e60e709f09f00024411811c09f29709f00014914727129609f11909f00023124214a1191172442960ea1462722440000dd0de22826711811714914722d03e2660ec11b11a0e825c03e00009123923900025f1a90b70ba0bb19a1a51930df23b1040f223923a11c2390001931da0c62671db0fc10411b23d1930000e00e522811825f1a52840b90ba0b81c21021a41890cb22b15c15722525f0001050ff1a423f18925f00014514409d11811700809d00025f1c22a51ce13c1d522704b29d0751481c20000d30cd1d51d500011b11911a1c20a10471c200025f11b11911a0a104b03622722c0bf1e725f00022e29b07514814a0a122826611822d10807325c0f40a100014409d0a10a10002a51ce13c25f29d07514825f00004b04722721a0d30cd0bf15b1fa1e71a713722c26d0e113310025f25f00022f23811724a04b0471ce21a12215b01a1ce,
0x1c15727a03600012829d01c15713c1a91dd0780db27a13c0000900911dd0000ab13c09014715a16c07520b1320bd12e20f13c00029f12812012a29d1c50ab13c09014715915a16c2460b60e918a0bf20f0cd0d31fa1c50001a91c50db10522e1c50000ab09022c2460e913c0001a91a512e1302530f10f32761c50000a31fd0cd12e00023416b0a80a905805800012e0580580001c510e10f0850ab0ac0582351910b10b213f0820b60b71a90db0782791a50b81ef14514421a2770f11dd03625513a11b13c29a29c21d01505800013012b12f1fb0cd0cb22614703629d03600029f29e0361dd00001915b21a21a00029714703629629b11b1191dd25512b29f15c2250cd0cb1ef1ef0000981c51c500010c09d1c51c50001730ac0ad0ae09f0911c51c50000a70b21c50b60b71cc1241231d222711a1341392a605615704b01726b12001523a22f1070e51a81c50000a30bf1e722c14922d1071a81a70e52270000a722e0b11c50b60b71cc11812001723f14a1070f01a80e51a7268084,
0xf015e01c2731ed0000b90ba1a90f30f107827b27618515e07601901c0cb05b22411d0d10c31ed1ed00017d2582562531a51350b90ba0b81f312713c0000db1041a90b70c618c2560002ba0b129129100013c0b70ba0bb1761a110e10f0901121130ab0db0da25612829f01914d29117d2580c610418c29100008e0c41850f00ef29129100029d0fd08e0c40c620820301c2560002582522560fd0fd0001c511a10f11c29d24623209d16c0b61fe29f12012a13c23107416407521013218b1fd1050f317d0bc0c50c109618e1a50f70cb1a413c0000f217d0bc20a0c50c113c0961a91a41051a52490cb1301fd13c0000ab0e80ea0961f42431320960000f710018e0ab0e809617e13c00001914d20b2310bc0f217d1202470fb0fa0361fe0001c501914d13c1fe1c50001fe0ab09009d16c24720b0bc19222d26a1180ef17d1fe0000eb0e72580941920001a91dd0780db1a50b90b803629d11b1191291fe11223209d16c07510b20b0761920bd1fe0001f21f10cf2240d11fe0bf0d32011fe,
0x27b2761a41a507401901c0b90b80cb2241f20d113c0000b70ba0bb08e1a50c40c61a42032080fa0f014d01c2730c300023712812012a15e23700015e10f0900ab13c0c30b70ba0bb08e1a50c40c61a42032080fa0f014d01c27315e0001a90f30f10db07827b2761a41a507401901c0cb2241e80c30c300009d16c2460b715e2310ab1a90db2491a513513412e15e0000910e70e60ea23111d23307407626a2700f823100023124207412727b23324910513218b23100017d0bc20a0c50c115e0910e909625813815e0000ab1a913c0db13424915e0001ed09d16c2470b60b71ea15e24913513418b0a31020bf2370ab1a50d312e19011b12910b23317407623700009109423717d0e90bc24620b11b1290192330160762370000fa0ff2461a918b11a1290ab12423823717d1090bc26c20b01901629e15a15e0000f00ef0f11a918b0ab0e613513b12426a26b2491641040fe2101c11b30bf0d30c11ea1ea00010e10f0901121130ab13c1ed1a50db1a90b70bb08e2560c40c62642082030fa,
0x2581700001a618c0b61a600010010626410600009d16c2470b60b71ea01624913513418b0330a31020bf17012329a07416427b21010b0d30d51c01a51921920001920ab19200017d2580bc17020a0f70d32461a520911b0eb1592332730741700000ff0fa0fe18b24613513b12411a09617d0331b30bc0d920b15a0190160160001b512412311f10e29a09d16c16414d0b60b721018b0f52491050ff2760f500013412b12f0a31fd1f30d50c71f90f500010313112f29a07416414514d1b510f0900ab0f52530c31a90f307827b1b50000db0da1a927f0c31042580f500016c2490b60b70962101b511a2460fa2761051a918b0ea1322331b50000331f22460fa0f50fc27625818a1050f20d51b51b500011b1192b72331590d92421010ec2761a91051f20000f60d90f526c0d900015e11b11911a12b13c09009109d16c2490b60b70961f21f31e813b0e60e82381f12580cf1031be25710d1030000b81e90bc0c120a09600017e1f310313b18a1f10bf1e80000ab13c0c31a90f30f10db078,
0x27f17d23802d18513b2092910f500012412310e29a09d0741640ec0f210817526418a0a50012290f72231ac1ab0cd0f500018522320a0c622300027f2940ec0ec0001081050a51750000f512412311f10e29a09d07416414d17523522922b0e10e218f27f2800b915a1a50d91040ff25d25d0000ab0dd0de22922b18a0a51020f70ff23c11b1750bb2231ac1ab0cd17500018520a1f90c52230000c20bc1d71850000f50dd0de2580f500023508522909d0e10e20df23817d25813b2911a51040fc27f26c16415a2700f50000b90ba1a70a30bf0d31d720a0c22910002910b22372370002370f52370000f51850f500019210e10f0900330ab0f02560c31a90db0780f30f11a52781852760b90cb01903622318500017d2582561a52530b90ba1350a30d30cd27821022214725600016402d27827800027b19007414727822202d0eb0001061701a60160f017d0c62561a52530d31350a30f00000c30f01a91852760db07801914d0361a50d30cb1ee2240c50f00002582640f00160000f2108,
0x1a90dd0de2582910000a518b2630de0ba0fc1a52630000e00e50012202380ba13b12e0f50000f50ec2910ec00012713513b1240162910e00e50012382910000b725d08d0850160001270a518b0de0b70ba2350921a51d90fc12b2631270000e00012290e10d409d1270b70ba0bb25d12b22012329a07414d2080c61ac1050ff26e1270000a312701612700010e0850d400012712b12f12e1fd22012329a1641710d41f41f90c71270002582520de0fc1a522000001629a1231e92532581050ff0de19026e1a40c50190c222001600016414d2231861050ff26e0160000b90d321022300011a10f13413813909d25d29a2910741640e00e500124123822912411f0e11fd0ec1081051860b90b80cd2101f41b00c50ec0000f511a10f13413813909d29a07416425d2910e00e50012412382401241011000ff2231fd2941860cd1081b00f500018b1a91240ab0dd2292380e22910000b70ba1d925d00017d1e90dd0e00ba1a91e90000330f50f500025d1060f51700160de0e423508522909d0df,
0x1a50de26926d0f71710001e71712690e11710000ec29f1201e90bc0c21d61d90c90b91d51e71bf1c10ff0e02531d500014d1570390ec0000ec0d40d40000d411a10f13413813909d25d1af18b1a91240dd0de17d1c11ff20a0bc1d61d90cd0d40000d30d60d51ff1ff0000e00e500123824112411f1201fd2400ff1021001860b90b80cb1f41f00c90cf20a1af0c51af0002910e40e00e50010d409d0d00f512311f1d10d40001d11241d10000a31d10de2640ff1020ce1c01ac0b912e0cd11b1aa25c0e81d100018520a0d50c11f41c00000e110626a2411641292231fd1ac0ce1851c020a0c50ce0001d10e110626a26b1641052231a51d10001d11a50b91a70bf1d71d31d10000f52381290f500012311f1d11a50b812e1f411b0d11d31d30001050ff19027f22b0d51640191d11d10000b70ba1d70c417d1ac1231050ff26422b0de14d1901c30d70d01e70d00000160a518b2630de0e40b70bb11b12923509222f1c60760e40001351240161a90dd0de2580160001281200f5263135016,
0x5b0fb00029d0fb0c723522e17022d07416414d22007529f0e01322630fb0002582200e30b918f2200000dd0de2580c700011712029f01915701c07525220b1d70b60bd1e718a2640c71840fa0fb0f728f0fb0000c80c70cd1f020f13d15a18b22c0010c70001d61d70c81d70000b70ba0bb20725200011a10f11c29d09d08d08d0002520b70ba08d1c41d622e0c618e17d1ac12010429f1b014d0d51c308d0000dd0df0f21a518e23c0fa0c81a418e0001fa20a20b01929f12026d1301321e90750c50c10740760391c315221c0bf2521a91c10de2520000e000125322e10525200018b1fd0e000125222e1050cf1a52090de15926926d0f726d0000d30cb0cf0de18e1a40f70cf0001bf1020f72691b815a0cf20d0cf0001d513317129f18501914d01c0751fa18b1a913d0ab0dd0de05b22e17d1c115a1172900e10e22590f60f41ac1be0cd1fa0000e000122e22d1051081ac1b00b90d30cd1fa1fa00012013018b1fd0e00010c80c917d25222e0bc1051c40c51c316414d20d15a1710b9,
0xb90d30cb15a1a72010bf1750000de26715a2660ea28716402d22d29c28617511a2420000901dd16c09f1820b60b70e60e70ef0f324718b23113512424624909611911a1e824213123100022e26b2b72b700022a0901dd16c1820b70ef24727623124626c11b12812b01c1572b72b70000e10e20df22826812412311f10e07622a22a00022a29a16429421e03326711a1341390de25d2411fd1011a40c80cc2211f921f0d522a00015a14926c27f0ea21e0002412401010ac00012022a22a00022a13413925d24018b0f71020ff0ac26628601a15722a0000e422a0de26422c0f715a26622a0000ae16427f29414910229e2671a424012921e15722a0fc1a50ba12e22a0000080ac1a424012929c21e1520ae0002521fd12e0c80cc21e21e0000f71020ff2662861520ac0000ac0ad0ae26b0ad00023708d08d0000b10b229b0b10000d42ba08d08d00008d09d0fb08d0000fb11d1180750c707407623522e17026a2700e20fb00010e0850c723509d00009d0fb0fb0000fb11b129075074076,
0x1f41b00c51860001861ac1341c00a31860000b70ba0bb1d71b71d70000e418b13425d1c60001461c622810e11812029f0f207509211b09f0de29d26715715a2522680e518b1c113d05b16422320920f1d70bd09200007407601c05b29d1290f200007511b29d1572521a90e510528f1a50ac10213d1a41fd0cb0920000dd0e00f20921a926a0b70ba0bb0741a52071c610411b2692a51c60000901dd16c1820b70e70f326a18b07407511b13229d24629f2470fa0ea15728f1460002422ba1460901dd16c1820b70e70ef0f324718b1281322460750f80740762700f80000e10e20df22826810e11807607511b29d15a2670de10810422d23c1a51640f40b90b819518f1461460002310e10e20df22826812412311f10e24224200014907624224200014926313413925d24118b1fd1081052671a515a0cb2661a40f71490002631051a50ba12e26300011a14914900014926615a0332671291082411490000f70f41a417525e22d2411051641291a50330b914918f1490001751081a526718a,
0xf310b2491a513513412e0a303311b12b0bf2331a707410629a25612323300010e10f2971702560f31a90b70ba0bb08e1a10c60c42081a02030740fa01c2731a100021810e10f11211329717005e15a07629611b07227802d1052521a927800016c0b71a90db0780f310b2491a50b81ea21813029f03629d11b1290750760f205e11821800028507527a11b29d2a51fd1571520cd0cb21821800007628517411a11c29d2a51fd0f21520cd0cb2182850000a312e0bf1291741740001351340a312e0bf11b1292331740761ea0002b71ea2b70000f82291ea1ea0000920851ea1ea0001861dd16c09f1820b60b70e70f31ea26a18b24707416412412a1320721ea00010e10f0850850001860e01860000ac2280e01a90e425d1340e00001241231201c60e00e51052680762632410ac24010828f10026728702d0ac00013912926326300015715201a01a00009f0dd0de22826712412311f1201c60e510526818615a1860002660e80ea18611b11a25c18600029c1641d71fd1860b90b80cd210,
0x26c1020b60000fe12412229f1c91e024703d0e70cb0d31be0f310b1022680e90760c227a20b15c1020001ab1b00e90e90001be1c10e91be0000e61850c81ac0e70ef26a1642140f30361be0ea0e700020b20915c0e60001051040fa03d1be0c820b20915c03d0002280e60f309e1261e12490961041b41b303d0bf2230fe13b1e416424712a13129a0fe00013513012629f24729d2460ef01c1570ea0fa28f12600009e23009e00022e26b13513b12422805e0ef07624727627b1320ea01e26c15726c00008d2b708d0002b70ab2352322b700023323223200018c07223216c0b71a90db0782491a527b13513407407612e12905e05b12323200010e10f11211329705e07615a27b29607811b1a907225202d07200029b27810e10f29718c18c0001f31a90b718c0c616e08e18c0000db0781a527b0b90ba0b807407629a05e1160a312e0cd0d31191a60eb1f31061311f300016c0b60b71a90db0782491a513513412e0a303312b0cd0d31a60eb10627800027829b1a116c0b60b71a90db078,
0x2401ab0f714d00007601c22f29d1291290000ff2ba22e1c911e1200a00181e001914d0d507601c29d1291cb22f0d70d60e51c11cb0000751061e620b13d1850c81b00d50d62241cb15a0d50000ba25d0c62521ac15b2a51050f612d28e28c10610600012412311f1e60a00b70ba0bb25d00813407414d18a0a52080d60e50c620f1ad26e0ff0ff00011011129b1e61230b70ba0bb29a1e107414d1342080a50c61ac1050ff26e29b0000b60dd0de2282672662660001c311029b2291232160e129a07615a1642662870ea2660000992860b70ba0bb25d01a2680c620f1b022e26b0d51232160e11c307616419421e1c30001c42081340760a52680e52680000c60d71ac1050a513412d29d2a515a20f20f0001241222ba1c91e011e0c61ac1d60c82092a501a12d2662640fa01a0001d61ab12d0fa2641d60001e612412229f1c91e02861e10e61850c81ac0e91ab0fa26412d29d2a515a20f0d62860000cb0d32b81be0e90e50c226820b07615a15c2662860ea28600009009916c0b60b71e6,
0x781a027d0fd0f30f11901a40d30c21ee0c200011b11925717e0f30ed27d27d0000da0f317d2530c20bc1a00f927c15b29e12b13012e1a000019027d0d30f91ee1a40c20da0000da1a50b90ba2122120000da0db2810da00029702f02605e1162231a50da0db27f2800a51090a50000ba2230a32230000ab08509009a0dd0de07a22826711002f22921622900000509c11011107a07a00008d17a0ab26626600026601926600026b09009916c09b0b71e61241222ba22e0181e011e0190a020b2301850c80ee0e81ab0190000dd0de29b0c717d26b26b0001c90991451441141152380e20e526b2292691471e31341381e125329c0b80f612516f26b00029d12812d1e01e10c41e31c11e300009b1141152380e20e52692011c92b20c60c516402d1c10d32092050bc1c90001341381e10b90ba1c81e41c11640cd0d30bf05b20115a20100029b09914d29b0001cb26922c0e214d14d00014d1241341e625d14d0002ba11e1200a00181e001914d0081362b215b1290752521e620b13d1850c8,
0xb50b32342340000b50970b50000b50b30b30000580530b50ad17a0b500016b0020b008f0ab08c0a80a917a17a00016b0a80a90b110e16b00026609822917a10e10f08509d13f0a500521202603311211310410e0000c20db1a927e0b71a417d2580c61041901040000ef08e1a40c41a40001a50b90ba0b81a920b]

def Δ2 : ∀ v, v < 24 → (Tm 0x3025).testBit v = true → v < 5 ∨ (7 ≤ v ∧ (0x3025 : Nat).testBit (v - 7) = true) := by decide
def Δ3 : ∀ v, v < 24 → (Rm 0x3025).testBit v = true → 5 ≤ v ∧ ¬ (7 ≤ v ∧ (0x3025 : Nat).testBit (v - 7) = true) := by decide
def ψ1 : Φ 0x3025 δ9 β6 β7 ε0 = true := by decide +kernel
def ψ2 : θ 12 12 4095 255 1061 39 (υ ξ5 δ9 β6 β7 ε0) (ψ δ9 β6 β7 ε0) ν2 = true := by
  decide +kernel

-- params: depth 12 tokBits 12 tokMask 4095 perChunkM1 255 steps 551 chainFuel 43 nfixed 1179
def ξ6 : Nat := 0x10155600000000000000000000000000000000000000000000000000000000002828ac00000000000000000000000000000000000000000000000000000000000000280000fffffffffffffffffbfffffffffffffffff
def ε1 : List Nat := [0x7,0xb,0x13,0xd,0x15,0x19,0x8082,0x100082,0x80402,0x8084,0x100084,0x80404,0x88004,0x180004,0x8088,0x100088,0x80408,0x88008,0x180008,0x80410,0x88010,0x180010]
def β8 : List Nat := []
def β9 : List Nat := [0x382,0x10182,0x800182,0xa82,0x400282,0xc00082,0x702,0x1502,0x201102,0x220102,0x40602,0x22202,0x1c02,0x5402,0x44402,0x804402,0x7002,0x203002,0x15002,0x406002,0x602002,0x54002,0x444002,0xe0002,0x2a0002,0x384,0x800184,0xa84,0x400284,0x704,0x20304,0x1504,0x800504,0x11104,0x201104,0x30104,0x220104,0xa00104,0xe04,0x40604,0x2a04,0x22204,0x402204,0x60204,0x440204,0x5404,0x44404,0x804404,0x101804,0xa804,0x7004,0x203004,0x15004,0x111004,0x301004,0xe004,0x2a004,0x602004,0x1c004,0x80c004,0xc04004,0x150004,0xe0004,0x2a0004,0x540004,0xa80004,0x800188,0x8888,0xc00088,0x708,0x20308,0x1508,0x800508,0x11108,0x201108,0x30108,0x220108,0xa00108,0xe08,0x40608,0x2a08,0x22208,0x402208,0x60208,0x440208,0x5408,0x44408,0x804408,0x3808,0x101808,0xa808,0x7008,0x203008,0x301008,0xe008,0x406008,0x2a008,0x222008,0x1c008,0x80c008,0x444008,0xc04008,0x150008,0xe0008,0x2a0008,0x540008,0xa80008,0x700008,0xe00008,0x800190,0xc00090,0x710,0x20310,0x1510,0x800510,0x11110,0x201110,0x30110,0x220110,0xa00110,0xe10,0x40610,0x2a10,0x22210,0x402210,0x60210,0x440210,0x1c10,0x5410,0x44410,0x804410,0x101810,0xa810,0x7010,0x203010,0x15010,0x111010,0x406010,0x2a010,0x602010,0x1c010,0x80c010,0x444010,0xc04010,0x38010,0xe0010,0x2a0010,0x540010,0xa80010,0x700010,0xe00010]
def ε2 : List Nat := [0x9e,0x81e,0x801e,0x4001e,0x8001e,0x10001e,0x40001e,0x4200e,0x4800e,0x10800e,0x40800e,0x80116,0x80216,0x108016,0x90016,0x900016,0x108106,0x9206,0x81206,0x801206,0x108206,0x90206,0x900206,0x108406,0x24806,0x204806,0x210806,0x420806,0x820806,0x49006,0x409006,0x821006,0x841006,0x481006,0x812006,0x842006,0x902006,0x124006,0x248006,0x490006,0x920006,0x811a,0x8011a,0x121a,0x8021a,0x20021a,0x80021a,0x1041a,0x10801a,0x9001a,0x10810a,0x920a,0x8120a,0x80120a,0x8420a,0x10820a,0x20820a,0x9020a,0x81020a,0x90020a,0x1240a,0x10840a,0x20840a,0x40840a,0x21040a,0x20480a,0x4900a,0x40900a,0x42100a,0x82100a,0x84100a,0x48100a,0x84200a,0x24800a,0x49000a,0x40912,0x82112,0x102112,0x84112,0x48112,0x108112,0x480112,0x81212,0x801212,0x84212,0x104212,0x204212,0x108212,0x208212,0x90212,0x210212,0x810212,0x900212,0x102412,0x108412,0x208412,0x210412,0x810812,0x840812,0x49c,0x409c,0x4009c,0x8009c,0x20009c,0x91c,0x8011c,0x40011c,0x40041c,0x2081c,0x48001c,0x248c,0x2048c,0x20048c,0x2108c,0x8108c,0x4208c,0x8208c,0x8408c,0x4090c,0x40090c,0x10210c,0x4810c,0x40810c,0x48010c,0x920c,0x80120c,0x90020c,0x1240c,0x10840c,0x40840c,0x42040c,0x2480c,0x42080c,0x40900c,0x82100c,0x2494,0x20494,0x200494,0x21094,0x81094,0x82094,0x24094,0x84094,0x204094,0x4914,0x40914,0x400914,0x42114,0x82114,0x84114,0x104114,0x48114,0x408114,0x480114,0x801214,0x90214,0x900214,0x108414,0x408414,0x120414,0x420814,0x902014,0x2498,0x20498,0x200498,0x21098,0x81098,0x42098,0x82098,0x84098,0x204098,0x240098,0x40918,0x104118,0x480118,0x801218,0x104218,0x204218,0x90218,0x210218,0x408418,0x210418]
def ν3 : List Nat := [
0x10780790ce0ce0000010020030cd0cd00004c0650670cc0cc00004204c04d0cb0cb00003f0700740ca0ca00002c03f0410c90c900006106f0770c80c800001c06f0700c70c700001b02a02c0c60c60000150600610c50c500001501b01c0c40c400001907b07f0c30c300001903b03f0c20c200000e01901b0c10c100000a00e00f0c00c00000120300340bf0bf00000603a03b0be0be00002f05c0650bd0bd00000c05c0600bc0bc00000500c00e0bb0bb0000030050060ba0ba0000690780870b90b900000206906b0b80b80000020070090b70b70000010780790b60b60000010250260b50b50000010020030b40b400005a0b30b300004a0b20b20000460b104600005a0b00b000004a0af0af0000460ae0ae00004e0ad04e00001d0ac0ac00005a0ab0ab00004a0aa0aa0000460a90a900004e0a80a800001d0a70a70000460a60a600004e0a50a500001d0a40a400008a08b0a30a300008908b0a208900008908a0a10a100008808b0a00a000008808a09f09f00008808909e09e,
0x50060f90f90000690780870f80f800000701d0210f70070000010780790f60f60000670840860f50f50000590740760f40f400004c0650670f30f300004204c04d0f20f20000410570590f10f100007007f0870f00f000002407f0800ef0ef00002402c02d0ee0ee00006106f0770ed0ed0000230340360ec0ec00001c0230240eb0eb0000530600680ea0ea00002a0530570e90e900001b02a02c0e80e80000150600610e70e700001501b01c0e60e60000140210230e50e500000f0520530e40e400001907b07f0e30e300001903b03f0e20e200000e01901b0e10e100003a06b0740e00e000003003a0420df0df00001206b06f0de0de0000120300340dd0dd0000090120140dc0dc00000603a03b0db0db00000600900a0da0da00005c0790860d90d900002f05c0650d80d800002602f0370d70d700000c05c0600d60d600000c02602a0d50d500000507907b0d40d400000500c00e0d30d300000302f0300d20d20000030050060d10d100000206906b0d00d00000020070090cf0cf,
0x12412400000300500612312300006907808712212200000107807912100100007708608712012000006807607711f11f00006708408611e11e00005907407611d11d00004c06506711c11c00004204c04d11b11b00004105705911a11a00007007f08711911900003f07007411811800002407f08011711700002402c02d11611600003406106511511500002303403611411400001c06f07011311300001c02302411211200005306006811111100001506006111011000001501b01c10f10f00001402102310e10e00000f05205310d10d00000f01401510c10c00001907b07f10b10b00001903b03f10a10a00000e01901b10910900003a06b07410810800003003a04210710700001206b06f10610600001203003410510500000901201410410400000603a03b10310300000600900a10210200005c07908610110100002f05c06510010000002602f0370ff0ff00000c05c0600fe0fe00000c02602a0fd0fd00000507907b0fc0fc00000500c00e0fb0fb00000302f0300fa0fa000003,
0xa00a10890a314d14d00009e09f0a00a10890a314c14c00009e09f0a00a10890a314b14b00007708608714a08600006807607714907600006708408614808400005907407614707400004c06506714606500004204c04d14504d00002d03603714403700007007f08714307f00003f07007414214200002407f08014114100002402c02d14014000006106f07713f06f00002303403613e03400001c06f07013d01c00002a05305713c05300001b02a02c13b13b00001506006113a01500001501b01c13913900001402102313813800000f05205313700f00001907b07f13601900001903b03f13513500000e01901b13400e00000a00e00f13313300003a06b07413213200003003a04213113100001206b06f13013000001203003412f12f00000901201412e12e00000603a03b12d12d00000600900a12c12c00005c07908612b12b00002f05c06512a02f00002602f03712902600000c05c06012812800000c02602a12712700000507907b12600500000500c00e12512500000302f030,
0x9e03505505817017000009e05407e08516f16f00009e03e07e08316e16e00009e02b07e08116d16d00009e04706e07516c16c00009e03d07d08316b16b00009e03307d08216a16a00009e02206e07116916900009e02203d04016816800009e03207c08216716700009e03206d07316616600009e02905f06416516500009e01a05f06216416400009e01a03203516316300009e02005105616216200009e05007a08516116100009e02704504b16016000009e01f05005615f15f00009e00d07a07d15e15e00009e00d04504715d15d00009e00d01f02215c15c00009e01e04f05615b15b00009e0a008908515a15a00009e0a008904b15915900009e0a008905615815800009e0a008904515715700009e0a008904415615600009e09f0a107115515500009e09f0a105615415400009e09f0a104015315300009e09f0a103e15215200009e09f0a00a10890a315115100009e09f0a00a10890a315015000009e09f0a00a10890a314f14f00009e09f0a00a10890a314e14e00009e09f,
0x7207519519500009f04006306619419400009f03e07e08319319300009f04706e07519219200009f03d07d08319103d00009f03307d08219019000009f03306e07318f18f00009f02206e07118e18e00009f02203d04018d18d00009f01a05f06218c18c00009f02805e06418b18b00009f02006c07118a18a00009f02005e06318918900009f02005105618818800009f01302802b18718700009f05007a08518618600009f02707a08118518500009f02704504b18418400009f01f05d06318318300009f01f05005618218200009f01804504918118100009f00d07a07d18018000009f00d04504717f17f00009f00d01f02217e17e00009f01e04f05617d17d00009f0a00a304b17c17c00009f0a00a305617b17b00009f0a00a302817a17a00009f0a00a307a17917900009f0a00a305d17817800009f0a00a304517717700009f0a00a300d17617600009f0a00a304417517500009f0a00a301e17417400009e05808208517317300009e04b07207517217200009e040063066171171,
0x1ba0000a10040100131b91b90000a10890a30751b81b80000a10890a30321b71b70000a10890a306c1b61b60000a10890a306a1b51b50000a10890a30441b41b40000a10890a30081b31b30000a10890a305b1b21b20000a10890a30431b11b10000a10890a30381b01b00000a10890a30161af1af0000a10890a30041ae1ae0000a003c07c0831ad07c0000a002907c0811ac1ac0000a002805e0641ab1ab0000a002005e0631aa1aa0000a00200510561a91a90000a00130510541a81a80000a005007a0851a71a70000a002707a0811a61a60000a002705d0641a51a50000a002704504b1a41a40000a001f05d0631a31a30000a001f0500561a21a20000a001805d0621a11a10000a00180500551a01a00000a001804504919f19f0000a000d07a07d19e19e0000a000d04504719d19d0000a004406a07519c19c0000a001e04f05619b19b0000a001e03904019a19a0000a00170440491991990000a001104f0541981980000a00110440481971970000a000803903c19619600009f04b,
0x1103903e1de1de00008900806a06d1dd1dd00008900803903c1dc1dc00008900801701a1db01a00008901605b0621da1da0000890160430491d91d900008901602e0351d80350000890100430481d71d700008900b0430471d61d600008900b02e0331d51d500008900405b05e1d41d400008900402e0311d31d30000890040100131d21d20000a103307d0821d11d10000a102206e0711d01d00000a103206d0731cf1cf0000a101a0320351ce1ce0000a103106c0731cd1cd0000a102006c0711cc1cc0000a10200510561cb1cb0000a101302802b1ca1ca0000a105007a0851c91c90000a100d07a07d1c81c80000a100d01f0221c701f0000a104406a0751c61c60000a101e06a0711c51c50000a101e0390401c41c40000a101104f0541c31c30000a100806a06d1c21c20000a100803903c1c11c10000a10160430491c01c00000a10100430481bf1bf0000a101003803e1be1be0000a100b0430471bd1bd0000a100b02e0331bc1bc0000a100405b05e1bb1bb0000a100402e0311ba,
0x700700008c0a50a500008c0a40a400008c08e09614b08c0000a302805e06420005e0000a302006c0711ff1ff0000a302705d0641fe05d0000a302704504b1fd1fd0000a301805d0621fc0180000a30180500551fb0550000a300d07a07d1fa07d0000a304406a0751f90750000a301704f0551f80170000a300803903c1f703c0000a303805b0661f605b0000a301605b0621f50160000a30160430491f41f40000a30100430481f31f30000a301003803e1f203e0000a300b0430471f11f10000a300b02e0331f00330000a300405b05e1ef1ef0000a300402e0311ee1ee0000a30040100131ed01300008905407e0851ec07e00008903206d0731eb1eb0000890310510581ea05800008902006c0711e91e90000890200510561e805600008905007a0851e71e700008902704504b1e61e600008900d07a07d1e51e500008904406a0751e41e400008901e06a0711e301e00008901e0390401e21e200008901704f0551e11e10000890170440491e01e00000890110440481df011000089,
0x1914107f0841e90d40e31c00a701e12b0971ef0fc1c000008f1c00970ae1e40a31c00001e90a70ef1ae1c00ae1e90000a90aa1e908400001612b0840861f40ae0af0b00d91e40a90aa0ab1cb1cb0000ce0d40d91bb0d900015112207f0860560f611e1510001b50a70ef1af1da1d910b0d90a308f11e1c611e0001b60ce0d40d91d41cc0461b51b500014b0fc1010a30161ef1cc0050e31e01b600008e0f60a70ce14b0f60000a50a40a90aa0ab0561cc1b50ac04e1540560000161f411e1b500010b1171cc1cc0000460b20b305605600008c0a40a51510b80f51b80a90aa0ab15f1b50ce0cf0070f60fc1010961cc1b60a30af1170191f415100008e1b51bb10111e0751b50000ae0fc0751b50001b80ce0d408e0961b50ae1b10460841d41b80001bb1ae11e0461b11b50000d90f51b80f50001b81b514b0010970a708e1b80000a50a40f60fc10108f0960a70a80a31b80af0b01541b80000460841ef0a30001c61c50af14b0000960971b50750cd0460841d40750001b51c21c5001097,
0xa409608e07607419619a00f1381f11f30fd0fe10f05d01814016100008e09609712309109b1c900009608e0a40a50a70aa1b10ae0af0b01881500a60e70e700009608e0e709708f09109909b1ae0d40d31c91d61280e700008c0a409608e1c30760741610b70ba0be19615619a00f1381d61d70d30e70ec1b21ba11c0e70000a40a508c08e0961821cb0910b50b60bb05313009c1d70131ae0e510416109d1b31610000a40a508c09608e04e1821cb0b50b60bb05309109c1ae1610901e40de1c31d710512f1ee1c30000a50d40d116116100008e08f0910910000a40a515617d0911cb00008c0b80ba19c04e00019d1a405305300008e0fa0910d10d21ba09100009608e1ae1ef0d11011c90911c900008e09609600008e04e0a708e0000a50a40af0b01541540000a51861850990b00fd1f11801270bc1a50840000a50a40b20b31580ac0000930900930000a40a518215709109c1570001e401e0b201e0000a50a40ac04e08e1540a804e0000f90fb1801e90001510f81191200961cb,
0x3d1b70000a40f20f30dd1681710e80bd1520c71111951ca1131ca0000a411a1161531110000a516f1c01111ca15211a15200010510f1901110000a40a509608e1b10a91621ae0a61c90f00f000008e0a50960a408c09a09109c1750b40b50b60bb15f1a405319d15815000e0371f41a00c20350f20f30d20dd1bb1e11b911111f1121c51920f00c716e0f000008e0a40961ba0351051071f31b90150de0e61690c719305611903500009608e0c909809a09a00008e08f0c90c90000a50a408c08e0ed12c12d19615f0d21ba1000ff0d91bb1840d60b51d50c30c90c116b0e01690c716f1970dc13012f1eb0c900009608e18119900e1f11d510f12f1f31d500008c0b70ba0be19619600008c0a40a508e1770b70b80ba0be04e16115815005d08606f1980bf07d0d91bb1e707e0f30dc0ed1660ed0001010fe10011f07d18f00e0c119907d00005d00e1990c30c11b20fe11f19205d00009608e0a40a51b20d90f30d61731690bf0ed16f1b200008e0961f10fd0fe05d1b20370f30d61d505d,
0x180000a410f11711918718a0c818a0000a418017e17611700e0181760001010fe1800760000a50860761a71a700008e09609709b1140fd0fe17a1ef12712b19e09b00008e0961801761011281ef11400009608e1ce0970991ce0000a408e0960a501e1b41321301dc1e20111f312c0dd18d18017e1f110111211410e00f1ef1ce0860e315a1ce00008e0960fd10f17a1f414018d0000a40a51620a60bb14f1cd1cd00009608e1cd17718417f0fd0970981cd0000a408e0960a518d1cd1a405319d1581501a712713b0371f41a01e10580c21ca1cd00009608e1cd0f20dd1dd1f31051ee1241311de1cd00008e09613012e12f1dd1ee0970fa1dd00009608e1cd1f313012e12f1eb1cd0001051061cd1cd00009608e18d12309c12c12d0fa1dd1dc1300f21f31cd10618d00018d19d12518d00008c0a40a508d0cd0b415f0cd00008c08e0960a50a415b0b40b50b60bb15f1a405319d0d00cf1581501a700e13301a0371f41a00c21ca1b70fa1071b310d03d18d11718d0001b71cd10d119118,
0xa408c0f00cd15b0b40b50b615f0d00cf1d10f00001cd0a90db14f0a60cc0bc1d11d100008e0960fa1231d10971251f10fd0fe18b1d100008e0960a50a401e1b41a71001a31a51401f41e01a10e30e10c416f0dd1d118918b1161d10001010fe1d11d100008e0960a40fa02f01e1b41a71001aa1ab1ee0370fa00009608e0971001ee02602f1a502f0000ff10018b10000008e09615a0971240991ee0fa0fa0000a509608e0a401e1b41321301dc1e21de1f318d0dd1f100f1501a80c401815a1400371f41ee11211518315a0000a51ab17a08611a15a14e0e30cb17015a0000fa1061041cf01800009608e0180050cc1dd1f31051061041ee1cf1240dd0110cc0000cc01e0ca07f19e1a613b0cc00008e0960970fa1ee02602f1a517a1ef0cc0fd1011900cc0000191230ca00512519e0050000a40a501e1e01a70e30e11681690cb0ca16a1a10dd0c816f0ca00012312c12d1dc12300001900e13519e12312c1dc01900009608e1ce09b01e1b41a70761781ef1760fd18518a01801900e19e,
0x13b07f00f1ac17c00009608e12712812517c1d40ff0d61bc17c00009619900e1391971d20bf0dc0de1661660000a508c09608e0a415f0d21e90b60b90c31750f917718418109910a11619c1321301b01f30e011315513200008e09612b1750fc0f90fb1e91851771f10c10c00ff0991991bc00e1390d50d61971d20c50dc1651e900008e09609717517500008e0960bb12b10b12d09817f0fb12b0000f91021031cf12c12d03c12d00009608e1d312f1d21f30dc0de1061051cf1cf00008e0961771a419d10313b1f419f10b1090c203d10b00008c0a40a515b0b40b615f12b12e12e00008e0960a40a514f1b40a91620a60bb12e1770530931021580d00cf1c21b31381061f312e00009608e0980931020d00cf1c21b310612e1f312e00009608e0a40a50fc08f0f90fb1e90d00cf1861851f10bc0bb11a1620a90db14f01e11f1231321301dc14e01100f0cb0dd1a81730c40e317014f00008e0961791a707f1781f41e011f1160e11d011f00009608e0970fc0f909908417912b12b0000a5,
0x13313300009608e0a50a408c16915608f0b40b50bb18209009c1a419d13b13319f0c209513300008e0dd1ba1051b90dc0951b309500008e0a40dd0df1b91681040e41b30dd00008c0a40a509608e1940b70b80ba0be17d1cb1691ba0d20d70d81bb0fe01f0e409414c12c1331e603303716900008e0960a411b11c1531bb0f10f40d61721d616900e0c61991690000a509608c08e0a41571820d20911cb1ba09c0b50b60bb11b11c1a419d0d91bb13b0d619f16a0c20bd1941940000e71540f01540000f015b0f000008e0960a50a408c0cd0b515b08d1b10a91620a61750fc0f90fb0921f10d21fd07c17f0c60c018119900e1391971d21f30c50dc0de1131121d00d60e616415b00008c0b70b80be07c07c00009608e0991271281251fd1d40ff0d61bc1fd00008e0960a519c1660c30c103d19210a11d1f415007f14200f07c07c0000a50a408e09612e0cd1b10a91620a617c0cd0000a509608e08c1320b70b80ba0be1750fc0f90fb0921f10d217c19c1660c30c103d19210a11d1f4150,
0xe11591d91400e90000961d603700e19f1d90c20ef16b03700009608e0371d91391d70130de1061041c203700008e0960ee0eb1591d70370151ee1ef11c03700008e09600e09c19f19f0000a40a50960d40d10d31d612815d17d1cb0b718200e0be1d91990e20c30c116b0e200008c0b40bb15d15d0000a40a508c08e0960911820b70ba04e1011ef06f1d71970e50eb0ec0bf1671630c30b70001010fe1c810100008e0960971c91280911ef1010fe1c81280000a414d13313300013301f13300009608e0190971c908f0910d10d301f1d60fd0fe12712805e01f00008c0a40a508e09601916815608f0b41820900db1c410811b14b1ee0de0341d70190000960a40d10d31d618c15c1680be1680000a40a509608e0bb0c10c017d1cb19901f1390fe1970130c510f10c18c18c0000a408c15c1680b80f416c1680000a409608e0190d10d31571d60ba0be00e1d91990e20c116801900008c0a508e0960a415608f0b40b60bb18209009c0db0da0191d919f0e10c216801900009608e1ae1c9,
0x17408f0910d40d10d315d10119b0a31280991e517400008c0b30b20a40a508e0961a90a60971740b41a20980130d10d315d17400004608e0960900da01310409d1b301300009608e0461bf0130de1dd0130001a90a60a60000b30a50a40460b21a91a90001820b30b30001820b20b200018204604600009608e0a40a51540a80ab1b10ae0af0b01880a61821820001331821820000a40a51d717b18218200008e0960a50a408c0b809717d0b40b50bb18205309c1ae0e20900db0da0741e41ff0de1061081be18200008e0960741301dc01309d1040740000a509608e08c0a408f0910e21821ae0b80ba0be1c919c19a0740b800008e09608c0e91ae1c90ef08f0911940b80ba04e1d900e01c1d61d70ea0ec1bb1ba11c1d700009608e0a41d91990eb0c11d71b913013819607405511310f18e1d900008c0a509608e0a417d0b40b50b60bb18209c1a405319d14001719f1d90ef0ee0eb16d1b90c710610f18e0ef00008c0a40a508e0960e208f09717d0b40b50b60bb1820900db0da0370e9,
0x930aa1820ac0930000930ab0930000930aa0aa0000d309309300009608e1820a70460a61a90ae1ae0a50a40b20b308c09209719b0b40b51a20980931031d41bd15d0d21d304d06512f05b03e1100930000a61820460960a70d50d61601d40d20651d31d40001ae0ae08e0960460a718208f0f90fb0921bd0d20d61d31d40650920001ae0ae0a708e0b608f0fb0d31bd0d300008c1a90b30b20a40a508e0961ae09719b0b40b60bb1a20981021030db0d40d10d315e0b600008e0a70900db0da1c10db0001ae0ae0ae0000a709604608e1ae0a90b01ae0000a70b00a30af0b00001820a70a80ac0a700004608c1a90b30b20a40a508e0961ae0a309719b0b40b60bb1a20980130d40d10d315e0a30001a90a60b20b30a40a518208e09608f0910d40d10d315d10119b0a31280991e50a30000b20b30a50a409604608e14d17b0a70b01ae1740b000009608e1820a50a40b30b20a61a9]

def Δ4 : ∀ v, v < 24 → (Tm 0x3109).testBit v = true → v < 5 ∨ (7 ≤ v ∧ (0x3109 : Nat).testBit (v - 7) = true) := by decide
def Δ5 : ∀ v, v < 24 → (Rm 0x3109).testBit v = true → 5 ≤ v ∧ ¬ (7 ≤ v ∧ (0x3109 : Nat).testBit (v - 7) = true) := by decide
def ψ3 : Φ 0x3109 ε1 β8 β9 ε2 = true := by decide +kernel
def ψ4 : θ 12 12 4095 255 551 43 (υ ξ6 ε1 β8 β9 ε2) (ψ ε1 β8 β9 ε2) ν3 = true := by
  decide +kernel

-- params: depth 12 tokBits 12 tokMask 4095 perChunkM1 255 steps 535 chainFuel 32 nfixed 1179
def ξ7 : Nat := 0x1116000000000000000000000000000000000000000000000000000000000000000c00000000000000000000000000000000000000000000000000000000000008980000ffffdffffffffffffffffffffffffffffff
def ε3 : List Nat := [0x7,0xb,0x13,0xd,0x15,0x19,0x182,0x882,0x184,0x884,0x504,0x200104,0x188,0x888,0x508,0x200108,0xc08,0x190,0x510,0x200110,0xc10]
def γ0 : List Nat := []
def γ1 : List Nat := [0x400282,0x18082,0x808082,0x110082,0x500082,0xc00082,0x40602,0x22202,0x60202,0x5402,0x44402,0x804402,0xc0402,0x880402,0x203002,0x15002,0xe002,0x406002,0x2a002,0x222002,0x602002,0x54002,0x444002,0xa8002,0x70002,0xe0002,0x2a0002,0x1c0002,0x380002,0xa80002,0x400284,0x18084,0x808084,0x110084,0x500084,0xc00084,0x20304,0x11104,0x30104,0x2a04,0x402204,0x44404,0x804404,0xc0404,0x880404,0x3804,0xa804,0x180804,0x7004,0x301004,0xe004,0x406004,0x2a004,0x222004,0x602004,0x1c004,0x80c004,0x54004,0x444004,0xc04004,0xa8004,0x70004,0x150004,0xe0004,0x2a0004,0x1c0004,0x540004,0x380004,0xa80004,0x20308,0x11108,0x30108,0x40608,0x2a08,0x22208,0x402208,0x60208,0x440208,0x5408,0x44408,0x804408,0xc0408,0x880408,0x3808,0xa808,0x88808,0x180808,0x203008,0x301008,0xe008,0x406008,0x2a008,0x222008,0x602008,0x1c008,0x80c008,0x54008,0x444008,0xc04008,0x38008,0xa8008,0x150008,0x2a0008,0x1c0008,0x540008,0x380008,0x700008,0xe00008,0x2a10,0x60210,0x440210,0x5410,0x44410,0x804410,0xc0410,0x101810,0xa810,0x88810,0x203010,0x15010,0x301010,0xe010,0x406010,0x2a010,0x222010,0x602010,0x1c010,0x80c010,0x54010,0x444010,0x38010,0x70010,0x150010,0x2a0010,0x380010,0xa80010,0x700010,0xe00010]
def ε4 : List Nat := [0x9e,0x11e,0x21e,0x41e,0x80001e,0x90e,0x1020e,0x20020e,0x40040e,0x1080e,0x2080e,0x20080e,0x916,0x2116,0x8116,0x80116,0x100116,0x400116,0x8416,0x10416,0x100416,0x400416,0x20816,0x200816,0x401016,0x4906,0x40906,0x400906,0x108106,0x84206,0x104206,0x204206,0x108206,0x208206,0x90206,0x210206,0x900206,0x12406,0x108406,0x208406,0x408406,0x210406,0x410406,0x420406,0x24806,0x204806,0x210806,0x410806,0x810806,0x420806,0x820806,0x840806,0x409006,0x421006,0x92006,0x812006,0x91a,0x211a,0x411a,0x811a,0x8011a,0x10011a,0x40011a,0x40041a,0x40101a,0x490a,0x4090a,0x40090a,0x4210a,0x8210a,0x10210a,0x10810a,0x40810a,0x48010a,0x20420a,0x20820a,0x21020a,0x20840a,0x41040a,0x42040a,0x2480a,0x20480a,0x21080a,0x82080a,0x24080a,0x40900a,0x81200a,0x90200a,0x24800a,0x92000a,0x4912,0x40912,0x400912,0x42112,0x82112,0x102112,0x84112,0x104112,0x108112,0x408112,0x480112,0x801212,0x90212,0x900212,0x12412,0x410412,0x420412,0x820812,0x840812,0x421012,0x841012,0x812012,0x902012,0x920012,0x49c,0x109c,0x209c,0x409c,0x4009c,0x8009c,0x841c,0x1041c,0x40041c,0x248c,0x2048c,0x20048c,0x4108c,0x8108c,0x4208c,0x8208c,0x20408c,0x24008c,0x920c,0x10420c,0x20420c,0x20820c,0x21020c,0x20840c,0x40840c,0x41040c,0x12040c,0x42040c,0x2480c,0x42080c,0x40900c,0x2494,0x20494,0x200494,0x41094,0x81094,0x204094,0x240094,0x82114,0x102114,0x84114,0x104114,0x48114,0x108114,0x408114,0x480114,0x9214,0x104214,0x208214,0x90214,0x210214,0x810214,0x12414,0x108414,0x408414,0x410414,0x204814,0x210814,0x2498,0x20498,0x200498,0x21098,0x41098,0x81098,0x42098,0x82098,0x24098,0x84098,0x82118,0x102118,0x104118,0x108118,0x408118,0x480118,0x84218,0x409018,0x421018]
def ν4 : List Nat := [
0x5a05b0c70c700004d0660680c60c600004204d04e0c50c50000370410420c40c400003604b04d0c30c300003f0710750c20c200002c03f0410c10c10000620700780c00c00000340620660bf0bf0000230340360be0be00001c0700710bd0bd00001c0230240bc0bc00001b02a02c0bb0bb0000150610620ba0ba00004607b0840b90b900003b04604e0b80b800001907b07f0b70b700001903b03f0b60b600000e01901b0b50b500003003a0420b40b40000120300340b30b300000603a03b0b20b200006a0790870b10b100004f06a0770b00b000002504f0580af0af00001d0790800ae0ae00001d02502d0ad0ad00000206a06c0ac0ac00000a0ab0ab00005d0aa05d0000050a90050000010a80a800000a0a70a700005d0a60a60000050a50a50000070a40070000010a30a300005d0a20a20000050a10a10000070a00a000000109f09f00000709e09e00000109d09d00008a08b09c09c00008908b09b08900008908a09a09a00008808b09909900008808a098098000088089097097,
0xf200c00000302f0300f10f10000680840860f00f000005b0680690ef0ef00005a0750770ee0ee00004e05a05b0ed0ed00004d0660680ec0ec00004204d04e0eb0eb00004105805a0ea0ea0000370410420e90e900003604b04d0e80e800007107f0870e70e700003f0710750e60e600002c03f0410e50e500002407f0800e40e400002402c02d0e30e30000620700780e20e20000340620660e10e10000230340360e00e000001c0700710df0df00001c0230240de0de0000540610690dd0dd00001501b01c0dc0dc00004705305b0db0db0000140210230da0da00000f0140150d90d900004607b0840d80d800003b04604e0d70d700001907b07f0d60d600001903b03f0d50d500001206c0700d40d40000090120140d30d300002602f0370d20d200000c02602a0d10d100000302f0300d00d000006a0790870cf07900004f06a0770ce04f00002504f0580cd02500001d0790800cc0cc00001d02502d0cb0cb00000206a06c0ca0ca0000680840860c90c900005b0680690c80c800004e,
0x1903b03f11c11c00000e01901b11b00e00003a06c07511a11a00003003a04211911900000901201411811800007808608711711700006907707811611600005b06806911511500005a07507711411400004e05a05b11311300004d06606811211200004105805a11111100003604b04d11011000002d03603710f10f00007107f08710e10e00003f07107510d10d00002c03f04110c10c00002407f08010b10b00002402c02d10a10a00006207007810910900003406206610810800002303403610710700001c07007110610600001c02302410510500005406106910410400001506106210310300004705305b10210200002104704b10110100001402102310010000000f0140150ff0ff00004607b0840fe0fe00003b04604e0fd0fd00001907b07f0fc0fc00001903b03f0fb0fb00000e01901b0fa0fa00003a06c0750f90f900003003a0420f80f800001206c0700f70f70000120300340f60f60000090120140f50f500000603a03b0f400600002602f0370f302600000c02602a,
0x9908901114314300009709908900814214200009709809a06014114100009709809a03214014000009709809a02913f13f00009709809a06d13e13e00009709809a05e13d13d00009709809a02713c13c00009709809a00813b13b00009709809909a08909c13a13a00009709809909a08909c13913900009709809909a08909c13813800009709809909a08909c13713700009709809909a08909c13613600007808608713508600006907707813407700006808408613308400005b06806913213200004d06606813106600004105805a13013000003704104212f12f00002d03603712e03600003f07107512d12d00002c03f04112c02c00002407f08012b12b00002402c02d12a12a00006207007812907000003406206612812800002303403612712700001c07007112601c00001c02302412512500005406106912405400001b02a02c12312300001506106212201500002104704b12104700001402102312012000000f05305411f00f00003b04604e11e04e00001907b07f11d019,
0x16816800009703206e07416716700009702907c08116616600009702906e07316516500009702906006516416400009701a06006316316300009701a03203516216200009703106d07416116100009702806d07316016000009702805f06515f15f00009702006d07215e15e00009702005f06415d15d00009702005205715c15c00009701302802b15b15b00009705107a08515a15a00009702705e06515915900009702704504c15815800009701f05e06415715700009701f05105715615600009701805e06315515500009701805105615415400009701804504a15315300009701e05005715215200009700806b06e15115100009700803903c15015000009700801701a14f14f00009709908906f14e14e00009709908906014d14d00009709908903214c14c00009709908906d14b14b00009709908905214a14a00009709908902814914900009709908902014814800009709908906b14714700009709908905014614600009709908904414514500009709908901e144144000097,
0x9802b07e08118c18c00009802206f07218b18b00009803c06006718a18a00009803207c08218918900009802906006518818800009801a06006318718700009801a03203518618600009803106d07418518500009802806d07318418400009802005f06418318300009802705e06518218200009801f05e06418118100009801805e06318018000009804406b07617f17f00009801e06b07217e17e00009801e05005717d17d00009801105005517c17c00009801104404917b17b00009801103903e17a17a00009800806b06e17917900009800803903c17817800009800801701a17717700009809909c06f17617600009809909c06d17517500009809909c06b17417400009809909c05017317300009809909c04417217200009809909c01e17117100009809909c01717017000009809909c01116f16f00009809909c00816e16e00009702b07e08116d16d00009702b04904c16c16c00009703306f07416b16b00009702206f07216a16a00009703c07c08316916900009703207c082,
0x131b11b100009a08909c06d1b01b000009a08909c0281af1af00009a08909c0201ae1ae00009a08909c0431ad1ad00009a08909c0381ac1ac00009a08909c0161ab1ab00009a08909c0101aa1aa00009a08909c00b1a91a900009a08909c0041a81a80000990590820851a71a700009905507e0851a607e00009902b07e0811a51a500009903d07d0831a407d00009903306f0741a31a300009903c07c0831a207c00009903207c0821a11a100009903106d0741a01a000009902806d07319f19f00009901302802b19e19e00009905107a08519d19d00009902704504c19c19c00009900d07a07d19b19b00009904406b07619a19a00009901e06b07219919900009901e05005719819800009901705005619719700009901704404a19619600009901105005519519500009901104404919419400009901103903e19319300009900806b06e19219200009900803903c19119100009900801701a19019000009805908208518f09800009804006406718e18e00009805507e08518d18d000,
0x8904406b0761d51d500008901e06b0721d41d400008901e0500571d31d300008901e0390401d20390000890170500561d11d100008901704404a1d01d00000890110500551cf1cf0000890110440491ce1ce00008903805c0671cd1cd00008901605c0631cc1cc00008900b0430481cb1cb00008900b03803d1ca1ca00008900405c05f1c91c900008900402e0311c81c80000890040100131c71c700009a02206f0721c61c600009a03206e0741c51c500009a01a0320351c41c400009a03106d0741c31c300009a0310520591c205900009a02806d0731c11c100009a02006d0721c01c000009a02005f0641bf1bf00009a02705e0651be1be00009a01f05e0641bd1bd00009a01805e0631bc1bc00009a0180510561bb1bb00009a00d01f0221ba1ba00009a03805c0671b91b900009a01605c0631b81b800009a0100430491b71b700009a01003803e1b61b600009a00b0430481b51b500009a00b03803d1b41b400009a00405c05f1b31b300009a00402e0311b21b200009a004010,
0x13609d09e0ae0b11741921990a50ab04717519a0b90b900008c13613600000505d09305f09300014719209f0a10ab1a81470000a30a50a605f05f00009c03306f0741f407400009c02206f0721f31f300009c01804504a1f201800009c04406b0761f107600009c01e06b0721f001e00009c01e0500571ef05700009c0170500561ee01700009c0110500551ed1ed00009c0110440491ec1ec00009c01604304a1eb1eb00009c01602e0351ea1ea00009c0100430491e91e900009c01003803e1e803e00009c00b0430481e71e700009c00b03803d1e603d00009c00b02e0331e51e500009c00405c05f1e405f00009c00402e0311e31e300009c0040100131e20130000890290600651e11e100008901a0600631e001a00008902806d0731df1df00008902006d0721de1de0000890200520571dd05200008901302802b1dc1dc00008902707a0811db07a00008902705e0651da05e00008902704504c1d904c00008901f05e0641d801f0000890180510561d71d700008900d01f0221d61d6,
0x1501cf0c507719a1430001881431940e20df0c50c61410ff1000f518318e1bc0b510d18b1430000b30bf07e08f0b70b615a1880af18800013908f08f0001500e61bb0f514118818a0e210c1ce1c40ec1880001811821051001bb18a1111bb0000f110718107e0000af0ad1f40d50000d51981440770cb1f41f400012001314715204f0250ed0221511ce0860770ac13a07e08e0bd0c014f1971570d512a0e11af0261c310e0f71800d50000cb09c1660af07216914714700014708607707e14604f0ed1511ce0bd0de14f1470000c10c414f16807207200002214605404a0ac19a1470ca0e614f0c10bb1761ce1d00e00e212b12a16807a07d0c61191411e30f50261be1470000e80d71680c60b31931431300e21af14102600c10005917618e11417600008e15a04a00004f0ed1d50220000de0e81ce0720001d409c1990b10ac0b016608e15a14404f1d50e80ed1681500c41f40000ad0ae16609c00009f0cc0791d41d40000a60910a10a21b306f00009f0a10a21cc0e40e71c0033000093,
0x1800770131d50d80f01b01bf0f710713d1381e30c01191941930b80d800002509c0cc18001314314f0d61861970770221df15012a0b81960220001951970be0c012a1641dc1af0dd0e102600c1401000f51ba1970001d41ae0771051001071951860be1860001200701d41800001690b10ac0b008e08f04a1520251801f41661500c40b81681450e81440ef1200e80000cc14412001314314f0d60ef0b81500ed1a71ce0c607e1570e11c30f71061801800001451940ef0c01570ef0000ed0221ce0860770dc1a71950360c01af07e15700c0e11401000f51ba1a70000c20bd15019502207714300015a1520cc15200007904f04a04a0001510790ca04f0ff0131431691690000e60771461cf0af0e20df14f1871840b70b61690e91690001851840261840000f71061bc1870001661680e90e900019919a1871500e614f1390b70d51661680e90e60001391750d70f71061ce1bc0e21390000b80c71751a015210603614719f0c90c11831871001870001200701990ff00001314314f0e60df,
0xe11c0dc0e51ca1a10000151280701a117c1041151160741e70f804e03d1a10000bc0be1901a10191a10001981320771920b10b01021e907617212811711618d0bd19011c0191911a10c517200010210117d10200019807c0b11920701ed1151e906604e1911aa1980000860191921900b00c20bd19817316f17a1041160151270f80741980000b30b01920701ed11511617f1e90c704e07c07c00017319d1151160ac1740701e91950660b31a10b30000940960960001920701001aa03e1ed11411317f0c50b814c1a10e015d0c91aa00010910017e1000000a506f06f0001370a30a50a60910921360a009e1420ab05f0e20a600014f0661320471e30f10261461981440b00cb1510ff0ca04f1be1cf0e20e20000ad0ae1661510ac0b008e14613c02514600007904f1661d30cb1660000e80ad0ae14f14f0000d815107904f1660cb1500860771d314f07014f0001cf0df14f1d10bc12a1a514f00019a0c30e91500b80c71a019f1460361300391500000ac0b008e08f04a02215a1460cc,
0x4e0f917a0b61600d21b216111217b0c30f90000f80f91b21ea0d210a0f90000b00c217c19117a10411511611104e1c618c1eb10b04e0000190ac0b00c21561021910db04e1ad10200001915e0b50190000c00ba01905900000e11c12512a1a91cd03e05e1040f80d20ea05905e0001a114d09c1a100009c18509c00001c16f0c00ba0bf0191cc11c1cd19103e0f80f91b21850d00eb0b80b60b21531850000df0de0dc16a0190000190c00ba19201c01a0df0de0dc16a01c0000191b20d00d20e01e101f12a12701a1ea0df10a11617c0b00af1650190001c11c010a10a0001120f817b17a0c80b817c10411601919001a0c20df13e01900000e11c03d0190000ad0ae0190b00c017c16f10411609c0f817a0c219000e11c03d09c0001b20d00d20e01e109c01f12a12701a0331ea0df10a1c109c0001920c600e11c01c19103e16f0f80f90be0ba1850b201919b01900019001a0bc0df1650d21b21671120c617b0c60001720ad0ae1a119208607707c1a10000b01a116f0bc0c0190163164,
0xb90fa1770c10b60c219f1481a002c0c30b41ac1580eb00e00016f03e00e08412d02c0dc1ec19f0fe1121630c00bf19a1890c900e0001b50d10dc1ab0fc0fa0b903e0841ec1121151ed07713019f1961630c80c50c90980980001320841ed1161790b10ac0b019d0840001200151280701e51121e71320841731161790b90ac0b019d0b90001730570af10f13f1730001b51281c80d00e01d61b500003e1041a91b400f1ed1151e91b50660eb1c81b50000d30d90da1d603e00e1041a91b400f1ed1151e91b50660eb1c81700000fa10401717007713019f1040001200151d61d600003e12d02c19f1770fa1a91b400f1ed1151e91b50660eb1c800e0000c10b60c219f19f0001a81b30ab16e0960950f51b100e1b30001a10d30d90da00e00e0000f917c00e11c1d61a91ca12510403e1ed0f81321b21cb0eb00e00019004e1021920b00bd17c16f1040151a917c0000700771ed1d71041150db1b51020000df1020ad0ae0bc04e16f19207004e00001f05e1901cc0df1020bc0ad0ae16f127,
0xeb0b80b60b21531530000d00d30d416715f00014115d0d30660000ad0bc0be14914115f0d30d91551a90ac0b200f0661490000c01491490001490d00d30d41671490000361620d20eb1650ee1490b80b215814900014912f02c1301a01d711a1490000d91a900f0360b20661601490ee12f1231a01d711a0360000d20ea1c814a0660c719a19612d0660000db0d20ea1c80521540660361190c719c0360000db0c80b814a1600ee0db0001580db0eb0521c804703611919c0db0000df0dc0e50590ad0be15f0c00ba16516016b0d30b80b20eb15805900014115f0d30b215915f00005914115d0d30590001b81770df0de17416f0bd0bc01918d0001200701de1740001740fd0060fb0941771e91281c80d00d20e01381d60ac0d91790ff1171160ad0ae0bc16418d17b0c81e90000841e91e900017817417400017011816f03e11a1191c80d00d20e017415d0ad15f1590b217400015715d0b215d0000c00ba0bf1741a311600f1ed17400017000e17000009800e1201280701c80d00d20e0,
0x590fd0060fb0941b81770df0de0dc17412301800f19317914e0e51141ca01712d1ca0001320770181de12b12a14e0b10ac0bd1a519b0bb01800014b14e0b514e00000f1790191140ad0ae0bc01719312d02c1de1a512b1930000b00bd19500f00000f15e1231230001230b00bd1951230001790191140ad0ae0bc01719312312d1a51de12b1230000c10b60c215e1790bc11419e01712315e0001781b90e50fa0590590001b81770df0e50c10b60c21600e50000fc1051061790b10ac0b00c21f30e003d00f1950c01410d30da15505905900019f1950541320771301a91940d10d90dc0c51df1621890d40e00f61bd0e00001200150701f31f30001e918d0fa0fb1781b905218d00003e1200151281181a903d1c80d10d00e00eb1740ee05213213004c05200016f03e19f03e00016a0da0e00de1411c80c00bf12f16715f1620ee19f1d719f00005916a16a0001490660c00ba0bf15f1990ee16a1530d916a00015c1d719919a04719900007712d11a1d71d70000c80b815c15c00016715e,
0xa009f09d09e00705d13b0a00000a20a00a00000a209f09f0000a20900a20000a200700700005d0050a805f05d0000a20a80930a20000a205d05d0000a20050050000a20a80a800009d0a20a200008c09e09e00008c09d09d00008c09009213608c0000a609f0a10a208d09009e09206f1b30a20001b30a716e0ab1c90ac1b30000e31c71200151280701181c80d00d20e71a00ac0940061781b60c20eb1771b70fa1e51101710ad15916c0c00ac0000ff0ad17b1770fb1781b60eb16c0be1a31a00ba0b21591a000015b16c0b816c0000bc15b0b60b51781a30fd0c317b17b0001050f71061091381771bc0ac0ff0ad0ae0bc16d0e40e71740e700017901e0ac1050941770060c217810500018d0e30e30001ca1031081091790b10ac0b00d40940061780c21770fc1051891f30c40c51320c00be15915515d0e30e30001951941321320000941380940000d00d30d41c50d4000]

def Δ6 : ∀ v, v < 24 → (Tm 0x401b).testBit v = true → v < 5 ∨ (7 ≤ v ∧ (0x401b : Nat).testBit (v - 7) = true) := by decide
def Δ7 : ∀ v, v < 24 → (Rm 0x401b).testBit v = true → 5 ≤ v ∧ ¬ (7 ≤ v ∧ (0x401b : Nat).testBit (v - 7) = true) := by decide
def ψ5 : Φ 0x401b ε3 γ0 γ1 ε4 = true := by decide +kernel
def ψ6 : θ 12 12 4095 255 535 32 (υ ξ7 ε3 γ0 γ1 ε4) (ψ ε3 γ0 γ1 ε4) ν4 = true := by
  decide +kernel

-- params: depth 12 tokBits 12 tokMask 4095 perChunkM1 255 steps 615 chainFuel 45 nfixed 1179
def ξ8 : Nat := 0x1001156000000000000000000000000000000000000000000000000000000000000088c00000000000000000000000000000000000000000000000000000000000000080000fffffffffffffffffffffffffefffffffff
def ε5 : List Nat := [0x7,0xb,0x13,0xd,0x15,0x19,0x182,0x8082,0x100082,0x184,0x8084,0x100084,0x200104,0x200108,0x300008,0x200110,0x300010]
def γ2 : List Nat := []
def γ3 : List Nat := [0xa82,0x400282,0xc00082,0x40602,0x22202,0x1c02,0x80c02,0x5402,0x44402,0x804402,0xc0402,0x880402,0x3802,0x7002,0x203002,0x15002,0x406002,0x222002,0x602002,0x54002,0x444002,0xe0002,0x2a0002,0xa80002,0x704,0x20304,0x1504,0x800504,0x11104,0x30104,0x2a04,0x402204,0x60204,0x440204,0x80c04,0x44404,0xc0404,0x3804,0x101804,0xa804,0x88804,0x180804,0x7004,0xe004,0x406004,0x2a004,0x1c004,0x80c004,0x54004,0x444004,0xc04004,0x888004,0x70004,0x150004,0xe0004,0x1c0004,0x540004,0x708,0x1508,0x800508,0x11108,0x30108,0xe08,0x40608,0x22208,0x402208,0x60208,0x440208,0x1c08,0x80c08,0x5408,0x44408,0xc0408,0x101808,0xa808,0x88808,0x180808,0x7008,0x203008,0x111008,0xe008,0x406008,0x2a008,0x222008,0x602008,0x1c008,0x80c008,0x54008,0x444008,0xc04008,0x38008,0xa8008,0x888008,0x150008,0xe0008,0x2a0008,0x1c0008,0x540008,0xa80008,0xe00008,0xe10,0x40610,0x2a10,0x22210,0x402210,0x60210,0x1c10,0x5410,0x44410,0x804410,0xc0410,0x880410,0x3810,0x101810,0xa810,0x88810,0x180810,0x7010,0x203010,0x15010,0x111010,0xe010,0x406010,0x2a010,0x222010,0x602010,0x1c010,0x80c010,0x444010,0xc04010,0x38010,0xa8010,0x888010,0x150010,0x2a0010,0x1c0010,0x540010,0xe00010]
def ε6 : List Nat := [0x9e,0x11e,0x21e,0x10001e,0x20001e,0x40001e,0x120e,0x1020e,0x20020e,0x40040e,0x900e,0x40100e,0x20800e,0x41000e,0x42000e,0x400116,0x100416,0x401016,0x12016,0x208016,0x420016,0x108106,0x9206,0x81206,0x801206,0x104206,0x204206,0x108206,0x208206,0x90206,0x210206,0x810206,0x12406,0x208406,0x408406,0x410406,0x120406,0x420406,0x24806,0x204806,0x420806,0x820806,0x409006,0x421006,0x821006,0x841006,0x481006,0x124006,0x248006,0x91a,0x411a,0x4011a,0x10011a,0x40011a,0x121a,0x10021a,0x80021a,0x10041a,0x80101a,0x12001a,0x90001a,0x490a,0x4090a,0x40090a,0x4210a,0x10210a,0x8410a,0x10410a,0x4810a,0x10810a,0x40810a,0x48010a,0x920a,0x8120a,0x80120a,0x10420a,0x20420a,0x10820a,0x20820a,0x81020a,0x90020a,0x1240a,0x10840a,0x20840a,0x41040a,0x12040a,0x20480a,0x24080a,0x4900a,0x40900a,0x84100a,0x48100a,0x12400a,0x92000a,0x4912,0x40912,0x400912,0x42112,0x82112,0x102112,0x84112,0x104112,0x48112,0x108112,0x408112,0x480112,0x9212,0x81212,0x801212,0x204212,0x108212,0x208212,0x90212,0x810212,0x900212,0x12412,0x120412,0x420412,0x421012,0x841012,0x812012,0x842012,0x920012,0x109c,0x209c,0x409c,0x2009c,0x8009c,0x20009c,0x1081c,0x248c,0x2048c,0x20048c,0x2108c,0x8108c,0x4208c,0x8208c,0x2408c,0x8408c,0x20408c,0x24008c,0x920c,0x8120c,0x80120c,0x10420c,0x20820c,0x21020c,0x1240c,0x41040c,0x12040c,0x21080c,0x42080c,0x82080c,0x84100c,0x9200c,0x81200c,0x84200c,0x90200c,0x49000c,0x92000c,0x2494,0x20494,0x200494,0x21094,0x41094,0x81094,0x42094,0x82094,0x24094,0x84094,0x204094,0x240094,0x801214,0x104214,0x208214,0x210214,0x900214,0x12414,0x410414,0x210814,0x420814,0x820814,0x821014,0x841014,0x812014,0x902014,0x124014,0x490014,0x920014,0x2498,0x20498,0x21098,0x41098,0x81098,0x42098,0x82098,0x24098,0x84098,0x4918,0x40918,0x400918,0x84118,0x480118,0x801218,0x104218,0x90218,0x410418,0x810818,0x820818,0x840818,0x812018,0x842018,0x902018]
def ν5 : List Nat := [
0xc70c700002502e0360c60c600000c0250290c50c500000507907b0c40c400000500c00e0c30c300000302e02f0c20c20000030050060c10c10000670840860c00c000004c0650670bf0bf00004104c04d0be0be00003e0700740bd0bd00002b03e0400bc0bc00006106f0770bb0bb0000330610650ba0ba00001c06f0700b90b900001b02902b0b80b80000150600610b70b700001501b01c0b60b600000f0140150b50b500004507b0840b40b400003a04504d0b30b300001907b07f0b20b200001903a03e0b10b100000e01901b0b00b000000a0450460af0af00000a00e00f0ae0ae00001202f0330ad0ad00000603903a0ac0ac0000690780870ab0ab00000206906b0aa0aa0000020070090a90070000680a80a800005c0a705c0000680a60a600005c0a50a500005c0a40a400004e0a304e00001d0a201d0000010a10a100004e0a00a000001d09f09f00000109e09e00008a08b09d09d00008908b09c08900008908a09b09b00008808b09a09a00008808a099099000088089098098,
0x3a04504d0f10f100001903a03e0f00f000000e01901b0ef0ef00000a0450460ee0ee00000a00e00f0ed0ed00003906b0740ec0ec00002f0390410eb0eb00001206b06f0ea0ea00001202f0330e90e900000603903a0e80e800000600900a0e70e700002502e0360e602500000c0250290e500c00000507907b0e400500000500c00e0e30e30000030050060e20e20000590740760e10e100004d05905a0e00e000004104c04d0df0df0000400570590de0de0000360400410dd0dd00004a0800840dc0dc00007007f0870db0db00003e0700740da0da00002b03e0400d90d900002407f0800d80d800002402b02c0d70d70000230330350d60d600001c06f0700d50d500001c0230240d40d400001501b01c0d30d300004605205a0d20d200002104604a0d10d10000140210230d00d000000f0520530cf0cf00000f0140150ce0ce00003a04504d0cd0cd00001903a03e0cc0cc00000a0450460cb0cb00003906b0740ca0ca00002f0390410c90c900001206b06f0c80c8000009012014,
0x4604a11c11c00001402102311b11b00000f05205311a00f00000f01401511911900004507b08411804500003a04504d11703a00001907b07f11601900001903a03e11511500000e01901b11400e00000a00e00f11311300002f03904111211200001206b06f11111100001202f03311011000000901201410f10f00000603903a10e10e00000600900a10d10d00007708608710c10c00006708408610b10b00005907407610a10a00004d05905a10910900004c06506710810800004104c04d10710700004005705910610600004a08008410510500003504a04c10410400002c03503610310300007007f08710210200003e07007410110100002b03e04010010000002407f0800ff0ff00002402b02c0fe0fe00006106f0770fd0fd0000330610650fc0fc0000230330350fb0fb00001c06f0700fa0fa00001c0230240f90f90000290530570f80f80000150600610f70f700001501b01c0f60f600004605205a0f50f500002104604a0f40f40000140210230f30f300000f0520530f20f2,
0x9a08906a14214200009809909b07314114100009809909b07214014000009809909b06313f13f00009809909b06e13e13e00009809909b02213d13d00009809909b06c13c13c00009809909b05d13b13b00009809909b02613a13a00009809909b00d13913900009809909a09b08909d13813800009809909a09b08909d13713700009809909a09b08909d13613600009809909a09b08909d13513500009809909a09b08909d13413400009809909a09b08909d13313300007708608713208600005907407613107600004d05905a13004d00004c06506712f06500004005705912e12e00004a08008412d08400003504a04c12c03500002c03503612b03600007007f08712a07f00003e07007412912900002407f08012812800002402b02c12712700006106f07712606f00003306106512512500002303303512412400001c06f07012301c00001c02302412212200002905305712105300001b02902b12012000001506006111f01500001501b01c11e11e00004605205a11d046000021,
0x16716700009909a09d03816616600009909a09d01716516500009909a09d00816416400009803f06306616316300009803405505816216200009804706e07516116100009803c07d08316016000009803207d08215f15f00009803206e07315e15e00009802206e07115d15d00009803107c08215c15c00009803106d07315b15b00009801a05f06215a15a00009801a03103415915900009803006c07315815800009803005105815715700009802706c07215615600009802006c07115515500009802005e06315415400009801302702a15315300009802607a08115215200009802605d06415115100009802604404b15015000009801f05d06314f14f00009801f05005614e14e00009801805d06214d14d00009801805005514c14c00009800d07a07d14b14b00009800d04404714a14a00009800d01f02214914900009801e04f05614814800009809a08907314714700009809a08906314614600009809a08902a14514500009809a08906e14414400009809a089051143143000098,
0x9902203c03f18b18b00009903b05f06618a18a00009901a05f06218918900009903005105818818800009902706c07218718700009902005e06318618600009902005105618518500009901302702a18418400009905007a08518318300009902607a08118218200009901f05d06318118100009901f05005618018000009901805d06217f17f00009901805005517e17e00009900d07a07d17d17d00009900d04404717c17c00009900d01f02217b17b00009904306a07517a17a00009901e06a07117917900009901e04f05617817800009901e03803f17717700009901704f05517617600009901704304917517500009901104f05417417400009901103803d17317300009900806a06d17217200009900803803b17117100009900801701a17017000009909a09d08516f16f00009909a09d05816e16e00009909a09d07d16d16d00009909a09d05116c16c00009909a09d07a16b16b00009909a09d05016a16a00009909a09d00d16916900009909a09d06a16816800009909a09d04f,
0x161b01b000009b08909d0101af1af00009b08909d00b1ae1ae00009a0580820851ad1ad00009a03d07e0831ac1ac00009a02a07e0811ab1ab00009a03c07d0831aa1aa00009a03206e0731a91a900009a03006c0731a81a800009a0300510581a71a700009a01302702a1a61a600009a05007a0851a51a500009a02607a0811a41a400009a02604404b1a31a300009a01f05d0631a21a200009a01f0500561a11a100009a01805d0621a01a000009a00d07a07d19f19f00009a00d04404719e19e00009a00d01f02219d19d00009a04306a07519c19c00009a01e06a07119b01e00009a01e04f05619a04f00009a01e03803f19903f00009a01704f05519819800009a01704304919719700009a01104f05419601100009a01104304819519500009a01103803d19419400009a00806a06d19319300009a00803803b19219200009a00801701a19119100009905808208519009900009903405505818f18f00009904706e07518e18e00009903c07d08318d18d00009902206e07118c18c000,
0x8900402d0301d41d40000890040100131d31d300009b0580820851d209b00009b04b0720751d11d100009b05407e0851d01d000009b03d07e0831cf1cf00009b02a07e0811ce1ce00009b02a04804b1cd1cd00009b03c07d0831cc1cc00009b03107c0821cb1cb00009b03106d0731ca1ca00009b02805f0641c91c900009b0300510581c805100009b02706c0721c71c700009b01302702a1c61c600009b02605d0641c51c500009b01f05d0631c41c400009b0180500551c31c300009b00d07a07d1c21c200009b00d0440471c11c100009b00d01f0221c01c000009b03705b0661bf1bf00009b01605b0621be1be00009b0160420491bd1bd00009b01602d0341bc1bc00009b0100420481bb1bb00009b01003703d1ba1ba00009b00b0420471b91b900009b00b02d0321b81b800009b00405b05e1b71b700009b00402d0301b61b600009b0040100131b51b500009b08909d0281b41b400009b08909d05b1b31b300009b08909d0421b21b200009b08909d02d1b11b100009b08909d,
0x1701a1f901a00009d0160420491f81f800009d01602d0341f71f700009d0100420481f61f600009d01003703d1f503700009d00b0420471f41f400009d00b03703c1f303c00009d00b02d0321f203200009d00402d0301f11f100009d0040100131f00130000890580820851ef05800008904b0720751ee1ee0000890340550581ed1ed00008905407e0851ec1ec00008902a07e0811eb1eb00008903c07d0831ea1ea00008903207d0821e91e900008903107c0821e81e800008903106d0731e71e700008902805f0641e61e600008902706c0721e51e500008901302702a1e41e400008905007a0851e31e300008902605d0641e205d00008901f05d0631e101f0000890180500551e01e000008900d07a07d1df1df00008903705b0661de05b00008901605b0621dd1dd0000890160420491dc1dc00008901602d0341db1db0000890100420481da1da00008901003703d1d91d900008900b0420471d81d800008900b03703c1d71d700008900b02d0321d61d600008900405b05e1d505e,
0x961bc0dd0d605d01f1271cc00009108d0fd0370ec1011c30a10000911481ba1dd0760da05b1ba00008d1480910a508e1b30a401d00009f0a009e14808d09101e04e0a41dd1b30d50da0a50a605b1681781670fd04d1af1ba11b10101a1f80f41ba00008d14809e08e13404e00008d09109100014808d08d00009f09e0a00a101d04e14814800009f09e0a01381420a10a408d1dd1370a50a60fd10c1651741781010fe1332071540c30cc15d1cc1630b50ef0be19118811b1041f61370000d70d41ce20700009f0c40d815513300008c0a00a000008c09f09f00008c09e09e00008c08d09113308c00009d05407e08520707e00009d03d07e08320603d00009d02a07e08120502a00009d03b07c08320407c00009d03107c08220303100009d02807c08120202800009d02706c07220107200009d02604404b20020000009d0180500551ff01800009d00d07a07d1fe07d00009d04306a0751fd07500009d0170430491fc01700009d00806a06d1fb06d00009d00803803b1fa03800009d008,
0x17612000009e0a010c1011bc1760c50b10bc15612000009f0b30be1551580d61a600008d1480c30cc0cd1bc10b0ff1bd1bd00009e0a009114808d0f30f70f90fd1721760b10bc1cc0c31ae13e00e1200b51a61cc00009114808d05e15600e0c51ae1cc00009e09f0ee01e07601c09b0ee00009e09114808d12812212709b12911516805e0fd10c0c31af1bc0ee00009108d0370f30f703803c00f09b00009e0a009f08d14817402a1030fe1760b615d0d40d61bc1bc0001ba09b1ba00009f08d0911480a009e09b16801e0fd10c1281221271af17402a0c80d51030fe1bc1760c60d60b605d0930ec03d11504d11205e0131f60c30ee1490310ad00f1a909b00014809108d07f07601c05b0ca0da0e10a11cc0ff0fe0f903d02a1af0f012701309b09b00009108d09b09309509b00008d0910eb09601f0d605109b0c409b00008c08d09114809f09e0a01761c31cc0e90f31bc1720dd0df0071bd14e1050d61da04607c0310e803503f0b10bc1881500be1cc00009108d1481af0370e80eb013,
0xf00e801a09713c00009e08d14808c0f41080f11721b613c0070b50c90df0af14a1080001480a009f09108d09e1f41af1740d30d415d0b50b61911650461011f61720f41f400009108d1480f30f70f90fb0fd01a13800f0460761ae1f405b0c30d30f11da1b60df1f40000ee1cc0ee00008d09114809e0a01201281221271bc0f30f70f90fb0fd1cc1721761380761940b513e0c305e00e0321aa0350b21f413c0f11cc00008d09e0a009114809f1af1741bd05e00e0950ec1bc10b0ff1f61760350b61d615d0d61bc00009108d0c50ce1e611c10d1f605d0f41080c21ca0ec00008d09110c0ec1bc0930c50ce09507d1e60ed0970950000911480c31bd1bc05b10c1291381bd00009f14809e0a008d09101e07f07601c05b03f1cc1af17412005301f0c30c40c11df0930e80130961200001480a008d09109f09e08c05e1a601f17a1f610c0ec10104609317609507d0b60ed19d16400701f00014808d0911080f11b60c90d601f09309601f00009e0a01bd1a612017a1050f102a13c0fe0b1,
0x9f09e08c19712e07610e05d01e0c211b1241911470070ba1a019700009109e08d14816617c00f04603c1970ef1a61b519700009e08c1910380070b50f41c71ce1c61330ef0e70af17c17c00009f0d30d415d1c700014809108d09e08c0a013807611105b1660cc0d91561650ff0fe0f91c71740ef03c1191910380070b50f40e71a018318e0c01110000b10bc1561560001f417217200009f08d14809108c09e0f10f30f70f90fd17201a16500700f11b10f1ae19d0c50c30d30b50b80ae15317200008d09114809e09f0a01741030c50c30d305e1b50f00f10e81651f81bb0930b604503a04605b01a0e00df0ed1d010c17a16b1551570d10ad1e61690530f100009e0b10af19216b00009e08c1d01330b10b219216b0071d000009e09f14809108d14a10c1011650b615d0d40d70d81ce1031f712401e07605b03f0cc0b10bc15610300009108d14809f09e13807611105b0cc0d905e10817a13c14a1b51c70d40fe15d1650b614a00009e0f00ed16513e0b614a00009e08d0911720af13c,
0xa014808d09111310910a13806f0110b61c71af0f30f901a1f811c11300008c09e0a014808d09109f1bf0cc0d91b71561660c90f30f90fb17101a1f700711b11c0361120110b61c71da1e40df11309719e0ea0af1ca1550d111300008d09e09114809f1730b61c71af01512506f11b1a91930ad0ba0ee03a1d40c913b14f0e70d801a2070c900009e09f08d09119c0af1551332071f801a0f40ee0000ff0fe20720700008d1480910a009e09f01d0921340a41b30a61671780ee1340001ba0ee0ee0000911480ee1dd1720ee00017213717200009109e08d0a014809f17c09b07604d16801e19c0fd1af1741f61c70f40b50b60b71711370b313700009e0a01110fd10c17417c1cf17c00009e1480910b40c40c10cc1cf05b1c712e0760b505d19310f1cf00009114805e0b40b400009108d09e09f0b416515616607604d01e1f811b0f401a0b40000fe0b40b400009e1971560b61661c707604d1ce1c619c1330ef0b418d0b400009114809f09e0d90c50d705b15d0760b501e19311b17c000,
0x1291681b400014808d0a009e1b41281221270111131be1840f319e18400014809109f19e0b61c71bb15d0c50c31561551d30b200e1151aa19e00008c09f09114809e1700070b51c71bb15d0c31551d30af00e11517510903811c10d19e19e0000d70d81eb1bb00009114808d09e0a01af0d31c70b50b61700f50f21f61751ae06511c00e1931291920be0b31a71840000ff0fe0f902a11300009e0a01981b41b400014808d0911131b00ff0fe0f91b41b400014808d09f0910a009e1840f50f21b40111af1f60b60651db0c20c60d61c515d0e70c31b71b400009108d1480151251ae1db0c50c30c21b71c50e71b400009e09f09114808d1661641b401512506f1db1680c61011c91bf0df1dc0840311041bb0d60ce15d1ae0b50b80ae0ef18418400009e0a008d09114809f0111af0b61b40651db0c60d61c915d0ce1b400009108d1481dc1f61041091bf0cd0df0e01b71ed0ef0361b80c50ce1b41b400009108d14811b11c1af1dc1f61041091bf0cd0df1b70ef1b80c50ce1c916600009e,
0xc61e500009114808d09e0da0cc0d91561a70b30c01af0fa19e1750f519e00009f0d41c713f0b70c000009f1331551eb0d41a700009e0a01980b10bc1a70da0cc0d91560bc00009e08d0911480a01b00fa1cd0110370c00ad1571dc06503a1a71a70000a00df0e00cd1571570000911480a00c00650361121dc1a30df0e00cd0be1570c00000911480a01db0c20c60df1511dc1500c00bf0841ad0c000009e08c0911480a012506f11b1db1930c20c60df0071511dc1500c00bf0841ad1cd0001480910a009f08d08c09e1841b41981aa1b00ff0fe0f916412506f11b1db1681930c20c61010071bf0e10df14e1dc0d60841cd0f410403116800014809108d09f0a009e08c0111af0b60c817a1bf0370e11e009311210e1db0130d60e714e16616400716400008d09114809f08c09e10910a0f01f617a1b701306511c0c303a1db16b0d61871490bc00719217a00009e14808d0910d50da1bf10910a16806f1af0f30f901a1f811c1aa00008d09114809e1281221271131be0d50da1bf1d910a,
0x1f60b60f60f918c1c100009114808d1db1d60d50d70151af1c40f919e00009114808406503a1db1e90d50151d91e90000911480da0cd1db1dc0651ea00009e0a008d09114812812212701113f0c30c40c108f1a61ec00e1151ae1ea00c0cd1c51d80c60651d61ec00009108d1480131ec19e0250f81061b81bf0c60df1eb1c10d61051c01ec00008d09f0a00911481c50c619e1be0ff1020f61c407218c1290b50b60b718115a0ad0d01621d90e119e00008d0911480da0d51bf1d910a12907219e00008d0911481c200c0f20f61c50281be0c611c0d51bb1da1ec1c40d20fb1cb1ec0000050e31c21a600008d0911481b70e20900c80ca1d31d911513f0000a009e1670a603d03d0000a008d14809109e09f16817910a1bf1770bc12812212701119e1be1020fa02a03d1af0f81291151a60ca0e113f1430b10ac14c03d00009f0c30c41e31120580d613f13d0b713f0001e50be0b31a61571a80c40c10651121ee1e30de1a600009e19c06511c1930b51e50c30cd1611e50000911481d41e5,
0x1550000911481551db1330b20b018d15500009e0a009f0911481250650110b618d0b21331551dc0dc15500009e0a009f14809108d1d10581250650110b618d18b0b21551cb0d30c71b00fe0f91c91f60f51d100008d0911481af1da0fb0f30d11cb1cb00009114808d09f1db1b10d30251ce0fb18b0b60b80b015305800008d09114810610910a0f01d11381401b01f808606f0b81c706503a0581d90e01d10000a009e1ec1980131ec00014809108d0130c10c20ca1b71bf0f01091b01f80db08406511c0581d41e81e90cf01300009114808d08f0df0c30c41c11a60da1c50c61ea1bf10910a18c0d50d71c40131b11d60fb0151af01300008d0911250650131f80f901300014809e0a009108d09f1b01db1250110130b60f60f918c18c00008d0911480251061f11bf0650da0cd1dc0da00008d1481b70900df00009e0a009108d14809f0c30c41c11c50250f81061ae1c21b81bf0150df0da0111b91b00b610510218c1c100014809e0a009108d09f0c61ea1bf10910a1e91f819e125011,
0x10d1060f002817f0f30b717b07d00008c09114809e0070ad15815b0ac0c71d300e11507d19210d03a00008d08c0911480b615d1b70050e20e30900c202a0c51a70070ad15815b0b20c716d1d300e16d00009f08d14817b17d1130b21be1a71a700008d14809f15e1b80ad02517b02a0fb02a00009f08d1480c30c40c115d08f1eb15e0ad0ba13b15d0000c60d61eb1eb00009e0a019818718700014808d0910a009e03a0c30c40c108f1a61870c61c50f81061c21ae1bf0150cc0111b00b610213e18700008d14809f13900c1c50cd0cc0d71bf15d10a0b80b018718700009108d1481b01db0f61250651f61dc1090cd1bf0cd00009114808d09e0a01ae0150110b613915e0ad13900008d1481b70050e20e30900c203a03a0000a014808d09109e03a1d41250650111d30b61c71b01dc0f01bf0e01430b20b118d03a00014809e0a009f09108d1551ae1b80150110b615e13e0ad10a17b0fb1040371f603a03a00014808d0910c51561d115510610910a0f01401b01f80b813311c03a18e16b,
0x1041f610400009f0a009114808d15d0361ad0ad0ba18013b0c10c21b71b10050fb07e07e0000a016e1ad0250b215815e0c20c61c51ad0000c50c31c51580c215800008d1480a015d1b70df0050e30c216f02a0b20c51581a70ad15d00009e0a012812212701116d1b913603a16d0000a009f0b70c303a18017e11303a00008c08d0911480a009e0b70900070ad03a0c40c11a61eb15b0cb07d1c50de1bf1411071b206511c1d614700e12916c1920ac0b70000a018f14110114100008d14802500c1b807d0000a00c61eb1c51c402511318f1eb00007d1b91b900008d1480e208f1b70c10e200008c08d1480b70900070ad03a0c40c11a61b915b15a0c60cc1c51bf1061b900009114808d0cb1b90f21890f61131af1c40d01b900008d14809f1c21b90f510910518a1860ac1b900008d1481b70df0050e30c203a03a0000ba0b715e15d0c20df0b700009f17f18111309000008d14809f0c31b70050e20e30900c203a07d0d31be11317b1810b707d00014809108d09f1af1d300e11507d03c,
0x14809108d1880c10c81b71d31d90f010e0180c80000df0c30c41a61880ba0ad13b18800008d0910a018816e0251071c50c619e15f1f80b21e916c18800009108d14809f0a00650362001121d90d51b01001c50c615f0b21851881041880000a00181001c52000c610715f1880b220000008d09114808c0a01ae1d700c1c50c61d60650361121d816a2000d20070ad10715c1880b21d800009e08c09f0a001512506f11b19300718016a0db0df13a0c30c40b214b0db00008d0911480c10c20c81b71b11db1d60050250fb0db0c51ce0db00009e08c0a00911480b60b80b001101512506f11b19300716a13a0c10c20c81d61530c50b60000911480a00df0c30c41d71a610e16c13a0000a009e16d19818713613a18700008d14809108c09e13801512506f11b1930070cf1d61441ae0c20c60b800c13a13a0000c30cf0df1e70c20cf00009e0a014808d0910110b607e0840861381dc1c71af1da0fa0e00181f81bf1d91071121f713800009108d1481b01dc1010e01bf1dc00009108d0fb,
0xf20ef01a0f20000a501d05c16a0df05c00008d1480911340a009e1821810110151221980bd0df0c30c11ae1c500c0df00008d1480ab1b70df0050e30c218d1db0df00013409e0a00aa09f0b90bb19817f18112812212711318100008d09e0a00911480110151221251ae1981db0c50d30b80b01531db00008d1480ab0aa13409e0a01061c50c11b70050e30f018217d0b819817f1220bb0111820000aa13409e0a00911480df13b1c50c30bb0c60110151251d61c500009f08d1481340aa0ab09e0a018016a1830050ff1b71be17e0c30c40c10cc0b914b0110b001513a16a00013408c0aa0aa00013408c0ab0ab0000a009e09f13405c0a804e04f0a403d13400003d0a50e200703d00008d1480910a008c09e1871ec1360e11bf0c812812212701113f0c30c40c11a60b20b10070ad1eb07d1c51da1c41131be18f0d50fb1af00700009114809e0d71590cb0d01da1d911c1291931da00009f0a018017e1130b10000a00b61d800e16c0b20b11600b200009e0a01980b60db0110c80c8,
0x9e0a01340aa08d09111b1241f71740b90bb1a009309610e0e80e70381bb00008d0910fc0f91f71f70000a009e1340aa0ab14808d09109f1350a509216704f0a61b31bb1b70f80e81a51281980b901111b1730f21670000ab13409e0a009f0aa0c30c40c114b1d60110b90bb19814f14d1281271bb1bb0001bb0d41bb00009e0a00911480ab0aa0151221251981d60b80c61521d600008d1481b70e80e71bf00e0f80ef1be0d91c91e412211b0f20f80001340a009e0110b91981701270b50c71e411510d0381e40000aa09f0d30d40c71490c700013409e0a009108d1480aa1730110b90bb19812703c00e1d30d61d41120370ea0e91b80d30ce14d1ca0ca00e0000aa09f0c20d614f0d600008d0911480aa1ae03c0c51151121e41d40d30c214d03c0000a009108d13409e0151221251980320b90bd0e91731730000a50e20a500009108d0a009f0aa09e13504f1a10920941350000aa14808d0a009e0910ab05c0921670930a61a51351b31811280c10c20111b701511b0f21db169135,
0x9e1340910aa0a008d1480ab1740f70fc0f30f91f717601a0360350bd00f10d0171ae10b0c50c30d318305d1450c20b81b618d0e810d0001480910aa09f09e0ab0a009b07611504d10e1dd1041a20d81741950fd0bf07509910b09900009e0ab0a008d0911340aa09f09b03f0bd1760f90ff0f01741830960bb1a209b0001480910b505e10f10f00009108d09f0aa1340a00ab09e0191bb11011503f0bd1760f90ff1741830bb1a210f0960e80e703810f0001480910a013409f09e0ab0aa1dd0d81740f30f91f717601a1100bd00f19f03f0b812e1a41100001221bb1bb0000aa0ab0a013409e0c30c40c114b06d12211b1241f71740b90b51910b500009114808d13409e0a009f0aa06d11e1ae0f71740b90bb17614614d20706d00009e0a009114808d1dd0cc0d805b1740760f70fd0f306d1ae00f06d00014809113409e09f0ab0a00aa0190451dd1bb0d81740fc0f30f91f717601a0171100bd00f10b1a203f19d09912e0b80bf1a301900013409e09f0b90bb1651460f90d82070d8,
0x8e04e09108d09204e0000a404e04e0000a414808d08e08e0000a41670a400009f09e0a009108d1481670a801d1b30920a617810f16700010f05e10f0000aa0ab0a009e14808d09111505e0c30c40c114b1af1130bb1740f70fc0f91b81760c60b815205e00013409e0a009f0aa0b90bb17614614d0f92070bb00009e0a009114808d1340aa09f1dd1ae1741af0bb0d414f1af00009114808d0f70f30f91ae01a00f1ae00009e0a01340ab1281271131760b90b81ab1130000991151150000ab1340a009e1651281271151131760b90bd1ac1150001480911dd16516500008d0910aa09e13410d0b90bb1651a00f909309610e0370e8165]

def Δ8 : ∀ v, v < 24 → (Tm 0x6103).testBit v = true → v < 5 ∨ (7 ≤ v ∧ (0x6103 : Nat).testBit (v - 7) = true) := by decide
def Δ9 : ∀ v, v < 24 → (Rm 0x6103).testBit v = true → 5 ≤ v ∧ ¬ (7 ≤ v ∧ (0x6103 : Nat).testBit (v - 7) = true) := by decide
def ψ7 : Φ 0x6103 ε5 γ2 γ3 ε6 = true := by decide +kernel
def ψ8 : θ 12 12 4095 255 615 45 (υ ξ8 ε5 γ2 γ3 ε6) (ψ ε5 γ2 γ3 ε6) ν5 = true := by
  decide +kernel

-- params: depth 12 tokBits 12 tokMask 4095 perChunkM1 255 steps 995 chainFuel 44 nfixed 1179
def ξ9 : Nat := 0x1000000000000001101001011116000000000000000000000000000000000000000000000000000000000008088c00000000000000000000000000000000000000000000000000000000000000080000ffffeffffffffffffffffffffffffffffff
def ε7 : List Nat := [0x7,0xb,0x13,0xd,0x15,0x19,0x182,0x8082,0x400082,0x184,0x8084,0x400084,0x1104,0x1108,0x1110]
def γ4 : List Nat := []
def γ5 : List Nat := [0xa82,0x100882,0x110082,0x40602,0x22202,0x60202,0x1c02,0x80c02,0x5402,0x44402,0x804402,0xc0402,0x880402,0x3802,0x7002,0x203002,0x15002,0x301002,0x222002,0x54002,0x70002,0xe0002,0x2a0002,0x1c0002,0x380002,0xa80002,0x704,0x20304,0x800504,0x30104,0x220104,0xa00104,0x2a04,0x402204,0x440204,0x80c04,0x44404,0xc0404,0xa804,0x88804,0x180804,0xe004,0x406004,0x2a004,0x602004,0x1c004,0x80c004,0x54004,0x444004,0xc04004,0xa8004,0x888004,0x150004,0xe0004,0x1c0004,0x540004,0x380004,0x700004,0x20308,0x800508,0x30108,0x220108,0xa00108,0xe08,0x40608,0x2a08,0x22208,0x402208,0x60208,0x440208,0x1c08,0x80c08,0x5408,0x44408,0x804408,0xc0408,0x880408,0x3808,0x101808,0xa808,0x88808,0x180808,0x7008,0x203008,0x15008,0x111008,0x301008,0xe008,0x406008,0x2a008,0x222008,0x602008,0x1c008,0x80c008,0x54008,0x444008,0xc04008,0x38008,0xa8008,0x888008,0x70008,0x150008,0xe0008,0x2a0008,0x1c0008,0x540008,0x380008,0xa80008,0x700008,0xe00008,0xe10,0x40610,0x2a10,0x22210,0x402210,0x60210,0x440210,0x1c10,0x80c10,0x5410,0x44410,0x804410,0xc0410,0x880410,0x3810,0x101810,0xa810,0x88810,0x180810,0x7010,0x203010,0x15010,0x111010,0x301010,0xe010,0x406010,0x2a010,0x222010,0x602010,0x1c010,0x80c010,0x444010,0xc04010,0x38010,0xa8010,0x888010,0x70010,0x150010,0xe0010,0x2a0010,0x1c0010,0x540010,0x380010,0xa80010,0x700010,0xe00010]
def ε8 : List Nat := [0x9e,0x11e,0x21e,0x81e,0x1001e,0x40001e,0x80001e,0x120e,0x20020e,0x40040e,0x20080e,0x40080e,0x900e,0x40100e,0x80100e,0x20800e,0x41000e,0x12000e,0x42000e,0x1216,0x4216,0x8216,0x10216,0x100216,0x8416,0x10416,0x100416,0x400416,0x20816,0x200816,0x800816,0x9016,0x401016,0x820016,0x408106,0x9206,0x81206,0x801206,0x208206,0x90206,0x210206,0x12406,0x108406,0x408406,0x410406,0x120406,0x420406,0x24806,0x210806,0x410806,0x420806,0x820806,0x240806,0x840806,0x49006,0x409006,0x421006,0x821006,0x841006,0x481006,0x124006,0x490006,0x920006,0x91a,0x211a,0x411a,0x811a,0x4011a,0x8011a,0x10011a,0x40011a,0x821a,0x1041a,0x481a,0x490a,0x4090a,0x40090a,0x4210a,0x8210a,0x10210a,0x8410a,0x4810a,0x10810a,0x40810a,0x48010a,0x8120a,0x8420a,0x20420a,0x20820a,0x1240a,0x20840a,0x40840a,0x41040a,0x12040a,0x42040a,0x21080a,0x4900a,0x40900a,0x42100a,0x81200a,0x24800a,0x49000a,0x92000a,0x4912,0x40912,0x400912,0x42112,0x82112,0x102112,0x84112,0x104112,0x48112,0x108112,0x408112,0x480112,0x9212,0x81212,0x84212,0x204212,0x208212,0x90212,0x210212,0x12412,0x102412,0x208412,0x210412,0x410412,0x120412,0x420412,0x421012,0x49c,0x109c,0x209c,0x409c,0x2009c,0x4009c,0x8009c,0x20009c,0x1021c,0x10021c,0x20021c,0x80021c,0x81001c,0x248c,0x2048c,0x20048c,0x2108c,0x4108c,0x8108c,0x4208c,0x8208c,0x2408c,0x20408c,0x24008c,0x920c,0x80120c,0x8420c,0x20420c,0x20820c,0x21020c,0x81020c,0x90020c,0x1240c,0x41040c,0x21080c,0x42080c,0x82080c,0x24080c,0x84080c,0x40900c,0x81200c,0x90200c,0x49000c,0x92000c,0x2494,0x20494,0x200494,0x21094,0x41094,0x81094,0x42094,0x82094,0x24094,0x84094,0x204094,0x240094,0x9214,0x801214,0x104214,0x204214,0x208214,0x90214,0x210214,0x810214,0x900214,0x12414,0x204814,0x210814,0x820814,0x840814,0x812014,0x902014,0x248014,0x920014,0x2498,0x20498,0x200498,0x42098,0x82098,0x24098,0x84098,0x204098,0x240098,0x4918,0x40918,0x42118,0x82118,0x102118,0x84118,0x104118,0x104218,0x90218,0x210218,0x810218,0x900218,0x204818,0x210818,0x820818,0x840818,0x92018,0x812018,0x902018]
def ν6 : List Nat := [
0x790860cb0cb00002f05d0660ca0ca00002602f0370c90c900000507907b0c80c800000302f0300c70c70000030050060c60c60000680840860c50c500005b0680690c40c400004e05a05b0c30c300004d0660680c20c200004204d04e0c10c10000370410420c00c000002c03f0410bf0bf0000340620660be0be0000540610690bd0bd00001b02a02c0bc0bc0000150610620bb0bb00001501b01c0ba0ba00000f0140150b90b900004607b0840b80b800003b04604e0b70b700001907b07f0b60b600001903b03f0b50b500000e01901b0b40b400000a0460470b30b300000a00e00f0b20b200003003a0420b10b10000120300340b00b000000603a03b0af0af00002504f0580ae0ae00000704f0530ad0070000020070090ac00200000c0ab00c00000c0aa0aa00000c0a90a900006a0a80a800001d0a70a70000010a60a600006a0a50a500001d0a40a40000010a30a300008a08b0a20a200008908b0a108900008908a0a00a000008808b09f09f00008808a09e09e00008808909d09d,
0xf60f600001903b03f0f50f500000e01901b0f40f400000a0460470f30f300000a00e00f0f20f200003a06c0750f10f100003003a0420f00f000001206c0700ef0ef0000120300340ee0ee0000090120140ed0ed00000603a03b0ec0ec00000600900a0eb0eb00005d0790860ea0ea00002f05d0660e902f00002602f0370e802600000507907b0e700500000302f0300e60e60000690770780e50e500005b0680690e40e400005a0750770e30e300004e05a05b0e20e200004204d04e0e10e100004105805a0e00e000004b0800840df0df00003604b04d0de0de00007107f0870dd0dd00003f0710750dc0dc00002c03f0410db0db00002407f0800da0da00002402c02d0d90d90000620700780d80d80000230340360d70d700001c0700710d60d600001c0230240d50d500004705305b0d40d400002104704b0d30d30000140210230d20d200003b04604e0d10d100001903b03f0d00d000000a0460470cf0cf00003a06c0750ce0ce00001206c0700cd0cd0000090120140cc0cc00005d,
0x3a06c07512012000003003a04211f11f00001206c07011e11e00001203003411d11d00000901201411c11c00000603a03b11b11b00000600900a11a11a00007808608711911900006907707811811800006808408611711700005b06806911611600005a07507711511500004e05a05b11411400004d06606811311300004204d04e11211200004105805a11111100003704104211011000004b08008410f10f00003604b04d10e10e00002d03603710d10d00007107f08710c10c00003f07107510b10b00002c03f04110a10a00002407f08010910900002402c02d10810800006207007810710700003406206610610600002303403610510500001c07007110410400001c02302410310300005406106910210200002a05405810110100001b02a02c1001000000150610620ff0ff00001501b01c0fe0fe00004705305b0fd0fd00002104704b0fc0fc0000140210230fb0fb00000f0530540fa0fa00000f0140150f90f900004607b0840f80f800003b04604e0f70f700001907b07f,
0x890a214a14a00009d09e09f0a00890a214914900009d09e09f0a00890a214814800007808608714708600006907707814607700006808408614508400005b06806914414400005a07507714307500004e05a05b14204e00004d06606814106600004204d04e14014000004105805a13f13f00003704104213e13e00004b08008413d04b00003604b04d13c03600002d03603713b02d00007107f08713a07f00003f07107513913900002407f08013813800002402c02d13713700006207007813607000003406206613513500002303403613413400001c07007113301c00001c02302413213200005406106913105400002a05405813002a00001b02a02c12f12f00001506106212e01500001501b01c12d12d00004705305b12c04700002104704b12b12b00001402102312a12a00000f05305412900f00000f01401512812800004607b08412704600003b04604e12603b00001907b07f12501900001903b03f12412400000e01901b12300e00000a04604712200a00000a00e00f121121,
0xd07a07d16d16d00009d00d04504816c16c00009d00d01f02216b16b00009d01e06b07216a16a00009d09f08908216916900009d09f08906f16816800009d09f08902216716700009d09f08907c16616600009d09f08906016516500009d09f08903216416400009d09f08906d16316300009d09f08905216216200009d09f08902816116100009d09f08902016016000009d09f08905115f15f00009d09f08902715e15e00009d09f08901f15d15d00009d09f08901815c15c00009d09f08900d15b15b00009d09e0a007415a15a00009d09e0a005915915900009d09e0a007315815800009d09e0a006415715700009d09e0a007d15615600009d09e0a006f15515500009d09e0a002215415400009d09e0a006e15315300009d09e0a006015215200009d09e0a006d15115100009d09e0a005e15015000009d09e0a000d14f14f00009d09e09f0a00890a214e14e00009d09e09f0a00890a214d14d00009d09e09f0a00890a214c14c00009d09e09f0a00890a214b14b00009d09e09f0a0,
0x19219200009e09f0a201a19119100009e09f0a202819019000009e09f0a201f18f18f00009e09f0a206b18e18e00009e09f0a205018d18d00009e09f0a204418c18c00009e09f0a203918b18b00009e09f0a201e18a18a00009e09f0a201718918900009e09f0a201118818800009e09f0a200818718700009d05908208518618600009d04c07307618518500009d03505605918418400009d04806f07618318300009d03d07d08318218200009d03307d08218118100009d03306f07418018000009d02206f07217f17f00009d02203d04017e17e00009d03c07c08317d17d00009d03c06006717c17c00009d03207c08217b17b00009d03206e07417a17a00009d02906e07317917900009d02906006517817800009d01a03203517717700009d03106d07417617600009d03105205917517500009d02806d07317417400009d02006d07217317300009d02005205717217200009d01302802b17117100009d02705e06517017000009d02704504c16f16f00009d01f05e06416e16e00009d,
0x9f0170500561b61b600009f01704404a1b51b500009f0110500551b41b400009f0110440491b31b300009f01103903e1b21b200009f00806b06e1b11b100009f00803903c1b01b000009f00801701a1af1af00009e0590820851ae09e00009e04c0730761ad1ad00009e0400640671ac1ac00009e02b07e0811ab1ab00009e03306f0741aa1aa00009e02206f0721a91a900009e02203d0401a81a800009e0290600651a71a700009e03106d0741a61a600009e0310520591a51a500009e02806d0731a41a400009e02006d0721a31a300009e02005f0641a21a200009e01302802b1a11a100009e01f05e0641a01a000009e01805e06319f19f00009e01804504a19e19e00009e00d04504819d19d00009e04406b07619c19c00009e01e06b07219b19b00009e01e05005719a19a00009e01e03904019919900009e01704404a19819800009e01105005519719700009e01104404919619600009e01103903e19519500009e00806b06e19419400009e00803903c19319300009e00801701a,
0x3d1db1db0000a000b02e0331da1da0000a000405c05f1d91d90000a000402e0311d81d80000a00040100131d71d70000a00890a20811d61d60000a00890a207a1d51d50000a00890a205e1d41d40000a00890a20511d31d30000a00890a20271d21d20000a00890a205c1d11d10000a00890a20431d01d00000a00890a20381cf1cf0000a00890a202e1ce1ce0000a00890a20161cd1cd0000a00890a20101cc1cc0000a00890a200b1cb1cb0000a00890a20041ca1ca00009f03306f0741c91c900009f03106d0741c81c800009f0310520591c71c700009f02806d0731c61c600009f02805f0651c51c500009f02005f0641c41c400009f0130520551c31c300009f01302802b1c21c200009f02705e0651c11c100009f02704504c1c01c000009f01f05e0641bf1bf00009f01805e0631be1be00009f01804504a1bd1bd00009f00d0450481bc1bc00009f00d01f0221bb1bb00009f04406b0761ba1ba00009f01e06b0721b901e00009f01e0500571b805700009f01e0390401b71b7000,
0x8901604304a1ff1ff00008901602e0351fe1fe0000890100430491fd1fd00008901003803e1fc1fc00008900b0430481fb1fb00008900b03803d1fa03d00008900b02e0331f91f900008900405c05f1f81f800008900402e0311f71f70000890040100131f61f60000a00590820851f50a00000a004c0730761f41f40000a005507e0851f31f30000a002b07e0811f21f20000a002206f0721f11f10000a003c07c0831f01f00000a003c0600671ef1ef0000a003207c0821ee1ee0000a003206e0741ed1ed0000a00290600651ec1ec0000a002806d0731eb06d0000a001302802b1ea1ea0000a005107a0851e91e90000a002707a0811e81e80000a002705e0651e71e70000a001f05e0641e61e60000a001805e0631e51e50000a001804504a1e41e40000a000d07a07d1e31e30000a000d01f0221e21e20000a003805c0671e11e10000a001605c0631e01e00000a001602e0351df1df0000a00100430491de1de0000a001003803e1dd1dd0000a000b0430481dc1dc0000a000b038,
0x510562240180000a20170500562230170000a201704404a22204a0000a20110500552212210000a20110440492202200000a201103903e21f03e0000a200803903c21e0080000a200801701a21d21d0000a203805c06721c05c0000a201605c06321b0160000a201604304a21a21a0000a201602e0352192190000a20100430492182180000a201003803e2172170000a200405c05f21605f0000a200402e0312152150000a200401001321401300008905908208521305900008904006406721221200008905507e08521121100008902b07e08121021000008903c07c08320f20f00008903207c08220e20e00008902906006520d20d00008901a06006320c20c00008901302802b20b20b00008905107a08520a20a00008902707a08120920900008902705e06520820800008902704504c20720700008901f05e06420601f00008901805e06320520500008901805105620420400008900d07a07d20307d00008900d01f02220220200008903805c06720120100008901605c063200200,
0x1600b503c00016a0a90c80c61e322d0000920a608d00e1cd0d60dc0a71490000a40920a608d0a30a50a918919b1051cc1880d60ba15508c00008d09201621a06608e0000a609208d0a71f71f613512d01612d00008d0920a600e01621a01503b1fc0a70000a908d0a60f40f51db0a80001480a50a50001480a40a40001480a30a300009208d0a614814800008d0920920000a608d08d00016a0a90a900016a0a60a600008e0a70a808c0a30a40a516a16a00008d09208e1480930a314908e00009409504900000c22e22e0000aa0f40f219208100000e1211af22e0000c80cb1d908500008e0a70a808c0a30a40a516a08e0000a60a91cb0a200021501313505500004608405f22f0000a205507e08522f07e0000a202b07e08122e02b0000a202b04904c22d04c0000a203c07c08322c07c0000a203207c08222b0320000a202906006522a0290000a201a06006322901a0000a205107a08522807a0000a202707a0812272270000a202705e06522605e0000a202704504c2252250000a2018,
0xe40f20cb20e22c0d311919c1720b70b31b01720000a41480a31720830071b017200009208d0a60a31480a40a50dc0db0df0150161061de1d70f20eb22b1b000222a1730da0d320e22a0000b30b419d22a0001320b522b0000a90a608d0920a30a40a51cc1060f90ee0161dc08c0941440e20182111150df18b1730b50df00009208d0a60a30a916a22b01900e1240a203d01c1cc0ff0f908202d0361d018c0651df0ee04909409822500811001900008d0a616a0a40a90a50a30dc0db2100850df17317f0b30b40810650000a408d0a60a318a1b71051df0dc0db1320b50b71980820000a51761740c01320000a50a40a313201c01e01c0000a40a30920a908d0a60a51cd21a08e18900a04603b03621d18a1b70fb0b50bf1cc1de1d711d0f20eb1cb1da10d0830d90da0d317420f0dc22b0000a908d0a60a40a30a51730dc0dd1db20f22c0d411917219c0c30830000a50a40a31f20d903c04603b14e22720f0b602a0d407a05917211513419c1b70c322c0000920a60a30a41f71341401b7,
0xa50a40a90a608d09208218c21819813722c1bb12d1d81df1da0d516117f1730810b21980000a40a308d0921050ee19909422511012d00008d0a60d60d81df1e010622c0000a508d0a60a40a318a01e1051391df1b70d61bb19800009208d0a60a40a50a314003606618a1b70821f80d81bb1981610b51df1c41761050be1880820000a50c10b71761bb00016a0a90a609208d0a30a500a00e0a203d0821882171bb1980c30c10b71761750e30820000a608d0920a41480a31610ba1df0f00940491bb0f20021871bb0000a90920a61f71f900e22a0000a40a31b71b012b0190000a40a90a50d60d517317f0b41610000920a608d0a30a40a90a51cd1890d60d517317f0b403c0000a50a308d0a60920a90a41721ca1f71f611d13513401c1f81cd21a18914003c1b70d90b50bf22b1c41611710dc0e50be03d1cf17502a0ec0c401819c1151720000a309208d0a60a90191ce1f900e1211cd21a18921d04603b1721720000a30a516a0a609208d22a12d1cf1fc1061100f00151de1d7094201,
0x1bc0001bc19f0651bc0000a50a40a609208d0a301e1bc1cc1dd01c1350dc0db18901622b10218b0170751bc0000a51480a40a308d0920ff0ef19400705707507705c1bc00008d1480920a60a30a513403602d1cc1fd0ff0ef18e1940070021bc1381241fc18b0080dc06511a15a1c00c00650000920a308d0a616a18901621d07708611a1211b40ba1bc0651e10cb0e42111bc0000a40a309208d0a611210e18a19f0950ee1cc1d701c12a0f321d08300008d0920940490950f30950000920a61f71f613419f00008d09209509821d0081240950000a40a608d0920a30a503c01c22a08311211310e08218a13703619f1e00d81bb1b31ba1392171980ee0940df1920b50bf1761c00b11370001480a40a90a50020b91a01800be0df0000a90a40a50a309208d0d60d51611bb17f1731b31ba0b90bb0af13919219f2170ed19f00008d0a60a30a90a40a51d81df1da0d60d516108117f1730b20830000a40a311210e1990820000a608d0920f30ed1ca04919800017203c01c22a1981720000a3,
0x1d81da0f41d80000a30a50a40a90a609208d20c1ca0491d80960ee0f01130821d90d81bb1b51f922a1fe1210d516117f1731af0b21b500009208d0a30a513403602d2171241b50b50bf1761c00b11b50000a90a40a609208d0a30a50f70f30f40a81cb1da11310e08219b10420c1f713403602d21711f1621bb1ba1391b50b50bf1761c00b120c0000a609208d0a30a50d60d80cd0e31d10542041391ba0c30b71621620001480920a60a30a40a900e12118700800700211b03b19f1fe1ff13402d0e21880b91540d21bc0d80cd20c15f05420c0000a90a51bb1801c00c01bc0000a30d61611bb1b519f0001480a30a60920a408d0a519f13718a19b10410b1cc1d71dd19913401c12a0f31fe1870080dc0db00211b03b1bb22b1bd1370000a908d0a610310e1d71da0f41370000920a40a30a908d0a61ca19f0f418a1da10e19f0001721371720001371bc1370000a30a40a608d0920a50a90831d81df1ce1da0f70f31bc0940951f619f01c13501e1890160ff1021dd0180dc0db07522b1b7,
0x1af0020b91be1800be1be0000a30a509208d0a419f1bb0b518c1961761400660b10be2171bf11d19f00009208d0a40a30a90a514818b19511b03b13e0750ba18c2180571801350ae0c40b01c119f00008d0a60a30a40a90a51321611dd0db1f222b0da19517f0ba13200016a0a60a40a909208d0a50a31320a20f40491d70960d51bc17f17320200a0b20cc18c21819f17a1351950b00c21be1320001480a40a30a512122e00705707513218b19c1bb13200009208d0a60a90a40a50a31f71f922a1fe1211831bc1dd0dc0db1f20da17f1730b40b21af0830000a90a40a50a30d60d516117f1731af0b21bc00008d0920f00f50491830000a608d0920a30a40a90a510b18b1cf2170dc0db0151bb22b13205c1af0b211818317f0e20d50da1f31320000a50a90a608d0921480a40a318a19b10410b1991b51f71f922a1fe12120c03b1cf2170dc0db01522b05c1af11800719a0cd0000a308d0a618c19f1bb1dd0dc20c00009208d1340362181b50000a40a313710e1b518a1370000a908d0a6,
0x8d09221705c1351d800008d09209318b18b0001721d818b18b0000a30a40a51370cd1091031080831b501e18b18b00014816a09208d0a60a30a50a919f1ca0f50f40a81cb1dc0e21be04c18b2171bb17501c13512819c1961831f805c0081180cb0eb1f30cc20c0020b919d18b0000a30a50a41af17a0b50be1c420c0000a41480a311f13e14007504c2250571280eb00718704c00009208d0a30dc0ce18321817501c11d18b2040751be00008d0920a616a0a91400662171f81280cb0081e30eb18300018319f19f0000a608d16a0921be19f17514006600a0461cf2170080dc0ce01c11d2000cb0d81d51d70eb19f0000a308d0920a61d018c2180b70c30c101c13517520c0e42001750000a41480a308d0920a618b12411b03b13e0752182250571350071930eb1d70d60d820019f0001480920a30a408d0a60a519f1be1bb18b19512411b03b13e0751321d02182250571350070c42001931bf0e40eb0b02041d717a0cc1be00009208d0a31480a90a518c19614006600a21701c11d,
0x1bc0851cc1d70150f60a81d10db0cb1f20850000a40a51480a308d0921041031a90850f50a80db0dc15814d0ae0bc1b607507705c0850000a30a509208d0a60a916a0a40831041031a90850f50f60a80900ce14d1f11a71dc1720d305c1350660540df17a1531b31b21bb0d30000a40bb0b01a01530001480a30070df1b40df00008d0920a60a51480a30f31a711d11f05c05408607c11a1f60cc1530070df1b41a70000a40a314815102d02a18f0570020ae0bd1a71a700015105e1510000a609208d0a40a50a31ca1a300e1210b20b41af08500016a08d0a60a50f80902270ce08614d1510000a909216a08d0a60a50a40a315111210e1db1d811f13e14005e1350541cc0830f80902270ce0861ba1bb1ac1a80c40bb1b408300008d16a0920a61480a31ca1d908500e1210d81bc1ff0e22040cc0830070df1b40830000a30a40a51af1b108622716610c0b61a30830000a409208d0a60a50a90a31b51721b71d80f510b1ca1d71d900e1210d81511550b20b51af15100011f13e140225172,
0x541490df0cc22e19d1b40ae1a81120a721a0db03b01922b22a0000a908d0a60a41db0db17122b0b41a81a80000a908d0a61490dc1121db1490000920a908d0a60cb1350660541bb22c1f600e1491cd1120dc1db1bb0000a40a30df0cc19d1b31bb0c21ac1b21121721bb0000a90a50a309216a08d0a617617a1800b422e1ca1f60900cc0cc0000a40b00be1a019d00016a0a608d0921480a50a30161d101c00e12f0cb1ca1f605e00509022c11f0cc05c0f70d307f14e22719d0b619e0020af17a1b21530cb0000a50a31761531b21c20c019d0000b015319d1530000a30a50a41bb0b80c51b21761a00b02270000a40a30a501e1630361381ba14e0b80d30000d31041040000a30a40a508d0920a610401601c00e12f1ca00502b07f13801e1040000a90a609208d0a50a40a31350660541cc2181121db1d811f13e10400e1391ca01e0051382271040000920a608d0a31481cd0db16114c1b60ae1040000920a608d1f722a1fe1210161bc0151cc0d300016a08d0920a60d31f722a1fe121,
0xa701505421a21a0000a908522a1e20e60db21a18b05921122c0df1b321a0000920a908d0a61cd21a0d01121db21a0000920a608d0131cc00e0d51cd0db00009208d10f10521822a0000a90a609208d06622f0590e610f1051dc0130cf12120e0850000a91e21b20e60e600008d09201605f00e0a70000a90a608d0920e50e40a71dc1121db0d01cd01c00e12f0df05f0e60660e600008d0a61e01e70d91b20000a50a320a21111f0d217a19d1b31b20c11b30000920a908d0a60a50a31480e41dc1fd1120d21db17a0e019d14c1b40ae0e60000a90a608d0921480a30a50a71121db0d01cd01c00e12f05f0540df18b0590e014c2100ae0d21b417a19d0a70000a50a40a308613801e18b0000a914809208d0a60a50a40a31dc0cf0d10a705f0150540df17a19d1b40ae1790d91cd1e00e405908613801e0a70000920a608d00e0a71cd0d50a70000a608d0a909218b0aa1cb1da00c02f0260e610410400008510410400010410522a10400009208d1480a30a61bb1f722a1fe1210161bc015,
0x1671670000a51631630000a41601600000a415d15d0000a915b15b0000a515a15a0000a51581580000a41571570000a91561560000a90a51551550000a90a41541540000a914f14f00016a0ca0ca00016a0c90c900016a0c80c800016a0c70c700016a0c60c60001480ae14800014800700700014800200200008d0a30920a60a501c1391cc1882010b00d817a1b20000a908d0a621a0f60f81dc0cf0d11db1101b221a00008d0921b201605e12f1b20000920a30a508d0a60150541b210522a1cc1880660840b005917a0e40d61e01b20000a50a30a40a919b1e21151b21d30e41b20000a30a40920a608d0a90a504921a05f10d11001505419b1991db10c0af0b10d01a21cd0e618b18020a0e321a00016a0920a908d0a60aa08f1cb1da22d00c02f02600521a1ad0000a30a41480a50a608d0a909221a10910c1e21a91a30b20b422e05f0150540e61a00af1ac1121dc0cf0d117c17d0e40b81ad0ae0571b41b613819d2111770d521a0000a30bd0bb1b40e60000920a60cf0d21fd085000,
0x921cd1cd00008d0a60921cc1cc00008d0a90920a61cb1cb00008d0920a61ca1ca0000a51c91c90000a51c81c80000a51c61c60000a41c40a40000a41bf1bf0000a50a31ba1ba0000a30a40a501e01e0000a30a40570570000a30a41b71b70000a31b61b60000a31b41b40000a50a31b11b10000a31b01b00000a31af1af0000a51aa1aa0000a50a41a91a90000a51a61a60000a51a41a40000a50a41a31a30000a41a21a20000a50a319c19c0000a40a30a519b19b0000a30a419a19a0000a30a41991990000a31971970000a31961960000a31951950000a50a31941940000a31931930000a31921920000a30a518e18e0000a318d18d0000a318c18c0000a30a418a18a0000a31891890000a31881880000a31871870000a51851850000a91821820000a91811810000a50a91801800000a50a90a417f17f0000a40a917e17e0000a517a17a0000a51791790000a51741740000a50a41731730000a416e16e0000a916d16d0000a916c16c0000a40a916b16b0000a90a51681680000a90a4,
0x9208d22f22f00009208d09c09c00009208d09b09b00009208d09a09a00009208d09909900009208d09809800009208d09709700009208d09609600009208d09409400009208d0930930000a608d16a0910910000a608d16a0900900000a608d16a08f08f00008d09201601600009208d21921900008d09221821800008d09221721700009208d05f05f00008d09221521500008d0920130130000a907d0a90000a92022020000a60922012010000a60922002000000a60921ff1ff0000a60921fe1fe0000a60921fd1fd0000a60921fc1fc0000a60920a91fb1fb0000a60920a903d03d0000a60920a91f91f90000a60921f81f80000a60921f61f60000a91e31e30000a91e21e20000a608d1e11e10000a608d1e01e00000a608d1df1df0000a608d1de1de0000a608d1dd1dd0000a608d0a91dc1dc0000a608d0a91db1db0000a608d0a91da1da0000a608d1d91d90000a608d1d71d700008d0920a61d11d100008d0a60921d01d000008d0a60921cf1cf00008d0a60921ce1ce00008d0a6,
0xf408105e0ff10518a13812b01604a0860820af0b10bf1c81c602d1e40001cc1882210b00ba1181800d80d61e005e00005e16910c1191641871921281210970f81d01e412b18a1051cc1880d50d60ba17f1690000f90f20490a701301516400019b19410910f10510d0f21de1e40490d50d601317f01c1890b40bc1a41690000cf0d116905e18e19b19410910f1050fa19c1b204a0170750470191640b105e00010c1190a70161d10f212f0e418705e00f1011d305e00001505416910c1191ef1050f918a18712b1210970f804a18c12f12d2250c310119a1690001cc1882210b00fa11517a1ef0d81ef00019b1941050fa2211690001da22d05905900021a1171061191dc18e19b19c0cf0d110905901505408621818820a0660b00e420e16900a0b80c51c717c0c30590001b21cd04a08c1281640c10c217d01917c0b814003b0750e40590a404b05900017b1640b80c514003620f0a404616400009208d0490490000a322e0a30000a308108100016a09208d0a216a00009208d055055000,
0x1c217f17e22c0af0bf1fc1c61391d50000b40ba0bc1c21c20000491c51b11870f90fa05501305f01c13411711918a10901704a0750190af0b11a61c50001d50491c51b118708607f0fa05f11711919b10901704a0750190af0b11a61d50000f60f20f819411901608e01e1381d50001d51721720001720f40f208118719412800f12105e0ff01601e13802d0171151930af0bf1c617200008607f0160160000491c51b117207f1af1720001280970130f91c50001b118708607f0f90fa0131e913418a0fc1c50171001e81720e01b01cf0af0b110b1a617200007502a1b00af0b10bf1c51a50bd1800e50e32011c50001691d510d10d0001e418e19b19408607f10e10510d0f20fa19c1e80491e90e00131281af18218d1970750b00ba2011800e510d0001480c31a40b60b41821820001e40f90f20fa0491e901301c01512805f1b11af11311010010b1e80e01dd1cf07517218d1fe1480d90d617f0b40ba1a11e40001cd01704a0d007502a0191cf0af0bf11019011000018712800f121097,
0x16d0be0000ba16b05e0be0d00d91dd1f20f110919b05e00019520018a1bf1090be1f31800e50be0000d51952001bf0d80be18005e0001cc1881c205e0131210a31b11870ba0fa16b16d2210db0b607510003e1b00f10bf1a40db0000f40811cd0ba0d516b05e00000e12f0130f20ec0811932170bf0b51391c61c20001da0ee0f01db0d10d01dc10e18a19521718112f1381392091b10e000f20a20a0001ff1fe14018100001c1341fe19500005e0591c201c0151281af1b11870fa10d07501718d1001481810b00b11951a10f10b619b1ab1091ab0001690b60b41811810001a11720ba1801c50d00d61dd1690001b00af0b10bf1721cf0d01cd1c51001801a10ba10d0000f10f01a61720001cd2001000e50d81a41f310c1c50000131cc18800e1210a30b00ba1b11871800fa0d60d82212000771c20000ef0f91940590000f40f208118719412800f0ef05e05e00009414a0021d51d50000591d51d500010d1ce1721d51c50f60f20810f81df1871940d012800f12111905e08e12f2090d9,
0x2b0000f10f018e1ce11e13415d1ed00002b0fe0ff0ee0ef0f91ce1df18e19b0d01ed0cf22c0d516b0b91b407507700f0080a70ec0a70001fc1fd14022c0001ed1ee22c10f1fc08e1391ed0001cc1880b916b0d50d202b02b00020e02b00e13901303e0ec02b0001cd1fe1000f40131ab18a05710918402a02b21804602b0000361b51ff0d118419b19a0f110c0fa1f01ab0001090fc10e1ee18400001e18e0f121720e1811cd1fe0d110c1b51f00fa0fc19a20e00000e12f1380130f41df20e10e0f819a02b10120e0001b521820e12b20e0001da0ee0f01db0d10d01dc10e08218a1951882170b918116d16c00e12f1390b80c11c61800bf0e31841da0001691c11ab1da0ee0f01db2170d10d011f11b1201dc18101301e1b10f808213812b14e1ba0b80c11c81c80000591ab0db1ab00012811e1b11c100020a0591ab0db01c0151281b11871af0eb0fa0be1c10ba16b16910005e1690001cd0170d907502a1b015e0bf1690001971481a11001cd01702a15e1c10d90bd16b1c10000b60b4,
0x1ba1c00751ef1c00001ef2211021ef0001da0591f01da00010d1cc1881fe14011f1fb2200a90cf0d11df22f19b19a0fa1021f01e110c0d81920161680ba1f00000fc10f1f022f0000f111418e2210751df00003d03e0d10ec1fb0130960460a91fe00001c13513401e05707503d0d10d01fb1cd1fe0470f41871af0fa10d10d0000021c803d0d10d01fb0661df1da01c1fe1da00018803e0b90ec15b0130961da0000fe0ee1df1df00011f15b0b915907501e18e1340ef1881c80000571b41341590001d51591d50001c80070021591590001da1591590000a701c0151281fe0d022f0290d50d901a1ce13411d01e0571bf07502a2011b71cf15e0e40f10c01861590c511419c1590001cd1951fe1000f40fe01e05711d07515c1b70be0bf1a11a405e0f11181d81fe0000d00290d50d901a1ce13411d01e05707502a1cf2011b720715e2090f10ec0c022f15a1020e515922f0000ee0f01dd01a00016b0b20b91ed1cf02b1ce0ee1970fa10210101a0290f413f1a11b60bc02900013411d15d,
0x1c501918d0570fa1381b51b61140bf1930190000d81fb1400190360470bf01e1af07f0190000cf0d103d14007501e1ba1341cc1880b017a17b0d80d60c517717c0bf0d80001ef1c51fb0cf0d103d13e07501e1ba1341381cc1880b017a17b0d60b81cd1c60f40491c500014001906603604703d0af0b101e1870d007f0f20fa1af1971c50ba1801c50000571ef0361fb1ef0001481e91ef1fb14001903603d0c301e0d00e007f2041e90000cf0d103d1da1390860d92021341ef1ef0001ef2211940fa1ef00001e18e1341ef1da0001e90cf0d103d14007501e1ba1340c30c41cc18817c0d80b017a1e90001fb14001903604703d0c318a01e1870d00e007f0fa1cd1e91091e90001da0071480590d20d20001c001c13513411d18a01e2020a90d90d10d01fb1811cd2000190460f41090c305f1020e02040a01f304710e0d20d819620c0d20000e30e01850e000003d14013e0751fb0e40d50d91dd14c1111000170d90002002040e40e40001fe14013e11f1fb2200cf0d11df22f19b1990c3,
0x861fb18e0d10f11e11340000c70ca0c90a915b07f0b91401970fa1021011d11ec0840cf1fb1990000fe0ee2191400000c709414a1680001680070021c81c80000c71c809414a1c80000c70ca1401c80fe0ff03d1e00d01c80001680591401680000c714011f11d1fe1400000c60c90c70ca0a907f1401fb0cf0d10de03d20213e1341b52081df08622f1e11ba1991020c319a14000007f13801e07f0000c70940a91d416816800016807f13801e1680000c60c71401fb0de1682020f21340490131680000ca14006603d2000d01400000c60ca0c90c70d10de03d20213e1342081d21cc1880861001921cd0ba0d61681680000c70ca0fe0ff0f91e51d41870d006618b1e104a0f70490971d40000c60c90c90000c60c70c70000c60ca0ca0001040c80c61ad0c60001ad0931f91ad0001d516a1f90d21f90000d20940a914a00217d0d20001e90fe0ff0f919201618701e02d0361381fb04a1ba0cf0d117d0af0bf1c604909817d00008217d1931ee0b80c50f710f1a217d0001e90191e9000,
0x1cc1de01c10f10e1f221910010e0000c704b12b0a91b112011e1fe1670000c60ca0c70c90cf0d10de17817903d0c40bd17e1670b11c91201390750a913404b08610218c0e40171170d61001f20e400016805904e04e0000c60c70c90ca04e1481700c40bd16f16b0de04e0000ca0c70c60550a915b13410218d1971440bb03d16e04e0de1fb04e00005510218d19a14403d12004e18e1b11fb0f111c0cf22f2200550000ca0c70d10d01fb14404e2001fe01c1440000ca1d10550d11fb14405718d12b0fa1870550000ca03d1e111b0f00ec0550550000070021681991990001990b31990000ca0b30fe0ff0ef1e018e0d012003d0b30000ca1381d41d10b31fb0d103d1e111b0f00ec0550b30000ca0c914405718d12b0fa1011ec0cf16c0b20b918801c1b621d0bc0f41a10b30000c70c60c916b16d16c0d70b30c51de1f210f0f81a216c0000c70c610218d19a1970b916b0de0d71fb1de0471171130fc0321d40000c70c61341021970b916b0de0d71fb1cc04b11e01e1380000ca1d1084,
0x1dd1f210b10919b1dd0000c60d70d617f1f40000b40ba1a11a10000c90c70ca1882211cc0fa1021011ec1e70cf1f41e00f40131211870020b916c1010000ca0c90d00d61e12121f41141f40000c90c70ca0fe0ff1e01d10d00151e11c30171011141e708e1401400000c70c90c600e12f18b2102090d70d609417f0590b20070b91c31c30000ca0c90fa1021011ec1ec0000ca0ef0f12211e110221200016a0aa04e04e0000c70ca04b08401e21201f12004b0000ca1121131e11120001c804e04e00019904e18a04e0000c722f0940a907f18a18a0000c60ca0c71e61fb04b08418a2021d10d70ff10e18a0000c60ca0c70cf0d10de03d20204b18c1c90fe0ff2191e61051e60000ca0c90c70750861d110218d0171481001781e80c411718c18c0001b112a1880b01c90ba0810490131c90000c60c70591fe0cf0d10de03d1de1670e40550a913410218d19a07518e1b10f112a22f22022f0001480e40e40000c701e2021201de0000c60c71fb16718a01e10e0d720212011e1fe1fe0000c9,
0xfd0e01930c30d60000ca1940fd1dc19c0cf0d10c30c417c17c0000c70c61b61590ba1560b60ed0ee0ef10619b15500210315f16b21d2190e30de12822c1560000d61cc0b60000ed0ef1941060000c60d71561560000ca1591b40150d61d11060ef21919b1031590000c70c912f07f2092090000c71b60ba15616b1f417f0b60b02041cd0e30a81db1721560000c70ca0c901c0152002080d002a2011db13e0f10f021919b10910a1f21f40d61581480bc1b60d60000c90c70ca11722d19a20812f02a20001718d2210d00071281db18710b0fc19b10b00019a11c00f22119a0000c70c60c914000700219a1970fc0b916b0d71cc1f201c10821d19a0001871c10eb0960131400000c90ca0c714005402a00f1d120820d0ff1020940cf11d11d00011d0071871c10eb09601311d00019a19711d0ba0b91af1c11c211d0000c60c70ca11d1cc0d71f416b2000021c211d0000ca01c11d20010e1f411d0001401dd1400000c90ca10101c1280151d12001020d018d0170071481000f41af1a11f4,
0x1e15414019312b1ba0c30c10b71c712000012109609a09a00009a0eb09a0000ed0ef10618e19b11e10320b03c21d1f612111e0000ca0c90c600e12f1f820b0540d715420b0000c804e11d07f07f00018907f07f0000c90ca21005402a00f1d113e20d00e07f0cf1dc11711311610b0ed0990320ec11f07c07f0000c90c620801c00e12f07f2100d71541060130ec0eb1db1940d01d62100000c70070021b416b0b91540000c90ca0ef2210131181e00f61d61081571540e61d60000c60c713e0152080ef0f11881cc1db03e0d70d10d01201ff01e12b1400020b916b20800018e19b1202081cd1032170ec0960132080000c60ca0c70d01db1fc0ec0d71f40960e601316e1060022080000ca2000d02011db1200f118e13e0002090fd1891890000d613e0152080ef10c0b61881891cd1f40ba18900019b10f1091cd08c04a2190662080000c90c70ca1d12082001190d019b2011db10913e0f021913e0000c90c70ca05402a2080fd0000c71560071481060d622117c0f11db0d10d01dc204,
0x21d1d70eb21d0000c90c60ca0c71000f41ea1d90d710216b16e1970bb1970000ca1cc03c1bc0f42001d91022210771b10021aa1aa0000fe0f921d0fe0000c60c71cc1880d70b916b1aa0001aa09c09c0001c220b09c09c0000ca0fa11e14000718d0541f809611b0f20ec09c21709c0000ca16318d0151021d118d0000fd0fa0fa0001281211f61ca03c0f420b00001c20b0591c21c20000ca0fa18721d0070f418d1d91020fa0000c70ca0f90eb0fa1d72211bc0152050fa0001200fd1aa1aa0000b700e1211aa1aa0000c70ca0c60e20ed0eb1d91d70d71bc2052040151541882211af0ba11816b17f0b00e31aa1db0f01aa0000c718721d00700218d15f0e20ef10319b0e20000ca1630151d12001161bc1dc1d70e20a80e20000c61541cc0d71630000ca0c60c71ca1f80ec0eb0151db1f60e10d715410618719419303e2211181631390b712b15d1600af0b70001621ff1731610af0b71bd0b700001e12b1ba1620b71631630000ca0c611e09a1ca1f80ec0eb01505403e1cc11f1200d7,
0x1151922211611071e51920000c60c90c708f0f30fb1dc2210e11db0a811103c1d212f03c0000c608f0c70ca0980f20f31cb1dc00e0e10de0a81e204a03c0fb03b1cc2010151cc00008f18709809800008f1ca0490b50000c60c90c708f00a1cc0d71e020210212b2211fb2200e103d07513f1d210003c1241ca0f70b51240000c70c60ca12a01e2020700de1f81fb00a00a0000c708f09314c08f00007f14c14c00009c16a17205914c14c0000ca0c60c714c11c12a01e2020700de1f81fb00a14c0000c60c91cc1880d716b0020b01e01022210471fb2200e111211703d07513f1df1ba0b51ca12403c10014c14809e1a50b814c0000f40f208103c1930b50bf1241c60b50000ca1d90f40811e01611e00000ca0c60ff0ef0591d118e00707707005715412b0de1fb0590000ca21d01c1720ff0f90ef1d918e0ec1390081720000c61cc1880d716b0020b01871b10eb1392171b01720af1720000ca0c716b16e0bb16b0000c90ca0fe1aa21d1000f41ea1bc2000701b100700219721d00003c,
0x1d911b11a0a300e0ea02f1b01b11e30af0b10bf1a61741181070dd07e20008607e0000c708f14a0fd0021211210000c90c708f0c60ca1a90901ca1d912100e0ea1e31ff0e11db10a14b0d41d32041150dd06d1210000c708f09114b14b00008f0c71dc11601807a0461ff1bc0da1d71e21031ff0000c90c70ca08f0c822d2090050ea1d11e702610a1db0d10d01dc1cd1ff10f10c0661a91a32150b40a31a900008f11110a01810a00008f0941680020491680000ca0c608f0ff0c804e20911d0fd22d08c04901719b19410f10909b0fb1dc04a19c0130cf0d10de01504b1651660c504900010c0171cd1150d01db0170000c608f0c70ca0f60f804a0171cd1dc0d00cf0de1db04b1e211519417c19c0fb05712b1b51662190c508c16501508c0000ca0b51cc1f80ff0ff0001930f218710212400a0ff1f61e00ff0000fd0151f61e00ff1022211020000c608f0c90c71cb0fd0151f60d71e203c1871941920e11dc10f0f71e31930af1731600dd0e312b20420712f1930000c70ca08f1db0a8,
0x9316a0aa16a00000c16a16a00016809309300016800c00c0001680aa1cb2011680001212012010000c708f0c60ca0c905400f1d10ea22d1e30901f811b00e2012000e10dc1bc0da1dc17f1d71e21730fc1030b40b21912010000c908f0ca0c71c100700214f0b90b21b401c1280151b61d12000bc0ea22d1bc1710c90001c11501c100008f0c60ca0c90c70de14f0e615016e1700ea0d70bc22d1f60a31500000c60c708f0ca0c907e0c822d0050ea1d11e702608501321506611f0fb1e51091e20de0d71fd0de0000c608f0c70ca0d01fc0d71f41e20e610f0fb1dc1520cf0fb00008f0c711b11a00e1b01b10af0b10861a610c1cd2190d006608e20f08510f1e208500008f0c70c90ca0901ca]

def Θ0 : ∀ v, v < 24 → (Tm 0x8123).testBit v = true → v < 5 ∨ (7 ≤ v ∧ (0x8123 : Nat).testBit (v - 7) = true) := by decide
def Θ1 : ∀ v, v < 24 → (Rm 0x8123).testBit v = true → 5 ≤ v ∧ ¬ (7 ≤ v ∧ (0x8123 : Nat).testBit (v - 7) = true) := by decide
def ψ9 : Φ 0x8123 ε7 γ4 γ5 ε8 = true := by decide +kernel
def Γ0 : θ 12 12 4095 255 995 44 (υ ξ9 ε7 γ4 γ5 ε8) (ψ ε7 γ4 γ5 ε8) ν6 = true := by
  decide +kernel

-- params: depth 12 tokBits 12 tokMask 4095 perChunkM1 255 steps 1006 chainFuel 44 nfixed 1179
def ο0 : Nat := 0x1001116000000000000000000000000000000000000000000000000000000000000000c00000000000000000000000000000000000000000000000000000000000808880000ffffffffffffffffffffffffffffffffffb
def ε9 : List Nat := [0x7,0xb,0x13,0xd,0x15,0x19,0x182,0x400082,0x184,0x400084,0x504,0x20104,0x188,0x400088,0x508,0x20108,0x190,0x400090,0x510,0x20110]
def γ6 : List Nat := []
def γ7 : List Nat := [0xa82,0x8882,0x100882,0x18082,0x808082,0x110082,0x40602,0x22202,0x60202,0x1c02,0x80c02,0x5402,0x44402,0x804402,0xc0402,0x880402,0x3802,0x7002,0x203002,0x15002,0xe002,0x2a002,0x222002,0x54002,0xa8002,0x70002,0xe0002,0x2a0002,0x1c0002,0x380002,0xa80002,0xa84,0x8884,0x100884,0x18084,0x808084,0x110084,0x11104,0x201104,0xa00104,0x2a04,0x22204,0x402204,0x60204,0x440204,0x1c04,0x80c04,0x5404,0x44404,0x804404,0xc0404,0x3804,0x101804,0xa804,0x88804,0x180804,0x7004,0x15004,0xe004,0x406004,0x2a004,0x222004,0x602004,0x1c004,0x80c004,0x54004,0x444004,0xc04004,0xa8004,0x888004,0x70004,0x150004,0xe0004,0x2a0004,0x1c0004,0x540004,0x380004,0x700004,0x11108,0x201108,0xa00108,0xe08,0x40608,0x2a08,0x22208,0x402208,0x60208,0x440208,0x1c08,0x80c08,0x5408,0x44408,0x804408,0xc0408,0x880408,0x3808,0x101808,0xa808,0x88808,0x180808,0x7008,0x203008,0x15008,0x301008,0xe008,0x406008,0x2a008,0x222008,0x602008,0x1c008,0x80c008,0x444008,0xc04008,0x38008,0xa8008,0x70008,0x150008,0xe0008,0x2a0008,0x540008,0x380008,0x700008,0xe00008,0xe10,0x40610,0x2a10,0x402210,0x60210,0x440210,0x1c10,0x80c10,0x5410,0x44410,0x804410,0xc0410,0x880410,0x3810,0x101810,0xa810,0x88810,0x180810,0x7010,0x203010,0x15010,0x111010,0xe010,0x406010,0x2a010,0x222010,0x602010,0x1c010,0x80c010,0x54010,0x444010,0xc04010,0x38010,0xa8010,0x888010,0x70010,0x150010,0xe0010,0x2a0010,0x540010,0x380010,0x700010,0xe00010]
def η0 : List Nat := [0x9e,0x11e,0x21e,0x41e,0x1001e,0x2001e,0x40001e,0x40010e,0x420e,0x10040e,0x40040e,0x2080e,0x80080e,0x40100e,0x80100e,0x80200e,0x2400e,0x20400e,0x41000e,0x42000e,0x82000e,0x84000e,0x2116,0x4116,0x40116,0x100116,0x400116,0x800216,0x8416,0x10416,0x400416,0x4816,0x20816,0x40816,0x200816,0x401016,0x208016,0x410016,0x400906,0x42106,0x104106,0x408106,0x480106,0x801206,0x204206,0x208206,0x900206,0x12406,0x102406,0x108406,0x208406,0x408406,0x410406,0x120406,0x420406,0x24806,0x210806,0x410806,0x420806,0x820806,0x409006,0x421006,0x821006,0x841006,0x812006,0x842006,0x902006,0x91a,0x211a,0x411a,0x811a,0x4011a,0x8011a,0x10011a,0x40011a,0x121a,0x80201a,0x81001a,0x84001a,0x490a,0x4090a,0x40090a,0x4210a,0x8210a,0x10210a,0x8410a,0x10410a,0x4810a,0x10810a,0x40810a,0x48010a,0x920a,0x8120a,0x10420a,0x10820a,0x20820a,0x1240a,0x10240a,0x10840a,0x21040a,0x12040a,0x42040a,0x2480a,0x21080a,0x41080a,0x81080a,0x42080a,0x82080a,0x84080a,0x4900a,0x40900a,0x42100a,0x82100a,0x84100a,0x48100a,0x81200a,0x84200a,0x24800a,0x92000a,0x4912,0x40912,0x400912,0x42112,0x82112,0x102112,0x84112,0x104112,0x48112,0x108112,0x408112,0x480112,0x9212,0x81212,0x104212,0x204212,0x108212,0x208212,0x90212,0x210212,0x900212,0x12412,0x208412,0x410412,0x204812,0x210812,0x410812,0x810812,0x820812,0x812012,0x842012,0x49c,0x109c,0x209c,0x409c,0x2009c,0x4009c,0x8009c,0x20009c,0x1021c,0x10021c,0x10041c,0x1081c,0x80201c,0x248c,0x2048c,0x20048c,0x2108c,0x4108c,0x8108c,0x4208c,0x8208c,0x2408c,0x8408c,0x20408c,0x24008c,0x920c,0x80120c,0x10420c,0x20420c,0x10820c,0x20820c,0x90020c,0x1240c,0x10240c,0x10840c,0x20840c,0x40840c,0x41040c,0x12040c,0x42040c,0x2480c,0x21080c,0x81080c,0x42080c,0x82080c,0x84080c,0x4900c,0x40900c,0x42100c,0x84100c,0x48100c,0x9200c,0x81200c,0x84200c,0x90200c,0x92000c,0x2494,0x20494,0x200494,0x21094,0x41094,0x81094,0x42094,0x82094,0x24094,0x84094,0x204094,0x240094,0x4914,0x40914,0x42114,0x82114,0x102114,0x84114,0x104114,0x48114,0x108114,0x9214,0x81214,0x104214,0x204214,0x108214,0x208214,0x90214,0x810214,0x900214,0x102414,0x208414,0x408414,0x410414,0x210814,0x810814,0x820814,0x240814,0x49014,0x409014,0x812014,0x842014,0x902014,0x920014,0x2498,0x20498,0x200498,0x41098,0x81098,0x42098,0x82098,0x24098,0x84098,0x204098,0x240098,0x4918,0x40918,0x42118,0x82118,0x102118,0x84118,0x104118,0x48118,0x108118,0x9218,0x81218,0x801218,0x84218,0x104218,0x204218,0x208218,0x90218,0x210218,0x810218,0x900218,0x210818,0x810818,0x49018,0x842018]
def ν7 : List Nat := [
0xc80c800004c0650670c70c700004104c04d0c60c60000360400410c50c500003504a04c0c40c400002b03e0400c30c30000330610650c20c20000220330350c10c100001b0220230c00c000001a02902b0bf0bf0000140600610be0be00001401a01b0bd0bd00000e0130140bc0bc00004507b0840bb0bb00003a04504d0ba0ba00001807b07f0b90b900001803a03e0b80b800000d01801a0b70b70000090450460b60b600000900d00e0b50b500002f0390410b40b400001102f0330b30b300000503903a0b20b200002404e0570b10b100001c0780800b00b000001c02402c0af0af00000604e0520ae0ae00000601c0200ad0ad0000020060080ac0ac00002e0ab02e0000040aa0040000690a90a90000010a80a800002e0a70a70000040a60a60000690a50a50000010a40a400002e0a30a30000040a20a20000690a10a10000010a00a000006909f09f00000109e09e00008a08b09d09d00008908b09c08900008908a09b09b00008808b09a09a00008808a099099000088089098098,
0x360400410f20f200004a0800840f10f100003504a04c0f00f000007007f0870ef0ef00003e0700740ee0ee00002b03e0400ed0ed00002307f0800ec0ec00002302b02c0eb0eb00006106f0770ea0ea0000330610650e90e90000220330350e80e800001b06f0700e70e700001b0220230e60e600001a02902b0e50e500001401a01b0e40e400004605205a0e30e300002004604a0e20e20000130200220e10e100000e0520530e00e000000e0130140df0df00003a04504d0de0de00001807b07f0dd0dd00001803a03e0dc0dc00000d01801a0db0db0000090450460da0da00000900d00e0d90d900003906b0740d80d800002f0390410d70d700001106b06f0d60d600001102f0330d50d50000080110130d40d400005c0790860d30d300000b05c0600d20d200000b0250290d10d100002404e0570d004e00001c0780800cf07800001c02402c0ce0ce00000604e0520cd00600000601c0200cc0cc0000020060080cb0020000670840860ca0ca00005a0670680c90c900004d05905a,
0x3503611d11d00007007f08711c11c00003e07007411b11b00002307f08011a11a00002302b02c11911900006106f07711811800003306106511711700002203303511611600001b06f07011511500001b02202311411400005306006811311300001a02902b11211200001406006111111100001401a01b11011000004605205a10f10f00002004604a10e10e00001302002210d10d00000e05205310c10c00000e01301410b10b00004507b08410a10a00003a04504d10910900001807b07f10810800001803a03e10710700000d01801a10610600000904504610510500000900d00e10410400003906b07410310300002f03904110210200001106b06f10110100001102f0331001000000080110130ff0ff00000503903a0fe0fe0000050080090fd0fd00005c0790860fc0fc00000b05c0600fb0fb00000b0250290fa0250000680760770f90f900005a0670680f80f80000590740760f70f700004d05905a0f60f600004c0650670f50f500004104c04d0f40f40000400570590f30f3,
0x14803500002c03503614702c00007007f08714607f00003e07007414514500002b03e04014402b00002307f08014314300002302b02c14214200006106f07714106f00003306106514014000002203303513f13f00001b06f07013e01b00001b02202313d13d00002905305713c05300001a02902b13b13b00001406006113a01400001401a01b13913900004605205a13804600002004604a13713700001302002213613600000e05205313500e00000e01301413413400004507b08413304500003a04504d13203a00001807b07f13101800001803a03e13013000000d01801a12f00d00000904504612e00900000900d00e12d12d00003906b07412c12c00002f03904112b12b00001106b06f12a12a00000801101312912900000503903a12812800000500800912712700007708608712612600006807607712512500005a06706812412400005907407612312300004c06506712212200004104c04d12112100004005705912012000003604004111f11f00003504a04c11e11e00002c,
0x16c16c00009809a08904f16b16b00009809a08903816a16a00009809a08901616916900009809a08901016816800009809909b08316716700009809909b08216616600009809909b07316516500009809909b07216416400009809909b06216316300009809909b03416216200009809909b07e16116100009809909b07d16016000009809909b06e15f15f00009809909b07c15e15e00009809909b03115d15d00009809909b06c15c15c00009809909b05115b15b00009809909b01715a15a00009809909b06a15915900009809909a09b08909d15815800009809909a09b08909d15715700009809909a09b08909d15615600009809909a09b08909d15515500009809909a09b08909d15415400009809909a09b08909d15315300009809909a09b08909d15215200007708608715108600006807607715007600005a06706814f14f00005907407614e07400004c06506714d06500004104c04d14c04d00004005705914b14b00003604004114a14a00004a08008414908400003504a04c,
0x9803207d08219019000009803206e07318f18f00009802106e07118e18e00009803107c08218d18d00009803106d07318c18c00009802806d07218b18b00009802805f06418a18a00009801903103418918900009803006c07318818800009803005105818718700009802706c07218618600009801f06c07118518500009801f05e06318418400009801f05105618318300009801205105418218200009801202702a18118100009805007a08518018000009801e05d06317f17f00009801705d06217e17e00009800c07a07d17d17d00009804306a07517c17c00009801d06a07117b17b00009801604f05517a17a00009801003803d17917900009800706a06d17817800009809a08907217717700009809a08906317617600009809a08906e17517500009809a08905f17417400009809a08903b17317300009809a08903117217200009809a08901917117100009809a08906c17017000009809a08902716f16f00009809a08901f16e16e00009809a08907a16d16d00009809a08906a,
0x641b51b500009901f0510561b41b40000990120510541b31b300009901202702a1b21b200009901e05d0631b11b100009901e0500561b01b00000990170500551af1af00009900c0440471ae1ae00009900c01e0211ad1ad00009904306a0751ac1ac00009901d06a0711ab1ab00009901d04f0561aa1aa00009901d03803f1a91a900009901604f0551a81a80000990160430491a71a700009901004f0541a61a60000990100430481a51a500009901003803d1a41a400009900706a06d1a31a300009900703803b1a21a20000990070160191a11a100009909a09d0831a01a000009909a09d08119f19f00009909a09d07e19e19e00009909a09d00c19d19d00009909a09d06a19c19c00009909a09d04f19b19b00009909a09d04319a19a00009909a09d03819919900009909a09d01d19819800009909a09d01619719700009909a09d01019619600009909a09d00719519500009805407e08519419400009803d07e08319319300009802a07e08119219200009803c07d083191191000,
0x9a01e0500561d91d900009a01705d0621d81d800009a0170500551d71d700009a00c0440471d61d600009a00c01e0211d51d500009a04306a0751d41d400009a01d06a0711d31d300009a01d04f0561d21d200009a01d03803f1d11d100009a01604f0551d01d000009a0160430491cf1cf00009a01004f0541ce1ce00009a0100430481cd1cd00009a01003803d1cc1cc00009a00706a06d1cb1cb00009a00703803b1ca1ca00009a0070160191c91c90000990580820851c809900009903f0630661c71c700009903d07e0831c61c600009902a07e0811c51c500009904706e0751c41c400009903c07d0831c31c300009903207d0821c21c200009903206e0731c11c100009902106e0711c01c000009902103c03f1bf1bf00009903b07c0831be1be00009903107c0821bd1bd00009903106d0731bc1bc00009902807c0811bb1bb00009902806d0721ba1ba00009902805f0641b91b90000990190310341b81b800009903006c0731b71b70000990300510581b61b600009902705e,
0x420491fe1fe00009b01502d0341fd1fd00009b00f0420481fc1fc00009b00f03703d1fb1fb00009b00a0420471fa1fa00009b00a03703c1f91f900009b00a02d0321f81f800009b00305b05e1f71f700009b00302d0301f61f600009b00300f0121f51f500009b08909d07e1f41f400009b08909d0281f31f300009b08909d0511f21f200009b08909d0501f11f100009b08909d0261f01f000009b08909d05b1ef1ef00009b08909d0421ee1ee00009b08909d0371ed1ed00009b08909d02d1ec1ec00009b08909d0151eb1eb00009b08909d00f1ea1ea00009b08909d00a1e91e900009b08909d0031e81e800009a03d07e0831e709a00009a02a07e0811e61e600009a03107c0821e51e500009a02807c0811e41e400009a02806d0721e31e300009a02805f0641e21e200009a01905f0621e11e100009a02706c0721e01e000009a01f05e0631df1df00009a01202702a1de1de00009a05007a0851dd1dd00009a02605d0641dc1dc00009a02604404b1db1db00009a01e05d0631da1da,
0x22300008900305b05e22222200008900302d03022122100008900300f01222022000009b05808208521f09b00009b05407e08521e21e00009b03d07e08321d21d00009b02a07e08121c21c00009b02a04804b21b21b00009b04706e07521a07500009b03c07d08321921900009b03206e07321807300009b02106e07121721700009b02103c03f21621600009b03b07c08321521500009b03107c08221421400009b03106d07321321300009b02807c08121221200009b02805f06421121100009b01903103421021000009b03006c07320f20f00009b03005105820e20e00009b02706c07220d20d00009b01f06c07120c20c00009b01f05e06320b20b00009b01f05105620a20a00009b01205105420920900009b01202702a20820800009b05007a08520720700009b01e05d06320620600009b01e05005620520500009b01705d06220420400009b01705005520320300009b00c07a07d20220200009b00c01e02120120100009b03705b06620020000009b01505b0621ff1ff00009b015,
0x2106e07124707100008902103c03f24624600008903b05f06624524500008903107c08224424400008902807c08124324300008902805f06424224200008902706c07224124100008901f06c07124024000008901f05e06323f23f00008901205105423e23e00008905007a08523d23d00008902607a08123c23c00008902604404b23b23b00008901e05d06323a23a00008901e05005623923900008901705d06223823800008901705005523723700008900c04404723623600008900c01e02123523500008901d04f05623423400008901d03803f23323300008901604f05523223200008901604304923123100008901004f05423023000008901004304822f22f00008901003803d22e22e00008900703803b22d22d00008900701601922c22c00008903705b06622b22b00008901505b06222a22a00008901504204922922900008901502d03422822800008900f04204822722700008900f03703d22622600008900a04204722522500008900a03703c22422400008900a02d032223,
0x26c07c00009d02805f06426b06400009d05007a08526a07a00009d02607a08126926900009d02605d06426805d00009d02604404b26726700009d01e05d06326601e00009d01705d06226501700009d01705005526405500009d01704404926304900009d00c07a07d26207d00009d00c04404726126100009d00c01e02126026000009d01d04f05625f01d00009d01d03803f25e03800009d01604f05525d01600009d01604304925c25c00009d01004f05425b25b00009d01004304825a25a00009d01003803d25925900009d00703803b25803b00009d00701601925701900009d03705b06625605b00009d01505b06225501500009d01504204925425400009d01502d03425325300009d00f04204825225200009d00f03703d25125100009d00a04204725025000009d00a03703c24f24f00009d00305b05e24e05e00009d00302d03024d24d00009d00300f01224c01200008905808208524b05800008905407e08524a24a00008903d07e08324924900008902a07e081248248000089,
0x1580000a40a60a70910a00a108c09e09f02e15809d1780cc00600217b0af0b01791790001e117c0f50da0f415c1691cf0b80c00b716a1791cd12c0df23a15f13f0252531c511017900004508423f1690000c41b71bc0ba26d20c10e10d1690f50f416a12c07423a16b0840c92542521191361c51e10c01e100016910c0832090df1690000751c10b71691c90e51641192532540350462341690000d90da08321707510e26d0000250fb10b16405e1c50f20450c016a1c912c12d2360830000ad0ac17b08d0f017c0b615c08e09d00020f1651c42131780ad0ac17b08d08e0ce0780b50b617c1c00de02510b10c16421c09b0c50e60f816a23812c15800008c09f09e0a10a00cc0da17b17c0c41c40001c01c410e1c00000a70a60a400402e24d02e00019c0910a108c15809f19c0000a70a60a40910a20a31f609100015909009209315209e09f19c19c0000a00a108c09e09f15915900007f08603d26e00009201503d00009d03d07e08326e07e00009d02103c03f26d03c00009d02807c081,
0x3f0001f51ea1041341e926d00026d1eb2281c11c516111d1120ea2171c100010010d11710b09420201e2170d408413f0d80f91941cd1930c81c100026d10010d10b2022170d40ee0f91942161930c81211ac26d0001c516111d0e715c21710426d0001ef22a16911712225a1ac25c1ee12a0e326d23a1360210af0b00ad0c41c90c01c511f1121a40830c81870210001c10b61c90b70211f51061070830210000e70df18e0210001831840c91c10000b60ba0bb1c91c30b70830000d41f51061072501fb1340d80ed0731ab18511d0b60ba0bb1641c91c30bf26d0000af0b00ad1861c90b70b81c30730001ec1f60731101ef22a1690ee0ef22b12c07414a0f50b01581660f50001ab1e10ae1a31050fd25c2671190f50001d219b13f12425a25c1141e10000d30d20f91f809b10611303d1100001ef22a1240ee19b1ed0741760001651581ab1850731a30ae0b50b618e1ac0d21091ef1691241cf19b0b807419907300010410510d0731ac0d20df0c71ea17613f0730000ad0c41a31ac105,
0x11f1ab21d0730ee0e00001ec1f80d10d222204525426110712d24202c14a03811910d21c24200003f1ef22222a0450ec1ee1221f621410503f0000f50e20e103f1ef22222a0450ec1ee2271221241f609b1050e02251f81341060192250000d203f1f61f811010610416503d0191a31581111130ae0ac1ea1a612a1360c21da03f0001601ab0ad1a302110010b0941fa1051e809503f0001f51fc10502100009011e1161fc1600000f50210d30d21600f500003f1ab11e1161ac1601600001600ae0b61831850f91600001a30281600b90ca1850ea0f926d1f51831040fd0b10c82021e21ca0d814a1fb2211070452541600001600b70bd0bf1c116000018e1600ea1041f51600000af0b00ad1a303f03f00003f0280c00b70b81901600c410b1ac1c612103f0001971c902826d0ea0d426c1061e820c04512d12711e25a23522313f0280001e920213412d0fd01226c00010010d11710b09420201e1e90d413612d2200280001c10c00c11c91880ea26d10010d11710b09401e1e912d220136,
0xf90f722a1690e70ef2541f521510717600009b0281761211091f602800010510e1f61f51220ea20b0280001a30ad0ae1ab17611e0d321417600003f1a32130ad11e1ab09b00010510e20c03f00009b0e61eb22822a0d30d20ea03f1a61e81f615c04511012211e12110f05b12c07409501d0ff13f25b1a60001ac0e00b618c0c40c71ab11625a12a13f0951da1020b31a41100001061071050fd1f81ac0940e019917111d1ab0b00ad15818d1a60001a40bc0bd25a1c91340f50000ba0c61880e000004d14a2671710001a32140ad1ab11e1161ac0b615c1881061070c615f1a40bc03f00003f0f11f509b1a32140ad0ae0ac1ab11e11611d1ac1ea21c0b612a0eb22822a13f0f81da1870c709b0001e81f51f61000940951f50001051040fd1ac0942420e00d21e920217122022113413f09b10711f03d1eb1170eb21c09b0000832190d81881580c71df09b00004512d2541070832190d818815f1580c61ab11611d1a421c0bc0bd0eb1711710001ef22222a1170450eb1ea21c26113411d,
0xc40c11eb1a511518d00017419a0450841691e82210d30d204d18d18516e1690000b00ad18d15e0c11040fd1a51f809410d11701e18d00016e1d118e11511b1060b80b525124f1c913416e0000e02420b618c0c40c716e11511b1991a412c0b31da1d80840b725a18e1360d21741740001851880c424200019c0a907f08617917900017915909015209309e09f1530a20a32421790002252422420001a60281ac1760e02422420002421a30ad0b61852420002421e81f615c20c04511d0b610d11025a20d18c12a0d10c409518e2231020f52420001040fd0942420b60bb18c1580c71ab10d16e1071c31a40b70b31d824200019725c0b716918e0d216e00018518815824200017624217600016e26d1f51040fd0942422420002420d30d22021f90d82420001ef22a0ef0ee21d2421172420000ea0e722a26d00016e1e81f610209409516e0001071040fd03d1eb25c0940e70ef0ee0450841692422210d20f911704d26d16e1730ba0c80c618716e0000ad0b616e16e0001a30ad0ae0b6183,
0xc81872450000040951041950971720000041e924f0d10d210209407d09510810a2500091951ca1f026010d1ea0e40df1ff1261ac0e00ba0c60c81871720f70652452600001420f50351ec11f1f00d80d62261f00000fe1021f610200000407d09510810a2500090351ca1ec0e011f1a71560c30f50000ad0ae0ac0f510211f0941540950d81731d519d14213d1041f30df1ea1161ab1aa1231730000b50bc1861880c51d11cc13d17300024f03b10b0f52591d301b0f50001cb20d00d01b24f25110b20d0002281c90ee0b80c318620d00009200d13d24f25110b0f50000d10ed22322800d1a60000af0b01e402800004d02c0381590000a01591530a50a80930a80001a21a90ad1760000c60b41db2250000a00900a30a21f61f81061d800003d1eb1221241f60161090741991ed0c50ee0ed18617400015e1a519a0c217415e0000a50920e00c71742541ee25a11b0f112a1a41a90b31191da13f2280e60eb21c15e0000450841df1740000a511511803d16e0000a50920af0ad18b18c0eb,
0x20400011e11425a1c10000e018c1a20d40e10df10410520125a10d2010001541db0d60d40c418c16f00009b1ed1991171160d50af0ad2251de0b20ba1db0d500016f1de1880ed0c00d80ea1892060e11de0001ab1150d50b20b41880ee0ea1ff0d50002601540d50d500008c0a809e0a80001521e822009e09f0d50d60d415322103502c05d1901990e01cd1db0c20b118c1c11d40d500010911f26719000005b05d11f05d0000760651ce0bc18e09b1171162601ab0c218f1151ff0d21c100025925210909b0001001161b12600000e40e618e18e0000a40a60a70910920121550a00a108c02e20f09f10111511816c26e05e14507623e0ad0ae0ac0b617b16b08d17c0780f80f62492040e62490001780cc00600217b2341f223e0af0b01420df1e60c00c11b810c10d20123e0002601721022511010ff1a31720000a40a60a709120f0a008c08d1541031012510fe0001861880c50f50000b80c31860040000040941721720000ba0c815b1f00000040fd1061a11951fd0b800911e19a0c6,
0xac16f16f0000e00ba0c80c60ea1872000f726c0000af0b00ad2251a31011962520c010a1bd2040811d41cf1450810000e00ba0ea0e70d61e020020608100009426b1e82210d522003814a0b20b200009505f26c26b08110410526104912d1081151791ab1580b00ad1e502c14a03826b00000d13024f05f10405f00003b09705f00026c08110410526104912d1081151791ab0ad02826b0000971950190ad1151ab0810001962521050971950190ad0ac0bc1061ad26c00012211725a2040001e822113f03502c2201900d50d50000d51de0b20d50000b212211725a0b20002040b20ac1540d61a90e01c11db0b200011e11625a1de0000e00c31d41cf1451c100020116f1540d60d40e018c1db0c50b200016f0b21880ea0e70d62002060f71e01870b116f0001450742292370f62060001a21a910510d25a2010000b40b31a21a919610d16f0000af0b00ad16f2042040002040c40c11cd2040002041882010b219a1a21052040000ea0e70d62042001061081c11de2060b20e11c31890b7,
0x741ec1ef1e10850001141151ab1a30ad2270001ea22022722613012810a1141151ab1a30ad10a00025c01910910a0972151010e319c17924a07410a0000e02610ec0eb0850502202270e20261021090940970491951300180ad1d12481420260001991761301de25c21410a02600010710817611411921c0850000500ad0ae26a1d31d11d207405000013d13601926a0001951a21291361021091ee0490e201b18b1d30af0500001112421021091070b609404919509722013d01b2402610000e40e70e61f81042122420b61a10b718e18f0c41db0001cd1d41451cf0c00bd18e2120000e02421a20b61110001d81141190d10d21ea2520df10e21121100011125919625214a12b10a1240811d417e1a20ad0b60bc1700ea0e70d61fd1061d81191c30d10df2120ca23b1840f117e0000e00ba0c80c60ea0e70d61e00991fd0c30ca1d817e0df0ac15d17e0001111141f81fd0e411100014507401625b1140810001760811ab10125216f12425b1aa0740c81d416f00026c1d41451cf0c31db,
0x6f1d213f2280851f526d18e0ca0000501d313f13d2280ca0001ea2591962610991a21760ad0ac0bc1de2111ec1f61d812b17e1060d20df1d61301c32140b62290ca0f11841c30002062041251ec1d825b14a12b0d10d20df0742141d40e00c60c80d615d09923b0ad0ac0ca0f117f09900026c1d414512c1cf2280b80c314a2251880ea0d62002062060001de2112110000e70e62121112610001e11e822110604d25103b24f1341590001590ad1d321510624a0ee0501e10352210500001d40261110e60500001e81f51e10e70e61d41112150001951a21591fb24a0e71060e01e81d40091590000ee0ed0e01d41e11372212411d31590af0b01191bb1590000901f91fb0e424a00006f24a0af0b00ad1bb19511913613403c1e90740d201d1ef12503c0000851951a213613419824f1e91190740d10d20e421c1d22220ef0c80090041cf24a0000ae0850e70e618e1850b50850001fb0ee0ed0851e122122213f0d319821c11908500000903a03b1e100002619a1cf00417608519911e0d3,
0xe70b518515900009f09e01b12a26a0190ca13425417e1091211f617e0001d90741d51ed1990b50ee0ed0f517e00018e0e718e0001370461d90ca0001e80950950002270ca22700017e19c1a30ad0ae0ac1ab11a0ca0ca0000ca1021070941e80950ca0001591240ca06f01b12a1130ca00008507403b05b13613424f1d51061130b50bc1b31130000851d922813f08500025925a08121112412400011b11c15917e17e0002061ea2591c32610991761de1192111ec1f61d814a17e0d10df12d1f317e0000ca2062060002061ed03b13613403824f1061f611e1ee19a0f60c60ba0c818720600018414a12b14013f03c20620600020601b1301d42220e00c60ba0c80f918720600022922a0d30d20f81d82061f521e1061251e91341950640ad11919820600026d2060e012219a20600005014503c1f526d0e01c11cf2250b818803c00010603c03c00022113022805007406f0851951342230e41f510603c1840000ad0ae0851d01f50b826d0e61850850001a21991a40ad0ae0bc0ca145074,
0x9f09e26a06f1d310a00001516e1251fb01610904625c17e00013613d1c91d90000e60e71850e200009f09e0ae0ac1591f510a17e1041050fd0940e20b50bc1821601d319806f10d1d91a516000009e13f13d1ec22116019d1972540bf03a1810d12231fa0140f822b16000009109f09e10724a10d1151ab19d00009f09e0ee0ed0f60f51861600bf1a919710716000009f1ce1ad1ae1fc0b619d1341390141d913f1ec22111d1830ee0ed1850ec0e221c2441080452540e20001fb10725408403a22b0d30f82441830e218300009f09e1d31d91da0740c71881870ee0f922b1d900009f09e22726a17e1d317e00009f09e1ea2201131ce22710a1e100903a10201922609400d0ed1d50351ec22317310a00009f09e10a0ee02619a1091d603b01913010a00012d1271d61d600009f09e22610a1301280ef01902612d1d610a0001040ff10d1ad1ce00009f09e0b50bc1ce1130ee0ef22607413003a19c10a11510525411300009f09e1850eb1810f50bf1cc07413019c19711511300018e0e6,
0xe61ce00009a1e602b1ce0000e21d322014312d13017218300014507f17e09a0e222012d17219d0000e70ee22617e0000e21981ea10d1ad0000af0b00c009a1e619600413b10b0d11e909a0001951ad1820e40e60e70e20af0b00c019610109409509722118124014507f1cc1e600413b0ed22418100002c1431e61810001f518218200026a12913401b1d30af0b00c010a1f51111ad0d11811920b80ef1a22401020971ad0002230710ee0ef22419313014a0b81e01ad0000ec0eb1921110000e40e60e707110a0000191971eb1601a321521500010a1e81f61f51270090e209525c0c010210112221519603d06f21500011126a12913419d17e14006f2212230090970d11d41021011ad10a10a0000af0c01810ba1a41ad00001517e1250ee0ed0160040461a225c10917e0000e40e60e70e22232350710af1400d401518b1250ed01622407419d00009f09e1820e60e20e70c019616e10109409722106525c1cd10911111100018e0e20b70e20001ea2201011270971820000ad160160000,
0x1ca0461430001db1e90650d222220100013001800d17217200001b13913d1cb1d31291810091d40c41891db1f50d40e10df2352400001041052501db0001e82211041401e92220d21810001601ce1ce0001811a11ce1ce0001ce01b13913d1cb10a1f51041051e92500d20092222211401ce0001111db14507f17e1ce1e82201041050fd0e41a70941e91fa0c40e018c1ca1990d40e300e1231f11ce0001cb1db17e24012d0181721db0001e82201040fd0e40e60941f82400d52400001301e82212200fd12b04d0e60e71db2400d51db0001111cb1d31421371431d42011301e82212200fd12b1db0d511100017e1ce2410e01e80d12011041050fd1f811f26709420100014507f17e1ce1e82201041050fd0e41a70941f80e00d51d111100000d1721ce00018109a1810001ce1cb01b14507f1ca17e09a0b80041850eb09a0001ce13413601b10a1d31f50af0b00c01041051111e92500d10091922400ef1ce00019d1830af0b00c01ce1ce0001ce0e717e2201301ce0001ce143018220240,
0x1721e82211900bd0c01e00d20ea18f1a21a20001b90c31a210210911f0940d51711d11a20001ff2222040651e000018f18c0df1f10000b30c21b913704d0651d11df0b81b90002041de2601b91981b109b11f14212b16f1b90001961181011161ff0940d501e0ea0651cd1900e002b1cc19000026a01b1391291d30af0b00c005d2211402220d30d21611750ea0f91942030b80c81e01d402b0462241bb0d81231f11290001a21931230d82032030001701750b717500003805b11d1261bb1bb0001021011a20b81701e00ea02b16105b1261610001300091d405d09710219924f1ed0380e02450f705d0000951021011990380b811d1b205d00005d01b13913d1cb1d31811290090c01301db1d409510210119924f0b80c810c1b31b30001721e82212201041050fd2011fe09413b19004d06514322205d0d30ea0f81251261182071960d40bd18c1ae0b305d0001de1900b21900001a12401721e82212201041050fd1a709420113b1431de1900b21a700004d06522205d0ea1251180e025b,
0x2201050fd1041e01ac1fe0940d52010d30d20ea0f80e015f1cc1ca1a70bd0c100e18923d0d415f0000ad0ae0ac1ab1de11e1161ac1fe1ea2510b61020941540ca0d60d40e01851a70f10352440d60001ce1fd16f1ce0001b30ad0ae0ac1e90181b11a21a807c1231e822122003b02b04d12b1de0b216f16f00001b13d1d31e900019013001800d26a0940951041e907d0d21261ff01800010210125926a0000940950950001e82212201041050fd1901e00940d50bc0ea1a71ae0e019000026a1a207c1e82211e00d21b11b10001b12201b10001900bc0ea18f0c21df2041de2601981aa1b109b14212312b16f1b10000650351a71df0b81df00013001800d03b10212311f0941aa19b1de11614f1960bc1d514207c06412607c0001821a21a20001a21300091de1aa1232590b21011a20001e82211a21a200026a01b1d326a0001e01900d20ea0bc18f0c21a21981d21de0461a20001421372041de2601b109b10212b16f1a20001d31d11451a70001a71b31b30001b31951a21b3000129182,
0xe10c418c18d00019a2501ee11210c0e01a40bb22a0d20f819b0741d30710e118d18d00023719b0d40ae0b10c918c1dc0b319b0000e40e610a2422350740bb0d419b1690b119f0bb0002282230e42230001061050fd0940ec1811db03a0ec00001413421903a19a1ee08301e22816024a0ed1cb0f60ee07418824207315e0580ec0ec00013f17111919801e0ad1251cb01d07401e00022122204d13f1710d30d219a1192022190831980d81880c42190001112271301110000d511511c11b1301300001e91301e822110610504d20125213913000025101b13913d1e924f0af0b00ad1041121f51c510a0c02401e900019c01b1451ce0d50d50000d50951021002590d50001070fd25909405f0d510d0380d50001f61d81071050d11991ed1ac0ba0c80c60f51870f71ce0001ce19c01b14507f1111110000e31f61fd16017e1a316509a11115811100015f16017e1a317209a1111e82212201581050fd1040e40e618818c1ac1fa0940d52010ba0d40e31ca23900e0e30000d61a31721e8221,
0x1600ed0ee1c90041060002221a52211a61a500013f14003826d10e0e01a51a50002282231a616013420d1a60002221da22200007a1da2282231a616013420d1da00013f14003826d10e0e019a1da0000450091e307a0950961f10ac1590bc22813f14026d1da22a0c20d218f07a0001cb1c906f0e20bd26d2281f113f0b30c21da1f10001060fd24f09401405b12507a0532691190381aa13f0ae1a620d07a0001e82211811061050fd14013426d2220e00d30d22020d418c0ac0bc1ae2220001c918c0bd0b31ae18c00018d1ea1960ea1ea0000ea03a04d2210ea00025210e10510f1f625b20407414b1f71d40d30ea0e01a90af0b00ad0c117716718c0f30e120a0ea0000ec1e81f61f512803a18d18d00018d01413426d1d32281601c90e20af0b00c01c61c50041120ed24a18d00014a13f19819a0e01a41d30741e31d20ae0b10c91e21d30000ad0c01c91e30001d31cb0ad1d300010e10f19801d0af0ad0741e319800022314a13f14026d18d10e10f12219801d1ef0ad0740d20711d4,
0x1ab0741191712280580ee0f12422280000e71402210e212b13f1d310613419c1811db0741f615c01d1100d40e10df23512b00011e10f01d01d0001fb0e714022112b14a13f1d31341811db1f60e210619c15c07411222922a0d20f81f923710c0d401d11010e1120000e611203f19a11200011c10610600024a0e40e610a10c11223524207401d0d410e11a1100bb1120001971eb0c00e20e20002272152150001d32270191d30002212282231281601341f11e322100014001422314000026d0e71402280e70002251fb1b52250001b50e026d0e71402281b500019a1d41cf06f0b80c326d1861880d11741d81f92271221041121b51b20c21b50000f71ea22719a1d41cf10506f0b81f522526d22500003a04d2210f50001880f50c50ed22804d12b14a2252250001991ed0f71ea2271ce1ce0001971eb0b80c30ed0ee1861ea0001ce11c1061ce00019c1ce1ac06f12205b1ce0000e00c80c60ba0f71870f70001ea2511991ed1061060001a51f50211060f624f01413405b12521e0d322a,
0x12800009009115209309e09f1530a20a30ef0910001110ef0ef0002150ef0ef0000ef1f60ef00022010510f1f61f509512110019625125b0ea0e207411c19c1f60001601071990f52520ff10d10b1150940950b21ab26b1081ec1d80af0b00ad15822017914a0d10d21c20df1e60be18a2200002591991ed1150f71ac1990001021070951070001971eb25c1600f517e2261cc1ca0c01371ad1600001ea0e01ed2261ac0e214f1962260001e51020940951071051041971eb25c1600f50ef1811ca1ea0b80c31871cb12306f01601722b1260d30d21f82241fa20211f0530f815626921e0eb0e70d41690ef00019c1ac06f0e00c80c622b1870f918700000913418118100010d14f19c1ab06f0af0b01580c00171171f81650d10e40ef1920ef00016e12314f01614f0001a40ff10d0951051e51991ed0f71ea1ac1151e50000f51db25c1341081151791ab0af0b00ad1581e41e514a1e50001ce0f52251a42281a400011212b1f50211050fd1041db0f625c19a0941341061080831e319c179,
0x8c09f09e0a10a00fc12520e0061782140ad07817b16700016712a06f16e1b41b40000ca10e10f20e0061780ad0ae0ac17b1b408d1540780b610317c0f80f623815921d12611c03d1b40000ed25425301504d13f12520e0061780ad0ae0ac1d10ca0e022d17c0f60ca00011c11b15524d12510c05b2500741341c70cc00617b2320af0b01e30731c50e50ed1192160ed00017822c0ad0ae15917b16b1d01d20ce07800413f20821d1571190f61c717c0c71c700020e00604e1780ad0ae0ac17b08d07821b1592312380f824d0000a80a608c09f09e0a10a020821d1190f61b417c0b621b00021b15505e24d0fb12504d24f20e13400608322d17c0f615500003a00905b0fb12520e00604e17822d22c0730ae0f615917c21b0b61191b421b00012816716700016711511b25201225103a16700025425306516e0150120fc12504500920e00617822c0ad15917b1f407816700010e10f20e0061780ad0ae0ac17b1b41b00780b61030ff17c2510120f603a1280741cf0b80b91671dd12611c26e,
0x15b1780cc17b20a0af0b010e10d2522090090df1e41ca1421f024617c0f41a70000a80a608c09f09e0a10a00ad0ae17b15b0f00b617c15b00000604e1780ad0ae17b0780e80f024817c1420b61a71b60c60c600020f24920f00007e01b14507f24900d08f0e024900015710c20e00604e1780ad0ac17b0fe07812722d2430f614217c1a70e00e00000910a80a412310c24f10c00016715905b24f0760251f30cc00621417b2341570af0b01420c11e61570001780ad0ae0ac17b1d20fe0ce1421271f31f300010312320e00604e1782100ad0ae0ac15917b1af0780042481a71421590000910a80a411511b25108f0001b416708f06f0760861be11507e01207e0002532141782100ad0ae15917b1d20ce07802c2481be0000cc00617b2340af0b00ad02c1e60c10c01b821400011c11b21407e0cc00603a17b2322300b00ad2121be0e007e00005e03d11c11b05b03a2140cc00217b0b00ad1be1bd0e00b41cf08f0b808f0000a80a708c09f09e0a10a01782140ad07817b2140000a80a70a6,
0xe500007d0741bd1bd00025411511c01203a25222f17b0b00ad1780062302320e92120c40451bd20b10e1bd00025304d25422f17b0b00ad1780062302320e92120c404526e20b21410e2540000a70a60fc1251bd20a10e04500008f25307d07d00007d26e0fc11812501204525422f17b0b00ad17800620a10e1b81bd1cd0c407d0000e80f022f22f00007d0061780ad17b0780e80f022f06516e03d1f40fc07d00015b1780cc17b0b002803507616e03d0122510fc0fb10319e07d1e312707d00021423410c03520a25410e03500000e21423402c03502825412d10f1f202800005300e02800e0000ae15b16b12312507605b15b00001b14507f08f24800d00d0001f000d01210111805e07616b23e0ae00d0001f010c1a715b01217810d0cc20a1f000000604e0c61781231250ad0ae05b17b0760780e81d22481422480001f012312505b07616b2300ae0b10e817b2340b01b81421e61f000015b1780cc17b0af0b01b81cc1e61681f01420df17c2460f41f00000c10c01b81b800010c0c6,
0x1b80c41681cd0e913706500923f23f00007423223003a1bc1ba0c411921225304d04d0000910a80a60a410e10d25201203a03a00012a06f20807423913f1362531e311911a1141c512a0001a00fc1341362352330df0f40f220817c10d0c41bc2080000a80a62091202082080001c91ca0b80fc00005b0fc0fb17924f1a01340b81c91a000000d1541540001bd12a06f16e03d15405b0e80fc1540000910a80a70a408c09f09e0a10a010311b12325313f2091780ac08d1541540000a80a60cc00600220923a0e920900005b0fb12524f1340e80e800004e0ce0780cc0e80f007317820917c0ae0b621b1861b62530c513f1d10e800017b0af0b01e30731c504e0f220a23311913f25304e0000741bf25303d13f04d14a0fc12505510321d17b2340af0ad00604e18b03d0000ce0780e80f021d23b0d721d00011c11b1bf1bf0000e50ce0780cc0e80f017821c17c0ad0ae0ac1190250b61d71860040bf1bf1bf00017b0af0b00ad1780060022392321361d91e31c61c50041190250f20e5216,
0x11b1c61c60000910a80a60a413612d01212d0001b60c816a1ca0dc2312320461ca00016b1b607612312505b1b600001b14507f08f0090c816b1b607612312505b0090001cc16a1ca0c01b80dc0f200917a2050c91630090000ba1c901b14507f08f1cc16a1ca0c01b80dc0f217a0c916300920523b0002342301421370e923b1631271180121630000910a80a60a408c00e04610c2362051270ff0122050001c90fc16a0dc2312320461c900012c0742392320dc0dd23d1910860840b716e2361c91d912d0121c900009d1780cc0060021c40d90da17b1bc1b717c0af0b00ba10e2170250fb1640f216a14512c0742392320dd23d1910860840b705e2361c912d1bc00010e0750251640f216a14512c07403a2392321d90dd0b719110e00020f1e41e400015415c09d1780cc00600217b20c0af0b01e41e40001ba01b14507f0c41bc0091ca1e40ba14217c2330f41e40000c40c117c1e60f41422330c400012a04d0fc0091ba11925323f1ba0000910a80a60a410e10d2520120090090001bc,
0x2e0a90a50a50000a919c0a900002e09202e00002e0a90a90000910a00a108c0a809e09f0a40a60a702e16c1e402e0001e417b1e40001bc08d26e1651c41782130ad0ae0ac17b08e0ce0780b60b517c1c00de02516b1640f80c516a14512c0741d00b919116d0db08623817b00008c09f09e0a10a008d0020ac17808d00023c17b0b00ad1780061c40d90da18f17c1c91cc1ca12c0742370dd16623d12611c26e26e00001b14508f1b60c81cc16a0c00dc1621cc0000ba0b71c901b14508f16a1620dc1c90000ce0780cc1780ad0ae0ac08e0b60b517c0de16b0f81cf1d223c1d00b90b817d16a0db12c23816d08623c00001b14507f14208f22e16a22d23c18e0b812721015a0120ff23c00007407616a22d0b80461cf1d601b05e0121181cf00016b1800740b922d17a0460e61cf22e01b16b0001bc0f01bc0001c60ad0ac17b08d08e0f00b617c0f00001780cc0060021c40d90da17b17c0af0b023b0091ca12c07423923216b0dd0c90c823d08608416e23612d1e31e214a25311c]

def Θ2 : ∀ v, v < 24 → (Tm 0x840b).testBit v = true → v < 5 ∨ (7 ≤ v ∧ (0x840b : Nat).testBit (v - 7) = true) := by decide
def Θ3 : ∀ v, v < 24 → (Rm 0x840b).testBit v = true → 5 ≤ v ∧ ¬ (7 ≤ v ∧ (0x840b : Nat).testBit (v - 7) = true) := by decide
def Γ1 : Φ 0x840b ε9 γ6 γ7 η0 = true := by decide +kernel
def Γ2 : θ 12 12 4095 255 1006 44 (υ ο0 ε9 γ6 γ7 η0) (ψ ε9 γ6 γ7 η0) ν7 = true := by
  decide +kernel


/-- The labelled Paley-17 gluing with four neighbours of the pivot inside `L`, side A of the split. -/
theorem Θ4 : ∀ G : SimpleGraph (Fin 24), G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
    (∀ v : Fin 24, G.Adj 0 v ↔ 1 ≤ v.val ∧ v.val ≤ 6) →
    (∀ i j : Fin 17, i < j →
      (G.Adj (Fin.natAdd 7 i) (Fin.natAdd 7 j) ↔
        (0xd18bd18ba3168c74634668da3d1d1a6b77 : Nat).testBit (j.val*(j.val-1)/2+i.val) = true)) →
    ∀ M : Finset (Fin 24), (∀ v ∈ M, 7 ≤ v.val) → M.card = 5 →
    (∀ S : Finset (Fin 24), (∀ v ∈ S, v.val < 5 ∨ v ∈ M) → ¬ G.IsNClique 3 S) →
    (∀ S : Finset (Fin 24), (∀ v ∈ S, 5 ≤ v.val ∧ v ∉ M) → ¬ Gᶜ.IsNClique 4 S) →
    (∃ x ∈ M, ∃ y ∈ M, ∃ z ∈ M, ∃ w ∈ M, y ≠ z ∧ y ≠ w ∧ z ≠ w ∧ G.Adj x y ∧ G.Adj x z ∧ G.Adj x w) →
    False := by
  intro G hK hI h0 hblk M hM hc tri ind hsplit
  have H : Hyp G M := ⟨hK, hI, h0, Φ7 G hblk, hM, hc, tri, ind⟩
  obtain ⟨j, hj, G1, M1, H1, hrep1⟩ := υ5 H hsplit
  obtain ⟨G2, M2, H2, hm2, s1, s2, s3, s4⟩ := υ7 H1
  have hrep : ∀ v : Fin 24, v ∈ M2 ↔ 7 ≤ v.val ∧ (ο9.getD j 0).testBit (v.val - 7) = true :=
    fun v => (hm2 v).trans (hrep1 v)
  interval_cases j
  · exact α8 0x8c5 Φ5 Φ6 H2 hrep ⟨s1, s2, s3, s4⟩ _ _ _ _ Γ8 Γ9
  · exact α8 0x210b Δ0 Δ1 H2 hrep ⟨s1, s2, s3, s4⟩ _ _ _ _ υ9 ψ0
  · exact α8 0x3025 Δ2 Δ3 H2 hrep ⟨s1, s2, s3, s4⟩ _ _ _ _ ψ1 ψ2
  · exact α8 0x3109 Δ4 Δ5 H2 hrep ⟨s1, s2, s3, s4⟩ _ _ _ _ ψ3 ψ4
  · exact α8 0x401b Δ6 Δ7 H2 hrep ⟨s1, s2, s3, s4⟩ _ _ _ _ ψ5 ψ6
  · exact α8 0x6103 Δ8 Δ9 H2 hrep ⟨s1, s2, s3, s4⟩ _ _ _ _ ψ7 ψ8
  · exact α8 0x8123 Θ0 Θ1 H2 hrep ⟨s1, s2, s3, s4⟩ _ _ _ _ ψ9 Γ0
  · exact α8 0x840b Θ2 Θ3 H2 hrep ⟨s1, s2, s3, s4⟩ _ _ _ _ Γ1 Γ2

end P17Glue

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H1 := P17Glue.Θ4
