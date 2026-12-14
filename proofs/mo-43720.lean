import OMAStatements.S_mo_43720

/- A direct reduction from 3-SAT.

A grid has one row per clause and one column per possible variable index.
At a crossing the north bit is the assignment and the west bit is a request
to satisfy this row. Each tile computes the two outputs with three XORs.
The request can end only on a matching literal. A cycle per signal encodes
choices in a dominating set. The integer layout is checked below.

First compile Boolean stack programs into TM2. The program counter ranges
over compiled instructions plus one halt label. The stack bound is the
largest register mentioned, and the internal state stores at most one bit. -/

namespace M43720

open Turing Function StateTransition

abbrev W := List Bool
abbrev Mem := ℕ → W
abbrev Test := Option Bool → Bool

inductive Pgm where
  | push (i : ℕ) (b : Bool)
  | pop (i : ℕ)
  | seq (a b : Pgm)
  | cond (i : ℕ) (f : Test) (a b : Pgm)
  | loop (i : ℕ) (f : Test) (a : Pgm)

open Pgm

inductive Run : Pgm → Mem → Mem → ℕ → Prop where
  | push {i b s} : Run (.push i b) s (update s i (b :: s i)) 1
  | pop {i s} : Run (.pop i) s (update s i (s i).tail) 1
  | seq {a b s t u n m} : Run a s t n → Run b t u m → Run (.seq a b) s u (n + m)
  | yes {i f a b s t n} : f (s i).head? = true → Run a s t n →
      Run (.cond i f a b) s t (1 + n)
  | no {i f a b s t n} : f (s i).head? = false → Run b s t n →
      Run (.cond i f a b) s t (1 + n)
  | stop {i f a s} : f (s i).head? = false → Run (.loop i f a) s s 1
  | more {i f a s t u n m} : f (s i).head? = true → Run a s t n →
      Run (.loop i f a) t u m → Run (.loop i f a) s u (1 + (n + m))
  | mono {a s t n m} : Run a s t n → n ≤ m → Run a s t m

def Pgm.width : Pgm → ℕ
  | .push i _ | .pop i => i
  | .seq a b => max a.width b.width
  | .cond i _ a b => max i (max a.width b.width)
  | .loop i _ a => max i a.width

def Pgm.len : Pgm → ℕ
  | .push .. | .pop .. => 1
  | .seq a b => a.len + b.len
  | .cond _ _ a b => 1 + (a.len + b.len)
  | .loop _ _ a => 1 + a.len

abbrev Ins (w l : ℕ) := TM2.Stmt (fun _ : Fin (w + 1) => Bool) (Fin (l + 1)) (Option Bool)
abbrev Con (w l : ℕ) := TM2.Cfg (fun _ : Fin (w + 1) => Bool) (Fin (l + 1)) (Option Bool)

def ix (w i : ℕ) : Fin (w + 1) := ⟨i % (w+1), Nat.mod_lt _ (Nat.succ_pos _)⟩

theorem ix_val {i w : ℕ} (h : i ≤ w) : (ix w i).val = i :=
  Nat.mod_eq_of_lt (Nat.lt_succ_of_le h)

def jump {w l : ℕ} (z : ℕ) : Ins w l := .goto (fun _ => ix l z)

def branchTo {w l : ℕ} (i : ℕ) (f : Test) (a b : ℕ) : Ins w l :=
  .peek (ix w i) (fun _ v => v)
    (.branch f (.load (fun _ => none) (jump a)) (.load (fun _ => none) (jump b)))

def Pgm.emit {w l : ℕ} : Pgm → ℕ → ℕ → ℕ → Ins w l
  | .push i b, _, z, _ => .push (ix w i) (fun _ => b) (jump z)
  | .pop i, _, z, _ => .pop (ix w i) (fun _ _ => none) (jump z)
  | .seq a b, p, z, r =>
      if r < p + a.len then a.emit p (p + a.len) r else b.emit (p + a.len) z r
  | .cond i f a b, p, z, r =>
      if r = p then branchTo i f (p+1) (p+1+a.len)
      else if r < p+1+a.len then a.emit (p+1) z r else b.emit (p+1+a.len) z r
  | .loop i f a, p, z, r =>
      if r = p then branchTo i f (p+1) z else a.emit (p+1) p r

variable {w l : ℕ}

def cfg (w l p : ℕ) (s : Mem) : Con w l :=
  ⟨some (ix l p), none, fun k => s k.val⟩

def Takes (m : Fin (l+1) → Ins w l) (a b : Con w l) (n : ℕ) : Prop :=
  ∃ k ≤ n, (flip bind (TM2.step m))^[k] (some a) = some b

theorem Takes.thenRun {m : Fin (l+1) → Ins w l} {a b c : Con w l} {n r : ℕ}
    (h : Takes m a b n) (g : Takes m b c r) : Takes m a c (n+r) := by
  obtain ⟨i,hi,ei⟩ := h
  obtain ⟨j,hj,ej⟩ := g
  refine ⟨j+i, by omega, ?_⟩
  rw [Function.iterate_add_apply, ei, ej]

theorem takesOne {m : Fin (l+1) → Ins w l} {a b : Con w l}
    (h : TM2.step m a = some b) : Takes m a b 1 := ⟨1, le_rfl, h⟩

theorem branchRun {m : Fin (l+1) → Ins w l} {p i a b : ℕ} {f : Test}
    (s : Mem) (hi : i ≤ w) (h : m (ix l p) = branchTo i f a b) :
    Takes m (cfg w l p s) (cfg w l (if f (s i).head? then a else b) s) 1 := by
  apply takesOne
  cases he : f (s i).head? <;> simp [cfg, h, branchTo, jump, ix_val hi, he]

theorem trim_update {i : ℕ} (hi : i ≤ w) (s : Mem) (v : W) :
    update (fun k : Fin (w+1) => s k.val) (ix w i) v =
      fun k => update s i v k.val := by
  funext k
  by_cases h : k = ix w i
  · subst k
    simp [ix_val hi]
  · have hn : k.val ≠ i := fun e => h (Fin.ext (e.trans (ix_val hi).symm))
    simp [h, hn]

def Placed (m : Fin (l+1) → Ins w l) (c : Pgm) (p z : ℕ) : Prop :=
  ∀ r, p ≤ r → r < p+c.len → m (ix l r) = c.emit p z r

set_option maxHeartbeats 1000000 in
theorem Run.realize {m : Fin (l+1) → Ins w l} {c : Pgm} {s t : Mem} {n : ℕ}
    (h : Run c s t n) (hw : c.width ≤ w) {p z : ℕ} (hc : Placed m c p z) :
    Takes m (cfg w l p s) (cfg w l z t) n := by
  induction h generalizing p z with
  | @push i b s =>
    change i ≤ w at hw
    have e := hc p le_rfl (by simp [Pgm.len])
    rw [Pgm.emit] at e
    apply takesOne
    simp [cfg, e, jump, ix_val hw, trim_update hw]
  | @pop i s =>
    change i ≤ w at hw
    have e := hc p le_rfl (by simp [Pgm.len])
    rw [Pgm.emit] at e
    apply takesOne
    simp [cfg, e, jump, ix_val hw, trim_update hw]
  | @seq a b _ _ _ _ _ _ _ ha hb =>
    simp only [Pgm.width, max_le_iff] at hw
    unfold Placed at hc
    rw [Pgm.len] at hc
    apply (ha hw.1 (p := p) (z := p+a.len) ?_).thenRun (hb hw.2 ?_)
    · intro r hr hr'
      rw [hc r hr (by omega), Pgm.emit, if_pos hr']
    · intro r hr hr'
      rw [hc r (by omega) (by omega), Pgm.emit, if_neg (by omega)]
  | @yes i f a b s _ _ e _ ha =>
    simp only [Pgm.width, max_le_iff] at hw
    unfold Placed at hc
    rw [Pgm.len] at hc
    have hh := hc p le_rfl (by omega)
    rw [Pgm.emit, if_pos rfl] at hh
    have h' := branchRun s hw.1 hh
    rw [e, if_pos rfl] at h'
    apply h'.thenRun (ha hw.2.1 ?_)
    intro r hr hr'
    rw [hc r (by omega) (by omega), Pgm.emit, if_neg (by omega), if_pos hr']
  | @no i f a b s _ _ e _ hb =>
    simp only [Pgm.width, max_le_iff] at hw
    unfold Placed at hc
    rw [Pgm.len] at hc
    have hh := hc p le_rfl (by omega)
    rw [Pgm.emit, if_pos rfl] at hh
    have h' := branchRun s hw.1 hh
    rw [e, if_neg (by decide : false ≠ true)] at h'
    apply h'.thenRun (hb hw.2.2 ?_)
    intro r hr hr'
    rw [hc r (by omega) (by omega), Pgm.emit, if_neg (by omega), if_neg (by omega)]
  | @stop i f a s e =>
    simp only [Pgm.width, max_le_iff] at hw
    have hh := hc p le_rfl (by simp [Pgm.len])
    rw [Pgm.emit, if_pos rfl] at hh
    have h' := branchRun s hw.1 hh
    rw [e, if_neg (by decide : false ≠ true)] at h'
    exact h'
  | @more i f a s _ _ _ _ e _ _ ha hb =>
    have t' := hb hw hc
    simp only [Pgm.width, max_le_iff] at hw
    unfold Placed at hc
    rw [Pgm.len] at hc
    have hh := hc p le_rfl (by omega)
    rw [Pgm.emit, if_pos rfl] at hh
    have h' := branchRun s hw.1 hh
    rw [e, if_pos rfl] at h'
    apply h'.thenRun ((ha hw.2 ?_).thenRun t')
    intro r hr hr'
    rw [hc r (by omega) (by omega), Pgm.emit, if_neg (by omega)]
  | mono _ h ih =>
    obtain ⟨k,hk,ek⟩ := ih hw hc
    exact ⟨k, le_trans hk h, ek⟩


def blank : Mem := fun _ => []
def singleWord (u : W) := update blank 0 u

abbrev built (c : Pgm) : FinTM2 where
  K := Fin (c.width+1)
  k₀ := 0
  k₁ := 0
  Γ _ := Bool
  Λ := Fin (c.len+1)
  main := ix c.len 0
  σ := Option Bool
  initialState := none
  m r := if r.val < c.len then c.emit 0 c.len r.val else .halt

theorem builtStacks (c : Pgm) (u : W) :
    (fun k : Fin (c.width+1) => singleWord u k.val) =
      (initList (built c) u).stk := by
  funext k
  by_cases h : k = 0
  · subst k
    simp [initList, built, singleWord]
  · have h' : k.val ≠ 0 := fun e => h (Fin.ext e)
    simp [initList, built, h, h', singleWord, blank]

theorem builtRun (c : Pgm) (x y : W) (n : ℕ)
    (h : Run c (singleWord x) (singleWord y) n) :
    Nonempty (TM2OutputsInTime (built c) x (some y) (n+1)) := by
  have hm : Placed (built c).m c 0 c.len := by
    intro r _ hr
    rw [Nat.zero_add] at hr
    change (if (ix c.len r).val < c.len then c.emit 0 c.len (ix c.len r).val
      else TM2.Stmt.halt) = _
    rw [ix_val hr.le, if_pos hr]
  have hi : cfg c.width c.len 0 (singleWord x) = initList (built c) x := by
    unfold cfg
    rw [builtStacks]
    rfl
  have hh : TM2.step (built c).m (cfg c.width c.len c.len (singleWord y)) =
      some (haltList (built c) y) := by
    have he : (built c).m (ix c.len c.len) = .halt := by
      change (if (ix c.len c.len).val < c.len then c.emit 0 c.len (ix c.len c.len).val
        else TM2.Stmt.halt) = _
      rw [ix_val le_rfl, if_neg (Nat.lt_irrefl _)]
    unfold cfg
    rw [builtStacks, TM2.step, he]
    rfl
  obtain ⟨k,hk,ek⟩ := (h.realize le_rfl hm).thenRun (takesOne hh)
  rw [hi] at ek
  exact ⟨⟨⟨k,ek⟩,hk⟩⟩

theorem compile {A B : Type} {ea : A → W} {eb : B → W} {f : A → B}
    (c : Pgm) (p : Polynomial ℕ)
    (h : ∀ x, Run c (singleWord (ea x)) (singleWord (eb (f x))) (p.eval (ea x).length)) :
    Nonempty (TM2ComputableInPolyTime ea eb f) := by
  refine ⟨{ tm := built c
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := p + 1
            outputsFun := fun x => Classical.choice ?_ }⟩
  change Nonempty (TM2OutputsInTime (built c) ((ea x).map id) (some ((eb (f x)).map id)) _)
  rw [List.map_id, List.map_id, Polynomial.eval_add, Polynomial.eval_one]
  exact builtRun _ _ _ _ (h x)

end M43720

/- Linear cost bounds for scanning, copying and comparing stack contents. -/

namespace M43720

open Function Pgm

theorem Run.growth {a : Pgm} {s t : Mem} {n : ℕ} (h : Run a s t n) (i : ℕ) :
    (t i).length ≤ (s i).length + n := by
  induction h with
  | @push j b s =>
    by_cases e : i = j <;> simp [e]
  | @pop j s =>
    by_cases e : i = j <;> simp [e]
    omega
  | _ => omega

theorem Run.popAt {s : Mem} {i : ℕ} {b : Bool} {v : W} (e : s i = b :: v) :
    Run (Pgm.pop i) s (update s i v) 1 := by
  have h := Run.pop (i := i) (s := s)
  rwa [e, List.tail_cons] at h

theorem Run.pushAt {s : Mem} {i : ℕ} {v : W} (b : Bool) (e : s i = v) :
    Run (Pgm.push i b) s (update s i (b :: v)) 1 := by
  have h := Run.push (b := b) (i := i) (s := s)
  rwa [e] at h

def bitTest (p : Bool → Bool) : Test := fun x => x.elim false p

def allBits : Test := Option.isSome

def skipBits (i : ℕ) (p : Test) := loop i p (pop i)

def clearStack (i : ℕ) := skipBits i allBits

theorem runSkip (i : ℕ) (p : Test) (s : Mem) (u v : W) (e : s i = u ++ v)
    (hp : ∀ b ∈ u, p (some b) = true) (hv : p v.head? = false) :
    Run (skipBits i p) s (update s i v) (2*u.length + 1) := by
  induction u generalizing s with
  | nil =>
    simp only [List.nil_append] at e
    subst v
    rw [update_eq_self]
    exact Run.stop hv
  | cons b u ih =>
    rw [List.cons_append] at e
    have step := ih (update s i (u++v)) (update_self ..)
      (fun a h => hp a (List.mem_cons_of_mem _ h))
    rw [update_idem] at step
    exact (Run.more (by rw [e]; exact hp b (by simp)) (Run.popAt e) step).mono
      (by rw [List.length_cons]; omega)

theorem runClear (i : ℕ) (s : Mem) :
    Run (clearStack i) s (update s i []) (2*(s i).length + 1) :=
  runSkip i allBits s (s i) [] (by simp) (fun _ _ => rfl) rfl

def scan (i j : ℕ) (p : Test) (f : Bool → Bool) :=
  loop i p (.cond i (bitTest id)
    (.seq (.pop i) (.push j (f true))) (.seq (.pop i) (.push j (f false))))

theorem runScan {i j : ℕ} (hij : i ≠ j) (p : Test) (f : Bool → Bool)
    (s : Mem) (u v : W) (e : s i = u ++ v)
    (hp : ∀ b ∈ u, p (some b) = true) (hv : p v.head? = false) :
    Run (scan i j p f) s (update (update s i v) j ((u.map f).reverse ++ s j))
      (4*u.length + 1) := by
  induction u generalizing s with
  | nil =>
    simp only [List.nil_append] at e
    subst v
    simp only [List.map_nil, List.reverse_nil, List.nil_append, update_eq_self]
    exact Run.stop hv
  | cons b u ih =>
    rw [List.cons_append] at e
    let t := update (update s i (u++v)) j (f b :: s j)
    have ht : t i = u ++ v := by simp [t, hij]
    have step := ih t ht (fun a h => hp a (List.mem_cons_of_mem _ h))
    simp only [t, update_self, update_comm hij.symm, update_idem] at step
    simp only [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
    have one : Run (.cond i (bitTest id) (.seq (.pop i) (.push j (f true)))
        (.seq (.pop i) (.push j (f false)))) s t 3 := by
      have hh := (Run.popAt e).seq (Run.pushAt (f b) (update_of_ne hij.symm (u++v) s))
      cases b
      · exact Run.no (f := bitTest id) (by rw [e]; rfl) hh
      · exact Run.yes (f := bitTest id) (by rw [e]; rfl) hh
    exact (Run.more (by rw [e]; exact hp b (by simp)) one step).mono (by rw [List.length_cons]; omega)

def move (i j : ℕ) := scan i j allBits id

theorem runMove {i j : ℕ} (hij : i ≠ j) (s : Mem) :
    Run (move i j) s (update (update s i []) j ((s i).reverse ++ s j))
      (4*(s i).length + 1) := by
  simpa only [List.map_id, move] using
    runScan hij allBits id s (s i) [] (by simp) (fun _ _ => rfl) rfl

def duplicate (i j k : ℕ) :=
  loop i allBits (.cond i (bitTest id)
    (.seq (.pop i) (.seq (.push j true) (.push k true)))
    (.seq (.pop i) (.seq (.push j false) (.push k false))))

theorem runDup {i j k : ℕ} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (s : Mem) (u : W) (e : s i = u) :
    Run (duplicate i j k) s
      (update (update (update s i []) j (u.reverse ++ s j)) k (u.reverse ++ s k))
      (5*u.length + 1) := by
  induction u generalizing s with
  | nil =>
    simp only [List.reverse_nil, List.nil_append]
    have h : update s i [] = s := e ▸ update_eq_self i s
    rw [h, update_eq_self, update_eq_self]
    exact Run.stop (by rw [e]; rfl)
  | cons b u ih =>
    let t := update (update (update s i u) j (b :: s j)) k (b :: s k)
    have ht : t i = u := by simp [t, hij, hik]
    have step := ih t ht
    simp only [t, update_self, update_comm hik.symm, update_comm hjk.symm, update_comm hij.symm,
      update_of_ne hjk, update_idem] at step
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    have one : Run (.cond i (bitTest id)
        (.seq (.pop i) (.seq (.push j true) (.push k true)))
        (.seq (.pop i) (.seq (.push j false) (.push k false)))) s t 4 := by
      have hh := (Run.popAt e).seq ((Run.pushAt b (update_of_ne hij.symm u s)).seq
        (Run.pushAt b (show update (update s i u) j (b :: s j) k = s k by simp [hjk.symm, hik.symm])))
      cases b
      · exact Run.no (f := bitTest id) (by rw [e]; rfl) hh
      · exact Run.yes (f := bitTest id) (by rw [e]; rfl) hh
    exact (Run.more (f := allBits) (by rw [e]; rfl) one step).mono (by rw [List.length_cons]; omega)

def copyWord (i j k : ℕ) := seq (duplicate i j k) (move k i)

theorem runCopy {i j k : ℕ} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (s : Mem) (hk : s k = []) :
    Run (copyWord i j k) s (update s j ((s i).reverse ++ s j)) (9*(s i).length + 2) := by
  have h := runDup hij hik hjk s (s i) rfl
  rw [hk, List.append_nil] at h
  have h' := h.seq (runMove hik.symm _)
  simp only [update_self, update_of_ne hik, update_of_ne hij, update_idem,
    List.reverse_reverse, List.append_nil, List.length_reverse] at h'
  rw [update_comm hik.symm, update_comm hij.symm, update_idem, update_eq_self,
    update_comm hjk, ← hk, update_eq_self] at h'
  exact h'.mono (by omega)

def consume (i j : ℕ) := loop i allBits (.seq (.pop i) (.pop j))

theorem runConsume {i j : ℕ} (hij : i ≠ j) (s : Mem) (u : W) (e : s i = u) :
    Run (consume i j) s (update (update s i []) j ((s j).drop u.length))
      (3*u.length + 1) := by
  induction u generalizing s with
  | nil =>
    have h : update s i [] = s := e ▸ update_eq_self i s
    rw [h, List.length_nil, List.drop_zero, update_eq_self]
    exact Run.stop (by rw [e]; rfl)
  | cons b u ih =>
    have h := (Run.popAt e).seq (Run.pop (i := j))
    rw [update_of_ne hij.symm] at h
    have step := ih (update (update s i u) j (s j).tail) (by simp [hij])
    simp only [update_self, update_comm hij.symm, update_idem, ← List.drop_one,
      List.drop_drop] at step
    rw [← List.drop_one] at h
    rw [List.length_cons, Nat.add_comm u.length]
    exact (Run.more (f := allBits) (by rw [e]; rfl) h step).mono (by omega)

end M43720

/- Can means that the reverse of a word can be pushed onto any free
destination, preserving the rest of the stacks, in time polynomial in
the original input length. An environment records the accessible words. -/

namespace M43720

open Function Polynomial

structure Env (X : Type) where
  size : X → ℕ
  top : ℕ
  arg : X → ℕ → Option W
  spare : ℕ → Prop := fun _ => True

variable {X Y : Type}

def Env.Free (C : Env X) (d : ℕ) : Prop := d < C.top → C.spare d ∧ ∀ x, C.arg x d = none

theorem Env.free_ge {C : Env X} {i : ℕ} (h : C.top ≤ i) : C.Free i :=
  fun h' => False.elim (by omega)

structure Ok (C : Env X) (x : X) (s : Mem) (k : ℕ) : Prop where
  inputs : ∀ i, i < C.top → ∀ v, C.arg x i = some v → s i = v
  empty : ∀ i, k ≤ i → s i = []

variable {C : Env X} {f g : X → W}

theorem Ok.write {x : X} {s : Mem} {k d : ℕ} (h : Ok C x s k)
    (hd : C.Free d) (hk : d < k) (v : W) : Ok C x (update s d v) k := by
  constructor
  · intro i hi u hu
    by_cases he : i = d
    · subst i
      rw [(hd hi).2 x] at hu
      contradiction
    rw [update_of_ne he, h.inputs i hi u hu]
  · intro i hi
    rw [update_of_ne (by omega : i ≠ d), h.empty i hi]

theorem Ok.relax {x : X} {s : Mem} {k l : ℕ} (h : Ok C x s k)
    (hl : k ≤ l) : Ok C x s l :=
  ⟨h.inputs, fun i hi => h.empty i (hl.trans hi)⟩

def Can (C : Env X) (f : X → W) : Prop :=
  ∀ d k, C.Free d → C.top ≤ k → d < k →
    ∃ (a : Pgm) (p : Polynomial ℕ), ∀ x s, Ok C x s k →
      Run a s (update s d ((f x).reverse ++ s d)) (p.eval (C.size x))

def Small (C : Env X) (f : X → W) : Prop :=
  ∃ p : Polynomial ℕ, ∀ x, (f x).length ≤ p.eval (C.size x)

theorem Can.small (h : Can C f) : Small C f := by
  obtain ⟨a,p,ha⟩ := h C.top (C.top+1) (Env.free_ge le_rfl) (by omega) (by omega)
  refine ⟨p, fun x => ?_⟩
  let s : Mem := fun i => if i < C.top then (C.arg x i).getD [] else []
  have hs : Ok C x s (C.top+1) := by
    constructor
    · intro i hi v hv
      simp [s, hi, hv]
    · intro i hi
      simp [s, show ¬ i < C.top by omega]
  have he := (ha x s hs).growth C.top
  simp at he; omega

theorem Can.reg (i : ℕ) (hi : i < C.top) (hf : ∀ x, C.arg x i = some (f x))
    (hs : Small C f) : Can C f := by
  obtain ⟨p,hp⟩ := hs
  intro d k hd hk hdk
  by_cases e : i = d
  · subst d
    by_cases hn : Nonempty X
    · obtain ⟨x⟩ := hn
      have eq := hf x
      rw [(hd hi).2 x] at eq
      contradiction
    exact ⟨.pop 0, 1, fun x => (hn ⟨x⟩).elim⟩
  refine ⟨copyWord i d k, Polynomial.C 9 * p + Polynomial.C 2, fun x s h => ?_⟩
  have h' := runCopy e (by omega : i ≠ k) hdk.ne s (h.empty _ le_rfl)
  rw [h.inputs i hi _ (hf x)] at h'
  apply h'.mono
  simp only [eval_add, eval_mul, eval_C]
  have := hp x
  omega

theorem Can.const (C : Env X) (v : W) : Can C (fun _ => v) := by
  induction v with
  | nil =>
    intro d k _ _ _
    refine ⟨.pop k, 1, fun x s h => ?_⟩
    have e := Run.pop (i := k) (s := s)
    have he : (s k).tail = s k := by rw [h.empty _ le_rfl]; rfl
    rw [he, update_eq_self] at e
    simp only [List.reverse_nil, List.nil_append, update_eq_self, eval_one]
    exact e
  | cons b v ih =>
    intro d k hd hk hd'
    obtain ⟨a,p,ha⟩ := ih d k hd hk hd'
    refine ⟨.seq (.push d b) a, 1+p, fun x s h => ?_⟩
    have he := ha x _ (h.write hd hd' (b :: s d))
    rw [update_self, update_idem] at he
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append, eval_add, eval_one]
    exact Run.push.seq he

theorem Can.append (hf : Can C f) (hg : Can C g) :
    Can C (fun x => f x ++ g x) := by
  intro d k hd hk hdk
  obtain ⟨a,p,ha⟩ := hf d k hd hk hdk
  obtain ⟨b,q,hb⟩ := hg d k hd hk hdk
  refine ⟨.seq a b, p+q, fun x s h => ?_⟩
  have he := hb x _ (h.write hd hdk ((f x).reverse ++ s d))
  rw [update_self, update_idem] at he
  simp only [List.reverse_append, List.append_assoc, eval_add]
  exact (ha x s h).seq he

theorem Can.eqTo (hf : Can C f) (e : ∀ x, f x = g x) : Can C g := funext e ▸ hf

theorem Can.forward (hf : Can C f) {k : ℕ} (hk : C.top ≤ k) :
    ∃ (a : Pgm) (p : Polynomial ℕ), ∀ x s, Ok C x s k →
      Run a s (update s k (f x)) (p.eval (C.size x)) := by
  obtain ⟨a,p,ha⟩ := hf (k+1) (k+2) (Env.free_ge (by omega)) (by omega) (by omega)
  obtain ⟨q,hq⟩ := hf.small
  refine ⟨.seq a (move (k+1) k), p + (Polynomial.C 4 * q + 1), fun x s h => ?_⟩
  have h' := ha x s (h.relax (by omega))
  rw [h.empty (k+1) (by omega), List.append_nil] at h'
  have he := h'.seq (runMove (Nat.succ_ne_self k) _)
  simp only [update_self, update_idem, List.reverse_reverse, List.length_reverse,
    update_of_ne ((Nat.succ_ne_self k).symm), h.empty k le_rfl, List.append_nil] at he
  rw [← h.empty (k+1) (by omega), update_eq_self] at he
  apply he.mono
  simp only [eval_add, eval_mul, eval_C, eval_one]
  have := hq x
  omega

theorem Can.fromStack (hf : Can C f) (g : X → W)
    (act : ∀ d k : ℕ, d < k → ∃ (a : Pgm) (p : Polynomial ℕ),
      ∀ x (s : Mem), s k = [] →
        Run a (update s k (f x)) (update s d ((g x).reverse ++ s d)) (p.eval (C.size x))) :
    Can C g := by
  intro d k _ hk hdk
  obtain ⟨a,p,ha⟩ := hf.forward hk
  obtain ⟨b,q,hb⟩ := act d k hdk
  refine ⟨.seq a b, p+q, fun x s h => ?_⟩
  rw [eval_add]
  exact (ha x s h).seq (hb x s (h.empty k le_rfl))

theorem Can.map (hf : Can C f) (b : Bool → Bool) : Can C (fun x => (f x).map b) := by
  obtain ⟨p,hp⟩ := hf.small
  apply hf.fromStack
  intro d k hdk
  refine ⟨scan k d allBits b, Polynomial.C 4 * p + 1, fun x s h => ?_⟩
  have he := runScan hdk.ne' allBits b (update s k (f x)) (f x) []
    (by simp) (fun _ _ => rfl) rfl
  rw [update_idem, update_of_ne hdk.ne, ← h, update_eq_self] at he
  apply he.mono
  simp only [eval_add, eval_mul, eval_C, eval_one]
  have := hp x
  omega

theorem Can.headIf (hf : Can C f) (b : Test) {u v : X → W} (hu : Can C u) (hv : Can C v) :
    Can C (fun x => if b (f x).head? then u x else v x) := by
  intro d k hd hk hdk
  obtain ⟨a,p,ha⟩ := hf.forward hk
  obtain ⟨c,q,hc⟩ := hu d k hd hk hdk
  obtain ⟨e,r,he⟩ := hv d k hd hk hdk
  obtain ⟨t,ht⟩ := hf.small
  refine ⟨.seq a (.cond k b (.seq (clearStack k) c) (.seq (clearStack k) e)),
    p + (1 + ((Polynomial.C 2 * t + 1) + (q+r))), fun x s h => ?_⟩
  have hc' := runClear k (update s k (f x))
  rw [update_self, update_idem, ← h.empty k le_rfl, update_eq_self] at hc'
  simp only [eval_add, eval_mul, eval_C, eval_one]
  apply (ha x s h).seq
  have := ht x
  split
  · next hx =>
    exact (Run.yes (f := b) (i := k) (by rw [update_self]; exact hx)
      (hc'.seq (hc x s h))).mono (by omega)
  · next hx =>
    exact (Run.no (f := b) (i := k) (by rw [update_self]; simpa using hx)
      (hc'.seq (he x s h))).mono (by omega)

end M43720

/- Basic operations on feasible words and predicates. The final machine
restores the required stack layout and the initial state on halting. -/

namespace M43720

open Function Polynomial
open scoped Classical

variable {X Y : Type} {C : Env X} {f g : X → W}

theorem Can.drop (hf : Can C f) (hg : Can C g) :
    Can C (fun x => (f x).drop (g x).length) := by
  intro d k hd hk hdk
  obtain ⟨a,p,ha⟩ := hf.forward hk
  obtain ⟨b,q,hb⟩ := hg.forward (show C.top ≤ k+1 by omega)
  obtain ⟨u,hu⟩ := hf.small
  obtain ⟨v,hv⟩ := hg.small
  refine ⟨.seq a (.seq b (.seq (consume (k+1) k) (move k d))),
    p + (q + ((Polynomial.C 3 * v + 1) + (Polynomial.C 4 * u + 1))), fun x s h => ?_⟩
  let t := update s k (f x)
  have ht : Ok C x t (k+1) := (h.relax (by omega : k ≤ k+1)).write
    (Env.free_ge hk) (by omega) _
  have hc := runConsume (Nat.succ_ne_self k) (update t (k+1) (g x)) (g x) (update_self ..)
  simp only [update_idem, update_of_ne (Nat.succ_ne_self k).symm] at hc
  have hh : t (k+1) = [] := by simp [t, h.empty (k+1) (by omega)]
  rw [← hh, update_eq_self] at hc
  simp only [t, update_self, update_idem] at hc
  have hm := hc.seq (runMove hdk.ne' _)
  simp only [update_self, update_of_ne hdk.ne, update_idem, List.length_drop] at hm
  rw [← h.empty k le_rfl, update_eq_self] at hm
  simp only [eval_add, eval_mul, eval_C, eval_one]
  apply (ha x s h).seq
  apply (hb x t ht).seq
  exact hm.mono (by have := hu x; have := hv x; omega)

theorem Can.tail (hf : Can C f) : Can C (fun x => (f x).tail) :=
  (hf.drop (Can.const C [false])).eqTo (fun _ => List.drop_one)

theorem Can.takeOnes {u v : X → W} (hf : Can C f) (e : ∀ x, f x = u x ++ false :: v x)
    (hu : ∀ x b, b ∈ u x → b = true) : Can C u := by
  obtain ⟨p,hp⟩ := hf.small
  apply hf.fromStack
  intro d k hdk
  refine ⟨.seq (scan k d (bitTest id) id) (clearStack k),
    Polynomial.C 6 * p + Polynomial.C 2, fun x s h => ?_⟩
  have he := runScan hdk.ne' (bitTest id) id (update s k (f x)) (u x) (false :: v x)
    (by rw [update_self, e]) (fun b hb => by rw [hu x b hb]; rfl) rfl
  rw [List.map_id, update_idem, update_of_ne hdk.ne] at he
  have h' := he.seq (runClear k _)
  rw [update_of_ne hdk.ne', update_self, update_comm hdk.ne, update_idem,
    ← h, update_eq_self] at h'
  apply h'.mono
  simp only [eval_add, eval_mul, eval_C, List.length_cons]
  have hlen := hp x
  rw [e, List.length_append, List.length_cons] at hlen
  omega

theorem Can.flat {A : Type} {u : X → A → W} (l : List A) (h : ∀ a, Can C (fun x => u x a)) :
    Can C (fun x => l.flatMap (u x)) := by
  induction l with
  | nil => exact Can.const C []
  | cons a l ih => exact (h a).append ih

def Easy (C : Env X) (p : X → Prop) := Can C (fun x => [decide (p x)])

variable {p q : X → Prop}

theorem Easy.congr (h : Easy C p) (e : ∀ x, p x ↔ q x) : Easy C q := by
  rw [← funext (fun x => propext (e x))]
  exact h

theorem Easy.fixed (C : Env X) (p : Prop) : Easy C (fun _ => p) := Can.const C [decide p]

theorem Can.test (h : Can C f) (b : Test) : Easy C (fun x => b (f x).head? = true) := by
  apply (h.headIf b (Can.const C [true]) (Can.const C [false])).eqTo
  intro x
  cases e : b (f x).head? <;> simp [e]

theorem Easy.choose (h : Easy C p) (hu : Can C f) (hv : Can C g) :
    Can C (fun x => if p x then f x else g x) := by
  unfold Easy at h
  apply (h.headIf (bitTest id) hu hv).eqTo
  intro x
  simp [bitTest]

theorem Easy.and (h : Easy C p) (k : Easy C q) : Easy C (fun x => p x ∧ q x) := by
  apply (h.choose k (Can.const C [false])).eqTo
  intro x
  by_cases e : p x <;> simp [e]

theorem Easy.or (h : Easy C p) (k : Easy C q) : Easy C (fun x => p x ∨ q x) := by
  apply (h.choose (Can.const C [true]) k).eqTo
  intro x
  by_cases e : p x <;> simp [e]

theorem Easy.neg (h : Easy C p) : Easy C (fun x => ¬ p x) := by
  apply (h.choose (Can.const C [false]) (Can.const C [true])).eqTo
  intro x
  by_cases e : p x <;> simp [e]

theorem Can.lenLe (hf : Can C f) (hg : Can C g) :
    Easy C (fun x => (f x).length ≤ (g x).length) := by
  apply ((hf.drop hg).test Option.isNone).congr
  intro x
  simp

theorem Can.lenEq (hf : Can C f) (hg : Can C g) :
    Easy C (fun x => (f x).length = (g x).length) :=
  ((hf.lenLe hg).and (hg.lenLe hf)).congr (fun _ => le_antisymm_iff.symm)

def inputEnv (ea : X → W) : Env X where
  size x := (ea x).length
  top := 1
  arg x _ := some (ea x)

theorem canInput (ea : X → W) : Can (inputEnv ea) ea :=
  Can.reg 0 (by exact Nat.zero_lt_one) (fun _ => rfl)
    ⟨Polynomial.X, fun x => by rw [eval_X]; exact le_rfl⟩

theorem machineOfCan {ea : X → W} {eb : Y → W} {r : X → Y}
    (h : Can (inputEnv ea) (fun x => eb (r x))) :
    Nonempty (Turing.TM2ComputableInPolyTime ea eb r) := by
  obtain ⟨a,p,ha⟩ := h 1 2 (Env.free_ge le_rfl) (by exact Nat.le_succ 1) (by decide)
  obtain ⟨q,hq⟩ := h.small
  apply compile (a.seq ((clearStack 0).seq (move 1 0)))
    (p + ((Polynomial.C 2 * Polynomial.X + 1) + (Polynomial.C 4 * q + 1)))
  intro x
  have he : Ok (inputEnv ea) x (singleWord (ea x)) 2 := by
    constructor
    · intro i hi v hv
      change i < 1 at hi
      change some (ea x) = some v at hv
      simp [singleWord, show i = 0 by omega, Option.some.inj hv]
    · intro i hi
      simp [singleWord, blank, show i ≠ 0 by omega]
  have h' := ha x _ he
  simp only [singleWord, update_of_ne (by decide : 1 ≠ (0 : ℕ)),
    blank, List.append_nil] at h'
  have hr := h'.seq ((runClear 0 _).seq (runMove (by decide : 1 ≠ (0 : ℕ)) _))
  simp only [update_self, update_of_ne (by decide : 0 ≠ (1 : ℕ)),
    update_of_ne (by decide : 1 ≠ (0 : ℕ)), List.append_nil, List.reverse_reverse,
    List.length_reverse, update_comm (by decide : 1 ≠ (0 : ℕ)), update_idem] at hr
  have heq : update blank 1 [] = blank := update_eq_self 1 blank
  change Run _ _ (update (update blank 0 (eb (r x))) 1 []) _ at hr
  rw [update_comm (by decide : 0 ≠ (1 : ℕ)), heq] at hr
  apply hr.mono
  simp only [inputEnv, eval_add, eval_mul, eval_C, eval_X, eval_one]
  have hl := hq x
  simp only [inputEnv] at hl
  omega

end M43720

/- A loop can visit each index in order while exposing its remaining
encoded suffix to a polynomial time body. This also works for nested loops. -/

namespace M43720

open Function Polynomial

variable {X Y : Type} {C : Env X} {B : Env Y} {f : X → W}

structure Ext (C : Env X) (B : Env Y) (π : Y → X) : Prop where
  size : ∀ y, B.size y = C.size (π y)
  top : C.top ≤ B.top
  free : ∀ i, B.Free i → C.Free i
  args : ∀ y i, i < C.top → B.arg y i = C.arg (π y) i

theorem Can.pull {π : Y → X} (hf : Can C f) (h : Ext C B π) : Can B (fun y => f (π y)) := by
  intro d k hd hk hdk
  obtain ⟨a,p,ha⟩ := hf d k (h.free d hd) (h.top.trans hk) hdk
  refine ⟨a, p, fun y s hy => ?_⟩
  rw [h.size]
  apply ha
  refine ⟨fun i hi v hv => hy.inputs i (lt_of_lt_of_le hi h.top) v ?_, hy.empty⟩
  rw [h.args y i hi, hv]

theorem Easy.pull {π : Y → X} {p : X → Prop} (hf : Easy C p)
    (h : Ext C B π) : Easy B (fun y => p (π y)) := Can.pull hf h

def enumWord (n : ℕ) (o : Fin n → W) := (List.finRange n).flatMap o

theorem runEnum (k d : ℕ) (a : Pgm) (s : Mem) (n : ℕ) (f : ℕ → W) (o : Fin n → W) (t : ℕ)
    (hf : f n = [false]) (hg : ∀ i : Fin n, (f i.val).head? = some true)
    (ha : ∀ (i : Fin n) (v : W), Run a (update (update s d v) k (f i.val))
      (update (update s d ((o i).reverse ++ v)) k (f (i.val + 1))) t) (v : W) :
    Run (.loop k (bitTest id) a) (update (update s d v) k (f 0))
      (update (update s d ((enumWord n o).reverse ++ v)) k [false]) (n*(1+t) + 1) := by
  induction n generalizing f v with
  | zero =>
    rw [hf, Nat.zero_mul, Nat.zero_add]
    change Run _ _ (update (update s d v) k [false]) _
    exact Run.stop (by rw [update_self]; rfl)
  | succ n ih =>
    have h0 := ha 0 v
    have h' := ih (fun j => f (j+1)) (fun j => o j.succ) hf
      (fun j => hg j.succ) (fun j => ha j.succ) ((o 0).reverse ++ v)
    have hs := Run.more (f := bitTest id) (i := k) (by
      rw [update_self, hg 0]
      rfl) h0 h'
    simp only [enumWord, List.finRange_succ, List.flatMap_cons, List.flatMap_map,
      List.reverse_append, List.append_assoc] at hs ⊢
    exact hs.mono (by rw [Nat.succ_mul]; omega)

abbrev Indices (n : X → ℕ) := Σ x, Fin (n x)

def Env.addArg (C : Env X) (k : ℕ) (π : Y → X) (g : Y → W) : Env Y where
  size y := C.size (π y)
  top := k+1
  arg y i := if i = k then some (g y) else if i < C.top then C.arg (π y) i else none
  spare := C.Free

structure Traversal (C : Env X) (n : X → ℕ) (u : X → ℕ → W) : Prop where
  start : Can C (fun x => u x 0)
  count : ∀ x, n x ≤ (u x 0).length
  short : ∀ x (i : Fin (n x)), (u x i.val).length ≤ (u x 0).length
  done : ∀ x, u x (n x) = [false]
  live : ∀ x (i : Fin (n x)), (u x i.val).head? = some true
  step : ∀ k : ℕ, ∃ (b : Pgm) (p : Polynomial ℕ), ∀ x (i : Fin (n x)) (s : Mem),
    Run b (update s k (u x i.val)) (update s k (u x (i.val+1))) (p.eval (C.size x))

def within {n : X → ℕ} (u : X → ℕ → W) (z : Indices n) := u z.1 z.2.val

theorem Can.enum {n : X → ℕ} {u : X → ℕ → W} {o : ∀ x, Fin (n x) → W}
    (h : Traversal C n u)
    (body : ∀ (B : Env (Indices n)), Ext C B Sigma.fst → Can B (within (n := n) u) →
      Can B (fun z => o z.1 z.2)) :
    Can C (fun x => enumWord (n x) (o x)) := by
  intro d k hd hk hdk
  let D := C.addArg k (Sigma.fst : Indices n → X) (within u)
  obtain ⟨p,hp⟩ := h.start.small
  have hreg : Can D (within u) := by
    apply Can.reg k (by exact Nat.lt_succ_self _)
    · intro z
      simp [D, Env.addArg]
    · exact ⟨p, fun z => (h.short z.1 z.2).trans (hp z.1)⟩
  have ext : Ext C D Sigma.fst := by
    refine ⟨fun _ => rfl, le_trans hk (Nat.le_succ _), ?_, ?_⟩
    · intro i hi hi'
      exact (hi (show i < k+1 by omega)).1 hi'
    · intro y i hi
      simp [D, Env.addArg, show i ≠ k by omega, hi]
  have hdf : D.Free d := by
    intro _
    refine ⟨hd, fun y => ?_⟩
    simp only [D, Env.addArg, if_neg hdk.ne]
    split
    · next h' => exact (hd h').2 _
    · rfl
  obtain ⟨a,q,ha⟩ := body D ext hreg d (k+1) hdf le_rfl (by omega)
  obtain ⟨c,r,hc⟩ := h.start.forward hk
  obtain ⟨b,t,hb⟩ := h.step k
  refine ⟨.seq c (.seq (.loop k (bitTest id) (.seq a b)) (.pop k)),
    r + ((p * (1+(q+t)) + 1) + 1), fun x s hs => ?_⟩
  have hh : ∀ (i : Fin (n x)) (v : W),
      Run (.seq a b) (update (update s d v) k (u x i.val))
        (update (update s d ((o x i).reverse ++ v)) k (u x (i.val+1)))
        (q.eval (C.size x)+t.eval (C.size x)) := by
    intro i v
    have ho : Ok D ⟨x,i⟩ (update (update s d v) k (u x i.val)) (k+1) := by
      constructor
      · intro j hj w hw
        simp only [D, Env.addArg, within] at hw
        split at hw
        · next he =>
          subst j
          rw [update_self]
          exact Option.some.inj hw
        · next he =>
          rw [update_of_ne he]
          by_cases hj' : j < C.top
          · rw [if_pos hj'] at hw
            exact (hs.write hd hdk v).inputs j hj' w hw
          · rw [if_neg hj'] at hw
            contradiction
      · exact (((hs.write hd hdk v).relax (Nat.le_succ k)).write
          (Env.free_ge hk) (Nat.lt_succ_self _) _).empty
    have h' := ha _ _ ho
    rw [update_of_ne hdk.ne, update_self, update_comm hdk.ne', update_idem] at h'
    exact h'.seq (hb x i _)
  have he := runEnum k d (.seq a b) s (n x) (u x) (o x) _ (h.done x) (h.live x) hh (s d)
  rw [update_eq_self] at he
  have hr := he.seq (Run.pop (i := k))
  rw [update_self, List.tail_cons, update_idem, update_comm hdk.ne, ← hs.empty k le_rfl,
    update_eq_self] at hr
  simp only [eval_add, eval_mul, eval_one]
  apply (hc x s hs).seq
  have he' := Nat.mul_le_mul_right (1 + (q.eval (C.size x)+t.eval (C.size x)))
    ((h.count x).trans (hp x))
  exact hr.mono (by omega)

end M43720

/- Traverse the clause list and the input-length range. The latter
enumerates possible variable indices in descending order. -/

namespace M43720

open OMA.S_mo_43720 Function Polynomial

abbrev Row (φ : Formula3) := Fin φ.length
def cols (φ : Formula3) := (encodeFormula3 φ).length
abbrev Col (φ : Formula3) := Fin (cols φ)
abbrev Cell (φ : Formula3) := Row φ × Col φ

def rowCode (φ : Formula3) (i : ℕ) := encodeFormula3 (φ.drop i)
def colCode (φ : Formula3) (j : ℕ) := encodeNat (cols φ - j)
def unary (n : ℕ) := List.replicate n true

theorem enc_cons (a : Clause3) (φ : Formula3) :
    encodeFormula3 (a :: φ) =
    true :: (encodeLit a.1 ++ (encodeLit a.2.1 ++ (encodeLit a.2.2 ++ encodeFormula3 φ))) := by
  simp [encodeFormula3, encodeClause3, List.append_assoc]

theorem rowCode_step (φ : Formula3) (i : Row φ) :
    rowCode φ i.val = true :: (encodeLit (φ.get i).1 ++ (encodeLit (φ.get i).2.1 ++
      (encodeLit (φ.get i).2.2 ++ rowCode φ (i.val+1)))) := by
  unfold rowCode
  rw [List.drop_eq_getElem_cons i.isLt, enc_cons]
  rfl

theorem colCode_step (φ : Formula3) (i : Col φ) :
    colCode φ i.val = true :: colCode φ (i.val+1) := by
  unfold colCode encodeNat
  rw [show cols φ - i.val = cols φ - (i.val + 1) + 1 by omega, List.replicate_succ,
    List.cons_append]

theorem colCode_rev (φ : Formula3) (i : Col φ) :
    (colCode φ i.val).tail = encodeNat i.rev.val := by
  rw [colCode_step, List.tail_cons, Fin.val_rev]
  rfl

theorem enc_lit_length (a : Lit) : (encodeLit a).length = a.1+2 := by
  simp [encodeLit, encodeNat]

theorem cols_bounds (φ : Formula3) : φ.length < cols φ := by
  induction φ with
  | nil => exact Nat.zero_lt_one
  | cons a φ ih =>
    unfold cols at *
    rw [enc_cons]
    simp only [List.length_cons, List.length_append]
    omega

theorem rowCode_short (φ : Formula3) (i : ℕ) : (rowCode φ i).length ≤ cols φ := by
  unfold rowCode cols encodeFormula3
  conv_rhs => rw [← List.take_append_drop i φ]
  rw [List.flatMap_append]
  simp only [List.length_append]
  omega

theorem rowCode_strict (φ : Formula3) {i j : ℕ} (h : i < j) (hj : j ≤ φ.length) :
    (rowCode φ j).length < (rowCode φ i).length := by
  induction j with
  | zero => omega
  | succ j ih =>
    have hs : (rowCode φ (j+1)).length < (rowCode φ j).length := by
      have he := rowCode_step φ ⟨j, by omega⟩
      simp only at he
      rw [he]
      simp only [List.length_cons, List.length_append]
      omega
    by_cases e : i = j
    · exact e.symm ▸ hs
    · exact lt_trans hs (ih (by omega) (by omega))

theorem rowCode_inj (φ : Formula3) {i j : ℕ} (hi : i ≤ φ.length) (hj : j ≤ φ.length) :
    (rowCode φ i).length = (rowCode φ j).length ↔ i = j := by
  refine ⟨fun he => ?_, fun e => by rw [e]⟩
  rcases lt_trichotomy i j with h | h | h
  · exact ((rowCode_strict φ h hj).ne he.symm).elim
  · exact h
  · exact ((rowCode_strict φ h hi).ne he).elim

theorem rowCode_end (φ : Formula3) : rowCode φ φ.length = [false] := by
  simp [rowCode, encodeFormula3]

theorem row_bounds (φ : Formula3) (i : Row φ) :
    (φ.get i).1.1 < cols φ ∧ (φ.get i).2.1.1 < cols φ ∧ (φ.get i).2.2.1 < cols φ := by
  have h := rowCode_short φ i.val
  rw [rowCode_step] at h
  simp only [List.length_cons, List.length_append, enc_lit_length] at h
  omega

def skipLit (k : ℕ) := Pgm.seq (.pop k) (.seq (skipBits k (bitTest id)) (.pop k))

theorem runLit (k : ℕ) (a : Lit) (v : W) (s : Mem) :
    Run (skipLit k) (update s k (encodeLit a ++ v)) (update s k v) (2*a.1+3) := by
  have h1 := Run.pop (i := k) (s := update s k (encodeLit a ++ v))
  simp only [encodeLit, encodeNat, List.cons_append, List.append_assoc,
    List.tail_cons, update_self, update_idem] at h1
  have h2 := runSkip k (bitTest id) (update s k (unary a.1 ++ false :: v)) (unary a.1)
    (false :: v) (update_self ..)
    (fun b hb => by rw [(List.mem_replicate.mp hb).2]; rfl) rfl
  rw [update_idem] at h2
  have h3 := Run.pop (i := k) (s := update s k (false :: v))
  rw [update_self, List.tail_cons, update_idem] at h3
  simp only [encodeLit, encodeNat, List.cons_append, List.append_assoc]
  apply (h1.seq (h2.seq h3)).mono
  simp only [unary, List.length_replicate]
  omega

variable {X : Type} {C : Env X} {F : X → Formula3}

theorem rowsTraverse (h : Can C (fun x => encodeFormula3 (F x))) :
    Traversal C (fun x => (F x).length) (fun x => rowCode (F x)) := by
  obtain ⟨p,hp⟩ := h.small
  refine ⟨h, fun x => (cols_bounds (F x)).le, fun x i => rowCode_short (F x) _,
    fun x => rowCode_end _, ?_, ?_⟩
  · intro x i
    rw [rowCode_step]
    rfl
  · intro k
    refine ⟨.seq (.pop k) (.seq (skipLit k) (.seq (skipLit k) (skipLit k))),
      Polynomial.C 6 * p + Polynomial.C 10, fun x i s => ?_⟩
    let a := (F x).get i
    let v := rowCode (F x) (i.val+1)
    rw [rowCode_step]
    have h1 := Run.pop (i := k) (s := update s k
      (true :: (encodeLit a.1 ++ (encodeLit a.2.1 ++ (encodeLit a.2.2 ++ v)))))
    rw [update_self, List.tail_cons, update_idem] at h1
    have h2 := (runLit k a.1 (encodeLit a.2.1 ++ (encodeLit a.2.2 ++ v)) s).seq
      ((runLit k a.2.1 (encodeLit a.2.2 ++ v) s).seq (runLit k a.2.2 v s))
    apply (h1.seq h2).mono
    simp only [eval_add, eval_mul, eval_C]
    obtain ⟨ha,hb,hc⟩ := row_bounds (F x) i
    have he : cols (F x) ≤ p.eval (C.size x) := hp x
    unfold a
    omega

theorem colsTraverse (h : Can C (fun x => encodeFormula3 (F x))) :
    Traversal C (fun x => cols (F x)) (fun x => colCode (F x)) := by
  constructor
  · apply ((h.map (fun _ => true)).append (Can.const C [false])).eqTo
    intro x
    simp [colCode, encodeNat, cols]
  · intro x
    simp [colCode, encodeNat]
  · intro x i
    simp [colCode, encodeNat]
  · intro x
    simp [colCode, encodeNat]
  · intro x i
    rw [colCode_step]
    rfl
  · intro k
    refine ⟨.pop k, 1, fun x i s => ?_⟩
    rw [Polynomial.eval_one, colCode_step]
    have hh := Run.pop (i := k) (s := update s k (true :: colCode (F x) (i.val+1)))
    rwa [update_self, List.tail_cons, update_idem] at hh

theorem parseLit {a : X → Lit} {v : X → W}
    (h : Can C (fun x => encodeLit (a x) ++ v x)) :
    Easy C (fun x => (a x).2 = true) ∧ Can C (fun x => unary (a x).1) ∧ Can C v := by
  have ht : Can C (fun x => unary (a x).1 ++ false :: v x) :=
    h.tail.eqTo (fun x => by simp [encodeLit, encodeNat, unary])
  have hu := ht.takeOnes (u := fun x => unary (a x).1) (v := v)
    (fun x => rfl) (fun _ _ hm => (List.mem_replicate.mp hm).2)
  refine ⟨h.test (bitTest id), hu, (ht.drop hu).tail.eqTo ?_⟩
  intro x
  simp

end M43720

/- Boundary, adjacency and literal tests on cells of the grid. -/

namespace M43720

open OMA.S_mo_43720

variable {X Y Z : Type} {C : Env X} {B : Env Y} {D : Env Z} {F : X → Formula3}

theorem Ext.trans {π : Y → X} {ρ : Z → Y} (a : Ext C B π) (b : Ext B D ρ) :
    Ext C D (fun z => π (ρ z)) where
  size z := (b.size z).trans (a.size (ρ z))
  top := a.top.trans b.top
  free i h := a.free i (b.free i h)
  args z i h := (b.args z i (lt_of_lt_of_le h a.top)).trans (a.args _ i h)

def Hit (c : Clause3) (j : ℕ) (b : Bool) : Prop :=
  c.1 = (j,b) ∨ c.2.1 = (j,b) ∨ c.2.2 = (j,b)

structure View (C : Env X) (F : X → Formula3) (z : ∀ x, Cell (F x)) : Prop where
  input : Can C (fun x => encodeFormula3 (F x))
  row : Can C (fun x => rowCode (F x) (z x).1.val)
  col : Can C (fun x => encodeNat (z x).2.val)

variable {z w : ∀ x, Cell (F x)}

theorem View.pull {π : Y → X} (h : View C F z) (e : Ext C B π) :
    View B (fun y => F (π y)) (fun y => z (π y)) :=
  ⟨h.input.pull e, h.row.pull e, h.col.pull e⟩

theorem parseCheck {a : X → Lit} {v : X → W} {j : X → ℕ}
    (h : Can C (fun x => encodeLit (a x) ++ v x))
    (hn : Can C (fun x => encodeNat (j x))) :
    Can C v ∧ ∀ b : Bool, Easy C (fun x => a x = (j x,b)) := by
  obtain ⟨hs,hu,hv⟩ := parseLit h
  have he : Easy C (fun x => (a x).1 = j x) := by
    apply ((hu.append (Can.const C [false])).lenEq hn).congr
    intro x
    simp [unary, encodeNat]
  refine ⟨hv, fun b => ?_⟩
  cases b
  · exact (he.and hs.neg).congr (fun x => by simp [Prod.ext_iff])
  · exact (he.and hs).congr (fun x => by simp [Prod.ext_iff])

theorem View.parsed (h : View C F z) :
    Can C (fun x => rowCode (F x) ((z x).1.val+1)) ∧
    ∀ b : Bool, Easy C (fun x => Hit ((F x).get (z x).1) (z x).2.val b) := by
  let a := fun x => (F x).get (z x).1
  let v := fun x => rowCode (F x) ((z x).1.val+1)
  have h1 : Can C (fun x => encodeLit (a x).1 ++ (encodeLit (a x).2.1 ++
      (encodeLit (a x).2.2 ++ v x))) := by
    apply h.row.tail.eqTo
    intro x
    rw [rowCode_step]
    rfl
  obtain ⟨h2,e1⟩ := parseCheck h1 h.col
  obtain ⟨h3,e2⟩ := parseCheck h2 h.col
  obtain ⟨h4,e3⟩ := parseCheck h3 h.col
  exact ⟨h4, fun b => (e1 b).or ((e2 b).or (e3 b))⟩

theorem View.first (h : View C F z) : Easy C (fun x => (z x).2.val = 0) := by
  apply (h.col.lenEq (Can.const C [false])).congr
  intro x
  simp [encodeNat]

theorem View.last (h : View C F z) :
    Easy C (fun x => (z x).2.val + 1 = cols (F x)) := by
  apply (h.col.lenEq h.input).congr
  intro x
  simp [encodeNat, cols]

theorem View.bottom (h : View C F z) :
    Easy C (fun x => (z x).1.val + 1 = (F x).length) := by
  apply (h.parsed.1.lenEq (Can.const C [false])).congr
  intro x
  rw [← rowCode_end (F x)]
  exact rowCode_inj _ (z x).1.isLt le_rfl

theorem View.rowEq (h : View C F z) (g : View C F w) :
    Easy C (fun x => (z x).1.val = (w x).1.val) := by
  apply (h.row.lenEq g.row).congr
  intro x
  exact rowCode_inj _ (z x).1.isLt.le (w x).1.isLt.le

theorem View.rowNext (h : View C F z) (g : View C F w) :
    Easy C (fun x => (z x).1.val + 1 = (w x).1.val) := by
  apply (h.parsed.1.lenEq g.row).congr
  intro x
  exact rowCode_inj _ (z x).1.isLt (w x).1.isLt.le

theorem View.colEq (h : View C F z) (g : View C F w) :
    Easy C (fun x => (z x).2.val = (w x).2.val) := by
  apply (h.col.lenEq g.col).congr
  intro x
  simp [encodeNat]

theorem View.colNext (h : View C F z) (g : View C F w) :
    Easy C (fun x => (z x).2.val + 1 = (w x).2.val) := by
  apply ((h.col.append (Can.const C [false])).lenEq g.col).congr
  intro x
  simp [encodeNat]

theorem View.eq (h : View C F z) (g : View C F w) : Easy C (fun x => z x = w x) := by
  apply ((h.rowEq g).and (h.colEq g)).congr
  intro x
  simp [Prod.ext_iff, Fin.ext_iff]

def cells (φ : Formula3) : List (Cell φ) :=
  (List.finRange φ.length).product ((List.finRange (cols φ)).map Fin.rev)

theorem cells_all (φ : Formula3) (u : Cell φ) : u ∈ cells φ := by
  rcases u with ⟨i,j⟩
  exact List.mem_product.mpr ⟨List.mem_finRange i,
    List.mem_map.mpr ⟨j.rev, List.mem_finRange _, Fin.rev_involutive _⟩⟩

theorem cells_nodup (φ : Formula3) : (cells φ).Nodup :=
  (List.nodup_finRange _).product ((List.nodup_finRange _).map Fin.rev_involutive.injective)

theorem flat_product {A B : Type} (r : List A) (s : List B) (o : A × B → W) :
    (r.product s).flatMap o = r.flatMap (fun a => s.flatMap (fun b => o (a,b))) := by
  induction r with
  | nil => rfl
  | cons a r ih =>
    have h : (a :: r).product s = s.map (Prod.mk a) ++ r.product s := List.product_cons _ _ _
    simp only [h, List.flatMap_append, List.flatMap_map, ih, List.flatMap_cons]

theorem Can.cells {o : ∀ x, Cell (F x) → W} (h : Can C (fun x => encodeFormula3 (F x)))
    (body : ∀ (Y : Type) (B : Env Y) (π : Y → X) (z : ∀ y, Cell (F (π y))),
      Ext C B π → View B (fun y => F (π y)) z → Can B (fun y => o (π y) (z y))) :
    Can C (fun x => (M43720.cells (F x)).flatMap (o x)) := by
  simp only [M43720.cells, flat_product, List.flatMap_map]
  apply Can.enum (rowsTraverse h) (o := fun x i =>
    (List.finRange (cols (F x))).flatMap (fun j => o x (i,j.rev)))
  intro B e hrow
  apply Can.enum (colsTraverse (h.pull e)) (o := fun y j => o y.1 (y.2, j.rev))
  intro D e' hcol
  apply body _ D _ (fun z => (z.1.2, z.2.rev)) (e.trans e')
  refine ⟨h.pull (e.trans e'), hrow.pull e', hcol.tail.eqTo ?_⟩
  intro y
  exact colCode_rev _ _

end M43720

/- Number vertices by the product enumeration. A finite tile pattern
with feasible edge tests can emit the full adjacency matrix by two
nested traversals of this enumeration. -/

namespace M43720

open OMA.S_mo_43720
open scoped Classical

abbrev Vertex (A : Type) (φ : Formula3) := Cell φ × A

structure Pattern (A : Type) where
  edge : ∀ φ, Vertex A φ → Vertex A φ → Prop
  swap : ∀ φ x y, edge φ x y → edge φ y x
  irr : ∀ φ x, ¬ edge φ x x
  easy : ∀ {X : Type} {C : Env X} {F : X → Formula3} {z w : ∀ x, Cell (F x)},
    View C F z → View C F w → ∀ a b : A,
    Easy C (fun x => edge (F x) (z x, a) (w x, b))

variable {A : Type} [Fintype A]

noncomputable def labels (A : Type) [Fintype A] := (Finset.univ : Finset A).toList
noncomputable def vertices (A : Type) [Fintype A] (φ : Formula3) :=
  (cells φ).product (labels A)

noncomputable def number (A : Type) [Fintype A] (φ : Formula3) :
    Fin (vertices A φ).length ≃ Vertex A φ :=
  Equiv.ofBijective (vertices A φ).get (by
    constructor
    · exact ((cells_nodup φ).product (Finset.nodup_toList _)).injective_get
    · rintro ⟨z,a⟩
      exact List.get_of_mem (List.mem_product.mpr ⟨cells_all _ _, by simp [labels]⟩))

noncomputable def Pattern.graph (P : Pattern A) (φ : Formula3) : FinGraph where
  n := (vertices A φ).length
  adj i j := decide (P.edge φ (number A φ i) (number A φ j))
  symm i j := by
    have e := propext (Iff.intro (P.swap φ (number A φ i) (number A φ j))
      (P.swap φ (number A φ j) (number A φ i)))
    simp [e]
  loopless i := by simp [P.irr]

theorem Pattern.adj (P : Pattern A) (φ : Formula3) (i j : Fin (vertices A φ).length) :
    (P.graph φ).adj i j = true ↔ P.edge φ (number A φ i) (number A φ j) :=
  decide_eq_true_iff

theorem Can.vertices {X : Type} {C : Env X} {F : X → Formula3}
    {o : ∀ x, Vertex A (F x) → W} (h : Can C (fun x => encodeFormula3 (F x)))
    (body : ∀ (Y : Type) (B : Env Y) (π : Y → X) (z : ∀ y, Cell (F (π y))),
      Ext C B π → View B (fun y => F (π y)) z → ∀ a : A, Can B (fun y => o (π y) (z y, a))) :
    Can C (fun x => (M43720.vertices A (F x)).flatMap (o x)) := by
  simp only [M43720.vertices, flat_product]
  apply Can.cells (o := fun x c => (labels A).flatMap (fun a => o x (c,a))) h
  intro Y B π z e v
  exact Can.flat (u := fun y a => o (π y) (z y, a)) (labels A) (body Y B π z e v)

noncomputable def matrixWord (P : Pattern A) (φ : Formula3) (l : List (Vertex A φ)) :=
  l.flatMap (fun a => l.flatMap (fun b => [decide (P.edge φ a b)]))

theorem matrix_can (P : Pattern A) :
    Can (inputEnv encodeFormula3) (fun φ => matrixWord P φ (vertices A φ)) := by
  apply Can.vertices (F := id) (o := fun φ a =>
    (vertices A φ).flatMap (fun b => [decide (P.edge φ a b)])) (canInput _)
  intro Y B π z _ v a
  apply Can.vertices (o := fun y b => [decide (P.edge (π y) (z y,a) b)]) v.input
  intro Z D ρ w e v' b
  exact P.easy (v.pull e) v' a b

theorem flatten_const {T : Type} (u : List T) (k : ℕ) :
    u.flatMap (fun _ => unary k) = unary (u.length * k) := by
  induction u with
  | nil => simp [unary]
  | cons t u ih =>
    rw [List.flatMap_cons, ih, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact (List.replicate_add _ _ _).symm

theorem cost_can (k : ℕ) :
    Can (inputEnv encodeFormula3) (fun φ => encodeNat ((cells φ).length*k)) := by
  have h : Can (inputEnv encodeFormula3) (fun φ =>
      (cells φ).flatMap (fun _ => unary k)) :=
    Can.cells (F := id) (o := fun _ _ => unary k) (canInput _) (fun _ B _ _ _ _ => Can.const B _)
  apply (h.append (Can.const _ [false])).eqTo
  intro x
  rw [flatten_const]
  rfl

theorem flat_single {T : Type} (l : List T) (f : T → Bool) :
    l.flatMap (fun i => [f i]) = l.map f := by
  induction l <;> simp_all

theorem matrix_eq (P : Pattern A) (φ : Formula3) :
    (List.finRange (P.graph φ).n).flatMap (fun i =>
      (List.finRange (P.graph φ).n).map fun j => (P.graph φ).adj i j) =
      matrixWord P φ (vertices A φ) := by
  let l := vertices A φ
  let f : Vertex A φ → Vertex A φ → Bool := fun a b => decide (P.edge φ a b)
  have h : (List.finRange l.length).map (number A φ) = l := List.map_get_finRange _
  change (List.finRange l.length).flatMap (fun i =>
    (List.finRange l.length).map (fun j => f (number A φ i) (number A φ j))) =
    l.flatMap (fun a => l.flatMap (fun b => [f a b]))
  conv_rhs => rw [← h]
  simp only [List.flatMap_map, flat_single]

noncomputable def Pattern.reduce (P : Pattern A) (k : ℕ) (φ : Formula3) :=
  (P.graph φ, (cells φ).length * k)

theorem Pattern.poly (P : Pattern A) (k : ℕ) :
    Nonempty (Turing.TM2ComputableInPolyTime encodeFormula3 encodeInstance (P.reduce k)) := by
  apply machineOfCan
  apply (((cost_can (labels A).length).append (cost_can k)).append (matrix_can P)).eqTo
  intro φ
  have hn : (P.graph φ).n = (cells φ).length * (labels A).length := List.length_product _ _
  unfold encodeInstance Pattern.reduce
  dsimp only
  rw [matrix_eq, hn]

end M43720

/- Tile data. Signals 0, 1, 2, 3, 4 are north, west, center, south, east.
The other nine signals are internal to three four-NAND XOR circuits.
Each NAND uses three clauses. Four more clauses handle initialization,
vertical equality and the horizontal request. A wire specifies direction
(local, east, south), signal, cycle slot and sign. -/

namespace M43720

abbrev Sig := Fin 14
abbrev Slot := Fin 22
abbrev Check := (Fin 12 × Fin 3) ⊕ Fin 4
abbrev Dir := Fin 3

structure Wire where
  dir : Dir
  sig : Sig
  slot : Slot
  bit : Bool
  deriving DecidableEq

def dx (d : Dir) : ℕ := if d = 1 then 1 else 0
def dy (d : Dir) : ℕ := if d = 2 then 1 else 0

def gate (i : Fin 12) : Sig × Sig × Sig :=
  match i.val with
  | 0 => (0,1,5)
  | 1 => (0,5,6)
  | 2 => (1,5,7)
  | 3 => (6,7,2)
  | 4 => (1,2,8)
  | 5 => (1,8,9)
  | 6 => (2,8,10)
  | 7 => (9,10,3)
  | 8 => (0,2,11)
  | 9 => (0,11,12)
  | 10 => (2,11,13)
  | _ => (12,13,4)

def coreTab (j : ℕ) : List Wire :=
  match j with
  | 0 => [⟨0, 0, 14, false⟩, ⟨0, 1, 14, false⟩, ⟨0, 5, 12, false⟩]
  | 1 => [⟨0, 0, 12, true⟩, ⟨0, 5, 16, true⟩]
  | 2 => [⟨0, 1, 16, true⟩, ⟨0, 5, 8, true⟩]
  | 3 => [⟨0, 0, 10, false⟩, ⟨0, 5, 18, false⟩, ⟨0, 6, 12, false⟩]
  | 4 => [⟨0, 0, 8, true⟩, ⟨0, 6, 14, true⟩]
  | 5 => [⟨0, 5, 20, true⟩, ⟨0, 6, 8, true⟩]
  | 6 => [⟨0, 1, 18, false⟩, ⟨0, 5, 6, false⟩, ⟨0, 7, 12, false⟩]
  | 7 => [⟨0, 1, 20, true⟩, ⟨0, 7, 10, true⟩]
  | 8 => [⟨0, 5, 4, true⟩, ⟨0, 7, 16, true⟩]
  | 9 => [⟨0, 6, 4, false⟩, ⟨0, 7, 20, false⟩, ⟨0, 2, 10, false⟩]
  | 10 => [⟨0, 6, 2, true⟩, ⟨0, 2, 12, true⟩]
  | 11 => [⟨0, 7, 0, true⟩, ⟨0, 2, 8, true⟩]
  | 12 => [⟨0, 1, 0, false⟩, ⟨0, 2, 6, false⟩, ⟨0, 8, 16, false⟩]
  | 13 => [⟨0, 1, 2, true⟩, ⟨0, 8, 12, true⟩]
  | 14 => [⟨0, 2, 4, true⟩, ⟨0, 8, 20, true⟩]
  | 15 => [⟨0, 1, 4, false⟩, ⟨0, 8, 10, false⟩, ⟨0, 9, 14, false⟩]
  | 16 => [⟨0, 1, 6, true⟩, ⟨0, 9, 12, true⟩]
  | 17 => [⟨0, 8, 6, true⟩, ⟨0, 9, 16, true⟩]
  | 18 => [⟨0, 2, 2, false⟩, ⟨0, 8, 0, false⟩, ⟨0, 10, 16, false⟩]
  | 19 => [⟨0, 2, 0, true⟩, ⟨0, 10, 18, true⟩]
  | 20 => [⟨0, 8, 2, true⟩, ⟨0, 10, 14, true⟩]
  | 21 => [⟨0, 9, 2, false⟩, ⟨0, 10, 6, false⟩, ⟨0, 3, 14, false⟩]
  | 22 => [⟨0, 9, 4, true⟩, ⟨0, 3, 12, true⟩]
  | 23 => [⟨0, 10, 4, true⟩, ⟨0, 3, 16, true⟩]
  | 24 => [⟨0, 0, 6, false⟩, ⟨0, 2, 14, false⟩, ⟨0, 11, 10, false⟩]
  | 25 => [⟨0, 0, 4, true⟩, ⟨0, 11, 14, true⟩]
  | 26 => [⟨0, 2, 16, true⟩, ⟨0, 11, 6, true⟩]
  | 27 => [⟨0, 0, 2, false⟩, ⟨0, 11, 16, false⟩, ⟨0, 12, 12, false⟩]
  | 28 => [⟨0, 0, 0, true⟩, ⟨0, 12, 14, true⟩]
  | 29 => [⟨0, 11, 20, true⟩, ⟨0, 12, 10, true⟩]
  | 30 => [⟨0, 2, 18, false⟩, ⟨0, 11, 4, false⟩, ⟨0, 13, 10, false⟩]
  | 31 => [⟨0, 2, 20, true⟩, ⟨0, 13, 8, true⟩]
  | 32 => [⟨0, 11, 2, true⟩, ⟨0, 13, 12, true⟩]
  | 33 => [⟨0, 12, 2, false⟩, ⟨0, 13, 20, false⟩, ⟨0, 4, 12, false⟩]
  | 34 => [⟨0, 12, 0, true⟩, ⟨0, 4, 14, true⟩]
  | _ => [⟨0, 13, 0, true⟩, ⟨0, 4, 10, true⟩]

def maxWires (c : Check) : List Wire :=
  match c with
  | .inl (i,t) => coreTab (3*i.val+t.val)
  | .inr k => match k.val with
    | 0 => [⟨0, 1, 12, false⟩, ⟨0, 1, 12, true⟩]
    | 1 => [⟨0, 3, 4, false⟩, ⟨0, 3, 4, true⟩, ⟨2, 0, 18, true⟩]
    | 2 => [⟨0, 3, 2, false⟩, ⟨0, 3, 2, true⟩, ⟨2, 0, 20, false⟩]
    | _ => [⟨0, 4, 0, false⟩, ⟨0, 3, 18, false⟩, ⟨0, 3, 18, true⟩, ⟨1, 1, 10, true⟩]

abbrev Flags := Bool × Bool × Bool × Bool × Bool

def wires (m : Flags) (c : Check) : List Wire :=
  match c with
  | .inl (i,t) => coreTab (3*i.val+t.val)
  | .inr k =>
    let (first,bottom,last,neg,pos) := m
    match k.val with
    | 0 => [⟨0,1,12,true⟩] ++ if first then [] else [⟨0,1,12,false⟩]
    | 1 => [⟨0,3,4,false⟩, if bottom then ⟨0,3,4,true⟩ else ⟨2,0,18,true⟩]
    | 2 => [⟨0,3,2,true⟩, if bottom then ⟨0,3,2,false⟩ else ⟨2,0,20,false⟩]
    | _ => [⟨0,4,0,false⟩] ++ (if neg then [⟨0,3,18,false⟩] else []) ++
        (if pos then [⟨0,3,18,true⟩] else []) ++
        (if last || (pos && neg) then [] else [⟨1,1,10,true⟩])

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem wires_limit : ∀ (m : Flags) (c : Check),
    (wires m c).length ≤ 3 ∧ ∀ w ∈ wires m c, w ∈ maxWires c := by
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 4096 in
theorem wire_ports :
    ∀ (c : Check), ∀ w ∈ maxWires c, w.slot.val % 2 = 0 ∧
      ∀ (c' : Check), ∀ w' ∈ maxWires c',
        w.sig = w'.sig → w.slot = w'.slot → w.bit = w'.bit → c = c' ∧ w.dir = w'.dir := by
  decide +kernel

def accepts (a : Dir → Sig → Bool) (l : List Wire) :=
  ∃ w ∈ l, a w.dir w.sig = w.bit

def nandBit (a b : Bool) := !(a && b)

def GateOK (s : Sig → Bool) (i : Fin 12) :=
  s (gate i).2.2 = nandBit (s (gate i).1) (s (gate i).2.1)

def signature (i : Fin 12) (t : Fin 3) : List (Dir × Sig × Bool) :=
  let (a,b,c) := gate i
  if t = 0 then [(0,a,false),(0,b,false),(0,c,false)]
  else if t = 1 then [(0,a,true),(0,c,true)] else [(0,b,true),(0,c,true)]

theorem core_shape : ∀ i : Fin 12, ∀ t : Fin 3,
    (coreTab (3*i.val+t.val)).map (fun w => (w.dir,w.sig,w.bit)) = signature i t := by
  decide +kernel

theorem accepts_shape (a : Dir → Sig → Bool) (l : List Wire) :
    accepts a l ↔ ∃ u ∈ l.map (fun w => (w.dir,w.sig,w.bit)), a u.1 u.2.1 = u.2.2 := by
  simp [accepts]

theorem nand_spec (a b c : Bool) :
    ((a = false ∨ b = false ∨ c = false) ∧
    (a = true ∨ c = true) ∧ (b = true ∨ c = true)) ↔ c = nandBit a b := by
  cases a <;> cases b <;> cases c <;> decide

theorem accept_core (a : Dir → Sig → Bool) (m : Flags) (i : Fin 12) :
    (∀ t : Fin 3, accepts a (wires m (.inl (i,t)))) ↔ GateOK (a 0) i := by
  change (∀ t : Fin 3, accepts a (coreTab (3*i.val+t.val))) ↔ _
  simp only [accepts_shape, core_shape]
  unfold GateOK
  rw [← nand_spec]
  constructor
  · intro h
    have h₀ := h 0
    have h₁ := h 1
    have h₂ := h 2
    simp [signature, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 1 by decide] at h₀ h₁ h₂
    exact ⟨h₀,h₁,h₂⟩
  · rintro ⟨h₀,h₁,h₂⟩ t
    by_cases h : t = 0
    · simpa [signature, h] using h₀
    by_cases h' : t = 1
    · simpa [signature, h', show (1 : Fin 3) ≠ 0 by decide] using h₁
    · simpa [signature, h, h'] using h₂

theorem xor_spec (a b c d e f : Bool) (h₁ : c = nandBit a b) (h₂ : d = nandBit a c)
    (h₃ : e = nandBit b c) (h₄ : f = nandBit d e) : f = xor a b := by
  rw [h₄,h₃,h₂,h₁]
  cases a <;> cases b <;> rfl

theorem transfer (s : Sig → Bool) (h : ∀ i, GateOK s i) :
    s 3 = s 0 ∧ s 4 = s 1 := by
  have h₀ := xor_spec (s 0) (s 1) (s 5) (s 6) (s 7) (s 2) (h 0) (h 1) (h 2) (h 3)
  have h₁ := xor_spec (s 1) (s 2) (s 8) (s 9) (s 10) (s 3) (h 4) (h 5) (h 6) (h 7)
  have h₂ := xor_spec (s 0) (s 2) (s 11) (s 12) (s 13) (s 4) (h 8) (h 9) (h 10) (h 11)
  rw [h₁,h₂,h₀]
  cases s 0 <;> cases s 1 <;> decide

def fill (a b : Bool) (i : Sig) : Bool :=
  let c := xor a b
  let t := nandBit a b
  let u := nandBit b c
  let v := nandBit a c
  match i.val with
  | 0 | 3 => a
  | 1 | 4 => b
  | 2 => c
  | 5 => t
  | 6 => nandBit a t
  | 7 => nandBit b t
  | 8 => u
  | 9 => nandBit b u
  | 10 => nandBit c u
  | 11 => v
  | 12 => nandBit a v
  | _ => nandBit c v

theorem fill_gates : ∀ a b : Bool, ∀ i, GateOK (fill a b) i := by
  unfold GateOK
  decide +kernel

end M43720

/- The two crossing bits pass through unchanged. A horizontal request
can be dropped on a satisfying literal. With both signs of the current
variable present, no outgoing wire is needed. At external boundaries
unused vertical clauses are tautologies on the south bit. -/

namespace M43720

open OMA.S_mo_43720
open scoped Classical

def LocalRule (m : Flags) (a : Dir → Sig → Bool) : Prop :=
  (∀ i, GateOK (a 0) i) ∧
  (m.1 = true → a 0 1 = true) ∧
  (m.2.1 = false → a 0 3 = a 2 0) ∧
  (a 0 4 = true →
    (if a 0 3 then m.2.2.2.2 = true else m.2.2.2.1 = true) ∨
    (m.2.2.1 = false ∧ a 1 1 = true))

theorem fourChecks (p : Fin 4 → Prop) :
    (∀ k, p k) ↔ p 0 ∧ p 1 ∧ p 2 ∧ p 3 := by
  refine ⟨fun h => ⟨h 0,h 1,h 2,h 3⟩, ?_⟩
  rintro ⟨h₀,h₁,h₂,h₃⟩ k
  have h : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
  rcases h k with rfl|rfl|rfl|rfl <;> assumption

theorem accept_start (a : Dir → Sig → Bool) (m : Flags) :
    accepts a (wires m (.inr 0)) ↔ (m.1 = true → a 0 1 = true) := by
  rcases m with ⟨f,b,l,n,p⟩
  cases f <;> simp [wires, accepts]

theorem accept_down (a : Dir → Sig → Bool) (m : Flags) :
    (accepts a (wires m (.inr 1)) ∧ accepts a (wires m (.inr 2))) ↔
    (m.2.1 = false → a 0 3 = a 2 0) := by
  rcases m with ⟨f,b,l,n,p⟩
  cases b <;> simp [wires, accepts]
  cases a 0 3 <;> cases a 2 0 <;> simp

theorem accept_right (a : Dir → Sig → Bool) (m : Flags) :
    accepts a (wires m (.inr 3)) ↔
    (a 0 4 = true → (if a 0 3 then m.2.2.2.2 = true else m.2.2.2.1 = true) ∨
      (m.2.2.1 = false ∧ a 1 1 = true)) := by
  rcases m with ⟨f,b,l,n,p⟩
  cases l <;> cases n <;> cases p <;> simp [wires, accepts] <;>
    cases a 0 4 <;> cases a 0 3 <;> simp

theorem accept_iff (a : Dir → Sig → Bool) (m : Flags) :
    (∀ c, accepts a (wires m c)) ↔ LocalRule m a := by
  have e : (∀ c, accepts a (wires m c)) ↔
      (∀ i t, accepts a (wires m (.inl (i,t)))) ∧ ∀ k, accepts a (wires m (.inr k)) := by
    refine ⟨fun h => ⟨fun i t => h _, fun k => h _⟩, ?_⟩
    rintro ⟨h,g⟩ (⟨i,t⟩|k)
    · exact h i t
    · exact g k
  rw [e, fourChecks, ← @and_assoc (accepts a (wires m (.inr 1))) _ _, accept_down,
    accept_start, accept_right]
  simp only [accept_core, LocalRule]

noncomputable def flags (φ : Formula3) (z : Cell φ) : Flags :=
  (decide (z.2.val = 0), decide (z.1.val + 1 = φ.length), decide (z.2.val + 1 = cols φ),
   decide (Hit (φ.get z.1) z.2.val false), decide (Hit (φ.get z.1) z.2.val true))

abbrev Values := ℕ → ℕ → Sig → Bool

def nearby (A : Values) {φ : Formula3} (z : Cell φ) (d : Dir) : Sig → Bool :=
  A (z.1.val + dy d) (z.2.val + dx d)

def Solves (φ : Formula3) (A : Values) :=
  ∀ (z : Cell φ) (c : Check), accepts (nearby A z) (wires (flags φ z) c)

def AtCell (φ : Formula3) (A : Values) (i : Row φ) (j : Col φ) : Prop :=
  (∀ g, GateOK (A i.val j.val) g) ∧
  (j.val = 0 → A i.val j.val 1 = true) ∧
  (i.val + 1 < φ.length → A i.val j.val 3 = A (i.val+1) j.val 0) ∧
  (A i.val j.val 4 = true →
    Hit (φ.get i) j.val (A i.val j.val 3) ∨
    (j.val + 1 < cols φ ∧ A i.val (j.val+1) 1 = true))

theorem solves_iff (φ : Formula3) (A : Values) :
    Solves φ A ↔ ∀ i j, AtCell φ A i j := by
  have h : ∀ (i : Row φ) (j : Col φ), LocalRule (flags φ (i,j)) (nearby A (φ := φ) (i,j)) ↔
      AtCell φ A i j := by
    intro i j
    have hi : i.val + 1 ≠ φ.length ↔ i.val + 1 < φ.length := by omega
    have hj : j.val + 1 ≠ cols φ ↔ j.val + 1 < cols φ := by omega
    change ((∀ g, GateOK (A i.val j.val) g) ∧
      (decide (j.val = 0) = true → A i.val j.val 1 = true) ∧
      (decide (i.val+1 = φ.length) = false → A i.val j.val 3 = A (i.val+1) j.val 0) ∧
      (A i.val j.val 4 = true →
        (if A i.val j.val 3 then decide (Hit (φ.get i) j.val true) = true
        else decide (Hit (φ.get i) j.val false) = true) ∨
        (decide (j.val+1 = cols φ) = false ∧ A i.val (j.val+1) 1 = true))) ↔ _
    unfold AtCell
    cases A i.val j.val 3 <;> simp [hi,hj]
  refine ⟨fun e i j => (h i j).mp ((accept_iff _ _).mp (e (i,j))), ?_⟩
  rintro e ⟨i,j⟩
  exact (accept_iff _ _).mpr ((h i j).mpr (e i j))

def RowGood (φ : Formula3) (α : ℕ → Bool) (i : Row φ) :=
  ∃ j : Col φ, Hit (φ.get i) j.val (α j.val)

theorem sat_iff (φ : Formula3) : IsSat3 φ ↔ ∃ α, ∀ i, RowGood φ α i := by
  constructor
  · rintro ⟨α,h⟩
    refine ⟨α, fun i => ?_⟩
    obtain ⟨h₁,h₂,h₃⟩ := row_bounds φ i
    rcases h (φ.get i) (φ.get_mem i) with e|e|e
    · exact ⟨⟨_,h₁⟩, Or.inl (Prod.ext rfl e.symm)⟩
    · exact ⟨⟨_,h₂⟩, Or.inr (Or.inl (Prod.ext rfl e.symm))⟩
    · exact ⟨⟨_,h₃⟩, Or.inr (Or.inr (Prod.ext rfl e.symm))⟩
  · rintro ⟨α,h⟩
    refine ⟨α, fun c hc => ?_⟩
    obtain ⟨i,rfl⟩ := List.get_of_mem hc
    obtain ⟨j,hj⟩ := h i
    rcases hj with e|e|e
    · left; rw [e]
    · right; left; rw [e]
    · right; right; rw [e]

noncomputable def assign (φ : Formula3) (α : ℕ → Bool) : Values :=
  fun i j => fill (α j) (decide (∃ (h : i < φ.length) (k : Col φ),
    j ≤ k.val ∧ Hit (φ.get ⟨i,h⟩) k.val (α k.val)))

theorem sat_solves (φ : Formula3) (h : IsSat3 φ) : ∃ A, Solves φ A := by
  obtain ⟨α,hα⟩ := (sat_iff φ).mp h
  refine ⟨assign φ α, (solves_iff _ _).mpr ?_⟩
  intro i j
  refine ⟨fill_gates _ _, ?_, fun _ => rfl, ?_⟩
  · intro e
    obtain ⟨k,hk⟩ := hα i
    exact decide_eq_true (show ∃ (h : i.val < φ.length) (k : Col φ),
      j.val ≤ k.val ∧ Hit (φ.get ⟨i.val,h⟩) k.val (α k.val) from
      ⟨i.isLt,k, by omega, hk⟩)
  · intro he
    change decide (∃ (h : i.val < φ.length) (k : Col φ),
      j.val ≤ k.val ∧ Hit (φ.get ⟨i.val,h⟩) k.val (α k.val)) = true at he
    obtain ⟨_,k,hjk,hk⟩ := of_decide_eq_true he
    rcases hjk.eq_or_lt with e|e
    · left
      change Hit (φ.get i) j.val (α j.val)
      rw [e]
      exact hk
    · right
      refine ⟨by omega, ?_⟩
      exact decide_eq_true (show ∃ (h : i.val < φ.length) (k : Col φ),
        j.val+1 ≤ k.val ∧ Hit (φ.get ⟨i.val,h⟩) k.val (α k.val) from
        ⟨i.isLt,k, e, hk⟩)

theorem solves_sat (φ : Formula3) (A : Values) (h : Solves φ A) : IsSat3 φ := by
  have hv := (solves_iff _ _).mp h
  have eq : ∀ (i : Row φ) (j : Col φ), A i.val j.val 0 = A 0 j.val 0 := by
    rintro ⟨r,hr⟩ j
    induction r with
    | zero => rfl
    | succ r ih =>
      let i : Row φ := ⟨r,by omega⟩
      exact ((hv i j).2.2.1 hr).symm.trans
        ((transfer _ (hv i j).1).1.trans (ih i.isLt))
  apply (sat_iff φ).mpr
  refine ⟨fun j => A 0 j 0, fun i => ?_⟩
  have right : ∀ n (j : Col φ), cols φ ≤ j.val + n →
      A i.val j.val 1 = true → RowGood φ (fun j => A 0 j 0) i := by
    intro n
    induction n with
    | zero => intro j; omega
    | succ n ih =>
      intro j hn hj
      have h' := hv i j
      have ht := transfer _ h'.1
      rcases h'.2.2.2 (ht.2.trans hj) with hh|⟨hl,hr⟩
      · rw [ht.1, eq] at hh
        exact ⟨j,hh⟩
      · apply ih ⟨j.val+1,hl⟩ _ hr
        simp only
        omega
  let j : Col φ := ⟨0,lt_of_le_of_lt (Nat.zero_le _) (cols_bounds φ)⟩
  exact right (cols φ) j (by omega) ((hv i j).2.1 rfl)

end M43720

/- Each signal has a cycle of 22 triples. A triple consists of the
negative port, a guard and the positive port. Guards have no external
neighbors. Clause vertices attach to the indicated literal ports. -/

namespace M43720

open OMA.S_mo_43720
open scoped Classical

abbrev Phase := Option Bool
abbrev Tag := (Sig × Slot × Phase) ⊕ Check
abbrev Node (φ : Formula3) := Vertex Tag φ

def part (v : Sig) (i : Slot) (p : Phase) : Tag := .inl (v,i,p)

def nextSlot (i : Slot) := i + 1
def prevSlot (i : Slot) := i - 1

theorem next_prev (i : Slot) : nextSlot (prevSlot i) = i := sub_add_cancel i 1
theorem prev_next (i : Slot) : prevSlot (nextSlot i) = i := add_sub_cancel_right i 1

def around (i : Slot) (p : Phase) (j : Slot) (q : Phase) : Prop :=
  match p,q with
  | none, some _ | some _, none => i = j
  | some true, some false => nextSlot i = j
  | some false, some true => nextSlot j = i
  | _,_ => False

theorem around_swap {i j : Slot} {p q : Phase} (h : around i p j q) : around j q i p := by
  rcases p with _|(_|_) <;> rcases q with _|(_|_) <;> simp [around] at * <;> first | exact h | exact h.symm

variable {φ : Formula3}

def Goes (z u : Cell φ) (d : Dir) : Prop :=
  z.1.val + dy d = u.1.val ∧ z.2.val + dx d = u.2.val

theorem Goes.unique {z u u' : Cell φ} {d : Dir} (h : Goes z u d) (h' : Goes z u' d) : u = u' :=
  Prod.ext (Fin.ext (h.1.symm.trans h'.1)) (Fin.ext (h.2.symm.trans h'.2))

theorem Goes.back {z z' u : Cell φ} {d : Dir} (h : Goes z u d) (h' : Goes z' u d) : z = z' :=
  Prod.ext (Fin.ext (Nat.add_right_cancel (h.1.trans h'.1.symm)))
    (Fin.ext (Nat.add_right_cancel (h.2.trans h'.2.symm)))

def joins (z : Cell φ) (c : Check) (u : Cell φ) (v : Sig) (i : Slot) (p : Phase) : Prop :=
  ∃ w ∈ wires (flags φ z) c,
    w.sig = v ∧ w.slot = i ∧ some w.bit = p ∧ Goes z u w.dir

def edge (φ : Formula3) (x y : Node φ) : Prop :=
  match x.2, y.2 with
  | .inl (v,i,p), .inl (w,j,q) => x.1 = y.1 ∧ v = w ∧ around i p j q
  | .inl (v,i,p), .inr c => joins y.1 c x.1 v i p
  | .inr c, .inl (v,i,p) => joins x.1 c y.1 v i p
  | .inr _, .inr _ => False

theorem edge_swap (φ : Formula3) (x y : Node φ) (h : edge φ x y) : edge φ y x := by
  rcases x with ⟨z,⟨v,i,p⟩|c⟩ <;> rcases y with ⟨u,⟨w,j,q⟩|d⟩
  · obtain ⟨a,b,g⟩ := h
    exact ⟨a.symm,b.symm,around_swap g⟩
  all_goals exact h

theorem edge_irr (φ : Formula3) (x : Node φ) : ¬edge φ x x := by
  rcases x with ⟨z,⟨v,i,p⟩|c⟩
  · rcases p with _|(_|_) <;> simp [edge, around]
  · exact id

variable {X : Type} {C : Env X} {F : X → Formula3} {z u : ∀ x, Cell (F x)}

theorem Easy.casesDec {p : X → Prop} [∀ x, Decidable (p x)]
    (hp : Easy C p) (q : X → Bool → Prop) (h : ∀ b, Easy C (fun x => q x b)) :
    Easy C (fun x => q x (decide (p x))) := by
  apply (hp.choose (h true) (h false)).eqTo
  intro x
  by_cases he : p x <;> simp [he]

theorem View.flags (h : View C F z) (q : X → Flags → Prop)
    (a : ∀ m, Easy C (fun x => q x m)) : Easy C (fun x => q x (M43720.flags (F x) (z x))) := by
  let c := fun x => ((F x).get (z x).1)
  let j := fun x => (z x).2.val
  apply h.first.casesDec (fun x f => q x (f,decide ((z x).1.val+1 = (F x).length),
    decide (j x+1 = cols (F x)),decide (Hit (c x) (j x) false),decide (Hit (c x) (j x) true)))
  intro f
  apply h.bottom.casesDec (fun x b => q x (f,b,decide (j x+1 = cols (F x)),
    decide (Hit (c x) (j x) false),decide (Hit (c x) (j x) true)))
  intro b
  apply h.last.casesDec (fun x l => q x (f,b,l,decide (Hit (c x) (j x) false),
    decide (Hit (c x) (j x) true)))
  intro l
  apply (h.parsed.2 false).casesDec (fun x n => q x (f,b,l,n,decide (Hit (c x) (j x) true)))
  intro n
  exact (h.parsed.2 true).casesDec (fun x p => q x (f,b,l,n,p)) (fun _ => a _)

theorem View.goes (h : View C F z) (g : View C F u) (d : Dir) :
    Easy C (fun x => Goes (z x) (u x) d) := by
  have hu : ∀ d : Dir, d = 0 ∨ d = 1 ∨ d = 2 := by decide
  rcases hu d with rfl|rfl|rfl
  · exact (h.rowEq g).and (h.colEq g)
  · exact (h.rowEq g).and (h.colNext g)
  · exact (h.rowNext g).and (h.colEq g)

theorem Easy.anyList {A : Type} (l : List A) (p : X → A → Prop)
    (h : ∀ a, Easy C (fun x => p x a)) : Easy C (fun x => ∃ a ∈ l, p x a) := by
  induction l with
  | nil => exact (Easy.fixed C False).congr (fun _ => by simp)
  | cons a l ih => exact ((h a).or ih).congr (fun _ => by simp)

theorem View.join (h : View C F z) (g : View C F u) (c : Check) (v : Sig) (i : Slot) (p : Phase) :
    Easy C (fun x => joins (z x) c (u x) v i p) := by
  apply h.flags (fun x m => ∃ w ∈ wires m c,
    w.sig = v ∧ w.slot = i ∧ some w.bit = p ∧ Goes (z x) (u x) w.dir)
  intro m
  apply Easy.anyList (wires m c)
  intro w
  exact (Easy.fixed C _).and ((Easy.fixed C _).and ((Easy.fixed C _).and (h.goes g w.dir)))

def tile : Pattern Tag where
  edge := edge
  swap := edge_swap
  irr := edge_irr
  easy := by
    rintro X C F z u h g (⟨v,i,p⟩|c) (⟨w,j,q⟩|d)
    · exact (h.eq g).and (Easy.fixed C (v = w ∧ around i p j q))
    · exact g.join h d v i p
    · exact h.join g c w j q
    · exact Easy.fixed C False

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem wire_range : ∀ (m : Flags) (c : Check), ∀ w ∈ wires m c,
    (dy w.dir = 0 ∨ (dy w.dir = 1 ∧ m.2.1 = false)) ∧
    (dx w.dir = 0 ∨ (dx w.dir = 1 ∧ m.2.2.1 = false)) := by
  unfold dy dx
  decide +kernel

theorem wire_goes (z : Cell φ) (c : Check) (w : Wire) (h : w ∈ wires (flags φ z) c) :
    ∃ u : Cell φ, Goes z u w.dir := by
  obtain ⟨hr,hc⟩ := wire_range _ _ _ h
  simp only [flags, decide_eq_false_iff_not] at hr hc
  have hi : z.1.val + dy w.dir < φ.length := by omega
  have hj : z.2.val + dx w.dir < cols φ := by omega
  exact ⟨(⟨_,hi⟩,⟨_,hj⟩), rfl,rfl⟩

theorem join_unique {z z' u : Cell φ} {c c' : Check} {v : Sig} {i : Slot} {p : Phase}
    (h : joins z c u v i p) (h' : joins z' c' u v i p) : z = z' ∧ c = c' := by
  obtain ⟨w,hw,rfl,rfl,rfl,e⟩ := h
  obtain ⟨w',hw',hv,hi,hb,e'⟩ := h'
  have h₁ := (wires_limit _ _).2 _ hw
  have h₂ := (wires_limit _ _).2 _ hw'
  obtain ⟨ec,ed⟩ := (wire_ports _ _ h₁).2 _ _ h₂ hv.symm hi.symm (Option.some.inj hb).symm
  rw [ed] at e
  exact ⟨e.back e',ec⟩

end M43720

/- Each cycle port serves at most one clause. The wires use only even
slots so every clause can have the same color. -/

namespace M43720

open OMA.S_mo_43720

variable {φ : Formula3}

def ringList (v : Sig) (i : Slot) (p : Phase) : List Tag :=
  match p with
  | none => [part v i (some false),part v i (some true)]
  | some false => [part v i none,part v (prevSlot i) (some true)]
  | some true => [part v i none,part v (nextSlot i) (some false)]

theorem around_mem (v : Sig) {i j : Slot} {p q : Phase} (h : around i p j q) :
    part v j q ∈ ringList v i p := by
  rcases p with _|(_|_) <;> rcases q with _|(_|_) <;> simp [around] at h
  all_goals subst_vars; simp [ringList,prev_next]

open scoped Classical in
noncomputable def endpoint (z : Cell φ) (w : Wire) : Node φ :=
  (if h : ∃ u, Goes z u w.dir then h.choose else z, part w.sig w.slot (some w.bit))

theorem endpoint_eq {z u : Cell φ} {w : Wire} (h : Goes z u w.dir) :
    endpoint z w = (u,part w.sig w.slot (some w.bit)) := by
  have he : ∃ v, Goes z v w.dir := ⟨u,h⟩
  unfold endpoint
  rw [dif_pos he, he.choose_spec.unique h]

theorem neighbors (x : Node φ) :
    ∃ l : List (Node φ), l.length ≤ 3 ∧ ∀ y, edge φ x y → y ∈ l := by
  rcases x with ⟨u,⟨v,i,p⟩|c⟩
  · let l := (ringList v i p).map (Prod.mk u)
    have hl : l.length = 2 := by
      rcases p with _|(_|_) <;> rfl
    have hm : ∀ (u' : Cell φ) (w : Sig) (j : Slot) (q : Phase),
        edge φ (u,part v i p) (u',part w j q) → (u',part w j q) ∈ l := by
      rintro u' w j q h
      change u = u' ∧ v = w ∧ around i p j q at h
      obtain ⟨rfl,rfl,h⟩ := h
      exact List.mem_map.mpr ⟨_,around_mem _ h,rfl⟩
    by_cases he : ∃ z c, joins z c u v i p
    · obtain ⟨z,c,hz⟩ := he
      refine ⟨(z,.inr c) :: l, by simp [hl], ?_⟩
      rintro ⟨z',⟨w,j,q⟩|c'⟩ h
      · exact List.mem_cons_of_mem _ (hm _ _ _ _ h)
      · obtain ⟨rfl,rfl⟩ := join_unique hz h
        exact List.mem_cons_self
    · refine ⟨l,by omega,?_⟩
      rintro ⟨z',⟨w,j,q⟩|c'⟩ h
      · exact hm _ _ _ _ h
      · exact (he ⟨z',c',h⟩).elim
  · refine ⟨(wires (flags φ u) c).map (endpoint u), ?_, ?_⟩
    · rw [List.length_map]
      exact (wires_limit _ _).1
    rintro ⟨z,⟨v,i,p⟩|d⟩ h
    · change joins u c z v i p at h
      obtain ⟨w,hw,rfl,rfl,rfl,hg⟩ := h
      exact List.mem_map.mpr ⟨w,hw,endpoint_eq hg⟩
    · exact False.elim h

theorem degree_three (φ : Formula3) : MaxDegreeLe3 (tile.graph φ) := by
  intro i
  let : DecidableEq (Node φ) := Classical.typeDecidableEq _
  obtain ⟨l,hl,hm⟩ := neighbors (number Tag φ i)
  apply le_trans _ (l.toFinset_card_le.trans hl)
  apply Finset.card_le_card_of_injOn (number Tag φ) _ (number Tag φ).injective.injOn
  intro j hj
  let : DecidablePred (fun j : Fin (vertices Tag φ).length => (tile.graph φ).adj i j = true) :=
    fun j => instDecidableEqBool _ _
  exact List.mem_toFinset.mpr (hm _ ((tile.adj _ i j).mp (Finset.mem_filter.mp hj).2))

def color : Tag → Bool
  | .inl (_,i,none) => decide (i.val % 2 = 0)
  | .inl (_,i,some _) => !decide (i.val % 2 = 0)
  | .inr _ => true

theorem color_ring {v : Sig} {i j : Slot} {p q : Phase} (h : around i p j q) :
    color (part v i p) ≠ color (part v j q) := by
  have hn : ∀ i, decide (i.val % 2 = 0) ≠ decide ((nextSlot i).val % 2 = 0) := by
    decide +kernel
  rcases p with _|(_|_) <;> rcases q with _|(_|_) <;> simp [around] at h
  all_goals
    subst_vars
    simp [part,color]
  · simpa using (hn j).symm
  · simpa using hn i

theorem color_link {z u : Cell φ} {c : Check} {v : Sig} {i : Slot} {p : Phase}
    (h : joins z c u v i p) : color (part v i p) ≠ color (.inr c) := by
  obtain ⟨w,hw,rfl,rfl,rfl,_⟩ := h
  have he := (wire_ports c w ((wires_limit _ c).2 w hw)).1
  simp [part, color, he]

theorem two_color (φ : Formula3) : IsBipartite (tile.graph φ) := by
  refine ⟨fun i => color (number Tag φ i).2, ?_⟩
  intro i j hij
  have aux : ∀ (x y : Node φ), edge φ x y → color x.2 ≠ color y.2 := by
    rintro ⟨z,⟨v,k,p⟩|c⟩ ⟨u,⟨w,l,q⟩|d⟩ h
    · change z = u ∧ v = w ∧ around k p l q at h
      obtain ⟨_,rfl,hr⟩ := h
      exact color_ring hr
    · exact color_link (z := u) (u := z) (c := d) h
    · exact (color_link (z := z) (u := u) (c := c) (v := w) (i := l) (p := q) h).symm
    · exact False.elim h
  exact aux _ _ ((tile.adj _ i j).mp hij)

end M43720

/- The private triples around the guards exhaust the budget. A negative
choice forces the same choice one step ahead, and hence around the cycle.
A cycle with no negative choice can be read as true. -/

namespace M43720

open OMA.S_mo_43720
open scoped Classical

abbrev Block (φ : Formula3) := Cell φ × Sig × Slot

def budget := 308

variable {φ : Formula3}

theorem block_count (φ : Formula3) :
    Fintype.card (Block φ) = (cells φ).length * budget := by
  have he : (cells φ).length = φ.length * cols φ := by
    change (List.finRange φ.length ×ˢ (List.finRange (cols φ)).map Fin.rev).length = _
    rw [List.length_product, List.length_finRange, List.length_map, List.length_finRange]
  rw [he]
  simp only [Block, Cell, Row, Col, Sig, Slot, Fintype.card_prod, Fintype.card_fin]
  rfl

def point (b : Block φ) (p : Phase) : Node φ := (b.1,part b.2.1 b.2.2 p)

def Covers (p : Block φ → Phase) :=
  ∀ y : Node φ, ∃ b : Block φ, y = point b (p b) ∨ edge φ y (point b (p b))

theorem guard_near (b : Block φ) (y : Node φ) (h : edge φ (point b none) y) :
    ∃ p, y = point b p := by
  rcases b with ⟨z,v,i⟩
  rcases y with ⟨u,⟨w,j,q⟩|c⟩
  · change z = u ∧ v = w ∧ around i none j q at h
    obtain ⟨rfl,rfl,h⟩ := h
    cases q with
    | none => exact False.elim h
    | some a =>
      change i = j at h
      subst j
      exact ⟨some a,rfl⟩
  · change joins u c z v i none at h
    obtain ⟨_,_,_,_,hh,_⟩ := h
    contradiction

theorem point_injective (p : Block φ → Phase) :
    Function.Injective (fun b => point b (p b)) := by
  rintro ⟨z,v,i⟩ ⟨u,w,j⟩ h
  simp [point,part] at h
  exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2.1)

theorem dominating_iff (φ : Formula3) :
    HasDominatingSet (tile.graph φ) ((cells φ).length * budget) ↔
      ∃ p : Block φ → Phase, Covers p := by
  let e : Fin (tile.graph φ).n ≃ Node φ := number Tag φ
  rw [← block_count]
  constructor
  · rintro ⟨D,hd,hcover⟩
    have near : ∀ y : Node φ, ∃ j ∈ D, y = e j ∨ edge φ y (e j) := by
      intro y
      rcases hcover (e.symm y) with hy|⟨j,hj,he⟩
      · exact ⟨_,hy,Or.inl (e.apply_symm_apply y).symm⟩
      · have h := edge_swap φ _ _ ((tile.adj _ _ _).mp he)
        change edge φ (e (e.symm y)) (e j) at h
        rw [e.apply_symm_apply] at h
        exact ⟨j,hj,Or.inr h⟩
    have hp : ∀ b : Block φ, ∃ p, e.symm (point b p) ∈ D := by
      intro b
      obtain ⟨j,hj,h⟩ := near (point b none)
      have hm : ∃ p, e j = point b p := h.elim (fun he => ⟨none,he.symm⟩) (guard_near _ _)
      obtain ⟨p,he⟩ := hm
      refine ⟨p, ?_⟩
      rw [← he, e.symm_apply_apply]
      exact hj
    choose p hp using hp
    let f := fun b => e.symm (point b (p b))
    have hf : Function.Injective f := e.symm.injective.comp (point_injective p)
    have eq : Finset.univ.image f = D := by
      apply Finset.eq_of_subset_of_card_le
      · intro j hj
        obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hj
        exact hp b
      · rw [Finset.card_image_of_injective _ hf, Finset.card_univ]
        exact hd
    refine ⟨p, fun y => ?_⟩
    obtain ⟨j,hj,h⟩ := near y
    rw [← eq] at hj
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hj
    refine ⟨b,?_⟩
    simpa only [f, e.apply_symm_apply] using h
  · rintro ⟨p,hp⟩
    let f := fun b => e.symm (point b (p b))
    refine ⟨Finset.univ.image f, Finset.card_image_le.trans (Finset.card_univ.le), fun j => ?_⟩
    obtain ⟨b,h⟩ := hp (e j)
    have hb : f b ∈ Finset.univ.image f := Finset.mem_image_of_mem _ (Finset.mem_univ b)
    rcases h with h|h
    · left
      rw [show j = f b from (e.symm_apply_apply j).symm.trans (congrArg e.symm h)]
      exact hb
    · right
      refine ⟨f b,hb,(tile.adj φ _ _).mpr ?_⟩
      change edge φ (e (e.symm (point b (p b)))) (e j)
      rw [e.apply_symm_apply]
      exact edge_swap _ _ _ h

def asPhase (A : Values) (b : Block φ) : Phase :=
  some (A b.1.1.val b.1.2.val b.2.1)

theorem covers_of_solves {A : Values} (h : Solves φ A) : Covers (asPhase (φ := φ) A) := by
  rintro ⟨z,⟨v,i,p⟩|c⟩
  · cases p with
    | none => exact ⟨(z,v,i), Or.inr ⟨rfl,rfl,rfl⟩⟩
    | some a =>
      let b := A z.1.val z.2.val v
      by_cases e : a = b
      · subst a
        exact ⟨(z,v,i),Or.inl rfl⟩
      · cases a
        · have he : asPhase A ((z,v,prevSlot i) : Block φ) = some true :=
            congrArg some (show b = true by simpa using e)
          refine ⟨(z,v,prevSlot i), Or.inr ?_⟩
          rw [he]
          exact ⟨rfl,rfl,next_prev i⟩
        · have he : asPhase A ((z,v,nextSlot i) : Block φ) = some false :=
            congrArg some (show b = false by simpa using e)
          refine ⟨(z,v,nextSlot i), Or.inr ?_⟩
          rw [he]
          exact ⟨rfl,rfl,rfl⟩
  · obtain ⟨w,hw,he⟩ := h z c
    obtain ⟨u,hg⟩ := wire_goes z c w hw
    refine ⟨(u,w.sig,w.slot),Or.inr ?_⟩
    change joins z c u w.sig w.slot (some (A u.1.val u.2.val w.sig))
    refine ⟨w,hw,rfl,rfl,?_,hg⟩
    unfold nearby at he
    rw [hg.1,hg.2] at he
    exact congrArg some he.symm

theorem left_forces {p : Block φ → Phase} (hp : Covers p)
    {z : Cell φ} {v : Sig} {i : Slot} (h : p (z,v,i) = some false) :
    p (z,v,nextSlot i) = some false := by
  obtain ⟨⟨u,w,j⟩,he⟩ := hp (z,part v i (some true))
  rcases he with he|he
  · simp [point,part] at he
    obtain ⟨rfl,rfl,rfl,he⟩ := he
    rw [h] at he
    contradiction
  · change z = u ∧ v = w ∧ around i (some true) j (p (u,w,j)) at he
    obtain ⟨rfl,rfl,he⟩ := he
    cases e : p (z,v,j) with
    | none =>
      rw [e] at he
      change i = j at he
      subst j
      rw [h] at e
      contradiction
    | some b =>
      rw [e] at he
      cases b
      · change nextSlot i = j at he
        rw [he]
        exact e
      · exact False.elim he

open scoped Fin.NatCast in
theorem left_all {p : Block φ → Phase} (hp : Covers p)
    {z : Cell φ} {v : Sig} {i : Slot} (h : p (z,v,i) = some false) (j : Slot) :
    p (z,v,j) = some false := by
  have hh : ∀ n : ℕ, p (z,v,i + (n : Slot)) = some false := by
    intro n
    induction n with
    | zero => simpa using h
    | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc]
      exact left_forces hp ih
  have hn : ∀ k : Slot, (k.val : Slot) = k := by decide
  have he := hh (j-i).val
  rw [hn, add_comm, sub_add_cancel] at he
  exact he

noncomputable def decode (p : Block φ → Phase) : Values :=
  fun i j v => if hi : i < φ.length then
    if hj : j < cols φ then decide (∃ k, p ((⟨i,hi⟩,⟨j,hj⟩),v,k) = some true)
    else false else false

theorem decode_selected {p : Block φ → Phase} (hp : Covers p)
    {z : Cell φ} {v : Sig} {i : Slot} {b : Bool} (he : p (z,v,i) = some b) :
    decode p z.1.val z.2.val v = b := by
  unfold decode
  rw [dif_pos z.1.isLt, dif_pos z.2.isLt]
  cases b
  · apply decide_eq_false
    rintro ⟨j,hj⟩
    change p (z,v,j) = some true at hj
    rw [left_all hp he j] at hj
    contradiction
  · exact decide_eq_true ⟨i,he⟩

theorem solves_of_covers {p : Block φ → Phase} (hp : Covers p) :
    Solves φ (decode p) := by
  intro z c
  obtain ⟨⟨u,v,i⟩,he⟩ := hp (z,.inr c)
  rcases he with he|he
  · simp [point,part] at he
  · change joins z c u v i (p (u,v,i)) at he
    obtain ⟨w,hw,rfl,rfl,he,hg⟩ := he
    refine ⟨w,hw,?_⟩
    unfold nearby
    rw [hg.1,hg.2]
    exact decode_selected hp he.symm

theorem correct (φ : Formula3) :
    IsSat3 φ ↔ HasDominatingSet (tile.graph φ) ((cells φ).length * budget) := by
  rw [dominating_iff]
  constructor
  · intro h
    obtain ⟨A,hA⟩ := sat_solves φ h
    exact ⟨_,covers_of_solves hA⟩
  · rintro ⟨p,hp⟩
    exact solves_sat _ _ (solves_of_covers hp)

end M43720

/- Integer template for the drawing. The low ten bits of the horizontal
coordinate encode the vertex label. An oriented segment is stored as
a pair of points. A spoke may end in the next tile. -/

namespace M43720

abbrev Pixel := ℕ × ℕ
abbrev Stick := Pixel × Pixel

def pitch : ℕ := 10240000000

def delta (x y : ℕ) : Pixel := (pitch*x,pitch*y)
def shift (t : Pixel) (e : Stick) : Stick := (t + e.1, t + e.2)

def checkNum (c : Check) : ℕ :=
  match c with
  | .inl (i,t) => 3*i.val+t.val
  | .inr k => 36 + k.val

def phaseNum : Phase → ℕ
  | some false => 0
  | none => 1
  | some true => 2

def code : Tag → ℕ
  | .inl (v,i,p) => 66*v.val + 3*i.val + phaseNum p
  | .inr c => 924 + checkNum c

theorem phaseNum_inj : ∀ a b, phaseNum a = phaseNum b → a = b := by
  unfold phaseNum
  decide

theorem code_inj : Function.Injective code := by
  have hb : ∀ p, phaseNum p < 3 := by decide
  rintro (⟨v,i,p⟩|⟨a,b⟩|c) (⟨w,j,q⟩|⟨d,e⟩|f) h <;> simp only [code,checkNum] at h
  · have := hb p
    have := hb q
    have hv : v = w := Fin.ext (by omega)
    have hi : i = j := Fin.ext (by omega)
    have hp := phaseNum_inj p q (by omega)
    rw [hv,hi,hp]
  · have := hb p; omega
  · have := hb p; omega
  · have := hb q; omega
  · have ha : a = d := Fin.ext (by omega)
    have he : b = e := Fin.ext (by omega)
    rw [ha,he]
  · omega
  · have := hb q; omega
  · omega
  · have hc : c = f := Fin.ext (by omega)
    rw [hc]

def data0 : List Pixel := [
  (5029896,633634), (5029286,634167), (5028666,634688), (5027577,635560),
  (5026586,636307), (5025576,637025), (5024416,637800), (5023731,638234),
  (5023039,638655), (5021554,639502), (5020300,640161), (5019025,640781),
  (5017462,641474), (5016713,641781), (5015958,642075), (5013625,642888),
  (5011855,643410), (5010065,643860), (5007642,644346), (5006843,644477),
  (5006041,644593), (5002626,644923), (5000242,644999), (4997857,644949),
  (4994440,644655), (4993637,644548), (4992836,644426), (4990510,643988),
  (4988770,643576), (4987049,643096), (4984800,642355), (4984041,642075),
  (4983286,641781), (4981673,641099), (4980367,640491), (4979081,639842),
  (4977547,638998), (4976848,638588), (4976157,638165), (4974882,637337),
  (4973805,636590), (4972750,635811), (4971556,634870), (4970933,634352),
  (4970319,633824), (4960120,620847), (4956560,611745), (4955049,602089),
  (4957319,585741), (4957582,584975), (4957860,584214), (4966386,570082),
  (4973638,563530), (4982133,558699), (4998715,555018), (4999036,555010),
  (4999357,555005), (4999653,555001), (5000000,555000), (5000347,555001),
  (5000643,555005), (5000964,555010), (5001285,555018), (5032065,568427),
  (5042370,584840), (5044816,604066)]

def data1 : List Pixel := [
  (644593,5006041), (644477,5006843), (644346,5007642), (643860,5010065),
  (643410,5011855), (642888,5013625), (642075,5015958), (641781,5016713),
  (641474,5017462), (640781,5019025), (640161,5020300), (639502,5021554),
  (638655,5023039), (638234,5023731), (637800,5024416), (637025,5025576),
  (636307,5026586), (635560,5027577), (634688,5028666), (634166,5029286),
  (633634,5029896), (620496,5040061), (611304,5043557), (601573,5044973),
  (585150,5042479), (584387,5042205), (583630,5041917), (569538,5033122),
  (563071,5025714), (558367,5017078), (555007,5000810), (555000,5000000),
  (555007,4999190), (558719,4982088), (563897,4973138), (570981,4965607),
  (586296,4957138), (587069,4956898), (587847,4956672), (603585,4955143),
  (612805,4956860), (621469,4960452), (633824,4970319), (634352,4970933),
  (634870,4971556), (635811,4972750), (636590,4973805), (637337,4974882),
  (638165,4976158), (638588,4976848), (638998,4977547), (639842,4979081),
  (640491,4980367), (641099,4981673), (641781,4983286), (642075,4984041),
  (642355,4984800), (643096,4987049), (643576,4988770), (643988,4990510),
  (644426,4992836), (644548,4993637), (644655,4994440), (644949,4997857),
  (644999,5000242), (644923,5002626)]

def data2 : List Pixel := [
  (4993403,5044514), (4992603,5044388), (4991805,5044248), (4987226,5043149),
  (4984281,5042165), (4981410,5040981), (4977230,5038814), (4976535,5038398),
  (4975847,5037969), (4971443,5034778), (4968814,5032442), (4966377,5029908),
  (4963014,5025632), (4962558,5024962), (4962115,5024285), (4959626,5019873),
  (4958276,5016856), (4957151,5013748), (4955878,5008845), (4955726,5008050),
  (4955588,5007252), (4955079,5002660), (4955002,4999606), (4955132,4996553),
  (4955722,4991971), (4955874,4991175), (4956040,4990383), (4958303,4983077),
  (4960324,4978767), (4962790,4974694), (4967613,4968758), (4968180,4968180),
  (4968758,4967613), (4974694,4962790), (4978767,4960325), (4983077,4958303),
  (4990383,4956040), (4991175,4955874), (4991971,4955722), (4996553,4955132),
  (4999606,4955002), (5002660,4955079), (5007252,4955588), (5008050,4955726),
  (5008845,4955878), (5013748,4957151), (5016856,4958276), (5019873,4959626),
  (5024284,4962115), (5024962,4962558), (5025632,4963014), (5029908,4966377),
  (5032442,4968814), (5034778,4971443), (5037969,4975847), (5038398,4976535),
  (5038814,4977230), (5040981,4981410), (5042165,4984281), (5043149,4987226),
  (5044248,4991805), (5044388,4992603), (5044514,4993403), (5040652,5019298),
  (5031820,5031820), (5019298,5040652)]

def data3 : List Pixel := [
  (5041680,9416965), (5041367,9417713), (5041042,9418454), (5032364,9431267),
  (5025339,9437188), (5017258,9441559), (5001799,9444964), (5001349,9444980),
  (5000900,9444991), (5000486,9444997), (5000000,9445000), (4999514,9444997),
  (4999100,9444991), (4998651,9444980), (4998201,9444964), (4990033,9443882),
  (4985329,9442541), (4980798,9440697), (4973993,9436723), (4973336,9436249),
  (4972688,9435764), (4966867,9430450), (4963758,9426674), (4961077,9422583),
  (4957734,9415446), (4957463,9414683), (4957205,9413915), (4955434,9406236),
  (4955021,9401362), (4955139,9396471), (4956442,9388699), (4956652,9387917),
  (4956877,9387139), (4959782,9379813), (4962211,9375567), (4965086,9371610),
  (4970574,9365954), (4971192,9365430), (4971819,9364917), (4973825,9363396),
  (4975369,9362339), (4976957,9361348), (4979154,9360120), (4979875,9359751),
  (4980603,9359395), (4983806,9358015), (4986084,9357206), (4988403,9356520),
  (4991805,9355753), (4992603,9355612), (4993403,9355486), (5007001,9355548),
  (5014879,9357531), (5022272,9360898), (5032936,9369337), (5033482,9369934),
  (5034018,9370542), (5038366,9376483), (5040566,9380523), (5042343,9384766),
  (5044260,9391874), (5044399,9392672), (5044524,9393473), (5044993,9400821),
  (5044674,9405409), (5043888,9409942)]

def data4 : List Pixel := [
  (9444993,4999190), (9445000,5000000), (9444993,5000810), (9443435,5011766),
  (9441210,5018075), (9438075,5023985), (9431070,5032552), (9430479,5033106),
  (9429879,5033649), (9420763,5039924), (9414615,5042561), (9408144,5044257),
  (9397096,5044906), (9396289,5044847), (9395482,5044773), (9384692,5042316),
  (9378588,5039579), (9372956,5035967), (9364996,5028280), (9364493,5027645),
  (9364001,5027002), (9361157,5022721), (9359576,5019771), (9358218,5016711),
  (9356585,5011838), (9356379,5011055), (9356187,5010268), (9355302,5005205),
  (9355039,5001869), (9355024,4998521), (9355486,4993403), (9355612,4992603),
  (9355753,4991805), (9356520,4988403), (9357206,4986084), (9358015,4983806),
  (9359395,4980603), (9359751,4979875), (9360120,4979154), (9361348,4976957),
  (9362339,4975369), (9363396,4973825), (9364917,4971819), (9365430,4971192),
  (9365954,4970574), (9371693,4965018), (9375709,4962119), (9380019,4959680),
  (9387463,4956782), (9388242,4956563), (9389026,4956359), (9396916,4955106),
  (9401867,4955039), (9406797,4955516), (9414555,4957419), (9415319,4957688),
  (9416078,4957970), (9423256,4961475), (9427349,4964264), (9431110,4967486),
  (9436369,4973499), (9436840,4974158), (9437299,4974825), (9441163,4981817),
  (9442912,4986450), (9444141,4991247)]

def data5 : List Pixel := [
  (3382387,3381242), (3381820,3381820), (3381242,3382387), (3376767,3386174),
  (3373658,3388279), (3370385,3390118), (3364997,3392427), (3364231,3392691),
  (3363460,3392940), (3357764,3394325), (3354042,3394818), (3350292,3394999),
  (3344440,3394655), (3343637,3394548), (3342837,3394426), (3334663,3392306),
  (3329876,3390250), (3325359,3387654), (3318758,3382387), (3318180,3381820),
  (3317613,3381242), (3315786,3379230), (3314531,3377694), (3313345,3376103),
  (3311836,3373844), (3311413,3373153), (3311003,3372455), (3307403,3364510),
  (3305979,3359336), (3305181,3354029), (3305245,3345307), (3305337,3344502),
  (3305443,3343699), (3307496,3335222), (3309557,3330267), (3312194,3325593),
  (3317613,3318758), (3318180,3318180), (3318758,3317613), (3325593,3312194),
  (3330267,3309557), (3335222,3307496), (3343699,3305443), (3344502,3305337),
  (3345307,3305245), (3354029,3305181), (3359336,3305979), (3364510,3307403),
  (3372455,3311003), (3373153,3311413), (3373844,3311836), (3376103,3313345),
  (3377694,3314531), (3379230,3315786), (3381242,3317613), (3381820,3318180),
  (3382387,3318758), (3387654,3325359), (3390250,3329876), (3392306,3334663),
  (3394426,3342837), (3394548,3343637), (3394655,3344440), (3394461,3356941),
  (3392691,3364231), (3389733,3371126)]

def data6 : List Pixel := [
  (4669025,3194072), (4668526,3194710), (4668016,3195339), (4661411,3201832),
  (4656765,3205084), (4651748,3207726), (4642952,3210626), (4642159,3210792),
  (4641363,3210944), (4634740,3211644), (4630537,3211579), (4626358,3211122),
  (4619873,3209606), (4619103,3209357), (4618337,3209094), (4611803,3206181),
  (4607979,3203843), (4604406,3201137), (4599309,3196117), (4598785,3195500),
  (4598271,3194874), (4594244,3188961), (4592220,3184962), (4590604,3180782),
  (4588907,3173832), (4588785,3173031), (4588678,3172229), (4588454,3163368),
  (4589181,3157970), (4590555,3152700), (4594122,3144586), (4594526,3143884),
  (4594942,3143189), (4600289,3136120), (4604221,3132352), (4608579,3129086),
  (4616426,3124963), (4617179,3124665), (4617937,3124382), (4624205,3122602),
  (4628275,3121951), (4632388,3121676), (4638895,3122011), (4639698,3122118),
  (4640498,3122240), (4644641,3123110), (4647363,3123909), (4650029,3124878),
  (4653881,3126631), (4654598,3127008), (4655309,3127397), (4658901,3129635),
  (4661183,3131320), (4663355,3133145), (4666372,3136114), (4666916,3136713),
  (4667450,3137323), (4672735,3144929), (4675156,3150057), (4676912,3155449),
  (4678286,3164608), (4678316,3165417), (4678331,3166227), (4677468,3175449),
  (4676013,3180930), (4673880,3186184)]

def data7 : List Pixel := [
  (3210944,4641363), (3210792,4642159), (3210626,4642952), (3207726,4651748),
  (3205084,4656765), (3201832,4661411), (3195339,4668016), (3194710,4668526),
  (3194072,4669025), (3186184,4673880), (3180930,4676013), (3175449,4677468),
  (3166227,4678331), (3165417,4678316), (3164608,4678286), (3160394,4677894),
  (3157598,4677410), (3154839,4676751), (3150812,4675448), (3150057,4675156),
  (3149307,4674850), (3145483,4673035), (3143023,4671622), (3140658,4670056),
  (3137323,4667450), (3136713,4666916), (3136114,4666372), (3129997,4659417),
  (3127008,4654598), (3124648,4649442), (3122240,4640498), (3122118,4639698),
  (3122011,4638895), (3121676,4632388), (3121951,4628275), (3122602,4624205),
  (3124382,4617937), (3124665,4617179), (3124963,4616426), (3129086,4608579),
  (3132352,4604221), (3136120,4600289), (3143189,4594942), (3143884,4594526),
  (3144586,4594122), (3152700,4590555), (3157970,4589181), (3163368,4588454),
  (3172228,4588678), (3173031,4588785), (3173832,4588907), (3180782,4590604),
  (3184962,4592220), (3188961,4594244), (3194874,4598271), (3195500,4598785),
  (3196117,4599309), (3201137,4604406), (3203843,4607979), (3206181,4611803),
  (3209094,4618337), (3209357,4619103), (3209606,4619873), (3211122,4626358),
  (3211579,4630537), (3211644,4634740)]

def data8 : List Pixel := [
  (3394993,6099190), (3395000,6100000), (3394993,6100810), (3393848,6110117),
  (3392205,6115613), (3389876,6120855), (3384688,6128666), (3384166,6129286),
  (3383634,6129896), (3378914,6134482), (3375607,6137004), (3372081,6139210),
  (3366127,6142011), (3365368,6142294), (3364604,6142564), (3358240,6144239),
  (3354121,6144811), (3349966,6145000), (3343404,6144514), (3342604,6144388),
  (3341806,6144248), (3332891,6141621), (3327776,6139129), (3323016,6136012),
  (3316194,6129701), (3315665,6129087), (3315147,6128465), (3310042,6120697),
  (3307750,6115490), (3306133,6110036), (3305007,6100810), (3305000,6100000),
  (3305007,6099190), (3305333,6094534), (3305812,6091490), (3306498,6088486),
  (3307924,6084042), (3308218,6083288), (3308526,6082538), (3310439,6078554),
  (3311925,6076014), (3313574,6073577), (3316342,6070131), (3316885,6069530),
  (3317439,6068939), (3320643,6065895), (3322935,6064049), (3325342,6062357),
  (3329154,6060120), (3329875,6059751), (3330603,6059395), (3339644,6056208),
  (3345417,6055234), (3351267,6055018), (3360766,6056307), (3361551,6056508),
  (3362332,6056723), (3371219,6060317), (3376191,6063407), (3380719,6067116),
  (3386988,6074370), (3387443,6075039), (3387886,6075717), (3391451,6082483),
  (3393069,6086960), (3394206,6091583)]

def data9 : List Pixel := [
  (3211551,7203219), (3211485,7204027), (3211406,7204833), (3210277,7211093),
  (3209108,7214956), (3207597,7218698), (3204551,7224284), (3204108,7224962),
  (3203653,7225631), (3201652,7228302), (3200138,7230077), (3198534,7231771),
  (3196092,7234046), (3195474,7234570), (3194847,7235083), (3186515,7240386),
  (3180948,7242673), (3175126,7244198), (3165280,7244979), (3164471,7244946),
  (3163662,7244900), (3153939,7243163), (3148293,7241079), (3142976,7238260),
  (3135200,7232170), (3134626,7231598), (3134063,7231016), (3128081,7223156),
  (3125336,7217801), (3123331,7212126), (3121729,7202380), (3121693,7201571),
  (3121672,7200761), (3122590,7190927), (3124195,7185127), (3126560,7179592),
  (3131978,7171334), (3132499,7170714), (3133032,7170104), (3134813,7168213),
  (3136196,7166885), (3137634,7165618), (3139667,7164000), (3140319,7163519),
  (3140980,7163051), (3150290,7158086), (3156400,7156187), (3162719,7155173),
  (3173265,7155487), (3174066,7155613), (3174863,7155753), (3181021,7157351),
  (3184784,7158809), (3188402,7160598), (3193741,7164056), (3194384,7164550),
  (3195017,7165054), (3199662,7169401), (3202271,7172481), (3204593,7175781),
  (3207629,7181372), (3207958,7182112), (3208273,7182858), (3210275,7188897),
  (3211094,7192848), (3211556,7196858)]

def data10 : List Pixel := [
  (4678326,7199190), (4678333,7200000), (4678326,7200810), (4677200,7210036),
  (4675583,7215490), (4673291,7220697), (4668187,7228464), (4667669,7229087),
  (4667140,7229700), (4660318,7236011), (4655558,7239128), (4650444,7241620),
  (4641529,7244247), (4640731,7244388), (4639931,7244514), (4631711,7244971),
  (4626642,7244500), (4621659,7243459), (4613936,7240605), (4613208,7240249),
  (4612487,7239880), (4607594,7236912), (4604667,7234688), (4601932,7232233),
  (4598095,7227987), (4597597,7227348), (4597110,7226700), (4594014,7221887),
  (4592359,7218605), (4590977,7215199), (4589391,7209700), (4589223,7208908),
  (4589070,7208112), (4588399,7202429), (4588350,7198753), (4588602,7195086),
  (4589588,7189449), (4589785,7188663), (4589996,7187881), (4591884,7182479),
  (4593453,7179154), (4595287,7175969), (4598645,7171334), (4599166,7170715),
  (4599699,7170104), (4605284,7164812), (4609180,7162031), (4613350,7159680),
  (4620511,7156866), (4621289,7156642), (4622071,7156432), (4627437,7155388),
  (4630954,7155063), (4634485,7155015), (4639932,7155486), (4640732,7155612),
  (4641529,7155753), (4650444,7158380), (4655559,7160872), (4660318,7163989),
  (4667140,7170300), (4667669,7170913), (4668187,7171536), (4673291,7179303),
  (4675583,7184510), (4677200,7189965)]

def data11 : List Pixel := [
  (6142564,3364604), (6142294,3365368), (6142011,3366127), (6139210,3372082),
  (6137004,3375607), (6134481,3378914), (6129896,3383634), (6129286,3384167),
  (6128666,3384688), (6120855,3389876), (6115613,3392205), (6110117,3393848),
  (6100810,3394993), (6100000,3395000), (6099190,3394993), (6091583,3394206),
  (6086960,3393069), (6082483,3391451), (6075717,3387886), (6075039,3387443),
  (6074370,3386988), (6067116,3380719), (6063407,3376191), (6060317,3371219),
  (6056723,3362332), (6056508,3361551), (6056307,3360766), (6055018,3351267),
  (6055234,3345417), (6056208,3339644), (6059395,3330603), (6059751,3329875),
  (6060120,3329154), (6062357,3325342), (6064049,3322935), (6065894,3320643),
  (6068939,3317439), (6069530,3316885), (6070131,3316342), (6073577,3313574),
  (6076014,3311925), (6078554,3310439), (6082538,3308526), (6083288,3308218),
  (6084042,3307924), (6088486,3306498), (6091490,3305812), (6094534,3305333),
  (6099190,3305007), (6100000,3305000), (6100810,3305007), (6110036,3306133),
  (6115490,3307750), (6120698,3310042), (6128465,3315147), (6129088,3315665),
  (6129701,3316194), (6136012,3323016), (6139129,3327776), (6141621,3332891),
  (6144248,3341806), (6144388,3342604), (6144514,3343404), (6145000,3349966),
  (6144811,3354121), (6144239,3358241)]

def data12 : List Pixel := [
  (7235083,3194848), (7234570,3195474), (7234046,3196092), (7231771,3198534),
  (7230077,3200138), (7228302,3201652), (7225631,3203653), (7224962,3204108),
  (7224284,3204551), (7218698,3207597), (7214956,3209108), (7211093,3210277),
  (7204833,3211406), (7204027,3211485), (7203219,3211551), (7196858,3211556),
  (7192848,3211094), (7188897,3210275), (7182858,3208273), (7182112,3207958),
  (7181372,3207629), (7175781,3204593), (7172481,3202271), (7169402,3199662),
  (7165054,3195017), (7164550,3194384), (7164056,3193741), (7160598,3188402),
  (7158809,3184784), (7157351,3181021), (7155753,3174863), (7155613,3174066),
  (7155487,3173266), (7155173,3162719), (7156187,3156401), (7158086,3150290),
  (7163051,3140980), (7163519,3140319), (7164000,3139667), (7165618,3137634),
  (7166885,3136196), (7168213,3134813), (7170104,3133032), (7170714,3132499),
  (7171334,3131978), (7179592,3126560), (7185127,3124195), (7190927,3122590),
  (7200761,3121672), (7201571,3121693), (7202380,3121729), (7212126,3123331),
  (7217801,3125336), (7223156,3128081), (7231016,3134063), (7231598,3134626),
  (7232170,3135200), (7238260,3142976), (7241079,3148293), (7243163,3153939),
  (7244900,3163662), (7244946,3164471), (7244979,3165280), (7244198,3175126),
  (7242673,3180948), (7240386,3186515)]

def data13 : List Pixel := [
  (7244514,4639931), (7244388,4640732), (7244247,4641529), (7241620,4650444),
  (7239128,4655559), (7236011,4660318), (7229700,4667140), (7229087,4667669),
  (7228464,4668187), (7220697,4673291), (7215490,4675583), (7210036,4677200),
  (7200810,4678326), (7200000,4678333), (7199190,4678326), (7189965,4677200),
  (7184510,4675583), (7179303,4673291), (7171536,4668187), (7170913,4667669),
  (7170300,4667140), (7163989,4660318), (7160872,4655559), (7158380,4650444),
  (7155753,4641530), (7155612,4640732), (7155486,4639932), (7155015,4634485),
  (7155063,4630954), (7155388,4627437), (7156432,4622071), (7156642,4621289),
  (7156866,4620511), (7159680,4613350), (7162031,4609180), (7164811,4605284),
  (7170104,4599699), (7170714,4599166), (7171334,4598645), (7175969,4595287),
  (7179154,4593453), (7182479,4591884), (7187881,4589996), (7188663,4589785),
  (7189448,4589588), (7195086,4588602), (7198753,4588350), (7202429,4588399),
  (7208112,4589070), (7208908,4589223), (7209700,4589391), (7215199,4590977),
  (7218605,4592359), (7221887,4594014), (7226700,4597110), (7227348,4597597),
  (7227987,4598095), (7232233,4601932), (7234688,4604667), (7236912,4607594),
  (7239880,4612487), (7240249,4613208), (7240605,4613936), (7243459,4621659),
  (7244500,4626642), (7244971,4631711)]

def data14 : List Pixel := [
  (2983333,2983333), (4175017,1975019), (1975017,4175019), (4327777,2372222),
  (4816683,1883352), (3991683,3258352), (2372222,4327777), (1883350,4816685),
  (3258350,3991685), (4266666,4266666), (4816683,4083352), (4083350,4816685),
  (2983333,5366666), (1975017,5550019), (4175017,5550019), (2372222,6100000),
  (1883350,6100019), (3258350,6650019), (4327777,6100000), (4816683,6100019),
  (3991683,6650019), (4266666,7933333), (4083350,8300019), (4816683,8300019),
  (5366666,2983333), (5550017,1975019), (5550017,4175019), (6100000,2372222),
  (6100017,1883352), (6650017,3258352), (6100000,4327777), (6100017,4816685),
  (6650017,3991685), (7933333,4266666), (8300017,4083352), (8300017,4816685),
  (150000,3500000), (4985000,9900000), (5015000,9900000), (9900000,5000000)]

def pointTable (v : ℕ) : List Pixel :=
  match v with
  | 0 => data0
  | 1 => data1
  | 2 => data2
  | 3 => data3
  | 4 => data4
  | 5 => data5
  | 6 => data6
  | 7 => data7
  | 8 => data8
  | 9 => data9
  | 10 => data10
  | 11 => data11
  | 12 => data12
  | 13 => data13
  | _ => data14

def localPoint (t : Tag) : Pixel :=
  let n := code t
  let p := ((pointTable (n/66))[n%66]?).getD (0,0)
  (1024*p.1+n,1024*p.2)

def place (x y : ℕ) (t : Tag) : Pixel := delta x y + localPoint t

def ring3 (v : Sig) (i : Slot) : List Stick :=
  let a := localPoint (part v i (some false))
  let b := localPoint (part v i none)
  let c := localPoint (part v i (some true))
  let d := localPoint (part v (nextSlot i) (some false))
  [(a,b),(b,c),(c,d)]

def spokes (c : Check) : List Stick :=
  (maxWires c).map fun w =>
    (localPoint (.inr c),place (dx w.dir) (dy w.dir) (part w.sig w.slot (some w.bit)))

def checkList : List Check :=
  ((List.finRange 12).product (List.finRange 3)).map Sum.inl ++ (List.finRange 4).map Sum.inr

def groups : List (List Stick) :=
  (List.finRange 14).map (fun v => (List.finRange 22).flatMap (ring3 v)) ++ checkList.map spokes

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem coords_bound : ∀ t : Tag,
    (localPoint t).1 < pitch ∧ (localPoint t).2 < pitch ∧ code t < 1024 := by
  decide +kernel

theorem local_inj : Function.Injective localPoint := by
  intro a b h
  apply code_inj
  have he := congrArg Prod.fst h
  simp only [localPoint] at he
  have := (coords_bound a).2.2
  have := (coords_bound b).2.2
  omega

end M43720

/- Check a superset of all possible edges, including alternate ports.
Use disjoint bounding boxes or the sign of an oriented area. Partition
the finite checks to keep the kernel working set small. -/

namespace M43720

def leftOf (a b c : Pixel) : Bool :=
  decide (a.2*b.1 + b.2*c.1 + c.2*a.1 < a.1*b.2 + b.1*c.2 + c.1*a.2)

def onLeft (a b c d : Pixel) : Bool :=
  let h := leftOf a b c
  let k := leftOf a b d
  (h && (k || d == a || d == b)) || (k && (c == a || c == b))

def aside (e f : Stick) : Bool :=
  onLeft e.1 e.2 f.1 f.2 || onLeft e.2 e.1 f.1 f.2

def endsBefore (e f : Stick) : Bool :=
  decide (max e.1.1 e.2.1 < min f.1.1 f.2.1) ||
  decide (max e.1.2 e.2.2 < min f.1.2 f.2.2)

def fits (e f : Stick) : Bool :=
  endsBefore e f || endsBefore f e || e == f || aside e f || aside f e

def bounds : List Stick → Stick
  | [] => ((2*pitch,2*pitch),(0,0))
  | e :: l =>
    let b := bounds l
    ((min (min e.1.1 e.2.1) b.1.1, min (min e.1.2 e.2.2) b.1.2),
      (max (max e.1.1 e.2.1) b.2.1, max (max e.1.2 e.2.2) b.2.2))

def bundleOK (l r : List Stick) : Bool :=
  endsBefore (bounds l) (bounds r) || endsBefore (bounds r) (bounds l) ||
    l.all (fun e => r.all (fun f => fits e f))

def arcs (v : Sig) := (List.finRange 22).map (ring3 v)

def circles (v : Sig) := (List.finRange 22).flatMap (ring3 v)

def links := checkList.map spokes

def entrances := [circles 0,circles 1] ++ links
def exits := [spokes (.inr 1),spokes (.inr 2),spokes (.inr 3)]

def gap : ℕ := 1024000000

def limits (l : List Stick) : Bool :=
  let b := bounds l
  (decide (b.2.1 < pitch + gap) && decide (b.2.2 < pitch + gap)) &&
    ((decide (b.2.1 < pitch) && decide (b.2.2 < pitch)) || exits.contains l) &&
    ((decide (gap ≤ b.1.1) && decide (gap ≤ b.1.2)) || entrances.contains l)

def verify (t u : Pixel) : Bool :=
  (exits.map (List.map (shift t))).all fun l =>
    (entrances.map (List.map (shift u))).all fun r => bundleOK l r

def remote (l r : List Stick) :=
  endsBefore (bounds l) (bounds r) || endsBefore (bounds r) (bounds l)

def oneRing (v : Sig) :=
  ((arcs v).all fun a => (arcs v).all (bundleOK a)) &&
    (links.all fun l => remote (circles v) l ||
      (arcs v).all fun a => bundleOK a l)

def distinctRings :=
  (List.finRange 14).all fun v => (List.finRange 14).all fun w =>
    v == w || remote (circles v) (circles w)

def crossLinks := links.all fun l => links.all (bundleOK l)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 10000000 in
theorem verify_all :
    (distinctRings = true) ∧
    (crossLinks = true) ∧
    (oneRing 0 = true ∧ oneRing 1 = true) ∧
    (oneRing 2 = true ∧ oneRing 3 = true) ∧
    (oneRing 4 = true ∧ oneRing 5 = true) ∧
    (oneRing 6 = true ∧ oneRing 7 = true) ∧
    (oneRing 8 = true ∧ oneRing 9 = true) ∧
    (oneRing 10 = true ∧ oneRing 11 = true) ∧
    (oneRing 12 = true ∧ oneRing 13 = true) ∧
    (verify (delta 0 0) (delta 1 0) = true) ∧
    (verify (delta 0 0) (delta 0 1) = true) ∧
    (verify (delta 0 0) (delta 1 1) = true) ∧
    (verify (delta 0 1) (delta 1 0) = true) ∧
    (groups.all limits = true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals decide +kernel

theorem rings_apart : distinctRings = true := verify_all.1
theorem links_ok : crossLinks = true := verify_all.2.1
theorem circle0 : oneRing 0 = true ∧ oneRing 1 = true := verify_all.2.2.1
theorem circle2 : oneRing 2 = true ∧ oneRing 3 = true := verify_all.2.2.2.1
theorem circle4 : oneRing 4 = true ∧ oneRing 5 = true := verify_all.2.2.2.2.1
theorem circle6 : oneRing 6 = true ∧ oneRing 7 = true := verify_all.2.2.2.2.2.1
theorem circle8 : oneRing 8 = true ∧ oneRing 9 = true := verify_all.2.2.2.2.2.2.1
theorem circle10 : oneRing 10 = true ∧ oneRing 11 = true := verify_all.2.2.2.2.2.2.2.1
theorem circle12 : oneRing 12 = true ∧ oneRing 13 = true := verify_all.2.2.2.2.2.2.2.2.1
theorem right_check : verify (delta 0 0) (delta 1 0) = true := verify_all.2.2.2.2.2.2.2.2.2.1
theorem down_check : verify (delta 0 0) (delta 0 1) = true := verify_all.2.2.2.2.2.2.2.2.2.2.1
theorem corner_check : verify (delta 0 0) (delta 1 1) = true := verify_all.2.2.2.2.2.2.2.2.2.2.2.1
theorem cross_check : verify (delta 0 1) (delta 1 0) = true := verify_all.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem limit_check : groups.all limits = true := verify_all.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem circle_ok (v : Sig) : oneRing v = true := by
  have h : ∀ v : Sig, v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 ∨ v = 8 ∨ v = 9 ∨ v = 10 ∨ v = 11 ∨ v = 12 ∨ v = 13 := by decide
  rcases h v with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact circle0.1
  · exact circle0.2
  · exact circle2.1
  · exact circle2.2
  · exact circle4.1
  · exact circle4.2
  · exact circle6.1
  · exact circle6.2
  · exact circle8.1
  · exact circle8.2
  · exact circle10.1
  · exact circle10.2
  · exact circle12.1
  · exact circle12.2

end M43720

/- Lift the finite checks to arbitrary translated tiles. The bands at
tile boundaries restrict which groups need comparisons across tiles. -/

namespace M43720

def Present (e : Stick) : Prop := ∃ l ∈ groups, e ∈ l
def Drawn (e : Stick) : Prop :=
  ∃ (x y : ℕ) (g : Stick), Present g ∧ e = shift (delta x y) g

def Inside (e b : Stick) : Prop :=
  b.1.1 ≤ min e.1.1 e.2.1 ∧ b.1.2 ≤ min e.1.2 e.2.2 ∧
  max e.1.1 e.2.1 ≤ b.2.1 ∧ max e.1.2 e.2.2 ≤ b.2.2

theorem inside_bounds {e : Stick} {l : List Stick} (h : e ∈ l) : Inside e (bounds l) := by
  induction l with
  | nil => contradiction
  | cons f l ih =>
    rcases List.mem_cons.mp h with rfl|hm
    · simp only [Inside, bounds]; omega
    · have ht := ih hm
      simp only [Inside, bounds] at ht ⊢
      omega

theorem inside_before {e f g h : Stick} (he : Inside e g) (hf : Inside f h)
    (hs : endsBefore g h = true) : endsBefore e f = true := by
  simp only [endsBefore, Bool.or_eq_true, decide_eq_true_eq] at hs ⊢
  unfold Inside at he hf
  omega

theorem bundle_fits {e f : Stick} {l r : List Stick} (he : e ∈ l) (hf : f ∈ r)
    (h : bundleOK l r = true) : fits e f = true := by
  simp only [bundleOK, Bool.or_eq_true, List.all_eq_true] at h
  rcases h with (h|h)|h
  · simp [fits, inside_before (inside_bounds he) (inside_bounds hf) h]
  · simp [fits, inside_before (inside_bounds hf) (inside_bounds he) h]
  · exact h e he f hf

variable {e f : Stick}

theorem within_limits {l : List Stick} (hl : l ∈ groups) (he : e ∈ l) :
    (max e.1.1 e.2.1 < pitch+gap ∧ max e.1.2 e.2.2 < pitch+gap) ∧
    ((max e.1.1 e.2.1 < pitch ∧ max e.1.2 e.2.2 < pitch) ∨ l ∈ exits) ∧
    ((gap ≤ min e.1.1 e.2.1 ∧ gap ≤ min e.1.2 e.2.2) ∨ l ∈ entrances) := by
  have h := List.all_eq_true.mp limit_check l hl
  simp only [limits, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.contains_iff_mem] at h
  obtain ⟨h1,h2,h3,h4⟩ := inside_bounds he
  exact ⟨⟨h3.trans_lt h.1.1.1, h4.trans_lt h.1.1.2⟩,
    h.1.2.imp_left (fun a => ⟨h3.trans_lt a.1, h4.trans_lt a.2⟩),
    h.2.imp_left (fun a => ⟨a.1.trans h1,a.2.trans h2⟩)⟩

theorem verify_fits {i j k l : ℕ} (h : verify (delta i j) (delta k l) = true)
    (step : i < k ∨ j < l) (he : Present e) (hf : Present f) :
    fits (shift (delta i j) e) (shift (delta k l) f) = true := by
  obtain ⟨p,hp,hep⟩ := he
  obtain ⟨q,hq,hfq⟩ := hf
  obtain ⟨hh,hu,_⟩ := within_limits hp hep
  have hv := (within_limits hq hfq).2.2
  rcases hu with hu|hu
  · have h' : endsBefore (shift (delta i j) e) (shift (delta k l) f) = true := by
      simp [endsBefore,shift,delta,pitch] at hu ⊢
      omega
    simp [fits,h']
  rcases hv with hv|hv
  · have h' : endsBefore (shift (delta i j) e) (shift (delta k l) f) = true := by
      simp [endsBefore,shift,delta,pitch,gap] at hh hv ⊢
      omega
    simp [fits,h']
  simp only [verify,List.all_eq_true] at h
  apply bundle_fits (List.mem_map_of_mem (f := shift (delta i j)) hep)
    (List.mem_map_of_mem (f := shift (delta k l)) hfq)
  exact h _ (List.mem_map_of_mem hu) _ (List.mem_map_of_mem hv)

theorem shift_shift (a b : Pixel) (e : Stick) :
    shift a (shift b e) = shift (a + b) e := by simp [shift, add_assoc]

theorem delta_add (x y i j : ℕ) : delta (x+i) (y+j) = delta x y + delta i j := by
  ext <;> simp [delta, Nat.mul_add]

theorem left_shift (t a b c : Pixel) :
    leftOf (t+a) (t+b) (t+c) = leftOf a b c := by
  apply Bool.eq_iff_iff.mpr
  simp [leftOf]
  constructor <;> intro h <;> nlinarith only [h]

theorem aside_shift (t : Pixel) (e f : Stick) :
    aside (shift t e) (shift t f) = aside e f := by
  apply Bool.eq_iff_iff.mpr
  simp [aside, onLeft, shift, left_shift]

theorem ends_shift (t : Pixel) (e f : Stick) :
    endsBefore (shift t e) (shift t f) = endsBefore e f := by
  apply Bool.eq_iff_iff.mpr
  simp [endsBefore, shift]

theorem shift_inj (t : Pixel) : Function.Injective (shift t) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  simpa [shift] using h

theorem fits_shift (t : Pixel) (e f : Stick) :
    fits (shift t e) (shift t f) = fits e f := by
  apply Bool.eq_iff_iff.mpr
  simp [fits, aside_shift, ends_shift, (shift_inj t).eq_iff]

theorem fits_symm {e f : Stick} (h : fits e f = true) : fits f e = true := by
  simp only [fits, Bool.or_eq_true, beq_iff_eq] at *
  rcases h with (((h|h)|h)|h)|h <;> simp_all

theorem of_remote {l r : List Stick} (he : e ∈ l) (hf : f ∈ r) (h : remote l r = true) :
    fits e f = true := by
  apply bundle_fits he hf
  exact Bool.or_eq_true_iff.mpr (Or.inl h)

theorem ring_pieces {v : Sig} (he : e ∈ circles v) : ∃ l ∈ arcs v, e ∈ l := by
  obtain ⟨i,hi,h⟩ := List.mem_flatMap.mp he
  exact ⟨ring3 v i, List.mem_map.mpr ⟨i,hi,rfl⟩, h⟩

theorem same_ring {v : Sig} (he : e ∈ circles v) (hf : f ∈ circles v) : fits e f = true := by
  obtain ⟨l,hl,he⟩ := ring_pieces he
  obtain ⟨r,hr,hf⟩ := ring_pieces hf
  have h := circle_ok v
  simp only [oneRing, Bool.and_eq_true, List.all_eq_true] at h
  exact bundle_fits he hf (h.1 l hl r hr)

theorem rings_fit {v w : Sig} (he : e ∈ circles v) (hf : f ∈ circles w) :
    fits e f = true := by
  have h := rings_apart
  simp only [distinctRings, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  rcases h v (List.mem_finRange _) w (List.mem_finRange _) with rfl | h'
  · exact same_ring he hf
  · exact of_remote he hf h'

theorem mix_fit {v : Sig} {r : List Stick} (he : e ∈ circles v) (hr : r ∈ links) (hf : f ∈ r) :
    fits e f = true := by
  have h := circle_ok v
  simp only [oneRing, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true] at h
  rcases h.2 r hr with h'|h'
  · exact of_remote he hf h'
  · obtain ⟨l,hl,h''⟩ := ring_pieces he
    exact bundle_fits h'' hf (h' l hl)

theorem present_cases (he : Present e) :
    (∃ v, e ∈ circles v) ∨ ∃ l ∈ links, e ∈ l := by
  obtain ⟨l,hl,h⟩ := he
  change l ∈ (List.finRange 14).map circles ++ links at hl
  rcases List.mem_append.mp hl with hl|hl
  · obtain ⟨v,_,rfl⟩ := List.mem_map.mp hl
    exact Or.inl ⟨v,h⟩
  · exact Or.inr ⟨l,hl,h⟩

theorem home_fit (he : Present e) (hf : Present f) : fits e f = true := by
  rcases present_cases he with ⟨v,he⟩|⟨l,hl,he⟩ <;>
    rcases present_cases hf with ⟨w,hf⟩|⟨r,hr,hf⟩
  · exact rings_fit he hf
  · exact mix_fit he hr hf
  · exact fits_symm (mix_fit hf hl he)
  · have h := links_ok
    simp only [crossLinks,List.all_eq_true] at h
    exact bundle_fits he hf (h l hl r hr)

theorem translate_check (x y : ℕ) {i j k l : ℕ}
    (h : verify (delta i j) (delta k l) = true) (step : i < k ∨ j < l)
    (he : Present e) (hf : Present f) :
    fits (shift (delta (x+i) (y+j)) e) (shift (delta (x+k) (y+l)) f) = true := by
  rw [delta_add, delta_add x y, ← shift_shift, ← shift_shift, fits_shift]
  exact verify_fits h step he hf

theorem before_far {x y a b : ℕ} (he : Present e) (h : x+2 ≤ a ∨ y+2 ≤ b) :
    endsBefore (shift (delta x y) e) (shift (delta a b) f) = true := by
  obtain ⟨l,hl,hel⟩ := he
  have h' := (within_limits hl hel).1
  simp [endsBefore,shift,delta,pitch,gap] at h' ⊢
  omega

theorem nearby_fits {x y a b : ℕ} (he : Present e) (hf : Present f) (hx : x ≤ a) :
    fits (shift (delta x y) e) (shift (delta a b) f) = true := by
  by_cases far : x+2 ≤ a ∨ y+2 ≤ b
  · simp [fits, before_far he far]
  by_cases above : b+2 ≤ y
  · apply fits_symm
    simp [fits, before_far hf (x := a) (a := x) (Or.inr above)]
  rcases (show a = x ∨ a = x+1 by omega) with ha|ha <;> subst a
  · rcases (show b = y ∨ b = y+1 ∨ y = b+1 by omega) with hb|hb|hb
    · subst b; rw [fits_shift]; exact home_fit he hf
    · subst b; exact translate_check x y (i := 0) (j := 0) (k := 0) (l := 1) down_check (by decide) he hf
    · subst y; exact fits_symm (translate_check x b (i := 0) (j := 0) (k := 0) (l := 1) down_check (by decide) hf he)
  · rcases (show b = y ∨ b = y+1 ∨ y = b+1 by omega) with hb|hb|hb
    · subst b; exact translate_check x y (i := 0) (j := 0) (k := 1) (l := 0) right_check (by decide) he hf
    · subst b; exact translate_check x y (i := 0) (j := 0) (k := 1) (l := 1) corner_check (by decide) he hf
    · subst y; exact translate_check x b (i := 0) (j := 1) (k := 1) (l := 0) cross_check (by decide) he hf

theorem all_fit (he : Drawn e) (hf : Drawn f) : fits e f = true := by
  obtain ⟨x,y,g,hg,rfl⟩ := he
  obtain ⟨a,b,h,hh,rfl⟩ := hf
  rcases le_total x a with h|h
  · exact nearby_fits hg hh h
  · exact fits_symm (nearby_fits hh hg h)

end M43720

/- Every actual edge has one of the checked orientations. -/

namespace M43720

open OMA.S_mo_43720

variable {φ : Formula3}

def pixel (x : Node φ) := place x.1.2.val x.1.1.val x.2

theorem pixel_inj (φ : Formula3) : Function.Injective (pixel (φ := φ)) := by
  rintro ⟨z,t⟩ ⟨w,u⟩ h
  change delta z.2.val z.1.val + localPoint t = delta w.2.val w.1.val + localPoint u at h
  have hz : z = w := by
    obtain ⟨hx,hy,_⟩ := coords_bound t
    obtain ⟨hx',hy',_⟩ := coords_bound u
    have a := congrArg Prod.fst h
    have b := congrArg Prod.snd h
    simp [delta, pitch] at hx hy hx' hy' a b
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  subst w
  rw [local_inj (add_left_cancel h)]

theorem has_ring {v : Sig} {i : Slot} {e : Stick} (h : e ∈ ring3 v i) : Present e := by
  refine ⟨(List.finRange 22).flatMap (ring3 v), List.mem_append_left _ ?_,
    List.mem_flatMap.mpr ⟨i,List.mem_finRange _,h⟩⟩
  exact List.mem_map.mpr ⟨v,List.mem_finRange _,rfl⟩

theorem check_mem (c : Check) : c ∈ checkList := by
  rcases c with ⟨i,t⟩|k
  · exact List.mem_append_left _ (List.mem_map.mpr
      ⟨(i,t),List.mem_product.mpr ⟨List.mem_finRange _,List.mem_finRange _⟩,rfl⟩)
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨k,List.mem_finRange _,rfl⟩)

theorem has_spoke (c : Check) {w : Wire} (h : w ∈ maxWires c) :
    Present (localPoint (.inr c),place (dx w.dir) (dy w.dir) (part w.sig w.slot (some w.bit))) := by
  refine ⟨spokes c, List.mem_append_right _ (List.mem_map.mpr ⟨c,check_mem c,rfl⟩), ?_⟩
  exact List.mem_map.mpr ⟨w,h,rfl⟩

theorem link_drawn {z u : Cell φ} {c : Check} {v : Sig} {i : Slot} {p : Phase}
    (h : joins z c u v i p) : Drawn (pixel (φ := φ) (z,.inr c),pixel (φ := φ) (u,part v i p)) := by
  obtain ⟨w,hw,rfl,rfl,rfl,hg⟩ := h
  refine ⟨z.2.val,z.1.val,_,has_spoke c ((wires_limit _ _).2 w hw),?_⟩
  simp only [pixel, shift, place, ← hg.1, ← hg.2, delta_add, add_assoc]

theorem around_drawn (v : Sig) {i j : Slot} {p q : Phase} (h : around i p j q) :
    Present (localPoint (part v i p),localPoint (part v j q)) ∨
    Present (localPoint (part v j q),localPoint (part v i p)) := by
  have h₀ (i : Slot) : Present (localPoint (part v i (some false)),localPoint (part v i none)) :=
    has_ring (v := v) (i := i) (by simp [ring3])
  have h₁ (i : Slot) : Present (localPoint (part v i none),localPoint (part v i (some true))) :=
    has_ring (v := v) (i := i) (by simp [ring3])
  have h₂ (i : Slot) : Present (localPoint (part v i (some true)),
      localPoint (part v (nextSlot i) (some false))) :=
    has_ring (v := v) (i := i) (by simp [ring3])
  rcases p with _|(_|_) <;> rcases q with _|(_|_) <;> simp [around] at h
  all_goals subst_vars
  · exact Or.inr (h₀ _)
  · exact Or.inl (h₁ _)
  · exact Or.inl (h₀ _)
  · exact Or.inr (h₂ _)
  · exact Or.inr (h₁ _)
  · exact Or.inl (h₂ _)

theorem edge_drawn {x y : Node φ} (h : edge φ x y) :
    Drawn (pixel x,pixel y) ∨ Drawn (pixel y,pixel x) := by
  rcases x with ⟨z,⟨v,i,p⟩|c⟩ <;> rcases y with ⟨u,⟨w,j,q⟩|d⟩
  · change z = u ∧ v = w ∧ around i p j q at h
    obtain ⟨rfl,rfl,h⟩ := h
    rcases around_drawn v h with he|he
    · exact Or.inl ⟨z.2.val,z.1.val,_,he,rfl⟩
    · exact Or.inr ⟨z.2.val,z.1.val,_,he,rfl⟩
  · exact Or.inr (link_drawn h)
  · exact Or.inl (link_drawn h)
  · exact False.elim h

end M43720

/- Soundness of the integer tests for closed segments in the real plane. -/

namespace M43720

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def realPt (p : Pixel) : Plane := WithLp.toLp 2 (fun i => if i = 0 then (p.1 : ℝ) else p.2)

theorem real_fst (p : Pixel) : realPt p 0 = (p.1 : ℝ) := rfl
theorem real_snd (p : Pixel) : realPt p 1 = (p.2 : ℝ) := rfl

theorem real_inj : Function.Injective realPt := by
  intro a b h
  have h₀ := congrArg (fun p : Plane => p 0) h
  have h₁ := congrArg (fun p : Plane => p 1) h
  simp only [real_fst, real_snd, Nat.cast_inj] at h₀ h₁
  exact Prod.ext h₀ h₁

def tips (e : Stick) : Set Plane := {realPt e.1,realPt e.2}
def lineSeg (e : Stick) : Set Plane := segment ℝ (realPt e.1) (realPt e.2)

def Contact (e f : Stick) : Prop :=
  ∀ p : Plane, p ∈ lineSeg e → p ∈ lineSeg f → p ∈ tips e ∧ p ∈ tips f

def Clean (e f : Stick) : Prop := tips e = tips f ∨ Contact e f

variable {e f : Stick} {a b c d : Pixel}

theorem tips_rev (e : Stick) : tips e.swap = tips e := Set.pair_comm _ _

theorem line_rev (e : Stick) : lineSeg e.swap = lineSeg e := segment_symm ℝ _ _

theorem Contact.symm (h : Contact e f) : Contact f e :=
  fun x hf he => (h x he hf).symm

theorem Contact.rev (h : Contact e f) : Contact e.swap f := by
  unfold Contact at *
  rwa [line_rev, tips_rev]

theorem Clean.rev (h : Clean e f) : Clean e.swap f := by
  rcases h with h|h
  · exact Or.inl ((tips_rev e).trans h)
  · exact Or.inr h.rev

theorem Clean.symm (h : Clean e f) : Clean f e := h.imp Eq.symm Contact.symm

theorem coord_bounds {p : Plane} (i : Fin 2) (h : p ∈ lineSeg e) :
    min (realPt e.1 i) (realPt e.2 i) ≤ p i ∧ p i ≤ max (realPt e.1 i) (realPt e.2 i) := by
  obtain ⟨s,t,hs,ht,he,rfl⟩ := h
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  constructor
  · let r := min (realPt e.1 i) (realPt e.2 i)
    calc
      r = s * r + t * r := by rw [← add_mul, he, one_mul]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (min_le_left ..) hs)
        (mul_le_mul_of_nonneg_left (min_le_right ..) ht)
  · let r := max (realPt e.1 i) (realPt e.2 i)
    calc
      _ ≤ s * r + t * r := add_le_add (mul_le_mul_of_nonneg_left (le_max_left ..) hs)
        (mul_le_mul_of_nonneg_left (le_max_right ..) ht)
      _ = r := by rw [← add_mul, he, one_mul]

theorem before_contact (h : endsBefore e f = true) : Contact e f := by
  intro p he hf
  have bound (i : Fin 2) :=
    le_trans (coord_bounds i hf).1 (coord_bounds i he).2
  exfalso
  simp only [endsBefore, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h|h
  · have he' := bound 0
    rw [real_fst, real_fst, real_fst, real_fst] at he'
    rw [← Nat.cast_min, ← Nat.cast_max] at he'
    exact h.not_ge (by exact_mod_cast he')
  · have he' := bound 1
    rw [real_snd, real_snd, real_snd, real_snd] at he'
    rw [← Nat.cast_min, ← Nat.cast_max] at he'
    exact h.not_ge (by exact_mod_cast he')

def area (a b p : Plane) : ℝ :=
  (b 0 - a 0)*(p 1 - a 1) - (b 1 - a 1)*(p 0 - a 0)

theorem area_affine (a b c d : Plane) {s t : ℝ} (he : s+t = 1) :
    area a b (s • c + t • d) = s * area a b c + t * area a b d := by
  have eh : t = 1-s := by linarith
  rw [eh]
  simp only [area, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem area_zero {p : Plane} (h : p ∈ lineSeg e) : area (realPt e.1) (realPt e.2) p = 0 := by
  obtain ⟨s,t,_,_,he,rfl⟩ := h
  rw [area_affine _ _ _ _ he]
  unfold area
  ring

theorem left_pos (h : leftOf a b c = true) : 0 < area (realPt a) (realPt b) (realPt c) := by
  have he : (a.2 : ℝ)*b.1 + (b.2 : ℝ)*c.1 + (c.2 : ℝ)*a.1 <
      (a.1 : ℝ)*b.2 + (b.1 : ℝ)*c.2 + (c.1 : ℝ)*a.2 := by
    exact_mod_cast of_decide_eq_true h
  simp only [area, real_fst, real_snd]
  linarith

theorem both_left (hc : leftOf a b c = true) (hd : leftOf a b d = true) :
    Contact (a,b) (c,d) := by
  rintro p hp ⟨s,t,hs,ht,he,rfl⟩
  have hx := area_zero hp
  rw [area_affine _ _ _ _ he] at hx
  have h₁ := left_pos hc
  have h₂ := left_pos hd
  rcases hs.eq_or_lt with h|h
  · have h' : t = 1 := by linarith
    rw [← h, h', zero_mul, zero_add, one_mul] at hx
    exact (h₂.ne' hx).elim
  · exact ((add_pos_of_pos_of_nonneg (mul_pos h h₁) (mul_nonneg ht h₂.le)).ne' hx).elim

theorem one_left (hc : leftOf a b c = true) (hd : d = a ∨ d = b) :
    Contact (a,b) (c,d) := by
  have he : realPt d ∈ lineSeg (a,b) := by
    rcases hd with rfl|rfl
    · exact left_mem_segment ℝ _ _
    · exact right_mem_segment ℝ _ _
  rintro p hp ⟨s,t,_,_,h,rfl⟩
  have hx := area_zero hp
  rw [area_affine _ _ _ _ h, area_zero he, mul_zero, add_zero] at hx
  have hs := (mul_eq_zero.mp hx).resolve_right (left_pos hc).ne'
  have ht : t = 1 := by linarith
  rw [hs,ht,zero_smul,zero_add,one_smul]
  rcases hd with rfl|rfl <;> simp [tips]

theorem onleft_contact (h : onLeft a b c d = true) : Contact (a,b) (c,d) := by
  simp only [onLeft, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨hc,(hd|hd)|hd⟩|⟨hd,hc⟩
  · exact both_left hc hd
  · exact one_left hc (Or.inl hd)
  · exact one_left hc (Or.inr hd)
  · exact (one_left hd hc).symm.rev.symm

theorem aside_contact (h : aside e f = true) : Contact e f := by
  rcases Bool.or_eq_true_iff.mp h with h|h
  · exact onleft_contact h
  · exact (onleft_contact h).rev

theorem fits_clean (h : fits e f = true) : Clean e f := by
  simp only [fits, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (((h|h)|h)|h)|h
  · exact Or.inr (before_contact h)
  · exact Or.inr (before_contact h).symm
  · exact Or.inl (congrArg tips h)
  · exact Or.inr (aside_contact h)
  · exact Or.inr (aside_contact h).symm

end M43720

/- Every vertex is incident to an edge. Thus the pairwise checks also
exclude a third vertex on any closed edge. -/

namespace M43720

open OMA.S_mo_43720

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem wires_nonempty : ∀ (m : Flags) (c : Check), wires m c ≠ [] := by decide +kernel

variable {φ : Formula3}

theorem incident (x : Node φ) : ∃ y, edge φ x y := by
  rcases x with ⟨z,⟨v,i,p⟩|c⟩
  · cases p
    · exact ⟨(z,part v i (some false)),rfl,rfl,rfl⟩
    · exact ⟨(z,part v i none),rfl,rfl,rfl⟩
  · obtain ⟨w,hw⟩ : ∃ w, w ∈ wires (flags φ z) c := by
      have hh := wires_nonempty (flags φ z) c
      cases h : wires (flags φ z) c with
      | nil => exact (hh h).elim
      | cons w l => exact ⟨w,List.mem_cons_self⟩
    obtain ⟨u,hg⟩ := wire_goes z c w hw
    exact ⟨(u,part w.sig w.slot (some w.bit)),w,hw,rfl,rfl,rfl,hg⟩

theorem clean_edges {a b c d : Node φ} (hab : edge φ a b) (hcd : edge φ c d) :
    Clean (pixel a,pixel b) (pixel c,pixel d) := by
  rcases edge_drawn hab with h|h <;> rcases edge_drawn hcd with k|k
  · exact fits_clean (all_fit h k)
  · exact (fits_clean (all_fit k h)).rev.symm
  · exact (fits_clean (all_fit h k)).rev
  · exact (fits_clean (all_fit h k)).rev.symm.rev.symm

noncomputable def position (φ : Formula3) (i : Fin (tile.graph φ).n) :=
  realPt (pixel (number Tag φ i))

theorem position_inj (φ : Formula3) : Function.Injective (position φ) :=
  real_inj.comp ((pixel_inj φ).comp (number Tag φ).injective)

theorem planar (φ : Formula3) : IsPlanar (tile.graph φ) := by
  have inj := position_inj φ
  refine ⟨position φ, inj, ?_, ?_⟩
  · intro i j k hij hki hkj hmem
    obtain ⟨u,hu⟩ := incident (number Tag φ k)
    have he := clean_edges ((tile.adj φ i j).mp hij) hu
    have ht : position φ k ∈ ({position φ i,position φ j} : Set Plane) := by
      rcases he with he|he
      · change position φ k ∈ tips (pixel (number Tag φ i),pixel (number Tag φ j))
        rw [he]
        exact Set.mem_insert _ _
      · exact (he (position φ k) hmem (left_mem_segment ℝ _ _)).1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, inj.eq_iff] at ht
    exact ht.elim hki hkj
  · intro i j k l hij hkl hne
    have he := clean_edges ((tile.adj φ i j).mp hij) ((tile.adj φ k l).mp hkl)
    rcases he with he|he
    · exfalso
      apply hne
      change ({position φ i,position φ j} : Set Plane) = {position φ k,position φ l} at he
      ext x
      have hx := Set.ext_iff.mp he (position φ x)
      simpa only [Set.mem_insert_iff,Set.mem_singleton_iff,inj.eq_iff] using hx
    · apply Set.disjoint_left.mpr
      intro p hp hq
      have ht : p ∈ ({position φ i,position φ j} : Set Plane) :=
        (he p (openSegment_subset_segment ℝ _ _ hp) (openSegment_subset_segment ℝ _ _ hq)).1
      have hd : position φ i ≠ position φ j := by
        intro h
        have e := inj h
        subst j
        exact edge_irr _ _ ((tile.adj φ i i).mp hij)
      rcases Set.mem_insert_iff.mp ht with rfl|h
      · exact hd (left_mem_openSegment_iff.mp hp)
      · rw [Set.mem_singleton_iff] at h
        subst p
        exact hd (right_mem_openSegment_iff.mp hp)

end M43720

open M43720 in
theorem OMA.solution : type_of% @OMA.S_mo_43720.main := by
  exact ⟨tile.reduce budget, tile.poly budget, fun φ =>
    ⟨planar φ, two_color φ, degree_three φ, correct φ⟩⟩
