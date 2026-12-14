import OMAReductions.R_oeis_a303769_R1

-- Step oeis-a303769.R1.H2: hypothesis H2 of reduction oeis-a303769.R1
-- The merged root proof is copied below (its final theorem renamed from OMA.solution to
-- OMA.rootSolution_oeis_a303769); credit to its authors. Only to lower checker memory, its `decide`
-- calls run as `decide +kernel`, decide-proved theorems are stated as `def`, and each automaton
-- transition premise is checked one state at a time (`intro q; fin_cases q <;> decide +kernel`).
-- Its theorem Karttunen.from_finite_traces derives this step (Karttunen.GeometryReduction.H2) from the
-- automaton certificate; the tail restates that derivation (wrapper idea: proverF2c).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a303769.lean (author @Mapika)

/-!
# The equivalence of Karttunen’s greedy walks

A finite automaton describes the binary states in each ternary block. The product
and projection certificates below verify the greedy rules on every finite tape.
Arbitrarily long correct traces determine both of the registered walks.
-/

-- Automata
namespace Karttunen.Automata

structure Machine (α σ : Type) where
  start : σ
  next : σ → α → σ
  final : σ → Bool

def run (M : Machine α σ) (s : σ) : List α → σ
  | [] => s
  | a::w => run M (M.next s a) w

def accepts (M : Machine α σ) (w : List α) : Prop := M.final (run M M.start w) = true

theorem run_fold (M : Machine α σ) (s : σ) (w v : List α) :
    run M s (w++v) = run M (run M s w) v := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih => exact ih _

theorem sync (M : Machine α σ) (N : Machine β τ) (read : α → β)
    (link : σ → τ) (hs : link M.start = N.start)
    (he : ∀ s a, link (M.next s a) = N.next (link s) (read a)) (w : List α) :
    link (run M M.start w) = run N N.start (w.map read) := by
  have aux : ∀ s, link (run M s w) = run N (link s) (w.map read) := by
    induction w with
    | nil => intro s; rfl
    | cons a w ih => intro s; simpa [run, he] using ih (M.next s a)
  simpa [hs] using aux M.start

theorem combine {τ₁ τ₂ σ ρ α β γ : Type}
    (A : Machine β τ₁) (B : Machine γ τ₂) (C : Machine α σ) (R : Machine α ρ)
    (a : α → β) (b : α → γ) (f : Bool → Bool → Bool)
    (qa : ρ → τ₁) (qb : ρ → τ₂) (qc : ρ → σ)
    (h : qa R.start = A.start ∧ qb R.start = B.start ∧ qc R.start = C.start)
    (hs : ∀ q i, qa (R.next q i) = A.next (qa q) (a i) ∧
      qb (R.next q i) = B.next (qb q) (b i) ∧ qc (R.next q i) = C.next (qc q) i)
    (hf : ∀ q, C.final (qc q) = f (A.final (qa q)) (B.final (qb q)))
    (w : List α) : C.final (run C C.start w) =
      f (A.final (run A A.start (w.map a))) (B.final (run B B.start (w.map b))) := by
  have ea := sync R A a qa h.1 (fun q i => (hs q i).1) w
  have eb := sync R B b qb h.2.1 (fun q i => (hs q i).2.1) w
  have ec := sync R C id qc h.2.2 (fun q i => (hs q i).2.2) w
  simpa [ea, eb, ec] using hf (run R R.start w)

theorem project {α β σ τ ρ : Type}
    (A : Machine β τ) (C : Machine α σ) (R : Machine α ρ)
    (drop : β → α) (qc : ρ → σ) (mem : ρ → τ → Bool)
    (h : qc R.start = C.start ∧ ∀ t, mem R.start t = true ↔ t = A.start)
    (hc : ∀ q i, qc (R.next q i) = C.next (qc q) i)
    (hs : ∀ q i t, mem (R.next q i) t = true ↔
      ∃ s j, mem q s = true ∧ drop j = i ∧ A.next s j = t)
    (hf : ∀ q, C.final (qc q) = true ↔ ∃ t, mem q t = true ∧ A.final t = true)
    (w : List α) :
    accepts C w ↔ ∃ v : List β, v.map drop = w ∧ accepts A v := by
  have aux : ∀ q t, mem (run R q w) t = true ↔
      ∃ s v, mem q s = true ∧ v.map drop = w ∧ run A s v = t := by
    induction w with
    | nil =>
      intro q t
      simp [run]
    | cons i w ih =>
      intro q t
      rw [run, ih]
      constructor
      · rintro ⟨s,v,hs',hv,ht⟩
        obtain ⟨s₀,j,hm,hj,hstep⟩ := (hs q i s).1 hs'
        exact ⟨s₀,j::v,hm,by simp [hj,hv],by simpa [run,hstep] using ht⟩
      · rintro ⟨s,v,hm,hw,ht⟩
        cases v with
        | nil => simp at hw
        | cons j v =>
          obtain ⟨hj,hv⟩ := List.cons.inj hw
          exact ⟨A.next s j,v,(hs q i _).2 ⟨s,j,hm,hj,rfl⟩,hv,ht⟩
  have ec := sync R C id qc h.1 hc w
  simp at ec
  unfold accepts
  rw [← ec, hf]
  constructor
  · rintro ⟨t,ht,hf'⟩
    obtain ⟨s,v,hm,hw,he⟩ := (aux R.start t).1 ht
    subst t
    have := (h.2 s).1 hm
    subst s
    exact ⟨v,hw,hf'⟩
  · rintro ⟨v,hv,ha⟩
    exact ⟨_,(aux R.start _).2 ⟨_,v,(h.2 _).2 rfl,hv,rfl⟩,ha⟩

end Karttunen.Automata

-- Tapes
namespace Karttunen.Automata

abbrev Digit := Fin 4
abbrev Tape (l : ℕ) := Fin l → Digit
def word {l : ℕ} (f : Fin l → α) : List α := (List.finRange l).map f

theorem map_word {l : ℕ} (f : Fin l → α) (g : α → β) :
    (word f).map g = word (fun i => g (f i)) := by simp [word,List.map_map,Function.comp_def]

theorem project_tape {l : ℕ} {α β : Type} (drop : β → α) (put : α → Digit → β)
    (hd : ∀ x d, drop (put x d) = x) (hp : ∀ y, ∃ d, put (drop y) d = y)
    (f : Fin l → α) (P : List β → Prop) :
    (∃ v : List β, v.map drop = word f ∧ P v) ↔
      ∃ d : Tape l, P (word (fun i => put (f i) (d i))) := by
  constructor
  · rintro ⟨v,hv,hP⟩
    have n : v.length = l := by simpa [word] using congrArg List.length hv
    let g : Fin l → β := fun i => v[i.val]'(by omega)
    have hg : word g = v := by
      apply List.ext_getElem
      · simp [word,n]
      · intro i h₁ h₂
        simp [word,g]
    have hdg : ∀ i, drop (g i) = f i := by
      intro i
      have hv' := congrArg (fun xs : List α => xs[i.val]?) hv
      simpa [word, g, List.getElem?_eq_getElem, i.isLt,n] using hv'
    choose d hd' using fun i => hp (g i)
    refine ⟨d,?_⟩
    have eq : (fun i => put (f i) (d i)) = g := by
      funext i
      simpa only [hdg] using hd' i
    simpa only [eq,hg] using hP
  · rintro ⟨d,h⟩
    refine ⟨_,?_,h⟩
    simp only [map_word,hd]

theorem project_digit {α β σ τ ρ : Type}
    (A : Machine β τ) (C : Machine α σ) (R : Machine α ρ)
    (drop : β → α) (put : α → Digit → β) (hd : ∀ x d, drop (put x d) = x)
    (hp : ∀ y, ∃ d, put (drop y) d = y) (qc : ρ → σ) (mem : ρ → τ → Bool)
    (h : qc R.start = C.start ∧ ∀ t, mem R.start t = true ↔ t = A.start)
    (hc : ∀ q i, qc (R.next q i) = C.next (qc q) i)
    (hs : ∀ q i t, mem (R.next q i) t = true ↔
      ∃ s, mem q s = true ∧ ∃ d, A.next s (put i d) = t)
    (hf : ∀ q, C.final (qc q) = true ↔ ∃ t, mem q t = true ∧ A.final t = true)
    {l : ℕ} (f : Fin l → α) : accepts C (word f) ↔
      ∃ d : Tape l, accepts A (word (fun i => put (f i) (d i))) := by
  rw [project A C R drop qc mem h hc _ hf, project_tape drop put hd hp]
  intro q i t
  rw [hs]
  constructor
  · rintro ⟨s,hm,d,he⟩
    exact ⟨s,_,hm,hd i d,he⟩
  · rintro ⟨s,j,hm,rfl,he⟩
    obtain ⟨d,hd'⟩ := hp j
    exact ⟨s,hm,d,by rw [hd']; exact he⟩

def packed (row : Nat) (b i : Nat) : Nat := (row >>> (b*i)) % (2^b)

end Karttunen.Automata

-- PackedProject
namespace Karttunen.Automata

def maskUnion {n : ℕ} (active : ℕ) (target : Fin n → ℕ) : ℕ :=
  (List.finRange n).foldr (fun s acc => if active.testBit s.val then target s ||| acc else acc) 0

theorem maskUnion_test {n : ℕ} (active : ℕ) (target : Fin n → ℕ) (t : ℕ) :
    (maskUnion active target).testBit t = true ↔
      ∃ s, active.testBit s.val = true ∧ (target s).testBit t = true := by
  have aux (w : List (Fin n)) :
      (w.foldr (fun s acc => if active.testBit s.val then target s ||| acc else acc) 0).testBit t = true ↔
        ∃ s∈w, active.testBit s.val = true ∧ (target s).testBit t = true := by
    induction w with
    | nil => simp
    | cons a w ih =>
      cases h : active.testBit a.val <;>
        simp only [List.foldr_cons,h,Bool.false_eq_true,if_false,if_true,Nat.testBit_or,
          Bool.or_eq_true,ih,List.mem_cons]
      · constructor
        · rintro ⟨s,hs,p⟩; exact ⟨s,Or.inr hs,p⟩
        · rintro ⟨s,rfl|hs,p⟩
          · simp [h] at p
          · exact ⟨s,hs,p⟩
      · constructor
        · rintro (hp|⟨s,hs,p⟩)
          · exact ⟨a,Or.inl rfl,h,hp⟩
          · exact ⟨s,Or.inr hs,p⟩
        · rintro ⟨s,rfl|hs,p⟩
          · exact Or.inl p.2
          · exact Or.inr ⟨s,hs,p⟩
  simpa [maskUnion] using aux (List.finRange n)

def fourBits {n : ℕ} (f : Digit → Fin n) : ℕ :=
  2^(f 0).val ||| 2^(f 1).val ||| 2^(f 2).val ||| 2^(f 3).val

def fourBits_test {n : ℕ} (f : Digit → Fin n) (t : Fin n) :
    (fourBits f).testBit t.val = true ↔ ∃ d, f d=t := by
  simp only [fourBits,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,
    Fin.val_inj]
  constructor
  · rintro (((h|h)|h)|h)
    · exact ⟨0,by simpa [eq_comm] using h⟩
    · exact ⟨1,by simpa [eq_comm] using h⟩
    · exact ⟨2,by simpa [eq_comm] using h⟩
    · exact ⟨3,by simpa [eq_comm] using h⟩
  · rintro ⟨d,h⟩
    fin_cases d <;> first | exact Or.inl (Or.inl (Or.inl h.symm)) | exact Or.inl (Or.inl (Or.inr h.symm)) | exact Or.inl (Or.inr h.symm) | exact Or.inr h.symm | exact Or.inl (Or.inl (Or.inl h)) | exact Or.inl (Or.inl (Or.inr h)) | exact Or.inl (Or.inr h) | exact Or.inr h

theorem projected_mask {n : ℕ} {α β σ ρ : Type}
    (A : Machine β (Fin n)) (C : Machine α σ) (R : Machine α ρ)
    (drop : β → α) (put : α → Digit → β) (hd : ∀ x d, drop (put x d) = x)
    (hp : ∀ y, ∃ d, put (drop y) d = y) (qc : ρ → σ) (members : ρ → ℕ)
    (targets : Fin n → α → ℕ)
    (htg : ∀ s i, targets s i = fourBits (fun d => A.next s (put i d)))
    (h : qc R.start = C.start ∧ ∀ t, (members R.start).testBit t.val = true ↔ t = A.start)
    (hc : ∀ q i, qc (R.next q i) = C.next (qc q) i)
    (hs : ∀ q i, members (R.next q i) = maskUnion (members q) (fun s => targets s i))
    (hf : ∀ q, C.final (qc q) = true ↔ ∃ t, (members q).testBit t.val = true ∧ A.final t = true)
    {l : ℕ} (f : Fin l → α) : accepts C (word f) ↔
      ∃ d : Tape l, accepts A (word (fun i => put (f i) (d i))) := by
  apply project_digit A C R drop put hd hp qc (fun q t => (members q).testBit t.val) h hc _ hf
  intro q i t
  rw [hs,maskUnion_test]; simp only [htg,fourBits_test]

end Karttunen.Automata

-- BitsBase
namespace Karttunen.Cert
open Karttunen.Automata
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def boolImp (a b : Bool) : (!a || b) = true ↔ (a = true → b = true) := by cases a <;> cases b <;> decide +kernel
def M_inc : Machine (Fin 16) (Fin 3) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x55595645,0x55555555,0x55655956] : Array Nat).getD (q).val 0) 2 a.val)
  final q := (4 : Nat).testBit q.val

def inc {l : ℕ} (k j : Tape l) : Prop := accepts M_inc (word (fun pos => (Fin.ofNat 16 (1 * (k pos).val + 4 * (j pos).val))))

def M_up : Machine (Fin 16) (Fin 5) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x3092c9251248,0x249249249249,0x24928925124a,0x2492c924924a,0x249309251249] : Array Nat).getD (q).val 0) 3 a.val)
  final q := (13 : Nat).testBit q.val

def up {l : ℕ} (k u : Tape l) : Prop := accepts M_up (word (fun pos => (Fin.ofNat 16 (1 * (k pos).val + 4 * (u pos).val))))

def M_lt : Machine (Fin 16) (Fin 2) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[29456,63281] : Array Nat).getD (q).val 0) 1 a.val)
  final q := (2 : Nat).testBit q.val

def lt {l : ℕ} (x y : Tape l) : Prop := accepts M_lt (word (fun pos => (Fin.ofNat 16 (1 * (x pos).val + 4 * (y pos).val))))

def M_ge : Machine (Fin 16) (Fin 2) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[29456,63281] : Array Nat).getD (q).val 0) 1 a.val)
  final q := (1 : Nat).testBit q.val

def ge {l : ℕ} (x y : Tape l) : Prop := accepts M_ge (word (fun pos => (Fin.ofNat 16 (1 * (x pos).val + 4 * (y pos).val))))

def M_zero : Machine (Fin 16) (Fin 2) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[65534,65535] : Array Nat).getD (q).val 0) 1 a.val)
  final q := (1 : Nat).testBit q.val

def zero {l : ℕ} (k p : Tape l) : Prop := accepts M_zero (word (fun pos => (Fin.ofNat 16 (1 * (k pos).val + 4 * (p pos).val))))

def M_sub : Machine (Fin 16) (Fin 2) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[2766,65535] : Array Nat).getD (q).val 0) 1 a.val)
  final q := (1 : Nat).testBit q.val

def sub {l : ℕ} (x y : Tape l) : Prop := accepts M_sub (word (fun pos => (Fin.ofNat 16 (1 * (x pos).val + 4 * (y pos).val))))

def M_mix : Machine (Fin 64) (Fin 3) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x99a595550055a55555005955555500,0x55555555555555555555555555555555,0xaa99a5955566556555555a5955555556] : Array Nat).getD (q).val 0) 2 a.val)
  final q := (5 : Nat).testBit q.val

def mix {l : ℕ} (p v x : Tape l) : Prop := accepts M_mix (word (fun pos => (Fin.ofNat 64 (1 * (p pos).val + 4 * (v pos).val + 16 * (x pos).val))))

def M_rem : Machine (Fin 64) (Fin 3) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x555555555555a5655599559900445054,0x55555555555555555555555555555555,0x555555555555555555555555aaaaaaaa] : Array Nat).getD (q).val 0) 2 a.val)
  final q := (4 : Nat).testBit q.val

def rem {l : ℕ} (x v i : Tape l) : Prop := accepts M_rem (word (fun pos => (Fin.ofNat 64 (1 * (x pos).val + 4 * (v pos).val + 16 * (i pos).val))))

def M_addbit : Machine (Fin 64) (Fin 3) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x55555555595a55556555665515051100,0x55555555555555555555555555555555,0x55555555555555555555555595a599aa] : Array Nat).getD (q).val 0) 2 a.val)
  final q := (4 : Nat).testBit q.val

def addbit {l : ℕ} (u v i : Tape l) : Prop := accepts M_addbit (word (fun pos => (Fin.ofNat 64 (1 * (u pos).val + 4 * (v pos).val + 16 * (i pos).val))))

def M_one : Machine (Fin 4) (Fin 3) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[148,169,170] : Array Nat).getD (q).val 0) 2 a.val)
  final q := (2 : Nat).testBit q.val

def one {l : ℕ} (i : Tape l) : Prop := accepts M_one (word (fun pos => (Fin.ofNat 4 (1 * (i pos).val))))

def M_low : Machine (Fin 16) (Fin 4) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0xaaffff94,0xaabbffa9,0xaaaaaaaa,0xaaaaaaff] : Array Nat).getD (q).val 0) 2 a.val)
  final q := (8 : Nat).testBit q.val

def low {l : ℕ} (x i : Tape l) : Prop := accepts M_low (word (fun pos => (Fin.ofNat 16 (1 * (x pos).val + 4 * (i pos).val))))

def M_disjoint : Machine (Fin 16) (Fin 2) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[60576,65535] : Array Nat).getD (q).val 0) 1 a.val)
  final q := (1 : Nat).testBit q.val

def disjoint {l : ℕ} (x y : Tape l) : Prop := accepts M_disjoint (word (fun pos => (Fin.ofNat 16 (1 * (x pos).val + 4 * (y pos).val))))

end Karttunen.Cert

-- Bits1
namespace Karttunen.Cert
open Karttunen.Automata
def M_prevPair : Machine (Fin 64) (Fin 8) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x24924924934924924924930924925924924924924924a249,0x249249249249249249249249249249249249249249249249,0x2493c924924924938924924924924925924924924924924a,0x2492492492492492c924924924924925924924924924924b,0x24924924924924924924930924924924924924924924b249,0x249249249249249249249349249259249249249249249249,0x24924924924924938924924924924924924924924924924b,0x2492492492492493c9249249249249259249249249249249] : Array Nat).getD (q).val 0) 3 a.val)
  final q := (76 : Nat).testBit q.val

private def R_prevPair : Machine (Fin 64) (Fin 14) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x2b222b522b252a22292229522925282222622272226523622221225122242321,0x2b222b222b222b22292229222922292222622262226222622221222122212221,0x2222222222222222222222222222222222222222222222222222222222222222,0x2222225222252322222222522225232222222252222523222222225222252322,0x2b222d222b522b2529222c222952292522622562227222652221252122512224,0x2222252222522225222225222252222522222522225222252222252222522225,0x2222222222222222262226222622262222622262226222622226222622262226,0x2222252222522225262227222652262522622562227222652226252622562227,0x2222225222252322292229522925282222222252222523222226225622272326,0x2222222222222222292229222922292222222222222222222226222622262226,0x22222252222523222b222b522b252a2222622272226523622222225222252322,0x22222222222222222b222b222b222b2222622262226222622222222222222222,0x222225222252222529222c222952292522222522225222252226252622562227,0x22222522225222252b222d222b522b2522622562227222652222252222522225] : Array Nat).getD (q).val 0) 4 a.val)
  final q := (0 : Nat).testBit q.val

private def qc_prevPair (q : Fin 14) : Fin 8 := Fin.ofNat _ ((#[0,1,1,1,2,1,1,3,4,1,5,1,6,7] : Array Nat).getD (q).val 0)

private def qa_prevPair (q : Fin 14) : Fin 3 := Fin.ofNat _ ((#[0,1,1,0,2,2,1,2,0,1,0,1,2,2] : Array Nat).getD (q).val 0)

private def qb_prevPair (q : Fin 14) : Fin 5 := Fin.ofNat _ ((#[0,0,1,1,0,1,2,2,3,3,4,4,3,4] : Array Nat).getD (q).val 0)

private def ra_prevPair : Fin 64 → Fin 16 := fun x => Fin.ofNat _ (packed 0xfedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210 4 x.val)

private def rb_prevPair : Fin 64 → Fin 16 := fun x => Fin.ofNat _ (packed 0xfedcfedcfedcfedcba98ba98ba98ba9876547654765476543210321032103210 4 x.val)

def prevPair {l : ℕ} (j k p : Tape l) : Prop := inc j k ∧ up j p

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def step_prevPair (w : List (Fin 64)) : M_prevPair.final (run M_prevPair M_prevPair.start w) = (fun x y => x && y) (M_inc.final (run M_inc M_inc.start (w.map ra_prevPair))) (M_up.final (run M_up M_up.start (w.map rb_prevPair))) := combine M_inc M_up M_prevPair R_prevPair ra_prevPair rb_prevPair (fun x y => x && y) qa_prevPair qb_prevPair qc_prevPair (by decide +kernel) (by intro q; fin_cases q <;> decide +kernel) (by intro q; fin_cases q <;> decide +kernel) w

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def prevPair_spec {l : ℕ} (j k p : Tape l) : accepts M_prevPair (word (fun pos => (Fin.ofNat 64 (1 * (j pos).val + 4 * (k pos).val + 16 * (p pos).val)))) ↔ prevPair j k p := by
  have hr0 : ∀ (j : Digit) (k : Digit) (p : Digit), ra_prevPair ((Fin.ofNat 64 (1 * (j).val + 4 * (k).val + 16 * (p).val))) = (Fin.ofNat 16 (1 * (j).val + 4 * (k).val)) := by decide +kernel
  have hr1 : ∀ (j : Digit) (k : Digit) (p : Digit), rb_prevPair ((Fin.ofNat 64 (1 * (j).val + 4 * (k).val + 16 * (p).val))) = (Fin.ofNat 16 (1 * (j).val + 4 * (p).val)) := by decide +kernel
  unfold accepts
  rw [step_prevPair]
  simp only [map_word,hr0,hr1]
  change _ ↔ _
  simp only [prevPair, Bool.and_eq_true]
  exact and_congr Iff.rfl Iff.rfl

def M_prevFinite : Machine (Fin 16) (Fin 8) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x24d24c2c9251,0x249249249249,0x3c938925924a,0x2492c925924b,0x24924c249259,0x24924d2c9249,0x24938924924b,0x2493c9259249] : Array Nat).getD (q).val 0) 3 a.val)
  final q := (76 : Nat).testBit q.val

private def R_prevFinite : Machine (Fin 16) (Fin 8) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x24d24c2c9251,0x249249249249,0x3c938925924a,0x2492c925924b,0x24924c249259,0x24924d2c9249,0x24938924924b,0x2493c9259249] : Array Nat).getD (q).val 0) 3 a.val)
  final q := (0 : Nat).testBit q.val

private def qc_prevFinite (q : Fin 8) : Fin 8 := Fin.ofNat _ ((#[0,1,2,3,4,5,6,7] : Array Nat).getD (q).val 0)

private def dr_prevFinite : Fin 64 → Fin 16 := fun x => Fin.ofNat _ (packed 0xffffeeeeddddccccbbbbaaaa9999888877776666555544443333222211110000 4 x.val)
private def pu_prevFinite (x : Fin 16) (d : Digit) : Fin 64 := Fin.ofNat _ (packed 0xffbdf3beb9e37db5d33cb1c3fbadb2baa9a279a59238a182f79d71b69961759551349141f38d30b28920718510308100 6 (x.val+16*d.val))
private def members_prevFinite (q : Fin 8) : Nat := (#[1,2,6,10,18,34,66,130] : Array Nat).getD (q).val 0
private def tg_prevFinite (s : Fin 8) (i : Fin 16) : Nat := packed ((#[0x202022202020212020a020202020602,0x2020202020202020202020202020202,0x28202020242020202020a0202020206,0x2020202020a020202020a020202020a,0x2020202020202120202020202020a02,0x202020202020222020a020202020202,0x202020202420202020202020202020a,0x20202020282020202020a0202020202] : Array Nat).getD (s).val 0) 8 i.val
def prevFinite {l : ℕ} (k p : Tape l) : Prop := ∃ j : Tape l, prevPair j k p

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def step_prevFinite {l : ℕ} (f : Fin l → Fin 16) : accepts M_prevFinite (word f) ↔ ∃ d : Tape l, accepts M_prevPair (word (fun i => pu_prevFinite (f i) (d i))) := projected_mask M_prevPair M_prevFinite R_prevFinite dr_prevFinite pu_prevFinite (by decide +kernel) (by decide +kernel) qc_prevFinite members_prevFinite tg_prevFinite (by intro q; fin_cases q <;> decide +kernel) (by decide +kernel) (by intro q; fin_cases q <;> decide +kernel) (by intro q; fin_cases q <;> decide +kernel) (by intro q; fin_cases q <;> decide +kernel) f

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def prevFinite_spec {l : ℕ} (k p : Tape l) : accepts M_prevFinite (word (fun pos => (Fin.ofNat 16 (1 * (k pos).val + 4 * (p pos).val)))) ↔ prevFinite k p := by
  have hr : ∀ (j : Digit) (k : Digit) (p : Digit), pu_prevFinite (Fin.ofNat 16 (1 * (k).val + 4 * (p).val)) j = (Fin.ofNat 64 (1 * (j).val + 4 * (k).val + 16 * (p).val)) := by decide +kernel
  rw [step_prevFinite]
  unfold prevFinite
  apply exists_congr
  intro j
  simp only [hr]
  exact prevPair_spec j k p

def M_prev : Machine (Fin 16) (Fin 9) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x3336333534333321,0x3333333333333331,0x3833373333433332,0x3333333333333333,0x3333343333433334,0x3333333533333343,0x3333333634333333,0x3333373333333334,0x3333383333433333] : Array Nat).getD (q).val 0) 4 a.val)
  final q := (151 : Nat).testBit q.val

private def R_prev : Machine (Fin 16) (Fin 9) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x3336333534333321,0x3333333333333331,0x3833373333433332,0x3333333333333333,0x3333343333433334,0x3333333533333343,0x3333333634333333,0x3333373333333334,0x3333383333433333] : Array Nat).getD (q).val 0) 4 a.val)
  final q := (0 : Nat).testBit q.val

private def qc_prev (q : Fin 9) : Fin 9 := Fin.ofNat _ ((#[0,1,2,3,4,5,6,7,8] : Array Nat).getD (q).val 0)

private def qa_prev (q : Fin 9) : Fin 8 := Fin.ofNat _ ((#[0,1,2,1,3,4,5,6,7] : Array Nat).getD (q).val 0)

private def qb_prev (q : Fin 9) : Fin 2 := Fin.ofNat _ ((#[0,0,1,1,1,1,1,1,1] : Array Nat).getD (q).val 0)

private def ra_prev : Fin 16 → Fin 16 := fun x => Fin.ofNat _ (packed 0xfedcba9876543210 4 x.val)

private def rb_prev : Fin 16 → Fin 16 := fun x => Fin.ofNat _ (packed 0xfedcba9876543210 4 x.val)

def prev {l : ℕ} (k p : Tape l) : Prop := prevFinite k p ∨ zero k p

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def step_prev (w : List (Fin 16)) : M_prev.final (run M_prev M_prev.start w) = (fun x y => x || y) (M_prevFinite.final (run M_prevFinite M_prevFinite.start (w.map ra_prev))) (M_zero.final (run M_zero M_zero.start (w.map rb_prev))) := combine M_prevFinite M_zero M_prev R_prev ra_prev rb_prev (fun x y => x || y) qa_prev qb_prev qc_prev (by decide +kernel) (by intro q; fin_cases q <;> decide +kernel) (by intro q; fin_cases q <;> decide +kernel) w

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def prev_spec {l : ℕ} (k p : Tape l) : accepts M_prev (word (fun pos => (Fin.ofNat 16 (1 * (k pos).val + 4 * (p pos).val)))) ↔ prev k p := by
  have hr0 : ∀ (k : Digit) (p : Digit), ra_prev ((Fin.ofNat 16 (1 * (k).val + 4 * (p).val))) = (Fin.ofNat 16 (1 * (k).val + 4 * (p).val)) := by decide +kernel
  have hr1 : ∀ (k : Digit) (p : Digit), rb_prev ((Fin.ofNat 16 (1 * (k).val + 4 * (p).val))) = (Fin.ofNat 16 (1 * (k).val + 4 * (p).val)) := by decide +kernel
  unfold accepts
  rw [step_prev]
  simp only [map_word,hr0,hr1]
  change _ ↔ _
  simp only [prev, Bool.or_eq_true]
  exact or_congr (prevFinite_spec k p) Iff.rfl

def M_mixPair : Machine (Fin 256) (Fin 14) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x3336333534333321333933333733333333393338333333333339333333333333333333333333333333363335343333213333333333333333333933383333333333333333333333333333333333333333333633353433332133333333373333333333333333333333333333333333333333333333333333333336333534333321,0x3333333333333331333333333333333333333333333333333333333333333333333333333333333333333333333333313333333333333333333333333333333333333333333333333333333333333333333333333333333133333333333333333333333333333333333333333333333333333333333333333333333333333331,0x3b333a33334333323d333333337333333d333c33333333333d3333333333333333333333333333333b333a333343333233333333333333333d333c3333333333333333333333333333333333333333333b333a333343333233333333337333333333333333333333333333333333333333333333333333333b333a3333433332,0x3333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333,0x3333343333433334333333333373333333333733333333333333333333333333333333333333333333333433334333343333333333333333333337333333333333333333333333333333333333333333333334333343333433333333337333333333333333333333333333333333333333333333333333333333343333433334,0x3333333533333343333333333333333333333338333333333333333333333333333333333333333333333335333333433333333333333333333333383333333333333333333333333333333333333333333333353333334333333333333333333333333333333333333333333333333333333333333333333333333533333343,0x3333333634333333333333333733333333333339333333333333333333333333333333333333333333333336343333333333333333333333333333393333333333333333333333333333333333333333333333363433333333333333373333333333333333333333333333333333333333333333333333333333333634333333,0x3333373333733337333333333373333333333733333333333333333333333333333333333333333333333733333333373333333333333333333337333333333333333333333333333333333333333333333333333373333733333333337333333333333333333333333333333333333333333333333333333333333333333337,0x3333333833333373333333333333333333333338333333333333333333333333333333333333333333333338333333733333333333333333333333383333333333333333333333333333333333333333333333333333337333333333333333333333333333333333333333333333333333333333333333333333333333333373,0x3333333937333333333333333733333333333339333333333333333333333333333333333333333333333339333333333333333333333333333333393333333333333333333333333333333333333333333333333733333333333333373333333333333333333333333333333333333333333333333333333333333333333333,0x33333a3333333334333333333333333333333c33333333333333333333333333333333333333333333333a3333333334333333333333333333333c33333333333333333333333333333333333333333333333a3333333334333333333333333333333333333333333333333333333333333333333333333333333a3333333334,0x33333b3333433333333333333373333333333d33333333333333333333333333333333333333333333333b3333433333333333333333333333333d33333333333333333333333333333333333333333333333b3333433333333333333373333333333333333333333333333333333333333333333333333333333b3333433333,0x33333c3333333337333333333333333333333c33333333333333333333333333333333333333333333333c3333333337333333333333333333333c333333333333333333333333333333333333333333333333333333333733333333333333333333333333333333333333333333333333333333333333333333333333333337,0x33333d3333733333333333333373333333333d33333333333333333333333333333333333333333333333d3333333333333333333333333333333d333333333333333333333333333333333333333333333333333373333333333333337333333333333333333333333333333333333333333333333333333333333333333333] : Array Nat).getD (q).val 0) 4 a.val)
  final q := (5271 : Nat).testBit q.val

private def R_mixPair : Machine (Fin 256) (Fin 23) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x18c6618c651906318c416b5b04a52b6b9ad4a5076b5b06b5af4a9294a5076b5b04a52b4a9294a5074a52c4a52b4a9294a50718c6618c651906318c414a52c4a52b4a9294a5076b5b06b5af4a9294a5074a52c4a52b4a9294a5074a52c4a52b4a9294a50718c6618c651906318c414a52c4a52b6b9ad4a5074a52c4a52b4a9294a5074a52c4a52b4a9294a5074a52c4a52b4a9294a50718c6618c651906318c41,0x18c6318c6318c6318c616b5ad4a5296b5ad4a5276b5ad6b5ad4a5294a5276b5ad4a5294a5294a5274a5294a5294a5294a52718c6318c6318c6318c614a5294a5294a5294a5276b5ad6b5ad4a5294a5274a5294a5294a5294a5274a5294a5294a5294a52718c6318c6318c6318c614a5294a5296b5ad4a5274a5294a5294a5294a5274a5294a5294a5294a5274a5294a5294a5294a52718c6318c6318c6318c61,0x1c8631c46318c8318c626d9ad4cd296b5cd4a5286d9ad6d5ad4a5494a5286d9ad4cd294a5494a5284d1294cd294a5494a5281c8631c46318c8318c624d1294cd294a5494a5286d9ad6d5ad4a5494a5284d1294cd294a5494a5284d1294cd294a5494a5281c8631c46318c8318c624d1294cd296b5cd4a5284d1294cd294a5494a5284d1294cd294a5494a5284d1294cd294a5494a5281c8631c46318c8318c62,0x18c6318c6318c6318c636b5ad4a5296b5ad4a5296b5ad6b5ad4a5294a5296b5ad4a5294a5294a5294a5294a5294a5294a52918c6318c6318c6318c634a5294a5294a5294a5296b5ad6b5ad4a5294a5294a5294a5294a5294a5294a5294a5294a5294a52918c6318c6318c6318c634a5294a5296b5ad4a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a52918c6318c6318c6318c63,0x18c631906318c8318c646b5ad4a9296b5cd4a52a6b5ad6b9ad4a5494a52a6b5ad4a9294a5494a52a4a5294a9294a5494a52a18c631906318c8318c644a5294a9294a5494a52a6b5ad6b9ad4a5494a52a4a5294a9294a5494a52a4a5294a9294a5494a52a18c631906318c8318c644a5294a9296b5cd4a52a4a5294a9294a5494a52a4a5294a9294a5494a52a4a5294a9294a5494a52a18c631906318c8318c64,0x18c6318c6518c6318c836b5ad4a52b6b5ad4a5496b5ad6b5af4a5294a5496b5ad4a52b4a5294a5494a5294a52b4a5294a54918c6318c6518c6318c834a5294a52b4a5294a5496b5ad6b5af4a5294a5494a5294a52b4a5294a5494a5294a52b4a5294a54918c6318c6518c6318c834a5294a52b6b5ad4a5494a5294a52b4a5294a5494a5294a52b4a5294a5494a5294a52b4a5294a54918c6318c6518c6318c83,0x18c6318c661906318c636b5ad4a52c6b9ad4a5296b5ad6b5b04a9294a5296b5ad4a52c4a9294a5294a5294a52c4a9294a52918c6318c661906318c634a5294a52c4a9294a5296b5ad6b5b04a9294a5294a5294a52c4a9294a5294a5294a52c4a9294a52918c6318c661906318c634a5294a52c6b9ad4a5294a5294a52c4a9294a5294a5294a52c4a9294a5294a5294a52c4a9294a52918c6318c661906318c63,0x4a5294a5294a5294a5274a5294a5294a5294a5274a5294a5294a5294a5274a5294a5294a5294a5274a5294a5294a5294a5274a5294a5294a5294a5274a5294a5294a5294a5274a5294a5294a5294a5274a5294a5294a5294a5274a5294a5294a5294a5274a5294a5294a5294a5274a5294a5294a5294a5274a5294a5294a5294a5274a5294a5294a5294a5274a5294a5294a5294a5274a5294a5294a5294a527,0x4d1294cd294a5494a5284d1294cd294a5494a5284d1294cd294a5494a5284d1294cd294a5494a5284d1294cd294a5494a5284d1294cd294a5494a5284d1294cd294a5494a5284d1294cd294a5494a5284d1294cd294a5494a5284d1294cd294a5494a5284d1294cd294a5494a5284d1294cd294a5494a5284d1294cd294a5494a5284d1294cd294a5494a5284d1294cd294a5494a5284d1294cd294a5494a528,0x4a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a529,0x4a5294a9294a5494a52a4a5294a9294a5494a52a4a5294a9294a5494a52a4a5294a9294a5494a52a4a5294a9294a5494a52a4a5294a9294a5494a52a4a5294a9294a5494a52a4a5294a9294a5494a52a4a5294a9294a5494a52a4a5294a9294a5494a52a4a5294a9294a5494a52a4a5294a9294a5494a52a4a5294a9294a5494a52a4a5294a9294a5494a52a4a5294a9294a5494a52a4a5294a9294a5494a52a,0x4a5294a52b4a5294a5494a5294a52b4a5294a5494a5294a52b4a5294a5494a5294a52b4a5294a5494a5294a52b4a5294a5494a5294a52b4a5294a5494a5294a52b4a5294a5494a5294a52b4a5294a5494a5294a52b4a5294a5494a5294a52b4a5294a5494a5294a52b4a5294a5494a5294a52b4a5294a5494a5294a52b4a5294a5494a5294a52b4a5294a5494a5294a52b4a5294a5494a5294a52b4a5294a549,0x4a5294a52c4a9294a5294a5294a52c4a9294a5294a5294a52c4a9294a5294a5294a52c4a9294a5294a5294a52c4a9294a5294a5294a52c4a9294a5294a5294a52c4a9294a5294a5294a52c4a9294a5294a5294a52c4a9294a5294a5294a52c4a9294a5294a5294a52c4a9294a5294a5294a52c4a9294a5294a5294a52c4a9294a5294a5294a52c4a9294a5294a5294a52c4a9294a5294a5294a52c4a9294a529,0x6b5ad6b5ad6b5ad6b5ad6b5ad4a5296b5ad4a5296b5ad6b5ad4a5294a5296b5ad4a5294a5294a5294a5294a5294a5294a5294a5296b5ad4a5296b5ad4a5294a5294a5294a5294a5296b5ad4a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5296b5ad6b5ad4a5294a5296b5ad4a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5296b5ad,0x6b5ad6b9ad6b5cd6b5ae6b5ad4a9296b5cd4a52a6b5ad6b9ad4a5494a52a6b5ad4a9294a5494a52a4a5294a9294a5494a52a4a5296b9ad4a5496b5ae4a5294a9294a5494a52a4a5296b9ad4a5494a52a4a5294a9294a5494a52a4a5294a9294a5494a52a4a5294a9296b5cd6b5ae4a5294a9296b5cd4a52a4a5294a9294a5494a52a4a5294a9294a5494a52a4a5294a9294a5494a52a4a5294a9294a5496b5ae,0x6b5ad6b5af6b5ad6b5cd6b5ad4a52b6b5ad4a5496b5ad6b5af4a5294a5496b5ad4a52b4a5294a5494a5294a52b4a5294a5494a5296b5af4a5296b5cd4a5294a52b4a5294a5494a5296b5af4a5294a5494a5294a52b4a5294a5494a5294a52b4a5294a5494a5294a52b6b5ad6b5cd4a5294a52b6b5ad4a5494a5294a52b4a5294a5494a5294a52b4a5294a5494a5294a52b4a5294a5494a5294a52b4a5296b5cd,0x6b5ad6b5b06b9ad6b5ad6b5ad4a52c6b9ad4a5296b5ad6b5b04a9294a5296b5ad4a52c4a9294a5294a5294a52c4a9294a5294a5296b5b04a9296b5ad4a5294a52c4a9294a5294a5296b5b04a9294a5294a5294a52c4a9294a5294a5294a52c4a9294a5294a5294a52c6b9ad6b5ad4a5294a52c6b9ad4a5294a5294a52c4a9294a5294a5294a52c4a9294a5294a5294a52c4a9294a5294a5294a52c4a9296b5ad,0x18c631c46318c6318c646b5ad4cd296b5ad4a52a6b5ad6d5ad4a5294a52a6b5ad4cd294a5294a52a4a5294cd294a5294a52a18c631c46318c6318c644a5294cd294a5294a52a6b5ad6d5ad4a5294a52a4a5294cd294a5294a52a4a5294cd294a5294a52a18c631c46318c6318c644a5294cd296b5ad4a52a4a5294cd294a5294a52a4a5294cd294a5294a52a4a5294cd294a5294a52a18c631c46318c6318c64,0x18c631c86318c8318c636b5ad4d1296b5cd4a5296b5ad6d9ad4a5494a5296b5ad4d1294a5494a5294a5294d1294a5494a52918c631c86318c8318c634a5294d1294a5494a5296b5ad6d9ad4a5494a5294a5294d1294a5494a5294a5294d1294a5494a52918c631c86318c8318c634a5294d1296b5cd4a5294a5294d1294a5494a5294a5294d1294a5494a5294a5294d1294a5494a52918c631c86318c8318c63,0x4a5294cd294a5294a52a4a5294cd294a5294a52a4a5294cd294a5294a52a4a5294cd294a5294a52a4a5294cd294a5294a52a4a5294cd294a5294a52a4a5294cd294a5294a52a4a5294cd294a5294a52a4a5294cd294a5294a52a4a5294cd294a5294a52a4a5294cd294a5294a52a4a5294cd294a5294a52a4a5294cd294a5294a52a4a5294cd294a5294a52a4a5294cd294a5294a52a4a5294cd294a5294a52a,0x4a5294d1294a5494a5294a5294d1294a5494a5294a5294d1294a5494a5294a5294d1294a5494a5294a5294d1294a5494a5294a5294d1294a5494a5294a5294d1294a5494a5294a5294d1294a5494a5294a5294d1294a5494a5294a5294d1294a5494a5294a5294d1294a5494a5294a5294d1294a5494a5294a5294d1294a5494a5294a5294d1294a5494a5294a5294d1294a5494a5294a5294d1294a5494a529,0x6b5ad6d5ad6b5ad6b5ae6b5ad4cd296b5ad4a52a6b5ad6d5ad4a5294a52a6b5ad4cd294a5294a52a4a5294cd294a5294a52a4a5296d5ad4a5296b5ae4a5294cd294a5294a52a4a5296d5ad4a5294a52a4a5294cd294a5294a52a4a5294cd294a5294a52a4a5294cd296b5ad6b5ae4a5294cd296b5ad4a52a4a5294cd294a5294a52a4a5294cd294a5294a52a4a5294cd294a5294a52a4a5294cd294a5296b5ae,0x6b5ad6d9ad6b5cd6b5ad6b5ad4d1296b5cd4a5296b5ad6d9ad4a5494a5296b5ad4d1294a5494a5294a5294d1294a5494a5294a5296d9ad4a5496b5ad4a5294d1294a5494a5294a5296d9ad4a5494a5294a5294d1294a5494a5294a5294d1294a5494a5294a5294d1296b5cd6b5ad4a5294d1296b5cd4a5294a5294d1294a5494a5294a5294d1294a5494a5294a5294d1294a5494a5294a5294d1294a5496b5ad] : Array Nat).getD (q).val 0) 5 a.val)
  final q := (0 : Nat).testBit q.val

private def qc_mixPair (q : Fin 23) : Fin 14 := Fin.ofNat _ ((#[0,1,2,3,4,5,6,3,3,3,3,3,3,3,7,8,9,10,11,3,3,12,13] : Array Nat).getD (q).val 0)

private def qa_mixPair (q : Fin 23) : Fin 9 := Fin.ofNat _ ((#[0,1,2,3,4,5,6,1,2,3,4,5,6,3,4,5,6,7,8,7,8,7,8] : Array Nat).getD (q).val 0)

private def qb_mixPair (q : Fin 23) : Fin 3 := Fin.ofNat _ ((#[0,0,0,0,0,0,0,1,1,1,1,1,1,2,2,2,2,0,0,1,1,2,2] : Array Nat).getD (q).val 0)

private def ra_mixPair : Fin 256 → Fin 16 := fun x => Fin.ofNat _ (packed 0xfedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210 4 x.val)

private def rb_mixPair : Fin 256 → Fin 64 := fun x => Fin.ofNat _ (packed 0xfffffffbefbef7df7df3cf3cefbefbebaebae79e79e38e38df7df7db6db6d75d75d34d34cf3cf3cb2cb2c71c71c30c30befbefbaebaeb6db6db2cb2caebaebaaaaaaa69a69a28a289e79e79a69a69659659249248e38e38a28a28618618208207df7df79e79e75d75d71c71c6db6db69a69a6596596186185d75d75965965555555145144d34d34924924514514104103cf3cf38e38e34d34d30c30c2cb2cb28a28a2492492082081c71c71861861451451041040c30c3082082041041000000 6 x.val)

def mixPair {l : ℕ} (k p v x : Tape l) : Prop := prev k p ∧ mix p v x

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def step_mixPair (w : List (Fin 256)) : M_mixPair.final (run M_mixPair M_mixPair.start w) = (fun x y => x && y) (M_prev.final (run M_prev M_prev.start (w.map ra_mixPair))) (M_mix.final (run M_mix M_mix.start (w.map rb_mixPair))) := combine M_prev M_mix M_mixPair R_mixPair ra_mixPair rb_mixPair (fun x y => x && y) qa_mixPair qb_mixPair qc_mixPair (by decide +kernel) (by intro q; fin_cases q <;> decide +kernel) (by intro q; fin_cases q <;> decide +kernel) w

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def mixPair_spec {l : ℕ} (k p v x : Tape l) : accepts M_mixPair (word (fun pos => (Fin.ofNat 256 (1 * (k pos).val + 4 * (p pos).val + 16 * (v pos).val + 64 * (x pos).val)))) ↔ mixPair k p v x := by
  have hr0 : ∀ (k : Digit) (p : Digit) (v : Digit) (x : Digit), ra_mixPair ((Fin.ofNat 256 (1 * (k).val + 4 * (p).val + 16 * (v).val + 64 * (x).val))) = (Fin.ofNat 16 (1 * (k).val + 4 * (p).val)) := by decide +kernel
  have hr1 : ∀ (k : Digit) (p : Digit) (v : Digit) (x : Digit), rb_mixPair ((Fin.ofNat 256 (1 * (k).val + 4 * (p).val + 16 * (v).val + 64 * (x).val))) = (Fin.ofNat 64 (1 * (p).val + 4 * (v).val + 16 * (x).val)) := by decide +kernel
  unfold accepts
  rw [step_mixPair]
  simp only [map_word,hr0,hr1]
  change _ ↔ _
  simp only [mixPair, Bool.and_eq_true]
  exact and_congr (prev_spec k p) Iff.rfl

def M_mixV : Machine (Fin 64) (Fin 9) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x4321454744464447444443214444444644444444432145444444444444444321,0x4331454444464444444443314444444644444444433145444444444444444331,0x4332485445444844444443324444454444444444433244544444444444444332,0x4333445445444444444443334444454444444444433344544444444444444333,0x4444444444444444444444444444444444444444444444444444444444444444,0x4555445445444444444445454444454444444444445544544444444444444445,0x4556454444464444444444564444444644444444455445444444444444444454,0x4547454444474444444444474444444744444444454445444444444444444444,0x4854445448444444444448444444484444444444445444544444444444444444] : Array Nat).getD (q).val 0) 4 a.val)
  final q := (47 : Nat).testBit q.val

private def R_mixV : Machine (Fin 64) (Fin 11) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x4321454744464447444443214444444644444444432145444444444444444321,0x4331454444464444444443314444444644444444433145444444444444444331,0x48324a5449444a44444448324444494444444444483244544444444444444832,0x4333445445444444444443334444454444444444433344544444444444444333,0x4444444444444444444444444444444444444444444444444444444444444444,0x4555445445444444444445454444454444444444445544544444444444444445,0x4556454444464444444444564444444644444444455445444444444444444454,0x4547454444474444444444474444444744444444454445444444444444444444,0x4833445449444444444448334444494444444444483344544444444444444833,0x4955445449444444444449454444494444444444445544544444444444444445,0x4a5444544a44444444444a4444444a4444444444445444544444444444444444] : Array Nat).getD (q).val 0) 4 a.val)
  final q := (0 : Nat).testBit q.val

private def qc_mixV (q : Fin 11) : Fin 9 := Fin.ofNat _ ((#[0,1,2,3,4,5,6,7,3,5,8] : Array Nat).getD (q).val 0)

private def dr_mixV : Fin 256 → Fin 64 := fun x => Fin.ofNat _ (packed 0xffef7cffef7cffef7cffef7cefae78efae78efae78efae78df6d74df6d74df6d74df6d74cf2c70cf2c70cf2c70cf2c70beeb6cbeeb6cbeeb6cbeeb6caeaa68aeaa68aeaa68aeaa689e69649e69649e69649e69648e28608e28608e28608e28607de75c7de75c7de75c7de75c6da6586da6586da6586da6585d65545d65545d65545d65544d24504d24504d24504d24503ce34c3ce34c3ce34c3ce34c2ca2482ca2482ca2482ca2481c61441c61441c61441c61440c20400c20400c20400c2040 6 x.val)
private def pu_mixV (x : Fin 64) (d : Digit) : Fin 256 := Fin.ofNat _ (packed 0xfffefdfcefeeedecdfdedddccfcecdccbfbebdbcafaeadac9f9e9d9c8f8e8d8c7f7e7d7c6f6e6d6c5f5e5d5c4f4e4d4c3f3e3d3c2f2e2d2c1f1e1d1c0f0e0d0cfbfaf9f8ebeae9e8dbdad9d8cbcac9c8bbbab9b8abaaa9a89b9a99988b8a89887b7a79786b6a69685b5a59584b4a49483b3a39382b2a29281b1a19180b0a0908f7f6f5f4e7e6e5e4d7d6d5d4c7c6c5c4b7b6b5b4a7a6a5a497969594878685847776757467666564575655544746454437363534272625241716151407060504f3f2f1f0e3e2e1e0d3d2d1d0c3c2c1c0b3b2b1b0a3a2a1a093929190838281807372717063626160535251504342414033323130232221201312111003020100 8 (x.val+64*d.val))
private def members_mixV (q : Fin 11) : Nat := (#[1,106,12,24,8,136,776,520,3080,12296,8200] : Array Nat).getD (q).val 0
private def tg_mixV (s : Fin 14) (i : Fin 64) : Nat := packed ((#[0x20018003006a002008800202080020008002030800200080020208002000800200080020018003006a002000800200080020008002030800200080020008002000800200080020018003006a002008800200080020008002000800200080020008002000800200080020018003006a,0x20008002000a002000800200080020008002000800200080020008002000800200080020008002000a002000800200080020008002000800200080020008002000800200080020008002000a002000800200080020008002000800200080020008002000800200080020008002000a,0x20c08006000c002200802200080023008002000800220080020008002000800200080020c08006000c002000800200080023008002000800200080020008002000800200080020c08006000c002000802200080020008002000800200080020008002000800200080020c08006000c,0x200080020008002000800200080020008002000800200080020008002000800200080020008002000800200080020008002000800200080020008002000800200080020008002000800200080020008002000800200080020008002000800200080020008002000800200080020008,0x200180060018002000802200080020088002000800200080020008002000800200080020018006001800200080020008002008800200080020008002000800200080020008002001800600180020008022000800200080020008002000800200080020008002000800200180060018,0x200080060028002000800200080020008002010800200080020008002000800200080020008006002800200080020008002000800201080020008002000800200080020008002000800600280020008002000800200080020008002000800200080020008002000800200080060028,0x200180020048002008800200080020008002020800200080020008002000800200080020018002004800200080020008002000800202080020008002000800200080020008002001800200480020088002000800200080020008002000800200080020008002000800200180020048,0x200880220088002000802200080020088002000800200080020008002000800200080020088002008800200080020008002008800200080020008002000800200080020008002000802200880020008022000800200080020008002000800200080020008002000800200080020088,0x200080220108002000800200080020008002010800200080020008002000800200080020008022010800200080020008002000800201080020008002000800200080020008002000802200080020008002000800200080020008002000800200080020008002000800200080220008,0x200880020208002008800200080020008002020800200080020008002000800200080020008002020800200080020008002000800202080020008002000800200080020008002008800200080020088002000800200080020008002000800200080020008002000800200080020008,0x204080020018002000800200080021008002000800200080020008002000800200080020408002001800200080020008002100800200080020008002000800200080020008002040800200180020008002000800200080020008002000800200080020008002000800204080020018,0x208080060008002000802200080022008002000800200080020008002000800200080020808006000800200080020008002200800200080020008002000800200080020008002080800600080020008022000800200080020008002000800200080020008002000800208080060008,0x210080020088002000800200080021008002000800200080020008002000800200080021008002008800200080020008002100800200080020008002000800200080020008002000800200880020008002000800200080020008002000800200080020008002000800200080020088,0x220080220008002000802200080022008002000800200080020008002000800200080022008002000800200080020008002200800200080020008002000800200080020008002000802200080020008022000800200080020008002000800200080020008002000800200080020008] : Array Nat).getD (s).val 0) 14 i.val
def mixV {l : ℕ} (k v x : Tape l) : Prop := ∃ p : Tape l, mixPair k p v x

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def step_mixV {l : ℕ} (f : Fin l → Fin 64) : accepts M_mixV (word f) ↔ ∃ d : Tape l, accepts M_mixPair (word (fun i => pu_mixV (f i) (d i))) := projected_mask M_mixPair M_mixV R_mixV dr_mixV pu_mixV (by decide +kernel) (by decide +kernel) qc_mixV members_mixV tg_mixV (by intro q; fin_cases q <;> decide +kernel) (by decide +kernel) (by intro q; fin_cases q <;> decide +kernel) (by intro q; fin_cases q <;> decide +kernel) (by intro q; fin_cases q <;> decide +kernel) f

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def mixV_spec {l : ℕ} (k v x : Tape l) : accepts M_mixV (word (fun pos => (Fin.ofNat 64 (1 * (k pos).val + 4 * (v pos).val + 16 * (x pos).val)))) ↔ mixV k v x := by
  have hr : ∀ (k : Digit) (p : Digit) (v : Digit) (x : Digit), pu_mixV (Fin.ofNat 64 (1 * (k).val + 4 * (v).val + 16 * (x).val)) p = (Fin.ofNat 256 (1 * (k).val + 4 * (p).val + 16 * (v).val + 64 * (x).val)) := by decide +kernel
  rw [step_mixV]
  unfold mixV
  apply exists_congr
  intro p
  simp only [hr]
  exact mixPair_spec k p v x

def M_validMix : Machine (Fin 64) (Fin 9) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x2722252222222226222225222222222422222222223222222222222222222221,0x2722252222222222222225222222222422222222228222222222222222222221,0x2222222222222222222222222222222222222222222222222222222222222222,0x2222272222222222222228222222222222222222228222222222222222222223,0x2722252222222222222222222222222422222222228222222222222222222222,0x2222222222222222222225222222222222222222222222222222222222222228,0x2722252222222222222222222222222622222222222222222222222222222222,0x2222222222222222222227222222222222222222228222222222222222222222,0x2222222222222222222228222222222222222222228222222222222222222228] : Array Nat).getD (q).val 0) 4 a.val)
  final q := (299 : Nat).testBit q.val

private def R_validMix : Machine (Fin 64) (Fin 24) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x2484a24490210af2108e21c842344a210a42108c21c842188420d6a2248821c8421884210a420c41,0x2486a24484210af2108821c842346a210a42108c21c842188420e6a2248821c8421884210a420c61,0x20c622512422484250842108420c622108422484210842108420c622112421084210842108420c62,0x20c632112422484210842108420c632108422484210842108420c632112421084210842108420c63,0x21084210842108421084210842108421084210842108421084210842108421084210842108421084,0x2108421484210a4210852108421484210a4210852108421484210a4210852108421484210a421085,0x21084218842108421085210842188421084210852108421884210842108521084218842108421085,0x2108421c84210a4210842108421c84210a4210842108421c84210a4210842108421c84210a421084,0x21c8421884210a42108821c8421884210a42108821c8421884210a42108821c8421884210a421088,0x22529211242248421084210842248921084224842108421084211292112421084210842108421089,0x20c6a224842108f210842108420c6a210842108f210842108420c6a2248421084210842108420c6a,0x20c6225524224a4250852108424c62210a422485210842148420e62211252108421484210a420c6b,0x25d2f24484210af2108821c842192f210a42108c21c8421884226c42248821c8421884210a421128,0x20c6321924224842108521084234632108422485210842188420c632112521084218842108420c73,0x25c9024484210b02108821c8421890210a42108e21c8421884224a42248821c8421884210a421088,0x2252f224842108f21084210842112f210842108f2108421084225242248421084210842108421124,0x22490224842109021084210842109021084210902108421084224842248421084210842108421084,0x22529219242248421085210842448921084224852108421884211292112521084218842108421096,0x20c6321d24224a4210842108424863210a4224842108421c8420e63211242108421c84210a420c63,0x20c6321524224a4210852108424c63210a422485210842148420e63211252108421484210a420c73,0x25124211242508421084210842508421084250842108421084211242112421084210842108421084,0x2512421524250a4210852108425484210a4250852108421484212c4211252108421484210a421085,0x2252921524224a4210852108425889210a4224852108421484212c9211252108421484210a421096,0x2252921d24224a4210842108425c89210a4224842108421c84212c9211242108421c84210a421089] : Array Nat).getD (q).val 0) 5 a.val)
  final q := (0 : Nat).testBit q.val

private def qc_validMix (q : Fin 24) : Fin 9 := Fin.ofNat _ ((#[0,1,2,2,2,2,2,2,2,2,2,3,4,5,6,2,2,5,7,8,2,7,8,7] : Array Nat).getD (q).val 0)

private def qa_validMix (q : Fin 24) : Fin 9 := Fin.ofNat _ ((#[0,1,2,3,4,4,4,4,4,5,1,2,6,3,7,6,7,5,3,3,8,8,5,5] : Array Nat).getD (q).val 0)

private def qb_validMix (q : Fin 24) : Fin 5 := Fin.ofNat _ ((#[0,0,1,1,1,2,3,4,0,1,1,2,0,3,0,1,1,3,4,2,1,2,2,4] : Array Nat).getD (q).val 0)

private def ra_validMix : Fin 64 → Fin 64 := fun x => Fin.ofNat _ (packed 0xffef7cefae78df6d74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040 6 x.val)

private def rb_validMix : Fin 64 → Fin 16 := fun x => Fin.ofNat _ (packed 0xfedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210 4 x.val)

def validMix {l : ℕ} (k v x : Tape l) : Prop := mixV k v x ∧ up k v

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def step_validMix (w : List (Fin 64)) : M_validMix.final (run M_validMix M_validMix.start w) = (fun x y => x && y) (M_mixV.final (run M_mixV M_mixV.start (w.map ra_validMix))) (M_up.final (run M_up M_up.start (w.map rb_validMix))) := combine M_mixV M_up M_validMix R_validMix ra_validMix rb_validMix (fun x y => x && y) qa_validMix qb_validMix qc_validMix (by decide +kernel) (by intro q; fin_cases q <;> decide +kernel) (by intro q; fin_cases q <;> decide +kernel) w

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def validMix_spec {l : ℕ} (k v x : Tape l) : accepts M_validMix (word (fun pos => (Fin.ofNat 64 (1 * (k pos).val + 4 * (v pos).val + 16 * (x pos).val)))) ↔ validMix k v x := by
  have hr0 : ∀ (k : Digit) (v : Digit) (x : Digit), ra_validMix ((Fin.ofNat 64 (1 * (k).val + 4 * (v).val + 16 * (x).val))) = (Fin.ofNat 64 (1 * (k).val + 4 * (v).val + 16 * (x).val)) := by decide +kernel
  have hr1 : ∀ (k : Digit) (v : Digit) (x : Digit), rb_validMix ((Fin.ofNat 64 (1 * (k).val + 4 * (v).val + 16 * (x).val))) = (Fin.ofNat 16 (1 * (k).val + 4 * (v).val)) := by decide +kernel
  unfold accepts
  rw [step_validMix]
  simp only [map_word,hr0,hr1]
  change _ ↔ _
  simp only [validMix, Bool.and_eq_true]
  exact and_congr (mixV_spec k v x) Iff.rfl

def M_block : Machine (Fin 16) (Fin 9) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x2726252422322221,0x2722252422722221,0x2222222222222222,0x2822272222722223,0x2722222422722222,0x2222252222222227,0x2722222622222222,0x2222272222722227,0x2222282222722222] : Array Nat).getD (q).val 0) 4 a.val)
  final q := (171 : Nat).testBit q.val

private def R_block : Machine (Fin 16) (Fin 10) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x2726252422322221,0x2722252422822221,0x2222222222222222,0x2922282222822223,0x2722222422822222,0x2222252222222228,0x2722222622222222,0x2222272222822228,0x2222282222822228,0x2222292222822222] : Array Nat).getD (q).val 0) 4 a.val)
  final q := (0 : Nat).testBit q.val

private def qc_block (q : Fin 10) : Fin 9 := Fin.ofNat _ ((#[0,1,2,3,4,5,6,7,7,8] : Array Nat).getD (q).val 0)

private def dr_block : Fin 64 → Fin 16 := fun x => Fin.ofNat _ (packed 0xfedcfedcfedcfedcba98ba98ba98ba9876547654765476543210321032103210 4 x.val)
private def pu_block (x : Fin 16) (d : Digit) : Fin 64 := Fin.ofNat _ (packed 0xffef7cbeeb6c7de75c3ce34cefae78aeaa686da6582ca248df6d749e69645d65541c6144cf2c708e28604d24500c2040 6 (x.val+16*d.val))
private def members_block (q : Fin 10) : Nat := (#[1,6,4,12,20,36,68,164,260,132] : Array Nat).getD (q).val 0
private def tg_block (s : Fin 9) (i : Fin 16) : Nat := packed ((#[0x22900844020900814020101804020100806,0x22900804020900814020120804020100806,0x20100804020100804020100804020100804,0x2210080402410080402012080402010080c,0x22900804020100814020120804020100804,0x20100804020900804020100804020100904,0x22900804020100844020100804020100804,0x20100804022100804020120804020100804,0x20100804024100804020120804020100904] : Array Nat).getD (s).val 0) 9 i.val
def block {l : ℕ} (k x : Tape l) : Prop := ∃ v : Tape l, validMix k v x

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def step_block {l : ℕ} (f : Fin l → Fin 16) : accepts M_block (word f) ↔ ∃ d : Tape l, accepts M_validMix (word (fun i => pu_block (f i) (d i))) := projected_mask M_validMix M_block R_block dr_block pu_block (by decide +kernel) (by decide +kernel) qc_block members_block tg_block (by intro q; fin_cases q <;> decide +kernel) (by decide +kernel) (by intro q; fin_cases q <;> decide +kernel) (by intro q; fin_cases q <;> decide +kernel) (by intro q; fin_cases q <;> decide +kernel) f

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def block_spec {l : ℕ} (k x : Tape l) : accepts M_block (word (fun pos => (Fin.ofNat 16 (1 * (k pos).val + 4 * (x pos).val)))) ↔ block k x := by
  have hr : ∀ (k : Digit) (v : Digit) (x : Digit), pu_block (Fin.ofNat 16 (1 * (k).val + 4 * (x).val)) v = (Fin.ofNat 64 (1 * (k).val + 4 * (v).val + 16 * (x).val)) := by decide +kernel
  rw [step_block]
  unfold block
  apply exists_congr
  intro v
  simp only [hr]
  exact validMix_spec k v x

def M_earlierPair : Machine (Fin 64) (Fin 16) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x2d2c2b2c2b2c2b2a292827282728272622522252224222422223222322232221,0x2d222b222b222b22292827282728272622d222d222b222b22223222322232221,0x2222222222222222222222222222222222222222222222222222222222222222,0x2d222d222b222b22292829282728272822d222d222d222b22223222322232223,0x2f222e222e222e222d222b222b222b2222d222d222b222b22225222522252224,0x2f222f222e222e222d222d222b222b2222d222d222d222b22225222522252225,0x2d222b222b222b22222822282228222622d222d222b222b22222222222222222,0x222222222222222229222722272227222222222222222222222d222d222d222b,0x2d222d222b222b22222822282228222822d222d222d222b22222222222222222,0x222222222222222229222922272227222222222222222222222d222d222d222d,0x2d222b222b222b22222c222c222c222a22222222222222222222222222222222,0x22222222222222222d222b222b222b2222d222d222b222b2222d222d222d222b,0x2d222d222b222b22222c222c222c222c22222222222222222222222222222222,0x22222222222222222d222d222b222b2222d222d222d222b2222d222d222d222d,0x22222222222222222f222e222e222e2222d222d222b222b22222222222222222,0x22222222222222222f222f222e222e2222d222d222d222b22222222222222222] : Array Nat).getD (q).val 0) 4 a.val)
  final q := (8744 : Nat).testBit q.val

private def R_earlierPair : Machine (Fin 64) (Fin 17) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x1388d1308d1304d1304b12889120891204912047110c4108c4108a4108a211083108831084310841,0x1388413084130441304212889120891204912047111c4109c4109841098211083108831084310841,0x11084108841084410842110841088410844108421108410884108441084211084108841084410842,0x2388413884130841304422889128891208912049211c4111c4109c41098421083110831088310843,0x21084110841088410844210841108410884108442108411084108841084421084110841088410844,0x1408413c8413c4413c4213884130841304413042111c4109c4109841098211086108861084610845,0x240841408413c8413c4423884138841308413044211c4111c4109c41098421086110861088610846,0x1388413084130441304211089108891084910847111c4109c4109841098211084108841084410842,0x1108410884108441084212884120841204412042110841088410844108421108e1088e1084e1084c,0x2388413884130841304421089110891088910849211c4111c4109c41098421084110841088410844,0x2108411084108841084422884128841208412044210841108410884108442108e1108e1088e1084e,0x138841308413044130421108d1088d1084d1084b1108410884108441084211084108841084410842,0x1108410884108441084213884130841304413042111c4109c410984109821108e1088e1084e1084c,0x238841388413084130442108d1108d1088d1084d2108411084108841084421084110841088410844,0x2108411084108841084423884138841308413044211c4111c4109c4109842108e1108e1088e1084e,0x110841088410844108421408413c8413c4413c42111c4109c4109841098211084108841084410842,0x21084110841088410844240841408413c8413c44211c4111c4109c41098421084110841088410844] : Array Nat).getD (q).val 0) 5 a.val)
  final q := (0 : Nat).testBit q.val

private def qc_earlierPair (q : Fin 17) : Fin 16 := Fin.ofNat _ ((#[0,1,2,3,2,4,5,6,7,8,9,10,11,12,13,14,15] : Array Nat).getD (q).val 0)

private def qa_earlierPair (q : Fin 17) : Fin 2 := Fin.ofNat _ ((#[0,0,0,1,1,0,1,0,0,1,1,0,0,1,1,0,1] : Array Nat).getD (q).val 0)

private def qb_earlierPair (q : Fin 17) : Fin 9 := Fin.ofNat _ ((#[0,1,2,1,2,3,3,4,5,4,5,6,7,6,7,8,8] : Array Nat).getD (q).val 0)

private def ra_earlierPair : Fin 64 → Fin 16 := fun x => Fin.ofNat _ (packed 0xfedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210 4 x.val)

private def rb_earlierPair : Fin 64 → Fin 16 := fun x => Fin.ofNat _ (packed 0xfedcfedcfedcfedcba98ba98ba98ba9876547654765476543210321032103210 4 x.val)

def earlierPair {l : ℕ} (j k y : Tape l) : Prop := lt j k ∧ block j y

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def step_earlierPair (w : List (Fin 64)) : M_earlierPair.final (run M_earlierPair M_earlierPair.start w) = (fun x y => x && y) (M_lt.final (run M_lt M_lt.start (w.map ra_earlierPair))) (M_block.final (run M_block M_block.start (w.map rb_earlierPair))) := combine M_lt M_block M_earlierPair R_earlierPair ra_earlierPair rb_earlierPair (fun x y => x && y) qa_earlierPair qb_earlierPair qc_earlierPair (by decide +kernel) (by intro q; fin_cases q <;> decide +kernel) (by intro q; fin_cases q <;> decide +kernel) w

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def earlierPair_spec {l : ℕ} (j k y : Tape l) : accepts M_earlierPair (word (fun pos => (Fin.ofNat 64 (1 * (j pos).val + 4 * (k pos).val + 16 * (y pos).val)))) ↔ earlierPair j k y := by
  have hr0 : ∀ (j : Digit) (k : Digit) (y : Digit), ra_earlierPair ((Fin.ofNat 64 (1 * (j).val + 4 * (k).val + 16 * (y).val))) = (Fin.ofNat 16 (1 * (j).val + 4 * (k).val)) := by decide +kernel
  have hr1 : ∀ (j : Digit) (k : Digit) (y : Digit), rb_earlierPair ((Fin.ofNat 64 (1 * (j).val + 4 * (k).val + 16 * (y).val))) = (Fin.ofNat 16 (1 * (j).val + 4 * (y).val)) := by decide +kernel
  unfold accepts
  rw [step_earlierPair]
  simp only [map_word,hr0,hr1]
  change _ ↔ _
  simp only [earlierPair, Bool.and_eq_true]
  exact and_congr Iff.rfl (block_spec j y)

def M_old : Machine (Fin 16) (Fin 16) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0xa998766544332221,0xcbbb7665ccbb2221,0xccbb7766cccb2222,0xedddcbbbccbb4443,0xeeddccbbcccb4444,0xcbbb7665ccbbcccb,0xccbb7666cccbcccb,0xccbb7766cccbcccc,0xcbbba998ccbbcccb,0xccbba999ccbbcccb,0xccbbaa99cccbcccc,0xffffcbbbccbbcccb,0xffffccbbcccbcccc,0xffffedddccbbffff,0xffffeeddcccbffff,0xffffffffffffffff] : Array Nat).getD (q).val 0) 4 a.val)
  final q := (5268 : Nat).testBit q.val

private def R_old : Machine (Fin 16) (Fin 16) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0xa998766544332221,0xcbbb7665ccbb2221,0xccbb7766cccb2222,0xedddcbbbccbb4443,0xeeddccbbcccb4444,0xcbbb7665ccbbcccb,0xccbb7666cccbcccb,0xccbb7766cccbcccc,0xcbbba998ccbbcccb,0xccbba999ccbbcccb,0xccbbaa99cccbcccc,0xffffcbbbccbbcccb,0xffffccbbcccbcccc,0xffffedddccbbffff,0xffffeeddcccbffff,0xffffffffffffffff] : Array Nat).getD (q).val 0) 4 a.val)
  final q := (0 : Nat).testBit q.val

private def qc_old (q : Fin 16) : Fin 16 := Fin.ofNat _ ((#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15] : Array Nat).getD (q).val 0)

private def dr_old : Fin 64 → Fin 16 := fun x => Fin.ofNat _ (packed 0xffffeeeeddddccccbbbbaaaa9999888877776666555544443333222211110000 4 x.val)
private def pu_old (x : Fin 16) (d : Digit) : Fin 64 := Fin.ofNat _ (packed 0xffbdf3beb9e37db5d33cb1c3fbadb2baa9a279a59238a182f79d71b69961759551349141f38d30b28920718510308100 6 (x.val+16*d.val))
private def members_old (q : Fin 16) : Nat := (#[1,6,12,20,36,196,388,772,3076,6148,12292,2052,8196,16388,32772,4] : Array Nat).getD (q).val 0
private def tg_old (s : Fin 16) (i : Fin 16) : Nat := packed ((#[0x3004180418040c0403040184018400c40024002400140014000c000c000c0006,0x200408040804080403040184018400c42004200408040804000c000c000c0006,0x4000400040004000400040004000400040004000400040004000400040004,0x200420040804080403040304018401842004200420040804000c000c000c000c,0x8004400440044004200408040804080420042004080408040024002400240014,0x8004800440044004200420040804080420042004200408040024002400240024,0x2004080408040804010401040104004420042004080408040004000400040004,0x4000400040004020400840084008400040004000400042004200420040804,0x2004200408040804010401040104010420042004200408040004000400040004,0x4000400040004020402040084008400040004000400042004200420042004,0x2004080408040804100410041004040400040004000400040004000400040004,0x4000400040004200408040804080420042004080408042004200420040804,0x2004200408040804100410041004100400040004000400040004000400040004,0x4000400040004200420040804080420042004200408042004200420042004,0x4000400040004800440044004400420042004080408040004000400040004,0x4000400040004800480044004400420042004200408040004000400040004] : Array Nat).getD (s).val 0) 16 i.val
def old {l : ℕ} (k y : Tape l) : Prop := ∃ j : Tape l, earlierPair j k y

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def step_old {l : ℕ} (f : Fin l → Fin 16) : accepts M_old (word f) ↔ ∃ d : Tape l, accepts M_earlierPair (word (fun i => pu_old (f i) (d i))) := projected_mask M_earlierPair M_old R_old dr_old pu_old (by decide +kernel) (by decide +kernel) qc_old members_old tg_old (by intro q; fin_cases q <;> decide +kernel) (by decide +kernel) (by intro q; fin_cases q <;> decide +kernel) (by intro q; fin_cases q <;> decide +kernel) (by intro q; fin_cases q <;> decide +kernel) f

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def old_spec {l : ℕ} (k y : Tape l) : accepts M_old (word (fun pos => (Fin.ofNat 16 (1 * (k pos).val + 4 * (y pos).val)))) ↔ old k y := by
  have hr : ∀ (j : Digit) (k : Digit) (y : Digit), pu_old (Fin.ofNat 16 (1 * (k).val + 4 * (y).val)) j = (Fin.ofNat 64 (1 * (j).val + 4 * (k).val + 16 * (y).val)) := by decide +kernel
  rw [step_old]
  unfold old
  apply exists_congr
  intro j
  simp only [hr]
  exact earlierPair_spec j k y

def M_current : Machine (Fin 64) (Fin 16) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x2b2a2b2a2b2a2b2a292827262726272622522252224222422223222322232221,0x2b222b222b222b22292827262726272622c222c222b222b22223222322232221,0x2222222222222222222222222222222222222222222222222222222222222222,0x2c222b222b222b22292829282726272622c222c222c222b22223222322232223,0x2d222d222d222d222c222b222b222b2222c222c222b222b22225222522252224,0x2e222d222d222d222c222c222b222b2222c222c222c222b22225222522252225,0x2b222b222b222b22222822262226222622c222c222b222b22222222222222222,0x222222222222222229222722272227222222222222222222222c222c222c222b,0x2c222b222b222b22222822282226222622c222c222c222b22222222222222222,0x222222222222222229222922272227222222222222222222222c222c222c222c,0x2b222b222b222b22222f222a222a222a22222222222222222222222222222222,0x22222222222222222c222b222b222b2222c222c222b222b2222c222c222c222b,0x22222222222222222c222c222b222b2222c222c222c222b2222c222c222c222c,0x22222222222222222e222d222d222d2222c222c222b222b22222222222222222,0x22222222222222222e222e222d222d2222c222c222c222b22222222222222222,0x2c222b222b222b22222f222f222a222a22222222222222222222222222222222] : Array Nat).getD (q).val 0) 4 a.val)
  final q := (2195 : Nat).testBit q.val

private def R_current : Machine (Fin 64) (Fin 17) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x1304b1304b1304b1304b22889120471204712047210c4210c4108a2108a221083210832108310841,0x1304213042130421304222889120471204712047211a4211a4109821098221083210832108310841,0x10842108421084210842210841084210842108422108421084108421084221084210842108410842,0x2348413042130421304222889228891204712047211a4211a4211a41098221083210832108321083,0x21084108421084210842210842108410842108422108421084210841084221084210842108421084,0x1384213842138421384223484130421304213042211a4211a4109821098221086210862108610845,0x23c8413842138421384223484234841304213042211a4211a4211a41098221086210862108621086,0x1304213042130421304221089108471084710847211a4211a4109821098221084210842108410842,0x1084210842108421084222884120421204212042210842108410842108422108d2108d2108d1084c,0x2348413042130421304221089210891084710847211a4211a4211a41098221084210842108421084,0x2108410842108421084222884228841204212042210842108421084108422108d2108d2108d2108d,0x13042130421304213042210901084b1084b1084b2108421084108421084221084210842108410842,0x1084210842108421084223484130421304213042211a4211a410982109822108d2108d2108d1084c,0x2108410842108421084223484234841304213042211a4211a4211a4109822108d2108d2108d2108d,0x1084210842108421084223c84138421384213842211a4211a4109821098221084210842108410842,0x2108410842108421084223c8423c841384213842211a4211a4211a41098221084210842108421084,0x2348413042130421304221090210901084b1084b2108421084210841084221084210842108421084] : Array Nat).getD (q).val 0) 5 a.val)
  final q := (0 : Nat).testBit q.val

private def qc_current (q : Fin 17) : Fin 16 := Fin.ofNat _ ((#[0,1,2,3,2,4,5,6,7,8,9,10,11,12,13,14,15] : Array Nat).getD (q).val 0)

private def qa_current (q : Fin 17) : Fin 9 := Fin.ofNat _ ((#[0,1,2,1,2,3,3,4,5,4,5,6,7,7,8,8,6] : Array Nat).getD (q).val 0)

private def qb_current (q : Fin 17) : Fin 2 := Fin.ofNat _ ((#[0,0,0,1,1,0,1,0,0,1,1,0,0,1,0,1,1] : Array Nat).getD (q).val 0)

private def ra_current : Fin 64 → Fin 16 := fun x => Fin.ofNat _ (packed 0xfedcfedcfedcfedcba98ba98ba98ba9876547654765476543210321032103210 4 x.val)

private def rb_current : Fin 64 → Fin 16 := fun x => Fin.ofNat _ (packed 0xffffbbbb77773333eeeeaaaa66662222dddd999955551111cccc888844440000 4 x.val)

def current {l : ℕ} (k x y : Tape l) : Prop := block k y ∧ ge y x

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def step_current (w : List (Fin 64)) : M_current.final (run M_current M_current.start w) = (fun x y => x && y) (M_block.final (run M_block M_block.start (w.map ra_current))) (M_ge.final (run M_ge M_ge.start (w.map rb_current))) := combine M_block M_ge M_current R_current ra_current rb_current (fun x y => x && y) qa_current qb_current qc_current (by decide +kernel) (by intro q; fin_cases q <;> decide +kernel) (by intro q; fin_cases q <;> decide +kernel) w

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def current_spec {l : ℕ} (k x y : Tape l) : accepts M_current (word (fun pos => (Fin.ofNat 64 (1 * (k pos).val + 4 * (x pos).val + 16 * (y pos).val)))) ↔ current k x y := by
  have hr0 : ∀ (k : Digit) (x : Digit) (y : Digit), ra_current ((Fin.ofNat 64 (1 * (k).val + 4 * (x).val + 16 * (y).val))) = (Fin.ofNat 16 (1 * (k).val + 4 * (y).val)) := by decide +kernel
  have hr1 : ∀ (k : Digit) (x : Digit) (y : Digit), rb_current ((Fin.ofNat 64 (1 * (k).val + 4 * (x).val + 16 * (y).val))) = (Fin.ofNat 16 (1 * (y).val + 4 * (x).val)) := by decide +kernel
  unfold accepts
  rw [step_current]
  simp only [map_word,hr0,hr1]
  change _ ↔ _
  simp only [current, Bool.and_eq_true]
  exact and_congr (block_spec k y) Iff.rfl

def M_seen : Machine (Fin 64) (Fin 29) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x8c1ee8c1ee8c1ee8c1ee5b52c5a9285a9285a928318e4318e4318a4318a410843108431084310841,0xa4e52a4e52a4e52a4e525b52c5a9285a9285a928a52b2a52b2a5272a527210843108431084310841,0xa5252a5252a5252a52525ad295ad295ad295ad29a5292a5292a5292a529210842108421084210842,0xa5652a4e52a4e52a4e525b52c5b52c5a9285a928a52b2a52b2a52b2a527210843108431084310843,0xbdad6bdad6bdad6bdad6a4a52a4a52a4a52a4a52a5252a5252a5252a5252318c4318c4318c4318c4,0xbe2d6be2d6be2d6be2d6a5652a4e52a4e52a4e52a52b2a52b2a5272a5272318c7318c7318c7318c5,0xbded6bded6bded6bded6a5252a5252a5252a5252a5292a5292a5292a5292318c6318c6318c6318c6,0xbe6d6be2d6be2d6be2d6a5652a5652a4e52a4e52a52b2a52b2a52b2a5272318c7318c7318c7318c7,0xa4e52a4e52a4e52a4e525a52c5a5285a5285a528a52b2a52b2a5272a5272a5292a5292a5292a5292,0xa5252a5252a5252a52525a5295a5295a5295a529a5292a5292a5292a5292a5292a5292a5292a5292,0xa5252a5252a5252a52525b5295a9295a9295a929a5292a5292a5292a5292a5295a5295a5295a5293,0xa5252a5252a5252a52525ad295ad295ad295ad29a5292a5292a5292a5292a5294a5294a5294a5294,0xa5652a4e52a4e52a4e525a52c5a52c5a5285a528a52b2a52b2a52b2a5272a5292a5292a5292a5292,0xa5252a5252a5252a52525b5295b5295a9295a929a5292a5292a5292a5292a5295a5295a5295a5295,0xa4e52a4e52a4e52a4e528bdfa8bdee8bdee8bdeea5252a5252a5252a5252a5292a5292a5292a5292,0xa5252a5252a5252a52528bdef8bdef8bdef8bdefa5252a5252a5252a5252a5292a5292a5292a5292,0xa5252a5252a5252a52528edef8c1ef8c1ef8c1efa52b2a52b2a5272a5272a5295a5295a5295a5293,0xa5252a5252a5252a52528c5ef8c5ef8c5ef8c5efa5292a5292a5292a5292a5294a5294a5294a5294,0xe739ce739ce739ce739ca4a52a4a52a4a52a4a52a5252a5252a5252a5252a5292a5292a5292a5292,0xe739ce739ce739ce739ca5652a4e52a4e52a4e52a52b2a52b2a5272a5272a5295a5295a5295a5293,0xe739ce739ce739ce739ca5252a5252a5252a5252a5292a5292a5292a5292a5294a5294a5294a5294,0xe739ce739ce739ce739ca5652a5652a4e52a4e52a52b2a52b2a52b2a5272a5295a5295a5295a5295,0xe739ce739ce739ce739cbdad6bdad6bdad6bdad6a5252a5252a5252a5252e739ce739ce739ce739c,0xe739ce739ce739ce739cbded6bded6bded6bded6a5292a5292a5292a5292e739ce739ce739ce739c,0xe739ce739ce739ce739cbe6d6be2d6be2d6be2d6a52b2a52b2a5272a5272e739ce739ce739ce739c,0xe739ce739ce739ce739cbe6d6be6d6be2d6be2d6a52b2a52b2a52b2a5272e739ce739ce739ce739c,0xa5652a4e52a4e52a4e528bdfa8bdfa8bdee8bdeea5252a5252a5252a5252a5292a5292a5292a5292,0xa5252a5252a5252a52528edef8edef8c1ef8c1efa52b2a52b2a52b2a5272a5295a5295a5295a5295,0xe739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739c] : Array Nat).getD (q).val 0) 5 a.val)
  final q := (0x1b0c67 : Nat).testBit q.val

private def R_seen : Machine (Fin 64) (Fin 29) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x8c1ee8c1ee8c1ee8c1ee5b52c5a9285a9285a928318e4318e4318a4318a410843108431084310841,0xa4e52a4e52a4e52a4e525b52c5a9285a9285a928a52b2a52b2a5272a527210843108431084310841,0xa5252a5252a5252a52525ad295ad295ad295ad29a5292a5292a5292a529210842108421084210842,0xa5652a4e52a4e52a4e525b52c5b52c5a9285a928a52b2a52b2a52b2a527210843108431084310843,0xbdad6bdad6bdad6bdad6a4a52a4a52a4a52a4a52a5252a5252a5252a5252318c4318c4318c4318c4,0xbe2d6be2d6be2d6be2d6a5652a4e52a4e52a4e52a52b2a52b2a5272a5272318c7318c7318c7318c5,0xbded6bded6bded6bded6a5252a5252a5252a5252a5292a5292a5292a5292318c6318c6318c6318c6,0xbe6d6be2d6be2d6be2d6a5652a5652a4e52a4e52a52b2a52b2a52b2a5272318c7318c7318c7318c7,0xa4e52a4e52a4e52a4e525a52c5a5285a5285a528a52b2a52b2a5272a5272a5292a5292a5292a5292,0xa5252a5252a5252a52525a5295a5295a5295a529a5292a5292a5292a5292a5292a5292a5292a5292,0xa5252a5252a5252a52525b5295a9295a9295a929a5292a5292a5292a5292a5295a5295a5295a5293,0xa5252a5252a5252a52525ad295ad295ad295ad29a5292a5292a5292a5292a5294a5294a5294a5294,0xa5652a4e52a4e52a4e525a52c5a52c5a5285a528a52b2a52b2a52b2a5272a5292a5292a5292a5292,0xa5252a5252a5252a52525b5295b5295a9295a929a5292a5292a5292a5292a5295a5295a5295a5295,0xa4e52a4e52a4e52a4e528bdfa8bdee8bdee8bdeea5252a5252a5252a5252a5292a5292a5292a5292,0xa5252a5252a5252a52528bdef8bdef8bdef8bdefa5252a5252a5252a5252a5292a5292a5292a5292,0xa5252a5252a5252a52528edef8c1ef8c1ef8c1efa52b2a52b2a5272a5272a5295a5295a5295a5293,0xa5252a5252a5252a52528c5ef8c5ef8c5ef8c5efa5292a5292a5292a5292a5294a5294a5294a5294,0xe739ce739ce739ce739ca4a52a4a52a4a52a4a52a5252a5252a5252a5252a5292a5292a5292a5292,0xe739ce739ce739ce739ca5652a4e52a4e52a4e52a52b2a52b2a5272a5272a5295a5295a5295a5293,0xe739ce739ce739ce739ca5252a5252a5252a5252a5292a5292a5292a5292a5294a5294a5294a5294,0xe739ce739ce739ce739ca5652a5652a4e52a4e52a52b2a52b2a52b2a5272a5295a5295a5295a5295,0xe739ce739ce739ce739cbdad6bdad6bdad6bdad6a5252a5252a5252a5252e739ce739ce739ce739c,0xe739ce739ce739ce739cbded6bded6bded6bded6a5292a5292a5292a5292e739ce739ce739ce739c,0xe739ce739ce739ce739cbe6d6be2d6be2d6be2d6a52b2a52b2a5272a5272e739ce739ce739ce739c,0xe739ce739ce739ce739cbe6d6be6d6be2d6be2d6a52b2a52b2a52b2a5272e739ce739ce739ce739c,0xa5652a4e52a4e52a4e528bdfa8bdfa8bdee8bdeea5252a5252a5252a5252a5292a5292a5292a5292,0xa5252a5252a5252a52528edef8edef8c1ef8c1efa52b2a52b2a52b2a5272a5295a5295a5295a5295,0xe739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739c] : Array Nat).getD (q).val 0) 5 a.val)
  final q := (0 : Nat).testBit q.val

private def qc_seen (q : Fin 29) : Fin 29 := Fin.ofNat _ ((#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28] : Array Nat).getD (q).val 0)

private def qa_seen (q : Fin 29) : Fin 16 := Fin.ofNat _ ((#[0,1,2,1,3,3,4,3,5,6,6,7,5,6,8,9,9,10,11,11,12,11,13,14,13,13,8,9,15] : Array Nat).getD (q).val 0)

private def qb_seen (q : Fin 29) : Fin 16 := Fin.ofNat _ ((#[0,1,2,3,2,4,2,5,6,2,7,2,8,9,10,2,11,2,2,11,2,12,2,2,13,14,15,12,2] : Array Nat).getD (q).val 0)

private def ra_seen : Fin 64 → Fin 16 := fun x => Fin.ofNat _ (packed 0xfedcfedcfedcfedcba98ba98ba98ba9876547654765476543210321032103210 4 x.val)

private def rb_seen : Fin 64 → Fin 64 := fun x => Fin.ofNat _ (packed 0xffef7cefae78df6d74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040 6 x.val)

def seen {l : ℕ} (k x y : Tape l) : Prop := old k y ∨ current k x y

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def step_seen (w : List (Fin 64)) : M_seen.final (run M_seen M_seen.start w) = (fun x y => x || y) (M_old.final (run M_old M_old.start (w.map ra_seen))) (M_current.final (run M_current M_current.start (w.map rb_seen))) := combine M_old M_current M_seen R_seen ra_seen rb_seen (fun x y => x || y) qa_seen qb_seen qc_seen (by decide +kernel) (by intro q; fin_cases q <;> decide +kernel) (by intro q; fin_cases q <;> decide +kernel) w

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def seen_spec {l : ℕ} (k x y : Tape l) : accepts M_seen (word (fun pos => (Fin.ofNat 64 (1 * (k pos).val + 4 * (x pos).val + 16 * (y pos).val)))) ↔ seen k x y := by
  have hr0 : ∀ (k : Digit) (x : Digit) (y : Digit), ra_seen ((Fin.ofNat 64 (1 * (k).val + 4 * (x).val + 16 * (y).val))) = (Fin.ofNat 16 (1 * (k).val + 4 * (y).val)) := by decide +kernel
  have hr1 : ∀ (k : Digit) (x : Digit) (y : Digit), rb_seen ((Fin.ofNat 64 (1 * (k).val + 4 * (x).val + 16 * (y).val))) = (Fin.ofNat 64 (1 * (k).val + 4 * (x).val + 16 * (y).val)) := by decide +kernel
  unfold accepts
  rw [step_seen]
  simp only [map_word,hr0,hr1]
  change _ ↔ _
  simp only [seen, Bool.or_eq_true]
  exact or_congr (old_spec k y) (current_spec k x y)

def M_nextPair : Machine (Fin 64) (Fin 5) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x24926124924924925924924924924924a249249249249209,0x249249249249249249249249249249249249249249249249,0x24924924924924928924924924924925124924924924924a,0x2492492492492492c924924924924924924924924924924a,0x249249249249249309249249249249251249249249249249] : Array Nat).getD (q).val 0) 3 a.val)
  final q := (12 : Nat).testBit q.val

private def R_nextPair : Machine (Fin 64) (Fin 11) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x333399a933323433333377873332343333333323666534333333332333321011,0x3333999933333333333377773333333333333333666633333333333333331111,0x3333323333233332333332333323333233333233332333323333323333233332,0x3333333333333333333333333333333333333333333333333333333333333333,0x3333332333323433333333233332343333333323333234333333332333323433,0x3333323333233332333365663323333233333233665633323333323333236665,0x3333333333333333333366663333333333333333666633333333333333336666,0x3333333333333333333377773333333333333333333333333333333333336666,0x3333323333233332333378773323333233333233332333323333323333236665,0x3333333333333333333399993333333333333333666633333333333333333333,0x333332333323333233339a993323333233333233665633323333323333233332] : Array Nat).getD (q).val 0) 4 a.val)
  final q := (0 : Nat).testBit q.val

private def qc_nextPair (q : Fin 11) : Fin 5 := Fin.ofNat _ ((#[0,1,1,1,1,2,1,1,3,1,4] : Array Nat).getD (q).val 0)

private def qa_nextPair (q : Fin 11) : Fin 3 := Fin.ofNat _ ((#[0,1,2,1,0,2,1,1,2,1,2] : Array Nat).getD (q).val 0)

private def qb_nextPair (q : Fin 11) : Fin 5 := Fin.ofNat _ ((#[0,0,1,1,1,2,2,3,3,4,4] : Array Nat).getD (q).val 0)

private def ra_nextPair : Fin 64 → Fin 16 := fun x => Fin.ofNat _ (packed 0xfedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210 4 x.val)

private def rb_nextPair : Fin 64 → Fin 16 := fun x => Fin.ofNat _ (packed 0xffffeeeeddddccccbbbbaaaa9999888877776666555544443333222211110000 4 x.val)

def nextPair {l : ℕ} (k j v : Tape l) : Prop := inc k j ∧ up j v

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def step_nextPair (w : List (Fin 64)) : M_nextPair.final (run M_nextPair M_nextPair.start w) = (fun x y => x && y) (M_inc.final (run M_inc M_inc.start (w.map ra_nextPair))) (M_up.final (run M_up M_up.start (w.map rb_nextPair))) := combine M_inc M_up M_nextPair R_nextPair ra_nextPair rb_nextPair (fun x y => x && y) qa_nextPair qb_nextPair qc_nextPair (by decide +kernel) (by intro q; fin_cases q <;> decide +kernel) (by intro q; fin_cases q <;> decide +kernel) w

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def nextPair_spec {l : ℕ} (k j v : Tape l) : accepts M_nextPair (word (fun pos => (Fin.ofNat 64 (1 * (k pos).val + 4 * (j pos).val + 16 * (v pos).val)))) ↔ nextPair k j v := by
  have hr0 : ∀ (k : Digit) (j : Digit) (v : Digit), ra_nextPair ((Fin.ofNat 64 (1 * (k).val + 4 * (j).val + 16 * (v).val))) = (Fin.ofNat 16 (1 * (k).val + 4 * (j).val)) := by decide +kernel
  have hr1 : ∀ (k : Digit) (j : Digit) (v : Digit), rb_nextPair ((Fin.ofNat 64 (1 * (k).val + 4 * (j).val + 16 * (v).val))) = (Fin.ofNat 16 (1 * (j).val + 4 * (v).val)) := by decide +kernel
  unfold accepts
  rw [step_nextPair]
  simp only [map_word,hr0,hr1]
  change _ ↔ _
  simp only [nextPair, Bool.and_eq_true]
  exact and_congr Iff.rfl Iff.rfl

def M_nextEnd : Machine (Fin 16) (Fin 5) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x26125924a209,0x249249249249,0x24928925124a,0x2492c924924a,0x249309251249] : Array Nat).getD (q).val 0) 3 a.val)
  final q := (12 : Nat).testBit q.val

private def R_nextEnd : Machine (Fin 16) (Fin 6) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x26926124b289,0x249249249249,0x26926124b289,0x2492c925924b,0x24930924924b,0x249349259249] : Array Nat).getD (q).val 0) 3 a.val)
  final q := (0 : Nat).testBit q.val

private def qc_nextEnd (q : Fin 6) : Fin 5 := Fin.ofNat _ ((#[0,1,0,2,3,4] : Array Nat).getD (q).val 0)

private def dr_nextEnd : Fin 64 → Fin 16 := fun x => Fin.ofNat _ (packed 0xfedcfedcfedcfedcba98ba98ba98ba9876547654765476543210321032103210 4 x.val)
private def pu_nextEnd (x : Fin 16) (d : Digit) : Fin 64 := Fin.ofNat _ (packed 0xffef7cbeeb6c7de75c3ce34cefae78aeaa686da6582ca248df6d749e69645d65541c6144cf2c708e28604d24500c2040 6 (x.val+16*d.val))
private def members_nextEnd (q : Fin 6) : Nat := (#[1,2,3,6,10,18] : Array Nat).getD (q).val 0
private def tg_nextEnd (s : Fin 5) (i : Fin 16) : Nat := packed ((#[0x10a42109421084610c42,0x10842108421084210842,0x1084211842108c210846,0x10842128421084210846,0x1084214842108c210842] : Array Nat).getD (s).val 0) 5 i.val
def nextEnd {l : ℕ} (k v : Tape l) : Prop := ∃ j : Tape l, nextPair k j v

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def step_nextEnd {l : ℕ} (f : Fin l → Fin 16) : accepts M_nextEnd (word f) ↔ ∃ d : Tape l, accepts M_nextPair (word (fun i => pu_nextEnd (f i) (d i))) := projected_mask M_nextPair M_nextEnd R_nextEnd dr_nextEnd pu_nextEnd (by decide +kernel) (by decide +kernel) qc_nextEnd members_nextEnd tg_nextEnd (by intro q; fin_cases q <;> decide +kernel) (by decide +kernel) (by intro q; fin_cases q <;> decide +kernel) (by intro q; fin_cases q <;> decide +kernel) (by intro q; fin_cases q <;> decide +kernel) f

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def nextEnd_spec {l : ℕ} (k v : Tape l) : accepts M_nextEnd (word (fun pos => (Fin.ofNat 16 (1 * (k pos).val + 4 * (v pos).val)))) ↔ nextEnd k v := by
  have hr : ∀ (k : Digit) (j : Digit) (v : Digit), pu_nextEnd (Fin.ofNat 16 (1 * (k).val + 4 * (v).val)) j = (Fin.ofNat 64 (1 * (k).val + 4 * (j).val + 16 * (v).val)) := by decide +kernel
  rw [step_nextEnd]
  unfold nextEnd
  apply exists_congr
  intro j
  simp only [hr]
  exact nextPair_spec k j v

def M_liftPair : Machine (Fin 256) (Fin 8) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x24924924924924924924924924924924924924924924924924924927124924924927927924924924924924924924924924927124924924924924924924924d24924d24924924924926124924924925925924924924a24924a249209209209209,0x249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249,0x24924924924924924924924924924924924924924924924924924924924924924934934924924924924924924924924924924924924924924924924924926924926924924924924924924924924928928924924925124925124924a24a24a24a,0x2492492492492492492492492492492492492492492492492492492492492492493c93c92492492492492492492492492492492492492492492492492492492492492492492492492492492492492c92c924924924924924924924a24a24a24a,0x249249249249249249249249249249249249249249249249249249249249249249389389249249249249249249249249249249249249249249249249249269249269249249249249249249249249309309249249251249251249249249249249,0x24924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924934934924924926924926924924d24d24d24d,0x249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249389389249249269249269249249249249249,0x2492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492493c93c924924924924924924924d24d24d24d] : Array Nat).getD (q).val 0) 3 a.val)
  final q := (160 : Nat).testBit q.val

private def R_liftPair : Machine (Fin 256) (Fin 14) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x337333733373337333533353335333533332333233323332393339333933393333733373bbcb337333533353bbdbbbdb333233323332333239333933393339333373bbcb3373337333533353335333533332bbba3332bbba39333933393339331181337333733373116111613353335311143332111433321011101110111011,0x333333333333333333333333333333333333333333333333333333333333333333333333bbbb333333333333bbbbbbbb333333333333333333333333333333333333bbbb3333333333333333333333333333bbbb3333bbbb33333333333333331111333333333333111111113333333311113333111133331111111111111111,0x3333333333333333323332333233323333233323332333233332333233323332333333333333333332333233323332333323332333233323333233323332333233333333333333333233323332333233332333233323332333323332333233323333333333333333323332333233323333233323332333233332333233323332,0x3333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333,0x333333333333333332333233323332333323332333233323333233323332333233333333bbbb333332333233babbbabb332333233323332333323332333233323333bbbb3333333332333233323332333323bbab3323bbab33323332333233321111333333333333141114113233323311413323114133231114111411141114,0x3333333333333333353335333533353333333333333333333332333233323332333333333333333335333533353335333333333333333333333233323332333233333333333333333533353335333533333333333333333333323332333233323333333333333333353335333533353333333333333333333332333233323332,0x333333333333333335333533353335333333333333333333333233323332333233333333bbbb333335333533bdbbbdbb333333333333333333323332333233323333bbbb3333333335333533353335333333bbbb3333bbbb33323332333233321111333333333333161116113533353311113333111133331114111411141114,0x3333333333333333373337333733373333233323332333233333333333333333333333333333333337333733373337333323332333233323333333333333333333333333333333333733373337333733332333233323332333333333333333333333333333333333373337333733373333233323332333233333333333333333,0x333333333333333337333733373337333323332333233323333333333333333333333333bbbb333337333733bcbbbcbb332333233323332333333333333333333333bbbb3333333337333733373337333323bbab3323bbab33333333333333331111333333333333181118113733373311413323114133231111111111111111,0x3373337333733373335333533353335333323332333233323933393339333933337333733373337333533353335333533332333233323332393339333933393333733373337333733353335333533353333233323332333239333933393339333373337333733373335333533353335333323332333233323933393339333933,0x333333333333333332333233323332333323332333233323333233323332333233333333333333333233323332333233332333233323332333323332333233323333333333333333323332333233323333233323332333233332333233323332bbbb333333333333babbbabb32333233bbab3323bbab3323bbbabbbabbbabbba,0x333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333bbbb333333333333bbbbbbbb33333333bbbb3333bbbb3333bbbbbbbbbbbbbbbb,0x333333333333333337333733373337333323332333233323333333333333333333333333333333333733373337333733332333233323332333333333333333333333333333333333373337333733373333233323332333233333333333333333bbbb333333333333bcbbbcbb37333733bbab3323bbab3323bbbbbbbbbbbbbbbb,0x333333333333333335333533353335333333333333333333333233323332333233333333333333333533353335333533333333333333333333323332333233323333333333333333353335333533353333333333333333333332333233323332bbbb333333333333bdbbbdbb35333533bbbb3333bbbb3333bbbabbbabbbabbba] : Array Nat).getD (q).val 0) 4 a.val)
  final q := (0 : Nat).testBit q.val

private def qc_liftPair (q : Fin 14) : Fin 8 := Fin.ofNat _ ((#[0,1,1,1,2,1,3,1,4,1,5,1,6,7] : Array Nat).getD (q).val 0)

private def qa_liftPair (q : Fin 14) : Fin 5 := Fin.ofNat _ ((#[0,1,2,1,2,3,3,4,4,0,2,1,4,3] : Array Nat).getD (q).val 0)

private def qb_liftPair (q : Fin 14) : Fin 3 := Fin.ofNat _ ((#[0,0,1,1,0,1,0,1,0,1,2,2,2,2] : Array Nat).getD (q).val 0)

private def ra_liftPair : Fin 256 → Fin 16 := fun x => Fin.ofNat _ (packed 0xfedcfedcfedcfedcba98ba98ba98ba9876547654765476543210321032103210fedcfedcfedcfedcba98ba98ba98ba9876547654765476543210321032103210fedcfedcfedcfedcba98ba98ba98ba9876547654765476543210321032103210fedcfedcfedcfedcba98ba98ba98ba9876547654765476543210321032103210 4 x.val)

private def rb_liftPair : Fin 256 → Fin 64 := fun x => Fin.ofNat _ (packed 0xfffffffbefbef7df7df3cf3cefbefbebaebae79e79e38e38df7df7db6db6d75d75d34d34cf3cf3cb2cb2c71c71c30c30befbefbaebaeb6db6db2cb2caebaebaaaaaaa69a69a28a289e79e79a69a69659659249248e38e38a28a28618618208207df7df79e79e75d75d71c71c6db6db69a69a6596596186185d75d75965965555555145144d34d34924924514514104103cf3cf38e38e34d34d30c30c2cb2cb28a28a2492492082081c71c71861861451451041040c30c3082082041041000000 6 x.val)

def liftPair {l : ℕ} (k u v i : Tape l) : Prop := nextEnd k v ∧ addbit u v i

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def step_liftPair (w : List (Fin 256)) : M_liftPair.final (run M_liftPair M_liftPair.start w) = (fun x y => x && y) (M_nextEnd.final (run M_nextEnd M_nextEnd.start (w.map ra_liftPair))) (M_addbit.final (run M_addbit M_addbit.start (w.map rb_liftPair))) := combine M_nextEnd M_addbit M_liftPair R_liftPair ra_liftPair rb_liftPair (fun x y => x && y) qa_liftPair qb_liftPair qc_liftPair (by decide +kernel) (by intro q; fin_cases q <;> decide +kernel) (by intro q; fin_cases q <;> decide +kernel) w

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def liftPair_spec {l : ℕ} (k u v i : Tape l) : accepts M_liftPair (word (fun pos => (Fin.ofNat 256 (1 * (k pos).val + 4 * (u pos).val + 16 * (v pos).val + 64 * (i pos).val)))) ↔ liftPair k u v i := by
  have hr0 : ∀ (k : Digit) (u : Digit) (v : Digit) (i : Digit), ra_liftPair ((Fin.ofNat 256 (1 * (k).val + 4 * (u).val + 16 * (v).val + 64 * (i).val))) = (Fin.ofNat 16 (1 * (k).val + 4 * (v).val)) := by decide +kernel
  have hr1 : ∀ (k : Digit) (u : Digit) (v : Digit) (i : Digit), rb_liftPair ((Fin.ofNat 256 (1 * (k).val + 4 * (u).val + 16 * (v).val + 64 * (i).val))) = (Fin.ofNat 64 (1 * (u).val + 4 * (v).val + 16 * (i).val)) := by decide +kernel
  unfold accepts
  rw [step_liftPair]
  simp only [map_word,hr0,hr1]
  change _ ↔ _
  simp only [liftPair, Bool.and_eq_true]
  exact and_congr (nextEnd_spec k v) Iff.rfl

def M_liftbit : Machine (Fin 64) (Fin 7) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x24924924924924924926127124926c24924c21221920a209,0x249249249249249249249249249249249249249249249249,0x24924924924924924930930924926124926129228a25224a,0x2492492492492492493893892492492492492ca2ca24a24a,0x24924924924924924924924924924924924932430c26424c,0x249249249249249249249249249249249249361349261249,0x24924924924924924924924924924924924938c38c24c24c] : Array Nat).getD (q).val 0) 3 a.val)
  final q := (80 : Nat).testBit q.val

private def R_liftbit : Machine (Fin 64) (Fin 10) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x1111111111111111111111111191118111111176111111161253124112131211,0x1111111111111111111111111111111111111111111111111111111111111111,0x1111111111111111111111111191118111111176111111161253124112131211,0x1111111111111111111111111611161111111161111111611333131311331113,0x1111111111111111111111111811181111111111111111111413141311131113,0x1111111111111111111111111911191111111161111111611533151311331113,0x1111111111111111111111111111111111111111111111111666161611661116,0x1111111111111111111111111111111111111111111111111761171111611111,0x1111111111111111111111111111111111111111111111111816181611161116,0x1111111111111111111111111111111111111111111111111966191611661116] : Array Nat).getD (q).val 0) 4 a.val)
  final q := (0 : Nat).testBit q.val

private def qc_liftbit (q : Fin 10) : Fin 7 := Fin.ofNat _ ((#[0,1,0,2,3,2,4,5,6,4] : Array Nat).getD (q).val 0)

private def dr_liftbit : Fin 256 → Fin 64 := fun x => Fin.ofNat _ (packed 0xffef7cefae78df6d74cf2c70ffef7cefae78df6d74cf2c70ffef7cefae78df6d74cf2c70ffef7cefae78df6d74cf2c70beeb6caeaa689e69648e2860beeb6caeaa689e69648e2860beeb6caeaa689e69648e2860beeb6caeaa689e69648e28607de75c6da6585d65544d24507de75c6da6585d65544d24507de75c6da6585d65544d24507de75c6da6585d65544d24503ce34c2ca2481c61440c20403ce34c2ca2481c61440c20403ce34c2ca2481c61440c20403ce34c2ca2481c61440c2040 6 x.val)
private def pu_liftbit (x : Fin 64) (d : Digit) : Fin 256 := Fin.ofNat _ (packed 0xfffefdfcfbfaf9f8f7f6f5f4f3f2f1f0bfbebdbcbbbab9b8b7b6b5b4b3b2b1b07f7e7d7c7b7a797877767574737271703f3e3d3c3b3a39383736353433323130efeeedecebeae9e8e7e6e5e4e3e2e1e0afaeadacabaaa9a8a7a6a5a4a3a2a1a06f6e6d6c6b6a696867666564636261602f2e2d2c2b2a29282726252423222120dfdedddcdbdad9d8d7d6d5d4d3d2d1d09f9e9d9c9b9a999897969594939291905f5e5d5c5b5a595857565554535251501f1e1d1c1b1a19181716151413121110cfcecdcccbcac9c8c7c6c5c4c3c2c1c08f8e8d8c8b8a898887868584838281804f4e4d4c4b4a494847464544434241400f0e0d0c0b0a09080706050403020100 8 (x.val+64*d.val))
private def members_liftbit (q : Fin 10) : Nat := (#[1,2,3,6,10,26,34,66,130,194] : Array Nat).getD (q).val 0
private def tg_liftbit (s : Fin 8) (i : Fin 64) : Nat := packed ((#[0x202020202020202020202020202020202020202020202020202c202020282020202020202024222020202020202022202031a0602030a020203020602030202,0x2020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202,0x2020202020202020202020202020202020202020202020202220202022202020202020202022202020202020202220202060606020602060202060602020206,0x20202020202020202020202020202020202020202020202028202020282020202020202020202020202020202020202020a0206020a02060202020602020206,0x2020202020202020202020202020202020202020202020202420202024202020202020202022202020202020202220202120602021202020202060202020202,0x2020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202222222022202220202222202020222,0x2020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202422202024202020202220202020202,0x2020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202820222028202220202022202020222] : Array Nat).getD (s).val 0) 8 i.val
def liftbit {l : ℕ} (k u i : Tape l) : Prop := ∃ v : Tape l, liftPair k u v i

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def step_liftbit {l : ℕ} (f : Fin l → Fin 64) : accepts M_liftbit (word f) ↔ ∃ d : Tape l, accepts M_liftPair (word (fun i => pu_liftbit (f i) (d i))) := projected_mask M_liftPair M_liftbit R_liftbit dr_liftbit pu_liftbit (by decide +kernel) (by decide +kernel) qc_liftbit members_liftbit tg_liftbit (by intro q; fin_cases q <;> decide +kernel) (by decide +kernel) (by intro q; fin_cases q <;> decide +kernel) (by intro q; fin_cases q <;> decide +kernel) (by intro q; fin_cases q <;> decide +kernel) f

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def liftbit_spec {l : ℕ} (k u i : Tape l) : accepts M_liftbit (word (fun pos => (Fin.ofNat 64 (1 * (k pos).val + 4 * (u pos).val + 16 * (i pos).val)))) ↔ liftbit k u i := by
  have hr : ∀ (k : Digit) (u : Digit) (v : Digit) (i : Digit), pu_liftbit (Fin.ofNat 64 (1 * (k).val + 4 * (u).val + 16 * (i).val)) v = (Fin.ofNat 256 (1 * (k).val + 4 * (u).val + 16 * (v).val + 64 * (i).val)) := by decide +kernel
  rw [step_liftbit]
  unfold liftbit
  apply exists_congr
  intro v
  simp only [hr]
  exact liftPair_spec k u v i

def M_remPair : Machine (Fin 256) (Fin 9) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x1111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111171117111111111111111151111111111111111111111111611111116111111111111111111111111151111111511111411141114111411111113111111131111111111112111211111111111111110,0x1111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111,0x1111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111171117111111111111111171111111111111111111111111711111117111111111111111111111111171111111711111111111111111111111112111111121111111111112111211111111111111112,0x1111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111171111111111111111111111111611111116111111111111111111111111171111111711111111111111111111111113111111131111111111111111111111111111111112,0x1111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111171117111111111111111111111111111111111111111111811111118111111111111111111111111111111111111111111111111111111111114111111141111111111112111211111111111111111,0x1111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111811181118111811161116111611161111711171117111711115111511151115,0x1111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111161116111611161111111111111111111117111711171117,0x1111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111171117111711171111711171117111711117111711171117,0x1111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111181118111811181111711171117111711111111111111111] : Array Nat).getD (q).val 0) 4 a.val)
  final q := (224 : Nat).testBit q.val

private def R_remPair : Machine (Fin 256) (Fin 15) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x3c333c333c333c333733373337333733335333533353335333323332333233323c333c333c333c333733373337333733aadaaada335333533332aaa9333233323c333c333c333c33abaa3733abaa37333353335333533353aaa93332aaa933321811181118111811373316113733161133533353114111413332333233321110,0x333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333aaaaaaaa333333333333aaaa333333333333333333333333aaaa3333aaaa33333333333333333333aaaa3333aaaa33331111111111111111333311113333111133333333111111113333333333331111,0x3c333c333c333c333733373337333733335333533353335333323332333233323c333c333c333c333733373337333733335333533353335333323332333233323c333c333c333c333733373337333733335333533353335333323332333233323c333c333c333c33373337333733373333533353335333533332333233323332,0x3333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333,0x333333333333333335333533353335333353335333533353333533353335333533333333333333333533353335333533aadaaada335333533335aaad333533353333333333333333adaa3533adaa35333353335333533353aaad3335aaad33351111111111111111353314113533141133533353114111413335333533351114,0x3333333333333333353335333533353333533353335333533335333533353335333333333333333335333533353335333353335333533353333533353335333533333333333333333533353335333533335333533353335333353335333533353333333333333333353335333533353333533353335333533335333533353335,0x333333333333333337333733373337333333333333333333333533353335333533333333333333333733373337333733aaaaaaaa333333333335aaad333533353333333333333333abaa3733abaa37333333333333333333aaad3335aaad33351111111111111111373316113733161133333333111111113335333533351114,0x3333333333333333373337333733373333333333333333333335333533353335333333333333333337333733373337333333333333333333333533353335333533333333333333333733373337333733333333333333333333353335333533353333333333333333373337333733373333333333333333333335333533353335,0x33333333333333333c333c333c333c333353335333533353333333333333333333333333333333333c333c333c333c33aadaaada335333533333aaaa333333333333333333333333aeaa3c33aeaa3c333353335333533353aaaa3333aaaa333311111111111111113c3318113c33181133533353114111413333333333331111,0x3c333c333c333c333733373337333733335333533353335333323332333233323c333c333c333c333733373337333733335333533353335333323332333233323c333c333c333c33373337333733373333533353335333533332333233323332aeaaaeaaaeaaaeaaabaaabaaabaaabaaaadaaadaaadaaadaaaa9aaa9aaa9aaa9,0x333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x333333333333333337333733373337333333333333333333333533353335333533333333333333333733373337333733333333333333333333353335333533353333333333333333373337333733373333333333333333333335333533353335aaaaaaaaaaaaaaaaabaaabaaabaaabaaaaaaaaaaaaaaaaaaaaadaaadaaadaaad,0x33333333333333333c333c333c333c333353335333533353333333333333333333333333333333333c333c333c333c333353335333533353333333333333333333333333333333333c333c333c333c333353335333533353333333333333333333333333333333333c333c333c333c3333533353335333533333333333333333,0x333333333333333335333533353335333353335333533353333533353335333533333333333333333533353335333533335333533353335333353335333533353333333333333333353335333533353333533353335333533335333533353335aaaaaaaaaaaaaaaaadaaadaaadaaadaaaadaaadaaadaaadaaaadaaadaaadaaad,0x33333333333333333c333c333c333c333353335333533353333333333333333333333333333333333c333c333c333c333353335333533353333333333333333333333333333333333c333c333c333c3333533353335333533333333333333333aaaaaaaaaaaaaaaaaeaaaeaaaeaaaeaaaadaaadaaadaaadaaaaaaaaaaaaaaaaa] : Array Nat).getD (q).val 0) 4 a.val)
  final q := (0 : Nat).testBit q.val

private def qc_remPair (q : Fin 15) : Fin 9 := Fin.ofNat _ ((#[0,1,1,1,2,1,3,1,4,5,1,6,1,7,8] : Array Nat).getD (q).val 0)

private def qa_remPair (q : Fin 15) : Fin 5 := Fin.ofNat _ ((#[0,1,0,1,2,2,3,3,4,0,1,3,4,2,4] : Array Nat).getD (q).val 0)

private def qb_remPair (q : Fin 15) : Fin 3 := Fin.ofNat _ ((#[0,0,1,1,0,1,0,1,0,2,2,2,1,2,2] : Array Nat).getD (q).val 0)

private def ra_remPair : Fin 256 → Fin 16 := fun x => Fin.ofNat _ (packed 0xfedcfedcfedcfedcba98ba98ba98ba9876547654765476543210321032103210fedcfedcfedcfedcba98ba98ba98ba9876547654765476543210321032103210fedcfedcfedcfedcba98ba98ba98ba9876547654765476543210321032103210fedcfedcfedcfedcba98ba98ba98ba9876547654765476543210321032103210 4 x.val)

private def rb_remPair : Fin 256 → Fin 64 := fun x => Fin.ofNat _ (packed 0xfffffffbefbef7df7df3cf3cefbefbebaebae79e79e38e38df7df7db6db6d75d75d34d34cf3cf3cb2cb2c71c71c30c30befbefbaebaeb6db6db2cb2caebaebaaaaaaa69a69a28a289e79e79a69a69659659249248e38e38a28a28618618208207df7df79e79e75d75d71c71c6db6db69a69a6596596186185d75d75965965555555145144d34d34924924514514104103cf3cf38e38e34d34d30c30c2cb2cb28a28a2492492082081c71c71861861451451041040c30c3082082041041000000 6 x.val)

def remPair {l : ℕ} (k x v i : Tape l) : Prop := up k v ∧ rem x v i

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def step_remPair (w : List (Fin 256)) : M_remPair.final (run M_remPair M_remPair.start w) = (fun x y => x && y) (M_up.final (run M_up M_up.start (w.map ra_remPair))) (M_rem.final (run M_rem M_rem.start (w.map rb_remPair))) := combine M_up M_rem M_remPair R_remPair ra_remPair rb_remPair (fun x y => x && y) qa_remPair qb_remPair qc_remPair (by decide +kernel) (by intro q; fin_cases q <;> decide +kernel) (by intro q; fin_cases q <;> decide +kernel) w

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def remPair_spec {l : ℕ} (k x v i : Tape l) : accepts M_remPair (word (fun pos => (Fin.ofNat 256 (1 * (k pos).val + 4 * (x pos).val + 16 * (v pos).val + 64 * (i pos).val)))) ↔ remPair k x v i := by
  have hr0 : ∀ (k : Digit) (x : Digit) (v : Digit) (i : Digit), ra_remPair ((Fin.ofNat 256 (1 * (k).val + 4 * (x).val + 16 * (v).val + 64 * (i).val))) = (Fin.ofNat 16 (1 * (k).val + 4 * (v).val)) := by decide +kernel
  have hr1 : ∀ (k : Digit) (x : Digit) (v : Digit) (i : Digit), rb_remPair ((Fin.ofNat 256 (1 * (k).val + 4 * (x).val + 16 * (v).val + 64 * (i).val))) = (Fin.ofNat 64 (1 * (x).val + 4 * (v).val + 16 * (i).val)) := by decide +kernel
  unfold accepts
  rw [step_remPair]
  simp only [map_word,hr0,hr1]
  change _ ↔ _
  simp only [remPair, Bool.and_eq_true]
  exact and_congr Iff.rfl Iff.rfl

def M_rembit : Machine (Fin 64) (Fin 7) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x4924924924924a24a44924925544925544924d24524ca448,0x4924924924924a24a449249251449251449249245248a449,0x492492492492492492492492492492492492492492492492,0x4924924924924a24a24924925924925924924924d248a4ca,0x492492492492492492492492492492492492524524524524,0x492492492492492492492492492492492492554554554554,0x4924924924924924924924924924924924925a25a25a25a2] : Array Nat).getD (q).val 0) 3 a.val)
  final q := (48 : Nat).testBit q.val

private def R_rembit : Machine (Fin 64) (Fin 11) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x4444444444444444448444864444444447464444474644444544434445244321,0x4444444444444444448444864444444447464444474644444544434445244321,0x4444444444444444448444884444444448484444484844444444424444244222,0x4444444444444444448444884444444449484444494844444444434444244322,0x4444444444444444444444444444444444444444444444444444444444444444,0x444444444444444444844484444444444a4444444a4444444444454444244524,0x4444444444444444444444444444444444444444444444444986498649864986,0x4444444444444444444444444444444444444444444444444748474847484748,0x4444444444444444444444444444444444444444444444444888488848884888,0x4444444444444444444444444444444444444444444444444988498849884988,0x4444444444444444444444444444444444444444444444444a844a844a844a84] : Array Nat).getD (q).val 0) 4 a.val)
  final q := (0 : Nat).testBit q.val

private def qc_rembit (q : Fin 11) : Fin 7 := Fin.ofNat _ ((#[0,0,1,1,2,3,4,5,4,4,6] : Array Nat).getD (q).val 0)

private def dr_rembit : Fin 256 → Fin 64 := fun x => Fin.ofNat _ (packed 0xffef7cefae78df6d74cf2c70ffef7cefae78df6d74cf2c70ffef7cefae78df6d74cf2c70ffef7cefae78df6d74cf2c70beeb6caeaa689e69648e2860beeb6caeaa689e69648e2860beeb6caeaa689e69648e2860beeb6caeaa689e69648e28607de75c6da6585d65544d24507de75c6da6585d65544d24507de75c6da6585d65544d24507de75c6da6585d65544d24503ce34c2ca2481c61440c20403ce34c2ca2481c61440c20403ce34c2ca2481c61440c20403ce34c2ca2481c61440c2040 6 x.val)
private def pu_rembit (x : Fin 64) (d : Digit) : Fin 256 := Fin.ofNat _ (packed 0xfffefdfcfbfaf9f8f7f6f5f4f3f2f1f0bfbebdbcbbbab9b8b7b6b5b4b3b2b1b07f7e7d7c7b7a797877767574737271703f3e3d3c3b3a39383736353433323130efeeedecebeae9e8e7e6e5e4e3e2e1e0afaeadacabaaa9a8a7a6a5a4a3a2a1a06f6e6d6c6b6a696867666564636261602f2e2d2c2b2a29282726252423222120dfdedddcdbdad9d8d7d6d5d4d3d2d1d09f9e9d9c9b9a999897969594939291905f5e5d5c5b5a595857565554535251501f1e1d1c1b1a19181716151413121110cfcecdcccbcac9c8c7c6c5c4c3c2c1c08f8e8d8c8b8a898887868584838281804f4e4d4c4b4a494847464544434241400f0e0d0c0b0a09080706050403020100 8 (x.val+64*d.val))
private def members_rembit (q : Fin 11) : Nat := (#[1,3,6,26,2,18,34,66,130,322,258] : Array Nat).getD (q).val 0
private def tg_rembit (s : Fin 9) (i : Fin 64) : Nat := packed ((#[0x10080402010080402010080402010080402010090402010090422010080402010080402011080422010080402011080422010080402010480402010680402010480c02010680c03,0x10080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402,0x10080402010080402010080402010080402010090402010090482010080402010080402012080482010080402012080482010080402010080402010180402010080c02010180c06,0x10080402010080402010080402010080402010080402010080482010080402010080402011080482010080402011080482010080402010080402010280402010080402010280406,0x10080402010080402010080402010080402010090402010090402010080402010080402014080402010080402014080402010080402010080402010480402010080c02010480c02,0x10080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402015090422015090422015090422015090422,0x10080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402011080482011080482011080482011080482,0x10080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402012090482012090482012090482012090482,0x10080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402014090402014090402014090402014090402] : Array Nat).getD (s).val 0) 9 i.val
def rembit {l : ℕ} (k x i : Tape l) : Prop := ∃ v : Tape l, remPair k x v i

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def step_rembit {l : ℕ} (f : Fin l → Fin 64) : accepts M_rembit (word f) ↔ ∃ d : Tape l, accepts M_remPair (word (fun i => pu_rembit (f i) (d i))) := projected_mask M_remPair M_rembit R_rembit dr_rembit pu_rembit (by decide +kernel) (by decide +kernel) qc_rembit members_rembit tg_rembit (by intro q; fin_cases q <;> decide +kernel) (by decide +kernel) (by intro q; fin_cases q <;> decide +kernel) (by intro q; fin_cases q <;> decide +kernel) (by intro q; fin_cases q <;> decide +kernel) f

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rembit_spec {l : ℕ} (k x i : Tape l) : accepts M_rembit (word (fun pos => (Fin.ofNat 64 (1 * (k pos).val + 4 * (x pos).val + 16 * (i pos).val)))) ↔ rembit k x i := by
  have hr : ∀ (k : Digit) (x : Digit) (v : Digit) (i : Digit), pu_rembit (Fin.ofNat 64 (1 * (k).val + 4 * (x).val + 16 * (i).val)) v = (Fin.ofNat 256 (1 * (k).val + 4 * (x).val + 16 * (v).val + 64 * (i).val)) := by decide +kernel
  rw [step_rembit]
  unfold rembit
  apply exists_congr
  intro v
  simp only [hr]
  exact remPair_spec k x v i

def M_hasdiff : Machine (Fin 16) (Fin 3) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x16051100,0x6a5a6655,0xaaaaaaaa] : Array Nat).getD (q).val 0) 2 a.val)
  final q := (2 : Nat).testBit q.val

def hasdiff {l : ℕ} (u v : Tape l) : Prop := accepts M_hasdiff (word (fun pos => (Fin.ofNat 16 (1 * (u pos).val + 4 * (v pos).val))))

def M_upTogether : Machine (Fin 64) (Fin 8) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x24924927124924924926924924924924924c2c9289249249,0x249249249249249249249249249249249249249249249249,0x24924924924924924924924924924924924f249289249249,0x2492492712492492492692492492492492492492c9249249,0x24924924924938934924924924924927924924924924924c,0x24924924924924934924924924924924924924924924924f,0x249249249249249389249249249249279249249249249249,0x2492492492492493c924924924924927924924924924924f] : Array Nat).getD (q).val 0) 3 a.val)
  final q := (176 : Nat).testBit q.val

private def R_upTogether : Machine (Fin 64) (Fin 18) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x129a2125a2109c2109a11296212562109821096112848124481088810847118421144210c8210c41,0x12842124421088210841128421244210882108411284212442108821084112842124421088210841,0x10842108421084210842108421084210842108421084210842108421084210842108421084210842,0x109a2109a2109a2109a2109621096210962109621084810848108481084810c4210c4210c4210c42,0x10842110421088210844108421104210882108441084211042108821084410842110421088210844,0x109a2125a2109a2109a4109621256210962109641084812448108481084f10c421144210c4210c44,0x109a2129a2109c2109a2109621296210982109621084812848108881084810c421184210c8210c42,0x12842124421088210841144421404212082120411290212502109e21090112848124481088810847,0x10842108421084210842120421204212042120421090210902109021090210848108481084810848,0x10842124421084210844108421244210842108441084212442108421084410842124421084210844,0x10842128421088210842108421284210882108421084212842108821084210842128421088210842,0x1084210842108421084212c4212c4212c4212c421084210842108421084210848108481084810848,0x1084211042108821084412c421304212c8212c44108421104210882108441084811048108881084f,0x10842108421084210842134421344213442134421090210902109021090210842108421084210842,0x10842110421088210844134421384213482134441090211102109e21090410842110421088210844,0x108421104210882108441204213c4212082120441090211102109e2109041084811048108881084f,0x1084212442108421084412042140421204212044109021250210902109041084812448108481084f,0x10842128421088210842120421444212082120421090212902109e21090210848128481088810848] : Array Nat).getD (q).val 0) 5 a.val)
  final q := (0 : Nat).testBit q.val

private def qc_upTogether (q : Fin 18) : Fin 8 := Fin.ofNat _ ((#[0,1,1,1,1,2,3,4,1,1,1,1,5,1,6,7,5,6] : Array Nat).getD (q).val 0)

private def qa_upTogether (q : Fin 18) : Fin 5 := Fin.ofNat _ ((#[0,0,1,1,2,3,4,0,1,3,4,1,2,1,2,2,3,4] : Array Nat).getD (q).val 0)

private def qb_upTogether (q : Fin 18) : Fin 5 := Fin.ofNat _ ((#[0,1,1,0,1,0,0,2,2,1,1,3,3,4,4,2,2,2] : Array Nat).getD (q).val 0)

private def ra_upTogether : Fin 64 → Fin 16 := fun x => Fin.ofNat _ (packed 0xfedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210 4 x.val)

private def rb_upTogether : Fin 64 → Fin 16 := fun x => Fin.ofNat _ (packed 0xfedcfedcfedcfedcba98ba98ba98ba9876547654765476543210321032103210 4 x.val)

def upTogether {l : ℕ} (k u v : Tape l) : Prop := up k u ∧ nextEnd k v

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def step_upTogether (w : List (Fin 64)) : M_upTogether.final (run M_upTogether M_upTogether.start w) = (fun x y => x && y) (M_up.final (run M_up M_up.start (w.map ra_upTogether))) (M_nextEnd.final (run M_nextEnd M_nextEnd.start (w.map rb_upTogether))) := combine M_up M_nextEnd M_upTogether R_upTogether ra_upTogether rb_upTogether (fun x y => x && y) qa_upTogether qb_upTogether qc_upTogether (by decide +kernel) (by intro q; fin_cases q <;> decide +kernel) (by intro q; fin_cases q <;> decide +kernel) w

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def upTogether_spec {l : ℕ} (k u v : Tape l) : accepts M_upTogether (word (fun pos => (Fin.ofNat 64 (1 * (k pos).val + 4 * (u pos).val + 16 * (v pos).val)))) ↔ upTogether k u v := by
  have hr0 : ∀ (k : Digit) (u : Digit) (v : Digit), ra_upTogether ((Fin.ofNat 64 (1 * (k).val + 4 * (u).val + 16 * (v).val))) = (Fin.ofNat 16 (1 * (k).val + 4 * (u).val)) := by decide +kernel
  have hr1 : ∀ (k : Digit) (u : Digit) (v : Digit), rb_upTogether ((Fin.ofNat 64 (1 * (k).val + 4 * (u).val + 16 * (v).val))) = (Fin.ofNat 16 (1 * (k).val + 4 * (v).val)) := by decide +kernel
  unfold accepts
  rw [step_upTogether]
  simp only [map_word,hr0,hr1]
  change _ ↔ _
  simp only [upTogether, Bool.and_eq_true]
  exact and_congr Iff.rfl (nextEnd_spec k v)

end Karttunen.Cert

-- Bits2
namespace Karttunen.Cert
open Karttunen.Automata
def M_checkNew : Machine (Fin 64) (Fin 1) where
  start := 0
  next _q a := Fin.ofNat _ (packed (0) 1 a.val)
  final q := (1 : Nat).testBit q.val

private def R_checkNew : Machine (Fin 64) (Fin 10) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x1111555555857777111111115565555511115555111155541311121111111111,0x1111555555557777111111115555555511115555111155551111111111111111,0x1111555555557777111111115555555511115555111155591111121111111111,0x1111555555857777111111115565555511115555111155551111131111111111,0x5555777777777777585556557777777755557777559577775555555555555554,0x5555777777777777555555557777777755557777555577775555555555555555,0x5555777777777777555556557777777755557777555577775555555555555559,0x7777777777777777777777777777777777777777777777777777777777777777,0x5555777777777777555558557777777755557777559577775555555555555555,0x5555777777777777555559557777777755557777559577775555555555555559] : Array Nat).getD (q).val 0) 4 a.val)
  final q := (0 : Nat).testBit q.val

private def qc_checkNew (_q : Fin 10) : Fin 1 := Fin.ofNat _ (0)

private def qa_checkNew (q : Fin 10) : Fin 8 := Fin.ofNat _ ((#[0,1,2,3,4,1,5,1,6,7] : Array Nat).getD (q).val 0)

private def qb_checkNew (q : Fin 10) : Fin 3 := Fin.ofNat _ ((#[0,0,0,0,1,1,1,2,1,1] : Array Nat).getD (q).val 0)

private def ra_checkNew : Fin 64 → Fin 64 := fun x => Fin.ofNat _ (packed 0xffef7cefae78df6d74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040 6 x.val)

private def rb_checkNew : Fin 64 → Fin 16 := fun x => Fin.ofNat _ (packed 0xffffeeeeddddccccbbbbaaaa9999888877776666555544443333222211110000 4 x.val)

def checkNew {l : ℕ} (k u v : Tape l) : Prop := upTogether k u v → hasdiff u v

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def step_checkNew (w : List (Fin 64)) : M_checkNew.final (run M_checkNew M_checkNew.start w) = (fun x y => !x || y) (M_upTogether.final (run M_upTogether M_upTogether.start (w.map ra_checkNew))) (M_hasdiff.final (run M_hasdiff M_hasdiff.start (w.map rb_checkNew))) := combine M_upTogether M_hasdiff M_checkNew R_checkNew ra_checkNew rb_checkNew (fun x y => !x || y) qa_checkNew qb_checkNew qc_checkNew (by decide +kernel) (by intro q; fin_cases q <;> decide +kernel) (by intro q; fin_cases q <;> decide +kernel) w

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkNew_spec {l : ℕ} (k u v : Tape l) : accepts M_checkNew (word (fun pos => (Fin.ofNat 64 (1 * (k pos).val + 4 * (u pos).val + 16 * (v pos).val)))) ↔ checkNew k u v := by
  have hr0 : ∀ (k : Digit) (u : Digit) (v : Digit), ra_checkNew ((Fin.ofNat 64 (1 * (k).val + 4 * (u).val + 16 * (v).val))) = (Fin.ofNat 64 (1 * (k).val + 4 * (u).val + 16 * (v).val)) := by decide +kernel
  have hr1 : ∀ (k : Digit) (u : Digit) (v : Digit), rb_checkNew ((Fin.ofNat 64 (1 * (k).val + 4 * (u).val + 16 * (v).val))) = (Fin.ofNat 16 (1 * (u).val + 4 * (v).val)) := by decide +kernel
  unfold accepts
  rw [step_checkNew]
  simp only [map_word,hr0,hr1]
  change _ ↔ _
  simp only [checkNew, boolImp]
  exact imp_congr (upTogether_spec k u v) Iff.rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkNew_all {l : ℕ} (k u v : Tape l) : checkNew k u v := (checkNew_spec k u v).1 (by unfold accepts; exact (by decide +kernel : ∀ q, M_checkNew.final q = true) _)
def M_sameMask : Machine (Fin 64) (Fin 9) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x2222272222222226222225222222222422222222223222222222222222222221,0x2222272222222222222225222222222422222222227222222222222222222221,0x2222222222222222222222222222222222222222222222222222222222222222,0x2222282222222222222227222222222222222222227222222222222222222223,0x2222272222222222222222222222222422222222227222222222222222222222,0x2222222222222222222225222222222222222222222222222222222222222227,0x2222272222222222222222222222222622222222222222222222222222222222,0x2222222222222222222227222222222222222222227222222222222222222227,0x2222222222222222222228222222222222222222227222222222222222222222] : Array Nat).getD (q).val 0) 4 a.val)
  final q := (171 : Nat).testBit q.val

private def R_sameMask : Machine (Fin 64) (Fin 27) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x25093b5ed5250938ca302308b73dcd2308b4a928210a4210a4318e6210a421083210832108310841,0x25084b5ed625084250842308b73dcd2308b4a9282128421284b5af62128421083210832108310841,0x21084b5ad6210842108421084739ce210844a5292108421084b5ad62108421084210842108410842,0x250842508425084250842308b2308b2308b2308b2128421284212842128421083210832108321083,0x21084210842108421084210842108421084210842108421084210842108421084210842108421084,0x26084260842608426084250842508425084250842128421284212842128421085210852108521085,0x21084ce739210842108421084b5ad621084210842108421084b5ad621084210842108421084318c6,0x26084ceb39260842608425084b5ed625084250842128421284b5af621284210852108521085318c7,0x25084b5ed625084250842108b2108b2108b4a5282128421284b5af62128421084210842108421084,0x21084b5ad621084210842108421084210844a5292108421084b5ad62108421084210842108421084,0x21084b5ad621084210842308423084230844a9292108421084b5ad62108421094210942109421094,0x250842508425084250842108b2108b2108b2108b2128421284212842128421084210842108421084,0x21084210842108421084230842308423084230842108421084210842108421094210942109421094,0x250842508425084250842108b739cd2108b2108b21284212842128421284210842108421084b5ad6,0x2108421084210842108421084739ce210842108421084210842108421084210842108421084b5ad6,0x210842108421084210842308473dce230842308421084210842108421084210942109421094b5ad7,0x25084b5ed625084250842109321093210938c6302108421084210842108421084210842108421084,0x21084b5ad621084210842108421084210848c6312108421084210842108421084210842108421084,0x21084b5ad621084210842508425084250848ca312128421284212842128421094210942109421094,0x25084250842508425084210932109321093210932108421084210842108421084210842108421084,0x21084210842108421084250842508425084250842128421284212842128421094210942109421094,0x2508425084250842508421093b5ad521093210932108421084b5ad621084210842108421084b5ad6,0x2108421084210842108421084b5ad621084210842108421084b5ad621084210842108421084b5ad6,0x2108421084210842108425084b5ed625084250842128421284b5af621284210942109421094b5ad7,0x21084210842108421084260842608426084260842128421284212842128421084210842108421084,0x2108421084210842108421084ce73921084210842108421084b5ad62108421084210842108421084,0x2108421084210842108426084ceb3926084260842128421284b5af62128421084210842108421084] : Array Nat).getD (q).val 0) 5 a.val)
  final q := (0 : Nat).testBit q.val

private def qc_sameMask (q : Fin 27) : Fin 9 := Fin.ofNat _ ((#[0,1,2,2,2,2,2,3,4,2,2,2,2,2,2,5,6,2,2,2,2,2,2,7,2,2,8] : Array Nat).getD (q).val 0)

private def qa_sameMask (q : Fin 27) : Fin 9 := Fin.ofNat _ ((#[0,1,2,1,2,3,2,3,4,2,5,4,5,4,2,5,6,2,7,6,7,6,2,7,8,2,8] : Array Nat).getD (q).val 0)

private def qb_sameMask (q : Fin 27) : Fin 9 := Fin.ofNat _ ((#[0,1,1,2,2,2,3,3,4,4,4,2,2,5,5,5,6,6,6,2,2,7,7,7,2,8,8] : Array Nat).getD (q).val 0)

private def ra_sameMask : Fin 64 → Fin 16 := fun x => Fin.ofNat _ (packed 0xfedcfedcfedcfedcba98ba98ba98ba9876547654765476543210321032103210 4 x.val)

private def rb_sameMask : Fin 64 → Fin 16 := fun x => Fin.ofNat _ (packed 0xffffeeeeddddccccbbbbaaaa9999888877776666555544443333222211110000 4 x.val)

def sameMask {l : ℕ} (k j x : Tape l) : Prop := block k x ∧ block j x

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def step_sameMask (w : List (Fin 64)) : M_sameMask.final (run M_sameMask M_sameMask.start w) = (fun x y => x && y) (M_block.final (run M_block M_block.start (w.map ra_sameMask))) (M_block.final (run M_block M_block.start (w.map rb_sameMask))) := combine M_block M_block M_sameMask R_sameMask ra_sameMask rb_sameMask (fun x y => x && y) qa_sameMask qb_sameMask qc_sameMask (by decide +kernel) (by intro q; fin_cases q <;> decide +kernel) (by intro q; fin_cases q <;> decide +kernel) w

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def sameMask_spec {l : ℕ} (k j x : Tape l) : accepts M_sameMask (word (fun pos => (Fin.ofNat 64 (1 * (k pos).val + 4 * (j pos).val + 16 * (x pos).val)))) ↔ sameMask k j x := by
  have hr0 : ∀ (k : Digit) (j : Digit) (x : Digit), ra_sameMask ((Fin.ofNat 64 (1 * (k).val + 4 * (j).val + 16 * (x).val))) = (Fin.ofNat 16 (1 * (k).val + 4 * (x).val)) := by decide +kernel
  have hr1 : ∀ (k : Digit) (j : Digit) (x : Digit), rb_sameMask ((Fin.ofNat 64 (1 * (k).val + 4 * (j).val + 16 * (x).val))) = (Fin.ofNat 16 (1 * (j).val + 4 * (x).val)) := by decide +kernel
  unfold accepts
  rw [step_sameMask]
  simp only [map_word,hr0,hr1]
  change _ ↔ _
  simp only [sameMask, Bool.and_eq_true]
  exact and_congr (block_spec k x) (block_spec j x)

def M_eq : Machine (Fin 16) (Fin 2) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[31710,65535] : Array Nat).getD (q).val 0) 1 a.val)
  final q := (1 : Nat).testBit q.val

def eq {l : ℕ} (k j : Tape l) : Prop := accepts M_eq (word (fun pos => (Fin.ofNat 16 (1 * (k pos).val + 4 * (j pos).val))))

def M_checkDisjoint : Machine (Fin 64) (Fin 1) where
  start := 0
  next _q a := Fin.ofNat _ (packed (0) 1 a.val)
  final q := (1 : Nat).testBit q.val

private def R_checkDisjoint : Machine (Fin 64) (Fin 10) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x3222282222322227322226222232222532222322224222233222232222322221,0x3222282222322223322226222232222532222322228222233222232222322221,0x2222222222222222222222222222222222222222222222222222222222222222,0x3222232222322223322223222232222332222322223222233222232222322223,0x3222292222322223322228222232222332222322228222233222232222322224,0x3222282222322223322223222232222532222322228222233222232222322223,0x3222232222322223322226222232222332222322223222233222232222322228,0x3222282222322223322223222232222732222322223222233222232222322223,0x3222232222322223322228222232222332222322228222233222232222322228,0x3222232222322223322229222232222332222322228222233222232222322223] : Array Nat).getD (q).val 0) 4 a.val)
  final q := (0 : Nat).testBit q.val

private def qc_checkDisjoint (_q : Fin 10) : Fin 1 := Fin.ofNat _ (0)

private def qa_checkDisjoint (q : Fin 10) : Fin 9 := Fin.ofNat _ ((#[0,1,2,2,3,4,5,6,7,8] : Array Nat).getD (q).val 0)

private def qb_checkDisjoint (q : Fin 10) : Fin 2 := Fin.ofNat _ ((#[0,0,1,0,0,0,0,0,0,0] : Array Nat).getD (q).val 0)

private def ra_checkDisjoint : Fin 64 → Fin 64 := fun x => Fin.ofNat _ (packed 0xffef7cefae78df6d74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040 6 x.val)

private def rb_checkDisjoint : Fin 64 → Fin 16 := fun x => Fin.ofNat _ (packed 0xfedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210 4 x.val)

def checkDisjoint {l : ℕ} (k j x : Tape l) : Prop := sameMask k j x → eq k j

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def step_checkDisjoint (w : List (Fin 64)) : M_checkDisjoint.final (run M_checkDisjoint M_checkDisjoint.start w) = (fun x y => !x || y) (M_sameMask.final (run M_sameMask M_sameMask.start (w.map ra_checkDisjoint))) (M_eq.final (run M_eq M_eq.start (w.map rb_checkDisjoint))) := combine M_sameMask M_eq M_checkDisjoint R_checkDisjoint ra_checkDisjoint rb_checkDisjoint (fun x y => !x || y) qa_checkDisjoint qb_checkDisjoint qc_checkDisjoint (by decide +kernel) (by intro q; fin_cases q <;> decide +kernel) (by intro q; fin_cases q <;> decide +kernel) w

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkDisjoint_spec {l : ℕ} (k j x : Tape l) : accepts M_checkDisjoint (word (fun pos => (Fin.ofNat 64 (1 * (k pos).val + 4 * (j pos).val + 16 * (x pos).val)))) ↔ checkDisjoint k j x := by
  have hr0 : ∀ (k : Digit) (j : Digit) (x : Digit), ra_checkDisjoint ((Fin.ofNat 64 (1 * (k).val + 4 * (j).val + 16 * (x).val))) = (Fin.ofNat 64 (1 * (k).val + 4 * (j).val + 16 * (x).val)) := by decide +kernel
  have hr1 : ∀ (k : Digit) (j : Digit) (x : Digit), rb_checkDisjoint ((Fin.ofNat 64 (1 * (k).val + 4 * (j).val + 16 * (x).val))) = (Fin.ofNat 16 (1 * (k).val + 4 * (j).val)) := by decide +kernel
  unfold accepts
  rw [step_checkDisjoint]
  simp only [map_word,hr0,hr1]
  change _ ↔ _
  simp only [checkDisjoint, boolImp]
  exact imp_congr (sameMask_spec k j x) Iff.rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkDisjoint_all {l : ℕ} (k j x : Tape l) : checkDisjoint k j x := (checkDisjoint_spec k j x).1 (by unfold accepts; exact (by decide +kernel : ∀ q, M_checkDisjoint.final q = true) _)
def M_upSub : Machine (Fin 64) (Fin 5) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x3092492492493092c92492493092492512493092c9251248,0x249249249249249249249249249249249249249249249249,0x24924924924924928924924924924925124924928925124a,0x2492492492492492c92492492492492492492492c924924a,0x249249249249249309249249249249251249249309251249] : Array Nat).getD (q).val 0) 3 a.val)
  final q := (13 : Nat).testBit q.val

private def R_upSub : Machine (Fin 64) (Fin 10) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x1411676666866665141113116686666514116766112166651411131111211110,0x1111666666666666111111116666666611116666111166661111111111111111,0x1111686666866668111112116686666811116866112166681111121111211112,0x1111676666666668111113116666666811116766111166681111131111111112,0x1111696666866666111114116686666611116966112166661111141111211111,0x6966676666866665696667666686666569666766668666656966676666866665,0x6666666666666666666666666666666666666666666666666666666666666666,0x6666676666666668666667666666666866666766666666686666676666666668,0x6666686666866668666668666686666866666866668666686666686666866668,0x6666696666866666666669666686666666666966668666666666696666866666] : Array Nat).getD (q).val 0) 4 a.val)
  final q := (0 : Nat).testBit q.val

private def qc_upSub (q : Fin 10) : Fin 5 := Fin.ofNat _ ((#[0,1,2,3,4,1,1,1,1,1] : Array Nat).getD (q).val 0)

private def qa_upSub (q : Fin 10) : Fin 5 := Fin.ofNat _ ((#[0,1,2,3,4,0,1,3,2,4] : Array Nat).getD (q).val 0)

private def qb_upSub (q : Fin 10) : Fin 2 := Fin.ofNat _ ((#[0,0,0,0,0,1,1,1,1,1] : Array Nat).getD (q).val 0)

private def ra_upSub : Fin 64 → Fin 16 := fun x => Fin.ofNat _ (packed 0xfedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210 4 x.val)

private def rb_upSub : Fin 64 → Fin 16 := fun x => Fin.ofNat _ (packed 0xffffbbbb77773333eeeeaaaa66662222dddd999955551111cccc888844440000 4 x.val)

def upSub {l : ℕ} (k u y : Tape l) : Prop := up k u ∧ sub y u

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def step_upSub (w : List (Fin 64)) : M_upSub.final (run M_upSub M_upSub.start w) = (fun x y => x && y) (M_up.final (run M_up M_up.start (w.map ra_upSub))) (M_sub.final (run M_sub M_sub.start (w.map rb_upSub))) := combine M_up M_sub M_upSub R_upSub ra_upSub rb_upSub (fun x y => x && y) qa_upSub qb_upSub qc_upSub (by decide +kernel) (by intro q; fin_cases q <;> decide +kernel) (by intro q; fin_cases q <;> decide +kernel) w

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def upSub_spec {l : ℕ} (k u y : Tape l) : accepts M_upSub (word (fun pos => (Fin.ofNat 64 (1 * (k pos).val + 4 * (u pos).val + 16 * (y pos).val)))) ↔ upSub k u y := by
  have hr0 : ∀ (k : Digit) (u : Digit) (y : Digit), ra_upSub ((Fin.ofNat 64 (1 * (k).val + 4 * (u).val + 16 * (y).val))) = (Fin.ofNat 16 (1 * (k).val + 4 * (u).val)) := by decide +kernel
  have hr1 : ∀ (k : Digit) (u : Digit) (y : Digit), rb_upSub ((Fin.ofNat 64 (1 * (k).val + 4 * (u).val + 16 * (y).val))) = (Fin.ofNat 16 (1 * (y).val + 4 * (u).val)) := by decide +kernel
  unfold accepts
  rw [step_upSub]
  simp only [map_word,hr0,hr1]
  change _ ↔ _
  simp only [upSub, Bool.and_eq_true]
  exact and_congr Iff.rfl Iff.rfl

def M_checkAllSubs : Machine (Fin 64) (Fin 1) where
  start := 0
  next _q a := Fin.ofNat _ (packed (0) 1 a.val)
  final q := (1 : Nat).testBit q.val

private def R_checkAllSubs : Machine (Fin 64) (Fin 46) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x5d85545d65545d65545d655441339241138d40f38d40f38d24c2c72492c7249287249207086083085083082103082081,0x6df6596da6596da6596da65941339241138d40f38d40f38d6de7596db7596db7196db699086083085083082103082081,0x6db6596db6596db6596db65941038e41038e41038e41038e6db6d96db6d96db6d96db6d9082082082082082082082082,0x6dd6596da6596da6596da65942039242039240f38d40f38d6db7596db7596db7596db699082083082083082083082083,0x6db6596db6596db6596db65941038e42238e41038e41038e6db6d96db6d96db8596db6d9082082084082082102082084,0x6db6596db6596db6596db65941038e42338e41038e41038e6db6d96db6d96db6d96db6d9082082085082082082082084,0x6db6596db6596db6596db65941038e42438e41038e41038e6db6d96db6d96db8596db6d9082082086082082102082082,0x9a59659a59659a59659a59656d96596d96596d96596d96596db6596db6596db6596db659249247249247249247249247,0x9a79659a79659a79659a79656dd6596da6596da6596da6596db7596db7596db6996db69924924b24924b24924b249248,0x9a69659a69659a69659a69656db6596db6596db6596db6596db6d96db6d96db6d96db6d9249249249249249249249249,0x9a79659a79659a79659a79656dd6596dc6596da6596da6596db7596db7596db7196db69924924b26824b249a0b24924a,0x9a99659a79659a79659a79656dd6596dd6596da6596da6596db7596db7596db7596db69924924b24924b24924b24924b,0x9a69659a69659a69659a69656db6596de6596db6596db6596db6d96db6d96db8596db6d924924924c249249a09249249,0x6da6596da6596da6596da65940e39240e38d40e38d40e38d6db7596db7596db6996db6996db6d96db6d96db6d96db6d9,0x6db6596db6596db6596db65940e38e40e38e40e38e40e38e6db6d96db6d96db6d96db6d96db6d96db6d96db6d96db6d9,0x6db6596db6596db6596db65942038e40f38e40f38e40f38e6db6d96db6d96db6d96db6d96db6dd6db6dd6db6dd6db6da,0x6db6596db6596db6596db65941038e41038e41038e41038e6db6d96db6d96db6d96db6d96db6db6db6db6db6db6db6db,0x6db6596db6596db6596db65942038e41138e40f38e40f38e6db6d96db6d96db6d96db6d96db6dd6ea6dd6db6dd6db6dc,0x6dd6596da6596da6596da65940e39240e39240e38d40e38d6db7596db7596db7596db6996db6d96db6d96db6d96db6d9,0x6db6596db6596db6596db65942038e41338e40f38e40f38e6db6d96db6d96db8596db6d96db6dd6de6dd6db85d6db6dd,0x6da6596da6596da6596da6595d556b5d55545d55545d55546db6596db6596db6596db6596db6d96db6d96db6d96db6d9,0x6db6596db6596db6596db6595d55555d55555d55555d55556db6596db6596db6596db6596db6d96db6d96db6d96db6d9,0x6db6596db6596db6596db6595ec5555d65555d65555d65556db7596db7596db6996db6996db6dd6db6dd6db6dd6db6da,0x6db6596db6596db6596db6595d75555d75555d75555d75556db6d96db6d96db6d96db6d96db6db6db6db6db6db6db6db,0x6db6596db6596db6596db6595ec5555d85555d65555d65556db7596db7596db7196db6996db6dd6de6dd6db85d6db6da,0xb6db6db6db6db6db6db6db6d6d96596d96596d96596d96596db6596db6596db6596db6596db6d96db6d96db6d96db6d9,0xb6db6db6db6db6db6db6db6d6dd6596da6596da6596da6596db7596db7596db6996db6996db6dd6db6dd6db6dd6db6da,0xb6db6db6db6db6db6db6db6d6db6596db6596db6596db6596db6d96db6d96db6d96db6d96db6db6db6db6db6db6db6db,0xb6db6db6db6db6db6db6db6d6dd6596dc6596da6596da6596db7596db7596db7196db6996db6dd6e16dd6db85d6db6dc,0xb6db6db6db6db6db6db6db6d6dd6596dd6596da6596da6596db7596db7596db7596db6996db6dd6db6dd6db6dd6db6dd,0xb6db6db6db6db6db6db6db6d6db6596de6596db6596db6596db6d96db6d96db8596db6d96db6db6de6db6db85b6db6db,0xb6db6db6db6db6db6db6db6d6dd6596df6596da6596da6596db7596db7596db7196db6996db6dd6de6dd6db85d6db6da,0x6db6596db6596db6596db65942038e42038e40f38e40f38e6db6d96db6d96db6d96db6d96db6dd6db6dd6db6dd6db6dd,0xb6db6db6db6db6db6db6db6d6db6596e16596db6596db6596db6d96db6d96db8596db6d96db6db6e16db6db85b6db6e1,0x6db6596db6596db6596db65941038e42238e41038e41038e6db6d96db6d96db8596db6d96db6db6e16db6db85b6db6e1,0x6db6596db6596db6596db65941038e42338e41038e41038e6db6d96db6d96db6d96db6d96db6db6ea6db6db6db6db6e1,0x6db6596db6596db6596db65941038e42438e41038e41038e6db6d96db6d96db8596db6d96db6db6de6db6db85b6db6db,0xb6db6db6db6db6db6db6db6d9a59659a59659a59659a59656db6596db6596db6596db659b6db6db6db6db6db6db6db6d,0xb6db6db6db6db6db6db6db6d9a69659a69659a69659a69656db6d96db6d96db6d96db6d9b6db6db6db6db6db6db6db6d,0xb6db6db6db6db6db6db6db6d9a99659a79659a79659a79656db7596db7596db6996db699b6db6db6db6db6db6db6db6d,0x9a69659a69659a69659a69656db6596e16596db6596db6596db6d96db6d96db8596db6d9249249268249249a09249268,0xb6db6db6db6db6db6db6db6d9a99659a99659a79659a79656db7596db7596db7596db699b6db6db6db6db6db6db6db6d,0xb6db6db6db6db6db6db6db6d6db6596ea6596db6596db6596db6d96db6d96db6d96db6d96db6db6ea6db6db6db6db6e1,0x6dd6596da6596da6596da6595d556b5d556b5d55545d55546db6596db6596db6596db6596db6d96db6d96db6d96db6d9,0x6db6596db6596db6596db6595ec5555ec5555d65555d65556db7596db7596db7596db6996db6dd6db6dd6db6dd6db6dd,0xb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d] : Array Nat).getD (q).val 0) 6 a.val)
  final q := (0 : Nat).testBit q.val

private def qc_checkAllSubs (_q : Fin 46) : Fin 1 := Fin.ofNat _ (0)

private def qa_checkAllSubs (q : Fin 46) : Fin 5 := Fin.ofNat _ ((#[0,0,1,1,2,3,4,1,1,1,2,1,4,1,1,1,1,3,1,4,1,1,1,1,4,1,1,1,2,1,4,4,1,2,2,3,4,1,1,1,2,1,3,1,1,1] : Array Nat).getD (q).val 0)

private def qb_checkAllSubs (q : Fin 46) : Fin 29 := Fin.ofNat _ ((#[0,1,2,3,2,2,2,4,5,6,5,7,6,8,9,10,11,10,12,13,14,15,16,17,16,18,19,20,19,21,20,19,13,20,11,11,11,22,23,24,6,25,20,26,27,28] : Array Nat).getD (q).val 0)

private def ra_checkAllSubs : Fin 64 → Fin 64 := fun x => Fin.ofNat _ (packed 0xffef7cefae78df6d74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040 6 x.val)

private def rb_checkAllSubs : Fin 64 → Fin 64 := fun x => Fin.ofNat _ (packed 0xffef7cefae78df6d74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040 6 x.val)

def checkAllSubs {l : ℕ} (k u y : Tape l) : Prop := upSub k u y → seen k u y

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def step_checkAllSubs (w : List (Fin 64)) : M_checkAllSubs.final (run M_checkAllSubs M_checkAllSubs.start w) = (fun x y => !x || y) (M_upSub.final (run M_upSub M_upSub.start (w.map ra_checkAllSubs))) (M_seen.final (run M_seen M_seen.start (w.map rb_checkAllSubs))) := combine M_upSub M_seen M_checkAllSubs R_checkAllSubs ra_checkAllSubs rb_checkAllSubs (fun x y => !x || y) qa_checkAllSubs qb_checkAllSubs qc_checkAllSubs (by decide +kernel) (by intro q; fin_cases q <;> decide +kernel) (by intro q; fin_cases q <;> decide +kernel) w

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkAllSubs_spec {l : ℕ} (k u y : Tape l) : accepts M_checkAllSubs (word (fun pos => (Fin.ofNat 64 (1 * (k pos).val + 4 * (u pos).val + 16 * (y pos).val)))) ↔ checkAllSubs k u y := by
  have hr0 : ∀ (k : Digit) (u : Digit) (y : Digit), ra_checkAllSubs ((Fin.ofNat 64 (1 * (k).val + 4 * (u).val + 16 * (y).val))) = (Fin.ofNat 64 (1 * (k).val + 4 * (u).val + 16 * (y).val)) := by decide +kernel
  have hr1 : ∀ (k : Digit) (u : Digit) (y : Digit), rb_checkAllSubs ((Fin.ofNat 64 (1 * (k).val + 4 * (u).val + 16 * (y).val))) = (Fin.ofNat 64 (1 * (k).val + 4 * (u).val + 16 * (y).val)) := by decide +kernel
  unfold accepts
  rw [step_checkAllSubs]
  simp only [map_word,hr0,hr1]
  change _ ↔ _
  simp only [checkAllSubs, boolImp]
  exact imp_congr (upSub_spec k u y) (seen_spec k u y)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkAllSubs_all {l : ℕ} (k u y : Tape l) : checkAllSubs k u y := (checkAllSubs_spec k u y).1 (by unfold accepts; exact (by decide +kernel : ∀ q, M_checkAllSubs.final q = true) _)
def M_lowerOne : Machine (Fin 16) (Fin 5) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x9246926d2248,0x9246d26da249,0x9249249246da,0x9249249246db,0x924924924924] : Array Nat).getD (q).val 0) 3 a.val)
  final q := (8 : Nat).testBit q.val

private def R_lowerOne : Machine (Fin 16) (Fin 6) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x9246926d2248,0xb246d26da249,0x924b24b646da,0xb24b64b6c6db,0x924b24b64b6c,0xb24b64b6cb6d] : Array Nat).getD (q).val 0) 3 a.val)
  final q := (0 : Nat).testBit q.val

private def qc_lowerOne (q : Fin 6) : Fin 5 := Fin.ofNat _ ((#[0,1,2,3,4,4] : Array Nat).getD (q).val 0)

private def qa_lowerOne (q : Fin 6) : Fin 3 := Fin.ofNat _ ((#[0,0,1,1,2,2] : Array Nat).getD (q).val 0)

private def qb_lowerOne (q : Fin 6) : Fin 2 := Fin.ofNat _ ((#[0,1,0,1,0,1] : Array Nat).getD (q).val 0)

private def ra_lowerOne : Fin 16 → Fin 4 := fun x => Fin.ofNat _ (packed 0xffaa5500 2 x.val)

private def rb_lowerOne : Fin 16 → Fin 16 := fun x => Fin.ofNat _ (packed 0xfb73ea62d951c840 4 x.val)

def lowerOne {l : ℕ} (i j : Tape l) : Prop := one j ∧ lt j i

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def step_lowerOne (w : List (Fin 16)) : M_lowerOne.final (run M_lowerOne M_lowerOne.start w) = (fun x y => x && y) (M_one.final (run M_one M_one.start (w.map ra_lowerOne))) (M_lt.final (run M_lt M_lt.start (w.map rb_lowerOne))) := combine M_one M_lt M_lowerOne R_lowerOne ra_lowerOne rb_lowerOne (fun x y => x && y) qa_lowerOne qb_lowerOne qc_lowerOne (by decide +kernel) (by intro q; fin_cases q <;> decide +kernel) (by intro q; fin_cases q <;> decide +kernel) w

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def lowerOne_spec {l : ℕ} (i j : Tape l) : accepts M_lowerOne (word (fun pos => (Fin.ofNat 16 (1 * (i pos).val + 4 * (j pos).val)))) ↔ lowerOne i j := by
  have hr0 : ∀ (i : Digit) (j : Digit), ra_lowerOne ((Fin.ofNat 16 (1 * (i).val + 4 * (j).val))) = (Fin.ofNat 4 (1 * (j).val)) := by decide +kernel
  have hr1 : ∀ (i : Digit) (j : Digit), rb_lowerOne ((Fin.ofNat 16 (1 * (i).val + 4 * (j).val))) = (Fin.ofNat 16 (1 * (j).val + 4 * (i).val)) := by decide +kernel
  unfold accepts
  rw [step_lowerOne]
  simp only [map_word,hr0,hr1]
  change _ ↔ _
  simp only [lowerOne, Bool.and_eq_true]
  exact and_congr Iff.rfl Iff.rfl

def M_validLift : Machine (Fin 64) (Fin 8) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x24924924924924924926924924924924924c2c9289249249,0x249249249249249249249249249249249249249249249249,0x24924924924924924924924924924924924d249289249249,0x2492492492492492492692492492492492492492c9249249,0x2492492492492492492492492492492492493c938926924c,0x24924924924924924924924924924924924924934926924d,0x24924924924924924924924924924924924924938924924d,0x2492492492492492492492492492492492492493c9269249] : Array Nat).getD (q).val 0) 3 a.val)
  final q := (112 : Nat).testBit q.val

private def R_validLift : Machine (Fin 64) (Fin 18) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x1344213042108a2108411344213042109e2109c1134421316a108a2108491208411cc210ca410c41,0x1344213042108a2108411344213042108a2108411344213042108a2108411344213042108a210841,0x10842108421084210842108421084210842108421084210842108421084210842108421084210842,0x10842108421084210842108421084210942109c2108421096a108421084a10c8410cc210c4410c42,0x10842108421084210842108421084212842128421084210942108421094211084110441088410844,0x1084211442108a2108451084211442108a2108451084211442108a2108451084211442108a210845,0x10842108421084210842108421084213842138421084210842108421084211844118441084410844,0x10842130421084210845108421304210942109c5108421316a108421084f10c8411cc210c4410c45,0x1084213442108a2108421084213442109e2109c2108421356a108a21084a10c84120c210ca410c42,0x1344213042108a2108411344213042108a2108411344213042108a2108411454a1404a109ea10849,0x1084210842108421084210842108421084210842108421084210842108421294a1284a1094a1084a,0x10842108421084210842108421084210842108421084210842108421084212d4212c421094210842,0x10842130421084210845108421304210842108451084213042108421084510842130421084210845,0x1084213442108a2108421084213442108a2108421084213442108a2108421084213442108a210842,0x1084210842108421084210842108421084210842108421084210842108421384a1384a1084a1084a,0x1084211442108a2108451084211442108a2108451084211442108a2108451294a13c4a109ea1084f,0x1084213042108421084510842130421084210845108421304210842108451294a1404a1094a1084f,0x1084213442108a2108421084213442108a2108421084213442108a2108421294a1444a109ea1084a] : Array Nat).getD (q).val 0) 5 a.val)
  final q := (0 : Nat).testBit q.val

private def qc_validLift (q : Fin 18) : Fin 8 := Fin.ofNat _ ((#[0,1,1,1,1,1,1,2,3,4,1,1,1,1,1,5,6,7] : Array Nat).getD (q).val 0)

private def qa_validLift (q : Fin 18) : Fin 5 := Fin.ofNat _ ((#[0,0,1,1,1,2,1,3,4,0,1,1,3,4,1,2,3,4] : Array Nat).getD (q).val 0)

private def qb_validLift (q : Fin 18) : Fin 7 := Fin.ofNat _ ((#[0,1,1,0,2,1,3,0,0,4,4,5,1,1,6,4,4,4] : Array Nat).getD (q).val 0)

private def ra_validLift : Fin 64 → Fin 16 := fun x => Fin.ofNat _ (packed 0xfedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210 4 x.val)

private def rb_validLift : Fin 64 → Fin 64 := fun x => Fin.ofNat _ (packed 0xffef7cefae78df6d74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040 6 x.val)

def validLift {l : ℕ} (k u i : Tape l) : Prop := up k u ∧ liftbit k u i

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def step_validLift (w : List (Fin 64)) : M_validLift.final (run M_validLift M_validLift.start w) = (fun x y => x && y) (M_up.final (run M_up M_up.start (w.map ra_validLift))) (M_liftbit.final (run M_liftbit M_liftbit.start (w.map rb_validLift))) := combine M_up M_liftbit M_validLift R_validLift ra_validLift rb_validLift (fun x y => x && y) qa_validLift qb_validLift qc_validLift (by decide +kernel) (by intro q; fin_cases q <;> decide +kernel) (by intro q; fin_cases q <;> decide +kernel) w

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def validLift_spec {l : ℕ} (k u i : Tape l) : accepts M_validLift (word (fun pos => (Fin.ofNat 64 (1 * (k pos).val + 4 * (u pos).val + 16 * (i pos).val)))) ↔ validLift k u i := by
  have hr0 : ∀ (k : Digit) (u : Digit) (i : Digit), ra_validLift ((Fin.ofNat 64 (1 * (k).val + 4 * (u).val + 16 * (i).val))) = (Fin.ofNat 16 (1 * (k).val + 4 * (u).val)) := by decide +kernel
  have hr1 : ∀ (k : Digit) (u : Digit) (i : Digit), rb_validLift ((Fin.ofNat 64 (1 * (k).val + 4 * (u).val + 16 * (i).val))) = (Fin.ofNat 64 (1 * (k).val + 4 * (u).val + 16 * (i).val)) := by decide +kernel
  unfold accepts
  rw [step_validLift]
  simp only [map_word,hr0,hr1]
  change _ ↔ _
  simp only [validLift, Bool.and_eq_true]
  exact and_congr Iff.rfl (liftbit_spec k u i)

def M_smallerLift : Machine (Fin 256) (Fin 7) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x2492492492492492492492492492492492492492492492492492492492492492492492492492492492493493092492492492492492492492492712492492492492493493092492492492492492492492492492492492492492492c9289249249,0x249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249,0x249249249249249249249249249249249249249249249249249249249249249249249249249249249249249309249249249249249249249249249249249249249249249309249249249249249249249249249249249249249249249289249249,0x2492492492492492492492492492492492492492492492492492492492492492492492492492492492492493492492492492492492492492492712492492492492492493492492492492492492492492492492492492492492492492c9249249,0x24924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924e249309249249,0x249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249271249249249249249249349249249,0x24924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924938927124e] : Array Nat).getD (q).val 0) 3 a.val)
  final q := (64 : Nat).testBit q.val

private def R_smallerLift : Machine (Fin 256) (Fin 25) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x739ce739ce739ce739ce739ce739ce73a4e739ce739ce739ce739ce739d1741ce73dce739ce739ce5ad6b5ad6b5ad6b5ad6b39ce739ce739da739ce739ce739ce739ce739cea3a4e73a0e739ce739ce75ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad8b5ad6b39ce739ce739ce739cea3a4e73a0e739ce739ce7294a5294a5294a5294a5294a5294a5294c5294a5294a5294a5294a5294a408c21088210842108421,0x739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce5ad6b5ad6b5ad6b5ad6b39ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce75ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b39ce739ce739ce739ce739ce739ce739ce739ce7294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a508421084210842108421,0x739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739d2739ce73dce739ce739ce5ad6b5ad6b5ad6b5ad6b39ce739ce739ce739ce739ce739ce739ce739ced39ce73a0e739ce739ce75ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b39ce739ce739ce739ced39ce73a0e739ce739ce7294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a608421088210842108421,0x739ce739ce739ce739ce739ce739ce73a4e739ce739ce739ce739ce739ce739ce741ce739ce739ce5ad6b5ad6b5ad6b5ad6b39ce739ce739da739ce739ce739ce739ce739ce739ce73a4e739ce739ce75ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad8b5ad6b39ce739ce739ce739ce739ce73a4e739ce739ce7294a5294a5294a5294a5294a5294a5294c5294a5294a5294a5294a5294a50842108c210842108421,0x739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce761ce75dce73a4e739d15ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b39ce739ce739ce739ce73d8e73d4e739da739cea5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b3d8e73d4e739da739cea294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a52d0a52cca5294c5294a4,0x739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b39ce739ce739ce739ce739ce739ce739ce739ce75ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b39ce739ce739ce739ce7294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5,0x739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce749ce73a4e739d25ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b39ce739ce739ce739ce739ce73b4e739da739ced5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b39ce73b4e739da739ced294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5298a5294c5294a6,0x739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b39ce739ce739ce739ce7,0x739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739d2739ce73dce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739d2739ce73dce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739d2739ce73dce739ce739ce5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6c39ce73a0e739ce739ce7,0x739ce739ce739ce739ce739ce739ce73a4e739ce739ce739ce739ce739ce739ce741ce739ce739ce739ce739ce739ce739ce739ce739ce73a4e739ce739ce739ce739ce739ce739ce741ce739ce739ce739ce739ce739ce739ce739ce739ce73a4e739ce739ce739ce739ce739ce739ce741ce739ce739ce5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad8b5ad6b5ad6b5ad6b5ad6b5ad6b39ce73a4e739ce739ce7,0x739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce761ce75dce73a4e739d1739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce761ce75dce73a4e739d1739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce761ce75dce73a4e739d15ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b3d8e73d4e739da739cea,0x739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b,0x739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce749ce73a4e739d2739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce749ce73a4e739d2739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce749ce73a4e739d25ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5b16b5ad8b5ad6c,0x739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce749ce73a4e739d2739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce749ce73a4e739d2739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce749ce73a4e739d25ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b39ce73b4e739da739ced,0x739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce,0x739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739d2739ce73dce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739d2739ce73dce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739d2739ce73dce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739d2739ce73dce739ce739ce,0x739ce739ce739ce739ce739ce739ce73a4e739ce739ce739ce739ce739ce739ce741ce739ce739ce739ce739ce739ce739ce739ce739ce73a4e739ce739ce739ce739ce739ce739ce741ce739ce739ce739ce739ce739ce739ce739ce739ce73a4e739ce739ce739ce739ce739ce739ce741ce739ce739ce739ce739ce739ce739ce739ce739ce73a4e739ce739ce739ce739ce739ce739ce741ce739ce739ce,0x739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce761ce75dce73a4e739d1739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce761ce75dce73a4e739d1739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce761ce75dce73a4e739d1739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce761ce75dce73a4e739d1,0x739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce749ce73a4e739d2739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce749ce73a4e739d2739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce749ce73a4e739d2739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce749ce73a4e739d2,0x739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce75dce739ce739d25ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b39ce739ce739ce739ce739ce73d4e739ce739ced5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b39ce73d4e739ce739ced294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a52cca5294a5294a6,0x739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce761ce73a4e739ce5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b39ce739ce739ce739ce739ce73d8e739da739ce75ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b39ce73d8e739da739ce7294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a52d0a5294c5294a5,0x739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce75dce739ce739d2739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce75dce739ce739d2739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce75dce739ce739d25ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b39ce73d4e739ce739ced,0x739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce761ce73a4e739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce761ce73a4e739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce761ce73a4e739ce5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b39ce73d8e739da739ce7,0x739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce75dce739ce739d2739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce75dce739ce739d2739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce75dce739ce739d2739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce75dce739ce739d2,0x739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce761ce73a4e739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce761ce73a4e739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce761ce73a4e739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce761ce73a4e739ce] : Array Nat).getD (q).val 0) 5 a.val)
  final q := (0 : Nat).testBit q.val

private def qc_smallerLift (q : Fin 25) : Fin 7 := Fin.ofNat _ ((#[0,1,2,3,1,1,1,1,4,5,1,1,6,1,1,1,1,1,1,1,1,1,1,1,1] : Array Nat).getD (q).val 0)

private def qa_smallerLift (q : Fin 25) : Fin 8 := Fin.ofNat _ ((#[0,1,2,3,4,1,5,1,2,3,4,1,5,5,1,2,3,4,5,6,7,6,7,6,7] : Array Nat).getD (q).val 0)

private def qb_smallerLift (q : Fin 25) : Fin 5 := Fin.ofNat _ ((#[0,0,0,0,1,1,1,2,2,2,2,3,3,2,4,4,4,4,4,1,1,2,2,4,4] : Array Nat).getD (q).val 0)

private def ra_smallerLift : Fin 256 → Fin 64 := fun x => Fin.ofNat _ (packed 0xffef7cefae78df6d74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040ffef7cefae78df6d74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040ffef7cefae78df6d74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040ffef7cefae78df6d74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040 6 x.val)

private def rb_smallerLift : Fin 256 → Fin 16 := fun x => Fin.ofNat _ (packed 0xffffffffffffffffeeeeeeeeeeeeeeeeddddddddddddddddccccccccccccccccbbbbbbbbbbbbbbbbaaaaaaaaaaaaaaaa9999999999999999888888888888888877777777777777776666666666666666555555555555555544444444444444443333333333333333222222222222222211111111111111110000000000000000 4 x.val)

def smallerLift {l : ℕ} (k u i j : Tape l) : Prop := validLift k u i ∧ lowerOne i j

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def step_smallerLift (w : List (Fin 256)) : M_smallerLift.final (run M_smallerLift M_smallerLift.start w) = (fun x y => x && y) (M_validLift.final (run M_validLift M_validLift.start (w.map ra_smallerLift))) (M_lowerOne.final (run M_lowerOne M_lowerOne.start (w.map rb_smallerLift))) := combine M_validLift M_lowerOne M_smallerLift R_smallerLift ra_smallerLift rb_smallerLift (fun x y => x && y) qa_smallerLift qb_smallerLift qc_smallerLift (by decide +kernel) (by intro q; fin_cases q <;> decide +kernel) (by intro q; fin_cases q <;> decide +kernel) w

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def smallerLift_spec {l : ℕ} (k u i j : Tape l) : accepts M_smallerLift (word (fun pos => (Fin.ofNat 256 (1 * (k pos).val + 4 * (u pos).val + 16 * (i pos).val + 64 * (j pos).val)))) ↔ smallerLift k u i j := by
  have hr0 : ∀ (k : Digit) (u : Digit) (i : Digit) (j : Digit), ra_smallerLift ((Fin.ofNat 256 (1 * (k).val + 4 * (u).val + 16 * (i).val + 64 * (j).val))) = (Fin.ofNat 64 (1 * (k).val + 4 * (u).val + 16 * (i).val)) := by decide +kernel
  have hr1 : ∀ (k : Digit) (u : Digit) (i : Digit) (j : Digit), rb_smallerLift ((Fin.ofNat 256 (1 * (k).val + 4 * (u).val + 16 * (i).val + 64 * (j).val))) = (Fin.ofNat 16 (1 * (i).val + 4 * (j).val)) := by decide +kernel
  unfold accepts
  rw [step_smallerLift]
  simp only [map_word,hr0,hr1]
  change _ ↔ _
  simp only [smallerLift, Bool.and_eq_true]
  exact and_congr (validLift_spec k u i) (lowerOne_spec i j)

def M_availableLift : Machine (Fin 256) (Fin 7) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x2492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492493092492492492492492492492492492492492492492492c9289249249,0x249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249,0x249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249309249249249249249249249249249249249249249249249289249249,0x2492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492493492492492492492492492492492492492492492492492492c9249249,0x24924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924e249309249249,0x249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249271249249249249249249349249249,0x24924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924938927124e] : Array Nat).getD (q).val 0) 3 a.val)
  final q := (64 : Nat).testBit q.val

private def R_availableLift : Machine (Fin 256) (Fin 11) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x4444444444441111444444444444111144444444444411114444444444441111444444441111111144444444111111114444444411111111464448441111111144441111444411114444111144741111444411114444111146441511444411111111111111111111111111111111111111111111111111111311121111111111,0x4444444444441111444444444444111144444444444411114444444444441111444444441111111144444444111111114444444411111111444444441111111144441111444411114444111144441111444411114444111144441111444411111111111111111111111111111111111111111111111111111111111111111111,0x4444444444441111444444444444111144444444444411114444444444441111444444441111111144444444111111114444444411111111444448441111111144441111444411114444111144441111444411114444111144441511444411111111111111111111111111111111111111111111111111111111121111111111,0x4444444444441111444444444444111144444444444411114444444444441111444444441111111144444444111111114444444411111111444446441111111144441111444411114444111144741111444411114444111144441911444411111111111111111111111111111111111111111111111111111111131111111111,0x4444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444,0x44444444444411114444444444441111444444444444111144444444444411114444444411111111444444441111111144444444111111114444444411111111444411114444111144441111444411114444111144441111444411114444111111111111111111111111111111111111111111111111111a1111151111111111,0x4444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444474444444444444444444444444464444444444,0x4444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444474444744447,0x4444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444474444484444444444,0x44444444444411114444444444441111444444444444111144444444444411114444444411111111444444441111111144444444111111114444444411111111444411114444111144441111444411114444111144441111444411114444111111111111111111111111111111a1111111111111111111111111191111111111,0x44444444444411114444444444441111444444444444111144444444444411114444444411111111444444441111111144444444111111114444444411111111444411114444111144441111444411114444111144441111444411114444111111111111111111111111111111111111111111111111111111111a1111a1111a] : Array Nat).getD (q).val 0) 4 a.val)
  final q := (0 : Nat).testBit q.val

private def qc_availableLift (q : Fin 11) : Fin 7 := Fin.ofNat _ ((#[0,1,2,3,1,4,1,1,1,5,6] : Array Nat).getD (q).val 0)

private def qa_availableLift (q : Fin 11) : Fin 7 := Fin.ofNat _ ((#[0,1,2,3,1,4,5,6,4,5,6] : Array Nat).getD (q).val 0)

private def qb_availableLift (q : Fin 11) : Fin 2 := Fin.ofNat _ ((#[0,0,0,0,1,0,1,1,1,0,0] : Array Nat).getD (q).val 0)

private def ra_availableLift : Fin 256 → Fin 256 := fun x => Fin.ofNat _ (packed 0xfffefdfcfbfaf9f8f7f6f5f4f3f2f1f0efeeedecebeae9e8e7e6e5e4e3e2e1e0dfdedddcdbdad9d8d7d6d5d4d3d2d1d0cfcecdcccbcac9c8c7c6c5c4c3c2c1c0bfbebdbcbbbab9b8b7b6b5b4b3b2b1b0afaeadacabaaa9a8a7a6a5a4a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a898887868584838281807f7e7d7c7b7a797877767574737271706f6e6d6c6b6a696867666564636261605f5e5d5c5b5a595857565554535251504f4e4d4c4b4a494847464544434241403f3e3d3c3b3a393837363534333231302f2e2d2c2b2a292827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100 8 x.val)

private def rb_availableLift : Fin 256 → Fin 16 := fun x => Fin.ofNat _ (packed 0xffffbbbb77773333ffffbbbb77773333ffffbbbb77773333ffffbbbb77773333eeeeaaaa66662222eeeeaaaa66662222eeeeaaaa66662222eeeeaaaa66662222dddd999955551111dddd999955551111dddd999955551111dddd999955551111cccc888844440000cccc888844440000cccc888844440000cccc888844440000 4 x.val)

def availableLift {l : ℕ} (k u i j : Tape l) : Prop := smallerLift k u i j ∧ disjoint j u

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def step_availableLift (w : List (Fin 256)) : M_availableLift.final (run M_availableLift M_availableLift.start w) = (fun x y => x && y) (M_smallerLift.final (run M_smallerLift M_smallerLift.start (w.map ra_availableLift))) (M_disjoint.final (run M_disjoint M_disjoint.start (w.map rb_availableLift))) := combine M_smallerLift M_disjoint M_availableLift R_availableLift ra_availableLift rb_availableLift (fun x y => x && y) qa_availableLift qb_availableLift qc_availableLift (by decide +kernel) (by intro q; fin_cases q <;> decide +kernel) (by intro q; fin_cases q <;> decide +kernel) w

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def availableLift_spec {l : ℕ} (k u i j : Tape l) : accepts M_availableLift (word (fun pos => (Fin.ofNat 256 (1 * (k pos).val + 4 * (u pos).val + 16 * (i pos).val + 64 * (j pos).val)))) ↔ availableLift k u i j := by
  have hr0 : ∀ (k : Digit) (u : Digit) (i : Digit) (j : Digit), ra_availableLift ((Fin.ofNat 256 (1 * (k).val + 4 * (u).val + 16 * (i).val + 64 * (j).val))) = (Fin.ofNat 256 (1 * (k).val + 4 * (u).val + 16 * (i).val + 64 * (j).val)) := by decide +kernel
  have hr1 : ∀ (k : Digit) (u : Digit) (i : Digit) (j : Digit), rb_availableLift ((Fin.ofNat 256 (1 * (k).val + 4 * (u).val + 16 * (i).val + 64 * (j).val))) = (Fin.ofNat 16 (1 * (j).val + 4 * (u).val)) := by decide +kernel
  unfold accepts
  rw [step_availableLift]
  simp only [map_word,hr0,hr1]
  change _ ↔ _
  simp only [availableLift, Bool.and_eq_true]
  exact and_congr (smallerLift_spec k u i j) Iff.rfl

def M_checkLift : Machine (Fin 256) (Fin 1) where
  start := 0
  next _q a := Fin.ofNat _ (packed (0) 1 a.val)
  final q := (1 : Nat).testBit q.val

private def R_checkLift : Machine (Fin 256) (Fin 28) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x6bd6a6bd6a6bd6a6bd6a6bd6a6bd6a6bd6a6bd6a6bd6a6bd6a6bd6a6bd6a6bd6a6bd6a6bd6a6bd6a6bd6a4b8e66bd6a4b8e66bd6a4b8e66bd6a4b8e66bd6a4b8e66bd6a4b8e66bd6a4b8e66bd6a4b8e66bd6a6bd6a29483294836bd6a6bd6a29483294836bd6a6bd6a29483294836bd6a6c16a29483294836bd6a4b8e629483108416bd6a4b8e629483108416bd6a4b8e629483108416b16a4a0e62948310841,0x9ca319ca319ca319ca319ca319ca319ca319ca319ca319ca319ca319ca319ca319ca319ca319ca319ca314b8e69ca314b8e69ca314b8e69ca314b8e69ca314b8e69ca314b8e69ca314b8e69ca314b8e69ca319ca319ce519ce519ca319ca319ce519ce519ca319ca319ce519ce519ca319ca319ce519ce519ca314b8e69ce51108419ca314b8e69ce51108419ca314b8e69ce51108419ca314b8e69ce5110841,0x9ce319ce319ce319ce319ce319ce319ce319ce319ce319ce319ce319ce319ce319ce319ce319ce319ce314a4e79ce314a4e79ce314a4e79ce314a4e79ce314a4e79ce314a4e79ce314a4e79ce314a4e79ce319ce319ce719ce719ce319ce319ce719ce719ce319ce319ce719ce719ce319ce319ce719ce719ce314a4e79ce71108429ce314a4e79ce71108429ce314a4e79ce71108429ce314a4e79ce7110842,0xad294ad294ad294ad294ad294ad294ad294ad294ad294ad294ad294ad294ad294ad294ad294ad294ad2949c631ad2949c631ad2949c631ad2949c631ad2949c631ad2949c631ad2949c631ad2949c631ad294ad2949ce319ce31ad294ad2949ce319ce31ad294ad2949ce319ce31ad294ad2949ce319ce31ad2949c6319ce31294a3ad2949c6319ce31294a3ad2949c6319ce31294a3ad2949c6319ce31294a3,0xada94ada94ada94ada94ada94ada94ada94ada94ada94ada94ada94ada94ada94ada94ada94ada94ada949ca31ada949ca31ada949ca31ada949ca31ada949ca31ada949ca31ada949ca31ada949ca31ada94ada949ce519ce51ada94ada949ce519ce51ada94ada949ce519ce51ada94ada949ce519ce51ada949ca319ce51294a4ada949ca319ce51294a4ada949ca319ce51294a4ada949ca319ce51294a4,0xad694ad694ad694ad694ad694ad694ad694ad694ad694ad694ad694ad694ad694ad694ad694ad694ad6949ce31ad6949ce31ad6949ce31ad6949ce31ad6949ce31ad6949ce31ad6949ce31ad6949ce31ad694ad6949ce719ce71ad694ad6949ce719ce71ad694ad6949ce719ce71ad694ad6949ce719ce71ad6949ce319ce71294a5ad6949ce319ce71294a5ad6949ce319ce71294a5ad6949ce319ce71294a5,0x9ca319ca319ca319ca319ca319ca319ca319ca319ca319ca319ca319ca319ca319ca319ca319ca319ca3149ce69ca3149ce69ca3149ce69ca3149ce69ca3149ce69ca3149ce69ca3149ce69ca3149ce69ca319ca319ce519ce519ca319ca319ce519ce519ca319ca319ce519ce519ca319ca319ce519ce519ca3149ce69ce519ce719ca3149ce69ce519ce719ca3149ce69ce519ce719ca3149ce69ce519ce71,0x9ce319ce319ce319ce319ce319ce319ce319ce319ce319ce319ce319ce319ce319ce319ce319ce319ce3149ce79ce3149ce79ce3149ce79ce3149ce79ce3149ce79ce3149ce79ce3149ce79ce3149ce79ce319ce319ce719ce719ce319ce319ce719ce719ce319ce319ce719ce719ce319ce319ce719ce719ce3149ce79ce719ce719ce3149ce79ce719ce719ce3149ce79ce719ce719ce3149ce79ce719ce71,0x9ce319ce319ce319ce319ce319ce319ce319ce319ce319ce319ce319ce319ce319ce319ce319ce319ce314b8e79ce314b8e79ce314b8e79ce314b8e79ce314b8e79ce314b8e79ce314b8e79ce314b8e79ce319ce319ce719ce719ce319ce319ce719ce719ce319ce319ce719ce719ce319de319ce719ce719ce314b8e79ce719ce729ce314b8e79ce719ce729ce314b8e79ce719ce729ce314a0e79ce719ce72,0x9ce319ce319ce319ce319ce319ce319ce319ce319ce319ce319ce319ce319ce319ce319ce319ce319ce314a4e79ce314a4e79ce314a4e79ce314a4e79ce314a4e79ce314a4e79ce314a4e79ce314a4e79ce319ce319ce719ce719ce319ce319ce719ce719ce319ce319ce719ce719ce319ce319ce719ce719ce314a4e79ce719ce739ce314a4e79ce719ce739ce314a4e79ce719ce739ce314a4e79ce719ce73,0x9ca319ca319ca319ca319ca319ca319ca319ca319ca319ca319ca319ca319ca319ca319ca319ca319ca316ad6a9ca316ad6a9ca316ad6a9ca316ad6a9ca316ad6a9ca316ad6a9ca316ad6a9ca316ad6a9ca319ca319ce319ce319ca319ca319ce319ce319ca319ca319ce319ce319ca319ca319ce319ce319ca316ad6a9ce319ce719ca316ad6a9ce319ce719ca316ad6a9ce319ce719ca316ad6a9ce319ce71,0x9ce319ce319ce319ce319ce319ce319ce319ce319ce319ce319ce319ce319ce319ce319ce319ce319ce316ad6b9ce316ad6b9ce316ad6b9ce316ad6b9ce316ad6b9ce316ad6b9ce316ad6b9ce316ad6b9ce319ce319ce319ce319ce319ce319ce319ce319ce319ce319ce319ce319ce319ce319ce319ce319ce316ad6b9ce319ce719ce316ad6b9ce319ce719ce316ad6b9ce319ce719ce316ad6b9ce319ce71,0x9ce319ce319ce319ce319ce319ce319ce319ce319ce319ce319ce319ce319ce319ce319ce319ce319ce316bd6b9ce316bd6b9ce316bd6b9ce316bd6b9ce316bd6b9ce316bd6b9ce316bd6b9ce316bd6b9ce319ce319ce519ce519ce319ce319ce519ce519ce319ce319ce519ce519ce319e2319ce519ce519ce316bd6b9ce519ce729ce316bd6b9ce519ce729ce316bd6b9ce519ce729ce316b16b9ce519ce72,0x9ce319ce319ce319ce319ce319ce319ce319ce319ce319ce319ce319ce319ce319ce319ce319ce319ce316b56b9ce316b56b9ce316b56b9ce316b56b9ce316b56b9ce316b56b9ce316b56b9ce316b56b9ce319ce319ce719ce719ce319ce319ce719ce719ce319ce319ce719ce719ce319ce319ce719ce719ce316b56b9ce719ce739ce316b56b9ce719ce739ce316b56b9ce719ce739ce316b56b9ce719ce73,0x9ce319ce319ce319ce319ce319ce319ce319ce319ce319ce319ce319ce319ce319ce319ce319ce319ce314b8e79ce314b8e79ce314b8e79ce314b8e79ce314b8e79ce314b8e79ce314b8e79ce314b8e79ce319ce319ce719ce719ce319ce319ce719ce719ce319ce319ce719ce719ce319ce319ce719ce719ce314b8e79ce719ce729ce314b8e79ce719ce729ce314b8e79ce719ce729ce314b8e79ce719ce72,0x9ce319ce319ce319ce319ce319ce319ce319ce319ce319ce319ce319ce319ce319ce319ce319ce319ce316bd6b9ce316bd6b9ce316bd6b9ce316bd6b9ce316bd6b9ce316bd6b9ce316bd6b9ce316bd6b9ce319ce319ce519ce519ce319ce319ce519ce519ce319ce319ce519ce519ce319ce319ce519ce519ce316bd6b9ce519ce729ce316bd6b9ce519ce729ce316bd6b9ce519ce729ce316bd6b9ce519ce72,0x9ce319ce319ce319ce319ce319ce319ce319ce319ce319ce319ce319ce319ce319ce319ce319ce319ce316bd6b9ce316bd6b9ce316bd6b9ce316bd6b9ce316bd6b9ce316bd6b9ce316bd6b9ce316bd6b9ce319ce319ce519ce519ce319ce319ce519ce519ce319ce319ce519ce519ce319ce319ce519ce519ce316bd6b9ce519ce729ce316bd6b9ce519ce729ce316bd6b9ce519ce799ce316c16b9ce519ce72,0xd6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5a9c631d6b5a9c631d6b5a9c631d6b5a9c631d6b5a9c631d6b5a9c631d6b5a9c631d6b5a9c631d6b5ad6b5a9ce319ce31d6b5ad6b5a9ce319ce31d6b5ad6b5a9ce319ce31d6b5ad6b5a9ce319ce31d6b5a9c6319ce319ce71d6b5a9c6319ce319ce71d6b5a9c6319ce319ce71d6b5a9c6319ce319ce71,0xd6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5a9ca31d6b5a9ca31d6b5a9ca31d6b5a9ca31d6b5a9ca31d6b5a9ca31d6b5a9ca31d6b5a9ca31d6b5ad6b5a9ce519ce51d6b5ad6b5a9ce519ce51d6b5ad6b5a9ce519ce51d6b5ad6b5a9ce519ce51d6b5a9ca319ce519ce72d6b5a9ca319ce519ce72d6b5a9ca319ce519ce72d6b5a9ca319ce519ce72,0xd6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5a9ce31d6b5a9ce31d6b5a9ce31d6b5a9ce31d6b5a9ce31d6b5a9ce31d6b5a9ce31d6b5a9ce31d6b5ad6b5a9ce719ce71d6b5ad6b5a9ce719ce71d6b5ad6b5a9ce719ce71d6b5ad6b5a9ce719ce71d6b5a9ce319ce719ce73d6b5a9ce319ce719ce73d6b5a9ce319ce719ce73d6b5a9ce319ce719ce73,0xd6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5aad294d6b5aad294d6b5aad294d6b5aad294d6b5aad294d6b5aad294d6b5aad294d6b5aad294d6b5ad6b5a9ce319ce31d6b5ad6b5a9ce319ce31d6b5ad6b5a9ce319ce31d6b5ad6b5a9ce319ce31d6b5aad2949ce31d6b5ad6b5aad2949ce31d6b5ad6b5aad2949ce31d6b5ad6b5aad2949ce31d6b5a,0xd6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5aad694d6b5aad694d6b5aad694d6b5aad694d6b5aad694d6b5aad694d6b5aad694d6b5aad694d6b5ad6b5a9ce719ce71d6b5ad6b5a9ce719ce71d6b5ad6b5a9ce719ce71d6b5ad6b5a9ce719ce71d6b5aad6949ce71d6b5ad6b5aad6949ce71d6b5ad6b5aad6949ce71d6b5ad6b5aad6949ce71d6b5a,0xd6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5aada94d6b5aada94d6b5aada94d6b5aada94d6b5aada94d6b5aada94d6b5aada94d6b5aada94d6b5ad6b5a9ce519ce51d6b5ad6b5a9ce519ce51d6b5ad6b5a9ce519ce51d6b5ad6b5a9ce519ce51d6b5aada949ce51d6b5ad6b5aada949ce51d6b5ad6b5aada949ce51d6b5ad6b5aada949ce51d6b5a,0xd6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5a9ce31d6b5a9ce31d6b5a9ce31d6b5a9ce31d6b5a9ce31d6b5a9ce31d6b5a9ce31d6b5a9ce31d6b5ad6b5a9ce719ce71d6b5ad6b5a9ce719ce71d6b5ad6b5a9ce719ce71d6b5ad6b5a9ce719ce71d6b5a9ce319ce719ce73d6b5a9ce319ce719ce73d6b5a9ce319ce719ce7bd6b5a9de319ce719ce73,0xd6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5a9ce31d6b5a9ce31d6b5a9ce31d6b5a9ce31d6b5a9ce31d6b5a9ce31d6b5a9ce31d6b5a9ce31d6b5ad6b5a9ce719ce71d6b5ad6b5a9ce719ce71d6b5ad6b5a9ce719ce71d6b5ad6b5a9ce719ce71d6b5a9ce319ce719ce73d6b5a9ce319cf719ce73d6b5a9ce319ce719ce73d6b5a9e2319ce719ce73,0xd6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5a9ca31d6b5a9ca31d6b5a9ca31d6b5a9ca31d6b5a9ca31d6b5a9ca31d6b5a9ca31d6b5a9ca31d6b5ad6b5a9ce519ce51d6b5ad6b5a9ce519ce51d6b5ad6b5a9ce519ce51d6b5ad6b5a9ce519ce51d6b5a9ca319ce519ce72d6b5a9ca319ce519ce72d6b5a9ca319ce519ce72d6b5a9e6319cf319ce79,0xd6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5a,0xd6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5a9ce31d6b5a9ce31d6b5a9ce31d6b5a9ce31d6b5a9ce31d6b5a9ce31d6b5a9ce31d6b5a9ce31d6b5ad6b5a9ce719ce71d6b5ad6b5a9ce719ce71d6b5ad6b5a9ce719ce71d6b5ad6b5a9ce719ce71d6b5a9ce319ce719ce73d6b5a9ce319ce719ce73d6b5a9ce319ce719ce73d6b5a9ee319cf719ce7b] : Array Nat).getD (q).val 0) 5 a.val)
  final q := (0 : Nat).testBit q.val

private def qc_checkLift (_q : Fin 28) : Fin 1 := Fin.ofNat _ (0)

private def qa_checkLift (q : Fin 28) : Fin 7 := Fin.ofNat _ ((#[0,1,1,1,1,1,1,1,2,1,1,1,3,1,1,1,4,1,1,1,1,1,1,4,5,6,1,6] : Array Nat).getD (q).val 0)

private def qb_checkLift (q : Fin 28) : Fin 29 := Fin.ofNat _ ((#[0,1,2,4,5,6,8,9,10,11,14,15,16,17,10,16,16,18,19,20,22,23,24,20,20,19,28,20] : Array Nat).getD (q).val 0)

private def ra_checkLift : Fin 256 → Fin 256 := fun x => Fin.ofNat _ (packed 0xfffefdfcfbfaf9f8f7f6f5f4f3f2f1f0efeeedecebeae9e8e7e6e5e4e3e2e1e0dfdedddcdbdad9d8d7d6d5d4d3d2d1d0cfcecdcccbcac9c8c7c6c5c4c3c2c1c0bfbebdbcbbbab9b8b7b6b5b4b3b2b1b0afaeadacabaaa9a8a7a6a5a4a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a898887868584838281807f7e7d7c7b7a797877767574737271706f6e6d6c6b6a696867666564636261605f5e5d5c5b5a595857565554535251504f4e4d4c4b4a494847464544434241403f3e3d3c3b3a393837363534333231302f2e2d2c2b2a292827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100 8 x.val)

private def rb_checkLift : Fin 256 → Fin 64 := fun x => Fin.ofNat _ (packed 0xffef7cefae78df6d74cf2c70ffef7cefae78df6d74cf2c70ffef7cefae78df6d74cf2c70ffef7cefae78df6d74cf2c70ffef7caeaa68df6d748e2860ffef7caeaa68df6d748e2860ffef7caeaa68df6d748e2860ffef7caeaa68df6d748e2860ffef7cefae785d65544d2450ffef7cefae785d65544d2450ffef7cefae785d65544d2450ffef7cefae785d65544d2450ffef7caeaa685d65540c2040ffef7caeaa685d65540c2040ffef7caeaa685d65540c2040ffef7caeaa685d65540c2040 6 x.val)

def checkLift {l : ℕ} (k u i j : Tape l) : Prop := availableLift k u i j → seen k u (fun pos => Fin.ofNat 4 ((u pos).val ||| (j pos).val))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def step_checkLift (w : List (Fin 256)) : M_checkLift.final (run M_checkLift M_checkLift.start w) = (fun x y => !x || y) (M_availableLift.final (run M_availableLift M_availableLift.start (w.map ra_checkLift))) (M_seen.final (run M_seen M_seen.start (w.map rb_checkLift))) := combine M_availableLift M_seen M_checkLift R_checkLift ra_checkLift rb_checkLift (fun x y => !x || y) qa_checkLift qb_checkLift qc_checkLift (by decide +kernel) (by intro q; fin_cases q <;> decide +kernel) (by intro q; fin_cases q <;> decide +kernel) w

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkLift_spec {l : ℕ} (k u i j : Tape l) : accepts M_checkLift (word (fun pos => (Fin.ofNat 256 (1 * (k pos).val + 4 * (u pos).val + 16 * (i pos).val + 64 * (j pos).val)))) ↔ checkLift k u i j := by
  have hr0 : ∀ (k : Digit) (u : Digit) (i : Digit) (j : Digit), ra_checkLift ((Fin.ofNat 256 (1 * (k).val + 4 * (u).val + 16 * (i).val + 64 * (j).val))) = (Fin.ofNat 256 (1 * (k).val + 4 * (u).val + 16 * (i).val + 64 * (j).val)) := by decide +kernel
  have hr1 : ∀ (k : Digit) (u : Digit) (i : Digit) (j : Digit), rb_checkLift ((Fin.ofNat 256 (1 * (k).val + 4 * (u).val + 16 * (i).val + 64 * (j).val))) = (Fin.ofNat 64 (1 * (k).val + 4 * (u).val + 16 * ((Fin.ofNat 4 ((u).val ||| (j).val))).val)) := by decide +kernel
  unfold accepts
  rw [step_checkLift]
  simp only [map_word,hr0,hr1]
  change _ ↔ _
  simp only [checkLift, boolImp]
  exact imp_congr (availableLift_spec k u i j) (seen_spec k u (fun pos => Fin.ofNat 4 ((u pos).val ||| (j pos).val)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkLift_all {l : ℕ} (k u i j : Tape l) : checkLift k u i j := (checkLift_spec k u i j).1 (by unfold accepts; exact (by decide +kernel : ∀ q, M_checkLift.final q = true) _)
def M_validRem : Machine (Fin 64) (Fin 9) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x2222222222222222222222262222222225242222222222222222222222322221,0x2222222222222222222222262222222225222222222222222222222222222221,0x2222222222222222222222222222222222222222222222222222222222222222,0x2222222222222222222222222222222227222222222222222222222222222223,0x2222222222222222222222222222222222222222222222222822222422222222,0x2222222222222222222222222222222222222222222222222222252222222228,0x2222222222222222222222222222222222222222222222222822222622822222,0x2222222222222222222222222222222222222222222222222222272222822222,0x2222222222222222222222222222222222222222222222222222282222822228] : Array Nat).getD (q).val 0) 4 a.val)
  final q := (288 : Nat).testBit q.val

private def R_validRem : Machine (Fin 64) (Fin 24) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x1c8681b86618d8318c6a1c9681b97118d8318c6a1c06f1b8661b58b18c6a1a46819c661948318841,0x1c8631b86618e4318c6a1c9631b97118e4318c6a1c06b1b8661b64b18c6a1a46319c661966318841,0x18c6318c6318c6318c6318d6318d6b18c6318c631ac6b18c631ac6b18c6318c631886318c4318842,0x18c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c63,0x1d0631c86318e4318c6c1d1631c96b18e4318c6c1d46b1c8631ae4b18c6c1d0631cc6318e6318844,0x18c6318c6318c6318c6318d6318d6318c6318c631d86318c631d86318c6318c631946318c4319443,0x1c86318c6618e4318c631c86318c6618e4318c631c86318c6618e4318c631c86318c6618e4318c63,0x18c631b86318c6318c7218d631b96b18c6318c721ac6b1b8631ac6b18c7218c6319c6318c4318853,0x1c86318c6818c6318c631c86318c6818c6318c631c86318c6818c6318c631c86318c6818c6318c63,0x18c631c86318e4318c7218d631c96318e4318c721d8631c8631da4318c7218c631a46318e6319452,0x1c8631b86618e4318c6a1c8631b86618e4318c6a1c8631b86618e4318c6a1c8631b86618e4318c6a,0x18c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c631ad6b1ad6b1ad6b1ad6b,0x1d0631c86318e4318c6c1d0631c86318e4318c6c1d0631c86318e4318c6c1d0631c86318e4318c6c,0x18c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c631b46b1b46b1b46b1b46b,0x18c631b86318c6318c7218c631b86318c6318c7218c631b86318c6318c7218c631b86318c6318c72,0x1c86318c6818c6318c631c86318c6818c6318c631c86318c6818c6318c631dd6b1ad6f1ad6b1ad6b,0x18c631c86318e4318c7218c631c86318e4318c7218c631c86318e4318c721b46b1c06b1b64b1b477,0x1c86318c6618e4318c631c86318c6618e4318c631c86318c6618e4318c631dd6b1ad711aeeb1ad6b,0x18c631c86318e4318c7218c631c86318e4318c7218c631c86318e4318c7218c631c86318e4318c72,0x18c631c86318e4318c7218d631c96b18e4318c721ac6b1c8631ae4b18c7218c631cc6318e6318853,0x18c631d06318e4318c6318c631d06318e4318c6318c631d06318e4318c6318c631d06318e4318c63,0x18c631d06318e4318c6318c631d06318e4318c6318c631d06318e4318c631ad6b1d56b1aeeb1ad6b,0x18c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c631d9631d9631d9631d963,0x18c631c86318e4318c7218c631c86318e4318c7218c631c86318e4318c721ad6b1dd6b1aeeb1ad77] : Array Nat).getD (q).val 0) 5 a.val)
  final q := (0 : Nat).testBit q.val

private def qc_validRem (q : Fin 24) : Fin 9 := Fin.ofNat _ ((#[0,1,2,2,3,2,2,2,2,2,2,2,2,2,2,4,5,6,2,2,2,7,2,8] : Array Nat).getD (q).val 0)

private def qa_validRem (q : Fin 24) : Fin 9 := Fin.ofNat _ ((#[0,1,2,2,3,2,4,5,6,7,1,2,3,2,5,6,7,4,7,7,8,8,2,7] : Array Nat).getD (q).val 0)

private def qb_validRem (q : Fin 24) : Fin 7 := Fin.ofNat _ ((#[0,0,1,2,1,3,2,1,2,3,2,4,2,5,2,4,5,4,2,1,2,4,6,4] : Array Nat).getD (q).val 0)

private def ra_validRem : Fin 64 → Fin 16 := fun x => Fin.ofNat _ (packed 0xfedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210 4 x.val)

private def rb_validRem : Fin 64 → Fin 64 := fun x => Fin.ofNat _ (packed 0xffef7cefae78df6d74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040 6 x.val)

def validRem {l : ℕ} (k x i : Tape l) : Prop := block k x ∧ rembit k x i

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def step_validRem (w : List (Fin 64)) : M_validRem.final (run M_validRem M_validRem.start w) = (fun x y => x && y) (M_block.final (run M_block M_block.start (w.map ra_validRem))) (M_rembit.final (run M_rembit M_rembit.start (w.map rb_validRem))) := combine M_block M_rembit M_validRem R_validRem ra_validRem rb_validRem (fun x y => x && y) qa_validRem qb_validRem qc_validRem (by decide +kernel) (by intro q; fin_cases q <;> decide +kernel) (by intro q; fin_cases q <;> decide +kernel) w

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def validRem_spec {l : ℕ} (k x i : Tape l) : accepts M_validRem (word (fun pos => (Fin.ofNat 64 (1 * (k pos).val + 4 * (x pos).val + 16 * (i pos).val)))) ↔ validRem k x i := by
  have hr0 : ∀ (k : Digit) (x : Digit) (i : Digit), ra_validRem ((Fin.ofNat 64 (1 * (k).val + 4 * (x).val + 16 * (i).val))) = (Fin.ofNat 16 (1 * (k).val + 4 * (x).val)) := by decide +kernel
  have hr1 : ∀ (k : Digit) (x : Digit) (i : Digit), rb_validRem ((Fin.ofNat 64 (1 * (k).val + 4 * (x).val + 16 * (i).val))) = (Fin.ofNat 64 (1 * (k).val + 4 * (x).val + 16 * (i).val)) := by decide +kernel
  unfold accepts
  rw [step_validRem]
  simp only [map_word,hr0,hr1]
  change _ ↔ _
  simp only [validRem, Bool.and_eq_true]
  exact and_congr (block_spec k x) (rembit_spec k x i)

def M_smallerRem : Machine (Fin 256) (Fin 10) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x2222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222252222422222222222222222222222622222222222222222222222222222222225222242222222222222222222222222222222222222222222222222222222222322221,0x2222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222422222222222222222222222622222222222222222222222222222222222222242222222222222222222222222222222222222222222222222222222222222221,0x2222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222,0x2222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222522222222222222222222222222222222222222222222222222222222222222252222222222222222222222222222222222222222222222222222222222222223,0x2222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222262222222227222222222222222222222222222224,0x2222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222228222222222222222222222222222225,0x2222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222922222622922222,0x2222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222272222222229,0x2222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222282222922222,0x2222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222292222922229] : Array Nat).getD (q).val 0) 4 a.val)
  final q := (640 : Nat).testBit q.val

private def R_smallerRem : Machine (Fin 256) (Fin 31) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x8c6318c6318c6318c6318c6318c6358c6318c6318d2338c6318c6318c6318c6318c6318c6518c6306b5ad6b5ad6b5ad6b5ad4a5294a52f4a5294a5294b12b4a5294a5294a5294a5294a5294a5494a5286b5ad6b5ad6b5ad6b5ad6b5ad6b5ae6b5ad6b5ad4b12b4a5294a5294a5294a5294a5294a5494a52821084210842108421084210842108721084210842188521084210842108410842108421086210841,0x8c6318c6318c6318c6318c6318c6358c6318c6318d2318c6318c6318c6318c6318c6318c6318c6306b5ad6b5ad6b5ad6b5ad4a5294a52f4a5294a5294b1294a5294a5294a5294a5294a5294a5294a5286b5ad6b5ad6b5ad6b5ad6b5ad6b5ae6b5ad6b5ad4b1294a5294a5294a5294a5294a5294a5294a52821084210842108421084210842108721084210842188421084210842108410842108421084210841,0x8c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6316b5ad6b5ad6b5ad6b5ad4a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5296b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad4a5294a5294a5294a5294a5294a5294a5294a52921084210842108421084210842108421084210842108421084210842108410842108421084210842,0x8c6318c6318c6318c6318c6318c6318c6318c6318e2318c6318c6318c6318c6318c6318c6318c6326b5ad6b5ad6b5ad6b5ad4a5294a5294a5294a5294dd294a5294a5294a5294a5294a5294a5294a52a6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad4dd294a5294a5294a5294a5294a5294a5294a52a21084210842108421084210842108421084210842588421084210842108410842108421084210843,0x8c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6316b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad4a5294a5294a5294a5294a5294a5294a5294a5296b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad4a5294a5294a5294a52921084210842108421084210842108421084210842108421084210842108421084210842108421084,0x8c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318ee318c6338c6318c6316b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad4a5294a5294a5294a5294e9294a52b4a5294a5296b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad4e9294a52b4a5294a52921084210842108421084210842108421084210842108421084210842108426484210852108421084,0x8c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318d2318c6318c63b6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad4a5294a5294a5294a5294a5294b1294a5294a53a6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad4a5294b1294a5294a53a21084210842108421084210842108421084210842108421084210842108421084218842108421099,0x8c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318ee318c6358c7718c6316b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad4a5294a5294a5294a5294e9294a52f4a7494a5296b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad4e9294a52f4a7494a52921084210842108421084210842108421084210842108421084210842108426484210872132421084,0x8c6318c6318c6318c6318c6318c6358c6318c6318d2318c6318c6318c6318c6318c6318c6318c6308c6318c6318c6318c6318c6318c6358c6318c6318d2318c6318c6318c6318c6318c6318c6318c6308c6318c6318c6318c6318c6318c6358c6318c6318d2318c6318c6318c6318c6318c6318c6318c6306b5ad6b5ad6b5ad6b5ad6b5ad6b5ae6b5ad6b5ad6f1ad6b5ad6b5ad6b5ad4a5294a5294a5294a528,0x8c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6316b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad4a5294a5294a5294a529,0x8c6318c6318c6318c6318c6318c6318c6318c6318e2318c6318c6318c6318c6318c6318c6318c6328c6318c6318c6318c6318c6318c6318c6318c6318e2318c6318c6318c6318c6318c6318c6318c6328c6318c6318c6318c6318c6318c6318c6318c6318e2318c6318c6318c6318c6318c6318c6318c6326b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6f5ad6b5ad6b5ad6b5ad4a5294a5294a5294a52a,0x8c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318ee318c6338c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318ee318c6338c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318ee318c6338c6318c6316b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad4e9294a52b4a5294a529,0x8c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318d2318c6318c63b8c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318d2318c6318c63b8c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318d2318c6318c63b6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad4a5294b1294a5294a53a,0x8c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6316b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad,0x8c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318ee318c6358c7718c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318ee318c6358c7718c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318ee318c6358c7718c6316b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6f9ad6b5ae6b7cd6b5ad,0x8c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318ee318c6358c7718c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318ee318c6358c7718c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318ee318c6358c7718c6316b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad4e9294a52f4a7494a529,0x8c6318c6318c6318c6318c6318c6358c6318c6318d2318c6318c6318c6318c6318c6318c6318c6308c6318c6318c6318c6318c6318c6358c6318c6318d2318c6318c6318c6318c6318c6318c6318c6308c6318c6318c6318c6318c6318c6358c6318c6318d2318c6318c6318c6318c6318c6318c6318c6308c6318c6318c6318c6318c6318c6358c6318c6318d2318c6318c6318c6318c6318c6318c6318c630,0x8c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c631,0x8c6318c6318c6318c6318c6318c6318c6318c6318e2318c6318c6318c6318c6318c6318c6318c6328c6318c6318c6318c6318c6318c6318c6318c6318e2318c6318c6318c6318c6318c6318c6318c6328c6318c6318c6318c6318c6318c6318c6318c6318e2318c6318c6318c6318c6318c6318c6318c6328c6318c6318c6318c6318c6318c6318c6318c6318e2318c6318c6318c6318c6318c6318c6318c632,0x8c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318ee318c6338c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318ee318c6338c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318ee318c6338c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318ee318c6338c6318c631,0x8c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318d2318c6318c63b8c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318d2318c6318c63b8c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318d2318c6318c63b8c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318d2318c6318c63b,0x8c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318ee318c6358c7718c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318ee318c6358c7718c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318ee318c6358c7718c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318ee318c6358c7718c631,0x8c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318e2318c7718c6316b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad4a5294a5294a5294a5294a5294dd294a7494a5296b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad4a5294dd294a7494a52921084210842108421084210842108421084210842108421084210842108421084258842132421084,0x8c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318e2318c7718c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318e2318c7718c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318e2318c7718c6316b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad4a5294dd294a7494a529,0x8c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318e2318c7718c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318e2318c7718c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318e2318c7718c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318e2318c7718c631,0x8c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318ee318c7718c63b6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad4a5294a5294a5294a5294a5294e9294a7494a53a6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad4a5294e9294a7494a53a21084210842108421084210842108421084210842108421084210842108421084264842132421099,0x8c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318ee318c7718c63b8c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318ee318c7718c63b8c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318ee318c7718c63b6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad4a5294e9294a7494a53a,0x8c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318ee318c7718c63b8c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318ee318c7718c63b8c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318ee318c7718c63b8c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318ee318c7718c63b,0x8c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318d2318c6318c63b8c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318d2318c6318c63b8c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318d2318c6318c63b6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6f1ad6b5ad6b5be,0x8c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318e2318c7718c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318e2318c7718c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318e2318c7718c6316b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6f5ad6b7cd6b5ad,0x8c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318ee318c7718c63b8c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318ee318c7718c63b8c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318ee318c7718c63b6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6f9ad6b7cd6b5be] : Array Nat).getD (q).val 0) 5 a.val)
  final q := (0 : Nat).testBit q.val

private def qc_smallerRem (q : Fin 31) : Fin 10 := Fin.ofNat _ ((#[0,1,2,3,2,2,2,2,4,2,5,2,2,2,6,2,2,2,2,2,2,2,2,2,2,2,2,2,7,8,9] : Array Nat).getD (q).val 0)

private def qa_smallerRem (q : Fin 31) : Fin 9 := Fin.ofNat _ ((#[0,1,2,3,2,4,5,6,1,2,3,4,5,2,6,6,1,2,3,4,5,6,7,7,7,8,8,8,5,7,8] : Array Nat).getD (q).val 0)

private def qb_smallerRem (q : Fin 31) : Fin 5 := Fin.ofNat _ ((#[0,0,0,0,1,1,1,1,2,2,2,2,2,3,3,2,4,4,4,4,4,4,1,2,4,1,2,4,3,3,3] : Array Nat).getD (q).val 0)

private def ra_smallerRem : Fin 256 → Fin 64 := fun x => Fin.ofNat _ (packed 0xffef7cefae78df6d74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040ffef7cefae78df6d74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040ffef7cefae78df6d74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040ffef7cefae78df6d74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040 6 x.val)

private def rb_smallerRem : Fin 256 → Fin 16 := fun x => Fin.ofNat _ (packed 0xffffffffffffffffeeeeeeeeeeeeeeeeddddddddddddddddccccccccccccccccbbbbbbbbbbbbbbbbaaaaaaaaaaaaaaaa9999999999999999888888888888888877777777777777776666666666666666555555555555555544444444444444443333333333333333222222222222222211111111111111110000000000000000 4 x.val)

def smallerRem {l : ℕ} (k x i j : Tape l) : Prop := validRem k x i ∧ lowerOne i j

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def step_smallerRem (w : List (Fin 256)) : M_smallerRem.final (run M_smallerRem M_smallerRem.start w) = (fun x y => x && y) (M_validRem.final (run M_validRem M_validRem.start (w.map ra_smallerRem))) (M_lowerOne.final (run M_lowerOne M_lowerOne.start (w.map rb_smallerRem))) := combine M_validRem M_lowerOne M_smallerRem R_smallerRem ra_smallerRem rb_smallerRem (fun x y => x && y) qa_smallerRem qb_smallerRem qc_smallerRem (by decide +kernel) (by intro q; fin_cases q <;> decide +kernel) (by intro q; fin_cases q <;> decide +kernel) w

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def smallerRem_spec {l : ℕ} (k x i j : Tape l) : accepts M_smallerRem (word (fun pos => (Fin.ofNat 256 (1 * (k pos).val + 4 * (x pos).val + 16 * (i pos).val + 64 * (j pos).val)))) ↔ smallerRem k x i j := by
  have hr0 : ∀ (k : Digit) (x : Digit) (i : Digit) (j : Digit), ra_smallerRem ((Fin.ofNat 256 (1 * (k).val + 4 * (x).val + 16 * (i).val + 64 * (j).val))) = (Fin.ofNat 64 (1 * (k).val + 4 * (x).val + 16 * (i).val)) := by decide +kernel
  have hr1 : ∀ (k : Digit) (x : Digit) (i : Digit) (j : Digit), rb_smallerRem ((Fin.ofNat 256 (1 * (k).val + 4 * (x).val + 16 * (i).val + 64 * (j).val))) = (Fin.ofNat 16 (1 * (i).val + 4 * (j).val)) := by decide +kernel
  unfold accepts
  rw [step_smallerRem]
  simp only [map_word,hr0,hr1]
  change _ ↔ _
  simp only [smallerRem, Bool.and_eq_true]
  exact and_congr (validRem_spec k x i) (lowerOne_spec i j)

def M_availableRem : Machine (Fin 256) (Fin 5) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249251249249249249249249249249249249249249249249249249249,0x249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249,0x2492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492c924924924924924924924a,0x2492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492c9261249,0x24924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924930926124c] : Array Nat).getD (q).val 0) 3 a.val)
  final q := (16 : Nat).testBit q.val

private def R_availableRem : Machine (Fin 256) (Fin 14) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x2222555555555555222255555555555522225555555555552222555555555555222222225555555522222222555555552222222255555555222222225585555422225555222255552222555722225555222255552222555522225555226255542222222222222222222222222222222222222222222222222222222222322221,0x2222555555555555222255555555555522225555555555552222555555555555222222225555555522222222555555552222222255555555222222225555555422225555222255552222555722225555222255552222555522225555222255542222222222222222222222222222222222222222222222222222222222222221,0x2222555555555555222255555555555522225555555555552222555555555555222222225555555522222222555555552222222255555555222222225555555522225555222255552222555522225555222255552222555522225555222255552222222222222222222222222222222222222222222222222222222222222222,0x2222555555555555222255555555555522225555555555552222555555555555222222225555555522222222555555552222222255555555222222225555555822225555222255552222555522225555222255552222555522225555222255582222222222222222222222222222222222222222222222222222222222222223,0x5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555575555555559555555555555555555555555555554,0x5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555,0x222255555555555522225555555555552222555555555555222255555555555522222222555555552222222255555555222222225555555522222222555555552222555522225555222255552222555522225555222255552222555522225555222222222222222222222222222222222a222222222222222222222222222226,0x5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555b55555755b55555,0x555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555c555555555555555555555555555558,0x555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555559555555555b,0x22225555555555552222555555555555222255555555555522225555555555552222222255555555222222225555555522222222555555552222222255555555222255552222555522225555222255552222555522225555222255552222555522222222222222222222222222222222222222222222222222222a2222d22222,0x55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555b5555b5555b,0x55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555c5555b55555,0x22225555555555552222555555555555222255555555555522225555555555552222222255555555222222225555555522222222555555552222222255555555222255552222555522225555222255552222555522225555222255552222555522222222222222222222222222222222222222222222222222222d2222d2222d] : Array Nat).getD (q).val 0) 4 a.val)
  final q := (0 : Nat).testBit q.val

private def qc_availableRem (q : Fin 14) : Fin 5 := Fin.ofNat _ ((#[0,1,1,1,1,1,2,1,1,1,3,1,1,4] : Array Nat).getD (q).val 0)

private def qa_availableRem (q : Fin 14) : Fin 10 := Fin.ofNat _ ((#[0,1,2,3,4,2,5,6,5,7,8,9,8,9] : Array Nat).getD (q).val 0)

private def qb_availableRem (q : Fin 14) : Fin 2 := Fin.ofNat _ ((#[0,0,0,0,1,1,0,1,1,1,0,1,1,0] : Array Nat).getD (q).val 0)

private def ra_availableRem : Fin 256 → Fin 256 := fun x => Fin.ofNat _ (packed 0xfffefdfcfbfaf9f8f7f6f5f4f3f2f1f0efeeedecebeae9e8e7e6e5e4e3e2e1e0dfdedddcdbdad9d8d7d6d5d4d3d2d1d0cfcecdcccbcac9c8c7c6c5c4c3c2c1c0bfbebdbcbbbab9b8b7b6b5b4b3b2b1b0afaeadacabaaa9a8a7a6a5a4a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a898887868584838281807f7e7d7c7b7a797877767574737271706f6e6d6c6b6a696867666564636261605f5e5d5c5b5a595857565554535251504f4e4d4c4b4a494847464544434241403f3e3d3c3b3a393837363534333231302f2e2d2c2b2a292827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100 8 x.val)

private def rb_availableRem : Fin 256 → Fin 16 := fun x => Fin.ofNat _ (packed 0xffffbbbb77773333ffffbbbb77773333ffffbbbb77773333ffffbbbb77773333eeeeaaaa66662222eeeeaaaa66662222eeeeaaaa66662222eeeeaaaa66662222dddd999955551111dddd999955551111dddd999955551111dddd999955551111cccc888844440000cccc888844440000cccc888844440000cccc888844440000 4 x.val)

def availableRem {l : ℕ} (k x i j : Tape l) : Prop := smallerRem k x i j ∧ sub j x

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def step_availableRem (w : List (Fin 256)) : M_availableRem.final (run M_availableRem M_availableRem.start w) = (fun x y => x && y) (M_smallerRem.final (run M_smallerRem M_smallerRem.start (w.map ra_availableRem))) (M_sub.final (run M_sub M_sub.start (w.map rb_availableRem))) := combine M_smallerRem M_sub M_availableRem R_availableRem ra_availableRem rb_availableRem (fun x y => x && y) qa_availableRem qb_availableRem qc_availableRem (by decide +kernel) (by intro q; fin_cases q <;> decide +kernel) (by intro q; fin_cases q <;> decide +kernel) w

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def availableRem_spec {l : ℕ} (k x i j : Tape l) : accepts M_availableRem (word (fun pos => (Fin.ofNat 256 (1 * (k pos).val + 4 * (x pos).val + 16 * (i pos).val + 64 * (j pos).val)))) ↔ availableRem k x i j := by
  have hr0 : ∀ (k : Digit) (x : Digit) (i : Digit) (j : Digit), ra_availableRem ((Fin.ofNat 256 (1 * (k).val + 4 * (x).val + 16 * (i).val + 64 * (j).val))) = (Fin.ofNat 256 (1 * (k).val + 4 * (x).val + 16 * (i).val + 64 * (j).val)) := by decide +kernel
  have hr1 : ∀ (k : Digit) (x : Digit) (i : Digit) (j : Digit), rb_availableRem ((Fin.ofNat 256 (1 * (k).val + 4 * (x).val + 16 * (i).val + 64 * (j).val))) = (Fin.ofNat 16 (1 * (j).val + 4 * (x).val)) := by decide +kernel
  unfold accepts
  rw [step_availableRem]
  simp only [map_word,hr0,hr1]
  change _ ↔ _
  simp only [availableRem, Bool.and_eq_true]
  exact and_congr (smallerRem_spec k x i j) Iff.rfl

def M_checkRem : Machine (Fin 256) (Fin 1) where
  start := 0
  next _q a := Fin.ofNat _ (packed (0) 1 a.val)
  final q := (1 : Nat).testBit q.val

private def R_checkRem : Machine (Fin 256) (Fin 32) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x1084e1084e1084e108411084e1084e1084e108411084e1084e1084e108411084e1084e1084e10841296431084e2948310841296431084e2948310841296431084e2948310841296431084e29483108414c4f04a0e61084e108414c4f04a0e61084e108414c4f04a0e61084e108414c4f04a0e6109ee108416b16a4a0e629483108416b16a4a0e629483108416b16a4a0e629483108416b16a4a0e62948310841,0x1084e1084e1084e108411084e1084e1084e108411084e1084e1084e108411084e1084e1084e10841ad6d31084ead69310841ad6d31084ead69310841ad6d31084ead69310841ad6d31084ead693108414c4f04a0e61084e108414c4f04a0e61084e108414c4f04a0e61084e108414c4f04a0e61084e10841ad2734a0e6ad69310841ad2734a0e6ad69310841ad2734a0e6ad69310841ad2734a0e6ad69310841,0x10842108421084210842108421084210842108421084210842108421084210842108421084210842ad6b310842ad6b310842ad6b310842ad6b310842ad6b310842ad6b310842ad6b310842ad6b3108424a4e74a4e710842108424a4e74a4e710842108424a4e74a4e710842108424a4e74a4e71084210842ad6734a4e7ad6b310842ad6734a4e7ad6b310842ad6734a4e7ad6b310842ad6734a4e7ad6b310842,0x294a3294a3294a3294a3294a3294a3294a3294a3294a3294a3294a3294a3294a3294a3294a3294a3ad673294a3ad673294a3ad673294a3ad673294a3ad673294a3ad673294a3ad673294a3ad673294a3ace73ace73294a3294a3ace73ace73294a3294a3ace73ace73294a3294a3ace73ace73294a3294a3c5ef7ace73ad673294a3c5ef7ace73ad673294a3c5ef7ace73ad673294a3c5ef7ace73ad673294a3,0x294b2294b2294b2294a4294b2294b2294b2294a4294b2294b2294b2294a4294b2294b2294b2294a4ad6d3294b2ad693294a4ad6d3294b2ad693294a4ad6d3294b2ad693294a4ad6d3294b2ad693294a4ada73ad273294b2294a4ada73ad273294b2294a4ada73ad273294b2294a4ada73ad273294b2294a4c66f7ad273ad693294a4c66f7ad273ad693294a4c66f7ad273ad693294a4c66f7ad273ad693294a4,0x294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5ad6b3294a5ad6b3294a5ad6b3294a5ad6b3294a5ad6b3294a5ad6b3294a5ad6b3294a5ad6b3294a5ad673ad673294a5294a5ad673ad673294a5294a5ad673ad673294a5294a5ad673ad673294a5294a5c62f7ad673ad6b3294a5c62f7ad673ad6b3294a5c62f7ad673ad6b3294a5c62f7ad673ad6b3294a5,0xad6b3ad6b3ad6b3ad6b3ad6b3ad6b3ad6b3ad6b3ad6b3ad6b3ad6b3ad6b3ad6b3ad6b3ad6b3ad6b3ad6d3ad6b3ad693ad6b3ad6d3ad6b3ad693ad6b3ad6d3ad6b3ad693ad6b3ad6d3ad6b3ad693ad6b349cf049ce6ad6b3ad6b349cf049ce6ad6b3ad6b349cf049ce6ad6b3ad6b349cf049ce6ad6b3ad6b3ad27349ce6ad693ad6b3ad27349ce6ad693ad6b3ad27349ce6ad693ad6b3ad27349ce6ad693ad6b3,0xad6b3ad6b3ad6b3ad6b3ad6b3ad6b3ad6b3ad6b3ad6b3ad6b3ad6b3ad6b3ad6b3ad6b3ad6b3ad6b3ad6b3ad6b3ad6b3ad6b3ad6b3ad6b3ad6b3ad6b3ad6b3ad6b3ad6b3ad6b3ad6b3ad6b3ad6b3ad6b349ce749ce7ad6b3ad6b349ce749ce7ad6b3ad6b349ce749ce7ad6b3ad6b349ce749ce7ad6b3ad6b3ad67349ce7ad6b3ad6b3ad67349ce7ad6b3ad6b3ad67349ce7ad6b3ad6b3ad67349ce7ad6b3ad6b3,0xad6b6ad6b6ad6b6ad6b4ad6b6ad6b6ad6b6ad6b4ad6b6ad6b6ad6b6ad6b4ad6b6ad6b6ad6b6ad6b4ad6b3ad6b6ad6b3ad6b4ad6b3ad6b6ad6b3ad6b4ad6b3ad6b6ad6b3ad6b4ad6b3ad6b6ad6b3ad6b44c4e74a0e7ad6b6ad6b44c4e74a0e7ad6b6ad6b44c4e74a0e7ad6b6ad6b44c4e74a0e7ad6b6ad6b4ad6734a0e7ad6b3ad6b4ad6734a0e7ad6b3ad6b4ad6734a0e7ad6b3ad6b4ad6734a0e7ad6b3ad6b4,0xad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b3ad6b5ad6b3ad6b5ad6b3ad6b5ad6b3ad6b5ad6b3ad6b5ad6b3ad6b5ad6b3ad6b5ad6b3ad6b54a4e74a4e7ad6b5ad6b54a4e74a4e7ad6b5ad6b54a4e74a4e7ad6b5ad6b54a4e74a4e7ad6b5ad6b5ad6734a4e7ad6b3ad6b5ad6734a4e7ad6b3ad6b5ad6734a4e7ad6b3ad6b5ad6734a4e7ad6b3ad6b5,0xad6b3ad6b3ad6b3ad6b3ad6b3ad6b3ad6b3ad6b3ad6b3ad6b3ad6b3ad6b3ad6b3ad6b3ad6b3ad6b3ad673ad6b3ad673ad6b3ad673ad6b3ad673ad6b3ad673ad6b3ad673ad6b3ad673ad6b3ad673ad6b36ad7a6ad6aad6b3ad6b36ad7a6ad6aad6b3ad6b36ad7a6ad6aad6b3ad6b36ad7a6ad6aad6b3ad6b3ad2736ad6aad673ad6b3ad2736ad6aad673ad6b3ad2736ad6aad673ad6b3ad2736ad6aad673ad6b3,0xad6b3ad6b3ad6b3ad6b3ad6b3ad6b3ad6b3ad6b3ad6b3ad6b3ad6b3ad6b3ad6b3ad6b3ad6b3ad6b3ad673ad6b3ad673ad6b3ad673ad6b3ad673ad6b3ad673ad6b3ad673ad6b3ad673ad6b3ad673ad6b36ad6b6ad6bad6b3ad6b36ad6b6ad6bad6b3ad6b36ad6b6ad6bad6b3ad6b36ad6b6ad6bad6b3ad6b3ad6736ad6bad673ad6b3ad6736ad6bad673ad6b3ad6736ad6bad673ad6b3ad6736ad6bad673ad6b3,0xad6b6ad6b6ad6b6ad6b4ad6b6ad6b6ad6b6ad6b4ad6b6ad6b6ad6b6ad6b4ad6b6ad6b6ad6b6ad6b4ad6d3ad6b6ad693ad6b4ad6d3ad6b6ad693ad6b4ad6d3ad6b6ad693ad6b4ad6d3ad6b6ad693ad6b46ed6b6b16bad6b6ad6b46ed6b6b16bad6b6ad6b46ed6b6b16bad6b6ad6b46ed6b6b16bad6b6ad6b4ad6736b16bad693ad6b4ad6736b16bad693ad6b4ad6736b16bad693ad6b4ad6736b16bad693ad6b4,0xad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b3ad6b5ad6b3ad6b5ad6b3ad6b5ad6b3ad6b5ad6b3ad6b5ad6b3ad6b5ad6b3ad6b5ad6b3ad6b56b56b6b56bad6b5ad6b56b56b6b56bad6b5ad6b56b56b6b56bad6b5ad6b56b56b6b56bad6b5ad6b5ad6736b56bad6b3ad6b5ad6736b56bad6b3ad6b5ad6736b56bad6b3ad6b5ad6736b56bad6b3ad6b5,0x1084e1084e1084e1084e1084e1084e1084e1084e1084e1084e1084e1084e1084e1084e1084e1084ead6d31084ead6d31084ead6d31084ead6d31084ead6d31084ead6d31084ead6d31084ead6d31084e4c4f04c4f01084e1084e4c4f04c4f01084e1084e4c4f04c4f01084e1084e4c4f04c4f01084e1084eada734c4f0ad6d31084eada734c4f0ad6d31084eada734c4f0ad6d31084eada734c4f0ad6d31084e,0x10842108421084210842108421084210842108421084210842108421084210842108421084210842ad6b310842ad6b310842ad6b310842ad6b310842ad6b310842ad6b310842ad6b310842ad6b3108424a4e74a4e710842108424a4e74a4e710842108424a4e74a4e710842108424a4e74a4e71084210842ad6734a4e7ad6b310842ad6734a4e7ad6b310842af2734a4e7ad6b310842ad6734a4e7ad6b31084f,0xad6b3ad6b3ad6b3ad6b3ad6b3ad6b3ad6b3ad6b3ad6b3ad6b3ad6b3ad6b3ad6b3ad6b3ad6b3ad6b3ad6d3ad6b3ad6d3ad6b3ad6d3ad6b3ad6d3ad6b3ad6d3ad6b3ad6d3ad6b3ad6d3ad6b3ad6d3ad6b349cf049cf0ad6b3ad6b349cf049cf0ad6b3ad6b349cf049cf0ad6b3ad6b349cf049cf0ad6b3ad6b3ada7349cf0ad6d3ad6b3ada7349cf0ad6d3ad6b3ada7349cf0ad6d3ad6b3ada7349cf0ad6d3ad6b3,0xad6b6ad6b6ad6b6ad6b6ad6b6ad6b6ad6b6ad6b6ad6b6ad6b6ad6b6ad6b6ad6b6ad6b6ad6b6ad6b6ad6b3ad6b6ad6b3ad6b6ad6b3ad6b6ad6b3ad6b6ad6b3ad6b6ad6b3ad6b6ad6b3ad6b6ad6b3ad6b64c4e74c4e7ad6b6ad6b64c4e74c4e7ad6b6ad6b64c4e74c4e7ad6b6ad6b64c4e74c4e7ad6b6ad6b6ad6734c4e7ad6b3ad6b6ad6734c4e7ad6b3ad6b6ad6734c4e7ad6b3ad6b6ad6734c4e7ad6b3ad6b6,0x294b2294b2294b2294b2294b2294b2294b2294b2294b2294b2294b2294b2294b2294b2294b2294b2ad6d3294b2ad6d3294b2ad6d3294b2ad6d3294b2ad6d3294b2ad6d3294b2ad6d3294b2ad6d3294b2ada73ada73294b2294b2ada73ada73294b2294b2ada73ada73294b2294b2ada73ada73294b2294b2c76f7ada73ad6d3294b2c76f7ada73ad6d3294b2c76f7ada73ad6d3294b2c76f7ada73ad6d3294b2,0xad6b3ad6b3ad6b3ad6b3ad6b3ad6b3ad6b3ad6b3ad6b3ad6b3ad6b3ad6b3ad6b3ad6b3ad6b3ad6b3ad673ad6b3ad673ad6b3ad673ad6b3ad673ad6b3ad673ad6b3ad673ad6b3ad673ad6b3ad673ad6b3ace73ace73ad6b3ad6b3ace73ace73ad6b3ad6b3ace73ace73ad6b3ad6b3ace73ace73ad6b3ad6b3f7bdeace73ad673ad6b3f7bdeace73ad673ad6b3f7bdeace73ad673ad6b3f7bdeace73ad673ad6b3,0xad6b6ad6b6ad6b6ad6b4ad6b6ad6b6ad6b6ad6b4ad6b6ad6b6ad6b6ad6b4ad6b6ad6b6ad6b6ad6b4ad6d3ad6b6ad693ad6b4ad6d3ad6b6ad693ad6b4ad6d3ad6b6ad693ad6b4ad6d3ad6b6ad693ad6b4ada73ad273ad6b6ad6b4ada73ad273ad6b6ad6b4ada73ad273ad6b6ad6b4ada73ad273ad6b6ad6b4f7bdead273ad693ad6b4f7bdead273ad693ad6b4f7bdead273ad693ad6b4f7bdead273ad693ad6b4,0xad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b3ad6b5ad6b3ad6b5ad6b3ad6b5ad6b3ad6b5ad6b3ad6b5ad6b3ad6b5ad6b3ad6b5ad6b3ad6b5ad673ad673ad6b5ad6b5ad673ad673ad6b5ad6b5ad673ad673ad6b5ad6b5ad673ad673ad6b5ad6b5f7bdead673ad6b3ad6b5f7bdead673ad6b3ad6b5f7bdead673ad6b3ad6b5f7bdead673ad6b3ad6b5,0xad6b6ad6b6ad6b6ad6b6ad6b6ad6b6ad6b6ad6b6ad6b6ad6b6ad6b6ad6b6ad6b6ad6b6ad6b6ad6b6ad6d3ad6b6ad6d3ad6b6ad6d3ad6b6ad6d3ad6b6ad6d3ad6b6ad6d3ad6b6ad6d3ad6b6ad6d3ad6b6ada73ada73ad6b6ad6b6ada73ada73ad6b6ad6b6ada73ada73ad6b6ad6b6ada73ada73ad6b6ad6b6f7bdeada73ad6d3ad6b6f7bdeada73ad6d3ad6b6f7bdeada73ad6d3ad6b6f7bdeada73ad6d3ad6b6,0xf7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdead673f7bdead673f7bdead673f7bdead673f7bdead673f7bdead673f7bdead673f7bdead673f7bdec5ef7c5ef7f7bdef7bdec5ef7c5ef7f7bdef7bdec5ef7c5ef7f7bdef7bdec5ef7c5ef7f7bdef7bdef7bdec5ef7ad673f7bdef7bdec5ef7ad673f7bdef7bdec5ef7ad673f7bdef7bdec5ef7ad673f7bde,0xf7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdead6b3f7bdead6b3f7bdead6b3f7bdead6b3f7bdead6b3f7bdead6b3f7bdead6b3f7bdead6b3f7bdec62f7c62f7f7bdef7bdec62f7c62f7f7bdef7bdec62f7c62f7f7bdef7bdec62f7c62f7f7bdef7bdef7bdec62f7ad6b3f7bdef7bdec62f7ad6b3f7bdef7bdec62f7ad6b3f7bdef7bdec62f7ad6b3f7bde,0xf7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdead6d3f7bdead693f7bdead6d3f7bdead693f7bdead6d3f7bdead693f7bdead6d3f7bdead693f7bdec76f7c66f7f7bdef7bdec76f7c66f7f7bdef7bdec76f7c66f7f7bdef7bdec76f7c66f7f7bdef7bdef7bdec66f7ad693f7bdef7bdec66f7ad693f7bdef7bdec66f7ad693f7bdef7bdec66f7ad693f7bde,0xad6b3ad6b3ad6b3ad6b3ad6b3ad6b3ad6b3ad6b3ad6b3ad6b3ad6b3ad6b3ad6b3ad6b3ad6b3ad6b3ad673ad6b3ad673ad6b3ad673ad6b3ad673ad6b3ad673ad6b3ad673ad6b3ad673ad6b3ad673ad6b36ad7a6ad7aad6b3ad6b36ad7a6ad7aad6b3ad6b36ad7a6ad7aad6b3ad6b36ad7a6ad7aad6b3ad6b3ada736ad7aad673ad6b3ada736ad7aad673ad6b3ada736ad7aad673ad6b3ada736ad7aad673ad6b3,0xad6b6ad6b6ad6b6ad6b6ad6b6ad6b6ad6b6ad6b6ad6b6ad6b6ad6b6ad6b6ad6b6ad6b6ad6b6ad6b6ad6d3ad6b6ad6d3ad6b6ad6d3ad6b6ad6d3ad6b6ad6d3ad6b6ad6d3ad6b6ad6d3ad6b6ad6d3ad6b66ed6b6ed6bad6b6ad6b66ed6b6ed6bad6b6ad6b66ed6b6ed6bad6b6ad6b66ed6b6ed6bad6b6ad6b6ad6736ed6bad6d3ad6b6ad6736ed6bad6d3ad6b6ad6736ed6bad6d3ad6b6ad6736ed6bad6d3ad6b6,0xad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b3ad6b5ad6b3ad6b5ad6b3ad6b5ad6b3ad6b5ad6b3ad6b5ad6b3ad6b5ad6b3ad6b5ad6b3ad6b5ad673ad673ad6b5ad6b5ad673ad673ad6b5ad6b5ad673ad673ad6b5ad6b5ad673ad673ad6b5ad6b5f7bdead673ad6b3ad6b5f7bdead673ad6b3ad6b5f7bdead673ad6b3ad6b5f7bdeaf273ad7f3ad6b5,0xf7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdead6d3f7bdead6d3f7bdead6d3f7bdead6d3f7bdead6d3f7bdead6d3f7bdead6d3f7bdead6d3f7bdec76f7c76f7f7bdef7bdec76f7c76f7f7bdef7bdec76f7c76f7f7bdef7bdec76f7c76f7f7bdef7bdef7bdec76f7ad6d3f7bdef7bdec76f7ad6d3f7bdef7bdec76f7ad6d3f7bdef7bdec76f7ad6d3f7bde,0xf7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde,0xad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b3ad6b5ad6b3ad6b5ad6b3ad6b5ad6b3ad6b5ad6b3ad6b5ad6b3ad6b5ad6b3ad6b5ad6b3ad6b5ad673ad673ad6b5ad6b5ad673ad673ad6b5ad6b5ad673ad673ad6b5ad6b5ad673ad673ad6b5ad6b5f7bdead673ad6b3ad6b5f7bdead673ad6b3ad6b5f7bdead673ad6b3ad6b5f7bdeafe73ad7f3ad6bf] : Array Nat).getD (q).val 0) 5 a.val)
  final q := (0 : Nat).testBit q.val

private def qc_checkRem (_q : Fin 32) : Fin 1 := Fin.ofNat _ (0)

private def qa_checkRem (q : Fin 32) : Fin 5 := Fin.ofNat _ ((#[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,3,1,1,4] : Array Nat).getD (q).val 0)

private def qb_checkRem (q : Fin 32) : Fin 29 := Fin.ofNat _ ((#[0,1,2,4,5,6,8,9,10,11,14,15,16,17,3,2,12,13,7,18,19,20,21,22,23,24,26,27,20,25,28,20] : Array Nat).getD (q).val 0)

private def ra_checkRem : Fin 256 → Fin 256 := fun x => Fin.ofNat _ (packed 0xfffefdfcfbfaf9f8f7f6f5f4f3f2f1f0efeeedecebeae9e8e7e6e5e4e3e2e1e0dfdedddcdbdad9d8d7d6d5d4d3d2d1d0cfcecdcccbcac9c8c7c6c5c4c3c2c1c0bfbebdbcbbbab9b8b7b6b5b4b3b2b1b0afaeadacabaaa9a8a7a6a5a4a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a898887868584838281807f7e7d7c7b7a797877767574737271706f6e6d6c6b6a696867666564636261605f5e5d5c5b5a595857565554535251504f4e4d4c4b4a494847464544434241403f3e3d3c3b3a393837363534333231302f2e2d2c2b2a292827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100 8 x.val)

private def rb_checkRem : Fin 256 → Fin 64 := fun x => Fin.ofNat _ (packed 0x3ce34c2ca2481c61440c20403ce34c2ca2481c61440c20403ce34c2ca2481c61440c20403ce34c2ca2481c61440c20407de75c2ca2485d65540c20407de75c2ca2485d65540c20407de75c2ca2485d65540c20407de75c2ca2485d65540c2040beeb6caeaa681c61440c2040beeb6caeaa681c61440c2040beeb6caeaa681c61440c2040beeb6caeaa681c61440c2040ffef7caeaa685d65540c2040ffef7caeaa685d65540c2040ffef7caeaa685d65540c2040ffef7caeaa685d65540c2040 6 x.val)

def checkRem {l : ℕ} (k x i j : Tape l) : Prop := availableRem k x i j → seen k x (fun pos => Fin.ofNat 4 ((x pos).val &&& (3 - (j pos).val)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def step_checkRem (w : List (Fin 256)) : M_checkRem.final (run M_checkRem M_checkRem.start w) = (fun x y => !x || y) (M_availableRem.final (run M_availableRem M_availableRem.start (w.map ra_checkRem))) (M_seen.final (run M_seen M_seen.start (w.map rb_checkRem))) := combine M_availableRem M_seen M_checkRem R_checkRem ra_checkRem rb_checkRem (fun x y => !x || y) qa_checkRem qb_checkRem qc_checkRem (by decide +kernel) (by intro q; fin_cases q <;> decide +kernel) (by intro q; fin_cases q <;> decide +kernel) w

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkRem_spec {l : ℕ} (k x i j : Tape l) : accepts M_checkRem (word (fun pos => (Fin.ofNat 256 (1 * (k pos).val + 4 * (x pos).val + 16 * (i pos).val + 64 * (j pos).val)))) ↔ checkRem k x i j := by
  have hr0 : ∀ (k : Digit) (x : Digit) (i : Digit) (j : Digit), ra_checkRem ((Fin.ofNat 256 (1 * (k).val + 4 * (x).val + 16 * (i).val + 64 * (j).val))) = (Fin.ofNat 256 (1 * (k).val + 4 * (x).val + 16 * (i).val + 64 * (j).val)) := by decide +kernel
  have hr1 : ∀ (k : Digit) (x : Digit) (i : Digit) (j : Digit), rb_checkRem ((Fin.ofNat 256 (1 * (k).val + 4 * (x).val + 16 * (i).val + 64 * (j).val))) = (Fin.ofNat 64 (1 * (k).val + 4 * (x).val + 16 * ((Fin.ofNat 4 ((x).val &&& (3 - (j).val)))).val)) := by decide +kernel
  unfold accepts
  rw [step_checkRem]
  simp only [map_word,hr0,hr1]
  change _ ↔ _
  simp only [checkRem, boolImp]
  exact imp_congr (availableRem_spec k x i j) (seen_spec k x (fun pos => Fin.ofNat 4 ((x pos).val &&& (3 - (j pos).val))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkRem_all {l : ℕ} (k x i j : Tape l) : checkRem k x i j := (checkRem_spec k x i j).1 (by unfold accepts; exact (by decide +kernel : ∀ q, M_checkRem.final q = true) _)
def M_checkLow : Machine (Fin 64) (Fin 1) where
  start := 0
  next _q a := Fin.ofNat _ (packed (0) 1 a.val)
  final q := (1 : Nat).testBit q.val

private def R_checkLow : Machine (Fin 64) (Fin 12) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x5555555555555555666666696666666668676666666666665555333333432221,0x5555555555555555666666696666666668666666666666665555333333332221,0x5555555555555555666666666666666666666666666666665555333333332222,0x5555555555555555555566665555666666666666666666665555555555553333,0x555555555555555555556666555566666a666666666666665555555555553334,0x5555555555555555555555555555555555555555555555555555555555555555,0x5555555555555555555555555555555555555555555555556666666666666666,0x5555555555555555555555555555555555555555555555556b66666766666666,0x555555555555555555555555555555555555555555555555666668666666666b,0x5555555555555555555555555555555555555555555555556b66666966b66666,0x55555555555555555555555555555555555555555555555566666a6666b66666,0x55555555555555555555555555555555555555555555555566666b6666b6666b] : Array Nat).getD (q).val 0) 4 a.val)
  final q := (0 : Nat).testBit q.val

private def qc_checkLow (_q : Fin 12) : Fin 1 := Fin.ofNat _ (0)

private def qa_checkLow (q : Fin 12) : Fin 9 := Fin.ofNat _ ((#[0,1,2,2,3,2,2,4,5,6,7,8] : Array Nat).getD (q).val 0)

private def qb_checkLow (q : Fin 12) : Fin 4 := Fin.ofNat _ ((#[0,0,0,1,1,2,3,3,3,3,3,3] : Array Nat).getD (q).val 0)

private def ra_checkLow : Fin 64 → Fin 64 := fun x => Fin.ofNat _ (packed 0xffef7cefae78df6d74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040 6 x.val)

private def rb_checkLow : Fin 64 → Fin 16 := fun x => Fin.ofNat _ (packed 0xffffeeeeddddccccbbbbaaaa9999888877776666555544443333222211110000 4 x.val)

def checkLow {l : ℕ} (k x i : Tape l) : Prop := validRem k x i → low x i

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def step_checkLow (w : List (Fin 64)) : M_checkLow.final (run M_checkLow M_checkLow.start w) = (fun x y => !x || y) (M_validRem.final (run M_validRem M_validRem.start (w.map ra_checkLow))) (M_low.final (run M_low M_low.start (w.map rb_checkLow))) := combine M_validRem M_low M_checkLow R_checkLow ra_checkLow rb_checkLow (fun x y => !x || y) qa_checkLow qb_checkLow qc_checkLow (by decide +kernel) (by intro q; fin_cases q <;> decide +kernel) (by intro q; fin_cases q <;> decide +kernel) w

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkLow_spec {l : ℕ} (k x i : Tape l) : accepts M_checkLow (word (fun pos => (Fin.ofNat 64 (1 * (k pos).val + 4 * (x pos).val + 16 * (i pos).val)))) ↔ checkLow k x i := by
  have hr0 : ∀ (k : Digit) (x : Digit) (i : Digit), ra_checkLow ((Fin.ofNat 64 (1 * (k).val + 4 * (x).val + 16 * (i).val))) = (Fin.ofNat 64 (1 * (k).val + 4 * (x).val + 16 * (i).val)) := by decide +kernel
  have hr1 : ∀ (k : Digit) (x : Digit) (i : Digit), rb_checkLow ((Fin.ofNat 64 (1 * (k).val + 4 * (x).val + 16 * (i).val))) = (Fin.ofNat 16 (1 * (x).val + 4 * (i).val)) := by decide +kernel
  unfold accepts
  rw [step_checkLow]
  simp only [map_word,hr0,hr1]
  change _ ↔ _
  simp only [checkLow, boolImp]
  exact imp_congr (validRem_spec k x i) Iff.rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkLow_all {l : ℕ} (k x i : Tape l) : checkLow k x i := (checkLow_spec k x i).1 (by unfold accepts; exact (by decide +kernel : ∀ q, M_checkLow.final q = true) _)
end Karttunen.Cert

-- Bits3
namespace Karttunen.Cert
open Karttunen.Automata
def M_reject : Machine (Fin 4) (Fin 1) where
  start := 0
  next _q a := Fin.ofNat _ (packed (0) 1 a.val)
  final q := (0 : Nat).testBit q.val

def reject {l : ℕ} (x : Tape l) : Prop := accepts M_reject (word (fun pos => (Fin.ofNat 4 (1 * (x pos).val))))

def M_domain : Machine (Fin 4) (Fin 2) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[8,15] : Array Nat).getD (q).val 0) 1 a.val)
  final q := (1 : Nat).testBit q.val

private def R_domain : Machine (Fin 4) (Fin 7) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[2257,2281,2474,2285,2340,2413,2477] : Array Nat).getD (q).val 0) 3 a.val)
  final q := (0 : Nat).testBit q.val

private def qc_domain (q : Fin 7) : Fin 2 := Fin.ofNat _ ((#[0,0,0,0,1,0,0] : Array Nat).getD (q).val 0)

private def dr_domain : Fin 16 → Fin 4 := fun x => Fin.ofNat _ (packed 0xe4e4e4e4 2 x.val)
private def pu_domain (x : Fin 4) (d : Digit) : Fin 16 := Fin.ofNat _ (packed 0xfedcba9876543210 4 (x.val+4*d.val))
private def members_domain (q : Fin 7) : Nat := (#[1,86,12,164,4,132,388] : Array Nat).getD (q).val 0
private def tg_domain (s : Fin 9) (i : Fin 4) : Nat := packed ((#[0x22901856,0x22910816,0x20100804,0x2611080c,0x22110814,0x20900884,0x22100844,0x22110884,0x24110804] : Array Nat).getD (s).val 0) 9 i.val
def domain {l : ℕ} (k : Tape l) : Prop := ∃ x : Tape l, block k x

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def step_domain {l : ℕ} (f : Fin l → Fin 4) : accepts M_domain (word f) ↔ ∃ d : Tape l, accepts M_block (word (fun i => pu_domain (f i) (d i))) := projected_mask M_block M_domain R_domain dr_domain pu_domain (by decide +kernel) (by decide +kernel) qc_domain members_domain tg_domain (by intro q; fin_cases q <;> decide +kernel) (by decide +kernel) (by intro q; fin_cases q <;> decide +kernel) (by intro q; fin_cases q <;> decide +kernel) (by intro q; fin_cases q <;> decide +kernel) f

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def domain_spec {l : ℕ} (k : Tape l) : accepts M_domain (word (fun pos => (Fin.ofNat 4 (1 * (k pos).val)))) ↔ domain k := by
  have hr : ∀ (k : Digit) (x : Digit), pu_domain (Fin.ofNat 4 (1 * (k).val)) x = (Fin.ofNat 16 (1 * (k).val + 4 * (x).val)) := by decide +kernel
  rw [step_domain]
  unfold domain
  apply exists_congr
  intro x
  simp only [hr]
  exact block_spec k x

def M_smallerX : Machine (Fin 64) (Fin 16) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x2b2a2b2a2b2a2b2a292827262726272622522252224222422223222322232221,0x2b222b222b222b22292827262726272622c222c222b222b22223222322232221,0x2222222222222222222222222222222222222222222222222222222222222222,0x2c222b222b222b22292829282726272622c222c222c222b22223222322232223,0x2d222d222d222d222c222b222b222b2222c222c222b222b22225222522252224,0x2e222d222d222d222c222c222b222b2222c222c222c222b22225222522252225,0x2b222b222b222b22222822262226222622c222c222b222b22222222222222222,0x222222222222222229222722272227222222222222222222222c222c222c222b,0x2c222b222b222b22222822282226222622c222c222c222b22222222222222222,0x222222222222222229222922272227222222222222222222222c222c222c222c,0x2b222b222b222b22222f222a222a222a22222222222222222222222222222222,0x22222222222222222c222b222b222b2222c222c222b222b2222c222c222c222b,0x22222222222222222c222c222b222b2222c222c222c222b2222c222c222c222c,0x22222222222222222e222d222d222d2222c222c222b222b22222222222222222,0x22222222222222222e222e222d222d2222c222c222c222b22222222222222222,0x2c222b222b222b22222f222f222a222a22222222222222222222222222222222] : Array Nat).getD (q).val 0) 4 a.val)
  final q := (4648 : Nat).testBit q.val

private def R_smallerX : Machine (Fin 64) (Fin 17) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x1304b1304b1304b1304b22889120471204712047210c4210c4108a2108a221083210832108310841,0x1304213042130421304222889120471204712047211a4211a4109821098221083210832108310841,0x10842108421084210842210841084210842108422108421084108421084221084210842108410842,0x2348413042130421304222889228891204712047211a4211a4211a41098221083210832108321083,0x21084108421084210842210842108410842108422108421084210841084221084210842108421084,0x1384213842138421384223484130421304213042211a4211a4109821098221086210862108610845,0x23c8413842138421384223484234841304213042211a4211a4211a41098221086210862108621086,0x1304213042130421304221089108471084710847211a4211a4109821098221084210842108410842,0x1084210842108421084222884120421204212042210842108410842108422108d2108d2108d1084c,0x2348413042130421304221089210891084710847211a4211a4211a41098221084210842108421084,0x2108410842108421084222884228841204212042210842108421084108422108d2108d2108d2108d,0x13042130421304213042210901084b1084b1084b2108421084108421084221084210842108410842,0x1084210842108421084223484130421304213042211a4211a410982109822108d2108d2108d1084c,0x2108410842108421084223484234841304213042211a4211a4211a4109822108d2108d2108d2108d,0x1084210842108421084223c84138421384213842211a4211a4109821098221084210842108410842,0x2108410842108421084223c8423c841384213842211a4211a4211a41098221084210842108421084,0x2348413042130421304221090210901084b1084b2108421084210841084221084210842108421084] : Array Nat).getD (q).val 0) 5 a.val)
  final q := (0 : Nat).testBit q.val

private def qc_smallerX (q : Fin 17) : Fin 16 := Fin.ofNat _ ((#[0,1,2,3,2,4,5,6,7,8,9,10,11,12,13,14,15] : Array Nat).getD (q).val 0)

private def qa_smallerX (q : Fin 17) : Fin 9 := Fin.ofNat _ ((#[0,1,2,1,2,3,3,4,5,4,5,6,7,7,8,8,6] : Array Nat).getD (q).val 0)

private def qb_smallerX (q : Fin 17) : Fin 2 := Fin.ofNat _ ((#[0,0,0,1,1,0,1,0,0,1,1,0,0,1,0,1,1] : Array Nat).getD (q).val 0)

private def ra_smallerX : Fin 64 → Fin 16 := fun x => Fin.ofNat _ (packed 0xfedcfedcfedcfedcba98ba98ba98ba9876547654765476543210321032103210 4 x.val)

private def rb_smallerX : Fin 64 → Fin 16 := fun x => Fin.ofNat _ (packed 0xffffbbbb77773333eeeeaaaa66662222dddd999955551111cccc888844440000 4 x.val)

def smallerX {l : ℕ} (k x y : Tape l) : Prop := block k y ∧ lt y x

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def step_smallerX (w : List (Fin 64)) : M_smallerX.final (run M_smallerX M_smallerX.start w) = (fun x y => x && y) (M_block.final (run M_block M_block.start (w.map ra_smallerX))) (M_lt.final (run M_lt M_lt.start (w.map rb_smallerX))) := combine M_block M_lt M_smallerX R_smallerX ra_smallerX rb_smallerX (fun x y => x && y) qa_smallerX qb_smallerX qc_smallerX (by decide +kernel) (by intro q; fin_cases q <;> decide +kernel) (by intro q; fin_cases q <;> decide +kernel) w

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def smallerX_spec {l : ℕ} (k x y : Tape l) : accepts M_smallerX (word (fun pos => (Fin.ofNat 64 (1 * (k pos).val + 4 * (x pos).val + 16 * (y pos).val)))) ↔ smallerX k x y := by
  have hr0 : ∀ (k : Digit) (x : Digit) (y : Digit), ra_smallerX ((Fin.ofNat 64 (1 * (k).val + 4 * (x).val + 16 * (y).val))) = (Fin.ofNat 16 (1 * (k).val + 4 * (y).val)) := by decide +kernel
  have hr1 : ∀ (k : Digit) (x : Digit) (y : Digit), rb_smallerX ((Fin.ofNat 64 (1 * (k).val + 4 * (x).val + 16 * (y).val))) = (Fin.ofNat 16 (1 * (y).val + 4 * (x).val)) := by decide +kernel
  unfold accepts
  rw [step_smallerX]
  simp only [map_word,hr0,hr1]
  change _ ↔ _
  simp only [smallerX, Bool.and_eq_true]
  exact and_congr (block_spec k y) Iff.rfl

def M_smallerExists : Machine (Fin 16) (Fin 6) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x56346344b448,0x52446444c449,0x492492492492,0x52356346344b,0x52452446444c,0x52456444c44c] : Array Nat).getD (q).val 0) 3 a.val)
  final q := (56 : Nat).testBit q.val

private def R_smallerExists : Machine (Fin 16) (Fin 19) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x220c720cc520c4520c41,0x2214b20d4520d2520d21,0x23546231462312623122,0x2394a20d4a20d2a20d29,0x21084210842108421084,0x2454b2215020de520d25,0x24946235462314623126,0x2454b2214720d4520d25,0x2394a2214a20d2a20d2f,0x2294a2254a2252a22529,0x2294a2294a2254a2252a,0x2394b2214b20d4520d25,0x2494a2314a2312a23129,0x2494a2354a231ea2312a,0x2394a2394a20d4a20d2a,0x2294a23d4a225ea2252f,0x2454b2215020de520d25,0x2394a2454a20dea20d2f,0x2494a2494a2314a2312a] : Array Nat).getD (q).val 0) 5 a.val)
  final q := (0 : Nat).testBit q.val

private def qc_smallerExists (q : Fin 19) : Fin 6 := Fin.ofNat _ ((#[0,0,1,1,2,3,4,3,5,1,4,3,1,4,4,4,3,4,4] : Array Nat).getD (q).val 0)

private def dr_smallerExists : Fin 64 → Fin 16 := fun x => Fin.ofNat _ (packed 0xfedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210 4 x.val)
private def pu_smallerExists (x : Fin 16) (d : Digit) : Fin 64 := Fin.ofNat _ (packed 0xffef7cefae78df6d74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040 6 (x.val+16*d.val))
private def members_smallerExists (q : Fin 19) : Nat := (#[1,1094,20,2180,4,1100,36,1292,2564,2052,4100,33036,10244,12292,4612,6148,1356,6660,20484] : Array Nat).getD (q).val 0
private def tg_smallerExists (s : Fin 16) (i : Fin 16) : Nat := packed ((#[0x40a040024050c000408840024044c000408840014044c0004088400140446,0x40a041004010c000408841004004c000408840804004c0004088408040046,0x4000400040004000400040004000400040004000400040004000400040004,0x412041004010c00040a041004010c000408841004004c000408840804004c,0x4300410040024000428041004002400042804080400240004280408040014,0x4500410040024000430041004002400042804100400240004280408040024,0x4080410040104000408041004004400040804080400440004080408040044,0x4020400041004000400840004100400040084000410040004008400040804,0x4100410040104000408041004010400040804100400440004080408040044,0x4020400041004000402040004100400040084000410040004008400041004,0x4080400048004000408040004040400040804000404040004080400040404,0x4100410041004000408041004100400040804080410040004080408040804,0x4100410041004000410041004100400040804100410040004080408041004,0x4400410040004000420041004000400042004080400040004200408040004,0x4400410040004000440041004000400042004100400040004200408040004,0x4100400048004000408040004800400040804000404040004080400040404] : Array Nat).getD (s).val 0) 16 i.val
def smallerExists {l : ℕ} (k x : Tape l) : Prop := ∃ y : Tape l, smallerX k x y

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def step_smallerExists {l : ℕ} (f : Fin l → Fin 16) : accepts M_smallerExists (word f) ↔ ∃ d : Tape l, accepts M_smallerX (word (fun i => pu_smallerExists (f i) (d i))) := projected_mask M_smallerX M_smallerExists R_smallerExists dr_smallerExists pu_smallerExists (by decide +kernel) (by decide +kernel) qc_smallerExists members_smallerExists tg_smallerExists (by intro q; fin_cases q <;> decide +kernel) (by decide +kernel) (by intro q; fin_cases q <;> decide +kernel) (by intro q; fin_cases q <;> decide +kernel) (by intro q; fin_cases q <;> decide +kernel) f

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def smallerExists_spec {l : ℕ} (k x : Tape l) : accepts M_smallerExists (word (fun pos => (Fin.ofNat 16 (1 * (k pos).val + 4 * (x pos).val)))) ↔ smallerExists k x := by
  have hr : ∀ (k : Digit) (x : Digit) (y : Digit), pu_smallerExists (Fin.ofNat 16 (1 * (k).val + 4 * (x).val)) y = (Fin.ofNat 64 (1 * (k).val + 4 * (x).val + 16 * (y).val)) := by decide +kernel
  rw [step_smallerExists]
  unfold smallerExists
  apply exists_congr
  intro y
  simp only [hr]
  exact smallerX_spec k x y

def M_neglastIn : Machine (Fin 16) (Fin 6) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x56346344b448,0x52446444c449,0x492492492492,0x52356346344b,0x52452446444c,0x52456444c44c] : Array Nat).getD (q).val 0) 3 a.val)
  final q := (7 : Nat).testBit q.val

private def R_neglastIn : Machine (Fin 16) (Fin 6) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x56346344b448,0x52446444c449,0x492492492492,0x52356346344b,0x52452446444c,0x52456444c44c] : Array Nat).getD (q).val 0) 3 a.val)
  final q := (0 : Nat).testBit q.val

private def qc_neglastIn (q : Fin 6) : Fin 6 := Fin.ofNat _ ((#[0,1,2,3,4,5] : Array Nat).getD (q).val 0)

private def qa_neglastIn (q : Fin 6) : Fin 6 := Fin.ofNat _ ((#[0,1,2,3,4,5] : Array Nat).getD (q).val 0)

private def qb_neglastIn (_q : Fin 6) : Fin 1 := Fin.ofNat _ (0)

private def ra_neglastIn : Fin 16 → Fin 16 := fun x => Fin.ofNat _ (packed 0xfedcba9876543210 4 x.val)

private def rb_neglastIn : Fin 16 → Fin 4 := fun x => Fin.ofNat _ (packed 0xe4e4e4e4 2 x.val)

def neglastIn {l : ℕ} (k x : Tape l) : Prop := smallerExists k x → reject k

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def step_neglastIn (w : List (Fin 16)) : M_neglastIn.final (run M_neglastIn M_neglastIn.start w) = (fun x y => !x || y) (M_smallerExists.final (run M_smallerExists M_smallerExists.start (w.map ra_neglastIn))) (M_reject.final (run M_reject M_reject.start (w.map rb_neglastIn))) := combine M_smallerExists M_reject M_neglastIn R_neglastIn ra_neglastIn rb_neglastIn (fun x y => !x || y) qa_neglastIn qb_neglastIn qc_neglastIn (by decide +kernel) (by intro q; fin_cases q <;> decide +kernel) (by intro q; fin_cases q <;> decide +kernel) w

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def neglastIn_spec {l : ℕ} (k x : Tape l) : accepts M_neglastIn (word (fun pos => (Fin.ofNat 16 (1 * (k pos).val + 4 * (x pos).val)))) ↔ neglastIn k x := by
  have hr0 : ∀ (k : Digit) (x : Digit), ra_neglastIn ((Fin.ofNat 16 (1 * (k).val + 4 * (x).val))) = (Fin.ofNat 16 (1 * (k).val + 4 * (x).val)) := by decide +kernel
  have hr1 : ∀ (k : Digit) (x : Digit), rb_neglastIn ((Fin.ofNat 16 (1 * (k).val + 4 * (x).val))) = (Fin.ofNat 4 (1 * (k).val)) := by decide +kernel
  unfold accepts
  rw [step_neglastIn]
  simp only [map_word,hr0,hr1]
  change _ ↔ _
  simp only [neglastIn, boolImp]
  exact imp_congr (smallerExists_spec k x) Iff.rfl

def M_lastIn : Machine (Fin 16) (Fin 5) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x3092c9251248,0x249249249249,0x24928925124a,0x2492c924924a,0x249309251249] : Array Nat).getD (q).val 0) 3 a.val)
  final q := (13 : Nat).testBit q.val

private def R_lastIn : Machine (Fin 16) (Fin 15) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x3a79387632543221,0x3a74387632b43221,0x3777327732273222,0x3333333333333333,0x37743c7432743224,0x3d773b7732b73225,0x3e743c7632e43224,0x3777377732773227,0x377738773227322b,0x3e743c7932743224,0x37773a7732b7322e,0x37773b7732b7322b,0x37773c7732273227,0x37773d7732e73227,0x37773e7732e7322e] : Array Nat).getD (q).val 0) 4 a.val)
  final q := (0 : Nat).testBit q.val

private def qc_lastIn (q : Fin 15) : Fin 5 := Fin.ofNat _ ((#[0,0,1,1,1,2,1,1,3,1,4,2,1,1,1] : Array Nat).getD (q).val 0)

private def qa_lastIn (q : Fin 15) : Fin 9 := Fin.ofNat _ ((#[0,1,2,2,2,3,4,2,5,6,7,7,2,8,7] : Array Nat).getD (q).val 0)

private def qb_lastIn (q : Fin 15) : Fin 6 := Fin.ofNat _ ((#[0,0,1,2,3,1,3,4,1,3,5,1,5,4,4] : Array Nat).getD (q).val 0)

private def ra_lastIn : Fin 16 → Fin 16 := fun x => Fin.ofNat _ (packed 0xfedcba9876543210 4 x.val)

private def rb_lastIn : Fin 16 → Fin 16 := fun x => Fin.ofNat _ (packed 0xfedcba9876543210 4 x.val)

def lastIn {l : ℕ} (k x : Tape l) : Prop := block k x ∧ neglastIn k x

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def step_lastIn (w : List (Fin 16)) : M_lastIn.final (run M_lastIn M_lastIn.start w) = (fun x y => x && y) (M_block.final (run M_block M_block.start (w.map ra_lastIn))) (M_neglastIn.final (run M_neglastIn M_neglastIn.start (w.map rb_lastIn))) := combine M_block M_neglastIn M_lastIn R_lastIn ra_lastIn rb_lastIn (fun x y => x && y) qa_lastIn qb_lastIn qc_lastIn (by decide +kernel) (by intro q; fin_cases q <;> decide +kernel) (by intro q; fin_cases q <;> decide +kernel) w

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def lastIn_spec {l : ℕ} (k x : Tape l) : accepts M_lastIn (word (fun pos => (Fin.ofNat 16 (1 * (k pos).val + 4 * (x pos).val)))) ↔ lastIn k x := by
  have hr0 : ∀ (k : Digit) (x : Digit), ra_lastIn ((Fin.ofNat 16 (1 * (k).val + 4 * (x).val))) = (Fin.ofNat 16 (1 * (k).val + 4 * (x).val)) := by decide +kernel
  have hr1 : ∀ (k : Digit) (x : Digit), rb_lastIn ((Fin.ofNat 16 (1 * (k).val + 4 * (x).val))) = (Fin.ofNat 16 (1 * (k).val + 4 * (x).val)) := by decide +kernel
  unfold accepts
  rw [step_lastIn]
  simp only [map_word,hr0,hr1]
  change _ ↔ _
  simp only [lastIn, Bool.and_eq_true]
  exact and_congr (block_spec k x) (neglastIn_spec k x)

def M_largerX : Machine (Fin 64) (Fin 15) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x2c2b2a292a292a29282728272625262522422242224222322221222122212221,0x2c222a222a222a22282728272625262522c222c222c222a22221222122212221,0x2222222222222222222222222222222222222222222222222222222222222222,0x2d222d222d222d222c222a222a222a2222c222c222a222a22224222422242223,0x2e222d222d222d222c222c222a222a2222c222c222c222a22224222422242224,0x2a222a222a222a22222722252225222522c222c222a222a22222222222222222,0x222222222222222228222622262226222222222222222222222c222c222c222a,0x2c222a222a222a22222722272225222522c222c222c222a22222222222222222,0x222222222222222228222822262226222222222222222222222c222c222c222c,0x2a222a222a222a22222b22292229222922222222222222222222222222222222,0x22222222222222222c222a222a222a2222c222c222a222a2222c222c222c222a,0x2c222a222a222a22222b222b2229222922222222222222222222222222222222,0x22222222222222222c222c222a222a2222c222c222c222a2222c222c222c222c,0x22222222222222222e222d222d222d2222c222c222a222a22222222222222222,0x22222222222222222e222e222d222d2222c222c222c222a22222222222222222] : Array Nat).getD (q).val 0) 4 a.val)
  final q := (1096 : Nat).testBit q.val

private def R_largerX : Machine (Fin 64) (Fin 16) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x2d2c3b3a3b3a3b3a292829283736373622522252225233432221222122212221,0x2d223b333b333b33292829283736373622d222d222d233b32221222122212221,0x2222333333333333222222223333333322222222222233332222222222222222,0x3333333333333333222233333333333322222222333333332222222222223333,0x3e333e333e333e332d223b333b333b3322d222d233b333b32225222522253334,0x2f223e333e333e332d222d223b333b3322d222d222d233b32225222522252225,0x3b333b333b333b33222833363336333622d222d233b333b32222222222223333,0x333333333333333329223733373337332222222233333333222d222d222d333b,0x2d223b333b333b33222822283336333622d222d222d233b32222222222222222,0x222233333333333329222922373337332222222222223333222d222d222d222d,0x3b333b333b333b33222c333a333a333a22222222333333332222222222223333,0x33333333333333332d223b333b333b3322d222d233b333b3222d222d222d333b,0x2d223b333b333b33222c222c333a333a22222222222233332222222222222222,0x22223333333333332d222d223b333b3322d222d222d233b3222d222d222d222d,0x33333333333333332f223e333e333e3322d222d233b333b32222222222223333,0x22223333333333332f222f223e333e3322d222d222d233b32222222222222222] : Array Nat).getD (q).val 0) 4 a.val)
  final q := (0 : Nat).testBit q.val

private def qc_largerX (q : Fin 16) : Fin 15 := Fin.ofNat _ ((#[0,1,2,2,3,4,5,6,7,8,9,10,11,12,13,14] : Array Nat).getD (q).val 0)

private def qa_largerX (q : Fin 16) : Fin 9 := Fin.ofNat _ ((#[0,1,2,2,3,3,4,5,4,5,6,7,6,7,8,8] : Array Nat).getD (q).val 0)

private def qb_largerX (q : Fin 16) : Fin 2 := Fin.ofNat _ ((#[0,0,0,1,1,0,1,1,0,0,1,1,0,0,1,0] : Array Nat).getD (q).val 0)

private def ra_largerX : Fin 64 → Fin 16 := fun x => Fin.ofNat _ (packed 0xfedcfedcfedcfedcba98ba98ba98ba9876547654765476543210321032103210 4 x.val)

private def rb_largerX : Fin 64 → Fin 16 := fun x => Fin.ofNat _ (packed 0xffffeeeeddddccccbbbbaaaa9999888877776666555544443333222211110000 4 x.val)

def largerX {l : ℕ} (k x y : Tape l) : Prop := block k y ∧ lt x y

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def step_largerX (w : List (Fin 64)) : M_largerX.final (run M_largerX M_largerX.start w) = (fun x y => x && y) (M_block.final (run M_block M_block.start (w.map ra_largerX))) (M_lt.final (run M_lt M_lt.start (w.map rb_largerX))) := combine M_block M_lt M_largerX R_largerX ra_largerX rb_largerX (fun x y => x && y) qa_largerX qb_largerX qc_largerX (by decide +kernel) (by intro q; fin_cases q <;> decide +kernel) (by intro q; fin_cases q <;> decide +kernel) w

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def largerX_spec {l : ℕ} (k x y : Tape l) : accepts M_largerX (word (fun pos => (Fin.ofNat 64 (1 * (k pos).val + 4 * (x pos).val + 16 * (y pos).val)))) ↔ largerX k x y := by
  have hr0 : ∀ (k : Digit) (x : Digit) (y : Digit), ra_largerX ((Fin.ofNat 64 (1 * (k).val + 4 * (x).val + 16 * (y).val))) = (Fin.ofNat 16 (1 * (k).val + 4 * (y).val)) := by decide +kernel
  have hr1 : ∀ (k : Digit) (x : Digit) (y : Digit), rb_largerX ((Fin.ofNat 64 (1 * (k).val + 4 * (x).val + 16 * (y).val))) = (Fin.ofNat 16 (1 * (x).val + 4 * (y).val)) := by decide +kernel
  unfold accepts
  rw [step_largerX]
  simp only [map_word,hr0,hr1]
  change _ ↔ _
  simp only [largerX, Bool.and_eq_true]
  exact and_congr (block_spec k y) Iff.rfl

def M_largerExists : Machine (Fin 16) (Fin 10) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x4857435643514321,0x4387438143314331,0x4985438543354332,0x4888438843384333,0x4444444444444444,0x4885498543854335,0x4387438643814331,0x4887438743814331,0x4888488843884338,0x4888498843384338] : Array Nat).getD (q).val 0) 4 a.val)
  final q := (12 : Nat).testBit q.val

private def R_largerExists : Machine (Fin 16) (Fin 18) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x224a821ca620ca120c41,0x239a821dac20d6120d41,0x241a523da523d4523d42,0x225ad20dad20d4d20d4a,0x21084210842108421084,0x245a5241a523da523d45,0x239a821da620da120d41,0x225ad21dad20d4d20d4b,0x225a821da820da120d41,0x225ad225ad20dad20d4d,0x235ad229ad2294d2294a,0x235ad22dad2296d2294b,0x239a821dac20d6120d41,0x235ad235ad229ad2294d,0x225ad239ad20d6d20d4b,0x245ad23dad23d4d23d4a,0x245ad241ad23d6d23d4d,0x245ad245ad23dad23d4d] : Array Nat).getD (q).val 0) 5 a.val)
  final q := (0 : Nat).testBit q.val

private def qc_largerExists (q : Fin 18) : Fin 10 := Fin.ofNat _ ((#[0,1,2,3,4,5,6,3,7,8,3,3,1,8,3,3,9,8] : Array Nat).getD (q).val 0)

private def dr_largerExists : Fin 64 → Fin 16 := fun x => Fin.ofNat _ (packed 0xfedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210 4 x.val)
private def pu_largerExists (x : Fin 16) (d : Digit) : Fin 64 := Fin.ofNat _ (packed 0xffef7cefae78df6d74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040 6 (x.val+16*d.val))
private def members_largerExists (q : Fin 18) : Nat := (#[1,550,12,1092,4,20,646,1284,2182,4356,1028,5124,678,4100,5380,9220,12292,20484] : Array Nat).getD (q).val 0
private def tg_largerExists (s : Fin 15) (i : Fin 16) : Nat := packed ((#[0x8441000a08860008141000a02860008111000a0226000811100060226,0x844108020086000814108020086000811108020026000811102020026,0x800100020004000800100020004000800100020004000800100020004,0x8c010802001400089010802001400089010202001400089010202000c,0x9401080200140008c0108020014000890108020014000890102020014,0x810108020084000810108020024000810102020024000810102020024,0x804100021004000801100021004000801100021004000801100020404,0x840108020084000810108020084000810108020024000810102020024,0x804100021004000804100021004000801100021004000801100021004,0x810100020804000810100020204000810100020204000810100020204,0x840108021004000810108021004000810102021004000810102020404,0x840100020804000810100020804000810100020204000810100020204,0x840108021004000840108021004000810108021004000810102021004,0x900108020004000880108020004000880102020004000880102020004,0x900108020004000900108020004000880108020004000880102020004] : Array Nat).getD (s).val 0) 15 i.val
def largerExists {l : ℕ} (k x : Tape l) : Prop := ∃ y : Tape l, largerX k x y

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def step_largerExists {l : ℕ} (f : Fin l → Fin 16) : accepts M_largerExists (word f) ↔ ∃ d : Tape l, accepts M_largerX (word (fun i => pu_largerExists (f i) (d i))) := projected_mask M_largerX M_largerExists R_largerExists dr_largerExists pu_largerExists (by decide +kernel) (by decide +kernel) qc_largerExists members_largerExists tg_largerExists (by intro q; fin_cases q <;> decide +kernel) (by decide +kernel) (by intro q; fin_cases q <;> decide +kernel) (by intro q; fin_cases q <;> decide +kernel) (by intro q; fin_cases q <;> decide +kernel) f

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def largerExists_spec {l : ℕ} (k x : Tape l) : accepts M_largerExists (word (fun pos => (Fin.ofNat 16 (1 * (k pos).val + 4 * (x pos).val)))) ↔ largerExists k x := by
  have hr : ∀ (k : Digit) (x : Digit) (y : Digit), pu_largerExists (Fin.ofNat 16 (1 * (k).val + 4 * (x).val)) y = (Fin.ofNat 64 (1 * (k).val + 4 * (x).val + 16 * (y).val)) := by decide +kernel
  rw [step_largerExists]
  unfold largerExists
  apply exists_congr
  intro y
  simp only [hr]
  exact largerX_spec k x y

def M_negfirstIn : Machine (Fin 16) (Fin 10) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x4857435643514321,0x4387438143314331,0x4985438543354332,0x4888438843384333,0x4444444444444444,0x4885498543854335,0x4387438643814331,0x4887438743814331,0x4888488843884338,0x4888498843384338] : Array Nat).getD (q).val 0) 4 a.val)
  final q := (1011 : Nat).testBit q.val

private def R_negfirstIn : Machine (Fin 16) (Fin 10) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x4857435643514321,0x4387438143314331,0x4985438543354332,0x4888438843384333,0x4444444444444444,0x4885498543854335,0x4387438643814331,0x4887438743814331,0x4888488843884338,0x4888498843384338] : Array Nat).getD (q).val 0) 4 a.val)
  final q := (0 : Nat).testBit q.val

private def qc_negfirstIn (q : Fin 10) : Fin 10 := Fin.ofNat _ ((#[0,1,2,3,4,5,6,7,8,9] : Array Nat).getD (q).val 0)

private def qa_negfirstIn (q : Fin 10) : Fin 10 := Fin.ofNat _ ((#[0,1,2,3,4,5,6,7,8,9] : Array Nat).getD (q).val 0)

private def qb_negfirstIn (_q : Fin 10) : Fin 1 := Fin.ofNat _ (0)

private def ra_negfirstIn : Fin 16 → Fin 16 := fun x => Fin.ofNat _ (packed 0xfedcba9876543210 4 x.val)

private def rb_negfirstIn : Fin 16 → Fin 4 := fun x => Fin.ofNat _ (packed 0xe4e4e4e4 2 x.val)

def negfirstIn {l : ℕ} (k x : Tape l) : Prop := largerExists k x → reject k

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def step_negfirstIn (w : List (Fin 16)) : M_negfirstIn.final (run M_negfirstIn M_negfirstIn.start w) = (fun x y => !x || y) (M_largerExists.final (run M_largerExists M_largerExists.start (w.map ra_negfirstIn))) (M_reject.final (run M_reject M_reject.start (w.map rb_negfirstIn))) := combine M_largerExists M_reject M_negfirstIn R_negfirstIn ra_negfirstIn rb_negfirstIn (fun x y => !x || y) qa_negfirstIn qb_negfirstIn qc_negfirstIn (by decide +kernel) (by intro q; fin_cases q <;> decide +kernel) (by intro q; fin_cases q <;> decide +kernel) w

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def negfirstIn_spec {l : ℕ} (k x : Tape l) : accepts M_negfirstIn (word (fun pos => (Fin.ofNat 16 (1 * (k pos).val + 4 * (x pos).val)))) ↔ negfirstIn k x := by
  have hr0 : ∀ (k : Digit) (x : Digit), ra_negfirstIn ((Fin.ofNat 16 (1 * (k).val + 4 * (x).val))) = (Fin.ofNat 16 (1 * (k).val + 4 * (x).val)) := by decide +kernel
  have hr1 : ∀ (k : Digit) (x : Digit), rb_negfirstIn ((Fin.ofNat 16 (1 * (k).val + 4 * (x).val))) = (Fin.ofNat 4 (1 * (k).val)) := by decide +kernel
  unfold accepts
  rw [step_negfirstIn]
  simp only [map_word,hr0,hr1]
  change _ ↔ _
  simp only [negfirstIn, boolImp]
  exact imp_congr (largerExists_spec k x) Iff.rfl

def M_firstIn : Machine (Fin 16) (Fin 9) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x2625222422322221,0x2222222222222221,0x2222222222222222,0x2822272222622223,0x2222222422622222,0x2622222522222222,0x2222262222622226,0x2222272222222226,0x2222282222622222] : Array Nat).getD (q).val 0) 4 a.val)
  final q := (203 : Nat).testBit q.val

private def R_firstIn : Machine (Fin 16) (Fin 19) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x22d0a2250720cc520c41,0x231cf225cd20d8520c61,0x241c820dc820c6820c62,0x239ce20dce20c6e20c63,0x21084210842108421084,0x20dcf20dc520c6520c65,0x249c8245c820d6820c66,0x231cf20dc720d6520c65,0x239c8241c820dc820c68,0x239ce225ce20c6e20c6c,0x22dcf20dca20dc520c65,0x239ce22dce20d6e20c6b,0x239ce231ce20d8e20c6c,0x231cf20dcd20d8520c65,0x239ce239ce20dce20c6e,0x239cf20dcf20dc520c65,0x239ce241ce20c6e20c6e,0x239ce245ce20d8e20c6b,0x239ce249ce20d6e20c6e] : Array Nat).getD (q).val 0) 5 a.val)
  final q := (0 : Nat).testBit q.val

private def qc_firstIn (q : Fin 19) : Fin 9 := Fin.ofNat _ ((#[0,1,2,2,2,2,3,4,2,2,5,6,2,2,2,2,2,7,8] : Array Nat).getD (q).val 0)

private def qa_firstIn (q : Fin 19) : Fin 9 := Fin.ofNat _ ((#[0,1,2,2,2,2,3,4,2,5,6,7,7,4,2,2,2,7,8] : Array Nat).getD (q).val 0)

private def qb_firstIn (q : Fin 19) : Fin 10 := Fin.ofNat _ ((#[0,1,2,3,4,1,5,6,5,3,7,8,3,1,8,7,9,9,8] : Array Nat).getD (q).val 0)

private def ra_firstIn : Fin 16 → Fin 16 := fun x => Fin.ofNat _ (packed 0xfedcba9876543210 4 x.val)

private def rb_firstIn : Fin 16 → Fin 16 := fun x => Fin.ofNat _ (packed 0xfedcba9876543210 4 x.val)

def firstIn {l : ℕ} (k x : Tape l) : Prop := block k x ∧ negfirstIn k x

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def step_firstIn (w : List (Fin 16)) : M_firstIn.final (run M_firstIn M_firstIn.start w) = (fun x y => x && y) (M_block.final (run M_block M_block.start (w.map ra_firstIn))) (M_negfirstIn.final (run M_negfirstIn M_negfirstIn.start (w.map rb_firstIn))) := combine M_block M_negfirstIn M_firstIn R_firstIn ra_firstIn rb_firstIn (fun x y => x && y) qa_firstIn qb_firstIn qc_firstIn (by decide +kernel) (by intro q; fin_cases q <;> decide +kernel) (by intro q; fin_cases q <;> decide +kernel) w

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def firstIn_spec {l : ℕ} (k x : Tape l) : accepts M_firstIn (word (fun pos => (Fin.ofNat 16 (1 * (k pos).val + 4 * (x pos).val)))) ↔ firstIn k x := by
  have hr0 : ∀ (k : Digit) (x : Digit), ra_firstIn ((Fin.ofNat 16 (1 * (k).val + 4 * (x).val))) = (Fin.ofNat 16 (1 * (k).val + 4 * (x).val)) := by decide +kernel
  have hr1 : ∀ (k : Digit) (x : Digit), rb_firstIn ((Fin.ofNat 16 (1 * (k).val + 4 * (x).val))) = (Fin.ofNat 16 (1 * (k).val + 4 * (x).val)) := by decide +kernel
  unfold accepts
  rw [step_firstIn]
  simp only [map_word,hr0,hr1]
  change _ ↔ _
  simp only [firstIn, Bool.and_eq_true]
  exact and_congr (block_spec k x) (negfirstIn_spec k x)

def M_someLower : Machine (Fin 64) (Fin 16) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x2b2a2b2a2b2a2b2a292827262726272622522252224222422223222322232221,0x2b222b222b222b22292827262726272622c222c222b222b22223222322232221,0x2222222222222222222222222222222222222222222222222222222222222222,0x2c222b222b222b22292829282726272622c222c222c222b22223222322232223,0x2d222d222d222d222c222b222b222b2222c222c222b222b22225222522252224,0x2e222d222d222d222c222c222b222b2222c222c222c222b22225222522252225,0x2b222b222b222b22222822262226222622c222c222b222b22222222222222222,0x222222222222222229222722272227222222222222222222222c222c222c222b,0x2c222b222b222b22222822282226222622c222c222c222b22222222222222222,0x222222222222222229222922272227222222222222222222222c222c222c222c,0x2b222b222b222b22222f222a222a222a22222222222222222222222222222222,0x22222222222222222c222b222b222b2222c222c222b222b2222c222c222c222b,0x22222222222222222c222c222b222b2222c222c222c222b2222c222c222c222c,0x22222222222222222e222d222d222d2222c222c222b222b22222222222222222,0x22222222222222222e222e222d222d2222c222c222c222b22222222222222222,0x2c222b222b222b22222f222f222a222a22222222222222222222222222222222] : Array Nat).getD (q).val 0) 4 a.val)
  final q := (4648 : Nat).testBit q.val

private def R_someLower : Machine (Fin 64) (Fin 17) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x1304b1304b1304b1304b22889120471204712047210c4210c4108a2108a221083210832108310841,0x1304213042130421304222889120471204712047211a4211a4109821098221083210832108310841,0x10842108421084210842210841084210842108422108421084108421084221084210842108410842,0x2348413042130421304222889228891204712047211a4211a4211a41098221083210832108321083,0x21084108421084210842210842108410842108422108421084210841084221084210842108421084,0x1384213842138421384223484130421304213042211a4211a4109821098221086210862108610845,0x23c8413842138421384223484234841304213042211a4211a4211a41098221086210862108621086,0x1304213042130421304221089108471084710847211a4211a4109821098221084210842108410842,0x1084210842108421084222884120421204212042210842108410842108422108d2108d2108d1084c,0x2348413042130421304221089210891084710847211a4211a4211a41098221084210842108421084,0x2108410842108421084222884228841204212042210842108421084108422108d2108d2108d2108d,0x13042130421304213042210901084b1084b1084b2108421084108421084221084210842108410842,0x1084210842108421084223484130421304213042211a4211a410982109822108d2108d2108d1084c,0x2108410842108421084223484234841304213042211a4211a4211a4109822108d2108d2108d2108d,0x1084210842108421084223c84138421384213842211a4211a4109821098221084210842108410842,0x2108410842108421084223c8423c841384213842211a4211a4211a41098221084210842108421084,0x2348413042130421304221090210901084b1084b2108421084210841084221084210842108421084] : Array Nat).getD (q).val 0) 5 a.val)
  final q := (0 : Nat).testBit q.val

private def qc_someLower (q : Fin 17) : Fin 16 := Fin.ofNat _ ((#[0,1,2,3,2,4,5,6,7,8,9,10,11,12,13,14,15] : Array Nat).getD (q).val 0)

private def qa_someLower (q : Fin 17) : Fin 9 := Fin.ofNat _ ((#[0,1,2,1,2,3,3,4,5,4,5,6,7,7,8,8,6] : Array Nat).getD (q).val 0)

private def qb_someLower (q : Fin 17) : Fin 2 := Fin.ofNat _ ((#[0,0,0,1,1,0,1,0,0,1,1,0,0,1,0,1,1] : Array Nat).getD (q).val 0)

private def ra_someLower : Fin 64 → Fin 16 := fun x => Fin.ofNat _ (packed 0xfedcfedcfedcfedcba98ba98ba98ba9876547654765476543210321032103210 4 x.val)

private def rb_someLower : Fin 64 → Fin 16 := fun x => Fin.ofNat _ (packed 0xffffbbbb77773333eeeeaaaa66662222dddd999955551111cccc888844440000 4 x.val)

def someLower {l : ℕ} (k x z : Tape l) : Prop := block k z ∧ lt z x

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def step_someLower (w : List (Fin 64)) : M_someLower.final (run M_someLower M_someLower.start w) = (fun x y => x && y) (M_block.final (run M_block M_block.start (w.map ra_someLower))) (M_lt.final (run M_lt M_lt.start (w.map rb_someLower))) := combine M_block M_lt M_someLower R_someLower ra_someLower rb_someLower (fun x y => x && y) qa_someLower qb_someLower qc_someLower (by decide +kernel) (by intro q; fin_cases q <;> decide +kernel) (by intro q; fin_cases q <;> decide +kernel) w

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def someLower_spec {l : ℕ} (k x z : Tape l) : accepts M_someLower (word (fun pos => (Fin.ofNat 64 (1 * (k pos).val + 4 * (x pos).val + 16 * (z pos).val)))) ↔ someLower k x z := by
  have hr0 : ∀ (k : Digit) (x : Digit) (z : Digit), ra_someLower ((Fin.ofNat 64 (1 * (k).val + 4 * (x).val + 16 * (z).val))) = (Fin.ofNat 16 (1 * (k).val + 4 * (z).val)) := by decide +kernel
  have hr1 : ∀ (k : Digit) (x : Digit) (z : Digit), rb_someLower ((Fin.ofNat 64 (1 * (k).val + 4 * (x).val + 16 * (z).val))) = (Fin.ofNat 16 (1 * (z).val + 4 * (x).val)) := by decide +kernel
  unfold accepts
  rw [step_someLower]
  simp only [map_word,hr0,hr1]
  change _ ↔ _
  simp only [someLower, Bool.and_eq_true]
  exact and_congr (block_spec k z) Iff.rfl

def M_someBetween : Machine (Fin 256) (Fin 28) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x14c5214c5214c5214c5214450144501445014450144501445014450144501445014450144501445013c4e1344c1344c1344c13c4e1344c1344c1344c12c4a12448124481244812c4a124481244812448108e2108e2108c2108c2108e2108e2108c2108c2108e2108e2108c2108c2108a2108a2108821088210843108431084310841108431084310843108411084310843108431084110843108431084310841,0x14c4214c4214c4214c4214442144421444214442144421444214442144421444214442144421444213c4e1344c1344c1344c13c4e1344c1344c1344c12c4a12448124481244812c4a12448124481244810aa210aa210a6210a6210aa210aa210a6210a6210aa210aa210a6210a6210a8210a8210a2210a2210843108431084310841108431084310843108411084310843108431084110843108431084310841,0x10842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842,0x1544214c4214c4214c4215042144421444214442150421444214442144421504214442144421444213c4e13c4e1344c1344c13c4e13c4e1344c1344c12c4a12c4a124481244812c4a12c4a124481244810aa210aa210aa210a6210aa210aa210aa210a6210aa210aa210aa210a6210a8210a8210a8210a2210843108431084310843108431084310843108431084310843108431084310843108431084310843,0x158421584215842158421584215842158421584215842158421584215842158421584215842158421544214c4214c4214c4215042144421444214442150421444214442144421504214442144421444210aa210aa210a6210a6210aa210aa210a6210a6210a8210a8210a2210a2210a8210a8210a2210a2210847108471084710846108471084710847108461084710847108471084610845108451084510844,0x15c4215842158421584215c4215842158421584215c4215842158421584215c42158421584215842154421544214c4214c4215042150421444214442150421504214442144421504215042144421444210aa210aa210aa210a6210aa210aa210aa210a6210a8210a8210a8210a2210a8210a8210a8210a2210847108471084710847108471084710847108471084710847108471084710845108451084510845,0x160421604216042160421584215842158421584215842158421584215842158421584215842158421544214c4214c4214c421544214c4214c4214c42150421444214442144421504214442144421444210aa210aa210a6210a6210aa210aa210a6210a6210aa210aa210a6210a6210a8210a8210a2210a2210847108471084710846108471084710847108461084710847108471084610847108471084710846,0x1644216042160421604215c4215842158421584215c4215842158421584215c42158421584215842154421544214c4214c42154421544214c4214c42150421504214442144421504215042144421444210aa210aa210aa210a6210aa210aa210aa210a6210aa210aa210aa210a6210a8210a8210a8210a2210847108471084710847108471084710847108471084710847108471084710847108471084710847,0x144421444214442144421444214442144421444214442144421444214442144421444214442144421084e1084c1084c1084c1084a1084810848108481084a1084810848108481084a10848108481084810aa210aa210a6210a6210aa210aa210a6210a6210a8210a8210a2210a2210a8210a8210a2210a2210842108421084210842108421084210842108421084210842108421084210842108421084210842,0x1084210842108421084210842108421084210842108421084210842108421084210842108421084213c4213442134421344212c4212442124421244212c4212442124421244212c421244212442124421084210842108421084210842108421084210842108421084210842108421084210842108421084210855108551085510853108551085510855108531085510855108551085310854108541085410851,0x150421444214442144421504214442144421444215042144421444214442150421444214442144421084e1084e1084c1084c1084a1084a10848108481084a1084a10848108481084a1084a108481084810aa210aa210aa210a6210aa210aa210aa210a6210a8210a8210a8210a2210a8210a8210a8210a2210842108421084210842108421084210842108421084210842108421084210842108421084210842,0x1084210842108421084210842108421084210842108421084210842108421084210842108421084213c4213c42134421344212c4212c42124421244212c4212c42124421244212c4212c4212442124421084210842108421084210842108421084210842108421084210842108421084210842108421084210855108551085510855108551085510855108551085510855108551085510854108541085410854,0x14c4214c4214c4214c421444214442144421444214442144421444214442144421444214442144421084e1084c1084c1084c1084e1084c1084c1084c1084a1084810848108481084a10848108481084810aa210aa210a6210a6210aa210aa210a6210a6210aa210aa210a6210a6210a8210a8210a2210a2210842108421084210842108421084210842108421084210842108421084210842108421084210842,0x1084210842108421084210842108421084210842108421084210842108421084210842108421084213c4213442134421344213c4213442134421344212c4212442124421244212c421244212442124421084210842108421084210842108421084210842108421084210842108421084210842108421084210855108551085510853108551085510855108531085510855108551085310855108551085510853,0x1544214c4214c4214c421504214442144421444215042144421444214442150421444214442144421084e1084e1084c1084c1084e1084e1084c1084c1084a1084a10848108481084a1084a108481084810aa210aa210aa210a6210aa210aa210aa210a6210aa210aa210aa210a6210a8210a8210a8210a2210842108421084210842108421084210842108421084210842108421084210842108421084210842,0x1084210842108421084210842108421084210842108421084210842108421084210842108421084213c4213c42134421344213c4213c42134421344212c4212c42124421244212c4212c4212442124421084210842108421084210842108421084210842108421084210842108421084210842108421084210855108551085510855108551085510855108551085510855108551085510855108551085510855,0x144421444214442144421444214442144421444214442144421444214442144421444214442144421085b1085210852108521085a1085010850108501085a1085010850108501085a1085010850108501084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842,0x108421084210842108421084210842108421084210842108421084210842108421084210842108421544214c4214c4214c4215042144421444214442150421444214442144421504214442144421444210aa210aa210a6210a6210aa210aa210a6210a6210a8210a8210a2210a2210a8210a8210a2210a2210855108551085510853108551085510855108531085510855108551085310854108541085410851,0x14c4214c4214c4214c421444214442144421444214442144421444214442144421444214442144421085b1085210852108521085b1085210852108521085a1085010850108501085a1085010850108501084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842,0x108421084210842108421084210842108421084210842108421084210842108421084210842108421544214c4214c4214c421544214c4214c4214c42150421444214442144421504214442144421444210aa210aa210a6210a6210aa210aa210a6210a6210aa210aa210a6210a6210a8210a8210a2210a2210855108551085510853108551085510855108531085510855108551085310855108551085510853,0x10842108421084210842108421084210842108421084210842108421084210842108421084210842154421544214c4214c4215042150421444214442150421504214442144421504215042144421444210aa210aa210aa210a6210aa210aa210aa210a6210a8210a8210a8210a2210a8210a8210a8210a2210855108551085510855108551085510855108551085510855108551085510854108541085410854,0x10842108421084210842108421084210842108421084210842108421084210842108421084210842154421544214c4214c42154421544214c4214c42150421504214442144421504215042144421444210aa210aa210aa210a6210aa210aa210aa210a6210aa210aa210aa210a6210a8210a8210a8210a2210855108551085510855108551085510855108551085510855108551085510855108551085510855,0x108421084210842108421084210842108421084210842108421084210842108421084210842108421644216042160421604215c4215842158421584215c4215842158421584215c4215842158421584210aa210aa210a6210a6210aa210aa210a6210a6210a8210a8210a2210a2210a8210a8210a2210a2210842108421084210842108421084210842108421084210842108421084210842108421084210842,0x108421084210842108421084210842108421084210842108421084210842108421084210842108421644216442160421604215c4215c42158421584215c4215c42158421584215c4215c42158421584210aa210aa210aa210a6210aa210aa210aa210a6210a8210a8210a8210a2210a8210a8210a8210a2210842108421084210842108421084210842108421084210842108421084210842108421084210842,0x10842108421084210842108421084210842108421084210842108421084210842108421084210842164421604216042160421644216042160421604215c4215842158421584215c4215842158421584210aa210aa210a6210a6210aa210aa210a6210a6210aa210aa210a6210a6210a8210a8210a2210a2210842108421084210842108421084210842108421084210842108421084210842108421084210842,0x10842108421084210842108421084210842108421084210842108421084210842108421084210842164421644216042160421644216442160421604215c4215c42158421584215c4215c42158421584210aa210aa210aa210a6210aa210aa210aa210a6210aa210aa210aa210a6210a8210a8210a8210a2210842108421084210842108421084210842108421084210842108421084210842108421084210842,0x150421444214442144421504214442144421444215042144421444214442150421444214442144421085b1085b10852108521085a1085a10850108501085a1085a10850108501085a1085a10850108501084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842,0x1544214c4214c4214c421504214442144421444215042144421444214442150421444214442144421085b1085b10852108521085b1085b10852108521085a1085a10850108501085a1085a10850108501084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842] : Array Nat).getD (q).val 0) 5 a.val)
  final q := (0x100820 : Nat).testBit q.val

private def R_someBetween : Machine (Fin 256) (Fin 29) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x150531505315053150532489124891248912489124891248912489124891248912489124891248911404f1384d1384d1384d1404f1384d1384d1384d2308b2288922889228892308b2288922889228891090210902108e2108e21090210902108e2108e21090210902108e2108e2210c4210c4210a4210a410843108431084310841108431084310843108411084310843108431084110843108431084310841,0x150421504215042150422488424884248842488424884248842488424884248842488424884248841404f1384d1384d1384d1404f1384d1384d1384d2308b2288922889228892308b22889228892288910ac210ac210a8210a8210ac210ac210a8210a8210ac210ac210a8210a82212a4212a4212442124410843108431084310841108431084310843108411084310843108431084110843108431084310841,0x10842108421084210842210842108421084210842108421084210842108421084210842108421084108421084210842108421084210842108421084221084210842108421084210842108421084210841084210842108421084210842108421084210842108421084210842108422108421084210842108410842108421084210842108421084210842108421084210842108421084210842108421084210842,0x158421504215042150422548424884248842488425484248842488424884254842488424884248841404f1404f1384d1384d1404f1404f1384d1384d2308b2308b22889228892308b2308b228892288910ac210ac210ac210a8210ac210ac210ac210a8210ac210ac210ac210a82212a4212a4212a42124410843108431084310843108431084310843108431084310843108431084310843108431084310843,0x21084210842108421084210842108421084210842108421084210842108421084210842108421084108421084210842108422108421084210842108421084210842108421084210842108421084210841084210842108421084210842108421084210842210842108421084210842108421084210842108410842108421084210842108421084210842108421084210842108421084221084210842108421084,0x25c8425c8425c8425c8425c8425c8425c8425c8425c8425c8425c8425c8425c8425c8425c8425c841584215042150421504225484248842488424884254842488424884248842548424884248842488410ac210ac210a8210a8210ac210ac210a8210a82212a4212a42124421244212a4212a4212442124410848108481084810847108481084810848108471084810848108481084721086210862108621085,0x2608425c8425c8425c842608425c8425c8425c842608425c8425c8425c842608425c8425c8425c841584215842150421504225484254842488424884254842548424884248842548425484248842488410ac210ac210ac210a8210ac210ac210ac210a82212a4212a4212a421244212a4212a4212a42124410848108481084810848108481084810848108481084810848108481084821086210862108621086,0x1644216442164421644225c8425c8425c8425c8425c8425c8425c8425c8425c8425c8425c8425c841584215042150421504215842150421504215042254842488424884248842548424884248842488410ac210ac210a8210a8210ac210ac210a8210a8210ac210ac210a8210a82212a4212a4212442124410848108481084810847108481084810848108471084810848108481084710848108481084810847,0x168421644216442164422608425c8425c8425c842608425c8425c8425c842608425c8425c8425c841584215842150421504215842158421504215042254842548424884248842548425484248842488410ac210ac210ac210a8210ac210ac210ac210a8210ac210ac210ac210a82212a4212a4212a42124410848108481084810848108481084810848108481084810848108481084810848108481084810848,0x248842488424884248842488424884248842488424884248842488424884248842488424884248841084f1084d1084d1084d2108b2108921089210892108b2108921089210892108b21089210892108910ac210ac210a8210a8210ac210ac210a8210a82212a4212a42124421244212a4212a4212442124410842108421084210842108421084210842108421084210842108421084221084210842108421084,0x21084210842108421084210842108421084210842108421084210842108421084210842108421084140421384213842138422308422884228842288423084228842288422884230842288422884228841084210842108421084210842108421084210842210842108421084210842108421084210842108410856108561085610854108561085610856108541085610856108561085421095210952109521092,0x254842488424884248842548424884248842488425484248842488424884254842488424884248841084f1084f1084d1084d2108b2108b21089210892108b2108b21089210892108b2108b210892108910ac210ac210ac210a8210ac210ac210ac210a82212a4212a4212a421244212a4212a4212a42124410842108421084210842108421084210842108421084210842108421084221084210842108421084,0x21084210842108421084210842108421084210842108421084210842108421084210842108421084140421404213842138422308423084228842288423084230842288422884230842308422884228841084210842108421084210842108421084210842210842108421084210842108421084210842108410856108561085610856108561085610856108561085610856108561085621095210952109521095,0x150421504215042150422488424884248842488424884248842488424884248842488424884248841084f1084d1084d1084d1084f1084d1084d1084d2108b2108921089210892108b21089210892108910ac210ac210a8210a8210ac210ac210a8210a8210ac210ac210a8210a82212a4212a4212442124410842108421084210842108421084210842108421084210842108421084210842108421084210842,0x10842108421084210842210842108421084210842108421084210842108421084210842108421084140421384213842138421404213842138421384223084228842288422884230842288422884228841084210842108421084210842108421084210842108421084210842108422108421084210842108410856108561085610854108561085610856108541085610856108561085410856108561085610854,0x158421504215042150422548424884248842488425484248842488424884254842488424884248841084f1084f1084d1084d1084f1084f1084d1084d2108b2108b21089210892108b2108b210892108910ac210ac210ac210a8210ac210ac210ac210a8210ac210ac210ac210a82212a4212a4212a42124410842108421084210842108421084210842108421084210842108421084210842108421084210842,0x10842108421084210842210842108421084210842108421084210842108421084210842108421084140421404213842138421404214042138421384223084230842288422884230842308422884228841084210842108421084210842108421084210842108421084210842108422108421084210842108410856108561085610856108561085610856108561085610856108561085610856108561085610856,0x248842488424884248842488424884248842488424884248842488424884248842488424884248841085c1085310853108532109b2109121091210912109b2109121091210912109b2109121091210911084210842108421084210842108421084210842210842108421084210842108421084210842108410842108421084210842108421084210842108421084210842108421084221084210842108421084,0x210842108421084210842108421084210842108421084210842108421084210842108421084210841584215042150421504225484248842488424884254842488424884248842548424884248842488410ac210ac210a8210a8210ac210ac210a8210a82212a4212a42124421244212a4212a4212442124410856108561085610854108561085610856108541085610856108561085421095210952109521092,0x150421504215042150422488424884248842488424884248842488424884248842488424884248841085c1085310853108531085c1085310853108532109b2109121091210912109b2109121091210911084210842108421084210842108421084210842108421084210842108422108421084210842108410842108421084210842108421084210842108421084210842108421084210842108421084210842,0x108421084210842108422108421084210842108421084210842108421084210842108421084210841584215042150421504215842150421504215042254842488424884248842548424884248842488410ac210ac210a8210a8210ac210ac210a8210a8210ac210ac210a8210a82212a4212a4212442124410856108561085610854108561085610856108541085610856108561085410856108561085610854,0x210842108421084210842108421084210842108421084210842108421084210842108421084210841584215842150421504225484254842488424884254842548424884248842548425484248842488410ac210ac210ac210a8210ac210ac210ac210a82212a4212a4212a421244212a4212a4212a42124410856108561085610856108561085610856108561085610856108561085621095210952109521095,0x108421084210842108422108421084210842108421084210842108421084210842108421084210841584215842150421504215842158421504215042254842548424884248842548425484248842488410ac210ac210ac210a8210ac210ac210ac210a8210ac210ac210ac210a82212a4212a4212a42124410856108561085610856108561085610856108561085610856108561085610856108561085610856,0x21084210842108421084210842108421084210842108421084210842108421084210842108421084168421644216442164422608425c8425c8425c842608425c8425c8425c842608425c8425c8425c8410ac210ac210a8210a8210ac210ac210a8210a82212a4212a42124421244212a4212a4212442124410842108421084210842108421084210842108421084210842108421084221084210842108421084,0x2108421084210842108421084210842108421084210842108421084210842108421084210842108416842168421644216442260842608425c8425c84260842608425c8425c84260842608425c8425c8410ac210ac210ac210a8210ac210ac210ac210a82212a4212a4212a421244212a4212a4212a42124410842108421084210842108421084210842108421084210842108421084221084210842108421084,0x1084210842108421084221084210842108421084210842108421084210842108421084210842108416842164421644216442168421644216442164422608425c8425c8425c842608425c8425c8425c8410ac210ac210a8210a8210ac210ac210a8210a8210ac210ac210a8210a82212a4212a4212442124410842108421084210842108421084210842108421084210842108421084210842108421084210842,0x108421084210842108422108421084210842108421084210842108421084210842108421084210841684216842164421644216842168421644216442260842608425c8425c84260842608425c8425c8410ac210ac210ac210a8210ac210ac210ac210a8210ac210ac210ac210a82212a4212a4212a42124410842108421084210842108421084210842108421084210842108421084210842108421084210842,0x254842488424884248842548424884248842488425484248842488424884254842488424884248841085c1085c10853108532109b2109b21091210912109b2109b21091210912109b2109b21091210911084210842108421084210842108421084210842210842108421084210842108421084210842108410842108421084210842108421084210842108421084210842108421084221084210842108421084,0x158421504215042150422548424884248842488425484248842488424884254842488424884248841085c1085c10853108531085c1085c10853108532109b2109b21091210912109b2109b21091210911084210842108421084210842108421084210842108421084210842108422108421084210842108410842108421084210842108421084210842108421084210842108421084210842108421084210842] : Array Nat).getD (q).val 0) 5 a.val)
  final q := (0 : Nat).testBit q.val

private def qc_someBetween (q : Fin 29) : Fin 28 := Fin.ofNat _ ((#[0,1,2,3,2,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27] : Array Nat).getD (q).val 0)

private def qa_someBetween (q : Fin 29) : Fin 16 := Fin.ofNat _ ((#[0,1,2,3,2,4,5,4,5,6,7,8,9,6,7,8,9,10,11,10,11,12,12,13,14,13,14,15,15] : Array Nat).getD (q).val 0)

private def qb_someBetween (q : Fin 29) : Fin 2 := Fin.ofNat _ ((#[0,0,0,0,1,1,1,0,0,1,1,1,1,0,0,0,0,1,1,0,0,1,0,1,1,0,0,1,0] : Array Nat).getD (q).val 0)

private def ra_someBetween : Fin 256 → Fin 64 := fun x => Fin.ofNat _ (packed 0xffef7cefae78df6d74cf2c70ffef7cefae78df6d74cf2c70ffef7cefae78df6d74cf2c70ffef7cefae78df6d74cf2c70beeb6caeaa689e69648e2860beeb6caeaa689e69648e2860beeb6caeaa689e69648e2860beeb6caeaa689e69648e28607de75c6da6585d65544d24507de75c6da6585d65544d24507de75c6da6585d65544d24507de75c6da6585d65544d24503ce34c2ca2481c61440c20403ce34c2ca2481c61440c20403ce34c2ca2481c61440c20403ce34c2ca2481c61440c2040 6 x.val)

private def rb_someBetween : Fin 256 → Fin 16 := fun x => Fin.ofNat _ (packed 0xffffffffffffffffeeeeeeeeeeeeeeeeddddddddddddddddccccccccccccccccbbbbbbbbbbbbbbbbaaaaaaaaaaaaaaaa9999999999999999888888888888888877777777777777776666666666666666555555555555555544444444444444443333333333333333222222222222222211111111111111110000000000000000 4 x.val)

def someBetween {l : ℕ} (k x y z : Tape l) : Prop := someLower k x z ∧ lt y z

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def step_someBetween (w : List (Fin 256)) : M_someBetween.final (run M_someBetween M_someBetween.start w) = (fun x y => x && y) (M_someLower.final (run M_someLower M_someLower.start (w.map ra_someBetween))) (M_lt.final (run M_lt M_lt.start (w.map rb_someBetween))) := combine M_someLower M_lt M_someBetween R_someBetween ra_someBetween rb_someBetween (fun x y => x && y) qa_someBetween qb_someBetween qc_someBetween (by decide +kernel) (by intro q; fin_cases q <;> decide +kernel) (by intro q; fin_cases q <;> decide +kernel) w

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def someBetween_spec {l : ℕ} (k x y z : Tape l) : accepts M_someBetween (word (fun pos => (Fin.ofNat 256 (1 * (k pos).val + 4 * (x pos).val + 16 * (y pos).val + 64 * (z pos).val)))) ↔ someBetween k x y z := by
  have hr0 : ∀ (k : Digit) (x : Digit) (y : Digit) (z : Digit), ra_someBetween ((Fin.ofNat 256 (1 * (k).val + 4 * (x).val + 16 * (y).val + 64 * (z).val))) = (Fin.ofNat 64 (1 * (k).val + 4 * (x).val + 16 * (z).val)) := by decide +kernel
  have hr1 : ∀ (k : Digit) (x : Digit) (y : Digit) (z : Digit), rb_someBetween ((Fin.ofNat 256 (1 * (k).val + 4 * (x).val + 16 * (y).val + 64 * (z).val))) = (Fin.ofNat 16 (1 * (y).val + 4 * (z).val)) := by decide +kernel
  unfold accepts
  rw [step_someBetween]
  simp only [map_word,hr0,hr1]
  change _ ↔ _
  simp only [someBetween, Bool.and_eq_true]
  exact and_congr (someLower_spec k x z) Iff.rfl

def M_innerMid : Machine (Fin 64) (Fin 25) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x2455023d5023d3023d2e2354c20d4c20d2c20d2b2214720d4520d2520d21220c720cc520c4520c41,0x2367020e7020df020dee2366720e6520de520de12224720e4520c6520c612224720e4520c6520c61,0x2566a2526a251ea251e924a6a20e6a20dea20de924a4a20e4a20c6a20c6924a4620e4620c6620c62,0x24e7323e7323df323def24a7320e7320df320def24a5320e5320c7320c6f24a5220e5220c7220c63,0x21084210842108421084210842108421084210842108421084210842108421084210842108421084,0x25a702367020e7020df024a672366520e6520de524a472224720ec520c6524a472224720e4520c65,0x25e6a2566a2526a251ea24a6a24a6a20e6a20dea24a4a24a4a20e4a20c6a24a4624a4620e4620c66,0x24a702367020e7020df024a672366720e6520de524a472224720e4520c6524a472224720e4520c65,0x24e732467323df323df324a732227320df320df324a532225320c7320c7324a522225220c7220c72,0x24e6a23e6a23dea23de92566a2526a251ea251e924a6a20e6a20dea20de924a4a20e4a20c6a20c69,0x24e6a24e6a23e6a23dea25e6a2566a2526a251ea24a6a24a6a20e6a20dea24a4a24a4a20e4a20c6a,0x2367020e7020df020dee2367820e6c20dec20deb2226720e6520de520de12224720e4520c6520c61,0x25a702367020e7020df024a782366c20e6c20dec24a672226720e6520de524a472224720e4520c65,0x24e732467323df323df324a732367320df320df324a532225320c7320c7324a522225220c7220c76,0x2467023e7023df023dee2367020e7020df020dee2226720e6520de520de12224720e4520c6520c61,0x24e7323e7323df323def24e7323e7323df323def24a7320e7320df320def24a5320e5320c7320c6f,0x24e702467023e7023df024a702367020e7020df024a672226720e6520de524a472224720e4520c65,0x24e732467323df323df324e732467323df323df324a732227320df320df324a532225320c7320c73,0x24e7324e7323e7323df324a7324a7320e7320df324a5324a5320e5320c7324a5224a5220e5220c72,0x24e7324e7323e7323df324e7324e7323e7323df324a7324a7320e7320df324a5324a5320e5320c73,0x24e7323e7323df323def25e7325273251f3251ef24a5320e5320c7320c6f24a5320e5320c7320c6f,0x24e7324e7323e7323df325e732567325273251f324a5324a5320ed320c7324a5324a5320e5320c73,0x24e7324e7323e7323df324a7325a7320e7320df324a5324a5320ed320c7324a5224a5220e5220c76,0x24e7324e7323e7323df325e7325e7325273251f324a5324a5320e5320c7324a5324a5320e5320c73,0x24a702367020e7020df024a782367820e6c20dec24a672226720e6520de524a472224720e4520c65] : Array Nat).getD (q).val 0) 5 a.val)
  final q := (0x40140 : Nat).testBit q.val

private def R_innerMid : Machine (Fin 64) (Fin 66) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x850513084451208444920844490083c50e083050d083048d083048b0820507080c505080c485080c4810820307080c305080c105080c101,0x884ea0087ce92087cd92087cd90083ce9e0830e9c0830d9c0830d9a0820c97080cc85080cc05080cc010820b17080cb05080ca85080ca81,0x894e8a0890e8a0890d8a0890d89088ce8a0888e8a0888d8a0888d89088cb0a0888b0a0888a8a0888a89088cb060888b060888a860888a82,0x89ce9d0844e9d0844d9d0844d9b0898e9d080ce9d080cd9d080cd9b0898b1d080cb1d080ca9d080ca9b0898b16080cb16080ca96080ca95,0x810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204,0x8c0ea00884eaf087d612087cd9208b8e9e083cead083161c0830d9c08a8c970820ca9080d585080cc0508a8b170820b29080d405080ca85,0x8c8e8a0894e8a0890e8a0890d8a08c4e8a088ce8a0888e8a0888d8a08c4b0a088cb0a0888b0a0888a8a08c4b06088cb060888b060888a86,0x8d0ea00884e93087ce92087cd9208b8e9e083ceb30830e9c0830d9c08a8c970820c87080cc85080cc0508a8b170820b07080cb05080ca85,0x89ce9d0850e9d0844d9d0844dac0898e9d0820e9d080cd9d080cdac0898b1d0820b1d080ca9d080caac0898b160820b16080ca96080caa8,0x8d8e8a08d4e8a08d4d8a08d4d890894e8a0890e8a0890d8a0890d89088ce8a0888e8a0888d8a0888d89088cb0a0888b0a0888a8a0888a89,0x8dce8a08d8e8a08d4e8a08d4d8a08c8e8a0894e8a0890e8a0890d8a08c4e8a088ce8a0888e8a0888d8a08c4b0a088cb0a0888b0a0888a8a,0x884ea0087ce92087cd92087cd90083ceb80830e8d0830d8d0830d8b0820e97080ce85080cd85080cd810820b17080cb05080ca85080ca81,0x89ce9d0844e9d0844d9d0844d9b08e4e9d0830e9d0830d9d0830d9b0898b1d080cb1d080ca9d080ca9b0898b19080cb19080ca99080ca98,0x8ecea00884eaf087d612087cd9208b8eb8083ceba083160d0830d8d08a8e970820ea9080d605080cd8508a8b170820b29080d405080ca85,0x8c0ea00884e93087ce92087cd9208b8eb8083ce8e0830e8d0830d8d08a8e970820e87080ce85080cd8508a8b170820b07080cb05080ca85,0x89ce9d0850e9d0844d9d0844dac08e4e9d083ce9d0830d9d0830dac0898b1d0820b1d080ca9d080caac0898b190820b19080ca99080caab,0x850ea00844e920844d920844d90083cea00830e920830d920830d900820e97080ce85080cd85080cd810820b17080cb05080ca85080ca81,0x89ce9d0844e9d0844d9d0844d9b089ce9d0844e9d0844d9d0844d9b0898e9d080ce9d080cd9d080cd9b0898b1d080cb1d080ca9d080ca9b,0x8f0ea00850eaf08456120844d9208b8ea0083ceaf08316120830d9208a8e970820ea9080d605080cd8508a8b170820b29080d405080ca85,0x8f0ea00850e930844e920844d9208b8ea0083ce930830e920830d9208a8e970820e87080ce85080cd8508a8b170820b07080cb05080ca85,0x89ce9d0850e9d0844d9d0844dac089ce9d0850e9d0844d9d0844dac0898e9d0820e9d080cd9d080cdac0898b1d0820b1d080ca9d080caac,0x874e9d086ce9d086cd9d086cd9b0858e9d0854e9d0854d9d0854d9b0858b1d0854b1d0854a9d0854a9b0858b160854b160854a960854a95,0x874e9d0874e9d086ce9d086cd9d0858e9d0858e9d0854e9d0854d9d0858b1d0858b1d0854b1d0854a9d0858b160858b160854b160854a96,0x8f4ea00884ea0087ce92087cd9208e4e9e083ce9e0830e9c0830d9c0898c970820c97080cc85080cc050898b170820b17080cb05080ca85,0x874e9d086ce9d086cd9d086cd9b0864e9d0860e9d0860d9d0860d9b0858c9d0854c9d0854c1d0854c1b0858b190854b190854a990854a98,0x874e9d0874e9d086ce9d086cd9d0864e9d0864e9d0860e9d0860d9d0858c9d0858c9d0854c9d0854c1d0858b190858b190854b190854a99,0x884ea0087ce92087cd92087cd90083ce9e0830e9c0830d9c0830d9a0820c97080cc85080cc05080cc010820b17080cb05080ca85080ca81,0x874e9d086ce9d086cd9d086cd9b0874e9d086ce9d086cd9d086cd9b0858e9d0854e9d0854d9d0854d9b0858b1d0854b1d0854a9d0854a9b,0x8ecea00884eaf087d612087cd9208b8e9e083cebf083161c0830d9c08a8c970820ca9080df05080cc0508a8b170820b29080d405080ca85,0x874e9d0874e9d086ce9d086cd9d0874e9d0874e9d086ce9d086cd9d0858e9d0858e9d0854e9d0854d9d0858b1d0858b1d0854b1d0854a9d,0x8f4ea00884ea0087ce92087cd9208e4e9e083ce9e0830e9c0830d9c0898c970820c97080cc85080cc050898b170820b17080cb05080ca85,0x89ce9d0844e9d0844d9d0844d9b08f4e9d087ce9d087cd9d087cd9b0898c9d080cc9d080cc1d080cc1b0898b19080cb19080ca99080ca98,0x89cea00850ea00844e920844d9208e4ea0083cea00830e920830d920898e970820e97080ce85080cd850898b170820b17080cb05080ca85,0x89ce9d0850e9d0844d9d0844dac08f4e9d0884e9d087cd9d087cdac0898c9d0820c9d080cc1d080cc2c0898b190820b19080ca99080cabe,0x8dce9d08d4e9d08d4d9d08d4d9b08c4e9d0888e9d0888d9d0888d9b08c4b1d0888b1d0888a9d0888a9b08c4b160888b160888a960888a95,0x8dce9d08d8e9d08d561d08d4d9d08c4e9d088ce9d088961d0888d9d08c4b1d088cb1d088941d0888a9d08c4b16088cb1608894160888a96,0x8dce9d08d4e9d08d4d9d08d4d9b08c8e9d0890e9d0890d9d0890d9b08c4c9d0888c9d0888c1d0888c1b08c4b1d0888b1d0888a9d0888a9b,0x8dce9d08d8e9d08d561d08d4d9d08c8e9d0894e9d089161d0890d9d08c4c9d088cc9d088959d0888c1d08c4b1d088cb1d088941d0888a9d,0x89ce9d089ce9d0844e9d0844d9d0898e9d0898e9d080ce9d080cd9d0898b1d0898b1d080cb1d080ca9d0898b160898b16080cb16080ca96,0x89ce9d089ce9d0844e9d0844d9d089ce9d089ce9d0844e9d0844d9d0898e9d0898e9d080ce9d080cd9d0898b1d0898b1d080cb1d080ca9d,0x874e9d08b0e9d086d61d086cdac0858e9d08a0e9d085561d0854dac0858b1d08a0b1d085541d0854aac0858b1608a0b1608554160854aa8,0x8d0ea00884eaf087d612087cd9208b8e9e083cec1083161c0830d9c08a8c970820ca9080e005080cc0508a8b170820b29080d405080ca85,0x89ce9d08f0e9d084561d0844dac0898e9d08a8e9d080d61d080cdac0898b1d08a8b1d080d41d080caac0898b1608a8b16080d416080caa8,0x874e9d08b0e9d086d61d086cdac0864e9d08ace9d086161d0860dac0858c9d08a0c9d085559d0854c2c0858b1908a0b1908554190854aab,0x874e9d08b0e9d086d61d086cdac0874e9d08b0e9d086d61d086cdac0858e9d08a0e9d085561d0854dac0858b1d08a0b1d085541d0854aac,0x8c0ea00884eaf087d612087cd9208b8e9e083cead083161c0830d9c08a8c970820ca9080d585080cc0508a8b170820b29080d405080ca85,0x89ce9d08f0e9d084561d0844dac08e4e9d08b8e9d083161d0830dac0898b1d08a8b1d080d41d080caac0898b1908a8b19080d419080cac0,0x8f0ea00850eaf08456120844d9208b8ea0083ceaf08316120830d9208a8e970820ea9080d605080cd8508a8b170820b29080d405080ca85,0x89ce9d08f0e9d084561d0844dac08f4e9d08c0e9d087d61d087cdac0898c9d08a8c9d080d59d080cc2c0898b1908a8b19080d419080caab,0x8dce9d08dce9d08d4e9d08d4d9d08c4e9d08c4e9d0888e9d0888d9d08c4b1d08c4b1d0888b1d0888a9d08c4b1608c4b160888b160888a96,0x8dce9d08dce9d08d4e9d08d4d9d08c8e9d08c8e9d0890e9d0890d9d08c4c9d08c4c9d0888c9d0888c1d08c4b1d08c4b1d0888b1d0888a9d,0x8d0ea00884e93087ce92087cd9208b8e9e083ceb30830e9c0830d9c08a8c970820c87080cc85080cc0508a8b170820b07080cb05080ca85,0x89ce9d08f0e9d084561d0844dac08f4e9d08d0e9d087d61d087cdac0898c9d08a8c9d080e01d080cc2c0898b1908a8b19080d419080cac0,0x8dce9d08d4e9d08d4d9d08d4d9b08dce9d08d4e9d08d4d9d08d4d9b08c4e9d0888e9d0888d9d0888d9b08c4b1d0888b1d0888a9d0888a9b,0x8dce9d08d8e9d08d561d08d4d9d08dce9d08d8e9d08d561d08d4d9d08c4e9d088ce9d088961d0888d9d08c4b1d088cb1d088941d0888a9d,0x8dce9d08dce9d08d4e9d08d4d9d08dce9d08dce9d08d4e9d08d4d9d08c4e9d08c4e9d0888e9d0888d9d08c4b1d08c4b1d0888b1d0888a9d,0x8f4ea00884ea0087ce92087cd9208e4eb8083ceb80830e8d0830d8d0898e970820e97080ce85080cd850898b170820b17080cb05080ca85,0x89ce9d089ce9d0844e9d0844d9d08e4e9d08e4e9d0830e9d0830d9d0898b1d0898b1d080cb1d080ca9d0898b190898b19080cb19080ca99,0x8ecea00884eaf087d612087cd9208b8eb8083ceba083160d0830d8d08a8e970820ea9080d605080cd8508a8b170820b29080d405080ca85,0x89ce9d08f0e9d084561d0844dac08f4e9d08ece9d087d61d087cdac0898c9d08a8c9d080df1d080cc2c0898b1908a8b19080d419080cabe,0x89ce9d08f0e9d084561d0844dac089ce9d08f0e9d084561d0844dac0898e9d08a8e9d080d61d080cdac0898b1d08a8b1d080d41d080caac,0x89ce9d089ce9d0844e9d0844d9d08f4e9d08f4e9d087ce9d087cd9d0898c9d0898c9d080cc9d080cc1d0898b190898b19080cb19080ca99,0x874e9d08b0e9d086d61d086cdac0864e9d08f8e9d086161d0860dac0858c9d08a0c9d0855f1d0854c2c0858b1908a0b1908554190854abe,0x8ecea00884eaf087d612087cd9208b8e9e083cebf083161c0830d9c08a8c970820ca9080df05080cc0508a8b170820b29080d405080ca85,0x874e9d08b0e9d086d61d086cdac0864e9d0900e9d086161d0860dac0858c9d08a0c9d085601d0854c2c0858b1908a0b1908554190854ac0,0x8d0ea00884eaf087d612087cd9208b8e9e083cec1083161c0830d9c08a8c970820ca9080e005080cc0508a8b170820b29080d405080ca85] : Array Nat).getD (q).val 0) 7 a.val)
  final q := (0 : Nat).testBit q.val

private def qc_innerMid (q : Fin 66) : Fin 25 := Fin.ofNat _ ((#[0,1,2,3,4,5,6,7,8,9,10,11,3,12,12,13,14,15,16,16,17,3,18,7,3,18,1,15,5,19,7,3,16,13,3,18,20,21,18,19,18,7,18,22,19,5,18,16,22,18,23,7,18,15,19,19,24,18,12,22,19,18,22,5,18,7] : Array Nat).getD (q).val 0)

private def dr_innerMid : Fin 256 → Fin 64 := fun x => Fin.ofNat _ (packed 0xffef7cefae78df6d74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040ffef7cefae78df6d74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040ffef7cefae78df6d74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040ffef7cefae78df6d74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040 6 x.val)
private def pu_innerMid (x : Fin 64) (d : Digit) : Fin 256 := Fin.ofNat _ (packed 0xfffefdfcfbfaf9f8f7f6f5f4f3f2f1f0efeeedecebeae9e8e7e6e5e4e3e2e1e0dfdedddcdbdad9d8d7d6d5d4d3d2d1d0cfcecdcccbcac9c8c7c6c5c4c3c2c1c0bfbebdbcbbbab9b8b7b6b5b4b3b2b1b0afaeadacabaaa9a8a7a6a5a4a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a898887868584838281807f7e7d7c7b7a797877767574737271706f6e6d6c6b6a696867666564636261605f5e5d5c5b5a595857565554535251504f4e4d4c4b4a494847464544434241403f3e3d3c3b3a393837363534333231302f2e2d2c2b2a292827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100 8 (x.val+64*d.val))
private def members_innerMid (q : Fin 66) : Nat := (#[1,65798,20,0x20204,4,65804,36,66572,0x20804,68,132,69638,0x22004,69644,81932,0x28004,0x41006,0x82004,0x4100c,0x4400c,0x88004,0x20004,0x100004,0x400040c,0xa0004,0x300004,69894,0x80004,69900,0x200004,0x400440c,0xa2004,0x800400c,0xa8004,0x420004,0x500004,0x480004,0x600004,0x100804,0x208004,0x120004,66828,0x120804,0x220004,0x280004,82188,0x128004,0x4500c,0x228004,0x900004,0xa00004,82956,0x328004,0x1080004,0x1200004,0x2200004,0x400400c,0x108004,86028,0x2a8004,0x288004,0x308004,0x2a0004,86284,0x320004,83212] : Array Nat).getD (q).val 0
private def tg_innerMid (s : Fin 28) (i : Fin 64) : Nat := packed ((#[0x400880040000084004400c000000400820040000084004100c000000400820040000044004100c0000004008200400000440041006000000400280040000084001400c000000400220040000084001100c000000400220040000044001100c0000004002200400000440011006000000400208040000084001040c000000400202040000084001010c000000400202040000044001010c0000004002020400000440010106000000400208040000024001040c000000400202040000024001010c000000400202040000014001010c0000004002020400000140010106,0x400880040200004000400c000000400820040200004000100c000000400820040080004000100c0000004008200400800040001006000000400280040200004000400c000000400220040200004000100c000000400220040080004000100c0000004002200400800040001006000000400208040200004000040c000000400202040200004000010c000000400202040080004000010c0000004002020400800040000106000000400208040100004000040c000000400202040100004000010c000000400202040020004000010c0000004002020400200040000106,0x4000000400000040000004000000400000040000004000000400000040000004000000400000040000004000000400000040000004000000400000040000004000000400000040000004000000400000040000004000000400000040000004000000400000040000004000000400000040000004000000400000040000004000000400000040000004000000400000040000004000000400000040000004000000400000040000004000000400000040000004000000400000040000004000000400000040000004000000400000040000004000000400000040000004,0x402080040200004000400c000000400880040200004000400c000000400820040200004000100c000000400820040080004000100c000000401080040200004000400c000000400280040200004000400c000000400220040200004000100c000000400220040080004000100c000000401008040200004000040c000000400208040200004000040c000000400202040200004000010c000000400202040080004000010c000000401008040100004000040c000000400208040100004000040c000000400202040100004000010c000000400202040020004000010c,0x4060000402000040000084000000404800040200004000008400000040480004008000400000840000004048000400800040000044000000405000040200004000008400000040420004020000400000840000004042000400800040000084000000404200040080004000004400000040500004010000400000840000004042000401000040000084000000404200040020004000008400000040420004002000400000440000004050000401000040000024000000404200040100004000002400000040420004002000400000240000004042000400200040000014,0x40a0000402000040000084000000406000040200004000008400000040480004020000400000840000004048000400800040000084000000409000040200004000008400000040500004020000400000840000004042000402000040000084000000404200040080004000008400000040900004010000400000840000004050000401000040000084000000404200040100004000008400000040420004002000400000840000004090000401000040000024000000405000040100004000002400000040420004010000400000240000004042000400200040000024,0x4120000402000040000084000000410800040200004000008400000041080004008000400000840000004108000400800040000044000000406000040200004000008400000040480004020000400000840000004048000400800040000084000000404800040080004000004400000040500004020000400000840000004042000402000040000084000000404200040080004000008400000040420004008000400000440000004050000401000040000084000000404200040100004000008400000040420004002000400000840000004042000400200040000044,0x422000040200004000008400000041200004020000400000840000004108000402000040000084000000410800040080004000008400000040a000040200004000008400000040600004020000400000840000004048000402000040000084000000404800040080004000008400000040900004020000400000840000004050000402000040000084000000404200040200004000008400000040420004008000400000840000004090000401000040000084000000405000040100004000008400000040420004010000400000840000004042000400200040000084,0x4002000402000040004004000000400200040200004000100400000040020004008000400010040000004002000400800040001004000000400200040200004000040400000040020004020000400001040000004002000400800040000104000000400200040080004000010400000040020004010000400004040000004002000401000040000104000000400200040020004000010400000040020004002000400001040000004002000401000040000404000000400200040100004000010400000040020004002000400001040000004002000400200040000104,0x4000800400000040200004000000400020040000004020000400000040002004000000402000040000004000200400000040080004000000400008040000004020000400000040000204000000402000040000004000020400000040200004000000400002040000004008000400000040000804000000402000040000004000020400000040200004000000400002040000004020000400000040000204000000400800040000004000080400000040100004000000400002040000004010000400000040000204000000401000040000004000020400000040020004,0x4010000402000040004004000000400200040200004000400400000040020004020000400010040000004002000400800040001004000000401000040200004000040400000040020004020000400004040000004002000402000040000104000000400200040080004000010400000040100004010000400004040000004002000401000040000404000000400200040100004000010400000040020004002000400001040000004010000401000040000404000000400200040100004000040400000040020004010000400001040000004002000400200040000104,0x4000800400000040200004000000400080040000004020000400000040002004000000402000040000004000200400000040200004000000400008040000004020000400000040000804000000402000040000004000020400000040200004000000400002040000004020000400000040000804000000402000040000004000080400000040200004000000400002040000004020000400000040000204000000402000040000004000080400000040100004000000400008040000004010000400000040000204000000401000040000004000020400000040100004,0x4008000402000040004004000000400800040200004000100400000040080004008000400010040000004008000400800040001004000000400200040200004000400400000040020004020000400010040000004002000400800040001004000000400200040080004000100400000040020004020000400004040000004002000402000040000104000000400200040080004000010400000040020004008000400001040000004002000401000040000404000000400200040100004000010400000040020004002000400001040000004002000400200040000104,0x4000800400000040200004000000400020040000004020000400000040002004000000402000040000004000200400000040080004000000400080040000004020000400000040002004000000402000040000004000200400000040200004000000400020040000004008000400000040000804000000402000040000004000020400000040200004000000400002040000004020000400000040000204000000400800040000004000080400000040200004000000400002040000004020000400000040000204000000402000040000004000020400000040080004,0x4020000402000040004004000000400800040200004000400400000040080004020000400010040000004008000400800040001004000000401000040200004000400400000040020004020000400040040000004002000402000040001004000000400200040080004000100400000040100004020000400004040000004002000402000040000404000000400200040200004000010400000040020004008000400001040000004010000401000040000404000000400200040100004000040400000040020004010000400001040000004002000400200040000104,0x4000800400000040200004000000400080040000004020000400000040002004000000402000040000004000200400000040200004000000400080040000004020000400000040008004000000402000040000004000200400000040200004000000400020040000004020000400000040000804000000402000040000004000080400000040200004000000400002040000004020000400000040000204000000402000040000004000080400000040200004000000400008040000004020000400000040000204000000402000040000004000020400000040200004,0x4002000400000048000004000000400200040000004004000400000040020004000000400400040000004002000400000040040004000000400200040000004400000400000040020004000000400100040000004002000400000040010004000000400200040000004001000400000040020004000000440000040000004002000400000040010004000000400200040000004001000400000040020004000000400100040000004002000400000044000004000000400200040000004001000400000040020004000000400100040000004002000400000040010004,0x4020000402000040200004000000400800040200004020000400000040080004008000402000040000004008000400800040080004000000401000040200004020000400000040020004020000402000040000004002000400800040200004000000400200040080004008000400000040100004010000402000040000004002000401000040200004000000400200040020004020000400000040020004002000400800040000004010000401000040100004000000400200040100004010000400000040020004002000401000040000004002000400200040020004,0x4008000400000048000004000000400800040000004004000400000040080004000000400400040000004008000400000040040004000000400200040000004800000400000040020004000000400400040000004002000400000040040004000000400200040000004004000400000040020004000000440000040000004002000400000040010004000000400200040000004001000400000040020004000000400100040000004002000400000044000004000000400200040000004001000400000040020004000000400100040000004002000400000040010004,0x4020000402000040200004000000400800040200004020000400000040080004008000402000040000004008000400800040080004000000402000040200004020000400000040080004020000402000040000004008000400800040200004000000400800040080004008000400000040100004020000402000040000004002000402000040200004000000400200040080004020000400000040020004008000400800040000004010000401000040200004000000400200040100004020000400000040020004002000402000040000004002000400200040080004,0x4020000402000040200004000000402000040200004020000400000040080004020000402000040000004008000400800040200004000000401000040200004020000400000040100004020000402000040000004002000402000040200004000000400200040080004020000400000040100004010000402000040000004010000401000040200004000000400200040100004020000400000040020004002000402000040000004010000401000040100004000000401000040100004010000400000040020004010000401000040000004002000400200040100004,0x4020000402000040200004000000402000040200004020000400000040080004020000402000040000004008000400800040200004000000402000040200004020000400000040200004020000402000040000004008000402000040200004000000400800040080004020000400000040100004020000402000040000004010000402000040200004000000400200040200004020000400000040020004008000402000040000004010000401000040200004000000401000040100004020000400000040020004010000402000040000004002000400200040200004,0x4200000402000040000004000000410000040200004000000400000041000004008000400000040000004100000400800040000004000000408000040200004000000400000040400004020000400000040000004040000400800040000004000000404000040080004000000400000040800004010000400000040000004040000401000040000004000000404000040020004000000400000040400004002000400000040000004080000401000040000004000000404000040100004000000400000040400004002000400000040000004040000400200040000004,0x4200000402000040000004000000420000040200004000000400000041000004020000400000040000004100000400800040000004000000408000040200004000000400000040800004020000400000040000004040000402000040000004000000404000040080004000000400000040800004010000400000040000004080000401000040000004000000404000040100004000000400000040400004002000400000040000004080000401000040000004000000408000040100004000000400000040400004010000400000040000004040000400200040000004,0x4200000402000040000004000000410000040200004000000400000041000004008000400000040000004100000400800040000004000000420000040200004000000400000041000004020000400000040000004100000400800040000004000000410000040080004000000400000040800004020000400000040000004040000402000040000004000000404000040080004000000400000040400004008000400000040000004080000401000040000004000000404000040100004000000400000040400004002000400000040000004040000400200040000004,0x4200000402000040000004000000420000040200004000000400000041000004020000400000040000004100000400800040000004000000420000040200004000000400000042000004020000400000040000004100000402000040000004000000410000040080004000000400000040800004020000400000040000004080000402000040000004000000404000040200004000000400000040400004008000400000040000004080000401000040000004000000408000040100004000000400000040400004010000400000040000004040000400200040000004,0x4010000400000048000004000000400200040000004800000400000040020004000000400400040000004002000400000040040004000000401000040000004400000400000040020004000000440000040000004002000400000040010004000000400200040000004001000400000040100004000000440000040000004002000400000044000004000000400200040000004001000400000040020004000000400100040000004010000400000044000004000000400200040000004400000400000040020004000000400100040000004002000400000040010004,0x4020000400000048000004000000400800040000004800000400000040080004000000400400040000004008000400000040040004000000401000040000004800000400000040020004000000480000040000004002000400000040040004000000400200040000004004000400000040100004000000440000040000004002000400000044000004000000400200040000004001000400000040020004000000400100040000004010000400000044000004000000400200040000004400000400000040020004000000400100040000004002000400000040010004] : Array Nat).getD (s).val 0) 28 i.val
def innerMid {l : ℕ} (k x y : Tape l) : Prop := ∃ z : Tape l, someBetween k x y z

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def step_innerMid {l : ℕ} (f : Fin l → Fin 64) : accepts M_innerMid (word f) ↔ ∃ d : Tape l, accepts M_someBetween (word (fun i => pu_innerMid (f i) (d i))) := projected_mask M_someBetween M_innerMid R_innerMid dr_innerMid pu_innerMid (by decide +kernel) (by decide +kernel) qc_innerMid members_innerMid tg_innerMid (by intro q; fin_cases q <;> decide +kernel) (by decide +kernel) (by intro q; fin_cases q <;> decide +kernel) (by intro q; fin_cases q <;> decide +kernel) (by intro q; fin_cases q <;> decide +kernel) f

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def innerMid_spec {l : ℕ} (k x y : Tape l) : accepts M_innerMid (word (fun pos => (Fin.ofNat 64 (1 * (k pos).val + 4 * (x pos).val + 16 * (y pos).val)))) ↔ innerMid k x y := by
  have hr : ∀ (k : Digit) (x : Digit) (y : Digit) (z : Digit), pu_innerMid (Fin.ofNat 64 (1 * (k).val + 4 * (x).val + 16 * (y).val)) z = (Fin.ofNat 256 (1 * (k).val + 4 * (x).val + 16 * (y).val + 64 * (z).val)) := by decide +kernel
  rw [step_innerMid]
  unfold innerMid
  apply exists_congr
  intro z
  simp only [hr]
  exact someBetween_spec k x y z

def M_bothSame : Machine (Fin 64) (Fin 13) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x2b2928292222222a282928272222222622222222225222222224222322222221,0x2b2228222222222228222827222222262222222222b222222222222322222221,0x2222222222222222222222222222222222222222222222222222222222222222,0x2b2222222222222228222227222222222222222222b222222222222322222222,0x2b22222222222222282222292222222222222222222222222222222422222222,0x2c222c22222222222c222b22222222222222222222b222222222222222222225,0x2b2228222222222222222227222222262222222222b222222222222222222222,0x2b2222222222222222222227222222222222222222b222222222222222222222,0x222222222222222222222822222222222222222222222222222222222222222b,0x2b22222222222222222222292222222222222222222222222222222222222222,0x2b22282222222222222222292222222a22222222222222222222222222222222,0x222222222222222222222b22222222222222222222b22222222222222222222b,0x222222222222222222222c22222222222222222222b222222222222222222222] : Array Nat).getD (q).val 0) 4 a.val)
  final q := (2339 : Nat).testBit q.val

private def R_bothSame : Machine (Fin 64) (Fin 33) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x9b09a09909809611709609509409309209108f11008f08e08828d08628c0822c2082289088087086085082103082081,0x9b08209908c09620209608909409009209108f21008f08e08858208658c0826c2082589088083086085082203082081,0x82082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082,0x9608209608209608209608208f09008f09008f09008f090082582082582082582082582082083082083082083082083,0x9c08208808208220208208409c08208808208220208208409c08208808208220208208409c082088082082202082084,0x9b08209608c09620209608209409008f09108f21008f09008858208258c0826c2082582088083082085082203082083,0x82082086082082082082088082082086082082082082088082082086082082082082088082082086082082082082088,0x9b08209608d09608209608209409008f09308f09008f09008858208258d082582082582088083082087082083082083,0x82082088082082202082088082082088082082202082088082082088082082202082088082082088082082202082088,0x8808208608c08220208208908808208608c08220208208908808208608c08220208208908808208608c082202082089,0x9d08209d08209d08209d08209608209608209608209608208258208258208258208258208208a08208a08208a08208a,0xa008209f08209d20209d08409e08209b08209620209608409c5820885820826c208258409c08a08808a08220a08208b,0x8808208208c08220208208208808208208c08220208208208808208208c08220208208208808208208c082202082082,0x8808208208d08208208208208808208208d08208208208208808208208d08208208208208808208208d082082082082,0x9b08209908c09620209608908809008609108221008208e08858208658c0826c208258908808208608c082202082089,0x8208208208208208208208208f08208f08208f08208f082082082082082082082082082082096082096082096082096,0x96082096082096082096082082090082090082090082090082582082582082582082582082082082082082082082082,0x9b08209608c09620209608208809008209108221008209008858208258c0826c208258208808208208c082202082082,0x8208208608208208208208808f08209208208f08208f08808208208608208208208208808209608609608209608209b,0x9b08209608d09608209608208809008209308209008209008858208258d08258208258208808208208d082082082082,0x8208208808208220208208808f08209408208f20208f08808208208808208220208208808209608809608221608209b,0x9b08209908c09620209608908809708609808221708209508808208608c08220208208908808208608c082202082089,0x82082082082082082082082096082096082096082096082082582082582082582082582082096082096082096082096,0x96082096082096082096082082097082097082097082097082082082082082082082082082082082082082082082082,0x9b08209608c09620209608208809708209808221708209708808208208c08220208208208808208208c082202082082,0x8208208608208208208208809608209908209608209608808258208658208258208258808209608609608209608209b,0x9b08209608d09608209608208809708209a08209708209708808208208d08208208208208808208208d082082082082,0x8208208808208220208208809608209b0820962020960880825820885820826c208258808209608809608221608209b,0x8208209c08208220208208208208209c08208220208208208208209c08208220208208208208209c082082202082082,0x8208208208208208208208209d08209d08209d08209d082082582082582082582082582082082082082082082082082,0x8208209c08208220208208209608209e08209620209608208258209c5820826c208258208209609c096082216082096,0x8208208808208220208208809d08209f08209d20209d0880825820885820826c2082588082082088082082202082088,0x8208209c08208220208208209d0820a008209d20209d08208258209c5820826c208258208208209c082082202082082] : Array Nat).getD (q).val 0) 6 a.val)
  final q := (0 : Nat).testBit q.val

private def qc_bothSame (q : Fin 33) : Fin 13 := Fin.ofNat _ ((#[0,1,2,2,2,3,2,4,2,2,2,5,2,2,6,2,2,7,8,9,8,10,2,2,9,8,9,11,2,2,12,12,12] : Array Nat).getD (q).val 0)

private def qa_bothSame (q : Fin 33) : Fin 9 := Fin.ofNat _ ((#[0,1,2,2,3,4,5,6,7,1,2,3,4,6,1,2,2,4,5,6,7,1,2,2,4,5,6,7,8,2,8,7,8] : Array Nat).getD (q).val 0)

private def qb_bothSame (q : Fin 33) : Fin 9 := Fin.ofNat _ ((#[0,1,2,1,2,1,2,1,2,2,3,3,2,2,4,5,4,4,5,4,5,6,7,6,6,7,6,7,2,8,7,8,8] : Array Nat).getD (q).val 0)

private def ra_bothSame : Fin 64 → Fin 16 := fun x => Fin.ofNat _ (packed 0xfedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210 4 x.val)

private def rb_bothSame : Fin 64 → Fin 16 := fun x => Fin.ofNat _ (packed 0xfedcfedcfedcfedcba98ba98ba98ba9876547654765476543210321032103210 4 x.val)

def bothSame {l : ℕ} (k x y : Tape l) : Prop := block k x ∧ block k y

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def step_bothSame (w : List (Fin 64)) : M_bothSame.final (run M_bothSame M_bothSame.start w) = (fun x y => x && y) (M_block.final (run M_block M_block.start (w.map ra_bothSame))) (M_block.final (run M_block M_block.start (w.map rb_bothSame))) := combine M_block M_block M_bothSame R_bothSame ra_bothSame rb_bothSame (fun x y => x && y) qa_bothSame qb_bothSame qc_bothSame (by decide +kernel) (by intro q; fin_cases q <;> decide +kernel) (by intro q; fin_cases q <;> decide +kernel) w

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def bothSame_spec {l : ℕ} (k x y : Tape l) : accepts M_bothSame (word (fun pos => (Fin.ofNat 64 (1 * (k pos).val + 4 * (x pos).val + 16 * (y pos).val)))) ↔ bothSame k x y := by
  have hr0 : ∀ (k : Digit) (x : Digit) (y : Digit), ra_bothSame ((Fin.ofNat 64 (1 * (k).val + 4 * (x).val + 16 * (y).val))) = (Fin.ofNat 16 (1 * (k).val + 4 * (x).val)) := by decide +kernel
  have hr1 : ∀ (k : Digit) (x : Digit) (y : Digit), rb_bothSame ((Fin.ofNat 64 (1 * (k).val + 4 * (x).val + 16 * (y).val))) = (Fin.ofNat 16 (1 * (k).val + 4 * (y).val)) := by decide +kernel
  unfold accepts
  rw [step_bothSame]
  simp only [map_word,hr0,hr1]
  change _ ↔ _
  simp only [bothSame, Bool.and_eq_true]
  exact and_congr (block_spec k x) (block_spec k y)

def M_orderInner : Machine (Fin 64) (Fin 11) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x2222222222222222272622222222222222222222225222222224222322222221,0x2222222222222222272222222222222222222222222222222222222322222221,0x2222222222222222222222222222222222222222222222222222222222222222,0x2822222222222222272222292222222222222222228222222222222322222222,0x2822222222222222272222262222222222222222222222222222222422222222,0x22222222222222222a2222222222222222222222222222222222222222222225,0x2822222222222222222222262222222222222222222222222222222222222222,0x2222222222222222222227222222222222222222222222222222222222222228,0x2222222222222222222228222222222222222222228222222222222222222228,0x2822222222222222222222292222222222222222228222222222222222222222,0x222222222222222222222a222222222222222222228222222222222222222222] : Array Nat).getD (q).val 0) 4 a.val)
  final q := (384 : Nat).testBit q.val

private def R_orderInner : Machine (Fin 64) (Fin 19) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x1384d1244d108421084c1ac6a12448108421084718c6318c63108c21084218c6518c6418c6310841,0x138421244210842108421ac6312448108421084718c6318c63109c21084218c6318c6418c6310841,0x1084210842108421084218c6310842108421084218c6318c63108421084218c6318c6318c6310842,0x18c6310842108421084218c6318c63108421084218c6318c6318c631084218c6318c6318c6318c63,0x1bc631084210842108421ac6318c70108421084218c6318c6318de31084218c6318c6418c6318c63,0x1bc631084210842108421ac6318c6a108421084218c6318c6318c631084218c6318c6518c6318c63,0x148421484210842108421c46313842108421084218c6318c63109c21084218c6318c6318c6310846,0x1384212442108421084218c6310848108421084718c6318c63109c21084218c6318c6318c6310842,0x1384210842108421084218c6310848108421084218c6318c63109c21084218c6318c6318c6310842,0x1084210842108421084218c6312442108421084218c6318c63108421084218c6318c6318c631084e,0x1bc6310842108421084218c6318c6a108421084218c6318c6318c631084218c6318c6318c6318c63,0x18c6310842108421084218c631ac63108421084218c6318c6318c631084218c6318c6318c6318c6f,0x1384212442108421084218c631084d108421084c18c6318c63108421084218c6318c6318c6310842,0x1384210842108421084218c631084d108421084218c6318c63108421084218c6318c6318c6310842,0x1084210842108421084218c6313842108421084218c6318c63109c21084218c6318c6318c631084e,0x18c6310842108421084218c631bc63108421084218c6318c6318de31084218c6318c6318c6318c6f,0x1bc6310842108421084218c6318c70108421084218c6318c6318de31084218c6318c6318c6318c63,0x18c6310842108421084218c631c463108421084218c6318c6318de31084218c6318c6318c6318c63,0x1084210842108421084218c6314842108421084218c6318c63109c21084218c6318c6318c6310842] : Array Nat).getD (q).val 0) 5 a.val)
  final q := (0 : Nat).testBit q.val

private def qc_orderInner (q : Fin 19) : Fin 11 := Fin.ofNat _ ((#[0,1,2,2,3,4,5,2,2,2,6,7,2,2,2,8,9,10,2] : Array Nat).getD (q).val 0)

private def qa_orderInner (q : Fin 19) : Fin 13 := Fin.ofNat _ ((#[0,1,2,2,3,4,5,6,7,8,9,8,10,9,11,11,7,12,12] : Array Nat).getD (q).val 0)

private def qb_orderInner (q : Fin 19) : Fin 2 := Fin.ofNat _ ((#[0,0,0,1,1,1,0,0,0,0,1,1,0,0,0,1,1,1,0] : Array Nat).getD (q).val 0)

private def ra_orderInner : Fin 64 → Fin 64 := fun x => Fin.ofNat _ (packed 0xffef7cefae78df6d74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040 6 x.val)

private def rb_orderInner : Fin 64 → Fin 16 := fun x => Fin.ofNat _ (packed 0xffffbbbb77773333eeeeaaaa66662222dddd999955551111cccc888844440000 4 x.val)

def orderInner {l : ℕ} (k x y : Tape l) : Prop := bothSame k x y ∧ lt y x

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def step_orderInner (w : List (Fin 64)) : M_orderInner.final (run M_orderInner M_orderInner.start w) = (fun x y => x && y) (M_bothSame.final (run M_bothSame M_bothSame.start (w.map ra_orderInner))) (M_lt.final (run M_lt M_lt.start (w.map rb_orderInner))) := combine M_bothSame M_lt M_orderInner R_orderInner ra_orderInner rb_orderInner (fun x y => x && y) qa_orderInner qb_orderInner qc_orderInner (by decide +kernel) (by intro q; fin_cases q <;> decide +kernel) (by intro q; fin_cases q <;> decide +kernel) w

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def orderInner_spec {l : ℕ} (k x y : Tape l) : accepts M_orderInner (word (fun pos => (Fin.ofNat 64 (1 * (k pos).val + 4 * (x pos).val + 16 * (y pos).val)))) ↔ orderInner k x y := by
  have hr0 : ∀ (k : Digit) (x : Digit) (y : Digit), ra_orderInner ((Fin.ofNat 64 (1 * (k).val + 4 * (x).val + 16 * (y).val))) = (Fin.ofNat 64 (1 * (k).val + 4 * (x).val + 16 * (y).val)) := by decide +kernel
  have hr1 : ∀ (k : Digit) (x : Digit) (y : Digit), rb_orderInner ((Fin.ofNat 64 (1 * (k).val + 4 * (x).val + 16 * (y).val))) = (Fin.ofNat 16 (1 * (y).val + 4 * (x).val)) := by decide +kernel
  unfold accepts
  rw [step_orderInner]
  simp only [map_word,hr0,hr1]
  change _ ↔ _
  simp only [orderInner, Bool.and_eq_true]
  exact and_congr (bothSame_spec k x y) Iff.rfl

def M_neginner : Machine (Fin 64) (Fin 25) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x2455023d5023d3023d2e2354c20d4c20d2c20d2b2214720d4520d2520d21220c720cc520c4520c41,0x2367020e7020df020dee2366720e6520de520de12224720e4520c6520c612224720e4520c6520c61,0x2566a2526a251ea251e924a6a20e6a20dea20de924a4a20e4a20c6a20c6924a4620e4620c6620c62,0x24e7323e7323df323def24a7320e7320df320def24a5320e5320c7320c6f24a5220e5220c7220c63,0x21084210842108421084210842108421084210842108421084210842108421084210842108421084,0x25a702367020e7020df024a672366520e6520de524a472224720ec520c6524a472224720e4520c65,0x25e6a2566a2526a251ea24a6a24a6a20e6a20dea24a4a24a4a20e4a20c6a24a4624a4620e4620c66,0x24a702367020e7020df024a672366720e6520de524a472224720e4520c6524a472224720e4520c65,0x24e732467323df323df324a732227320df320df324a532225320c7320c7324a522225220c7220c72,0x24e6a23e6a23dea23de92566a2526a251ea251e924a6a20e6a20dea20de924a4a20e4a20c6a20c69,0x24e6a24e6a23e6a23dea25e6a2566a2526a251ea24a6a24a6a20e6a20dea24a4a24a4a20e4a20c6a,0x2367020e7020df020dee2367820e6c20dec20deb2226720e6520de520de12224720e4520c6520c61,0x25a702367020e7020df024a782366c20e6c20dec24a672226720e6520de524a472224720e4520c65,0x24e732467323df323df324a732367320df320df324a532225320c7320c7324a522225220c7220c76,0x2467023e7023df023dee2367020e7020df020dee2226720e6520de520de12224720e4520c6520c61,0x24e7323e7323df323def24e7323e7323df323def24a7320e7320df320def24a5320e5320c7320c6f,0x24e702467023e7023df024a702367020e7020df024a672226720e6520de524a472224720e4520c65,0x24e732467323df323df324e732467323df323df324a732227320df320df324a532225320c7320c73,0x24e7324e7323e7323df324a7324a7320e7320df324a5324a5320e5320c7324a5224a5220e5220c72,0x24e7324e7323e7323df324e7324e7323e7323df324a7324a7320e7320df324a5324a5320e5320c73,0x24e7323e7323df323def25e7325273251f3251ef24a5320e5320c7320c6f24a5320e5320c7320c6f,0x24e7324e7323e7323df325e732567325273251f324a5324a5320ed320c7324a5324a5320e5320c73,0x24e7324e7323e7323df324a7325a7320e7320df324a5324a5320ed320c7324a5224a5220e5220c76,0x24e7324e7323e7323df325e7325e7325273251f324a5324a5320e5320c7324a5324a5320e5320c73,0x24a702367020e7020df024a782367820e6c20dec24a672226720e6520de524a472224720e4520c65] : Array Nat).getD (q).val 0) 5 a.val)
  final q := (0x1fbfebf : Nat).testBit q.val

private def R_neginner : Machine (Fin 64) (Fin 25) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x2455023d5023d3023d2e2354c20d4c20d2c20d2b2214720d4520d2520d21220c720cc520c4520c41,0x2367020e7020df020dee2366720e6520de520de12224720e4520c6520c612224720e4520c6520c61,0x2566a2526a251ea251e924a6a20e6a20dea20de924a4a20e4a20c6a20c6924a4620e4620c6620c62,0x24e7323e7323df323def24a7320e7320df320def24a5320e5320c7320c6f24a5220e5220c7220c63,0x21084210842108421084210842108421084210842108421084210842108421084210842108421084,0x25a702367020e7020df024a672366520e6520de524a472224720ec520c6524a472224720e4520c65,0x25e6a2566a2526a251ea24a6a24a6a20e6a20dea24a4a24a4a20e4a20c6a24a4624a4620e4620c66,0x24a702367020e7020df024a672366720e6520de524a472224720e4520c6524a472224720e4520c65,0x24e732467323df323df324a732227320df320df324a532225320c7320c7324a522225220c7220c72,0x24e6a23e6a23dea23de92566a2526a251ea251e924a6a20e6a20dea20de924a4a20e4a20c6a20c69,0x24e6a24e6a23e6a23dea25e6a2566a2526a251ea24a6a24a6a20e6a20dea24a4a24a4a20e4a20c6a,0x2367020e7020df020dee2367820e6c20dec20deb2226720e6520de520de12224720e4520c6520c61,0x25a702367020e7020df024a782366c20e6c20dec24a672226720e6520de524a472224720e4520c65,0x24e732467323df323df324a732367320df320df324a532225320c7320c7324a522225220c7220c76,0x2467023e7023df023dee2367020e7020df020dee2226720e6520de520de12224720e4520c6520c61,0x24e7323e7323df323def24e7323e7323df323def24a7320e7320df320def24a5320e5320c7320c6f,0x24e702467023e7023df024a702367020e7020df024a672226720e6520de524a472224720e4520c65,0x24e732467323df323df324e732467323df323df324a732227320df320df324a532225320c7320c73,0x24e7324e7323e7323df324a7324a7320e7320df324a5324a5320e5320c7324a5224a5220e5220c72,0x24e7324e7323e7323df324e7324e7323e7323df324a7324a7320e7320df324a5324a5320e5320c73,0x24e7323e7323df323def25e7325273251f3251ef24a5320e5320c7320c6f24a5320e5320c7320c6f,0x24e7324e7323e7323df325e732567325273251f324a5324a5320ed320c7324a5324a5320e5320c73,0x24e7324e7323e7323df324a7325a7320e7320df324a5324a5320ed320c7324a5224a5220e5220c76,0x24e7324e7323e7323df325e7325e7325273251f324a5324a5320e5320c7324a5324a5320e5320c73,0x24a702367020e7020df024a782367820e6c20dec24a672226720e6520de524a472224720e4520c65] : Array Nat).getD (q).val 0) 5 a.val)
  final q := (0 : Nat).testBit q.val

private def qc_neginner (q : Fin 25) : Fin 25 := Fin.ofNat _ ((#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24] : Array Nat).getD (q).val 0)

private def qa_neginner (q : Fin 25) : Fin 25 := Fin.ofNat _ ((#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24] : Array Nat).getD (q).val 0)

private def qb_neginner (_q : Fin 25) : Fin 1 := Fin.ofNat _ (0)

private def ra_neginner : Fin 64 → Fin 64 := fun x => Fin.ofNat _ (packed 0xffef7cefae78df6d74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040 6 x.val)

private def rb_neginner : Fin 64 → Fin 4 := fun x => Fin.ofNat _ (packed 0xe4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4 2 x.val)

def neginner {l : ℕ} (k x y : Tape l) : Prop := innerMid k x y → reject k

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def step_neginner (w : List (Fin 64)) : M_neginner.final (run M_neginner M_neginner.start w) = (fun x y => !x || y) (M_innerMid.final (run M_innerMid M_innerMid.start (w.map ra_neginner))) (M_reject.final (run M_reject M_reject.start (w.map rb_neginner))) := combine M_innerMid M_reject M_neginner R_neginner ra_neginner rb_neginner (fun x y => !x || y) qa_neginner qb_neginner qc_neginner (by decide +kernel) (by intro q; fin_cases q <;> decide +kernel) (by intro q; fin_cases q <;> decide +kernel) w

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def neginner_spec {l : ℕ} (k x y : Tape l) : accepts M_neginner (word (fun pos => (Fin.ofNat 64 (1 * (k pos).val + 4 * (x pos).val + 16 * (y pos).val)))) ↔ neginner k x y := by
  have hr0 : ∀ (k : Digit) (x : Digit) (y : Digit), ra_neginner ((Fin.ofNat 64 (1 * (k).val + 4 * (x).val + 16 * (y).val))) = (Fin.ofNat 64 (1 * (k).val + 4 * (x).val + 16 * (y).val)) := by decide +kernel
  have hr1 : ∀ (k : Digit) (x : Digit) (y : Digit), rb_neginner ((Fin.ofNat 64 (1 * (k).val + 4 * (x).val + 16 * (y).val))) = (Fin.ofNat 4 (1 * (k).val)) := by decide +kernel
  unfold accepts
  rw [step_neginner]
  simp only [map_word,hr0,hr1]
  change _ ↔ _
  simp only [neginner, boolImp]
  exact imp_congr (innerMid_spec k x y) Iff.rfl

def M_inner : Machine (Fin 64) (Fin 9) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x2222222222222222262522222222222222222222224222222222222322222221,0x2222222222222222262222222222222222222222222222222222222322222221,0x2222222222222222222222222222222222222222222222222222222222222222,0x2722222222222222222222232222222222222222227222222222222222222222,0x2222222222222222282222222222222222222222222222222222222222222224,0x2722222222222222222222252222222222222222222222222222222222222222,0x2222222222222222222226222222222222222222222222222222222222222227,0x2222222222222222222227222222222222222222227222222222222222222227,0x2222222222222222222228222222222222222222227222222222222222222222] : Array Nat).getD (q).val 0) 4 a.val)
  final q := (192 : Nat).testBit q.val

private def R_inner : Machine (Fin 64) (Fin 39) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x1163551143551142d51142d31123511033501032d01032cf10934e1033451033051032ca1091c81031c6103085103081,0x11961510361510351510351311260e10360510350510350a1095ce1035c51030c51030ca1095ce1035c61030c51030c1,0x11b60d11a60d11a50d11a50b11760d10360d10350d10350b1175cd1035cd1030cd1030cb1175c71035c71030c71030c2,0x1186181146181145181145141176181036181035181035141175d81035d81030d81030d41175d71035d71030d71030c3,0x104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104,0x11c61511961510361510351511760e1196051036051035051175ce1095ce1037051030c51175ce1095ce1035c51030c5,0x11e61511961510361510351512060e11961f1036051035051175ce1095ce1037851030c51175ce1095dd1035c51030c5,0x12160d11b60d11a60d11a50d11760d11760d10360d10350d1175cd1175cd1035cd1030cd1175c71175c71035c71030c7,0x12361511961510361510351512060e1196221036051035051175ce1095ce1035c51030c51175ce1095c81035c51030c5,0x1186181166181145181145181176181096181035181035181175d81095d81030d81030d81175d71095d71030d71030d7,0x11961510361510351510351311960e10360510350510350a1095ce1035c51030c51030ca1095ce1035c51030c51030ca,0x11860d11460d11450d11450b11b60d11a60d11a50d11a50b11760d10360d10350d10350b1175cd1035cd1030cd1030cb,0x11860d11460d11450d11450b12460d11a60d11a50d11a50b11760d10360d10350d10350b1175cd1035cd1030cd1030cc,0x11860d11860d11460d11450d12160d11b60d11a60d11a50d11760d11760d10360d10350d1175cd1175cd1035cd1030cd,0x11761511961510361510351511760e11960e1036051035051175ce1095ce1035c51030c51175ce1095ce1035c51030c5,0x11961510361510351510351311962510361010351010350f10960e10360510350510350a1095ce1035c51030c51030ca,0x11c61511961510361510351511762511961010361010351011760e10960e1036051035051175ce1095ce1035c51030c5,0x11e61511961510361510351511762511961110361010351011760e10960e1036051035051175ce1095ce1035c51030c5,0x1186181166181145181145181176181126181035181035181175d81095d81030d81030d81175d71095d71030d71030de,0x11661511461511451511451311961510361510351510351310960e10360510350510350a1095ce1035c51030c51030ca,0x1186181146181145181145141186181146181145181145141176181036181035181035141175d81035d81030d81030d4,0x11861511661511461511451511761511961510361510351511760e10960e1036051035051175ce1095ce1035c51030c5,0x1186181166181145181145181186181166181145181145181176181096181035181035181175d81095d81030d81030d8,0x1186181186181146181145181176181176181036181035181175d81175d81035d81030d81175d71175d71035d71030d7,0x1186181186181146181145181186181186181146181145181176181176181036181035181175d81175d81035d81030d8,0x1186181166181145181145181176181196181035181035181175d81095d81030d81030d81175d71095d71030d71030dc,0x11861811461811451811451412161811a61811a51811a5141175d81035d81030d81030d41175d81035d81030d81030d4,0x11861811861811461811451812161811b61811a61811a5181175d81175d81037181030d81175d81175d81035d81030d8,0x11861811861811461811451811761811c6181036181035181175d81175d81037181030d81175d71175d71035d71030dc,0x12361511961510361510351512060e1196261036051035051175ce1095ce1038c51030c51175ce1095dd1035c51030c5,0x11861811861811461811451811761811e6181036181035181175d81175d81037981030d81175d71175d71035d71030de,0x11e61511961510361510351511760e11961f1036051035051175ce1095ce1037851030c51175ce1095ce1035c51030c5,0x1186181186181146181145181176181206181036181035181175d81175d81035d81030d81175d71175d71035d71030e3,0x11861811861811461811451812161812161811a61811a5181175d81175d81035d81030d81175d81175d81035d81030d8,0x12361511961510361510351511760e1196221036051035051175ce1095ce1035c51030c51175ce1095ce1035c51030c5,0x1186181186181146181145181176181236181036181035181175d81175d81038d81030d81175d71175d71035d71030e3,0x11861811861811461811451812161812461811a61811a5181175d81175d81037981030d81175d81175d81035d81030d8,0x11761511961510361510351511762511962510361010351011760e10960e1036051035051175ce1095ce1035c51030c5,0x12361511961510361510351511760e1196261036051035051175ce1095ce1038c51030c51175ce1095ce1035c51030c5] : Array Nat).getD (q).val 0) 6 a.val)
  final q := (0 : Nat).testBit q.val

private def qc_inner (q : Fin 39) : Fin 9 := Fin.ofNat _ ((#[0,1,2,2,2,2,3,2,2,2,2,2,4,2,2,2,2,5,6,2,2,2,2,2,2,2,2,2,2,2,7,3,2,2,2,2,8,2,2] : Array Nat).getD (q).val 0)

private def qa_inner (q : Fin 39) : Fin 11 := Fin.ofNat _ ((#[0,1,2,2,2,2,3,2,4,2,2,2,5,2,2,2,2,6,7,2,2,2,2,2,2,2,2,2,2,3,8,9,7,2,6,8,10,2,9] : Array Nat).getD (q).val 0)

private def qb_inner (q : Fin 39) : Fin 25 := Fin.ofNat _ ((#[0,1,2,3,4,5,5,6,7,8,1,9,9,10,7,11,12,12,13,14,15,16,17,18,19,13,20,21,22,7,22,5,18,23,7,18,21,24,7] : Array Nat).getD (q).val 0)

private def ra_inner : Fin 64 → Fin 64 := fun x => Fin.ofNat _ (packed 0xffef7cefae78df6d74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040 6 x.val)

private def rb_inner : Fin 64 → Fin 64 := fun x => Fin.ofNat _ (packed 0xffef7cefae78df6d74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040 6 x.val)

def inner {l : ℕ} (k x y : Tape l) : Prop := orderInner k x y ∧ neginner k x y

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def step_inner (w : List (Fin 64)) : M_inner.final (run M_inner M_inner.start w) = (fun x y => x && y) (M_orderInner.final (run M_orderInner M_orderInner.start (w.map ra_inner))) (M_neginner.final (run M_neginner M_neginner.start (w.map rb_inner))) := combine M_orderInner M_neginner M_inner R_inner ra_inner rb_inner (fun x y => x && y) qa_inner qb_inner qc_inner (by decide +kernel) (by intro q; fin_cases q <;> decide +kernel) (by intro q; fin_cases q <;> decide +kernel) w

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def inner_spec {l : ℕ} (k x y : Tape l) : accepts M_inner (word (fun pos => (Fin.ofNat 64 (1 * (k pos).val + 4 * (x pos).val + 16 * (y pos).val)))) ↔ inner k x y := by
  have hr0 : ∀ (k : Digit) (x : Digit) (y : Digit), ra_inner ((Fin.ofNat 64 (1 * (k).val + 4 * (x).val + 16 * (y).val))) = (Fin.ofNat 64 (1 * (k).val + 4 * (x).val + 16 * (y).val)) := by decide +kernel
  have hr1 : ∀ (k : Digit) (x : Digit) (y : Digit), rb_inner ((Fin.ofNat 64 (1 * (k).val + 4 * (x).val + 16 * (y).val))) = (Fin.ofNat 64 (1 * (k).val + 4 * (x).val + 16 * (y).val)) := by decide +kernel
  unfold accepts
  rw [step_inner]
  simp only [map_word,hr0,hr1]
  change _ ↔ _
  simp only [inner, Bool.and_eq_true]
  exact and_congr (orderInner_spec k x y) (neginner_spec k x y)

def M_isRem : Machine (Fin 64) (Fin 2) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0xfff7ff7bf7fd7bde,0xffffffffffffffff] : Array Nat).getD (q).val 0) 1 a.val)
  final q := (1 : Nat).testBit q.val

private def R_isRem : Machine (Fin 64) (Fin 4) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x7f7f7f2a5f5f1b4e7727777215455154,0x7f7f7f7f5f5f5f5f7777777755555555,0xffffffaaffffbbeeffaffffabfeffbfe,0xffffffffffffffffffffffffffffffff] : Array Nat).getD (q).val 0) 2 a.val)
  final q := (0 : Nat).testBit q.val

private def qc_isRem (q : Fin 4) : Fin 2 := Fin.ofNat _ ((#[0,1,1,1] : Array Nat).getD (q).val 0)

private def qa_isRem (q : Fin 4) : Fin 2 := Fin.ofNat _ ((#[0,1,0,1] : Array Nat).getD (q).val 0)

private def qb_isRem (q : Fin 4) : Fin 2 := Fin.ofNat _ ((#[0,0,1,1] : Array Nat).getD (q).val 0)

private def ra_isRem : Fin 64 → Fin 16 := fun x => Fin.ofNat _ (packed 0x33332222111100007373626251514040bb33aa2299118800fb73ea62d951c840 4 x.val)

private def rb_isRem : Fin 64 → Fin 16 := fun x => Fin.ofNat _ (packed 0xfb73fb73fb73fb73ea62ea62ea62ea62d951d951d951d951c840c840c840c840 4 x.val)

def isRem {l : ℕ} (x y i : Tape l) : Prop := eq y (fun pos => Fin.ofNat 4 ((x pos).val &&& (3 - (i pos).val))) ∧ sub i x

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def step_isRem (w : List (Fin 64)) : M_isRem.final (run M_isRem M_isRem.start w) = (fun x y => x && y) (M_eq.final (run M_eq M_eq.start (w.map ra_isRem))) (M_sub.final (run M_sub M_sub.start (w.map rb_isRem))) := combine M_eq M_sub M_isRem R_isRem ra_isRem rb_isRem (fun x y => x && y) qa_isRem qb_isRem qc_isRem (by decide +kernel) (by intro q; fin_cases q <;> decide +kernel) (by intro q; fin_cases q <;> decide +kernel) w

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def isRem_spec {l : ℕ} (x y i : Tape l) : accepts M_isRem (word (fun pos => (Fin.ofNat 64 (1 * (x pos).val + 4 * (y pos).val + 16 * (i pos).val)))) ↔ isRem x y i := by
  have hr0 : ∀ (x : Digit) (y : Digit) (i : Digit), ra_isRem ((Fin.ofNat 64 (1 * (x).val + 4 * (y).val + 16 * (i).val))) = (Fin.ofNat 16 (1 * (y).val + 4 * ((Fin.ofNat 4 ((x).val &&& (3 - (i).val)))).val)) := by decide +kernel
  have hr1 : ∀ (x : Digit) (y : Digit) (i : Digit), rb_isRem ((Fin.ofNat 64 (1 * (x).val + 4 * (y).val + 16 * (i).val))) = (Fin.ofNat 16 (1 * (i).val + 4 * (x).val)) := by decide +kernel
  unfold accepts
  rw [step_isRem]
  simp only [map_word,hr0,hr1]
  change _ ↔ _
  simp only [isRem, Bool.and_eq_true]
  exact and_congr Iff.rfl Iff.rfl

def M_remRelation : Machine (Fin 256) (Fin 7) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x4924924924924924924924924924924924924924924924924924924924924924924924924a24924924924924a44924924924924924925544924924924924924924924924925544924d24924924924924524924924924924ca492492492492448,0x4924924924924924924924924924924924924924924924924924924924924924924924924a24924924924924a449249249249249249251449249249249249249249249249251449249249249249249245249249249249248a492492492492449,0x492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492,0x4924924924924924924924924924924924924924924924924924924924924924924924924a24924924924924a24924924924924924925924924924924924924924924924925924924924924924924924d249249249249248a4924924924924ca,0x492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492524492492492492524492492492492524492492492492524,0x492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492554492492492492554492492492492554492492492492554,0x4924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924925a24924924924925a24924924924925a24924924924925a2] : Array Nat).getD (q).val 0) 3 a.val)
  final q := (48 : Nat).testBit q.val

private def R_remRelation : Machine (Fin 256) (Fin 14) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x333333333333333333333333333333333333333333333333222233333333333333a333aa3333333333a333aa33333333228233aa3333333333a32288333333333b3a33333b3a3333292833333b3a33333b3a33333b3a33333b3a3333292833332722343335433446353321223543344635333433271234463533343335432110,0x333333333333333333333333333333333333333333333333222233333333333333a333aa3333333333a333aa33333333228233aa3333333333a32288333333333a3a33333a3a3333282833333a3a33333a3a33333a3a33333a3a3333282833332222343333433444333321223343344433333433221234443333343333432111,0x3333333333333333333333333333333333333333333333332222333333333333333333333333333333333333333333332222333333333333333322223333333333333333333333332222333333333333333333333333333333333333222233332222333333333333333322223333333333333333222233333333333333332222,0x3333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333,0x333333333333333333333333333333333333333333333333333333333333333333a333aa3333333333a333aa3333333333a333aa3333333333a333aa333333333a3a33333a3a33333a3a33333a3a33333a3a33333a3a33333a3a33333a3a33333333343333433444333334333343344433333433334334443333343333433444,0x333333333333333333333333333333333333333333333333333333333333333333a333a33333333333a333a33333333333a333a33333333333a333a3333333333c3333333c3333333c3333333c3333333c3333333c3333333c3333333c3333333333353333433543333335333343354333333533334335433333353333433543,0x333333333333333333333333333333333333333333333333333333333333333333a333aa3333333333a333aa3333333333a333aa3333333333a333aa333333333b3a33333b3a33333b3a33333b3a33333b3a33333b3a33333b3a33333b3a33333533343335433446353334333543344635333433354334463533343335433446,0x333333333333333333333333333333333333333333333333222233333333333333a333a33333333333a333a333333333228233a33333333333a32282333333333c3333333c3333332d2233333c3333333c3333333c3333333c3333332d2233332222353333433543333327223343354333333533221235433333353333432712,0x33333333333333333333333333333333333333333333333322223333333333333333333333333333333333333333333322223333333333333333222233333333333333333333333322223333333333333333333333333333333333332222333328883aaa3aaa3aaa3aaa28883aaa3aaa3aaa3aaa28883aaa3aaa3aaa3aaa2888,0x33333333333333333333333333333333333333333333333322223333333333333333333333333333333333333333333322223333333333333333222233333333333333333333333322223333333333333333333333333333333333332222333329283b3a3b3a3b3a3b3a29283b3a3b3a3b3a3b3a29283b3a3b3a3b3a3b3a2928,0x3333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333aaa3aaa3aaa3aaa3aaa3aaa3aaa3aaa3aaa3aaa3aaa3aaa3aaa3aaa3aaa3aaa,0x3333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333b3a3b3a3b3a3b3a3b3a3b3a3b3a3b3a3b3a3b3a3b3a3b3a3b3a3b3a3b3a3b3a,0x3333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333ca33ca33ca33ca33ca33ca33ca33ca33ca33ca33ca33ca33ca33ca33ca33ca3,0x3333333333333333333333333333333333333333333333332222333333333333333333333333333333333333333333332222333333333333333322223333333333333333333333332222333333333333333333333333333333333333222233332d823ca33ca33ca33ca32d823ca33ca33ca33ca32d823ca33ca33ca33ca32d82] : Array Nat).getD (q).val 0) 4 a.val)
  final q := (0 : Nat).testBit q.val

private def qc_remRelation (q : Fin 14) : Fin 7 := Fin.ofNat _ ((#[0,1,2,2,2,2,2,3,4,5,2,2,2,6] : Array Nat).getD (q).val 0)

private def qa_remRelation (q : Fin 14) : Fin 7 := Fin.ofNat _ ((#[0,1,2,2,1,3,0,3,4,5,4,5,6,6] : Array Nat).getD (q).val 0)

private def qb_remRelation (q : Fin 14) : Fin 2 := Fin.ofNat _ ((#[0,0,0,1,1,1,1,0,0,0,1,1,1,0] : Array Nat).getD (q).val 0)

private def ra_remRelation : Fin 256 → Fin 64 := fun x => Fin.ofNat _ (packed 0xffef7cefae78df6d74cf2c70ffef7cefae78df6d74cf2c70ffef7cefae78df6d74cf2c70ffef7cefae78df6d74cf2c70beeb6caeaa689e69648e2860beeb6caeaa689e69648e2860beeb6caeaa689e69648e2860beeb6caeaa689e69648e28607de75c6da6585d65544d24507de75c6da6585d65544d24507de75c6da6585d65544d24507de75c6da6585d65544d24503ce34c2ca2481c61440c20403ce34c2ca2481c61440c20403ce34c2ca2481c61440c20403ce34c2ca2481c61440c2040 6 x.val)

private def rb_remRelation : Fin 256 → Fin 64 := fun x => Fin.ofNat _ (packed 0xfffffffbefbef7df7df3cf3cefbefbebaebae79e79e38e38df7df7db6db6d75d75d34d34cf3cf3cb2cb2c71c71c30c30befbefbaebaeb6db6db2cb2caebaebaaaaaaa69a69a28a289e79e79a69a69659659249248e38e38a28a28618618208207df7df79e79e75d75d71c71c6db6db69a69a6596596186185d75d75965965555555145144d34d34924924514514104103cf3cf38e38e34d34d30c30c2cb2cb28a28a2492492082081c71c71861861451451041040c30c3082082041041000000 6 x.val)

def remRelation {l : ℕ} (k x y i : Tape l) : Prop := rembit k x i ∧ isRem x y i

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def step_remRelation (w : List (Fin 256)) : M_remRelation.final (run M_remRelation M_remRelation.start w) = (fun x y => x && y) (M_rembit.final (run M_rembit M_rembit.start (w.map ra_remRelation))) (M_isRem.final (run M_isRem M_isRem.start (w.map rb_remRelation))) := combine M_rembit M_isRem M_remRelation R_remRelation ra_remRelation rb_remRelation (fun x y => x && y) qa_remRelation qb_remRelation qc_remRelation (by decide +kernel) (by intro q; fin_cases q <;> decide +kernel) (by intro q; fin_cases q <;> decide +kernel) w

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def remRelation_spec {l : ℕ} (k x y i : Tape l) : accepts M_remRelation (word (fun pos => (Fin.ofNat 256 (1 * (k pos).val + 4 * (x pos).val + 16 * (y pos).val + 64 * (i pos).val)))) ↔ remRelation k x y i := by
  have hr0 : ∀ (k : Digit) (x : Digit) (y : Digit) (i : Digit), ra_remRelation ((Fin.ofNat 256 (1 * (k).val + 4 * (x).val + 16 * (y).val + 64 * (i).val))) = (Fin.ofNat 64 (1 * (k).val + 4 * (x).val + 16 * (i).val)) := by decide +kernel
  have hr1 : ∀ (k : Digit) (x : Digit) (y : Digit) (i : Digit), rb_remRelation ((Fin.ofNat 256 (1 * (k).val + 4 * (x).val + 16 * (y).val + 64 * (i).val))) = (Fin.ofNat 64 (1 * (x).val + 4 * (y).val + 16 * (i).val)) := by decide +kernel
  unfold accepts
  rw [step_remRelation]
  simp only [map_word,hr0,hr1]
  change _ ↔ _
  simp only [remRelation, Bool.and_eq_true]
  exact and_congr (rembit_spec k x i) (isRem_spec x y i)

def M_correctRem : Machine (Fin 64) (Fin 7) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x55249249249251345249249249a49254a49249249b513448,0x4924924924924d345249249249a49248a49249249b4d3449,0x492492492492492492492492492492492492492492492492,0x4db4924924924924db4924924924924db4924924924924db,0x513492492492492513492492492492513492492492492513,0x49249249249259255249249249a49248a49249249a59254a,0x59a49249249249259a49249249249259a49249249249259a] : Array Nat).getD (q).val 0) 3 a.val)
  final q := (24 : Nat).testBit q.val

private def R_correctRem : Machine (Fin 64) (Fin 8) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x79b6db6db6db75c69b6db6db6e36db7936db6db6e475c691,0x79b6db6db6db75c69b6db6db6e36db7936db6db6e475c691,0x6db6db6db6db71c69b6db6db6e36db6d36db6db6e471c692,0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db,0x7246db6db6db6db7246db6db6db6db7246db6db6db6db724,0x75c6db6db6db6db75c6db6db6db6db75c6db6db6db6db75c,0x6db6db6db6db7db79b6db6db6e36db6d36db6db6e37db793,0x7e36db6db6db6db7e36db6db6db6db7e36db6db6db6db7e3] : Array Nat).getD (q).val 0) 3 a.val)
  final q := (0 : Nat).testBit q.val

private def qc_correctRem (q : Fin 8) : Fin 7 := Fin.ofNat _ ((#[0,0,1,2,3,4,5,6] : Array Nat).getD (q).val 0)

private def dr_correctRem : Fin 256 → Fin 64 := fun x => Fin.ofNat _ (packed 0xffef7cefae78df6d74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040ffef7cefae78df6d74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040ffef7cefae78df6d74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040ffef7cefae78df6d74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040 6 x.val)
private def pu_correctRem (x : Fin 64) (d : Digit) : Fin 256 := Fin.ofNat _ (packed 0xfffefdfcfbfaf9f8f7f6f5f4f3f2f1f0efeeedecebeae9e8e7e6e5e4e3e2e1e0dfdedddcdbdad9d8d7d6d5d4d3d2d1d0cfcecdcccbcac9c8c7c6c5c4c3c2c1c0bfbebdbcbbbab9b8b7b6b5b4b3b2b1b0afaeadacabaaa9a8a7a6a5a4a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a898887868584838281807f7e7d7c7b7a797877767574737271706f6e6d6c6b6a696867666564636261605f5e5d5c5b5a595857565554535251504f4e4d4c4b4a494847464544434241403f3e3d3c3b3a393837363534333231302f2e2d2c2b2a292827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100 8 (x.val+64*d.val))
private def members_correctRem (q : Fin 8) : Nat := (#[1,5,6,4,20,36,12,68] : Array Nat).getD (q).val 0
private def tg_correctRem (s : Fin 7) (i : Fin 64) : Nat := packed ((#[0x83020408102040810204081020408902140818204081020408102040810a0408102040830304081020408102040810a1408902140818305,0x81020408102040810204081020408502140818204081020408102040810a0408102040810304081020408102040810a1408502140818306,0x810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204,0x81020408102040810204081020409102040830204081020408102040810a0408102040810304081020408102040810a0409102040830304,0x850a1408102040810204081020408102040850a1408102040810204081020408102040850a1408102040810204081020408102040850a14,0x890214081020408102040810204081020408902140810204081020408102040810204089021408102040810204081020408102040890214,0x910a0408102040810204081020408102040910a0408102040810204081020408102040910a0408102040810204081020408102040910a04] : Array Nat).getD (s).val 0) 7 i.val
def correctRem {l : ℕ} (k x y : Tape l) : Prop := ∃ i : Tape l, remRelation k x y i

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def step_correctRem {l : ℕ} (f : Fin l → Fin 64) : accepts M_correctRem (word f) ↔ ∃ d : Tape l, accepts M_remRelation (word (fun i => pu_correctRem (f i) (d i))) := projected_mask M_remRelation M_correctRem R_correctRem dr_correctRem pu_correctRem (by decide +kernel) (by decide +kernel) qc_correctRem members_correctRem tg_correctRem (by intro q; fin_cases q <;> decide +kernel) (by decide +kernel) (by intro q; fin_cases q <;> decide +kernel) (by intro q; fin_cases q <;> decide +kernel) (by intro q; fin_cases q <;> decide +kernel) f

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def correctRem_spec {l : ℕ} (k x y : Tape l) : accepts M_correctRem (word (fun pos => (Fin.ofNat 64 (1 * (k pos).val + 4 * (x pos).val + 16 * (y pos).val)))) ↔ correctRem k x y := by
  have hr : ∀ (k : Digit) (x : Digit) (y : Digit) (i : Digit), pu_correctRem (Fin.ofNat 64 (1 * (k).val + 4 * (x).val + 16 * (y).val)) i = (Fin.ofNat 256 (1 * (k).val + 4 * (x).val + 16 * (y).val + 64 * (i).val)) := by decide +kernel
  rw [step_correctRem]
  unfold correctRem
  apply exists_congr
  intro i
  simp only [hr]
  exact remRelation_spec k x y i

def M_checkInner : Machine (Fin 64) (Fin 1) where
  start := 0
  next _q a := Fin.ofNat _ (packed (0) 1 a.val)
  final q := (1 : Nat).testBit q.val

private def R_checkInner : Machine (Fin 64) (Fin 14) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x38333333333333333a3932333333333333433333387333333333334635343221,0x38333333333333333a3432333333333333433333382333333333334635343221,0x3333333333333333343432333333333333433333332333333333334434343222,0x3333333333333333333333333333333333333333333333333333333333333333,0x3444333333333333333334443333333333333333344433333333333333333444,0x3534333333333333333335343333333333333333353433333333333333333534,0x3b4433333333333333333446333333333333333334b433333333333333333444,0x33333333333333333c3432333333333333433333332333333333334434343227,0x33333333333333333d333833333333333343333333233333333333433d333823,0x3b44333333333333333334493333333333333333344433333333333333333444,0x353433333333333333333a34333333333333333335343333333333333333353b,0x344433333333333333333b44333333333333333334b43333333333333333344b,0x344433333333333333333c44333333333333333334b433333333333333333444,0x3d4333333333333333333d4333333333333333333d4333333333333333333d43] : Array Nat).getD (q).val 0) 4 a.val)
  final q := (0 : Nat).testBit q.val

private def qc_checkInner (_q : Fin 14) : Fin 1 := Fin.ofNat _ (0)

private def qa_checkInner (q : Fin 14) : Fin 9 := Fin.ofNat _ ((#[0,1,2,2,2,2,3,4,2,5,6,7,8,2] : Array Nat).getD (q).val 0)

private def qb_checkInner (q : Fin 14) : Fin 7 := Fin.ofNat _ ((#[0,0,1,2,3,4,3,1,5,3,4,3,3,6] : Array Nat).getD (q).val 0)

private def ra_checkInner : Fin 64 → Fin 64 := fun x => Fin.ofNat _ (packed 0xffef7cefae78df6d74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040 6 x.val)

private def rb_checkInner : Fin 64 → Fin 64 := fun x => Fin.ofNat _ (packed 0xffef7cefae78df6d74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040 6 x.val)

def checkInner {l : ℕ} (k x y : Tape l) : Prop := inner k x y → correctRem k x y

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def step_checkInner (w : List (Fin 64)) : M_checkInner.final (run M_checkInner M_checkInner.start w) = (fun x y => !x || y) (M_inner.final (run M_inner M_inner.start (w.map ra_checkInner))) (M_correctRem.final (run M_correctRem M_correctRem.start (w.map rb_checkInner))) := combine M_inner M_correctRem M_checkInner R_checkInner ra_checkInner rb_checkInner (fun x y => !x || y) qa_checkInner qb_checkInner qc_checkInner (by decide +kernel) (by intro q; fin_cases q <;> decide +kernel) (by intro q; fin_cases q <;> decide +kernel) w

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkInner_spec {l : ℕ} (k x y : Tape l) : accepts M_checkInner (word (fun pos => (Fin.ofNat 64 (1 * (k pos).val + 4 * (x pos).val + 16 * (y pos).val)))) ↔ checkInner k x y := by
  have hr0 : ∀ (k : Digit) (x : Digit) (y : Digit), ra_checkInner ((Fin.ofNat 64 (1 * (k).val + 4 * (x).val + 16 * (y).val))) = (Fin.ofNat 64 (1 * (k).val + 4 * (x).val + 16 * (y).val)) := by decide +kernel
  have hr1 : ∀ (k : Digit) (x : Digit) (y : Digit), rb_checkInner ((Fin.ofNat 64 (1 * (k).val + 4 * (x).val + 16 * (y).val))) = (Fin.ofNat 64 (1 * (k).val + 4 * (x).val + 16 * (y).val)) := by decide +kernel
  unfold accepts
  rw [step_checkInner]
  simp only [map_word,hr0,hr1]
  change _ ↔ _
  simp only [checkInner, boolImp]
  exact imp_congr (inner_spec k x y) (correctRem_spec k x y)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkInner_all {l : ℕ} (k x y : Tape l) : checkInner k x y := (checkInner_spec k x y).1 (by unfold accepts; exact (by decide +kernel : ∀ q, M_checkInner.final q = true) _)
end Karttunen.Cert

-- Bits4
namespace Karttunen.Cert
open Karttunen.Automata
def M_domBefore : Machine (Fin 16) (Fin 3) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0xaa050100,0xaa150501,0xaaaaaaaa] : Array Nat).getD (q).val 0) 2 a.val)
  final q := (2 : Nat).testBit q.val

private def R_domBefore : Machine (Fin 16) (Fin 4) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0xea050100,0xaa150501,0xaaeafafe,0xeafafeff] : Array Nat).getD (q).val 0) 2 a.val)
  final q := (0 : Nat).testBit q.val

private def qc_domBefore (q : Fin 4) : Fin 3 := Fin.ofNat _ ((#[0,1,2,2] : Array Nat).getD (q).val 0)

private def qa_domBefore (q : Fin 4) : Fin 2 := Fin.ofNat _ ((#[0,0,1,1] : Array Nat).getD (q).val 0)

private def qb_domBefore (q : Fin 4) : Fin 2 := Fin.ofNat _ ((#[0,1,1,0] : Array Nat).getD (q).val 0)

private def ra_domBefore : Fin 16 → Fin 4 := fun x => Fin.ofNat _ (packed 0xffaa5500 2 x.val)

private def rb_domBefore : Fin 16 → Fin 16 := fun x => Fin.ofNat _ (packed 0xfedcba9876543210 4 x.val)

def domBefore {l : ℕ} (k j : Tape l) : Prop := domain j ∧ lt k j

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def step_domBefore (w : List (Fin 16)) : M_domBefore.final (run M_domBefore M_domBefore.start w) = (fun x y => x && y) (M_domain.final (run M_domain M_domain.start (w.map ra_domBefore))) (M_lt.final (run M_lt M_lt.start (w.map rb_domBefore))) := combine M_domain M_lt M_domBefore R_domBefore ra_domBefore rb_domBefore (fun x y => x && y) qa_domBefore qb_domBefore qc_domBefore (by decide +kernel) (by intro q; fin_cases q <;> decide +kernel) (by intro q; fin_cases q <;> decide +kernel) w

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def domBefore_spec {l : ℕ} (k j : Tape l) : accepts M_domBefore (word (fun pos => (Fin.ofNat 16 (1 * (k pos).val + 4 * (j pos).val)))) ↔ domBefore k j := by
  have hr0 : ∀ (k : Digit) (j : Digit), ra_domBefore ((Fin.ofNat 16 (1 * (k).val + 4 * (j).val))) = (Fin.ofNat 4 (1 * (j).val)) := by decide +kernel
  have hr1 : ∀ (k : Digit) (j : Digit), rb_domBefore ((Fin.ofNat 16 (1 * (k).val + 4 * (j).val))) = (Fin.ofNat 16 (1 * (k).val + 4 * (j).val)) := by decide +kernel
  unfold accepts
  rw [step_domBefore]
  simp only [map_word,hr0,hr1]
  change _ ↔ _
  simp only [domBefore, Bool.and_eq_true]
  exact and_congr (domain_spec j) Iff.rfl

def M_betweenKey : Machine (Fin 64) (Fin 5) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x92492492492425b01201201224b24b002002249249249000,0x92492492492425b25b01201224b24b24b002249249249249,0x9249249249242db09209209225b25b01201224b24b24b002,0x9249249249242db2db09209225b25b25b01224b24b24b24b,0x924924924924924924924924924924924924924924924924] : Array Nat).getD (q).val 0) 3 a.val)
  final q := (8 : Nat).testBit q.val

private def R_betweenKey : Machine (Fin 64) (Fin 6) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x92492492492425b01201201224b24b002002249249249000,0xb6d92492492425b25b01201224b24b24b002249249249249,0x9249249249242db09209209225b25b01201224b24b24b002,0xb6d9249249242db2db09209225b25b25b01224b24b24b24b,0x924924924924b6d924924924b6db6d924924b6db6db6d924,0xb6d924924924b6db6d924924b6db6db6d924b6db6db6db6d] : Array Nat).getD (q).val 0) 3 a.val)
  final q := (0 : Nat).testBit q.val

private def qc_betweenKey (q : Fin 6) : Fin 5 := Fin.ofNat _ ((#[0,1,2,3,4,4] : Array Nat).getD (q).val 0)

private def qa_betweenKey (q : Fin 6) : Fin 3 := Fin.ofNat _ ((#[0,0,1,1,2,2] : Array Nat).getD (q).val 0)

private def qb_betweenKey (q : Fin 6) : Fin 2 := Fin.ofNat _ ((#[0,1,0,1,0,1] : Array Nat).getD (q).val 0)

private def ra_betweenKey : Fin 64 → Fin 16 := fun x => Fin.ofNat _ (packed 0xfedcfedcfedcfedcba98ba98ba98ba9876547654765476543210321032103210 4 x.val)

private def rb_betweenKey : Fin 64 → Fin 16 := fun x => Fin.ofNat _ (packed 0xffffbbbb77773333eeeeaaaa66662222dddd999955551111cccc888844440000 4 x.val)

def betweenKey {l : ℕ} (k j m : Tape l) : Prop := domBefore k m ∧ lt m j

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def step_betweenKey (w : List (Fin 64)) : M_betweenKey.final (run M_betweenKey M_betweenKey.start w) = (fun x y => x && y) (M_domBefore.final (run M_domBefore M_domBefore.start (w.map ra_betweenKey))) (M_lt.final (run M_lt M_lt.start (w.map rb_betweenKey))) := combine M_domBefore M_lt M_betweenKey R_betweenKey ra_betweenKey rb_betweenKey (fun x y => x && y) qa_betweenKey qb_betweenKey qc_betweenKey (by decide +kernel) (by intro q; fin_cases q <;> decide +kernel) (by intro q; fin_cases q <;> decide +kernel) w

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def betweenKey_spec {l : ℕ} (k j m : Tape l) : accepts M_betweenKey (word (fun pos => (Fin.ofNat 64 (1 * (k pos).val + 4 * (j pos).val + 16 * (m pos).val)))) ↔ betweenKey k j m := by
  have hr0 : ∀ (k : Digit) (j : Digit) (m : Digit), ra_betweenKey ((Fin.ofNat 64 (1 * (k).val + 4 * (j).val + 16 * (m).val))) = (Fin.ofNat 16 (1 * (k).val + 4 * (m).val)) := by decide +kernel
  have hr1 : ∀ (k : Digit) (j : Digit) (m : Digit), rb_betweenKey ((Fin.ofNat 64 (1 * (k).val + 4 * (j).val + 16 * (m).val))) = (Fin.ofNat 16 (1 * (m).val + 4 * (j).val)) := by decide +kernel
  unfold accepts
  rw [step_betweenKey]
  simp only [map_word,hr0,hr1]
  change _ ↔ _
  simp only [betweenKey, Bool.and_eq_true]
  exact and_congr (domBefore_spec k m) Iff.rfl

def M_keyMid : Machine (Fin 16) (Fin 5) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x6e46d46d2009,0x7246a4694049,0x7246a4694692,0x6e46e46d46d2,0x7247246a4694] : Array Nat).getD (q).val 0) 3 a.val)
  final q := (16 : Nat).testBit q.val

private def R_keyMid : Machine (Fin 16) (Fin 9) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x8877553655432211,0x8777546654462111,0x8877553655432211,0x8777536654365443,0x8777546654465444,0x8877556655465544,0x8777566654665446,0x8777877754665446,0x8877887755365543] : Array Nat).getD (q).val 0) 4 a.val)
  final q := (0 : Nat).testBit q.val

private def qc_keyMid (q : Fin 9) : Fin 5 := Fin.ofNat _ ((#[0,1,0,2,2,3,4,4,3] : Array Nat).getD (q).val 0)

private def dr_keyMid : Fin 64 → Fin 16 := fun x => Fin.ofNat _ (packed 0xfedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210 4 x.val)
private def pu_keyMid (x : Fin 16) (d : Digit) : Fin 64 := Fin.ofNat _ (packed 0xffef7cefae78df6d74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040 6 (x.val+16*d.val))
private def members_keyMid (q : Fin 9) : Nat := (#[1,21,17,22,23,19,30,26,18] : Array Nat).getD (q).val 0
private def tg_keyMid (s : Fin 5) (i : Fin 16) : Nat := packed ((#[0x94b5a9cede9cef68c6b5,0x94b5a94b5a9cede9cef6,0x96b589dbdc9dedc8d6b4,0x96b5896b589dbdc9dedc,0x84210842108421084210] : Array Nat).getD (s).val 0) 5 i.val
def keyMid {l : ℕ} (k j : Tape l) : Prop := ∃ m : Tape l, betweenKey k j m

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def step_keyMid {l : ℕ} (f : Fin l → Fin 16) : accepts M_keyMid (word f) ↔ ∃ d : Tape l, accepts M_betweenKey (word (fun i => pu_keyMid (f i) (d i))) := projected_mask M_betweenKey M_keyMid R_keyMid dr_keyMid pu_keyMid (by decide +kernel) (by decide +kernel) qc_keyMid members_keyMid tg_keyMid (by intro q; fin_cases q <;> decide +kernel) (by decide +kernel) (by intro q; fin_cases q <;> decide +kernel) (by intro q; fin_cases q <;> decide +kernel) (by intro q; fin_cases q <;> decide +kernel) f

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def keyMid_spec {l : ℕ} (k j : Tape l) : accepts M_keyMid (word (fun pos => (Fin.ofNat 16 (1 * (k pos).val + 4 * (j pos).val)))) ↔ keyMid k j := by
  have hr : ∀ (k : Digit) (j : Digit) (m : Digit), pu_keyMid (Fin.ofNat 16 (1 * (k).val + 4 * (j).val)) m = (Fin.ofNat 64 (1 * (k).val + 4 * (j).val + 16 * (m).val)) := by decide +kernel
  rw [step_keyMid]
  unfold keyMid
  apply exists_congr
  intro m
  simp only [hr]
  exact betweenKey_spec k j m

def M_bothDom : Machine (Fin 16) (Fin 2) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[63624,65535] : Array Nat).getD (q).val 0) 1 a.val)
  final q := (1 : Nat).testBit q.val

private def R_bothDom : Machine (Fin 16) (Fin 4) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0xea404040,0xff555555,0xeaeaeaea,0xffffffff] : Array Nat).getD (q).val 0) 2 a.val)
  final q := (0 : Nat).testBit q.val

private def qc_bothDom (q : Fin 4) : Fin 2 := Fin.ofNat _ ((#[0,1,1,1] : Array Nat).getD (q).val 0)

private def qa_bothDom (q : Fin 4) : Fin 2 := Fin.ofNat _ ((#[0,1,0,1] : Array Nat).getD (q).val 0)

private def qb_bothDom (q : Fin 4) : Fin 2 := Fin.ofNat _ ((#[0,0,1,1] : Array Nat).getD (q).val 0)

private def ra_bothDom : Fin 16 → Fin 4 := fun x => Fin.ofNat _ (packed 0xe4e4e4e4 2 x.val)

private def rb_bothDom : Fin 16 → Fin 4 := fun x => Fin.ofNat _ (packed 0xffaa5500 2 x.val)

def bothDom {l : ℕ} (k j : Tape l) : Prop := domain k ∧ domain j

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def step_bothDom (w : List (Fin 16)) : M_bothDom.final (run M_bothDom M_bothDom.start w) = (fun x y => x && y) (M_domain.final (run M_domain M_domain.start (w.map ra_bothDom))) (M_domain.final (run M_domain M_domain.start (w.map rb_bothDom))) := combine M_domain M_domain M_bothDom R_bothDom ra_bothDom rb_bothDom (fun x y => x && y) qa_bothDom qb_bothDom qc_bothDom (by decide +kernel) (by intro q; fin_cases q <;> decide +kernel) (by intro q; fin_cases q <;> decide +kernel) w

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def bothDom_spec {l : ℕ} (k j : Tape l) : accepts M_bothDom (word (fun pos => (Fin.ofNat 16 (1 * (k pos).val + 4 * (j pos).val)))) ↔ bothDom k j := by
  have hr0 : ∀ (k : Digit) (j : Digit), ra_bothDom ((Fin.ofNat 16 (1 * (k).val + 4 * (j).val))) = (Fin.ofNat 4 (1 * (k).val)) := by decide +kernel
  have hr1 : ∀ (k : Digit) (j : Digit), rb_bothDom ((Fin.ofNat 16 (1 * (k).val + 4 * (j).val))) = (Fin.ofNat 4 (1 * (j).val)) := by decide +kernel
  unfold accepts
  rw [step_bothDom]
  simp only [map_word,hr0,hr1]
  change _ ↔ _
  simp only [bothDom, Bool.and_eq_true]
  exact and_congr (domain_spec k) (domain_spec j)

def M_orderDom : Machine (Fin 16) (Fin 3) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x554a4240,0x55555555,0x556a4a42] : Array Nat).getD (q).val 0) 2 a.val)
  final q := (4 : Nat).testBit q.val

private def R_orderDom : Machine (Fin 16) (Fin 4) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x7f4a4240,0x7f5f5755,0xff6a4a42,0xff7f5f57] : Array Nat).getD (q).val 0) 2 a.val)
  final q := (0 : Nat).testBit q.val

private def qc_orderDom (q : Fin 4) : Fin 3 := Fin.ofNat _ ((#[0,1,2,1] : Array Nat).getD (q).val 0)

private def qa_orderDom (q : Fin 4) : Fin 2 := Fin.ofNat _ ((#[0,1,0,1] : Array Nat).getD (q).val 0)

private def qb_orderDom (q : Fin 4) : Fin 2 := Fin.ofNat _ ((#[0,0,1,1] : Array Nat).getD (q).val 0)

private def ra_orderDom : Fin 16 → Fin 16 := fun x => Fin.ofNat _ (packed 0xfedcba9876543210 4 x.val)

private def rb_orderDom : Fin 16 → Fin 16 := fun x => Fin.ofNat _ (packed 0xfedcba9876543210 4 x.val)

def orderDom {l : ℕ} (k j : Tape l) : Prop := bothDom k j ∧ lt k j

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def step_orderDom (w : List (Fin 16)) : M_orderDom.final (run M_orderDom M_orderDom.start w) = (fun x y => x && y) (M_bothDom.final (run M_bothDom M_bothDom.start (w.map ra_orderDom))) (M_lt.final (run M_lt M_lt.start (w.map rb_orderDom))) := combine M_bothDom M_lt M_orderDom R_orderDom ra_orderDom rb_orderDom (fun x y => x && y) qa_orderDom qb_orderDom qc_orderDom (by decide +kernel) (by intro q; fin_cases q <;> decide +kernel) (by intro q; fin_cases q <;> decide +kernel) w

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def orderDom_spec {l : ℕ} (k j : Tape l) : accepts M_orderDom (word (fun pos => (Fin.ofNat 16 (1 * (k pos).val + 4 * (j pos).val)))) ↔ orderDom k j := by
  have hr0 : ∀ (k : Digit) (j : Digit), ra_orderDom ((Fin.ofNat 16 (1 * (k).val + 4 * (j).val))) = (Fin.ofNat 16 (1 * (k).val + 4 * (j).val)) := by decide +kernel
  have hr1 : ∀ (k : Digit) (j : Digit), rb_orderDom ((Fin.ofNat 16 (1 * (k).val + 4 * (j).val))) = (Fin.ofNat 16 (1 * (k).val + 4 * (j).val)) := by decide +kernel
  unfold accepts
  rw [step_orderDom]
  simp only [map_word,hr0,hr1]
  change _ ↔ _
  simp only [orderDom, Bool.and_eq_true]
  exact and_congr (bothDom_spec k j) Iff.rfl

def M_negadjacentKey : Machine (Fin 16) (Fin 5) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x6e46d46d2009,0x7246a4694049,0x7246a4694692,0x6e46e46d46d2,0x7247246a4694] : Array Nat).getD (q).val 0) 3 a.val)
  final q := (15 : Nat).testBit q.val

private def R_negadjacentKey : Machine (Fin 16) (Fin 5) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x6e46d46d2009,0x7246a4694049,0x7246a4694692,0x6e46e46d46d2,0x7247246a4694] : Array Nat).getD (q).val 0) 3 a.val)
  final q := (0 : Nat).testBit q.val

private def qc_negadjacentKey (q : Fin 5) : Fin 5 := Fin.ofNat _ ((#[0,1,2,3,4] : Array Nat).getD (q).val 0)

private def qa_negadjacentKey (q : Fin 5) : Fin 5 := Fin.ofNat _ ((#[0,1,2,3,4] : Array Nat).getD (q).val 0)

private def qb_negadjacentKey (_q : Fin 5) : Fin 1 := Fin.ofNat _ (0)

private def ra_negadjacentKey : Fin 16 → Fin 16 := fun x => Fin.ofNat _ (packed 0xfedcba9876543210 4 x.val)

private def rb_negadjacentKey : Fin 16 → Fin 4 := fun x => Fin.ofNat _ (packed 0xe4e4e4e4 2 x.val)

def negadjacentKey {l : ℕ} (k j : Tape l) : Prop := keyMid k j → reject k

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def step_negadjacentKey (w : List (Fin 16)) : M_negadjacentKey.final (run M_negadjacentKey M_negadjacentKey.start w) = (fun x y => !x || y) (M_keyMid.final (run M_keyMid M_keyMid.start (w.map ra_negadjacentKey))) (M_reject.final (run M_reject M_reject.start (w.map rb_negadjacentKey))) := combine M_keyMid M_reject M_negadjacentKey R_negadjacentKey ra_negadjacentKey rb_negadjacentKey (fun x y => !x || y) qa_negadjacentKey qb_negadjacentKey qc_negadjacentKey (by decide +kernel) (by intro q; fin_cases q <;> decide +kernel) (by intro q; fin_cases q <;> decide +kernel) w

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def negadjacentKey_spec {l : ℕ} (k j : Tape l) : accepts M_negadjacentKey (word (fun pos => (Fin.ofNat 16 (1 * (k pos).val + 4 * (j pos).val)))) ↔ negadjacentKey k j := by
  have hr0 : ∀ (k : Digit) (j : Digit), ra_negadjacentKey ((Fin.ofNat 16 (1 * (k).val + 4 * (j).val))) = (Fin.ofNat 16 (1 * (k).val + 4 * (j).val)) := by decide +kernel
  have hr1 : ∀ (k : Digit) (j : Digit), rb_negadjacentKey ((Fin.ofNat 16 (1 * (k).val + 4 * (j).val))) = (Fin.ofNat 4 (1 * (k).val)) := by decide +kernel
  unfold accepts
  rw [step_negadjacentKey]
  simp only [map_word,hr0,hr1]
  change _ ↔ _
  simp only [negadjacentKey, boolImp]
  exact imp_congr (keyMid_spec k j) Iff.rfl

def M_adjacentKey : Machine (Fin 16) (Fin 3) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x55595645,0x55555555,0x55655956] : Array Nat).getD (q).val 0) 2 a.val)
  final q := (4 : Nat).testBit q.val

private def R_adjacentKey : Machine (Fin 16) (Fin 11) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x6688653765432011,0x6888647764472111,0x668866a866aa2299,0x6888637764376443,0x6888647764476444,0x6688657765476544,0x6688668866a866aa,0x6888677764776447,0x688868886a886aa8,0x68886a886aa82999,0x68886a886aa86aaa] : Array Nat).getD (q).val 0) 4 a.val)
  final q := (0 : Nat).testBit q.val

private def qc_adjacentKey (q : Fin 11) : Fin 3 := Fin.ofNat _ ((#[0,1,1,2,1,1,1,1,1,1,1] : Array Nat).getD (q).val 0)

private def qa_adjacentKey (q : Fin 11) : Fin 3 := Fin.ofNat _ ((#[0,0,1,2,0,0,1,2,1,1,1] : Array Nat).getD (q).val 0)

private def qb_adjacentKey (q : Fin 11) : Fin 5 := Fin.ofNat _ ((#[0,1,0,2,2,3,3,4,4,1,2] : Array Nat).getD (q).val 0)

private def ra_adjacentKey : Fin 16 → Fin 16 := fun x => Fin.ofNat _ (packed 0xfedcba9876543210 4 x.val)

private def rb_adjacentKey : Fin 16 → Fin 16 := fun x => Fin.ofNat _ (packed 0xfedcba9876543210 4 x.val)

def adjacentKey {l : ℕ} (k j : Tape l) : Prop := orderDom k j ∧ negadjacentKey k j

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def step_adjacentKey (w : List (Fin 16)) : M_adjacentKey.final (run M_adjacentKey M_adjacentKey.start w) = (fun x y => x && y) (M_orderDom.final (run M_orderDom M_orderDom.start (w.map ra_adjacentKey))) (M_negadjacentKey.final (run M_negadjacentKey M_negadjacentKey.start (w.map rb_adjacentKey))) := combine M_orderDom M_negadjacentKey M_adjacentKey R_adjacentKey ra_adjacentKey rb_adjacentKey (fun x y => x && y) qa_adjacentKey qb_adjacentKey qc_adjacentKey (by decide +kernel) (by intro q; fin_cases q <;> decide +kernel) (by intro q; fin_cases q <;> decide +kernel) w

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def adjacentKey_spec {l : ℕ} (k j : Tape l) : accepts M_adjacentKey (word (fun pos => (Fin.ofNat 16 (1 * (k pos).val + 4 * (j pos).val)))) ↔ adjacentKey k j := by
  have hr0 : ∀ (k : Digit) (j : Digit), ra_adjacentKey ((Fin.ofNat 16 (1 * (k).val + 4 * (j).val))) = (Fin.ofNat 16 (1 * (k).val + 4 * (j).val)) := by decide +kernel
  have hr1 : ∀ (k : Digit) (j : Digit), rb_adjacentKey ((Fin.ofNat 16 (1 * (k).val + 4 * (j).val))) = (Fin.ofNat 16 (1 * (k).val + 4 * (j).val)) := by decide +kernel
  unfold accepts
  rw [step_adjacentKey]
  simp only [map_word,hr0,hr1]
  change _ ↔ _
  simp only [adjacentKey, Bool.and_eq_true]
  exact and_congr (orderDom_spec k j) (negadjacentKey_spec k j)

def M_lastAndKey : Machine (Fin 64) (Fin 8) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x24924924934924924924930924925924924924924924a249,0x249249249249249249249249249249249249249249249249,0x2493c924924924938924924924924925924924924924924a,0x2492492492492492c924924924924925924924924924924b,0x24924924924924924924930924924924924924924924b249,0x249249249249249249249349249259249249249249249249,0x24924924924924938924924924924924924924924924924b,0x2492492492492493c9249249249249259249249249249249] : Array Nat).getD (q).val 0) 3 a.val)
  final q := (76 : Nat).testBit q.val

private def R_lastAndKey : Machine (Fin 64) (Fin 14) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x2b222b522b252a22292229522925282222622272226523622221225122242321,0x2b222b222b222b22292229222922292222622262226222622221222122212221,0x2222222222222222222222222222222222222222222222222222222222222222,0x2222225222252322222222522225232222222252222523222222225222252322,0x2b222d222b522b2529222c222952292522622562227222652221252122512224,0x2222252222522225222225222252222522222522225222252222252222522225,0x2222222222222222262226222622262222622262226222622226222622262226,0x2222252222522225262227222652262522622562227222652226252622562227,0x2222225222252322292229522925282222222252222523222226225622272326,0x2222222222222222292229222922292222222222222222222226222622262226,0x22222252222523222b222b522b252a2222622272226523622222225222252322,0x22222222222222222b222b222b222b2222622262226222622222222222222222,0x222225222252222529222c222952292522222522225222252226252622562227,0x22222522225222252b222d222b522b2522622562227222652222252222522225] : Array Nat).getD (q).val 0) 4 a.val)
  final q := (0 : Nat).testBit q.val

private def qc_lastAndKey (q : Fin 14) : Fin 8 := Fin.ofNat _ ((#[0,1,1,1,2,1,1,3,4,1,5,1,6,7] : Array Nat).getD (q).val 0)

private def qa_lastAndKey (q : Fin 14) : Fin 3 := Fin.ofNat _ ((#[0,1,1,0,2,2,1,2,0,1,0,1,2,2] : Array Nat).getD (q).val 0)

private def qb_lastAndKey (q : Fin 14) : Fin 5 := Fin.ofNat _ ((#[0,0,1,1,0,1,2,2,3,3,4,4,3,4] : Array Nat).getD (q).val 0)

private def ra_lastAndKey : Fin 64 → Fin 16 := fun x => Fin.ofNat _ (packed 0xfedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210 4 x.val)

private def rb_lastAndKey : Fin 64 → Fin 16 := fun x => Fin.ofNat _ (packed 0xfedcfedcfedcfedcba98ba98ba98ba9876547654765476543210321032103210 4 x.val)

def lastAndKey {l : ℕ} (k j x : Tape l) : Prop := adjacentKey k j ∧ lastIn k x

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def step_lastAndKey (w : List (Fin 64)) : M_lastAndKey.final (run M_lastAndKey M_lastAndKey.start w) = (fun x y => x && y) (M_adjacentKey.final (run M_adjacentKey M_adjacentKey.start (w.map ra_lastAndKey))) (M_lastIn.final (run M_lastIn M_lastIn.start (w.map rb_lastAndKey))) := combine M_adjacentKey M_lastIn M_lastAndKey R_lastAndKey ra_lastAndKey rb_lastAndKey (fun x y => x && y) qa_lastAndKey qb_lastAndKey qc_lastAndKey (by decide +kernel) (by intro q; fin_cases q <;> decide +kernel) (by intro q; fin_cases q <;> decide +kernel) w

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def lastAndKey_spec {l : ℕ} (k j x : Tape l) : accepts M_lastAndKey (word (fun pos => (Fin.ofNat 64 (1 * (k pos).val + 4 * (j pos).val + 16 * (x pos).val)))) ↔ lastAndKey k j x := by
  have hr0 : ∀ (k : Digit) (j : Digit) (x : Digit), ra_lastAndKey ((Fin.ofNat 64 (1 * (k).val + 4 * (j).val + 16 * (x).val))) = (Fin.ofNat 16 (1 * (k).val + 4 * (j).val)) := by decide +kernel
  have hr1 : ∀ (k : Digit) (j : Digit) (x : Digit), rb_lastAndKey ((Fin.ofNat 64 (1 * (k).val + 4 * (j).val + 16 * (x).val))) = (Fin.ofNat 16 (1 * (k).val + 4 * (x).val)) := by decide +kernel
  unfold accepts
  rw [step_lastAndKey]
  simp only [map_word,hr0,hr1]
  change _ ↔ _
  simp only [lastAndKey, Bool.and_eq_true]
  exact and_congr (adjacentKey_spec k j) (lastIn_spec k x)

def M_blockBoundary : Machine (Fin 256) (Fin 8) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x2492492493492492492492492492612492492492492492492492492492492492492492c924924924924924924924924924924924924924924924924924924924924924924924a249249249249249249249249249249249249249249249249249,0x249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249,0x2493c924924924924924924924924924924924924924924924924924924924938924924924924924924924924924924924924924924924924924924924924926124924924924924924924924924924924924924924924924924924924924924a,0x2492492492492492492492492492492492492492492492492492492492492492492492c924924924924924924924924924924924924924924924924924924924924924924924c249249249249249249249249249249249249249249249249249,0x24924924924924924924924924924924924924924924924924924924924924930924924924924924924924924924924924924924924924924924924924924926124924924924924924924924924924924924924924924924924924924924924c,0x249249249249249249249249249261249249249249249249249249249249249249249349249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249,0x24924924924924924924924924924924924924924924924924924924924924938924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924c,0x2492492492492492492492492492492492492492492492492492492492492493c9249249249249249249249249249249249249249249249249249249249249261249249249249249249249249249249249249249249249249249249249249249] : Array Nat).getD (q).val 0) 3 a.val)
  final q := (84 : Nat).testBit q.val

private def R_blockBoundary : Machine (Fin 256) (Fin 27) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x18c637bdef18c63749ce18c637bdef18c63745ce18c637be0f18c63739ce18c637bdef18c62739ce18c6318c6318c635b56b18c6318c6318c635b16b18c6318c8318c635ad6b18c6318c6318c625ad6b18c6318c63421081a86318c6318c63421081a46318c6318c834210818c6318c6318c634210718c6318c6318c6318c630982118c6318c6318c630942118c6318c8318c630842118c6318c6318c6208421,0x18c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c630842118c6318c6318c630842118c6318c6318c630842118c6318c6318c6308421,0x18c631d06318c6318c6318c631cc6318c6318c6318c6318c6318c8318c6318c6318c6318c6318c6218c631d06318c6318c6318c631cc6318c6318c6318c6318c6318c8318c6318c6318c6318c6318c6218c631d06318c6318c6318c631cc6318c6318c6318c6318c6318c8318c6318c6318c6318c6318c6218c631d06318c6318c6318c631cc6318c6318c6318c6318c6318c8318c6318c6318c6318c6318c62,0x18c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c63,0x18c6318c6318c6318c6318c631906318c6318c6318c6318c6318c8318c6318c6318c6318c6318c6418c6318c6318c6318c6318c631906318c6318c6318c6318c6318c8318c6318c6318c6318c6318c6418c6318c6318c6318c6318c631906318c6318c6318c6318c6318c8318c6318c6318c6318c6318c6418c6318c6318c6318c6318c631906318c6318c6318c6318c6318c8318c6318c6318c6318c6318c64,0x18c6318c6318c6318c6318c6318c6318c631a46318c6318c6318c6318c6318c6318c6318c6418c6318c6318c6318c6318c6318c6318c6318c631a46318c6318c6318c6318c6318c6318c6318c6418c6318c6318c6318c6318c6318c6318c6318c631a46318c6318c6318c6318c6318c6318c6318c6418c6318c6318c6318c630842118c6318c6318c630942118c6318c6318c630842118c6318c6318c6408421,0x18c6318c6318c6318c6318c6318c6318c631a86318c6318c8318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c631a86318c6318c8318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c631a86318c6318c8318c6318c6318c6318c6318c6318c6318c6318c6318c630842118c6318c6318c630982118c6318c8318c630842118c6318c6318c6308421,0x18c63c6b1818c6318c6318c63c671818c6318c6318c63c631818c8318c6318c63c631818c6318c6218c63adeb518c6318c6318c63adab518c6318c6318c63ad6b518c8318c6318c63ad6b518c6318c6218c631d0637bdef18c6318c631cc637bdef18c6318c6318c637be0f18c6318c6318c637bdef18c6218c631d06318c634210818c631cc6318c634210818c6318c6318c834210818c6318c6318c6342107,0x18c63c631818c6318c6318c63c631818c6318c6318c63c631818c6318c6318c63c631818c6318c6318c63ad6b518c6318c6318c63ad6b518c6318c6318c63ad6b518c6318c6318c63ad6b518c6318c6318c6318c637bdef18c6318c6318c637bdef18c6318c6318c637bdef18c6318c6318c637bdef18c6318c6318c6318c634210818c6318c6318c634210818c6318c6318c634210818c6318c6318c6342108,0x18c6318c6318c6318c6318c6318c6318c631a46318c6318c6318c6318c6318c6318c6318c6418c6318c6318c6318c6318c6318c6318c6318c631a46318c6318c6318c6318c6318c6318c6318c6418c6318c6318c6318c6318c6318c6318c6318c631a46318c6318c6318c6318c6318c6318c6318c6418c6318c6318c6318c6318c6318c6318c6318c631a46318c6318c6318c6318c6318c6318c6318c6418c63,0x18c6318c6318c6318c6318c6318c6318c631a86318c6318c8318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c631a86318c6318c8318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c631a86318c6318c8318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c631a86318c6318c8318c6318c6318c6318c6318c6318c63,0x18c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c635ad6b18c6318c6318c635ad6b18c6318c6318c635ad6b18c6318c6318c635ad6b18c6318c637bdef18c6318c6318c637bdef18c6318c6318c637bdef18c6318c6318c637bdef18c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c63,0x18c6318c6318c6318c6318c6318c6318c631a46318c6318c6318c6318c6318c6318c6318c6418c6318c6318c6318c635ad6b18c6318c6318c635b16b18c6318c6318c635ad6b18c6318c6318c645ad6b18c6318c637bdef18c6318c6318c637bdef1a46318c6318c637bdef18c6318c6318c637bdf018c6318c6318c6318c6318c6318c6318c6318c631a46318c6318c6318c6318c6318c6318c6318c6418c63,0x18c6318c6318c6318c6318c6318c6318c631a86318c6318c8318c6318c6318c6318c6318c6318c6318c6318c6318c635ad6b18c6318c6318c635b56b18c6318c8318c635ad6b18c6318c6318c635ad6b18c6318c637bdef18c6318c6318c637bdef1a86318c6318c837bdef18c6318c6318c637bdef18c6318c6318c6318c6318c6318c6318c6318c631a86318c6318c8318c6318c6318c6318c6318c6318c63,0x18c637bdef18c6318c6318c637bdef18c6318c6318c637bdef18c6318c6318c637bdef18c6318c6318c6318c6318c63739ce18c6318c6318c63739ce18c6318c6318c63739ce18c6318c6318c63739ce18c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c63,0x18c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c637bdef18c6318c6318c637bdef18c6318c6318c637bdef18c6318c6318c637bdef18c6318c6318c6318c637bdef18c6318c6318c637bdef18c6318c6318c637bdef18c6318c6318c637bdef18c6318c6318c6318c637bdef18c6318c6318c637bdef18c6318c6318c637bdef18c6318c6318c637bdef,0x18c6318c6318c6318c6318c631906318c6318c6318c6318c6318c8318c6318c6318c6318c6318c6418c637bdef18c6318c6318c637c1ef18c6318c6318c637bdef18c8318c6318c637bdef18c6318c6418c6318c637bdef18c6318c63190637bdef18c6318c6318c637be0f18c6318c6318c637bdef18c6418c6318c6318c637bdef18c631906318c637bdef18c6318c6318c837bdef18c6318c6318c637bdf0,0x18c637bdef18c6318c6318c637bdef18c631a46318c637bdef18c6318c6318c637bdef18c6418c6318c6318c6318c63739ce18c6318c6318c63745ce18c6318c6318c63739ce18c6318c6318c64739ce18c6318c6318c6318c6318c6318c6318c631a46318c6318c6318c6318c6318c6318c6318c6418c6318c6318c6318c6318c6318c6318c6318c631a46318c6318c6318c6318c6318c6318c6318c6418c63,0x18c637bdef18c6318c6318c637bdef18c631a86318c637be0f18c6318c6318c637bdef18c6318c6318c6318c6318c63739ce18c6318c6318c63749ce18c6318c8318c63739ce18c6318c6318c63739ce18c6318c6318c6318c6318c6318c6318c631a86318c6318c8318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c631a86318c6318c8318c6318c6318c6318c6318c6318c63,0x18c6318c6318c6318c6318c631cc6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6418c6318c6318c6318c6318c631cc6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6418c6318c6318c6318c6318c631cc6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6418c6318c6318c6318c6318c631cc6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c64,0x18c6318c6318c6318c6318c631d06318c6318c6318c6318c6318c8318c6318c6318c6318c6318c6318c6318c6318c6318c6318c631d06318c6318c6318c6318c6318c8318c6318c6318c6318c6318c6318c6318c6318c6318c6318c631d06318c6318c6318c6318c6318c8318c6318c6318c6318c6318c6318c6318c6318c6318c6318c631d06318c6318c6318c6318c6318c8318c6318c6318c6318c6318c63,0x18c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c63ad6b518c6318c6318c63ad6b518c6318c6318c63ad6b518c6318c6318c63ad6b518c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c637bdef18c6318c6318c637bdef18c6318c6318c637bdef18c6318c6318c637bdef,0x18c6318c6318c6318c6318c631cc6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6418c63ad6b518c6318c6318c63adab518c6318c6318c63ad6b518c6318c6318c63ad6b518c6318c6418c6318c6318c6318c6318c631cc6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6418c6318c6318c637bdef18c631cc6318c637bdef18c6318c6318c637bdef18c6318c6318c637bdf0,0x18c6318c6318c6318c6318c631d06318c6318c6318c6318c6318c8318c6318c6318c6318c6318c6318c63ad6b518c6318c6318c63adeb518c6318c6318c63ad6b518c8318c6318c63ad6b518c6318c6318c6318c6318c6318c6318c631d06318c6318c6318c6318c6318c8318c6318c6318c6318c6318c6318c6318c6318c637bdef18c631d06318c637bdef18c6318c6318c837bdef18c6318c6318c637bdef,0x18c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c63c631818c6318c6318c63c631818c6318c6318c63c631818c6318c6318c63c631818c6318c6318c6318c637bdef18c6318c6318c637bdef18c6318c6318c637bdef18c6318c6318c637bdef18c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c63,0x18c6318c6318c6318c6318c631cc6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6418c63c631818c6318c6318c63c671818c6318c6318c63c631818c6318c6318c63c631818c6318c6418c6318c637bdef18c6318c631cc637bdef18c6318c6318c637bdef18c6318c6318c637bdef18c6418c6318c6318c6318c6318c631cc6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c64,0x18c6318c6318c6318c6318c631d06318c6318c6318c6318c6318c8318c6318c6318c6318c6318c6318c63c631818c6318c6318c63c6b1818c6318c6318c63c631818c8318c6318c63c631818c6318c6318c6318c637bdef18c6318c631d0637bdef18c6318c6318c637be0f18c6318c6318c637bdef18c6318c6318c6318c6318c6318c631d06318c6318c6318c6318c6318c8318c6318c6318c6318c6318c63] : Array Nat).getD (q).val 0) 5 a.val)
  final q := (0 : Nat).testBit q.val

private def qc_blockBoundary (q : Fin 27) : Fin 8 := Fin.ofNat _ ((#[0,1,1,1,1,1,1,2,1,1,1,1,3,1,1,1,4,1,5,1,1,1,6,1,1,1,7] : Array Nat).getD (q).val 0)

private def qa_blockBoundary (q : Fin 27) : Fin 8 := Fin.ofNat _ ((#[0,1,2,1,3,4,5,2,1,4,5,1,4,5,1,1,3,4,5,6,7,1,6,7,1,6,7] : Array Nat).getD (q).val 0)

private def qb_blockBoundary (q : Fin 27) : Fin 9 := Fin.ofNat _ ((#[0,1,2,2,2,1,1,3,3,2,2,4,4,4,5,6,6,5,5,2,2,7,7,7,8,8,8] : Array Nat).getD (q).val 0)

private def ra_blockBoundary : Fin 256 → Fin 64 := fun x => Fin.ofNat _ (packed 0xffef7cefae78df6d74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040ffef7cefae78df6d74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040ffef7cefae78df6d74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040ffef7cefae78df6d74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040 6 x.val)

private def rb_blockBoundary : Fin 256 → Fin 16 := fun x => Fin.ofNat _ (packed 0xffffeeeeddddccccffffeeeeddddccccffffeeeeddddccccffffeeeeddddccccbbbbaaaa99998888bbbbaaaa99998888bbbbaaaa99998888bbbbaaaa9999888877776666555544447777666655554444777766665555444477776666555544443333222211110000333322221111000033332222111100003333222211110000 4 x.val)

def blockBoundary {l : ℕ} (k j x y : Tape l) : Prop := lastAndKey k j x ∧ firstIn j y

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def step_blockBoundary (w : List (Fin 256)) : M_blockBoundary.final (run M_blockBoundary M_blockBoundary.start w) = (fun x y => x && y) (M_lastAndKey.final (run M_lastAndKey M_lastAndKey.start (w.map ra_blockBoundary))) (M_firstIn.final (run M_firstIn M_firstIn.start (w.map rb_blockBoundary))) := combine M_lastAndKey M_firstIn M_blockBoundary R_blockBoundary ra_blockBoundary rb_blockBoundary (fun x y => x && y) qa_blockBoundary qb_blockBoundary qc_blockBoundary (by decide +kernel) (by intro q; fin_cases q <;> decide +kernel) (by intro q; fin_cases q <;> decide +kernel) w

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blockBoundary_spec {l : ℕ} (k j x y : Tape l) : accepts M_blockBoundary (word (fun pos => (Fin.ofNat 256 (1 * (k pos).val + 4 * (j pos).val + 16 * (x pos).val + 64 * (y pos).val)))) ↔ blockBoundary k j x y := by
  have hr0 : ∀ (k : Digit) (j : Digit) (x : Digit) (y : Digit), ra_blockBoundary ((Fin.ofNat 256 (1 * (k).val + 4 * (j).val + 16 * (x).val + 64 * (y).val))) = (Fin.ofNat 64 (1 * (k).val + 4 * (j).val + 16 * (x).val)) := by decide +kernel
  have hr1 : ∀ (k : Digit) (j : Digit) (x : Digit) (y : Digit), rb_blockBoundary ((Fin.ofNat 256 (1 * (k).val + 4 * (j).val + 16 * (x).val + 64 * (y).val))) = (Fin.ofNat 16 (1 * (j).val + 4 * (y).val)) := by decide +kernel
  unfold accepts
  rw [step_blockBoundary]
  simp only [map_word,hr0,hr1]
  change _ ↔ _
  simp only [blockBoundary, Bool.and_eq_true]
  exact and_congr (lastAndKey_spec k j x) (firstIn_spec j y)

def M_isLift : Machine (Fin 64) (Fin 2) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0xefffdeffbfef7bde,0xffffffffffffffff] : Array Nat).getD (q).val 0) 1 a.val)
  final q := (1 : Nat).testBit q.val

private def R_isLift : Machine (Fin 64) (Fin 4) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0xfca9a9a9e1b4a5a5c9999c9915455154,0xa9a9a9a9a5a5a5a59999999955555555,0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0xffaaaaaaeebbaaaafaaaafaaeabaaeab] : Array Nat).getD (q).val 0) 2 a.val)
  final q := (0 : Nat).testBit q.val

private def qc_isLift (q : Fin 4) : Fin 2 := Fin.ofNat _ ((#[0,1,1,1] : Array Nat).getD (q).val 0)

private def qa_isLift (q : Fin 4) : Fin 2 := Fin.ofNat _ ((#[0,1,1,0] : Array Nat).getD (q).val 0)

private def qb_isLift (q : Fin 4) : Fin 2 := Fin.ofNat _ ((#[0,0,1,1] : Array Nat).getD (q).val 0)

private def ra_isLift : Fin 64 → Fin 16 := fun x => Fin.ofNat _ (packed 0xffffeeeeddddccccfbfbeaead9d9c8c8ff77ee66dd55cc44fb73ea62d951c840 4 x.val)

private def rb_isLift : Fin 64 → Fin 16 := fun x => Fin.ofNat _ (packed 0xfb73fb73fb73fb73ea62ea62ea62ea62d951d951d951d951c840c840c840c840 4 x.val)

def isLift {l : ℕ} (x y i : Tape l) : Prop := eq y (fun pos => Fin.ofNat 4 ((x pos).val ||| (i pos).val)) ∧ disjoint i x

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def step_isLift (w : List (Fin 64)) : M_isLift.final (run M_isLift M_isLift.start w) = (fun x y => x && y) (M_eq.final (run M_eq M_eq.start (w.map ra_isLift))) (M_disjoint.final (run M_disjoint M_disjoint.start (w.map rb_isLift))) := combine M_eq M_disjoint M_isLift R_isLift ra_isLift rb_isLift (fun x y => x && y) qa_isLift qb_isLift qc_isLift (by decide +kernel) (by intro q; fin_cases q <;> decide +kernel) (by intro q; fin_cases q <;> decide +kernel) w

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def isLift_spec {l : ℕ} (x y i : Tape l) : accepts M_isLift (word (fun pos => (Fin.ofNat 64 (1 * (x pos).val + 4 * (y pos).val + 16 * (i pos).val)))) ↔ isLift x y i := by
  have hr0 : ∀ (x : Digit) (y : Digit) (i : Digit), ra_isLift ((Fin.ofNat 64 (1 * (x).val + 4 * (y).val + 16 * (i).val))) = (Fin.ofNat 16 (1 * (y).val + 4 * ((Fin.ofNat 4 ((x).val ||| (i).val))).val)) := by decide +kernel
  have hr1 : ∀ (x : Digit) (y : Digit) (i : Digit), rb_isLift ((Fin.ofNat 64 (1 * (x).val + 4 * (y).val + 16 * (i).val))) = (Fin.ofNat 16 (1 * (i).val + 4 * (x).val)) := by decide +kernel
  unfold accepts
  rw [step_isLift]
  simp only [map_word,hr0,hr1]
  change _ ↔ _
  simp only [isLift, Bool.and_eq_true]
  exact and_congr Iff.rfl Iff.rfl

def M_liftRelation : Machine (Fin 256) (Fin 7) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x24924924924924924924924924924924924924924924924924924926124924924924927124924924924924924924924924926c24924924924924924924924924924c24924924924921224924924924921924924924924920a249249249249209,0x249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249,0x24924924924924924924924924924924924924924924924924924930924924924924930924924924924924924924924924926124924924924924924924924924926124924924924929224924924924928a24924924924925224924924924924a,0x2492492492492492492492492492492492492492492492492492493892492492492493892492492492492492492492492492492492492492492492492492492492492492492492492ca2492492492492ca24924924924924a24924924924924a,0x24924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924932424924924924930c24924924924926424924924924924c,0x249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249361249249249249349249249249249261249249249249249,0x24924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924938c24924924924938c24924924924924c24924924924924c] : Array Nat).getD (q).val 0) 3 a.val)
  final q := (80 : Nat).testBit q.val

private def R_liftRelation : Machine (Fin 256) (Fin 14) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x33333333333311113333333333333333333333333333333333333333333333333333333311a133c333333333338311d133333333338333c333333333338333c3333311ba333333383333339833333338333333983333111a33333398333333381066345334323433342210713432343334223453101634333422345334321011,0x3333333333331111333333333333333333333333333333333333333333333333333333331111333333333333333311113333333333333333333333333333333333331111333333333333333333333333333333333333111133333333333333331111333333333333333311113333333333333333111133333333333333331111,0x3333333333333333333333333333333333333333333333333333333333333333333333333833383333333333383338333333333338333833333333333833383333333383333333833333338333333383333333833333338333333383333333833222323233223332322232323322333232223232332233323222323233223332,0x3333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333,0x333333333333333333333333333333333333333333333333333333333333333333333333338333c333333333338333c333333333338333c333333333338333c333333398333333383333339833333338333333983333333833333398333333383422345334323433342234533432343334223453343234333422345334323433,0x3333333333333333333333333333333333333333333333333333333333333333333333333c333c33333333333c333c33333333333c333c33333333333c333c3333333333333333333333333333333333333333333333333333333333333333333532353233323332353235323332333235323532333233323532353233323332,0x3333333333331111333333333333333333333333333333333333333333333333333333331a1138333333333338331a1133333333383338333333333338333833333311a133333383333333833333338333333383333311a133333383333333831666323233223332322216163322333232223232116633323222323233221116,0x3333333333331111333333333333333333333333333333333333333333333333333333331d113c33333333333c331d11333333333c333c33333333333c333c3333331111333333333333333333333333333333333333111133333333333333331716353233323332353217163332333235323532111633323532353233321116,0x3333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333888383833883338388838383388333838883838338833383888383833883338,0x3333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333983393333833333398339333383333339833933338333333983393333833333,0x3333333333331111333333333333333333333333333333333333333333333333333333331111333333333333333311113333333333333333333333333333333333331111333333333333333333333333333333333333111133333333333333331aaa38383388333838881a1a338833383888383811aa3338388838383388111a,0x3333333333331111333333333333333333333333333333333333333333333333333333331111333333333333333311113333333333333333333333333333333333331111333333333333333333333333333333333333111133333333333333331ba139333383333339831b11338333333983393311a133333983393333831111,0x3333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333c383c38333833383c383c38333833383c383c38333833383c383c3833383338,0x3333333333331111333333333333333333333333333333333333333333333333333333331111333333333333333311113333333333333333333333333333333333331111333333333333333333333333333333333333111133333333333333331d1a3c38333833383c381d1a333833383c383c38111a33383c383c383338111a] : Array Nat).getD (q).val 0) 4 a.val)
  final q := (0 : Nat).testBit q.val

private def qc_liftRelation (q : Fin 14) : Fin 7 := Fin.ofNat _ ((#[0,1,1,1,1,1,2,3,1,1,4,5,1,6] : Array Nat).getD (q).val 0)

private def qa_liftRelation (q : Fin 14) : Fin 7 := Fin.ofNat _ ((#[0,1,2,1,0,3,2,3,4,5,4,5,6,6] : Array Nat).getD (q).val 0)

private def qb_liftRelation (q : Fin 14) : Fin 2 := Fin.ofNat _ ((#[0,0,1,1,1,1,0,0,1,1,0,0,1,0] : Array Nat).getD (q).val 0)

private def ra_liftRelation : Fin 256 → Fin 64 := fun x => Fin.ofNat _ (packed 0xffef7cefae78df6d74cf2c70ffef7cefae78df6d74cf2c70ffef7cefae78df6d74cf2c70ffef7cefae78df6d74cf2c70beeb6caeaa689e69648e2860beeb6caeaa689e69648e2860beeb6caeaa689e69648e2860beeb6caeaa689e69648e28607de75c6da6585d65544d24507de75c6da6585d65544d24507de75c6da6585d65544d24507de75c6da6585d65544d24503ce34c2ca2481c61440c20403ce34c2ca2481c61440c20403ce34c2ca2481c61440c20403ce34c2ca2481c61440c2040 6 x.val)

private def rb_liftRelation : Fin 256 → Fin 64 := fun x => Fin.ofNat _ (packed 0xfffffffbefbef7df7df3cf3cefbefbebaebae79e79e38e38df7df7db6db6d75d75d34d34cf3cf3cb2cb2c71c71c30c30befbefbaebaeb6db6db2cb2caebaebaaaaaaa69a69a28a289e79e79a69a69659659249248e38e38a28a28618618208207df7df79e79e75d75d71c71c6db6db69a69a6596596186185d75d75965965555555145144d34d34924924514514104103cf3cf38e38e34d34d30c30c2cb2cb28a28a2492492082081c71c71861861451451041040c30c3082082041041000000 6 x.val)

def liftRelation {l : ℕ} (k x y i : Tape l) : Prop := liftbit k x i ∧ isLift x y i

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def step_liftRelation (w : List (Fin 256)) : M_liftRelation.final (run M_liftRelation M_liftRelation.start w) = (fun x y => x && y) (M_liftbit.final (run M_liftbit M_liftbit.start (w.map ra_liftRelation))) (M_isLift.final (run M_isLift M_isLift.start (w.map rb_liftRelation))) := combine M_liftbit M_isLift M_liftRelation R_liftRelation ra_liftRelation rb_liftRelation (fun x y => x && y) qa_liftRelation qb_liftRelation qc_liftRelation (by decide +kernel) (by intro q; fin_cases q <;> decide +kernel) (by intro q; fin_cases q <;> decide +kernel) w

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def liftRelation_spec {l : ℕ} (k x y i : Tape l) : accepts M_liftRelation (word (fun pos => (Fin.ofNat 256 (1 * (k pos).val + 4 * (x pos).val + 16 * (y pos).val + 64 * (i pos).val)))) ↔ liftRelation k x y i := by
  have hr0 : ∀ (k : Digit) (x : Digit) (y : Digit) (i : Digit), ra_liftRelation ((Fin.ofNat 256 (1 * (k).val + 4 * (x).val + 16 * (y).val + 64 * (i).val))) = (Fin.ofNat 64 (1 * (k).val + 4 * (x).val + 16 * (i).val)) := by decide +kernel
  have hr1 : ∀ (k : Digit) (x : Digit) (y : Digit) (i : Digit), rb_liftRelation ((Fin.ofNat 256 (1 * (k).val + 4 * (x).val + 16 * (y).val + 64 * (i).val))) = (Fin.ofNat 64 (1 * (x).val + 4 * (y).val + 16 * (i).val)) := by decide +kernel
  unfold accepts
  rw [step_liftRelation]
  simp only [map_word,hr0,hr1]
  change _ ↔ _
  simp only [liftRelation, Bool.and_eq_true]
  exact and_congr (liftbit_spec k x i) (isLift_spec x y i)

def M_correctLift : Machine (Fin 64) (Fin 7) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x21b27225124924922924926124924920b24a249249249209,0x249249249249249249249249249249249249249249249249,0x29224924924924928a24924924924925224924924924924a,0x2db2512892492492cb24928924924925b25124924924924b,0x30a24924924924930a24924924924924a24924924924924a,0x34b24930924924934b24930924924924b24924924924924b,0x391249249249249389249249249249251249249249249249] : Array Nat).getD (q).val 0) 3 a.val)
  final q := (20 : Nat).testBit q.val

private def R_correctLift : Machine (Fin 64) (Fin 8) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x2a427b2592492492b124926924924928c24b249249249289,0x249249249249249249249249249249249249249249249249,0x2a427b2592492492b124926924924928c24b249249249289,0x2db2492492492492cb24924924924925b24924924924924b,0x3242592c924924930c2492c924924926425924924924924c,0x34b24924924924934b24924924924924b24924924924924b,0x38c24934924924938c24934924924924c24924924924924c,0x3d92492492492493c9249249249249259249249249249249] : Array Nat).getD (q).val 0) 3 a.val)
  final q := (0 : Nat).testBit q.val

private def qc_correctLift (q : Fin 8) : Fin 7 := Fin.ofNat _ ((#[0,1,0,2,3,4,5,6] : Array Nat).getD (q).val 0)

private def dr_correctLift : Fin 256 → Fin 64 := fun x => Fin.ofNat _ (packed 0xffef7cefae78df6d74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040ffef7cefae78df6d74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040ffef7cefae78df6d74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040ffef7cefae78df6d74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040 6 x.val)
private def pu_correctLift (x : Fin 64) (d : Digit) : Fin 256 := Fin.ofNat _ (packed 0xfffefdfcfbfaf9f8f7f6f5f4f3f2f1f0efeeedecebeae9e8e7e6e5e4e3e2e1e0dfdedddcdbdad9d8d7d6d5d4d3d2d1d0cfcecdcccbcac9c8c7c6c5c4c3c2c1c0bfbebdbcbbbab9b8b7b6b5b4b3b2b1b0afaeadacabaaa9a8a7a6a5a4a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a898887868584838281807f7e7d7c7b7a797877767574737271706f6e6d6c6b6a696867666564636261605f5e5d5c5b5a595857565554535251504f4e4d4c4b4a494847464544434241403f3e3d3c3b3a393837363534333231302f2e2d2c2b2a292827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100 8 (x.val+64*d.val))
private def members_correctLift (q : Fin 8) : Nat := (#[1,2,3,18,6,66,10,34] : Array Nat).getD (q).val 0
private def tg_correctLift (s : Fin 7) (i : Fin 64) : Nat := packed ((#[0x40c3060409112040890204081020408102040c5020408102040a10204081020408102040c1060408112040810204081020408102040c102,0x408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102,0x418306040890204481020408102040810204181060408102044810204081020408102040830604089020408102040810204081020408106,0x428106040810205081020408102040810204281060408102050810204081020408102040810604081020408102040810204081020408106,0x448912040810204081020408102040810204481120408102040810204081020408102040891204081020408102040810204081020408112,0x488902040810204081020408102040810204881020408102040810204081020408102040890204081020408102040810204081020408102,0x508112040810204081020408102040810205081120408102040810204081020408102040811204081020408102040810204081020408112] : Array Nat).getD (s).val 0) 7 i.val
def correctLift {l : ℕ} (k x y : Tape l) : Prop := ∃ i : Tape l, liftRelation k x y i

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def step_correctLift {l : ℕ} (f : Fin l → Fin 64) : accepts M_correctLift (word f) ↔ ∃ d : Tape l, accepts M_liftRelation (word (fun i => pu_correctLift (f i) (d i))) := projected_mask M_liftRelation M_correctLift R_correctLift dr_correctLift pu_correctLift (by decide +kernel) (by decide +kernel) qc_correctLift members_correctLift tg_correctLift (by intro q; fin_cases q <;> decide +kernel) (by decide +kernel) (by intro q; fin_cases q <;> decide +kernel) (by intro q; fin_cases q <;> decide +kernel) (by intro q; fin_cases q <;> decide +kernel) f

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def correctLift_spec {l : ℕ} (k x y : Tape l) : accepts M_correctLift (word (fun pos => (Fin.ofNat 64 (1 * (k pos).val + 4 * (x pos).val + 16 * (y pos).val)))) ↔ correctLift k x y := by
  have hr : ∀ (k : Digit) (x : Digit) (y : Digit) (i : Digit), pu_correctLift (Fin.ofNat 64 (1 * (k).val + 4 * (x).val + 16 * (y).val)) i = (Fin.ofNat 256 (1 * (k).val + 4 * (x).val + 16 * (y).val + 64 * (i).val)) := by decide +kernel
  rw [step_correctLift]
  unfold correctLift
  apply exists_congr
  intro i
  simp only [hr]
  exact liftRelation_spec k x y i

def M_checkBoundary : Machine (Fin 256) (Fin 1) where
  start := 0
  next _q a := Fin.ofNat _ (packed (0) 1 a.val)
  final q := (1 : Nat).testBit q.val

private def R_checkBoundary : Machine (Fin 256) (Fin 14) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x1255125512551b5511a311a311a311a311311191113111311111111111111111111111111111111112711271127118711111111111111111116111611161116111111111111111111111111111111111121512151215121511131113111411131111111111111111111111111111111111111111111111111211121112111211,0x1111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111,0x125512551255125511a311a311a311a311311131113111311111111111111111111111111111111112711271127112711111111111111111116111611161116111111111111111111111111111111111121512151215121511131113111311131111111111111111111111111111111111111111111111111211121112111211,0x1333133313331333111111111111111111111111111111111111111111111111111111111111111113131313131313131111111111111111111111111111111111111111111111111111111111111111113311331133113311111111111111111111111111111111111111111111111111111111111111111113111311131113,0x13331d3313331333111111111111111111111111111111111111111111111111111111111111111113131c13131313131111111111111111111111111111111111111111111111111111111111111111113311331193113311111111111111111111111111111111111111111111111111111111111111111113111311131114,0x1555155515551555113111311131113113111311131113111111111111111111111111111111111115151515151515151111111111111111131113111311131111111111111111111111111111111111115511551155115511311131113111311111111111111111111111111111111111111111111111111115111511151115,0x1613161316131613111111111111111111111111111111111111111111111111111111111111111116131613161316131111111111111111111111111111111111111111111111111111111111111111111311131113111311111111111111111111111111111111111111111111111111111111111111111113111311131113,0x1715171517151715111111111111111116111611161116111111111111111111111111111111111117151715171517151111111111111111161116111611161111111111111111111111111111111111111511151115111511111111111111111111111111111111111111111111111111111111111111111115111511151115,0x125512551255125511a311a311a311a311311131113111311111111111111111111111111111111112711271127118711111111111111111116111611161116111111111111111111111111111111111121512151215121511131113111911131111111111111111111111111111111111111111111111111211121112111211,0x1333133313331333111111111111111111111111111111111111111111111111111111111111111113131913131313131111111111111111111111111111111111111111111111111111111111111111113311331193113311111111111111111111111111111111111111111111111111111111111111111113111311131119,0x1a311a311a311a3111111111111111111111111111111111111111111111111111111111111111111a111a111a111a111111111111111111111111111111111111111111111111111111111111111111113111311131113111111111111111111111111111111111111111111111111111111111111111111111111111111111,0x125512551255125511a311a311a311a31131119111311131111111111111111111111111111111111271127112711b711111111111111111116111611161116111111111111111111111111111111111121512151215121511131113111311131111111111111111111111111111111111111111111111111211121112111211,0x1333133313331333111111111111111111111111111111111111111111111111111111111111111113131c13131313131111111111111111111111111111111111111111111111111111111111111111113311331133113311111111111111111111111111111111111111111111111111111111111111111113111311131119,0x1333133313331333111111111111111111111111111111111111111111111111111111111111111113131d13131313131111111111111111111111111111111111111111111111111111111111111111113311331193113311111111111111111111111111111111111111111111111111111111111111111113111311131113] : Array Nat).getD (q).val 0) 4 a.val)
  final q := (0 : Nat).testBit q.val

private def qc_checkBoundary (_q : Fin 14) : Fin 1 := Fin.ofNat _ (0)

private def qa_checkBoundary (q : Fin 14) : Fin 8 := Fin.ofNat _ ((#[0,1,1,1,2,1,1,1,3,4,1,5,6,7] : Array Nat).getD (q).val 0)

private def qb_checkBoundary (q : Fin 14) : Fin 7 := Fin.ofNat _ ((#[0,1,0,2,2,3,4,5,0,2,6,0,2,2] : Array Nat).getD (q).val 0)

private def ra_checkBoundary : Fin 256 → Fin 256 := fun x => Fin.ofNat _ (packed 0xfffefdfcfbfaf9f8f7f6f5f4f3f2f1f0efeeedecebeae9e8e7e6e5e4e3e2e1e0dfdedddcdbdad9d8d7d6d5d4d3d2d1d0cfcecdcccbcac9c8c7c6c5c4c3c2c1c0bfbebdbcbbbab9b8b7b6b5b4b3b2b1b0afaeadacabaaa9a8a7a6a5a4a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a898887868584838281807f7e7d7c7b7a797877767574737271706f6e6d6c6b6a696867666564636261605f5e5d5c5b5a595857565554535251504f4e4d4c4b4a494847464544434241403f3e3d3c3b3a393837363534333231302f2e2d2c2b2a292827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100 8 x.val)

private def rb_checkBoundary : Fin 256 → Fin 64 := fun x => Fin.ofNat _ (packed 0xffef7cffef7cffef7cffef7cefae78efae78efae78efae78df6d74df6d74df6d74df6d74cf2c70cf2c70cf2c70cf2c70beeb6cbeeb6cbeeb6cbeeb6caeaa68aeaa68aeaa68aeaa689e69649e69649e69649e69648e28608e28608e28608e28607de75c7de75c7de75c7de75c6da6586da6586da6586da6585d65545d65545d65545d65544d24504d24504d24504d24503ce34c3ce34c3ce34c3ce34c2ca2482ca2482ca2482ca2481c61441c61441c61441c61440c20400c20400c20400c2040 6 x.val)

def checkBoundary {l : ℕ} (k j x y : Tape l) : Prop := blockBoundary k j x y → correctLift k x y

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def step_checkBoundary (w : List (Fin 256)) : M_checkBoundary.final (run M_checkBoundary M_checkBoundary.start w) = (fun x y => !x || y) (M_blockBoundary.final (run M_blockBoundary M_blockBoundary.start (w.map ra_checkBoundary))) (M_correctLift.final (run M_correctLift M_correctLift.start (w.map rb_checkBoundary))) := combine M_blockBoundary M_correctLift M_checkBoundary R_checkBoundary ra_checkBoundary rb_checkBoundary (fun x y => !x || y) qa_checkBoundary qb_checkBoundary qc_checkBoundary (by decide +kernel) (by intro q; fin_cases q <;> decide +kernel) (by intro q; fin_cases q <;> decide +kernel) w

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkBoundary_spec {l : ℕ} (k j x y : Tape l) : accepts M_checkBoundary (word (fun pos => (Fin.ofNat 256 (1 * (k pos).val + 4 * (j pos).val + 16 * (x pos).val + 64 * (y pos).val)))) ↔ checkBoundary k j x y := by
  have hr0 : ∀ (k : Digit) (j : Digit) (x : Digit) (y : Digit), ra_checkBoundary ((Fin.ofNat 256 (1 * (k).val + 4 * (j).val + 16 * (x).val + 64 * (y).val))) = (Fin.ofNat 256 (1 * (k).val + 4 * (j).val + 16 * (x).val + 64 * (y).val)) := by decide +kernel
  have hr1 : ∀ (k : Digit) (j : Digit) (x : Digit) (y : Digit), rb_checkBoundary ((Fin.ofNat 256 (1 * (k).val + 4 * (j).val + 16 * (x).val + 64 * (y).val))) = (Fin.ofNat 64 (1 * (k).val + 4 * (x).val + 16 * (y).val)) := by decide +kernel
  unfold accepts
  rw [step_checkBoundary]
  simp only [map_word,hr0,hr1]
  change _ ↔ _
  simp only [checkBoundary, boolImp]
  exact imp_congr (blockBoundary_spec k j x y) (correctLift_spec k x y)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkBoundary_all {l : ℕ} (k j x y : Tape l) : checkBoundary k j x y := (checkBoundary_spec k j x y).1 (by unfold accepts; exact (by decide +kernel : ∀ q, M_checkBoundary.final q = true) _)
def M_checkLastUp : Machine (Fin 16) (Fin 1) where
  start := 0
  next _q a := Fin.ofNat _ (packed (0) 1 a.val)
  final q := (1 : Nat).testBit q.val

private def R_checkLastUp : Machine (Fin 16) (Fin 5) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x3092c9251248,0x249249249249,0x24928925124a,0x2492c924924a,0x249309251249] : Array Nat).getD (q).val 0) 3 a.val)
  final q := (0 : Nat).testBit q.val

private def qc_checkLastUp (_q : Fin 5) : Fin 1 := Fin.ofNat _ (0)

private def qa_checkLastUp (q : Fin 5) : Fin 5 := Fin.ofNat _ ((#[0,1,2,3,4] : Array Nat).getD (q).val 0)

private def qb_checkLastUp (q : Fin 5) : Fin 5 := Fin.ofNat _ ((#[0,1,2,3,4] : Array Nat).getD (q).val 0)

private def ra_checkLastUp : Fin 16 → Fin 16 := fun x => Fin.ofNat _ (packed 0xfedcba9876543210 4 x.val)

private def rb_checkLastUp : Fin 16 → Fin 16 := fun x => Fin.ofNat _ (packed 0xfedcba9876543210 4 x.val)

def checkLastUp {l : ℕ} (k x : Tape l) : Prop := lastIn k x → up k x

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def step_checkLastUp (w : List (Fin 16)) : M_checkLastUp.final (run M_checkLastUp M_checkLastUp.start w) = (fun x y => !x || y) (M_lastIn.final (run M_lastIn M_lastIn.start (w.map ra_checkLastUp))) (M_up.final (run M_up M_up.start (w.map rb_checkLastUp))) := combine M_lastIn M_up M_checkLastUp R_checkLastUp ra_checkLastUp rb_checkLastUp (fun x y => !x || y) qa_checkLastUp qb_checkLastUp qc_checkLastUp (by decide +kernel) (by intro q; fin_cases q <;> decide +kernel) (by intro q; fin_cases q <;> decide +kernel) w

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkLastUp_spec {l : ℕ} (k x : Tape l) : accepts M_checkLastUp (word (fun pos => (Fin.ofNat 16 (1 * (k pos).val + 4 * (x pos).val)))) ↔ checkLastUp k x := by
  have hr0 : ∀ (k : Digit) (x : Digit), ra_checkLastUp ((Fin.ofNat 16 (1 * (k).val + 4 * (x).val))) = (Fin.ofNat 16 (1 * (k).val + 4 * (x).val)) := by decide +kernel
  have hr1 : ∀ (k : Digit) (x : Digit), rb_checkLastUp ((Fin.ofNat 16 (1 * (k).val + 4 * (x).val))) = (Fin.ofNat 16 (1 * (k).val + 4 * (x).val)) := by decide +kernel
  unfold accepts
  rw [step_checkLastUp]
  simp only [map_word,hr0,hr1]
  change _ ↔ _
  simp only [checkLastUp, boolImp]
  exact imp_congr (lastIn_spec k x) Iff.rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkLastUp_all {l : ℕ} (k x : Tape l) : checkLastUp k x := (checkLastUp_spec k x).1 (by unfold accepts; exact (by decide +kernel : ∀ q, M_checkLastUp.final q = true) _)
def M_legal : Machine (Fin 4) (Fin 2) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[8,15] : Array Nat).getD (q).val 0) 1 a.val)
  final q := (1 : Nat).testBit q.val

def legal {l : ℕ} (k : Tape l) : Prop := accepts M_legal (word (fun pos => (Fin.ofNat 4 (1 * (k pos).val))))

def M_checkDomain : Machine (Fin 4) (Fin 1) where
  start := 0
  next _q a := Fin.ofNat _ (packed (0) 1 a.val)
  final q := (1 : Nat).testBit q.val

private def R_checkDomain : Machine (Fin 4) (Fin 2) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[8,15] : Array Nat).getD (q).val 0) 1 a.val)
  final q := (0 : Nat).testBit q.val

private def qc_checkDomain (_q : Fin 2) : Fin 1 := Fin.ofNat _ (0)

private def qa_checkDomain (q : Fin 2) : Fin 2 := Fin.ofNat _ ((#[0,1] : Array Nat).getD (q).val 0)

private def qb_checkDomain (q : Fin 2) : Fin 2 := Fin.ofNat _ ((#[0,1] : Array Nat).getD (q).val 0)

private def ra_checkDomain : Fin 4 → Fin 4 := fun x => Fin.ofNat _ (packed 228 2 x.val)

private def rb_checkDomain : Fin 4 → Fin 4 := fun x => Fin.ofNat _ (packed 228 2 x.val)

def checkDomain {l : ℕ} (k : Tape l) : Prop := legal k → domain k

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def step_checkDomain (w : List (Fin 4)) : M_checkDomain.final (run M_checkDomain M_checkDomain.start w) = (fun x y => !x || y) (M_legal.final (run M_legal M_legal.start (w.map ra_checkDomain))) (M_domain.final (run M_domain M_domain.start (w.map rb_checkDomain))) := combine M_legal M_domain M_checkDomain R_checkDomain ra_checkDomain rb_checkDomain (fun x y => !x || y) qa_checkDomain qb_checkDomain qc_checkDomain (by decide +kernel) (by intro q; fin_cases q <;> decide +kernel) (by intro q; fin_cases q <;> decide +kernel) w

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkDomain_spec {l : ℕ} (k : Tape l) : accepts M_checkDomain (word (fun pos => (Fin.ofNat 4 (1 * (k pos).val)))) ↔ checkDomain k := by
  have hr0 : ∀ (k : Digit), ra_checkDomain ((Fin.ofNat 4 (1 * (k).val))) = (Fin.ofNat 4 (1 * (k).val)) := by decide +kernel
  have hr1 : ∀ (k : Digit), rb_checkDomain ((Fin.ofNat 4 (1 * (k).val))) = (Fin.ofNat 4 (1 * (k).val)) := by decide +kernel
  unfold accepts
  rw [step_checkDomain]
  simp only [map_word,hr0,hr1]
  change _ ↔ _
  simp only [checkDomain, boolImp]
  exact imp_congr Iff.rfl (domain_spec k)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkDomain_all {l : ℕ} (k : Tape l) : checkDomain k := (checkDomain_spec k).1 (by unfold accepts; exact (by decide +kernel : ∀ q, M_checkDomain.final q = true) _)
def M_allZero : Machine (Fin 4) (Fin 2) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[14,15] : Array Nat).getD (q).val 0) 1 a.val)
  final q := (1 : Nat).testBit q.val

def allZero {l : ℕ} (k : Tape l) : Prop := accepts M_allZero (word (fun pos => (Fin.ofNat 4 (1 * (k pos).val))))

def M_atStart : Machine (Fin 16) (Fin 2) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[65534,65535] : Array Nat).getD (q).val 0) 1 a.val)
  final q := (1 : Nat).testBit q.val

private def R_atStart : Machine (Fin 16) (Fin 10) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x2827262522432221,0x2823262522832221,0x2222222222222222,0x2223222322232223,0x2922282222822224,0x2823222522832223,0x2222262222222228,0x2823222722232223,0x2222282222822228,0x2222292222822222] : Array Nat).getD (q).val 0) 4 a.val)
  final q := (0 : Nat).testBit q.val

private def qc_atStart (q : Fin 10) : Fin 2 := Fin.ofNat _ ((#[0,0,1,1,1,1,1,1,1,1] : Array Nat).getD (q).val 0)

private def qa_atStart (q : Fin 10) : Fin 9 := Fin.ofNat _ ((#[0,1,2,2,3,4,5,6,7,8] : Array Nat).getD (q).val 0)

private def qb_atStart (q : Fin 10) : Fin 2 := Fin.ofNat _ ((#[0,0,1,0,1,0,1,0,1,1] : Array Nat).getD (q).val 0)

private def ra_atStart : Fin 16 → Fin 16 := fun x => Fin.ofNat _ (packed 0xfedcba9876543210 4 x.val)

private def rb_atStart : Fin 16 → Fin 4 := fun x => Fin.ofNat _ (packed 0xe4e4e4e4 2 x.val)

def atStart {l : ℕ} (k x : Tape l) : Prop := block k x ∧ allZero k

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def step_atStart (w : List (Fin 16)) : M_atStart.final (run M_atStart M_atStart.start w) = (fun x y => x && y) (M_block.final (run M_block M_block.start (w.map ra_atStart))) (M_allZero.final (run M_allZero M_allZero.start (w.map rb_atStart))) := combine M_block M_allZero M_atStart R_atStart ra_atStart rb_atStart (fun x y => x && y) qa_atStart qb_atStart qc_atStart (by decide +kernel) (by intro q; fin_cases q <;> decide +kernel) (by intro q; fin_cases q <;> decide +kernel) w

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def atStart_spec {l : ℕ} (k x : Tape l) : accepts M_atStart (word (fun pos => (Fin.ofNat 16 (1 * (k pos).val + 4 * (x pos).val)))) ↔ atStart k x := by
  have hr0 : ∀ (k : Digit) (x : Digit), ra_atStart ((Fin.ofNat 16 (1 * (k).val + 4 * (x).val))) = (Fin.ofNat 16 (1 * (k).val + 4 * (x).val)) := by decide +kernel
  have hr1 : ∀ (k : Digit) (x : Digit), rb_atStart ((Fin.ofNat 16 (1 * (k).val + 4 * (x).val))) = (Fin.ofNat 4 (1 * (k).val)) := by decide +kernel
  unfold accepts
  rw [step_atStart]
  simp only [map_word,hr0,hr1]
  change _ ↔ _
  simp only [atStart, Bool.and_eq_true]
  exact and_congr (block_spec k x) Iff.rfl

def M_checkZero : Machine (Fin 16) (Fin 1) where
  start := 0
  next _q a := Fin.ofNat _ (packed (0) 1 a.val)
  final q := (1 : Nat).testBit q.val

private def R_checkZero : Machine (Fin 16) (Fin 3) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0xaaaaaa54,0xaaaaaa55,0xaaaaaaaa] : Array Nat).getD (q).val 0) 2 a.val)
  final q := (0 : Nat).testBit q.val

private def qc_checkZero (_q : Fin 3) : Fin 1 := Fin.ofNat _ (0)

private def qa_checkZero (q : Fin 3) : Fin 2 := Fin.ofNat _ ((#[0,1,1] : Array Nat).getD (q).val 0)

private def qb_checkZero (q : Fin 3) : Fin 2 := Fin.ofNat _ ((#[0,0,1] : Array Nat).getD (q).val 0)

private def ra_checkZero : Fin 16 → Fin 16 := fun x => Fin.ofNat _ (packed 0xfedcba9876543210 4 x.val)

private def rb_checkZero : Fin 16 → Fin 4 := fun x => Fin.ofNat _ (packed 0xffaa5500 2 x.val)

def checkZero {l : ℕ} (k x : Tape l) : Prop := atStart k x → allZero x

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def step_checkZero (w : List (Fin 16)) : M_checkZero.final (run M_checkZero M_checkZero.start w) = (fun x y => !x || y) (M_atStart.final (run M_atStart M_atStart.start (w.map ra_checkZero))) (M_allZero.final (run M_allZero M_allZero.start (w.map rb_checkZero))) := combine M_atStart M_allZero M_checkZero R_checkZero ra_checkZero rb_checkZero (fun x y => !x || y) qa_checkZero qb_checkZero qc_checkZero (by decide +kernel) (by intro q; fin_cases q <;> decide +kernel) (by intro q; fin_cases q <;> decide +kernel) w

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkZero_spec {l : ℕ} (k x : Tape l) : accepts M_checkZero (word (fun pos => (Fin.ofNat 16 (1 * (k pos).val + 4 * (x pos).val)))) ↔ checkZero k x := by
  have hr0 : ∀ (k : Digit) (x : Digit), ra_checkZero ((Fin.ofNat 16 (1 * (k).val + 4 * (x).val))) = (Fin.ofNat 16 (1 * (k).val + 4 * (x).val)) := by decide +kernel
  have hr1 : ∀ (k : Digit) (x : Digit), rb_checkZero ((Fin.ofNat 16 (1 * (k).val + 4 * (x).val))) = (Fin.ofNat 4 (1 * (x).val)) := by decide +kernel
  unfold accepts
  rw [step_checkZero]
  simp only [map_word,hr0,hr1]
  change _ ↔ _
  simp only [checkZero, boolImp]
  exact imp_congr (atStart_spec k x) Iff.rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkZero_all {l : ℕ} (k x : Tape l) : checkZero k x := (checkZero_spec k x).1 (by unfold accepts; exact (by decide +kernel : ∀ q, M_checkZero.final q = true) _)
def M_checkDelSingle : Machine (Fin 64) (Fin 1) where
  start := 0
  next _q a := Fin.ofNat _ (packed (0) 1 a.val)
  final q := (1 : Nat).testBit q.val

private def R_checkDelSingle : Machine (Fin 64) (Fin 9) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x7777777777777777445444554444444446454444464544442322212223122110,0x7777777777777777445444554444444445454444454544442222212222122111,0x7777777777777777444444444444444444444444444444442222222222222222,0x7777777777777777445444544444444448444444484444442222232222122312,0x7777777777777777777777777777777777777777777777774444444444444444,0x7777777777777777777777777777777777777777777777774555455545554555,0x7777777777777777777777777777777777777777777777774645464546454645,0x7777777777777777777777777777777777777777777777777777777777777777,0x7777777777777777777777777777777777777777777777774854485448544854] : Array Nat).getD (q).val 0) 4 a.val)
  final q := (0 : Nat).testBit q.val

private def qc_checkDelSingle (_q : Fin 9) : Fin 1 := Fin.ofNat _ (0)

private def qa_checkDelSingle (q : Fin 9) : Fin 7 := Fin.ofNat _ ((#[0,1,2,3,2,4,5,2,6] : Array Nat).getD (q).val 0)

private def qb_checkDelSingle (q : Fin 9) : Fin 3 := Fin.ofNat _ ((#[0,0,0,0,1,1,1,2,1] : Array Nat).getD (q).val 0)

private def ra_checkDelSingle : Fin 64 → Fin 64 := fun x => Fin.ofNat _ (packed 0xffef7cefae78df6d74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040 6 x.val)

private def rb_checkDelSingle : Fin 64 → Fin 4 := fun x => Fin.ofNat _ (packed 0xffffffffaaaaaaaa5555555500000000 2 x.val)

def checkDelSingle {l : ℕ} (k x i : Tape l) : Prop := rembit k x i → one i

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def step_checkDelSingle (w : List (Fin 64)) : M_checkDelSingle.final (run M_checkDelSingle M_checkDelSingle.start w) = (fun x y => !x || y) (M_rembit.final (run M_rembit M_rembit.start (w.map ra_checkDelSingle))) (M_one.final (run M_one M_one.start (w.map rb_checkDelSingle))) := combine M_rembit M_one M_checkDelSingle R_checkDelSingle ra_checkDelSingle rb_checkDelSingle (fun x y => !x || y) qa_checkDelSingle qb_checkDelSingle qc_checkDelSingle (by decide +kernel) (by intro q; fin_cases q <;> decide +kernel) (by intro q; fin_cases q <;> decide +kernel) w

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkDelSingle_spec {l : ℕ} (k x i : Tape l) : accepts M_checkDelSingle (word (fun pos => (Fin.ofNat 64 (1 * (k pos).val + 4 * (x pos).val + 16 * (i pos).val)))) ↔ checkDelSingle k x i := by
  have hr0 : ∀ (k : Digit) (x : Digit) (i : Digit), ra_checkDelSingle ((Fin.ofNat 64 (1 * (k).val + 4 * (x).val + 16 * (i).val))) = (Fin.ofNat 64 (1 * (k).val + 4 * (x).val + 16 * (i).val)) := by decide +kernel
  have hr1 : ∀ (k : Digit) (x : Digit) (i : Digit), rb_checkDelSingle ((Fin.ofNat 64 (1 * (k).val + 4 * (x).val + 16 * (i).val))) = (Fin.ofNat 4 (1 * (i).val)) := by decide +kernel
  unfold accepts
  rw [step_checkDelSingle]
  simp only [map_word,hr0,hr1]
  change _ ↔ _
  simp only [checkDelSingle, boolImp]
  exact imp_congr (rembit_spec k x i) Iff.rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkDelSingle_all {l : ℕ} (k x i : Tape l) : checkDelSingle k x i := (checkDelSingle_spec k x i).1 (by unfold accepts; exact (by decide +kernel : ∀ q, M_checkDelSingle.final q = true) _)
def M_checkAddSingle : Machine (Fin 64) (Fin 1) where
  start := 0
  next _q a := Fin.ofNat _ (packed (0) 1 a.val)
  final q := (1 : Nat).testBit q.val

private def R_checkAddSingle : Machine (Fin 64) (Fin 9) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x8888888888888888555555555545557555555564555555541022103110121011,0x8888888888888888555555555555555555555555555555551111111111111111,0x8888888888888888555555555455545555555545555555451222121211221112,0x8888888888888888555555555755575555555555555555551312131211121112,0x8888888888888888888888888888888888888888888888885444545455445554,0x8888888888888888888888888888888888888888888888885555555555555555,0x8888888888888888888888888888888888888888888888885645565555455555,0x8888888888888888888888888888888888888888888888885754575455545554,0x8888888888888888888888888888888888888888888888888888888888888888] : Array Nat).getD (q).val 0) 4 a.val)
  final q := (0 : Nat).testBit q.val

private def qc_checkAddSingle (_q : Fin 9) : Fin 1 := Fin.ofNat _ (0)

private def qa_checkAddSingle (q : Fin 9) : Fin 7 := Fin.ofNat _ ((#[0,1,2,3,4,1,5,6,1] : Array Nat).getD (q).val 0)

private def qb_checkAddSingle (q : Fin 9) : Fin 3 := Fin.ofNat _ ((#[0,0,0,0,1,1,1,1,2] : Array Nat).getD (q).val 0)

private def ra_checkAddSingle : Fin 64 → Fin 64 := fun x => Fin.ofNat _ (packed 0xffef7cefae78df6d74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040 6 x.val)

private def rb_checkAddSingle : Fin 64 → Fin 4 := fun x => Fin.ofNat _ (packed 0xffffffffaaaaaaaa5555555500000000 2 x.val)

def checkAddSingle {l : ℕ} (k u i : Tape l) : Prop := liftbit k u i → one i

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def step_checkAddSingle (w : List (Fin 64)) : M_checkAddSingle.final (run M_checkAddSingle M_checkAddSingle.start w) = (fun x y => !x || y) (M_liftbit.final (run M_liftbit M_liftbit.start (w.map ra_checkAddSingle))) (M_one.final (run M_one M_one.start (w.map rb_checkAddSingle))) := combine M_liftbit M_one M_checkAddSingle R_checkAddSingle ra_checkAddSingle rb_checkAddSingle (fun x y => !x || y) qa_checkAddSingle qb_checkAddSingle qc_checkAddSingle (by decide +kernel) (by intro q; fin_cases q <;> decide +kernel) (by intro q; fin_cases q <;> decide +kernel) w

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkAddSingle_spec {l : ℕ} (k u i : Tape l) : accepts M_checkAddSingle (word (fun pos => (Fin.ofNat 64 (1 * (k pos).val + 4 * (u pos).val + 16 * (i pos).val)))) ↔ checkAddSingle k u i := by
  have hr0 : ∀ (k : Digit) (u : Digit) (i : Digit), ra_checkAddSingle ((Fin.ofNat 64 (1 * (k).val + 4 * (u).val + 16 * (i).val))) = (Fin.ofNat 64 (1 * (k).val + 4 * (u).val + 16 * (i).val)) := by decide +kernel
  have hr1 : ∀ (k : Digit) (u : Digit) (i : Digit), rb_checkAddSingle ((Fin.ofNat 64 (1 * (k).val + 4 * (u).val + 16 * (i).val))) = (Fin.ofNat 4 (1 * (i).val)) := by decide +kernel
  unfold accepts
  rw [step_checkAddSingle]
  simp only [map_word,hr0,hr1]
  change _ ↔ _
  simp only [checkAddSingle, boolImp]
  exact imp_congr (liftbit_spec k u i) Iff.rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkAddSingle_all {l : ℕ} (k u i : Tape l) : checkAddSingle k u i := (checkAddSingle_spec k u i).1 (by unfold accepts; exact (by decide +kernel : ∀ q, M_checkAddSingle.final q = true) _)
end Karttunen.Cert

-- DigitOrder
namespace Karttunen.Cert
open Karttunen.Automata

def value {l : ℕ} (x : Tape l) : ℕ := ∑ j, 4^j.val * (x j).val

def trim {l : ℕ} (x : Fin (l+1) → α) : Fin l → α := fun j => x j.castSucc

theorem word_succ {l : ℕ} (f : Fin (l+1) → α) :
    word f = word (trim f) ++ [f (Fin.last l)] := by
  simp [word, trim, List.finRange_succ_last,List.map_map,Function.comp_def]

theorem value_succ {l : ℕ} (x : Tape (l+1)) :
    value x = value (trim x) + 4^l * (x (Fin.last l)).val := by
  rw [value,Fin.sum_univ_castSucc]
  rfl

theorem value_lt {l : ℕ} (x : Tape l) : value x < 4^l := by
  induction l with
  | zero => simp [value]
  | succ l ih =>
    rw [value_succ,pow_succ]
    have hl := ih (trim x)
    have hh := (x (Fin.last l)).isLt
    nlinarith only [hl, Nat.mul_le_mul_left (4^l) (show (x (Fin.last l)).val ≤ 3 by omega)]

theorem value_inj {l : ℕ} {x y : Tape l} (h : value x = value y) : x = y := by
  induction l with
  | zero => exact Subsingleton.elim _ _
  | succ l ih =>
    rw [value_succ,value_succ] at h
    have ha := value_lt (trim x)
    have hb := value_lt (trim y)
    have dig : (x (Fin.last l)).val = (y (Fin.last l)).val := by
      by_contra! hd
      rcases lt_or_gt_of_ne hd with h'|h'
      · have := Nat.mul_le_mul_left (4^l) (Nat.succ_le_of_lt h')
        rw [Nat.mul_succ] at this
        omega
      · have := Nat.mul_le_mul_left (4^l) (Nat.succ_le_of_lt h')
        rw [Nat.mul_succ] at this
        omega
    rw [dig] at h
    have he : trim x = trim y := ih (Nat.add_right_cancel h)
    funext i
    exact Fin.lastCases (Fin.ext dig) (fun j => congrFun he j) i

private def pairCode (x y : Digit) : Fin 16 := Fin.ofNat _ (1*x.val+4*y.val)

def lt_value {l : ℕ} (x y : Tape l) : lt x y ↔ value x < value y := by
  induction l with
  | zero => simp [lt,word,value,accepts,run]; decide
  | succ l ih =>
    have transition : ∀ q a b, M_lt.final (M_lt.next q (pairCode a b)) = true ↔
      a<b ∨ a=b ∧ M_lt.final q = true := by decide +kernel
    change M_lt.final (run _ _ (word (fun i => pairCode (x i) (y i)))) = true ↔ _
    rw [word_succ,run_fold]
    simp only [run,transition]
    change _ ∨ _ ∧ lt (trim x) (trim y) ↔ _
    rw [ih,value_succ,value_succ]
    have hx := value_lt (trim x)
    have hy := value_lt (trim y)
    rcases lt_trichotomy (x (Fin.last l)).val (y (Fin.last l)).val with h|h|h
    · have h₁ := Nat.mul_le_mul_left (4^l) (Nat.succ_le_of_lt h)
      rw [Nat.mul_succ] at h₁
      exact iff_of_true (Or.inl h) (by omega)
    · have he := Fin.ext h
      simp [he]
    · have h₁ := Nat.mul_le_mul_left (4^l) (Nat.succ_le_of_lt h)
      rw [Nat.mul_succ] at h₁
      constructor
      · rintro (hf|⟨he,_⟩)
        · exact False.elim ((not_lt_of_ge (le_of_lt h)) hf)
        · exact False.elim ((Nat.ne_of_gt h) (congrArg Fin.val he))
      · omega

def ge_value {l : ℕ} (x y : Tape l) : ge x y ↔ value y ≤ value x := by
  have e : ge x y ↔ ¬ lt x y := by
    unfold ge lt accepts
    have hrun := sync M_ge M_lt id id (by decide +kernel) (by decide +kernel)
      (word (fun i => pairCode (x i) (y i)))
    simp only [id_eq,List.map_id_fun] at hrun
    change M_ge.final (run M_ge M_ge.start (word (fun i => pairCode (x i) (y i)))) = true ↔ _
    rw [hrun]
    exact (by decide +kernel : ∀ q, M_ge.final q = true ↔ ¬ M_lt.final q = true) _
  rw [e,lt_value,not_lt]

end Karttunen.Cert

-- DigitBits
namespace Karttunen.Cert
open Karttunen.Automata

def readDigits (l n : ℕ) : Tape l := fun i => Fin.ofNat 4 (n / 4^i.val)

theorem read_value (l n : ℕ) : value (readDigits l n) = n % 4^l := by
  induction l with
  | zero => simp [value, Nat.mod_one]
  | succ l ih =>
    rw [value_succ, Nat.mod_pow_succ]
    exact congrArg (fun v => v+_) ih

theorem read_own {l : ℕ} (x : Tape l) : readDigits l (value x) = x :=
  value_inj (by rw [read_value, Nat.mod_eq_of_lt (value_lt x)])

theorem value_digit {l : ℕ} (x : Tape l) (i : Fin l) (b : Fin 2) :
    (x i).val.testBit b.val = (value x).testBit (2*i.val + b.val) := by
  have h := congrFun (read_own x) i
  rw [←h]
  change ((value x / 4^i.val) % (2^2)).testBit b.val = _
  rw [show (4:ℕ)^i.val = 2^(2*i.val) by rw [pow_mul]; rfl]
  rw [←Nat.shiftRight_eq_div_pow,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  simp [b.isLt]

def test_high {l : ℕ} (x : Tape l) {j : ℕ} (h : 2*l ≤ j) :
    (value x).testBit j = false := by
  apply Nat.testBit_lt_two_pow
  have eq : (4:ℕ)^l=2^(2*l) := by rw [pow_mul]; rfl
  exact (value_lt x).trans_le (eq ▸ Nat.pow_le_pow_right (by decide +kernel) h)

theorem word_all {l : ℕ} {M : Machine α σ} (g : Fin l → α) (P : α → Prop)
    (hm : M.final M.start = true)
    (he : ∀ q a, M.final (M.next q a) = true ↔ M.final q = true ∧ P a) :
    accepts M (word g) ↔ ∀ i, P (g i) := by
  induction l with
  | zero => simp [accepts,word,run,hm]
  | succ l ih =>
    unfold accepts
    rw [word_succ,run_fold]
    simp only [run,he]
    change accepts M (word (trim g)) ∧ _ ↔ _
    rw [ih]
    exact ⟨fun h i => Fin.lastCases h.2 h.1 i,fun h => ⟨fun j => h j.castSucc,h _⟩⟩

def packed2 (x y : Digit) : Fin 16 := Fin.ofNat 16 (1*x.val + 4*y.val)

def word_pair {l : ℕ} {M : Machine (Fin 16) σ} (x y : Tape l)
    (P : Digit → Digit → Prop) (hm : M.final M.start = true)
    (he : ∀ q a b, M.final (M.next q (packed2 a b)) = true ↔
      M.final q = true ∧ P a b) :
    accepts M (word fun i => packed2 (x i) (y i)) ↔ ∀ i,P (x i) (y i) := by
  let lo (s : Fin 16) := Fin.ofNat 4 s.val
  let hi (s : Fin 16) := Fin.ofNat 4 (s.val/4)
  have eq : ∀ s, packed2 (lo s) (hi s) = s := by decide +kernel
  have proj : ∀ a b, lo (packed2 a b) = a ∧ hi (packed2 a b) = b := by decide +kernel
  have h := word_all (M:=M) (fun i => packed2 (x i) (y i)) (fun s => P (lo s) (hi s))
    hm (fun q a => by simpa only [eq] using he q (lo a) (hi a))
  simpa only [fun a b => (proj a b).1, fun a b => (proj a b).2] using h

def sub_bits {l : ℕ} (x y : Tape l) :
    sub x y ↔ ∀ j, (value x).testBit j = true → (value y).testBit j = true := by
  have h := word_pair (M:=M_sub) x y
    (fun a b => ∀ t : Fin 2, a.val.testBit t.val = true → b.val.testBit t.val = true)
    (by decide +kernel) (by decide +kernel)
  change accepts M_sub (word fun i => packed2 (x i) (y i)) ↔ _
  rw [h]
  constructor
  · intro h j hx
    have hj : j/2<l := by by_contra! hf; rw [test_high x (by omega)] at hx; contradiction
    have h' := h ⟨j/2,hj⟩ ⟨j%2,by omega⟩
    rw [value_digit,value_digit] at h'
    simp only [show 2*(j/2)+j%2=j by omega] at h'
    exact h' hx
  · intro h i t
    rw [value_digit,value_digit]
    apply h

def disjoint_bits {l : ℕ} (x y : Tape l) : disjoint x y ↔
    ∀ j, ¬ ((value x).testBit j = true ∧ (value y).testBit j = true) := by
  have h := word_pair (M:=M_disjoint) x y
    (fun a b => ∀ t : Fin 2, ¬(a.val.testBit t.val = true ∧ b.val.testBit t.val = true))
    (by decide +kernel) (by decide +kernel)
  change accepts M_disjoint (word fun i => packed2 (x i) (y i)) ↔ _
  rw [h]
  constructor
  · rintro h j ⟨hx,hy⟩
    have hj : j/2<l := by by_contra! hf; rw [test_high x (by omega)] at hx; contradiction
    have h' := h ⟨j/2,hj⟩ ⟨j%2,by omega⟩
    rw [value_digit,value_digit] at h'
    apply h'
    simpa only [show 2*(j/2)+j%2=j by omega] using And.intro hx hy
  · intro h i t
    rw [value_digit,value_digit]
    apply h

end Karttunen.Cert

-- Single
namespace Karttunen.Cert
open Karttunen.Automata

private def singleState {l : ℕ} (x : Tape l) := run M_one M_one.start (word x)

private theorem state_succ {l : ℕ} (x : Tape (l+1)) :
    singleState x = M_one.next (singleState (trim x)) (x (Fin.last l)) := by
  rw [singleState,word_succ,run_fold]; rfl

private def one_state {l : ℕ} (x : Tape l) : one x ↔ singleState x = 1 := by
  have hf : ∀ s, M_one.final s = true ↔ s=1 := by decide +kernel
  change M_one.final (run _ _ _) = true ↔ _
  have e : (fun pos => Fin.ofNat 4 (1*(x pos).val)) = x := by funext i; simp
  rw [e,hf]
  rfl

private def statelit : ∀ a d, M_one.next a d = 1 ↔
    (a=1 ∧ d=0) ∨ (a=0 ∧ (d=1 ∨ d=2)) := by decide +kernel

private def zero_state {l : ℕ} (x : Tape l) : singleState x = 0 ↔ value x = 0 := by
  induction l with
  | zero => simp [singleState,word,value,run]; decide
  | succ l ih =>
    have h0 : ∀ s d, M_one.next s d = 0 ↔ s=0 ∧ d=0 := by decide +kernel
    rw [state_succ,h0,ih,value_succ]
    simp

theorem one_power {l : ℕ} (x : Tape l) (h : one x) : ∃ j<2*l, value x=2^j := by
  induction l with
  | zero => have hn := (one_state _).1 h; simp [singleState,word,run,M_one] at hn
  | succ l ih =>
    have hn := (one_state _).1 h
    rw [state_succ,statelit] at hn
    rw [value_succ]
    rcases hn with ⟨h₁,hd⟩|⟨h₀,h₁|h₂⟩
    · obtain ⟨j,hj,he⟩ := ih _ ((one_state _).2 h₁)
      exact ⟨j,by omega,by simp [hd,he]⟩
    · refine ⟨2*l,by omega,?_⟩
      rw [(zero_state _).1 h₀,h₁,pow_mul]; simp
    · refine ⟨2*l+1,by omega,?_⟩
      rw [(zero_state _).1 h₀,h₂,pow_succ,pow_mul]; simp

theorem value_zero {l : ℕ} : value (fun _ : Fin l => (0:Digit)) = 0 := by simp [value]

theorem one_exists (l j : ℕ) (hj : j<2*l) : ∃ x : Tape l, one x ∧ value x=2^j := by
  induction l with
  | zero => omega
  | succ l ih =>
    by_cases h:j<2*l
    · obtain ⟨x,hx,he⟩ := ih h
      let t : Tape (l+1) := Fin.snoc x 0
      have et : trim t = x := by funext i; simp [t,trim]
      have el : t (Fin.last l) = 0 := by simp [t]
      exact ⟨t,(one_state _).2 (by rw [state_succ,statelit,et,el];exact Or.inl ⟨(one_state _).1 hx,rfl⟩),
        by rw [value_succ,et,el,he]; simp⟩
    · have he : j=2*l ∨ j=2*l+1 := by omega
      let x : Tape l := fun _ => 0
      let d : Digit := if j=2*l then 1 else 2
      let t : Tape (l+1) := Fin.snoc x d
      have et : trim t = x := by funext i; simp [t,trim]
      have el : t (Fin.last l) = d := by simp [t]
      refine ⟨t,(one_state _).2 ?_,?_⟩
      · rw [state_succ,statelit,et,el]
        exact Or.inr ⟨(zero_state _).2 value_zero, by by_cases hj:j=2*l <;> simp [d,hj]⟩
      · rw [value_succ,et,el,show value x=0 from value_zero]
        rcases he with rfl|rfl
        · rw [pow_mul];simp [d]
        · rw [pow_succ,pow_mul];simp [d]

end Karttunen.Cert

-- Arithmetic
namespace Karttunen
open Finset OMA.S_oeis_a303769
noncomputable def sqval (S : Finset ℕ) : ℕ := ∏ i ∈ S, Nat.nth Nat.Prime i
def mask (S : Finset ℕ) : ℕ := ∑ i ∈ S, 2^i
theorem p_injective : Function.Injective (Nat.nth Nat.Prime) :=
  (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective
theorem positive (S : Finset ℕ) : 0<sqval S := Finset.prod_pos (fun i _ => (Nat.prime_nth_prime i).pos)

theorem a048675_sqval (S : Finset ℕ) : a048675 (sqval S) = mask S := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [sqval,mask,a048675]
  | insert i S hi ih =>
    have e : sqval (insert i S) = Nat.nth Nat.Prime i * sqval S := by simp [sqval,hi]
    rw [e,mask,Finset.sum_insert hi,←show mask S = ∑ i ∈ S, 2^i from rfl,← ih]
    simp only [a048675, Nat.factorization_mul (Nat.prime_nth_prime i).ne_zero (positive S).ne',
      Finsupp.sum_add_index' (h := fun p e : ℕ => e*2^Nat.primeCounting' p)
        (fun _ => zero_mul _) (fun _ _ _ => add_mul ..),
      (Nat.prime_nth_prime i).factorization,Finsupp.sum_single_index (h := fun p e : ℕ => e*2^Nat.primeCounting' p) (zero_mul _),
      one_mul,Nat.primeCounting'_nth_eq]

theorem factor_set (S : Finset ℕ) : (sqval S).primeFactors = S.image (Nat.nth Nat.Prime) := by
  rw [show sqval S = ∏ p ∈ S.image (Nat.nth Nat.Prime), p by
    rw [Finset.prod_image p_injective.injOn]; rfl]
  apply Nat.primeFactors_prod
  intro p hp
  obtain ⟨i,_,rfl⟩ := mem_image.mp hp
  exact Nat.prime_nth_prime i

theorem squarefree (S : Finset ℕ) : Squarefree (sqval S) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro i _ j _ hij
    exact Nat.coprime_iff_isRelPrime.mp (((Nat.prime_nth_prime i).coprime_iff_not_dvd).mpr (fun h =>
      hij (p_injective (((Nat.prime_dvd_prime_iff_eq (Nat.prime_nth_prime i) (Nat.prime_nth_prime j)).mp h)))))
  · intro i _; exact (Nat.prime_nth_prime i).squarefree

theorem divisor_iff {d : ℕ} (S : Finset ℕ) : d ∣ sqval S ↔ ∃ U ⊆ S, d = sqval U := by
  classical
  constructor
  · intro hd
    let U := d.primeFactors.image Nat.primeCounting'
    have hset := Nat.primeFactors_mono hd (positive S).ne'
    rw [factor_set] at hset
    have inv (p) (hp : p∈d.primeFactors) : Nat.nth Nat.Prime (Nat.primeCounting' p) = p :=
      Nat.nth_count (Nat.mem_primeFactors.mp hp).1
    refine ⟨U,?_,?_⟩
    · intro i hi
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp (hset hp)
      simpa using hj
    · unfold sqval U
      rw [Finset.prod_image (show Set.InjOn Nat.primeCounting' (↑d.primeFactors) by
        intro x hx y hy h; rw [← inv x hx,← inv y hy,h])]
      simpa only [Finset.prod_congr rfl inv] using (Nat.prod_primeFactors_of_squarefree (Squarefree.squarefree_of_dvd hd (squarefree S))).symm
  · rintro ⟨U,hU,rfl⟩; exact Finset.prod_dvd_prod_of_subset U S _ hU

end Karttunen

namespace Karttunen
open Finset
theorem sqval_mono {S T : Finset ℕ} (h : S⊆T) : sqval S ≤ sqval T :=
  Nat.le_of_dvd (positive T) (Finset.prod_dvd_prod_of_subset _ _ _ h)
theorem sqval_inj : Function.Injective sqval := by
  intro S T e
  have h := congrArg Nat.primeFactors e
  simpa only [factor_set,Finset.image_injective p_injective |>.eq_iff] using h

theorem larger_divisor_deletes_one {S U : Finset ℕ} {i : ℕ} (hi : i∈S)
    (sub : U ⊆ S) (ne : U ≠ S)
    (large : sqval (S.erase i) < sqval U)
    (uniqueLow : ∀ j ∈ S, ∀ k ∈ S, j < i → k < i → j = k) :
    ∃ j ∈ S, j < i ∧ U = S.erase j := by
  classical
  have complement : sqval (S\U)*sqval U = sqval S := Finset.prod_sdiff sub
  have single : Nat.nth Nat.Prime i * sqval (S.erase i) = sqval S := by
    symm; exact (Finset.mul_prod_erase S (Nat.nth Nat.Prime) hi).symm
  have small : sqval (S\U) < Nat.nth Nat.Prime i := by
    by_contra! h
    have h' := Nat.mul_le_mul_right (sqval U) h
    have h'' := Nat.mul_lt_mul_of_pos_left large (Nat.prime_nth_prime i).pos
    omega
  have low (j) (hj : j∈S\U) : j < i := by
    have H : {j} ⊆ S\U := Finset.singleton_subset_iff.mpr hj
    have LE := sqval_mono H
    simp [sqval] at LE
    exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).lt_iff_lt.mp (lt_of_le_of_lt LE small)
  obtain ⟨j,hj⟩ : (S\U).Nonempty := by
    rw [Finset.sdiff_nonempty]; intro rev; exact ne (Finset.Subset.antisymm sub rev)
  have jm := (Finset.mem_sdiff.mp hj).1
  refine ⟨j,jm,low j hj,?_⟩
  ext u
  rw [Finset.mem_erase]
  constructor
  · intro hu; exact ⟨fun eq => (Finset.mem_sdiff.mp hj).2 (eq ▸ hu),sub hu⟩
  · rintro ⟨neq,hu⟩
    by_contra miss
    have inDiff := Finset.mem_sdiff.mpr ⟨hu,miss⟩
    exact neq (uniqueLow u hu j jm (low u inDiff) (low j hj))
end Karttunen

-- Moves
namespace Karttunen
open Finset OMA.S_oeis_a303769
def bits (x : ℕ) : Finset ℕ := x.bitIndices.toFinset
@[simp] theorem mask_bits (x : ℕ) : mask (bits x) = x := by
  rw [mask,bits,List.sum_toFinset _ Nat.bitIndices_nodup,Nat.sum_map_two_pow_bitIndices]
@[simp] theorem bits_mask (S : Finset ℕ) : bits (mask S) = S := by
  let l := S.sort (· ≤ ·)
  have hl : l.SortedLT := (S.sortedLT_sort)
  have he : l.toFinset = S := by simp [l]
  have hz : mask S = (l.map (fun i => 2^i)).sum := by
    rw [← List.sum_toFinset _ hl.pairwise.nodup,he];rfl
  rw [hz,bits,Nat.bitIndices_sum_map_two_pow hl,he]
theorem mask_inj : Function.Injective mask := fun a b e => by simpa using congrArg bits e
@[simp] theorem test_mask (S : Finset ℕ) (i : ℕ) : (mask S).testBit i = true ↔ i∈S := by
  have e : i ∈ bits (mask S) ↔ i∈S := by rw [bits_mask]
  simpa only [bits,List.mem_toFinset,Nat.mem_bitIndices] using e
theorem mask_erase {i : ℕ} {S : Finset ℕ} (hi : i ∈ S) :
    mask (S.erase i) = mask S - 2^i := by
  have h := Finset.sum_erase_add S (fun j => 2^j) hi
  unfold mask
  omega
theorem mask_insert {i : ℕ} {S : Finset ℕ} (hi : i ∉ S) :
    mask (insert i S) = mask S + 2^i := by simp [mask,hi,add_comm]
theorem index_bound {S : Finset ℕ} {i : ℕ} (hi : i∈S) : i ≤ mask S := by
  exact Nat.lt_two_pow_self.le.trans (Nat.ge_two_pow_of_testBit ((test_mask S i).mpr hi))

theorem histA_mem (n : ℕ) (y : ℕ) : y∈histA n ↔ ∃ j≤n, a303769 j=y := by
  induction n with
  | zero => simp [histA,a303769,eq_comm]
  | succ n ih =>
    change y∈stepA (histA n)::histA n ↔ _
    have e : a303769 (n+1)=stepA (histA n) := rfl
    rw [List.mem_cons,ih,←e]
    constructor
    · rintro (rfl|⟨j,hj,rfl⟩)
      · exact ⟨n+1,le_rfl,rfl⟩
      · exact ⟨j,by omega,rfl⟩
    · rintro ⟨j,hj,rfl⟩
      by_cases h : j=n+1
      · simp [h]
      · exact Or.inr ⟨j,by omega,rfl⟩

abbrev Down (S : Finset ℕ) (l : List ℕ) : Finset ℕ :=
  (S.image (fun i => mask (S.erase i))).filter (fun y => y∉l)
theorem stepA_formula (l : List ℕ) {S : Finset ℕ} (he : l.headD 0=mask S) :
    stepA l = if h : (Down S l).Nonempty then (Down S l).max' h else
      sInf {y | ∃ j : ℕ, j∉S ∧ y=mask (insert j S) ∧ y∉l} := by
  classical
  have inds : ((range (mask S+1)).filter (fun j => (mask S).testBit j=true))=S := by
    ext i; simp only [mem_filter,mem_range,test_mask,and_iff_right_iff_imp]
    exact fun h => Nat.lt_succ_of_le (index_bound h)
  have imageEq : (S.image (fun j => mask S-2^j)) = S.image (fun j => mask (S.erase j)) :=
    Finset.image_congr (fun j hj => (mask_erase hj).symm)
  have setEq : {y | ∃ j : ℕ, (mask S).testBit j=false ∧ y=mask S+2^j ∧ y∉l} =
      {y | ∃ j : ℕ, j∉S ∧ y=mask (insert j S) ∧ y∉l} := by
    ext y
    constructor
    · rintro ⟨j,hj,hy,hl⟩
      have nj : j∉S := fun H => by simpa [hj] using (test_mask S j).mpr H
      exact ⟨j,nj,by simpa [mask_insert nj] using hy,hl⟩
    · rintro ⟨j,hj,hy,hl⟩
      exact ⟨j,by simpa [Bool.eq_false_iff,test_mask] using hj,by simpa [mask_insert hj] using hy,hl⟩
  unfold stepA
  simp only [he,inds,imageEq,setEq,Down]

/-- There is always a fresh bit to add above all masks in a finite history. -/
theorem fresh_insert (S : Finset ℕ) (l : List ℕ) :
    ∃ j, j∉S ∧ mask (insert j S)∉l := by
  let j := l.sum+mask S+1
  have big : mask S < j := by dsimp [j];omega
  have hj : j∉S := fun h => big.not_ge (index_bound h)
  refine ⟨j,hj,?_⟩
  intro h
  have bound := List.single_le_sum (fun u (_ : u∈l) => Nat.zero_le u) _ h
  rw [mask_insert hj] at bound
  have := Nat.lt_two_pow_self (n:=j)
  dsimp [j] at *
  omega

end Karttunen

-- Interpret
namespace Karttunen.Cert
open Karttunen.Automata

def support {l : ℕ} (x : Tape l) := Karttunen.bits (value x)
@[simp] theorem support_mem {l : ℕ} {x : Tape l} {j : ℕ} :
    j∈support x ↔ (value x).testBit j = true := by simp [support, Karttunen.bits,Nat.mem_bitIndices]
@[simp] theorem mask_support {l : ℕ} (x : Tape l) : Karttunen.mask (support x) = value x :=
  Karttunen.mask_bits _
theorem support_inj {l : ℕ} {x y : Tape l} (h : support x=support y) : x=y := by
  apply value_inj
  simpa only [mask_support] using congrArg Karttunen.mask h

theorem sub_support {l : ℕ} (x y : Tape l) : sub x y ↔ support x ⊆ support y := by
  rw [sub_bits]
  change _ ↔ ∀ ⦃j⦄, j∈support x → j∈support y
  simp only [support_mem]
theorem disjoint_support {l : ℕ} (x y : Tape l) : disjoint x y ↔ Disjoint (support x) (support y) := by
  rw [disjoint_bits,Finset.disjoint_left]
  simp only [support_mem,not_and]

theorem support_bound {l : ℕ} {x : Tape l} {j : ℕ} (hj : j∈support x) : j<2*l := by
  by_contra! hf
  have hz := support_mem.1 hj
  rw [test_high x hf] at hz
  contradiction

theorem single_support {l j : ℕ} {x : Tape l} (h : value x=2^j) : support x={j} := by
  unfold support
  rw [h,←show Karttunen.mask {j} = 2^j by simp [Karttunen.mask],Karttunen.bits_mask]

def tapeOr {l : ℕ} (x y : Tape l) : Tape l :=
  fun j => Fin.ofNat 4 ((x j).val ||| (y j).val)
def tapeDiff {l : ℕ} (x y : Tape l) : Tape l :=
  fun j => Fin.ofNat 4 ((x j).val &&& (3-(y j).val))

private theorem bits_op {l : ℕ} (x y : Tape l) (f : Digit → Digit → Digit)
    (p : Bool → Bool → Bool) (hp : p false false = false)
    (hf : ∀ (a b : Digit) (r : Fin 2), (f a b).val.testBit r.val =
      p (a.val.testBit r.val) (b.val.testBit r.val)) (j : ℕ) :
    (value (fun i => f (x i) (y i))).testBit j = p ((value x).testBit j) ((value y).testBit j) := by
  by_cases hj : j/2<l
  · have h := hf (x ⟨j/2,hj⟩) (y ⟨j/2,hj⟩) ⟨j%2,by omega⟩
    have hz := value_digit (fun i => f (x i) (y i)) ⟨j/2,hj⟩ ⟨j%2,by omega⟩
    have hx := value_digit x ⟨j/2,hj⟩ ⟨j%2,by omega⟩
    have hy := value_digit y ⟨j/2,hj⟩ ⟨j%2,by omega⟩
    simpa only [show 2*(j/2)+j%2=j by omega] using hz.symm.trans (h.trans (congrArg₂ p hx hy))
  · have hhi : 2*l≤j := by omega
    rw [test_high _ hhi,test_high x hhi,test_high y hhi,hp]

@[simp] theorem support_or {l : ℕ} (x y : Tape l) : support (tapeOr x y)=support x ∪ support y := by
  ext j
  simp only [support_mem,Finset.mem_union]
  have h := bits_op x y (fun a b => Fin.ofNat 4 (a.val ||| b.val)) (· || ·) rfl (by decide +kernel) j
  change (value (tapeOr x y)).testBit j = _ at h
  rw [h]
  simp

@[simp] theorem support_diff {l : ℕ} (x y : Tape l) : support (tapeDiff x y)=support x \ support y := by
  ext j
  simp only [support_mem,Finset.mem_sdiff]
  have h := bits_op x y (fun a b => Fin.ofNat 4 (a.val &&& (3-b.val))) (fun a b => a && !b) rfl (by decide +kernel) j
  change (value (tapeDiff x y)).testBit j = _ at h
  rw [h]
  simp

theorem exists_subtape {l : ℕ} {x : Tape l} {U : Finset ℕ} (hU : U ⊆ support x) :
    ∃ y : Tape l, support y=U := by
  let n := Karttunen.mask U
  have hn : n < 4^l := by
    have e : Karttunen.mask U ≤ Karttunen.mask (support x) :=
      Finset.sum_le_sum_of_subset_of_nonneg hU (by simp)
    exact lt_of_le_of_lt (by simpa [n] using e) (value_lt x)
  refine ⟨readDigits l n,?_⟩
  unfold support
  rw [read_value,Nat.mod_eq_of_lt hn,Karttunen.bits_mask]

end Karttunen.Cert

-- RulesA
namespace Karttunen.Cert
open Karttunen.Automata

def eq_value {l : ℕ} (x y : Tape l) : eq x y ↔ x=y := by
  let pair (a b : Digit) := Fin.ofNat 16 (1*a.val+4*b.val)
  have he : ∀ q a b, M_eq.final (M_eq.next q (pair a b)) = true ↔
    M_eq.final q=true ∧ a=b := by decide +kernel
  have hz : M_eq.final M_eq.start = true := rfl
  have h := word_pair x y (fun a b:Digit => a=b) hz he
  change accepts M_eq (word fun i => pair (x i) (y i)) ↔ _
  exact h.trans ⟨fun h => funext h,fun h _ => congrFun h _⟩

theorem unique_key {l : ℕ} {k j x : Tape l} (hp : block k x) (hq : block j x) : k=j :=
  (eq_value k j).1 (checkDisjoint_all k j x (And.intro hp hq))

theorem earlier_iff {l : ℕ} (k x y : Tape l) :
    seen k x y ↔ ∃ j, block j y ∧
      (value j<value k ∨ value j=value k ∧ value x≤value y) := by
  change (∃ j, lt j k ∧ block j y) ∨ (block k y ∧ ge y x) ↔ _
  constructor
  · rintro (⟨j,hl,hb⟩|⟨hb,hv⟩)
    · exact ⟨j,hb,Or.inl ((lt_value _ _).1 hl)⟩
    · exact ⟨k,hb,Or.inr ⟨rfl,(ge_value _ _).1 hv⟩⟩
  · rintro ⟨j,hb,hl|⟨eq,hv⟩⟩
    · exact Or.inl ⟨j,(lt_value _ _).2 hl,hb⟩
    · obtain rfl := value_inj eq
      exact Or.inr ⟨hb,(ge_value _ _).2 hv⟩

theorem up_closed {l : ℕ} {k u y : Tape l} (hu : up k u) (hy : support y ⊆ support u) :
    seen k u y := checkAllSubs_all k u y ⟨hu,(sub_support _ _).2 hy⟩

theorem lower_erase {l : ℕ} {k x i j : Tape l} (hb : block k x) (hd : rembit k x i)
    (hh : one j) (hj : value j<value i) (hs : support j⊆support x) :
    seen k x (tapeDiff x j) :=
  checkRem_all k x i j ⟨⟨⟨hb,hd⟩,hh,(lt_value _ _).2 hj⟩,(sub_support _ _).2 hs⟩

theorem lower_insert {l : ℕ} {k x i j : Tape l} (hb : up k x) (hd : liftbit k x i)
    (hh : one j) (hj : value j<value i) (hs : Disjoint (support j) (support x)) :
    seen k x (tapeOr x j) :=
  checkLift_all k x i j ⟨⟨⟨hb,hd⟩,hh,(lt_value _ _).2 hj⟩,(disjoint_support _ _).2 hs⟩

end Karttunen.Cert

-- SortedTrace
namespace KarttunenTrace
abbrev Node := ℕ × ℕ

def Before (p q : Node) : Prop := p.1 < q.1 ∨ (p.1=q.1 ∧ q.2<p.2)
def Weak (p q : Node) : Prop := p.1 < q.1 ∨ (p.1=q.1 ∧ q.2≤p.2)
instance : DecidableRel Weak := fun _ _ => by unfold Weak; infer_instance
instance : IsTrans Node Weak := ⟨by intro a b c; unfold Weak; omega⟩
instance : Std.Total Weak := ⟨by intro a b; unfold Weak; omega⟩
instance : Std.Antisymm Weak := ⟨by
  rintro ⟨a,x⟩ ⟨b,y⟩; simp [Weak,Prod.ext_iff]; omega⟩

def trace (T : Finset Node) : List Node := T.sort Weak

@[simp] theorem mem_trace (T : Finset Node) (p : Node) : p ∈ trace T ↔ p ∈ T :=
  Finset.mem_sort _
@[simp] theorem length_trace (T : Finset Node) : (trace T).length = T.card := Finset.length_sort _

theorem trace_pairwise (T : Finset Node) : (trace T).Pairwise Before := by
  have h := (T.pairwise_sort Weak).and (T.sort_nodup Weak)
  apply h.imp
  rintro ⟨i,x⟩ ⟨j,y⟩
  simp [Before,Weak,Prod.ext_iff]
  omega

theorem seen_iff (T : Finset Node) (i y : ℕ) (hi : i < (trace T).length) :
    y ∈ ((trace T).take (i+1)).map Prod.snd ↔
      ∃ j, (j,y) ∈ T ∧ Weak (j,y) (trace T)[i] := by
  have hp := List.pairwise_iff_getElem.mp (trace_pairwise T)
  constructor
  · rintro hy
    obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hy
    obtain ⟨k,hk,e⟩ := List.mem_iff_getElem.mp hp'
    have hk' : k < (trace T).length := by
      simp only [List.length_take,lt_min_iff] at hk; exact hk.2
    have hki : k ≤ i := by
      simp only [List.length_take,lt_min_iff] at hk; omega
    have ep : (trace T)[k] = p := by simpa using e
    refine ⟨p.1, (mem_trace T p).mp (by rw [←ep]; exact List.getElem_mem ..),?_⟩
    rcases lt_or_eq_of_le hki with hh|rfl
    · have b:=hp k i hk' hi hh; rw [←ep]; unfold Weak; unfold Before at b; omega
    · rw [←ep]; exact Or.inr ⟨rfl,le_rfl⟩
  · rintro ⟨j,hm,hw⟩
    obtain ⟨k,hk,eq⟩ := List.mem_iff_getElem.mp ((mem_trace T _).mpr hm)
    have hki : k ≤ i := by
      by_contra! hf
      have b:=hp i k hi hk hf
      rw [eq] at b
      unfold Before at b; unfold Weak at hw; simp only at b hw; omega
    apply List.mem_map.mpr
    refine ⟨(j,y), ?_,rfl⟩
    apply List.mem_iff_getElem.mpr
    refine ⟨k, by simpa only [List.length_take,lt_min_iff,Nat.lt_succ_iff] using And.intro hki hk, ?_⟩
    simpa using eq

theorem adjacent (T : Finset Node) (i : ℕ) (hi : i+1 < (trace T).length) :
    Before (trace T)[i] (trace T)[i+1] ∧
      ¬ ∃ z∈T, Before (trace T)[i] z ∧ Before z (trace T)[i+1] := by
  have hp := List.pairwise_iff_getElem.mp (trace_pairwise T)
  refine ⟨hp i (i+1) (by omega) hi (by omega),?_⟩
  rintro ⟨z,hm,b,c⟩
  obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp ((mem_trace T _).mpr hm)
  rcases lt_trichotomy k i with f|rfl|g
  · have v:=hp k i hk (by omega) f;unfold Before at b v;omega
  · unfold Before at b;omega
  · by_cases q : k=i+1
    · subst k;unfold Before at c;omega
    · have v:=hp (i+1) k hi hk (by omega);unfold Before at c v;omega

theorem first_minimal (T : Finset Node) (h : 0 < (trace T).length) :
    ∀ z∈T, ¬ Before z (trace T)[0] := by
  intro z hz
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp ((mem_trace T _).mpr hz)
  by_cases hj0 : j=0
  · subst j;simp [Before]
  · have p:=List.pairwise_iff_getElem.mp (trace_pairwise T) 0 j h hj (by omega)
    unfold Before at *;omega

theorem values_nodup (T : Finset Node) (uniq : ∀ p∈T, ∀ q∈T, p.2=q.2 → p.1=q.1) :
    ((trace T).map Prod.snd).Nodup := by
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp_of_mem (R := Ne) (l := trace T) _ (T.sort_nodup Weak)
  intro p q hp hq hpq eq
  exact hpq (Prod.ext (uniq p (by simpa using hp) q (by simpa using hq) eq) eq)
end KarttunenTrace

-- NodeSet
namespace Karttunen.Cert
open Karttunen.Automata KarttunenTrace

noncomputable def nodes (l : ℕ) : Finset Node := by
  classical
  exact ((Finset.univ : Finset (Tape l × Tape l)).filter (fun p => block p.1 p.2)).image
    (fun p => (value p.1,value p.2))

theorem nodes_iff {l k x : ℕ} :
    (k,x) ∈ nodes l ↔ ∃ a b : Tape l, block a b ∧ value a=k ∧ value b=x := by
  classical
  simp [nodes, Prod.exists]

theorem nodes_unique {l k j x : ℕ} (h : (k,x)∈nodes l) (h' : (j,x)∈nodes l) : k=j := by
  obtain ⟨a,b,hb,rfl,hv⟩ := nodes_iff.1 h
  obtain ⟨c,d,hd,rfl,hdv⟩ := nodes_iff.1 h'
  obtain rfl := value_inj (hv.trans hdv.symm)
  rw [unique_key hb hd]

theorem past_value {l : ℕ} {k x y : Tape l} : seen k x y ↔
    ∃ j,(j,value y)∈nodes l ∧ Weak (j,value y) (value k,value x) := by
  rw [earlier_iff]
  constructor
  · rintro ⟨j,hb,ho⟩
    exact ⟨value j,nodes_iff.2 ⟨j,y,hb,rfl,rfl⟩,ho⟩
  · rintro ⟨j,hm,ho⟩
    obtain ⟨s,t,hb,rfl,ht⟩ := nodes_iff.1 hm
    obtain rfl := value_inj ht
    exact ⟨s,hb,ho⟩

end Karttunen.Cert

-- Edges
namespace Karttunen.Cert
open Karttunen.Automata KarttunenTrace

theorem adjacent_move {l : ℕ} {k x j y : Tape l} (hp : block k x) (hq : block j y)
    (order : Before (value k,value x) (value j,value y))
    (gap : ¬∃ z∈nodes l, Before (value k,value x) z ∧ Before z (value j,value y)) :
    (∃ i, rembit k x i ∧ eq y (tapeDiff x i) ∧ sub i x) ∨
    (up k x ∧ ∃ i, liftbit k x i ∧ eq y (tapeOr x i) ∧ disjoint i x) := by
  have between (a b : Tape l) (hb : block a b) :
      ¬(Before (value k,value x) (value a,value b) ∧ Before (value a,value b) (value j,value y)) :=
    fun h => gap ⟨_,nodes_iff.2 ⟨a,b,hb,rfl,rfl⟩,h⟩
  rcases order with ord|⟨eq,ord⟩
  · have before := (lt_value _ _).2 ord
    have adjacent : adjacentKey k j := by
      refine ⟨⟨⟨⟨x,hp⟩,⟨y,hq⟩⟩,before⟩,?_⟩
      rintro ⟨a,⟨⟨b,hb⟩,hka⟩,haj⟩
      exact False.elim (between a b hb ⟨Or.inl ((lt_value _ _).1 hka),Or.inl ((lt_value _ _).1 haj)⟩)
    have last : lastIn k x := by
      refine ⟨hp,?_⟩
      rintro ⟨z,hz,lt⟩
      exact False.elim (between k z hz ⟨Or.inr ⟨rfl,(lt_value _ _).1 lt⟩,Or.inl ord⟩)
    have first : firstIn j y := by
      refine ⟨hq,?_⟩
      rintro ⟨z,hz,lt⟩
      exact False.elim (between j z hz ⟨Or.inl ord,Or.inr ⟨rfl,(lt_value _ _).1 lt⟩⟩)
    exact Or.inr ⟨checkLastUp_all k x last,checkBoundary_all k j x y ⟨⟨adjacent,last⟩,first⟩⟩
  · obtain rfl := value_inj eq
    apply Or.inl
    apply checkInner_all k x y
    refine ⟨⟨⟨hp,hq⟩,(lt_value _ _).2 ord⟩,?_⟩
    rintro ⟨z,⟨hz,hzx⟩,hyz⟩
    exact False.elim (between k z hz
      ⟨Or.inr ⟨rfl,(lt_value _ _).1 hzx⟩,Or.inr ⟨rfl,(lt_value _ _).1 hyz⟩⟩)

def legal_iff {l : ℕ} (k : Tape l) : legal k ↔ ∀ i, (k i).val<3 := by
  have eq : (fun pos => Fin.ofNat 4 (1*(k pos).val)) = k := by funext i; simp
  unfold legal
  rw [eq]
  exact word_all k (fun d : Digit => d.val<3) (by decide +kernel) (by decide +kernel)

def zero_iff {l : ℕ} (k : Tape l) : allZero k ↔ value k=0 := by
  have eq : (fun pos => Fin.ofNat 4 (1*(k pos).val)) = k := by funext i; simp
  unfold allZero; rw [eq]
  rw [word_all (P := fun d : Digit => d=0) _ (by decide +kernel) (by decide +kernel)]
  constructor
  · intro h; rw [show k=(fun _ => 0) from funext h]; exact value_zero
  · intro h; have e := value_inj (h.trans value_zero.symm); exact fun j => congrFun e j

def first_node (l : ℕ) : (0,0) ∈ nodes l := by
  let z : Tape l := fun _ => 0
  have hl : legal z := (legal_iff z).2 (fun i => by decide +kernel)
  obtain ⟨x,hx⟩ := checkDomain_all z hl
  have h := (zero_iff x).1 (checkZero_all z x ⟨hx,(zero_iff _).2 value_zero⟩)
  exact nodes_iff.2 ⟨z,x,hx,value_zero,h⟩

theorem only_zero {l y : ℕ} (h : (0,y)∈nodes l) : y=0 := by
  obtain ⟨k,x,hb,hk,rfl⟩ := nodes_iff.1 h
  exact (zero_iff _).1 (checkZero_all k x ⟨hb,(zero_iff _).2 hk⟩)

def enough_nodes (l : ℕ) : l≤(nodes l).card := by
  classical
  let key (j : Fin l) : Tape l := fun i => if i=j then 1 else 0
  have exist (j : Fin l) : ∃ x, block (key j) x :=
    checkDomain_all _ ((legal_iff _).2 (fun i => by dsimp [key]; split <;> decide +kernel))
  choose x hx using exist
  let fill (i : Fin l) : nodes l :=
    ⟨(value (key i),value (x i)),nodes_iff.2 ⟨_,_,hx i,rfl,rfl⟩⟩
  have hinj : Function.Injective fill := by
    intro i j h
    have e : key i = key j := value_inj (congrArg (fun p : nodes l => p.val.1) h)
    by_contra ij
    have := congrFun e i
    simp [key,ij] at this
  simpa using Fintype.card_le_of_injective fill hinj

end Karttunen.Cert

-- Bits5
namespace Karttunen.Cert
open Karttunen.Automata
def M_subOne : Machine (Fin 16) (Fin 3) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x55a59900,0x55555555,0x555555aa] : Array Nat).getD (q).val 0) 2 a.val)
  final q := (4 : Nat).testBit q.val

private def R_subOne : Machine (Fin 16) (Fin 5) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x8db489451000,0x6db6db6db249,0x8db91b8e3492,0x6db6db6db6db,0x8db91b8e3924] : Array Nat).getD (q).val 0) 3 a.val)
  final q := (0 : Nat).testBit q.val

private def qc_subOne (q : Fin 5) : Fin 3 := Fin.ofNat _ ((#[0,1,2,1,1] : Array Nat).getD (q).val 0)

private def qa_subOne (q : Fin 5) : Fin 3 := Fin.ofNat _ ((#[0,1,1,2,2] : Array Nat).getD (q).val 0)

private def qb_subOne (q : Fin 5) : Fin 2 := Fin.ofNat _ ((#[0,1,0,1,0] : Array Nat).getD (q).val 0)

private def ra_subOne : Fin 16 → Fin 4 := fun x => Fin.ofNat _ (packed 0xffaa5500 2 x.val)

private def rb_subOne : Fin 16 → Fin 16 := fun x => Fin.ofNat _ (packed 0xfb73ea62d951c840 4 x.val)

def subOne {l : ℕ} (x s : Tape l) : Prop := one s ∧ sub s x

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def step_subOne (w : List (Fin 16)) : M_subOne.final (run M_subOne M_subOne.start w) = (fun x y => x && y) (M_one.final (run M_one M_one.start (w.map ra_subOne))) (M_sub.final (run M_sub M_sub.start (w.map rb_subOne))) := combine M_one M_sub M_subOne R_subOne ra_subOne rb_subOne (fun x y => x && y) qa_subOne qb_subOne qc_subOne (by decide +kernel) (by intro q; fin_cases q <;> decide +kernel) (by intro q; fin_cases q <;> decide +kernel) w

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def subOne_spec {l : ℕ} (x s : Tape l) : accepts M_subOne (word (fun pos => (Fin.ofNat 16 (1 * (x pos).val + 4 * (s pos).val)))) ↔ subOne x s := by
  have hr0 : ∀ (x : Digit) (s : Digit), ra_subOne ((Fin.ofNat 16 (1 * (x).val + 4 * (s).val))) = (Fin.ofNat 4 (1 * (s).val)) := by decide +kernel
  have hr1 : ∀ (x : Digit) (s : Digit), rb_subOne ((Fin.ofNat 16 (1 * (x).val + 4 * (s).val))) = (Fin.ofNat 16 (1 * (s).val + 4 * (x).val)) := by decide +kernel
  unfold accepts
  rw [step_subOne]
  simp only [map_word,hr0,hr1]
  change _ ↔ _
  simp only [subOne, Bool.and_eq_true]
  exact and_congr Iff.rfl Iff.rfl

def M_smallSub : Machine (Fin 64) (Fin 5) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x4924924924929126d26d26d28a28a269a69a249249249000,0x4924924924929129126d26d28a28a28a269a249249249249,0x492492492492492492492492492492492492492492492492,0x4924924924924924924924924924924924929249249246db,0x492492492492492492492492492492492492924924924924] : Array Nat).getD (q).val 0) 3 a.val)
  final q := (16 : Nat).testBit q.val

private def R_smallSub : Machine (Fin 64) (Fin 6) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x492492492492b646d26d26d2b2cb2c69a69a249249249000,0x924492492492b64b646d26d2b2cb2cb2c69a249249249249,0x492492492492924492492492924924492492924924924492,0x492492492492924492492492924924492492b6db6db6d6db,0x924492492492924924492492924924924492924924924924,0x924492492492924924492492924924924492b6db6db6db6d] : Array Nat).getD (q).val 0) 3 a.val)
  final q := (0 : Nat).testBit q.val

private def qc_smallSub (q : Fin 6) : Fin 5 := Fin.ofNat _ ((#[0,1,2,3,2,4] : Array Nat).getD (q).val 0)

private def qa_smallSub (q : Fin 6) : Fin 3 := Fin.ofNat _ ((#[0,0,1,2,1,2] : Array Nat).getD (q).val 0)

private def qb_smallSub (q : Fin 6) : Fin 2 := Fin.ofNat _ ((#[0,1,0,0,1,1] : Array Nat).getD (q).val 0)

private def ra_smallSub : Fin 64 → Fin 16 := fun x => Fin.ofNat _ (packed 0xfedcfedcfedcfedcba98ba98ba98ba9876547654765476543210321032103210 4 x.val)

private def rb_smallSub : Fin 64 → Fin 16 := fun x => Fin.ofNat _ (packed 0xffffbbbb77773333eeeeaaaa66662222dddd999955551111cccc888844440000 4 x.val)

def smallSub {l : ℕ} (x i s : Tape l) : Prop := subOne x s ∧ lt s i

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def step_smallSub (w : List (Fin 64)) : M_smallSub.final (run M_smallSub M_smallSub.start w) = (fun x y => x && y) (M_subOne.final (run M_subOne M_subOne.start (w.map ra_smallSub))) (M_lt.final (run M_lt M_lt.start (w.map rb_smallSub))) := combine M_subOne M_lt M_smallSub R_smallSub ra_smallSub rb_smallSub (fun x y => x && y) qa_smallSub qb_smallSub qc_smallSub (by decide +kernel) (by intro q; fin_cases q <;> decide +kernel) (by intro q; fin_cases q <;> decide +kernel) w

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def smallSub_spec {l : ℕ} (x i s : Tape l) : accepts M_smallSub (word (fun pos => (Fin.ofNat 64 (1 * (x pos).val + 4 * (i pos).val + 16 * (s pos).val)))) ↔ smallSub x i s := by
  have hr0 : ∀ (x : Digit) (i : Digit) (s : Digit), ra_smallSub ((Fin.ofNat 64 (1 * (x).val + 4 * (i).val + 16 * (s).val))) = (Fin.ofNat 16 (1 * (x).val + 4 * (s).val)) := by decide +kernel
  have hr1 : ∀ (x : Digit) (i : Digit) (s : Digit), rb_smallSub ((Fin.ofNat 64 (1 * (x).val + 4 * (i).val + 16 * (s).val))) = (Fin.ofNat 16 (1 * (s).val + 4 * (i).val)) := by decide +kernel
  unfold accepts
  rw [step_smallSub]
  simp only [map_word,hr0,hr1]
  change _ ↔ _
  simp only [smallSub, Bool.and_eq_true]
  exact and_congr (subOne_spec x s) Iff.rfl

def M_twoSmallSubs : Machine (Fin 256) (Fin 9) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x2222222222222222222222222222222222222222222222222222222222222222222222222222222288227722772277228222722272227222662266226622552222222222222222228222722272227222828282827272727262626262626252522222222222222222442244224422332242424242424232321111111111110000,0x2222222222222222222222222222222222222222222222222222222222222222222222222222222288228822772277228222822272227222662266226622662222222222222222228222822272227222828282828282727262626262626262622222222222222222442244224422442242424242424242421111111111111111,0x2222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222,0x2222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222882277227722772222222222222222222222222222222222222222222222222282828282727272722222222222222222222222222222222222222222222222224444444444443333,0x2222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222882288227722772222222222222222222222222222222222222222222222222282828282828272722222222222222222222222222222222222222222222222224444444444444444,0x2222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222882277227722772282828282727272726666666666665555,0x2222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222882288227722772282828282828272726666666666666666,0x2222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222228888888888887777,0x2222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222228888888888888888] : Array Nat).getD (q).val 0) 4 a.val)
  final q := (256 : Nat).testBit q.val

private def R_twoSmallSubs : Machine (Fin 256) (Fin 21) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x6318c6318c6318c6318c9cd8c8418c8418c8418c9b26c9b26c8320c8320c4a5294a5294a52939ce78c58c7bd8c7bd8c7bd8c7398c6b58c6b58c6b58c7466ca3e6c6be0c6be0c5ad295292952929420e78b22c8b22c7b1ec7b1ec74e2c9422c6c1ec6c1ec731cc731cc6b1ac6b1ac5a5695a5695254941d072108421084210841084231884294842948418c42310c4310c4290a41886208421084210842100000,0x6318c6318c6318c6318c9cd8c9cd8c8418c8418c9b26c9b26c9b26c8320c4a5294a5294a5294a5298c58c8c58c7bd8c7bd8c7398c7398c6b58c6b58c7466c7466ca3e6c6be0c5ad295ad2952929529298b22c8b22c8b22c7b1ec74e2c74e2c9422c6c1ec731cc731cc731cc6b1ac5a5695a5695a569525492108421084210842108431884318842948429484310c4310c4310c4290a408421084210842108421,0x6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c8c58c7bd8c7bd8c7bd8c8c58c7bd8c7bd8c7bd8c8c58c7bd8c7bd8c7bd8c8c58c7bd8c7bd8c7bd8c8b22c8b22c7b1ec7b1ec8b22c8b22c7b1ec7b1ec8b22c8b22c7b1ec7b1ec8b22c8b22c7b1ec7b1ec21084210842108410842210842108421084108422108421084210841084221084210842108410842,0x6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c9ce739ce739ce73842108c58c7bd8c7bd8c7bd8c8c58c7bd8c7bd8c7bd8c8c58c7bd8c7bd8c7bd8c73a73a5273a52736b6108b22c8b22c7b1ec7b1ec8b22c8b22c7b1ec7b1ec8b22c8b22c7b1ec7b1ec74dd374dd3a4e936c1b0210842108421084108422108421084210841084221084210842108410842318c6318c6318c618c63,0x6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c8c58c8c58c7bd8c7bd8c8c58c8c58c7bd8c7bd8c8c58c8c58c7bd8c7bd8c8c58c8c58c7bd8c7bd8c8b22c8b22c8b22c7b1ec8b22c8b22c8b22c7b1ec8b22c8b22c8b22c7b1ec8b22c8b22c8b22c7b1ec21084210842108421084210842108421084210842108421084210842108421084210842108421084,0x6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c9ce739ce739ce73842108c58c8c58c7bd8c7bd8c8c58c8c58c7bd8c7bd8c8c58c8c58c7bd8c7bd8c73a7373a73a52736b6108b22c8b22c8b22c7b1ec8b22c8b22c8b22c7b1ec8b22c8b22c8b22c7b1ec74dd374dd374dd36c1b0210842108421084210842108421084210842108421084210842108421084318c6318c6318c6294a5,0x6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c9ce739ce739ce739ce738c58c8c58c7bd8c7bd8c8c58c8c58c7bd8c7bd8c8c58c8c58c7bd8c7bd8c73a7373a73a5273a52738b22c8b22c8b22c7b1ec8b22c8b22c8b22c7b1ec8b22c8b22c8b22c7b1ec74dd374dd374dd3a4e93210842108421084210842108421084210842108421084210842108421084318c6318c6318c6318c6,0x6318c6318c6318c6318c9cd8c8418c8418c8418c9b26c9b26c8320c8320c4a5294a5294a52939ce76318c6318c6318c6318c9cd8c8418c8418c8418c9b26c9b26c8320c8320c4a5294a5294a52939ce76318c6318c6318c6318c9cd8c8418c8418c8418c9b26c9b26c8320c8320c4a5294a5294a52939ce76318c6318c6318c6318c9cd8c8418c8418c8418c9b26c9b26c8320c8320c4a5294a5294a52939ce7,0x6318c6318c6318c6318c9cd8c8418c8418c8418c9b26c9b26c8320c8320c4a5294a5294a52939ce76318c6318c6318c6318c9cd8c8418c8418c8418c9b26c9b26c8320c8320c4a5294a5294a52939ce76318c6318c6318c6318c9cd8c8418c8418c8418c9b26c9b26c8320c8320c4a5294a5294a52939ce78c6318c6318c6317bdef73a3194a3194a316b5ef745d1745d1946516bdaf5ad6b5ad6b5ad6b42108,0x6318c6318c6318c6318c9cd8c9cd8c8418c8418c9b26c9b26c9b26c8320c4a5294a5294a5294a5296318c6318c6318c6318c9cd8c9cd8c8418c8418c9b26c9b26c9b26c8320c4a5294a5294a5294a5296318c6318c6318c6318c9cd8c9cd8c8418c8418c9b26c9b26c9b26c8320c4a5294a5294a5294a5296318c6318c6318c6318c9cd8c9cd8c8418c8418c9b26c9b26c9b26c8320c4a5294a5294a5294a529,0x6318c6318c6318c6318c9cd8c9cd8c8418c8418c9b26c9b26c9b26c8320c4a5294a5294a5294a5296318c6318c6318c6318c9cd8c9cd8c8418c8418c9b26c9b26c9b26c8320c4a5294a5294a5294a5296318c6318c6318c6318c9cd8c9cd8c8418c8418c9b26c9b26c9b26c8320c4a5294a5294a5294a5298c6318c6318c6317bdef73a3173a3194a316b5ef745d1745d1745d16bdaf5ad6b5ad6b5ad6b5294a,0x6318c6318c6318c6318c9cd8c9cd8c8418c8418c9b26c9b26c9b26c8320c4a5294a5294a5294a5296318c6318c6318c6318c9cd8c9cd8c8418c8418c9b26c9b26c9b26c8320c4a5294a5294a5294a5296318c6318c6318c6318c9cd8c9cd8c8418c8418c9b26c9b26c9b26c8320c4a5294a5294a5294a5298c6318c6318c6318c63173a3173a3194a3194a31745d1745d1745d1946515ad6b5ad6b5ad6b5ad6b,0x6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c,0x6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c9ce739ce739ce73842106318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c9ce739ce739ce73842106318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c9ce739ce739ce73842108c6318c6318c6317bdef8c6318c6318c6317bdef8c6318c6318c6317bdef739ce739ce739ce6b5ad,0x6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c9ce739ce739ce739ce736318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c9ce739ce739ce739ce736318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c9ce739ce739ce739ce738c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c631739ce739ce739ce739ce,0x6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c8c6318c6318c6317bdef8c6318c6318c6317bdef8c6318c6318c6317bdef8c6318c6318c6317bdef,0x6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c9ce739ce739ce73842106318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c9ce739ce739ce73842106318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c9ce739ce739ce73842106318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c9ce739ce739ce7384210,0x6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c8c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c631,0x6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c9ce739ce739ce73842106318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c9ce739ce739ce73842106318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c9ce739ce739ce73842108c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c631739ce739ce739ce94a52,0x6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c9ce739ce739ce739ce736318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c9ce739ce739ce739ce736318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c9ce739ce739ce739ce736318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c9ce739ce739ce739ce73,0x6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c9ce739ce739ce739ce736318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c9ce739ce739ce739ce736318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c9ce739ce739ce739ce738c6318c6318c6317bdef8c6318c6318c6317bdef8c6318c6318c6317bdef739ce739ce739cea5294] : Array Nat).getD (q).val 0) 5 a.val)
  final q := (0 : Nat).testBit q.val

private def qc_twoSmallSubs (q : Fin 21) : Fin 9 := Fin.ofNat _ ((#[0,1,2,3,2,4,4,2,5,2,6,6,2,7,8,2,2,2,7,2,7] : Array Nat).getD (q).val 0)

private def qa_twoSmallSubs (q : Fin 21) : Fin 5 := Fin.ofNat _ ((#[0,1,2,3,2,3,4,0,0,1,1,1,2,3,4,2,3,2,3,4,4] : Array Nat).getD (q).val 0)

private def qb_twoSmallSubs (q : Fin 21) : Fin 5 := Fin.ofNat _ ((#[0,1,0,0,1,1,1,2,3,2,3,4,2,3,4,3,2,4,4,2,3] : Array Nat).getD (q).val 0)

private def ra_twoSmallSubs : Fin 256 → Fin 64 := fun x => Fin.ofNat _ (packed 0xffef7cefae78df6d74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040ffef7cefae78df6d74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040ffef7cefae78df6d74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040ffef7cefae78df6d74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040 6 x.val)

private def rb_twoSmallSubs : Fin 256 → Fin 64 := fun x => Fin.ofNat _ (packed 0xffef7cefae78df6d74cf2c70ffef7cefae78df6d74cf2c70ffef7cefae78df6d74cf2c70ffef7cefae78df6d74cf2c70beeb6caeaa689e69648e2860beeb6caeaa689e69648e2860beeb6caeaa689e69648e2860beeb6caeaa689e69648e28607de75c6da6585d65544d24507de75c6da6585d65544d24507de75c6da6585d65544d24507de75c6da6585d65544d24503ce34c2ca2481c61440c20403ce34c2ca2481c61440c20403ce34c2ca2481c61440c20403ce34c2ca2481c61440c2040 6 x.val)

def twoSmallSubs {l : ℕ} (x i s t : Tape l) : Prop := smallSub x i s ∧ smallSub x i t

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def step_twoSmallSubs (w : List (Fin 256)) : M_twoSmallSubs.final (run M_twoSmallSubs M_twoSmallSubs.start w) = (fun x y => x && y) (M_smallSub.final (run M_smallSub M_smallSub.start (w.map ra_twoSmallSubs))) (M_smallSub.final (run M_smallSub M_smallSub.start (w.map rb_twoSmallSubs))) := combine M_smallSub M_smallSub M_twoSmallSubs R_twoSmallSubs ra_twoSmallSubs rb_twoSmallSubs (fun x y => x && y) qa_twoSmallSubs qb_twoSmallSubs qc_twoSmallSubs (by decide +kernel) (by intro q; fin_cases q <;> decide +kernel) (by intro q; fin_cases q <;> decide +kernel) w

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def twoSmallSubs_spec {l : ℕ} (x i s t : Tape l) : accepts M_twoSmallSubs (word (fun pos => (Fin.ofNat 256 (1 * (x pos).val + 4 * (i pos).val + 16 * (s pos).val + 64 * (t pos).val)))) ↔ twoSmallSubs x i s t := by
  have hr0 : ∀ (x : Digit) (i : Digit) (s : Digit) (t : Digit), ra_twoSmallSubs ((Fin.ofNat 256 (1 * (x).val + 4 * (i).val + 16 * (s).val + 64 * (t).val))) = (Fin.ofNat 64 (1 * (x).val + 4 * (i).val + 16 * (s).val)) := by decide +kernel
  have hr1 : ∀ (x : Digit) (i : Digit) (s : Digit) (t : Digit), rb_twoSmallSubs ((Fin.ofNat 256 (1 * (x).val + 4 * (i).val + 16 * (s).val + 64 * (t).val))) = (Fin.ofNat 64 (1 * (x).val + 4 * (i).val + 16 * (t).val)) := by decide +kernel
  unfold accepts
  rw [step_twoSmallSubs]
  simp only [map_word,hr0,hr1]
  change _ ↔ _
  simp only [twoSmallSubs, Bool.and_eq_true]
  exact and_congr (smallSub_spec x i s) (smallSub_spec x i t)

def M_lowWithTwo : Machine (Fin 256) (Fin 4) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x5555555555555555555555555555555555555555555555655555555555555555555555555555555555dd55595555555555555555555555555555555555555554,0x55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555,0x5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555577ff56,0x555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555ff] : Array Nat).getD (q).val 0) 2 a.val)
  final q := (8 : Nat).testBit q.val

private def R_lowWithTwo : Machine (Fin 256) (Fin 22) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x5ad6b4a5294a52959ce55ad6b4a5294a52959ce55ad6b4a5294a52959ce55ad6b4a5294a52959ce55ad6b4a5294a52959ce5ad56b9cd299cd29944e5aad6b9a5299a52991ce58416b7bd297bd29734e55ad6b4a5294a52959ce5aad6b9a5299a52991ce5aaeaba26899a66991e2582e0b7a5e97a5e971da55ad6b4a5294a52959ce56316b5292952929418e562d8b525495254941cc52108418c6318c6310420,0x5ad6b5a5694a5295ad675ad6b5a5694a5295ad675ad6b5a5694a5295ad675ad6b5a5694a5295ad675ad6b5a5694a5295ad67ad56b94d699cd2994967aad6b925699a52992d678416b83d697bd29739675ad6b5a5694a5295ad67aad6b925699a52992d67aaeabaa6a99a66992e4782e0b826097a5e972dc75ad6b5a5694a5295ad676316b62969529294216762d8b625895254942d072108420c8318c6310841,0x5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6bad56b9496b9496b9496baad6b92d6b92d6b92d6b8416b8416b8416b7396b5ad6b5ad6b5ad6b5ad6baad6b92d6b92d6b92d6baaeabaaeab92e4b92e4b82e0b82e0b82e0b72dcb5ad6b5ad6b5ad6b5ad6b6316b6316b6316b4216b62d8b62d8b62d8b42d0b21084210842108410842,0x5ad6b5ad6b5ad6b4a5295ad6b5ad6b5ad6b4a5295ad6b5ad6b5ad6b4a5295ad6b5ad6b5ad6b4a5295ad6b5ad6b5ad6b4a529ad56bad56b9496b9cd29aad6baad6b92d6b9a5298416b8416b8416b7bd295ad6b5ad6b5ad6b4a529aad6baad6b92d6b9a529aaeabaaeabaaeab9a66982e0b82e0b82e0b7a5e95ad6b5ad6b5ad6b4a5296316b6316b6316b5292962d8b62d8b62d8b5254921084210842108418c63,0x5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6bad56bad56b9496b9496baad6baad6b92d6b92d6b8416b8416b8416b8416b5ad6b5ad6b5ad6b5ad6baad6baad6b92d6b92d6baaeabaaeabaaeab92e4b82e0b82e0b82e0b82e0b5ad6b5ad6b5ad6b5ad6b6316b6316b6316b6316b62d8b62d8b62d8b62d8b21084210842108421084,0x5ad6b4a5294a52959ce55ad6b4a5294a52959ce55ad6b4a5294a52959ce55ad6b4a5294a52959ce55ad6b4a5294a52959ce55ad6b4a5294a52959ce55ad6b4a5294a52959ce55ad6b4a5294a52959ce55ad6b4a5294a52959ce55ad6b4a5294a52959ce55ad6b4a5294a52959ce55ad6b4a5294a52959ce55ad6b4a5294a52959ce55ad6b4a5294a52959ce55ad6b4a5294a52959ce55ad6b4a5294a52959ce5,0x5ad6b5a5694a5295ad675ad6b5a5694a5295ad675ad6b5a5694a5295ad675ad6b5a5694a5295ad675ad6b5a5694a5295ad675ad6b5a5694a5295ad675ad6b5a5694a5295ad67ad56b94d699cd29949675ad6b5a5694a5295ad675ad6b5a5694a5295ad675ad6b5a5694a5295ad67aaeabaa6a99a66992e475ad6b5a5694a5295ad675ad6b5a5694a5295ad675ad6b5a5694a5295ad676318c6298a5294a42106,0x5ad6b5a5694a5295ad675ad6b5a5694a5295ad675ad6b5a5694a5295ad675ad6b5a5694a5295ad675ad6b5a5694a5295ad675ad6b5a5694a5295ad675ad6b5a5694a5295ad675ad6b5a5694a5295ad675ad6b5a5694a5295ad675ad6b5a5694a5295ad675ad6b5a5694a5295ad675ad6b5a5694a5295ad675ad6b5a5694a5295ad675ad6b5a5694a5295ad675ad6b5a5694a5295ad675ad6b5a5694a5295ad67,0x5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6bad56b9496b9496b9496b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6baaeabaaeab92e4b92e4b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b6318c6318c6318c42108,0x5ad6b5ad6b5ad6b4a5295ad6b5ad6b5ad6b4a5295ad6b5ad6b5ad6b4a5295ad6b5ad6b5ad6b4a5295ad6b5ad6b5ad6b4a5295ad6b5ad6b5ad6b4a5295ad6b5ad6b5ad6b4a5295ad6b5ad6b5ad6b4a5295ad6b5ad6b5ad6b4a5295ad6b5ad6b5ad6b4a5295ad6b5ad6b5ad6b4a5295ad6b5ad6b5ad6b4a5295ad6b5ad6b5ad6b4a5295ad6b5ad6b5ad6b4a5295ad6b5ad6b5ad6b4a5295ad6b5ad6b5ad6b4a529,0x5ad6b5ad6b5ad6b4a5295ad6b5ad6b5ad6b4a5295ad6b5ad6b5ad6b4a5295ad6b5ad6b5ad6b4a5295ad6b5ad6b5ad6b4a5295ad6b5ad6b5ad6b4a5295ad6b5ad6b5ad6b4a529ad56bad56b9496b9cd295ad6b5ad6b5ad6b4a5295ad6b5ad6b5ad6b4a5295ad6b5ad6b5ad6b4a529aaeabaaeabaaeab9a6695ad6b5ad6b5ad6b4a5295ad6b5ad6b5ad6b4a5295ad6b5ad6b5ad6b4a5296318c6318c6318c5294a,0x5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b,0x5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6bad56bad56b9496b9496b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6baaeabaaeabaaeab92e4b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b6318c6318c6318c6318c,0x5ad6b5a5694a5295ad675ad6b5a5694a5295ad675ad6b5a5694a5295ad675ad6b5a5694a5295ad675ad6b5a5694a5295ad675ad6b5a5694a5295ad675ad6b5a5694a5295ad675ad6b5a5694a5295ad675ad6b5a5694a5295ad675ad6b5a5694a5295ad675ad6b5a5694a5295ad675ad6b5a5694a5295ad675ad6b5a5694a5295ad67ad56b94d699cd2994967aaeabaa6a99a66992e478421083e0f7bdef739cd,0x5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6bad56b9496b9496b9496baaeabaaeab92e4b92e4b842108421084210739ce,0x5ad6b5ad6b5ad6b4a5295ad6b5ad6b5ad6b4a5295ad6b5ad6b5ad6b4a5295ad6b5ad6b5ad6b4a5295ad6b5ad6b5ad6b4a5295ad6b5ad6b5ad6b4a5295ad6b5ad6b5ad6b4a5295ad6b5ad6b5ad6b4a5295ad6b5ad6b5ad6b4a5295ad6b5ad6b5ad6b4a5295ad6b5ad6b5ad6b4a5295ad6b5ad6b5ad6b4a5295ad6b5ad6b5ad6b4a529ad56bad56b9496b9cd29aaeabaaeabaaeab9a6698421084210842107bdef,0x5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6bad56bad56b9496b9496baaeabaaeabaaeab92e4b84210842108421084210,0x5ad6b5a5694a5295ad675ad6b5a5694a5295ad675ad6b5a5694a5295ad675ad6b5a5694a5295ad675ad6b5a5694a5295ad675ad6b5a5694a5295ad675ad6b5a5694a5295ad675ad6b5a5694a5295ad675ad6b5a5694a5295ad675ad6b5a5694a5295ad675ad6b5a5694a5295ad675ad6b5a5694a5295ad675ad6b5a5694a5295ad675ad6b5a5694a5295ad675ad6b5a5694a5295ad67ad6b5ad2b4a529494a51,0x5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6bad6b5ad6b5ad6b594a52,0x5ad6b5ad6b5ad6b4a5295ad6b5ad6b5ad6b4a5295ad6b5ad6b5ad6b4a5295ad6b5ad6b5ad6b4a5295ad6b5ad6b5ad6b4a5295ad6b5ad6b5ad6b4a5295ad6b5ad6b5ad6b4a5295ad6b5ad6b5ad6b4a5295ad6b5ad6b5ad6b4a5295ad6b5ad6b5ad6b4a5295ad6b5ad6b5ad6b4a5295ad6b5ad6b5ad6b4a5295ad6b5ad6b5ad6b4a5295ad6b5ad6b5ad6b4a5295ad6b5ad6b5ad6b4a529ad6b5ad6b5ad6b59ce73,0x5ad6b5ad6b5ad6b4a5295ad6b5ad6b5ad6b4a5295ad6b5ad6b5ad6b4a5295ad6b5ad6b5ad6b4a5295ad6b5ad6b5ad6b4a5295ad6b5ad6b5ad6b4a5295ad6b5ad6b5ad6b4a5295ad6b5ad6b5ad6b4a5295ad6b5ad6b5ad6b4a5295ad6b5ad6b5ad6b4a5295ad6b5ad6b5ad6b4a5295ad6b5ad6b5ad6b4a5295ad6b5ad6b5ad6b4a5295ad6b5ad6b5ad6b4a5295ad6b5ad6b5ad6b4a529ad6b5ad6b5ad6b5a5294,0x5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6bad6b5ad6b5ad6b5ad6b5] : Array Nat).getD (q).val 0) 5 a.val)
  final q := (0 : Nat).testBit q.val

private def qc_lowWithTwo (q : Fin 22) : Fin 4 := Fin.ofNat _ ((#[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,3,1] : Array Nat).getD (q).val 0)

private def qa_lowWithTwo (q : Fin 22) : Fin 4 := Fin.ofNat _ ((#[0,1,2,3,2,0,1,1,2,3,3,2,2,1,2,3,2,1,2,3,3,2] : Array Nat).getD (q).val 0)

private def qb_lowWithTwo (q : Fin 22) : Fin 9 := Fin.ofNat _ ((#[0,0,0,1,1,2,3,2,3,2,4,2,4,5,5,6,6,7,7,7,8,8] : Array Nat).getD (q).val 0)

private def ra_lowWithTwo : Fin 256 → Fin 16 := fun x => Fin.ofNat _ (packed 0xfedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210 4 x.val)

private def rb_lowWithTwo : Fin 256 → Fin 256 := fun x => Fin.ofNat _ (packed 0xfffefdfcfbfaf9f8f7f6f5f4f3f2f1f0efeeedecebeae9e8e7e6e5e4e3e2e1e0dfdedddcdbdad9d8d7d6d5d4d3d2d1d0cfcecdcccbcac9c8c7c6c5c4c3c2c1c0bfbebdbcbbbab9b8b7b6b5b4b3b2b1b0afaeadacabaaa9a8a7a6a5a4a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a898887868584838281807f7e7d7c7b7a797877767574737271706f6e6d6c6b6a696867666564636261605f5e5d5c5b5a595857565554535251504f4e4d4c4b4a494847464544434241403f3e3d3c3b3a393837363534333231302f2e2d2c2b2a292827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100 8 x.val)

def lowWithTwo {l : ℕ} (x i s t : Tape l) : Prop := low x i ∧ twoSmallSubs x i s t

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def step_lowWithTwo (w : List (Fin 256)) : M_lowWithTwo.final (run M_lowWithTwo M_lowWithTwo.start w) = (fun x y => x && y) (M_low.final (run M_low M_low.start (w.map ra_lowWithTwo))) (M_twoSmallSubs.final (run M_twoSmallSubs M_twoSmallSubs.start (w.map rb_lowWithTwo))) := combine M_low M_twoSmallSubs M_lowWithTwo R_lowWithTwo ra_lowWithTwo rb_lowWithTwo (fun x y => x && y) qa_lowWithTwo qb_lowWithTwo qc_lowWithTwo (by decide +kernel) (by intro q; fin_cases q <;> decide +kernel) (by intro q; fin_cases q <;> decide +kernel) w

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def lowWithTwo_spec {l : ℕ} (x i s t : Tape l) : accepts M_lowWithTwo (word (fun pos => (Fin.ofNat 256 (1 * (x pos).val + 4 * (i pos).val + 16 * (s pos).val + 64 * (t pos).val)))) ↔ lowWithTwo x i s t := by
  have hr0 : ∀ (x : Digit) (i : Digit) (s : Digit) (t : Digit), ra_lowWithTwo ((Fin.ofNat 256 (1 * (x).val + 4 * (i).val + 16 * (s).val + 64 * (t).val))) = (Fin.ofNat 16 (1 * (x).val + 4 * (i).val)) := by decide +kernel
  have hr1 : ∀ (x : Digit) (i : Digit) (s : Digit) (t : Digit), rb_lowWithTwo ((Fin.ofNat 256 (1 * (x).val + 4 * (i).val + 16 * (s).val + 64 * (t).val))) = (Fin.ofNat 256 (1 * (x).val + 4 * (i).val + 16 * (s).val + 64 * (t).val)) := by decide +kernel
  unfold accepts
  rw [step_lowWithTwo]
  simp only [map_word,hr0,hr1]
  change _ ↔ _
  simp only [lowWithTwo, Bool.and_eq_true]
  exact and_congr Iff.rfl (twoSmallSubs_spec x i s t)

def M_checkLowTwo : Machine (Fin 256) (Fin 1) where
  start := 0
  next _q a := Fin.ofNat _ (packed (0) 1 a.val)
  final q := (1 : Nat).testBit q.val

private def R_checkLowTwo : Machine (Fin 256) (Fin 5) where
  start := 0
  next q a := Fin.ofNat _ (packed ((#[0x2492492492494924924924924924924924924924924924924924924924922492492492c9492492492492492492492492492492492492492492492492249861249259492492492492492492492492492492492492492492492492249249249248,0x249249249249492492492492492492492492492492492492492492492492249249249249492492492492492492492492492492492492492492492492249249249249492492492492492492492492492492492492492492492492249249249249,0x492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492,0x24924924924949249249249249249249249249249249249249249249249224924924924949249249249249249249249249249249249249249249249224924924924949249249249249249249249249249249249249249249249224930c92424b,0x249249249249492492492492492492492492492492492492492492492492249249249249492492492492492492492492492492492492492492492492249249249249492492492492492492492492492492492492492492492492249249249924] : Array Nat).getD (q).val 0) 3 a.val)
  final q := (0 : Nat).testBit q.val

private def qc_checkLowTwo (_q : Fin 5) : Fin 1 := Fin.ofNat _ (0)

private def qa_checkLowTwo (q : Fin 5) : Fin 4 := Fin.ofNat _ ((#[0,1,1,2,3] : Array Nat).getD (q).val 0)

private def qb_checkLowTwo (q : Fin 5) : Fin 2 := Fin.ofNat _ ((#[0,0,1,0,0] : Array Nat).getD (q).val 0)

private def ra_checkLowTwo : Fin 256 → Fin 256 := fun x => Fin.ofNat _ (packed 0xfffefdfcfbfaf9f8f7f6f5f4f3f2f1f0efeeedecebeae9e8e7e6e5e4e3e2e1e0dfdedddcdbdad9d8d7d6d5d4d3d2d1d0cfcecdcccbcac9c8c7c6c5c4c3c2c1c0bfbebdbcbbbab9b8b7b6b5b4b3b2b1b0afaeadacabaaa9a8a7a6a5a4a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a898887868584838281807f7e7d7c7b7a797877767574737271706f6e6d6c6b6a696867666564636261605f5e5d5c5b5a595857565554535251504f4e4d4c4b4a494847464544434241403f3e3d3c3b3a393837363534333231302f2e2d2c2b2a292827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100 8 x.val)

private def rb_checkLowTwo : Fin 256 → Fin 16 := fun x => Fin.ofNat _ (packed 0xffffffffffffffffeeeeeeeeeeeeeeeeddddddddddddddddccccccccccccccccbbbbbbbbbbbbbbbbaaaaaaaaaaaaaaaa9999999999999999888888888888888877777777777777776666666666666666555555555555555544444444444444443333333333333333222222222222222211111111111111110000000000000000 4 x.val)

def checkLowTwo {l : ℕ} (x i s t : Tape l) : Prop := lowWithTwo x i s t → eq s t

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def step_checkLowTwo (w : List (Fin 256)) : M_checkLowTwo.final (run M_checkLowTwo M_checkLowTwo.start w) = (fun x y => !x || y) (M_lowWithTwo.final (run M_lowWithTwo M_lowWithTwo.start (w.map ra_checkLowTwo))) (M_eq.final (run M_eq M_eq.start (w.map rb_checkLowTwo))) := combine M_lowWithTwo M_eq M_checkLowTwo R_checkLowTwo ra_checkLowTwo rb_checkLowTwo (fun x y => !x || y) qa_checkLowTwo qb_checkLowTwo qc_checkLowTwo (by decide +kernel) (by intro q; fin_cases q <;> decide +kernel) (by intro q; fin_cases q <;> decide +kernel) w

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkLowTwo_spec {l : ℕ} (x i s t : Tape l) : accepts M_checkLowTwo (word (fun pos => (Fin.ofNat 256 (1 * (x pos).val + 4 * (i pos).val + 16 * (s pos).val + 64 * (t pos).val)))) ↔ checkLowTwo x i s t := by
  have hr0 : ∀ (x : Digit) (i : Digit) (s : Digit) (t : Digit), ra_checkLowTwo ((Fin.ofNat 256 (1 * (x).val + 4 * (i).val + 16 * (s).val + 64 * (t).val))) = (Fin.ofNat 256 (1 * (x).val + 4 * (i).val + 16 * (s).val + 64 * (t).val)) := by decide +kernel
  have hr1 : ∀ (x : Digit) (i : Digit) (s : Digit) (t : Digit), rb_checkLowTwo ((Fin.ofNat 256 (1 * (x).val + 4 * (i).val + 16 * (s).val + 64 * (t).val))) = (Fin.ofNat 16 (1 * (s).val + 4 * (t).val)) := by decide +kernel
  unfold accepts
  rw [step_checkLowTwo]
  simp only [map_word,hr0,hr1]
  change _ ↔ _
  simp only [checkLowTwo, boolImp]
  exact imp_congr (lowWithTwo_spec x i s t) Iff.rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkLowTwo_all {l : ℕ} (x i s t : Tape l) : checkLowTwo x i s t := (checkLowTwo_spec x i s t).1 (by unfold accepts; exact (by decide +kernel : ∀ q, M_checkLowTwo.final q = true) _)
end Karttunen.Cert

-- Trace
namespace Karttunen
open Finset OMA.S_oeis_a303769

def erase_move {S : Finset ℕ} {l : List ℕ} (head : l.headD 0 = mask S)
    {i : ℕ} (hi : i∈S) (fresh : mask (S.erase i)∉l)
    (smaller_seen : ∀ j∈S, j < i → mask (S.erase j)∈l) :
    stepA l = mask (S.erase i) := by
  classical
  have me : mask (S.erase i) ∈ Down S l := mem_filter.mpr ⟨mem_image.mpr ⟨i,hi,rfl⟩,fresh⟩
  have ne : (Down S l).Nonempty := ⟨_,me⟩
  rw [stepA_formula l head, dif_pos ne]
  apply le_antisymm _ (Finset.le_max' _ _ me)
  obtain ⟨hh,unseen⟩ := mem_filter.mp ((Down S l).max'_mem ne)
  obtain ⟨j,hj,eq⟩ := mem_image.mp hh
  have ij : i ≤ j := by
    by_contra! ji; exact unseen (eq ▸ smaller_seen j hj ji)
  rw [← eq, mask_erase hi, mask_erase hj]
  exact Nat.sub_le_sub_left (Nat.pow_le_pow_right (by decide +kernel) ij) _

def insert_move {S : Finset ℕ} {l : List ℕ} (head : l.headD 0 = mask S)
    {i : ℕ} (hi : i∉S) (fresh : mask (insert i S)∉l)
    (down_seen : ∀ j∈S, mask (S.erase j)∈l)
    (smaller_seen : ∀ j, j∉S → j < i → mask (insert j S)∈l) :
    stepA l = mask (insert i S) := by
  classical
  have none : ¬(Down S l).Nonempty := by
    rintro ⟨x,hx⟩
    obtain ⟨hm,hn⟩ := mem_filter.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hm
    exact hn (down_seen j hj)
  rw [stepA_formula l head,dif_neg none]
  let pc : Set ℕ := {y | ∃ j : ℕ, j∉S ∧ y=mask (insert j S) ∧ y∉l}
  have mem : mask (insert i S)∈pc := ⟨i,hi,rfl,fresh⟩
  apply le_antisymm (Nat.sInf_le mem)
  obtain ⟨j,hj,eq,ff⟩ := Nat.sInf_mem (show pc.Nonempty from ⟨_,mem⟩)
  have ij : i ≤ j := by
    by_contra! ji;exact ff (eq ▸ smaller_seen j hj ji)
  rw [eq,mask_insert hi,mask_insert hj]
  exact Nat.add_le_add_left (Nat.pow_le_pow_right (by decide +kernel) ij) _

/-- A candidate bit set has occurred by position n in the proposed trace. -/
def occurred (T : ℕ → Finset ℕ) (n : ℕ) (U : Finset ℕ) := ∃ j≤n, T j=U

/-- Source-compatible greedy moves, using the candidate trace's own past. -/
def allowed (T : ℕ → Finset ℕ) (n : ℕ) : Prop :=
  ¬occurred T n (T (n+1)) ∧
  ((∃ i∈T n, T (n+1)=(T n).erase i ∧
      ∀ j∈T n, j < i → occurred T n ((T n).erase j)) ∨
   (∃ i, i∉T n ∧ T (n+1)=insert i (T n) ∧
      (∀ j∈T n, occurred T n ((T n).erase j)) ∧
      ∀ j, j∉T n → j < i → occurred T n (insert j (T n))))

theorem additive_prefix {T : ℕ → Finset ℕ} {L : ℕ} (init : T 0=∅)
    (moves : ∀ n < L, allowed T n) :
    ∀ n≤L, bits (a303769 n) = T n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro bound
    cases n with
    | zero => simpa [a303769,histA,bits] using init.symm
    | succ n =>
      have eq (k) (hk:k≤n) : a303769 k=mask (T k) := by
        rw [←ih k (by omega) (by omega),mask_bits]
      have mem (U) : mask U∈histA n ↔ occurred T n U := by
        rw [histA_mem]
        constructor
        · rintro ⟨k,hk,e⟩;exact ⟨k,hk,mask_inj ((eq k hk).symm.trans e)⟩
        · rintro ⟨k,hk,e⟩;exact ⟨k,hk,(eq k hk).trans (congrArg mask e)⟩
      have head : (histA n).headD 0 = mask (T n) := eq n le_rfl
      obtain ⟨fresh,choice⟩ := moves n (by omega)
      have F : mask (T (n+1)) ∉ histA n := fun h => fresh ((mem _).mp h)
      have E : stepA (histA n) = mask (T (n+1)) := by
        rcases choice with ⟨i,hi,et,down⟩|⟨i,hi,et,down,up⟩
        · rw [et] at F ⊢
          exact erase_move head hi F (fun j hj lt => (mem _).mpr (down j hj lt))
        · rw [et] at F ⊢
          exact insert_move head hi F (fun j hj => (mem _).mpr (down j hj))
            (fun j hj lt => (mem _).mpr (up j hj lt))
      change bits (stepA (histA n)) = _
      rw [E,bits_mask]
end Karttunen

-- Lift
namespace Karttunen
open Finset OMA.S_oeis_a303769

def lift_step (l v : List ℕ) (S T : Finset ℕ)
    (aHead : l.headD 0 = mask S) (bHead : v.headD 1 = sqval S)
    (seen : ∀ U, sqval U ∈ v ↔ mask U ∈ l) (current : mask S ∈ l)
    (actual : mask T = stepA l)
    (downGeom : ∀ i ∈ S, T = S.erase i → ∀ j∈S, ∀ k∈S, j < i → k < i → j=k)
    (upGeom : S ⊆ T → ∀ U ⊆ S, mask U ∈ l) : stepB v = sqval T := by
  classical
  rw [stepA_formula l aHead] at actual
  let ds := (sqval S).divisors.filter (fun d => d∉v)
  have dsE (d) : d∈ds ↔ d∣sqval S ∧ d∉v := by simp [ds,Nat.mem_divisors,(positive S).ne']
  change (if h : ((v.headD 1).divisors.filter (fun d => d∉v)).Nonempty then _ else _) = _
  simp only [bHead]
  by_cases hd : (Down S l).Nonempty
  · rw [dif_pos hd] at actual
    have mem := (Down S l).max'_mem hd
    rw [←actual] at mem
    obtain ⟨hh,fresh⟩ := Finset.mem_filter.mp mem
    obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp hh
    have te : T = S.erase i := (mask_inj eq).symm
    have sub : T⊆S := te ▸ Finset.erase_subset ..
    have dT : sqval T ∈ ds := (dsE _).mpr ⟨(divisor_iff S).mpr ⟨T,sub,rfl⟩, fun h => fresh ((seen T).mp h)⟩
    rw [dif_pos (show ds.Nonempty from ⟨_,dT⟩)]
    apply le_antisymm _ (Finset.le_max' ds _ dT)
    have hm := (dsE _).mp (ds.max'_mem ⟨_,dT⟩)
    obtain ⟨U,hU,eU⟩ := (divisor_iff S).mp hm.1
    rw [eU]
    by_contra! exceeds
    have unseen : mask U ∉ l := fun h => hm.2 (eU ▸ (seen U).mpr h)
    have ne : U ≠ S := fun e => unseen (e ▸ current)
    rw [te] at exceeds
    obtain ⟨j,hj,ji,ej⟩ := larger_divisor_deletes_one hi hU ne exceeds (downGeom i hi te)
    have memU : mask U ∈ Down S l := Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨j,hj,congrArg mask ej.symm⟩,unseen⟩
    have less := Finset.le_max' _ _ memU
    rw [← actual,te,ej,mask_erase hj,mask_erase hi] at less
    have hbi := Nat.ge_two_pow_of_testBit ((test_mask S i).mpr hi)
    have powlt : (2:ℕ)^j < 2^i := Nat.pow_lt_pow_right (by decide +kernel) ji
    omega
  · rw [dif_neg hd] at actual
    let candidates : Set ℕ := {y | ∃ j : ℕ, j∉S ∧ y=mask (insert j S) ∧ y∉l}
    obtain ⟨u,hu,ff⟩ := fresh_insert S l
    have cne : candidates.Nonempty := ⟨_,u,hu,rfl,ff⟩
    have hmin := Nat.sInf_mem cne
    change mask T = sInf candidates at actual
    rw [←actual] at hmin
    obtain ⟨j,hj,hT,ffT⟩ := hmin
    have te : T=insert j S := mask_inj hT
    have sub : S⊆T := te ▸ Finset.subset_insert ..
    have empty : ¬ds.Nonempty := by
      rintro ⟨d,hd'⟩
      obtain ⟨dvd,miss⟩ := (dsE d).mp hd'
      obtain ⟨U,hU,rfl⟩ := (divisor_iff S).mp dvd
      exact miss ((seen U).mpr (upGeom sub U hU))
    rw [dif_neg empty,te]
    have einsert {u} (h : u∉S) : sqval (insert u S) = sqval S * Nat.nth Nat.Prime u := by
      simp [sqval,h,mul_comm]
    have pdiv (p) (pp:p.Prime) : p∣sqval S ↔ p∈S.image (Nat.nth Nat.Prime) := by
      rw [← factor_set,Nat.mem_primeFactors_of_ne_zero (positive S).ne',and_iff_right pp]
    let ps : Set ℕ := {p | p.Prime ∧ ¬ p∣sqval S ∧ sqval S*p∉v}
    have pgood : Nat.nth Nat.Prime j ∈ ps := by
      refine ⟨Nat.prime_nth_prime j,?_,?_⟩
      · intro dv
        obtain ⟨i,hi,e⟩ := Finset.mem_image.mp ((pdiv _ (Nat.prime_nth_prime j)).mp dv)
        exact hj (p_injective e ▸ hi)
      · rw [← einsert hj]
        intro present; exact ffT (hT ▸ (seen _).mp present)
    have pmin := Nat.sInf_mem (show ps.Nonempty from ⟨_,pgood⟩)
    have prime : (sInf ps).Prime := pmin.1
    let z := Nat.primeCounting' (sInf ps)
    have pz : Nat.nth Nat.Prime z = sInf ps := Nat.nth_count prime
    have hz : z∉S := fun h => pmin.2.1 ((pdiv _ prime).mpr (Finset.mem_image.mpr ⟨z,h,pz⟩))
    have missing : mask (insert z S) ∉ l := by
      intro h; have fail := (seen _).mpr h
      rw [einsert hz,pz] at fail; exact pmin.2.2 fail
    have upper := Nat.sInf_le (s:=candidates) (m:=mask (insert z S)) ⟨z,hz,rfl,missing⟩
    rw [←actual,hT,mask_insert hj,mask_insert hz] at upper
    have jz : j≤z := by
      by_contra! ht
      have hp : (2:ℕ)^z < 2^j := Nat.pow_lt_pow_right (by decide +kernel) ht
      omega
    have qeq := le_antisymm (Nat.sInf_le pgood) (pz ▸ (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone jz)
    rw [einsert hj]; exact congrArg (sqval S * ·) qeq

end Karttunen

-- Final
namespace Karttunen
open OMA.S_oeis_a303769

theorem histB_mem (n : ℕ) (y : ℕ) : y∈histB n ↔ ∃ j≤n, a303762 j=y := by
  induction n with
  | zero => simp [histB,a303762,eq_comm]
  | succ n ih =>
    change y∈stepB (histB n)::histB n ↔ _
    rw [List.mem_cons,ih,←show a303762 (n+1)=stepB (histB n) from rfl]
    constructor
    · rintro (rfl|⟨j,hj,rfl⟩)
      · exact ⟨n+1,le_rfl,rfl⟩
      · exact ⟨j,by omega,rfl⟩
    · rintro ⟨j,hj,rfl⟩
      by_cases h : j=n+1
      · simp [h]
      · exact Or.inr ⟨j,by omega,rfl⟩

noncomputable def state (n : ℕ) := bits (a303769 n)
@[simp] theorem mask_state (n : ℕ) : mask (state n) = a303769 n := mask_bits _
end Karttunen

namespace Karttunen.GeometryReduction
open OMA.S_oeis_a303769 Karttunen

def H1 : Prop := ∀ n i, i∈state n → state (n+1) = (state n).erase i →
  ∀ j∈state n, ∀ k∈state n, j < i → k < i → j=k

def H2 : Prop := ∀ n, state n ⊆ state (n+1) →
  ∀ U ⊆ state n, ∃ j≤n, state j=U

theorem main (h₁ : H1) (h₂ : H2) : type_of% @OMA.S_oeis_a303769.main := by
  have val (n) : a303762 n = sqval (state n) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero => simp [a303762,histB,state,a303769,histA,bits,sqval]
      | succ n =>
        have prev := ih n (by omega)
        apply lift_step (histA n) (histB n) (state n) (state (n+1))
        · exact (mask_state n).symm
        · exact prev
        · intro U
          rw [histB_mem,histA_mem]
          constructor
          · rintro ⟨j,hj,eq⟩
            rw [ih j (by omega)] at eq
            exact ⟨j,hj,(mask_state j).symm.trans (congrArg mask (sqval_inj eq))⟩
          · rintro ⟨j,hj,eq⟩
            have e := (mask_state j).trans eq
            exact ⟨j,hj,(ih j (by omega)).trans (congrArg sqval (mask_inj e))⟩
        · exact (histA_mem ..).mpr ⟨n,le_rfl,(mask_state n).symm⟩
        · exact mask_state (n+1)
        · exact h₁ n
        · intro sub U hU
          obtain ⟨j,hj,rfl⟩ := h₂ n sub U hU
          exact (histA_mem ..).mpr ⟨j,hj,(mask_state j).symm⟩
  intro n
  rw [val, a048675_sqval, mask_state]
end Karttunen.GeometryReduction

-- Transfer
namespace Karttunen
open OMA.S_oeis_a303769 Karttunen.GeometryReduction

/-- Arbitrarily long valid traces suffice. Each one can use its own finite number
of bit positions, and independently choose any extension beyond its last step. -/
theorem from_finite_traces
    (cert : ∀ N : ℕ, ∃ T : ℕ → Finset ℕ, T 0=∅ ∧ (∀ n < N, allowed T n) ∧
      (∀ n < N, ∀ i∈T n, T (n+1)=(T n).erase i →
        ∀ j∈T n, ∀ k∈T n, j < i → k < i → j=k) ∧
      (∀ n < N, T n ⊆ T (n+1) → ∀ U ⊆ T n, occurred T n U)) :
    type_of% @OMA.S_oeis_a303769.main := by
  apply Karttunen.GeometryReduction.main
  · intro n i
    obtain ⟨T,init,moves,down,_⟩ := cert (n+1)
    have e : ∀ j≤n+1, state j=T j := additive_prefix init moves
    rw [e n (by omega),e (n+1) le_rfl]
    exact down n (by omega) i
  · intro n
    obtain ⟨T,init,moves,_,up⟩ := cert (n+1)
    have e : ∀ j≤n+1, state j=T j := additive_prefix init moves
    rw [e n (by omega),e (n+1) le_rfl]
    intro sub U hU
    obtain ⟨j,hj,eq⟩ := up n (by omega) sub U hU
    exact ⟨j,hj,(e j (by omega)).trans eq⟩
end Karttunen

-- SortedWalk
namespace KarttunenTrace
open Karttunen

def past (S : Finset Node) (p : Node) (U : Finset ℕ) : Prop :=
  ∃ j, (j,mask U) ∈ S ∧ Weak (j,mask U) p

def localMove (S : Finset Node) (p q : Node) : Prop :=
  (∃ i ∈ bits p.2, bits q.2 = (bits p.2).erase i ∧
     (∀ f ∈ bits p.2, f < i → past S p ((bits p.2).erase f)) ∧
     (∀ f ∈ bits p.2, ∀ g ∈ bits p.2, f < i → g < i → f=g)) ∨
  (∃ i, i ∉ bits p.2 ∧ bits q.2 = insert i (bits p.2) ∧
     (∀ U ⊆ bits p.2, past S p U) ∧
     (∀ f, f ∉ bits p.2 → f < i → past S p (insert f (bits p.2))))

private def entry (S : Finset Node) (i : ℕ) : Node := if h : i < (trace S).length then (trace S)[i] else (0,0)
private def walk (S : Finset Node) (i : ℕ) := bits (entry S i).2

private theorem entry_at {S : Finset Node} {i : ℕ} (hi : i < (trace S).length) :
    entry S i = (trace S)[i] := by simp only [entry, dif_pos hi]

private theorem occurred_past {S : Finset Node} {i : ℕ} (hi : i < (trace S).length) (U) :
    occurred (walk S) i U ↔ past S (entry S i) U := by
  rw [past, entry_at hi, ← seen_iff S i (mask U) hi]
  constructor
  · rintro ⟨k,hk,e⟩
    apply List.mem_map.mpr
    have hk' : k < (trace S).length := by omega
    refine ⟨(trace S)[k], ?_, ?_⟩
    · apply List.mem_iff_getElem.mpr
      exact ⟨k, by simp only [List.length_take,lt_min_iff]; omega, by simp⟩
    · change bits (entry S k).2 = U at e
      rw [entry_at hk'] at e
      rw [←e,mask_bits]
  · intro mem
    obtain ⟨p,hm,eq⟩ := List.mem_map.mp mem
    obtain ⟨k,hk,e⟩ := List.mem_iff_getElem.mp hm
    simp only [List.length_take,lt_min_iff] at hk
    have ep : (trace S)[k] = p := by simpa using e
    refine ⟨k,by omega,?_⟩
    rw [walk,entry_at hk.2,ep,eq,bits_mask]

theorem finiteWalk (S : Finset Node) (N : ℕ) (enough : N < S.card)
    (zero_mem : (0,0) ∈ S) (zero_unique : ∀ u, (0,u) ∈ S → u=0)
    (uniq : ∀ p∈S, ∀ q∈S, p.2=q.2 → p.1=q.1)
    (move : ∀ p∈S, ∀ q∈S, Before p q →
      (¬ ∃ z∈S, Before p z ∧ Before z q) → localMove S p q) :
    ∃ T : ℕ → Finset ℕ, T 0=∅ ∧ (∀ n < N, allowed T n) ∧
      (∀ n < N, ∀ i∈T n, T (n+1)=(T n).erase i →
        ∀ j∈T n, ∀ k∈T n, j < i → k < i → j=k) ∧
      (∀ n < N, T n ⊆ T (n+1) → ∀ U ⊆ T n, occurred T n U) := by
  have len : N < (trace S).length := by simpa using enough
  have mem (n) (hn : n < (trace S).length) : entry S n ∈ S := by
    rw [entry_at hn, ←mem_trace]; exact List.getElem_mem ..
  have eq0 : entry S 0 = (0,0) := by
    have h0 : 0 < (trace S).length := by omega
    have hm := mem 0 h0
    have small := first_minimal S h0 (0,0) zero_mem
    rw [←entry_at h0] at small
    have fk : (entry S 0).1 = 0 := by unfold Before at small; simp at small; omega
    have e : (entry S 0) = (0,(entry S 0).2) := Prod.ext fk rfl
    exact Prod.ext fk (zero_unique _ (e ▸ hm))
  have pair (n) (hn : n < N) : localMove S (entry S n) (entry S (n+1)) := by
    have hi : n+1 < (trace S).length := by omega
    apply move _ (mem _ (by omega)) _ (mem _ hi)
    · rw [entry_at (by omega : n < (trace S).length), entry_at hi]; exact (adjacent S n hi).1
    · rw [entry_at (by omega : n < (trace S).length), entry_at hi]; exact (adjacent S n hi).2
  have fresh (n) (hn : n < N) : ¬ occurred (walk S) n (walk S (n+1)) := by
    rintro ⟨j,hj,e⟩
    have hi : n+1 < (trace S).length := by omega
    have hj' : j < (trace S).length := by omega
    have snd := congrArg mask e
    simp only [walk,mask_bits] at snd
    have same := Prod.ext (uniq _ (mem _ hj') _ (mem _ hi) snd) snd
    have lt := List.pairwise_iff_getElem.mp (trace_pairwise S) j (n+1) hj' hi (by omega)
    rw [←entry_at hj', ←entry_at hi,same] at lt
    unfold Before at lt; omega
  have past_seen (n) (hn : n < N) (U) := (occurred_past (S := S) (i := n) (by omega) U).mpr
  refine ⟨walk S,by simp [walk,eq0,bits],?_,?_,?_⟩
  · intro n hn
    refine ⟨fresh n hn,?_⟩
    rcases pair n hn with ⟨i,hi,e,h,_⟩ | ⟨i,hi,e,h,g⟩
    · exact Or.inl ⟨_,hi,e,fun j hj lt => past_seen n hn _ (h j hj lt)⟩
    · exact Or.inr ⟨_,hi,e,fun j _ => past_seen n hn _ (h _ (Finset.erase_subset ..)),
          fun j hj lt => past_seen n hn _ (g j hj lt)⟩
  · intro n hn i hi e j hj k hk ji ki
    change bits (entry S (n+1)).2 = (bits (entry S n).2).erase i at e
    change i ∈ bits (entry S n).2 at hi
    rcases pair n hn with ⟨v,hv,eq,_,g⟩ | ⟨v,hv,eq,_,_⟩
    · have ev : i=v := by
        by_contra h
        have vi : v ∈ (bits (entry S n).2).erase i := Finset.mem_erase.mpr ⟨Ne.symm h,hv⟩
        rw [←e,eq] at vi; exact Finset.notMem_erase _ _ vi
      subst v;exact g _ hj _ hk ji ki
    · have vi : i ∈ insert v (bits (entry S n).2) := Finset.mem_insert_of_mem hi
      rw [←eq,e] at vi;exact False.elim (Finset.notMem_erase _ _ vi)
  · intro n hn sub U hU
    rcases pair n hn with ⟨i,hi,e,_,_⟩ | ⟨_,_,_,h,_⟩
    · have bad := sub hi
      change i ∈ bits (entry S (n+1)).2 at bad
      rw [e] at bad;exact False.elim (Finset.notMem_erase _ _ bad)
    · exact past_seen n hn _ (h _ hU)

end KarttunenTrace

-- Finish
namespace Karttunen.Cert
open Karttunen.Automata KarttunenTrace
open Karttunen OMA.S_oeis_a303769

private theorem was_seen {l : ℕ} {k x y : Tape l} (h : seen k x y) :
    past (nodes l) (value k,value x) (support y) := by
  simpa only [past,mask_support] using (past_value.1 h)

private def ij_lt {f g : ℕ} (h : f<g) : (2:ℕ)^f < 2^g := Nat.pow_lt_pow_right (by decide +kernel) h

private theorem initialLow {l : ℕ} {k x i : Tape l} {a : ℕ}
    (hb : block k x) (hm : rembit k x i) (hi : value i=2^a) (ha : a<2*l)
    {f g : ℕ} (hf : f∈support x) (hg : g∈support x) (hfa : f<a) (hga : g<a) : f=g := by
  obtain ⟨s,os,vs⟩ := one_exists l f (by omega)
  obtain ⟨t,ot,vt⟩ := one_exists l g (by omega)
  have subs : sub s x := (sub_support _ _).2 (by rw [single_support vs]; simpa using hf)
  have subt : sub t x := (sub_support _ _).2 (by rw [single_support vt]; simpa using hg)
  have ls : lt s i := (lt_value _ _).2 (by rw [vs,hi];exact ij_lt hfa)
  have lt' : lt t i := (lt_value _ _).2 (by rw [vt,hi];exact ij_lt hga)
  have eq := (eq_value _ _).1 (checkLowTwo_all x i s t
    ⟨checkLow_all k x i ⟨hb,hm⟩,⟨⟨os,subs⟩,ls⟩,⟨ot,subt⟩,lt'⟩)
  have e : ({f}:Finset ℕ)={g} := (single_support vs).symm.trans ((congrArg support eq).trans (single_support vt))
  simpa using e

theorem certified_move (l : ℕ) (p : Node) (hp : p∈nodes l) (q : Node) (hq : q∈nodes l)
    (ho : Before p q) (gap : ¬∃ z∈nodes l,Before p z ∧ Before z q) : localMove (nodes l) p q := by
  obtain ⟨a,b⟩ := p
  obtain ⟨c,d⟩ := q
  obtain ⟨k,x,hx,rfl,rfl⟩ := nodes_iff.1 hp
  obtain ⟨j,y,hy,rfl,rfl⟩ := nodes_iff.1 hq
  rcases adjacent_move hx hy ho gap with ⟨i,hr,ey,hs⟩ | ⟨hu,i,hl,ey,hs⟩
  · obtain ⟨a,ha,ei⟩ := one_power i (checkDelSingle_all k x i hr)
    have hi := single_support ei
    have has : a∈support x := by simpa [hi] using (sub_support _ _).1 hs
    have hmove : support y = (support x).erase a := by
      rw [(eq_value _ _).1 ey]
      change support (tapeDiff x i) = _
      rw [support_diff,hi,Finset.sdiff_singleton_eq_erase]
    refine Or.inl ⟨a,has,hmove,?_,?_⟩
    · intro f hf hfa
      change f∈support x at hf
      obtain ⟨t,ot,vt⟩ := one_exists l f (by omega)
      have he : support t ⊆ support x := by rw [single_support vt]; simpa using hf
      have hv : value t < value i := by rw [vt,ei];exact ij_lt hfa
      have pr := was_seen (lower_erase hx hr ot hv he)
      rw [support_diff,single_support vt,Finset.sdiff_singleton_eq_erase] at pr
      exact pr
    · intro f hf g hg hfa hga
      exact initialLow hx hr ei ha hf hg hfa hga
  · obtain ⟨a,ha,ei⟩ := one_power i (checkAddSingle_all k x i hl)
    have hi := single_support ei
    have has : a∉support x := by simpa [hi] using (disjoint_support _ _).1 hs
    have hmove : support y = insert a (support x) := by
      rw [(eq_value _ _).1 ey]
      change support (tapeOr x i) = _
      rw [support_or,hi,Finset.union_singleton]
    refine Or.inr ⟨a,has,hmove,?_,?_⟩
    · intro U hU
      obtain ⟨z,ez⟩ := exists_subtape hU
      exact ez ▸ was_seen (up_closed hu (ez ▸ hU))
    · intro f hf hfa
      change f∉support x at hf
      obtain ⟨t,ot,vt⟩ := one_exists l f (by omega)
      have he : Disjoint (support t) (support x) := by rw [single_support vt]; simpa using hf
      have hv : value t < value i := by rw [vt,ei];exact ij_lt hfa
      have pr := was_seen (lower_insert hu hl ot hv he)
      rw [support_or,single_support vt,Finset.union_singleton] at pr
      exact pr

theorem source_solution : type_of% @OMA.S_oeis_a303769.main := by
  apply Karttunen.from_finite_traces
  intro N
  let l := N+1
  apply finiteWalk (nodes l) N (by have := enough_nodes l; omega) (first_node l)
    (fun y hy => only_zero hy)
  · rintro ⟨a,x⟩ hp ⟨b,y⟩ hq h
    dsimp at h
    subst y
    exact nodes_unique hp hq
  · exact certified_move l

end Karttunen.Cert

theorem OMA.rootSolution_oeis_a303769 : type_of% @OMA.S_oeis_a303769.main :=
  Karttunen.Cert.source_solution

namespace Karttunen.Cert
open Karttunen.Automata KarttunenTrace
open Karttunen OMA.S_oeis_a303769

-- The certificate of `source_solution` above, stated for every trace length.
theorem certAll (N : ℕ) : ∃ T : ℕ → Finset ℕ, T 0=∅ ∧ (∀ n < N, Karttunen.allowed T n) ∧
      (∀ n < N, ∀ i∈T n, T (n+1)=(T n).erase i →
        ∀ j∈T n, ∀ k∈T n, j < i → k < i → j=k) ∧
      (∀ n < N, T n ⊆ T (n+1) → ∀ U ⊆ T n, Karttunen.occurred T n U) := by
  let l := N+1
  apply finiteWalk (nodes l) N (by have := enough_nodes l; omega) (first_node l)
    (fun y hy => only_zero hy)
  · rintro ⟨a,x⟩ hp ⟨b,y⟩ hq h
    dsimp at h
    subst y
    exact nodes_unique hp hq
  · exact certified_move l

-- The two geometric properties, exactly as derived inside `from_finite_traces` above.
theorem geomH1 : Karttunen.GeometryReduction.H1 := by
  intro n i
  obtain ⟨T,init,moves,down,_⟩ := certAll (n+1)
  have e : ∀ j≤n+1, Karttunen.state j=T j := Karttunen.additive_prefix init moves
  rw [e n (by omega),e (n+1) le_rfl]
  exact down n (by omega) i

theorem geomH2 : Karttunen.GeometryReduction.H2 := by
  intro n
  obtain ⟨T,init,moves,_,up⟩ := certAll (n+1)
  have e : ∀ j≤n+1, Karttunen.state j=T j := Karttunen.additive_prefix init moves
  rw [e n (by omega),e (n+1) le_rfl]
  intro sub U hU
  obtain ⟨j,hj,eq⟩ := up n (by omega) sub U hU
  exact ⟨j,hj,(e j (by omega)).trans eq⟩

end Karttunen.Cert

-- `state n` is `bits (a303769 n)` = `(a303769 n).bitIndices.toFinset`, so the step is the same statement.
theorem OMA.solution : OMA.R_oeis_a303769_R1.H2 := Karttunen.Cert.geomH2
