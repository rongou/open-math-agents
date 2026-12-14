import OMAReductions.R_oeis_a179831_R1
namespace A179831
open OMA.S_oeis_a179831
inductive Tree
  | tip
  | node (left right : Tree)
  deriving DecidableEq
open A179831.Tree
def bud : Tree := node tip tip
def size : Tree → ℕ
  | tip => 0
  | node l r => size l + size r + 1
def rearrange : Tree → Tree × (Tree → Tree)
  | tip => (tip, id)
  | node l r =>
    let a := rearrange l
    let b := rearrange r
    (a.2 (match r with | tip => bud | node _ _ => node b.1 tip),
     fun s => match l with | tip => node tip (b.2 s) | node _ _ => node (b.2 s) a.1)
def U (t : Tree) : Tree := (rearrange t).1
def J (t s : Tree) : Tree := (rearrange t).2 s
def V (t : Tree) : Tree := J t bud
def H (t : Tree) : Tree := U (V t)
@[simp] lemma U_tip : U tip = tip := rfl
@[simp] lemma U_node_tip (l : Tree) : U (node l tip) = V l := rfl
@[simp] lemma U_node_node (l r s : Tree) :
    U (node l (node r s)) = J l (node (U (node r s)) tip) := rfl
@[simp] lemma J_tip (s : Tree) : J tip s = s := rfl
@[simp] lemma J_node_tip (r s : Tree) : J (node tip r) s = node tip (J r s) := rfl
@[simp] lemma J_node_node (a b r s : Tree) :
    J (node (node a b) r) s = node (J r s) (U (node a b)) := rfl
lemma size_rearrange (t : Tree) :
    size (U t) = size t ∧ ∀ s, size (J t s) = size t + size s := by
  induction t with
  | tip => simp [size]
  | node l r ihl ihr =>
    constructor
    · cases r with
      | tip => simp [V, ihl.2, bud, size]
      | node a b =>
        simp only [U_node_node, ihl.2, size, Nat.add_zero]
        have hh := ihr.1
        simp only [size] at hh
        omega
    · intro s
      cases l with
      | tip => simp [ihr.2, size]; omega
      | node a b =>
        simp only [J_node_node, ihr.2, size]
        have hh := ihl.1
        simp only [size] at hh
        omega
lemma size_V (t : Tree) : size (V t) = size t + 1 := (size_rearrange t).2 bud
lemma V_ne_tip (t : Tree) : V t ≠ tip := by
  intro h
  have hh := size_V t
  rw [h] at hh
  simp [size] at hh
def code : Tree → List ℕ
  | tip => [0]
  | node l r => code r ++ code l ++ [1]
def tailCode : Tree → List ℕ
  | tip => []
  | node l r => tailCode r ++ code l ++ [1]
def headCode : Tree → List ℕ
  | tip => []
  | node l r => code r ++ code l
lemma code_tail (t : Tree) : code t = 0 :: tailCode t := by
  induction t with
  | tip => rfl
  | node l r _ hr => simp [code, tailCode, hr]
lemma length_code (t : Tree) : (code t).length = 2 * size t + 1 := by
  induction t with
  | tip => rfl
  | node l r hl hr =>
    simp only [code, size, List.length_append, List.length_cons, List.length_nil, hl, hr]
    omega
lemma code_lt (t : Tree) {x : ℕ} (hx : x ∈ code t) : x < 2 := by
  induction t with
  | tip => simp [code] at hx; omega
  | node l r ihl ihr =>
    simp only [code, List.mem_append, List.mem_singleton] at hx
    rcases hx with (h | h) | rfl
    · exact ihr h
    · exact ihl h
    · decide
def expand (d : List ℕ) : List ℕ := d.flatMap (fun x => [x % 2, x / 2])
def pairCodes : Tree → List ℕ × List ℕ
  | tip => ([], [])
  | node l r =>
    let a := pairCodes l
    let b := pairCodes r
    ((match r with | tip => [0] | node _ _ => b.1 ++ [1]) ++ a.2,
     b.2 ++ (match l with | tip => [2] | node _ _ => a.1 ++ [3]))
def hp (t : Tree) : List ℕ := (pairCodes t).1
def tp (t : Tree) : List ℕ := (pairCodes t).2
@[simp] lemma hp_tip : hp tip = [] := rfl
@[simp] lemma hp_node_tip (l : Tree) : hp (node l tip) = [0] ++ tp l := rfl
@[simp] lemma hp_node_node (l a b : Tree) :
    hp (node l (node a b)) = (hp (node a b) ++ [1]) ++ tp l := rfl
@[simp] lemma tp_tip : tp tip = [] := rfl
@[simp] lemma tp_node_tip (r : Tree) : tp (node tip r) = tp r ++ [2] := rfl
@[simp] lemma tp_node_node (a b r : Tree) :
    tp (node (node a b) r) = tp r ++ (hp (node a b) ++ [3]) := rfl
lemma expand_append (a b : List ℕ) : expand (a ++ b) = expand a ++ expand b := by
  simp [expand]
@[simp] lemma expand_zero : expand [0] = [0, 0] := rfl
@[simp] lemma expand_one : expand [1] = [1, 0] := rfl
@[simp] lemma expand_two : expand [2] = [0, 1] := rfl
@[simp] lemma expand_three : expand [3] = [1, 1] := rfl
lemma expand_pairs (t : Tree) :
    expand (hp t) = headCode t ∧ expand (tp t) = tailCode t := by
  induction t with
  | tip => exact ⟨rfl, rfl⟩
  | node l r ihl ihr =>
    constructor
    · cases r with
      | tip => rw [hp_node_tip, expand_append, expand_zero, ihl.2]; simp [headCode, code, code_tail l]
      | node a b =>
        rw [hp_node_node, expand_append, expand_append, ihr.1, ihl.2]
        simp [headCode, code, code_tail l, List.append_assoc]
    · cases l with
      | tip => simp [expand_append, ihr.2, tailCode, code]
      | node a b =>
        rw [tp_node_node, expand_append, expand_append, ihr.2, ihl.1]
        simp [tailCode, headCode, code, List.append_assoc]
lemma pair_lt (t : Tree) :
    (∀ x ∈ hp t, x < 4) ∧ (∀ x ∈ tp t, x < 4) := by
  induction t with
  | tip => simp
  | node l r ihl ihr =>
    constructor
    · cases r <;> simp <;> grind
    · cases l <;> simp <;> grind
end A179831
namespace A179831
open OMA.S_oeis_a179831 A179831.Tree
def w (t : Tree) : Word := ⟨Nat.ofDigits 2 (code t), (code t).length⟩
@[simp] lemma w_tip : w tip = leaf := rfl
@[simp] lemma w_node (l r : Tree) : w (node l r) = fork (w l) (w r) := by
  simp only [w, code, fork, Nat.ofDigits_append, Nat.ofDigits_singleton, List.length_append,
    List.length_cons, List.length_nil]
  congr 1 <;> ring
def mirror : Tree → Tree
  | tip => tip
  | node l r => node (mirror r) (mirror l)
def mw (t : Tree) : Word := w (mirror t)
@[simp] lemma mw_tip : mw tip = leaf := rfl
@[simp] lemma mw_node (l r : Tree) : mw (node l r) = fork (mw r) (mw l) := w_node _ _
@[simp] lemma mw_bud : mw bud = fork leaf leaf := rfl
lemma mirror_mirror (t : Tree) : mirror (mirror t) = t := by
  induction t <;> simp [mirror, *]
lemma pair_fold (t : Tree) :
    (∀ ss, t ≠ tip → (hp t).foldl (fun ss a => baseFourStep a ss) ss = mw (U t) :: ss) ∧
    (∀ s ss, (tp t).foldl (fun ss a => baseFourStep a ss) (mw s :: ss) = mw (J t s) :: ss) := by
  classical
  induction t with
  | tip => simp
  | node l r ihl ihr =>
    constructor
    · intro ss _
      cases r with
      | tip => simpa [baseFourStep, V] using ihl.2 bud ss
      | node a b =>
        have hh := ihr.1 ss (by simp)
        simp only [hp_node_node, List.foldl_append, List.foldl_cons, List.foldl_nil, U_node_node]
        rw [hh]
        rw [show baseFourStep 1 (mw (U (node a b)) :: ss) =
          mw (node (U (node a b)) tip) :: ss by simp [baseFourStep]]
        exact ihl.2 (node (U (node a b)) tip) ss
    · intro s ss
      cases l with
      | tip =>
        simp only [tp_node_tip, List.foldl_append, List.foldl_cons, List.foldl_nil, J_node_tip]
        rw [ihr.2 s ss]
        simp [baseFourStep]
      | node a b =>
        have hh := ihl.1 (mw (J r s) :: ss) (by simp)
        simp only [tp_node_node, List.foldl_append, List.foldl_cons, List.foldl_nil, J_node_node]
        rw [ihr.2 s ss, hh]
        simp [baseFourStep]
lemma reflect_fold (t : Tree) (ss : List Word) :
    (code t).foldl reflectionStep ss = w (mirror t) :: ss := by
  induction t generalizing ss with
  | tip => rfl
  | node l r ihl ihr => simp [code, List.foldl_append, ihl, ihr, mirror, reflectionStep]
lemma binary_div (t : Tree) : (w t).bits / 2 = Nat.ofDigits 2 (tailCode t) := by
  simp only [w, code_tail t, Nat.ofDigits_cons]
  omega
lemma digits_tail (t : Tree) : Nat.digits 2 ((w t).bits / 2) = tailCode t := by
  rw [binary_div]
  apply Nat.digits_ofDigits 2 (by decide)
  · intro x hx
    apply code_lt t
    rw [code_tail]
    exact List.mem_cons_of_mem _ hx
  · intro h
    cases t with
    | tip => exact False.elim (h rfl)
    | node l r => simp [tailCode, List.append_assoc]
lemma of_expand (d : List ℕ) (hd : ∀ a ∈ d, a < 4) :
    Nat.ofDigits 2 (expand d ++ [1]) = Nat.ofDigits 4 (d ++ [1]) := by
  induction d with
  | nil => rfl
  | cons a d ih =>
    have ha := hd a List.mem_cons_self
    have ht : ∀ a ∈ d, a < 4 := fun a h => hd a (List.mem_cons_of_mem _ h)
    have harr : expand (a :: d) = (a % 2) :: (a / 2) :: expand d := rfl
    simp only [harr, List.cons_append, Nat.ofDigits_cons, ih ht]
    omega
lemma ofDigits_append_one_pos (d : List ℕ) : 0 < Nat.ofDigits 4 (d ++ [1]) := by
  rw [Nat.ofDigits_append]
  simp
lemma scan_digits (d : List ℕ) (ss : List Word) (hd : ∀ a ∈ d, a < 4) :
    baseFourScan (Nat.ofDigits 4 (d ++ [1])) ss = d.foldl (fun ss a => baseFourStep a ss) ss := by
  induction d generalizing ss with
  | nil => rw [show Nat.ofDigits 4 ([] ++ [1]) = 1 from rfl, baseFourScan]; rfl
  | cons a d ih =>
    have ha := hd a List.mem_cons_self
    have ht : ∀ a ∈ d, a < 4 := fun a h => hd a (List.mem_cons_of_mem _ h)
    simp only [List.cons_append, Nat.ofDigits_cons, List.foldl_cons]
    have hpos := ofDigits_append_one_pos d
    rw [baseFourScan, if_neg (by omega),
      show (a + 4 * Nat.ofDigits 4 (d ++ [1])) / 4 =
        Nat.ofDigits 4 (d ++ [1]) by omega,
      show (a + 4 * Nat.ofDigits 4 (d ++ [1])) % 4 = a by omega]
    exact ih _ ht
def row (x y : Tree) : ℕ := Nat.ofDigits 2 (code y ++ code x ++ [1, 1])
lemma row_div (x y : Tree) (hx : x ≠ tip) :
    row x y / 2 = Nat.ofDigits 2 (expand (tp y ++ hp x ++ [3]) ++ [1]) := by
  have hc : code x = headCode x ++ [1] := by cases x <;> simp_all [code, headCode]
  simp only [row, code_tail y, List.cons_append, Nat.ofDigits_cons]
  have ee : tailCode y ++ code x ++ [1, 1] = expand (tp y ++ hp x ++ [3]) ++ [1] := by
    rw [expand_append, expand_append, (expand_pairs y).2, (expand_pairs x).1, expand_three, hc]
    simp [List.append_assoc]
  rw [ee]
  omega
lemma step_row (x y : Tree) (hx : x ≠ tip) :
    rowStep (row x y) = row (V y) (U x) := by
  classical
  have hlt : ∀ a ∈ tp y ++ hp x ++ [3], a < 4 := by
    have a := (pair_lt y).2
    have b := (pair_lt x).1
    simp only [List.mem_append, List.mem_singleton]
    grind
  have hfold := (pair_fold x).1 [mw (V y)] hx
  have hscan : baseFourScan (row x y / 2) [fork leaf leaf] =
      [mw (node (V y) (U x))] := by
    rw [row_div x y hx, of_expand _ hlt, scan_digits _ _ hlt]
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [← mw_bud, (pair_fold y).2 bud [], ← show V y = J y bud from rfl, hfold]
    simp [baseFourStep]
  have href := reflect_fold (mirror (node (V y) (U x))) []
  rw [mirror_mirror] at href
  rw [code_tail, List.foldl_cons] at href
  simp only [reflectionStep] at href
  rw [rowStep, hscan]
  simp only [List.headD_cons, mw, digits_tail, href]
  have hr : row (V y) (U x) =
      Nat.ofDigits 2 (code (node (V y) (U x)) ++ [1]) := by
    simp [row, code, List.append_assoc]
  rw [hr, binary_div, code_tail (node (V y) (U x)), List.cons_append]
  simp only [Nat.ofDigits_cons, Nat.ofDigits_append, Nat.ofDigits_nil, zero_add, mul_zero, add_zero, mul_one]
  ring
end A179831
namespace A179831
open OMA.S_oeis_a179831 A179831.Tree
def advance (t : Tree) : Tree := H (H t)
lemma step_twice (t : Tree) :
    (rowStep^[2]) (row (V t) t) = row (V (H t)) (H t) := by
  change rowStep (rowStep (row (V t) t)) = _
  rw [step_row _ _ (V_ne_tip t), step_row _ _ (V_ne_tip t)]
  rfl
lemma step_four (t : Tree) :
    (rowStep^[4]) (row (V t) t) = row (V (advance t)) (advance t) := by
  rw [show 4 = 2 + 2 by decide, Function.iterate_add_apply, step_twice, step_twice]
  rfl
def orbit (n : ℕ) : Tree := (advance^[n]) tip
lemma orbit_succ (n : ℕ) : orbit (n + 1) = advance (orbit n) :=
  Function.iterate_succ_apply' advance n tip
lemma orbit_row (n : ℕ) :
    (rowStep^[4 * n]) 56 = row (V (orbit n)) (orbit n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 4 * (n + 1) = 4 + 4 * n by omega, Function.iterate_add_apply, ih,
      step_four, orbit_succ]
lemma orbit_size (n : ℕ) : size (orbit n) = 2 * n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [orbit_succ, advance, H, (size_rearrange _).1, size_V, ih]; omega
lemma digits_bit (xs : List ℕ) (k : ℕ) (h : ∀ x ∈ xs, x < 2) :
    (Nat.ofDigits 2 xs).testBit k = decide (xs.getD k 0 = 1) := by
  induction xs generalizing k with
  | nil => simp
  | cons a xs ih =>
    have ha := h a List.mem_cons_self
    have ht : ∀ x ∈ xs, x < 2 := fun x h' => h x (List.mem_cons_of_mem _ h')
    cases k with
    | zero =>
      simp only [Nat.testBit_eq_decide_div_mod_eq, Nat.pow_zero, Nat.div_one,
        Nat.ofDigits_cons, List.getD_cons_zero]
      rw [show (a + 2 * Nat.ofDigits 2 xs) % 2 = a by omega]
    | succ k =>
      rw [Nat.testBit_succ, Nat.ofDigits_cons,
        show (a + 2 * Nat.ofDigits 2 xs) / 2 = Nat.ofDigits 2 xs by omega,
        ih _ ht]
      rfl
def flag (t : Tree) : Bool := decide ((code (V t)).getD 4 0 = 1)
lemma entry_flag (n : ℕ) (hn : 0 < n) : entry n = flag (orbit n) := by
  rw [entry, orbit_row]
  unfold row flag
  rw [digits_bit]
  · rw [List.getD_eq_getElem?_getD, List.append_assoc, List.getElem?_append_right]
    · rw [length_code, orbit_size, show 4 * n + 5 - (2 * (2 * n) + 1) = 4 by omega,
        ← List.getD_eq_getElem?_getD, List.getD_append]
      rw [length_code, size_V, orbit_size]
      omega
    · rw [length_code, orbit_size]; omega
  · simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false]
    intro x
    rintro ((hx | hx) | rfl | rfl)
    · exact code_lt _ hx
    · exact code_lt _ hx
    · decide
    · decide
def C : Tree := node bud tip
end A179831
namespace A179831
open A179831.Tree
def seed040 : Tree := (node (node tip (node (node (node bud bud) (node (node (node (node (node tip (node
  (node tip (node (node (node tip bud) tip) (node (node tip C) (node (node (node (node tip (node (node
  (node (node C tip) tip) bud) bud)) C) tip) (node (node (node (node (node bud (node (node (node bud
  (node (node tip (node tip (node tip (node (node C tip) C)))) bud)) C) tip)) tip) tip) (node (node (node
  (node tip (node tip (node bud (node tip bud)))) tip) (node tip (node tip (node (node tip bud) tip))))
  tip)) tip))))) tip)) bud) (node bud (node tip (node tip (node tip bud))))) tip) tip)) tip)) tip)
def seed080 : Tree := (node (node tip (node (node (node (node (node C (node tip C)) (node tip (node (node
  (node bud (node tip (node tip (node tip (node (node (node (node tip (node bud (node (node (node (node
  (node bud (node (node (node tip (node (node tip bud) tip)) (node tip (node tip (node (node (node tip
  bud) bud) (node (node (node (node C tip) tip) tip) (node (node tip (node (node (node (node bud bud)
  (node (node (node (node C (node C tip)) (node (node bud C) tip)) tip) (node (node tip (node tip (node
  (node tip bud) (node (node (node C (node tip (node (node (node (node tip bud) (node tip bud)) (node tip
  (node (node (node tip (node (node (node tip (node tip (node tip (node (node tip (node bud bud)) (node
  (node tip C) tip))))) tip) (node tip bud))) tip) (node bud (node tip (node (node (node (node tip bud)
  tip) (node (node (node tip (node (node C tip) tip)) tip) tip)) tip)))))) tip))) C) tip)))) (node tip
  (node (node bud (node tip bud)) (node tip C)))))) bud) bud)) tip)))))) tip)) tip) C) tip) (node tip
  bud)))) tip) (node tip (node tip C))) tip))))) bud) tip))) bud) (node bud (node tip (node (node (node
  bud (node tip C)) tip) tip)))) tip)) tip)
def seed120 : Tree := (node (node tip (node (node tip (node tip (node tip (node bud (node (node (node
  (node (node (node (node (node tip bud) (node (node (node tip (node tip (node bud (node tip (node (node
  (node (node tip (node (node (node tip (node tip (node (node (node bud (node tip (node tip (node (node
  tip (node tip (node (node (node (node (node tip (node (node (node tip C) tip) (node tip (node (node
  (node tip (node tip bud)) C) bud)))) tip) (node (node tip (node tip (node (node (node tip (node (node
  (node tip (node bud C)) bud) tip)) tip) (node (node bud (node tip (node tip (node (node tip (node (node
  (node (node (node (node (node tip (node (node (node (node bud (node tip bud)) (node tip (node tip (node
  tip (node tip C))))) (node (node (node (node tip (node (node (node bud (node (node (node tip (node
  (node bud bud) bud)) tip) tip)) tip) tip)) tip) tip) bud)) tip)) (node (node (node (node tip (node C
  C)) (node (node tip (node (node (node tip (node tip bud)) tip) (node tip (node (node tip (node (node
  bud bud) (node tip (node (node (node tip C) tip) (node (node (node tip (node bud (node tip bud))) tip)
  (node tip bud)))))) (node tip (node (node tip (node tip (node tip (node tip bud)))) tip)))))) tip))
  (node tip bud)) bud)) tip) tip) (node tip (node (node (node tip (node bud (node tip (node (node tip
  (node (node (node tip (node C (node (node (node (node C bud) tip) tip) bud))) (node (node tip bud) C))
  bud)) tip)))) (node (node (node tip bud) tip) tip)) bud))) tip) tip)) (node tip (node tip bud))))))
  (node (node (node tip (node (node (node tip bud) (node (node tip (node tip bud)) tip)) (node bud (node
  bud C)))) (node tip (node tip bud))) tip))))) (node tip (node C tip)))) bud) tip))) bud)))) (node (node
  tip (node (node tip (node tip C)) tip)) tip)) tip))) tip) tip)) tip) tip) (node tip bud)))))) bud)
  tip)) tip) bud) tip) tip) tip) tip))))) tip)) tip)
end A179831
open A179831
open OMA.S_oeis_a179831
namespace A179831
open A179831.Tree
lemma orb (a b : ℕ) : orbit (a + b) = advance^[b] (orbit a) := by
  show advance^[a + b] tip = advance^[b] (advance^[a] tip)
  rw [Nat.add_comm, Function.iterate_add_apply]
lemma o40 : orbit 40 = seed040 := by decide +kernel
lemma o80 : orbit 80 = seed080 := by
  refine (orb 40 40).trans ?_
  rw [o40]
  decide +kernel
lemma o120 : orbit 120 = seed120 := by
  refine (orb 80 40).trans ?_
  rw [o80]
  decide +kernel
lemma f164 : flag (orbit 164) = false := by
  rw [show orbit 164 = advance^[44] (orbit 120) from orb 120 44, o120]
  decide +kernel
end A179831
theorem OMA.solution : OMA.R_oeis_a179831_R1.H1 := by
  show OMA.S_oeis_a179831.entry 164 = false
  rw [A179831.entry_flag 164 (by decide)]
  exact A179831.f164
