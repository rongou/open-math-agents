import OMAStatements.S_oeis_a221022

namespace OMAUnpack
def u (a : Nat) : List (Nat × Nat) → Nat
  | [] => a
  | (s, 0) :: r => u (Nat.shiftLeft a s) r
  | (s, 1) :: r => u (Nat.lor (Nat.shiftLeft a s) (Nat.sub (Nat.shiftLeft 1 s) 1)) r
  | (s, v) :: r => u (Nat.lor (Nat.shiftLeft a s) v) r
end OMAUnpack

/-!
# The equals-one maps of a four-column strip

OEIS A221022, conjectures of Colin Barker. The counting and row-word lemmas
adapt parts of the related A220749 proof in lefttosolve2/open-math-agents
pull request 70726. The six-neighbor transition, finite language certificates,
and resulting counts below concern A221022.
-/

namespace OMA.S_oeis_a221022

abbrev Row := Fin 4 → Fin 4

def same (a b : Fin 4) : ℕ := if a = b then 1 else 0

def horiz (c : Row) (j : Fin 4) : ℕ :=
  (if h : 0 < j.val then same (c ⟨j.val - 1, by omega⟩) (c j) else 0) +
  (if h : j.val + 1 < 4 then same (c ⟨j.val + 1, h⟩) (c j) else 0)

def above (p c : Row) (j : Fin 4) : ℕ :=
  same (p j) (c j) +
  (if h : j.val + 1 < 4 then same (p ⟨j.val + 1, h⟩) (c j) else 0)

def below (c d : Row) (j : Fin 4) : ℕ :=
  same (d j) (c j) +
  (if h : 0 < j.val then same (d ⟨j.val - 1, by omega⟩) (c j) else 0)

def startCounts (c : Row) (j : Fin 4) : ℕ := min 2 (horiz c j)

def cu (p c : Row) (j : Fin 4) : ℕ := min 2 (horiz c j + above p c j)

def rowMask (f : Fin 4 → ℕ) : ℕ :=
  (if f 0 = 1 then 1 else 0) + (if f 1 = 1 then 2 else 0) +
  (if f 2 = 1 then 4 else 0) + (if f 3 = 1 then 8 else 0)

def letter (u : Fin 4 → ℕ) (c d : Row) : ℕ := rowMask (fun j => u j + below c d j)

def lastLetter (u : Fin 4 → ℕ) : ℕ := rowMask u

def emitFrom (u : Fin 4 → ℕ) (c : Row) : List Row → List ℕ
  | [] => [lastLetter u]
  | d :: ds => letter u c d :: emitFrom (cu c d) d ds

def emitRows : List Row → List ℕ
  | [] => []
  | c :: cs => emitFrom (startCounts c) c cs

end OMA.S_oeis_a221022

namespace OMA.S_oeis_a221022

def minTransitions : ℕ := 0x0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f130f0f0f1a0f0f0f120f0f0f220f0f0f110f0f0f1e0f0f0f100f0f0f0f0f0f0f13110f0f1a1e0f0f12100f0f22240f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f11130f0f1e1a0f0f10120f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f110f0f0f1e0f0f0f100f0f0f240f0f0f130f0f0f1a0f0f0f120f0f0f0f0f0f0f11130f0f1e1a0f0f10120f0f24220f0f13110f0f1a1e0f0f12100f0f0f0f0f0f13110f0f1a1e0f0f12100f0f22240f0f11130f0f1e1a0f0f10120f0f0f0f0f0f11130f0f1e1a0f0f10120f0f24220f0f13110f0f1a1e0f0f12100f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f11130f1725230f2c10120f1624220f0f1311150f23252b0f1210140f22242a0f110f290f250f1d0f100f280f240f270f13110f2123250f0f12100f2022240f0f11131f0f2523260f10121c0f24220f0f11130f0f25230f0f10120f0f24220f0f130f0f0f230f0f0f120f0f0f220f0f0f13110f211a1e0f1d12100f200f0f0f0f11131f0f1e1a1d0f10121c0f0f0f0f0f130f1b0f1a0f190f120f180f0f0f0f0f11130f170f0f0f0f10120f160f0f0f0f1311150f0f0f0f0f1210140f0f0f0f0f13110f0f0f0f0f0f12100f0f0f0f0f0f110f0f0f0f0f0f0f100f0f0f0f0f0f0f0e0d0d0c0b0a09080706060504030201

def minTerminals : ℕ := 0xfff7fbb7bfff7dd7d77f7ffffffbfb979ffff76b6fff7dd7d77f7997fb9ff77f977fd77df76fffdf7ddfd77d7ddf9779799f6996966f9669699fffff96696996d77d6b969669b77b7fd7699f966f7ddf976f6b9f7b9fd77f9669

def dl (q m : ℕ) : ℕ := (minTransitions >>> (8 * (16 * q + m))) % 256

def fin (q f : ℕ) : Bool := minTerminals.testBit (16 * q + f)

def accD : ℕ → List ℕ → Bool
  | _, [] => false
  | q, [f] => decide (f < 16) && fin q f
  | q, m :: x :: w => decide (m < 16) && accD (dl q m) (x :: w)

theorem accD_cons2 (q m x : ℕ) (w : List ℕ) :
    accD q (m :: x :: w) = (decide (m < 16) && accD (dl q m) (x :: w)) := rfl

theorem accD_valid : ∀ (w : List ℕ) (q : ℕ), accD q w = true → w ≠ [] ∧ ∀ x ∈ w, x < 16
  | [], _, h => by simp [accD] at h
  | [f], q, h => by
      simp only [accD, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨by simp, by simpa using h.1⟩
  | m :: x :: w, q, h => by
      rw [accD_cons2, Bool.and_eq_true, decide_eq_true_eq] at h
      have ih := accD_valid (x :: w) _ h.2
      refine ⟨by simp, ?_⟩
      intro y hy
      rw [List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact h.1
      · exact ih.2 y hy

end OMA.S_oeis_a221022

namespace OMA.S_oeis_a221022

theorem startCounts_relabel (e : Fin 4 ≃ Fin 4) (c : Row) :
    startCounts (e ∘ c) = startCounts c := by
  funext j
  simp only [startCounts, horiz, same, Function.comp_apply, e.apply_eq_iff_eq]

theorem emitFrom_relabel (e : Fin 4 ≃ Fin 4) (u : Fin 4 → ℕ) (c : Row) (rest : List Row) :
    emitFrom u (e ∘ c) (rest.map (fun d => e ∘ d)) = emitFrom u c rest := by
  induction rest generalizing u c with
  | nil => rfl
  | cons d ds ih =>
    have hc : cu (e ∘ c) (e ∘ d) = cu c d := by
      funext j
      simp only [cu, horiz, above, same, Function.comp_apply, e.apply_eq_iff_eq]
    have hl : letter u (e ∘ c) (e ∘ d) = letter u c d := by
      simp only [letter, below, same, Function.comp_apply, e.apply_eq_iff_eq]
    simp only [List.map_cons, emitFrom, hc, hl, ih]

end OMA.S_oeis_a221022

namespace OMA.S_oeis_a221022

/- The conversion between colored arrays and words adapts kaceymon's A220749
   proof (open-math-agents pull request 70726) to six triangular-grid neighbors. -/

def rowsOf {n : ℕ} (A : Fin n × Fin 4 → Fin 4) : List Row :=
  List.ofFn fun i : Fin n => fun j => A (i, j)

def nbl {n : ℕ} (p : Fin n × Fin 4) : List (Fin n × Fin 4) :=
  (if h : 0 < p.2.val then [(p.1, ⟨p.2.val - 1, by omega⟩)] else []) ++
  (if h : p.2.val + 1 < 4 then [(p.1, ⟨p.2.val + 1, h⟩)] else []) ++
  (if h : 0 < p.1.val then [(⟨p.1.val - 1, by omega⟩, p.2)] else []) ++
  (if h : 0 < p.1.val ∧ p.2.val + 1 < 4 then
    [(⟨p.1.val - 1, by omega⟩, ⟨p.2.val + 1, h.2⟩)] else []) ++
  (if h : p.1.val + 1 < n then [(⟨p.1.val + 1, h⟩, p.2)] else []) ++
  (if h : p.1.val + 1 < n ∧ 0 < p.2.val then
    [(⟨p.1.val + 1, h.1⟩, ⟨p.2.val - 1, by omega⟩)] else [])

set_option maxHeartbeats 1000000 in
theorem mem_nbl {n : ℕ} (p q : Fin n × Fin 4) : q ∈ nbl p ↔ IsNbr p q := by
  obtain ⟨i, j⟩ := p
  obtain ⟨k, l⟩ := q
  have := i.isLt
  have := j.isLt
  have := k.isLt
  have := l.isLt
  by_cases a : 0 < i.val <;> by_cases b : i.val + 1 < n <;>
    by_cases c : 0 < j.val <;> by_cases d : j.val + 1 < 4 <;>
    simp [IsNbr, nbl, *, Prod.ext_iff, Fin.ext_iff] <;> omega

set_option maxHeartbeats 1000000 in
theorem nodup_nbl {n : ℕ} (p : Fin n × Fin 4) : (nbl p).Nodup := by
  obtain ⟨i, j⟩ := p
  have := i.isLt
  have := j.isLt
  by_cases a : 0 < i.val <;> by_cases b : i.val + 1 < n <;>
    by_cases c : 0 < j.val <;> by_cases d : j.val + 1 < 4 <;>
    simp [nbl, *, Prod.ext_iff, Fin.ext_iff] <;> omega

theorem len_dite {α : Type} (P : Prop) [Decidable P] (x : P → α) (f : α → Bool) :
    ((if h : P then [x h] else []).filter f).length =
      if h : P then (if f (x h) = true then 1 else 0) else 0 := by
  by_cases h : P
  · simp only [h, dite_true]
    by_cases hf : f (x h) = true <;> simp [hf]
  · simp [h]

theorem eqOne_iff {n : ℕ} (A : Fin n × Fin 4 → Fin 4) (i : Fin n) (j : Fin 4) :
    eqOneMap A (i, j) ↔
      horiz (fun l => A (i, l)) j +
        (if h : 0 < i.val then
           above (fun l => A (⟨i.val - 1, by omega⟩, l)) (fun l => A (i, l)) j
         else 0) +
        (if h : i.val + 1 < n then
           below (fun l => A (i, l)) (fun l => A (⟨i.val + 1, h⟩, l)) j
         else 0) = 1 := by
  have e : {q | IsNbr (i, j) q ∧ A q = A (i, j)} =
      ↑((nbl (i, j)).filter (fun q => decide (A q = A (i, j)))).toFinset := by
    ext q
    simp [mem_nbl]
  unfold eqOneMap
  rw [e, Set.ncard_coe_finset, List.toFinset_card_of_nodup ((nodup_nbl _).filter _)]
  simp only [nbl, List.filter_append, List.length_append, len_dite, decide_eq_true_eq]
  by_cases a : 0 < i.val <;> by_cases b : i.val + 1 < n <;>
    by_cases c : 0 < j.val <;> by_cases d : j.val + 1 < 4 <;>
    simp [horiz, above, below, same, *, Nat.add_assoc]

theorem tb4 : ∀ (b0 b1 b2 b3 : Bool) (j : Fin 4),
    (((if b0 = true then 1 else 0) + (if b1 = true then 2 else 0) + (if b2 = true then 4 else 0) +
      (if b3 = true then 8 else 0) : ℕ)).testBit j.val = (![b0, b1, b2, b3] j) := by
  decide

theorem tb_mask (f : Fin 4 → ℕ) (j : Fin 4) : (rowMask f).testBit j.val = true ↔ f j = 1 := by
  have h := tb4 (decide (f 0 = 1)) (decide (f 1 = 1)) (decide (f 2 = 1)) (decide (f 3 = 1)) j
  simp only [decide_eq_true_eq] at h
  unfold rowMask
  rw [h]
  fin_cases j <;> simp

def z0 : Row := fun _ => 0

theorem emitFrom_getD : ∀ (c : Row) (ds : List Row) (u : Fin 4 → ℕ) (i : ℕ),
    i < (c :: ds).length →
    (emitFrom u c ds).getD i 0 =
      rowMask (fun j =>
        (if i = 0 then u j else
          cu ((c :: ds).getD (i - 1) z0) ((c :: ds).getD i z0) j) +
        (if i + 1 < (c :: ds).length then
          below ((c :: ds).getD i z0) ((c :: ds).getD (i + 1) z0) j else 0))
  | c, [], u, i, hi => by
      have : i = 0 := by simpa using hi
      subst this
      simp [emitFrom, lastLetter]
  | c, d :: ds, u, 0, _ => by simp [emitFrom, letter]
  | c, d :: ds, u, i + 1, hi => by
      have ih := emitFrom_getD d ds (cu c d) i (by simpa using hi)
      rw [emitFrom, List.getD_cons_succ, ih]
      cases i <;> simp

theorem emitRows_getD (ds : List Row) (i : ℕ) (hi : i < ds.length) :
    (emitRows ds).getD i 0 =
      rowMask (fun j =>
        (if i = 0 then startCounts (ds.getD i z0) j else
          cu (ds.getD (i - 1) z0) (ds.getD i z0) j) +
        (if i + 1 < ds.length then below (ds.getD i z0) (ds.getD (i + 1) z0) j else 0)) := by
  cases ds with
  | nil => simp at hi
  | cons c ds =>
    rw [emitRows, emitFrom_getD _ _ _ _ hi]
    by_cases h : i = 0 <;> simp [h]

theorem sem {n : ℕ} (A : Fin n × Fin 4 → Fin 4) (i : Fin n) (j : Fin 4) :
    eqOneMap A (i, j) ↔ ((emitRows (rowsOf A)).getD i.val 0).testBit j.val = true := by
  have hlen : (rowsOf A).length = n := by simp [rowsOf]
  have hg : ∀ (k : ℕ) (hk : k < n), (rowsOf A).getD k z0 = fun j => A (⟨k, hk⟩, j) := by
    intro k hk
    rw [List.getD_eq_getElem _ _ (by rw [hlen]; exact hk)]
    simp [rowsOf]
  rw [emitRows_getD _ _ (by rw [hlen]; exact i.isLt), tb_mask, eqOne_iff, hlen, hg i.val i.isLt]
  have hu : (if i.val = 0 then startCounts (fun j => A (i, j)) j else
      cu ((rowsOf A).getD (i.val - 1) z0) (fun j => A (i, j)) j) =
      min 2 (horiz (fun j => A (i, j)) j + (if h : 0 < i.val then
      above (fun l => A (⟨i.val - 1, by omega⟩, l)) (fun l => A (i, l)) j else 0)) := by
    by_cases h : i.val = 0
    · simp [h, startCounts]
    · rw [if_neg h, dif_pos (Nat.pos_of_ne_zero h), hg (i.val - 1) (by omega), cu]
  have hd : (if i.val + 1 < n then below (fun j => A (i,j)) ((rowsOf A).getD (i.val+1) z0) j else 0) =
      (if h : i.val + 1 < n then below (fun j => A (i,j)) (fun l => A (⟨i.val+1,h⟩, l)) j else 0) := by
    by_cases h : i.val + 1 < n
    · rw [if_pos h, dif_pos h, hg (i.val+1) h]
    · simp [h]
  rw [hu, hd]
  omega

theorem emitFrom_length (ds : List Row) (u : Fin 4 → ℕ) (c : Row) :
    (emitFrom u c ds).length = ds.length + 1 := by
  induction ds generalizing u c with
  | nil => rfl
  | cons d ds ih => simp [emitFrom, ih]

theorem emitRows_length (ds : List Row) : (emitRows ds).length = ds.length := by
  cases ds with
  | nil => rfl
  | cons c ds => simp [emitRows, emitFrom_length]

theorem rowMask_lt (f : Fin 4 → ℕ) : rowMask f < 16 := by
  unfold rowMask
  split_ifs <;> decide

theorem emitFrom_lt (ds : List Row) (u : Fin 4 → ℕ) (c : Row) :
    ∀ m ∈ emitFrom u c ds, m < 16 := by
  induction ds generalizing u c with
  | nil => simpa [emitFrom, lastLetter] using rowMask_lt u
  | cons d ds ih =>
      intro m hm
      rcases List.mem_cons.mp hm with rfl | hh
      · exact rowMask_lt _
      · exact ih _ _ _ hh

theorem emitRows_lt (ds : List Row) : ∀ m ∈ emitRows ds, m < 16 := by
  cases ds with
  | nil => simp [emitRows]
  | cons c ds => exact emitFrom_lt ds (startCounts c) c

theorem a_card_of_lang (n : ℕ) (W : Finset (List ℕ)) (hW : ∀ w : List ℕ, w ∈ W ↔
    ∃ rows : List Row, rows.length = n ∧ w = emitRows rows) : a n = W.card := by
  have himg : Set.range (eqOneMap (n := n)) =
      (fun (w : List ℕ) (p : Fin n × Fin 4) => (w.getD p.1.val 0).testBit p.2.val = true) ''
        (↑W : Set (List ℕ)) := by
    ext M
    constructor
    · rintro ⟨A, rfl⟩
      refine ⟨emitRows (rowsOf A), (hW _).2 ⟨rowsOf A, by simp [rowsOf], rfl⟩, ?_⟩
      funext p
      exact (propext (sem A p.1 p.2)).symm
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨rows, hl, rfl⟩ := (hW w).1 hw
      subst hl
      refine ⟨fun p => rows.get p.1 p.2, ?_⟩
      have hr : rowsOf (fun p : Fin rows.length × Fin 4 => rows.get p.1 p.2) = rows := by
        unfold rowsOf
        exact List.ofFn_get rows
      funext p
      have hs := sem (fun p : Fin rows.length × Fin 4 => rows.get p.1 p.2) p.1 p.2
      rw [hr] at hs
      exact propext hs
  unfold a
  rw [himg, Set.InjOn.ncard_image, Set.ncard_coe_finset]
  intro w1 h1 w2 h2 h
  obtain ⟨r1, hr1, rfl⟩ := (hW w1).1 h1
  obtain ⟨r2, hr2, rfl⟩ := (hW w2).1 h2
  have hl1 := emitRows_length r1
  have hl2 := emitRows_length r2
  apply List.ext_getElem (by omega)
  intro k hk1 hk2
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases hb : b < 4
  · have := congrFun h (⟨k, by omega⟩, ⟨b, hb⟩)
    simp only [List.getD_eq_getElem _ _ hk1, List.getD_eq_getElem _ _ hk2, eq_iff_iff] at this
    exact Bool.eq_iff_iff.2 this
  · have hp : (16 : ℕ) ≤ 2 ^ b :=
      le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega : 4 ≤ b))
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (emitRows_lt r1 _ (List.getElem_mem hk1)) hp),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (emitRows_lt r2 _ (List.getElem_mem hk2)) hp)]

end OMA.S_oeis_a221022

namespace OMA.S_oeis_a221022

def cr (r : ℕ) : Row := fun j => ⟨r / 4 ^ j.val % 4, Nat.mod_lt _ (by norm_num)⟩
def rcode (f : Row) : ℕ := (f 0).val + 4 * (f 1).val + 16 * (f 2).val + 64 * (f 3).val
theorem rcode_lt (c : Row) : rcode c < 256 := by
  have h0 := (c 0).isLt
  have h1 := (c 1).isLt
  have h2 := (c 2).isLt
  have h3 := (c 3).isLt
  unfold rcode
  omega
theorem cr_rcode (c : Row) : cr (rcode c) = c := by
  have h0 := (c 0).isLt
  have h1 := (c 1).isLt
  have h2 := (c 2).isLt
  have h3 := (c 3).isLt
  funext j
  fin_cases j <;> apply Fin.ext <;> simp [cr, rcode] <;> omega
def nfAll {n : ℕ} (p : ℕ → Bool) : Bool := (List.range n).all p
theorem nfAll_spec {n : ℕ} {p : ℕ → Bool} :
    @nfAll n p = true ↔ ∀ i < n, p i = true := by simp [nfAll, List.all_eq_true]
def nfOr (n : ℕ) (g : ℕ → ℕ) := (List.range n).foldr (fun x a => g x ||| a) 0
theorem nfOr_spec (n : ℕ) (g : ℕ → ℕ) (i : ℕ) :
    (nfOr n g).testBit i = true ↔ ∃ k < n, (g k).testBit i = true := by
  unfold nfOr
  suffices aux : ∀ l : List ℕ, (l.foldr (fun x a => g x ||| a) 0).testBit i = true ↔
      ∃ x ∈ l, (g x).testBit i = true by simpa using aux (List.range n)
  intro l
  induction l with
  | nil => simp
  | cons x l ih => simp [Nat.testBit_lor, ih]
def nfPattern (i : ℕ) : ℕ := (0xee94eeda964eede9c6a964c4a39b2ba9b764221e69aa6a9481a2634a4361161ca4e3c2941d0814a263344361ed6694a6eeceab469a6ded7be96e4a3c969bd174a926c3ea49692a453962d188be7dae695cab296e4ba29d71d8d17eb4a926b4eba4c5396271e81da69c35c4ae96e4bac4e3c9629ea41d808d14a9263ec3eab469a4c5396d1d718ec9ea4bd8d17eb4a926c35eba4c53962d7180edcba9876543210 >>> (4 * i)) % 16

def nfPartial (i : ℕ) : ℕ := (0x282c58b10453d1100e407209a993353a807051cad3a820a148e2e1d1209a883852eaca1228541020a80f5096751205414914345532950c4b8f36753a93e750c8953e6ce4899426663810b2e3d78d621060d1a3469f4ad13a758a12253e7260756a470a142878f2054b060c1c2ae5cc850a1e448152c850a2366ce204a95ab448954ce9f2e6070aad4891624599343088d122c60c20383855ac56af6ac1835123448b184072240914244ccda354e9d64f9a118a750040811e3c89006109932654a9a2c640811a34183101018308952b36ad13a8264ca9a2c64e285078f233e78f9c38a962b3c7e4c9974264f04381060c1842664a952c24589142458a183068d9f36753ab52850a3913254ea00120c080003050008001811234 >>> (7 * i)) % 128

def nfRep (i : ℕ) : ℕ := (0xe4a494908464545044402414100400 >>> (8 * i)) % 256

def nfCanonical (i : ℕ) : ℕ := (0x5454540450a4a404a450a404a4a4501044646414409494248490e42484e49010644464249084e41494409424e48490106464442490e48424e49084149494404014949444106464842490e48424e4905004a4a454005454a40450a4a404a450902484e46410446494144094e42484909024e48464106444e42490849414944040941494849024e44464106484e42490908424e49440149464441064e484249050a404a4a45004a454540054a4a4045090e42484e49024846464104494941440409494148490e42484e49024446464109084e42494409414e48490246444641090e48424e4908424949440146464441050a4a404a450a404a4a4500454545400 >>> (8 * i)) % 256

def nfPermutation (i : ℕ) : ℕ := (0x394e72781e4e939c368772b4398db1781e4e636c1e4e939c278793e42d8de19c364b72781b8793d8368772b439c9b1b4394e72781e8dd29c36c6b1b4398db1781e4e636c1e4e939c278763b42d8db16c1e4e636c1ec9d2d827c6d2e42dc9e1d8274b63781bc6d2d827c6d2e439c9e1e42d4e726c1ec9d2d836c6e1e42dc9e1d8364b72781b4b939c368772b4398db1781b4b636c1bc6d2d827c6d2e42dc9e1d8364b72781bc6d2d836c6e1e439c9e1e4394e72781ec9d2d836c6e1e439c9e1e4394e72781e4e939c368772b4398db1781e4e636c1ec9d2d827c6d2e42dc9e1d8364b72781bc6d2d836c6e1e439c9e1e4394e72781ec9d2d836c6e1e439c9e1e4 >>> (8 * i)) % 256

def nfFirst (i : ℕ) : ℕ := (0x88817dd1d7d1dd7269935cc4abe4aeb29694bae3c5c4eab29964bea4eba3cc553cc6299a4bea4eb71dd8088d17dd1d7b4ae9269c35ce4abb4ea9296e4bac3c55c3cab4e6929ae4bba4ec53c9629ea4b7d1dd71d8808dd17be4aeb4a9926cc355cc3abe4aeb46992bae4c5c3eab49692bea4eba4cc5399627dd1d7d1dd718880 >>> (4 * i)) % 16

def nfDstRow (i : ℕ) : ℕ := (#[0x20102b0081c1a2c008340e2c148a85428010181231018141832020281633170bc602d010240c310202c1433018300a32170c05e2d1108c4621128984e241289c4c240f880401e0280c1832030081231050101633178b8602d038041a2c04000102b068040e2c150a45428058101433048080c310600c0a32180b85e2d130944e24118884621138944c241007c401e0283006320502c0833030240431178c05c2d058280833060140632048180431180bc5c2d03834022c0681c022c04020002b150a852281309c4a24138984a241188c4421100803e1e0c06432170d8703a1a0d874381a0a8582c140e06c3a1a0c86032170e86c381a0b0542c140e074361a0e870361a0c86430170b0582a140904c26110984826110984c241108040200f, 0x20ea750081caa553a14450733a144e62801018e07001814bc5e359605a7635960ec2d01024e2700202ce460371bcda6c35964d42d1108cd06712898d24e32998c8630f880c41e0280cbc5e03008e0702c1ac5a762c1acec2d03804aa5504000ea75289d05073289d0e62805810e46004808e270379b8da6c2c9acd42d13094d24e11888d06733194c8631007cc41e02830be5e0502cc2602e174b65a2c164ae2d05828c26006014be5e2e970b65a2c960ae2d03834ac550681cac552a150a65228944a0281309c9e4e138989e4e26934984b10080941e0c06490470d870923f229188843210ec82140e06c923f0c86090472311488431d90882140e074803f0e870803f1f0f87a3c1d8ec74140904c72380984872381b8dc6c3508040680f, 0x20102b0081c1a2c3a1454ca53a144a2280101812310181418323596150a735960b22d4e26d44a144a2948a30f881409f4c2653c9d4e26d369a44a2916884c2652e960f880401e0280c18320300812312c1ad50a72c1acb22d038041a2c04000102b289d14ca5289d0a2284522548a34da7144a11007d409f4ca613c9d4522516884da71369a4ca612e961007c401e0283006320502c08332e1752a942c164d62d0582808330601406322e9712a942c960d62d4924d229049a4922902a150008f472391a8c4522d128845a29128843a1d0c85100803e1e0c06432170d8703a1a229190883210ec76140e06c3a1a0c86032172311508831d908761440a09007f41205007f3f1f8fa7c3d9ecf4790904c26110984826111b8dcf07708040200f, 0x20ea750081caa55148a850d300834aad201018e07001814bc5e170bc5ad402028c0c54e26d9ccf44a2980d00f8803c6244a2d80d14e26d9ece44a29a0c0663353acb652f1921e0280cbc5e03008e070178b85ad405010c0c503804aa5504000ea75150a450d306804aad24522580d04da719ccf1007c3c6245a2580d145225a0c04da719ece66b313acb5e329921e02830be5e0502cc26063b20b6c605038c2c505828c26006014be5e6431cb6c607028c2c54924d86c449a4986c42a150a65249a4d86c24522d82c045a2982c05fafd7cbd5e2f1761e0c06490470d870923f5cae888b85b2dd6ab40e06c923f0c86090475d2e488b85bad96ab440a0966b24120566b23f1f962b057abd5cad0904c7238098487238562b06cab552a9520f, 0x20ea753a298e6733a144507300834aad24e2899ecf0fa80c4624c2793ae844a91a0d101024e27035aa0d476371bcda6c02038e4c54e26d9ece4c25dd0e24c2653ae2652f1921e0280cbc5e2e254b45a2c1ac5a7605010c0c54924588c42a000a4524723518e749a4588c205810e4602ea55cc5a379b8da6c07010e4c545225a0c043a19c8e14ca613ae25e329921e02830be5e2c2a0ae762e174b65a05038c2c54529182d010280946243b957ce445a9182d103834ac5528a98a0732a150a65206834acd24522d82c04ca5dc6e243a1d7ce15e2f1761e0c064904722a11c0432291888435b2dd6ab440a01beb23f1f5bcb06eb71b6da57b65b0ad0e074803f23211ae431f0f87a3c5baddacb40904c72381b9e1aa351b8dc6c35552a9520f, 0x20102b0081c1a2c008340e2c148a85428010181231018141832020281633170bc602d4e26d44a144a2948a3652f1410166336009d4e26d369a44a29168844a2d14880f880401e0280c1832030081231050101633178b8602d038041a2c04000102b068040e2c150a454284522548a34da7144a15e329410166b32009d4522516884da71369a45a2514881007c401e0c065fafc0d871fefe5b2ddf6fa5cae9f2440e06dfefe0c861fafc5bad9f6fa5d2e5f2440904df0f709849f0f7552a9ecf5562b1e83640a09e6f241205e6f257abde2f03f1f9deb10283018ee0502c1ced0503816ed63b21905b058281ced0601418ee0702816ed6431d905b4522d48ec45a2948ec5e2f140eb5fafdd4be4924d26e949a4926e949a4d24e92a150a853, 0x20ea750081caa553a14450733a144e62801018e07001814bc5e359605a7635960ec2d4e26d9ccf44a2980d00f8803c624c265c49d4e26d9ece44a29a0c04c2653ae20f880c41e0280cbc5e03008e0702c1ac5a762c1acec2d03804aa5504000ea75289d05073289d0e6284522580d04da719ccf1007c3c624ca61c49d45225a0c04da719ece4ca613ae21007cc41e0c0648e480d8707e49210ec28412291886440e06c7e490c8608e481d90828412311486440904c7039098487039080401e341b8dc6a3640a0964b34120564b33d9ecf3033f1f960b102830bc5f0502cc0612c1645a572e174b45b05828c06106014bc5f2c9605a572e970b45b4522d80c145a2980c1100803c4a43a1dc2be4924d88c349a4988c34723919022a150a453, 0x20102b0081c1a2c3a1454ca53a144a2280101812310181418323596150a735960b22d1108e31171289a13190f881409f3299a2c640102413140202c1d15359655113371bcde6d0280c18320300812312c1ad50a72c1acb22d038041a2c04000102b289d14ca5289d0a2281309613191188a31171007d409f331962c64058101d150480813142c9ad5113379b8de6d0c065fafc0d871fefe210ee1b122291a22440e06dfefe0c861fafc1d90a1b122311622440904df0f709849f0f708041ed101b8de1e360e075ff0e0e871ff0e1d8ee1b0c1f0fa163d0283018ee0502c1ced2c165510a2e174ba5b058281ced0601418ee2c961510a2e970ba5b1309e13081389a1308100814107269360c4c038341b050681c1b05289454d042a150a853, 0x20ea750081caa55148a850d300834aad201018e07001814bc5e170bc5ad402028c0c51108cce68128989c690f8803c621289c9d2301024e0710202cc072170c05b2201830bc6d0280cbc5e03008e070178b85ad405010c0c503804aa5504000ea75150a450d306804aad2130949c6911888ce681007c3c62138949d2305810c07204808e071180b85b220600cbc6d0c0648e480d8707e490a85829210d8747f200e06c7e490c8608e480b05429210e86c7f200904c7039098487039080401e340984c711f0e0747e400e8707e400b058291e0c8648e3d02830bc5f0502cc061178c05b1d03024e11c05828c06106014bc5f180bc5b1d04818e11c1309c9c4f138989c4f100803c4a1188ccf1b03834aa560681caa56150a8511a04020ea53, 0x20ea753a298e6733a144507300834aad24e2899ecf0fa80c4624c2793ae844a91a0d14e26d9ccf4c25dc4e80f8803c6244a2d80d101024e07135aa0ec6a359645a6a01830bc6d0280cbc5e2e254b45a2c1ac5a7605010c0c54924588c42a000a4524723518e749a4588c24522580d043a19c2e41007c3c6245a2580d105810c0722ea54b4e62c9ac5a6a0600cbc6d0c0648e4822a1086e0210ec28410d8747f2040a0164df3f1f560de3d9e8f3264120165250904c70391b9e06ad5080401e340984c711f0e0747e402321086d71d8ec283a0c8648e3d02830bc5f2c2a0ec572c1645a5703024e11c45291a0c110280c44a4ca793ae34da899f244522d80c14ca5dc4e3100803c4a4da6d9d2403834aa5628a98e65028944505004020ea53, 0x20ea750081caa553a14450733a144e6284e2899ecf6528192c94c2793ae84c279d09d01024e2700202ce460371bcda6c35964d42d4e26d9ece44a29a0c04c2653ae20f880c41e0c3f490485b3ed6ab522c4488e022c45c044093e07239553d952a91bc3c6cd51bc3daa360e3fc80495bbedacb51f42c7b2a23445ae4440bcdbeb357bc5b0ae6eca5b7283f3bdbcb102830be5e0502cc2602e174b65a2c164ae2d4529182d05e28176c943b957ce44ca79c69d03834ac550681cac552a150a65228944a0284522d82c045a2982c043a1d7ce110080941e02830bc5f0502cc0612c1645a572e174b45b45291a0c15e28192bb4ca793ae343b95c8be05838e4610702ce461379bcdb272e975cc5b4924d88c349a4988c34723919022a150a453, 0x20102b0081c1a2c3a1454ca53a144a2284e28936a16528179014c2792f354c279329d4e26d44a144a2948a30f881409f4c2653c9d0102413140202c1d15359655113371bcde6d0c3f432fc5b3ed6efa22c45093422c448c44093e026f7553d954f51bc3cf1331bc3c6e3640bcd013257bc5b3313f3bcfb306eca5b8db0e3fc3b0e5bbed6f2f23445092e1f42c7c3d0283006320502c08332e1752a942c164d62d4529112a35e281950143b950d2d4ca79309d4924d229049a4922902a150008f472391a8c0583809150702c09152e9752b2c379bcdc6d0283018ee0502c1ced2c165510a2e174ba5b4529116ec5e28178eb4ca792f2b43b950ebe4522d48ec45a2948ec10081410743a1dcabe038341b050681c1b05289454d042a150a853, 0x20ea750081caa55148a850d300834aad24e2899ecf6528192c9664013b3c44a91a0d14e26d9ccf44a2980d00f8803c6244a2d80d101024e0710202cc072170c05b2201830bc6d0c3f490485b3ed6ab55cbe4893b0dbfc9320093e07239553d952a9563d06d3a09be0731f40bcd66df57bc55cd83f3bd62de413cd67250e3fc92405bbed6ad65d3e489390cbf4903d02830be5e0502cc26063b20b6c605038c2c54529182d05e28176c95fba97d3845a9182d14924d86c449a4986c42a150a65249a4d86c205838c2720702cc27264320b73706030be6d02830bc5f0502cc061178c05b1d03024e11c45291a0c15e28192bb66c013b364da899f244522d80c145a2980c1100803c4a4da6d9d2403834aa560681caa56150a8511a04020ea53, 0x20ea753a298e6733a144507300834aad211460d0680fa80c46232c58c93f12c24d32301024e27035aa0d476371bcda6c02038e4c501024e07135aa0ec6a359645a6a01830bc6d0c3f4904821434824122c4488e00dbfc9320093e07239083d868341bc3c6cd509be0731f0e3fc80491dc3474411f42c7b2a0ebfc81200e3fc92401dc34823a2344488d70cbf4903d02830be5e2c2a0ae762e174b65a05038c2c5134249e6910280946226c18993e13c249f2303834ac5528a98a0732a150a65206834acd205838c2722caa0ae6a2e974b6e606030be6d02830bc5f2c2a0ec572c1645a5703024e11c13424d24f10280c44a33458c93d11c60d11b05838e4612caa0d457379bcdb2704824e31c03834aa5628a98e65028944505004020ea53, 0x7b2a952a9879e1aad5878dc6cd57c04c731f78b65b0d8779f5bcde94b71b74079a01bf257daddacb588a11aee0858f87b2a7f87481207dadd6ad688a11c0d78891888d77e864903d5032992c972a19c8e44f2613ae852225a0d14924588c42a000a4524723518e749a4588c205810e4602ea55cc5a379b8da6c07010e4c505810c0722ea54b4e62c9ac5a6a0600cbc6d502f176c94f25dc6e872a1d7ce45222d82d14529182d010280946243b957ce445a9182d103834ac5528a98a0732a150a65206834acd205838c2722caa0ae6a2e974b6e606030be6d502f192bb4f25dd0e34f2653ae35126d9f2445291a0c110280c44a4ca793ae34da899f2405838e4612caa0d457379bcdb2704824e31c03834aa5628a98e65028944505004020ea53] : Array ℕ)[i]?.getD 0

def symmRow (c : Row) : Row := cr (nfCanonical (rcode c))
def sc (s : ℕ) : Row := cr (nfRep (nfPattern s))
def su (s : ℕ) (j : Fin 4) : ℕ := nfPartial s / 3 ^ j.val % 3
def dst (s k : ℕ) : ℕ := (nfDstRow (nfPattern s) >>> (9 * k)) % 512
def nfInject (f : Row) : Prop :=
  f 0 ≠ f 1 ∧ f 0 ≠ f 2 ∧ f 0 ≠ f 3 ∧ f 1 ≠ f 2 ∧ f 1 ≠ f 3 ∧ f 2 ≠ f 3
instance (f : Row) : Decidable (nfInject f) := by unfold nfInject; infer_instance
theorem nfInj {f : Row} (h : nfInject f) : Function.Injective f := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := h
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; first | exact h1 hij | exact h2 hij | exact h3 hij | exact h4 hij | exact h5 hij | exact h6 hij | exact h1 hij.symm | exact h2 hij.symm | exact h3 hij.symm | exact h4 hij.symm | exact h5 hij.symm | exact h6 hij.symm)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nfPermutationOK : @nfAll 256 (fun k => decide
    (cr (nfCanonical k) = cr (nfPermutation k) ∘ cr k ∧ nfInject (cr (nfPermutation k)))) = true := by decide +kernel
theorem canon_perm (c : Row) : ∃ e : Fin 4 ≃ Fin 4, symmRow c = e ∘ c := by
  have h := nfAll_spec.mp nfPermutationOK (rcode c) (rcode_lt c)
  simp only [decide_eq_true_eq, cr_rcode] at h
  exact ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (nfInj h.2)), h.1⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nfFirstOK : @nfAll 256 (fun k => decide
    (nfFirst k < 15 ∧ sc (nfFirst k) = cr (nfCanonical k) ∧ su (nfFirst k) = startCounts (cr k))) = true := by decide +kernel
theorem init_spec (c : Row) : ∃ s < 15, sc s = symmRow c ∧ su s = startCounts c := by
  have h := nfAll_spec.mp nfFirstOK (rcode c) (rcode_lt c)
  simp only [decide_eq_true_eq, cr_rcode] at h
  exact ⟨_, h⟩
theorem first_spec (s : ℕ) (hs : s < 15) : su s = startCounts (sc s) := by
  have h : @nfAll 15 (fun i => decide (su i = startCounts (sc i))) = true := by decide +kernel
  exact of_decide_eq_true (nfAll_spec.mp h s hs)
def nfDst (p k : ℕ) : ℕ := (nfDstRow p >>> (9*k)) % 512
def nfDstCheck (p : ℕ) : Bool := @nfAll 256 fun k =>
  decide (nfDst p k < 321 ∧ su (nfDst p k) = cu (cr (nfRep p)) (cr k) ∧
    sc (nfDst p k) = symmRow (cr k))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nfDstOK : @nfAll 15 nfDstCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem nfPatternOK : @nfAll 321 (fun s => decide (nfPattern s < 15)) = true := by decide +kernel
theorem dst_spec (s k : ℕ) (hs : s < 321) (hk : k < 256) :
    dst s k < 321 ∧ su (dst s k) = cu (sc s) (cr k) ∧ sc (dst s k) = symmRow (cr k) := by
  have hp := of_decide_eq_true (nfAll_spec.mp nfPatternOK s hs)
  have h := nfAll_spec.mp nfDstOK (nfPattern s) hp
  exact of_decide_eq_true (nfAll_spec.mp h k hk)
set_option maxRecDepth 100000 in
def nfMoves (i : ℕ) : ℕ := (#[(_root_.OMAUnpack.u 0 [(52,0x38c0000007ffe),(280,0xe39),(2272,0x1db76da),(336,0x1244928000)]), (_root_.OMAUnpack.u 0 [(40,0x2408000202),(324,0xdf200bc5c8),(316,0x420002804),(324,0x20000808),(80,0x210000003fff),(564,0x12010000204),(360,0x42),(280,0x1008000302),(344,0x408),(316,0xd85),(320,0x101),(360,0x10200000003b),(292,0x400000400001),(324,0xd90000290081a4),(356,0x10000008000020000008021),(336,0x1000001004084000ed800d0000)]), (_root_.OMAUnpack.u 0 [(32,0x1c0006b8),(56,3),(592,0x18),(320,0x40002882),(316,0xc0007003),(104,0x1d8),(632,0x810000003),(228,0x40001001),(104,0x449),(288,0xaa0c1703000088040018810000004),(556,0x8600c),(344,0xaa20111000008),(280,8),(76,8),(84,0xc0061fff8),(560,0x2010000604),(64,2),(196,0x80008),(140,0xe390000028000)]), (_root_.OMAUnpack.u 0 [(32,0x20008008),(148,0x40400000002),(216,0x100043000000600038),(112,0x6c),(484,0x18202082),(108,3),(220,0x21),(320,2),(48,0x18),(272,0x10004202),(372,0x3000c60a4000200000004),(55,0),(1,1),(192,0x2001),(144,0x108000a0100000008),(40,4),(163,0),(1,1),(172,0x31f7fc),(472,2),(112,0x210003c020000002),(184,0x1c00a),(380,0x603038),(284,0x30008000001),(92,0x80008),(228,0x418900001),(172,0x81800000040e701c0000000)]), (_root_.OMAUnpack.u 0 [(4,2),(324,0x466c6),(312,12),(52,0x84),(103,0),(1,1),(172,10),(88,0x8000038000d3),(60,6),(164,3),(168,0x408),(244,0x101060808208000000c0002),(72,0x585),(208,0x80020022),(112,0x101),(36,8),(224,0x40050c0000038000e006),(100,0x102000000033),(120,0xc8),(468,0x180008600480000000104018200002010001204),(208,0x70028),(104,0x90000008),(36,4),(320,0x40000154302e1e000110080031020000008),(320,0x24080002020000001),(208,8),(112,0xdb201fc5d810000a),(180,0x8004),(140,0x42000a8048000002),(39,0),(1,1),(176,0x401),(160,0x20000818000000402101800c7fbf)]), (_root_.OMAUnpack.u 0 [(8,0x15),(116,0x8002180002a30001c),(112,0x36),(112,0x2540018),(72,10),(948,0x204150800000060010c01),(52,0xc8),(204,5),(84,0x400200002),(87,0),(1,1),(788,0x28),(76,8),(168,0x18fffe),(84,0xa06),(196,0xe18),(760,2),(108,0x3000000200030181c),(52,2),(52,0x38c03),(120,2),(96,0x40001),(136,0x80800000040210040000000)]), (_root_.OMAUnpack.u 0 [(4,4),(356,0x18),(43,0),(1,1),(56,2),(56,2),(232,0x801000004),(88,2),(268,0x300008602),(52,6),(324,0x200000201),(212,0x100040004),(144,0x21220000006),(176,0x300040004),(104,6),(268,0x18000e004),(104,0x5b1),(116,0x200000002),(352,0x6004),(104,0xc010000012000001),(40,8),(180,0x8012),(99,0),(1,1),(52,0x8042),(308,0x380c16000010080031020000008),(288,0x240000004),(36,8),(316,0xc420150c98000004),(40,4),(308,0x42000580500000040000008),(263,0),(1,1),(84,0x2101800c9def)]), (_root_.OMAUnpack.u 0 [(20,0x3fff8),(560,0x2190006624),(164,0x30002000006),(196,0x200008080000000639),(196,10),(84,0x804000181),(784,0x8041),(96,10),(232,5),(232,0x1d8),(396,0x41),(208,0xc08),(128,0x40005),(192,0x102),(136,0x80110000a),(88,8),(144,0x204000076c0068),(396,0x81008),(204,0xc00000400001),(132,0x2851180008),(88,8),(104,0x1000001000004),(52,0)]), (_root_.OMAUnpack.u 0 [(4,8),(84,0x2001),(116,0x1390016034),(444,0xfffc0000000848),(68,3),(448,0x210001402),(44,0x1e7),(1364,0x4c4),(224,0x1800000418091),(360,0x3b0ec3),(56,0x48),(232,0x800000800002),(372,0x800000408081000001c0718000)]), (_root_.OMAUnpack.u 0 [(4,2),(392,0x18),(43,0),(1,1),(56,3),(56,2),(96,4),(76,0x23301),(416,0x38000d702),(52,6),(332,0x20000020102),(204,0x100040004),(144,0x21220000006),(64,0x22),(96,0x80070004),(132,0x2024),(256,0x18000e006),(104,0x7b1),(116,0xc4),(352,0x6004),(104,0x10c018000012000001),(40,8),(80,2),(100,0x800045002c),(112,0x1008000902),(348,0x154382e16000110080031020000008),(324,0x240200004080000008),(316,0xc420150c98000004),(40,4),(52,0x12),(88,0x8004),(140,0x4c40098098080004),(215,0),(1,1),(75,0),(1,1),(84,0x2101800cbfff)]), (_root_.OMAUnpack.u 0 [(4,8),(320,8),(80,0x46686),(380,0x801080004),(88,2),(172,0x20000000a002008),(88,0x800043000082),(60,6),(92,2),(76,0x8c8),(276,0x82),(132,0x8101060808208000010c0002),(72,0x485),(208,0x304041044),(104,6),(156,0xa8008),(112,0x40050c00015300004004),(100,0x102000000011),(120,0x200000003),(356,0x10000860048),(112,0xc010200002010001204),(208,0x8012),(99,0),(1,1),(52,0x8042),(92,8),(216,0x40000000380c1e000010080033020000008),(80,4),(79,0),(1,1),(132,0x408000242),(132,2),(104,8),(112,0xdb001fcdd810000a),(208,4),(140,0x42000780500000040000008),(104,0x14),(76,4),(168,0x2000081800000040210180047fb7)]), (_root_.OMAUnpack.u 0 [(60,0x100000005001001),(92,0x400021c000698),(56,3),(416,4),(76,6),(244,0x3668),(80,8),(300,0x54004),(112,0x2000860000a8c0007003),(104,0x198),(396,0x41),(40,4),(92,0x860001),(76,0xc08),(148,0x1800000004002140018),(76,0x4000000a2),(96,0x102),(112,4),(216,0xaa0c1707000088040019810000004),(468,4),(92,0x8600c1),(220,0x810000008041000001),(96,0x4000002a20111),(216,10),(88,0x2008),(76,8),(84,0xc0063fdf8),(367,0),(1,1),(216,0x2190006624000001),(140,0x3000a000a06),(196,0x800080000000200008080000004c39),(40,0)]), (_root_.OMAUnpack.u 0 [(8,0x88),(104,0x21c101041),(120,0x809),(132,0x2a),(116,0x100043000054600038),(112,0x6c),(484,0x18202082),(108,3),(99,0),(1,1),(80,0x408),(296,0x28),(64,2),(48,0x18),(140,0x368),(88,8),(416,0x10200840000003000c60a4000200000004),(55,0),(1,1),(108,0x48),(112,0x20010000001),(112,0x131001e034000001),(132,5),(75,0),(1,1),(172,0x31fffc),(472,2),(112,0x210003c020000002),(88,8),(96,0x1c00b),(380,0x603038),(176,0x900000848),(84,0x10008),(124,0x8000808),(147,0),(1,1),(72,0x418900001),(172,0x81800000041e701c0000000)]), (_root_.OMAUnpack.u 0 [(4,4),(64,2),(152,0x40a0002428),(320,0xdf200bcdc8),(116,2),(88,0x8004),(112,0x4e400580d),(324,0x20000808),(80,0x210000007fff),(564,0x12010000204),(320,0x9008000102),(236,0x14),(84,0x1008000302),(104,2),(84,0x804),(268,0x82),(204,0xd85),(96,2),(228,0x6024),(128,10),(256,0x10200000003b0000007),(103,0),(1,1),(272,0x10201),(212,0xd90000290081a4),(88,0x111),(232,0x608000108040c2),(128,0x1002200014),(83,0),(1,1),(160,0x1000001004084000ed800d0000)]), (_root_.OMAUnpack.u 0 [(4,8),(344,8),(80,0x46646),(244,4),(76,0x23203),(320,0x20000000a00200a),(88,0x40800051),(152,2),(84,0x8c004),(268,0x82),(132,0x8101060808208000010c0002),(72,0x505),(96,0x22),(108,0x80840400104),(120,4),(144,0xa8008),(112,0x4005080001528000a002),(100,0x102000000022),(120,0x4c),(468,0x180008600480000000108018200002010001204),(108,2),(100,0x800046002c),(112,0x1008000902),(132,8),(188,0x40000154282e1c00010000002202),(108,4),(80,0x20001),(136,0xa0000028),(128,2),(104,8),(112,0x9b201f89d810000a),(92,0x12),(116,0x80040000004),(96,0x8400e00d808),(148,0x14),(84,0x401),(160,0x2000081800000040210100087b99)]), 0xfffffffffbfff, 0x1ff800000000000000003800400000000000000000004e460d80d10e02442000000000000000000000000000000000000000000000000000000000000000210081402040808101e7edfb7dbfff, 0x1ff7dbbd7debdad5ac000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003128914b2a5094a94021edfb1dbfff, 0x80110050a0000000000000000000a080000000000804000181000204000076dd86bfff800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000085108000000000000000000000000000000000002190c0662440c081000000000000000000000002bd55b05080600000000000000000a08000000000002010080810102046390000000000, 0x70000240000000000000002080500000000000000000000000040a00024280000000000000000000000000000010a21000000000000000000000000000000000001ff3d9bcfce9d8d1a4000000000000000000013300000000000000000080040000000000000000000de4e0d81d30e064c200000000000000000000001002200a1400000000000000000014100000000001028100b0a1014284021edbb0d7fff, (_root_.OMAUnpack.u 0 [(92,0x1fe7b3f7600001008003102),(1364,0x1800080000010080003120000000e390180003fff),(1168,0x3c000ff8f8),(64,0x60008),(1212,0x1c000f007),(124,0x408000001ff9f8000)]), (_root_.OMAUnpack.u 0 [(68,0x80000000800008012),(99,0),(1,1),(52,0x42),(164,0x1801),(116,0x3b0c5600005808003502),(960,0xd20005815),(56,8),(268,0x3108054336),(80,0x210180001def),(703,0),(1,1),(104,0x801000004),(104,0x20008),(148,6),(104,0x40000030000860a),(68,0x6800a),(840,0x300040004),(124,0x800000e04042),(248,0x40010001000018000e004),(124,0x8489000001db1d8000)]), (_root_.OMAUnpack.u 0 [(4,2),(100,0x3900005002c),(112,0x1008000902),(320,0x18010000001547b2e7600005808003502),(760,2),(88,0x8004),(124,0xdc4809819a08),(231,0),(1,1),(80,0x3108054336),(80,0x210180003fff),(672,12),(80,0x233014),(308,6),(104,0x40000038000d70f),(68,0x6800a),(728,0x23),(96,0x80070004),(140,0x800000a064c2),(248,0x40010001000018000e006),(124,0x8489000001fb1d8000)]), (_root_.OMAUnpack.u 0 [(20,0x10008),(112,0x840005008),(84,0x1f7fc),(556,0x210003c02),(532,0xe005),(60,0x603038),(584,0x1841c9),(112,0x4081c),(52,0xe701c),(536,0x1100443401000600038),(120,0x202040000016c32),(488,0x18202082002),(112,0x30002),(528,0x128),(44,0x18),(644,0x3800e70b5800200000004),(72,0x10004),(52,0)]), (_root_.OMAUnpack.u 0 [(16,0xfffe),(84,6),(196,0xe18),(804,3),(64,0x30181c),(52,2),(52,0x38c03),(120,2),(96,0x40001),(56,0x808),(52,0x21004),(748,0x1528),(108,0x8002180082a30001c),(120,0x3618),(104,0x254a018),(72,10),(952,0x204350800000060010c012),(48,0xc8),(204,5),(84,0x400200002),(104,0x10004),(52,0)]), (_root_.OMAUnpack.u 0 [(4,8),(84,0x2001),(116,0x131001e034),(404,0x1fffc),(556,0x210003c02),(116,8),(96,0x1c00b),(380,0x603038),(176,0x100000848),(84,0x10008),(124,0x8000808),(200,0x4189),(164,0x81800000001e701c),(64,0x8c),(116,0x21c101041001),(112,0x8091),(132,0x2a5),(112,0x100043001054600038),(116,0x6c3),(492,0x18202082002),(112,0x30002),(83,0),(1,1),(80,0x408),(296,0x28),(64,2),(48,0x18),(140,0x3e8),(88,8),(416,0x10210840000003000c60a5000200000004),(72,0x10004),(52,0)]), (_root_.OMAUnpack.u 0 [(156,0x7c0000600480000000104018200002010001204),(640,0x3801440000154302e1e00005808003502),(648,0x1fb601fd5d81),(520,0x4002),(35,0),(1,1),(80,0x212005483c),(80,0x210180007fbf),(432,0x466d68),(636,0x60a),(96,0x4a000038000d301),(68,0x6800a),(560,0x1901060808208008000c0002),(84,0x5a54a8),(568,0x440150d1040038000e006),(124,0x90a1400000730c8000)]), (_root_.OMAUnpack.u 0 [(36,0x200000003),(356,0x10000060048),(112,0xc010200002010001204),(208,0x8012),(99,0),(1,1),(52,0x42),(280,0x40000000380c1e00001008003302),(108,4),(212,0x408000242),(328,0xdb001fcdd81),(312,0x420007805),(56,8),(268,0x20000818),(108,0x210180007fb70000008),(320,8),(84,0x466868),(376,0x801080004),(104,0x20008),(156,0x28000000a002008),(88,0x800043000082),(76,0x60008),(76,2),(84,0x8c801),(268,0xa2),(132,0x8101060808208008010c0002),(80,0x4850a),(208,0x30404104404),(112,0x60004),(140,0xa9408),(112,0x40050c00415300004004),(124,0x102040000011040000)]), (_root_.OMAUnpack.u 0 [(88,0xaa0c170700000804001981),(496,4),(92,0x8600c1),(220,0x10000008041000001),(96,0x4000002a20111),(304,8),(76,8),(84,0xc0003fdf8),(560,0x2190006624),(164,0x3000a000006),(196,0x800080000000200008080000000c39),(144,0x140000005001001),(100,0x400021c00069808),(64,0x30004),(400,4),(76,6),(244,0x3e68),(80,8),(300,0x54a04),(112,0x2000860020a8c0007003),(108,0x1986),(392,0x51),(40,4),(92,0x860001),(80,0xc081),(144,0x180000000400214a018),(76,0x4000000a2),(104,0x10204),(52,0)]), (_root_.OMAUnpack.u 0 [(8,0x4c),(468,0x180000600480000000108018200002010001204),(108,2),(100,0x800006002c),(112,0x1008000902),(264,0x40000154282e1c),(56,0x2202),(108,4),(64,2),(152,0xa0000028),(324,0x9b201f89d81),(112,2),(88,0x8004),(124,0x8400e00d808),(231,0),(1,1),(80,0x20000818),(84,0x210100007b998),(344,8),(84,0x466468),(240,4),(80,0x232034),(316,0x28000000a00200a),(96,0x4080005101),(144,2),(84,0x8c005),(268,0xa2),(132,0x8101060808208008010c0002),(80,0x5050a),(88,0x23),(120,0x80840400104004),(108,4),(144,0xa9408),(112,0x4005080041528000a002),(124,0x102040000022080000)]), (_root_.OMAUnpack.u 0 [(136,0x3fe0f9c0000003400d6c2801f38000e064),(55,0),(1,1),(44,0x1b),(2456,0x1f0620000000180000014001c0c0f),(136,0x8180000004fff01c00c7fff)]), (_root_.OMAUnpack.u 0 [(36,0x9002422a4),(108,0x101),(36,8),(224,0x1b602deeac00038000e064),(56,0x31),(44,0x1b),(2100,0x3f00e800001),(116,0x42000a8048000002),(39,0),(1,1),(336,0x418900001600180c0e0000210003c83800000240e701c00c7dff)]), (_root_.OMAUnpack.u 0 [(32,0x36800062),(108,0x182870404104),(120,0x2024),(256,0x1aa0a84000001b602deeac01538000e064),(56,0x31),(44,0x1b),(1992,0x900002968),(112,0x1f00ec000004),(112,0x4c400f80d8080004),(132,0x15),(244,0x418900001600180c0e0000210003c83800000241e701c00c7fff)]), (_root_.OMAUnpack.u 0 [(88,0x2000000018000100040014),(144,0x200000100000123a20000006),(552,0x18002400a00003b000e8642),(52,0x37),(48,0x5b1),(1752,0x10000000100006004),(144,0xc01000001e420151e98000004c),(36,4),(464,0x4009),(192,0x380c160000310802f93a000002c02101c00c9def)]), (_root_.OMAUnpack.u 0 [(32,0xdc0076bb),(56,3),(48,0x1d8),(544,0x18),(88,0x810000003),(232,0x440012892),(100,0x449),(1628,0xaa8c170300008804001889000000400000c0061fff8),(560,0x8600c000002010000604),(64,2),(220,0xaaa0119000008),(116,0xe390000028000)]), (_root_.OMAUnpack.u 0 [(4,2),(236,0x20000020102),(204,0x18000100040014),(52,3),(92,0x23220000006),(64,0x62),(96,0x23381070004),(132,0x2024),(260,0x1b800ed762),(52,6),(48,0x7b1),(1400,0xc4),(176,0x240200004080000008),(176,0x6004),(144,0x10c01800001e420151c980000048),(36,4),(52,0x212),(92,0x80004d006c),(136,0x5c4809899a080004),(376,0x155382e1600011008003112000000802101800cbfff)]), (_root_.OMAUnpack.u 0 [(36,0x1c0000082),(132,0x4e787060808208000010c0002),(72,0x485),(580,0x20000a80a80200801860258eac015730004824),(100,0x3702000000011),(1896,0x200000200100000011800860048000008000c01020000fb501fdfdc10000a),(452,0x8000014),(244,0x400940000600380c1e0000312803fb3a000002c02101c0047fb7)]), (_root_.OMAUnpack.u 0 [(12,0x302),(160,0x408),(244,0x467c7060808208000000c0002),(72,0x585),(212,0xc00008002002a4),(108,0x111),(36,8),(224,0xa00040050c080003b800ed36),(100,0x702000000033),(1404,0xc8),(172,0x24080002020000001),(320,0x18000860048000008010401820000fb301fd7dc10000a),(184,0xf0068),(140,0xd2000a88480000024),(35,0),(1,1),(336,0x40000555302e1e0001102800391a000000c02101800c7fbf)]), (_root_.OMAUnpack.u 0 [(152,0x1000054054010010002000860400aadc00769b),(56,3),(48,0x198),(396,0x40000041),(48,0x406),(84,0x860001),(76,0xc08),(224,0x37e8000000400214001800080000004000000a2),(96,0x102),(1420,0x400000a),(248,0x2aa8c170700008804001989000000400000c0063fdf8),(367,0),(1,1),(44,4),(172,0x8600c100002190006624000001),(140,0x81000003804b000a07),(196,0x4000002aa01190000000200008080000004c39),(40,0)]), (_root_.OMAUnpack.u 0 [(24,0x800002),(84,0x8c004),(268,0x80000082),(132,0x4e747060808208000010c0002),(72,0x505),(96,0x62),(108,0x23283840400104),(120,4),(256,0x20000a80a80200a0004005080001568800a512),(100,0x102000000022),(1336,4),(80,0x6c001),(136,0xa0000028),(128,2),(216,0x18000860048000008010801820000bb301f9bdc10000a),(92,0x212),(116,0x80004e006c000004),(96,0x18480e09da08),(148,0x8000014),(244,0x40000555282e1c00010020002a1a00000040210100087b99)]), (_root_.OMAUnpack.u 0 [(44,0x30002000006),(236,0x10e8003b1a00000006390000007fff),(1024,0x8041),(96,0x1e),(84,0x1008000302),(1112,0x24800f),(228,0x70600000003b),(1064,0x3c5b3c001c),(88,0x18),(156,0x700000300408c000ed800d0000)]), (_root_.OMAUnpack.u 0 [(40,0xd220028848),(320,0x37e802f97a),(80,0x210000003fff),(924,0x42),(280,0x580c000383),(984,0x1112),(356,0x371600000003b),(972,0x11000009000024000008021),(336,0x3740000b4060ed000ed800d0000)]), (_root_.OMAUnpack.u 0 [(16,0x1002),(88,0x800008004),(116,0x5e680589da),(320,0x37e802fb7a),(80,0x210000007fff),(884,0x9008000102),(236,0x14),(84,0x580c000383),(756,0x802),(72,0x201),(156,0x6024),(128,0x20800a),(228,0x371600000003b),(704,0x1c00000111),(72,4),(160,0x608000108040c2),(128,0x140a240014),(83,0),(1,1),(160,0x3740000b4060ed000ed800d0000)]), (_root_.OMAUnpack.u 0 [(4,4),(88,0x10008),(112,0x9c800b01a),(84,0xfffc),(360,0x424),(72,0x18),(124,0x210001402),(44,0x1e7),(1684,0x262),(264,0xc0000020c04880003b0ec3),(376,0x24),(284,0x840000448081100001c0718000)]), (_root_.OMAUnpack.u 0 [(4,2),(63,0),(1,1),(152,0xff700bdfdc),(435,0),(1,1),(88,0x4002),(116,0x272002c868),(80,0x210000007fff),(564,0x12010000204),(556,0x14),(84,0x580c000383),(456,0x100000082),(52,0x402),(152,0xd85),(415,0),(1,1),(36,10),(228,0x311200000003b),(352,0x38),(52,0x10201),(52,8),(160,0xd90000290081a4),(448,0x889002200014),(83,0),(1,1),(160,0x314000094060e5000ed800d0000)]), (_root_.OMAUnpack.u 0 [(96,0x366a0000020000000a00203a),(88,0x8000438000d3),(60,6),(1228,0x1800000024802bc0098200000040050c0001f7b000e806),(100,0x706000000033),(1080,0x81000000884100000102),(176,0x4000017e7b3f7e800110080033020000008),(1100,0x3080a001e06),(236,0x401800080000010e8003b1a000000cc3901800c7fbf)]), (_root_.OMAUnpack.u 0 [(12,0xc08),(44,0x84),(103,0),(1,1),(176,0x119bb8),(84,0x8000038000d3),(60,6),(856,0xc000080020022),(148,0x111200000008),(224,0x4041860258e000003b000e806),(100,0x1716000000033),(796,0x32000070028),(104,0x90000008),(36,4),(320,0x600021801240000154712e7e8001180c0035830000008),(820,0x8004),(144,0xd2200a88480000024),(35,0),(1,1),(176,0x601),(160,0x36e807f97e040002c02101800c7fbf)]), (_root_.OMAUnpack.u 0 [(4,2),(140,0x801080004),(88,2),(176,0x20000020000000a0139a98),(84,0x800043000082),(60,6),(736,8),(120,0x232000304041044),(104,6),(268,0x20800a80080204041860258e00015730004804),(100,0x1316000000011),(796,0x80000000c00008012),(99,0),(1,1),(52,0x8042),(92,8),(216,0x4000218012400000003b0c5e8000180c0037830000008),(719,0),(1,1),(84,4),(44,4),(140,0x52200789580000040000008),(104,0x8000014),(76,6),(168,0x36e007fb7e040002c0210180047fb7)]), (_root_.OMAUnpack.u 0 [(32,0x20000004),(76,0x23203),(324,0x20000020000000a01399b8),(84,0x40800051),(804,0x822),(108,0x23081840400104),(120,4),(256,0x20800a80080204041860258a000156b000a802),(100,0x1516000000022),(696,2),(100,0x1b00046002c),(112,0x1008000902),(132,8),(188,0x6000218012400001546a2e7c80010804002683),(760,0x1012),(116,0x8000480040000004),(96,0x8680e00da08),(148,0x8000014),(84,0x601),(160,0x26e807ea7e040002c0210100087b99)]), (_root_.OMAUnpack.u 0 [(3,0),(1,1),(72,0x18),(43,0),(1,1),(56,3),(56,2),(416,2),(80,0x119808),(92,0x38000d702),(52,6),(536,0x100040004),(144,0x100000121a30000006),(384,0x11),(96,0x40038002),(68,0x18000e006),(104,0x101200000007b1),(468,0x6200006004),(104,0x10c018000012000001),(40,8),(399,0),(1,1),(240,0x400022801600000154382e160001180c0035830000008),(644,0x1e430150e9c0000044),(36,4),(372,9),(88,0x4002),(35,0),(1,1),(160,0x262004c05c040002002101800cbfff)]), (_root_.OMAUnpack.u 0 [(44,0x4400000002a),(116,0x10e180863800054600038),(112,0x404800000006c),(484,0x18202082),(108,3),(424,8),(76,0x28000204),(40,2),(48,0x18),(460,0x1b4),(184,0x10200840040003000c60a4000200000004),(55,0),(1,1),(428,0x24),(36,5),(80,0x100080000018),(112,0x98800f01a0000008),(56,0x31fffc),(472,2),(112,0x210003c020000002),(408,4),(100,0xe0058),(56,0x603038),(496,0x480000424),(35,0),(1,1),(72,0x841c900001),(172,0x4081c04000041e701c0000000)]), (_root_.OMAUnpack.u 0 [(28,0x4000008),(80,0x46646),(644,0x2000020000000a01390b8),(84,0x40800051),(504,0x100000082),(132,0x4e103060808208000010c0002),(72,0x505),(416,0x11),(164,0xa80080004042060058a0001528000a002),(100,0x102000000022),(588,0x3e0008600480000000108018200002010001204),(452,0x1000008),(188,0x400023001640000154282e1c00010804002683),(452,0x2000002),(60,0x100008),(44,8),(112,0x9b701f89dc10000a),(412,9),(40,0x14),(84,0x4002000000601),(160,0x42007087c04000040210100087b99)]), 0x420102804081010203cfdbf6fb7ffe0000000ffc00000000000000001c0020000000000000000000272306c06887012210000000000000, 0x804000181000204000076dd869fff80000000000000000000000000000000000000000000000000084020500810202040084010042000000000000000000000000000000000000000000000000000000ffdeedf3f76ee6cda042000000000000000000000000000000000000000000000000000000000000481008040408081020000000000000, 0x3fffff0f1c0600000000000000001e1800000000010e8703b1a307468c639edbb0d7fff, 0x4cc00000000000000000200100000000000000000003793836074c38193080000000000000000000000400880285000000000000000000050400000000004020000c080010200003b6ec35fffdc0000900000000000000008201400000000000000000000000102800090a00000000000000000000000000000042884000000000000000000000000000000000007fef76fbfbb77366d0210000000000, 0x3fe7b378f9d3b1a3480000000000000000000000000000000000000000000000000000000000000012040201010202040800000000000000000000000000000000000000000000000000000000000000020502016142028508043db761a7ffe00000000000000000000000000000000000000000000000000210081402040808100210040108000, 0x21442000000000000000000000000000000000003fe7b379f9d3b1a3480000000000003800012000000000000000104028000000000000000000000002050001214000000000000000000000000000002004401428000000000000000000282000000000020502016142028508043db761afffe000000099800000000000000000400200000000000000000006f2706c0e987032610000000000000, (_root_.OMAUnpack.u 0 [(76,0xc060300000804001881),(212,0x10024),(100,2),(52,0x84),(164,0x3002),(108,0x4600a0000090000008),(184,0x400000004),(464,8),(84,0xc0000ef78),(236,0x84000b00a),(51,0),(1,1),(272,0x62100a864c),(40,0x42),(276,0x480000008),(276,0x1800043),(76,0x30004),(220,0x1002000008),(100,0x4001),(152,12),(48,8),(56,0x14),(68,0x10004),(116,8),(452,0xc0007002),(108,0xd86),(164,0x600080008),(120,0xc0008),(200,0x80020002),(160,0x109120000038023),(284,0x400000402001),(52,0)]), (_root_.OMAUnpack.u 0 [(4,8),(96,0x200001400b),(116,0x4020002408),(320,0x55060b8180000402000c408),(172,0x31),(352,0x1801),(108,0x630070000048000004),(128,8),(84,0x2001),(124,0x131002602602),(236,4),(76,4),(84,0x60000fffc),(240,0x9008000102),(320,0x3108054326),(40,0x21),(67,0),(1,1),(80,0x8cc05),(416,0xe00035c04),(64,0x18002),(84,8),(388,6),(48,4),(56,14),(68,0x8002),(88,0x8c),(92,0x2001c001),(136,0x8091),(256,0x600038018),(104,0xec3),(288,0x800000804082),(196,0x40010001),(176,0x8489000001c0118000)]), (_root_.OMAUnpack.u 0 [(36,0x420007804),(84,0xfbfe),(124,0x4002),(112,0x210001402),(856,0x8312),(56,0x30181c),(52,0x103),(56,0x1ce038),(156,0x1b8054),(112,0x40004),(908,0x30c0431c00c0030001c),(120,0x600040000003618),(156,0x4001001),(168,0x808100000040008),(852,0x60018c15a0004000000c8),(72,0x20008),(204,0x800210528),(168,0)]), (_root_.OMAUnpack.u 0 [(4,6),(236,0xe180000007fff),(1088,0x2000000018),(60,0x1c0c0f),(108,0x81800000001e701c),(1176,0x2fde018000000040010c0041f18000e),(120,0x1b0c),(1176,0x1021f840000003000c6029000200000064),(72,0x10004),(52,0)]), (_root_.OMAUnpack.u 0 [(4,2),(88,0x8004),(112,0x4c400780d),(320,0x210003c02),(84,0x7fff),(684,0x100002848),(88,0x1700ac),(120,0x8000808),(200,0x4189),(56,0x180c0e),(108,0x81800000001e701c),(704,0x23),(120,0x870404104004),(112,0x20244),(132,0xa94),(108,0x1860218e0061518000e),(120,0x300020000001b0c),(688,0x3e80004),(76,0x182),(412,0x1021a840000003000c60ad000200000064),(72,0x10004),(52,0)]), (_root_.OMAUnpack.u 0 [(40,0x300000c009),(116,0x208030400004020002408),(172,0x64),(468,0x800002a8605c3c00002010006204),(208,0x38014),(104,0x48000004),(336,0x1b6403f8bb02),(312,0x1204000101),(244,2),(76,0x4000103),(84,0x42030000ff7e),(124,0x4002),(116,0x2100054024),(188,0x8cd8d),(315,0),(1,1),(324,0x14),(96,0x10000070001a602),(64,0xc001),(152,6),(52,0x42),(120,0x8002),(240,0x2020c101041001000180004),(80,0xb0a14),(152,0x18),(172,0x20408),(248,0x800a180080070001c00c),(108,0x20408000006618),(160,0x40010011),(176,0x808100000040008000)]), (_root_.OMAUnpack.u 0 [(40,0x200000c009),(116,0x18020400004020002408),(176,0x1000000018),(464,0x8000000070183c00002010006604),(208,0x4009),(104,8),(48,0x21),(288,0x1b6003f9bb02),(100,2),(212,0x204000121),(320,0x4000103),(84,0x42030000ff6e),(240,0x210003c028),(52,4),(51,0),(1,1),(84,0x8cd0d),(240,4),(396,0x50000001400401),(92,0x1000086000104),(72,0xc001),(220,0x400840002),(104,0x10004),(108,0x144),(132,0x102020c101041001002180004),(80,0x90a14),(75,0),(1,1),(88,0x464008),(292,0x15281),(116,0x800a180082a600008008),(108,0x20408000002208),(168,0x18202082202),(112,0x30002),(56,0)]), (_root_.OMAUnpack.u 0 [(88,0xaa0c170300000804001881),(112,4),(100,0x100000a0058),(112,0x2010001204),(204,0x3002),(108,0xc600e0000090000008),(184,0x188),(388,8),(76,8),(84,0xc0001fff8),(36,4),(88,0x10008),(120,0x98801301301),(316,0x62100a864c),(40,0x42),(280,0x4804000081),(284,0x1c0006b808),(64,0x30004),(84,8),(80,0x466028),(308,12),(48,8),(56,0x1c),(68,0x10004),(80,4),(488,0xc0007003),(108,0x1d86),(52,0x46),(96,0x1000e0008),(136,0x40488),(200,0x80020002),(160,0x109120000038023),(284,0x400000402041),(52,0)]), (_root_.OMAUnpack.u 0 [(20,0x20048),(100,4),(52,0x108),(280,0x6030180000402000c408),(176,0x800000008),(348,0x1801),(108,0x230050000048000004),(328,0x1080016014),(52,2),(268,4),(84,0x6000077bc),(232,0x90000001),(328,0x3108054326),(40,0x21),(204,0x200400001),(104,0x8002),(248,0xc000218),(72,0x18002),(115,0),(1,1),(356,6),(48,4),(56,10),(68,0x8002),(196,0xc0010001),(120,0x18001),(252,0x60003801),(108,0x6c3),(288,0x800000804002),(196,0x40010001),(176,0x8489000001c0118000)]), (_root_.OMAUnpack.u 0 [(88,0xaa08170700000804001881),(208,0xe005),(104,0x12000001),(332,0xc00003002480000000c200e100001008000902),(172,0x19),(392,8),(76,8),(84,0xc0003fdf8),(124,0x10008),(112,0x840015009),(364,0x6dd00ff2fc0800000042),(280,0x4810000404),(183,0),(1,1),(100,0x400001c00069808),(64,0x30004),(152,0x18),(52,0x108),(120,0x20008),(160,0x233734),(316,4),(412,0x200086002000c0007003),(108,0x1986),(164,0x100040044),(160,0x202040000010002),(200,0x8083040490400400460001),(84,0x2e2c58),(148,6),(172,0x8102),(52,0)]), (_root_.OMAUnpack.u 0 [(76,0x1000000804100000102),(148,0x4000017e7b3f7e80001008003302),(1128,0x3000a000006),(236,0x1800080000010e8003b1a0000000c390180007fbf),(1068,0x3e6a0000028000000a00203a),(96,0x8000438000d301),(68,0x60008),(1212,0x180000002c802bde098200000040050c0041f7b000e806),(124,0x7060c00000330c0000)]), (_root_.OMAUnpack.u 0 [(20,0x20048),(100,4),(52,0x108),(280,0x6030380000402000cc08),(176,0x80000000c),(464,0x40000180124000000023005080000804000481),(320,0x108001e014),(52,2),(268,4),(108,0x60001fedc000001),(216,0x1020000908),(360,0x36e007fb7e0400000021),(204,0x200420001),(104,0x8002),(148,0xa00000028008),(100,0x200010c000208),(72,0x18002),(80,2),(320,2),(84,0x119a9a),(364,0xc101041101),(112,0x18001),(140,0x2a502),(112,0x10004300105440001001),(108,0x441),(44,8),(84,0x232004),(268,0x288),(132,0x2040418202482002006300008),(80,0x13162c),(52,0)]), (_root_.OMAUnpack.u 0 [(4,8),(96,0x200001800b),(116,0x4020002408),(260,0x55020b83),(60,0x8808),(172,0x13),(468,0x60000180124000000062007080000804000481),(120,8),(84,0x2001),(124,0x21003803602),(236,4),(76,4),(108,0x40001ee64000001),(68,8),(148,0x2800000a),(360,0x26e807ea7e0400000021),(67,0),(1,1),(80,0x8c80d),(320,0xa00000028008008),(96,0x10200014404),(120,2),(344,2),(84,0x11999a),(248,0x8c),(116,0x20210100041001),(107,0),(1,1),(144,0x2a502),(116,0x100042001054200028008),(104,0x882),(44,8),(84,0x230014),(268,0x288),(132,0x2040418202482002006300008),(80,0x15162c),(52,0)]), (_root_.OMAUnpack.u 0 [(20,0x3eff8),(124,0x10008),(112,0x840005008),(320,0x420007804),(588,0xc0607),(264,0xe005),(324,0x8312),(108,0x103),(56,0x1ce038),(152,0x18004),(116,0x40004),(264,0x200086002000c0007),(120,0xd86),(160,0x10004004),(164,0x202040000010002),(168,0x30404104004),(112,0x60004),(524,4),(44,3),(280,0x108),(368,0x60018c14a000400000008),(72,0x20008),(204,0x800210108),(168,0)]), (_root_.OMAUnpack.u 0 [(20,0x3fff8),(36,4),(88,0x10008),(112,0x98800f01a),(320,0x420007804),(588,0xc0607),(168,4),(100,0xe0058),(320,0x8312),(108,0x103),(56,0x3ce038),(68,0x80000424),(84,0x8004),(124,0x4000404),(148,0x54a),(108,0x2000860020a8c0007),(120,0xd86),(52,0x46),(120,0x10e0808208008),(112,0x40488),(208,0x30404104004),(112,0x60004),(456,5),(68,4),(44,3),(160,8),(76,0x204),(412,0x204210800000060018c14a000400000008),(72,0x20008),(64,0x1f4),(88,4),(220,0)]), (_root_.OMAUnpack.u 0 [(40,0x300000c009),(116,0x210030400004020002408),(172,0x26),(412,0x800002a8505c38),(56,0x4404),(107,0),(1,1),(100,0x4000030016),(112,0x804000481),(328,0x136403f13b02),(100,2),(63,0),(1,1),(152,0x50000014),(240,2),(76,0x4000103),(84,0x42020000f732),(35,0),(1,1),(88,0x4002),(124,0x42007006c04),(95,0),(1,1),(84,0x8cc8d),(216,4),(424,0x500000014004014),(96,0x810000a202),(148,2),(80,0x11901a),(268,0x144),(132,0x102020c101041001002180004),(80,0xa0a14),(75,0),(1,1),(88,0x460028),(292,0x15281),(116,0x800a100082a500014004),(104,0x2040800000441),(56,0x118),(116,0x40420200082002),(108,2),(60,0)]), (_root_.OMAUnpack.u 0 [(88,0x36c05bdd5800070001c0c8),(56,0x62),(44,0x36),(172,0x480121152),(144,0x80800000004),(2276,0x831200002c0030181c0000420007907000000481ce038018fbfe),(152,0x1f8074000008),(112,0x2100054024000001),(56,0x8000)]), (_root_.OMAUnpack.u 0 [(32,0xd8007432),(56,3),(48,0xd8),(188,0x60009002800008),(88,0xc4),(212,0xc00008002000a),(56,0x14),(100,0x11910000003802),(84,8),(192,0x400000402),(1672,0xc060300000804001889000000400000c0060ef78),(128,0x10024),(160,0x84000b20a0000009008401),(156,0x3002),(180,0x4600a00000f2100a8e4c0000024042000003),(112,0x400000004),(172,0x48000000800000001),(52,0)]), (_root_.OMAUnpack.u 0 [(40,0x1fc00ffffe),(100,0x6408000001ff9),(2588,0x1fffb3ff6000190080033120000008e3901800fbfff)]), (_root_.OMAUnpack.u 0 [(12,0x188),(92,0x8ce041c001),(132,0x809),(260,0x6e003b5d8),(56,0x18),(44,0xec),(52,8),(236,0x80000080408),(200,0x6000040010005),(56,14),(100,0x8c88000001c01),(1344,0x848),(88,0x200013401b),(136,0x1712026266820001),(380,0x55460b8180004402000c4480000020000060030fffc),(92,0x31),(176,0x90080001020000002),(176,0x1801),(196,0x6300700000790805472600000120210000018000)]), (_root_.OMAUnpack.u 0 [(36,0x100000104),(132,0x9cf0e0c101041000002180004),(72,0x90a),(88,0x14),(72,0x464),(420,0x400015015004010000800a181002ae60009048),(100,0xe04000000022),(188,0x18202482a40002),(88,0x31),(1404,4),(216,0x200010c0090000010001802040001f6203fbfb8200014),(80,2),(84,0x1000000018008),(128,0x204000121),(160,0x10000028),(244,0x8000080070183c000020500076340000018042030008ff6e),(152,0x4009000002),(168,0x210003c82800000240210040000000)]), (_root_.OMAUnpack.u 0 [(100,0x8cf8e0c101041000000180004),(72,0xb0a),(164,0x181),(160,0x204),(256,0x14000800a181000077001da6c),(100,0xe04000000066),(172,0x60000400100152),(144,0x88800000004),(1580,0x300010c0090000010020803040001f6603fafb8200014),(148,0x64),(176,0x120400010100000008),(372,0x80000aaa605c3c000220500072340000018042030018ff7e),(128,0x78034),(140,0x69000544240000012),(52,0x8000)]), (_root_.OMAUnpack.u 0 [(20,0x1fff8),(236,0x840005008),(324,0x6fd005f2f4),(40,0x42),(280,0x4810000404),(320,0x804000181),(364,0x84),(280,0x9008000102),(700,0x1d8),(280,0x202),(324,0x6e2c),(320,0x81),(368,0x204000076c0068),(320,0x20000010000040000010042),(284,0x6e8000168040da),(320,0x800000800002),(52,0)]), (_root_.OMAUnpack.u 0 [(4,8),(84,0x2001),(116,0x1390016034),(428,0x1fffc000001),(68,8),(148,0x102800090a),(320,0x37e802fb7a),(40,0x21),(284,0x24020000408),(232,5),(88,0x4020000c08),(640,0x4804000081),(116,8),(224,0x1809),(132,0x28),(228,0xec),(48,8),(80,0x201),(272,0x208),(204,0x3716),(100,0x444),(232,0x182000042010308),(124,0x400880005),(88,4),(164,0x10200003b600340001c),(104,4),(272,0x40804),(208,0x3740000b40206d),(52,0)]), (_root_.OMAUnpack.u 0 [(36,0x420002804),(124,0x3ce0000007ffe0000000434),(84,0x1c002),(116,0x272002c068),(2312,0x10000008101020001dbf6fb),(56,0xbc8),(228,0x30400008701221),(52,0)]), (_root_.OMAUnpack.u 0 [(52,0xfff0000003fff),(2568,0xffffff8000)]), (_root_.OMAUnpack.u 0 [(12,0x868),(84,0x38004),(112,0x4e400580d),(320,0x210001402),(84,0x1e70000003fff),(1964,0x179),(232,0x60800010e02442),(372,0x8000004080810000edfb7d8000)]), (_root_.OMAUnpack.u 0 [(40,0x1be40179b9),(108,2),(63,0),(1,1),(152,0x2050001214),(316,0x4000101),(84,0x42000000fffe),(35,0),(1,1),(88,0x4002),(116,0x272002c068),(324,0x24020000408),(556,0x28),(84,0x2010000604),(320,0x4804000081),(136,0x104),(204,0x1b0a),(83,0),(1,1),(84,0x402),(284,0x14),(228,0x204000000076),(55,0),(1,1),(228,0x3012),(120,0x20402),(212,0x1b2000052010348),(56,0x38),(104,8),(288,0x2004400028),(84,2),(144,0x2000002008108001db001a),(56,0x888),(228,0x30400008402061),(52,0)]), (_root_.OMAUnpack.u 0 [(40,0x1be40178b9),(320,0x1204000101),(320,0x4000101),(84,0x420000007ffe),(236,0x210001402),(328,0x24020000408),(640,0x2010000604),(360,0x21),(300,0x1b0a),(324,0x204),(356,0x204000000076),(284,0x808),(332,0x1b2000052010348),(320,0x2000002000008),(356,0x2000002008108001db001a),(336,0x80000040000100000040108000)]), (_root_.OMAUnpack.u 0 [(3,0),(1,1),(92,0x400001c000698),(56,3),(168,0x18),(52,0x108),(104,2),(172,0x23373),(320,4),(412,0x200086000000c0007003),(104,0x198),(168,0x100040044),(144,0x20200000001),(216,0x8083040490400000460001),(76,0x2e2c),(156,6),(164,0x81),(328,0xaa081707000088040018810000004),(180,0xe005),(104,0x12000001),(40,8),(292,0xc00043002480000000c200e100001008000902),(172,0x19),(392,0x2008),(76,8),(84,0xc0063fdf8),(124,0x10008),(140,0x8400150090000004),(40,2),(168,4),(128,0x6dd00ff2fc0800058042),(308,0x48100004040000002),(52,0)]), (_root_.OMAUnpack.u 0 [(36,0x200420001),(92,8),(160,0x800000028008),(100,0x200010c000208),(60,0x18),(92,2),(320,2),(84,0x119a98),(356,0xc1010411),(108,0x18),(152,0x2a002),(112,0x10004300005440001001),(104,0x44),(48,8),(72,0x232),(280,0x208),(132,0x2040418202482000006300008),(72,0x1316),(192,0x20048),(100,4),(52,0x20108),(88,2),(216,0x6030380000402000cc08000002),(152,0x80000000c),(464,0x40002180124000000023005080000804000481),(231,0),(1,1),(140,0x108001e0140000010000002),(104,5),(75,0),(1,1),(88,4),(108,0x60011fedc000001),(84,4),(132,0x1020000908),(132,8),(100,2),(128,0x36e007fb7e040002c021),(40,0)]), (_root_.OMAUnpack.u 0 [(3,0),(1,1),(80,0x8c80c),(320,0x800000028008008),(88,0x102000144),(128,2),(344,2),(84,0x119998),(248,0x88),(104,0x20210100041),(119,0),(1,1),(144,0x2a002),(116,0x100042000054200028008),(100,0x88),(48,8),(80,0x23001),(272,0x208),(132,0x2040418202482000006300008),(72,0x1516),(92,8),(96,0x200011800b),(116,0x4020002408),(128,2),(192,0x55020b83000040000008808),(172,0x13),(468,0x60002180124000000062007080000804000481),(120,0x48),(112,0x20010000001),(96,0x21003803602),(148,5),(88,0x1004),(76,4),(108,0x40021ee64000001),(84,0x80004),(132,0x2800000a),(132,8),(100,2),(128,0x26e807ea7e040002c021),(40,0)]), (_root_.OMAUnpack.u 0 [(32,0x1c0006b8),(56,3),(100,8),(76,0x46602),(312,12),(48,8),(56,0x1c),(51,0),(1,1),(96,4),(488,0xc0007003),(104,0x1d8),(56,0x44),(96,0x1000e0008),(132,0x4048),(204,0x80020002),(156,0x10910000003802),(284,0x40000040204),(324,0xaa0c1703000088040018810000004),(84,4),(100,0x100008a0058),(112,0x2010001204),(204,0x3002),(108,0xc600e0000090000008),(36,4),(148,0x188),(388,8),(76,8),(120,0xc0061fff8000000024),(88,0x10008),(140,0x9880130130100008),(360,0x62100a864c0000020042000003),(284,0x48040000810000001),(52,0)]), (_root_.OMAUnpack.u 0 [(36,0x3c000ff8e),(52,6),(1228,0x1c000f007),(104,0x408000001ff9),(1252,0x1fe7b3f76000190080031020000008),(1336,0x1800080000010080003120000000e3901800fbfff)]), (_root_.OMAUnpack.u 0 [(36,0x200400001),(92,8),(260,0xc000218),(60,0x18),(127,0),(1,1),(356,6),(48,4),(56,10),(56,8),(208,0xc0010001),(108,0x18),(264,0x60003801),(104,0x6c),(280,0x800000804),(208,0x40010001),(156,0x8488000001c01),(152,0x20048),(100,4),(52,0x20108),(304,0x6030180000402000c408000002),(152,0x800000008),(348,0x1801),(108,0x230050000048000004),(36,2),(344,0x10800160140000010000002),(268,4),(84,0x6003077bc),(232,0x90000001),(36,2),(372,0x310805432600000100210000018000)]), (_root_.OMAUnpack.u 0 [(3,0),(1,1),(80,0x8cc04),(408,0xe00035c),(60,0x18),(96,8),(388,6),(48,4),(56,14),(56,8),(100,0x88),(92,0x2001c001),(132,0x809),(260,0x600038018),(100,0xec),(288,0x80000080408),(200,0x40010001),(156,0x8488000001c01),(52,8),(96,0x200011400b),(116,0x4020002408),(344,0x55060b8180004402000c408000002),(148,0x31),(352,0x1801),(108,0x630070000048000004),(36,2),(92,0x48),(84,0x2001),(140,0x1310026026020001),(220,4),(76,4),(84,0x60030fffc),(268,0x90080001020000002),(372,0x310805432600000100210000018000)]), (_root_.OMAUnpack.u 0 [(8,0x54),(112,0x2000860000a8c0007),(116,0xd8),(56,0x44),(108,0x10e0808208),(120,0x4048),(200,0x30404104),(108,6),(472,5),(68,4),(44,3),(160,8),(76,0x204),(412,0x204010800000060018c148000400000008),(56,2),(80,0x1b4),(88,4),(296,10),(76,2),(208,0x63fff8000000024),(116,0x100080000008),(112,0x98800f01a0000008),(208,4),(112,0x4200078040000004),(560,0xc0607),(168,4),(100,0xe0058),(268,2),(72,0x831200002),(144,0x103000000083ce038),(68,0x480000424),(84,0x8004),(124,0x4000404),(72,0)]), (_root_.OMAUnpack.u 0 [(68,0x200086000000c0007),(116,0xd8),(164,0x10004004),(148,0x20200000001),(172,0x30404104),(108,6),(540,4),(44,3),(280,0x108),(368,0x60018c148000400000008),(56,2),(212,0x8002101),(328,2),(172,0x63eff8),(124,0x10008),(140,0x8400050080000004),(40,2),(168,4),(112,0x4200078040000004),(560,0xc0607),(264,0xe005),(344,0x831200002),(144,0x103000000081ce038),(180,0x180040000008),(88,0x40004),(80,0)]), (_root_.OMAUnpack.u 0 [(3,0),(1,1),(84,0x8cc8c),(216,4),(424,0x400000014004014),(88,0x810000a2),(156,2),(80,0x119018),(268,0x104),(132,0x102020c101041000002180004),(72,0xa0a),(83,0),(1,1),(84,0x46002),(296,0x15001),(116,0x800a100002a500014004),(100,0x204000000044),(56,0x11),(108,0x40420200082),(120,2),(188,0x300010c009),(116,0x210030400004020002408),(172,0x26),(275,0),(1,1),(192,0x800002a8505c3800020000004404),(107,0),(1,1),(100,0x4000230016),(112,0x804000481),(132,4),(99,0),(1,1),(116,0x136403f13b0200014),(80,2),(84,0x100008),(132,0x50000014),(156,0x28),(84,0x802),(160,0x400010300000008042020010f732),(36,9),(116,0x40020000002),(96,0x42007006c04),(72,0)]), (_root_.OMAUnpack.u 0 [(20,0x8cd8c),(315,0),(1,1),(324,0x14),(88,0x10000070001a6),(60,12),(164,6),(52,0x42),(108,8),(252,0x2020c101041000000180004),(72,0xb0a),(160,0x18),(164,0x204),(256,0x800a180000070001c00c),(100,0x204000000066),(168,0x40010011),(148,0x80800000004),(156,0x300010c009),(116,0x208030400004020002408),(172,0x64),(492,0x800002a8605c3c00022010006204000001),(184,0x38014),(104,0x48000004),(36,2),(203,0),(1,1),(116,0x1b6403f8bb0200014),(324,0x120400010100000008),(212,0x802),(160,0x400010300000008042030018ff7e),(124,0x4002),(140,0x2100054024000001),(56,0x8000)]), (_root_.OMAUnpack.u 0 [(136,0x35415080000036c05bdd5802a70001c0c8),(56,0x62),(100,0x360000001b400031),(108,0xc1438202082),(120,0x1012),(2064,0x2a),(284,0x831200002c0030181c0000420007907000000483ce038018fffe04800014b4),(112,0xf8076000002),(112,0x262007c06c040002),(56,0)]), (_root_.OMAUnpack.u 0 [(152,0x1000054054010000002000860400aa98002412),(56,3),(48,0x88),(188,0x6080920a900008),(88,0xc4),(120,0x40000041),(132,0x273d383040490400000c60001),(76,0x262c),(84,5),(72,0x119),(1584,0x400000a),(248,0x2000c060700000804001989000000400000c0023fdb8),(152,0x10024000008),(136,0x84000f20a0000009008401),(79,0),(1,1),(232,0x8000430024800004004600a100007dc80ffffe0800058042),(68,8),(80,0x400000006002),(132,0x810000484),(80,0)]), (_root_.OMAUnpack.u 0 [(188,0x37ea0000024802bc0a98203a00040050c0801f7b800ed36),(100,0x706000000033),(2364,0x81000003884b001e0702),(228,0x4000057ffb3ffe800110e8003b1a000000cc3901800c7fbf)]), (_root_.OMAUnpack.u 0 [(56,0x300002000800a9),(144,0x44400000002),(228,0x8001000430200006e003b4d8),(56,0x18),(44,0xcc),(128,0xc08),(156,0x102),(248,0x119f9c18202482000002300008),(72,0x1716),(1472,0x3c01a),(140,0x348002a2120000009),(40,4),(336,0x155440b8380004402000c4480000020000060031fefc),(92,0x32),(176,0x90200008080000004),(332,0x60002180124000020061007080003eec07fdff040002c021),(40,0)]), (_root_.OMAUnpack.u 0 [(12,0x188),(104,0x8ca0e10100041),(119,0),(1,1),(260,0x80002a02a00800800100042000055220029448),(148,0x88000002000008),(80,0x23001),(404,0x2000002080000000139d9c18202482000006300008),(72,0x1516),(1384,0x848),(112,0x200013801b000001),(96,0x61203827682),(148,0x2000005),(168,0x155420b83000040000008848),(104,0x40021ee64000001),(84,0x1b0004),(132,0x2800000a),(132,8),(228,0x60002180124000020062007080002eec07eeff040002c021),(40,0)]), (_root_.OMAUnpack.u 0 [(56,0x30000200080028),(52,4),(92,0x4644000000c),(92,2),(196,0x1000001008),(264,0x36001d0c84),(52,12),(48,0xb62),(184,0x18002400a00002),(88,0x31),(1480,0xc008),(140,0x1802000003c8402a3930000009),(40,8),(108,0x100000001),(140,0x120000002),(36,4),(372,0x70182c0000201000622400000100420300193bde),(128,0x4009),(192,0x210002c82800000240210040000000)]), (_root_.OMAUnpack.u 0 [(56,0x30000200080028),(52,6),(92,0x4644000000c),(55,0),(1,1),(236,0x10000010081),(260,0x37001daec4),(52,12),(48,0xf62),(52,0x31),(96,0x119c0838002),(132,0x1012),(1472,0xc008),(140,0x21803000003c8402a3930000009),(40,8),(108,0x62),(176,0x120100002040000004),(408,0x2aa705c2c0002201000622400000100420300197ffe000000109),(92,0x4000268036),(136,0x2e2404c4cd040002),(56,0)]), (_root_.OMAUnpack.u 0 [(36,0x100000104),(132,0x9ce8e0c101041000002180004),(72,0xa0a),(84,0x400001),(84,0x46002),(412,0x400015015004014000800a100002ad10014a24),(100,0x204000000044),(56,0x31),(108,0x11941c20200082),(120,2),(1396,4),(216,0x300010c009000001002100304000176603f37b8200014),(80,2),(84,0x360008),(132,0x50000014),(156,0x10000028),(280,0x80000aaa505c38000200400054340000008042020010f732000000109),(116,0x4000270036000002),(96,0xc240704ed04),(72,0)]), (_root_.OMAUnpack.u 0 [(48,0x100000005001),(100,0x400021800041),(60,3),(236,0x1002100008),(88,4),(92,4),(80,0x23353),(239,0),(1,1),(380,0x54004),(112,0x2000860000a880002002),(104,0x88),(168,0x608082088),(104,12),(124,0x41),(132,0x408083040490400000c60001),(76,0x262c),(84,4),(72,0x119),(276,4),(216,0xc0607000008040019810000004),(184,0x10024),(100,2),(52,0x10084),(280,0x8000430024800000004600a100001008000902),(176,0x400000006),(300,10),(76,2),(88,8),(84,0xc0023fdb8),(152,8),(136,0x84000f00a0000008000001),(79,0),(1,1),(104,4),(128,0x6dc00ff6fc0800058042),(68,8),(80,2),(132,0x810000484),(80,0)]), (_root_.OMAUnpack.u 0 [(4,3),(52,0x21),(108,4),(172,8),(88,0x200000e00034c),(60,0x18),(172,8),(324,0x119b98),(360,0x200080088),(144,0x40400000002),(228,0x100043000000600038018),(100,0xcc),(120,12),(164,0x102),(248,0x40418202482000002300008),(72,0x1716),(188,0x1c00a),(104,0x24000002),(35,0),(1,1),(320,0x55040b8380004402000c408000002),(148,0x32),(468,0x60002180124000000061007080000804000481),(204,0x2001),(144,0x108002a0120000008),(40,4),(176,0x1004),(76,4),(84,0x60031fefc),(268,0x90200008080000004),(204,2),(128,0x36e807f97e040002c021),(40,0)]), (_root_.OMAUnpack.u 0 [(8,0x15),(116,0x30c0431c0002a30001c),(64,6),(48,0x36),(56,0x11),(108,0x438202082),(120,0x1012),(900,0x204150800000060018c1580004000000c8),(56,2),(96,0x1b40002),(76,0xc1),(936,0x28),(76,12),(112,0x4200078040000004),(56,0x18fffe),(36,9),(116,0x40020000002),(112,0x262003c068000002),(776,2),(108,0x83120000200030181c),(108,0x103000000083ce038),(68,0x480001424),(88,0xb8056),(120,0x4000404),(72,0)]), (_root_.OMAUnpack.u 0 [(124,0x2fc0018000000040010c0001f18000e),(112,0x1b),(1184,0x1020f840000003000c6028000200000064),(55,0),(1,1),(1116,0x1e06),(68,4),(168,0xe1800000c7fff),(1148,0x10020000000180000010001c0c0f),(136,0x81800000041e701c0000000)]), (_root_.OMAUnpack.u 0 [(28,0x8002002),(116,0x101),(36,8),(212,0x1860218e0000018000e),(64,3),(48,0x1b),(816,0x1000420a4),(368,0x3000c60ac000200000064),(55,0),(1,1),(836,0x8004),(140,0x4200028040000002),(39,0),(1,1),(168,6),(112,0x210003c020000002),(56,0xc7dff),(792,0x3700a800001),(92,0x80008),(264,0x418900001000180c0e),(136,0x81800000040e701c0000000)]), (_root_.OMAUnpack.u 0 [(8,0x22),(108,0x870404104),(120,0x2024),(132,0xa8),(112,0x1860218e0001518000e),(64,3),(48,0x1b),(696,0x3680004),(76,0x182),(412,0x1020a840000003000c60ac000200000064),(55,0),(1,1),(748,0x12),(116,0x80040000004),(112,0x4c400780d0000004),(132,0x14),(76,6),(112,0x210003c020000002),(56,0xc7fff),(684,0x900002848),(88,0x1700ac),(120,0x8000808),(147,0),(1,1),(108,0x418900001000180c0e),(136,0x81800000041e701c0000000)]), (_root_.OMAUnpack.u 0 [(4,3),(48,2),(56,6),(56,4),(91,0),(1,1),(496,0x70001ae04),(52,12),(96,2),(80,0x119808),(360,0x200080008),(144,0x4244000000c),(292,0x10000010081),(256,0x30001c00c),(104,0xf62),(52,0x11),(96,0x40038002),(132,0x1012),(188,0xc008),(104,0x218030000024000002),(35,0),(1,1),(148,0x62),(492,0x2a8705c2c00022010006204000001),(83,0),(1,1),(100,0x4000228016),(112,0x804000481),(348,0x188402a1930000008),(40,8),(284,0x120100002040000004),(212,2),(76,2),(84,0x420300197ffe),(36,9),(88,0x4002),(140,0x262004c04c040002),(56,0)]), (_root_.OMAUnpack.u 0 [(4,3),(48,2),(56,4),(56,4),(128,2),(460,0x600010c04),(52,12),(232,0x400800002),(87,0),(1,1),(216,0x200080008),(144,0x4244000000c),(288,0x1000001008),(260,0x30001c008),(104,0xb62),(164,0x180020002),(104,3),(200,0xc008),(104,0x18020000024000002),(35,0),(1,1),(148,0x100000001),(492,0x70182c00002010006204000001),(184,0x4009),(104,8),(48,0x4021),(308,0x188402a1930000008),(40,8),(248,0x120000002),(36,4),(288,2),(84,0x420300193bde),(320,0x210002c02800000200000040000000)]), (_root_.OMAUnpack.u 0 [(3,0),(1,1),(84,0x8cd0c),(240,4),(396,0x40000001400401),(92,0x1000086000104),(60,12),(232,0x400840002),(87,0),(1,1),(124,0x104),(132,0x102020c101041000002180004),(72,0x90a),(83,0),(1,1),(76,0x464),(304,0x15001),(116,0x800a180002a600008008),(100,0x204000000022),(168,0x182020822),(104,3),(200,0x200010c009),(116,0x18020400004020002408),(176,0x1000000018),(271,0),(1,1),(216,0x8000000070183c00002010006604000001),(184,0x4009),(104,8),(48,0x4021),(92,4),(99,0),(1,1),(116,0x1b6003f9bb0200014),(80,2),(84,8),(128,0x204000121),(160,0x28),(76,8),(168,0x400010300000008042030008ff6e),(152,2),(168,0x210003c02800000200000040000000)]), (_root_.OMAUnpack.u 0 [(20,0x3fff8),(36,4),(88,0x10008),(112,0x9c800b01a),(324,0x6fd005f6f4),(40,0x42),(68,8),(64,4),(148,0x814000485),(236,10),(84,0x804000181),(324,0x12010000204),(320,0x9008000102),(468,5),(232,0x1d8),(56,4),(228,0xc048),(112,0x41),(208,0x6e2c),(84,4),(84,0x1008),(288,0x80110000a),(88,8),(144,0x204000076c0068),(52,0x222),(232,0xc1000021008184),(112,0x81008),(208,0x6e8000168040da),(56,14),(104,2),(212,0)]), (_root_.OMAUnpack.u 0 [(36,0x108000a01),(408,0xfffc),(240,0x9020000808),(320,0x37e802f97a),(40,0x21),(324,0x108),(280,0x4020000c08),(640,0x4804000081),(340,0x404),(360,0xec),(284,0x102),(320,0x3716),(368,0x40000020000080000020084),(320,0x10200003b60034),(284,0x1000001000004),(320,0x3740000b40206d),(52,0)]), (_root_.OMAUnpack.u 0 [(20,0x1fff8),(36,4),(88,0x10008),(112,0x9c800b01a),(320,0x420002804),(44,0x3ce),(80,0x424),(72,0x18),(1796,0x761d86),(56,0x262),(228,0xc0000020c0488),(360,0x100000081010200000380e3),(52,0x24),(232,0x400000400001),(52,0)]), (_root_.OMAUnpack.u 0 [(60,0x100000005001001),(92,0x204000288),(156,8),(76,0x46406),(240,4),(80,0x23333),(215,0),(1,1),(404,0x54004),(112,0x2000840000a840005001),(100,0x11),(60,0x44),(108,0x101080800208),(120,8),(112,0x41),(132,0x408083040490400000c60001),(76,0x2a2c),(84,4),(84,0x118008),(264,4),(188,0xaa04170600008000001101),(112,4),(100,0x100008c0058),(112,0x2010001204),(320,0xc00043002480000000c400e100001008000902),(176,0x98),(300,10),(88,0x2008),(76,8),(120,0x80043dcc8000000024),(116,0x100080000008),(92,0x10801c01b01),(123,0),(1,1),(104,4),(128,0x4dd00fd4fc0800058042),(68,8),(80,0x40002),(132,0x14000005),(80,0)]), 0xc422050c890212240087b7ec76fffc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fff7efdffbf7b76f0210000000000, 0x285548142800000000000000000028200000000002190c0662440c8910001db761afffe0000000002bd55b05080600000000000000000a08000000000002010080810102046390000000000, (_root_.OMAUnpack.u 0 [(120,0x10080003020000000e390000003fff),(1204,0x1fffb3ff600001008003112),(80,0x180000001),(1148,0x1c000f),(124,0x408000001ff9f8),(1180,0x3c000ffff8),(64,0x60008),(52,0)]), (_root_.OMAUnpack.u 0 [(36,0x108001601),(408,0x77bc),(232,0x90000001),(328,0x3108014322),(40,0x21),(172,0x20048),(108,0x404),(52,0x10802),(272,0x6030180000402000c448),(48,6),(128,0x800000008),(348,0x1801),(116,0x23005000004800040404),(208,0xc001),(136,0x18001),(244,0x600038),(116,0x6c3),(288,0x800000804002),(180,0x4001),(180,0x8489000001c0118),(176,0x200500001),(104,0x8002),(248,0xc000219),(72,0x18002),(115,0),(1,1),(356,6),(48,5),(56,10),(68,0x8002),(52,0)]), (_root_.OMAUnpack.u 0 [(4,8),(84,0x2001),(116,0x1310006024),(404,0xfffc),(240,0x9008000102),(320,0x3108014322),(40,0x21),(72,8),(96,0x200001400b),(120,0x40202024282),(316,0x55460b8180000402000c448),(80,0x600000004),(92,0x31),(352,0x1801),(116,0x63007000004800040404),(116,0x8c),(92,0x1c001),(136,0x8091),(244,0x600038),(116,0xec3),(288,0x800000804082),(180,0x4001),(180,0x8489000001c0118),(39,0),(1,1),(80,0x8ce05),(416,0xe00035d84),(64,0x18002),(84,8),(388,6),(48,5),(56,14),(68,0x8002),(52,0)]), (_root_.OMAUnpack.u 0 [(24,0x1fc1fd),(112,0x180c0e0000210007c83c),(80,0xe701c0007dff),(2444,0x1fe03fffffe0038000e064),(124,0x390834000005b0c8000)]), (_root_.OMAUnpack.u 0 [(4,3),(64,0x30181c),(52,2),(84,0x38c030000fffe),(88,0x62),(96,0x40001),(108,0x8080000000e39004),(2152,0x356b50800000068012d81282a30001c0c8),(108,0x3618),(104,0x254a518),(76,0x4002000a2),(104,0x10004),(52,0)]), (_root_.OMAUnpack.u 0 [(36,0x100002868),(88,0x1f00ec),(120,0x4c400f80d808),(200,0x4189),(192,0x180c0e0000210003c83800000001e701c0007fff),(1960,0x3e800063),(120,0x182870404104004),(112,0x20244),(252,0x1ab5a84000001b602deead61538000e064),(124,0x310024000001b0c0000)]), (_root_.OMAUnpack.u 0 [(44,0x1fb600fd5d8),(524,0x4002),(116,0x2120014828),(80,0x210000007fbf),(568,0x7c00006004800000001040182000020101012141),(636,0x3801440000155302e1e00005808043516),(80,0x180000001),(508,0x1801060808208008000c0002),(84,0x5a54a8),(556,0x440150d0040038000e),(124,0x90a1400000730c8),(444,0x467d68),(636,0x60a),(96,0x5a000038000d361),(68,0x6800a),(52,0)]), (_root_.OMAUnpack.u 0 [(4,4),(212,0x408000242),(324,0xdb000fcdc8),(316,0x420007804),(324,0x20000808),(80,0x210000007fb7),(96,0x200000003),(356,0x10000060048),(116,0xc0102000020101012141),(204,0x8012),(108,0x101),(56,0x42008),(268,0x40000000380c1e00001008003312),(52,0x18),(52,2),(84,0x8c801),(268,0xa2),(132,0x8001060808208008010c0002),(80,0x4850a),(208,0x30404104004),(112,0x60004),(132,0xa94),(108,0x40050c00415300004),(120,0x10204000001104),(44,8),(320,8),(84,0x467868),(376,0x801480004),(104,0x20008),(156,0x28000000a802008),(92,0x8000430000824),(72,0x60008),(52,0)]), (_root_.OMAUnpack.u 0 [(20,0x3fdf8),(560,0x2190006624),(164,0x30002000006),(196,0x200008080000000c39),(280,0xaa8c170700000804001989),(84,0xc00000008),(412,4),(92,0x8600c1),(220,0x10000008049000001),(96,0x4000002aa0119),(216,0x54a),(108,0x2000860020a8c0007),(120,0x1986),(392,0x51),(40,4),(92,0x860001),(80,0xc081),(144,0x80000000400214a018),(76,0x4000000a2),(104,0x10204),(156,0x140000005401001),(100,0x400021c00069b08),(64,0x30004),(400,4),(76,6),(244,0x3f68),(80,8),(216,0)]), (_root_.OMAUnpack.u 0 [(4,4),(64,2),(152,0xa0000028),(320,0x9b200f89c8),(116,2),(88,0x8004),(112,0x8400600d),(324,0x20000808),(80,0x210000007b98),(96,0x4c),(472,0x1800006004800000001080182000020101012141),(104,2),(100,0x800006002c),(120,0x100808090a08),(256,0x40000155282e1c),(56,0x2212),(104,0x100000001000002),(84,0x8c005),(268,0xa2),(132,0x8001060808208008010c0002),(80,0x5050a),(88,0x23),(120,0x840400104004),(108,4),(136,0xa94),(108,0x4005080041528000a),(140,0x1020400000220800008),(344,8),(84,0x467468),(240,4),(80,0x232834),(316,0x28000000a80200a),(96,0x4080005121),(120,0)]), (_root_.OMAUnpack.u 0 [(132,0xe00500000055040b8380001602000d408),(640,0x1f0000180124000000061007080000804000481),(528,0x10008),(36,4),(76,0x84001500d),(84,0x60001fefc),(600,0x7ef807fd7e0400000021),(468,0x1808),(96,0x1280000e00034c04),(68,0x1a0028),(480,0x119bda),(732,0x1100443441000600038018),(108,0x20204000001cc32),(524,0x640418202482002002300008),(80,0x17972e),(52,0)]), (_root_.OMAUnpack.u 0 [(4,4),(148,0x2a8b65cdd00002010006604),(164,0x10000008041000001),(96,0x4000002a20111),(944,2),(80,0x2190006624),(80,0x30000ff7e),(84,0x3000a000006),(196,0x800080000000200008080000000c39),(788,0x400000500000014004064),(96,0x10000870001a602),(64,0xc001),(80,0x3e68),(80,8),(1056,0x5100152810040000008002180082ab6001d00c),(212,0xc08100000066180000000180000000400214a018),(76,0x4000000a2),(104,0x10204),(52,0)]), (_root_.OMAUnpack.u 0 [(20,0x60008),(56,0x600038),(64,12),(48,0x6c),(472,0x4001),(172,0x40000048688000001c01),(536,0x1002800008c000219),(60,0x1c),(484,0x800000006),(48,5),(56,10),(56,8),(652,0x84000b0080000008),(56,0x3077bc),(628,0x79080143a200000110210000018),(464,0x10024),(160,0x6030180000402000e468000003008407),(476,0x4000000040001801),(144,0x230050000048000404040000002),(52,0)]), (_root_.OMAUnpack.u 0 [(24,0x30001c),(112,0x81000000376),(208,0x40001),(116,0x449),(864,0x70001aed8),(52,12),(268,0x40002892),(1004,0x2010000604),(80,0x1a7ffe),(308,0xe390000028),(976,0x2aab65ccc0002201000622400000100000300000002),(204,0xaaa0119000008),(116,0)]), (_root_.OMAUnpack.u 0 [(8,0x88),(92,0x1c001),(132,0x809),(248,0x600038),(112,0xec),(288,0x80000080408),(184,0x4001),(172,0x8488000001c01),(47,0),(1,1),(80,0x8ce04),(412,0xe00035d8),(56,0x18),(96,8),(388,6),(48,5),(56,14),(56,8),(104,0x48),(84,0x2001),(140,0x1310006024000001),(380,0x30fffc),(268,0x90080001020000002),(360,0x310801432200000100210000018),(44,8),(96,0x200011400b),(120,0x40202024282),(396,0x55460b8180004402000c44800000200000600000004),(92,0x31),(352,0x1801),(144,0x630070000048000404040000002),(52,0)]), (_root_.OMAUnpack.u 0 [(36,0x100000082),(132,0x4e401060808208000010c0002),(72,0x485),(456,0xa8),(112,0x1860258e00015300004),(112,0x3102000000011),(372,12),(80,0x46786),(732,0x20000000a802008000000400ac000630000824),(56,7),(440,0x2000002),(60,8),(44,8),(112,0xfb400fdfd800000a),(452,0x14),(76,6),(168,0x212003c82800000240210000047fb7),(452,0x100000011800860048),(116,0xc0102000020101012141),(448,8),(268,0x400940000000380c1e00001008003b1a000000c02101c0000000)]), (_root_.OMAUnpack.u 0 [(4,3),(168,0x408),(244,0x1060808208000000c0002),(72,0x585),(204,0x8002002),(116,0x101),(36,8),(212,0x40050c0000038000e),(112,0x102000000033),(128,2),(324,0x467c6),(312,12),(52,0xa4),(103,0),(1,1),(172,10),(92,0x8000038000d36),(56,6),(336,0x24080002020000001),(208,8),(112,0xdb200fc5c800000a),(180,0x8004),(140,0x4200028040000002),(39,0),(1,1),(168,4),(168,0x20000808000000402100000c7fbf),(96,0xc8),(472,0x1800086004800000001040182000020101012141),(204,0x70028),(140,0x90000808080000004),(372,0x40000155302e1e0001100800311200000080000180000001)]), (_root_.OMAUnpack.u 0 [(8,0x54),(112,0x2000860000a8c0007),(116,0x198),(396,0x41),(40,4),(92,0x860001),(76,0xc08),(148,0x800000004002140018),(76,0x4000000a2),(96,0x102),(164,0x100000005401001),(92,0x400021c00069b),(56,3),(416,4),(76,6),(244,0x3768),(80,8),(292,10),(76,2),(172,0x63fdf8),(367,0),(1,1),(216,0x2190006624000001),(140,0x30002000a06),(196,0x200008080000004c39),(92,4),(272,0xaa8c170700008804001989000000400000c00000008),(412,4),(92,0x8600c1),(220,0x810000008049000001),(96,0x4000002aa0119),(140,0)]), (_root_.OMAUnpack.u 0 [(4,2),(84,0x8c004),(268,0x82),(132,0x8001060808208000010c0002),(72,0x505),(96,0x22),(108,0x840400104),(120,4),(132,0xa8),(112,0x4005080001528000a),(140,0x1020000000220000008),(344,8),(80,0x46746),(244,4),(76,0x23283),(320,0x20000000a80200a),(92,0x408000512),(152,4),(80,0x20001),(136,0xa0000028),(128,2),(104,8),(112,0x9b200f89c800000a),(92,0x12),(116,0x80040000004),(84,0x8400600d),(160,0x14),(76,4),(168,0x2000080800000040210000087b98),(96,0x4c),(472,0x1800086004800000001080182000020101012141),(104,2),(100,0x800046002c),(120,0x100808090a08),(124,8),(188,0x40000155282e1c00010000002212),(80,0x100000001)]), (_root_.OMAUnpack.u 0 [(44,0x38043000006),(72,0x1e),(164,0x10e8003b1a00000006390000007fff),(2324,0x3c7fbc0f1c),(88,0x18),(156,0x700000307468c000edbb0d0000)]), (_root_.OMAUnpack.u 0 [(36,0x108000a01),(48,0x108),(280,0x4020000c08),(80,0xfffc),(240,0x9020000808),(320,0x7fec02f9fb),(40,0x21),(1632,0x40000020404080000020084),(320,0x10200003b6ec34),(284,0x1000001010204),(320,0x3740000b77366d),(52,0)]), (_root_.OMAUnpack.u 0 [(4,8),(84,0x2001),(120,0x37920160748),(232,5),(88,0x4020000c08),(104,0x1fffc000001),(68,8),(148,0x102800090a),(320,0x7fec02fbfb),(40,0x21),(1364,0x4c4),(232,0x182000043819308),(124,0x400880285),(88,4),(184,0x10200003b6ec340001c00008),(84,0x2014),(272,0x42884),(208,0x3740000b77366d),(52,0)]), (_root_.OMAUnpack.u 0 [(12,0x434),(84,0x1c002),(196,0x272003c06800000001e70000003fff),(2288,0xbc8),(280,0x3840000c781a31000edfb7d8000)]), (_root_.OMAUnpack.u 0 [(4,2),(63,0),(1,1),(152,0x1ff700bdfdc),(435,0),(1,1),(120,0x400200000014),(84,0x7f2c02cbeb),(80,0x210000007fff),(1664,0x380001000010a21),(52,0x4028),(160,0xd9000029d8d1a4),(448,0x989002200a14),(83,0),(1,1),(160,0x314000097172e5000edbb0d0000)]), (_root_.OMAUnpack.u 0 [(40,0x2408000202),(324,0x1ff300bc7cc),(316,0x420002804),(44,0x42),(280,0x1028000b0a),(80,0x210000003fff),(1552,0x400000404081),(324,0xd9000029d8d1a4),(356,0x10000008101020000008021),(336,0x1000001014284000edbb0d0000)]), (_root_.OMAUnpack.u 0 [(4,10),(84,0x804000181),(84,0x3fff8),(560,0x2190006624),(164,0x38043000006),(72,10),(124,0x200008080000000639),(1400,0x80110050a),(88,8),(144,0x204000076dd868),(396,0x85108),(204,0xc0000040c081),(132,0x2855180508),(88,8),(104,0x1000001010204),(52,0)]), (_root_.OMAUnpack.u 0 [(4,4),(64,2),(152,0x40a0002428),(320,0x1ff300bcfcc),(116,2),(88,0x8004),(116,0xde480581d2),(236,0x14),(84,0x1028000b0a),(80,0x210000007fff),(1308,0x700002),(84,0x805),(272,0x10a21),(212,0xd9000029d8d1a4),(88,0x131),(232,0x60800010e064c2),(128,0x1002200a14),(83,0),(1,1),(160,0x1000001014284000edbb0d0000)]), (_root_.OMAUnpack.u 0 [(4,8),(76,0x46602),(88,0xe00035c),(60,0x18),(416,4),(68,6),(48,4),(56,14),(56,8),(420,0x44),(96,0x1000e0008),(68,0x600038018),(100,0x40480000000ec),(488,0x40010001),(156,0x4000004868c000001c01),(372,4),(236,0x100008a00580000055060b8180004603000d60c000002),(500,0x1880001801),(108,0x630070000048000004),(36,2),(412,0x24),(88,0x10008),(36,4),(160,0x98801301701000080000060030fffc),(640,0x790c0543a700000110210000018000)]), (_root_.OMAUnpack.u 0 [(36,0x70001ae18),(52,12),(268,0x40002882),(960,0x30001c00c),(100,0x81000000376),(220,0x40001001),(104,0x449),(928,0x2a8b65ccc00022010006204000001),(260,0xaa20111000008),(920,2),(80,0x2010000624),(80,0x3001a7ffe),(180,0x80008),(140,0xe390000028000)]), (_root_.OMAUnpack.u 0 [(8,0x2a),(112,0x618086380005440001),(68,12),(48,0x44),(532,0x400000208000000013900418202482000006300008),(72,0x1316),(476,0x80000002a008),(100,0x1002b00018c000209),(60,0x1c),(412,3),(84,0x119e98),(608,5),(80,0x18),(112,0x84000f0080000008),(56,0x11fedc),(372,0x8000008),(56,2),(44,2),(128,0x3ef003fffe000002c021),(412,2),(80,0x10024),(160,0x6030380000402000ec68000003008407),(600,0x40000004600218012400000002300508000080404048504),(72,0)]), (_root_.OMAUnpack.u 0 [(140,0x4100150000040000008002180002ab6001d),(112,0xc08000000066),(112,0x800000004002140018),(76,0x4000000a2),(96,0x102),(808,0x400000400000015004064),(92,0x10000870001a6c),(56,12),(92,0x3768),(80,8),(936,0x10000028),(76,8),(112,0x2190006624000001),(56,0x18ff7e),(84,0x30002000a06),(196,0x200008080000004c39),(731,0),(1,1),(44,4),(312,0x2aab65cdd0002201000662400000100000300000002000810000008049000001),(96,0x4000002aa0119),(140,0)]), (_root_.OMAUnpack.u 0 [(32,0x20008008),(148,0x40400000002),(216,0x100043000000600038),(112,0xcc),(120,12),(164,0x102),(248,0x418202482000002300008),(72,0x1716),(156,3),(52,0x29),(108,4),(172,8),(92,0x200000e00034d8),(56,0x18),(172,8),(324,0x119f98),(336,0x2001),(144,0x108000a0100000008),(40,4),(163,0),(1,1),(172,0x31fefc),(268,0x90200008080000004),(204,2),(128,0x36e803f97a000002c021),(168,0x1c00a),(140,0x24000202020000001),(376,0x55440b8380004402000c44800000200000600000004),(92,0x32),(476,0x6000218012400000006100708000080404048504),(72,0)]), (_root_.OMAUnpack.u 0 [(8,0x88),(104,0x210100041),(119,0),(1,1),(132,0x2a),(116,0x100042000054200028),(112,0x88),(48,8),(80,0x23001),(272,0x208),(132,0x2000418202482000006300008),(72,0x1516),(87,0),(1,1),(80,0x8ca0c),(320,0x80000002a008008),(92,0x1020001448),(124,2),(344,2),(84,0x119d98),(252,0x48),(112,0x20010000001),(88,0x210018034),(156,5),(75,0),(1,1),(196,0x21ee60000001),(84,0x80004),(132,0x2800000a),(132,8),(100,2),(128,0x26e803ea7a000002c021),(72,8),(96,0x200011800b),(120,0x40202024282),(124,2),(192,0x55420b83000040000008848),(80,0x400000004),(92,0x13),(476,0x6000218012400000006200708000080404048504),(72,0)]), (_root_.OMAUnpack.u 0 [(20,0x10004),(160,0x100000121a20000006),(480,0x18002),(56,0x18000e),(64,3),(52,0x5b1),(440,0x2000000018),(48,0x14),(52,2),(56,2),(588,0x400a00002300008642),(52,7),(660,0x1e420050e880000044),(36,4),(656,0x210002c020000002002100000c9def),(448,0x10000000100006004),(144,0xc0100000120001010100000008),(500,0x4009),(192,0x380c160000100800391a000000c02101c0000000)]), (_root_.OMAUnpack.u 0 [(44,0x20000020102),(188,0x10004),(160,0x21220000006),(64,0x22),(96,0x70004),(132,0x2024),(244,0x18000e),(116,0x7b1),(48,2),(392,0x18),(48,0x14),(52,3),(56,2),(96,4),(76,0x23381),(416,0x38000d762),(52,6),(340,0x240200004080000008),(316,0xc420050c88000004),(40,4),(52,0x12),(88,0x8004),(140,0x4c40018090000004),(376,0x2100000cbfff),(96,0xc4),(352,0x6004),(144,0x10c0180000120001010100000008),(80,2),(100,0x800045002c),(120,0x100808090a08),(392,0x155382e160001100800311200000080000180000001)]), (_root_.OMAUnpack.u 0 [(20,0xc0007),(116,0x1d8),(632,0x810000003),(216,0x40001),(116,0x449),(216,0x1c0006bb),(56,3),(592,0x18),(320,0x40002892),(444,0x61fff8),(560,0x2010000604),(64,2),(324,0xe390000028),(336,0xaa8c170300008804001889000000400000c00000008),(500,0x8600c),(344,0xaaa0119000008),(116,0)]), (_root_.OMAUnpack.u 0 [(172,0x800000024802bc0018200000040050c0001f7b000e8),(108,0x706000000033),(1092,0x376a0000020000000a80203a),(92,0x8000438000d36),(56,6),(1116,0x30802001e06),(68,4),(168,0x10e8003b1a000000cc3900000c7fbf),(1056,0x81000000884900000102),(228,0x4000017ffb3ffe8001100800331200000080000180000001)]), (_root_.OMAUnpack.u 0 [(28,0xc101041),(112,0x18),(140,0x2a),(112,0x10004300005440001),(116,0x44),(48,8),(72,0x232),(280,0x208),(132,0x2000418202482000006300008),(72,0x1316),(224,0x200520001),(92,8),(160,0x80000002a008),(100,0x200010c000209),(60,0x18),(92,2),(320,2),(84,0x119e98),(363,0),(1,1),(112,0x108001e010000001),(132,5),(75,0),(1,1),(196,0x11fedc000001),(84,4),(132,0x1020000908),(132,8),(100,2),(128,0x36e003fb7a000002c021),(172,0x20048),(160,0x4040000002010802),(80,2),(240,0x6030380000402000cc48000002000006),(128,0x80000000c),(472,0x4000218012400000002300508000080404048504),(72,0)]), (_root_.OMAUnpack.u 0 [(196,0x1b40003100000001aa0a8400c143b602deeac01538000e064),(100,0x311200000001b),(2348,0x4800014b4000000015),(244,0xfc1ff00001600180c0e0000272007c87c04000241e701c00c7fff)]), (_root_.OMAUnpack.u 0 [(136,0x354150800000068012d81002a30001c0c8),(100,0x36),(112,0x2540518),(76,0x4002000a2),(87,0),(1,1),(2072,0x2a),(108,0x3000000280030181c),(52,2),(84,0x38c030018fffe),(88,0xa062),(96,0x40001),(136,0x8080000004e390040000000)]), (_root_.OMAUnpack.u 0 [(20,0x10004),(160,0x100000121a30000006),(384,0x11),(96,0x38002),(56,0x18000e),(116,0x101200000007b1),(367,0),(1,1),(72,0x18),(48,0x14),(52,3),(56,2),(416,2),(80,0x119c08),(92,0x38000d762),(52,6),(660,0x1e430050e8c0000044),(36,4),(372,9),(88,0x4002),(196,0x262000c048000002002100000cbfff),(448,0x6200006004),(144,0x10c0180000120001010100000008),(399,0),(1,1),(292,0x400022801600000155382e160001180c04359704000080000180000001)]), (_root_.OMAUnpack.u 0 [(36,0x200000201),(196,0x10004),(160,0x21220000006),(160,0x30004),(120,6),(256,0x18000e),(116,0x5b1),(84,4),(356,0x18),(48,0x14),(52,2),(56,2),(232,0x801400004),(88,2),(268,0x300008642),(52,6),(304,0x240000004),(36,8),(316,0xc420050c88000004),(40,4),(280,0x4200058040000004),(376,0x2100000c9def),(96,0x200000002),(352,0x6004),(144,0xc0100000120001010100000008),(180,0x8012),(164,0x10100000008042008),(348,0x380c160000100800311200000080000180000000)]), (_root_.OMAUnpack.u 0 [(36,0x100000082),(132,0x4e003060808208000010c0002),(72,0x505),(416,0x11),(40,0xa8),(112,0x42060058a0001528000a),(112,0x102000000022),(372,0x4000008),(80,0x46746),(644,0x2000020000000a81394b8),(88,0x408000512),(496,0x2000002),(60,0x100008),(44,8),(112,0x9b700f89dc00000a),(412,9),(40,0x14),(76,0x40020000006),(168,0x42003086800000040210000087b98),(568,0x3e00086004800000001080182000020101012141),(448,0x1000008),(196,0x400023001640000155282e1c0001080404269704),(72,0x100000001)]), (_root_.OMAUnpack.u 0 [(4,2),(76,0x8c8),(276,0x82),(132,0x8001060808208000010c0002),(72,0x485),(204,0x30404104),(108,6),(144,0xa8),(112,0x40050c00015300004),(112,0x102000000011),(52,8),(320,8),(80,0x46786),(380,0x801480004),(88,2),(172,0x20000000a802008),(92,0x8000430000824),(56,6),(96,4),(79,0),(1,1),(132,0x408000242),(132,2),(104,8),(112,0xdb000fcdc800000a),(208,4),(112,0x4200078040000004),(132,0x14),(76,4),(168,0x2000080800000040210000047fb7),(96,0x200000003),(356,0x10000860048),(116,0xc0102000020101012141),(204,0x8012),(164,0x10100000008042008),(80,8),(268,0x40000000380c1e0000100800331200000080000180000000)]), (_root_.OMAUnpack.u 0 [(4,4),(88,0x10008),(112,0x9c800b01a),(84,0x1fffc),(348,8),(64,4),(148,0x3ffc02ffff),(40,0x21),(516,5),(88,0x16030000e0c),(640,0x4804000081),(472,0x4000000028),(228,0xc0480000000ec),(400,0x400000208),(52,0x1008),(152,0x3716),(456,0x222400880005),(88,4),(144,0xc1000021018384003b60034),(340,14),(56,0x40804),(48,2),(160,0x3740000b40206d),(52,0)]), (_root_.OMAUnpack.u 0 [(40,0x2190006624),(80,0xfffe),(84,0x30002000006),(196,0x200008080000000639),(840,0x28),(84,0x2010000604),(140,0x8041),(96,10),(876,0x410014),(228,0xc08000000076),(92,0x40005),(192,0x102),(780,0x2814480028),(84,2),(144,0xc000004008110001db001a),(92,0x2851180008),(88,8),(104,0x1000001000004),(52,0)]), (_root_.OMAUnpack.u 0 [(80,0x8000080000002804e40e),(88,0x102000144),(472,0x1000002),(84,0x119998),(732,0x4400000002a00200010108180062800054200028008),(100,0x8000000088),(532,0x400000208000000013840c18202482000006300008),(72,0x1516),(432,0x400002),(192,0x100008c00580000055020b83000042010009a0c),(640,0xf8002180124000000062007080000804000481),(440,0x24),(36,5),(88,0x10008000001804),(84,0x10801c01f01),(76,0x40021ee64),(372,0x8000008),(56,0x40002),(44,2),(128,0x26fc07ea7f040002c021),(40,0)]), (_root_.OMAUnpack.u 0 [(84,0x400000400000014004064),(88,0x10000870001a6),(60,12),(92,0x3668),(80,8),(1056,0x4100150010040000008002180002ab6001d00c),(100,0xc08000000066),(112,0x1800000004002140018),(76,0x4000000a2),(96,0x102),(751,0),(1,1),(44,4),(172,0x2a8b65cdd00022010006604000001),(140,0x810000008041000001),(96,0x4000002a20111),(860,0x10000028),(84,0x802),(160,0x21900066240000010000030018ff7e),(84,0x3000a000a06),(196,0x800080000000200008080000004c39),(40,0)]), 0x761d861fff8000000266000000000000000001000800000000000000000009c8c0b01a20c04880000000000000000000000000000000000000000000000000000000000000000420102804081010203ce0380e3000000000006640000000000000000180000000000000000000000000004000004000010000000000000, 0x4cc000000000000000002001000000000000000000013918160344180910000000000000000000000000000000000000000000000000000000000000000000000000000000000003b0ec30fffc0000000cc8000000000000000030000000000000000000000000000800000800002000000000000000000000000000000000000000000000000000000000000000210081402040808101e701c0718000, 0xffdeedf7f76eeedda043db761a7ffe00000000000000000000000000000000000000000000000000691089442448889120210040108000, 0x1c0000913300000000000008201480040000000000000000000de6e0d89db0e064c20000000000000000000000142aa40a1400000000000000000014100000000007fef76fbfbb7776ed021edbb0d7fff, (_root_.OMAUnpack.u 0 [(16,0xfffc),(600,0x10080003020000000e39),(604,0x55460b8180000402000c448),(80,0x600000004),(500,0xaae311f),(648,0x600038),(116,0xec3),(524,0x40001),(124,0x408000001c4938),(536,0xe00035d84),(64,0x18002),(580,0x4000289e8),(116,0)]), (_root_.OMAUnpack.u 0 [(40,0x188400a191),(316,0x120000002),(408,0x420000003bde),(236,0x210002c02),(212,0xc008),(112,0x1802000002400020202),(176,0x100000001),(468,0x70182c00002010006224),(48,3),(160,0x4009),(112,0x808),(52,0x21004),(160,0x20008),(176,0x4244800000c0008),(284,0x1000001008004),(236,0x30001c),(120,0xb639),(144,0x18002),(136,0x30002),(152,3),(52,0x28),(52,4),(68,0x4001),(116,2),(460,0x600010c84),(64,0xc001),(220,0x400a00002),(104,0x10004),(52,0)]), (_root_.OMAUnpack.u 0 [(44,0x24020000408),(320,0xc420050c88),(116,2),(88,0x8004),(112,0x4c4001809),(404,0x210000003fff),(96,0xc4),(352,0x6004),(112,0x10c01800001200010101),(112,2),(100,0x800005002c),(120,0x100808090a08),(312,0x155382e1600001008003112),(80,0x180000001),(272,0x2000002010208),(180,0x10004),(176,0x212240000060004),(48,0x23),(96,0x70004),(136,0x20244),(240,0x18000e),(124,0x7b1c8),(40,2),(392,0x18),(48,0x14),(52,3),(72,0x20008),(80,4),(80,0x233814),(412,0x38000d763),(68,0x60008),(52,0)]), (_root_.OMAUnpack.u 0 [(16,0x8312),(108,0x30181c0000420007907),(84,0x1ce038000fbfe),(128,0x1f8074),(112,0x2100054024),(2204,0x36c05bdd5ac0070001c0c8),(108,0x620048000003618),(168,0x4801211528),(168,0x808100000040008000)]), (_root_.OMAUnpack.u 0 [(44,0x62000000018),(60,0x1c0c0f),(136,0x8180000000fff01c0007fff),(2444,0x3ffff9c0000003400d6c2941f38000e064),(124,0x10004000001b0c0000)]), (_root_.OMAUnpack.u 0 [(40,0x1b6401f8b9),(320,0x1204000101),(320,0x4000101),(84,0x42000000ff7e),(124,0x4002),(112,0x210001402),(212,0x300000c009),(120,0x2080304000040202024282),(168,0x64),(468,0x800002aa605c3c00002010006224),(80,0x300000002),(128,0x38014),(112,0x4800040404),(268,0x20c101041001000180004),(80,0xb0a14),(152,0x18),(172,0x20408),(236,0x800a180080070001c),(120,0x20408000006618),(156,0x4001001),(168,0x808100000040008),(120,0x8cf8d),(315,0),(1,1),(324,0x14),(96,0x10000070001a6c2),(64,0xc001),(152,6),(52,0x52),(120,0x8002),(52,0)]), (_root_.OMAUnpack.u 0 [(40,0x1b6001f9b9),(108,2),(212,0x204000121),(320,0x4000101),(84,0x42000000ff6e),(236,0x210003c02),(212,0x200000c009),(120,0x180204000040202024282),(172,0x1000000018),(464,0x8000000070183c00002010006624),(48,3),(160,0x4009),(112,0x808),(52,0x21004),(84,0x144),(132,0x100020c101041001002180004),(80,0x90a14),(75,0),(1,1),(88,0x464008),(288,0x1528),(108,0x800a180082a600008),(120,0x20408000002208),(168,0x18202082002),(112,0x30002),(79,0),(1,1),(84,0x8cf0d),(240,4),(396,0x50000001500401),(96,0x10000860001048),(68,0xc001),(220,0x400a40002),(104,0x10004),(52,0)]), (_root_.OMAUnpack.u 0 [(92,0x55060b8180000402000c408),(580,0xaa63117),(624,4),(76,4),(84,0x60000fffc),(600,0x800080000010080003020000000e39),(564,0xe00035c04),(64,0x18002),(580,0x4000288e8),(636,0x600038018),(104,0xec3),(536,0x40001001),(124,0x408000001c4938000)]), (_root_.OMAUnpack.u 0 [(16,0xc008),(104,0x218030000024000002),(184,0x62),(468,0x2a8705c2c00002010006204),(107,0),(1,1),(100,0x4000028016),(112,0x804000481),(320,0x188402a193),(324,0x12010000204),(240,2),(76,2),(84,0x420300007ffe),(35,0),(1,1),(88,0x4002),(124,0x262004c04c04),(168,3),(48,2),(56,6),(68,0x4001),(79,0),(1,1),(496,0x70001ae06),(64,0xc001),(84,2),(80,0x11980a),(360,0x200080008),(160,0x4244800000c0008),(284,0x1000001008104),(248,0x30001c00c),(108,0xf639),(52,0x118),(92,0x40038002),(136,0x10122),(56,0)]), (_root_.OMAUnpack.u 0 [(36,0x200000002),(352,0x6004),(104,0xc010000012000001),(220,0x8012),(99,0),(1,1),(52,0x42),(280,0x380c1600001008003102),(316,0x240000004),(328,0xc420150c98),(316,0x420005805),(56,8),(263,0),(1,1),(84,0x210180001def),(64,4),(356,0x18),(43,0),(1,1),(56,2),(72,0x20008),(216,0x801000004),(104,0x20008),(252,0x300008602),(68,0x60008),(324,0x2000002010008),(196,0x100040004),(160,0x212240000060004),(160,0x300040004),(120,0x60004),(252,0x18000e004),(124,0x5b1c8000)]), (_root_.OMAUnpack.u 0 [(8,0xc4),(352,0x6004),(104,0x10c018000012000001),(120,2),(100,0x800005002c),(112,0x1008000902),(320,0x154382e1600001008003102),(324,0x24020000408),(320,0xc420150c98),(116,2),(88,0x8004),(124,0x4c4009809808),(231,0),(1,1),(75,0),(1,1),(112,0x210180003fff0000002),(392,0x18),(43,0),(1,1),(56,3),(72,0x20008),(80,4),(80,0x233014),(412,0x38000d703),(68,0x60008),(324,0x2000002010208),(196,0x100040004),(160,0x212240000060004),(48,0x23),(96,0x80070004),(136,0x20244),(252,0x18000e006),(124,0x7b1c8000)]), (_root_.OMAUnpack.u 0 [(152,0xc000030024800002a8e25cfd00003018006b06),(208,0x19000038014),(104,0x48000004),(892,2),(160,0x6dd00ff2fc0800000042030000ff7e),(124,0x4002),(116,0x6910054424),(832,0x233774),(92,0x10000070001a602),(64,0xc001),(160,0x604),(44,0x42),(120,0x8002),(892,0x80830c04b1c00c0076001d00c),(108,0x2e2c58000006618),(160,0x6000040010011),(176,0x889120000040008000)]), (_root_.OMAUnpack.u 0 [(68,0x80000000c00008012),(99,0),(1,1),(52,0x42),(280,0x4000018012400000003b0c5e8000180c003783),(747,0),(1,1),(216,0x5220078958),(52,8),(348,0x36e007fb7e04000000210180007fb7),(668,2),(140,0x801080004),(104,0x20008),(160,0x20000028000000a0139a9a),(84,0x800043000082),(76,0x60008),(720,8),(128,0x23200430404104404),(112,0x60004),(252,0x28800a94080204041860258e00615730004804),(124,0x13162c0000011040000)]), (_root_.OMAUnpack.u 0 [(4,2),(100,0x1b00006002c),(112,0x1008000902),(320,0x6000018012400001546a2e7c80000804002683),(760,0x1002),(88,0x800008004),(124,0x8680e00da08),(231,0),(1,1),(160,0x26e807ea7e04000000210100007b99),(672,0x20000004),(80,0x232034),(320,0x20000028000000a01399ba),(92,0x4080005101),(796,0x823),(120,0x23081c40400104004),(108,4),(256,0x28800a94080204041860258a006156b000a802),(124,0x15162c0000022080000)]), (_root_.OMAUnpack.u 0 [(76,0x200086040000c000703),(108,0xd8),(172,0x1000400508),(140,0x20200000001),(228,0x364059c548000400000008),(56,0x62),(212,0x8002101),(1644,0x2000c0607),(140,0x63eff8),(124,0x1e00d),(140,0x8400050080000004),(40,2),(168,0x8312000024),(140,0x420007907000000481ce038),(180,0x180040000008),(88,0x40004),(80,0)]), (_root_.OMAUnpack.u 0 [(12,0x188),(104,0x40a1c101041),(120,0x809),(144,0x2a028),(112,0x10004302005460003818),(140,0x6c000000368),(88,8),(416,0x1020084000001b202ce2a4000200000004),(56,0x31),(1392,0x848),(112,0x3c01b000001),(112,0x131001e034000001),(132,5),(112,0x1000603038),(176,0x31fffc0900000848),(84,0x10008),(124,0x8000808),(147,0),(1,1),(76,0x4189000012),(168,0x210003c83800000241e701c0000000)]), (_root_.OMAUnpack.u 0 [(16,0x8002),(56,0x30001c),(116,0x10910000003b62),(148,0x18002),(128,0x400000702),(804,12),(104,0xa00000600010c94),(52,13),(132,8),(100,0x400a00002),(87,0),(1,1),(1032,0x6210028644000002004200001b3bde),(268,0x690002c0a00000021),(820,0x3002),(164,0x7618ac0000b010086a2c000001400003),(160,0x40000000400004009),(192,0x80800000040210040000000)]), (_root_.OMAUnpack.u 0 [(24,0x1c000f),(116,0x408000001ff9),(1184,0x3c000fffe),(52,6),(1352,0x10080003020000000e3900000fbfff),(1284,0x1fffb3ff60001900800311200000080000180000001)]), (_root_.OMAUnpack.u 0 [(8,0x22),(96,0x70004),(136,0x800000a0648),(184,0x4001),(56,0x18000e),(116,0x8488000001fb1),(692,12),(76,0x23381),(312,6),(104,0x50000038000d76e),(56,0x68),(744,0x12),(88,0x8004),(144,0xdc480181920000042),(372,0x3108014322000001002100000dbfff),(672,2),(100,0x3900045002c),(120,0x100808090a08),(392,0x18010000001557b2e7600015808043516000000a0000180000001)]), (_root_.OMAUnpack.u 0 [(12,0x104),(132,0x100020c101041000002180004),(72,0x90a),(83,0),(1,1),(76,0x464),(292,0x15),(116,0x800a180002a600008),(112,0x204000000022),(164,0x18202082),(108,3),(95,0),(1,1),(84,0x8cf0c),(240,4),(396,0x40000001500401),(96,0x10000860001048),(56,12),(232,0x400a40002),(87,0),(1,1),(120,4),(99,0),(1,1),(116,0x1b6001f9b90000014),(80,2),(84,8),(128,0x204000121),(160,0x28),(76,8),(168,0x400010100000008042000008ff6e),(152,2),(112,0x210003c020000002),(184,0x200010c009),(120,0x180204000040202024282),(172,0x1000000018),(271,0),(1,1),(240,0x8000000070183c00002010006624000001000003),(160,0x4009),(192,0x80800000040210040000000)]), (_root_.OMAUnpack.u 0 [(84,0x20c101041000000180004),(72,0xb0a),(160,0x18),(164,0x204),(244,0x800a180000070001c),(112,0x204000000066),(164,0x4001001),(152,0x80800000004),(136,0x8cf8c),(315,0),(1,1),(324,0x14),(92,0x10000070001a6c),(56,12),(164,6),(52,0x52),(108,8),(215,0),(1,1),(116,0x1b6401f8b90000014),(324,0x120400010100000008),(204,8),(168,0x400010100000008042000018ff7e),(124,0x4002),(140,0x2100014020000001),(44,8),(140,0x300010c009),(120,0x2080304000040202024282),(168,0x64),(548,0x800002aa605c3c0002201000622400000100000300000002),(128,0x38014),(140,0x48000404040000002),(52,0)]), (_root_.OMAUnpack.u 0 [(4,5),(88,0x4020000c08),(80,0x1fffc),(404,0x38043000006),(72,10),(124,0x10e8003b1a0000000639),(1720,0x400880285),(88,4),(144,0x10200003b6ec34),(412,0x2c7d9c0508),(88,8),(104,0x700000307060c),(52,0)]), (_root_.OMAUnpack.u 0 [(44,0x3fe60178f98),(316,0x1204000101),(324,0x2050001614),(80,0x420000007ffe),(236,0x210001402),(44,0x21),(1596,0x1b2000053b1a348),(320,0x2000002020408),(356,0x2000002028508001db761a),(336,0x80000040808100000040108000)]), (_root_.OMAUnpack.u 0 [(44,0x3fe60179f98),(104,2),(63,0),(1,1),(152,0x2050001214),(236,0x28),(84,0x2050001614),(80,0x42000000fffe),(35,0),(1,1),(88,0x4002),(116,0x6f2402c0e9),(1424,0x21442),(212,0x1b2000053b1a348),(72,0x380001),(88,0x4028),(288,0x2004401428),(84,2),(144,0x2000002028508001db761a),(56,0x988),(228,0x30400008703261),(52,0)]), (_root_.OMAUnpack.u 0 [(60,0x800000028008008),(88,0x200010e00034c),(60,0x18),(412,0x366a),(80,0x38),(620,0x2a002),(116,0x100043000054600038018),(100,0xcc),(436,0x18000000248021400182),(96,0x4000000a6300008),(72,0x706),(432,2),(216,0x55060b8380004402000cc08000002),(468,0x81000000804100000102),(96,0x4000002a6311708),(528,5),(88,0x1004),(76,4),(84,0x60031fefc),(404,0x3080a000a06),(196,0x800080000010e8003b1a000000cc39),(40,0)]), (_root_.OMAUnpack.u 0 [(4,12),(104,0x80000070001ae1c),(52,13),(96,6),(80,0x119808),(1052,0x80020002000030001c00c),(104,0x10910000003f62),(52,0x11),(96,0x40038002),(136,0x40000050324),(968,0x30020000002a8f65cec0002b010006a040000014),(79,0),(1,1),(100,0x1c800228016),(112,0x804000481),(884,2),(160,0x62100a866c000002004203001b7ffe),(36,9),(88,0x4002),(144,0x6e2404c0cd0400021),(52,0)]), (_root_.OMAUnpack.u 0 [(3,0),(1,1),(104,0x801000004),(88,2),(164,6),(104,0x40000030000860a),(56,0x68),(852,0x300040004),(112,0x800000e04),(260,0x40010001000018000e004),(104,0x8488000001db1),(792,0x80000000800008012),(99,0),(1,1),(52,0x8042),(164,0x1801),(144,0x3b0c5600005808003502000000a),(988,0xd2000581500000042000008),(348,0x3108054336000001002101800d9def)]), (_root_.OMAUnpack.u 0 [(4,12),(76,0x23301),(312,6),(104,0x40000038000d70e),(56,0x68),(740,0x22),(96,0x80070004),(136,0x800000a0648),(252,0x40010001000018000e006),(104,0x8488000001fb1),(692,2),(100,0x3900045002c),(112,0x1008000902),(348,0x18010000001547b2e7600015808003502000000a),(732,0x12),(88,0x8004),(144,0xdc4809819a0800042),(211,0),(1,1),(160,0x3108054336000001002101800dbfff)]), (_root_.OMAUnpack.u 0 [(16,0x5405),(112,0x2000860400a8c000703),(108,0xd8),(56,0xc4),(108,0x2050e0808208),(120,0x4048),(256,0x204010800000364059c548000400000008),(56,0x62),(80,0x1b4),(88,4),(1580,10),(108,0x2000c0607),(176,0x63fff8000000424),(116,0x1e00d8000008),(112,0x98800f01a0000008),(132,2),(76,0x8312000024),(140,0x420007907000000483ce038),(68,0x480000424),(84,0x8004),(124,0x4000404),(72,0)]), (_root_.OMAUnpack.u 0 [(36,0x2000800a1),(144,0x40400000002),(224,0x10004302000060003818),(104,0x6c),(168,0x10004202),(372,0x1b202ce2a4000200000004),(56,0x31),(1480,0x3c01a),(140,0x108000a0100000008),(40,4),(200,0x1000603038),(136,0x31f7fc),(148,0x30008000001),(92,0x80008),(232,0x4189000012),(168,0x210003c83800000240e701c0000000)]), (_root_.OMAUnpack.u 0 [(140,0x410015000004000830c04b1c0002ae60009),(112,0x262c000000022),(48,4),(116,0x11900018202082),(108,3),(820,0x4000004000000150273d3),(92,0x10000860001048),(56,12),(91,0),(1,1),(140,0x400a40002),(87,0),(1,1),(788,0x10000028),(76,12),(196,0x6dc007f6f40000058042000008ff6e0000008),(80,2),(44,2),(112,0x291003c4a4000002),(747,0),(1,1),(240,0x8000430024800000007618bd00003018086f2e080001000003),(160,0x40000000600004009),(192,0x80800000040210040000000)]), (_root_.OMAUnpack.u 0 [(48,0xc00008002002),(152,0x111200000008),(216,0x41860258e000003b000e8),(108,0x1716000000033),(772,0xc08),(44,0xa4),(103,0),(1,1),(176,0x119fb8),(88,0x8000038000d36),(56,6),(836,0x8004),(144,0xd2200288480000024),(35,0),(1,1),(168,6),(168,0x36e803f97a000002c02100000c7fbf),(772,0x32000070028),(140,0x90000808080000004),(372,0x600021801240000155712e7e8001180c04359704000080000180000001)]), (_root_.OMAUnpack.u 0 [(12,0x822),(108,0x23001840400104),(120,4),(248,0x20800a80000200041860258a000156b000a8),(108,0x1516000000022),(696,0x20000004),(76,0x23283),(324,0x20000020000000a8139db8),(88,0x408000512),(804,0x1012),(116,0x8000480040000004),(88,0x8680600da),(156,0x8000014),(76,6),(168,0x26e803ea7a000002c0210000087b98),(672,2),(100,0x1b00046002c),(120,0x100808090a08),(124,8),(196,0x6000218012400001556a2e7c8001080404269704),(72,0x100000001)]), (_root_.OMAUnpack.u 0 [(20,0x20008),(160,0x4244000000c),(288,0x1000001008),(248,0x30001c),(116,0xb62),(148,0x18002),(120,3),(168,3),(52,0x28),(52,4),(56,4),(128,2),(460,0x600010c84),(52,12),(232,0x400a00002),(87,0),(1,1),(336,0x188400a1910000008),(40,8),(248,0x120000002),(36,4),(372,0x420000193bde),(264,0x210002c020000002),(184,0xc008),(140,0x18020000024000202020000001),(148,0x100000001),(516,0x70182c00002010006224000001000003),(160,0x4009),(192,0x80800000040210040000000)]), (_root_.OMAUnpack.u 0 [(20,0x20008),(160,0x4244000000c),(292,0x10000010081),(244,0x30001c),(116,0xf62),(52,0x11),(96,0x38002),(132,0x1012),(156,3),(52,0x28),(52,6),(56,4),(91,0),(1,1),(496,0x70001aec4),(52,12),(96,2),(80,0x119c08),(480,0x188400a1910000008),(40,8),(284,0x120100002040000004),(372,0x420000197ffe),(36,9),(88,0x4002),(140,0x262000c048000002),(184,0xc008),(140,0x218030000024000202020000001),(148,0x62),(576,0x2aa705c2c00022010006224000001000003000000020000001),(100,0x4000228016),(120,0x80404048504),(72,0)]), (_root_.OMAUnpack.u 0 [(12,0x104),(132,0x100020c101041000002180004),(72,0xa0a),(83,0),(1,1),(84,0x46002),(284,0x15),(116,0x800a100002a500014),(112,0x204000000044),(56,0x11),(108,0x420200082),(120,2),(83,0),(1,1),(84,0x8ce8c),(216,4),(424,0x400000015004014),(92,0x810000a24),(152,2),(80,0x119418),(264,4),(99,0),(1,1),(116,0x136401f1390000014),(80,2),(84,0x100008),(132,0x50000014),(156,0x28),(76,8),(164,0x400010100000008042000010f73),(40,9),(116,0x40020000002),(88,0x420030068),(208,0x300010c009),(120,0x2100304000040202024282),(168,0x26),(275,0),(1,1),(192,0x800002aa505c3800020000004424),(108,0x2000000020000001),(100,0x4000230016),(120,0x80404048504),(72,0)]), (_root_.OMAUnpack.u 0 [(8,0x2a),(116,0x100043000054600038),(112,0xcc),(436,0x8000000248021400182),(96,0x4000000a6300008),(72,0x706),(488,0x80000002a008008),(92,0x200010e00034d8),(56,0x18),(412,0x376a),(80,0x38),(612,5),(75,0),(1,1),(172,0x31fefc),(404,0x30802000a06),(196,0x10e8003b1a000000cc39),(412,2),(272,0x55460b8380004402000cc4800000200000600000004),(412,0x81000000804900000102),(96,0x4000002ae311f08),(132,0)]), (_root_.OMAUnpack.u 0 [(20,0x1fffc),(404,0x30002000006),(196,0x10e8003b1a0000000639),(516,5),(88,0x4020000c08),(460,0x8041),(96,10),(556,0x28),(228,0xec),(412,0x248005),(192,0x706),(456,0x400880005),(88,4),(144,0x10200003b60034),(412,0x2c591c0008),(88,8),(104,0x700000300000c),(52,0)]), (_root_.OMAUnpack.u 0 [(40,0x6fd005f6f4),(116,0x42000000fffe000000801),(88,0x400004002),(116,0x2f3402c4ed),(880,0x28),(84,0xb018000706),(320,0x4804000081),(792,0x410014),(228,0x6e2c000000076),(56,0x401),(76,0x1008),(152,0x3012),(780,0x2814480028),(84,2),(200,0x6e80001680c1da001db001a0000e000000888),(68,2),(160,0x30400008402061),(52,0)]), (_root_.OMAUnpack.u 0 [(84,0x400000400000014027337),(88,0x810000a2),(156,0x10000002),(80,0x119018),(1052,0x410015001004080830c04b140002ad60015004),(100,0x2a2c000000044),(56,0x411),(108,0x11840c20200082),(120,2),(751,0),(1,1),(192,0xc000430024800002a8d45cf900021008004d06),(107,0),(1,1),(100,0xd800230016),(112,0x804000481),(800,0x10000028),(84,0xc02),(196,0x4dd00fd4fc0800058042020010f732000000809),(116,0x4000240020000002),(96,0x43407006d04),(72,0)]), 0x80110050a0000000000000000000a080000000000804000181000204000076dd86bfff800000026600000000000000000100080000000000000000001bc9c1b03a61c0c984000000000000000000000008510800000000000000000000000000000000000ffdeedf7f76ee6cda0420000000000e0000480000000000000004100a00000000000000000000000081400048500000000000000000000, (_root_.OMAUnpack.u 0 [(16,0xc008),(104,0x18020000024000002),(184,0x100000001),(468,0x70182c00002010006204),(208,0x4009),(104,8),(48,0x21),(280,0x188402a193),(316,0x120000002),(324,2),(84,0x420300003bde),(240,0x210002c028),(52,4),(124,3),(48,2),(56,4),(68,0x4001),(116,2),(460,0x600010c04),(64,0xc001),(220,0x400800002),(104,0x10004),(200,0x200080008),(160,0x4244800000c0008),(284,0x1000001008004),(248,0x30001c008),(108,0xb639),(160,0x180020002),(120,0x30002),(56,0)]), (_root_.OMAUnpack.u 0 [(76,0xc060700000804001981),(212,0x10024),(100,2),(52,0x84),(280,0x8000030024800000004600a100001008000902),(176,0x400000006),(464,8),(84,0xc0003fdb8),(236,0x84000f00a),(51,0),(1,1),(312,0x6dc00ff6fc0800000042),(68,8),(212,0x810000484),(172,0x140000005001),(100,0x400021800041),(76,0x30004),(220,0x1002100008),(100,0x4001),(80,4),(84,0x233534),(235,0),(1,1),(380,0x54a04),(112,0x2000860020a880002002),(108,0x882),(172,0x60808208808),(112,0xc0008),(108,0x51),(132,0x408083040490400400c60001),(84,0x262c58),(76,4),(84,0x119002),(212,0)]), (_root_.OMAUnpack.u 0 [(40,0x188400a191),(324,0x12010000204),(400,0x420000007ffe),(35,0),(1,1),(88,0x4002),(116,0x262000c048),(208,0xc008),(112,0x21803000002400020202),(176,0x62),(468,0x2aa705c2c00002010006224),(108,0x3000000020000001),(100,0x4000028016),(120,0x80404048504),(204,0x20008),(176,0x4244800000c0008),(284,0x1000001008104),(236,0x30001c),(120,0xf639),(52,0x118),(92,0x38002),(136,0x10122),(152,3),(52,0x28),(52,6),(68,0x4001),(79,0),(1,1),(496,0x70001aec6),(64,0xc001),(84,2),(80,0x119c0a),(212,0)]), (_root_.OMAUnpack.u 0 [(36,0x240000004),(328,0xc420050c88),(316,0x420005804),(404,0x210000001def),(96,0x200000002),(352,0x6004),(112,0xc01000001200010101),(212,0x8012),(108,0x101),(56,0x42008),(268,0x380c1600001008003112),(52,0x18),(300,0x2000002010008),(180,0x10004),(176,0x212240000060004),(144,0x30004),(136,0x60004),(240,0x18000e),(124,0x5b1c8),(76,4),(356,0x18),(48,0x14),(52,2),(72,0x20008),(216,0x801400004),(104,0x20008),(252,0x300008642),(68,0x60008),(52,0)]), (_root_.OMAUnpack.u 0 [(20,0x3fdf8),(124,0x10008),(112,0x840005008),(324,0x6dd007f2f4),(40,0x42),(280,0x4810000404),(320,0xaa88170700000804001889),(84,0xc00000008),(124,0xe005),(112,0x1200010101),(332,0xc00003002480000000c200e10000100808090a08),(164,0x19),(412,0x200086002000c0007),(120,0x1986),(160,0x10004004),(164,0x202040000010002),(200,0x83040490400400460001),(84,0x2e2c58),(148,6),(172,0x8102),(155,0),(1,1),(100,0x400001c00069b08),(64,0x30004),(152,0x18),(52,0x148),(120,0x20008),(160,0x233f34),(316,4),(216,0)]), (_root_.OMAUnpack.u 0 [(44,0x30002000006),(236,0x10e8003b1a0000000c390000007fbf),(1056,0x1000000804900000102),(148,0x4000017ffb3ffe80001008003312),(80,0x180000001),(1152,0x80000002c802bde018200000040050c0041f7b000e8),(116,0x7060c00000330c),(1084,0x3f6a0000028000000a80203a),(96,0x8000438000d361),(68,0x60008),(52,0)]), (_root_.OMAUnpack.u 0 [(36,0x108001e01),(432,0x1fedc000001),(216,0x1020000908),(320,0x36e003fb7a),(40,0x21),(172,0x20048),(108,0x404),(52,0x10802),(272,0x6030380000402000cc48),(48,6),(128,0x80000000c),(472,0x4000018012400000002300508000080404048504),(224,0xc101041001),(112,0x18001),(132,0x2a5),(108,0x10004300105440001),(120,0x441),(44,8),(84,0x232004),(268,0x288),(132,0x2000418202482002006300008),(80,0x13162c),(216,0x200520001),(104,0x8002),(148,0xa0000002a008),(100,0x200010c000209),(72,0x18002),(80,2),(320,2),(84,0x119e9a),(212,0)]), (_root_.OMAUnpack.u 0 [(4,8),(84,0x2001),(116,0x210018034),(428,0x1ee60000001),(68,8),(148,0x2800000a),(320,0x26e803ea7a),(40,0x21),(72,8),(96,0x200001800b),(120,0x40202024282),(256,0x55420b83),(60,0x8848),(80,0x400000004),(92,0x13),(476,0x6000018012400000006200708000080404048504),(108,0x8c),(116,0x210100041001),(107,0),(1,1),(136,0x2a5),(112,0x100042001054200028),(116,0x882),(44,8),(84,0x230014),(268,0x288),(132,0x2000418202482002006300008),(80,0x15162c),(79,0),(1,1),(80,0x8ca0d),(320,0xa0000002a008008),(96,0x10200014484),(120,2),(344,2),(84,0x119d9a),(212,0)]), (_root_.OMAUnpack.u 0 [(16,0x8312),(108,0x30181c0000420007907),(124,0x3ce038000fffe0080001434),(88,0xf8076),(120,0x262007c06c04),(2196,0x356b5080000036c05bdd5ac2a70001c0c8),(160,0x62004800000361800001f4000318),(116,0xc1438202082002),(112,0x10122),(56,0)]), (_root_.OMAUnpack.u 0 [(40,0x136401f139),(108,2),(63,0),(1,1),(152,0x50000014),(316,0x4000101),(80,0x42000000f73),(39,0),(1,1),(88,0x4002),(116,0x420030068),(208,0x300000c009),(120,0x2100304000040202024282),(168,0x26),(412,0x800002aa505c38),(56,0x4424),(108,0x2000000020000001),(100,0x4000030016),(120,0x80404048504),(128,0x144),(132,0x100020c101041001002180004),(80,0xa0a14),(75,0),(1,1),(88,0x460028),(288,0x1528),(108,0x800a100082a500014),(116,0x2040800000441),(56,0x118),(116,0x420200082002),(108,2),(83,0),(1,1),(84,0x8ce8d),(216,4),(424,0x500000015004014),(96,0x810000a242),(148,2),(80,0x11941a),(212,0)]), (_root_.OMAUnpack.u 0 [(32,0xaa041706),(56,0x1101),(112,4),(100,0x100000c0058),(112,0x2010001204),(320,0xc00003002480000000c400e100001008000902),(176,0x98),(388,8),(76,8),(84,0x80003dcc8),(36,4),(88,0x10008),(120,0x10801c01b01),(356,0x4dd00fd4fc0800000042),(68,8),(64,4),(148,0x14000005),(184,0x140000005001001),(100,0x20400028808),(148,8),(80,0x464068),(236,4),(84,0x233334),(211,0),(1,1),(404,0x54a04),(112,0x2000840020a840005001),(108,0x1104),(52,0x46),(120,0x101080800208008),(108,8),(112,0x51),(132,0x408083040490400400c60001),(84,0x2a2c58),(76,4),(84,0x11800a),(212,0)]), (_root_.OMAUnpack.u 0 [(20,0xc0007),(116,0xd8),(152,0x60008),(120,12),(200,0x8002),(172,0x10910000003802),(276,0x400000402),(260,0x18000432),(56,3),(236,0x1002800008),(88,4),(164,12),(48,10),(56,0x14),(51,0),(1,1),(132,8),(580,0x60ef78),(264,0x84000b0080000008),(360,0x62100286440000020042000003),(284,0x48000000800000001),(344,0xc060300000804001889000000400000c),(160,0x10024),(160,0x2020000001008401),(156,0x3002),(144,0x4600a0000090000808080000004),(148,0x400000004),(224,0)]), (_root_.OMAUnpack.u 0 [(8,0x54),(112,0x2000860000a880002),(116,0x88),(164,0x60808208),(108,12),(124,0x41),(132,0x400083040490400000c60001),(76,0x262c),(84,4),(72,0x119),(316,0x100000005401),(104,0x4000218000412),(56,3),(236,0x1002900008),(88,4),(92,4),(80,0x233d3),(239,0),(1,1),(372,10),(76,2),(172,0x23fdb8),(152,8),(112,0x84000f0080000008),(103,0),(1,1),(104,4),(128,0x6dc007f6f40000058042),(68,8),(80,2),(132,0x810000484),(132,4),(240,0xc060700000804001989000000400000c),(160,0x10024),(160,0x2020000001008401),(280,0x8000430024800000004600a10000100808090a08),(168,0x400000006),(224,0)]), (_root_.OMAUnpack.u 0 [(68,0x200086000000c0007),(116,0x198),(164,0x10004004),(148,0x20200000001),(216,0x83040490400000460001),(76,0x2e2c),(156,6),(164,0x81),(163,0),(1,1),(92,0x400001c00069b),(56,3),(168,0x18),(52,0x148),(104,2),(172,0x233f3),(320,4),(368,2),(172,0x63fdf8),(124,0x10008),(140,0x8400050080000004),(40,2),(168,4),(128,0x6dd007f2f40000058042),(308,0x48100004040000002),(376,0xaa88170700008804001889000000400000c00000008),(124,0xe005),(144,0x120001010100000008),(300,0xc00043002480000000c200e10000100808090a08),(164,0x19),(228,0)]), (_root_.OMAUnpack.u 0 [(20,0xc0007),(116,0x1d8),(56,0x44),(96,0xe0008),(132,0x4048),(188,0x8002),(172,0x10910000003802),(284,0x40000040204),(252,0x1c0006bb),(56,3),(100,8),(76,0x46702),(312,12),(48,10),(56,0x1c),(51,0),(1,1),(96,4),(652,0x61fff8000000024),(88,0x10008),(140,0x9880030120000008),(360,0x62100286440000020042000003),(284,0x48040000810000001),(404,0xaa8c170300008804001889000000400000c000000080000004),(100,0x100008a0058),(116,0x20101012141),(200,0x3002),(144,0xc600e0000090000808080000004),(148,0x188),(224,0)]), (_root_.OMAUnpack.u 0 [(16,0xc001),(124,0x18),(256,0x600038),(112,0x6c),(280,0x800000804),(192,0x4001),(172,0x8488000001c01),(184,0x200500001),(92,8),(260,0xc000219),(60,0x18),(127,0),(1,1),(356,6),(48,5),(56,10),(56,8),(328,0x1080016010000001),(380,0x3077bc),(232,0x90000001),(36,2),(360,0x310801432200000100210000018),(144,0x20048),(160,0x4040000002010802),(320,0x6030180000402000c448000002000006),(128,0x800000008),(348,0x1801),(144,0x230050000048000404040000002),(52,0)]), (_root_.OMAUnpack.u 0 [(28,0x1800043),(60,3),(236,0x1002000008),(88,4),(164,12),(48,8),(56,0x14),(51,0),(1,1),(132,8),(452,0xc0007002),(104,0xd8),(168,0x600080008),(104,12),(216,0x80020002),(156,0x10910000003802),(276,0x400000402),(332,0xc0603000008040018810000004),(184,0x10024),(100,2),(52,0x10084),(164,0x3002),(108,0x4600a0000090000008),(36,4),(148,0x400000004),(464,8),(84,0xc0060ef78),(288,0x84000b00a0000008000001),(336,0x62100a864c0000020042000003),(284,0x48000000800000001),(52,0)]), (_root_.OMAUnpack.u 0 [(4,10),(84,0x804000181),(84,0x3fff8),(36,4),(88,0x10008),(116,0x1bc900b03a4),(320,0xffd805f7f6),(40,0x42),(68,8),(64,4),(148,0x814000485),(1440,0x80110050a),(88,8),(144,0x204000076dd868),(52,0x262),(232,0xc1000021c0c984),(112,0x85108),(208,0x6e800016ee6cda),(76,0xe00004),(84,0x100a),(212,0)]), (_root_.OMAUnpack.u 0 [(8,0x54),(112,0x2000840000a840005),(112,0x11),(60,0x44),(108,0x1080800208),(120,8),(112,0x41),(132,0x400083040490400000c60001),(76,0x2a2c),(84,4),(84,0x118008),(316,0x100000005401001),(92,0x204000289),(156,8),(76,0x46506),(240,4),(80,0x233b3),(215,0),(1,1),(396,10),(76,2),(168,0x43dcc),(40,0x24),(116,0x100080000008),(84,0x10800c01a),(131,0),(1,1),(104,4),(128,0x4dd007d4f40000058042),(68,8),(80,0x40002),(132,0x14000005),(132,4),(188,0xaa84170600008000001109),(112,0x8000000080000004),(100,0x100008c0058),(116,0x20101012141),(324,0xc00043002480000000c400e10000100808090a08),(168,0x98),(224,0)]), (_root_.OMAUnpack.u 0 [(44,0x1ff700bd7dc),(640,0x3128014b2a),(80,0x210000003fff),(1876,0xdb00002bdad5ac),(692,0x9000005094a94000edfb1d8000)]), (_root_.OMAUnpack.u 0 [(20,0x30004),(128,0x800000e04),(192,0x4001),(56,0x18000e),(116,0x8488000001db1),(723,0),(1,1),(104,0x801400004),(88,2),(164,6),(104,0x50000030000864a),(56,0x68),(976,0xd2000581400000042),(372,0x3108014322000001002100000d9def),(772,0x80000000800008012),(164,0x10100000008042008),(152,0x1801),(196,0x3b0c5600005808043516000000a0000180000000)]), (_root_.OMAUnpack.u 0 [(84,0x110044352800060003818),(104,0x202000000016c),(540,0x1ba02ef2b4000200000004),(56,0x31),(1940,0x1e00d00000100060303800008400050080000004),(56,0x33f7fc),(472,0x1841c900001a),(168,0x210007c83c00000240e701c0000000)]), (_root_.OMAUnpack.u 0 [(96,0x1801060808208000000c0002),(76,0x5a54),(564,0x440150d0000038000e),(112,0x90a000000073),(452,0x467d6),(640,0x60a),(92,0x5a000038000d36),(60,0x68),(540,8),(116,0x1fb600fd5d800000a8),(524,0x40020000004),(168,0x2120014828000001402100000cffbf),(568,0x7c00086004800000001040182000020101012141),(716,0x3801440000155302e1e00015808043516000000a0000180000001)]), (_root_.OMAUnpack.u 0 [(20,0x466d6),(640,0x60a),(88,0x4a000038000d3),(64,0x68),(572,0x1901060808208000000c0002),(76,0x5a54),(576,0x440150d1000038000e006),(100,0x90a000000073),(588,0x7c0008600480000000104018200002010001204),(668,0x3801440000154302e1e00015808003502000000a),(528,8),(116,0x1fb601fd5d810000a8),(532,0x4002000000401),(160,0x212005483c000001402101800cffbf)]), (_root_.OMAUnpack.u 0 [(76,0x1100443400000600038),(112,0x202000000016c),(484,0x18202082),(108,3),(544,0x128),(44,0x18),(644,0x3800e70b4000200000004),(55,0),(1,1),(540,0x10008000001),(116,0x8400050080000004),(56,0x33f7fc),(472,2),(112,0x210003c020000002),(504,0xe005),(60,0x603038),(608,0x1841c9000018),(168,0x4081c00000040e701c0000000)]), (_root_.OMAUnpack.u 0 [(24,0x3f00e8),(112,0x42000a8048),(208,0x4189),(112,0x180c0e0000210003c838),(80,0xe701c0007dff),(2076,0x9002422a5),(156,0x101020000008001),(212,0x1b602deead60038000e064),(124,0x310024000001b0c0000)]), (_root_.OMAUnpack.u 0 [(44,0x1e420050e88),(636,0x210002c02),(84,0x210000001def),(448,0x10000000100006004),(112,0xc01000001200010101),(532,0x4009),(112,0x380c160000100800391a),(52,0x2101c),(480,0x10004),(176,0x100000121a244000060004),(464,0x18002),(56,0x18000e),(124,0x300020000005b1c8),(432,0x2000000018),(48,0x14),(52,2),(72,0x20008),(572,0x400a00002300008642),(68,0x7000c),(52,0)]), (_root_.OMAUnpack.u 0 [(20,0x1fff8),(560,0x2010000604),(360,0xe39),(280,0xaa8c170300000804001889),(84,0xc00000008),(500,0x8600c),(320,0xaaa0119),(324,0xc0007),(120,0x1d86),(644,0x8100000030002),(200,0x40001),(124,0x44928),(216,0x1c0006bb08),(64,0x30004),(576,0x18),(324,0x400028928),(116,0)]), (_root_.OMAUnpack.u 0 [(4,2),(216,0xfb400fdfd8),(640,0x212003c828),(80,0x210000007fb7),(452,0x100000011800060048),(116,0xc0102000020101012141),(636,0x400940000000380c1e00001008003b1a),(52,0x2101c),(404,0x1000000a2),(132,0x4e401860808208008010c0002),(80,0x4850a),(452,0xa94),(108,0x1860258e00615300004),(120,0x310224000001104),(364,12),(84,0x467868),(728,0x28000000a802008000000400ac000630000824),(72,0x7000c),(52,0)]), (_root_.OMAUnpack.u 0 [(40,0x2408000202),(324,0xdb200fc5c8),(204,0x8004),(112,0x420002804),(324,0x20000808),(80,0x210000007fbf),(96,0xc8),(472,0x1800006004800000001040182000020101012141),(204,0x70028),(112,0x9000080808),(320,0x40000155302e1e00001008003112),(80,0x180000001),(96,3),(172,0x4081),(240,0x1060808208008000c0002),(80,0x5850a),(196,0x8002002),(164,0x101020000008001),(200,0x40050c0040038000e),(120,0x1020400000330c),(120,2),(328,0x467c68),(308,12),(52,0xa4),(120,0x10004),(156,10),(96,0x8000038000d361),(68,0x60008),(52,0)]), 0xd22112884891112240420080210000000000000000000000000000000000000000000000000000007fef76fbfbb7776ed021edbb0d3fff, 0x266000000000000000001000800000000000000000009c8c0b01a20c04880003b0ec30fffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000006640000000000000000180000000000000000000000210085402044808111e701c0718000, 0x38ddb76da7ffe0000000000000000000000000000000000000000000000000000000000000000000e391244928000, 0x380001200010a21000000010402800000000000000000000001ff7d9bdfde9d8d1a40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000999002200a1400000000400200000014100000000007f2f16cbeb97172e5021edbb0d7fff, 0x240804020204040810000000000000000000000000000000000000000000000000000000000000001ff3d9bc7ce9d8d1a4000000000000000000000000000000000000000000000000000000000000000420102804081010200420080210000000000000000000000000000000000000000000000000000001028100b0a1014284021edbb0d3fff, (_root_.OMAUnpack.u 0 [(44,0x32000070028),(104,0x90000008),(328,0x600001801240000154712e7e8000180c003583),(848,0x8004),(116,0xd2200a8848),(239,0),(1,1),(160,0x36e807f97e04000000210180007fbf),(748,0xc08),(44,0x84),(120,0x10004),(160,0x119bba),(92,0x8000038000d301),(68,0x60008),(840,0xc000080020022),(160,0x111224000008001),(212,0x4041860258e006003b000e806),(124,0x17162c00000330c0000)]), (_root_.OMAUnpack.u 0 [(40,0x6200006004),(104,0x10c018000012000001),(439,0),(1,1),(212,0x400002801600000154382e160000180c003583),(644,0x1e430150e9c),(435,0),(1,1),(88,0x4002),(35,0),(1,1),(160,0x262004c05c04000000210180003fff),(347,0),(1,1),(72,0x18),(43,0),(1,1),(56,3),(72,0x20008),(400,2),(80,0x11980a),(92,0x38000d703),(68,0x60008),(520,0x100040004),(160,0x100000121a344000060004),(372,0x118),(92,0x40038002),(68,0x18000e006),(124,0x101220000007b1c8000)]), (_root_.OMAUnpack.u 0 [(88,0xaa0c170300000804001881),(584,0x8600c),(320,0xaa20111),(304,8),(76,8),(84,0xc0001fff8),(560,0x2010000604),(260,0x80008),(100,0xe39),(244,0x1c0006b808),(64,0x30004),(576,0x18),(324,0x400028828),(312,0xc0007003),(108,0x1d86),(644,0x8100000030002),(212,0x40001001),(124,0x44928000)]), (_root_.OMAUnpack.u 0 [(4,4),(88,0x10008),(112,0x98800f01a),(84,0x1fffc),(556,0x210003c02),(436,4),(100,0xe0058),(56,0x603038),(496,0x80000424),(88,0x841c9),(164,0x4081c04000001e701c),(536,0x4600000002a5000000010e180863801854600038),(116,0x404880000006c3),(492,0x18202082002),(112,0x30002),(408,8),(76,0x28000204),(40,2),(48,0x18),(460,0x1f4),(184,0x10210840040003000c60a5000200000004),(72,0x10004),(52,0)]), (_root_.OMAUnpack.u 0 [(16,0x2001),(112,0x108000a01),(408,0x1f7fc),(556,0x210003c02),(212,0x1c00a),(380,0x603038),(260,0x30008),(116,0x80008),(208,0x4189),(112,0x818),(52,0xe701c),(172,0x20008008),(164,0x404080000020004),(200,0x100043001000600038),(116,0x6c3),(492,0x18202082002),(112,0x30002),(204,0x21),(320,2),(48,0x18),(276,0x100042021),(368,0x3000c60a5000200000004),(72,0x10004),(52,0)]), (_root_.OMAUnpack.u 0 [(156,0x3e0000600480000000108018200002010001204),(427,0),(1,1),(212,0x400003001640000154282e1c00000804002683),(428,2),(63,0),(1,1),(156,0x9b701f89dc1),(431,0),(1,1),(88,0x4002),(35,0),(1,1),(160,0x42007087c04000000210100007b99),(348,0x4000008),(84,0x466468),(640,0x2000028000000a01390ba),(92,0x4080005101),(496,0x1000000a2),(132,0x4e103860808208008010c0002),(80,0x5050a),(572,0x1180000000a94080004042060058a0061528000a002),(124,0x102040000022080000)]), (_root_.OMAUnpack.u 0 [(8,0xc8),(468,0x180000600480000000104018200002010001204),(208,0x70028),(104,0x90000008),(328,0x40000154302e1e00001008003102),(320,0x2408000202),(328,0xdb201fc5d81),(200,0x8004),(116,0x42000a8048),(239,0),(1,1),(80,0x20000818),(80,0x210180007fbf),(104,2),(328,0x466c68),(308,12),(52,0x84),(120,0x10004),(156,10),(96,0x8000038000d301),(68,0x60008),(148,3),(172,0x4081),(240,0x101060808208008000c0002),(80,0x5850a),(200,0x80020022),(160,0x101020000008001),(212,0x40050c0040038000e006),(124,0x1020400000330c0000)]), (_root_.OMAUnpack.u 0 [(4,8),(116,0x23200030404104),(108,6),(260,0x20800a80000200041860258e000157300048),(108,0x1316000000011),(692,2),(140,0x801480004),(88,2),(176,0x20000020000000a8139e98),(88,0x8000430000824),(56,6),(735,0),(1,1),(84,4),(44,4),(112,0x5220078948000004),(132,0x8000014),(76,6),(168,0x36e003fb7a000002c0210000047fb7),(772,0x80000000c00008012),(164,0x10100000008042008),(80,8),(268,0x4000218012400000003b0c5e8000180c04379704000080000180000000)]), (_root_.OMAUnpack.u 0 [(168,0xc400000002a0280002050e18086382005460003818),(104,0x404800000006c),(356,0x1b4),(184,0x1020084004001b202ce2a4000200000004),(56,0x31),(1712,0x424),(36,5),(192,0x1e00d800001800603038000098800f01a0000008),(56,0x31fffc),(360,0x480000424),(35,0),(1,1),(76,0x841c9000012),(168,0x210007c83c04000241e701c0000000)]), (_root_.OMAUnpack.u 0 [(36,0x804000181),(84,0x1fff8),(236,0x840005008),(44,0x84),(280,0xffd805f3f6),(40,0x42),(280,0x4810000404),(1672,0x204000076dd868),(320,0x20000010202040000010042),(284,0x6e800016ee6cda),(320,0x800000808102),(52,0)]), (_root_.OMAUnpack.u 0 [(16,0xef78),(236,0x84000b008),(324,0x6210028644),(40,0x42),(276,0x480000008),(324,0xc060300000804001889),(52,12),(160,0x10024),(108,0x202),(52,0x8401),(156,0x3002),(116,0x4600a000009000080808),(176,0x400000004),(408,0xc0007),(120,0xd86),(148,0x60008),(136,0xc0008),(184,0x8002),(176,0x109120000038023),(284,0x400000402001),(248,0x18000432),(72,0x30004),(220,0x1002800008),(100,0x4001),(152,12),(48,10),(56,0x14),(68,0x10004),(116,8),(256,0)]), (_root_.OMAUnpack.u 0 [(36,0x840005008),(84,0xfffc),(560,0x7ff802fd7e),(40,0x21),(604,0x4020000c08),(40,0x84),(600,0x4804000081),(660,0x202),(40,0xec),(604,0x3797),(688,0x20000010010240003b70076),(604,0x37c0000bc0206f),(52,0)]), (_root_.OMAUnpack.u 0 [(44,0x1ff600bd5d8),(640,0x2120014828),(80,0x210000003fff),(564,0x12010000204),(640,0x1008000302),(40,0x21),(624,0xda54),(676,0x90a00000003b),(616,0xdb00002b0081ac),(692,0x9000005004094000edc01d8000)]), (_root_.OMAUnpack.u 0 [(52,0xc001200500001),(92,0x188),(260,0x6c003a19),(60,0x18),(44,0x6c),(83,0),(1,1),(196,0x800000804),(208,0x6000040010005),(56,10),(100,0x8c88000001c01),(1436,0x20048),(160,0x10800164140000012010802),(352,0x6030180000402000c448000002000006003077bc),(96,0x800000008),(136,0x90000001),(36,2),(176,0x1801),(196,0x2300500000790805472600000120210000018000)]), (_root_.OMAUnpack.u 0 [(88,0x1fe03ffffe00038000e064),(100,0x390800000005b),(2592,0x1fc1fd00001e00180c0e0000210007c83c00000340e701c00cfdff)]), (_root_.OMAUnpack.u 0 [(100,0x47fd7060808208000000c0002),(76,0x5a54),(576,0x60a00440150d5a0003b800ed36),(100,0xf8a000000073),(1900,0x7c000860048000008010401820001fb701fd7dc10000a8),(692,0x7803440000555302e1e00017928057d3e000001e02101800cffbf)]), (_root_.OMAUnpack.u 0 [(8,0x28),(72,0x8c8),(276,0x80000082),(132,0x4e787060808208000010c0002),(72,0x485),(228,0x30404905480004),(88,0x62),(264,0x20000a80a80200800040050c08015730004824),(100,0x702000000011),(1336,4),(80,0x200000003001),(132,0x408000242),(132,2),(216,0x10000860048000008000c01020000fb101fdfdc10000a),(208,0x8012000004),(140,0x42000790500000048042008),(104,0x8000014),(244,0x40000400380c1e00001028003b1a000000c0210180047fb7)]), (_root_.OMAUnpack.u 0 [(16,0x1808),(88,0x1280000e00034c),(60,0x1a),(496,0x119bd8),(732,0x1100443440000600038018),(100,0x20200000001cc),(532,0x640418202482000002300008),(72,0x1797),(652,0xe00500000055040b8380005602000d4080000028),(612,0x1f0002180124000000061007080000804000481),(564,0x10008000001004),(160,0x84001500d00000040000060033fefc),(472,2),(128,0x7ef807fd7e040002e021),(40,0)]), (_root_.OMAUnpack.u 0 [(16,0x8004),(112,0x420002804),(320,0x210003c02),(84,0x7dff),(772,0x3700a8),(112,0x80008),(208,0x4189),(56,0x180c0e),(56,0x818),(52,0xe701c),(812,0x8002002),(164,0x101020000008001),(200,0x1860218e0060018000e),(120,0x300020000001b0c),(808,0x1000420a5),(368,0x3000c60ad000200000064),(72,0x10004),(52,0)]), (_root_.OMAUnpack.u 0 [(20,0x10024),(112,0x6030180000402000e408),(40,0x84),(484,0x4000000040001801),(108,0x230050000048000004),(648,0x84000b00e),(84,0x7000077bc),(560,0x79080543a6),(40,0x21),(556,0x1002000008c000218),(72,0x1c003),(472,0x800000006),(48,4),(56,10),(68,0x8002),(568,0x600080008000060003801),(108,0xc00080000006c3),(484,0x40010001),(176,0x40000048689100001c0118000)]), (_root_.OMAUnpack.u 0 [(92,0x2a8b65ccc00002010006204),(260,0xaa20111),(944,2),(80,0x2010000624),(80,0x300007ffe),(180,0x80008),(100,0xe39),(884,0x70001ae1a),(64,0xc001),(260,0x400028828),(956,0x30001c00c),(108,0x810000003761a),(212,0x40001001),(124,0x44928000)]), (_root_.OMAUnpack.u 0 [(72,0x100000011800060048),(112,0xc010200002010001204),(640,0x400940000000380c1e00001008003b02),(40,0x21),(388,2),(220,0xfb401fdfd81),(636,0x212003c838),(80,0x2101c0007fb7),(348,12),(84,0x466868),(724,0x28000000a0020080000004008c00063000082),(76,0x7000c),(428,0x1000000a2),(132,0x4e501860808208008010c0002),(80,0x4850a),(572,0xa94080000001860258e20615300004004),(124,0x3102240000011040000)]), 0x108040a010204040801080200840000000000000000000000000000000000000000000000000000004020000c080010200003b6ec34fffc00000000000000000000000000000000000000000000000000902010080810102040000000000000000000000000000000000000000000000000000000000000007fef76f9fbb77366d0210000000000, 0xffc00000000000000001c0020000000000000000000272387c068c781a311e7edfb7dbfff, (_root_.OMAUnpack.u 0 [(20,0x1c00a),(104,0x24000002),(332,0x55040b8380000402000c408),(172,0x32),(468,0x60000180124000000061007080000804000481),(204,0x2001),(116,0x108002a012),(244,4),(76,4),(84,0x60001fefc),(240,0x9020000808),(360,0x36e807f97e0400000021),(136,3),(52,0x21),(120,0x4001),(160,8),(96,0x200000e00034c04),(64,0x18002),(160,8),(324,0x119b9a),(360,0x200080088),(160,0x404080000020004),(212,0x100043001000600038018),(104,0xcc3),(116,12),(172,0x10204),(240,0x40418202482002002300008),(80,0x17162c),(52,0)]), (_root_.OMAUnpack.u 0 [(4,4),(212,0x100000a00580000055060b8180000603000d60c),(524,0x1880001801),(108,0x630070000048000004),(448,4),(88,0x10008),(36,4),(84,0x98801301701),(76,0x60000fffc),(560,0x790c0543a7),(40,0x21),(392,8),(80,0x466028),(92,0xe00035c04),(64,0x18002),(404,4),(68,6),(48,4),(56,14),(68,0x8002),(408,0x46),(96,0x1000e0008),(68,0x600038018),(104,0x40488000000ec3),(484,0x40010001),(176,0x4000004868d100001c0118000)]), (_root_.OMAUnpack.u 0 [(48,0x800000028008),(100,0x1002300018c000208),(60,0x1c),(412,3),(84,0x119a98),(728,0x2a0020000000618086388005440001001),(56,12),(48,0x44),(532,0x400000208000000013940418202482000006300008),(72,0x1316),(432,2),(80,0x10024),(152,0x6030380000402000ec080000030084),(600,0x400000046002180124000000023005080000804000481),(476,5),(80,0x18),(168,0x84000f00e00000080000070011fedc),(372,0x8000008),(56,2),(44,2),(128,0x3ef007fffe040002c021),(40,0)]), (_root_.OMAUnpack.u 0 [(40,0x2000000018),(43,0),(1,1),(56,2),(56,2),(588,0x400800002300008602),(52,7),(536,0x100040004),(144,0x100000121a20000006),(548,0x180020002000018000e004),(52,3),(52,0x5b1),(468,0x10000000100006004),(104,0xc010000012000001),(40,8),(500,0x4009),(152,0x380c1600001008003902000000c021),(632,0x1e420150e980000044),(36,4),(656,0x210002c038000002002101c00c9def)]), (_root_.OMAUnpack.u 0 [(4,12),(80,0x46686),(728,0x20000000a0020080000004008c00063000082),(60,7),(444,0x100000082),(132,0x4e501060808208000010c0002),(72,0x485),(580,0xa80080000001860258e20015300004004),(100,0x3102000000011),(476,0x100000011800860048),(112,0xc010200002010001204),(452,8),(228,0x400940000000380c1e00001008003b02000000c021),(412,0x2000002),(60,8),(44,8),(112,0xfb401fdfd810000a),(452,0x14),(76,6),(168,0x212003c838000002402101c0047fb7)]), (_root_.OMAUnpack.u 0 [(52,0xc101241520001),(92,0x188),(260,0x80002a02a008000001000430200554c001209),(60,0x18),(44,0x44),(48,10),(72,0x232),(412,0x2000002080000000139e9c18202482000006300008),(72,0x1316),(1496,0x2004800001),(140,0x108001e4140000012010802),(104,0x2000005),(272,0x10006030380000402000cc480000020000060011fedc000001),(84,0x80000000c004),(132,0x1020000908),(132,8),(228,0x40002180124000020023005080003ee407ffff040002c021),(40,0)]), (_root_.OMAUnpack.u 0 [(3,0),(1,1),(120,0x18000100040014),(144,0x300000100000123a30000006),(384,0x31),(96,0x119c0838002),(72,0x1b800ed762),(100,0x161200000007b1),(1752,0x6200006004),(144,0x10c01800001e430151e9c000004c),(36,4),(372,0x109),(284,0x400026803600000155382e1600013e2c04f5df040002802101800cbfff)]), (_root_.OMAUnpack.u 0 [(4,4),(192,0x200000201),(212,0x18000100040014),(52,2),(92,0x23220000006),(196,0x30004801400004),(88,0x62),(268,0x1b000e8642),(52,6),(48,0x5b1),(1400,0x200000002),(140,0x240000004),(36,8),(176,0x6004),(144,0xc01000001e420151c980000048),(36,4),(144,0x8012),(164,0x42000590500000048042008),(348,0x380c1600001008003112000000802101800c9def)]), (_root_.OMAUnpack.u 0 [(56,0x40000180000082),(132,0x4e747060808208000010c0002),(72,0x505),(580,0x3100020000a80a81394bc2060058a0001568800a512),(100,0x102000000022),(1680,0x2000002),(216,0x3e000860048000008010801820000bb701f9bdc10000a),(696,0x1090008000014000400027003640000755282e1c00010c24072eff04000040210100087b99)]), (_root_.OMAUnpack.u 0 [(40,0x6fd005f2f4),(80,0x420000007ffe),(240,0x6910014424),(964,0xb018000706),(360,0x21),(980,0x6e2c000000076),(284,0x889),(1008,0x6e80001680c1da001db001a),(336,0x88000048000120000040108000)]), (_root_.OMAUnpack.u 0 [(36,0x6e003b5d8),(56,0x18),(44,0xec),(544,0x44001289e),(100,0x408000001c49),(1948,0x55460b8180004402000c4480000020000060030fffc),(640,0xaae311f0000090080003020000000e390000038000)]), (_root_.OMAUnpack.u 0 [(28,0xe00035c),(60,0x18),(588,0x4000288e),(640,0x600038018),(100,0xec),(540,0x40001001),(104,0x408000001c49),(608,0x55060b8180004402000c408000002),(580,0xaa63117000008),(600,4),(76,4),(84,0x60030fffc),(640,0x800080000010080003020000000e390000038000)]), (_root_.OMAUnpack.u 0 [(20,0x23377),(88,0x10000070001a6),(60,12),(172,0x604),(44,0x42),(108,8),(904,0x80830c04b1c0000076001d00c),(100,0x2e2c000000066),(168,0x6000040010011),(148,0x88900000004),(936,0xc000430024800002a8e25cfd00023018006b06000001),(184,0x19000038014),(104,0x48000004),(36,2),(856,0xc02),(160,0x6dd00ff2fc0800058042030018ff7e),(124,0x4002),(144,0x69100544240000012),(52,0x8000)]), (_root_.OMAUnpack.u 0 [(16,0x3002),(116,0x7618ac0000b010006a04),(208,0x40000000400004009),(104,8),(48,0x21),(924,0x62100a866c),(80,0x420300003bde),(240,0x690002c0a8),(52,4),(768,12),(104,0x800000600010c14),(68,0xd0014),(116,8),(100,0x400800002),(104,0x10004),(892,0x80020002000030001c008),(108,0x10912000003b63b),(160,0x180020002),(124,0x400000702021),(52,0)]), 0x400880285000000000000000000050400000000004020000c080010200003b6ec35fffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ffddf05080600000000000000000a0800000000010e8703b1a307060c6390000000000, (_root_.OMAUnpack.u 0 [(92,0x55060b8380000402000cc08),(492,0x1000000804100000102),(96,0x4000002a6311708),(616,4),(76,4),(84,0x60001fefc),(404,0x3000a000006),(196,0x800080000010e8003b1a0000000c39),(468,0xa00000028008008),(96,0x200010e00034c04),(64,0x18002),(400,0x3e6a),(80,0x38),(620,0x2a502),(116,0x100043001054600038018),(104,0xcc3),(432,0x180000002c80214a0182),(96,0x4000000a6300008),(80,0x7060c),(52,0)]), (_root_.OMAUnpack.u 0 [(132,0x30020000002a8f65cec0000b010006a04),(107,0),(1,1),(100,0x1c800028016),(112,0x804000481),(884,2),(80,0x62100a866c),(80,0x420300007ffe),(35,0),(1,1),(88,0x4002),(124,0x6e2404c0cd04),(812,12),(104,0x80000070001ae1e),(68,0xd0014),(80,6),(80,0x11980a),(1052,0x80020002000030001c00c),(108,0x10912000003f63b),(52,0x118),(92,0x40038002),(140,0x400000503261),(52,0)]), (_root_.OMAUnpack.u 0 [(84,0x400000400000014027353),(88,0x1000086000104),(60,12),(91,0),(1,1),(140,0x400840002),(87,0),(1,1),(908,0x410015001004080830c04b1c0002ae60009008),(100,0x262c000000022),(48,4),(120,0x119000182020822),(104,3),(763,0),(1,1),(216,0x8000430024800000007618bd00003018006f06000001),(184,0x40000000600004009),(104,8),(48,0x4021),(760,0x10000028),(76,12),(196,0x6dc00ff6fc0800058042030008ff6e0000008),(80,2),(44,2),(168,0x291003c4ac00000200000040000000)]), (_root_.OMAUnpack.u 0 [(152,0x80002a02a008008001000430200556e003b4d8),(56,0x18),(44,0xcc),(532,0x37ea000002480214001820380000004000000a6300008),(72,0x706),(1740,0x2000005),(248,0x155460b8380004402000cc480000020000060031fefc),(412,0x81000003884b000a0702),(188,0x4000002ae311f0800010e8003b1a000000cc39),(40,0)]), (_root_.OMAUnpack.u 0 [(24,0x600038),(112,0xec),(528,0x40001),(116,0x408000001c49),(540,0xe00035d8),(56,0x18),(588,0x4000289e),(764,0x30fffc),(628,0x10080003020000000e390000038),(656,0x55460b8180004402000c44800000200000600000004),(524,0xaae311f000008),(116,0)]), (_root_.OMAUnpack.u 0 [(20,0x1fefc),(404,0x30002000006),(196,0x10e8003b1a0000000c39),(604,0x55460b8380000402000cc48),(80,0x600000004),(412,0x1000000804900000102),(96,0x4000002ae311f08),(528,0x2a5),(112,0x100043001054600038),(116,0xcc3),(432,0x80000002c80214a0182),(96,0x4000000a6300008),(80,0x7060c),(480,0xa0000002a008008),(96,0x200010e00034d84),(64,0x18002),(400,0x3f6a),(80,0x38),(216,0)]), (_root_.OMAUnpack.u 0 [(20,0x1fff8),(36,4),(88,0x10008),(112,0x988003012),(324,0x6210028644),(40,0x42),(280,0x4804000081),(320,0xaa8c170300000804001889),(112,0xc000000080000004),(100,0x100000a0058),(116,0x20101012141),(200,0x3002),(116,0xc600e000009000080808),(176,0x188),(408,0xc0007),(120,0x1d86),(52,0x46),(96,0xe0008),(136,0x40488),(184,0x8002),(176,0x109120000038023),(284,0x400000402041),(256,0x1c0006bb08),(64,0x30004),(84,8),(80,0x467028),(308,12),(48,10),(56,0x1c),(68,0x10004),(80,4),(292,0)]), (_root_.OMAUnpack.u 0 [(76,0x30c0431c0000030001c),(64,6),(48,0x36),(164,0x4001001),(152,0x80800000004),(868,0x60018c1580004000000c8),(56,2),(216,0x80021052),(968,12),(112,0x4200078040000004),(56,0x18fbfe),(124,0x4002),(140,0x2100014020000001),(44,8),(840,0x83120000200030181c),(108,0x103000000081ce038),(180,0x1b8054000008),(88,0x40004),(80,0)]), (_root_.OMAUnpack.u 0 [(20,0x3fdb8),(236,0x84000f008),(324,0x6dc007f6f4),(40,0x42),(68,8),(212,0x810000484),(320,0xc060700000804001989),(52,12),(160,0x10024),(108,0x202),(52,0x8401),(280,0x8000030024800000004600a10000100808090a08),(168,0x400000006),(300,0x54a),(108,0x2000860020a880002),(120,0x882),(172,0x60808208008),(112,0xc0008),(108,0x51),(132,0x400083040490400400c60001),(84,0x262c58),(76,4),(84,0x119002),(304,0x140000005401),(104,0x4000218000412),(72,0x30004),(220,0x1002900008),(100,0x4001),(80,4),(84,0x233d34),(235,0),(1,1),(296,0)]), (_root_.OMAUnpack.u 0 [(16,0x2001),(112,0x108000a01),(408,0x1fefc),(240,0x9020000808),(320,0x36e803f97a),(40,0x21),(168,0x1c00a),(112,0x2400020202),(324,0x55440b8380000402000c448),(80,0x600000004),(92,0x32),(476,0x6000018012400000006100708000080404048504),(216,0x20008008),(164,0x404080000020004),(200,0x100043001000600038),(116,0xcc3),(116,12),(172,0x10204),(240,0x418202482002002300008),(80,0x17162c),(148,3),(52,0x29),(120,0x4001),(160,8),(96,0x200000e00034d84),(64,0x18002),(160,8),(324,0x119f9a),(212,0)]), (_root_.OMAUnpack.u 0 [(36,0x420007804),(84,0xfffe),(35,0),(1,1),(88,0x4002),(116,0x262003c068),(852,0x8312),(56,0x30181c),(52,0x103),(56,0x3ce038),(68,0x80001424),(88,0xb8056),(120,0x4000404),(792,0x1528),(108,0x30c0431c00c2a30001c),(120,0x600040000003618),(52,0x118),(116,0x438202082002),(112,0x10122),(896,0x204350800000060018c15a0004000000c8),(72,0x20008),(80,0x1f40002),(76,0xc1),(216,0)]), (_root_.OMAUnpack.u 0 [(76,0x1100443400000600038),(112,0x20200000001cc),(532,0x600418202482000002300008),(72,0x1797),(488,0x1808),(92,0x1680000e00034d8),(56,0x1a),(496,0x119fd8),(684,0x10008000001),(116,0x8400050080000004),(56,0x33fefc),(472,2),(128,0x7ef803fd7e000002e021),(684,0xe00500000055440b8380005602010d45800000280000600000004),(568,0x1f000218012400000006100708000080404048504),(72,0)]), (_root_.OMAUnpack.u 0 [(68,0x1002000008c000218),(60,0x1c),(484,0x800000006),(48,4),(56,10),(56,8),(580,0x600080008000060003801),(56,12),(48,0x6c),(488,0x40010001),(156,0x40000048688000001c01),(472,0x10024),(152,0x6030180000402000e4080000030084),(484,0x4000000040001801),(108,0x230050000048000004),(36,2),(696,0x84000b00e0000008000007003077bc),(640,0x79080543a600000110210000018000)]), (_root_.OMAUnpack.u 0 [(8,0x44),(96,0xe0008),(56,0x600038),(112,0x40480000000ec),(472,0x4001),(172,0x4000004868c000001c01),(372,8),(76,0x46702),(92,0xe00035d8),(56,0x18),(416,4),(68,6),(48,5),(56,14),(56,8),(424,0x24),(88,0x10008),(140,0x9880030120000008),(56,0x30fffc),(628,0x790c0143a300000110210000018),(364,4),(292,0x100008a00580000055460b8180004603010d65c10000200000600000004),(444,0x1880001801),(144,0x630070000048000404040000002),(52,0)]), (_root_.OMAUnpack.u 0 [(20,0x10024),(112,0x6030380000402000ec08),(40,0x84),(600,0x400000046000180124000000023005080000804000481),(640,0x84000f00e),(84,0x70001fedc),(348,8),(252,0x3ef007fffe0400000021),(456,0xa00000028008),(100,0x1002300018c000208),(72,0x1c003),(400,3),(84,0x119a9a),(728,0x2a5020000000618086388185440001001),(108,0xc0008000000441),(528,0x400000288000000013940618202482002006300008),(80,0x13162c),(52,0)]), (_root_.OMAUnpack.u 0 [(68,0x10000000100006004),(104,0xc010000012000001),(540,0x4009),(112,0x380c1600001008003902),(40,0x21),(604,0x1e420150e98),(640,0x210002c038),(80,0x2101c0001def),(420,0x2000000018),(43,0),(1,1),(56,2),(72,0x20008),(572,0x400800002300008602),(68,0x7000c),(520,0x100040004),(160,0x100000121a244000060004),(532,0x180020002000018000e004),(124,0x300020000005b1c8000)]), (_root_.OMAUnpack.u 0 [(32,0x80001434),(88,0xfc1ff),(192,0x180c0e0000272007c87c04000001e701c0007fff),(2444,0x1f40003180000001ab5a8400c143b602deead61538000e064),(124,0x311224000001b0c0000)]), (_root_.OMAUnpack.u 0 [(44,0x1e430050e8c),(435,0),(1,1),(88,0x4002),(116,0x262000c048),(80,0x210000003fff),(448,0x6200006004),(112,0x10c01800001200010101),(431,0),(1,1),(220,0x400002801600000155382e160000180c04359704),(72,0x180000001),(452,0x10004),(176,0x100000121a344000060004),(372,0x118),(92,0x38002),(56,0x18000e),(124,0x101220000007b1c8),(359,0),(1,1),(72,0x18),(48,0x14),(52,3),(72,0x20008),(400,2),(80,0x119c0a),(92,0x38000d763),(68,0x60008),(52,0)]), (_root_.OMAUnpack.u 0 [(4,2),(63,0),(1,1),(152,0x9b700f89dc),(435,0),(1,1),(88,0x4002),(116,0x420030868),(80,0x210000007b98),(568,0x3e00006004800000001080182000020101012141),(423,0),(1,1),(220,0x400003001640000155282e1c0000080404269704),(72,0x100000001),(376,0x1000000a2),(132,0x4e003860808208008010c0002),(80,0x5050a),(560,0x1180000000a94000000042060058a0061528000a),(120,0x10204000002208),(364,0x4000008),(84,0x467468),(640,0x2000028000000a81394ba),(92,0x4080005121),(120,0)]), 0x26640088028500000000100080000005040000000001fcbc1b0fae1c1cb84003b6ec35fffc00000000000000000000000000000000000000000000000000000000000000000000000000000000e0000480004288400000004100a000000000000000000000007fff76ffffb77366d0210000000000, (_root_.OMAUnpack.u 0 [(4,4),(212,0x100000c00580000055020b83000002010009a0c),(640,0xf8000180124000000062007080000804000481),(440,4),(88,0x10008),(36,4),(84,0x10801c01f01),(76,0x40001ee64),(348,8),(64,4),(188,0x26fc07ea7f0400000021),(472,0x80000a0000002804e40e8),(92,0x10200014404),(464,0x1000002),(84,0x11999a),(732,0x4600000002a50200010108180062801854200028008),(104,0x80000000882),(528,0x400000288000000013840e18202482002006300008),(80,0x15162c),(52,0)]), (_root_.OMAUnpack.u 0 [(44,0x4400000002a),(116,0x108180062800054200028),(112,0x8000000088),(532,0x400000208000000013800c18202482000006300008),(72,0x1516),(488,0x8000080000002a04e50e),(92,0x1020001448),(468,0x1000002),(84,0x119d98),(572,0x24),(36,5),(80,0x100080000018),(84,0x10800c01a),(80,0x21ee6),(376,0x8000008),(56,0x40002),(44,2),(128,0x26fc03ea7f000002c021),(412,0x400002),(196,0x100008c00580000055420b83000042010109a5c1),(76,0x400000004),(568,0xf800218012400000006200708000080404048504),(72,0)]), (_root_.OMAUnpack.u 0 [(80,0x830c04b1c0000076001d),(112,0x2e2c000000066),(164,0x600004001001),(152,0x88900000004),(776,0x233f7),(92,0x10000070001a6c),(56,12),(172,0x604),(44,0x52),(108,8),(860,12),(168,0x6dd007f2f40000058042000018ff7e),(124,0x4002),(144,0x69100144240000012),(40,8),(976,0xc000430024800002aae25cfd00023018086b2e08000100000300000002),(128,0x19000038014),(140,0x48000404040000002),(52,0)]), (_root_.OMAUnpack.u 0 [(4,12),(104,0x800000600010c14),(52,13),(132,8),(100,0x400800002),(87,0),(1,1),(908,0x80020002000030001c008),(104,0x10910000003b62),(164,0x180020002),(112,0x400000702),(832,0x3002),(144,0x7618ac0000b010006a040000014),(180,0x40000000400004009),(104,8),(48,0x4021),(1004,0x62100a866c000002004203001b3bde),(320,0x690002c0a800000210000040000000)]), (_root_.OMAUnpack.u 0 [(16,0x8002),(56,0x30001c),(116,0x10910000003f62),(52,0x11),(96,0x38002),(136,0x40000050324),(796,12),(104,0xa0000070001aedc),(52,13),(96,6),(80,0x119c08),(1176,0x6210028644000002004200001b7ffe),(36,9),(88,0x4002),(144,0x6e2400c0c90000021),(1044,0x30020000002aaf65cec0002b010086a2c000001400003000000020000001),(100,0x1c800228016),(120,0x80404048504),(72,0)]), (_root_.OMAUnpack.u 0 [(152,0x8000030024800000007618bd00003018006f06),(208,0x40000000600004009),(104,8),(48,0x21),(1032,0x6dc00ff6fc0800000042030000ff6e0000008),(212,0x291003c4ac),(52,4),(780,0x4000005000000140273534),(84,0x1000086000104),(72,0xc001),(79,0),(1,1),(140,0x400840002),(104,0x10004),(892,0x510015281004080830c04b1c00c2ae60009008),(108,0x262c58000002208),(40,4),(128,0x11900218202082202),(112,0x30002),(56,0)]), 0x28554814280000000000000000002820000000000ffdeedf7f76eeedda043db761afffee0000489980000000000004100a400200000000000000000006f3706c4ed87032610000000000000, (_root_.OMAUnpack.u 0 [(152,0xc000030024800002a8d45cf900001008004d06),(107,0),(1,1),(100,0xd800030016),(112,0x804000481),(884,2),(196,0x4dd00fd4fc0800000042020000f732000000801),(88,0x400004002),(124,0x43407006d04),(824,0x4000005000000140273374),(92,0x810000a202),(148,0x10000002),(80,0x11901a),(1052,0x510015281004080830c04b1400c2ad60015004),(104,0x2a2c5800000441),(56,0x4118),(116,0x11840e20200082002),(108,2),(60,0)]), (_root_.OMAUnpack.u 0 [(140,0x410015000004000830c04b140002ad60015),(112,0x2a2c000000044),(56,0x411),(108,0x11800c20200082),(120,2),(808,0x4000004000000150273b7),(92,0x810000a24),(152,0x10000002),(80,0x119418),(932,0x10000028),(76,12),(204,0x4dd007d4f40000058042000010f730000000809),(116,0x4000240020000002),(88,0x43403006d),(771,0),(1,1),(200,0xc000430024800002aad45cf900021008084d2e08),(100,0x2000000020000001),(100,0xd800230016),(120,0x80404048504),(72,0)]), (_root_.OMAUnpack.u 0 [(96,0x1000200086040000dc00769b),(56,3),(48,0x198),(172,0x180001000400548),(140,0x22200000001),(216,0x233f383040490400000460001),(76,0x2e2c),(164,0x604),(156,0x81),(1668,0x2aa88170700008804001889000000400000c0063fdf8),(124,0x1e00d),(144,0x1a4001510900000048),(36,2),(296,0xc00043002480000400c200e100007dd80ffbfe0800058042),(132,0x19),(176,0x48100004040000002),(52,0)]), (_root_.OMAUnpack.u 0 [(32,0xdc0076bb),(56,3),(48,0x1d8),(56,0xc4),(96,0x467020e0008),(132,0x4048),(204,0xc00008002000a),(56,0x1c),(100,0x11910000003802),(48,4),(236,0x40000040204),(1700,0xaa8c170300008804001889000000400000c0061fff8000000424),(92,0x100009a00d8),(136,0xb890131334100008),(180,0x3002),(180,0xc600e00000f2100a8e4c0000024042000003),(112,0x188),(172,0x48040000810000001),(52,0)]), (_root_.OMAUnpack.u 0 [(152,0x1000054054010010002000840000aa44005289),(100,0x11),(60,0xc4),(108,0x46507080800208),(120,8),(112,0x40000041),(132,0x273b383040490400000c60001),(76,0x2a2c),(84,0x1000004),(84,0x118008),(1572,0x400000a),(164,0x2aa84170600008000001109),(120,0x80043dcc8000000424),(116,0x100009c00d8000008),(92,0x30901c13b41),(123,0),(1,1),(232,0xc00043002480000400c400e100005dd80fddfe0800058042),(68,8),(80,0xd8002),(132,0x14000005),(80,0)]), (_root_.OMAUnpack.u 0 [(16,0x3dcc),(40,4),(88,0x10008),(112,0x10800c01a),(324,0x4dd007d4f4),(40,0x42),(68,8),(64,4),(148,0x14000005),(264,0xaa841706),(56,0x1109),(112,0x8000000080000004),(100,0x100000c0058),(116,0x20101012141),(324,0xc00003002480000000c400e10000100808090a08),(168,0x98),(300,0x54a),(108,0x2000840020a840005),(120,0x1104),(52,0x46),(120,0x1080800208008),(108,8),(112,0x51),(132,0x400083040490400400c60001),(84,0x2a2c58),(76,4),(84,0x11800a),(316,0x140000005401001),(100,0x20400028908),(148,8),(80,0x465068),(236,4),(84,0x233b34),(211,0),(1,1),(320,0)])] : Array ℕ)[i]?.getD 0

def ns (s m : ℕ) : ℕ := (nfMoves s >>> (321 * m)) % 2 ^ 321
def nfComputed (s : ℕ) : ℕ := nfOr 256 fun k =>
  2 ^ (321 * letter (su s) (sc s) (cr k) + dst s k)
def nfPackedU (s : ℕ) : ℕ := (0xf038383858941094581c5868a420c2c28086a4682c68d0e1f058f0e068281c94a420941c2c28d00a0b0a290e0e2ca4a500218694a4c12c0b0a0829c2e0f0b028498786e1e0b486850302102001c3c2f0c281680e4a28498278b03c6978787878b4d290e1e1c0f0c3d2b496301cd0e0685a5a5a49495829380d0d1c2c9292a05a5a4948582938858594878796a4d2d28090c3d2e0011021301c2cd0e04b4a4b4a18086948784b4a696958681c2c83b0838280a1a1804b784b4a69586894a4c3f0c3c2819080e1e1c010203cb0e1f01e1e1e494948582d3c1a1a1a29290838181e1e78782d2d0c3c2d2d3cd2d2818090e1f01a1a2908381896f0f0a5a584b4a5b49696c1c0d0a5b41212210030100e680e0d0d0d0cc2a0c1c1c00b380b0a0b380a09090887b48786e1d0e085858403300201000fc3693c0f0fa1f00f580f693cc390 >>> (8*s)) % 256

def nfPackedBelow (p : ℕ) : ℕ := (#[0xf0f0f3c0f0f0f3c0f0f0f3c696969580f0f0f3c0f0f0f3c0f0f0f3c696969580f0f0f3c0f0f0f3c0f0f0f3c69696958c3c3c3f0c3c3c3f0c3c3c3f0a1a1a1900f0f0f3c0f0f0f3c0f0f0f3c696969580f0f0f3c0f0f0f3c0f0f0f3c696969580f0f0f3c0f0f0f3c0f0f0f3c69696958c3c3c3f0c3c3c3f0c3c3c3f0a1a1a1900f0f0f3c0f0f0f3c0f0f0f3c696969580f0f0f3c0f0f0f3c0f0f0f3c696969580f0f0f3c0f0f0f3c0f0f0f3c69696958c3c3c3f0c3c3c3f0c3c3c3f0a1a1a190878787b4878787b4878787b4e1e1e1d0878787b4878787b4878787b4e1e1e1d0878787b4878787b4878787b4e1e1e1d043434370434343704343437021212110, 0xf0f2d1e0f0f2d1e2d2d0d3c4b4b695a0f0f2d1e0f0f2d1e2d2d0d3c4b4b695a0f0f2d1e0f0f2d1e2d2d0d3c4b4b695ac3c3e1d2c3c3e1d2e1e1c1f08383a1920f0f2d1e0f0f2d1e2d2d0d3c4b4b695a0f0f2d1e0f0f2d1e2d2d0d3c4b4b695a0f0f2d1e0f0f2d1e2d2d0d3c4b4b695ac3c3e1d2c3c3e1d2e1e1c1f08383a1920f0f2d1e0f0f2d1e2d2d0d3c4b4b695a0f0f2d1e0f0f2d1e2d2d0d3c4b4b695a0f0f2d1e0f0f2d1e2d2d0d3c4b4b695ac3c3e1d2c3c3e1d2e1e1c1f08383a1928787a5968787a596a5a585b4c3c3e1d28787a5968787a596a5a585b4c3c3e1d28787a5968787a596a5a585b4c3c3e1d243436152434361526161417003032112, 0xf0f0f3c0f0f0f3c4b4b4b782d2d2d1c0f0f0f3c0f0f0f3c4b4b4b782d2d2d1c4b4b4b784b4b4b780b0b0b3869696958878787b4878787b4c3c3c3f0a5a5a5940f0f0f3c0f0f0f3c4b4b4b782d2d2d1c0f0f0f3c0f0f0f3c4b4b4b782d2d2d1c4b4b4b784b4b4b780b0b0b3869696958878787b4878787b4c3c3c3f0a5a5a5940f0f0f3c0f0f0f3c4b4b4b782d2d2d1c0f0f0f3c0f0f0f3c4b4b4b782d2d2d1c4b4b4b784b4b4b780b0b0b3869696958878787b4878787b4c3c3c3f0a5a5a594878787b4878787b4c3c3c3f0a5a5a594878787b4878787b4c3c3c3f0a5a5a594c3c3c3f0c3c3c3f0838383b0e1e1e1d007070734070707344343437025252514, 0xf0f2d1e0f0f2d1e696949780f0f2d1e0f0f2d1e0f0f2d1e696949780f0f2d1e4b4b695a4b4b695a292909384b4b695a8787a5968787a596e1e1c1f08787a5960f0f2d1e0f0f2d1e696949780f0f2d1e0f0f2d1e0f0f2d1e696949780f0f2d1e4b4b695a4b4b695a292909384b4b695a8787a5968787a596e1e1c1f08787a5960f0f2d1e0f0f2d1e696949780f0f2d1e0f0f2d1e0f0f2d1e696949780f0f2d1e4b4b695a4b4b695a292909384b4b695a8787a5968787a596e1e1c1f08787a5968787a5968787a596e1e1c1f08787a5968787a5968787a596e1e1c1f08787a596c3c3e1d2c3c3e1d2a1a181b0c3c3e1d207072516070725166161417007072516, 0xf0f2d1e4b4b695a2d2d0d3c0f0f2d1e4b4b695a0b0b291a696949784b4b695a0f0f2d1e4b4b695a2d2d0d3c0f0f2d1e8787a596c3c3e1d2a5a585b48787a5960f0f2d1e4b4b695a2d2d0d3c0f0f2d1e4b4b695a0b0b291a696949784b4b695a0f0f2d1e4b4b695a2d2d0d3c0f0f2d1e8787a596c3c3e1d2a5a585b48787a5960f0f2d1e4b4b695a2d2d0d3c0f0f2d1e4b4b695a0b0b291a696949784b4b695a0f0f2d1e4b4b695a2d2d0d3c0f0f2d1e8787a596c3c3e1d2a5a585b48787a5968787a596c3c3e1d2a5a585b48787a596c3c3e1d28383a192e1e1c1f0c3c3e1d28787a596c3c3e1d2a5a585b48787a59607072516434361522525053407072516, 0xf0f0f3c0f0f0f3c0f0f0f3c696969580f0f0f3c0f0f0f3c0f0f0f3c69696958878787b4878787b4878787b4e1e1e1d04b4b4b784b4b4b784b4b4b78292929180f0f0f3c0f0f0f3c0f0f0f3c696969580f0f0f3c0f0f0f3c0f0f0f3c69696958878787b4878787b4878787b4e1e1e1d04b4b4b784b4b4b784b4b4b7829292918878787b4878787b4878787b4e1e1e1d0878787b4878787b4878787b4e1e1e1d007070734070707340707073461616150c3c3c3f0c3c3c3f0c3c3c3f0a1a1a1900f0f0f3c0f0f0f3c0f0f0f3c696969580f0f0f3c0f0f0f3c0f0f0f3c69696958878787b4878787b4878787b4e1e1e1d04b4b4b784b4b4b784b4b4b7829292918, 0xf0f2d1e0f0f2d1e2d2d0d3c4b4b695a0f0f2d1e0f0f2d1e2d2d0d3c4b4b695a8787a5968787a596a5a585b4c3c3e1d24b4b695a4b4b695a696949780b0b291a0f0f2d1e0f0f2d1e2d2d0d3c4b4b695a0f0f2d1e0f0f2d1e2d2d0d3c4b4b695a8787a5968787a596a5a585b4c3c3e1d24b4b695a4b4b695a696949780b0b291a8787a5968787a596a5a585b4c3c3e1d28787a5968787a596a5a585b4c3c3e1d207072516070725162525053443436152c3c3e1d2c3c3e1d2e1e1c1f08383a1920f0f2d1e0f0f2d1e2d2d0d3c4b4b695a0f0f2d1e0f0f2d1e2d2d0d3c4b4b695a8787a5968787a596a5a585b4c3c3e1d24b4b695a4b4b695a696949780b0b291a, 0xf0f0f3c0f0f0f3c4b4b4b782d2d2d1c0f0f0f3c0f0f0f3c4b4b4b782d2d2d1cc3c3c3f0c3c3c3f0838383b0e1e1e1d00f0f0f3c0f0f0f3c4b4b4b782d2d2d1c0f0f0f3c0f0f0f3c4b4b4b782d2d2d1c0f0f0f3c0f0f0f3c4b4b4b782d2d2d1cc3c3c3f0c3c3c3f0838383b0e1e1e1d00f0f0f3c0f0f0f3c4b4b4b782d2d2d1c878787b4878787b4c3c3c3f0a5a5a594878787b4878787b4c3c3c3f0a5a5a59443434370434343700303033061616150878787b4878787b4c3c3c3f0a5a5a5940f0f0f3c0f0f0f3c4b4b4b782d2d2d1c0f0f0f3c0f0f0f3c4b4b4b782d2d2d1cc3c3c3f0c3c3c3f0838383b0e1e1e1d00f0f0f3c0f0f0f3c4b4b4b782d2d2d1c, 0xf0f2d1e0f0f2d1e696949780f0f2d1e0f0f2d1e0f0f2d1e696949780f0f2d1ec3c3e1d2c3c3e1d2a1a181b0c3c3e1d20f0f2d1e0f0f2d1e696949780f0f2d1e0f0f2d1e0f0f2d1e696949780f0f2d1e0f0f2d1e0f0f2d1e696949780f0f2d1ec3c3e1d2c3c3e1d2a1a181b0c3c3e1d20f0f2d1e0f0f2d1e696949780f0f2d1e8787a5968787a596e1e1c1f08787a5968787a5968787a596e1e1c1f08787a596434361524343615221210130434361528787a5968787a596e1e1c1f08787a5960f0f2d1e0f0f2d1e696949780f0f2d1e0f0f2d1e0f0f2d1e696949780f0f2d1ec3c3e1d2c3c3e1d2a1a181b0c3c3e1d20f0f2d1e0f0f2d1e696949780f0f2d1e, 0xf0f2d1e4b4b695a2d2d0d3c0f0f2d1e4b4b695a0b0b291a696949784b4b695a8787a596c3c3e1d2a5a585b48787a5960f0f2d1e4b4b695a2d2d0d3c0f0f2d1e0f0f2d1e4b4b695a2d2d0d3c0f0f2d1e4b4b695a0b0b291a696949784b4b695a8787a596c3c3e1d2a5a585b48787a5960f0f2d1e4b4b695a2d2d0d3c0f0f2d1e8787a596c3c3e1d2a5a585b48787a596c3c3e1d28383a192e1e1c1f0c3c3e1d2070725164343615225250534070725168787a596c3c3e1d2a5a585b48787a5960f0f2d1e4b4b695a2d2d0d3c0f0f2d1e4b4b695a0b0b291a696949784b4b695a8787a596c3c3e1d2a5a585b48787a5960f0f2d1e4b4b695a2d2d0d3c0f0f2d1e, 0xf0f2d1e0f0f2d1e2d2d0d3c4b4b695a8787a5968787a596a5a585b4c3c3e1d20f0f2d1e0f0f2d1e2d2d0d3c4b4b695a4b4b695a4b4b695a696949780b0b291a8787a5968787a596a5a585b4c3c3e1d2070725160707251625250534434361528787a5968787a596a5a585b4c3c3e1d2c3c3e1d2c3c3e1d2e1e1c1f08383a1920f0f2d1e0f0f2d1e2d2d0d3c4b4b695a8787a5968787a596a5a585b4c3c3e1d20f0f2d1e0f0f2d1e2d2d0d3c4b4b695a4b4b695a4b4b695a696949780b0b291a0f0f2d1e0f0f2d1e2d2d0d3c4b4b695a8787a5968787a596a5a585b4c3c3e1d20f0f2d1e0f0f2d1e2d2d0d3c4b4b695a4b4b695a4b4b695a696949780b0b291a, 0xf0f0f3c0f0f0f3c4b4b4b782d2d2d1c878787b4878787b4c3c3c3f0a5a5a5944b4b4b784b4b4b780b0b0b38696969580f0f0f3c0f0f0f3c4b4b4b782d2d2d1c878787b4878787b4c3c3c3f0a5a5a59407070734070707344343437025252514c3c3c3f0c3c3c3f0838383b0e1e1e1d0878787b4878787b4c3c3c3f0a5a5a5940f0f0f3c0f0f0f3c4b4b4b782d2d2d1c878787b4878787b4c3c3c3f0a5a5a5944b4b4b784b4b4b780b0b0b38696969580f0f0f3c0f0f0f3c4b4b4b782d2d2d1c0f0f0f3c0f0f0f3c4b4b4b782d2d2d1c878787b4878787b4c3c3c3f0a5a5a5944b4b4b784b4b4b780b0b0b38696969580f0f0f3c0f0f0f3c4b4b4b782d2d2d1c, 0xf0f2d1e0f0f2d1e696949780f0f2d1e8787a5968787a596e1e1c1f08787a5964b4b695a4b4b695a292909384b4b695a0f0f2d1e0f0f2d1e696949780f0f2d1e8787a5968787a596e1e1c1f08787a59607072516070725166161417007072516c3c3e1d2c3c3e1d2a1a181b0c3c3e1d28787a5968787a596e1e1c1f08787a5960f0f2d1e0f0f2d1e696949780f0f2d1e8787a5968787a596e1e1c1f08787a5964b4b695a4b4b695a292909384b4b695a0f0f2d1e0f0f2d1e696949780f0f2d1e0f0f2d1e0f0f2d1e696949780f0f2d1e8787a5968787a596e1e1c1f08787a5964b4b695a4b4b695a292909384b4b695a0f0f2d1e0f0f2d1e696949780f0f2d1e, 0xf0f2d1e4b4b695a2d2d0d3c0f0f2d1ec3c3e1d28383a192e1e1c1f0c3c3e1d20f0f2d1e4b4b695a2d2d0d3c0f0f2d1e0f0f2d1e4b4b695a2d2d0d3c0f0f2d1e8787a596c3c3e1d2a5a585b48787a596434361520303211261614170434361528787a596c3c3e1d2a5a585b48787a5968787a596c3c3e1d2a5a585b48787a5960f0f2d1e4b4b695a2d2d0d3c0f0f2d1ec3c3e1d28383a192e1e1c1f0c3c3e1d20f0f2d1e4b4b695a2d2d0d3c0f0f2d1e0f0f2d1e4b4b695a2d2d0d3c0f0f2d1e0f0f2d1e4b4b695a2d2d0d3c0f0f2d1ec3c3e1d28383a192e1e1c1f0c3c3e1d20f0f2d1e4b4b695a2d2d0d3c0f0f2d1e0f0f2d1e4b4b695a2d2d0d3c0f0f2d1e, 0x7072516434361522525053407072516c3c3e1d28383a192e1e1c1f0c3c3e1d28787a596c3c3e1d2a5a585b48787a5968787a596c3c3e1d2a5a585b48787a5968787a596c3c3e1d2a5a585b48787a5964b4b695a0b0b291a696949784b4b695a0f0f2d1e4b4b695a2d2d0d3c0f0f2d1e0f0f2d1e4b4b695a2d2d0d3c0f0f2d1e8787a596c3c3e1d2a5a585b48787a5964b4b695a0b0b291a696949784b4b695a0f0f2d1e4b4b695a2d2d0d3c0f0f2d1e0f0f2d1e4b4b695a2d2d0d3c0f0f2d1e8787a596c3c3e1d2a5a585b48787a5964b4b695a0b0b291a696949784b4b695a0f0f2d1e4b4b695a2d2d0d3c0f0f2d1e0f0f2d1e4b4b695a2d2d0d3c0f0f2d1e] : Array ℕ)[p]?.getD 0


def nfFour (f : Fin 4 → Bool) : ℕ :=
  (if f 0 then 1 else 0) + (if f 1 then 2 else 0) +
  (if f 2 then 4 else 0) + (if f 3 then 8 else 0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nfFour_ops : ∀ (f g : Fin 4 → Bool),
    (nfFour (fun j => f j && g j) = nfFour f &&& nfFour g) ∧
    (nfFour (fun j => f j || g j) = nfFour f ||| nfFour g) := by decide +kernel

def nfEqMask (f : Fin 4 → ℕ) (a : ℕ) : ℕ := nfFour fun j => decide (f j = a)

theorem nfSumMask (f g : Fin 4 → ℕ) :
    rowMask (fun j => f j + g j) =
      ((nfEqMask f 0 &&& nfEqMask g 1) ||| (nfEqMask f 1 &&& nfEqMask g 0)) := by
  have he : rowMask (fun j => f j + g j) = nfFour (fun j => decide (f j + g j = 1)) := by
    simp only [rowMask, nfFour, decide_eq_true_eq]
  rw [he]
  unfold nfEqMask
  rw [← (nfFour_ops _ _).1, ← (nfFour_ops _ _).1, ← (nfFour_ops _ _).2]
  congr 1
  funext j
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  omega

def nfPackedB (p k : ℕ) : ℕ := (nfPackedBelow p >>> (8*k)) % 256
def nfMaskMerge (u b : ℕ) : ℕ := ((u % 16) &&& (b / 16)) ||| ((u / 16) &&& (b % 16))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nfUchecked : @nfAll 321 (fun s => decide (
    nfPackedU s % 16 = nfEqMask (su s) 0 ∧ nfPackedU s / 16 = nfEqMask (su s) 1 ∧
    nfPattern s < 15)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nfBchecked : @nfAll 15 (fun p => @nfAll 256 fun k => decide (
    nfPackedB p k % 16 = nfEqMask (below (cr (nfRep p)) (cr k)) 0 ∧
    nfPackedB p k / 16 = nfEqMask (below (cr (nfRep p)) (cr k)) 1)) = true := by decide +kernel

theorem nfMergeLetter (s k : ℕ) (hs : s < 321) (hk : k < 256) :
    nfMaskMerge (nfPackedU s) (nfPackedB (nfPattern s) k) = letter (su s) (sc s) (cr k) := by
  have hu := of_decide_eq_true (nfAll_spec.mp nfUchecked s hs)
  have hb := of_decide_eq_true (nfAll_spec.mp (nfAll_spec.mp nfBchecked _ hu.2.2) k hk)
  unfold nfMaskMerge letter sc
  rw [hu.1, hu.2.1, hb.1, hb.2, nfSumMask]

def nfSmart (s : ℕ) : ℕ := nfOr 256 fun k =>
  2 ^ (321 * nfMaskMerge (nfPackedU s) (nfPackedB (nfPattern s) k) + dst s k)

theorem nfSmart_eq (s : ℕ) (hs : s < 321) : nfSmart s = nfComputed s := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  simp only [nfSmart, nfComputed, nfOr_spec]
  refine exists_congr fun k => and_congr_right fun hk => ?_
  rw [nfMergeLetter s k hs hk]

def nfMovesChunk (a : ℕ) : Bool :=
  @nfAll 16 fun k => decide (321 ≤ a+k) || (nfSmart (a+k) == nfMoves (a+k))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nfMovesOK0 : nfMovesChunk 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nfMovesOK16 : nfMovesChunk 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nfMovesOK32 : nfMovesChunk 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nfMovesOK48 : nfMovesChunk 48 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nfMovesOK64 : nfMovesChunk 64 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nfMovesOK80 : nfMovesChunk 80 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nfMovesOK96 : nfMovesChunk 96 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nfMovesOK112 : nfMovesChunk 112 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nfMovesOK128 : nfMovesChunk 128 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nfMovesOK144 : nfMovesChunk 144 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nfMovesOK160 : nfMovesChunk 160 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nfMovesOK176 : nfMovesChunk 176 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nfMovesOK192 : nfMovesChunk 192 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nfMovesOK208 : nfMovesChunk 208 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nfMovesOK224 : nfMovesChunk 224 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nfMovesOK240 : nfMovesChunk 240 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nfMovesOK256 : nfMovesChunk 256 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nfMovesOK272 : nfMovesChunk 272 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nfMovesOK288 : nfMovesChunk 288 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nfMovesOK304 : nfMovesChunk 304 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nfMovesOK320 : nfMovesChunk 320 = true := by decide +kernel
theorem nfMovesOK (s : ℕ) (hs : s < 321) : nfSmart s = nfMoves s := by
  have h16 := Nat.mod_lt s (by decide : 0 < 16)
  have hq : s / 16 < 21 := by omega
  have h : nfMovesChunk (16*(s/16)) = true := by
    generalize s / 16 = q at hq ⊢
    interval_cases q
    · exact nfMovesOK0
    · exact nfMovesOK16
    · exact nfMovesOK32
    · exact nfMovesOK48
    · exact nfMovesOK64
    · exact nfMovesOK80
    · exact nfMovesOK96
    · exact nfMovesOK112
    · exact nfMovesOK128
    · exact nfMovesOK144
    · exact nfMovesOK160
    · exact nfMovesOK176
    · exact nfMovesOK192
    · exact nfMovesOK208
    · exact nfMovesOK224
    · exact nfMovesOK240
    · exact nfMovesOK256
    · exact nfMovesOK272
    · exact nfMovesOK288
    · exact nfMovesOK304
    · exact nfMovesOK320
  have h1 := nfAll_spec.mp h (s % 16) h16
  have eq : 16*(s/16)+s%16=s := by omega
  simpa [eq, Nat.not_le_of_lt hs] using h1

theorem nfAllMovesComplete (s : ℕ) (hs : s < 321) : nfComputed s = nfMoves s :=
  (nfSmart_eq s hs).symm.trans (nfMovesOK s hs)

theorem ns_spec (s m t : ℕ) (hs : s < 321) (hm : m < 16) :
    (ns s m).testBit t = true ↔ ∃ k < 256, letter (su s) (sc s) (cr k) = m ∧ dst s k = t := by
  unfold ns
  rw [← nfAllMovesComplete s hs, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Bool.and_eq_true,
    decide_eq_true_eq, nfComputed, nfOr_spec]
  simp only [Nat.testBit_two_pow, decide_eq_true_eq]
  constructor
  · rintro ⟨ht, k, hk, he⟩
    have hd := (dst_spec s k hs hk).1
    exact ⟨k, hk, by omega, by omega⟩
  · rintro ⟨k, hk, hm', ht⟩
    have hd := (dst_spec s k hs hk).1
    exact ⟨by omega, k, hk, by omega⟩
end OMA.S_oeis_a221022

namespace OMA.S_oeis_a221022

set_option maxRecDepth 100000 in
def ub (i : ℕ) : ℕ := (#[0x7fff, 0x3b533a001f062000000418900001401840081000000209008185084894fffffc4ffffff, 0x480000efc40804000100000001c01e000001a00180c0e000037ebe7f37ee4020791c6edfb7d8000, 0x408040000000000000000000000200180c0e000037cb67f376a402079000ec3b0d0000, 0xe000009989002200014000400023801600000401000000000048170804958b052a3000ed800d7fff, 0x810000008c410f0a0700000000000400003fe383f1e0001b10803f3220010228e18003b000000, 0x1100020800014000600023c01f0000040043006080004804000c8103e1e0602100000c7fff, 0x40090008004a000019f0084002000000354182e0e0001372803f36a0008138000003b008000, 0x1800000084413be059c0000003400d6ca41ff3c000f007031080143220010200fff007f900000, 0x1b40001524020801020a8420405bfa03af3380004300008640480400008103e5e801e701c0003fff, 0x20800000a00204041c203082180004300008600480400008101e5c800000180003fff, 0x42010000000a800811f8184042010c4215518000e0060372806c36a040a140000003b000000, 0x36680000320022540a78200a0182020820800a43c000ff82002000080803600006390000007fff, 0x22010000000a800011fb184042050cc601538000e000c37e803f37a0018000000001b000000, 0x1000001d100020008000a00600643c20308308000438000d700481400048501e1a000000040007fff, 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 0x62090008004a940019fb1a4042050cc6755382e0e000d37e807f37a041a17f000003b0d8000, 0x1000001d100020808000a00600643c21f08308000438060d7004814000c8503e5e8002101c0007fff, 0x1000001d180028808014a00600663c21f08308600438060d7014814000c8503e5ebf02101c00dffff, 0x62010000004a800019fb184042050cc6155382e0e000c37e807f37a041a140000003b000000, 0x62090008004a940019fb9a4042050cc6755382e1e000f37e807fb7a041a37f021007b1d8000, 0x1000001d100020808000a00600e43c21f48308000638070d7024834000c8d03f5e8002101c0107fff, 0x3efe209038c436fde0799fb9a4042050cc67ff3c7f1f288fb7e807fb7a041a37fe39007f9f8000, 0x10036f9d1003a4c3a540a78600e43c21f483080aa67d171ff824834000c8d03f5e80e3901c4907fff, 0x62090028804a94001bf31a4042050cc67557b2e7e800137e803f37a007873e000003b0d8000, 0x80062434020801aa00853ff19c35e0d6cf61557b0c0e806c7fec07f3ff047e7c01e701fb100000, 0x1000001f100020808000a8060c743c21f0837a141438060d760581c040f9f07e5e8002101c0007fff, 0x1000003d100020808000a00603e43c21f08308000438060d70e58fc003f9f03e5e8002101c0007fff, 0x1000001d180028808014a00600e63c21f48308600638070d7034834000c8d03f5ebf02101c00dffff, 0x11bf7ebd5243a4cbb160ffe607e5bfbdfef3bc1ebe7c0e1fffe58fc043f9f07f5e80fff01c4907fff, 0x62010000004a80a819ff184042050cfe155382e0e066c7fec07f3ff041a14002101fb000001, 0x62010000004a800019fb984042050cc6155382e1e000e37e807fb7a041a340021007b100000, 0x1003ef9d1803acc3a55ea78600e63c21f483086aa67d171ff83c834000c8d03f5ebfe3901c49fffff, 0x36fe2010384436fc00799fb984042050cc61ff3c7f1f288e37e807fb7a041a340e39007f900000, 0xe00006389940a244a940819ff1a7843650cf6755382e0e006d37ebeff37eec1e1ff000edfb1d8001, 0x1000001f100020808000a8060c743c21f0837a001438060d7604814040c9d07e5e8002101c0007fff, 0x1e00001d98942aa48014a80604663c21f083386015b8c6ed7614817ec0c9defe7eff021edc01dffff, 0x62010000004a80a819ff184042050cfe155382e0e066c37e807f37e041a14000001fb000001, 0x11bc001f524020809020a8460cf5bfbdfef3fe0017b8c6ed762693407ccbd07f5e801e701c0007fff, 0x480062efc428845ab5085bff1bc75e9d6cf7f557b2e7e806d37ebe7fb7ee47a77f1e7edfb7d8001, 0x10000039180028800014a00603e63c21f08308600438060d70358fc003f9f03e5ebf02101c00dffff, 0x62010020804a80001bfb184042050cc61557b2e7e800c37e807f37a047e7c000001fb100000, 0x1ffc001dfed02aa09035a84604e7bfbdfef339e017b8c7ed76348379c0c9ddff5ebf1e7edc07dffff, 0x1bc0062434000005aa0a859ff99c3de0f7cfe155382e1e066e37e807fb7e041a3401e701fb100001, 0x1bf7fe24343844b7fe0fff9ff99c3de0f7cfe1ffbc7f9f2efe37e807fb7e041a340fff01ff900001] : Array ℕ)[i]?.getD 0
set_option maxRecDepth 100000 in
def lb (i : ℕ) : ℕ := (#[0x7fff, 0x3b533a001f062000000418900001401840081000000209008185084894fffffc4ffffff, 0x480000efc40804000100000001c01e000001a00180c0e000037ebe7f37ee4020791c6edfb7d8000, 0x408040000000000000000000000200180c0e000037cb67f376a402079000ec3b0d0000, 0xe000009989002200014000400023801600000401000000000048170804958b052a3000ed800d7fff, 0x810000008c410f0a0700000000000400003fe383f1e0001b10803f3220010228e18003b000000, 0x2080001400060002180120000040043006080004804000481036140200000000c7fff, 0x40090008004a000019f0084002000000354182e0e0001372803f36a0008138000003b008000, 0x1800000084413be059c0000003400d6ca41ff3c000f007031080143220010200fff007f900000, 0x1b40001524020801020a8420405bfa03af3380004300008640480400008103e5e801e701c0003fff, 0x20800000a00204041c203082180004300008600480400008101e5c800000180003fff, 0x42010000000a800811f8184042010c4215518000e0060372806c36a040a140000003b000000, 0x36680000320022540a78200a0182020820800a43c000ff82002000080803600006390000007fff, 0x20000000000a800011fb180040010c4001518000e000c37c802f3720008000000001b000000, 0x1000001d100020008000a00600643c20308308000438000d700481400048501e1a000000040007fff, 0x488101ffffffff0f1f07260003ffdfff7db5fffff3fff8071ffeff7fffff7f7efffffffffffffff, 0xe480049ffc4288400150006140bff5ffd6ca5e007b0c7e80607ffffffffffffffff1e7edfb7dffff, 0xe000049998428844000001ff40e782360826a2005b0c6e86607fff6ff7ffaf6b77b000ec3b0d3fff, 0xe00004999900a204a14001df40e78236082287551b2e4e86017fff6ff7ffaf6f7fb000edbb0d7fff, 0x81051000acc18f1e070660a23c21f4824a7fe7bff7eff8ff92c03ffab03f9e2ee39003b0cffff, 0x4710002080c014001ff8aa3c21f48288600638060d70d4824000c8903f9f2e02100000cffff, 0x4a090028804014001ffb5a5c43350d806007b806ed7017ffc03f7ff03f9d3f000005b0dffff, 0x1b40063534020801aa0a853ff9dfffabffffe0157b000e864e7f2c06cbff07fffc01e701db107fff, 0x10000076010020808000a013ff5c7c2370825a0015b0c0e860c7ffc07f5ff05efdc000001c0003fff, 0x10000076010020808a80a813fe7c5c62318e5a1555b8c0ed7687fec07f3ff05efdc000001fb000000, 0x366a2010320026fc0a79bfbb87863658ece1ff7bff7eff8e7fe803ff7a0378200639005b107fff, 0x1000003f01000000ca80001dfb586c43f50cc61557b2e7e000c7ffc03ffff0018200021005b100000, 0x1000007d100020808a80001ffb5c7c63f18f401555b2e6e800c7fdc07fff705afe8002101db007dff, 0x6719002880ca94001ffb1a7c43f50cc47557bae7ed70f7fec03fffb03f9f3e021003b0d8000, 0x1000006f100020800a80a817ff7c3c61758ffe1557b800ed76c581c04079707fffc002101fb007fff, 0xe00004999942aa40a14a01f940e78236082287555b2e6e86017fff6ff7ffaf6f7fb000edbb0d7fff, 0x3e68510032882a55ea78600a23c21f4820860a638070d301692403cca903f1e2ee3900000effff, 0x10000066010020800a80a813ff7c5c62318e5a1555b8c0ed76c7fec07f3ff05efdc000001fb000000, 0x922010084416bc00799fb985862258ec617f3c3f1f000e37e803fb7a0318200e39007f900000, 0x480001ffd42aa41ab508460003ff5ffd6ca5f557b2e7e80617feff7fffff7f7eff1e7edfb7dffff, 0x5100028808014a00600a23c21f48208600638070d70d692403cca903f1e2e02100000cffff, 0x1b40023534020801aa0a853ffbdfffabffffe1557b800ed76e7f2c03cbfb03fde801e701fb107fff, 0x22010000004a800019fb985862258ec61557b2e7e000e37e803fb7a0318200021007b100000, 0xff4004998942aa41a35a846140e3fb9faf339f41430060864079fffd7fbffffffff1e7edfb7dffff, 0xe00004b99942aa40a14a01f9c1e78236082087415b0c6e86007fffe7f7ffe7e7efb021edfb1dffff, 0x3e7e31903acc36fdea79ff3ba7863658e8c7ff7bbf7ed301ffec03fffb037973ee39003b0fffff, 0x10000079190028800a94001f9b1e7c63f18e007555b2e6e80017ffc03ffff03e1e3f021003b0dffff, 0x1000006f110020800a80a817ff5c7c63718f7a1555b0c0e866c7ffc07f7ff07effc002101fb003fff, 0x1000006f110020804a80a01ffb7c7c63358fce0157b806ed70c3ffc07f7ff05fffc000001db007fff, 0xe00004999942aa40a14a006140e7c23f0833874143006086007f3feecfffefeffff021edfb1dffff, 0xff4004998bfffff1f3fae66140e3f39fce2ad7e1e700f18640793ffd4fbfffffffffffffffffffff, 0xe00004299942aa40a940819981a4042010c00755182e0e00617fefe7f3ffe7e7ef9021edfb1dbfff, 0x816209008c414f9e0719fb9a5862258e847ff383f1e0001b7e803fb7a031833ce39003b0d8000, 0x81862434084413be059d1ff98c75e9d6cf61ff3c0c0f007e7fec07fbff041a340fff01ff900000, 0x1003669d10032082a540a78600e43c21f4830800a63c070ff82693403ccad03f5e8063901c0107fff, 0x62090028804a94001bfb9a5862258ec67557b2e7e800137e803fb7a037873e021003b0d8000, 0x80062434020801aa00853ff99c75e9d6cf61557b0c0e806e7fec07fbff047e7c01e701fb100000, 0xffc004bdbd42aa45ab5a85ffc9ffffffbff7be155b0c6e86427dffffffffffeffff1e7eddb7dffff, 0xe00007b99942aa4c014a01ffe1e7c2370825a6015b0c6e86087fffe7e7ffe7efffb000edfb1dffff, 0x1000007b190028804a94001ffb5a7c43f50cc67557b2e7e800d7ffc03ffff03f9f3f021007b1d8000, 0x7d190028808a94001ffb5e7c63f18f407555b2e6e800d7ffc07ffff07efebf02101fb0dffff, 0x1bf7ee35343a4cb3fe0fff3ffbdfffffffefe1ffffcc9ffffe7fec07fbff0779700fff01fb107fff, 0x11bc007f534020809aa0a857ff5dffff7ffffe1557b0c1e866c7ffc07f7ff07f8f001e701fb107fff, 0x1000007f11002080ca80a817ff5c7c63718f7a1555b0c4e866c7ffc07f7ff07cfec002101fb003fff, 0x1000007b110020804000a01ff3fc7c23f483ce000638060d7027ffc07ffff07fffc002101c0007fff, 0x1000006f110020804a80a01ff93c7c63358ece0157b806ed30c7ffc07f7ff05fffc0000019b007fff, 0xffff68b5a7b7bba103fae660cb7bfbdfef3ffe01ffccfffff3e9349fccbd5ff5ebefffffc4ffffff, 0x1fc0063efc408045ab5a859ff1bfffffffefff55382e1e066d37ebf7fb7ef71a37f1e7edfb7d8001, 0x1bc1963434084493be0f9d1ff99fffffffefe1ffbc3f9f067e37e807fb7e0718300fff01ff900001, 0x10036699100320822540a78600e43c21f4830800a63c070ff82693403ccad03f5e80e3901c0107fff, 0xffc000b5a542aa41ab5a8460cb7bffdffffffe157b8c7ed76379fcffffbf7ff5ebe1e7eddb7dffff, 0x1bc0063434020801aa0a853ff99fffffffefe1557b2e1e866e37e807fb7e07787001e701fb107fff, 0x10000039100020800000a00603e43c21f48308000638070d70279fc03ffbf03f5e8002101c0107fff, 0x1ffffe3ffffffff7bffafffffbfff7ffdeafffffffffffffffffeff7fffff5ffffffffffffffffff, 0x1e00006f998428840a94a81fff5e7c63f18f787555b2e6e866d7fff6fffffafcfeff021edfb0dffff, 0x1003efbb1903acc32fdea7979bfe7c63f58f007ff7fbf7fd703fffc03ffff03f5ebfe3901ff9fffff, 0x11bf7fbf5343a4cbbbe0ffd7fff9fffffffffe1fffffffffffe7ffc07ffff07fde80fff01ff907fff, 0x1000006f110020800a80a81fff7c7c63758ffe0157b8c6ed76c7ffc07e7ff05fffc000001db007fff, 0x36fe31103a4c36fc0a79ffbac7c63758fce17f7fff7fff8e3fec07fffb07fffc0e3901ff907fff, 0x7d110020808a80001ffb5c7c63f18f401555b2e6e800c7ffc07ffff07effc002101fb007fff, 0x489962efc48c4d7bff5ff9ff9bc75e9d6cf7fffbc3f9f007fb7ebf7fb7ef49ab7ffffedffff8001, 0x11b7769d5243208ab560ffe604e5bfb9fef3bc00be7c0f1fff26934054cbd07f5e80fff01c0107fff, 0x1fffff9dfefbfffbb17fffe604e7bfbdfef339eabffddfffff3c8379c0c9ddff5ebffffffc4ffffff, 0x480062efc428845ab5085bff9bc75e9d6cf7f557b2e7e806f37ebf7fb7ef4faf7f1e7edfb7d8001, 0x11b4003d524020809020a84607e5bfb9fef3bc001638070d76e79fc057fbf07f5e801e701c0107fff, 0x1000005f190028800a94a017f07e7c63f58fce6157b806ed3016f3403cced03fdebf02101fb0dffff, 0x1000007b190028804a94a01ffa7e7c63f58fce7557bae6ed70d7ffc07ffff07fbf7f021007b0dffff, 0x7f19002880ca94a01ffb3e7c63f58ece7557bae6ed3017ffc03ffff03fdfbf02101bb0dffff, 0x1003efb91803acc3255ea78603e63c21f483086aa639170d703f9fc03ffbf03f1e3fe3900400fffff, 0x7f110020808a80a017fb7c7c63f58fce1557bae6ed70c7ffc07ffff07fffc002101fb007fff, 0x1d190028808a94a00600667c63f18f087555bae6ed7017ffc03ffff03e5ebf02101fb0dffff, 0x10000039180028800014a00603e63c21f48308600638070d70379fc03ffbf03f5ebf02101c00dffff, 0x1000007f190028804a94a01ff97e7c63f58fcc6157b806ed30d7ffc07ffff07fffff02101db0dffff, 0x62090028804a94001ffb1a5843250cc67557b2e6e800d7fec07f7fb077b57f000003b0dffff, 0x1000003d100020808a80a017fb7c3c61f18f480155b806ed70c7fdc02fff703ede8002101db007fff, 0x1000007f110020008a80a81fff7c7c63758ffe1557bae6ed76c7ffc07f7ff07fbb4002101fb007fff, 0x1000003f100020808a80a817ff7c3c61f18f7a1555b8c6ed76c7fdc07efff07ede8002101db007fff, 0x1000005d190028800014a01f906e7c23f083086005b806ed3016f3403cced03e5ebf02101fb0dffff, 0x1000005f110020808000a817ec7c7c23f0837a1555bae66d7607f3c06ffff07effc002101c0007fff, 0x1000006f110000004a80001dfb5c7c62358fc6155382e0e000c3ffc07f7ff059bb40000007b003fff, 0x1000006f190008004a94001dfb1e7862258ec6755382e0e000d7ffc07f7ff051b37f000003b0dffbf, 0x1000005d110020808a80a01fe06c7c63f18f080155b806ed7006e3407cced07effc002101f3007fff, 0x1000001d100020808a80a00600643c61f18f081555bae6ed700581c003f8703e5e8002101fb007fff, 0x63110000004a80001dfb1c7c63f58fc6155382e0e000c7fec07fffb079bb40021007b000000, 0x1e00001d99942aa48014a80604667c23f083386015b8c6ed7616d37efccfdefe7eff021edc01dffff, 0x1000001d180028808a14a00600663c21f083087545bae6ed701581c003f8703e5ebf02101fb0dffff, 0x63190008004a94001dfb1a7c43f50cc6755382e0e000d7fec07fffb079bb7f021003b0d8000, 0x63110000004a80a819ff1c7c62358ffe155382e0e066c7fec07f3ff079ab4002101fb000001, 0x62010020004a80a01bfb384042050cce1557bae0ed30c37e807f37a047a140000003b007fff, 0x1000001f110020808000a017f07c7c23f483ce000638060d7006f3403cced03fde8002101c0007fff, 0x10000073190028804a94a01ffb7e7c63f58fcc7557bae6ed70d7fec07fffb07fbf7f021007b0dffff, 0x1000003f11002080ca80a01ffb7c7c63f58fce1557bae6ed70c7ffc03ffff01fde8002101db007fff, 0xe00006389940a244a940819ff1a7843610c52755182e0e006d37ebe7f37ee40e1fb000edfb1dffbf, 0x1000001f100020808a80a8060c743c61718f7a1555b806ed760581c04079707e5e8002101f3007fff, 0x1000005d100020808a80a017e06c3c61f18f080155b806ed7004814040c8507effc002101fb007fff, 0x62010020804a80001bfb1c5c62358ec61557b2e0e800c37e807f37a05ffdc000001bb000000, 0x1e00006789942a244a94a81bff7a7843650cfe7557bae0ed76d37ebe7f37ee47e1ff000edfb1d8001, 0x1e00003d98942aa48014a817ff7e3c21f083786015b8c6ed76d48176c0c9dafefeff021edc00dffff, 0x1000001f100020808000a81f8c743c21f0837a1555bae6ed760581c043f9f07e5e8002101c0007fff, 0x62010000004a80a81fff185843250cfe1557b2e6e866c7fec07f7ff041a14000001fb000001, 0x6a010000004a80001dfb184042050cc6155382e0e000c7ffc07f7ff041a140000003b007fff, 0x1000001d100020808000a00600643c21f08308000438060d7007fdc03fff703e5e8002101c0007fff, 0xffc001dfed42aa49035a84604e7bfbdfef3bde017b8c7ed76379ffffffbffff7eff1e7edc07dffff, 0x62010020804a80001ffb1c5c63358ec61557b2e6e800c3fec07f7fb05bfdc000001bb007dff, 0x1e00003d98942aa48014a817fe7e3c21f083786015b8c6ed7697fdfefefffefefeff021edfb1dffff, 0x62010020804a80a81fff1c5c63358efe1557b2e4e866c7fec07f7ff05dfdc002101fb003fff, 0x42090008004a000019fb1a4042050c80754382e0e000137e803f37a001813c000003b0d8000, 0x62090008004a940019f91a4042050cc6755382e0e000d37e807f37a041a17f000003b0d8000, 0x1000001d100020808000a00600643c21f08308000438060d7004814000c8501e5e8002101c0007fff, 0x1d100020808000a00600643c21f08308000438060d7004814000c8503e5e8002101c0007fff, 0x10000019180028800014a00600263c21f08208600438060d3014814000c8503e1e2f02100000c7fff, 0x1d180028808014a00600663c21f08308600438060d7014814000c8503e5ebf02101c00dffff, 0x62010000004a800019f9184042050cc6155382e0e000c37e807f37a041a140000003b000000, 0x62090008004a940019f31a4042050cc4755382e1e000f37e803f37a001833e000003b0d8000, 0x62090008004a940019fb9a4042050cc6755382e1e000d37e807fb7a041a37f021007b1d8000, 0x1000001d100020808000a00600e43c21f08308000638070d7024834000c8d03e5e8002101c0007fff, 0x3e7e209038c436fde0799f39a4042050cc47ff387f1e288fb7e803fb7a001833ee39003b0f8000, 0x10036f9d1003a4c3a540a78600e43c21f483080aa67d171ff824834000c8d03f5e80e3901c4907fff, 0x62090028804a94001bf31a4042050cc67557b2e7e800137e803f37a007873e000003b0d8000, 0x80062434020801aa00853ff19c35e0d6cf61557b0c0e806c7fec07f3ff047e7c01e701fb100000, 0x1000000d100020800000a80604643c21708338141438000d760581c00079703e5e8002101c0007fff, 0x1000003d100020808000a00603e43c21f08308000438060d70e58fc003f9f03e5e8002101c0007fff, 0x10000019180028800014a00600e63c21f48308600638070d3014834000c8d03f1e3f02100400cffff, 0x11bc001d524020809020a84604e5bfbdfef338141638000d762583c040f9f07f5e801e701c0107fff, 0x11b4003d524020809020a84607e5bfb9fef3bc001638060d76e58fc043f9f07f5e801e701c0007fff, 0x62010000000a800811ff184042050cf6155380c0e006c7fec07f3ff041a140021007b000000, 0x62010000004a800019fb984042050cc6155382e1e000c37e807fb7a041a340021007b100000, 0x1003e7991803acc3255ea78600e63c21f483086aa639170d301c834000c8d03f1e3fe3900400effff, 0x36fe2010384436fc00799fb984042050cc617f3c7f1f288e37e807fb7a041a340e39007f900000, 0x63898408044a940819fe1a7843610c52755182e0e006937ebe7f37ee40a17b000edfb1d8001, 0x1000001f100020808000a8060c743c2170837a001438040d760481404049507e5e8002101c0007fff, 0x1e00000d98902aa00014a80604663c21f083386015b8c6ed76148170c0c9d8fe5ebf021edc00dffff, 0x62010000000a80a819ff184042050cfe155382e0e066c37e807f37e041a14000001fb000001, 0x11bc001f524020809020a8460cf5bfbdfef3fe0017b8c6ed762693407ccbd07f5e801e701c0007fff, 0x480062efc428845ab5085bff1bc75e9d6cf7f557b2e7e806d37ebe7fb7ee47a77f1e7edfb7d8001, 0x10000039180028800014a00603e63c21f08308600438060d70358fc003f9f03e5ebf02101c00dffff, 0x62010020804a80001bfb184042050cc61557b2e7e800c37e807f37a047e7c000001fb100000, 0x1ffc001dfed02aa09035a84604e7bfbdfef339e017b8c7ed76348379c0c9ddff5ebf1e7edc07dffff, 0x1bc0062434000005aa0a859ff99c3de0f7cfe155382e1e066e37e807fb7e041a3401e701fb100001, 0x1bf7fe24343844b7fe0fff9ff99c3de0f7cfe1ffbc7f9f2efe37e807fb7e041a340fff01ff900001] : Array ℕ)[i]?.getD 0
def lowClass (i : ℕ) : ℕ := (0x2caeaa689e69648e28607de75d71b6996175955144d249145040f3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3ce34c2ca2481c61440c2040 >>> (6 * i)) % 64
def lowNext1 (i : ℕ) : ℕ := (0x731b1a19711716166d1b25136f11100f73741a19717216166d6e25136f70100f6d6e1a19181d161673741413122e100f62614321686733316867251f626163216867253162613b21626156212c2e102662611a191d181616686715142e12100f595e1a19205d1616585c1521646f100f73744321717216316d6e251f6f7023216d6e2531181d241673742321122e100f74732531727143216e6d4321706f251f6e6d43211d1816247473251f2e12100f7f1b4319871733167d1b25139011750f7b1b25198c174f16791556192c112e0f7f7b4321878c334c7d79251f9092754b676843216c6642246465251f6b63410f68671a1962611616626115216367100f68671a19666c161665644319636b100f7b7f25318c874f30797d56212c2e2e0f6867253162613b216261432163671a1f68672531666c243065644321636b103d62613b216866161664651a1f6261100f6261432168673331686732402e2c11217b1b25198c174f167915431592114e0f7f1b4319871d33167d2932152e1b26107b7f25318c874f21797d432192904e1f7f7b4321878c334c7d79251f2e2c26107f7b4321878c334c7d7932402e2c262e7f7b4321878c334c7d79251f9092754b7b7f25318c874f21797d43212c2e101f7b7f25318c874f30797d562f2c2e2e267b7f25318c874f21797d432192904e1f7b7f25318c874f21797e432192904e1f7f7b4321878c334c7d79251f2e2c26107f7b4321878c334f7d7932532e2c262e4a1b1a1917171616151514131111100f1b1b251917171616291514131111100f62601a1959171616151514131111100f545e1a19181d1616585c1413122e100f595e2531666c1621585c4321636b101f5e5943216c6633165c58251f6b63631067684321595e16165565251f2e5c100f686725315e591616655543212c58100f6162253117171616675023211111100f62614321171716165067251f1111100f62604321596716315967251f2e61100f606225315e5943165e5923212c2e160f606725315a5924195e5914212c20100f5e591a211d1816165c581c1f2e12100f1b1b1a1917171616151514151111100f1b1b1a1917171616151515131111100f595e2519675d4316585043215962330f5e591a215d6716315058251f6259103067604321595a1624595e2513202c220f67604319595e33166162251f1111100f60671a315e591621626143211111100f595e2519181d1616585c231c122e100f67604319595e3316595e2513582c610f60671a315e5916215e5914212c58101f6062253117592416151523135511160f2b1b4319171d16165558251f111e1010671b431917171616291525131111220f5462252b66171616585523211215100f1b1b251920172416581543211e11100f1b1b251917171616151514151111100f1b1b1a1917171616151515131111100f1b4a1a1917171616151514151111100f1b1b1a19171d161615292515111e10101b1b1a1917171616151514131111100f595e2531625d1616585c56212c2e100f1b2b1a3117171616152914191111100f1b1b1a1917171616151514131111100f591b251962171616581556192c11100f1b1b1a1917171616151514151111100f1b1b1a1917171616151515131111100f1b1b251917172416151523151111100f68671a1962611616586115196367100f62611a1917171616686714131111100f6d1b1a1918171616731514131211100f741b1a1978171616583c15157711100f762b1a191d171616743714131111100f1b1b1a1917171616151514131111100f1b1b1a1917171616151514131111100f1b1b251917171616151514131111100f1b1b1a1917171616151514151111100f1b1b1a1917171616151514191111100f1b1b1a1917171616151514131111100f1b1b1a1917171616151514131111100f595e2531625d1616585c56196367100f1b1b1a19171716163c3c15151112100f1b2b1a1917171616151b14151117100f591b25196e484f16583c561574456b0f6e3c1a19591716166d1b15152011100f6e601a191d1716166d5f14131112100f591b1a1918171616581514131211100f1b1b1a19171716161515141311111010595e2519625d16165850231a5562100f4a1b1a1917171616151514131111100f1b1b1a1917171616151515151111100f1b1b1a1917171616152915151112100f1b1b1a1917171616151514151111100f62601b19595e1716556232151111100f1b1b251917171616291514131111100f1b2b1a1917171616151514131111100f62612b216866161664651a1f6261100f626043215b673324685f2540111e1110591b25196e484f16583c431574454e0f673c2b196c3a1616643725136b35100f6e2b43195b2a33167429251511272610676a1a1917171616506914131111100f681b1a1917171616581514131111100f5967251917171616585014131111100f1b1b1a191717161615151413111110104a1b1a1917171616151514131111100f1b1b1a1917171616152915281111100f1b1b1a19171d161615291515111e10101b1b1a1917171616151514131111100f68671a1b17171616586114151111100f6e6043215b673324745f2540656326191b1b1a1917171624151514151111100f595e25316e5d4f30585c43282c2e2e0f1b1b1a1917171616151514131111100f6e2b43195b173316742925156b11640f62604321595a1a3150621514182c100f591b251a6e5b4f16585743282c112e0f1b1b1a19171d16161529141f111e1010606225315a6c1a305e5014151d18100f62601b19595a1716506232151111100f62601a1959171616151514151111100f6768432159626716556232402e2c23101b1b1a2117201624553c1529111b1010626043216c5a391950621514181d100f545e252b1d17161658551b1a271110111b4a1a1917171624151514131111100f1b1b1a191d171616525129151e11100f61626e316768431a6750432f2c2e25101b2b1a1b17171630292915281111100f1b1b1a19171d16161529141f111e10104a1b1a1a1d1d16162929151f271e10101b1b1a191d171616291514131e11100f1b1b1a1917171616151514131111100f7b7f258493914f9a797e438392904e4d7f7c82219193994c7e7981409092984b7b4a974993488b477a3c9646924595447f7c438f919342317d79258e909241217c7f8d409391943f797e892192903e3d7c7f623b93916838797d562192903e117f3c3b43913a39387d373625903534227f7b438f878c338a7d79328e2e2c262e7b7f8d318c878a30797d892f2c2e2e2d7f2b8843872a86337d2985282e2726107b7f2584181d2418797d2383122e22127f7b82211d2018247d79801f2e1e12227f7b68191d1818167d791c142e1212107b1b1a1918171624791514131211100f0e0d0d0c0b0a09080706060504030201 >>> (8 * i)) % 256
def lowNext (l m : ℕ) := lowNext1 (16*l+m)
def nPost (b : ℕ) := nfOr 321 fun s => if b.testBit s then nfMoves s else 0
def nPart (a m : ℕ) := (a >>> (321*m)) % 2^321
def nFinal (b : ℕ) := nfOr 321 fun s => if b.testBit s then 2 ^ lastLetter (su s) else 0
def nSub (a b : ℕ) : Bool := a &&& b == a
theorem nSub_spec {a b : ℕ} (h : nSub a b = true) {i : ℕ} (hi : a.testBit i = true) :
    b.testBit i = true := by
  have h' : a &&& b = a := by simpa [nSub] using h
  rw [← h', Nat.testBit_and, Bool.and_eq_true] at hi
  exact hi.2
theorem nPost_spec (b m t : ℕ) (ht : t < 321) :
    (nPart (nPost b) m).testBit t = true ↔
      ∃ s < 321, b.testBit s = true ∧ (ns s m).testBit t = true := by
  simp only [nPart, nPost, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
    ht, decide_true, Bool.true_and, nfOr_spec, ns]
  constructor
  · rintro ⟨s, hs, h⟩
    by_cases hb : b.testBit s = true
    · exact ⟨s, hs, hb, by simpa [hb, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, ht] using h⟩
    · simp [hb] at h
  · rintro ⟨s, hs, hb, h⟩
    exact ⟨s, hs, by simpa [hb, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, ht] using h⟩
theorem nFinal_spec (b f : ℕ) : (nFinal b).testBit f = true ↔
    ∃ s < 321, b.testBit s = true ∧ lastLetter (su s) = f := by
  rw [nFinal, nfOr_spec]
  constructor
  · rintro ⟨s, hs, h⟩
    by_cases hb : b.testBit s = true
    · exact ⟨s, hs, hb, by simpa [hb, Nat.testBit_two_pow] using h⟩
    · simp [hb] at h
  · rintro ⟨s, hs, hb, h⟩
    exact ⟨s, hs, by simp [hb, Nat.testBit_two_pow, h]⟩
def nForce (a : ℕ) (f : ℕ → Bool) : Bool :=
  match a with
  | 0 => f 0
  | a+1 => f (a+1)
theorem nForce_eq (a : ℕ) (f : ℕ → Bool) : nForce a f = f a := by cases a <;> rfl
def nUpper (q : ℕ) := nForce (nPost (ub q)) fun post => nForce (nFinal (ub q)) fun final =>
  @nfAll 16 fun m => decide (dl q m < 45) && nSub (nPart post m) (ub (dl q m)) &&
    (!(final.testBit m) || fin q m)
def nLower (l : ℕ) := nForce (nPost (lb l)) fun post => nForce (nFinal (lb l)) fun final =>
  @nfAll 16 fun m => decide (lowNext l m < 155) && decide (lowClass (lowNext l m) = dl (lowClass l) m) &&
    nSub (lb (lowNext l m)) (nPart post m) && (!(fin (lowClass l) m) || final.testBit m)
theorem up0 {s : ℕ} (hs : s < 15) : (ub 0).testBit s = true := by
  have h : @nfAll 15 (fun i => (ub 0).testBit i) = true := by decide +kernel
  exact nfAll_spec.mp h s hs
theorem low0 {s : ℕ} (hs : s < 321) (h : (lb 0).testBit s = true) : s < 15 := by
  have hc : @nfAll 321 (fun i => !(lb 0).testBit i || decide (i < 15)) = true := by decide +kernel
  have hh := nfAll_spec.mp hc s hs
  simpa [h] using hh
theorem lowClass0 : lowClass 0 = 0 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nfUpper0 : @nfAll 10 (fun k => decide (45 ≤ 0 + k) || nUpper (0+k)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nfUpper10 : @nfAll 10 (fun k => decide (45 ≤ 10 + k) || nUpper (10+k)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nfUpper20 : @nfAll 10 (fun k => decide (45 ≤ 20 + k) || nUpper (20+k)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nfUpper30 : @nfAll 10 (fun k => decide (45 ≤ 30 + k) || nUpper (30+k)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nfUpper40 : @nfAll 10 (fun k => decide (45 ≤ 40 + k) || nUpper (40+k)) = true := by decide +kernel
theorem checkUpper (s : ℕ) (hs : s < 45) : nUpper s = true := by
  have hq : s / 10 < 5 := by omega
  have h : @nfAll 10 (fun k => decide (45 ≤ 10 * (s/10) + k) || nUpper (10*(s/10)+k)) = true := by
    generalize s / 10 = q at hq ⊢
    interval_cases q
    · exact nfUpper0
    · exact nfUpper10
    · exact nfUpper20
    · exact nfUpper30
    · exact nfUpper40
  have h1 := nfAll_spec.mp h (s % 10) (Nat.mod_lt _ (by decide))
  have e : 10 * (s/10) + s % 10 = s := by omega
  simpa [e, Nat.not_le_of_lt hs] using h1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nfLower0 : @nfAll 10 (fun k => decide (155 ≤ 0 + k) || nLower (0+k)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nfLower10 : @nfAll 10 (fun k => decide (155 ≤ 10 + k) || nLower (10+k)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nfLower20 : @nfAll 10 (fun k => decide (155 ≤ 20 + k) || nLower (20+k)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nfLower30 : @nfAll 10 (fun k => decide (155 ≤ 30 + k) || nLower (30+k)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nfLower40 : @nfAll 10 (fun k => decide (155 ≤ 40 + k) || nLower (40+k)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nfLower50 : @nfAll 10 (fun k => decide (155 ≤ 50 + k) || nLower (50+k)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nfLower60 : @nfAll 10 (fun k => decide (155 ≤ 60 + k) || nLower (60+k)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nfLower70 : @nfAll 10 (fun k => decide (155 ≤ 70 + k) || nLower (70+k)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nfLower80 : @nfAll 10 (fun k => decide (155 ≤ 80 + k) || nLower (80+k)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nfLower90 : @nfAll 10 (fun k => decide (155 ≤ 90 + k) || nLower (90+k)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nfLower100 : @nfAll 10 (fun k => decide (155 ≤ 100 + k) || nLower (100+k)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nfLower110 : @nfAll 10 (fun k => decide (155 ≤ 110 + k) || nLower (110+k)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nfLower120 : @nfAll 10 (fun k => decide (155 ≤ 120 + k) || nLower (120+k)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nfLower130 : @nfAll 10 (fun k => decide (155 ≤ 130 + k) || nLower (130+k)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nfLower140 : @nfAll 10 (fun k => decide (155 ≤ 140 + k) || nLower (140+k)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nfLower150 : @nfAll 10 (fun k => decide (155 ≤ 150 + k) || nLower (150+k)) = true := by decide +kernel
theorem checkLower (s : ℕ) (hs : s < 155) : nLower s = true := by
  have hq : s / 10 < 16 := by omega
  have h : @nfAll 10 (fun k => decide (155 ≤ 10 * (s/10) + k) || nLower (10*(s/10)+k)) = true := by
    generalize s / 10 = q at hq ⊢
    interval_cases q
    · exact nfLower0
    · exact nfLower10
    · exact nfLower20
    · exact nfLower30
    · exact nfLower40
    · exact nfLower50
    · exact nfLower60
    · exact nfLower70
    · exact nfLower80
    · exact nfLower90
    · exact nfLower100
    · exact nfLower110
    · exact nfLower120
    · exact nfLower130
    · exact nfLower140
    · exact nfLower150
  have h1 := nfAll_spec.mp h (s % 10) (Nat.mod_lt _ (by decide))
  have e : 10 * (s/10) + s % 10 = s := by omega
  simpa [e, Nat.not_le_of_lt hs] using h1
theorem upper_spec {q m : ℕ} (hq : q < 45) (hm : m < 16) :
    dl q m < 45 ∧ nSub (nPart (nPost (ub q)) m) (ub (dl q m)) = true ∧
    ((nFinal (ub q)).testBit m = true → fin q m = true) := by
  have chk := checkUpper q hq
  simp only [nUpper, nForce_eq] at chk
  have h := nfAll_spec.mp chk m hm
  have hb (p r : Bool) : (p = false ∨ r = true) ↔ (p = true → r = true) := by
    cases p <;> simp
  simpa [Bool.and_assoc, Bool.and_eq_true, Bool.or_eq_true, hb] using h
theorem lower_spec {l m : ℕ} (hl : l < 155) (hm : m < 16) :
    lowNext l m < 155 ∧ lowClass (lowNext l m) = dl (lowClass l) m ∧
    nSub (lb (lowNext l m)) (nPart (nPost (lb l)) m) = true ∧
    (fin (lowClass l) m = true → (nFinal (lb l)).testBit m = true) := by
  have chk := checkLower l hl
  simp only [nLower, nForce_eq] at chk
  have h := nfAll_spec.mp chk m hm
  have hb (p r : Bool) : (p = false ∨ r = true) ↔ (p = true → r = true) := by
    cases p <;> simp
  simpa [Bool.and_assoc, Bool.and_eq_true, Bool.or_eq_true, hb] using h
end OMA.S_oeis_a221022

namespace OMA.S_oeis_a221022

def Can (s : ℕ) (w : List ℕ) : Prop := ∃ rest, w = emitFrom (su s) (sc s) rest

theorem emitFrom_head (u : Fin 4 → ℕ) (c : Row) (ds : List Row) :
    emitFrom u c ds ≠ [] := by cases ds <;> simp [emitFrom]

theorem can_nil (s : ℕ) : ¬ Can s [] := by
  rintro ⟨ds, h⟩
  exact emitFrom_head _ _ _ h.symm

theorem can_last (s f : ℕ) : Can s [f] ↔ lastLetter (su s) = f := by
  constructor
  · rintro ⟨ds, h⟩
    cases ds with
    | nil => exact (List.cons.inj h).1.symm
    | cons d ds => exact False.elim (emitFrom_head _ _ _ (List.cons.inj h).2.symm)
  · intro h
    exact ⟨[], by simp [emitFrom, h]⟩

theorem realizable_relabel (u : Fin 4 → ℕ) (c : Row) (e : Fin 4 ≃ Fin 4) (w : List ℕ) :
    (∃ ds, w = emitFrom u c ds) ↔ (∃ ds, w = emitFrom u (e ∘ c) ds) := by
  constructor
  · rintro ⟨ds, rfl⟩
    exact ⟨ds.map (fun d => e ∘ d), (emitFrom_relabel e u c ds).symm⟩
  · rintro ⟨ds, rfl⟩
    refine ⟨ds.map (fun d => e.symm ∘ d), ?_⟩
    have he : e.symm ∘ (e ∘ c) = c := by funext j; simp [Function.comp_apply]
    simpa only [he] using (emitFrom_relabel e.symm u (e ∘ c) ds).symm

theorem realizable_canon (u : Fin 4 → ℕ) (c : Row) (w : List ℕ) :
    (∃ ds, w = emitFrom u c ds) ↔ (∃ ds, w = emitFrom u (symmRow c) ds) := by
  obtain ⟨e, he⟩ := canon_perm c
  rw [he]
  exact realizable_relabel u c e w

theorem can_step (s m f : ℕ) (w : List ℕ) (hs : s < 321) (hm : m < 16) :
    Can s (m :: f :: w) ↔ ∃ t < 321, (ns s m).testBit t = true ∧ Can t (f::w) := by
  constructor
  · rintro ⟨rest, hw⟩
    cases rest with
    | nil => have := (List.cons.inj hw).2; contradiction
    | cons d ds =>
      obtain ⟨head, tail⟩ := List.cons.inj hw
      let k := rcode d
      have hk : k < 256 := rcode_lt d
      have hd : cr k = d := cr_rcode d
      obtain ⟨ht, hu, hc⟩ := dst_spec s k hs hk
      rw [hd] at hu hc
      refine ⟨dst s k, ht, (ns_spec s m _ hs hm).2 ⟨k, hk, ?_, rfl⟩, ?_⟩
      · rw [hd]; exact head.symm
      · unfold Can
        rw [hu, hc, ← realizable_canon]
        exact ⟨ds, tail⟩
  · rintro ⟨t, ht, hedge, hcan⟩
    obtain ⟨k, hk, hm', rfl⟩ := (ns_spec s m t hs hm).1 hedge
    obtain ⟨_, hu, hc⟩ := dst_spec s k hs hk
    unfold Can at hcan
    rw [hu, hc, ← realizable_canon] at hcan
    obtain ⟨ds, hds⟩ := hcan
    exact ⟨cr k :: ds, by rw [emitFrom, hm', ← hds]⟩

theorem initial_can (w : List ℕ) (hw : w ≠ []) :
    (∃ L, w = emitRows L) ↔ ∃ s < 15, Can s w := by
  constructor
  · rintro ⟨L, rfl⟩
    cases L with
    | nil => exact False.elim (hw rfl)
    | cons c cs =>
      obtain ⟨s, hs, hc, hu⟩ := init_spec c
      refine ⟨s, hs, ?_⟩
      unfold Can
      rw [hu, hc, ← realizable_canon]
      exact ⟨cs, rfl⟩
  · rintro ⟨s, hs, ds, hd⟩
    exact ⟨sc s :: ds, by simpa only [emitRows, ← first_spec s hs] using hd⟩

end OMA.S_oeis_a221022

namespace OMA.S_oeis_a221022

theorem nUpperLang : ∀ (w : List ℕ) (q s : ℕ), q < 45 → s < 321 →
    (∀ m ∈ w, m < 16) → (ub q).testBit s = true → Can s w → accD q w = true
  | [], _, s, _, _, _, _, h => False.elim (can_nil s h)
  | [f], q, s, hq, hs, hv, hb, h => by
    have hf := hv f (by simp)
    have hterm := (nFinal_spec (ub q) f).2 ⟨s, hs, hb, (can_last s f).1 h⟩
    simp [accD, hf, (upper_spec hq hf).2.2 hterm]
  | m :: x :: xs, q, s, hq, hs, hv, hb, h => by
    have hm := hv m (by simp)
    obtain ⟨t, ht, edge, tail⟩ := (can_step s m x xs hs hm).1 h
    have post := (nPost_spec (ub q) m t ht).2 ⟨s, hs, hb, edge⟩
    have step := upper_spec hq hm
    have htail := nUpperLang (x :: xs) (dl q m) t step.1 ht
      (fun y hy => hv y (List.mem_cons_of_mem _ hy)) (nSub_spec step.2.1 post) tail
    simp [accD_cons2, hm, htail]

theorem nLowerLang : ∀ (w : List ℕ) (l : ℕ), l < 155 → accD (lowClass l) w = true →
    ∃ s < 321, (lb l).testBit s = true ∧ Can s w
  | [], _, _, h => by simp [accD] at h
  | [f], l, hl, h => by
    simp only [accD, Bool.and_eq_true, decide_eq_true_eq] at h
    have hterm := (lower_spec hl h.1).2.2.2 h.2
    obtain ⟨s, hs, hb, hlast⟩ := (nFinal_spec (lb l) f).1 hterm
    exact ⟨s, hs, hb, (can_last s f).2 hlast⟩
  | m :: x :: xs, l, hl, h => by
    rw [accD_cons2, Bool.and_eq_true, decide_eq_true_eq] at h
    have step := lower_spec hl h.1
    obtain ⟨t, ht, hbit, tail⟩ := nLowerLang (x :: xs) (lowNext l m) step.1 (step.2.1 ▸ h.2)
    obtain ⟨s, hs, hb, edge⟩ := (nPost_spec (lb l) m t ht).1 (nSub_spec step.2.2.1 hbit)
    exact ⟨s, hs, hb, (can_step s m x xs hs h.1).2 ⟨t, ht, edge, tail⟩⟩

theorem lang (n : ℕ) (hn : 0 < n) (w : List ℕ) :
    (∃ rows : List Row, rows.length = n ∧ w = emitRows rows) ↔
      (w.length = n ∧ accD 0 w = true) := by
  constructor
  · rintro ⟨rows, hl, rfl⟩
    have hw : (emitRows rows).length = n := (emitRows_length _).trans hl
    have hne : emitRows rows ≠ [] := by intro h; simp [h] at hw; omega
    obtain ⟨s, hs, hc⟩ := (initial_can _ hne).1 ⟨rows, rfl⟩
    exact ⟨hw, nUpperLang _ 0 s (by decide) (by omega) (emitRows_lt rows) (up0 hs) hc⟩
  · rintro ⟨hl, h⟩
    have hne := (accD_valid w 0 h).1
    obtain ⟨s, hs, hbit, hc⟩ := nLowerLang w 0 (by decide) (lowClass0 ▸ h)
    obtain ⟨L, rfl⟩ := (initial_can w hne).2 ⟨s, low0 hs hbit, hc⟩
    exact ⟨L, (emitRows_length _).symm.trans hl, rfl⟩

end OMA.S_oeis_a221022

namespace OMA.S_oeis_a221022

def W : ℕ → ℕ → Finset (List ℕ)
  | 0, q => ((Finset.range 16).filter (fun f => fin q f = true)).image (fun f => [f])
  | L + 1, q => (Finset.range 16).biUnion fun m => (W L (dl q m)).image (fun w => m :: w)

def R : ℕ → ℕ → ℕ
  | 0, q => ((Finset.range 16).filter (fun f => ¬ fin q f = true)).card
  | L + 1, q => ∑ m ∈ Finset.range 16, R L (dl q m)

theorem mem_W : ∀ (L q : ℕ) (w : List ℕ), w ∈ W L q ↔ (w.length = L + 1 ∧ accD q w = true)
  | 0, q, w => by
      simp only [W, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨f, ⟨hf, hfin⟩, rfl⟩
        simp [accD, hf, hfin]
      · rintro ⟨hl, ha⟩
        obtain ⟨f, rfl⟩ := List.length_eq_one_iff.1 hl
        simp only [accD, Bool.and_eq_true, decide_eq_true_eq] at ha
        exact ⟨f, ha, rfl⟩
  | L + 1, q, w => by
      simp only [W, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨m, hm, w', hw', rfl⟩
        obtain ⟨hl, ha⟩ := (mem_W L (dl q m) w').1 hw'
        cases w' with
        | nil => simp at hl
        | cons x w'' =>
          refine ⟨by simp [hl], ?_⟩
          rw [accD_cons2]
          simp [hm, ha]
      · rintro ⟨hl, ha⟩
        match w, hl, ha with
        | [], hl, _ => simp at hl
        | [f], hl, _ => simp at hl
        | m :: x :: w'', hl, ha =>
          rw [accD_cons2, Bool.and_eq_true, decide_eq_true_eq] at ha
          exact ⟨m, ha.1, x :: w'', (mem_W L (dl q m) _).2 ⟨by simpa using hl, ha.2⟩, rfl⟩

theorem card_W : ∀ (L q : ℕ), (W L q).card + R L q = 16 ^ (L + 1)
  | 0, q => by
      simp only [W, R]
      rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h),
        Finset.card_filter_add_card_filter_not]
      simp
  | L + 1, q => by
      simp only [W, R]
      rw [Finset.card_biUnion, ← Finset.sum_add_distrib]
      · have h : ∀ m ∈ Finset.range 16,
            ((W L (dl q m)).image (fun w => m :: w)).card + R L (dl q m) = 16 ^ (L + 1) :=
          fun m _ => by
            rw [Finset.card_image_of_injective _ (List.cons_injective)]
            exact card_W L (dl q m)
        rw [Finset.sum_congr rfl h]
        simp
        ring
      · intro a _ b _ hab
        rw [Function.onFun, Finset.disjoint_left]
        intro w h1 h2
        simp only [Finset.mem_image] at h1 h2
        obtain ⟨w1, -, rfl⟩ := h1
        obtain ⟨w2, -, h⟩ := h2
        exact hab (List.cons.inj h).1.symm



end OMA.S_oeis_a221022

namespace OMA.S_oeis_a221022

def missingCounts : ℕ := 0x00000000000000000000000000000000000000000000012001200240000000000240000000000000000001200120024002400240024002400240000002d00360012002d003600240012002d00360012002d00360024001200a2000000000000000000000000000000000000000000000004800480090000000000090000000000000000000480048009000900090009000900090000000b400d8004800b400d80090004800b400d8004800b400d800900048026e00000000000000000000000000000000000000000000001300110026000000000022000000000000000000130011002600220026002200260022000000300037001e002f003300280014002b002e001900230027001c000e0058000100030001000400030001000100040002000400020004000300060003000200040004000300010003000400030006000500080006000800060000000800080004000700080004000300060006000300050005000400030008

def valC (j q : ℕ) : ℕ := (missingCounts >>> (16 * (45 * j + q))) % 65536

def sumC (g : ℕ → ℕ) : ℕ := ((List.range 16).map g).sum

def validC : Bool :=
  ((List.range 45).all fun q => (List.range 16).all fun m => decide (dl q m < 45)) &&
  ((List.range 45).all fun q => R 0 q == valC 0 q) &&
  ((List.range 3).all fun j => (List.range 45).all fun q => sumC (fun m => valC j (dl q m)) == valC (j+1) q) &&
  ((List.range 45).all fun q => sumC (fun m => valC 3 (dl q m)) == 4 * valC 3 q)

set_option maxRecDepth 65536 in
theorem validC_true : validC = true := by decide +kernel

theorem valC_start : valC 0 0 = 8 ∧ valC 1 0 = 88 ∧ valC 2 0 = 622 ∧ valC 3 0 = 2592 := by decide +kernel

end OMA.S_oeis_a221022

namespace OMA.S_oeis_a221022

theorem allC {n : ℕ} {p : ℕ → Bool} :
    (List.range n).all p = true ↔ ∀ i, i < n → p i = true := by
  simp [List.all_eq_true]

theorem sumC_spec (g : ℕ → ℕ) : ∑ m ∈ Finset.range 16, g m = sumC g := by
  simp [sumC, Finset.sum_range_succ, List.range_succ]
  ring

theorem counts_checked :
    (∀ q < 45, ∀ m < 16, dl q m < 45) ∧
    (∀ q < 45, R 0 q = valC 0 q) ∧
    (∀ j < 3, ∀ q < 45, sumC (fun m => valC j (dl q m)) = valC (j+1) q) ∧
    (∀ q < 45, sumC (fun m => valC 3 (dl q m)) = 4 * valC 3 q) := by
  have h := validC_true
  simp only [validC, Bool.and_eq_true, allC, decide_eq_true_eq, beq_iff_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem miss_small (j : ℕ) (hj : j ≤ 3) (q : ℕ) (hq : q < 45) :
    R j q = valC j q := by
  induction j generalizing q with
  | zero => exact counts_checked.2.1 _ hq
  | succ j ih =>
    change ∑ m ∈ Finset.range 16, R j (dl q m) = _
    rw [Finset.sum_congr rfl (fun m hm => ih (by omega) _ (counts_checked.1 q hq m (Finset.mem_range.1 hm))), sumC_spec]
    exact counts_checked.2.2.1 _ (by omega) _ hq

theorem miss_large (j q : ℕ) (hq : q < 45) :
    R (j + 3) q = 4 ^ j * valC 3 q := by
  induction j generalizing q with
  | zero => simpa using miss_small 3 (by decide) q hq
  | succ j ih =>
    change ∑ m ∈ Finset.range 16, R (j+3) (dl q m) = _
    rw [Finset.sum_congr rfl (fun m hm => ih _ (counts_checked.1 q hq m (Finset.mem_range.1 hm))),
      ← Finset.mul_sum, sumC_spec, counts_checked.2.2.2 q hq, pow_succ]
    ring

theorem automaton_counts
    (h : ∀ n : ℕ, 0 < n → a n = (W (n-1) 0).card) :
    (a 1 = 8 ∧ a 2 = 168 ∧ a 3 = 3474) ∧
    ∀ n : ℕ, 3 < n → (a n : ℤ) = 16 ^ n - 81 * 2 ^ (2*n - 3) := by
  have hc (n : ℕ) (hn : 0 < n) : a n + R (n-1) 0 = 16^n := by
    rw [h n hn, card_W, Nat.sub_add_cancel hn]
  obtain ⟨h0,h1,h2,h3⟩ := valC_start
  constructor
  · have p := hc 1 (by decide)
    have q := hc 2 (by decide)
    have r := hc 3 (by decide)
    rw [miss_small 0 (by decide) 0 (by decide), h0] at p
    rw [miss_small 1 (by decide) 0 (by decide), h1] at q
    rw [miss_small 2 (by decide) 0 (by decide), h2] at r
    omega
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n-4, by omega⟩
    have p := hc (k+4) (by omega)
    rw [show k+4-1=k+3 by omega, miss_large k 0 (by decide), h3] at p
    have p' : (a (k+4) : ℤ) + 4^k * 2592 = 16^(k+4) := by exact_mod_cast p
    have base : (2 : ℤ) ^ (2*(k+4)-3) = 4^k * 32 := by
      rw [show 2*(k+4)-3 = 2*k + 5 by omega, pow_add, pow_mul] <;> norm_num
    rw [base]
    linarith

end OMA.S_oeis_a221022

namespace A221022Certificate

open OMA.S_oeis_a221022 PowerSeries

theorem series_of_counts (h1 : a 1 = 8) (h2 : a 2 = 168) (h3 : a 3 = 3474)
    (hc : ∀ n : ℕ, 3 < n → (a n : ℤ) = 16 ^ n - 81 * 2 ^ (2 * n - 3)) :
    A * ((1 - 4 * X) * (1 - 16 * X)) =
      2 * X * (4 + 4 * X + 313 * X ^ 2 + 2108 * X ^ 3 + 832 * X ^ 4) := by
  have hq (n : ℕ) (hn : 3 < n) :
      (a n : ℚ) = 16 ^ n - 81 * 2 ^ (2 * n - 3) := by exact_mod_cast hc n hn
  have h4 := hq 4 (by decide)
  have h5 := hq 5 (by decide)
  have hrec (k : ℕ) : (a (k + 6) : ℚ) - 20 * a (k + 5) + 64 * a (k + 4) = 0 := by
    rw [hq _ (by omega), hq _ (by omega), hq _ (by omega),
      show 2 * (k + 6) - 3 = 2 * k + 9 by omega,
      show 2 * (k + 5) - 3 = 2 * k + 7 by omega,
      show 2 * (k + 4) - 3 = 2 * k + 5 by omega]
    simp only [pow_add]
    ring
  let x := (PowerSeries.X : PowerSeries ℚ)
  let c := (PowerSeries.C : ℚ →+* PowerSeries ℚ)
  change A * ((1 - 4*x) * (1 - 16*x)) = 2*x*(4+4*x+313*x^2+2108*x^3+832*x^4)
  have hd : A * ((1 - 4*x) * (1 - 16*x)) =
      A - c 20 * (A*x^1) + c 64 * (A*x^2) := by simp only [c, map_ofNat]; ring
  have hn : 2*x*(4+4*x+313*x^2+2108*x^3+832*x^4) =
      c 8*x^1 + c 8*x^2 + c 626*x^3 + c 4216*x^4 + c 1664*x^5 := by
    simp only [c, map_ofNat]
    ring
  rw [hd, hn]
  apply PowerSeries.ext
  intro n
  simp only [A, x, c, map_add, map_sub, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mk, PowerSeries.coeff_C]
  by_cases h : n < 6
  · interval_cases n <;> norm_num [h1, h2, h3] at h4 h5 ⊢ <;> linarith
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 6 := ⟨n - 6, by omega⟩
    simp (disch := omega) only [if_pos, if_neg]
    rw [show k+6-1 = k+5 by omega, show k+6-2 = k+4 by omega]
    linarith [hrec k]

end A221022Certificate

theorem OMA.solution : type_of% @OMA.S_oeis_a221022.main := by
  obtain ⟨⟨h1,h2,h3⟩,hc⟩ := OMA.S_oeis_a221022.automaton_counts (by
    intro n hn
    apply OMA.S_oeis_a221022.a_card_of_lang
    intro w
    rw [OMA.S_oeis_a221022.mem_W, Nat.sub_add_cancel hn, OMA.S_oeis_a221022.lang n hn])
  exact ⟨A221022Certificate.series_of_counts h1 h2 h3 hc, hc⟩
