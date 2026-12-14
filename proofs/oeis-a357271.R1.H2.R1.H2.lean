import OMAReductions.R_oeis_a357271_R1_H2_R1
import Mathlib

-- First Lean proof by @fullstackzach, Left to Solve PR #90496.

-- Step oeis-a357271.R1.H2.R1.H2: instances of orders 10, 12 and 16 with exactly 1000, 6472 and
-- 195472 stable matchings.
-- Witnesses (ranks from 0): the Latin instances of the dihedral groups D5 and D6 for suitable orders
-- of the group elements (man m gives rank r to woman m * g_r, she gives him rank n - 1 - r), and the
-- Latin instance of C2^4 (man m gives woman w the rank m xor w, she gives him 15 - (m xor w)).
-- Method: a forward-checking backtracking counter over bitmasks (cnt) is proved correct once for all
-- orders: from an assignment of the first k men it counts exactly the stable completions, given
-- a table A whose masks list, for man i matched to woman w and a later man l, the women compatible with
-- that choice (checked against the rank tables by decide). The search tree is split into subtrees;
-- each subtree count is evaluated by the kernel in its own declaration, and tot_sound adds them up.
-- Subtree facts are stated with def rather than theorem so that the kernel work of each is released
-- before the next one starts.


namespace OMAa357H2

open OMA.S_oeis_a357271

/-! Kernel-side counter: forward-checking backtracking over bitmasks. -/

noncomputable def zipW : List ℕ → List ℕ → List ℕ :=
  fun l => List.rec (motive := fun _ => List ℕ → List ℕ) (fun _ => [])
    (fun a _ ih r => List.casesOn (motive := fun _ => List ℕ) r [] (fun b rr => Nat.land a b :: ih rr)) l

noncomputable def allNZ : List ℕ → Bool :=
  fun l => List.rec (motive := fun _ => Bool) true (fun a _ ih => cond (Nat.beq a 0) false ih) l

noncomputable def step (cntAs : List ℕ → ℕ) (m : ℕ) (ms : List ℕ) : List (List ℕ) → ℕ → ℕ :=
  fun rs => List.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun r _ ih w => Nat.add
      (cond (Nat.beq (Nat.land 1 (Nat.shiftRight m w)) 1)
        (cond (allNZ (zipW ms r)) (cntAs (zipW ms r)) 0) 0) (ih (Nat.succ w))) rs

noncomputable def cnt : List (List (List ℕ)) → List ℕ → ℕ :=
  fun A => List.rec (motive := fun _ => List ℕ → ℕ) (fun _ => 1)
    (fun Ak _ ih ms => List.casesOn (motive := fun _ => ℕ) ms 0 (fun m ms' => step ih m ms' Ak 0)) A

lemma zipW_cons (a b : ℕ) (as bs : List ℕ) : zipW (a :: as) (b :: bs) = Nat.land a b :: zipW as bs := rfl

lemma zipW_length : ∀ (a b : List ℕ), (zipW a b).length = min a.length b.length
  | [], _ => by simp [zipW]
  | _ :: _, [] => by simp [zipW]
  | a :: as, b :: bs => by rw [zipW_cons]; simp [zipW_length as bs, Nat.succ_min_succ]

lemma zipW_getD : ∀ (a b : List ℕ) (t : ℕ), t < a.length → t < b.length →
    (zipW a b).getD t 0 = Nat.land (a.getD t 0) (b.getD t 0)
  | [], _, _, h, _ => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | a :: as, b :: bs, 0, _, _ => by rw [zipW_cons]; simp
  | a :: as, b :: bs, t + 1, h1, h2 => by
    rw [zipW_cons]
    simp only [List.getD_cons_succ]
    exact zipW_getD as bs t (by simpa using h1) (by simpa using h2)

lemma allNZ_cons (a : ℕ) (l : List ℕ) : allNZ (a :: l) = cond (Nat.beq a 0) false (allNZ l) := rfl

lemma allNZ_false : ∀ (l : List ℕ), allNZ l = false → ∃ t < l.length, l.getD t 0 = 0
  | [], h => by simp [allNZ] at h
  | a :: l, h => by
    rw [allNZ_cons] at h
    by_cases ha : a = 0
    · exact ⟨0, by simp, by simp [ha]⟩
    · have : Nat.beq a 0 = false := by
        cases h : Nat.beq a 0 with
        | false => rfl
        | true => exact absurd (Nat.eq_of_beq_eq_true h) ha
      rw [this] at h
      obtain ⟨t, ht, h0⟩ := allNZ_false l h
      exact ⟨t + 1, by simpa using ht, by simpa using h0⟩

lemma bit_eq (m w : ℕ) : Nat.beq (Nat.land 1 (Nat.shiftRight m w)) 1 = m.testBit w := by
  have h1 : Nat.land 1 (Nat.shiftRight m w) = (m >>> w) % 2 := Nat.one_and_eq_mod_two _
  rw [h1]
  unfold Nat.testBit
  rw [Nat.one_and_eq_mod_two]
  rcases Nat.mod_two_eq_zero_or_one (m >>> w) with h | h <;> rw [h] <;> rfl

lemma step_cons (c : List ℕ → ℕ) (m : ℕ) (ms : List ℕ) (r : List ℕ) (rs : List (List ℕ)) (w : ℕ) :
    step c m ms (r :: rs) w =
      (cond (Nat.beq (Nat.land 1 (Nat.shiftRight m w)) 1)
        (cond (allNZ (zipW ms r)) (c (zipW ms r)) 0) 0) + step c m ms rs (w + 1) := rfl

lemma step_eq (c : List ℕ → ℕ) (m : ℕ) (ms : List ℕ) :
    ∀ (rs : List (List ℕ)) (w0 : ℕ), step c m ms rs w0 = ∑ i ∈ Finset.range rs.length,
      cond (m.testBit (w0 + i)) (cond (allNZ (zipW ms (rs.getD i []))) (c (zipW ms (rs.getD i []))) 0) 0
  | [], _ => rfl
  | r :: rs, w0 => by
    rw [step_cons, step_eq c m ms rs (w0 + 1), List.length_cons, Finset.sum_range_succ', bit_eq]
    simp only [List.getD_cons_succ, List.getD_cons_zero, Nat.add_zero]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [show w0 + 1 + i = w0 + (i + 1) by ring]

lemma cnt_nil (ms : List ℕ) : cnt [] ms = 1 := rfl

lemma cnt_cons (Ak : List (List ℕ)) (As : List (List (List ℕ))) (m : ℕ) (ms : List ℕ) :
    cnt (Ak :: As) (m :: ms) = step (cnt As) m ms Ak 0 := rfl

/-! The specification. -/

def nth : List ℕ → ℕ → ℕ
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: l, k + 1 => nth l k

def nthL : List (List ℕ) → ℕ → List ℕ
  | [], _ => []
  | a :: _, 0 => a
  | _ :: l, k + 1 => nthL l k

def R (T : List (List ℕ)) (i w : ℕ) : ℕ := nth (nthL T i) w

def Cb (MR WR : List (List ℕ)) (i w j v : ℕ) : Bool :=
  !(Nat.beq w v) && !(Nat.blt (R MR i v) (R MR i w) && Nat.blt (R WR v i) (R WR v j)) &&
    !(Nat.blt (R MR j w) (R MR j v) && Nat.blt (R WR w j) (R WR w i))

def C (MR WR : List (List ℕ)) (i w j v : ℕ) : Prop :=
  w ≠ v ∧ ¬(R MR i v < R MR i w ∧ R WR v i < R WR v j) ∧ ¬(R MR j w < R MR j v ∧ R WR w j < R WR w i)

lemma Cb_iff (MR WR : List (List ℕ)) (i w j v : ℕ) : Cb MR WR i w j v = true ↔ C MR WR i w j v := by
  have hb : ∀ a b : ℕ, Nat.blt a b = decide (a < b) := by
    intro a b; rw [Bool.eq_iff_iff, Nat.blt_eq, decide_eq_true_iff]
  have he : ∀ a b : ℕ, Nat.beq a b = decide (a = b) := by
    intro a b; rw [Bool.eq_iff_iff, Nat.beq_eq, decide_eq_true_iff]
  unfold Cb C
  simp only [hb, he]
  by_cases h1 : w = v <;> by_cases h2 : R MR i v < R MR i w <;> by_cases h3 : R WR v i < R WR v j <;>
    by_cases h4 : R MR j w < R MR j v <;> by_cases h5 : R WR w j < R WR w i <;> simp [h1, h2, h3, h4, h5]

instance (MR WR : List (List ℕ)) (i w j v : ℕ) : Decidable (C MR WR i w j v) :=
  decidable_of_iff _ (Cb_iff MR WR i w j v)

def okAux (MR WR : List (List ℕ)) (k w : ℕ) : List ℕ → ℕ → Bool
  | [], _ => true
  | a :: l, j => Cb MR WR j a k w && okAux MR WR k w l (j + 1)

lemma okAux_iff (MR WR : List (List ℕ)) (k w : ℕ) : ∀ (l : List ℕ) (j : ℕ),
    okAux MR WR k w l j = true ↔ ∀ t < l.length, C MR WR (j + t) (l.getD t 0) k w
  | [], j => by simp [okAux]
  | a :: l, j => by
    rw [okAux, Bool.and_eq_true, Cb_iff, okAux_iff MR WR k w l (j + 1)]
    constructor
    · rintro ⟨h0, h1⟩ t ht
      rcases t with _ | t
      · simpa using h0
      · have := h1 t (by simpa using ht)
        rw [show j + 1 + t = j + (t + 1) by ring] at this
        simpa using this
    · intro h
      refine ⟨by simpa using h 0 (by simp), fun t ht => ?_⟩
      have := h (t + 1) (by simpa using ht)
      rw [show j + (t + 1) = j + 1 + t by ring] at this
      simpa using this

section
variable (n : ℕ) (MR WR : List (List ℕ)) (A : List (List (List ℕ)))

def AllC (f : Fin n → Fin n) : Prop :=
  ∀ i j : Fin n, i.val < j.val → C MR WR i (f i) j (f j)

noncomputable def S (p : List ℕ) : Finset (Fin n → Fin n) := by
  classical
  exact Finset.univ.filter
    (fun f => (∀ j : Fin n, j.val < p.length → (f j).val = p.getD j 0) ∧ AllC n MR WR f)

def PCL (p : List ℕ) : Prop :=
  ∀ j < p.length, ∀ i < j, C MR WR i (p.getD i 0) j (p.getD j 0)

def Bd (p : List ℕ) : Prop := ∀ j < p.length, p.getD j 0 < n

variable {n MR WR A}

lemma mem_S {p : List ℕ} {f : Fin n → Fin n} : f ∈ S n MR WR p ↔
    (∀ j : Fin n, j.val < p.length → (f j).val = p.getD j 0) ∧ AllC n MR WR f := by
  unfold S
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

lemma getD_append_last (p : List ℕ) (w : ℕ) : (p ++ [w]).getD p.length 0 = w := by
  simp

lemma getD_append_lt (p : List ℕ) (w : ℕ) {j : ℕ} (hj : j < p.length) :
    (p ++ [w]).getD j 0 = p.getD j 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hj]

lemma PCL_append {p : List ℕ} {w : ℕ} (hpc : PCL MR WR p)
    (hcomp : ∀ j < p.length, C MR WR j (p.getD j 0) p.length w) : PCL MR WR (p ++ [w]) := by
  intro j hj i hij
  rw [List.length_append, List.length_singleton] at hj
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
  · rw [getD_append_lt p w hj, getD_append_lt p w (by omega)]; exact hpc j hj i hij
  · subst hj; rw [getD_append_last, getD_append_lt p w hij]; exact hcomp i hij

lemma Bd_append {p : List ℕ} {w : ℕ} (hb : Bd n p) (hw : w < n) : Bd n (p ++ [w]) := by
  intro j hj
  rw [List.length_append, List.length_singleton] at hj
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
  · rw [getD_append_lt p w hj]; exact hb j hj
  · subst hj; rw [getD_append_last]; exact hw

lemma S_fiber {p : List ℕ} (hk : p.length < n) (w : ℕ) :
    (S n MR WR p).filter (fun f => (f ⟨p.length, hk⟩).val = w) = S n MR WR (p ++ [w]) := by
  ext f
  rw [Finset.mem_filter, mem_S, mem_S]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨fun j hj => ?_, h2⟩
    rw [List.length_append, List.length_singleton] at hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
    · rw [getD_append_lt p w hj]; exact h1 j hj
    · have : j = ⟨p.length, hk⟩ := Fin.ext hj
      rw [this, h3, getD_append_last]
  · rintro ⟨h1, h2⟩
    refine ⟨⟨fun j hj => ?_, h2⟩, ?_⟩
    · rw [← getD_append_lt p w hj]
      exact h1 j (by rw [List.length_append, List.length_singleton]; omega)
    · have := h1 ⟨p.length, hk⟩ (by simp)
      rw [this, getD_append_last]

lemma card_S_split {p : List ℕ} (hk : p.length < n) :
    (S n MR WR p).card = ∑ w ∈ Finset.range n, (S n MR WR (p ++ [w])).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun f => (f ⟨p.length, hk⟩).val) (t := Finset.range n)
    (fun f _ => Finset.mem_range.mpr (f _).isLt)]
  apply Finset.sum_congr rfl
  intro w _
  rw [S_fiber hk w]

lemma S_empty {p : List ℕ} (hlen : p.length ≤ n) {i j : ℕ} (hij : i < j) (hj : j < p.length)
    (hc : ¬ C MR WR i (p.getD i 0) j (p.getD j 0)) : (S n MR WR p).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro f hf
  rw [mem_S] at hf
  have hi' : i < n := by omega
  have hj' : j < n := by omega
  have := hf.2 ⟨i, hi'⟩ ⟨j, hj'⟩ hij
  rw [hf.1 ⟨i, hi'⟩ (by simp; omega), hf.1 ⟨j, hj'⟩ hj] at this
  exact hc this

lemma card_S_full {p : List ℕ} (hlen : p.length = n) (hpc : PCL MR WR p) (hb : Bd n p) :
    (S n MR WR p).card = 1 := by
  rw [Finset.card_eq_one]
  refine ⟨fun j => ⟨p.getD j 0, hb j (by omega)⟩, ?_⟩
  ext f
  rw [mem_S, Finset.mem_singleton]
  constructor
  · rintro ⟨h1, _⟩
    funext j
    exact Fin.ext (h1 j (by omega))
  · rintro rfl
    exact ⟨fun j _ => rfl, fun i j hij => hpc j (by omega) i hij⟩

/-! Masks of the forward-checking search. -/

noncomputable def msAux (A : List (List (List ℕ))) : List ℕ → ℕ → List ℕ → List ℕ
  | ms, _, [] => ms
  | ms, k, w :: rest => msAux A (zipW ms.tail ((A.getD k []).getD w [])) (k + 1) rest

variable (n A) in
noncomputable def msOf (p : List ℕ) : List ℕ := msAux A (List.replicate n (2 ^ n - 1)) 0 p

lemma msAux_append (w : ℕ) : ∀ (p ms : List ℕ) (k : ℕ),
    msAux A ms k (p ++ [w]) = zipW (msAux A ms k p).tail ((A.getD (k + p.length) []).getD w [])
  | [], ms, k => by simp [msAux]
  | a :: p, ms, k => by
    simp only [List.cons_append, msAux]
    rw [msAux_append w p]
    simp only [List.length_cons]
    congr 3
    ring

variable (n MR WR A) in
/-- Correctness of the mask table. -/
def TA : Prop :=
  A.length = n ∧ ∀ i < n, (A.getD i []).length = n ∧ ∀ w < n,
    ((A.getD i []).getD w []).length = n - 1 - i ∧ ∀ t < n - 1 - i,
      ((A.getD i []).getD w []).getD t 0 < 2 ^ n ∧
      ∀ v < n, (((A.getD i []).getD w []).getD t 0).testBit v = decide (C MR WR i w (i + 1 + t) v)

lemma TA_bit (hA : TA n MR WR A) {i w t : ℕ} (hi : i < n) (hw : w < n) (ht : t < n - 1 - i) (v : ℕ) :
    (((A.getD i []).getD w []).getD t 0).testBit v = true ↔ (v < n ∧ C MR WR i w (i + 1 + t) v) := by
  obtain ⟨h1, h2⟩ := (((hA.2 i hi).2 w hw).2 t ht)
  by_cases hv : v < n
  · rw [h2 v hv]; simp [hv]
  · have : (((A.getD i []).getD w []).getD t 0).testBit v = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) (by omega)))
    rw [this]; simp [hv]

lemma msOf_inv (hA : TA n MR WR A) : ∀ (p : List ℕ), p.length ≤ n → Bd n p →
    (msOf n A p).length = n - p.length ∧ ∀ t < n - p.length, ∀ v,
      ((msOf n A p).getD t 0).testBit v = true ↔
        (v < n ∧ ∀ j < p.length, C MR WR j (p.getD j 0) (p.length + t) v) := by
  intro p
  induction p using List.reverseRecOn with
  | nil =>
    intro _ _
    refine ⟨by simp [msOf, msAux], fun t ht v => ?_⟩
    simp only [msOf, msAux, List.length_nil, Nat.sub_zero] at ht ⊢
    rw [List.getD_eq_getElem _ _ (by simpa using ht), List.getElem_replicate, Nat.testBit_two_pow_sub_one]
    simp
  | append_singleton p w ih =>
    intro hlen hb
    rw [List.length_append, List.length_singleton] at hlen
    have hbp : Bd n p := fun j hj => by
      have := hb j (by rw [List.length_append, List.length_singleton]; omega)
      rwa [getD_append_lt p w hj] at this
    have hw : w < n := by
      have := hb p.length (by simp)
      rwa [getD_append_last] at this
    obtain ⟨ihl, ihb⟩ := ih (by omega) hbp
    have hm : msOf n A (p ++ [w]) = zipW (msOf n A p).tail ((A.getD p.length []).getD w []) := by
      unfold msOf; rw [msAux_append]; simp
    have hrow : ((A.getD p.length []).getD w []).length = n - 1 - p.length :=
      ((hA.2 p.length (by omega)).2 w hw).1
    have htl : (msOf n A p).tail.length = n - p.length - 1 := by rw [List.length_tail, ihl]
    rw [hm, List.length_append, List.length_singleton]
    refine ⟨by rw [zipW_length, htl, hrow]; omega, fun t ht v => ?_⟩
    rw [zipW_getD _ _ t (by rw [htl]; omega) (by rw [hrow]; omega),
      show ∀ a b : ℕ, Nat.land a b = a &&& b from fun _ _ => rfl, Nat.testBit_and,
      Bool.and_eq_true, List.getD_eq_getElem?_getD, List.getElem?_tail, ← List.getD_eq_getElem?_getD,
      ihb (t + 1) (by omega) v, TA_bit hA (by omega) hw (by omega) v]
    constructor
    · rintro ⟨⟨hv, hj⟩, -, hc⟩
      refine ⟨hv, fun j hj' => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with hj' | hj'
      · rw [getD_append_lt p w hj']
        have := hj j hj'
        rwa [show p.length + (t + 1) = p.length + 1 + t by ring] at this
      · subst hj'; rw [getD_append_last]; exact hc
    · rintro ⟨hv, hj⟩
      refine ⟨⟨hv, fun j hj' => ?_⟩, hv, ?_⟩
      · have := hj j (by omega)
        rw [getD_append_lt p w hj'] at this
        rwa [show p.length + (t + 1) = p.length + 1 + t by ring]
      · have := hj p.length (by omega)
        rwa [getD_append_last] at this

theorem cnt_msOf (hA : TA n MR WR A) : ∀ (d : ℕ) (p : List ℕ), n - p.length = d → p.length ≤ n →
    PCL MR WR p → Bd n p → cnt (A.drop p.length) (msOf n A p) = (S n MR WR p).card := by
  intro d
  induction d with
  | zero =>
    intro p hd hlen hpc hb
    have hl : p.length = n := by omega
    rw [card_S_full hl hpc hb, hl, List.drop_eq_nil_of_le (by rw [hA.1])]
    rfl
  | succ d ih =>
    intro p hd hlen hpc hb
    have hk : p.length < n := by omega
    obtain ⟨hml, hmb⟩ := msOf_inv hA p hlen hb
    have hAk : A.drop p.length = A.getD p.length [] :: A.drop (p.length + 1) := by
      rw [List.getD_eq_getElem _ _ (by rw [hA.1]; exact hk)]
      exact List.drop_eq_getElem_cons (by rw [hA.1]; exact hk)
    obtain ⟨m, ms, hms⟩ : ∃ m ms, msOf n A p = m :: ms := by
      cases h : msOf n A p with
      | nil => rw [h] at hml; simp at hml; omega
      | cons m ms => exact ⟨m, ms, rfl⟩
    rw [hAk, hms, cnt_cons, step_eq, (hA.2 p.length hk).1, card_S_split hk]
    apply Finset.sum_congr rfl
    intro w hw
    rw [Finset.mem_range] at hw
    simp only [Nat.zero_add]
    have hmsw : msOf n A (p ++ [w]) = zipW ms ((A.getD p.length []).getD w []) := by
      unfold msOf; rw [msAux_append]; simp only [Nat.zero_add]; unfold msOf at hms; rw [hms]; rfl
    have hbit := hmb 0 (by omega) w
    rw [hms] at hbit
    simp only [List.getD_cons_zero, Nat.add_zero] at hbit
    by_cases hmw : m.testBit w = true
    · rw [hmw]
      obtain ⟨-, hcomp⟩ := hbit.mp hmw
      have hpc' : PCL MR WR (p ++ [w]) := PCL_append hpc hcomp
      have hb' : Bd n (p ++ [w]) := Bd_append hb hw
      have hlen' : (p ++ [w]).length = p.length + 1 := by simp
      cases hz : allNZ (zipW ms ((A.getD p.length []).getD w [])) with
      | true =>
        simp only [cond_true]
        have := ih (p ++ [w]) (by rw [hlen']; omega) (by rw [hlen']; omega) hpc' hb'
        rw [hlen', hmsw] at this
        exact this
      | false =>
        simp only [cond_true, cond_false]
        obtain ⟨t, ht, h0⟩ := allNZ_false _ hz
        rw [← hmsw] at ht h0
        obtain ⟨hml', hmb'⟩ := msOf_inv hA (p ++ [w]) (by rw [hlen']; omega) hb'
        symm
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro f hf
        rw [mem_S] at hf
        have hl2 : (p ++ [w]).length + t < n := by rw [hml'] at ht; omega
        have hv := (hmb' t (by rw [hml'] at ht; exact ht) (f ⟨_, hl2⟩)).mpr ⟨(f _).isLt, fun j hj => by
          have := hf.2 ⟨j, by omega⟩ ⟨_, hl2⟩ (by simp; omega)
          rwa [hf.1 ⟨j, by omega⟩ hj] at this⟩
        rw [h0] at hv
        simp at hv
    · have hmf : m.testBit w = false := by simpa using hmw
      rw [hmf]
      simp only [cond_false]
      have hnot : ¬ ∀ j < p.length, C MR WR j (p.getD j 0) p.length w := fun h =>
        hmw (hbit.mpr ⟨hw, h⟩)
      push Not at hnot
      obtain ⟨j, hj, hc⟩ := hnot
      symm
      apply S_empty (i := j) (j := p.length) (by simp; omega) hj (by simp)
      rw [getD_append_last, getD_append_lt p w hj]
      exact hc

lemma leaf (hA : TA n MR WR A) (p : List ℕ) (c : ℕ) (hlen : p.length ≤ n) (hpc : PCL MR WR p)
    (hb : Bd n p) (h : cnt (A.drop p.length) (msOf n A p) = c) : (S n MR WR p).card = c := by
  rw [← cnt_msOf hA _ p rfl hlen hpc hb, h]

/-- Validate a branch's side conditions and count with a single reflected certificate. -/
lemma certifiedLeaf (hA : TA n MR WR A) (p : List ℕ) (c : ℕ)
    (h : p.length ≤ n ∧ PCL MR WR p ∧ Bd n p ∧ cnt (A.drop p.length) (msOf n A p) = c) :
    (S n MR WR p).card = c := leaf hA p c h.1 h.2.1 h.2.2.1 h.2.2.2

/-! Combining the leaves of a split search tree. -/

def leq : List ℕ → List ℕ → Bool
  | [], [] => true
  | a :: l, b :: m => cond (Nat.beq a b) (leq l m) false
  | _, _ => false

lemma leq_eq : ∀ (a b : List ℕ), leq a b = true → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [leq] at h
  | _ :: _, [], h => by simp [leq] at h
  | a :: l, b :: m, h => by
    unfold leq at h
    cases hab : Nat.beq a b with
    | false => rw [hab] at h; simp at h
    | true => rw [hab] at h; rw [Nat.eq_of_beq_eq_true hab, leq_eq l m h]

variable (MR WR) in
/-- Children `w, w + 1, ..., w + m - 1` of the prefix `p`, threading the list of leaves. -/
def kids (rec : List ℕ → List (List ℕ × ℕ) → ℕ × List (List ℕ × ℕ)) (p : List ℕ) :
    ℕ → ℕ → List (List ℕ × ℕ) → ℕ × List (List ℕ × ℕ)
  | 0, _, L => (0, L)
  | m + 1, w, L => cond (okAux MR WR p.length w p 0)
      ((rec (p ++ [w]) L).1 + (kids rec p m (w + 1) (rec (p ++ [w]) L).2).1,
        (kids rec p m (w + 1) (rec (p ++ [w]) L).2).2)
      (kids rec p m (w + 1) L)

variable (n MR WR) in
/-- Sum of the leaf counts below `p`; the leaves are consumed in depth-first order. -/
def tot : ℕ → List ℕ → List (List ℕ × ℕ) → ℕ × List (List ℕ × ℕ)
  | 0, p, L => match L with
    | e :: rest => cond (leq e.1 p) (e.2, rest) (1, L)
    | [] => (1, [])
  | f + 1, p, L => match L with
    | e :: rest => cond (leq e.1 p) (e.2, rest) (kids MR WR (tot f) p n 0 L)
    | [] => kids MR WR (tot f) p n 0 []

lemma child_zero {p : List ℕ} {w : ℕ} (hk : p.length < n) (hok : okAux MR WR p.length w p 0 = false) :
    (S n MR WR (p ++ [w])).card = 0 := by
  have hiff := okAux_iff MR WR p.length w p 0
  simp only [Nat.zero_add] at hiff
  have hc : ¬ ∀ j < p.length, C MR WR j (p.getD j 0) p.length w := fun h => by
    rw [← hiff] at h; rw [h] at hok; exact Bool.false_ne_true hok.symm
  push Not at hc
  obtain ⟨j, hj, hcj⟩ := hc
  apply S_empty (i := j) (j := p.length) (by simp; omega) hj (by simp)
  rw [getD_append_last, getD_append_lt p w hj]
  exact hcj

def Good (n : ℕ) (MR WR : List (List ℕ)) (L : List (List ℕ × ℕ)) : Prop :=
  ∀ e ∈ L, (S n MR WR e.1).card = e.2

lemma kids_sound {p : List ℕ} (hk : p.length < n) (hpc : PCL MR WR p) (hb : Bd n p)
    (rec : List ℕ → List (List ℕ × ℕ) → ℕ × List (List ℕ × ℕ))
    (hrec : ∀ w L, w < n → PCL MR WR (p ++ [w]) → Good n MR WR L →
      (rec (p ++ [w]) L).1 = (S n MR WR (p ++ [w])).card ∧ Good n MR WR (rec (p ++ [w]) L).2) :
    ∀ (m w : ℕ) (L : List (List ℕ × ℕ)), w + m ≤ n → Good n MR WR L →
      (kids MR WR rec p m w L).1 = ∑ i ∈ Finset.range m, (S n MR WR (p ++ [w + i])).card ∧
        Good n MR WR (kids MR WR rec p m w L).2 := by
  intro m
  induction m with
  | zero => intro w L _ hL; exact ⟨rfl, hL⟩
  | succ m ih =>
    intro w L hwm hL
    rw [Finset.sum_range_succ']
    simp only [Nat.add_zero]
    have hs : ∑ i ∈ Finset.range m, (S n MR WR (p ++ [w + (i + 1)])).card =
        ∑ i ∈ Finset.range m, (S n MR WR (p ++ [w + 1 + i])).card :=
      Finset.sum_congr rfl (fun i _ => by rw [show w + (i + 1) = w + 1 + i by ring])
    rw [hs]
    unfold kids
    cases hok : okAux MR WR p.length w p 0 with
    | true =>
      have hiff := okAux_iff MR WR p.length w p 0
      simp only [Nat.zero_add] at hiff
      obtain ⟨r1, r2⟩ := hrec w L (by omega) (PCL_append hpc (hiff.mp hok)) hL
      obtain ⟨k1, k2⟩ := ih (w + 1) _ (by omega) r2
      simp only [cond_true]
      exact ⟨by rw [r1, k1, add_comm], k2⟩
    | false =>
      obtain ⟨k1, k2⟩ := ih (w + 1) L (by omega) hL
      simp only [cond_false]
      exact ⟨by rw [k1, child_zero hk hok, add_zero], k2⟩

theorem tot_sound : ∀ (f : ℕ) (p : List ℕ) (L : List (List ℕ × ℕ)), f + p.length = n →
    PCL MR WR p → Bd n p → Good n MR WR L →
      (tot n MR WR f p L).1 = (S n MR WR p).card ∧ Good n MR WR (tot n MR WR f p L).2 := by
  intro f
  induction f with
  | zero =>
    intro p L hf hpc hb hL
    unfold tot
    cases L with
    | nil => exact ⟨(card_S_full (by omega) hpc hb).symm, fun e he => by simp at he⟩
    | cons e rest =>
      simp only
      cases he : leq e.1 p with
      | true =>
        simp only [cond_true]
        have := leq_eq _ _ he
        exact ⟨by rw [← this]; exact (hL e List.mem_cons_self).symm,
          fun x hx => hL x (List.mem_cons_of_mem _ hx)⟩
      | false =>
        simp only [cond_false]
        exact ⟨(card_S_full (by omega) hpc hb).symm, hL⟩
  | succ f ih =>
    intro p L hf hpc hb hL
    have hk : p.length < n := by omega
    have hrec : ∀ w L, w < n → PCL MR WR (p ++ [w]) → Good n MR WR L →
        (tot n MR WR f (p ++ [w]) L).1 = (S n MR WR (p ++ [w])).card ∧
          Good n MR WR (tot n MR WR f (p ++ [w]) L).2 :=
      fun w L hw hpc' hL' => ih (p ++ [w]) L (by simp; omega) hpc' (Bd_append hb hw) hL'
    have hkids := fun L hL => kids_sound hk hpc hb (tot n MR WR f) hrec n 0 L (by omega) hL
    simp only [Nat.zero_add] at hkids
    unfold tot
    cases L with
    | nil =>
      obtain ⟨k1, k2⟩ := hkids [] hL
      exact ⟨by rw [k1, card_S_split hk], k2⟩
    | cons e rest =>
      simp only
      cases he : leq e.1 p with
      | true =>
        simp only [cond_true]
        have := leq_eq _ _ he
        exact ⟨by rw [← this]; exact (hL e List.mem_cons_self).symm,
          fun x hx => hL x (List.mem_cons_of_mem _ hx)⟩
      | false =>
        simp only [cond_false]
        obtain ⟨k1, k2⟩ := hkids (e :: rest) hL
        exact ⟨by rw [k1, card_S_split hk], k2⟩

/-! The instance built from rank tables, and the bridge to `numStable`. -/

variable (hn : 0 < n)

variable (n) in
def fn (T : List (List ℕ)) (i w : Fin n) : Fin n := ⟨R T i w % n, Nat.mod_lt _ hn⟩

variable (n MR WR) in
noncomputable def mkInst (hM : ∀ i : Fin n, Function.Bijective (fn n hn MR i))
    (hW : ∀ i : Fin n, Function.Bijective (fn n hn WR i)) : Instance n :=
  (fun i => Equiv.ofBijective _ (hM i), fun i => Equiv.ofBijective _ (hW i))

def RB (T : List (List ℕ)) : Prop := ∀ i < n, ∀ w < n, R T i w < n

theorem numStable_eq (hM : ∀ i : Fin n, Function.Bijective (fn n hn MR i))
    (hW : ∀ i : Fin n, Function.Bijective (fn n hn WR i))
    (rM : RB (n := n) MR) (rW : RB (n := n) WR) :
    numStable (mkInst n MR WR hn hM hW) = (S n MR WR []).card := by
  have e1 : ∀ i w : Fin n, ((mkInst n MR WR hn hM hW).1 i w).val = R MR i w := by
    intro i w
    simp only [mkInst, Equiv.ofBijective_apply, fn]
    exact Nat.mod_eq_of_lt (rM i i.isLt w w.isLt)
  have e2 : ∀ i w : Fin n, ((mkInst n MR WR hn hM hW).2 i w).val = R WR i w := by
    intro i w
    simp only [mkInst, Equiv.ofBijective_apply, fn]
    exact Nat.mod_eq_of_lt (rW i i.isLt w w.isLt)
  set I := mkInst n MR WR hn hM hW
  have key : ∀ μ : Equiv.Perm (Fin n), IsStable I μ ↔ AllC n MR WR ⇑μ := by
    intro μ
    constructor
    · intro h i j hij
      refine ⟨fun he => ?_, fun hb => ?_, fun hb => ?_⟩
      · have := μ.injective (Fin.ext he)
        rw [this] at hij; exact lt_irrefl _ hij
      · apply h i (μ j)
        rw [Fin.lt_def, Fin.lt_def, e1, e1, e2, e2, Equiv.symm_apply_apply]
        exact hb
      · apply h j (μ i)
        rw [Fin.lt_def, Fin.lt_def, e1, e1, e2, e2, Equiv.symm_apply_apply]
        exact hb
    · intro h m w hb
      rw [Fin.lt_def, Fin.lt_def, e1, e1, e2, e2] at hb
      set j := μ.symm w with hj
      have hw : w = μ j := by rw [hj, Equiv.apply_symm_apply]
      rw [hw] at hb
      rcases lt_trichotomy m.val j.val with hlt | heq | hgt
      · exact (h m j hlt).2.1 hb
      · have : m = j := Fin.ext heq
        rw [this] at hb; exact lt_irrefl _ hb.1
      · exact (h j m hgt).2.2 hb
  have hS : ∀ f : Fin n → Fin n, f ∈ S n MR WR [] ↔ AllC n MR WR f := by
    intro f; rw [mem_S]; simp
  let e : {μ : Equiv.Perm (Fin n) // IsStable I μ} ≃ {f // f ∈ S n MR WR []} :=
    { toFun := fun μ => ⟨⇑μ.1, (hS _).mpr ((key μ.1).mp μ.2)⟩
      invFun := fun f => by
        refine ⟨Equiv.ofBijective f.1 ((Finite.injective_iff_bijective).mp ?_), ?_⟩
        · intro a b hab
          by_contra hne
          rcases lt_or_gt_of_ne (fun h' => hne (Fin.ext h')) with h' | h'
          · exact ((hS _).mp f.2 a b h').1 (congrArg Fin.val hab)
          · exact ((hS _).mp f.2 b a h').1 (congrArg Fin.val hab.symm)
        · rw [key]; exact (hS _).mp f.2
      left_inv := fun μ => by apply Subtype.ext; apply Equiv.ext; intro x; rfl
      right_inv := fun f => by apply Subtype.ext; rfl }
  unfold OMA.S_oeis_a357271.numStable
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

end

instance (MR WR : List (List ℕ)) (p : List ℕ) : Decidable (PCL MR WR p) := by
  unfold PCL; infer_instance

instance (n : ℕ) (p : List ℕ) : Decidable (Bd n p) := by
  unfold Bd; infer_instance

instance (n : ℕ) (MR WR : List (List ℕ)) (A : List (List (List ℕ))) : Decidable (TA n MR WR A) := by
  unfold TA; infer_instance

instance (n : ℕ) (T : List (List ℕ)) : Decidable (RB (n := n) T) := by
  unfold RB; infer_instance

lemma PCL_nil (MR WR : List (List ℕ)) : PCL MR WR [] := fun _ h => absurd h (Nat.not_lt_zero _)

lemma Bd_nil (n : ℕ) : Bd n [] := fun _ h => absurd h (Nat.not_lt_zero _)

namespace O10

def MR : List (List ℕ) := [[5, 7, 6, 9, 8, 4, 1, 0, 2, 3], [3, 5, 4, 7, 6, 2, 9, 8, 0, 1], [6, 4, 5, 2, 3, 7, 0, 1, 9, 8], [1, 3, 2, 5, 4, 0, 7, 6, 8, 9], [8, 6, 7, 4, 5, 9, 2, 3, 1, 0], [4, 2, 3, 0, 1, 5, 8, 9, 7, 6], [9, 1, 0, 3, 2, 8, 5, 4, 6, 7], [0, 8, 9, 6, 7, 1, 4, 5, 3, 2], [2, 0, 1, 8, 9, 3, 6, 7, 5, 4], [7, 9, 8, 1, 0, 6, 3, 2, 4, 5]]

def WR : List (List ℕ) := [[4, 6, 3, 8, 1, 5, 0, 9, 7, 2], [2, 4, 5, 6, 3, 7, 8, 1, 9, 0], [3, 5, 4, 7, 2, 6, 9, 0, 8, 1], [0, 2, 7, 4, 5, 9, 6, 3, 1, 8], [1, 3, 6, 5, 4, 8, 7, 2, 0, 9], [5, 7, 2, 9, 0, 4, 1, 8, 6, 3], [8, 0, 9, 2, 7, 1, 4, 5, 3, 6], [9, 1, 8, 3, 6, 0, 5, 4, 2, 7], [7, 9, 0, 1, 8, 2, 3, 6, 4, 5], [6, 8, 1, 0, 9, 3, 2, 7, 5, 4]]

def A : List (List (List ℕ)) := [[[222, 158, 990, 222, 1022, 1022, 478, 990, 1016], [216, 953, 984, 253, 1016, 1017, 472, 984, 1021], [218, 955, 986, 218, 1018, 1019, 474, 986, 1017], [192, 929, 960, 229, 992, 993, 454, 976, 999], [200, 937, 968, 237, 1000, 1001, 462, 968, 1007], [223, 159, 991, 223, 31, 990, 479, 991, 984], [959, 959, 191, 768, 831, 158, 801, 807, 152], [831, 64, 63, 832, 895, 30, 865, 871, 24], [767, 703, 255, 767, 575, 222, 545, 551, 216], [255, 191, 511, 255, 63, 478, 511, 39, 472]], [[222, 990, 478, 30, 1022, 990, 1022, 1016], [1021, 984, 472, 1017, 1017, 984, 1016, 1021], [218, 986, 474, 1019, 1019, 986, 1018, 1017], [997, 960, 487, 993, 993, 982, 992, 999], [1005, 968, 495, 1001, 1001, 968, 1000, 1007], [223, 991, 479, 31, 990, 991, 7, 984], [805, 768, 295, 929, 801, 790, 824, 807], [869, 832, 359, 865, 865, 854, 888, 871], [767, 255, 512, 575, 222, 545, 551, 216], [255, 511, 511, 63, 478, 33, 39, 472]], [[1016, 990, 992, 1000, 1022, 1016, 992], [1021, 984, 997, 1005, 1017, 1021, 997], [1017, 986, 993, 1001, 1019, 1017, 993], [55, 960, 1015, 22, 993, 999, 1015], [39, 968, 999, 1007, 1001, 1007, 999], [984, 991, 960, 968, 990, 984, 967], [191, 768, 831, 158, 801, 807, 152], [63, 832, 895, 30, 865, 871, 24], [728, 255, 192, 233, 222, 216, 199], [472, 511, 448, 489, 478, 472, 455]], [[990, 30, 1022, 1022, 6, 1016], [984, 1021, 1017, 1016, 1017, 1021], [986, 26, 1019, 1018, 1019, 1017], [1015, 997, 993, 992, 993, 999], [968, 1005, 1001, 1000, 1001, 1007], [991, 31, 990, 1, 7, 984], [823, 805, 801, 830, 953, 807], [887, 869, 865, 894, 865, 871], [567, 741, 545, 574, 697, 551], [55, 229, 33, 62, 185, 39]], [[992, 992, 1022, 1016, 870], [997, 997, 1017, 1021, 869], [993, 993, 1019, 1017, 865], [1015, 1015, 993, 999, 887], [999, 999, 1001, 1007, 871], [960, 961, 990, 984, 838], [831, 158, 801, 807, 152], [895, 30, 865, 871, 895], [575, 222, 545, 551, 216], [63, 478, 33, 39, 472]], [[1016, 1022, 1016, 1000], [1021, 1017, 1021, 1005], [1017, 1019, 1017, 1001], [22, 993, 999, 16], [6, 1001, 1007, 1007], [984, 990, 984, 968], [697, 158, 152, 175], [569, 30, 24, 47], [761, 222, 216, 239], [472, 478, 472, 495]], [[158, 220, 6], [1017, 1021, 1021], [1019, 2, 1017], [993, 997, 999], [1001, 1005, 1007], [159, 221, 7], [959, 805, 807], [865, 869, 871], [703, 765, 551], [191, 253, 39]], [[6, 1016], [1021, 805], [1017, 803], [999, 823], [1007, 807], [7, 984], [807, 959], [871, 831], [551, 216], [39, 472]], [[1016], [1021], [1017], [567], [551], [984], [703], [575], [767], [472]], [[], [], [], [], [], [], [], [], [], []]]

theorem hn : 0 < 10 := by norm_num

set_option maxRecDepth 100000 in
def hA : TA 10 MR WR A := by decide +kernel

set_option maxRecDepth 100000 in
def l0 := certifiedLeaf hA [] 1000 (by decide +kernel)

def L : List (List ℕ × ℕ) := [([], 1000)]

set_option maxRecDepth 100000 in
theorem hL : Good 10 MR WR L := by
  unfold L
  exact List.forall_mem_cons.2 ⟨l0, (by simp)⟩

set_option maxRecDepth 100000 in
theorem hM : ∀ i : Fin 10, Function.Bijective (fn 10 hn MR i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem hW : ∀ i : Fin 10, Function.Bijective (fn 10 hn WR i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem attained : ∃ I : Instance 10, numStable I = 1000 := by
  refine ⟨mkInst 10 MR WR hn hM hW, ?_⟩
  rw [numStable_eq hn hM hW (by decide +kernel) (by decide +kernel),
    ← (tot_sound (n := 10) (MR := MR) (WR := WR) 10 [] L rfl (PCL_nil MR WR) (Bd_nil 10) hL).1]
  decide +kernel

end O10

namespace O12

def MR : List (List ℕ) := [[0, 8, 2, 4, 7, 11, 1, 10, 6, 5, 9, 3], [5, 0, 11, 8, 2, 6, 4, 7, 3, 9, 1, 10], [2, 11, 0, 6, 5, 8, 3, 9, 4, 7, 10, 1], [9, 5, 6, 0, 11, 3, 8, 2, 10, 1, 4, 7], [7, 2, 8, 11, 0, 4, 6, 5, 1, 10, 3, 9], [11, 6, 5, 3, 9, 0, 10, 1, 8, 2, 7, 4], [1, 9, 3, 5, 6, 10, 0, 11, 7, 4, 8, 2], [10, 7, 4, 2, 8, 1, 11, 0, 9, 3, 6, 5], [6, 3, 9, 10, 1, 5, 7, 4, 0, 11, 2, 8], [8, 4, 7, 1, 10, 2, 9, 3, 11, 0, 5, 6], [4, 1, 10, 9, 3, 7, 5, 6, 2, 8, 0, 11], [3, 10, 1, 7, 4, 9, 2, 8, 5, 6, 11, 0]]

def WR : List (List ℕ) := [[11, 6, 9, 2, 4, 0, 10, 1, 5, 3, 7, 8], [3, 11, 0, 6, 9, 5, 2, 4, 8, 7, 10, 1], [9, 0, 11, 5, 3, 6, 8, 7, 2, 4, 1, 10], [7, 3, 5, 11, 0, 8, 6, 9, 1, 10, 2, 4], [4, 9, 6, 0, 11, 2, 5, 3, 10, 1, 8, 7], [0, 5, 3, 8, 7, 11, 1, 10, 6, 9, 4, 2], [10, 7, 8, 3, 5, 1, 11, 0, 4, 2, 6, 9], [1, 4, 2, 9, 6, 10, 0, 11, 7, 8, 5, 3], [5, 8, 7, 1, 10, 3, 4, 2, 11, 0, 9, 6], [6, 2, 4, 10, 1, 9, 7, 8, 0, 11, 3, 5], [2, 10, 1, 7, 8, 4, 3, 5, 9, 6, 11, 0], [8, 1, 10, 4, 2, 7, 9, 6, 3, 5, 0, 11]]

def A : List (List (List ℕ)) := [[[1362, 2052, 3822, 1522, 4094, 64, 4030, 1458, 3758, 1298, 2116], [3821, 1769, 3573, 3821, 3573, 1293, 3573, 3821, 3573, 3821, 745], [4091, 4091, 1706, 1523, 2728, 2049, 680, 3571, 3754, 2043, 4091], [1523, 337, 4087, 4087, 4087, 517, 4087, 3575, 4087, 2035, 849], [3823, 1771, 3559, 3823, 3494, 1455, 3238, 3823, 3303, 3823, 1771], [2637, 1611, 2389, 2637, 2389, 399, 2389, 2637, 2389, 2637, 1611], [1298, 2053, 3758, 1458, 4030, 4031, 4031, 1459, 3759, 1299, 2052], [2669, 1643, 2421, 2669, 2421, 303, 2421, 2669, 2421, 2669, 1643], [3839, 1787, 3303, 3839, 3238, 29, 3254, 3839, 3319, 3839, 1787], [1531, 345, 3575, 3575, 3575, 1471, 3575, 3583, 3575, 1523, 337], [2797, 745, 2549, 2797, 2549, 431, 2549, 2797, 2549, 2797, 747], [2043, 2043, 1710, 1527, 680, 1983, 684, 1523, 1706, 2047, 2043]], [[4030, 3822, 1250, 4094, 4030, 4030, 1186, 3758, 2814, 4030], [4093, 1704, 272, 2732, 3933, 3756, 1296, 680, 1024, 3069], [1458, 1363, 1611, 1363, 1458, 1363, 1611, 1363, 2170, 1458], [4022, 3927, 3655, 3927, 4022, 3927, 3143, 3927, 626, 4022], [2373, 4079, 4079, 4014, 2637, 3758, 4079, 3823, 258, 2117], [2844, 4063, 3791, 4063, 3870, 4063, 3791, 4063, 210, 2972], [4031, 3758, 1186, 4030, 4031, 4031, 1187, 3759, 19, 4031], [2876, 3935, 3663, 3935, 3902, 3935, 3663, 3935, 2686, 2844], [2117, 3823, 3823, 3758, 2653, 3774, 3823, 3839, 2815, 2133], [3510, 3415, 3143, 3415, 3510, 3415, 3151, 3415, 2174, 3510], [3069, 680, 274, 2734, 2909, 2732, 272, 682, 3071, 3071], [1462, 1367, 1615, 1367, 1462, 1367, 1615, 1367, 126, 1462]], [[3822, 1522, 4094, 4094, 4030, 1458, 3758, 1298, 68], [2389, 2637, 2389, 2484, 2389, 2637, 2389, 2637, 1325], [1706, 1523, 2728, 2113, 680, 3571, 3754, 2043, 2048], [4087, 3815, 4087, 4022, 4087, 3303, 4087, 1763, 773], [4079, 3823, 4014, 2572, 3758, 3823, 3823, 3823, 1967], [3543, 3791, 3543, 3350, 3543, 3791, 3543, 3791, 397], [3758, 1458, 4030, 4030, 4031, 1459, 3759, 1299, 1983], [3415, 3663, 3415, 3382, 3415, 3663, 3415, 3663, 1327], [3823, 3839, 3758, 2588, 3774, 3839, 3839, 3839, 21], [3575, 3303, 3575, 3510, 3575, 3311, 3575, 1251, 1455], [2391, 2639, 2391, 2486, 2391, 2639, 2391, 2639, 303], [1710, 1527, 680, 65, 684, 1523, 1706, 2047, 2047]], [[3004, 1882, 1978, 1818, 3004, 1500, 3004, 1978], [3069, 2572, 3933, 3596, 3069, 3549, 3069, 3069], [497, 3931, 4091, 3931, 2545, 3208, 1017, 4091], [4087, 672, 2629, 160, 3575, 512, 2035, 2901], [2732, 1611, 1706, 1611, 2732, 1484, 2732, 1706], [1298, 3935, 3935, 3935, 1426, 3551, 1491, 3037], [3005, 1818, 1979, 1819, 3005, 1165, 3005, 1979], [1330, 3967, 3967, 3967, 1298, 40, 1363, 2909], [2748, 1627, 1722, 1627, 2748, 1244, 2748, 1722], [3575, 160, 2117, 168, 3583, 3583, 1523, 2389], [3071, 2574, 2909, 2572, 3071, 138, 3071, 3071], [501, 1883, 2043, 1883, 497, 1501, 1021, 2043]], [[3934, 4030, 3870, 2686, 3598, 3004, 4030], [2732, 3933, 3756, 1040, 680, 4093, 3069], [3931, 4026, 3931, 2162, 3931, 952, 4026], [1363, 1458, 1363, 630, 1363, 2484, 1458], [4014, 2637, 3758, 256, 3823, 1282, 2117], [4063, 3935, 4063, 146, 4063, 465, 3037], [3870, 4031, 3871, 51, 3599, 3005, 4031], [3935, 3967, 3935, 2687, 3935, 337, 2909], [3758, 2653, 3774, 3839, 3839, 1026, 2133], [1371, 1466, 1371, 126, 1371, 2492, 1466], [2734, 2909, 2732, 2815, 682, 3069, 3071], [1883, 1978, 1883, 638, 1883, 956, 1978]], [[1706, 2914, 2732, 2484, 2732, 1706], [1881, 3616, 4093, 3573, 4093, 1017], [2043, 3955, 3571, 3234, 2043, 2043], [2629, 3959, 3575, 3575, 2035, 2901], [1771, 2915, 2797, 2277, 2797, 1771], [3935, 128, 1426, 520, 1491, 3037], [1707, 2851, 2733, 2485, 2733, 1707], [3967, 3967, 1298, 552, 1363, 2909], [1787, 2610, 2813, 2293, 2813, 1787], [2117, 40, 3583, 3583, 1523, 2389], [857, 2931, 3069, 2549, 3069, 1019], [2047, 548, 1523, 1186, 2047, 2047]], [[4030, 1458, 3758, 1298, 2116], [2549, 2797, 2549, 2797, 745], [680, 3571, 3754, 2043, 2043], [3575, 3575, 3575, 2035, 849], [3238, 4079, 3303, 4079, 2027], [2517, 2765, 2517, 2765, 1739], [4031, 1459, 3759, 1299, 2052], [2389, 2637, 2389, 2637, 1611], [3254, 3823, 3319, 3823, 1771], [3583, 3583, 3583, 1523, 337], [2551, 2799, 2551, 2799, 747], [684, 1523, 1706, 2047, 2047]], [[2796, 2548, 2796, 1770], [3069, 2549, 3069, 1017], [3571, 3234, 2043, 4091], [3575, 4087, 2035, 2901], [3053, 2277, 3053, 2027], [1426, 520, 1491, 3037], [2732, 2484, 2732, 1706], [1298, 552, 1363, 2909], [2797, 2293, 2797, 1771], [3583, 3575, 1523, 2389], [3071, 2551, 3071, 1019], [1523, 1186, 2047, 2043]], [[3598, 3068, 4094], [680, 3069, 3069], [1883, 952, 1978], [1875, 2996, 1970], [3823, 1282, 2117], [3935, 465, 3037], [3599, 3004, 4030], [3967, 337, 2909], [3839, 1026, 2133], [1363, 2484, 1458], [682, 3071, 3071], [1887, 956, 1982]], [[3068, 2042], [4093, 3069], [1017, 2043], [2035, 2901], [2988, 1962], [1491, 3037], [3004, 1978], [1363, 2909], [2732, 1706], [1523, 2389], [3069, 3071], [1021, 2047]], [[4094], [3069], [3506], [3510], [2117], [2972], [4030], [2844], [2133], [3518], [3071], [1458]], [[], [], [], [], [], [], [], [], [], [], [], []]]

theorem hn : 0 < 12 := by norm_num

set_option maxRecDepth 100000 in
def hA : TA 12 MR WR A := by decide +kernel

set_option maxRecDepth 100000 in
def l0 := certifiedLeaf hA [0] 248 (by decide +kernel)

set_option maxRecDepth 100000 in
def l1 := certifiedLeaf hA [1] 636 (by decide +kernel)

set_option maxRecDepth 100000 in
def l2 := certifiedLeaf hA [2] 612 (by decide +kernel)

set_option maxRecDepth 100000 in
def l3 := certifiedLeaf hA [3] 684 (by decide +kernel)

set_option maxRecDepth 100000 in
def l4 := certifiedLeaf hA [4] 684 (by decide +kernel)

set_option maxRecDepth 100000 in
def l5 := certifiedLeaf hA [5] 248 (by decide +kernel)

set_option maxRecDepth 100000 in
def l6 := certifiedLeaf hA [6] 372 (by decide +kernel)

set_option maxRecDepth 100000 in
def l7 := certifiedLeaf hA [7] 372 (by decide +kernel)

set_option maxRecDepth 100000 in
def l8 := certifiedLeaf hA [8] 684 (by decide +kernel)

set_option maxRecDepth 100000 in
def l9 := certifiedLeaf hA [9] 684 (by decide +kernel)

set_option maxRecDepth 100000 in
def l10 := certifiedLeaf hA [10] 612 (by decide +kernel)

set_option maxRecDepth 100000 in
def l11 := certifiedLeaf hA [11] 636 (by decide +kernel)

def L : List (List ℕ × ℕ) := [([0], 248), ([1], 636), ([2], 612), ([3], 684), ([4], 684), ([5], 248), ([6], 372), ([7], 372), ([8], 684), ([9], 684), ([10], 612), ([11], 636)]

set_option maxRecDepth 100000 in
theorem hL : Good 12 MR WR L := by
  unfold L
  exact List.forall_mem_cons.2 ⟨l0, List.forall_mem_cons.2 ⟨l1, List.forall_mem_cons.2 ⟨l2, List.forall_mem_cons.2 ⟨l3, List.forall_mem_cons.2 ⟨l4, List.forall_mem_cons.2 ⟨l5, List.forall_mem_cons.2 ⟨l6, List.forall_mem_cons.2 ⟨l7, List.forall_mem_cons.2 ⟨l8, List.forall_mem_cons.2 ⟨l9, List.forall_mem_cons.2 ⟨l10, List.forall_mem_cons.2 ⟨l11, (by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxRecDepth 100000 in
theorem hM : ∀ i : Fin 12, Function.Bijective (fn 12 hn MR i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem hW : ∀ i : Fin 12, Function.Bijective (fn 12 hn WR i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem attained : ∃ I : Instance 12, numStable I = 6472 := by
  refine ⟨mkInst 12 MR WR hn hM hW, ?_⟩
  rw [numStable_eq hn hM hW (by decide +kernel) (by decide +kernel),
    ← (tot_sound (n := 12) (MR := MR) (WR := WR) 12 [] L rfl (PCL_nil MR WR) (Bd_nil 12) hL).1]
  decide +kernel

end O12

namespace O16

def MR : List (List ℕ) := [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10, 13, 12, 15, 14], [2, 3, 0, 1, 6, 7, 4, 5, 10, 11, 8, 9, 14, 15, 12, 13], [3, 2, 1, 0, 7, 6, 5, 4, 11, 10, 9, 8, 15, 14, 13, 12], [4, 5, 6, 7, 0, 1, 2, 3, 12, 13, 14, 15, 8, 9, 10, 11], [5, 4, 7, 6, 1, 0, 3, 2, 13, 12, 15, 14, 9, 8, 11, 10], [6, 7, 4, 5, 2, 3, 0, 1, 14, 15, 12, 13, 10, 11, 8, 9], [7, 6, 5, 4, 3, 2, 1, 0, 15, 14, 13, 12, 11, 10, 9, 8], [8, 9, 10, 11, 12, 13, 14, 15, 0, 1, 2, 3, 4, 5, 6, 7], [9, 8, 11, 10, 13, 12, 15, 14, 1, 0, 3, 2, 5, 4, 7, 6], [10, 11, 8, 9, 14, 15, 12, 13, 2, 3, 0, 1, 6, 7, 4, 5], [11, 10, 9, 8, 15, 14, 13, 12, 3, 2, 1, 0, 7, 6, 5, 4], [12, 13, 14, 15, 8, 9, 10, 11, 4, 5, 6, 7, 0, 1, 2, 3], [13, 12, 15, 14, 9, 8, 11, 10, 5, 4, 7, 6, 1, 0, 3, 2], [14, 15, 12, 13, 10, 11, 8, 9, 6, 7, 4, 5, 2, 3, 0, 1], [15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0]]

def WR : List (List ℕ) := [[15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0], [14, 15, 12, 13, 10, 11, 8, 9, 6, 7, 4, 5, 2, 3, 0, 1], [13, 12, 15, 14, 9, 8, 11, 10, 5, 4, 7, 6, 1, 0, 3, 2], [12, 13, 14, 15, 8, 9, 10, 11, 4, 5, 6, 7, 0, 1, 2, 3], [11, 10, 9, 8, 15, 14, 13, 12, 3, 2, 1, 0, 7, 6, 5, 4], [10, 11, 8, 9, 14, 15, 12, 13, 2, 3, 0, 1, 6, 7, 4, 5], [9, 8, 11, 10, 13, 12, 15, 14, 1, 0, 3, 2, 5, 4, 7, 6], [8, 9, 10, 11, 12, 13, 14, 15, 0, 1, 2, 3, 4, 5, 6, 7], [7, 6, 5, 4, 3, 2, 1, 0, 15, 14, 13, 12, 11, 10, 9, 8], [6, 7, 4, 5, 2, 3, 0, 1, 14, 15, 12, 13, 10, 11, 8, 9], [5, 4, 7, 6, 1, 0, 3, 2, 13, 12, 15, 14, 9, 8, 11, 10], [4, 5, 6, 7, 0, 1, 2, 3, 12, 13, 14, 15, 8, 9, 10, 11], [3, 2, 1, 0, 7, 6, 5, 4, 11, 10, 9, 8, 15, 14, 13, 12], [2, 3, 0, 1, 6, 7, 4, 5, 10, 11, 8, 9, 14, 15, 12, 13], [1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10, 13, 12, 15, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]]

def A : List (List (List ℕ)) := [[[2, 12, 14, 240, 242, 252, 254, 65280, 65282, 65292, 65294, 65520, 65522, 65532, 65534], [65533, 13, 12, 241, 240, 253, 252, 65281, 65280, 65293, 65292, 65521, 65520, 65533, 65532], [9, 65531, 65531, 243, 251, 240, 248, 65283, 65291, 65280, 65288, 65523, 65531, 65520, 65528], [65525, 65523, 65523, 247, 243, 244, 240, 65287, 65283, 65284, 65280, 65527, 65523, 65524, 65520], [37, 195, 227, 65519, 65519, 65519, 65519, 65295, 65327, 65487, 65519, 65280, 65312, 65472, 65504], [65493, 211, 195, 65487, 65487, 65487, 65487, 65311, 65295, 65503, 65487, 65296, 65280, 65488, 65472], [149, 65459, 65459, 65423, 65423, 65423, 65423, 65343, 65471, 65295, 65423, 65328, 65456, 65280, 65408], [65365, 65331, 65331, 65295, 65295, 65295, 65295, 65407, 65343, 65359, 65295, 65392, 65328, 65344, 65280], [597, 3123, 3635, 61455, 61967, 64527, 65039, 65279, 65279, 65279, 65279, 65279, 65279, 65279, 65279], [64853, 3379, 3123, 61711, 61455, 64783, 64527, 64767, 64767, 64767, 64767, 64767, 64767, 64767, 64767], [2389, 64307, 64307, 62223, 64271, 61455, 63503, 63743, 63743, 63743, 63743, 63743, 63743, 63743, 63743], [62805, 62259, 62259, 63247, 62223, 62479, 61455, 61695, 61695, 61695, 61695, 61695, 61695, 61695, 61695], [9557, 49971, 58163, 61199, 61199, 61199, 61199, 57599, 57599, 57599, 57599, 57599, 57599, 57599, 57599], [54613, 54067, 49971, 53007, 53007, 53007, 53007, 49407, 49407, 49407, 49407, 49407, 49407, 49407, 49407], [38229, 45875, 45875, 36623, 36623, 36623, 36623, 33023, 33023, 33023, 33023, 33023, 33023, 33023, 33023], [21845, 13107, 13107, 3855, 3855, 3855, 3855, 255, 255, 255, 255, 255, 255, 255, 255]], [[12, 14, 240, 242, 252, 254, 65280, 65282, 65292, 65294, 65520, 65522, 65532, 65534], [13, 12, 241, 240, 253, 252, 65281, 65280, 65293, 65292, 65521, 65520, 65533, 65532], [65523, 65523, 243, 251, 240, 248, 65283, 65291, 65280, 65288, 65523, 65531, 65520, 65528], [65527, 65527, 247, 243, 244, 240, 65287, 65283, 65284, 65280, 65527, 65523, 65524, 65520], [195, 227, 65487, 65487, 65487, 65487, 65295, 65327, 65487, 65519, 65280, 65312, 65472, 65504], [211, 195, 65503, 65503, 65503, 65503, 65311, 65295, 65503, 65487, 65296, 65280, 65488, 65472], [65331, 65331, 65295, 65295, 65295, 65295, 65343, 65471, 65295, 65423, 65328, 65456, 65280, 65408], [65395, 65395, 65359, 65359, 65359, 65359, 65407, 65343, 65359, 65295, 65392, 65328, 65344, 65280], [3123, 3635, 61455, 61967, 64527, 65039, 64767, 64767, 64767, 64767, 64767, 64767, 64767, 64767], [3379, 3123, 61711, 61455, 64783, 64527, 65023, 65023, 65023, 65023, 65023, 65023, 65023, 65023], [62259, 62259, 62223, 64271, 61455, 63503, 61695, 61695, 61695, 61695, 61695, 61695, 61695, 61695], [63283, 63283, 63247, 62223, 62479, 61455, 62719, 62719, 62719, 62719, 62719, 62719, 62719, 62719], [49971, 58163, 53007, 53007, 53007, 53007, 49407, 49407, 49407, 49407, 49407, 49407, 49407, 49407], [54067, 49971, 57103, 57103, 57103, 57103, 53503, 53503, 53503, 53503, 53503, 53503, 53503, 53503], [13107, 13107, 3855, 3855, 3855, 3855, 255, 255, 255, 255, 255, 255, 255, 255], [29491, 29491, 20239, 20239, 20239, 20239, 16639, 16639, 16639, 16639, 16639, 16639, 16639, 16639]], [[6, 240, 242, 252, 254, 65280, 65282, 65292, 65294, 65520, 65522, 65532, 65534], [65525, 241, 240, 253, 252, 65281, 65280, 65293, 65292, 65521, 65520, 65533, 65532], [8, 243, 251, 240, 248, 65283, 65291, 65280, 65288, 65523, 65531, 65520, 65528], [65527, 247, 243, 244, 240, 65287, 65283, 65284, 65280, 65527, 65523, 65524, 65520], [101, 65327, 65327, 65327, 65327, 65295, 65327, 65487, 65519, 65280, 65312, 65472, 65504], [65365, 65295, 65295, 65295, 65295, 65311, 65295, 65503, 65487, 65296, 65280, 65488, 65472], [133, 65471, 65471, 65471, 65471, 65343, 65471, 65295, 65423, 65328, 65456, 65280, 65408], [65397, 65343, 65343, 65343, 65343, 65407, 65343, 65359, 65295, 65392, 65328, 65344, 65280], [1621, 61455, 61967, 64527, 65039, 62207, 62207, 62207, 62207, 62207, 62207, 62207, 62207], [62805, 61711, 61455, 64783, 64527, 61695, 61695, 61695, 61695, 61695, 61695, 61695, 61695], [2133, 62223, 64271, 61455, 63503, 64511, 64511, 64511, 64511, 64511, 64511, 64511, 64511], [63317, 63247, 62223, 62479, 61455, 62463, 62463, 62463, 62463, 62463, 62463, 62463, 62463], [25941, 12047, 12047, 12047, 12047, 8447, 8447, 8447, 8447, 8447, 8447, 8447, 8447], [21845, 3855, 3855, 3855, 3855, 255, 255, 255, 255, 255, 255, 255, 255], [34133, 48911, 48911, 48911, 48911, 45311, 45311, 45311, 45311, 45311, 45311, 45311, 45311], [30037, 16143, 16143, 16143, 16143, 12543, 12543, 12543, 12543, 12543, 12543, 12543, 12543]], [[240, 242, 252, 254, 65280, 65282, 65292, 65294, 65520, 65522, 65532, 65534], [241, 240, 253, 252, 65281, 65280, 65293, 65292, 65521, 65520, 65533, 65532], [243, 251, 240, 248, 65283, 65291, 65280, 65288, 65523, 65531, 65520, 65528], [247, 243, 244, 240, 65287, 65283, 65284, 65280, 65527, 65523, 65524, 65520], [65295, 65295, 65295, 65295, 65295, 65327, 65487, 65519, 65280, 65312, 65472, 65504], [65311, 65311, 65311, 65311, 65311, 65295, 65503, 65487, 65296, 65280, 65488, 65472], [65343, 65343, 65343, 65343, 65343, 65471, 65295, 65423, 65328, 65456, 65280, 65408], [65407, 65407, 65407, 65407, 65407, 65343, 65359, 65295, 65392, 65328, 65344, 65280], [61455, 61967, 64527, 65039, 61695, 61695, 61695, 61695, 61695, 61695, 61695, 61695], [61711, 61455, 64783, 64527, 61951, 61951, 61951, 61951, 61951, 61951, 61951, 61951], [62223, 64271, 61455, 63503, 62463, 62463, 62463, 62463, 62463, 62463, 62463, 62463], [63247, 62223, 62479, 61455, 63487, 63487, 63487, 63487, 63487, 63487, 63487, 63487], [3855, 3855, 3855, 3855, 255, 255, 255, 255, 255, 255, 255, 255], [7951, 7951, 7951, 7951, 4351, 4351, 4351, 4351, 4351, 4351, 4351, 4351], [16143, 16143, 16143, 16143, 12543, 12543, 12543, 12543, 12543, 12543, 12543, 12543], [32527, 32527, 32527, 32527, 28927, 28927, 28927, 28927, 28927, 28927, 28927, 28927]], [[82, 60, 62, 65280, 65282, 65292, 65294, 65520, 65522, 65532, 65534], [65373, 61, 60, 65281, 65280, 65293, 65292, 65521, 65520, 65533, 65532], [89, 65339, 65339, 65283, 65291, 65280, 65288, 65523, 65531, 65520, 65528], [65365, 65331, 65331, 65287, 65283, 65284, 65280, 65527, 65523, 65524, 65520], [32, 192, 224, 65295, 65327, 65487, 65519, 65280, 65312, 65472, 65504], [65503, 208, 192, 65311, 65295, 65503, 65487, 65296, 65280, 65488, 65472], [144, 65471, 65471, 65343, 65471, 65295, 65423, 65328, 65456, 65280, 65408], [65375, 65343, 65343, 65407, 65343, 65359, 65295, 65392, 65328, 65344, 65280], [21077, 15411, 15923, 3839, 3839, 3839, 3839, 3839, 3839, 3839, 3839], [23893, 15667, 15411, 3327, 3327, 3327, 3327, 3327, 3327, 3327, 3327], [22869, 15155, 15155, 2303, 2303, 2303, 2303, 2303, 2303, 2303, 2303], [21845, 13107, 13107, 255, 255, 255, 255, 255, 255, 255, 255], [8277, 49203, 57395, 61439, 61439, 61439, 61439, 61439, 61439, 61439, 61439], [57173, 53299, 49203, 53247, 53247, 53247, 53247, 53247, 53247, 53247, 53247], [36949, 48947, 48947, 36863, 36863, 36863, 36863, 36863, 36863, 36863, 36863], [24405, 16179, 16179, 4095, 4095, 4095, 4095, 4095, 4095, 4095, 4095]], [[60, 62, 65280, 65282, 65292, 65294, 65520, 65522, 65532, 65534], [61, 60, 65281, 65280, 65293, 65292, 65521, 65520, 65533, 65532], [65331, 65331, 65283, 65291, 65280, 65288, 65523, 65531, 65520, 65528], [65335, 65335, 65287, 65283, 65284, 65280, 65527, 65523, 65524, 65520], [192, 224, 65295, 65327, 65487, 65519, 65280, 65312, 65472, 65504], [208, 192, 65311, 65295, 65503, 65487, 65296, 65280, 65488, 65472], [65343, 65343, 65343, 65471, 65295, 65423, 65328, 65456, 65280, 65408], [65407, 65407, 65407, 65343, 65359, 65295, 65392, 65328, 65344, 65280], [15411, 15923, 3327, 3327, 3327, 3327, 3327, 3327, 3327, 3327], [15667, 15411, 3583, 3583, 3583, 3583, 3583, 3583, 3583, 3583], [13107, 13107, 255, 255, 255, 255, 255, 255, 255, 255], [14131, 14131, 1279, 1279, 1279, 1279, 1279, 1279, 1279, 1279], [49203, 57395, 53247, 53247, 53247, 53247, 53247, 53247, 53247, 53247], [53299, 49203, 57343, 57343, 57343, 57343, 57343, 57343, 57343, 57343], [16179, 16179, 4095, 4095, 4095, 4095, 4095, 4095, 4095, 4095], [32563, 32563, 20479, 20479, 20479, 20479, 20479, 20479, 20479, 20479]], [[86, 65280, 65282, 65292, 65294, 65520, 65522, 65532, 65534], [65365, 65281, 65280, 65293, 65292, 65521, 65520, 65533, 65532], [88, 65283, 65291, 65280, 65288, 65523, 65531, 65520, 65528], [65367, 65287, 65283, 65284, 65280, 65527, 65523, 65524, 65520], [96, 65295, 65327, 65487, 65519, 65280, 65312, 65472, 65504], [65375, 65311, 65295, 65503, 65487, 65296, 65280, 65488, 65472], [128, 65343, 65471, 65295, 65423, 65328, 65456, 65280, 65408], [65407, 65407, 65343, 65359, 65295, 65392, 65328, 65344, 65280], [22101, 767, 767, 767, 767, 767, 767, 767, 767], [21845, 255, 255, 255, 255, 255, 255, 255, 255], [22613, 3071, 3071, 3071, 3071, 3071, 3071, 3071, 3071], [22357, 1023, 1023, 1023, 1023, 1023, 1023, 1023, 1023], [24661, 12287, 12287, 12287, 12287, 12287, 12287, 12287, 12287], [24405, 4095, 4095, 4095, 4095, 4095, 4095, 4095, 4095], [32853, 49151, 49151, 49151, 49151, 49151, 49151, 49151, 49151], [32597, 16383, 16383, 16383, 16383, 16383, 16383, 16383, 16383]], [[65280, 65282, 65292, 65294, 65520, 65522, 65532, 65534], [65281, 65280, 65293, 65292, 65521, 65520, 65533, 65532], [65283, 65291, 65280, 65288, 65523, 65531, 65520, 65528], [65287, 65283, 65284, 65280, 65527, 65523, 65524, 65520], [65295, 65327, 65487, 65519, 65280, 65312, 65472, 65504], [65311, 65295, 65503, 65487, 65296, 65280, 65488, 65472], [65343, 65471, 65295, 65423, 65328, 65456, 65280, 65408], [65407, 65343, 65359, 65295, 65392, 65328, 65344, 65280], [255, 255, 255, 255, 255, 255, 255, 255], [511, 511, 511, 511, 511, 511, 511, 511], [1023, 1023, 1023, 1023, 1023, 1023, 1023, 1023], [2047, 2047, 2047, 2047, 2047, 2047, 2047, 2047], [4095, 4095, 4095, 4095, 4095, 4095, 4095, 4095], [8191, 8191, 8191, 8191, 8191, 8191, 8191, 8191], [16383, 16383, 16383, 16383, 16383, 16383, 16383, 16383], [32767, 32767, 32767, 32767, 32767, 32767, 32767, 32767]], [[21762, 13068, 13070, 4080, 4082, 4092, 4094], [22013, 13069, 13068, 4081, 4080, 4093, 4092], [21769, 13307, 13307, 4083, 4091, 4080, 4088], [22005, 13299, 13299, 4087, 4083, 4084, 4080], [21797, 13251, 13283, 4079, 4079, 4079, 4079], [21973, 13267, 13251, 4047, 4047, 4047, 4047], [21909, 13235, 13235, 3983, 3983, 3983, 3983], [21845, 13107, 13107, 3855, 3855, 3855, 3855], [512, 3072, 3584, 61440, 61952, 64512, 65024], [65023, 3328, 3072, 61696, 61440, 64768, 64512], [2304, 64511, 64511, 62208, 64256, 61440, 63488], [62975, 62463, 62463, 63232, 62208, 62464, 61440], [9472, 49920, 58112, 61439, 61439, 61439, 61439], [54783, 54016, 49920, 53247, 53247, 53247, 53247], [38144, 46079, 46079, 36863, 36863, 36863, 36863], [22015, 13311, 13311, 4095, 4095, 4095, 4095]], [[13068, 13070, 4080, 4082, 4092, 4094], [13069, 13068, 4081, 4080, 4093, 4092], [13299, 13299, 4083, 4091, 4080, 4088], [13303, 13303, 4087, 4083, 4084, 4080], [13251, 13283, 4047, 4047, 4047, 4047], [13267, 13251, 4063, 4063, 4063, 4063], [13107, 13107, 3855, 3855, 3855, 3855], [13171, 13171, 3919, 3919, 3919, 3919], [3072, 3584, 61440, 61952, 64512, 65024], [3328, 3072, 61696, 61440, 64768, 64512], [62463, 62463, 62208, 64256, 61440, 63488], [63487, 63487, 63232, 62208, 62464, 61440], [49920, 58112, 53247, 53247, 53247, 53247], [54016, 49920, 57343, 57343, 57343, 57343], [13311, 13311, 4095, 4095, 4095, 4095], [29695, 29695, 20479, 20479, 20479, 20479]], [[21766, 4080, 4082, 4092, 4094], [22005, 4081, 4080, 4093, 4092], [21768, 4083, 4091, 4080, 4088], [22007, 4087, 4083, 4084, 4080], [21861, 3887, 3887, 3887, 3887], [21845, 3855, 3855, 3855, 3855], [21893, 4031, 4031, 4031, 4031], [21877, 3903, 3903, 3903, 3903], [1536, 61440, 61952, 64512, 65024], [62975, 61696, 61440, 64768, 64512], [2048, 62208, 64256, 61440, 63488], [63487, 63232, 62208, 62464, 61440], [25856, 12287, 12287, 12287, 12287], [22015, 4095, 4095, 4095, 4095], [34048, 49151, 49151, 49151, 49151], [30207, 16383, 16383, 16383, 16383]], [[4080, 4082, 4092, 4094], [4081, 4080, 4093, 4092], [4083, 4091, 4080, 4088], [4087, 4083, 4084, 4080], [3855, 3855, 3855, 3855], [3871, 3871, 3871, 3871], [3903, 3903, 3903, 3903], [3967, 3967, 3967, 3967], [61440, 61952, 64512, 65024], [61696, 61440, 64768, 64512], [62208, 64256, 61440, 63488], [63232, 62208, 62464, 61440], [4095, 4095, 4095, 4095], [8191, 8191, 8191, 8191], [16383, 16383, 16383, 16383], [32767, 32767, 32767, 32767]], [[21842, 13116, 13118], [21853, 13117, 13116], [21849, 13115, 13115], [21845, 13107, 13107], [21792, 13248, 13280], [21983, 13264, 13248], [21904, 13247, 13247], [21855, 13119, 13119], [20992, 15360, 15872], [24063, 15616, 15360], [22784, 15359, 15359], [22015, 13311, 13311], [8192, 49152, 57344], [57343, 53248, 49152], [36864, 49151, 49151], [24575, 16383, 16383]], [[13116, 13118], [13117, 13116], [13107, 13107], [13111, 13111], [13248, 13280], [13264, 13248], [13119, 13119], [13183, 13183], [15360, 15872], [15616, 15360], [13311, 13311], [14335, 14335], [49152, 57344], [53248, 49152], [16383, 16383], [32767, 32767]], [[21846], [21845], [21848], [21847], [21856], [21855], [21888], [21887], [22016], [22015], [22528], [22527], [24576], [24575], [32768], [32767]], [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]]

theorem hn : 0 < 16 := by norm_num

set_option maxRecDepth 100000 in
def hA : TA 16 MR WR A := by decide +kernel

set_option maxRecDepth 100000 in
def l0 := certifiedLeaf hA [0, 1, 2] 2680 (by decide +kernel)

set_option maxRecDepth 100000 in
def l1 := certifiedLeaf hA [0, 1, 3] 2680 (by decide +kernel)

set_option maxRecDepth 100000 in
def l2 := certifiedLeaf hA [1, 0, 2] 2680 (by decide +kernel)

set_option maxRecDepth 100000 in
def l3 := certifiedLeaf hA [1, 0, 3] 2680 (by decide +kernel)

set_option maxRecDepth 100000 in
def l4 := certifiedLeaf hA [1, 2] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l5 := certifiedLeaf hA [1, 3] 2680 (by decide +kernel)

set_option maxRecDepth 100000 in
def l6 := certifiedLeaf hA [1, 4] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l7 := certifiedLeaf hA [1, 5] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l8 := certifiedLeaf hA [1, 6] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l9 := certifiedLeaf hA [1, 7] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l10 := certifiedLeaf hA [1, 8] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l11 := certifiedLeaf hA [1, 9] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l12 := certifiedLeaf hA [1, 10] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l13 := certifiedLeaf hA [1, 11] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l14 := certifiedLeaf hA [1, 12] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l15 := certifiedLeaf hA [1, 13] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l16 := certifiedLeaf hA [1, 14] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l17 := certifiedLeaf hA [1, 15] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l18 := certifiedLeaf hA [2, 0] 2680 (by decide +kernel)

set_option maxRecDepth 100000 in
def l19 := certifiedLeaf hA [2, 3, 0] 2680 (by decide +kernel)

set_option maxRecDepth 100000 in
def l20 := certifiedLeaf hA [2, 3, 1] 3216 (by decide +kernel)

set_option maxRecDepth 100000 in
def l21 := certifiedLeaf hA [2, 3, 4] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l22 := certifiedLeaf hA [2, 3, 5] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l23 := certifiedLeaf hA [2, 3, 6] 1608 (by decide +kernel)

set_option maxRecDepth 100000 in
def l24 := certifiedLeaf hA [2, 3, 7] 1072 (by decide +kernel)

set_option maxRecDepth 100000 in
def l25 := certifiedLeaf hA [2, 3, 8] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l26 := certifiedLeaf hA [2, 3, 9] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l27 := certifiedLeaf hA [2, 3, 10] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l28 := certifiedLeaf hA [2, 3, 11] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l29 := certifiedLeaf hA [2, 3, 12] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l30 := certifiedLeaf hA [2, 3, 13] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l31 := certifiedLeaf hA [2, 3, 14] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l32 := certifiedLeaf hA [2, 3, 15] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l33 := certifiedLeaf hA [3, 0] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l34 := certifiedLeaf hA [3, 2, 0] 2680 (by decide +kernel)

set_option maxRecDepth 100000 in
def l35 := certifiedLeaf hA [3, 2, 1] 3216 (by decide +kernel)

set_option maxRecDepth 100000 in
def l36 := certifiedLeaf hA [3, 2, 4] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l37 := certifiedLeaf hA [3, 2, 5] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l38 := certifiedLeaf hA [3, 2, 6] 1608 (by decide +kernel)

set_option maxRecDepth 100000 in
def l39 := certifiedLeaf hA [3, 2, 7] 1072 (by decide +kernel)

set_option maxRecDepth 100000 in
def l40 := certifiedLeaf hA [3, 2, 8] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l41 := certifiedLeaf hA [3, 2, 9] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l42 := certifiedLeaf hA [3, 2, 10] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l43 := certifiedLeaf hA [3, 2, 11] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l44 := certifiedLeaf hA [3, 2, 12] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l45 := certifiedLeaf hA [3, 2, 13] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l46 := certifiedLeaf hA [3, 2, 14] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l47 := certifiedLeaf hA [3, 2, 15] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l48 := certifiedLeaf hA [3, 4] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l49 := certifiedLeaf hA [3, 5] 2680 (by decide +kernel)

set_option maxRecDepth 100000 in
def l50 := certifiedLeaf hA [3, 6] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l51 := certifiedLeaf hA [3, 7] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l52 := certifiedLeaf hA [3, 8] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l53 := certifiedLeaf hA [3, 9] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l54 := certifiedLeaf hA [3, 10] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l55 := certifiedLeaf hA [3, 11] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l56 := certifiedLeaf hA [3, 12] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l57 := certifiedLeaf hA [3, 13] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l58 := certifiedLeaf hA [3, 14] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l59 := certifiedLeaf hA [3, 15] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l60 := certifiedLeaf hA [4, 0] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l61 := certifiedLeaf hA [4, 2] 2680 (by decide +kernel)

set_option maxRecDepth 100000 in
def l62 := certifiedLeaf hA [4, 5, 0] 1072 (by decide +kernel)

set_option maxRecDepth 100000 in
def l63 := certifiedLeaf hA [4, 5, 1] 1608 (by decide +kernel)

set_option maxRecDepth 100000 in
def l64 := certifiedLeaf hA [4, 5, 6, 0] 536 (by decide +kernel)

set_option maxRecDepth 100000 in
def l65 := certifiedLeaf hA [4, 5, 6, 7, 0] 536 (by decide +kernel)

set_option maxRecDepth 100000 in
def l66 := certifiedLeaf hA [4, 5, 6, 7, 1] 804 (by decide +kernel)

set_option maxRecDepth 100000 in
def l67 := certifiedLeaf hA [4, 5, 6, 7, 2] 924 (by decide +kernel)

set_option maxRecDepth 100000 in
def l68 := certifiedLeaf hA [4, 5, 6, 7, 3] 756 (by decide +kernel)

set_option maxRecDepth 100000 in
def l69 := certifiedLeaf hA [4, 5, 6, 7, 8] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l70 := certifiedLeaf hA [4, 5, 6, 7, 9] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l71 := certifiedLeaf hA [4, 5, 6, 7, 10] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l72 := certifiedLeaf hA [4, 5, 6, 7, 11] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l73 := certifiedLeaf hA [4, 5, 6, 7, 12] 420 (by decide +kernel)

set_option maxRecDepth 100000 in
def l74 := certifiedLeaf hA [4, 5, 6, 7, 13] 420 (by decide +kernel)

set_option maxRecDepth 100000 in
def l75 := certifiedLeaf hA [4, 5, 6, 7, 14] 300 (by decide +kernel)

set_option maxRecDepth 100000 in
def l76 := certifiedLeaf hA [4, 5, 6, 7, 15] 200 (by decide +kernel)

set_option maxRecDepth 100000 in
def l77 := certifiedLeaf hA [4, 5, 7, 0] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l78 := certifiedLeaf hA [4, 5, 7, 6, 0] 536 (by decide +kernel)

set_option maxRecDepth 100000 in
def l79 := certifiedLeaf hA [4, 5, 7, 6, 1] 804 (by decide +kernel)

set_option maxRecDepth 100000 in
def l80 := certifiedLeaf hA [4, 5, 7, 6, 2] 924 (by decide +kernel)

set_option maxRecDepth 100000 in
def l81 := certifiedLeaf hA [4, 5, 7, 6, 3] 756 (by decide +kernel)

set_option maxRecDepth 100000 in
def l82 := certifiedLeaf hA [4, 5, 7, 6, 8] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l83 := certifiedLeaf hA [4, 5, 7, 6, 9] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l84 := certifiedLeaf hA [4, 5, 7, 6, 10] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l85 := certifiedLeaf hA [4, 5, 7, 6, 11] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l86 := certifiedLeaf hA [4, 5, 7, 6, 12] 420 (by decide +kernel)

set_option maxRecDepth 100000 in
def l87 := certifiedLeaf hA [4, 5, 7, 6, 13] 420 (by decide +kernel)

set_option maxRecDepth 100000 in
def l88 := certifiedLeaf hA [4, 5, 7, 6, 14] 300 (by decide +kernel)

set_option maxRecDepth 100000 in
def l89 := certifiedLeaf hA [4, 5, 7, 6, 15] 200 (by decide +kernel)

set_option maxRecDepth 100000 in
def l90 := certifiedLeaf hA [5, 0] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l91 := certifiedLeaf hA [5, 2] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l92 := certifiedLeaf hA [5, 4, 0] 1072 (by decide +kernel)

set_option maxRecDepth 100000 in
def l93 := certifiedLeaf hA [5, 4, 1] 1608 (by decide +kernel)

set_option maxRecDepth 100000 in
def l94 := certifiedLeaf hA [5, 4, 6, 0] 536 (by decide +kernel)

set_option maxRecDepth 100000 in
def l95 := certifiedLeaf hA [5, 4, 6, 7, 0] 536 (by decide +kernel)

set_option maxRecDepth 100000 in
def l96 := certifiedLeaf hA [5, 4, 6, 7, 1] 804 (by decide +kernel)

set_option maxRecDepth 100000 in
def l97 := certifiedLeaf hA [5, 4, 6, 7, 2] 924 (by decide +kernel)

set_option maxRecDepth 100000 in
def l98 := certifiedLeaf hA [5, 4, 6, 7, 3] 756 (by decide +kernel)

set_option maxRecDepth 100000 in
def l99 := certifiedLeaf hA [5, 4, 6, 7, 8] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l100 := certifiedLeaf hA [5, 4, 6, 7, 9] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l101 := certifiedLeaf hA [5, 4, 6, 7, 10] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l102 := certifiedLeaf hA [5, 4, 6, 7, 11] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l103 := certifiedLeaf hA [5, 4, 6, 7, 12] 420 (by decide +kernel)

set_option maxRecDepth 100000 in
def l104 := certifiedLeaf hA [5, 4, 6, 7, 13] 420 (by decide +kernel)

set_option maxRecDepth 100000 in
def l105 := certifiedLeaf hA [5, 4, 6, 7, 14] 300 (by decide +kernel)

set_option maxRecDepth 100000 in
def l106 := certifiedLeaf hA [5, 4, 6, 7, 15] 200 (by decide +kernel)

set_option maxRecDepth 100000 in
def l107 := certifiedLeaf hA [5, 4, 7, 0] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l108 := certifiedLeaf hA [5, 4, 7, 6, 0] 536 (by decide +kernel)

set_option maxRecDepth 100000 in
def l109 := certifiedLeaf hA [5, 4, 7, 6, 1] 804 (by decide +kernel)

set_option maxRecDepth 100000 in
def l110 := certifiedLeaf hA [5, 4, 7, 6, 2] 924 (by decide +kernel)

set_option maxRecDepth 100000 in
def l111 := certifiedLeaf hA [5, 4, 7, 6, 3] 756 (by decide +kernel)

set_option maxRecDepth 100000 in
def l112 := certifiedLeaf hA [5, 4, 7, 6, 8] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l113 := certifiedLeaf hA [5, 4, 7, 6, 9] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l114 := certifiedLeaf hA [5, 4, 7, 6, 10] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l115 := certifiedLeaf hA [5, 4, 7, 6, 11] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l116 := certifiedLeaf hA [5, 4, 7, 6, 12] 420 (by decide +kernel)

set_option maxRecDepth 100000 in
def l117 := certifiedLeaf hA [5, 4, 7, 6, 13] 420 (by decide +kernel)

set_option maxRecDepth 100000 in
def l118 := certifiedLeaf hA [5, 4, 7, 6, 14] 300 (by decide +kernel)

set_option maxRecDepth 100000 in
def l119 := certifiedLeaf hA [5, 4, 7, 6, 15] 200 (by decide +kernel)

set_option maxRecDepth 100000 in
def l120 := certifiedLeaf hA [5, 6] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l121 := certifiedLeaf hA [5, 7, 0] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l122 := certifiedLeaf hA [5, 7, 1] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l123 := certifiedLeaf hA [5, 7, 4, 0] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l124 := certifiedLeaf hA [5, 7, 4, 6, 0] 536 (by decide +kernel)

set_option maxRecDepth 100000 in
def l125 := certifiedLeaf hA [5, 7, 4, 6, 1] 804 (by decide +kernel)

set_option maxRecDepth 100000 in
def l126 := certifiedLeaf hA [5, 7, 4, 6, 2] 924 (by decide +kernel)

set_option maxRecDepth 100000 in
def l127 := certifiedLeaf hA [5, 7, 4, 6, 3] 756 (by decide +kernel)

set_option maxRecDepth 100000 in
def l128 := certifiedLeaf hA [5, 7, 4, 6, 8] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l129 := certifiedLeaf hA [5, 7, 4, 6, 9] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l130 := certifiedLeaf hA [5, 7, 4, 6, 10] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l131 := certifiedLeaf hA [5, 7, 4, 6, 11] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l132 := certifiedLeaf hA [5, 7, 4, 6, 12] 420 (by decide +kernel)

set_option maxRecDepth 100000 in
def l133 := certifiedLeaf hA [5, 7, 4, 6, 13] 420 (by decide +kernel)

set_option maxRecDepth 100000 in
def l134 := certifiedLeaf hA [5, 7, 4, 6, 14] 300 (by decide +kernel)

set_option maxRecDepth 100000 in
def l135 := certifiedLeaf hA [5, 7, 4, 6, 15] 200 (by decide +kernel)

set_option maxRecDepth 100000 in
def l136 := certifiedLeaf hA [5, 7, 6] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l137 := certifiedLeaf hA [5, 8] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l138 := certifiedLeaf hA [5, 9] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l139 := certifiedLeaf hA [5, 10] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l140 := certifiedLeaf hA [5, 11] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l141 := certifiedLeaf hA [5, 12] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l142 := certifiedLeaf hA [5, 13] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l143 := certifiedLeaf hA [5, 14] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l144 := certifiedLeaf hA [5, 15] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l145 := certifiedLeaf hA [6, 0] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l146 := certifiedLeaf hA [6, 2] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l147 := certifiedLeaf hA [6, 4, 0] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l148 := certifiedLeaf hA [6, 4, 1] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l149 := certifiedLeaf hA [6, 4, 7, 0] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l150 := certifiedLeaf hA [6, 4, 7, 5, 0] 536 (by decide +kernel)

set_option maxRecDepth 100000 in
def l151 := certifiedLeaf hA [6, 4, 7, 5, 1] 804 (by decide +kernel)

set_option maxRecDepth 100000 in
def l152 := certifiedLeaf hA [6, 4, 7, 5, 2] 924 (by decide +kernel)

set_option maxRecDepth 100000 in
def l153 := certifiedLeaf hA [6, 4, 7, 5, 3] 756 (by decide +kernel)

set_option maxRecDepth 100000 in
def l154 := certifiedLeaf hA [6, 4, 7, 5, 8] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l155 := certifiedLeaf hA [6, 4, 7, 5, 9] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l156 := certifiedLeaf hA [6, 4, 7, 5, 10] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l157 := certifiedLeaf hA [6, 4, 7, 5, 11] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l158 := certifiedLeaf hA [6, 4, 7, 5, 12] 420 (by decide +kernel)

set_option maxRecDepth 100000 in
def l159 := certifiedLeaf hA [6, 4, 7, 5, 13] 420 (by decide +kernel)

set_option maxRecDepth 100000 in
def l160 := certifiedLeaf hA [6, 4, 7, 5, 14] 300 (by decide +kernel)

set_option maxRecDepth 100000 in
def l161 := certifiedLeaf hA [6, 4, 7, 5, 15] 200 (by decide +kernel)

set_option maxRecDepth 100000 in
def l162 := certifiedLeaf hA [6, 7, 0] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l163 := certifiedLeaf hA [6, 7, 1] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l164 := certifiedLeaf hA [6, 7, 4, 0] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l165 := certifiedLeaf hA [6, 7, 4, 5, 0] 536 (by decide +kernel)

set_option maxRecDepth 100000 in
def l166 := certifiedLeaf hA [6, 7, 4, 5, 1] 804 (by decide +kernel)

set_option maxRecDepth 100000 in
def l167 := certifiedLeaf hA [6, 7, 4, 5, 2] 924 (by decide +kernel)

set_option maxRecDepth 100000 in
def l168 := certifiedLeaf hA [6, 7, 4, 5, 3] 756 (by decide +kernel)

set_option maxRecDepth 100000 in
def l169 := certifiedLeaf hA [6, 7, 4, 5, 8] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l170 := certifiedLeaf hA [6, 7, 4, 5, 9] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l171 := certifiedLeaf hA [6, 7, 4, 5, 10] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l172 := certifiedLeaf hA [6, 7, 4, 5, 11] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l173 := certifiedLeaf hA [6, 7, 4, 5, 12] 420 (by decide +kernel)

set_option maxRecDepth 100000 in
def l174 := certifiedLeaf hA [6, 7, 4, 5, 13] 420 (by decide +kernel)

set_option maxRecDepth 100000 in
def l175 := certifiedLeaf hA [6, 7, 4, 5, 14] 300 (by decide +kernel)

set_option maxRecDepth 100000 in
def l176 := certifiedLeaf hA [6, 7, 4, 5, 15] 200 (by decide +kernel)

set_option maxRecDepth 100000 in
def l177 := certifiedLeaf hA [6, 7, 5, 0] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l178 := certifiedLeaf hA [6, 7, 5, 4, 0] 536 (by decide +kernel)

set_option maxRecDepth 100000 in
def l179 := certifiedLeaf hA [6, 7, 5, 4, 1] 804 (by decide +kernel)

set_option maxRecDepth 100000 in
def l180 := certifiedLeaf hA [6, 7, 5, 4, 2] 924 (by decide +kernel)

set_option maxRecDepth 100000 in
def l181 := certifiedLeaf hA [6, 7, 5, 4, 3] 756 (by decide +kernel)

set_option maxRecDepth 100000 in
def l182 := certifiedLeaf hA [6, 7, 5, 4, 8] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l183 := certifiedLeaf hA [6, 7, 5, 4, 9] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l184 := certifiedLeaf hA [6, 7, 5, 4, 10] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l185 := certifiedLeaf hA [6, 7, 5, 4, 11] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l186 := certifiedLeaf hA [6, 7, 5, 4, 12] 420 (by decide +kernel)

set_option maxRecDepth 100000 in
def l187 := certifiedLeaf hA [6, 7, 5, 4, 13] 420 (by decide +kernel)

set_option maxRecDepth 100000 in
def l188 := certifiedLeaf hA [6, 7, 5, 4, 14] 300 (by decide +kernel)

set_option maxRecDepth 100000 in
def l189 := certifiedLeaf hA [6, 7, 5, 4, 15] 200 (by decide +kernel)

set_option maxRecDepth 100000 in
def l190 := certifiedLeaf hA [6, 7, 5, 8] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l191 := certifiedLeaf hA [6, 7, 5, 9] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l192 := certifiedLeaf hA [6, 7, 5, 10] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l193 := certifiedLeaf hA [6, 7, 5, 11] 536 (by decide +kernel)

set_option maxRecDepth 100000 in
def l194 := certifiedLeaf hA [6, 7, 5, 12] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l195 := certifiedLeaf hA [6, 7, 5, 13] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l196 := certifiedLeaf hA [6, 7, 5, 14] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l197 := certifiedLeaf hA [6, 7, 5, 15] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l198 := certifiedLeaf hA [6, 7, 8] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l199 := certifiedLeaf hA [6, 7, 9] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l200 := certifiedLeaf hA [6, 7, 10] 1608 (by decide +kernel)

set_option maxRecDepth 100000 in
def l201 := certifiedLeaf hA [6, 7, 11] 1072 (by decide +kernel)

set_option maxRecDepth 100000 in
def l202 := certifiedLeaf hA [6, 7, 12] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l203 := certifiedLeaf hA [6, 7, 13] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l204 := certifiedLeaf hA [6, 7, 14] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l205 := certifiedLeaf hA [6, 7, 15] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l206 := certifiedLeaf hA [7, 0] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l207 := certifiedLeaf hA [7, 2] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l208 := certifiedLeaf hA [7, 4] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l209 := certifiedLeaf hA [7, 6, 0] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l210 := certifiedLeaf hA [7, 6, 1] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l211 := certifiedLeaf hA [7, 6, 4, 0] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l212 := certifiedLeaf hA [7, 6, 4, 5, 0] 536 (by decide +kernel)

set_option maxRecDepth 100000 in
def l213 := certifiedLeaf hA [7, 6, 4, 5, 1] 804 (by decide +kernel)

set_option maxRecDepth 100000 in
def l214 := certifiedLeaf hA [7, 6, 4, 5, 2] 924 (by decide +kernel)

set_option maxRecDepth 100000 in
def l215 := certifiedLeaf hA [7, 6, 4, 5, 3] 756 (by decide +kernel)

set_option maxRecDepth 100000 in
def l216 := certifiedLeaf hA [7, 6, 4, 5, 8] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l217 := certifiedLeaf hA [7, 6, 4, 5, 9] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l218 := certifiedLeaf hA [7, 6, 4, 5, 10] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l219 := certifiedLeaf hA [7, 6, 4, 5, 11] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l220 := certifiedLeaf hA [7, 6, 4, 5, 12] 420 (by decide +kernel)

set_option maxRecDepth 100000 in
def l221 := certifiedLeaf hA [7, 6, 4, 5, 13] 420 (by decide +kernel)

set_option maxRecDepth 100000 in
def l222 := certifiedLeaf hA [7, 6, 4, 5, 14] 300 (by decide +kernel)

set_option maxRecDepth 100000 in
def l223 := certifiedLeaf hA [7, 6, 4, 5, 15] 200 (by decide +kernel)

set_option maxRecDepth 100000 in
def l224 := certifiedLeaf hA [7, 6, 5, 0] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l225 := certifiedLeaf hA [7, 6, 5, 4, 0] 536 (by decide +kernel)

set_option maxRecDepth 100000 in
def l226 := certifiedLeaf hA [7, 6, 5, 4, 1] 804 (by decide +kernel)

set_option maxRecDepth 100000 in
def l227 := certifiedLeaf hA [7, 6, 5, 4, 2] 924 (by decide +kernel)

set_option maxRecDepth 100000 in
def l228 := certifiedLeaf hA [7, 6, 5, 4, 3] 756 (by decide +kernel)

set_option maxRecDepth 100000 in
def l229 := certifiedLeaf hA [7, 6, 5, 4, 8] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l230 := certifiedLeaf hA [7, 6, 5, 4, 9] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l231 := certifiedLeaf hA [7, 6, 5, 4, 10] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l232 := certifiedLeaf hA [7, 6, 5, 4, 11] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l233 := certifiedLeaf hA [7, 6, 5, 4, 12] 420 (by decide +kernel)

set_option maxRecDepth 100000 in
def l234 := certifiedLeaf hA [7, 6, 5, 4, 13] 420 (by decide +kernel)

set_option maxRecDepth 100000 in
def l235 := certifiedLeaf hA [7, 6, 5, 4, 14] 300 (by decide +kernel)

set_option maxRecDepth 100000 in
def l236 := certifiedLeaf hA [7, 6, 5, 4, 15] 200 (by decide +kernel)

set_option maxRecDepth 100000 in
def l237 := certifiedLeaf hA [7, 6, 5, 8] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l238 := certifiedLeaf hA [7, 6, 5, 9] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l239 := certifiedLeaf hA [7, 6, 5, 10] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l240 := certifiedLeaf hA [7, 6, 5, 11] 536 (by decide +kernel)

set_option maxRecDepth 100000 in
def l241 := certifiedLeaf hA [7, 6, 5, 12] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l242 := certifiedLeaf hA [7, 6, 5, 13] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l243 := certifiedLeaf hA [7, 6, 5, 14] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l244 := certifiedLeaf hA [7, 6, 5, 15] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l245 := certifiedLeaf hA [7, 6, 8] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l246 := certifiedLeaf hA [7, 6, 9] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l247 := certifiedLeaf hA [7, 6, 10] 1608 (by decide +kernel)

set_option maxRecDepth 100000 in
def l248 := certifiedLeaf hA [7, 6, 11] 1072 (by decide +kernel)

set_option maxRecDepth 100000 in
def l249 := certifiedLeaf hA [7, 6, 12] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l250 := certifiedLeaf hA [7, 6, 13] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l251 := certifiedLeaf hA [7, 6, 14] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l252 := certifiedLeaf hA [7, 6, 15] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l253 := certifiedLeaf hA [7, 8] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l254 := certifiedLeaf hA [7, 9, 0] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l255 := certifiedLeaf hA [7, 9, 1] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l256 := certifiedLeaf hA [7, 9, 4] 536 (by decide +kernel)

set_option maxRecDepth 100000 in
def l257 := certifiedLeaf hA [7, 9, 5] 804 (by decide +kernel)

set_option maxRecDepth 100000 in
def l258 := certifiedLeaf hA [7, 9, 8] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l259 := certifiedLeaf hA [7, 9, 10] 804 (by decide +kernel)

set_option maxRecDepth 100000 in
def l260 := certifiedLeaf hA [7, 9, 11] 536 (by decide +kernel)

set_option maxRecDepth 100000 in
def l261 := certifiedLeaf hA [7, 10] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l262 := certifiedLeaf hA [7, 11] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l263 := certifiedLeaf hA [7, 12] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l264 := certifiedLeaf hA [7, 13] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l265 := certifiedLeaf hA [7, 14] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l266 := certifiedLeaf hA [7, 15] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l267 := certifiedLeaf hA [8, 0] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l268 := certifiedLeaf hA [8, 2] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l269 := certifiedLeaf hA [8, 4] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l270 := certifiedLeaf hA [8, 6, 0] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l271 := certifiedLeaf hA [8, 6, 1] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l272 := certifiedLeaf hA [8, 6, 4] 536 (by decide +kernel)

set_option maxRecDepth 100000 in
def l273 := certifiedLeaf hA [8, 6, 5] 804 (by decide +kernel)

set_option maxRecDepth 100000 in
def l274 := certifiedLeaf hA [8, 6, 10] 804 (by decide +kernel)

set_option maxRecDepth 100000 in
def l275 := certifiedLeaf hA [8, 6, 11] 536 (by decide +kernel)

set_option maxRecDepth 100000 in
def l276 := certifiedLeaf hA [8, 9, 0] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l277 := certifiedLeaf hA [8, 9, 1] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l278 := certifiedLeaf hA [8, 9, 4] 1072 (by decide +kernel)

set_option maxRecDepth 100000 in
def l279 := certifiedLeaf hA [8, 9, 5] 1608 (by decide +kernel)

set_option maxRecDepth 100000 in
def l280 := certifiedLeaf hA [8, 9, 10, 0] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l281 := certifiedLeaf hA [8, 9, 10, 4] 536 (by decide +kernel)

set_option maxRecDepth 100000 in
def l282 := certifiedLeaf hA [8, 9, 10, 11, 0] 200 (by decide +kernel)

set_option maxRecDepth 100000 in
def l283 := certifiedLeaf hA [8, 9, 10, 11, 1] 300 (by decide +kernel)

set_option maxRecDepth 100000 in
def l284 := certifiedLeaf hA [8, 9, 10, 11, 2] 420 (by decide +kernel)

set_option maxRecDepth 100000 in
def l285 := certifiedLeaf hA [8, 9, 10, 11, 3] 420 (by decide +kernel)

set_option maxRecDepth 100000 in
def l286 := certifiedLeaf hA [8, 9, 10, 11, 12] 756 (by decide +kernel)

set_option maxRecDepth 100000 in
def l287 := certifiedLeaf hA [8, 9, 10, 11, 13] 924 (by decide +kernel)

set_option maxRecDepth 100000 in
def l288 := certifiedLeaf hA [8, 9, 10, 11, 14] 804 (by decide +kernel)

set_option maxRecDepth 100000 in
def l289 := certifiedLeaf hA [8, 9, 10, 11, 15] 536 (by decide +kernel)

set_option maxRecDepth 100000 in
def l290 := certifiedLeaf hA [8, 9, 11, 0] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l291 := certifiedLeaf hA [8, 9, 11, 4] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l292 := certifiedLeaf hA [8, 9, 11, 10, 0] 200 (by decide +kernel)

set_option maxRecDepth 100000 in
def l293 := certifiedLeaf hA [8, 9, 11, 10, 1] 300 (by decide +kernel)

set_option maxRecDepth 100000 in
def l294 := certifiedLeaf hA [8, 9, 11, 10, 2] 420 (by decide +kernel)

set_option maxRecDepth 100000 in
def l295 := certifiedLeaf hA [8, 9, 11, 10, 3] 420 (by decide +kernel)

set_option maxRecDepth 100000 in
def l296 := certifiedLeaf hA [8, 9, 11, 10, 12] 756 (by decide +kernel)

set_option maxRecDepth 100000 in
def l297 := certifiedLeaf hA [8, 9, 11, 10, 13] 924 (by decide +kernel)

set_option maxRecDepth 100000 in
def l298 := certifiedLeaf hA [8, 9, 11, 10, 14] 804 (by decide +kernel)

set_option maxRecDepth 100000 in
def l299 := certifiedLeaf hA [8, 9, 11, 10, 15] 536 (by decide +kernel)

set_option maxRecDepth 100000 in
def l300 := certifiedLeaf hA [9, 0] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l301 := certifiedLeaf hA [9, 2] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l302 := certifiedLeaf hA [9, 4] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l303 := certifiedLeaf hA [9, 6] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l304 := certifiedLeaf hA [9, 8, 0] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l305 := certifiedLeaf hA [9, 8, 1] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l306 := certifiedLeaf hA [9, 8, 4] 1072 (by decide +kernel)

set_option maxRecDepth 100000 in
def l307 := certifiedLeaf hA [9, 8, 5] 1608 (by decide +kernel)

set_option maxRecDepth 100000 in
def l308 := certifiedLeaf hA [9, 8, 10, 0] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l309 := certifiedLeaf hA [9, 8, 10, 4] 536 (by decide +kernel)

set_option maxRecDepth 100000 in
def l310 := certifiedLeaf hA [9, 8, 10, 11, 0] 200 (by decide +kernel)

set_option maxRecDepth 100000 in
def l311 := certifiedLeaf hA [9, 8, 10, 11, 1] 300 (by decide +kernel)

set_option maxRecDepth 100000 in
def l312 := certifiedLeaf hA [9, 8, 10, 11, 2] 420 (by decide +kernel)

set_option maxRecDepth 100000 in
def l313 := certifiedLeaf hA [9, 8, 10, 11, 3] 420 (by decide +kernel)

set_option maxRecDepth 100000 in
def l314 := certifiedLeaf hA [9, 8, 10, 11, 12] 756 (by decide +kernel)

set_option maxRecDepth 100000 in
def l315 := certifiedLeaf hA [9, 8, 10, 11, 13] 924 (by decide +kernel)

set_option maxRecDepth 100000 in
def l316 := certifiedLeaf hA [9, 8, 10, 11, 14] 804 (by decide +kernel)

set_option maxRecDepth 100000 in
def l317 := certifiedLeaf hA [9, 8, 10, 11, 15] 536 (by decide +kernel)

set_option maxRecDepth 100000 in
def l318 := certifiedLeaf hA [9, 8, 11, 0] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l319 := certifiedLeaf hA [9, 8, 11, 4] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l320 := certifiedLeaf hA [9, 8, 11, 10, 0] 200 (by decide +kernel)

set_option maxRecDepth 100000 in
def l321 := certifiedLeaf hA [9, 8, 11, 10, 1] 300 (by decide +kernel)

set_option maxRecDepth 100000 in
def l322 := certifiedLeaf hA [9, 8, 11, 10, 2] 420 (by decide +kernel)

set_option maxRecDepth 100000 in
def l323 := certifiedLeaf hA [9, 8, 11, 10, 3] 420 (by decide +kernel)

set_option maxRecDepth 100000 in
def l324 := certifiedLeaf hA [9, 8, 11, 10, 12] 756 (by decide +kernel)

set_option maxRecDepth 100000 in
def l325 := certifiedLeaf hA [9, 8, 11, 10, 13] 924 (by decide +kernel)

set_option maxRecDepth 100000 in
def l326 := certifiedLeaf hA [9, 8, 11, 10, 14] 804 (by decide +kernel)

set_option maxRecDepth 100000 in
def l327 := certifiedLeaf hA [9, 8, 11, 10, 15] 536 (by decide +kernel)

set_option maxRecDepth 100000 in
def l328 := certifiedLeaf hA [9, 10] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l329 := certifiedLeaf hA [9, 11, 0] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l330 := certifiedLeaf hA [9, 11, 1] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l331 := certifiedLeaf hA [9, 11, 4] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l332 := certifiedLeaf hA [9, 11, 5] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l333 := certifiedLeaf hA [9, 11, 8, 0] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l334 := certifiedLeaf hA [9, 11, 8, 4] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l335 := certifiedLeaf hA [9, 11, 8, 10, 0] 200 (by decide +kernel)

set_option maxRecDepth 100000 in
def l336 := certifiedLeaf hA [9, 11, 8, 10, 1] 300 (by decide +kernel)

set_option maxRecDepth 100000 in
def l337 := certifiedLeaf hA [9, 11, 8, 10, 2] 420 (by decide +kernel)

set_option maxRecDepth 100000 in
def l338 := certifiedLeaf hA [9, 11, 8, 10, 3] 420 (by decide +kernel)

set_option maxRecDepth 100000 in
def l339 := certifiedLeaf hA [9, 11, 8, 10, 12] 756 (by decide +kernel)

set_option maxRecDepth 100000 in
def l340 := certifiedLeaf hA [9, 11, 8, 10, 13] 924 (by decide +kernel)

set_option maxRecDepth 100000 in
def l341 := certifiedLeaf hA [9, 11, 8, 10, 14] 804 (by decide +kernel)

set_option maxRecDepth 100000 in
def l342 := certifiedLeaf hA [9, 11, 8, 10, 15] 536 (by decide +kernel)

set_option maxRecDepth 100000 in
def l343 := certifiedLeaf hA [9, 11, 10] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l344 := certifiedLeaf hA [9, 12] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l345 := certifiedLeaf hA [9, 13] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l346 := certifiedLeaf hA [9, 14] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l347 := certifiedLeaf hA [9, 15] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l348 := certifiedLeaf hA [10, 0] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l349 := certifiedLeaf hA [10, 2] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l350 := certifiedLeaf hA [10, 4] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l351 := certifiedLeaf hA [10, 6] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l352 := certifiedLeaf hA [10, 8, 0] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l353 := certifiedLeaf hA [10, 8, 1] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l354 := certifiedLeaf hA [10, 8, 4] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l355 := certifiedLeaf hA [10, 8, 5] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l356 := certifiedLeaf hA [10, 8, 11, 0] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l357 := certifiedLeaf hA [10, 8, 11, 4] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l358 := certifiedLeaf hA [10, 8, 11, 9, 0] 200 (by decide +kernel)

set_option maxRecDepth 100000 in
def l359 := certifiedLeaf hA [10, 8, 11, 9, 1] 300 (by decide +kernel)

set_option maxRecDepth 100000 in
def l360 := certifiedLeaf hA [10, 8, 11, 9, 2] 420 (by decide +kernel)

set_option maxRecDepth 100000 in
def l361 := certifiedLeaf hA [10, 8, 11, 9, 3] 420 (by decide +kernel)

set_option maxRecDepth 100000 in
def l362 := certifiedLeaf hA [10, 8, 11, 9, 12] 756 (by decide +kernel)

set_option maxRecDepth 100000 in
def l363 := certifiedLeaf hA [10, 8, 11, 9, 13] 924 (by decide +kernel)

set_option maxRecDepth 100000 in
def l364 := certifiedLeaf hA [10, 8, 11, 9, 14] 804 (by decide +kernel)

set_option maxRecDepth 100000 in
def l365 := certifiedLeaf hA [10, 8, 11, 9, 15] 536 (by decide +kernel)

set_option maxRecDepth 100000 in
def l366 := certifiedLeaf hA [10, 11, 0] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l367 := certifiedLeaf hA [10, 11, 1] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l368 := certifiedLeaf hA [10, 11, 4] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l369 := certifiedLeaf hA [10, 11, 5] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l370 := certifiedLeaf hA [10, 11, 8, 0] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l371 := certifiedLeaf hA [10, 11, 8, 4] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l372 := certifiedLeaf hA [10, 11, 8, 9, 0] 200 (by decide +kernel)

set_option maxRecDepth 100000 in
def l373 := certifiedLeaf hA [10, 11, 8, 9, 1] 300 (by decide +kernel)

set_option maxRecDepth 100000 in
def l374 := certifiedLeaf hA [10, 11, 8, 9, 2] 420 (by decide +kernel)

set_option maxRecDepth 100000 in
def l375 := certifiedLeaf hA [10, 11, 8, 9, 3] 420 (by decide +kernel)

set_option maxRecDepth 100000 in
def l376 := certifiedLeaf hA [10, 11, 8, 9, 12] 756 (by decide +kernel)

set_option maxRecDepth 100000 in
def l377 := certifiedLeaf hA [10, 11, 8, 9, 13] 924 (by decide +kernel)

set_option maxRecDepth 100000 in
def l378 := certifiedLeaf hA [10, 11, 8, 9, 14] 804 (by decide +kernel)

set_option maxRecDepth 100000 in
def l379 := certifiedLeaf hA [10, 11, 8, 9, 15] 536 (by decide +kernel)

set_option maxRecDepth 100000 in
def l380 := certifiedLeaf hA [10, 11, 9, 0] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l381 := certifiedLeaf hA [10, 11, 9, 4] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l382 := certifiedLeaf hA [10, 11, 9, 8, 0] 200 (by decide +kernel)

set_option maxRecDepth 100000 in
def l383 := certifiedLeaf hA [10, 11, 9, 8, 1] 300 (by decide +kernel)

set_option maxRecDepth 100000 in
def l384 := certifiedLeaf hA [10, 11, 9, 8, 2] 420 (by decide +kernel)

set_option maxRecDepth 100000 in
def l385 := certifiedLeaf hA [10, 11, 9, 8, 3] 420 (by decide +kernel)

set_option maxRecDepth 100000 in
def l386 := certifiedLeaf hA [10, 11, 9, 8, 12] 756 (by decide +kernel)

set_option maxRecDepth 100000 in
def l387 := certifiedLeaf hA [10, 11, 9, 8, 13] 924 (by decide +kernel)

set_option maxRecDepth 100000 in
def l388 := certifiedLeaf hA [10, 11, 9, 8, 14] 804 (by decide +kernel)

set_option maxRecDepth 100000 in
def l389 := certifiedLeaf hA [10, 11, 9, 8, 15] 536 (by decide +kernel)

set_option maxRecDepth 100000 in
def l390 := certifiedLeaf hA [10, 11, 9, 12] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l391 := certifiedLeaf hA [10, 11, 9, 13] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l392 := certifiedLeaf hA [10, 11, 9, 14] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l393 := certifiedLeaf hA [10, 11, 9, 15] 536 (by decide +kernel)

set_option maxRecDepth 100000 in
def l394 := certifiedLeaf hA [10, 11, 12] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l395 := certifiedLeaf hA [10, 11, 13] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l396 := certifiedLeaf hA [10, 11, 14] 1608 (by decide +kernel)

set_option maxRecDepth 100000 in
def l397 := certifiedLeaf hA [10, 11, 15] 1072 (by decide +kernel)

set_option maxRecDepth 100000 in
def l398 := certifiedLeaf hA [11, 0] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l399 := certifiedLeaf hA [11, 2] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l400 := certifiedLeaf hA [11, 4] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l401 := certifiedLeaf hA [11, 6] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l402 := certifiedLeaf hA [11, 8] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l403 := certifiedLeaf hA [11, 10, 0] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l404 := certifiedLeaf hA [11, 10, 1] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l405 := certifiedLeaf hA [11, 10, 4] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l406 := certifiedLeaf hA [11, 10, 5] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l407 := certifiedLeaf hA [11, 10, 8, 0] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l408 := certifiedLeaf hA [11, 10, 8, 4] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l409 := certifiedLeaf hA [11, 10, 8, 9, 0] 200 (by decide +kernel)

set_option maxRecDepth 100000 in
def l410 := certifiedLeaf hA [11, 10, 8, 9, 1] 300 (by decide +kernel)

set_option maxRecDepth 100000 in
def l411 := certifiedLeaf hA [11, 10, 8, 9, 2] 420 (by decide +kernel)

set_option maxRecDepth 100000 in
def l412 := certifiedLeaf hA [11, 10, 8, 9, 3] 420 (by decide +kernel)

set_option maxRecDepth 100000 in
def l413 := certifiedLeaf hA [11, 10, 8, 9, 12] 756 (by decide +kernel)

set_option maxRecDepth 100000 in
def l414 := certifiedLeaf hA [11, 10, 8, 9, 13] 924 (by decide +kernel)

set_option maxRecDepth 100000 in
def l415 := certifiedLeaf hA [11, 10, 8, 9, 14] 804 (by decide +kernel)

set_option maxRecDepth 100000 in
def l416 := certifiedLeaf hA [11, 10, 8, 9, 15] 536 (by decide +kernel)

set_option maxRecDepth 100000 in
def l417 := certifiedLeaf hA [11, 10, 9, 0] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l418 := certifiedLeaf hA [11, 10, 9, 4] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l419 := certifiedLeaf hA [11, 10, 9, 8, 0] 200 (by decide +kernel)

set_option maxRecDepth 100000 in
def l420 := certifiedLeaf hA [11, 10, 9, 8, 1] 300 (by decide +kernel)

set_option maxRecDepth 100000 in
def l421 := certifiedLeaf hA [11, 10, 9, 8, 2] 420 (by decide +kernel)

set_option maxRecDepth 100000 in
def l422 := certifiedLeaf hA [11, 10, 9, 8, 3] 420 (by decide +kernel)

set_option maxRecDepth 100000 in
def l423 := certifiedLeaf hA [11, 10, 9, 8, 12] 756 (by decide +kernel)

set_option maxRecDepth 100000 in
def l424 := certifiedLeaf hA [11, 10, 9, 8, 13] 924 (by decide +kernel)

set_option maxRecDepth 100000 in
def l425 := certifiedLeaf hA [11, 10, 9, 8, 14] 804 (by decide +kernel)

set_option maxRecDepth 100000 in
def l426 := certifiedLeaf hA [11, 10, 9, 8, 15] 536 (by decide +kernel)

set_option maxRecDepth 100000 in
def l427 := certifiedLeaf hA [11, 10, 9, 12] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l428 := certifiedLeaf hA [11, 10, 9, 13] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l429 := certifiedLeaf hA [11, 10, 9, 14] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l430 := certifiedLeaf hA [11, 10, 9, 15] 536 (by decide +kernel)

set_option maxRecDepth 100000 in
def l431 := certifiedLeaf hA [11, 10, 12] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l432 := certifiedLeaf hA [11, 10, 13] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l433 := certifiedLeaf hA [11, 10, 14] 1608 (by decide +kernel)

set_option maxRecDepth 100000 in
def l434 := certifiedLeaf hA [11, 10, 15] 1072 (by decide +kernel)

set_option maxRecDepth 100000 in
def l435 := certifiedLeaf hA [11, 12] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l436 := certifiedLeaf hA [11, 13] 2680 (by decide +kernel)

set_option maxRecDepth 100000 in
def l437 := certifiedLeaf hA [11, 14] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l438 := certifiedLeaf hA [11, 15] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l439 := certifiedLeaf hA [12, 0] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l440 := certifiedLeaf hA [12, 2] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l441 := certifiedLeaf hA [12, 4] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l442 := certifiedLeaf hA [12, 6] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l443 := certifiedLeaf hA [12, 8] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l444 := certifiedLeaf hA [12, 10] 2680 (by decide +kernel)

set_option maxRecDepth 100000 in
def l445 := certifiedLeaf hA [12, 13, 0] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l446 := certifiedLeaf hA [12, 13, 1] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l447 := certifiedLeaf hA [12, 13, 4] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l448 := certifiedLeaf hA [12, 13, 5] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l449 := certifiedLeaf hA [12, 13, 8] 1072 (by decide +kernel)

set_option maxRecDepth 100000 in
def l450 := certifiedLeaf hA [12, 13, 9] 1608 (by decide +kernel)

set_option maxRecDepth 100000 in
def l451 := certifiedLeaf hA [12, 13, 14] 3216 (by decide +kernel)

set_option maxRecDepth 100000 in
def l452 := certifiedLeaf hA [12, 13, 15] 2680 (by decide +kernel)

set_option maxRecDepth 100000 in
def l453 := certifiedLeaf hA [13, 0] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l454 := certifiedLeaf hA [13, 2] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l455 := certifiedLeaf hA [13, 4] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l456 := certifiedLeaf hA [13, 6] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l457 := certifiedLeaf hA [13, 8] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l458 := certifiedLeaf hA [13, 10] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l459 := certifiedLeaf hA [13, 12, 0] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l460 := certifiedLeaf hA [13, 12, 1] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l461 := certifiedLeaf hA [13, 12, 4] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l462 := certifiedLeaf hA [13, 12, 5] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l463 := certifiedLeaf hA [13, 12, 8] 1072 (by decide +kernel)

set_option maxRecDepth 100000 in
def l464 := certifiedLeaf hA [13, 12, 9] 1608 (by decide +kernel)

set_option maxRecDepth 100000 in
def l465 := certifiedLeaf hA [13, 12, 14] 3216 (by decide +kernel)

set_option maxRecDepth 100000 in
def l466 := certifiedLeaf hA [13, 12, 15] 2680 (by decide +kernel)

set_option maxRecDepth 100000 in
def l467 := certifiedLeaf hA [13, 14] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l468 := certifiedLeaf hA [13, 15] 2680 (by decide +kernel)

set_option maxRecDepth 100000 in
def l469 := certifiedLeaf hA [14, 0] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l470 := certifiedLeaf hA [14, 2] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l471 := certifiedLeaf hA [14, 4] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l472 := certifiedLeaf hA [14, 6] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l473 := certifiedLeaf hA [14, 8] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l474 := certifiedLeaf hA [14, 10] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l475 := certifiedLeaf hA [14, 12] 2680 (by decide +kernel)

set_option maxRecDepth 100000 in
def l476 := certifiedLeaf hA [14, 15, 0] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l477 := certifiedLeaf hA [14, 15, 1] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l478 := certifiedLeaf hA [14, 15, 4] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l479 := certifiedLeaf hA [14, 15, 5] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l480 := certifiedLeaf hA [14, 15, 8] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l481 := certifiedLeaf hA [14, 15, 9] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l482 := certifiedLeaf hA [14, 15, 12] 2680 (by decide +kernel)

set_option maxRecDepth 100000 in
def l483 := certifiedLeaf hA [14, 15, 13] 2680 (by decide +kernel)

set_option maxRecDepth 100000 in
def l484 := certifiedLeaf hA [15, 0] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l485 := certifiedLeaf hA [15, 2] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l486 := certifiedLeaf hA [15, 4] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l487 := certifiedLeaf hA [15, 6] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l488 := certifiedLeaf hA [15, 8] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l489 := certifiedLeaf hA [15, 10] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l490 := certifiedLeaf hA [15, 12] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l491 := certifiedLeaf hA [15, 14, 0] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l492 := certifiedLeaf hA [15, 14, 1] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l493 := certifiedLeaf hA [15, 14, 4] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l494 := certifiedLeaf hA [15, 14, 5] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l495 := certifiedLeaf hA [15, 14, 8] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l496 := certifiedLeaf hA [15, 14, 9] 0 (by decide +kernel)

set_option maxRecDepth 100000 in
def l497 := certifiedLeaf hA [15, 14, 12] 2680 (by decide +kernel)

set_option maxRecDepth 100000 in
def l498 := certifiedLeaf hA [15, 14, 13] 2680 (by decide +kernel)

def L : List (List ℕ × ℕ) := [([0, 1, 2], 2680), ([0, 1, 3], 2680), ([1, 0, 2], 2680), ([1, 0, 3], 2680), ([1, 2], 0), ([1, 3], 2680), ([1, 4], 0), ([1, 5], 0), ([1, 6], 0), ([1, 7], 0), ([1, 8], 0), ([1, 9], 0), ([1, 10], 0), ([1, 11], 0), ([1, 12], 0), ([1, 13], 0), ([1, 14], 0), ([1, 15], 0), ([2, 0], 2680), ([2, 3, 0], 2680), ([2, 3, 1], 3216), ([2, 3, 4], 0), ([2, 3, 5], 0), ([2, 3, 6], 1608), ([2, 3, 7], 1072), ([2, 3, 8], 0), ([2, 3, 9], 0), ([2, 3, 10], 0), ([2, 3, 11], 0), ([2, 3, 12], 0), ([2, 3, 13], 0), ([2, 3, 14], 0), ([2, 3, 15], 0), ([3, 0], 0), ([3, 2, 0], 2680), ([3, 2, 1], 3216), ([3, 2, 4], 0), ([3, 2, 5], 0), ([3, 2, 6], 1608), ([3, 2, 7], 1072), ([3, 2, 8], 0), ([3, 2, 9], 0), ([3, 2, 10], 0), ([3, 2, 11], 0), ([3, 2, 12], 0), ([3, 2, 13], 0), ([3, 2, 14], 0), ([3, 2, 15], 0), ([3, 4], 0), ([3, 5], 2680), ([3, 6], 0), ([3, 7], 0), ([3, 8], 0), ([3, 9], 0), ([3, 10], 0), ([3, 11], 0), ([3, 12], 0), ([3, 13], 0), ([3, 14], 0), ([3, 15], 0), ([4, 0], 0), ([4, 2], 2680), ([4, 5, 0], 1072), ([4, 5, 1], 1608), ([4, 5, 6, 0], 536), ([4, 5, 6, 7, 0], 536), ([4, 5, 6, 7, 1], 804), ([4, 5, 6, 7, 2], 924), ([4, 5, 6, 7, 3], 756), ([4, 5, 6, 7, 8], 0), ([4, 5, 6, 7, 9], 0), ([4, 5, 6, 7, 10], 0), ([4, 5, 6, 7, 11], 0), ([4, 5, 6, 7, 12], 420), ([4, 5, 6, 7, 13], 420), ([4, 5, 6, 7, 14], 300), ([4, 5, 6, 7, 15], 200), ([4, 5, 7, 0], 0), ([4, 5, 7, 6, 0], 536), ([4, 5, 7, 6, 1], 804), ([4, 5, 7, 6, 2], 924), ([4, 5, 7, 6, 3], 756), ([4, 5, 7, 6, 8], 0), ([4, 5, 7, 6, 9], 0), ([4, 5, 7, 6, 10], 0), ([4, 5, 7, 6, 11], 0), ([4, 5, 7, 6, 12], 420), ([4, 5, 7, 6, 13], 420), ([4, 5, 7, 6, 14], 300), ([4, 5, 7, 6, 15], 200), ([5, 0], 0), ([5, 2], 0), ([5, 4, 0], 1072), ([5, 4, 1], 1608), ([5, 4, 6, 0], 536), ([5, 4, 6, 7, 0], 536), ([5, 4, 6, 7, 1], 804), ([5, 4, 6, 7, 2], 924), ([5, 4, 6, 7, 3], 756), ([5, 4, 6, 7, 8], 0), ([5, 4, 6, 7, 9], 0), ([5, 4, 6, 7, 10], 0), ([5, 4, 6, 7, 11], 0), ([5, 4, 6, 7, 12], 420), ([5, 4, 6, 7, 13], 420), ([5, 4, 6, 7, 14], 300), ([5, 4, 6, 7, 15], 200), ([5, 4, 7, 0], 0), ([5, 4, 7, 6, 0], 536), ([5, 4, 7, 6, 1], 804), ([5, 4, 7, 6, 2], 924), ([5, 4, 7, 6, 3], 756), ([5, 4, 7, 6, 8], 0), ([5, 4, 7, 6, 9], 0), ([5, 4, 7, 6, 10], 0), ([5, 4, 7, 6, 11], 0), ([5, 4, 7, 6, 12], 420), ([5, 4, 7, 6, 13], 420), ([5, 4, 7, 6, 14], 300), ([5, 4, 7, 6, 15], 200), ([5, 6], 0), ([5, 7, 0], 0), ([5, 7, 1], 0), ([5, 7, 4, 0], 0), ([5, 7, 4, 6, 0], 536), ([5, 7, 4, 6, 1], 804), ([5, 7, 4, 6, 2], 924), ([5, 7, 4, 6, 3], 756), ([5, 7, 4, 6, 8], 0), ([5, 7, 4, 6, 9], 0), ([5, 7, 4, 6, 10], 0), ([5, 7, 4, 6, 11], 0), ([5, 7, 4, 6, 12], 420), ([5, 7, 4, 6, 13], 420), ([5, 7, 4, 6, 14], 300), ([5, 7, 4, 6, 15], 200), ([5, 7, 6], 0), ([5, 8], 0), ([5, 9], 0), ([5, 10], 0), ([5, 11], 0), ([5, 12], 0), ([5, 13], 0), ([5, 14], 0), ([5, 15], 0), ([6, 0], 0), ([6, 2], 0), ([6, 4, 0], 0), ([6, 4, 1], 0), ([6, 4, 7, 0], 0), ([6, 4, 7, 5, 0], 536), ([6, 4, 7, 5, 1], 804), ([6, 4, 7, 5, 2], 924), ([6, 4, 7, 5, 3], 756), ([6, 4, 7, 5, 8], 0), ([6, 4, 7, 5, 9], 0), ([6, 4, 7, 5, 10], 0), ([6, 4, 7, 5, 11], 0), ([6, 4, 7, 5, 12], 420), ([6, 4, 7, 5, 13], 420), ([6, 4, 7, 5, 14], 300), ([6, 4, 7, 5, 15], 200), ([6, 7, 0], 0), ([6, 7, 1], 0), ([6, 7, 4, 0], 0), ([6, 7, 4, 5, 0], 536), ([6, 7, 4, 5, 1], 804), ([6, 7, 4, 5, 2], 924), ([6, 7, 4, 5, 3], 756), ([6, 7, 4, 5, 8], 0), ([6, 7, 4, 5, 9], 0), ([6, 7, 4, 5, 10], 0), ([6, 7, 4, 5, 11], 0), ([6, 7, 4, 5, 12], 420), ([6, 7, 4, 5, 13], 420), ([6, 7, 4, 5, 14], 300), ([6, 7, 4, 5, 15], 200), ([6, 7, 5, 0], 0), ([6, 7, 5, 4, 0], 536), ([6, 7, 5, 4, 1], 804), ([6, 7, 5, 4, 2], 924), ([6, 7, 5, 4, 3], 756), ([6, 7, 5, 4, 8], 0), ([6, 7, 5, 4, 9], 0), ([6, 7, 5, 4, 10], 0), ([6, 7, 5, 4, 11], 0), ([6, 7, 5, 4, 12], 420), ([6, 7, 5, 4, 13], 420), ([6, 7, 5, 4, 14], 300), ([6, 7, 5, 4, 15], 200), ([6, 7, 5, 8], 0), ([6, 7, 5, 9], 0), ([6, 7, 5, 10], 0), ([6, 7, 5, 11], 536), ([6, 7, 5, 12], 0), ([6, 7, 5, 13], 0), ([6, 7, 5, 14], 0), ([6, 7, 5, 15], 0), ([6, 7, 8], 0), ([6, 7, 9], 0), ([6, 7, 10], 1608), ([6, 7, 11], 1072), ([6, 7, 12], 0), ([6, 7, 13], 0), ([6, 7, 14], 0), ([6, 7, 15], 0), ([7, 0], 0), ([7, 2], 0), ([7, 4], 0), ([7, 6, 0], 0), ([7, 6, 1], 0), ([7, 6, 4, 0], 0), ([7, 6, 4, 5, 0], 536), ([7, 6, 4, 5, 1], 804), ([7, 6, 4, 5, 2], 924), ([7, 6, 4, 5, 3], 756), ([7, 6, 4, 5, 8], 0), ([7, 6, 4, 5, 9], 0), ([7, 6, 4, 5, 10], 0), ([7, 6, 4, 5, 11], 0), ([7, 6, 4, 5, 12], 420), ([7, 6, 4, 5, 13], 420), ([7, 6, 4, 5, 14], 300), ([7, 6, 4, 5, 15], 200), ([7, 6, 5, 0], 0), ([7, 6, 5, 4, 0], 536), ([7, 6, 5, 4, 1], 804), ([7, 6, 5, 4, 2], 924), ([7, 6, 5, 4, 3], 756), ([7, 6, 5, 4, 8], 0), ([7, 6, 5, 4, 9], 0), ([7, 6, 5, 4, 10], 0), ([7, 6, 5, 4, 11], 0), ([7, 6, 5, 4, 12], 420), ([7, 6, 5, 4, 13], 420), ([7, 6, 5, 4, 14], 300), ([7, 6, 5, 4, 15], 200), ([7, 6, 5, 8], 0), ([7, 6, 5, 9], 0), ([7, 6, 5, 10], 0), ([7, 6, 5, 11], 536), ([7, 6, 5, 12], 0), ([7, 6, 5, 13], 0), ([7, 6, 5, 14], 0), ([7, 6, 5, 15], 0), ([7, 6, 8], 0), ([7, 6, 9], 0), ([7, 6, 10], 1608), ([7, 6, 11], 1072), ([7, 6, 12], 0), ([7, 6, 13], 0), ([7, 6, 14], 0), ([7, 6, 15], 0), ([7, 8], 0), ([7, 9, 0], 0), ([7, 9, 1], 0), ([7, 9, 4], 536), ([7, 9, 5], 804), ([7, 9, 8], 0), ([7, 9, 10], 804), ([7, 9, 11], 536), ([7, 10], 0), ([7, 11], 0), ([7, 12], 0), ([7, 13], 0), ([7, 14], 0), ([7, 15], 0), ([8, 0], 0), ([8, 2], 0), ([8, 4], 0), ([8, 6, 0], 0), ([8, 6, 1], 0), ([8, 6, 4], 536), ([8, 6, 5], 804), ([8, 6, 10], 804), ([8, 6, 11], 536), ([8, 9, 0], 0), ([8, 9, 1], 0), ([8, 9, 4], 1072), ([8, 9, 5], 1608), ([8, 9, 10, 0], 0), ([8, 9, 10, 4], 536), ([8, 9, 10, 11, 0], 200), ([8, 9, 10, 11, 1], 300), ([8, 9, 10, 11, 2], 420), ([8, 9, 10, 11, 3], 420), ([8, 9, 10, 11, 12], 756), ([8, 9, 10, 11, 13], 924), ([8, 9, 10, 11, 14], 804), ([8, 9, 10, 11, 15], 536), ([8, 9, 11, 0], 0), ([8, 9, 11, 4], 0), ([8, 9, 11, 10, 0], 200), ([8, 9, 11, 10, 1], 300), ([8, 9, 11, 10, 2], 420), ([8, 9, 11, 10, 3], 420), ([8, 9, 11, 10, 12], 756), ([8, 9, 11, 10, 13], 924), ([8, 9, 11, 10, 14], 804), ([8, 9, 11, 10, 15], 536), ([9, 0], 0), ([9, 2], 0), ([9, 4], 0), ([9, 6], 0), ([9, 8, 0], 0), ([9, 8, 1], 0), ([9, 8, 4], 1072), ([9, 8, 5], 1608), ([9, 8, 10, 0], 0), ([9, 8, 10, 4], 536), ([9, 8, 10, 11, 0], 200), ([9, 8, 10, 11, 1], 300), ([9, 8, 10, 11, 2], 420), ([9, 8, 10, 11, 3], 420), ([9, 8, 10, 11, 12], 756), ([9, 8, 10, 11, 13], 924), ([9, 8, 10, 11, 14], 804), ([9, 8, 10, 11, 15], 536), ([9, 8, 11, 0], 0), ([9, 8, 11, 4], 0), ([9, 8, 11, 10, 0], 200), ([9, 8, 11, 10, 1], 300), ([9, 8, 11, 10, 2], 420), ([9, 8, 11, 10, 3], 420), ([9, 8, 11, 10, 12], 756), ([9, 8, 11, 10, 13], 924), ([9, 8, 11, 10, 14], 804), ([9, 8, 11, 10, 15], 536), ([9, 10], 0), ([9, 11, 0], 0), ([9, 11, 1], 0), ([9, 11, 4], 0), ([9, 11, 5], 0), ([9, 11, 8, 0], 0), ([9, 11, 8, 4], 0), ([9, 11, 8, 10, 0], 200), ([9, 11, 8, 10, 1], 300), ([9, 11, 8, 10, 2], 420), ([9, 11, 8, 10, 3], 420), ([9, 11, 8, 10, 12], 756), ([9, 11, 8, 10, 13], 924), ([9, 11, 8, 10, 14], 804), ([9, 11, 8, 10, 15], 536), ([9, 11, 10], 0), ([9, 12], 0), ([9, 13], 0), ([9, 14], 0), ([9, 15], 0), ([10, 0], 0), ([10, 2], 0), ([10, 4], 0), ([10, 6], 0), ([10, 8, 0], 0), ([10, 8, 1], 0), ([10, 8, 4], 0), ([10, 8, 5], 0), ([10, 8, 11, 0], 0), ([10, 8, 11, 4], 0), ([10, 8, 11, 9, 0], 200), ([10, 8, 11, 9, 1], 300), ([10, 8, 11, 9, 2], 420), ([10, 8, 11, 9, 3], 420), ([10, 8, 11, 9, 12], 756), ([10, 8, 11, 9, 13], 924), ([10, 8, 11, 9, 14], 804), ([10, 8, 11, 9, 15], 536), ([10, 11, 0], 0), ([10, 11, 1], 0), ([10, 11, 4], 0), ([10, 11, 5], 0), ([10, 11, 8, 0], 0), ([10, 11, 8, 4], 0), ([10, 11, 8, 9, 0], 200), ([10, 11, 8, 9, 1], 300), ([10, 11, 8, 9, 2], 420), ([10, 11, 8, 9, 3], 420), ([10, 11, 8, 9, 12], 756), ([10, 11, 8, 9, 13], 924), ([10, 11, 8, 9, 14], 804), ([10, 11, 8, 9, 15], 536), ([10, 11, 9, 0], 0), ([10, 11, 9, 4], 0), ([10, 11, 9, 8, 0], 200), ([10, 11, 9, 8, 1], 300), ([10, 11, 9, 8, 2], 420), ([10, 11, 9, 8, 3], 420), ([10, 11, 9, 8, 12], 756), ([10, 11, 9, 8, 13], 924), ([10, 11, 9, 8, 14], 804), ([10, 11, 9, 8, 15], 536), ([10, 11, 9, 12], 0), ([10, 11, 9, 13], 0), ([10, 11, 9, 14], 0), ([10, 11, 9, 15], 536), ([10, 11, 12], 0), ([10, 11, 13], 0), ([10, 11, 14], 1608), ([10, 11, 15], 1072), ([11, 0], 0), ([11, 2], 0), ([11, 4], 0), ([11, 6], 0), ([11, 8], 0), ([11, 10, 0], 0), ([11, 10, 1], 0), ([11, 10, 4], 0), ([11, 10, 5], 0), ([11, 10, 8, 0], 0), ([11, 10, 8, 4], 0), ([11, 10, 8, 9, 0], 200), ([11, 10, 8, 9, 1], 300), ([11, 10, 8, 9, 2], 420), ([11, 10, 8, 9, 3], 420), ([11, 10, 8, 9, 12], 756), ([11, 10, 8, 9, 13], 924), ([11, 10, 8, 9, 14], 804), ([11, 10, 8, 9, 15], 536), ([11, 10, 9, 0], 0), ([11, 10, 9, 4], 0), ([11, 10, 9, 8, 0], 200), ([11, 10, 9, 8, 1], 300), ([11, 10, 9, 8, 2], 420), ([11, 10, 9, 8, 3], 420), ([11, 10, 9, 8, 12], 756), ([11, 10, 9, 8, 13], 924), ([11, 10, 9, 8, 14], 804), ([11, 10, 9, 8, 15], 536), ([11, 10, 9, 12], 0), ([11, 10, 9, 13], 0), ([11, 10, 9, 14], 0), ([11, 10, 9, 15], 536), ([11, 10, 12], 0), ([11, 10, 13], 0), ([11, 10, 14], 1608), ([11, 10, 15], 1072), ([11, 12], 0), ([11, 13], 2680), ([11, 14], 0), ([11, 15], 0), ([12, 0], 0), ([12, 2], 0), ([12, 4], 0), ([12, 6], 0), ([12, 8], 0), ([12, 10], 2680), ([12, 13, 0], 0), ([12, 13, 1], 0), ([12, 13, 4], 0), ([12, 13, 5], 0), ([12, 13, 8], 1072), ([12, 13, 9], 1608), ([12, 13, 14], 3216), ([12, 13, 15], 2680), ([13, 0], 0), ([13, 2], 0), ([13, 4], 0), ([13, 6], 0), ([13, 8], 0), ([13, 10], 0), ([13, 12, 0], 0), ([13, 12, 1], 0), ([13, 12, 4], 0), ([13, 12, 5], 0), ([13, 12, 8], 1072), ([13, 12, 9], 1608), ([13, 12, 14], 3216), ([13, 12, 15], 2680), ([13, 14], 0), ([13, 15], 2680), ([14, 0], 0), ([14, 2], 0), ([14, 4], 0), ([14, 6], 0), ([14, 8], 0), ([14, 10], 0), ([14, 12], 2680), ([14, 15, 0], 0), ([14, 15, 1], 0), ([14, 15, 4], 0), ([14, 15, 5], 0), ([14, 15, 8], 0), ([14, 15, 9], 0), ([14, 15, 12], 2680), ([14, 15, 13], 2680), ([15, 0], 0), ([15, 2], 0), ([15, 4], 0), ([15, 6], 0), ([15, 8], 0), ([15, 10], 0), ([15, 12], 0), ([15, 14, 0], 0), ([15, 14, 1], 0), ([15, 14, 4], 0), ([15, 14, 5], 0), ([15, 14, 8], 0), ([15, 14, 9], 0), ([15, 14, 12], 2680), ([15, 14, 13], 2680)]

set_option maxRecDepth 100000 in
theorem hL : Good 16 MR WR L := by
  unfold L
  exact List.forall_mem_cons.2 ⟨l0, List.forall_mem_cons.2 ⟨l1, List.forall_mem_cons.2 ⟨l2, List.forall_mem_cons.2 ⟨l3, List.forall_mem_cons.2 ⟨l4, List.forall_mem_cons.2 ⟨l5, List.forall_mem_cons.2 ⟨l6, List.forall_mem_cons.2 ⟨l7, List.forall_mem_cons.2 ⟨l8, List.forall_mem_cons.2 ⟨l9, List.forall_mem_cons.2 ⟨l10, List.forall_mem_cons.2 ⟨l11, List.forall_mem_cons.2 ⟨l12, List.forall_mem_cons.2 ⟨l13, List.forall_mem_cons.2 ⟨l14, List.forall_mem_cons.2 ⟨l15, List.forall_mem_cons.2 ⟨l16, List.forall_mem_cons.2 ⟨l17, List.forall_mem_cons.2 ⟨l18, List.forall_mem_cons.2 ⟨l19, List.forall_mem_cons.2 ⟨l20, List.forall_mem_cons.2 ⟨l21, List.forall_mem_cons.2 ⟨l22, List.forall_mem_cons.2 ⟨l23, List.forall_mem_cons.2 ⟨l24, List.forall_mem_cons.2 ⟨l25, List.forall_mem_cons.2 ⟨l26, List.forall_mem_cons.2 ⟨l27, List.forall_mem_cons.2 ⟨l28, List.forall_mem_cons.2 ⟨l29, List.forall_mem_cons.2 ⟨l30, List.forall_mem_cons.2 ⟨l31, List.forall_mem_cons.2 ⟨l32, List.forall_mem_cons.2 ⟨l33, List.forall_mem_cons.2 ⟨l34, List.forall_mem_cons.2 ⟨l35, List.forall_mem_cons.2 ⟨l36, List.forall_mem_cons.2 ⟨l37, List.forall_mem_cons.2 ⟨l38, List.forall_mem_cons.2 ⟨l39, List.forall_mem_cons.2 ⟨l40, List.forall_mem_cons.2 ⟨l41, List.forall_mem_cons.2 ⟨l42, List.forall_mem_cons.2 ⟨l43, List.forall_mem_cons.2 ⟨l44, List.forall_mem_cons.2 ⟨l45, List.forall_mem_cons.2 ⟨l46, List.forall_mem_cons.2 ⟨l47, List.forall_mem_cons.2 ⟨l48, List.forall_mem_cons.2 ⟨l49, List.forall_mem_cons.2 ⟨l50, List.forall_mem_cons.2 ⟨l51, List.forall_mem_cons.2 ⟨l52, List.forall_mem_cons.2 ⟨l53, List.forall_mem_cons.2 ⟨l54, List.forall_mem_cons.2 ⟨l55, List.forall_mem_cons.2 ⟨l56, List.forall_mem_cons.2 ⟨l57, List.forall_mem_cons.2 ⟨l58, List.forall_mem_cons.2 ⟨l59, List.forall_mem_cons.2 ⟨l60, List.forall_mem_cons.2 ⟨l61, List.forall_mem_cons.2 ⟨l62, List.forall_mem_cons.2 ⟨l63, List.forall_mem_cons.2 ⟨l64, List.forall_mem_cons.2 ⟨l65, List.forall_mem_cons.2 ⟨l66, List.forall_mem_cons.2 ⟨l67, List.forall_mem_cons.2 ⟨l68, List.forall_mem_cons.2 ⟨l69, List.forall_mem_cons.2 ⟨l70, List.forall_mem_cons.2 ⟨l71, List.forall_mem_cons.2 ⟨l72, List.forall_mem_cons.2 ⟨l73, List.forall_mem_cons.2 ⟨l74, List.forall_mem_cons.2 ⟨l75, List.forall_mem_cons.2 ⟨l76, List.forall_mem_cons.2 ⟨l77, List.forall_mem_cons.2 ⟨l78, List.forall_mem_cons.2 ⟨l79, List.forall_mem_cons.2 ⟨l80, List.forall_mem_cons.2 ⟨l81, List.forall_mem_cons.2 ⟨l82, List.forall_mem_cons.2 ⟨l83, List.forall_mem_cons.2 ⟨l84, List.forall_mem_cons.2 ⟨l85, List.forall_mem_cons.2 ⟨l86, List.forall_mem_cons.2 ⟨l87, List.forall_mem_cons.2 ⟨l88, List.forall_mem_cons.2 ⟨l89, List.forall_mem_cons.2 ⟨l90, List.forall_mem_cons.2 ⟨l91, List.forall_mem_cons.2 ⟨l92, List.forall_mem_cons.2 ⟨l93, List.forall_mem_cons.2 ⟨l94, List.forall_mem_cons.2 ⟨l95, List.forall_mem_cons.2 ⟨l96, List.forall_mem_cons.2 ⟨l97, List.forall_mem_cons.2 ⟨l98, List.forall_mem_cons.2 ⟨l99, List.forall_mem_cons.2 ⟨l100, List.forall_mem_cons.2 ⟨l101, List.forall_mem_cons.2 ⟨l102, List.forall_mem_cons.2 ⟨l103, List.forall_mem_cons.2 ⟨l104, List.forall_mem_cons.2 ⟨l105, List.forall_mem_cons.2 ⟨l106, List.forall_mem_cons.2 ⟨l107, List.forall_mem_cons.2 ⟨l108, List.forall_mem_cons.2 ⟨l109, List.forall_mem_cons.2 ⟨l110, List.forall_mem_cons.2 ⟨l111, List.forall_mem_cons.2 ⟨l112, List.forall_mem_cons.2 ⟨l113, List.forall_mem_cons.2 ⟨l114, List.forall_mem_cons.2 ⟨l115, List.forall_mem_cons.2 ⟨l116, List.forall_mem_cons.2 ⟨l117, List.forall_mem_cons.2 ⟨l118, List.forall_mem_cons.2 ⟨l119, List.forall_mem_cons.2 ⟨l120, List.forall_mem_cons.2 ⟨l121, List.forall_mem_cons.2 ⟨l122, List.forall_mem_cons.2 ⟨l123, List.forall_mem_cons.2 ⟨l124, List.forall_mem_cons.2 ⟨l125, List.forall_mem_cons.2 ⟨l126, List.forall_mem_cons.2 ⟨l127, List.forall_mem_cons.2 ⟨l128, List.forall_mem_cons.2 ⟨l129, List.forall_mem_cons.2 ⟨l130, List.forall_mem_cons.2 ⟨l131, List.forall_mem_cons.2 ⟨l132, List.forall_mem_cons.2 ⟨l133, List.forall_mem_cons.2 ⟨l134, List.forall_mem_cons.2 ⟨l135, List.forall_mem_cons.2 ⟨l136, List.forall_mem_cons.2 ⟨l137, List.forall_mem_cons.2 ⟨l138, List.forall_mem_cons.2 ⟨l139, List.forall_mem_cons.2 ⟨l140, List.forall_mem_cons.2 ⟨l141, List.forall_mem_cons.2 ⟨l142, List.forall_mem_cons.2 ⟨l143, List.forall_mem_cons.2 ⟨l144, List.forall_mem_cons.2 ⟨l145, List.forall_mem_cons.2 ⟨l146, List.forall_mem_cons.2 ⟨l147, List.forall_mem_cons.2 ⟨l148, List.forall_mem_cons.2 ⟨l149, List.forall_mem_cons.2 ⟨l150, List.forall_mem_cons.2 ⟨l151, List.forall_mem_cons.2 ⟨l152, List.forall_mem_cons.2 ⟨l153, List.forall_mem_cons.2 ⟨l154, List.forall_mem_cons.2 ⟨l155, List.forall_mem_cons.2 ⟨l156, List.forall_mem_cons.2 ⟨l157, List.forall_mem_cons.2 ⟨l158, List.forall_mem_cons.2 ⟨l159, List.forall_mem_cons.2 ⟨l160, List.forall_mem_cons.2 ⟨l161, List.forall_mem_cons.2 ⟨l162, List.forall_mem_cons.2 ⟨l163, List.forall_mem_cons.2 ⟨l164, List.forall_mem_cons.2 ⟨l165, List.forall_mem_cons.2 ⟨l166, List.forall_mem_cons.2 ⟨l167, List.forall_mem_cons.2 ⟨l168, List.forall_mem_cons.2 ⟨l169, List.forall_mem_cons.2 ⟨l170, List.forall_mem_cons.2 ⟨l171, List.forall_mem_cons.2 ⟨l172, List.forall_mem_cons.2 ⟨l173, List.forall_mem_cons.2 ⟨l174, List.forall_mem_cons.2 ⟨l175, List.forall_mem_cons.2 ⟨l176, List.forall_mem_cons.2 ⟨l177, List.forall_mem_cons.2 ⟨l178, List.forall_mem_cons.2 ⟨l179, List.forall_mem_cons.2 ⟨l180, List.forall_mem_cons.2 ⟨l181, List.forall_mem_cons.2 ⟨l182, List.forall_mem_cons.2 ⟨l183, List.forall_mem_cons.2 ⟨l184, List.forall_mem_cons.2 ⟨l185, List.forall_mem_cons.2 ⟨l186, List.forall_mem_cons.2 ⟨l187, List.forall_mem_cons.2 ⟨l188, List.forall_mem_cons.2 ⟨l189, List.forall_mem_cons.2 ⟨l190, List.forall_mem_cons.2 ⟨l191, List.forall_mem_cons.2 ⟨l192, List.forall_mem_cons.2 ⟨l193, List.forall_mem_cons.2 ⟨l194, List.forall_mem_cons.2 ⟨l195, List.forall_mem_cons.2 ⟨l196, List.forall_mem_cons.2 ⟨l197, List.forall_mem_cons.2 ⟨l198, List.forall_mem_cons.2 ⟨l199, List.forall_mem_cons.2 ⟨l200, List.forall_mem_cons.2 ⟨l201, List.forall_mem_cons.2 ⟨l202, List.forall_mem_cons.2 ⟨l203, List.forall_mem_cons.2 ⟨l204, List.forall_mem_cons.2 ⟨l205, List.forall_mem_cons.2 ⟨l206, List.forall_mem_cons.2 ⟨l207, List.forall_mem_cons.2 ⟨l208, List.forall_mem_cons.2 ⟨l209, List.forall_mem_cons.2 ⟨l210, List.forall_mem_cons.2 ⟨l211, List.forall_mem_cons.2 ⟨l212, List.forall_mem_cons.2 ⟨l213, List.forall_mem_cons.2 ⟨l214, List.forall_mem_cons.2 ⟨l215, List.forall_mem_cons.2 ⟨l216, List.forall_mem_cons.2 ⟨l217, List.forall_mem_cons.2 ⟨l218, List.forall_mem_cons.2 ⟨l219, List.forall_mem_cons.2 ⟨l220, List.forall_mem_cons.2 ⟨l221, List.forall_mem_cons.2 ⟨l222, List.forall_mem_cons.2 ⟨l223, List.forall_mem_cons.2 ⟨l224, List.forall_mem_cons.2 ⟨l225, List.forall_mem_cons.2 ⟨l226, List.forall_mem_cons.2 ⟨l227, List.forall_mem_cons.2 ⟨l228, List.forall_mem_cons.2 ⟨l229, List.forall_mem_cons.2 ⟨l230, List.forall_mem_cons.2 ⟨l231, List.forall_mem_cons.2 ⟨l232, List.forall_mem_cons.2 ⟨l233, List.forall_mem_cons.2 ⟨l234, List.forall_mem_cons.2 ⟨l235, List.forall_mem_cons.2 ⟨l236, List.forall_mem_cons.2 ⟨l237, List.forall_mem_cons.2 ⟨l238, List.forall_mem_cons.2 ⟨l239, List.forall_mem_cons.2 ⟨l240, List.forall_mem_cons.2 ⟨l241, List.forall_mem_cons.2 ⟨l242, List.forall_mem_cons.2 ⟨l243, List.forall_mem_cons.2 ⟨l244, List.forall_mem_cons.2 ⟨l245, List.forall_mem_cons.2 ⟨l246, List.forall_mem_cons.2 ⟨l247, List.forall_mem_cons.2 ⟨l248, List.forall_mem_cons.2 ⟨l249, List.forall_mem_cons.2 ⟨l250, List.forall_mem_cons.2 ⟨l251, List.forall_mem_cons.2 ⟨l252, List.forall_mem_cons.2 ⟨l253, List.forall_mem_cons.2 ⟨l254, List.forall_mem_cons.2 ⟨l255, List.forall_mem_cons.2 ⟨l256, List.forall_mem_cons.2 ⟨l257, List.forall_mem_cons.2 ⟨l258, List.forall_mem_cons.2 ⟨l259, List.forall_mem_cons.2 ⟨l260, List.forall_mem_cons.2 ⟨l261, List.forall_mem_cons.2 ⟨l262, List.forall_mem_cons.2 ⟨l263, List.forall_mem_cons.2 ⟨l264, List.forall_mem_cons.2 ⟨l265, List.forall_mem_cons.2 ⟨l266, List.forall_mem_cons.2 ⟨l267, List.forall_mem_cons.2 ⟨l268, List.forall_mem_cons.2 ⟨l269, List.forall_mem_cons.2 ⟨l270, List.forall_mem_cons.2 ⟨l271, List.forall_mem_cons.2 ⟨l272, List.forall_mem_cons.2 ⟨l273, List.forall_mem_cons.2 ⟨l274, List.forall_mem_cons.2 ⟨l275, List.forall_mem_cons.2 ⟨l276, List.forall_mem_cons.2 ⟨l277, List.forall_mem_cons.2 ⟨l278, List.forall_mem_cons.2 ⟨l279, List.forall_mem_cons.2 ⟨l280, List.forall_mem_cons.2 ⟨l281, List.forall_mem_cons.2 ⟨l282, List.forall_mem_cons.2 ⟨l283, List.forall_mem_cons.2 ⟨l284, List.forall_mem_cons.2 ⟨l285, List.forall_mem_cons.2 ⟨l286, List.forall_mem_cons.2 ⟨l287, List.forall_mem_cons.2 ⟨l288, List.forall_mem_cons.2 ⟨l289, List.forall_mem_cons.2 ⟨l290, List.forall_mem_cons.2 ⟨l291, List.forall_mem_cons.2 ⟨l292, List.forall_mem_cons.2 ⟨l293, List.forall_mem_cons.2 ⟨l294, List.forall_mem_cons.2 ⟨l295, List.forall_mem_cons.2 ⟨l296, List.forall_mem_cons.2 ⟨l297, List.forall_mem_cons.2 ⟨l298, List.forall_mem_cons.2 ⟨l299, List.forall_mem_cons.2 ⟨l300, List.forall_mem_cons.2 ⟨l301, List.forall_mem_cons.2 ⟨l302, List.forall_mem_cons.2 ⟨l303, List.forall_mem_cons.2 ⟨l304, List.forall_mem_cons.2 ⟨l305, List.forall_mem_cons.2 ⟨l306, List.forall_mem_cons.2 ⟨l307, List.forall_mem_cons.2 ⟨l308, List.forall_mem_cons.2 ⟨l309, List.forall_mem_cons.2 ⟨l310, List.forall_mem_cons.2 ⟨l311, List.forall_mem_cons.2 ⟨l312, List.forall_mem_cons.2 ⟨l313, List.forall_mem_cons.2 ⟨l314, List.forall_mem_cons.2 ⟨l315, List.forall_mem_cons.2 ⟨l316, List.forall_mem_cons.2 ⟨l317, List.forall_mem_cons.2 ⟨l318, List.forall_mem_cons.2 ⟨l319, List.forall_mem_cons.2 ⟨l320, List.forall_mem_cons.2 ⟨l321, List.forall_mem_cons.2 ⟨l322, List.forall_mem_cons.2 ⟨l323, List.forall_mem_cons.2 ⟨l324, List.forall_mem_cons.2 ⟨l325, List.forall_mem_cons.2 ⟨l326, List.forall_mem_cons.2 ⟨l327, List.forall_mem_cons.2 ⟨l328, List.forall_mem_cons.2 ⟨l329, List.forall_mem_cons.2 ⟨l330, List.forall_mem_cons.2 ⟨l331, List.forall_mem_cons.2 ⟨l332, List.forall_mem_cons.2 ⟨l333, List.forall_mem_cons.2 ⟨l334, List.forall_mem_cons.2 ⟨l335, List.forall_mem_cons.2 ⟨l336, List.forall_mem_cons.2 ⟨l337, List.forall_mem_cons.2 ⟨l338, List.forall_mem_cons.2 ⟨l339, List.forall_mem_cons.2 ⟨l340, List.forall_mem_cons.2 ⟨l341, List.forall_mem_cons.2 ⟨l342, List.forall_mem_cons.2 ⟨l343, List.forall_mem_cons.2 ⟨l344, List.forall_mem_cons.2 ⟨l345, List.forall_mem_cons.2 ⟨l346, List.forall_mem_cons.2 ⟨l347, List.forall_mem_cons.2 ⟨l348, List.forall_mem_cons.2 ⟨l349, List.forall_mem_cons.2 ⟨l350, List.forall_mem_cons.2 ⟨l351, List.forall_mem_cons.2 ⟨l352, List.forall_mem_cons.2 ⟨l353, List.forall_mem_cons.2 ⟨l354, List.forall_mem_cons.2 ⟨l355, List.forall_mem_cons.2 ⟨l356, List.forall_mem_cons.2 ⟨l357, List.forall_mem_cons.2 ⟨l358, List.forall_mem_cons.2 ⟨l359, List.forall_mem_cons.2 ⟨l360, List.forall_mem_cons.2 ⟨l361, List.forall_mem_cons.2 ⟨l362, List.forall_mem_cons.2 ⟨l363, List.forall_mem_cons.2 ⟨l364, List.forall_mem_cons.2 ⟨l365, List.forall_mem_cons.2 ⟨l366, List.forall_mem_cons.2 ⟨l367, List.forall_mem_cons.2 ⟨l368, List.forall_mem_cons.2 ⟨l369, List.forall_mem_cons.2 ⟨l370, List.forall_mem_cons.2 ⟨l371, List.forall_mem_cons.2 ⟨l372, List.forall_mem_cons.2 ⟨l373, List.forall_mem_cons.2 ⟨l374, List.forall_mem_cons.2 ⟨l375, List.forall_mem_cons.2 ⟨l376, List.forall_mem_cons.2 ⟨l377, List.forall_mem_cons.2 ⟨l378, List.forall_mem_cons.2 ⟨l379, List.forall_mem_cons.2 ⟨l380, List.forall_mem_cons.2 ⟨l381, List.forall_mem_cons.2 ⟨l382, List.forall_mem_cons.2 ⟨l383, List.forall_mem_cons.2 ⟨l384, List.forall_mem_cons.2 ⟨l385, List.forall_mem_cons.2 ⟨l386, List.forall_mem_cons.2 ⟨l387, List.forall_mem_cons.2 ⟨l388, List.forall_mem_cons.2 ⟨l389, List.forall_mem_cons.2 ⟨l390, List.forall_mem_cons.2 ⟨l391, List.forall_mem_cons.2 ⟨l392, List.forall_mem_cons.2 ⟨l393, List.forall_mem_cons.2 ⟨l394, List.forall_mem_cons.2 ⟨l395, List.forall_mem_cons.2 ⟨l396, List.forall_mem_cons.2 ⟨l397, List.forall_mem_cons.2 ⟨l398, List.forall_mem_cons.2 ⟨l399, List.forall_mem_cons.2 ⟨l400, List.forall_mem_cons.2 ⟨l401, List.forall_mem_cons.2 ⟨l402, List.forall_mem_cons.2 ⟨l403, List.forall_mem_cons.2 ⟨l404, List.forall_mem_cons.2 ⟨l405, List.forall_mem_cons.2 ⟨l406, List.forall_mem_cons.2 ⟨l407, List.forall_mem_cons.2 ⟨l408, List.forall_mem_cons.2 ⟨l409, List.forall_mem_cons.2 ⟨l410, List.forall_mem_cons.2 ⟨l411, List.forall_mem_cons.2 ⟨l412, List.forall_mem_cons.2 ⟨l413, List.forall_mem_cons.2 ⟨l414, List.forall_mem_cons.2 ⟨l415, List.forall_mem_cons.2 ⟨l416, List.forall_mem_cons.2 ⟨l417, List.forall_mem_cons.2 ⟨l418, List.forall_mem_cons.2 ⟨l419, List.forall_mem_cons.2 ⟨l420, List.forall_mem_cons.2 ⟨l421, List.forall_mem_cons.2 ⟨l422, List.forall_mem_cons.2 ⟨l423, List.forall_mem_cons.2 ⟨l424, List.forall_mem_cons.2 ⟨l425, List.forall_mem_cons.2 ⟨l426, List.forall_mem_cons.2 ⟨l427, List.forall_mem_cons.2 ⟨l428, List.forall_mem_cons.2 ⟨l429, List.forall_mem_cons.2 ⟨l430, List.forall_mem_cons.2 ⟨l431, List.forall_mem_cons.2 ⟨l432, List.forall_mem_cons.2 ⟨l433, List.forall_mem_cons.2 ⟨l434, List.forall_mem_cons.2 ⟨l435, List.forall_mem_cons.2 ⟨l436, List.forall_mem_cons.2 ⟨l437, List.forall_mem_cons.2 ⟨l438, List.forall_mem_cons.2 ⟨l439, List.forall_mem_cons.2 ⟨l440, List.forall_mem_cons.2 ⟨l441, List.forall_mem_cons.2 ⟨l442, List.forall_mem_cons.2 ⟨l443, List.forall_mem_cons.2 ⟨l444, List.forall_mem_cons.2 ⟨l445, List.forall_mem_cons.2 ⟨l446, List.forall_mem_cons.2 ⟨l447, List.forall_mem_cons.2 ⟨l448, List.forall_mem_cons.2 ⟨l449, List.forall_mem_cons.2 ⟨l450, List.forall_mem_cons.2 ⟨l451, List.forall_mem_cons.2 ⟨l452, List.forall_mem_cons.2 ⟨l453, List.forall_mem_cons.2 ⟨l454, List.forall_mem_cons.2 ⟨l455, List.forall_mem_cons.2 ⟨l456, List.forall_mem_cons.2 ⟨l457, List.forall_mem_cons.2 ⟨l458, List.forall_mem_cons.2 ⟨l459, List.forall_mem_cons.2 ⟨l460, List.forall_mem_cons.2 ⟨l461, List.forall_mem_cons.2 ⟨l462, List.forall_mem_cons.2 ⟨l463, List.forall_mem_cons.2 ⟨l464, List.forall_mem_cons.2 ⟨l465, List.forall_mem_cons.2 ⟨l466, List.forall_mem_cons.2 ⟨l467, List.forall_mem_cons.2 ⟨l468, List.forall_mem_cons.2 ⟨l469, List.forall_mem_cons.2 ⟨l470, List.forall_mem_cons.2 ⟨l471, List.forall_mem_cons.2 ⟨l472, List.forall_mem_cons.2 ⟨l473, List.forall_mem_cons.2 ⟨l474, List.forall_mem_cons.2 ⟨l475, List.forall_mem_cons.2 ⟨l476, List.forall_mem_cons.2 ⟨l477, List.forall_mem_cons.2 ⟨l478, List.forall_mem_cons.2 ⟨l479, List.forall_mem_cons.2 ⟨l480, List.forall_mem_cons.2 ⟨l481, List.forall_mem_cons.2 ⟨l482, List.forall_mem_cons.2 ⟨l483, List.forall_mem_cons.2 ⟨l484, List.forall_mem_cons.2 ⟨l485, List.forall_mem_cons.2 ⟨l486, List.forall_mem_cons.2 ⟨l487, List.forall_mem_cons.2 ⟨l488, List.forall_mem_cons.2 ⟨l489, List.forall_mem_cons.2 ⟨l490, List.forall_mem_cons.2 ⟨l491, List.forall_mem_cons.2 ⟨l492, List.forall_mem_cons.2 ⟨l493, List.forall_mem_cons.2 ⟨l494, List.forall_mem_cons.2 ⟨l495, List.forall_mem_cons.2 ⟨l496, List.forall_mem_cons.2 ⟨l497, List.forall_mem_cons.2 ⟨l498, (by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxRecDepth 100000 in
theorem hM : ∀ i : Fin 16, Function.Bijective (fn 16 hn MR i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem hW : ∀ i : Fin 16, Function.Bijective (fn 16 hn WR i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem attained : ∃ I : Instance 16, numStable I = 195472 := by
  refine ⟨mkInst 16 MR WR hn hM hW, ?_⟩
  rw [numStable_eq hn hM hW (by decide +kernel) (by decide +kernel),
    ← (tot_sound (n := 16) (MR := MR) (WR := WR) 16 [] L rfl (PCL_nil MR WR) (Bd_nil 16) hL).1]
  decide +kernel

end O16

end OMAa357H2

theorem OMA.solution : OMA.R_oeis_a357271_R1_H2_R1.H2 :=
  ⟨OMAa357H2.O10.attained, OMAa357H2.O12.attained, OMAa357H2.O16.attained⟩

