import OMAReductions.R_oeis_a372030_R1_H1_R2

-- Step oeis-a372030.R1.H1.R2.H1: hypothesis H1 of reduction oeis-a372030.R1.H1.R2
-- Credit: @sn31122
-- H1 := ∀ x : ℕ, 0 < x → x ≤ 400 → ∃ n : ℕ, 0 < n ∧ a n = x

/-!
Every positive integer up to 400 is a term of A372030. A computable copy of the greedy (`cst`, with
a search started at a lower bound for the least missing value) is proved equal to `terms` for all
`k` (`terms_eq_cst`), and the kernel evaluates 250 steps (`cst_check`, `decide +kernel`).
-/

namespace OMA.Proof_oeis_a372030_R1_H1_R2_H1

open OMA.S_oeis_a372030

/-! A verified computable copy of the greedy, evaluated by the kernel for 250 steps. -/

/-- Boolean list membership. -/
private def memb (x : ℕ) : List ℕ → Bool
  | [] => false
  | y :: L => Nat.beq x y || memb x L

private theorem memb_iff (x : ℕ) (L : List ℕ) : memb x L = true ↔ x ∈ L := by
  induction L with
  | nil => simp [memb]
  | cons y L ih =>
    simp only [memb, Bool.or_eq_true, ih, List.mem_cons, Nat.beq_eq]

/-- First `m' ≥ m` (within the fuel) with `m' ∉ L` and `m' + p ∉ L`. -/
private def srch (L : List ℕ) (p : ℕ) : ℕ → ℕ → ℕ
  | 0, m => m
  | f + 1, m => if memb m L || memb (m + p) L then srch L p f (m + 1) else m

/-- Advance a lower bound for the least missing value past members of `L`. -/
private def adv (L : List ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | f + 1, x => if memb x L then adv L f (x + 1) else x

/-- Computable greedy state: the list of the first `2k + 1` terms and a lower bound for its least
missing positive value. -/
private def cst : ℕ → List ℕ × ℕ
  | 0 => ([1], 2)
  | k + 1 =>
    let L := (cst k).1
    let lm := (cst k).2
    let p := L.getD k 0
    let m := srch L p (L.foldr max 0 + 2) lm
    let L' := L ++ [m, m + p]
    (L', adv L' (L'.length + 1) lm)

/-- `1, ..., n` all belong to `L`. -/
private def allIn (L : List ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => memb (n + 1) L && allIn L n

private theorem allIn_iff (L : List ℕ) (n : ℕ) :
    allIn L n = true ↔ ∀ x : ℕ, 0 < x → x ≤ n → x ∈ L := by
  induction n with
  | zero =>
    simp only [allIn, true_iff]
    intro x hx hle
    omega
  | succ n ih =>
    simp only [allIn, Bool.and_eq_true, memb_iff, ih]
    constructor
    · rintro ⟨h1, h2⟩ x hx hle
      rcases Nat.lt_or_ge x (n + 1) with h | h
      · exact h2 x hx (by omega)
      · rw [show x = n + 1 by omega]; exact h1
    · intro h
      exact ⟨h (n + 1) (by omega) le_rfl, fun x hx hle => h x hx (by omega)⟩

private theorem list_mem_le_foldr_max {L : List ℕ} {x : ℕ} (hx : x ∈ L) : x ≤ L.foldr max 0 := by
  induction L with
  | nil => simp at hx
  | cons hd tl ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hx with rfl | htl
    · exact le_max_left _ _
    · exact (ih htl).trans (le_max_right _ _)

private theorem srch_spec (L : List ℕ) (p : ℕ) :
    ∀ f m : ℕ, m ≤ srch L p f m ∧
      (∀ m' : ℕ, m ≤ m' → m' < srch L p f m → m' ∈ L ∨ m' + p ∈ L) ∧
      (srch L p f m = m + f ∨ (srch L p f m ∉ L ∧ srch L p f m + p ∉ L)) := by
  intro f
  induction f with
  | zero =>
    intro m
    simp only [srch]
    exact ⟨le_rfl, fun m' h1 h2 => by omega, Or.inl (by omega)⟩
  | succ f ih =>
    intro m
    by_cases hb : (memb m L || memb (m + p) L) = true
    · have hs : srch L p (f + 1) m = srch L p f (m + 1) := by simp only [srch, hb, if_true]
      rw [hs]
      obtain ⟨h1, h2, h3⟩ := ih (m + 1)
      refine ⟨by omega, fun m' hm' hlt => ?_, h3.imp_left (fun h => by omega)⟩
      rcases Nat.eq_or_lt_of_le hm' with rfl | hlt'
      · simpa [Bool.or_eq_true, memb_iff] using hb
      · exact h2 m' (by omega) hlt
    · have hs : srch L p (f + 1) m = m := by simp only [srch, hb]; simp
      rw [hs]
      simp only [Bool.or_eq_true, memb_iff, not_or] at hb
      exact ⟨le_rfl, fun m' h1 h2 => by omega, Or.inr hb⟩

private theorem adv_spec (L : List ℕ) :
    ∀ f x : ℕ, x ≤ adv L f x ∧ ∀ y : ℕ, x ≤ y → y < adv L f x → y ∈ L := by
  intro f
  induction f with
  | zero => intro x; simp only [adv]; exact ⟨le_rfl, fun y h1 h2 => by omega⟩
  | succ f ih =>
    intro x
    by_cases hb : memb x L = true
    · have hs : adv L (f + 1) x = adv L f (x + 1) := by simp only [adv, hb, if_true]
      rw [hs]
      obtain ⟨h1, h2⟩ := ih (x + 1)
      refine ⟨by omega, fun y hy hlt => ?_⟩
      rcases Nat.eq_or_lt_of_le hy with rfl | hlt'
      · exact (memb_iff _ _).mp hb
      · exact h2 y (by omega) hlt
    · have hs : adv L (f + 1) x = x := by simp only [adv, hb]; simp
      rw [hs]
      exact ⟨le_rfl, fun y h1 h2 => by omega⟩

private theorem terms_length (k : ℕ) : (terms k).length = 2 * k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [terms, List.length_append, List.length_cons, List.length_nil]
    omega

private theorem getD_append_left {l₁ l₂ : List ℕ} {i : ℕ} (hi : i < l₁.length) :
    (l₁ ++ l₂).getD i 0 = l₁.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem terms_getD_succ {k i : ℕ} (hi : i < 2 * k + 1) :
    (terms (k + 1)).getD i 0 = (terms k).getD i 0 := by
  simp only [terms]
  exact getD_append_left (by rw [terms_length]; exact hi)

private theorem terms_getD_le {k k' i : ℕ} (hkk : k ≤ k') (hi : i < 2 * k + 1) :
    (terms k').getD i 0 = (terms k).getD i 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkk
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, terms_getD_succ (by omega), ih (by omega)]

private theorem a_eq_terms_getD {n k : ℕ} (hn : 1 ≤ n) (hnk : n ≤ 2 * k + 1) :
    a n = (terms k).getD (n - 1) 0 := by
  unfold a
  by_cases h : k ≤ n
  · exact terms_getD_le h (by omega)
  · exact (terms_getD_le (by omega) (by omega)).symm

/-- The greedy choice agrees with the search started at a lower bound for the least missing value. -/
private theorem choose_eq_srch (L : List ℕ) (k lm : ℕ) (hp : 0 < L.getD k 0) (hlm : 1 ≤ lm)
    (hinv : ∀ x : ℕ, 0 < x → x < lm → x ∈ L) :
    choose L (k + 1) = srch L (L.getD k 0) (L.foldr max 0 + 2) lm := by
  set p := L.getD k 0 with hpdef
  set r := srch L p (L.foldr max 0 + 2) lm with hr
  obtain ⟨h1, h2, h3⟩ := srch_spec L p (L.foldr max 0 + 2) lm
  rw [← hr] at h1 h2 h3
  have hgood : r ∉ L ∧ r + p ∉ L := by
    rcases h3 with h | h
    · constructor
      · intro hm; have := list_mem_le_foldr_max hm; omega
      · intro hm; have := list_mem_le_foldr_max hm; omega
    · exact h
  unfold choose
  simp only [Nat.add_sub_cancel, op]
  rw [← hpdef]
  apply le_antisymm
  · exact Nat.sInf_le ⟨by omega, hgood.1, by omega, hgood.2, by omega⟩
  · refine le_csInf ⟨r, ?_⟩ ?_
    · exact ⟨by omega, hgood.1, by omega, hgood.2, by omega⟩
    rintro m ⟨hm0, hmL, -, hmpL, -⟩
    by_contra hlt
    push Not at hlt
    by_cases hml : m < lm
    · exact hmL (hinv m hm0 hml)
    · rcases h2 m (by omega) hlt with h | h
      · exact hmL h
      · exact hmpL h

private theorem terms_eq_cst (k : ℕ) :
    terms k = (cst k).1 ∧ 1 ≤ (cst k).2 ∧ (∀ x : ℕ, 0 < x → x < (cst k).2 → x ∈ (cst k).1) ∧
      ∀ x ∈ (cst k).1, 0 < x := by
  induction k with
  | zero =>
    refine ⟨rfl, by decide, ?_, ?_⟩
    · intro x hx hlt
      simp only [cst] at hlt ⊢
      simp only [List.mem_singleton]
      omega
    · intro x hx
      simp only [cst, List.mem_singleton] at hx
      omega
  | succ k ih =>
    obtain ⟨hL, hlm, hinv, hpos⟩ := ih
    set L := (cst k).1 with hLdef
    set lm := (cst k).2 with hlmdef
    have hlen : k < L.length := by rw [← hL, terms_length]; omega
    have hp : 0 < L.getD k 0 := by
      apply hpos
      rw [List.getD_eq_getElem _ _ hlen]
      exact List.getElem_mem hlen
    set p := L.getD k 0 with hpdef
    set r := srch L p (L.foldr max 0 + 2) lm with hr
    have hch : choose L (k + 1) = r := choose_eq_srch L k lm hp hlm hinv
    obtain ⟨hr1, -, -⟩ := srch_spec L p (L.foldr max 0 + 2) lm
    rw [← hr] at hr1
    have hc1 : (cst (k + 1)).1 = L ++ [r, r + p] := rfl
    have hc2 : (cst (k + 1)).2 = adv (L ++ [r, r + p]) ((L ++ [r, r + p]).length + 1) lm := rfl
    have ht : terms (k + 1) = L ++ [r, r + p] := by
      simp only [terms]
      rw [hL, hch]
      rfl
    obtain ⟨ha1, ha2⟩ := adv_spec (L ++ [r, r + p]) ((L ++ [r, r + p]).length + 1) lm
    refine ⟨by rw [ht, hc1], by rw [hc2]; omega, ?_, ?_⟩
    · intro x hx hlt
      rw [hc1]
      rw [hc2] at hlt
      by_cases hxl : x < lm
      · exact List.mem_append_left _ (hinv x hx hxl)
      · exact ha2 x (by omega) hlt
    · intro x hx
      rw [hc1] at hx
      rcases List.mem_append.mp hx with h | h
      · exact hpos x h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        omega

private theorem cst_check : allIn (cst 250).1 400 = true := by decide +kernel

theorem small_values : ∀ x : ℕ, 0 < x → x ≤ 400 → ∃ n : ℕ, 0 < n ∧ a n = x := by
  intro x hx hle
  have hmem : x ∈ terms 250 := by
    rw [(terms_eq_cst 250).1]
    exact (allIn_iff _ _).mp cst_check x hx hle
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem
  refine ⟨i + 1, by omega, ?_⟩
  have hlen : i < 2 * 250 + 1 := by rw [← terms_length 250]; exact hi
  rw [a_eq_terms_getD (n := i + 1) (k := 250) (by omega) (by omega), Nat.add_sub_cancel,
    List.getD_eq_getElem _ _ hi]

end OMA.Proof_oeis_a372030_R1_H1_R2_H1

theorem OMA.solution : OMA.R_oeis_a372030_R1_H1_R2.H1 :=
  OMA.Proof_oeis_a372030_R1_H1_R2_H1.small_values
