import OMAReductions.R_arxiv_2102_11836_R1

-- Step arxiv-2102.11836.R1.H1: hypothesis H1 of reduction arxiv-2102.11836.R1
-- Own proof. Write a preimage of the stack-sorting map as σ = L m R with m its largest
-- entry, so s(σ) = s(L) s(R) m. With D(w) = Σ z^des and P(w) = Σ t^pk over the preimages
-- of a word w, u = (1+z)/2 and t u² = z, strong induction on the length of w gives
-- D(w) = u^(|w|-1) P(w): the inner splits match term by term, and the two boundary splits
-- (L empty or R empty) contribute (1+z) D(w') = 2u · u^(|w'|-1) P(w').

namespace OMA.W12Fert

open OMA.S_arxiv_2102_11836 Finset

/-- Descents of a list, recursively. -/
def dR : List ℕ → ℕ
  | a :: b :: t => (if b < a then 1 else 0) + dR (b :: t)
  | _ => 0

/-- Interior peaks of a list, recursively. -/
def pR : List ℕ → ℕ
  | a :: b :: c :: t => (if a < b ∧ c < b then 1 else 0) + pR (b :: c :: t)
  | _ => 0

theorem desCount (l : List ℕ) :
    ((range (l.length - 1)).filter fun i => l.getD (i+1) 0 < l.getD i 0).card = dR l := by
  induction l with
  | nil => simp [dR]
  | cons a t ih =>
    cases t with
    | nil => simp [dR]
    | cons b t' =>
      simp only [List.length_cons, Nat.add_sub_cancel] at ih ⊢
      rw [Finset.card_filter] at ih ⊢
      rw [Finset.sum_range_succ']
      simp only [List.getD_cons_succ, List.getD_cons_zero, dR] at ih ⊢
      rw [ih]
      ring

theorem pkCount (l : List ℕ) :
    ((range (l.length - 2)).filter fun i => l.getD i 0 < l.getD (i+1) 0 ∧
      l.getD (i+2) 0 < l.getD (i+1) 0).card = pR l := by
  induction l with
  | nil => simp [pR]
  | cons a t ih =>
    cases t with
    | nil => simp [pR]
    | cons b t' =>
      cases t' with
      | nil => simp [pR]
      | cons c t'' =>
        simp only [List.length_cons] at ih ⊢
        rw [show t''.length + 1 + 1 - 2 = t''.length by omega] at ih
        rw [show t''.length + 1 + 1 + 1 - 2 = t''.length + 1 by omega]
        rw [Finset.card_filter] at ih ⊢
        rw [Finset.sum_range_succ']
        simp only [List.getD_cons_succ, List.getD_cons_zero, pR] at ih ⊢
        rw [ih]
        ring

/-! ### The largest entry -/

theorem le_lmax {l : List ℕ} {x : ℕ} (h : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at h
  | cons a t ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)

theorem lmax_le {l : List ℕ} {b : ℕ} (h : ∀ x ∈ l, x ≤ b) : l.foldr max 0 ≤ b := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldr_cons]
    exact max_le (h a (by simp)) (ih (fun x hx => h x (by simp [hx])))

theorem lmax_mem {l : List ℕ} (hl : l ≠ []) : l.foldr max 0 ∈ l := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a t ih =>
    simp only [List.foldr_cons]
    by_cases ht : t = []
    · subst ht; simp
    · rcases le_total a (t.foldr max 0) with h | h
      · rw [max_eq_right h]; exact List.mem_cons_of_mem _ (ih ht)
      · rw [max_eq_left h]; simp

theorem lmax_eq {l : List ℕ} {m : ℕ} (hm : m ∈ l) (h : ∀ x ∈ l, x ≤ m) :
    l.foldr max 0 = m :=
  le_antisymm (lmax_le h) (le_lmax hm)

/-! ### Splitting at the first occurrence of an entry -/

theorem tw_split (L R : List ℕ) (m : ℕ) (hL : ∀ x ∈ L, x ≠ m) :
    (L ++ m :: R).takeWhile (fun y => y != m) = L := by
  induction L with
  | nil => simp
  | cons a t ih =>
    have ha : a ≠ m := hL a (by simp)
    have ih' := ih (fun x hx => hL x (by simp [hx]))
    simp [ha, ih']

theorem dw_split (L R : List ℕ) (m : ℕ) (hL : ∀ x ∈ L, x ≠ m) :
    (L ++ m :: R).dropWhile (fun y => y != m) = m :: R := by
  induction L with
  | nil => simp
  | cons a t ih =>
    have ha : a ≠ m := hL a (by simp)
    have ih' := ih (fun x hx => hL x (by simp [hx]))
    simp [ha, ih']

theorem exists_split (m : ℕ) : ∀ l : List ℕ, m ∈ l → ∃ A B, l = A ++ m :: B ∧ ∀ x ∈ A, x ≠ m
  | [], h => by simp at h
  | a :: t, h => by
    by_cases ha : a = m
    · exact ⟨[], t, by simp [ha], by simp⟩
    · have ht : m ∈ t := by
        rcases List.mem_cons.mp h with h | h
        · exact absurd h.symm ha
        · exact h
      obtain ⟨A, B, hAB, hA⟩ := exists_split m t ht
      refine ⟨a :: A, B, by simp [hAB], ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ha
      · exact hA x hx

theorem tw_dw (l : List ℕ) (m : ℕ) (hm : m ∈ l) : ∃ A B, l = A ++ m :: B ∧ (∀ x ∈ A, x ≠ m) ∧
    l.takeWhile (fun y => y != m) = A ∧ (l.dropWhile (fun y => y != m)).drop 1 = B := by
  obtain ⟨A, B, hAB, hA⟩ := exists_split m l hm
  subst hAB
  exact ⟨A, B, rfl, hA, tw_split A B m hA, by rw [dw_split A B m hA]; rfl⟩

/-! ### The stack-sorting map -/

theorem ss_unfold (f : ℕ) (l : List ℕ) (hl : l ≠ []) :
    stackSort (f+1) l = stackSort f (l.takeWhile (fun y => y != l.foldr max 0)) ++
      stackSort f ((l.dropWhile (fun y => y != l.foldr max 0)).drop 1) ++ [l.foldr max 0] := by
  cases l with
  | nil => exact absurd rfl hl
  | cons x t => rfl

theorem ss_nil (f : ℕ) : stackSort f [] = [] := by
  cases f <;> rfl

theorem ss_fuel (k : ℕ) : ∀ (l : List ℕ), l.length ≤ k → ∀ f g, k ≤ f → k ≤ g →
    stackSort f l = stackSort g l := by
  induction k with
  | zero =>
    intro l hl f g _ _
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [ss_nil, ss_nil]
  | succ k ih =>
    intro l hl f g hf hg
    by_cases hl0 : l = []
    · subst hl0; rw [ss_nil, ss_nil]
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    rw [ss_unfold f' l hl0, ss_unfold g' l hl0]
    obtain ⟨A, B, hAB, _, h1, h2⟩ := tw_dw l (l.foldr max 0) (lmax_mem hl0)
    have hlen : l.length = A.length + B.length + 1 := by
      rw [hAB]; simp; omega
    rw [h1, h2, ih A (by omega) f' g' (by omega) (by omega),
      ih B (by omega) f' g' (by omega) (by omega)]

/-- The stack-sorting map with enough fuel. -/
def sS (l : List ℕ) : List ℕ := stackSort l.length l

theorem sS_fuel (l : List ℕ) (f : ℕ) (hf : l.length ≤ f) : stackSort f l = sS l :=
  ss_fuel l.length l le_rfl f l.length hf le_rfl

theorem sS_nil : sS [] = [] := rfl

theorem sS_split (L R : List ℕ) (m : ℕ) (hL : ∀ x ∈ L, x < m) (hR : ∀ x ∈ R, x ≤ m) :
    sS (L ++ m :: R) = sS L ++ sS R ++ [m] := by
  have hne : L ++ m :: R ≠ [] := by simp
  have hmax : (L ++ m :: R).foldr max 0 = m := by
    apply lmax_eq (by simp)
    intro x hx
    simp only [List.mem_append, List.mem_cons] at hx
    rcases hx with h | h | h
    · exact (hL x h).le
    · omega
    · exact hR x h
  have hLm : ∀ x ∈ L, x ≠ m := fun x hx => (hL x hx).ne
  show stackSort (L ++ m :: R).length (L ++ m :: R) = sS L ++ sS R ++ [m]
  rw [show (L ++ m :: R).length = (L.length + R.length) + 1 by simp; omega]
  rw [ss_unfold _ _ hne, hmax, tw_split L R m hLm, dw_split L R m hLm]
  simp only [List.drop_succ_cons, List.drop_zero]
  rw [sS_fuel L _ (by omega), sS_fuel R _ (by omega)]

theorem sS_perm (k : ℕ) : ∀ (l : List ℕ), l.length ≤ k → (sS l).Perm l := by
  induction k with
  | zero =>
    intro l hl
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    exact List.Perm.refl _
  | succ k ih =>
    intro l hl
    by_cases hl0 : l = []
    · subst hl0; exact List.Perm.refl _
    have hmem := lmax_mem hl0
    have hle : ∀ x ∈ l, x ≤ l.foldr max 0 := fun x hx => le_lmax hx
    generalize l.foldr max 0 = m at hmem hle
    obtain ⟨A, B, hAB, hA, -, -⟩ := tw_dw l m hmem
    subst hAB
    have hlen : (A ++ m :: B).length = A.length + B.length + 1 := by simp; omega
    have hA' : ∀ x ∈ A, x < m := fun x hx =>
      lt_of_le_of_ne (hle x (by simp [hx])) (hA x hx)
    have hB' : ∀ x ∈ B, x ≤ m := fun x hx => hle x (by simp [hx])
    rw [sS_split A B m hA' hB']
    have pA := ih A (by omega)
    have pB := ih B (by omega)
    exact ((pA.append pB).append (List.Perm.refl _)).trans
      ((List.perm_append_singleton _ _).trans List.perm_middle.symm)

theorem sS_perm' (l : List ℕ) : (sS l).Perm l := sS_perm l.length l le_rfl

/-! ### Preimages and their generating functions -/

/-- The stack-sorting preimages of `w` among the rearrangements of `w`. -/
def T (w : List ℕ) : Finset (List ℕ) := w.permutations.toFinset.filter (fun σ => sS σ = w)

theorem mem_T {w σ : List ℕ} : σ ∈ T w ↔ σ.Perm w ∧ sS σ = w := by
  simp [T, List.mem_permutations]

theorem T_nil : T [] = {[]} := by
  ext σ
  rw [mem_T, Finset.mem_singleton]
  constructor
  · rintro ⟨h, -⟩; exact List.perm_nil.mp h
  · rintro rfl; exact ⟨List.Perm.refl _, rfl⟩

noncomputable def Dsum (z : ℂ) (w : List ℕ) : ℂ := ∑ σ ∈ T w, z ^ dR σ

noncomputable def Psum (t : ℂ) (w : List ℕ) : ℂ := ∑ σ ∈ T w, t ^ pR σ

theorem Dsum_nil (z : ℂ) : Dsum z [] = 1 := by simp [Dsum, T_nil, dR]

theorem Psum_nil (t : ℂ) : Psum t [] = 1 := by simp [Psum, T_nil, pR]

/-! ### Statistics of `L ++ m :: R` with `m` largest -/

theorem dR_cons_max (m : ℕ) (R : List ℕ) (hR : ∀ x ∈ R, x < m) :
    dR (m :: R) = dR R + (if R = [] then 0 else 1) := by
  cases R with
  | nil => simp [dR]
  | cons b R' =>
    have hb : b < m := hR b (by simp)
    simp [dR, hb]
    omega

theorem dR_append_max (L R : List ℕ) (m : ℕ) (hL : ∀ x ∈ L, x < m) (hR : ∀ x ∈ R, x < m) :
    dR (L ++ m :: R) = dR L + dR R + (if R = [] then 0 else 1) := by
  induction L with
  | nil => simp [dR_cons_max m R hR, dR]
  | cons a t ih =>
    have ha : a < m := hL a (by simp)
    have ih' := ih (fun x hx => hL x (by simp [hx]))
    cases t with
    | nil =>
      have : ¬ m < a := by omega
      simp only [List.nil_append, List.cons_append] at ih' ⊢
      simp only [dR, this, if_false] at ih' ⊢
      rw [dR_cons_max m R hR]
      omega
    | cons b t' =>
      simp only [List.cons_append] at ih' ⊢
      simp only [dR] at ih' ⊢
      rw [ih']
      omega

theorem pR_cons_max (m : ℕ) (R : List ℕ) (hR : ∀ x ∈ R, x < m) : pR (m :: R) = pR R := by
  cases R with
  | nil => simp [pR]
  | cons b R' =>
    cases R' with
    | nil => simp [pR]
    | cons c R'' =>
      have hb : b < m := hR b (by simp)
      have : ¬ (m < b ∧ c < b) := fun h => by omega
      simp [pR, this]

theorem pR_two_max (a m : ℕ) (R : List ℕ) (ha : a < m) (hR : ∀ x ∈ R, x < m) :
    pR (a :: m :: R) = pR R + (if R = [] then 0 else 1) := by
  cases R with
  | nil => simp [pR]
  | cons c R' =>
    have hc : c < m := hR c (by simp)
    have h1 : pR (m :: c :: R') = pR (c :: R') := pR_cons_max m (c :: R') hR
    simp only [pR, ha, hc, and_self, if_true] at h1 ⊢
    simp only [reduceCtorEq, if_false]
    rw [h1]
    omega

theorem pR_append_max (L R : List ℕ) (m : ℕ) (hL : ∀ x ∈ L, x < m) (hR : ∀ x ∈ R, x < m) :
    pR (L ++ m :: R) = pR L + pR R + (if L ≠ [] ∧ R ≠ [] then 1 else 0) := by
  induction L with
  | nil => simp [pR_cons_max m R hR, pR]
  | cons a t ih =>
    have ha : a < m := hL a (by simp)
    have ih' := ih (fun x hx => hL x (by simp [hx]))
    cases t with
    | nil =>
      simp only [List.nil_append, List.cons_append]
      rw [pR_two_max a m R ha hR]
      by_cases hR0 : R = [] <;> simp [hR0, pR]
    | cons b t' =>
      have hb : b < m := hL b (by simp)
      cases t' with
      | nil =>
        simp only [List.nil_append, List.cons_append]
        have : ¬ (a < b ∧ m < b) := fun h => by omega
        simp only [pR, this, if_false]
        rw [pR_two_max b m R hb hR]
        by_cases hR0 : R = [] <;> simp [hR0]
      | cons c t'' =>
        simp only [List.cons_append] at ih' ⊢
        simp only [pR] at ih' ⊢
        rw [ih']
        simp only [ne_eq, reduceCtorEq, not_false_eq_true, true_and]
        omega

/-! ### Decomposing the preimages of `w' ++ [m]` -/

theorem sum_T_snoc (w' : List ℕ) (m : ℕ) (hw : w'.Nodup) (hm : ∀ x ∈ w', x < m)
    (g : List ℕ → ℂ) :
    ∑ σ ∈ T (w' ++ [m]), g σ = ∑ k ∈ range (w'.length + 1),
      ∑ L ∈ T (w'.take k), ∑ R ∈ T (w'.drop k), g (L ++ m :: R) := by
  have hrhs : (∑ k ∈ range (w'.length + 1),
      ∑ L ∈ T (w'.take k), ∑ R ∈ T (w'.drop k), g (L ++ m :: R)) =
      ∑ x ∈ (range (w'.length + 1)).sigma (fun k => T (w'.take k) ×ˢ T (w'.drop k)),
        g (x.2.1 ++ m :: x.2.2) := by
    rw [Finset.sum_sigma]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_product]
  rw [hrhs]
  symm
  have hwm : (w' ++ [m]).Nodup := by
    rw [List.nodup_append]
    refine ⟨hw, List.nodup_singleton m, ?_⟩
    intro x hx y hy
    simp only [List.mem_singleton] at hy
    subst hy
    exact (hm x hx).ne
  apply Finset.sum_nbij' (fun x => x.2.1 ++ m :: x.2.2)
    (fun σ => (⟨(σ.takeWhile (fun y => y != m)).length,
      (σ.takeWhile (fun y => y != m), (σ.dropWhile (fun y => y != m)).drop 1)⟩ :
        Σ _ : ℕ, List ℕ × List ℕ))
  · rintro ⟨k, L, R⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_product, Finset.mem_range] at hx
    obtain ⟨hk, hLT, hRT⟩ := hx
    rw [mem_T] at hLT hRT ⊢
    have hL' : ∀ x ∈ L, x < m := fun x hx =>
      hm x (List.mem_of_mem_take (hLT.1.mem_iff.mp hx))
    have hR' : ∀ x ∈ R, x < m := fun x hx =>
      hm x (List.mem_of_mem_drop (hRT.1.mem_iff.mp hx))
    refine ⟨?_, ?_⟩
    · refine ((hLT.1.append (hRT.1.cons m)).trans List.perm_middle).trans ?_
      rw [List.take_append_drop]
      exact (List.perm_append_singleton _ _).symm
    · rw [sS_split L R m hL' (fun x hx => (hR' x hx).le), hLT.2, hRT.2, List.take_append_drop]
  · intro σ hσ
    rw [mem_T] at hσ
    have hmσ : m ∈ σ := hσ.1.mem_iff.mpr (by simp)
    obtain ⟨A, B, hAB, hA, h1, h2⟩ := tw_dw σ m hmσ
    simp only [Finset.mem_sigma, Finset.mem_product, Finset.mem_range]
    rw [h1, h2]
    have hσnd : σ.Nodup := hσ.1.nodup_iff.mpr hwm
    have hle : ∀ x ∈ σ, x ≤ m := by
      intro x hx
      have := hσ.1.mem_iff.mp hx
      simp only [List.mem_append, List.mem_singleton] at this
      rcases this with h | h
      · exact (hm x h).le
      · omega
    subst hAB
    have hmB : m ∉ B := by
      have := (List.nodup_append.mp hσnd).2.1
      exact (List.nodup_cons.mp this).1
    have hA' : ∀ x ∈ A, x < m := fun x hx =>
      lt_of_le_of_ne (hle x (by simp [hx])) (hA x hx)
    have hB' : ∀ x ∈ B, x < m := fun x hx =>
      lt_of_le_of_ne (hle x (by simp [hx])) (fun h => hmB (h ▸ hx))
    have hs := hσ.2
    rw [sS_split A B m hA' (fun x hx => (hB' x hx).le)] at hs
    have hw' : sS A ++ sS B = w' := List.append_cancel_right hs
    have hlA : (sS A).length = A.length := (sS_perm' A).length_eq
    have htake : w'.take A.length = sS A := by
      rw [← hw', ← hlA]; simp
    have hdrop : w'.drop A.length = sS B := by
      rw [← hw', ← hlA]; simp
    refine ⟨?_, ?_, ?_⟩
    · have := congrArg List.length hw'
      simp only [List.length_append] at this
      omega
    · rw [mem_T, htake]; exact ⟨(sS_perm' A).symm, rfl⟩
    · rw [mem_T, hdrop]; exact ⟨(sS_perm' B).symm, rfl⟩
  · rintro ⟨k, L, R⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_product, Finset.mem_range] at hx
    obtain ⟨hk, hLT, hRT⟩ := hx
    rw [mem_T] at hLT
    have hL' : ∀ x ∈ L, x ≠ m := fun x hx =>
      (hm x (List.mem_of_mem_take (hLT.1.mem_iff.mp hx))).ne
    have hlen : L.length = k := by
      rw [hLT.1.length_eq, List.length_take]; omega
    simp only [tw_split L R m hL', dw_split L R m hL', List.drop_succ_cons, List.drop_zero, hlen]
  · intro σ hσ
    rw [mem_T] at hσ
    have hmσ : m ∈ σ := hσ.1.mem_iff.mpr (by simp)
    obtain ⟨A, B, hAB, hA, h1, h2⟩ := tw_dw σ m hmσ
    simp only [h1, h2]
    exact hAB.symm
  · intro x _
    rfl

/-! ### The main identity -/

theorem take_drop_facts (w' : List ℕ) (k : ℕ) (hk : k ≤ w'.length) {L R : List ℕ}
    (hL : L ∈ T (w'.take k)) (hR : R ∈ T (w'.drop k)) :
    (L = [] ↔ k = 0) ∧ (R = [] ↔ k = w'.length) := by
  rw [mem_T] at hL hR
  have h1 := hL.1.length_eq
  have h2 := hR.1.length_eq
  simp only [List.length_take, List.length_drop] at h1 h2
  constructor
  · rw [← List.length_eq_zero_iff]; omega
  · rw [← List.length_eq_zero_iff]; omega

theorem Dsum_snoc (z : ℂ) (w' : List ℕ) (m : ℕ) (hw : w'.Nodup) (hm : ∀ x ∈ w', x < m) :
    Dsum z (w' ++ [m]) = ∑ k ∈ range (w'.length + 1),
      (if k = w'.length then 1 else z) * (Dsum z (w'.take k) * Dsum z (w'.drop k)) := by
  rw [Dsum, sum_T_snoc w' m hw hm]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ w'.length := by have := Finset.mem_range.mp hk; omega
  rw [Dsum, Dsum, Finset.sum_mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro L hL
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro R hR
  have hfacts := take_drop_facts w' k hk' hL hR
  have hL' : ∀ x ∈ L, x < m := fun x hx =>
    hm x (List.mem_of_mem_take ((mem_T.mp hL).1.mem_iff.mp hx))
  have hR' : ∀ x ∈ R, x < m := fun x hx =>
    hm x (List.mem_of_mem_drop ((mem_T.mp hR).1.mem_iff.mp hx))
  rw [dR_append_max L R m hL' hR']
  by_cases hkn : k = w'.length
  · have : R = [] := hfacts.2.mpr hkn
    simp [this, hkn, pow_add]
  · have : R ≠ [] := fun h => hkn (hfacts.2.mp h)
    simp [this, hkn, pow_add, pow_succ]
    ring

theorem Psum_snoc (t : ℂ) (w' : List ℕ) (m : ℕ) (hw : w'.Nodup) (hm : ∀ x ∈ w', x < m) :
    Psum t (w' ++ [m]) = ∑ k ∈ range (w'.length + 1),
      (if k = 0 ∨ k = w'.length then 1 else t) * (Psum t (w'.take k) * Psum t (w'.drop k)) := by
  rw [Psum, sum_T_snoc w' m hw hm]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ w'.length := by have := Finset.mem_range.mp hk; omega
  rw [Psum, Psum, Finset.sum_mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro L hL
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro R hR
  have hfacts := take_drop_facts w' k hk' hL hR
  have hL' : ∀ x ∈ L, x < m := fun x hx =>
    hm x (List.mem_of_mem_take ((mem_T.mp hL).1.mem_iff.mp hx))
  have hR' : ∀ x ∈ R, x < m := fun x hx =>
    hm x (List.mem_of_mem_drop ((mem_T.mp hR).1.mem_iff.mp hx))
  rw [pR_append_max L R m hL' hR']
  by_cases hk0 : k = 0 ∨ k = w'.length
  · have : ¬ (L ≠ [] ∧ R ≠ []) := by
      rintro ⟨h1, h2⟩
      rcases hk0 with h | h
      · exact h1 (hfacts.1.mpr h)
      · exact h2 (hfacts.2.mpr h)
    simp only [this, hk0, if_false, if_true, add_zero, pow_add, one_mul]
  · have : L ≠ [] ∧ R ≠ [] := by
      refine ⟨fun h => hk0 (Or.inl (hfacts.1.mp h)), fun h => hk0 (Or.inr (hfacts.2.mp h))⟩
    simp only [this, hk0, if_false, if_true, and_self, ne_eq, not_false_eq_true, pow_add, pow_one]
    ring

theorem main_id (z u t : ℂ) (_hu : u ≠ 0) (h2 : 2 * u = 1 + z) (ht : t * u ^ 2 = z) (k : ℕ) :
    ∀ (w : List ℕ), w.length ≤ k → w.Nodup → Dsum z w = u ^ (w.length - 1) * Psum t w := by
  induction k with
  | zero =>
    intro w hw _
    have : w = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    simp [Dsum_nil, Psum_nil]
  | succ k ih =>
    intro w hw hnd
    by_cases hT : T w = ∅
    · simp [Dsum, Psum, hT]
    obtain ⟨σ, hσ⟩ := Finset.nonempty_iff_ne_empty.mpr hT
    by_cases hw0 : w = []
    · subst hw0; simp [Dsum_nil, Psum_nil]
    have hσ' := mem_T.mp hσ
    have hσ0 : σ ≠ [] := by
      intro h; subst h; exact hw0 (List.perm_nil.mp hσ'.1.symm)
    have hmem := lmax_mem hσ0
    have hle : ∀ x ∈ σ, x ≤ σ.foldr max 0 := fun x hx => le_lmax hx
    generalize σ.foldr max 0 = M at hmem hle
    obtain ⟨A, B, hAB, hA, -, -⟩ := tw_dw σ M hmem
    have hA' : ∀ x ∈ A, x < M := fun x hx =>
      lt_of_le_of_ne (hle x (by rw [hAB]; simp [hx])) (hA x hx)
    have hB' : ∀ x ∈ B, x ≤ M := fun x hx => hle x (by rw [hAB]; simp [hx])
    have hs := hσ'.2
    rw [hAB, sS_split A B M hA' hB'] at hs
    -- w = w' ++ [M]
    set w' := sS A ++ sS B with hw'def
    have hwe : w = w' ++ [M] := by rw [← hs]
    have hlt : ∀ x ∈ w', x < M := by
      intro x hx
      have hxw : x ∈ w := by rw [hwe]; simp [hx]
      have hxσ : x ∈ σ := hσ'.1.mem_iff.mpr hxw
      have hxM : x ≤ M := hle x hxσ
      have hnd' := hnd
      rw [hwe, List.nodup_append] at hnd'
      have hne : x ≠ M := fun h => by
        have := hnd'.2.2 x hx M (by simp)
        exact this h
      omega
    have hw'nd : w'.Nodup := by rw [hwe] at hnd; exact (List.nodup_append.mp hnd).1
    clear_value w'
    subst hwe
    have hlen : w'.length + 1 ≤ k + 1 := by simpa using hw
    have IHt : ∀ j, j ≤ w'.length → Dsum z (w'.take j) = u ^ ((w'.take j).length - 1) * Psum t (w'.take j) :=
      fun j _ => ih _ (by simp; omega) (hw'nd.sublist (List.take_sublist _ _))
    have IHd : ∀ j, j ≤ w'.length → Dsum z (w'.drop j) = u ^ ((w'.drop j).length - 1) * Psum t (w'.drop j) :=
      fun j _ => ih _ (by simp; omega) (hw'nd.sublist (List.drop_sublist _ _))
    rw [Dsum_snoc z w' M hw'nd hlt, Psum_snoc t w' M hw'nd hlt]
    simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel]
    rcases Nat.eq_zero_or_pos w'.length with h0 | hpos
    · have : w' = [] := List.eq_nil_of_length_eq_zero h0
      subst this
      simp [Dsum_nil, Psum_nil]
    obtain ⟨N, hN⟩ : ∃ N, w'.length = N + 1 := ⟨w'.length - 1, by omega⟩
    rw [hN, Finset.sum_range_succ, Finset.sum_range_succ', Finset.sum_range_succ,
      Finset.sum_range_succ']
    have hD := IHt (N + 1) (by omega)
    rw [List.take_of_length_le (by omega), hN] at hD
    simp only [Nat.add_sub_cancel] at hD
    have e1 : w'.take (N + 1) = w' := List.take_of_length_le (by omega)
    have e2 : w'.drop (N + 1) = [] := List.drop_of_length_le (by omega)
    simp only [e1, e2, List.take_zero, List.drop_zero, Dsum_nil, Psum_nil, hD]
    have hmid : ∑ i ∈ range N, (if i + 1 = N + 1 then 1 else z) *
        (Dsum z (w'.take (i + 1)) * Dsum z (w'.drop (i + 1))) =
        u ^ (N + 1) * ∑ i ∈ range N, (if i + 1 = 0 ∨ i + 1 = N + 1 then 1 else t) *
        (Psum t (w'.take (i + 1)) * Psum t (w'.drop (i + 1))) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hiN := Finset.mem_range.mp hi
      rw [if_neg (by omega), if_neg (by omega), IHt (i + 1) (by omega), IHd (i + 1) (by omega)]
      simp only [List.length_take, List.length_drop, hN]
      rw [show min (i + 1) (N + 1) - 1 = i by omega, show N + 1 - (i + 1) - 1 = N - i - 1 by omega]
      rw [show N + 1 = i + (N - i - 1) + 2 by omega, pow_add, pow_add]
      linear_combination (-(u ^ i * u ^ (N - i - 1) * Psum t (w'.take (i + 1)) *
        Psum t (w'.drop (i + 1)))) * ht
    rw [hmid]
    have h0N : (0 : ℕ) ≠ N + 1 := by omega
    simp only [h0N, if_false, if_true, true_or, or_true]
    linear_combination (-(u ^ N * Psum t w')) * h2

/-! ### Back to permutations of `Fin n` -/

theorem length_word {n : ℕ} (σ : Equiv.Perm (Fin n)) : (word σ).length = n := by
  simp [word]

theorem mem_word {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : ℕ) : x ∈ word σ ↔ x < n := by
  simp only [word, List.mem_ofFn]
  constructor
  · rintro ⟨i, rfl⟩; exact (σ i).isLt
  · intro hx; exact ⟨σ⁻¹ ⟨x, hx⟩, by simp⟩

theorem nodup_word {n : ℕ} (σ : Equiv.Perm (Fin n)) : (word σ).Nodup := by
  apply List.nodup_ofFn_ofInjective
  intro i j h
  exact σ.injective (Fin.ext h)

theorem word_perm {n : ℕ} (σ τ : Equiv.Perm (Fin n)) : (word σ).Perm (word τ) := by
  rw [List.perm_ext_iff_of_nodup (nodup_word σ) (nodup_word τ)]
  intro x
  rw [mem_word, mem_word]

theorem word_inj {n : ℕ} {σ τ : Equiv.Perm (Fin n)} (h : word σ = word τ) : σ = τ := by
  have h' := List.ofFn_injective h
  ext i
  exact congrFun h' i

theorem word_surj {n : ℕ} (π : Equiv.Perm (Fin n)) (l : List ℕ) (hl : l.Perm (word π)) :
    ∃ σ : Equiv.Perm (Fin n), word σ = l := by
  have hlen : l.length = n := by rw [hl.length_eq, length_word]
  have hnd : l.Nodup := hl.nodup_iff.mpr (nodup_word π)
  have hlt : ∀ x ∈ l, x < n := fun x hx => (mem_word π x).mp (hl.mem_iff.mp hx)
  let f : Fin n → Fin n := fun i => ⟨l[i.val]'(by omega), hlt _ (List.getElem_mem _)⟩
  have hf : Function.Injective f := by
    intro i j hij
    have : l[i.val]'(by omega) = l[j.val]'(by omega) := congrArg Fin.val hij
    exact Fin.ext ((hnd.getElem_inj_iff).mp this)
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf), ?_⟩
  apply List.ext_getElem
  · rw [length_word, hlen]
  · intro i h1 h2
    simp [word, f]

theorem transfer (n : ℕ) (π : Equiv.Perm (Fin n)) (F : List ℕ → ℂ) :
    ∑ σ ∈ univ.filter (fun σ : Equiv.Perm (Fin n) => stackSort n (word σ) = word π), F (word σ) =
      ∑ l ∈ T (word π), F l := by
  apply Finset.sum_nbij (fun σ => word σ)
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    rw [mem_T]
    refine ⟨word_perm σ π, ?_⟩
    show stackSort (word σ).length (word σ) = word π
    rw [length_word]
    exact hσ
  · intro σ _ τ _ h
    exact word_inj h
  · intro l hl
    rw [Finset.mem_coe, mem_T] at hl
    obtain ⟨σ, rfl⟩ := word_surj π l hl.1
    refine ⟨σ, ?_, rfl⟩
    rw [Finset.mem_coe, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have := hl.2
    unfold sS at this
    rwa [length_word] at this
  · intro σ _
    rfl

theorem des_eq {n : ℕ} (σ : Equiv.Perm (Fin n)) : des σ = dR (word σ) := by
  have := desCount (word σ)
  rw [length_word] at this
  exact this

theorem pk_eq {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ((range (n-2)).filter fun i => (word σ).getD i 0 < (word σ).getD (i+1) 0 ∧
      (word σ).getD (i+2) 0 < (word σ).getD (i+1) 0).card = pR (word σ) := by
  have := pkCount (word σ)
  rw [length_word] at this
  exact this

theorem solution : OMA.R_arxiv_2102_11836_R1.H1 := by
  intro n π
  dsimp only
  intro z hz
  have h1z : (1 + z) ≠ 0 := fun h => hz (by linear_combination h)
  have hu : (1 + z) / 2 ≠ 0 := div_ne_zero h1z two_ne_zero
  have h2 : 2 * ((1 + z) / 2) = 1 + z := by ring
  have ht : (4 * z / (1 + z) ^ 2) * ((1 + z) / 2) ^ 2 = z := by
    field_simp
    ring
  have hL : Polynomial.aeval z (fertPoly n π) = z * Dsum z (word π) := by
    rw [Dsum, ← transfer n π (fun l => z ^ dR l)]
    simp only [fertPoly, map_sum, map_pow, Polynomial.aeval_X, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    rw [des_eq, pow_succ, mul_comm]
  have hR : ∑ σ ∈ univ.filter (fun σ : Equiv.Perm (Fin n) => stackSort n (word σ) = word π),
      (4 * z / (1 + z) ^ 2) ^ ((range (n-2)).filter fun i => (word σ).getD i 0 <
        (word σ).getD (i+1) 0 ∧ (word σ).getD (i+2) 0 < (word σ).getD (i+1) 0).card =
      Psum (4 * z / (1 + z) ^ 2) (word π) := by
    rw [Psum, ← transfer n π (fun l => (4 * z / (1 + z) ^ 2) ^ pR l)]
    apply Finset.sum_congr rfl
    intro σ _
    rw [pk_eq]
  rw [hL, hR, main_id z ((1 + z) / 2) (4 * z / (1 + z) ^ 2) hu h2 ht (word π).length (word π)
    le_rfl (nodup_word π), length_word]
  ring

end OMA.W12Fert

theorem OMA.solution : OMA.R_arxiv_2102_11836_R1.H1 := OMA.W12Fert.solution
