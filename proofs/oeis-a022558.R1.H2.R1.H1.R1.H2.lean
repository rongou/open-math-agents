import OMAReductions.R_oeis_a022558_R1_H2_R1_H1_R1

-- Step oeis-a022558.R1.H2.R1.H1.R1.H2: hypothesis H2 of reduction oeis-a022558.R1.H2.R1.H1.R1
-- Credit: @grigiq
-- Explicit bijection p <-> (sigma, j, tau): p = sigma[0,j) ++ relabelled tau ++ sigma[l,k) ++ [k].

namespace A022558H2

open OMA.S_oeis_a022558


/-- `s` has the relative order of `pat`. -/
def PatL {k : ℕ} (pat : Fin k → ℕ) (s : List ℕ) : Prop :=
  s.length = k ∧ ∀ i j : Fin k, s[i.1]! < s[j.1]! ↔ pat i < pat j

/-- No sublist of `l` has the relative order of `pat`. -/
def AvL {k : ℕ} (pat : Fin k → ℕ) (l : List ℕ) : Prop :=
  ∀ s : List ℕ, s.Sublist l → ¬ PatL pat s

theorem AvL.of_sublist {k : ℕ} {pat : Fin k → ℕ} {l t : List ℕ} (h : AvL pat l)
    (ht : t.Sublist l) : AvL pat t := fun s hs => h s (hs.trans ht)

theorem PatL_map {k : ℕ} {pat : Fin k → ℕ} {s : List ℕ} {g : ℕ → ℕ}
    (hg : ∀ x ∈ s, ∀ y ∈ s, x < y ↔ g x < g y) : PatL pat (s.map g) ↔ PatL pat s := by
  unfold PatL
  simp only [List.length_map]
  constructor
  · rintro ⟨hl, h⟩
    refine ⟨hl, fun i j => ?_⟩
    have hi : i.1 < s.length := by omega
    have hj : j.1 < s.length := by omega
    rw [← h i j]
    simp only [getElem!_pos, List.length_map, hi, hj, List.getElem_map]
    exact hg _ (List.getElem_mem _) _ (List.getElem_mem _)
  · rintro ⟨hl, h⟩
    refine ⟨hl, fun i j => ?_⟩
    have hi : i.1 < s.length := by omega
    have hj : j.1 < s.length := by omega
    rw [← h i j]
    simp only [getElem!_pos, List.length_map, hi, hj, List.getElem_map]
    exact (hg _ (List.getElem_mem _) _ (List.getElem_mem _)).symm

theorem AvL_map {k : ℕ} {pat : Fin k → ℕ} {l : List ℕ} {g : ℕ → ℕ}
    (hg : ∀ x ∈ l, ∀ y ∈ l, x < y ↔ g x < g y) : AvL pat (l.map g) ↔ AvL pat l := by
  constructor
  · intro h s hs hp
    exact h (s.map g) (hs.map g) ((PatL_map fun x hx y hy => hg x (hs.subset hx) y (hs.subset hy)).mpr hp)
  · intro h s hs hp
    obtain ⟨s0, hs0, rfl⟩ := List.sublist_map_iff.mp hs
    exact h s0 hs0 ((PatL_map fun x hx y hy => hg x (hs0.subset hx) y (hs0.subset hy)).mp hp)

theorem avoids_iff_AvL {n k : ℕ} (p : Equiv.Perm (Fin n)) (pat : Fin k → ℕ) :
    AvoidsPattern p pat ↔ AvL pat (List.ofFn (fun i : Fin n => (p i).1)) := by
  set L := List.ofFn (fun i : Fin n => (p i).1) with hL
  have hlen : L.length = n := List.length_ofFn
  constructor
  · intro hp s hs ⟨hsl, hpat⟩
    apply hp
    obtain ⟨f, hf⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp hs
    let e1 : Fin k ↪o Fin s.length := (Fin.castOrderIso hsl.symm).toOrderEmbedding
    let e2 : Fin L.length ↪o Fin n := (Fin.castOrderIso hlen).toOrderEmbedding
    refine ⟨(e1.trans f).trans e2, fun i j => ?_⟩
    have key : ∀ i : Fin k, s[i.1]! = (p (((e1.trans f).trans e2) i)).1 := by
      intro i
      have hi : i.1 < s.length := by omega
      have := hf (e1 i)
      simp only [List.get_eq_getElem] at this
      simp only [getElem!_pos, hi]
      simp only [e1, e2, RelEmbedding.coe_trans, Function.comp_apply, OrderIso.coe_toOrderEmbedding,
        Fin.castOrderIso_apply, Fin.coe_cast] at this ⊢
      rw [this]
      simp [L, Fin.cast]
    rw [← hpat i j, key i, key j]
    rfl
  · rintro hl ⟨pos, hpos⟩
    let s := List.ofFn (fun i : Fin k => (p (pos i)).1)
    have hsl : s.length = k := List.length_ofFn
    apply hl s
    · rw [List.sublist_iff_exists_fin_orderEmbedding_get_eq]
      let e1 : Fin s.length ↪o Fin k := (Fin.castOrderIso hsl).toOrderEmbedding
      let e2 : Fin n ↪o Fin L.length := (Fin.castOrderIso hlen.symm).toOrderEmbedding
      refine ⟨(e1.trans pos).trans e2, fun ix => ?_⟩
      simp [s, L, e1, e2, Fin.cast]
    · refine ⟨hsl, fun i j => ?_⟩
      have hi : i.1 < s.length := by omega
      have hj : j.1 < s.length := by omega
      rw [← hpos i j]
      simp only [getElem!_pos, hi, hj]
      simp [s]




/-- Avoidance of 2143 restricted to positions satisfying `P`. -/
def Av2On (P : ℕ → Prop) (p : List ℕ) : Prop :=
  ∀ a b c d : ℕ, a < b → b < c → c < d → d < p.length → P a → P b → P c → P d →
    ¬ (p[b]! < p[a]! ∧ p[a]! < p[d]! ∧ p[d]! < p[c]!)

/-- Avoidance of 415263 restricted to positions satisfying `P`. -/
def Av6On (P : ℕ → Prop) (p : List ℕ) : Prop :=
  ∀ a b c d e f : ℕ, a < b → b < c → c < d → d < e → e < f → f < p.length →
    P a → P b → P c → P d → P e → P f →
    ¬ (p[b]! < p[d]! ∧ p[d]! < p[f]! ∧ p[f]! < p[a]! ∧ p[a]! < p[c]! ∧ p[c]! < p[e]!)

/-- Forward structure: lows before a high are increasing. -/
theorem lows_before_high_inc {p : List ℕ} (hnd : p.Nodup) (h2 : Av2On (fun _ => True) p)
    {N : ℕ} (hN : p.length = N + 1) {a b c : ℕ} (hab : a < b) (hbc : b < c) (hc : c < N)
    (ha : p[a]! < p[N]!) (hb : p[b]! < p[N]!) (hcN : p[N]! < p[c]!) : p[a]! < p[b]! := by
  rcases lt_trichotomy p[a]! p[b]! with h | h | h
  · exact h
  · exfalso
    have hab' : a ≠ b := by omega
    have : p[a]'(by omega) = p[b]'(by omega) := by
      simpa [getElem!_pos, hN, show a < N + 1 by omega, show b < N + 1 by omega] using h
    exact hab' ((hnd.getElem_inj_iff).mp this)
  · exact absurd ⟨h, ha, hcN⟩ (h2 a b c N hab hbc hc (by omega) trivial trivial trivial trivial)

/-- Inverse direction: the glued word avoids both patterns. -/
theorem glued_avoids {p : List ℕ} {N j Mp : ℕ} (hN : p.length = N + 1) (hjM : j ≤ Mp) (hMN : Mp ≤ N)
    (hne : ∀ i, i < N → p[i]! ≠ p[N]!)
    (hA : ∀ i, i < j → p[i]! < p[N]!)
    (hT : ∀ i, Mp ≤ i → i < N → p[i]! < p[N]!)
    (hinc : ∀ a b, a < b → b < Mp → p[a]! < p[N]! → p[b]! < p[N]! → p[a]! < p[b]!)
    (hσ2 : Av2On (fun i => p[i]! < p[N]!) p) (hσ6 : Av6On (fun i => p[i]! < p[N]!) p)
    (hτ2 : Av2On (fun i => j ≤ i ∧ (i < Mp ∨ i = N)) p)
    (hτ6 : Av6On (fun i => j ≤ i ∧ (i < Mp ∨ i = N)) p) :
    Av2On (fun _ => True) p ∧ Av6On (fun _ => True) p := by
  have hlh : ∀ i, i < N → ¬ p[i]! < p[N]! → p[N]! < p[i]! := fun i hi h =>
    lt_of_le_of_ne (not_lt.mp h) (Ne.symm (hne i hi))
  constructor
  · intro a b c d hab hbc hcd hd _ _ _ _ ⟨h1, h2, h3⟩
    by_cases hc : p[c]! < p[N]!
    · exact hσ2 a b c d hab hbc hcd hd (by omega) (by omega) hc (by omega) ⟨h1, h2, h3⟩
    have hc' := hlh c (by omega) hc
    have hcM : c < Mp := by
      by_contra hcon
      exact hc (hT c (by omega) (by omega))
    have hcj : j ≤ c := by
      by_contra hcon
      exact hc (hA c (by omega))
    by_cases ha : p[a]! < p[N]!
    · have := hinc a b hab (by omega) ha (by omega)
      omega
    have ha' := hlh a (by omega) ha
    have haj : j ≤ a := by
      by_contra hcon
      exact ha (hA a (by omega))
    have hdτ : d < Mp ∨ d = N := by
      by_cases hdN : d = N
      · exact Or.inr hdN
      · left
        by_contra hcon
        have := hT d (by omega) (by omega)
        omega
    exact hτ2 a b c d hab hbc hcd hd ⟨haj, Or.inl (by omega)⟩ ⟨by omega, Or.inl (by omega)⟩
      ⟨hcj, Or.inl hcM⟩ ⟨by omega, hdτ⟩ ⟨h1, h2, h3⟩
  · intro a b c d e f hab hbc hcd hde hef hf _ _ _ _ _ _ ⟨h1, h2, h3, h4, h5⟩
    by_cases he : p[e]! < p[N]!
    · exact hσ6 a b c d e f hab hbc hcd hde hef hf (by omega) (by omega) (by omega) (by omega) he
        (by omega) ⟨h1, h2, h3, h4, h5⟩
    have heM : e < Mp := by
      by_contra hcon
      exact he (hT e (by omega) (by omega))
    by_cases ha : p[a]! < p[N]!
    · have := hinc a b hab (by omega) ha (by omega)
      omega
    have ha' := hlh a (by omega) ha
    have haj : j ≤ a := by
      by_contra hcon
      exact ha (hA a (by omega))
    by_cases hfT : Mp ≤ f ∧ f < N
    · -- replace f by the final entry
      have hfl := hT f hfT.1 hfT.2
      have hlen : N < p.length := by omega
      exact hτ6 a b c d e N hab hbc hcd hde (by omega) hlen ⟨haj, Or.inl (by omega)⟩
        ⟨by omega, Or.inl (by omega)⟩ ⟨by omega, Or.inl (by omega)⟩ ⟨by omega, Or.inl (by omega)⟩
        ⟨by omega, Or.inl heM⟩ ⟨by omega, Or.inr rfl⟩ ⟨by omega, by omega, ha', by omega, h5⟩
    · have hfτ : f < Mp ∨ f = N := by omega
      exact hτ6 a b c d e f hab hbc hcd hde hef hf ⟨haj, Or.inl (by omega)⟩
        ⟨by omega, Or.inl (by omega)⟩ ⟨by omega, Or.inl (by omega)⟩ ⟨by omega, Or.inl (by omega)⟩
        ⟨by omega, Or.inl heM⟩ ⟨by omega, hfτ⟩ ⟨h1, h2, h3, h4, h5⟩




/-- Values at strictly increasing indices form a sublist. -/
theorem ofFn_sublist (l : List ℕ) {m : ℕ} (f : Fin m → ℕ) (hf : StrictMono f)
    (hlt : ∀ i, f i < l.length) : (List.ofFn (fun i => l[f i]!)).Sublist l := by
  rw [List.sublist_iff_exists_fin_orderEmbedding_get_eq]
  let g : Fin (List.ofFn (fun i => l[f i]!)).length → Fin l.length :=
    fun i => ⟨f (Fin.cast List.length_ofFn i), hlt _⟩
  have hg : StrictMono g := by
    intro a b hab
    show f (Fin.cast _ a) < f (Fin.cast _ b)
    exact hf (show Fin.cast List.length_ofFn a < Fin.cast List.length_ofFn b from hab)
  refine ⟨OrderEmbedding.ofStrictMono g hg, fun ix => ?_⟩
  show (List.ofFn (fun i => l[f i]!))[ix.1] = l[(g ix).1]
  rw [List.getElem_ofFn, getElem!_pos l _ (hlt _)]
  rfl

/-- Sublist form of 2143-avoidance gives the index form. -/
theorem av2On_of_AvL {l t : List ℕ} {P : ℕ → Prop}
    (hsub : ∀ a b c d : ℕ, a < b → b < c → c < d → d < l.length → P a → P b → P c → P d →
      [l[a]!, l[b]!, l[c]!, l[d]!].Sublist t)
    (h : AvL ![2, 1, 4, 3] t) : Av2On P l := by
  intro a b c d hab hbc hcd hd ha hb hc hdd ⟨h1, h2, h3⟩
  have hs := hsub a b c d hab hbc hcd hd ha hb hc hdd
  generalize l[a]! = x1 at hs h1 h2 h3
  generalize l[b]! = x2 at hs h1 h2 h3
  generalize l[c]! = x3 at hs h1 h2 h3
  generalize l[d]! = x4 at hs h1 h2 h3
  apply h _ hs
  refine ⟨rfl, fun i j => ?_⟩
  fin_cases i <;> fin_cases j <;> simp <;> omega

theorem av6On_of_AvL {l t : List ℕ} {P : ℕ → Prop}
    (hsub : ∀ a b c d e f : ℕ, a < b → b < c → c < d → d < e → e < f → f < l.length →
      P a → P b → P c → P d → P e → P f →
      [l[a]!, l[b]!, l[c]!, l[d]!, l[e]!, l[f]!].Sublist t)
    (h : AvL ![4, 1, 5, 2, 6, 3] t) : Av6On P l := by
  intro a b c d e f hab hbc hcd hde hef hf ha hb hc hd he hff ⟨h1, h2, h3, h4, h5⟩
  have hs := hsub a b c d e f hab hbc hcd hde hef hf ha hb hc hd he hff
  generalize l[a]! = x1 at hs h1 h2 h3 h4 h5
  generalize l[b]! = x2 at hs h1 h2 h3 h4 h5
  generalize l[c]! = x3 at hs h1 h2 h3 h4 h5
  generalize l[d]! = x4 at hs h1 h2 h3 h4 h5
  generalize l[e]! = x5 at hs h1 h2 h3 h4 h5
  generalize l[f]! = x6 at hs h1 h2 h3 h4 h5
  apply h _ hs
  refine ⟨rfl, fun i j => ?_⟩
  fin_cases i <;> fin_cases j <;> simp <;> omega

theorem sub4 (l : List ℕ) {a b c d : ℕ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hd : d < l.length) : [l[a]!, l[b]!, l[c]!, l[d]!].Sublist l := by
  have := ofFn_sublist l ![a, b, c, d] (by
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp [Fin.lt_def] at hxy ⊢ <;> omega)
    (by intro i; fin_cases i <;> simp <;> omega)
  simpa [List.ofFn_succ] using this

theorem sub6 (l : List ℕ) {a b c d e f : ℕ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hde : d < e) (hef : e < f) (hf : f < l.length) :
    [l[a]!, l[b]!, l[c]!, l[d]!, l[e]!, l[f]!].Sublist l := by
  have := ofFn_sublist l ![a, b, c, d, e, f] (by
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp [Fin.lt_def] at hxy ⊢ <;> omega)
    (by intro i; fin_cases i <;> simp <;> omega)
  simpa [List.ofFn_succ] using this

/-- Full avoidance from the index form. -/
theorem AvL_of_av2On {l : List ℕ} (h : Av2On (fun _ => True) l) : AvL ![2, 1, 4, 3] l := by
  intro s hs ⟨hl, hp⟩
  obtain ⟨f, hf⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp hs
  have hv : ∀ i : Fin 4, s[i.1]! = l[(f (Fin.cast hl.symm i)).1]! := by
    intro i
    have := hf (Fin.cast hl.symm i)
    simp only [List.get_eq_getElem, Fin.val_cast] at this
    have hi : i.1 < s.length := by rw [hl]; exact i.2
    rw [getElem!_pos s i.1 hi, getElem!_pos l _ (f _).2]
    exact this
  have m : ∀ x y : Fin 4, x < y → (f (Fin.cast hl.symm x)).1 < (f (Fin.cast hl.symm y)).1 :=
    fun x y hxy => f.strictMono (show Fin.cast hl.symm x < Fin.cast hl.symm y from hxy)
  have p10 := (hp 1 0).mpr (by decide)
  have p03 := (hp 0 3).mpr (by decide)
  have p32 := (hp 3 2).mpr (by decide)
  rw [hv, hv] at p10 p03 p32
  exact h _ _ _ _ (m 0 1 (by decide)) (m 1 2 (by decide)) (m 2 3 (by decide))
    (f (Fin.cast hl.symm 3)).2 trivial trivial trivial trivial ⟨p10, p03, p32⟩

theorem AvL_of_av6On {l : List ℕ} (h : Av6On (fun _ => True) l) : AvL ![4, 1, 5, 2, 6, 3] l := by
  intro s hs ⟨hl, hp⟩
  obtain ⟨f, hf⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp hs
  have hv : ∀ i : Fin 6, s[i.1]! = l[(f (Fin.cast hl.symm i)).1]! := by
    intro i
    have := hf (Fin.cast hl.symm i)
    simp only [List.get_eq_getElem, Fin.val_cast] at this
    have hi : i.1 < s.length := by rw [hl]; exact i.2
    rw [getElem!_pos s i.1 hi, getElem!_pos l _ (f _).2]
    exact this
  have m : ∀ x y : Fin 6, x < y → (f (Fin.cast hl.symm x)).1 < (f (Fin.cast hl.symm y)).1 :=
    fun x y hxy => f.strictMono (show Fin.cast hl.symm x < Fin.cast hl.symm y from hxy)
  have q1 := (hp 1 3).mpr (by decide)
  have q2 := (hp 3 5).mpr (by decide)
  have q3 := (hp 5 0).mpr (by decide)
  have q4 := (hp 0 2).mpr (by decide)
  have q5 := (hp 2 4).mpr (by decide)
  rw [hv, hv] at q1 q2 q3 q4 q5
  exact h _ _ _ _ _ _ (m 0 1 (by decide)) (m 1 2 (by decide)) (m 2 3 (by decide))
    (m 3 4 (by decide)) (m 4 5 (by decide))
    (f (Fin.cast hl.symm 5)).2 trivial trivial trivial trivial trivial trivial ⟨q1, q2, q3, q4, q5⟩




def runLen : List ℕ → ℕ
  | [] => 0
  | [_] => 1
  | a :: b :: t => if a < b then runLen (b :: t) + 1 else 1

def IncL (l : List ℕ) (w : ℕ) : Prop :=
  w ≤ l.length ∧ ∀ a b, a < b → b < w → l[a]! < l[b]!

theorem runLen_le (l : List ℕ) : runLen l ≤ l.length := by
  induction l with
  | nil => simp [runLen]
  | cons a t ih =>
    cases t with
    | nil => simp [runLen]
    | cons b t =>
      simp only [runLen, List.length_cons] at ih ⊢
      split_ifs <;> omega

theorem incL_cons_succ (a : ℕ) (l : List ℕ) (w : ℕ) :
    IncL (a :: l) (w + 1) ↔ IncL l w ∧ (0 < w → a < l[0]!) := by
  constructor
  · rintro ⟨hw, h⟩
    simp only [List.length_cons] at hw
    refine ⟨⟨by omega, fun x y hxy hy => ?_⟩, fun hw0 => ?_⟩
    · have := h (x + 1) (y + 1) (by omega) (by omega)
      simpa using this
    · have := h 0 1 (by omega) (by omega)
      simpa using this
  · rintro ⟨⟨hw, h⟩, h0⟩
    refine ⟨by simp; omega, fun x y hxy hy => ?_⟩
    obtain ⟨y, rfl⟩ : ∃ y', y = y' + 1 := ⟨y - 1, by omega⟩
    rcases x with _ | x
    · simp only [List.getElem!_cons_zero, List.getElem!_cons_succ]
      rcases Nat.eq_zero_or_pos y with hy0 | hy0
      · subst hy0; exact h0 (by omega)
      · exact lt_trans (h0 (by omega)) (h 0 y hy0 (by omega))
    · simp only [List.getElem!_cons_succ]
      exact h x y (by omega) (by omega)

theorem incL_zero (l : List ℕ) : IncL l 0 := ⟨Nat.zero_le _, fun _ _ _ h => absurd h (by omega)⟩

theorem incL_iff (l : List ℕ) (w : ℕ) : IncL l w ↔ w ≤ runLen l := by
  induction l generalizing w with
  | nil =>
    simp only [runLen, IncL, List.length_nil]
    constructor
    · exact fun h => h.1
    · intro h; exact ⟨h, fun _ _ _ hb => absurd hb (by omega)⟩
  | cons a t ih =>
    rcases w with _ | w
    · simp [incL_zero]
    rw [incL_cons_succ]
    cases t with
    | nil =>
      simp only [runLen, IncL, List.length_nil]
      constructor
      · rintro ⟨⟨h, _⟩, _⟩; omega
      · intro h; exact ⟨⟨by omega, fun _ _ _ hb => absurd hb (by omega)⟩, fun h' => absurd h' (by omega)⟩
    | cons b t =>
      rw [ih]
      simp only [runLen, List.getElem!_cons_zero]
      split_ifs with hab
      · constructor
        · rintro ⟨h, _⟩; omega
        · intro h; exact ⟨by omega, fun _ => hab⟩
      · constructor
        · rintro ⟨h, h'⟩
          rcases Nat.eq_zero_or_pos w with hw | hw
          · omega
          · exact absurd (h' hw) hab
        · intro h
          have hw : w = 0 := by omega
          subst hw
          exact ⟨Nat.zero_le _, fun h' => absurd h' (by omega)⟩




def rank (l : List ℕ) (x : ℕ) : ℕ := (l.filter (· < x)).length

def std (l : List ℕ) : List ℕ := l.map (rank l)

theorem rank_map {l : List ℕ} {g : ℕ → ℕ} (hg : ∀ x ∈ l, ∀ y ∈ l, x < y ↔ g x < g y)
    {x : ℕ} (hx : x ∈ l) : rank (l.map g) (g x) = rank l x := by
  unfold rank
  rw [List.filter_map, List.length_map]
  congr 1
  apply List.filter_congr
  intro y hy
  simp only [Function.comp_apply, decide_eq_decide]
  exact (hg y hy x hx).symm

theorem std_map {l : List ℕ} {g : ℕ → ℕ} (hg : ∀ x ∈ l, ∀ y ∈ l, x < y ↔ g x < g y) :
    std (l.map g) = std l := by
  unfold std
  rw [List.map_map]
  apply List.map_congr_left
  intro x hx
  exact rank_map hg hx

theorem rank_range {n x : ℕ} (hx : x ≤ n) : rank (List.range n) x = x := by
  unfold rank
  induction n with
  | zero => simp at hx; subst hx; simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append]
    rcases Nat.lt_or_ge n x with h | h
    · have : x = n + 1 := by omega
      subst this
      have h1 : (List.filter (· < n + 1) (List.range n)) = List.range n :=
        List.filter_eq_self.mpr (fun a ha => by simp [List.mem_range] at ha ⊢; omega)
      rw [h1]; simp
    · rw [ih (by omega)]
      simp; omega

theorem rank_perm {l l' : List ℕ} (h : l.Perm l') (x : ℕ) : rank l x = rank l' x :=
  (h.filter _).length_eq

theorem std_eq_self {l : List ℕ} (h : l.Perm (List.range l.length)) : std l = l := by
  unfold std
  conv_rhs => rw [← List.map_id l]
  apply List.map_congr_left
  intro x hx
  have hlt := List.mem_range.mp (h.mem_iff.mp hx)
  rw [rank_perm h, rank_range hlt.le]
  rfl

theorem rank_lt_rank {l : List ℕ} {x y : ℕ} (hx : x ∈ l) (hxy : x < y) : rank l x < rank l y := by
  unfold rank
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
  induction l with
  | nil => simp at hx
  | cons a t ih =>
    rw [List.countP_cons, List.countP_cons]
    have hmono : t.countP (fun z => decide (z < x)) ≤ t.countP (fun z => decide (z < y)) :=
      List.countP_mono_left (fun z _ hz => by simp at hz ⊢; omega)
    rcases List.mem_cons.mp hx with rfl | hxt
    · simp [hxy]; omega
    · have := ih hxt
      split_ifs <;> simp_all <;> omega

theorem perm_range_iff {n : ℕ} (l : List ℕ) :
    l.Perm (List.range n) ↔ l.length = n ∧ l.Nodup ∧ ∀ x ∈ l, x < n := by
  constructor
  · intro hp
    exact ⟨hp.length_eq.trans (List.length_range), hp.nodup_iff.mpr List.nodup_range,
      fun x hx => List.mem_range.mp (hp.mem_iff.mp hx)⟩
  · rintro ⟨hlen, hnd, hlt⟩
    refine List.perm_ext_iff_of_nodup hnd List.nodup_range |>.mpr ?_
    have hsub : l.toFinset ⊆ Finset.range n := fun x hx =>
      Finset.mem_range.mpr (hlt x (List.mem_toFinset.mp hx))
    have hcard : (Finset.range n).card ≤ l.toFinset.card := by
      rw [List.toFinset_card_of_nodup hnd, Finset.card_range, hlen]
    have hset : l.toFinset = Finset.range n := Finset.eq_of_subset_of_card_le hsub hcard
    intro x
    rw [← List.mem_toFinset, hset, Finset.mem_range, List.mem_range]

theorem rank_lt_iff {l : List ℕ} {x y : ℕ} (hx : x ∈ l) (hy : y ∈ l) :
    rank l x < rank l y ↔ x < y := by
  constructor
  · intro h
    rcases lt_trichotomy x y with hxy | rfl | hxy
    · exact hxy
    · omega
    · have := rank_lt_rank hy hxy; omega
  · exact rank_lt_rank hx

theorem rank_lt_length {l : List ℕ} {x : ℕ} (hx : x ∈ l) : rank l x < l.length := by
  unfold rank
  exact List.length_filter_lt_length_iff_exists.mpr ⟨x, hx, by simp⟩

theorem std_perm {l : List ℕ} (h : l.Nodup) : (std l).Perm (List.range l.length) := by
  rw [perm_range_iff]
  refine ⟨by simp [std], ?_, ?_⟩
  · apply h.map_on
    intro x hx y hy hxy
    rcases lt_trichotomy x y with hlt | heq | hlt
    · have := rank_lt_rank hx hlt; omega
    · exact heq
    · have := rank_lt_rank hy hlt; omega
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
    exact rank_lt_length hx


abbrev pat2 : Fin 4 → ℕ := ![2, 1, 4, 3]
abbrev pat6 : Fin 6 → ℕ := ![4, 1, 5, 2, 6, 3]

def TrimL (L m w : ℕ) (τ : List ℕ) : Prop :=
  τ.Perm (List.range (L + 1 + m)) ∧ AvL pat2 τ ∧ AvL pat6 τ ∧ τ[L + m]! = L ∧
    τ.Pairwise (fun x y => x < L → y < L → x < y) ∧ (0 < L → τ[0]! ≠ 0) ∧ IncL τ w

def SigL (k l : ℕ) (σ : List ℕ) : Prop :=
  σ.Perm (List.range k) ∧ AvL pat2 σ ∧ AvL pat6 σ ∧ runLen σ = l

theorem range_filter_lt {n L : ℕ} (h : L ≤ n) : (List.range n).filter (· < L) = List.range L := by
  induction n with
  | zero => simp at h; subst h; simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append]
    rcases Nat.lt_or_ge n L with h' | h'
    · have hL : L = n + 1 := by omega
      subst hL
      rw [List.filter_eq_self.mpr (fun a ha => by simp [List.mem_range] at ha ⊢; omega)]
      simp [List.range_succ]
    · rw [ih h']
      simp; omega

theorem tau_lows {L m w : ℕ} {τ : List ℕ} (hτ : TrimL L m w τ) :
    τ.filter (· < L) = List.range L := by
  apply List.Perm.eq_of_pairwise (le := (· < ·)) (fun a b _ _ h1 h2 => by omega)
  · rw [List.pairwise_filter]
    exact hτ.2.2.2.2.1.imp (fun h hx hy => h (by simpa using hx) (by simpa using hy))
  · exact List.pairwise_lt_range
  · rw [← range_filter_lt (show L ≤ L + 1 + m by omega)]
    exact hτ.1.filter _


def unstd (σ : List ℕ) (l j k : ℕ) (y : ℕ) : ℕ :=
  if y < l - j then σ[y + j]! else y - (l - j) + k

/-- p = σ[0,j) ++ relabel(τ without its last entry) ++ σ[l,k) ++ [k]. -/
def glue (σ : List ℕ) (l j k : ℕ) (τ : List ℕ) : List ℕ :=
  σ.take j ++ (τ.dropLast.map (unstd σ l j k)) ++ σ.drop l ++ [k]

theorem sig_facts {k l : ℕ} {σ : List ℕ} (hσ : SigL k l σ) :
    σ.length = k ∧ σ.Nodup ∧ (∀ x ∈ σ, x < k) ∧ IncL σ l ∧ l ≤ k := by
  obtain ⟨h1, h2, h3⟩ := (perm_range_iff σ).mp hσ.1
  refine ⟨h1, h2, h3, (incL_iff σ l).mpr hσ.2.2.2.ge, ?_⟩
  have := runLen_le σ
  rw [hσ.2.2.2] at this
  omega

theorem tau_facts {L m w : ℕ} {τ : List ℕ} (hτ : TrimL L m w τ) :
    τ.length = L + 1 + m ∧ τ.Nodup ∧ (∀ y ∈ τ, y < L + 1 + m) ∧ τ = τ.dropLast ++ [L] := by
  obtain ⟨h1, h2, h3⟩ := (perm_range_iff τ).mp hτ.1
  refine ⟨h1, h2, h3, ?_⟩
  have hne : τ ≠ [] := by intro h; rw [h, List.length_nil] at h1; omega
  have hl : τ.getLast hne = L := by
    rw [List.getLast_eq_getElem, ← getElem!_pos τ _ (by omega), show τ.length - 1 = L + m by omega]
    exact hτ.2.2.2.1
  conv_lhs => rw [← List.dropLast_append_getLast hne, hl]

theorem unstd_lt {k l j : ℕ} {σ : List ℕ} (hσ : SigL k l σ) (hj : j ≤ l) {y : ℕ} (hy : y < l - j) :
    unstd σ l j k y < k := by
  obtain ⟨h1, -, h3, -, hlk⟩ := sig_facts hσ
  simp only [unstd, hy, if_true]
  rw [getElem!_pos σ (y + j) (by omega)]
  exact h3 _ (List.getElem_mem _)

theorem unstd_ge {k l j : ℕ} {σ : List ℕ} {y : ℕ} (hy : l - j ≤ y) :
    k ≤ unstd σ l j k y := by
  simp only [unstd, show ¬ y < l - j by omega, if_false]
  omega

theorem unstd_strict {k l j : ℕ} {σ : List ℕ} (hσ : SigL k l σ) (hj : j ≤ l) {y z : ℕ}
    (hyz : y < z) : unstd σ l j k y < unstd σ l j k z := by
  obtain ⟨h1, -, h3, hinc, hlk⟩ := sig_facts hσ
  by_cases hz : z < l - j
  · have hy : y < l - j := by omega
    simp only [unstd, hy, hz, if_true]
    exact hinc.2 _ _ (by omega) (by omega)
  · by_cases hy : y < l - j
    · exact lt_of_lt_of_le (unstd_lt hσ hj hy) (unstd_ge (by omega))
    · simp only [unstd, hy, hz, if_false]
      omega

theorem filter_glue {σ τ : List ℕ} {k l j m w : ℕ} (hσ : SigL k l σ) (hj : j ≤ l)
    (hτ : TrimL (l - j) m w τ) : (glue σ l j k τ).filter (· < k) = σ := by
  obtain ⟨h1, -, h3, -, hlk⟩ := sig_facts hσ
  obtain ⟨t1, -, t3, t4⟩ := tau_facts hτ
  have hmid : (τ.dropLast.map (unstd σ l j k)).filter (· < k) = (σ.drop j).take (l - j) := by
    rw [List.filter_map]
    have hf : τ.dropLast.filter ((fun x => decide (x < k)) ∘ unstd σ l j k) =
        τ.dropLast.filter (· < l - j) := by
      apply List.filter_congr
      intro y _
      simp only [Function.comp_apply, decide_eq_decide]
      constructor
      · intro h
        by_contra hc
        exact absurd h (not_lt.mpr (unstd_ge (by omega)))
      · intro h; exact unstd_lt hσ hj h
    have hd : τ.dropLast.filter (· < l - j) = List.range (l - j) := by
      rw [← tau_lows hτ]
      conv_rhs => rw [t4]
      rw [List.filter_append]
      simp
    rw [hf, hd]
    apply List.ext_getElem
    · simp; omega
    · intro i hi1 hi2
      simp only [List.length_map, List.length_range] at hi1
      simp only [List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop, unstd,
        hi1, if_true]
      rw [getElem!_pos σ (i + j) (by omega)]
      congr 1; omega
  unfold glue
  rw [List.filter_append, List.filter_append, List.filter_append, hmid]
  rw [List.filter_eq_self.mpr (fun a ha => by simpa using h3 a (List.mem_of_mem_take ha)),
    List.filter_eq_self.mpr (fun a ha => by simpa using h3 a (List.mem_of_mem_drop ha))]
  simp only [List.filter_cons, lt_irrefl, decide_false, Bool.false_eq_true, if_false, List.filter_nil,
    List.append_nil]
  have : (σ.drop j).take (l - j) ++ σ.drop l = σ.drop j := by
    conv_rhs => rw [← List.take_append_drop (l - j) (σ.drop j)]
    rw [List.drop_drop]; congr 2; omega
  rw [List.append_assoc, this, List.take_append_drop]


def firstHigh (p : List ℕ) (k : ℕ) : ℕ := (p.takeWhile (· < k)).length

def tauOf (p : List ℕ) (k : ℕ) : List ℕ :=
  std ((p.drop (firstHigh p k)).take
    (p.length - 1 - firstHigh p k - (k - runLen (p.filter (· < k)))) ++ [k])

theorem tau_head {L m w : ℕ} {τ : List ℕ} (hτ : TrimL L m w τ) (hm : 0 < m) :
    L < τ[0]! := by
  obtain ⟨t1, t2, -, t4⟩ := tau_facts hτ
  have h0 : 0 < τ.length := by omega
  rcases lt_trichotomy τ[0]! L with h | h | h
  · exfalso
    have hL : 0 < L := by omega
    have hf := tau_lows hτ
    obtain ⟨a, t, ht⟩ : ∃ a t, τ = a :: t := by
      cases τ with
      | nil => simp at h0
      | cons a t => exact ⟨a, t, rfl⟩
    subst ht
    simp only [getElem!_pos (a :: t) 0 h0, List.getElem_cons_zero] at h
    rw [List.filter_cons, if_pos (by simpa using h)] at hf
    have : a = 0 := by
      have := congrArg List.head? hf
      simp at this
      rcases L with _ | L
      · omega
      · simpa [List.range_succ_eq_map] using this
    have h6 := hτ.2.2.2.2.2.1 hL
    simp [this] at h6
  · exfalso
    have h4 := hτ.2.2.2.1
    rw [getElem!_pos τ 0 h0] at h
    rw [getElem!_pos τ (L + m) (by omega)] at h4
    have := (t2.getElem_inj_iff (i := 0) (j := L + m) (hi := h0) (hj := by omega)).mp (h.trans h4.symm)
    omega
  · exact h

theorem firstHigh_glue {σ τ : List ℕ} {k l j m w : ℕ} (hσ : SigL k l σ) (hj : j ≤ l) (hm : 0 < m)
    (hτ : TrimL (l - j) m w τ) : firstHigh (glue σ l j k τ) k = j := by
  obtain ⟨h1, -, h3, -, hlk⟩ := sig_facts hσ
  obtain ⟨t1, -, -, t4⟩ := tau_facts hτ
  have hh := tau_head hτ hm
  have hd : τ.dropLast = τ[0]! :: τ.dropLast.tail := by
    have hlen : 0 < τ.dropLast.length := by simp; omega
    rw [getElem!_pos τ 0 (by omega)]
    conv_lhs => rw [← List.cons_head_tail (List.ne_nil_of_length_pos hlen)]
    congr 1
    rw [List.head_eq_getElem, List.getElem_dropLast]
  unfold firstHigh glue
  rw [List.append_assoc, List.append_assoc, List.takeWhile_append_of_pos
    (fun a ha => by simpa using h3 a (List.mem_of_mem_take ha))]
  rw [hd, List.map_cons, List.cons_append, List.takeWhile_cons_of_neg
    (by simpa using unstd_ge (σ := σ) (k := k) (show l - j ≤ τ[0]! by omega))]
  simp; omega

theorem tauOf_glue {σ τ : List ℕ} {k l j m w : ℕ} (hσ : SigL k l σ) (hj : j ≤ l) (hm : 0 < m)
    (hτ : TrimL (l - j) m w τ) : tauOf (glue σ l j k τ) k = τ := by
  obtain ⟨h1, -, h3, -, hlk⟩ := sig_facts hσ
  obtain ⟨t1, -, t3, t4⟩ := tau_facts hτ
  unfold tauOf
  rw [filter_glue hσ hj hτ, hσ.2.2.2, firstHigh_glue hσ hj hm hτ]
  have hlen : (glue σ l j k τ).length - 1 - j - (k - l) = l - j + m := by
    simp [glue, h1]; omega
  rw [hlen]
  have hdrop : ((glue σ l j k τ).drop j).take (l - j + m) = τ.dropLast.map (unstd σ l j k) := by
    unfold glue
    rw [List.append_assoc, List.append_assoc, List.drop_append_of_le_length (by simp [h1] <;> omega)]
    rw [List.drop_eq_nil_of_le (by simp [h1] <;> omega), List.nil_append]
    rw [List.take_append_of_le_length (by simp <;> omega)]
    rw [List.take_of_length_le (by simp <;> omega)]
  rw [hdrop]
  have hk : unstd σ l j k (l - j) = k := by simp [unstd]
  have : τ.dropLast.map (unstd σ l j k) ++ [k] = τ.map (unstd σ l j k) := by
    conv_rhs => rw [t4]
    rw [List.map_append, List.map_singleton, hk]
  rw [this, std_map (fun x _ y _ => ⟨fun h => unstd_strict hσ hj h, fun h => by
    by_contra hc
    rcases Nat.lt_or_ge y x with h' | h'
    · exact absurd h (not_lt.mpr (unstd_strict hσ hj h').le)
    · have : x = y := by omega
      subst this; exact lt_irrefl _ h⟩)]
  exact std_eq_self (by rw [t1]; exact hτ.1)


theorem sigma_split {σ : List ℕ} {l j : ℕ} (hj : j ≤ l) :
    σ.take j ++ (σ.drop j).take (l - j) ++ σ.drop l = σ := by
  have : (σ.drop j).take (l - j) ++ σ.drop l = σ.drop j := by
    conv_rhs => rw [← List.take_append_drop (l - j) (σ.drop j)]
    rw [List.drop_drop]; congr 2; omega
  rw [List.append_assoc, this, List.take_append_drop]

theorem map_range_unstd {σ : List ℕ} {k l j : ℕ} (hσ : SigL k l σ) (hj : j ≤ l) :
    (List.range (l - j)).map (unstd σ l j k) = (σ.drop j).take (l - j) := by
  obtain ⟨h1, -, -, -, hlk⟩ := sig_facts hσ
  apply List.ext_getElem
  · simp; omega
  · intro i hi1 hi2
    simp only [List.length_map, List.length_range] at hi1
    simp only [List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop, unstd,
      hi1, if_true]
    rw [getElem!_pos σ (i + j) (by omega)]
    congr 1; omega

theorem map_high_unstd {σ : List ℕ} {k l j m : ℕ} :
    ((List.range m).map (fun i => l - j + 1 + i)).map (unstd σ l j k) =
      (List.range m).map (fun i => k + 1 + i) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro i _
  show unstd σ l j k (l - j + 1 + i) = k + 1 + i
  unfold unstd
  rw [if_neg (by omega)]
  omega

theorem range_split (L m : ℕ) :
    List.range (L + 1 + m) = List.range L ++ [L] ++ (List.range m).map (fun i => L + 1 + i) := by
  rw [List.range_add, List.range_succ]

theorem glue_perm {σ τ : List ℕ} {k l j m w : ℕ} (hσ : SigL k l σ) (hj : j ≤ l)
    (hτ : TrimL (l - j) m w τ) : (glue σ l j k τ).Perm (List.range (k + 1 + m)) := by
  obtain ⟨t1, -, -, t4⟩ := tau_facts hτ
  have p1 : τ.dropLast.Perm (List.range (l - j) ++ (List.range m).map (fun i => l - j + 1 + i)) := by
    have h := hτ.1
    rw [range_split, t4] at h
    rw [← List.perm_append_right_iff [l - j]]
    refine h.trans ?_
    rw [List.append_assoc, List.append_assoc]
    exact List.Perm.append_left _ List.perm_append_comm
  have p2 := p1.map (unstd σ l j k)
  rw [List.map_append, map_range_unstd hσ hj, map_high_unstd] at p2
  have hs := sigma_split (σ := σ) hj
  have hσr := hσ.1
  rw [List.perm_iff_count] at p2 hσr ⊢
  intro a
  have e1 := p2 a
  have e2 := hσr a
  rw [← hs] at e2
  unfold glue
  rw [range_split]
  simp only [List.count_append] at e1 e2 ⊢
  omega


theorem getElem!_app (A B : List ℕ) (i : ℕ) :
    (A ++ B)[i]! = if i < A.length then A[i]! else B[i - A.length]! := by
  split_ifs with h
  · rw [getElem!_pos (A ++ B) i (by simp; omega), getElem!_pos A i h, List.getElem_append_left h]
  · by_cases h2 : i < (A ++ B).length
    · rw [getElem!_pos _ i h2, getElem!_pos B (i - A.length) (by simp at h2; omega),
        List.getElem_append_right (by omega)]
    · rw [getElem!_neg _ i h2, getElem!_neg B _ (by simp at h2; omega)]

section GlueIdx
variable {σ τ : List ℕ} {k l j m w : ℕ} (hσ : SigL k l σ) (hj : j ≤ l) (hτ : TrimL (l - j) m w τ)
include hσ hj hτ

theorem glue_length : (glue σ l j k τ).length = k + m + 1 := by
  obtain ⟨h1, -, -, -, hlk⟩ := sig_facts hσ
  obtain ⟨t1, -, -, -⟩ := tau_facts hτ
  simp [glue, h1, t1]; omega

theorem glue_A {i : ℕ} (hi : i < j) : (glue σ l j k τ)[i]! = σ[i]! := by
  obtain ⟨h1, -, -, -, hlk⟩ := sig_facts hσ
  obtain ⟨t1, -, -, -⟩ := tau_facts hτ
  unfold glue
  rw [getElem!_app, getElem!_app, getElem!_app]
  have hmin : min j k = j := by omega
  simp only [List.length_append, List.length_take, List.length_map, List.length_dropLast, List.length_drop, h1, t1, hmin]
  rw [if_pos (by omega), if_pos (by omega), if_pos (by omega)]
  rw [getElem!_pos _ i (by simp [h1]; omega), getElem!_pos σ i (by omega), List.getElem_take]

theorem glue_M {i : ℕ} (hi1 : j ≤ i) (hi2 : i < j + (l - j + m)) :
    (glue σ l j k τ)[i]! = unstd σ l j k τ[i - j]! := by
  obtain ⟨h1, -, -, -, hlk⟩ := sig_facts hσ
  obtain ⟨t1, -, -, -⟩ := tau_facts hτ
  unfold glue
  rw [getElem!_app, getElem!_app, getElem!_app]
  have hmin : min j k = j := by omega
  simp only [List.length_append, List.length_take, List.length_map, List.length_dropLast, List.length_drop, h1, t1, hmin]
  rw [if_pos (by omega), if_pos (by omega), if_neg (by omega)]
  rw [getElem!_pos _ _ (by simp [t1]; omega), getElem!_pos τ _ (by omega), List.getElem_map,
    List.getElem_dropLast]
  all_goals (congr 2; omega)

theorem glue_T {i : ℕ} (hi1 : j + (l - j + m) ≤ i) (hi2 : i < k + m) :
    (glue σ l j k τ)[i]! = σ[l + (i - (j + (l - j + m)))]! := by
  obtain ⟨h1, -, -, -, hlk⟩ := sig_facts hσ
  obtain ⟨t1, -, -, -⟩ := tau_facts hτ
  unfold glue
  rw [getElem!_app, getElem!_app]
  have hmin : min j k = j := by omega
  simp only [List.length_append, List.length_take, List.length_map, List.length_dropLast, List.length_drop, h1, t1, hmin]
  rw [if_pos (by omega), if_neg (by omega)]
  rw [getElem!_pos _ _ (by simp [h1]; omega), getElem!_pos σ _ (by omega), List.getElem_drop]
  congr 2; omega

theorem glue_K : (glue σ l j k τ)[k + m]! = k := by
  obtain ⟨h1, -, -, -, hlk⟩ := sig_facts hσ
  obtain ⟨t1, -, -, -⟩ := tau_facts hτ
  unfold glue
  rw [getElem!_app]
  have hmin : min j k = j := by omega
  simp only [List.length_append, List.length_take, List.length_map, List.length_dropLast, List.length_drop, h1, t1, hmin]
  rw [if_neg (by omega), show k + m - (j + (l - j + 1 + m - 1) + (k - l)) = 0 by omega]
  rfl

end GlueIdx


section GlueFib
variable {σ τ : List ℕ} {k l j m w : ℕ} (hσ : SigL k l σ) (hj : j ≤ l) (hτ : TrimL (l - j) m w τ)
  (hm : 0 < m)
include hσ hj hτ hm

theorem tau_max_pos : ∃ t, t < l - j + m ∧ τ[t]! = l - j + m := by
  obtain ⟨t1, t2, -, -⟩ := tau_facts hτ
  have hmem : l - j + m ∈ τ := hτ.1.mem_iff.mpr (List.mem_range.mpr (by omega))
  obtain ⟨t, ht, hv⟩ := List.mem_iff_getElem.mp hmem
  refine ⟨t, ?_, by rw [getElem!_pos τ t ht]; exact hv⟩
  by_contra hc
  have ht' : t = l - j + m := by omega
  have h4 := hτ.2.2.2.1
  rw [getElem!_pos τ (l - j + m) (by omega)] at h4
  subst ht'
  omega

theorem glue_inc_iff (W : ℕ) : IncL (glue σ l j k τ) W ↔ IncL τ (W - j) := by
  obtain ⟨h1, -, h3, hinc, hlk⟩ := sig_facts hσ
  obtain ⟨t1, -, t3, -⟩ := tau_facts hτ
  obtain ⟨t, ht, htv⟩ := tau_max_pos hσ hj hτ hm
  have hlen := glue_length hσ hj hτ
  have htop : (glue σ l j k τ)[j + t]! = k + m := by
    rw [glue_M hσ hj hτ (i := j + t) (by omega) (by omega), show j + t - j = t by omega, htv]
    simp only [unstd, show ¬ (l - j + m < l - j) by omega, if_false]; omega
  have hlowv : ∀ y, y < l - j → unstd σ l j k y = σ[y + j]! := fun y hy => by simp [unstd, hy]
  have hσlt : ∀ i, i < k → σ[i]! < k := fun i hi => by
    rw [getElem!_pos σ i (by omega)]; exact h3 _ (List.getElem_mem _)
  constructor
  · rintro ⟨hw, h⟩
    have hwM : W ≤ j + (l - j + m) := by
      by_contra hc
      have hlast : (glue σ l j k τ)[j + (l - j + m)]! < k + m := by
        by_cases hT : j + (l - j + m) < k + m
        · rw [glue_T hσ hj hτ (le_refl _) hT]
          have := hσlt (l + (j + (l - j + m) - (j + (l - j + m)))) (by omega); omega
        · rw [show j + (l - j + m) = k + m by omega, glue_K hσ hj hτ]; omega
      have := h (j + t) (j + (l - j + m)) (by omega) (by omega)
      omega
    refine ⟨by omega, fun a b hab hb => ?_⟩
    have := h (a + j) (b + j) (by omega) (by omega)
    rw [glue_M hσ hj hτ (i := a + j) (by omega) (by omega), glue_M hσ hj hτ (i := b + j) (by omega) (by omega),
      show a + j - j = a by omega, show b + j - j = b by omega] at this
    by_contra hc
    rcases lt_or_eq_of_le (not_lt.mp hc) with h' | h'
    · exact absurd this (not_lt.mpr (unstd_strict hσ hj h').le)
    · rw [h'] at this; exact lt_irrefl _ this
  · rintro ⟨hw, h⟩
    have hw2 : W - j ≤ l - j + m := by
      by_contra hc
      have := h t (l - j + m) ht (by omega)
      rw [htv, hτ.2.2.2.1] at this
      omega
    refine ⟨by omega, fun a b hab hb => ?_⟩
    by_cases hbj : b < j
    · rw [glue_A hσ hj hτ (i := a) (by omega), glue_A hσ hj hτ hbj]
      exact hinc.2 a b hab (by omega)
    · rw [glue_M hσ hj hτ (i := b) (by omega) (by omega)]
      by_cases haj : a < j
      · rw [glue_A hσ hj hτ haj]
        by_cases hlow : τ[b - j]! < l - j
        · rw [hlowv _ hlow]
          exact hinc.2 a _ (by omega) (by omega)
        · exact lt_of_lt_of_le (hσlt a (by omega)) (unstd_ge (by omega))
      · rw [glue_M hσ hj hτ (i := a) (by omega) (by omega)]
        exact unstd_strict hσ hj (h (a - j) (b - j) (by omega) (by omega))

end GlueFib


def FibL (n w k : ℕ) (p : List ℕ) : Prop :=
  p.Perm (List.range (n + 1)) ∧ AvL pat2 p ∧ AvL pat6 p ∧ IncL p w ∧ p[n]! = k

theorem AvL_map_strict {k' : ℕ} {pat : Fin k' → ℕ} {l : List ℕ} {g : ℕ → ℕ}
    (hg : ∀ x y, x < y → g x < g y) : AvL pat (l.map g) ↔ AvL pat l :=
  AvL_map (fun x _ y _ => ⟨hg x y, fun h => by
    by_contra hc
    rcases lt_or_eq_of_le (not_lt.mp hc) with h' | h'
    · exact absurd h (not_lt.mpr (hg _ _ h').le)
    · rw [h'] at h; exact lt_irrefl _ h⟩)

section GlueFib2
variable {σ τ : List ℕ} {k l j m w : ℕ} (hσ : SigL k l σ) (hj : j ≤ l) (hτ : TrimL (l - j) m w τ)
  (hm : 0 < m)
include hσ hj hτ hm

theorem Q_get {x : ℕ} (hx : j ≤ x ∧ (x < j + (l - j + m) ∨ x = k + m)) :
    (τ.map (unstd σ l j k))[if x = k + m then l - j + m else x - j]! = (glue σ l j k τ)[x]! := by
  obtain ⟨h1, -, -, -, hlk⟩ := sig_facts hσ
  obtain ⟨t1, -, -, -⟩ := tau_facts hτ
  split_ifs with hxN
  · rw [getElem!_pos _ _ (by simp [t1] <;> omega), List.getElem_map, hxN, glue_K hσ hj hτ,
      ← getElem!_pos τ _ (by omega), hτ.2.2.2.1]
    all_goals simp [unstd]
  · rw [getElem!_pos _ _ (by simp [t1] <;> omega), List.getElem_map, glue_M hσ hj hτ (by omega) (by omega),
      ← getElem!_pos τ _ (by omega)]

theorem glue_fib (W : ℕ) (hW : w = W - j) : FibL (k + m) W k (glue σ l j k τ) := by
  obtain ⟨h1, -, h3, hinc, hlk⟩ := sig_facts hσ
  obtain ⟨t1, -, t3, t4⟩ := tau_facts hτ
  have hperm := glue_perm hσ hj hτ
  rw [show k + 1 + m = k + m + 1 by omega] at hperm
  have hlen := glue_length hσ hj hτ
  have hK := glue_K hσ hj hτ
  set p := glue σ l j k τ with hp
  have hnd : p.Nodup := hperm.nodup_iff.mpr List.nodup_range
  have hσlt : ∀ i, i < k → σ[i]! < k := fun i hi => by
    rw [getElem!_pos σ i (by omega)]; exact h3 _ (List.getElem_mem _)
  have hlowv : ∀ y, y < l - j → unstd σ l j k y = σ[y + j]! := fun y hy => by simp [unstd, hy]
  have htp : ∀ a b, a < b → b < τ.length → τ[a]! < l - j → τ[b]! < l - j → τ[a]! < τ[b]! := by
    intro a b hab hb ha hb'
    have := List.pairwise_iff_getElem.mp hτ.2.2.2.2.1 a b (by omega) hb hab
    rw [getElem!_pos τ a (by omega)] at ha ⊢
    rw [getElem!_pos τ b hb] at hb' ⊢
    exact this ha hb'
  have hQ2 : AvL pat2 (τ.map (unstd σ l j k)) := (AvL_map_strict (fun x y h => unstd_strict hσ hj h)).mpr hτ.2.1
  have hQ6 : AvL pat6 (τ.map (unstd σ l j k)) := (AvL_map_strict (fun x y h => unstd_strict hσ hj h)).mpr hτ.2.2.1
  have hF2 : AvL pat2 (p.filter (· < k)) := by rw [hp, filter_glue hσ hj hτ]; exact hσ.2.1
  have hF6 : AvL pat6 (p.filter (· < k)) := by rw [hp, filter_glue hσ hj hτ]; exact hσ.2.2.1
  -- index map into Q
  let ti : ℕ → ℕ := fun x => if x = k + m then l - j + m else x - j
  have tiget : ∀ x, j ≤ x ∧ (x < j + (l - j + m) ∨ x = k + m) →
      (τ.map (unstd σ l j k))[ti x]! = p[x]! := fun x hx => Q_get hσ hj hτ hm hx
  have timono : ∀ x y, x < y → j ≤ x ∧ (x < j + (l - j + m) ∨ x = k + m) →
      j ≤ y ∧ (y < j + (l - j + m) ∨ y = k + m) → ti x < ti y := by
    intro x y hxy hx hy
    simp only [ti]
    split_ifs <;> omega
  have tilt : ∀ x, j ≤ x ∧ (x < j + (l - j + m) ∨ x = k + m) → ti x < (τ.map (unstd σ l j k)).length := by
    intro x hx; simp only [ti, List.length_map, t1]; split_ifs <;> omega
  have hav := glued_avoids (p := p) (N := k + m) (j := j) (Mp := j + (l - j + m)) hlen (by omega)
    (by omega)
    (fun i hi => by
      intro heq
      rw [getElem!_pos p i (by omega), getElem!_pos p (k + m) (by omega)] at heq
      have := (hnd.getElem_inj_iff).mp heq
      omega)
    (fun i hi => by rw [hK, hp, glue_A hσ hj hτ hi]; exact hσlt i (by omega))
    (fun i hi1 hi2 => by rw [hK, hp, glue_T hσ hj hτ hi1 hi2]; exact hσlt _ (by omega))
    (fun a b hab hb ha hb' => by
      rw [hK] at ha hb'
      by_cases hbj : b < j
      · rw [hp, glue_A hσ hj hτ (i := a) (by omega), glue_A hσ hj hτ hbj]
        rw [hp, glue_A hσ hj hτ (i := a) (by omega)] at ha
        exact hinc.2 a b hab (by omega)
      · rw [hp, glue_M hσ hj hτ (i := b) (by omega) (by omega)] at hb' ⊢
        have hbl : τ[b - j]! < l - j := by
          by_contra hc; exact absurd hb' (not_lt.mpr (unstd_ge (by omega)))
        by_cases haj : a < j
        · rw [glue_A hσ hj hτ haj, hlowv _ hbl]
          exact hinc.2 a _ (by omega) (by omega)
        · rw [hp, glue_M hσ hj hτ (i := a) (by omega) (by omega)] at ha
          rw [glue_M hσ hj hτ (i := a) (by omega) (by omega)]
          have hal : τ[a - j]! < l - j := by
            by_contra hc; exact absurd ha (not_lt.mpr (unstd_ge (by omega)))
          exact unstd_strict hσ hj (htp _ _ (by omega) (by omega) hal hbl))
    (av2On_of_AvL (t := p.filter (· < k)) (fun a b c d hab hbc hcd hd ha hb hc hdd => by
      have hs := sub4 p hab hbc hcd hd
      rw [hK] at ha hb hc hdd
      generalize p[a]! = x1 at hs ha
      generalize p[b]! = x2 at hs hb
      generalize p[c]! = x3 at hs hc
      generalize p[d]! = x4 at hs hdd
      simpa [ha, hb, hc, hdd] using hs.filter (fun x => decide (x < k))) hF2)
    (av6On_of_AvL (t := p.filter (· < k)) (fun a b c d e f hab hbc hcd hde hef hf ha hb hc hd he hff => by
      have hs := sub6 p hab hbc hcd hde hef hf
      rw [hK] at ha hb hc hd he hff
      generalize p[a]! = x1 at hs ha
      generalize p[b]! = x2 at hs hb
      generalize p[c]! = x3 at hs hc
      generalize p[d]! = x4 at hs hd
      generalize p[e]! = x5 at hs he
      generalize p[f]! = x6 at hs hff
      simpa [ha, hb, hc, hd, he, hff] using hs.filter (fun x => decide (x < k))) hF6)
    (av2On_of_AvL (t := τ.map (unstd σ l j k)) (fun a b c d hab hbc hcd hd ha hb hc hdd => by
      rw [← tiget a ha, ← tiget b hb, ← tiget c hc, ← tiget d hdd]
      exact sub4 _ (timono a b hab ha hb) (timono b c hbc hb hc) (timono c d hcd hc hdd) (tilt d hdd))
      hQ2)
    (av6On_of_AvL (t := τ.map (unstd σ l j k)) (fun a b c d e f hab hbc hcd hde hef hf ha hb hc hd he hff => by
      rw [← tiget a ha, ← tiget b hb, ← tiget c hc, ← tiget d hd, ← tiget e he, ← tiget f hff]
      exact sub6 _ (timono a b hab ha hb) (timono b c hbc hb hc) (timono c d hcd hc hd)
        (timono d e hde hd he) (timono e f hef he hff) (tilt f hff))
      hQ6)
  exact ⟨hperm, AvL_of_av2On hav.1, AvL_of_av6On hav.2,
    (glue_inc_iff hσ hj hτ hm W).mpr (hW ▸ hτ.2.2.2.2.2.2), hK⟩

end GlueFib2


theorem incL_of_pairwise_prefix {A B : List ℕ} (hA : A.Pairwise (· < ·)) :
    IncL (A ++ B) A.length := by
  refine ⟨by simp, fun a b hab hb => ?_⟩
  rw [getElem!_app, if_pos (by omega), getElem!_app, if_pos hb, getElem!_pos A a (by omega),
    getElem!_pos A b hb]
  exact List.pairwise_iff_getElem.mp hA a b (by omega) hb hab

/-- Lows strictly before position `c` of the list, when they are pairwise increasing as index
form, give a sorted filter. -/
theorem pairwise_filter_take {p : List ℕ} {k c : ℕ}
    (h : ∀ a b, a < b → b < c → p[a]! < k → p[b]! < k → p[a]! < p[b]!) :
    ((p.take c).filter (· < k)).Pairwise (· < ·) := by
  rw [List.pairwise_filter, List.pairwise_iff_getElem]
  intro a b ha hb hab hxa hxb
  simp only [List.length_take] at ha hb
  have e1 : (p.take c)[a] = p[a]! := by
    rw [List.getElem_take, getElem!_pos p a (by omega)]
  have e2 : (p.take c)[b] = p[b]! := by
    rw [List.getElem_take, getElem!_pos p b (by omega)]
  rw [e1] at hxa
  rw [e2] at hxb
  rw [e1, e2]
  exact h a b hab (by omega) (by simpa using hxa) (by simpa using hxb)

section Decomp
variable {p : List ℕ} {n W k : ℕ} (hk : k < n) (hp : FibL n W k p)
include hk hp

theorem fib_facts : p.length = n + 1 ∧ p.Nodup ∧ (∀ x ∈ p, x < n + 1) ∧ p[n]! = k := by
  obtain ⟨h1, h2, h3⟩ := (perm_range_iff p).mp hp.1
  exact ⟨h1, h2, h3, hp.2.2.2.2⟩

theorem fib_low_or_high {i : ℕ} (hi : i < n) : p[i]! < k ∨ k < p[i]! := by
  obtain ⟨h1, h2, -, h4⟩ := fib_facts hk hp
  rcases lt_trichotomy p[i]! k with h | h | h
  · exact Or.inl h
  · exfalso
    rw [← h4, getElem!_pos p i (by omega), getElem!_pos p n (by omega)] at h
    have := (h2.getElem_inj_iff).mp h
    omega
  · exact Or.inr h

/-- At most `runLen σ` lows precede any high entry. -/
theorem lows_before_high_le {c : ℕ} (hc : c < n) (hhigh : k < p[c]!) :
    ((p.take c).filter (· < k)).length ≤ runLen (p.filter (· < k)) := by
  obtain ⟨h1, h2, -, h4⟩ := fib_facts hk hp
  rw [← incL_iff]
  have hsplit : p.filter (· < k) = (p.take c).filter (· < k) ++ (p.drop c).filter (· < k) := by
    rw [← List.filter_append, List.take_append_drop]
  rw [hsplit]
  apply incL_of_pairwise_prefix
  apply pairwise_filter_take
  intro a b hab hb ha hb'
  have h2' : Av2On (fun _ => True) p := av2On_of_AvL (t := p)
    (fun a b c d hab hbc hcd hd _ _ _ _ => sub4 p hab hbc hcd hd) hp.2.1
  exact lows_before_high_inc h2 h2' h1 hab (by omega) hc (by rw [h4]; exact ha)
    (by rw [h4]; exact hb') (by rw [h4]; exact hhigh)

end Decomp


theorem eq_of_std_eq_perm {A B : List ℕ} (hp : A.Perm B) (hB : B.Nodup) (hs : std A = std B) :
    A = B := by
  apply List.ext_getElem hp.length_eq
  intro i h1 h2
  have e := congrArg (fun L => L[i]!) hs
  rw [getElem!_pos (std A) i (by simp [std]; omega), getElem!_pos (std B) i (by simp [std]; omega)] at e
  simp only [std, List.getElem_map] at e
  rw [rank_perm hp] at e
  have ha : A[i] ∈ B := hp.subset (List.getElem_mem _)
  have hb : B[i] ∈ B := List.getElem_mem _
  rcases lt_trichotomy A[i] B[i] with h | h | h
  · have := rank_lt_rank ha h; omega
  · exact h
  · have := rank_lt_rank hb h; omega

theorem AvL_std {k' : ℕ} {pat : Fin k' → ℕ} {l : List ℕ} : AvL pat (std l) ↔ AvL pat l :=
  AvL_map (fun x hx y hy => (rank_lt_iff hx hy).symm)

theorem mid_perm {σ τ : List ℕ} {k l j m w : ℕ} (hσ : SigL k l σ) (hj : j ≤ l)
    (hτ : TrimL (l - j) m w τ) :
    (τ.dropLast.map (unstd σ l j k)).Perm
      ((σ.drop j).take (l - j) ++ (List.range m).map (fun i => k + 1 + i)) := by
  obtain ⟨t1, -, -, t4⟩ := tau_facts hτ
  have p1 : τ.dropLast.Perm (List.range (l - j) ++ (List.range m).map (fun i => l - j + 1 + i)) := by
    have h := hτ.1
    rw [range_split, t4] at h
    rw [← List.perm_append_right_iff [l - j]]
    refine h.trans ?_
    rw [List.append_assoc, List.append_assoc]
    exact List.Perm.append_left _ List.perm_append_comm
  have p2 := p1.map (unstd σ l j k)
  rwa [List.map_append, map_range_unstd hσ hj, map_high_unstd] at p2


section Decomp2
variable {p : List ℕ} {n W k : ℕ} (hk : k < n) (hp : FibL n W k p)
include hk hp

theorem sigma_perm : (p.filter (· < k)).Perm (List.range k) := by
  have := hp.1.filter (fun x => decide (x < k))
  rwa [range_filter_lt (by omega)] at this

theorem drop_filter_le {i : ℕ} (hi : i < n) (hhigh : ¬ p[i]! < k) :
    ((p.drop i).filter (· < k)).length ≤ n - 1 - i := by
  obtain ⟨h1, -, -, h4⟩ := fib_facts hk hp
  have hd : p.drop i = p[i]! :: p.drop (i + 1) := by
    rw [getElem!_pos p i (by omega)]; exact List.drop_eq_getElem_cons (by omega)
  have hd2 : p.drop (i + 1) = (p.drop (i + 1)).take (n - 1 - i) ++ [k] := by
    conv_lhs => rw [← List.take_append_drop (n - 1 - i) (p.drop (i + 1))]
    congr 1
    rw [List.drop_drop]
    have : p.drop (i + 1 + (n - 1 - i)) = [p[n]!] := by
      rw [show i + 1 + (n - 1 - i) = n by omega, getElem!_pos p n (by omega)]
      exact List.drop_eq_getElem_cons (by omega) |>.trans (by simp [List.drop_eq_nil_of_le, h1])
    rw [this, h4]
  rw [hd, List.filter_cons, if_neg (by simpa using hhigh), hd2, List.filter_append]
  simp only [List.filter_cons, lt_irrefl, decide_false, Bool.false_eq_true, if_false,
    List.filter_nil, List.append_nil]
  exact (List.length_filter_le _ _).trans (by simp)

theorem terminal_low {i : ℕ} (hi1 : n - (k - runLen (p.filter (· < k))) ≤ i) (hi2 : i < n) :
    p[i]! < k := by
  rcases fib_low_or_high hk hp hi2 with h | h
  · exact h
  · exfalso
    have hb := lows_before_high_le hk hp hi2 h
    have hd := drop_filter_le hk hp hi2 (by omega)
    have hlen : (p.filter (· < k)).length = k := by
      rw [(sigma_perm hk hp).length_eq, List.length_range]
    have hsplit : (p.filter (· < k)).length =
        ((p.take i).filter (· < k)).length + ((p.drop i).filter (· < k)).length := by
      rw [← List.length_append, ← List.filter_append, List.take_append_drop]
    have hrl := runLen_le (p.filter (· < k))
    omega

end Decomp2


section Decomp3
variable {p : List ℕ} {n W k : ℕ} (hk : k < n) (hp : FibL n W k p)
include hk hp

theorem firstHigh_facts :
    firstHigh p k < n ∧ (∀ i, i < firstHigh p k → p[i]! < k) ∧ k < p[firstHigh p k]! ∧
      firstHigh p k ≤ runLen (p.filter (· < k)) ∧
      (p.filter (· < k)).take (firstHigh p k) = p.take (firstHigh p k) := by
  obtain ⟨h1, h2, h3, h4⟩ := fib_facts hk hp
  set tw := p.takeWhile (fun x => decide (x < k)) with htw
  have hpre : tw ++ p.dropWhile (fun x => decide (x < k)) = p := List.takeWhile_append_dropWhile
  have hj : firstHigh p k = tw.length := rfl
  have hlow : ∀ i, i < tw.length → p[i]! < k := by
    intro i hi
    have hip : i < p.length := by
      have := congrArg List.length hpre; simp at this; omega
    rw [getElem!_pos p i hip, ← (List.takeWhile_prefix _).getElem hi]
    simpa using List.mem_takeWhile_imp (List.getElem_mem hi)
  have hjn : tw.length < n := by
    by_contra hc
    have hmem : n ∈ p := hp.1.mem_iff.mpr (List.mem_range.mpr (by omega))
    obtain ⟨t, ht, hv⟩ := List.mem_iff_getElem.mp hmem
    have htn : t ≠ n := by
      intro h; subst h
      rw [getElem!_pos p t ht] at h4; omega
    have := hlow t (by omega)
    rw [getElem!_pos p t ht, hv] at this
    omega
  have hhigh : k < p[tw.length]! := by
    rcases fib_low_or_high hk hp hjn with h | h
    · exfalso
      have hall : ∀ a ∈ p.take (tw.length + 1), decide (a < k) = true := by
        intro a ha
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
        simp only [List.length_take] at hi
        rw [List.getElem_take, ← getElem!_pos p i (by omega)]
        rcases Nat.lt_or_ge i tw.length with hi' | hi'
        · simpa using hlow i hi'
        · have : i = tw.length := by omega
          subst this; simpa using h
      have := congrArg List.length (List.takeWhile_append_of_pos (l₂ := p.drop (tw.length + 1)) hall)
      rw [List.take_append_drop, ← htw, List.length_append, List.length_take] at this
      omega
    · exact h
  have htake : (p.take tw.length).filter (· < k) = p.take tw.length :=
    List.filter_eq_self.mpr (fun a ha => by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
      simp only [List.length_take] at hi
      rw [List.getElem_take, ← getElem!_pos p i (by omega)]
      simpa using hlow i (by omega))
  refine ⟨hjn, hlow, hhigh, ?_, ?_⟩
  · have := lows_before_high_le hk hp hjn hhigh
    rwa [htake, List.length_take, min_eq_left (by omega)] at this
  · have hsplit : p.filter (· < k) = (p.take tw.length).filter (· < k) ++ (p.drop tw.length).filter (· < k) := by
      rw [← List.filter_append, List.take_append_drop]
    rw [hsplit, htake, List.take_left' (by simp; omega)]
    rfl

end Decomp3


section Decomp4
variable {p : List ℕ} {n W k : ℕ} (hk : k < n) (hp : FibL n W k p)
include hk hp

theorem decompose :
    SigL k (runLen (p.filter (· < k))) (p.filter (· < k)) ∧
    firstHigh p k ≤ runLen (p.filter (· < k)) ∧
    TrimL (runLen (p.filter (· < k)) - firstHigh p k) (n - k) (W - firstHigh p k) (tauOf p k) ∧
    glue (p.filter (· < k)) (runLen (p.filter (· < k))) (firstHigh p k) k (tauOf p k) = p := by
  obtain ⟨h1, h2, h3, h4⟩ := fib_facts hk hp
  obtain ⟨hjn, hlowA, hhighj, hjl, htakeσ⟩ := firstHigh_facts hk hp
  set σ := p.filter (· < k) with hσdef
  set l := runLen σ with hldef
  set j := firstHigh p k with hjdef
  have hσperm := sigma_perm hk hp
  have hσlen : σ.length = k := by rw [hσperm.length_eq, List.length_range]
  have hlk : l ≤ k := by have := runLen_le σ; omega
  have hSig : SigL k l σ := ⟨hσperm, hp.2.1.of_sublist List.filter_sublist,
    hp.2.2.1.of_sublist List.filter_sublist, rfl⟩
  set Mp := n - (k - l) with hMp
  have hjM : j + 1 ≤ Mp := by omega
  have hT := fun i (hi1 : Mp ≤ i) (hi2 : i < n) => terminal_low hk hp hi1 hi2
  set seg := (p.drop j).take (Mp - j) with hseg
  obtain ⟨T, hTdef⟩ : ∃ T, T = (p.drop Mp).take (n - Mp) := ⟨_, rfl⟩
  have hTake : p.take Mp = p.take j ++ seg := by
    rw [hseg, ← List.take_add]; congr 1; omega
  have hDrop : p.drop Mp = T ++ [k] := by
    rw [hTdef]
    conv_lhs => rw [← List.take_append_drop (n - Mp) (p.drop Mp)]
    congr 1
    rw [List.drop_drop, show Mp + (n - Mp) = n by omega, ← h4, getElem!_pos p n (by omega)]
    exact List.drop_eq_getElem_cons (by omega) |>.trans (by simp [List.drop_eq_nil_of_le, h1])
  have hTlow : ∀ x ∈ T, x < k := by
    rw [hTdef]
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    simp only [List.length_take, List.length_drop] at hi
    rw [List.getElem_take, List.getElem_drop, ← getElem!_pos p _ (by omega)]
    exact hT _ (by omega) (by omega)
  have hσsplit : σ = (p.take Mp).filter (· < k) ++ T := by
    have hTf : T.filter (· < k) = T := List.filter_eq_self.mpr (fun a ha => by simpa using hTlow a ha)
    have : σ = (p.take Mp).filter (· < k) ++ (p.drop Mp).filter (· < k) := by
      rw [hσdef, ← List.filter_append, List.take_append_drop]
    rw [this, hDrop, List.filter_append, hTf]
    simp
  have hTlen : T.length = n - Mp := by simp [hTdef, h1]; omega
  have hcount : ((p.take Mp).filter (· < k)).length = l := by
    have := congrArg List.length hσsplit
    rw [List.length_append, hσlen, hTlen] at this
    omega
  have hσtake : σ.take l = (p.take Mp).filter (· < k) := by
    conv_lhs => rw [hσsplit]
    rw [List.take_left' hcount]
  have hσdrop : σ.drop l = T := by
    conv_lhs => rw [hσsplit]
    rw [List.drop_left' hcount]
  -- lows before Mp increase
  have hinc : IncL σ l := (incL_iff σ l).mpr le_rfl
  have hpwσ : (σ.take l).Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab
    simp only [List.length_take] at ha hb
    rw [List.getElem_take, List.getElem_take, ← getElem!_pos σ a (by omega), ← getElem!_pos σ b (by omega)]
    exact hinc.2 a b hab (by omega)
  have hpwM : (p.take Mp).Pairwise (fun x y => x < k → y < k → x < y) := by
    have := hpwσ
    rw [hσtake, List.pairwise_filter] at this
    exact this.imp (fun h hx hy => h (by simpa using hx) (by simpa using hy))
  -- τ
  set S := seg ++ [k] with hS
  have hSlen : S.length = (l - j) + 1 + (n - k) := by simp [hS, hseg, h1]; omega
  have hSsub : S.Sublist p := by
    have h1' : (seg ++ [k]).Sublist (p.drop j) := by
      conv_rhs => rw [← List.take_append_drop (Mp - j) (p.drop j)]
      apply List.Sublist.append_left
      rw [List.singleton_sublist, List.drop_drop]
      have : k = p[n]'(by omega) := by rw [← getElem!_pos p n (by omega)]; exact h4.symm
      rw [this]
      exact List.mem_iff_getElem.mpr ⟨n - (Mp - j + j), by simp [h1]; omega, by
        rw [List.getElem_drop]; congr 1; omega⟩
    exact h1'.trans (List.drop_sublist _ _)
  have hSnd : S.Nodup := h2.sublist hSsub
  have hτdef : tauOf p k = std S := by
    simp only [tauOf, ← hσdef, ← hldef, ← hjdef, hS, hseg]
    congr 3; omega
  have hkS : k ∈ S := by simp [hS]
  have hrank_k : rank S k = l - j := by
    have hsegl : (seg.filter (· < k)).length = l - j := by
      have := hcount
      rw [hTake, List.filter_append, List.length_append,
        List.filter_eq_self.mpr (fun a ha => by
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
          simp only [List.length_take] at hi
          rw [List.getElem_take, ← getElem!_pos p i (by omega)]
          simpa using hlowA i (by omega)), List.length_take, min_eq_left (by omega)] at this
      omega
    unfold rank
    rw [hS, List.filter_append]
    simp [hsegl]
  have hlowiff : ∀ x ∈ S, rank S x < l - j ↔ x < k := fun x hx => by
    rw [← hrank_k]; exact rank_lt_iff hx hkS
  have hτ0 : TrimL (l - j) (n - k) 0 (tauOf p k) := by
    rw [hτdef]
    refine ⟨?_, AvL_std.mpr (hp.2.1.of_sublist hSsub), AvL_std.mpr (hp.2.2.1.of_sublist hSsub), ?_, ?_, ?_,
      incL_zero _⟩
    · have := std_perm hSnd; rwa [hSlen] at this
    · rw [getElem!_pos _ _ (by simp [std]; omega)]
      simp only [std, List.getElem_map]
      have : S[l - j + (n - k)]'(by omega) = k := by
        rw [List.getElem_append_right (by simp [hseg, h1]; omega)]
        simp
      rw [this, hrank_k]
    · rw [std, List.pairwise_map]
      have hR : S.Pairwise (fun x y => x < k → y < k → x < y) := by
        rw [hS, List.pairwise_append]
        refine ⟨hpwM.sublist (by rw [hTake]; exact List.sublist_append_right _ _), by simp, ?_⟩
        intro a _ b hb _ hbk
        simp at hb; omega
      exact hR.imp_of_mem (fun {a b} ha hb h hra hrb =>
        (rank_lt_iff ha hb).mpr (h ((hlowiff a ha).mp hra) ((hlowiff b hb).mp hrb)))
    · intro _
      rw [getElem!_pos _ _ (by simp [std]; omega)]
      simp only [std, List.getElem_map]
      have hS0 : S[0]'(by omega) = p[j]! := by
        rw [List.getElem_append_left (by simp [hseg, h1]; omega)]
        simp [hseg, getElem!_pos p j (by omega)]
      rw [hS0]
      have := rank_lt_rank hkS hhighj
      rw [hrank_k] at this
      omega
  have hm : 0 < n - k := by omega
  -- p = glue
  have hglue : glue σ l j k (tauOf p k) = p := by
    obtain ⟨t1, t2, -, t4⟩ := tau_facts hτ0
    set τ := tauOf p k with hτ
    have hgk : unstd σ l j k (l - j) = k := by simp [unstd]
    have hB : τ.map (unstd σ l j k) = τ.dropLast.map (unstd σ l j k) ++ [k] := by
      conv_lhs => rw [t4]
      rw [List.map_append, List.map_singleton, hgk]
    have hstrict : ∀ x y, x < y → unstd σ l j k x < unstd σ l j k y :=
      fun x y h => unstd_strict hSig hjl h
    have hBnd : (τ.map (unstd σ l j k)).Nodup :=
      t2.map (fun x y hxy => by
        rcases lt_trichotomy x y with h | h | h
        · exact absurd hxy (ne_of_lt (hstrict x y h))
        · exact h
        · exact absurd hxy (ne_of_gt (hstrict y x h)))
    have hstdB : std (τ.map (unstd σ l j k)) = std S := by
      rw [std_map (fun x _ y _ => ⟨hstrict x y, fun h => by
        by_contra hc
        rcases lt_or_eq_of_le (not_lt.mp hc) with h' | h'
        · exact absurd h (not_lt.mpr (hstrict _ _ h').le)
        · rw [h'] at h; exact lt_irrefl _ h⟩), std_eq_self (by rw [t1]; exact hτ0.1), hτdef]
    have hperm : S.Perm (τ.map (unstd σ l j k)) := by
      have hmid := mid_perm hSig hjl hτ0
      have hsplitσ := sigma_split (σ := σ) hjl
      have hpp := hp.1
      rw [show n + 1 = k + 1 + (n - k) by omega, range_split] at hpp
      have hσr := hσperm
      have hpdec : p = p.take j ++ seg ++ T ++ [k] := by
        conv_lhs => rw [← List.take_append_drop Mp p]
        rw [hTake, hDrop]; simp
      rw [hB]
      rw [List.perm_iff_count] at hmid hpp hσr ⊢
      intro a
      have e1 := hmid a
      have e2 := hpp a
      have e3 := hσr a
      rw [hpdec] at e2
      rw [← hσdef, ← hsplitσ, htakeσ, hσdrop] at e3
      simp only [hS, List.count_append] at e1 e2 e3 ⊢
      omega
    have hSB := eq_of_std_eq_perm hperm hBnd hstdB.symm
    rw [hS, hB] at hSB
    have hsegeq : seg = τ.dropLast.map (unstd σ l j k) := List.append_cancel_right hSB
    unfold glue
    rw [htakeσ, ← hsegeq, hσdrop]
    conv_rhs => rw [← List.take_append_drop Mp p, hTake, hDrop]
    simp
  refine ⟨hSig, hjl, ?_, hglue⟩
  refine ⟨hτ0.1, hτ0.2.1, hτ0.2.2.1, hτ0.2.2.2.1, hτ0.2.2.2.2.1, hτ0.2.2.2.2.2.1, ?_⟩
  have := hp.2.2.2.1
  rw [← hglue] at this
  exact (glue_inc_iff hSig hjl hτ0 hm W).mp this

end Decomp4


def toL {n : ℕ} (p : Equiv.Perm (Fin n)) : List ℕ := List.ofFn (fun i : Fin n => (p i).1)

theorem toL_length {n : ℕ} (p : Equiv.Perm (Fin n)) : (toL p).length = n := List.length_ofFn

theorem toL_get {n : ℕ} (p : Equiv.Perm (Fin n)) (i : Fin n) : (toL p)[i.1]! = (p i).1 := by
  rw [getElem!_pos (toL p) i.1 (by rw [toL_length]; exact i.2)]
  simp [toL]

theorem toL_perm {n : ℕ} (p : Equiv.Perm (Fin n)) : (toL p).Perm (List.range n) :=
  (perm_range_iff _).mpr ⟨toL_length p, List.nodup_ofFn.mpr (fun a b h => p.injective (Fin.ext h)),
    fun x hx => by
      rcases List.mem_ofFn.mp hx with ⟨i, rfl⟩
      exact (p i).isLt⟩

noncomputable def ofL {n : ℕ} (L : List ℕ) (hL : L.Perm (List.range n)) : Equiv.Perm (Fin n) :=
  have hpr := (perm_range_iff L).mp hL
  let f : Fin n → Fin n := fun i => ⟨L[i.1]'(by omega), hpr.2.2 _ (List.getElem_mem _)⟩
  have hf_inj : Function.Injective f := fun i j hij => by
    have : L[i.1]'(by omega) = L[j.1]'(by omega) := congrArg Fin.val hij
    exact Fin.ext (hpr.2.1.getElem_inj_iff.mp this)
  Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩)

theorem toL_ofL {n : ℕ} (L : List ℕ) (hL : L.Perm (List.range n)) : toL (ofL L hL) = L := by
  have hpr := (perm_range_iff L).mp hL
  apply List.ext_getElem
  · simp [toL, hpr.1]
  · intro i h1 h2
    simp [toL, ofL, Equiv.ofBijective]

theorem ofL_toL {n : ℕ} (p : Equiv.Perm (Fin n)) : ofL (toL p) (toL_perm p) = p := by
  ext i
  simp [toL, ofL, Equiv.ofBijective]

/-- Transport a predicate along the list encoding. -/
noncomputable def listEquiv {n : ℕ} (P : Equiv.Perm (Fin n) → Prop) (Q : List ℕ → Prop)
    (hQ : ∀ L, Q L → L.Perm (List.range n)) (h : ∀ p, P p ↔ Q (toL p)) :
    {p // P p} ≃ {L // Q L} where
  toFun := fun p => ⟨toL p.1, (h p.1).mp p.2⟩
  invFun := fun L => ⟨ofL L.1 (hQ L.1 L.2), (h _).mpr (by rw [toL_ofL]; exact L.2)⟩
  left_inv := fun p => Subtype.ext (ofL_toL p.1)
  right_inv := fun L => Subtype.ext (toL_ofL L.1 (hQ L.1 L.2))

theorem inc_iff {n : ℕ} (p : Equiv.Perm (Fin n)) (w : ℕ) :
    (w ≤ n ∧ ∀ i j : Fin n, i < j → j.val < w → p i < p j) ↔ IncL (toL p) w := by
  unfold IncL
  rw [toL_length]
  constructor
  · rintro ⟨hw, h⟩
    refine ⟨hw, fun a b hab hb => ?_⟩
    have := h ⟨a, by omega⟩ ⟨b, by omega⟩ (by simp [Fin.lt_def]; omega) hb
    rw [toL_get p ⟨a, by omega⟩, toL_get p ⟨b, by omega⟩]
    exact this
  · rintro ⟨hw, h⟩
    refine ⟨hw, fun i j hij hj => ?_⟩
    have := h i.1 j.1 hij hj
    rw [toL_get, toL_get] at this
    exact this

theorem pairwise_iff_toL {n : ℕ} (L : ℕ) (p : Equiv.Perm (Fin n)) :
    (∀ i j : Fin n, i < j → (p i).val < L → (p j).val < L → p i < p j) ↔
      (toL p).Pairwise (fun x y => x < L → y < L → x < y) := by
  rw [List.pairwise_iff_getElem]
  constructor
  · intro h a b ha hb hab
    have hb' : b < n := by rw [toL_length] at hb; exact hb
    have ha' : a < n := by omega
    have e1 := toL_get p ⟨a, ha'⟩
    have e2 := toL_get p ⟨b, hb'⟩
    rw [getElem!_pos (toL p) _ ha] at e1
    rw [getElem!_pos (toL p) _ hb] at e2
    rw [e1, e2]
    exact h ⟨a, ha'⟩ ⟨b, hb'⟩ hab
  · intro h i j hij hi hj
    have e1 := toL_get p i
    have e2 := toL_get p j
    rw [getElem!_pos (toL p) _ (by rw [toL_length]; exact i.2)] at e1
    rw [getElem!_pos (toL p) _ (by rw [toL_length]; exact j.2)] at e2
    have := h i.1 j.1 (by rw [toL_length]; exact i.2) (by rw [toL_length]; exact j.2) hij
    rw [e1, e2] at this
    exact this hi hj


def H2local : Prop :=
  let inc {n : ℕ} (p : Equiv.Perm (Fin n)) (w : ℕ) :=
    w ≤ n ∧ ∀ i j : Fin n, i < j → j.val < w → p i < p j
  let avoidsWith {n : ℕ} (p : Equiv.Perm (Fin n)) (P : Prop) :=
    AvoidsPattern p ![2, 1, 4, 3] ∧
    AvoidsPattern p ![4, 1, 5, 2, 6, 3] ∧ P
  let widthClass (n w : ℕ) := {p : Equiv.Perm (Fin n) // avoidsWith p (inc p w)}
  let trimmed (l m w : ℕ) := {p : Equiv.Perm (Fin (l + 1 + m)) // avoidsWith p
    ((∀ i : Fin (l + 1 + m), i.val = l + m → (p i).val = l) ∧
    (∀ i j : Fin (l + 1 + m), i < j → (p i).val < l → (p j).val < l → p i < p j) ∧
    (0 < l → ∀ i : Fin (l + 1 + m), i.val = 0 → (p i).val ≠ 0) ∧ inc p w)}
  ∀ (n w : ℕ) (k : Fin n), Nonempty
    ({p : widthClass (n + 1) w // p.val (Fin.last n) = k.castSucc} ≃
      (Σ l : Fin (k.val + 1), {p : widthClass k.val l.val // ¬ inc p.val (l.val + 1)} ×
        (Σ j : Fin (l.val + 1), trimmed (l.val - j.val) (n - k.val) (w - j.val))))

abbrev ListSigma (n w k : ℕ) : Type :=
  Σ l : Fin (k + 1), {σ // SigL k l.val σ} ×
    Σ j : Fin (l.val + 1), {τ // TrimL (l.val - j.val) (n - k) (w - j.val) τ}

noncomputable def gmap (n w k : ℕ) (hk : k < n) : ListSigma n w k → {L // FibL n w k L} :=
  fun x => ⟨glue x.2.1.1 x.1.val x.2.2.1.val k x.2.2.2.1, by
    have := glue_fib x.2.1.2 (Nat.lt_succ_iff.mp x.2.2.1.2) x.2.2.2.2 (by omega : 0 < n - k) w rfl
    rwa [show k + (n - k) = n by omega] at this⟩

theorem gmap_bij (n w k : ℕ) (hk : k < n) : Function.Bijective (gmap n w k hk) := by
  constructor
  · rintro ⟨l1, ⟨σ1, hσ1⟩, ⟨j1, ⟨τ1, hτ1⟩⟩⟩ ⟨l2, ⟨σ2, hσ2⟩, ⟨j2, ⟨τ2, hτ2⟩⟩⟩ h
    have hg := congrArg Subtype.val h
    simp only [gmap] at hg
    have hj1 := Nat.lt_succ_iff.mp j1.2
    have hj2 := Nat.lt_succ_iff.mp j2.2
    have hm : 0 < n - k := by omega
    have eσ : σ1 = σ2 := by
      rw [← filter_glue hσ1 hj1 hτ1, ← filter_glue hσ2 hj2 hτ2, hg]
    subst eσ
    have el : l1 = l2 := Fin.ext (hσ1.2.2.2.symm.trans hσ2.2.2.2)
    subst el
    have ej : j1 = j2 := Fin.ext (by
      rw [← firstHigh_glue hσ1 hj1 hm hτ1, ← firstHigh_glue hσ2 hj2 hm hτ2, hg])
    subst ej
    have eτ : τ1 = τ2 := by
      rw [← tauOf_glue hσ1 hj1 hm hτ1, ← tauOf_glue hσ2 hj2 hm hτ2, hg]
    subst eτ
    rfl
  · rintro ⟨L, hL⟩
    obtain ⟨hS, hjl, hT, hg⟩ := decompose hk hL
    have hlk : runLen (L.filter (· < k)) ≤ k := by
      have := runLen_le (L.filter (· < k))
      rw [hS.1.length_eq, List.length_range] at this; exact this
    exact ⟨⟨⟨runLen (L.filter (· < k)), Nat.lt_succ_of_le hlk⟩, ⟨_, hS⟩,
      ⟨⟨firstHigh L k, Nat.lt_succ_of_le hjl⟩, ⟨tauOf L k, hT⟩⟩⟩, Subtype.ext hg⟩

def incP {n : ℕ} (p : Equiv.Perm (Fin n)) (w : ℕ) : Prop :=
  w ≤ n ∧ ∀ i j : Fin n, i < j → j.val < w → p i < p j

def avW {n : ℕ} (p : Equiv.Perm (Fin n)) (P : Prop) : Prop :=
  AvoidsPattern p ![2, 1, 4, 3] ∧ AvoidsPattern p ![4, 1, 5, 2, 6, 3] ∧ P

def WC (n w : ℕ) := {p : Equiv.Perm (Fin n) // avW p (incP p w)}

def TR (l m w : ℕ) := {p : Equiv.Perm (Fin (l + 1 + m)) // avW p
    ((∀ i : Fin (l + 1 + m), i.val = l + m → (p i).val = l) ∧
    (∀ i j : Fin (l + 1 + m), i < j → (p i).val < l → (p j).val < l → p i < p j) ∧
    (0 < l → ∀ i : Fin (l + 1 + m), i.val = 0 → (p i).val ≠ 0) ∧ incP p w)}

theorem h2_proof : H2local := by
  show ∀ (n w : ℕ) (k : Fin n), Nonempty ({p : WC (n + 1) w // p.val (Fin.last n) = k.castSucc} ≃
      (Σ l : Fin (k.val + 1), {p : WC k.val l.val // ¬ incP p.val (l.val + 1)} ×
        (Σ j : Fin (l.val + 1), TR (l.val - j.val) (n - k.val) (w - j.val))))
  intro n w k
  have hk : k.val < n := k.2
  -- left side
  have eL : {p : WC (n + 1) w // p.val (Fin.last n) = k.castSucc} ≃
      {L // FibL n w k.val L} :=
    (Equiv.subtypeSubtypeEquivSubtypeInter (fun p : Equiv.Perm (Fin (n + 1)) => avW p (incP p w))
      (fun p => p (Fin.last n) = k.castSucc)).trans
      (listEquiv _ (FibL n w k.val) (fun L h => h.1) (fun p => by
        simp only [avW, incP, FibL]
        rw [avoids_iff_AvL, avoids_iff_AvL, inc_iff]
        have e := toL_get p (Fin.last n)
        constructor
        · rintro ⟨⟨a1, a2, a3⟩, a4⟩
          refine ⟨toL_perm p, a1, a2, a3, ?_⟩
          simp only [Fin.val_last] at e
          rw [e, a4]; rfl
        · rintro ⟨-, a1, a2, a3, a4⟩
          refine ⟨⟨a1, a2, a3⟩, ?_⟩
          simp only [Fin.val_last] at e
          apply Fin.ext
          rw [← e, a4]; rfl))
  have eσ : ∀ l : Fin (k.val + 1), {p : WC k.val l.val // ¬ incP p.val (l.val + 1)} ≃
      {σ // SigL k.val l.val σ} := fun l =>
    (Equiv.subtypeSubtypeEquivSubtypeInter (fun p : Equiv.Perm (Fin k.val) => avW p (incP p l.val))
      (fun p => ¬ incP p (l.val + 1))).trans
      (listEquiv _ (SigL k.val l.val) (fun L h => h.1) (fun p => by
        simp only [avW, incP, SigL]
        rw [avoids_iff_AvL, avoids_iff_AvL, inc_iff, inc_iff, incL_iff, incL_iff]
        constructor
        · rintro ⟨⟨a1, a2, a3⟩, a4⟩
          exact ⟨toL_perm p, a1, a2, by omega⟩
        · rintro ⟨-, a1, a2, a3⟩
          exact ⟨⟨a1, a2, by omega⟩, by omega⟩))
  have eτ : ∀ (l : Fin (k.val + 1)) (j : Fin (l.val + 1)),
      TR (l.val - j.val) (n - k.val) (w - j.val) ≃
        {τ // TrimL (l.val - j.val) (n - k.val) (w - j.val) τ} := fun l j =>
    listEquiv _ (TrimL (l.val - j.val) (n - k.val) (w - j.val)) (fun L h => h.1) (fun p => by
      simp only [avW, incP, TrimL]
      rw [avoids_iff_AvL, avoids_iff_AvL, inc_iff, pairwise_iff_toL]
      have elast := toL_get p ⟨l.val - j.val + (n - k.val), by omega⟩
      have ehead := toL_get p ⟨0, by omega⟩
      simp only at elast ehead
      constructor
      · rintro ⟨a1, a2, a3, a4, a5, a6⟩
        refine ⟨toL_perm p, a1, a2, ?_, a4, ?_, a6⟩
        · rw [elast]; exact a3 _ rfl
        · intro hL; rw [ehead]; exact a5 hL _ rfl
      · rintro ⟨-, a1, a2, a3, a4, a5, a6⟩
        refine ⟨a1, a2, ?_, a4, ?_, a6⟩
        · intro i hi
          have : i = ⟨l.val - j.val + (n - k.val), by omega⟩ := Fin.ext hi
          rw [this, ← elast, a3]
        · intro hL i hi
          have : i = ⟨0, by omega⟩ := Fin.ext hi
          rw [this, ← ehead]; exact a5 hL)
  have eR := Equiv.sigmaCongrRight (fun l : Fin (k.val + 1) =>
    Equiv.prodCongr (eσ l) (Equiv.sigmaCongrRight (fun j : Fin (l.val + 1) => eτ l j)))
  exact ⟨eL.trans ((Equiv.ofBijective _ (gmap_bij n w k.val hk)).symm.trans eR.symm)⟩


end A022558H2

theorem OMA.solution : OMA.R_oeis_a022558_R1_H2_R1_H1_R1.H2 := A022558H2.h2_proof
