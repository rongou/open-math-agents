import OMAStatements.S_oeis_a340497
import Mathlib

namespace OMA.Aux340497
open OMA.S_oeis_a340497

/-! ## Rotor model -/

/-- One step of the rotor walk: at `v` with rotor `r v`, go to `v ^^^ r v`. -/
def step (s : ℕ × (ℕ → ℕ)) : ℕ × (ℕ → ℕ) :=
  (s.1 ^^^ s.2 s.1, Function.update s.2 s.1 (s.2 s.1 + 1))

def st (n : ℕ) : ℕ × (ℕ → ℕ) := step^[n] (0, fun _ => 0)

def P (n : ℕ) : ℕ := (st n).1
def R (n : ℕ) : ℕ → ℕ := (st n).2

def Closed (f : ℕ → ℕ) : Prop := ∀ v l, l < f v → l < f (v ^^^ l)

def xorAll (l : List ℕ) : ℕ := l.foldr (· ^^^ ·) 0

structure Inv (N : ℕ) (G : ℕ → ℕ) (s : ℕ × (ℕ → ℕ)) (stk : List ℕ) : Prop where
  pos : s.1 = xorAll stk
  sorted : stk.Pairwise (· < ·)
  lt : ∀ l ∈ stk, l < N
  par : ∀ i (h : i < stk.length), s.2 (xorAll (stk.drop (i+1))) = stk[i] + 1
  top : s.2 s.1 ≤ stk.headD N
  pair : ∀ u l, l < s.2 u → l < s.2 (u ^^^ l) ∨
    ∃ i, ∃ h : i < stk.length, u = xorAll (stk.drop (i+1)) ∧ l = stk[i]
  le : ∀ v, s.2 v ≤ G v

/-- The rotor state when `0` is about to leave with label `2^K`. -/
def Gf (K v : ℕ) : ℕ :=
  if v < 2 ^ K then
    (if min v (2 ^ K - 1 - v) = 0 then 2 ^ K
     else 2 ^ K - 2 ^ (Nat.log 2 (min v (2 ^ K - 1 - v))))
  else 0

def tau (K : ℕ) : ℕ := ∑ v ∈ Finset.range (2 ^ K), Gf K v
lemma st_succ (n : ℕ) : st (n + 1) = step (st n) := Function.iterate_succ_apply' _ _ _
lemma P_succ (n : ℕ) : P (n + 1) = P n ^^^ R n (P n) := by
  simp [P, R, st_succ, step]
lemma R_succ (n : ℕ) : R (n + 1) = Function.update (R n) (P n) (R n (P n) + 1) := by
  simp [P, R, st_succ, step]
lemma P_zero : P 0 = 0 := rfl
lemma R_zero : R 0 = fun _ => 0 := rfl

lemma R_eq_count (n v : ℕ) : R n v = ((List.range n).map P).count v := by
  induction n with
  | zero => simp [R_zero]
  | succ n ih =>
    rw [R_succ, List.range_succ, List.map_append, List.count_append, ← ih]
    by_cases h : v = P n
    · subst h; simp
    · simp [Function.update_of_ne h, Ne.symm h]

lemma xPrefix_eq (n : ℕ) : xPrefix n = (List.range n).map P := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => rfl
    | 1, _ => rfl
    | n + 2, ih =>
      have h1 := ih (n + 1) (by omega)
      rw [xPrefix, h1]
      have hg : ((List.range (n + 1)).map P).getD n 0 = P n := by
        simp [List.getD_eq_getElem?_getD]
      have ht : ((List.range (n + 1)).map P).take n = (List.range n).map P := by
        rw [← List.map_take, List.take_range]; simp
      simp only [hg, ht, ← R_eq_count, ← P_succ]
      rw [List.range_succ (n := n + 1), List.map_append]; simp

lemma x_eq (i : ℕ) (hi : 1 ≤ i) : x i = P (i - 1) := by
  rw [x, xPrefix_eq]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
  rfl

lemma xx_cancel (a b : ℕ) : a ^^^ b ^^^ b = a := by
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

lemma xorAll_cons (a : ℕ) (l : List ℕ) : xorAll (a :: l) = a ^^^ xorAll l := rfl

lemma xorAll_drop (stk : List ℕ) (i : ℕ) (h : i < stk.length) :
    xorAll (stk.drop i) = stk[i] ^^^ xorAll (stk.drop (i+1)) := by
  rw [List.drop_eq_getElem_cons h]; rfl

lemma upd_ge (r : ℕ → ℕ) (v x : ℕ) : r x ≤ Function.update r v (r v + 1) x := by
  by_cases hx : x = v
  · subst hx; simp
  · simp [Function.update_of_ne hx]

lemma Inv.head_le {N : ℕ} {G : ℕ → ℕ} {s : ℕ × (ℕ → ℕ)} {stk : List ℕ} (h : Inv N G s stk)
    (i : ℕ) (hi : i < stk.length) : s.2 s.1 ≤ stk[i] := by
  have ht := h.top
  have hs := h.sorted
  cases stk with
  | nil => simp at hi
  | cons a l =>
    simp only [List.headD_cons] at ht
    rcases i with _ | j
    · simpa using ht
    · have hp := List.pairwise_iff_getElem.mp hs 0 (j+1) (by simp) hi (by omega)
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hp ⊢
      omega

lemma Inv.ne {N : ℕ} {G : ℕ → ℕ} {s : ℕ × (ℕ → ℕ)} {stk : List ℕ} (h : Inv N G s stk)
    (i : ℕ) (hi : i < stk.length) : xorAll (stk.drop (i+1)) ≠ s.1 := by
  intro he
  have h1 := h.par i hi
  rw [he] at h1
  have := h.head_le i hi
  omega

lemma inv_step (N : ℕ) (G : ℕ → ℕ) (hG : Closed G) (hG0 : G 0 = N)
    (s : ℕ × (ℕ → ℕ)) (stk : List ℕ) (h : Inv N G s stk) (hns : ¬ (stk = [] ∧ s.2 0 = N)) :
    ∃ stk', Inv N G (step s) stk' := by
  obtain ⟨v, r⟩ := s
  have hpos : v = xorAll stk := h.pos
  have hne : ∀ i (hi : i < stk.length), xorAll (stk.drop (i+1)) ≠ v := h.ne
  have hpar : ∀ i (hi : i < stk.length), r (xorAll (stk.drop (i+1))) = stk[i] + 1 := h.par
  have hpair : ∀ u l, l < r u → l < r (u ^^^ l) ∨
      ∃ i, ∃ hi : i < stk.length, u = xorAll (stk.drop (i+1)) ∧ l = stk[i] := h.pair
  have htop : r v ≤ stk.headD N := h.top
  have hGv : r v < G v := by
    cases stk with
    | nil =>
      have hv : v = 0 := hpos
      subst hv
      simp only [List.headD_nil] at htop
      have : r 0 ≠ N := fun e => hns ⟨rfl, e⟩
      rw [hG0]; omega
    | cons a l =>
      have hp := hpar 0 (by simp)
      simp only [List.drop_succ_cons, List.drop_zero, List.getElem_cons_zero] at hp
      have hle := h.le (xorAll l)
      have hc := hG (xorAll l) a (by simp only at hle; omega)
      have : xorAll l ^^^ a = v := by rw [hpos, xorAll_cons, Nat.xor_comm]
      rw [this] at hc
      simp only [List.headD_cons] at htop
      omega
  have hle' : ∀ x, Function.update r v (r v + 1) x ≤ G x := by
    intro x
    by_cases hx : x = v
    · subst hx; simp; omega
    · rw [Function.update_of_ne hx]; exact h.le x
  show ∃ stk', Inv N G (v ^^^ r v, Function.update r v (r v + 1)) stk'
  by_cases hA : ∃ a rest, stk = a :: rest ∧ r v = a
  · obtain ⟨a, rest, rfl, hra⟩ := hA
    have hv : v = a ^^^ xorAll rest := hpos
    have hv' : xorAll rest ^^^ a = v := by rw [hv, Nat.xor_comm]
    have hne0 : xorAll rest ≠ v := by simpa using hne 0 (by simp)
    have hpar0 : r (xorAll rest) = a + 1 := by
      have h0 := hpar 0 (by simp)
      simp only [List.drop_succ_cons, List.drop_zero, List.getElem_cons_zero] at h0
      exact h0
    refine ⟨rest, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show v ^^^ r v = xorAll rest
      rw [hra, hv, Nat.xor_comm a, xx_cancel]
    · exact (List.pairwise_cons.mp h.sorted).2
    · intro l hl; exact h.lt l (List.mem_cons_of_mem a hl)
    · intro j hj
      have h1 := hpar (j+1) (by simp; omega)
      have h2 := hne (j+1) (by simp; omega)
      simp only [List.drop_succ_cons, List.getElem_cons_succ] at h1 h2
      show Function.update r v (r v + 1) _ = _
      rw [Function.update_of_ne h2, h1]
    · show Function.update r v (r v + 1) (v ^^^ r v) ≤ rest.headD N
      have : v ^^^ r v = xorAll rest := by rw [hra, ← hv', xx_cancel]
      rw [this, Function.update_of_ne hne0, hpar0]
      cases rest with
      | nil => simpa using h.lt a (by simp)
      | cons b l =>
        have := (List.pairwise_cons.mp h.sorted).1 b (by simp)
        simp only [List.headD_cons]; omega
    · intro u m hm
      change m < Function.update r v (r v + 1) u at hm
      show m < Function.update r v (r v + 1) (u ^^^ m) ∨ _
      by_cases hu : u = v
      · subst hu
        rw [Function.update_self, hra] at hm
        rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm | hm
        · rcases hpair u m (by omega) with h1 | ⟨i, hi, h1, _⟩
          · exact Or.inl (lt_of_lt_of_le h1 (upd_ge _ _ _))
          · exact absurd h1.symm (hne i hi)
        · subst hm
          left
          have : u ^^^ m = xorAll rest := by rw [← hv', xx_cancel]
          rw [this, Function.update_of_ne hne0, hpar0]; omega
      · rw [Function.update_of_ne hu] at hm
        rcases hpair u m hm with h1 | ⟨i, hi, h1, h2⟩
        · exact Or.inl (lt_of_lt_of_le h1 (upd_ge _ _ _))
        · rcases i with _ | j
          · simp only [List.drop_succ_cons, List.drop_zero, List.getElem_cons_zero] at h1 h2
            left
            rw [h1, h2, hv', Function.update_self]; omega
          · right
            refine ⟨j, by simp at hi; omega, ?_, ?_⟩
            · simpa using h1
            · simpa using h2
    · exact hle'
  by_cases hB : r v = 0
  · refine ⟨stk, ?_, h.sorted, h.lt, ?_, ?_, ?_, hle'⟩
    · show v ^^^ r v = xorAll stk
      rw [hB, Nat.xor_zero]; exact hpos
    · intro i hi
      show Function.update r v (r v + 1) _ = _
      rw [Function.update_of_ne (hne i hi)]; exact hpar i hi
    · show Function.update r v (r v + 1) (v ^^^ r v) ≤ stk.headD N
      rw [hB, Nat.xor_zero, Function.update_self]
      cases stk with
      | nil =>
        have hv : v = 0 := hpos
        subst hv
        have : N ≠ 0 := fun e => hns ⟨rfl, by show r 0 = N; rw [hB, e]⟩
        simp only [List.headD_nil]; omega
      | cons a l =>
        have : a ≠ 0 := fun e => hA ⟨a, l, rfl, by rw [hB, e]⟩
        simp only [List.headD_cons]; omega
    · intro u m hm
      change m < Function.update r v (r v + 1) u at hm
      show m < Function.update r v (r v + 1) (u ^^^ m) ∨ _
      by_cases hu : u = v
      · subst hu
        rw [Function.update_self, hB] at hm
        have : m = 0 := by omega
        subst this
        left; rw [Nat.xor_zero, Function.update_self]; omega
      · rw [Function.update_of_ne hu] at hm
        rcases hpair u m hm with h1 | h1
        · exact Or.inl (lt_of_lt_of_le h1 (upd_ge _ _ _))
        · exact Or.inr h1
  -- case C: push
  have hlt_head : ∀ a l, stk = a :: l → r v < a := by
    intro a l he
    have : r v ≠ a := fun e => hA ⟨a, l, he, e⟩
    rw [he] at htop; simp only [List.headD_cons] at htop; omega
  have hrvN : r v < N := by
    cases stk with
    | nil =>
      have hv : v = 0 := hpos
      subst hv
      simp only [List.headD_nil] at htop
      have : r 0 ≠ N := fun e => hns ⟨rfl, e⟩
      omega
    | cons a l =>
      have := hlt_head a l rfl
      have := h.lt a (by simp)
      omega
  have hkey : r (v ^^^ r v) ≤ r v := by
    by_contra hc
    push Not at hc
    rcases hpair (v ^^^ r v) (r v) hc with h1 | ⟨i, hi, h1, h2⟩
    · rw [xx_cancel] at h1; omega
    · have hvi : v = xorAll (stk.drop i) := by
        rw [xorAll_drop stk i hi, ← h2, ← h1, Nat.xor_comm, xx_cancel]
      rcases i with _ | j
      · cases stk with
        | nil => simp at hi
        | cons a l =>
          have := hlt_head a l rfl
          simp only [List.getElem_cons_zero] at h2
          omega
      · exact hne j (by omega) hvi.symm
  have hvne : v ^^^ r v ≠ v := by
    intro e
    have : v ^^^ r v ^^^ v = v ^^^ v := by rw [e]
    rw [Nat.xor_comm v (r v), Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at this
    exact hB this
  refine ⟨r v :: stk, ?_, ?_, ?_, ?_, ?_, ?_, hle'⟩
  · show v ^^^ r v = r v ^^^ xorAll stk
    rw [← hpos, Nat.xor_comm]
  · refine List.pairwise_cons.mpr ⟨?_, h.sorted⟩
    intro b hb
    cases stk with
    | nil => simp at hb
    | cons a l =>
      have := hlt_head a l rfl
      rcases List.mem_cons.mp hb with hb | hb
      · omega
      · have := (List.pairwise_cons.mp h.sorted).1 b hb; omega
  · intro b hb
    rcases List.mem_cons.mp hb with hb | hb
    · omega
    · exact h.lt b hb
  · intro i hi
    show Function.update r v (r v + 1) _ = _
    rcases i with _ | j
    · simp only [List.drop_succ_cons, List.drop_zero, List.getElem_cons_zero]
      rw [← hpos, Function.update_self]
    · simp only [List.drop_succ_cons, List.getElem_cons_succ]
      simp at hi
      rw [Function.update_of_ne (hne j (by omega))]; exact hpar j (by omega)
  · show Function.update r v (r v + 1) (v ^^^ r v) ≤ (r v :: stk).headD N
    rw [Function.update_of_ne hvne]; simpa using hkey
  · intro u m hm
    change m < Function.update r v (r v + 1) u at hm
    show m < Function.update r v (r v + 1) (u ^^^ m) ∨ _
    by_cases hu : u = v
    · subst hu
      rw [Function.update_self] at hm
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm | hm
      · rcases hpair u m hm with h1 | ⟨i, hi, h1, _⟩
        · exact Or.inl (lt_of_lt_of_le h1 (upd_ge _ _ _))
        · exact absurd h1.symm (hne i hi)
      · right
        refine ⟨0, by simp, ?_, ?_⟩
        · simpa using hpos
        · simpa using hm
    · rw [Function.update_of_ne hu] at hm
      rcases hpair u m hm with h1 | ⟨i, hi, h1, h2⟩
      · exact Or.inl (lt_of_lt_of_le h1 (upd_ge _ _ _))
      · right
        refine ⟨i+1, by simp; omega, ?_, ?_⟩
        · simpa using h1
        · simpa using h2




lemma inv_init (N : ℕ) (G : ℕ → ℕ) : Inv N G (0, fun _ => 0) [] where
  pos := rfl
  sorted := List.Pairwise.nil
  lt := by simp
  par := by simp
  top := by simp
  pair := by simp
  le := by simp

lemma inv_pos_lt (N : ℕ) (G : ℕ → ℕ) (hG : Closed G) (_hG0 : G 0 = N) (hN : 0 < N)
    (hsupp : ∀ v, N ≤ v → G v = 0) (s : ℕ × (ℕ → ℕ)) (stk : List ℕ) (h : Inv N G s stk) :
    s.1 < N := by
  rcases stk with _ | ⟨l, rest⟩
  · rw [h.pos]; exact hN
  · have hp := h.par 0 (by simp)
    simp only [List.drop_succ_cons, List.drop_zero, List.getElem_cons_zero] at hp
    have hle := h.le (xorAll rest)
    have h1 : l < G (xorAll rest) := by omega
    have h2 := hG _ _ h1
    have h3 : xorAll rest ^^^ l = s.1 := by rw [h.pos, xorAll_cons, Nat.xor_comm]
    rw [h3] at h2
    by_contra hc
    have := hsupp s.1 (by omega)
    omega

lemma inv_stop_closed (N : ℕ) (G : ℕ → ℕ) (s : ℕ × (ℕ → ℕ)) (h : Inv N G s []) :
    Closed s.2 := by
  intro v l hl
  rcases h.pair v l hl with h1 | ⟨i, hi, _⟩
  · exact h1
  · simp at hi

lemma st_eq (n : ℕ) : st n = (P n, R n) := rfl

theorem dfs (N : ℕ) (G : ℕ → ℕ) (hN : 0 < N) (hG : Closed G) (hG0 : G 0 = N)
    (hsupp : ∀ v, N ≤ v → G v = 0)
    (hleast : ∀ f, Closed f → N ≤ f 0 → ∀ v, G v ≤ f v) :
    P (∑ v ∈ Finset.range N, G v) = 0 ∧ R (∑ v ∈ Finset.range N, G v) = G ∧
    (∀ t ≤ ∑ v ∈ Finset.range N, G v, P t < N) ∧
    (∀ t ≤ ∑ v ∈ Finset.range N, G v, ∀ v, N ≤ v → R t v = 0) := by
  set τ := ∑ v ∈ Finset.range N, G v with hτ
  have claim : ∀ n ≤ τ, ∃ stk, Inv N G (st n) stk ∧ ∑ v ∈ Finset.range N, R n v = n := by
    intro n
    induction n with
    | zero =>
      intro _
      exact ⟨[], inv_init N G, by simp [R, st]⟩
    | succ n ih =>
      intro hn
      obtain ⟨stk, hinv, hsum⟩ := ih (by omega)
      have hns : ¬ (stk = [] ∧ (st n).2 0 = N) := by
        rintro ⟨rfl, h0⟩
        have hc := inv_stop_closed N G _ hinv
        have hge := hleast _ hc (by omega)
        have : τ ≤ ∑ v ∈ Finset.range N, R n v :=
          Finset.sum_le_sum (fun v _ => hge v)
        omega
      obtain ⟨stk', hinv'⟩ := inv_step N G hG hG0 _ _ hinv hns
      refine ⟨stk', by rw [st_succ]; exact hinv', ?_⟩
      have hp : P n < N := inv_pos_lt N G hG hG0 hN hsupp _ _ hinv
      have hmem : P n ∈ Finset.range N := Finset.mem_range.mpr hp
      have h2 := Finset.sum_eq_add_sum_sdiff_singleton_of_mem hmem (R n)
      rw [R_succ, Finset.sum_update_of_mem hmem]
      omega
  obtain ⟨stk, hinv, hsum⟩ := claim τ le_rfl
  have hRG : R τ = G := by
    have hle : ∀ v ∈ Finset.range N, R τ v ≤ G v := fun v _ => hinv.le v
    have heq := (Finset.sum_eq_sum_iff_of_le hle).mp (by rw [hsum])
    funext v
    by_cases hv : v < N
    · exact heq v (Finset.mem_range.mpr hv)
    · have := hinv.le v
      have h0 := hsupp v (by omega)
      change R τ v ≤ G v at this
      omega
  refine ⟨?_, hRG, ?_, ?_⟩
  · rcases stk with _ | ⟨l, rest⟩
    · exact hinv.pos
    · exfalso
      have hp := hinv.par 0 (by simp)
      simp only [List.drop_succ_cons, List.drop_zero, List.getElem_cons_zero] at hp
      have htop := hinv.top
      simp only [List.headD_cons] at htop
      change R τ _ = l + 1 at hp
      change R τ (P τ) ≤ l at htop
      rw [hRG] at hp htop
      have h2 := hG (xorAll rest) l (by omega)
      have h3 : xorAll rest ^^^ l = P τ := by
        have := hinv.pos; change P τ = _ at this; rw [this, xorAll_cons, Nat.xor_comm]
      rw [h3] at h2
      omega
  · intro t ht
    obtain ⟨stk, hinv, _⟩ := claim t ht
    exact inv_pos_lt N G hG hG0 hN hsupp _ _ hinv
  · intro t ht v hv
    obtain ⟨stk, hinv, _⟩ := claim t ht
    have := hinv.le v
    have h0 := hsupp v hv
    change R t v ≤ G v at this
    omega



/-! ## Bit lemmas (reusable) -/

lemma xor_two_pow_sub_one (K x : ℕ) (hx : x < 2 ^ K) : x ^^^ (2 ^ K - 1) = 2 ^ K - 1 - x := by
  induction K generalizing x with
  | zero => simp at hx; subst hx; simp
  | succ K ih =>
    have hc : 2 ^ (K + 1) - 1 = 2 * (2 ^ K - 1) + 1 := by
      have := Nat.one_le_two_pow (n := K); rw [pow_succ]; omega
    have hx2 : x / 2 < 2 ^ K := by rw [pow_succ] at hx; omega
    set y := x ^^^ (2 ^ (K + 1) - 1) with hy
    have h1 : y / 2 = 2 ^ K - 1 - x / 2 := by
      rw [hy, Nat.xor_div_two, hc, ← ih _ hx2]; congr 1; omega
    have h2 : y % 2 = (x + 1) % 2 := by
      rw [hy, Nat.xor_mod_two_eq, hc]; omega
    have := Nat.div_add_mod y 2
    have := Nat.div_add_mod x 2
    have := Nat.one_le_two_pow (n := K)
    rw [pow_succ] at hx ⊢
    omega

lemma lt_two_pow_iff_div (x m : ℕ) : x < 2 ^ m ↔ x / 2 ^ m = 0 := by
  rw [Nat.div_eq_zero_iff]; simp

lemma div_eq_of_xor_lt {a b m : ℕ} (h : a ^^^ b < 2 ^ m) : a / 2 ^ m = b / 2 ^ m := by
  rw [lt_two_pow_iff_div, Nat.xor_div_two_pow] at h
  have : b / 2 ^ m = a / 2 ^ m ^^^ (a / 2 ^ m ^^^ b / 2 ^ m) := by
    rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  rw [this, h, Nat.xor_zero]

lemma div_eq_one_iff (x m : ℕ) : x / 2 ^ m = 1 ↔ 2 ^ m ≤ x ∧ x < 2 ^ (m + 1) := by
  have hp := Nat.two_pow_pos m
  constructor
  · intro h
    have := Nat.div_add_mod x (2 ^ m)
    have := Nat.mod_lt x hp
    rw [h] at *; rw [pow_succ]; constructor <;> omega
  · rintro ⟨h1, h2⟩
    apply le_antisymm
    · rw [pow_succ] at h2
      have := (Nat.div_lt_iff_lt_mul hp).mpr (by linarith : x < 2 * 2 ^ m)
      omega
    · exact (Nat.le_div_iff_mul_le hp).mpr (by simpa using h1)

lemma log_eq_iff_div (x m : ℕ) : (x ≠ 0 ∧ Nat.log 2 x = m) ↔ x / 2 ^ m = 1 := by
  rw [div_eq_one_iff]
  constructor
  · rintro ⟨hx, rfl⟩
    exact ⟨Nat.pow_log_le_self 2 hx, Nat.lt_pow_succ_log_self (by norm_num) x⟩
  · rintro ⟨h1, h2⟩
    have hx : x ≠ 0 := by have := Nat.one_le_two_pow (n := m); omega
    exact ⟨hx, Nat.log_eq_of_pow_le_of_lt_pow h1 h2⟩

lemma min_div (a b c : ℕ) : min a b / c = min (a / c) (b / c) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (Nat.div_le_div_right h)]
  · rw [min_eq_right h, min_eq_right (Nat.div_le_div_right h)]

/-! ## Part G: Gf closed -/

lemma Gf_zero (K : ℕ) : Gf K 0 = 2 ^ K := by
  simp [Gf]

lemma Gf_supp (K : ℕ) : ∀ v, 2 ^ K ≤ v → Gf K v = 0 := by
  intro v hv; simp [Gf, Nat.not_lt.mpr hv]

lemma Gf_le (K v : ℕ) : Gf K v ≤ 2 ^ K := by
  unfold Gf; split_ifs <;> simp

lemma Gf_mu_zero (K v : ℕ) (hv : v < 2 ^ K) (h : min v (2 ^ K - 1 - v) = 0) : Gf K v = 2 ^ K := by
  simp [Gf, hv, h]

lemma Gf_mu_pos (K v : ℕ) (hv : v < 2 ^ K) (h : min v (2 ^ K - 1 - v) ≠ 0) :
    Gf K v = 2 ^ K - 2 ^ (Nat.log 2 (min v (2 ^ K - 1 - v))) := by
  simp [Gf, hv, h]

lemma mu_block (K m v w : ℕ) (hv : v < 2 ^ K) (hw : w < 2 ^ K)
    (hx : v ^^^ (2 ^ K - 1 - w) < 2 ^ m)
    (hmw : min w (2 ^ K - 1 - w) ≠ 0 ∧ Nat.log 2 (min w (2 ^ K - 1 - w)) = m) :
    min v (2 ^ K - 1 - v) ≠ 0 ∧ Nat.log 2 (min v (2 ^ K - 1 - v)) = m := by
  rw [log_eq_iff_div] at hmw ⊢
  have e1 := div_eq_of_xor_lt hx
  have hx' : (2 ^ K - 1 - v) ^^^ w < 2 ^ m := by
    rw [← xor_two_pow_sub_one K w hw] at hx
    rw [← xor_two_pow_sub_one K v hv]
    have : v ^^^ (2 ^ K - 1) ^^^ w = v ^^^ (w ^^^ (2 ^ K - 1)) := by
      rw [Nat.xor_assoc, Nat.xor_comm (2 ^ K - 1) w]
    rwa [this]
  have e2 := div_eq_of_xor_lt hx'
  rw [min_div] at hmw ⊢
  rw [e1, e2, min_comm]; exact hmw

lemma Gf_closed (K : ℕ) : Closed (Gf K) := by
  intro v l hl
  have hvN : v < 2 ^ K := by
    by_contra h; rw [Gf_supp K v (Nat.not_lt.mp h)] at hl; omega
  have hlN : l < 2 ^ K := lt_of_lt_of_le hl (Gf_le K v)
  set w := v ^^^ l with hwdef
  have hwN : w < 2 ^ K := Nat.xor_lt_two_pow hvN hlN
  by_contra hc
  push Not at hc
  by_cases hmw : min w (2 ^ K - 1 - w) = 0
  · rw [Gf_mu_zero K w hwN hmw] at hc; omega
  set m := Nat.log 2 (min w (2 ^ K - 1 - w)) with hm
  rw [Gf_mu_pos K w hwN hmw, ← hm] at hc
  have hpm : 2 ^ m ≤ min w (2 ^ K - 1 - w) := Nat.pow_log_le_self 2 hmw
  have hpmN : 2 ^ m ≤ 2 ^ K := by omega
  have h1 : l ^^^ (2 ^ K - 1) < 2 ^ m := by
    rw [xor_two_pow_sub_one K l hlN]; omega
  have h2 : v ^^^ (2 ^ K - 1 - w) = l ^^^ (2 ^ K - 1) := by
    rw [← xor_two_pow_sub_one K w hwN, hwdef, ← Nat.xor_assoc, ← Nat.xor_assoc, Nat.xor_self,
      Nat.zero_xor]
  have key := mu_block K m v w hvN hwN (h2 ▸ h1) ⟨hmw, hm.symm⟩
  rw [Gf_mu_pos K v hvN key.1, key.2] at hl
  omega

lemma closed_xor (f : ℕ → ℕ) (hf : Closed f) (c : ℕ) : Closed (fun v => f (v ^^^ c)) := by
  intro v l hl
  have := hf (v ^^^ c) l hl
  simp only
  rwa [Nat.xor_assoc, Nat.xor_comm c l, ← Nat.xor_assoc] at this

lemma xor_mask {x K : ℕ} (hx : x < 2 ^ K) : x ^^^ (2 ^ K - 1) = 2 ^ K - 1 - x := by
  apply Nat.eq_of_testBit_eq; intro i
  have e : 2 ^ K - 1 - x = 2 ^ K - (x + 1) := by omega
  rw [e, Nat.testBit_two_pow_sub_succ hx, Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < K
  · simp [hi]
  · have : x.testBit i = false := Nat.testBit_lt_two_pow
      (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (by omega)))
    simp [hi, this]

lemma xor_top {w m : ℕ} (hw : w < 2 ^ m) : (2 ^ m + w) ^^^ 2 ^ m = w := by
  apply Nat.eq_of_testBit_eq; intro j
  have h := Nat.testBit_two_pow_mul_add 1 hw j
  rw [Nat.testBit_xor, show 2 ^ m + w = 2 ^ m * 1 + w by ring, h, Nat.testBit_two_pow]
  split_ifs with hj
  · simp [show m ≠ j by omega]
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hw (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    rcases Nat.eq_or_lt_of_le (not_lt.mp hj) with h1 | h1
    · subst h1; simp
    · have h2 : (1 : ℕ).testBit (j - m) = false := Nat.testBit_lt_two_pow
        (Nat.one_lt_two_pow (by omega))
      simp [h2, show m ≠ j by omega]

lemma Gf_small (K v : ℕ) (hv : v < 2 ^ K) (hle : v ≤ 2 ^ K - 1 - v) (h0 : v ≠ 0) :
    Gf K v = 2 ^ K - 2 ^ (Nat.log 2 v) := by
  simp only [Gf, if_pos hv, min_eq_left hle, if_neg h0]

lemma Gf_symm (K v : ℕ) (hv : v < 2 ^ K) : Gf K (2 ^ K - 1 - v) = Gf K v := by
  have h1 : 2 ^ K - 1 - v < 2 ^ K := by omega
  have h2 : 2 ^ K - 1 - (2 ^ K - 1 - v) = v := by omega
  simp only [Gf, if_pos hv, if_pos h1, h2, min_comm]

lemma least_aux (K : ℕ) : ∀ v, ∀ f, Closed f → 2 ^ K ≤ f 0 → v < 2 ^ K →
    v ≤ 2 ^ K - 1 - v → Gf K v ≤ f v := by
  intro v
  induction v using Nat.strong_induction_on with
  | _ v ih =>
  intro f hf h0 hv hle
  have hK : 0 < 2 ^ K := Nat.two_pow_pos K
  by_cases hv0 : v = 0
  · subst hv0
    simp only [Gf, if_pos hK, Nat.zero_min]; exact h0
  rw [Gf_small K v hv hle hv0]
  set m := Nat.log 2 v with hm
  have hm1 : 2 ^ m ≤ v := Nat.pow_log_le_self 2 hv0
  have hm2 : v < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) v
  have hmK : 2 ^ m < 2 ^ K := lt_of_le_of_lt hm1 hv
  set w := v - 2 ^ m with hw
  have hwm : w < 2 ^ m := by rw [pow_succ] at hm2; omega
  have hvw : v = 2 ^ m + w := by omega
  set mask := 2 ^ K - 1 with hmask
  set l := 2 ^ K - 1 - 2 ^ m with hl
  have hlm : 2 ^ m ^^^ mask = l := xor_mask hmK
  set u := v ^^^ l with hu
  have huw : w ^^^ mask = u := by
    have : v ^^^ 2 ^ m = w := by rw [hvw]; exact xor_top hwm
    rw [← this, hu, ← hlm, Nat.xor_assoc]
  set f' := fun x => f (x ^^^ mask) with hf'
  have hf'c : Closed f' := closed_xor f hf mask
  have hfm : 2 ^ K ≤ f mask := by
    have := hf 0 mask (by omega)
    simp only [Nat.zero_xor] at this; omega
  have hlu : l < f u := by
    rw [← huw]
    by_cases hw0 : w = 0
    · rw [hw0, Nat.zero_xor]; omega
    · have h0' : 2 ^ K ≤ f' 0 := by simp only [hf', Nat.zero_xor]; exact hfm
      have := ih w (by omega) f' hf'c h0' (by omega) (by omega)
      rw [Gf_small K w (by omega) (by omega) hw0] at this
      have hp : 2 ^ Nat.log 2 w ≤ w := Nat.pow_log_le_self 2 hw0
      simp only [hf'] at this
      omega
  have := hf u l hlu
  rw [hu, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at this
  omega

lemma Gf_least (K : ℕ) : ∀ f, Closed f → 2 ^ K ≤ f 0 → ∀ v, Gf K v ≤ f v := by
  intro f hf h0 v
  by_cases hv : v < 2 ^ K
  · by_cases hle : v ≤ 2 ^ K - 1 - v
    · exact least_aux K v f hf h0 hv hle
    · have hv' : 2 ^ K - 1 - v < 2 ^ K := by omega
      have hfm : 2 ^ K ≤ f (2 ^ K - 1) := by
        have := hf 0 (2 ^ K - 1) (by omega)
        simp only [Nat.zero_xor] at this; omega
      have := least_aux K (2 ^ K - 1 - v) (fun x => f (x ^^^ (2 ^ K - 1)))
        (closed_xor f hf _) (by simp only [Nat.zero_xor]; exact hfm) hv' (by omega)
      rw [Gf_symm K v hv, xor_mask hv'] at this
      simpa [show 2 ^ K - 1 - (2 ^ K - 1 - v) = v by omega] using this
  · simp [Gf, hv]



lemma tau_zero : tau 0 = 1 := by
  simp [tau, Gf]

lemma tau_one : tau 1 = 4 := by
  simp [tau, Gf, Finset.sum_range_succ]

lemma Gf_pair (K v : ℕ) :
    Gf (K + 2) v + (if v = 1 then 1 else 0) + (if v = 2 ^ (K + 2) - 2 then 1 else 0)
      = 2 * Gf (K + 1) (v / 2) := by
  have hN : 2 ^ (K + 2) = 2 * 2 ^ (K + 1) := by ring
  have hN1 : 2 ≤ 2 ^ (K + 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (K + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  set N := 2 ^ (K + 1) with hNdef
  rw [hN]
  unfold Gf
  rw [hN]
  try simp only [← hNdef]
  by_cases hv : v < 2 * N
  · have hv2 : v / 2 < N := by omega
    rw [if_pos hv, if_pos hv2]
    have hμ : min v (2 * N - 1 - v) / 2 = min (v / 2) (N - 1 - v / 2) := by omega
    by_cases h1 : min (v / 2) (N - 1 - v / 2) = 0
    · rw [if_pos h1]
      by_cases h2 : min v (2 * N - 1 - v) = 0
      · rw [if_pos h2]
        have : v ≠ 1 := by omega
        have h5 : v ≠ 2 * N - 2 := by omega
        rw [if_neg this, if_neg h5]; omega
      · rw [if_neg h2]
        have h3 : min v (2 * N - 1 - v) = 1 := by omega
        rw [h3]
        simp only [Nat.log_one_right, pow_zero]
        rcases (show v = 1 ∨ v = 2 * N - 2 by omega) with h | h
        · rw [if_pos h, if_neg (show ¬ v = 2 * N - 2 by omega)]; omega
        · rw [if_neg (show ¬ v = 1 by omega), if_pos h]; omega
    · rw [if_neg h1]
      have h2 : ¬ min v (2 * N - 1 - v) = 0 := by omega
      rw [if_neg h2]
      have hne1 : v ≠ 1 := by omega
      have hne2 : v ≠ 2 * N - 2 := by omega
      simp only [hne1, hne2, if_false, add_zero]
      set μ := min v (2 * N - 1 - v) with hμd
      set μ1 := min (v / 2) (N - 1 - v / 2) with hμ1d
      have hlog : Nat.log 2 μ1 = Nat.log 2 μ - 1 := by
        rw [← hμ]; exact Nat.log_div_base 2 μ
      have hpos : 0 < Nat.log 2 μ := Nat.log_pos (by norm_num) (by omega)
      have hL : Nat.log 2 μ = Nat.log 2 μ1 + 1 := by omega
      rw [hL, pow_succ]
      have hp : 2 ^ Nat.log 2 μ1 ≤ μ1 := Nat.pow_log_le_self 2 h1
      have : μ1 < N := by omega
      omega
  · have hv2 : ¬ v / 2 < N := by omega
    rw [if_neg hv, if_neg hv2]
    have : v ≠ 1 := by omega
    have h5 : v ≠ 2 * N - 2 := by omega
    rw [if_neg this, if_neg h5]

lemma sum_div_two (f : ℕ → ℕ) (n : ℕ) :
    ∑ v ∈ Finset.range (2 * n), f (v / 2) = 2 * ∑ p ∈ Finset.range n, f p := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ]
    have h1 : (2 * n + 1) / 2 = n := by omega
    have h2 : (2 * n) / 2 = n := by omega
    rw [h1, h2]; ring

lemma tau_succ (K : ℕ) : tau (K + 2) + 2 = 4 * tau (K + 1) := by
  have hN1 : 2 ≤ 2 ^ (K + 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (K + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hN : 2 ^ (K + 2) = 2 * 2 ^ (K + 1) := by ring
  have key := Finset.sum_congr (s₁ := Finset.range (2 ^ (K + 2))) rfl
    (fun v _ => Gf_pair K v)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
    ← Finset.mul_sum, hN, sum_div_two] at key
  simp only [Finset.mem_range] at key
  rw [if_pos (by omega), if_pos (by omega)] at key
  unfold tau
  rw [hN]
  omega

/-! ### gfCoeff arithmetic -/

def dd (t : ℕ) : ℤ := g (t + 1) - g t

def Tsum (m L : ℕ) : ℤ := ∑ t ∈ Finset.Icc 1 L, dd t * ((m / 2 ^ t : ℕ) : ℤ)

lemma Tsum_ext (m L : ℕ) (hm : m < 2 ^ (L + 1)) : ∀ L', L ≤ L' → Tsum m L' = Tsum m L := by
  intro L' hL
  induction L', hL using Nat.le_induction with
  | base => rfl
  | succ L' hL ih =>
    unfold Tsum at *
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    have : m / 2 ^ (L' + 1) = 0 := by
      apply Nat.div_eq_of_lt
      calc m < 2 ^ (L + 1) := hm
        _ ≤ 2 ^ (L' + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    simp [this]

lemma gfCoeff_eq (m L : ℕ) (hL : m ≤ L) : gfCoeff m = 1 + 2 * (m : ℤ) + Tsum m L := by
  have hm : m < 2 ^ (m + 1) := by
    have := Nat.lt_two_pow_self (n := m)
    calc m < 2 ^ m := this
      _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [Tsum_ext m m hm L hL]
  rfl

lemma div_split (K u t : ℕ) (hu : u < 2 ^ K) :
    (2 ^ K + u) / 2 ^ t = 2 ^ K / 2 ^ t + u / 2 ^ t := by
  by_cases ht : t ≤ K
  · have h : 2 ^ K = 2 ^ t * 2 ^ (K - t) := by rw [← pow_add]; congr 1; omega
    rw [h, Nat.mul_add_div (by positivity), Nat.mul_div_cancel_left _ (by positivity)]
  · have h1 : 2 ^ K + u < 2 ^ t := by
      calc 2 ^ K + u < 2 ^ K + 2 ^ K := by omega
        _ = 2 ^ (K + 1) := by ring
        _ ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.div_eq_of_lt h1, Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)]

lemma gf_split (K u : ℕ) (hu : u < 2 ^ K) :
    gfCoeff (2 ^ K + u) = gfCoeff (2 ^ K) - 1 + gfCoeff u := by
  rw [gfCoeff_eq (2 ^ K + u) (2 ^ K + u) le_rfl, gfCoeff_eq (2 ^ K) (2 ^ K + u) (by omega),
    gfCoeff_eq u (2 ^ K + u) (by omega)]
  unfold Tsum
  have : ∀ t ∈ Finset.Icc 1 (2 ^ K + u), dd t * (((2 ^ K + u) / 2 ^ t : ℕ) : ℤ)
      = dd t * ((2 ^ K / 2 ^ t : ℕ) : ℤ) + dd t * ((u / 2 ^ t : ℕ) : ℤ) := by
    intro t _
    rw [div_split K u t hu]; push_cast; ring
  rw [Finset.sum_congr rfl this, Finset.sum_add_distrib]
  push_cast; ring

lemma e_const (t : ℕ) : g (t + 4) - 5 * g (t + 3) + 4 * g (t + 2) = 5 := by
  induction t with
  | zero => simp [g]
  | succ t ih =>
    have : g (t + 1 + 4) = 6 * g (t + 4) - 9 * g (t + 3) + 4 * g (t + 2) := by
      show g (t + 5) = _; rfl
    rw [this]
    have e1 : t + 1 + 3 = t + 4 := by ring
    have e2 : t + 1 + 2 = t + 3 := by ring
    rw [e1, e2]; linarith

lemma dd_rec (t : ℕ) : dd (t + 3) = 4 * dd (t + 2) + 5 := by
  have := e_const t
  unfold dd
  have e1 : t + 3 + 1 = t + 4 := by ring
  have e2 : t + 2 + 1 = t + 3 := by ring
  rw [e1, e2]; linarith

def SS (K : ℕ) : ℤ := Tsum (2 ^ K) K

lemma SS_succ (K : ℕ) : SS (K + 1) = 2 * SS K + dd (K + 1) := by
  unfold SS Tsum
  rw [Finset.sum_Icc_succ_top (by omega), Nat.div_self (by positivity)]
  have : ∀ t ∈ Finset.Icc 1 K, dd t * ((2 ^ (K + 1) / 2 ^ t : ℕ) : ℤ)
      = 2 * (dd t * ((2 ^ K / 2 ^ t : ℕ) : ℤ)) := by
    intro t ht
    rw [Finset.mem_Icc] at ht
    have h : 2 ^ (K + 1) / 2 ^ t = 2 * (2 ^ K / 2 ^ t) := by
      have h1 : 2 ^ K = 2 ^ t * 2 ^ (K - t) := by rw [← pow_add]; congr 1; omega
      have h2 : 2 ^ (K + 1) = 2 ^ t * (2 * 2 ^ (K - t)) := by rw [pow_succ, h1]; ring
      rw [h1, h2, Nat.mul_div_cancel_left _ (by positivity),
        Nat.mul_div_cancel_left _ (by positivity)]
    rw [h]; push_cast; ring
  rw [Finset.sum_congr rfl this, ← Finset.mul_sum]
  push_cast; ring

lemma DD (K : ℕ) : SS (K + 2) - 4 * SS (K + 1) = 2 ^ (K + 3) - 5 := by
  induction K with
  | zero =>
    rw [SS_succ 1, SS_succ 0]
    simp [SS, Tsum, dd, g]
  | succ K ih =>
    have h1 := SS_succ (K + 2)
    have h2 := SS_succ (K + 1)
    have h3 := dd_rec K
    have e1 : K + 1 + 2 = K + 3 := by ring
    have e2 : K + 1 + 1 = K + 2 := by ring
    have e3 : K + 1 + 3 = K + 4 := by ring
    rw [e1, e2, e3]
    rw [show K + 2 + 1 = K + 3 by ring] at h1
    rw [show K + 1 + 1 = K + 2 by ring] at h2
    rw [show K + 3 + 1 = K + 4 by ring, pow_succ]
    have : dd (K + 3) = 4 * dd (K + 2) + 5 := h3
    linarith

lemma H_eq (K : ℕ) : gfCoeff (2 ^ K) = 1 + 2 * (2 ^ K : ℤ) + SS K := by
  rw [gfCoeff_eq (2 ^ K) (2 ^ K) le_rfl]
  have hm : 2 ^ K < 2 ^ (K + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hK : K ≤ 2 ^ K := (Nat.lt_two_pow_self).le
  rw [Tsum_ext (2 ^ K) K hm (2 ^ K) hK]
  push_cast; rfl

lemma gf_pow (K : ℕ) : gfCoeff (2 ^ K) = (tau K : ℤ) + 2 := by
  induction K using Nat.strong_induction_on with
  | _ K ih =>
    match K with
    | 0 => rw [tau_zero]; decide
    | 1 => rw [tau_one]; decide
    | K + 2 =>
      have h1 := ih (K + 1) (by omega)
      have ht := tau_succ K
      rw [H_eq] at h1 ⊢
      have hd := DD K
      have : (tau (K + 2) : ℤ) + 2 = 4 * (tau (K + 1) : ℤ) := by exact_mod_cast ht
      have p3 : (2:ℤ) ^ (K + 3) = 4 * 2 ^ (K + 1) := by ring
      have p2 : (2:ℤ) ^ (K + 2) = 2 * 2 ^ (K + 1) := by ring
      linarith

lemma xor_two_pow_of_lt {a K : ℕ} (h : a < 2 ^ K) : a ^^^ 2 ^ K = a + 2 ^ K := by
  rw [← Nat.or_two_pow_eq_add_of_lt h]
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_two_pow]
  by_cases hi : K = i
  · subst hi; simp [Nat.testBit_lt_two_pow h]
  · simp [hi]

theorem copy_aux (K : ℕ) : ∀ n ≤ tau K, P (tau K + 1 + n) = P n ^^^ 2 ^ K ∧
    ∀ w, R (tau K + 1 + n) w =
      if w < 2 ^ K then Function.update (Gf K) 0 (2 ^ K + 1) w else R n (w ^^^ 2 ^ K) := by
  obtain ⟨hP, hR, hlt, hz⟩ := dfs (2 ^ K) (Gf K) (by positivity) (Gf_closed K) (Gf_zero K)
    (Gf_supp K) (Gf_least K)
  change P (tau K) = 0 at hP
  change R (tau K) = Gf K at hR
  change ∀ t ≤ tau K, P t < 2 ^ K at hlt
  change ∀ t ≤ tau K, ∀ v, 2 ^ K ≤ v → R t v = 0 at hz
  intro n hn
  induction n with
  | zero =>
    refine ⟨?_, ?_⟩
    · rw [Nat.add_zero, P_succ, hP, hR, Gf_zero]; simp [P_zero]
    · intro w
      rw [Nat.add_zero, R_succ, hP, hR, Gf_zero]
      split_ifs with hw
      · rfl
      · have hw0 : w ≠ 0 := by intro h; subst h; simp at hw
        rw [Function.update_of_ne hw0, Gf_supp K w (by omega)]; simp [R_zero]
  | succ n ih =>
    obtain ⟨ihP, ihR⟩ := ih (by omega)
    have hPn : P n < 2 ^ K := hlt n (by omega)
    have hge : 2 ^ K ≤ P n ^^^ 2 ^ K := by rw [xor_two_pow_of_lt hPn]; omega
    have hval : R (tau K + 1 + n) (P n ^^^ 2 ^ K) = R n (P n) := by
      rw [ihR, if_neg (by omega), Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    refine ⟨?_, ?_⟩
    · rw [show tau K + 1 + (n + 1) = (tau K + 1 + n) + 1 by omega, P_succ, ihP, hval, P_succ]
      rw [Nat.xor_assoc, Nat.xor_comm (2 ^ K), ← Nat.xor_assoc]
    · intro w
      rw [show tau K + 1 + (n + 1) = (tau K + 1 + n) + 1 by omega, R_succ, ihP, hval]
      by_cases hw : w < 2 ^ K
      · rw [if_pos hw, Function.update_of_ne (by omega), ihR, if_pos hw]
      · rw [if_neg hw]
        by_cases he : w = P n ^^^ 2 ^ K
        · subst he
          rw [Function.update_self, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, R_succ,
            Function.update_self]
        · rw [Function.update_of_ne he, ihR, if_neg hw, R_succ, Function.update_of_ne]
          intro h; apply he; rw [← h, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

theorem copy (K : ℕ) : ∀ n ≤ tau K, P (tau K + 1 + n) = P n ^^^ 2 ^ K :=
  fun n hn => (copy_aux K n hn).1

lemma tau_ge (K : ℕ) : 1 ≤ tau K ∧ 2 * tau K + 1 ≤ tau (K + 1) := by
  induction K with
  | zero => rw [tau_zero, tau_one]; omega
  | succ k ih =>
    have h : tau (k + 1 + 1) + 2 = 4 * tau (k + 1) := tau_succ k
    omega

theorem first_time (K : ℕ) : ∀ u < 2 ^ K, ∃ t ≤ tau K, P t = u ∧ (∀ s < t, P s ≠ u) ∧
    (t : ℤ) + 1 = gfCoeff u := by
  induction K with
  | zero =>
    intro u hu
    have : u = 0 := by simpa using hu
    subst this
    refine ⟨0, by omega, rfl, fun s hs => absurd hs (by omega), ?_⟩
    simp [gfCoeff]
  | succ K ih =>
    intro u hu
    obtain ⟨hP, hR, hlt, hz⟩ := dfs (2 ^ K) (Gf K) (by positivity) (Gf_closed K) (Gf_zero K)
      (Gf_supp K) (Gf_least K)
    change ∀ t ≤ tau K, P t < 2 ^ K at hlt
    have hg := tau_ge K
    by_cases hu' : u < 2 ^ K
    · obtain ⟨t, ht, h1, h2, h3⟩ := ih u hu'
      exact ⟨t, by omega, h1, h2, h3⟩
    · obtain ⟨u', rfl⟩ : ∃ u', u = 2 ^ K + u' := ⟨u - 2 ^ K, by omega⟩
      have hu'' : u' < 2 ^ K := by rw [pow_succ] at hu; omega
      obtain ⟨t, ht, h1, h2, h3⟩ := ih u' hu''
      refine ⟨tau K + 1 + t, by omega, ?_, ?_, ?_⟩
      · rw [copy K t ht, h1, xor_two_pow_of_lt hu'']; omega
      · intro s hs
        by_cases hs' : s ≤ tau K
        · have := hlt s hs'; omega
        · obtain ⟨n, rfl⟩ : ∃ n, s = tau K + 1 + n := ⟨s - (tau K + 1), by omega⟩
          rw [copy K n (by omega)]
          intro h
          rw [Nat.add_comm, ← xor_two_pow_of_lt hu''] at h
          have : P n = u' := by
            have := congrArg (· ^^^ 2 ^ K) h
            simpa [Nat.xor_assoc] using this
          exact h2 n (by omega) this
      · rw [gf_split K u' hu'', gf_pow K, ← h3]; push_cast; ring

theorem main_thm : ∀ n : ℕ, ∃ i : ℕ, 1 ≤ i ∧ x i = 2 * n ∧
    (∀ j : ℕ, 1 ≤ j → j < i → x j ≠ 2 * n) ∧ (i : ℤ) = gfCoeff (2 * n) := by
  intro n
  obtain ⟨t, -, h1, h2, h3⟩ := first_time (2 * n) (2 * n) Nat.lt_two_pow_self
  refine ⟨t + 1, by omega, ?_, ?_, ?_⟩
  · rw [x_eq _ (by omega)]; simpa using h1
  · intro j hj hji
    rw [x_eq _ hj]
    exact h2 _ (by omega)
  · push_cast; exact h3

end OMA.Aux340497

theorem OMA.solution : type_of% @OMA.S_oeis_a340497.main := OMA.Aux340497.main_thm
