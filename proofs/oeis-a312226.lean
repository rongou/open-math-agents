import OMAStatements.S_oeis_a312226

namespace OMA.S_oeis_a312226






/-- The vertex of class s in the cell (x, y) of the translation lattice is (x, y, s). -/
abbrev V := ℤ × ℤ × Fin 7

/-- Field k of the B-bit fields packed in the natural number T, each stored as value + off. -/
def tget (T B off k : ℕ) : ℤ := ((T >>> (B * k) % 2 ^ B : ℕ) : ℤ) - (off : ℤ)

/-- Field k of the B-bit fields packed in T, as stored. -/
def tgetN (T B k : ℕ) : ℕ := T >>> (B * k) % 2 ^ B

def CcT (s : ℕ) : ℕ :=
  match s with
  | 0 => 718941952716
  | 1 => 655125743752
  | 2 => 728104401066
  | 3 => 654839417241
  | 4 => 645676968891
  | 5 => 792242719163
  | 6 => 718977735338
  | _ => 0

/-- The potential t is Ac t * x + Bc t * y + Cc s t at (x, y, s) (packed tables). -/
def Ac (i : Fin 10) : ℤ := tget 440127891830 4 8 i.val

def Bc (i : Fin 10) : ℤ := tget 600435086405 4 8 i.val

def Cc (s : Fin 7) (i : Fin 10) : ℤ := tget (CcT s.val) 4 8 i.val

/-- The potential t at v. -/
def pot (v : V) (i : Fin 10) : ℤ := Ac i * v.1 + Bc i * v.2.1 + Cc v.2.2 i

/-- The largest potential at v. -/
def F (v : V) : ℤ := max (max (max (max (max (max (max (max (max (pot v 0) (pot v 1)) (pot v 2)) (pot v 3)) (pot v 4)) (pot v 5)) (pot v 6)) (pot v 7)) (pot v 8)) (pot v 9)

theorem le_F0 (v : V) : pot v 0 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_refl _)))))))))
theorem le_F1 (v : V) : pot v 1 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _))))))))
theorem le_F2 (v : V) : pot v 2 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _)))))))
theorem le_F3 (v : V) : pot v 3 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _))))))
theorem le_F4 (v : V) : pot v 4 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _)))))
theorem le_F5 (v : V) : pot v 5 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _))))
theorem le_F6 (v : V) : pot v 6 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _)))
theorem le_F7 (v : V) : pot v 7 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_right _ _))
theorem le_F8 (v : V) : pot v 8 ≤ F v := le_max_of_le_left (le_max_right _ _)
theorem le_F9 (v : V) : pot v 9 ≤ F v := le_max_right _ _

theorem le_F (v : V) (i : Fin 10) : pot v i ≤ F v := by
  fin_cases i
  exacts [le_F0 v, le_F1 v, le_F2 v, le_F3 v, le_F4 v, le_F5 v, le_F6 v, le_F7 v, le_F8 v, le_F9 v]

theorem F_le (v : V) (t : ℤ) (h0 : pot v 0 ≤ t) (h1 : pot v 1 ≤ t) (h2 : pot v 2 ≤ t) (h3 : pot v 3 ≤ t) (h4 : pot v 4 ≤ t) (h5 : pot v 5 ≤ t) (h6 : pot v 6 ≤ t) (h7 : pot v 7 ≤ t) (h8 : pot v 8 ≤ t) (h9 : pot v 9 ≤ t) : F v ≤ t :=
  max_le (max_le (max_le (max_le (max_le (max_le (max_le (max_le (max_le (h0) h1) h2) h3) h4) h5) h6) h7) h8) h9

theorem F_le_all (v : V) (t : ℤ) (h : ∀ i, pot v i ≤ t) : F v ≤ t :=
  F_le v t (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7) (h 8) (h 9)

theorem max_ex {v : V} {a b : ℤ} (ha : ∃ i, a = pot v i) (hb : ∃ i, b = pot v i) :
    ∃ i, max a b = pot v i := by
  rcases max_choice a b with h | h <;> rw [h] <;> assumption

theorem exists_F (v : V) : ∃ i, F v = pot v i :=
  max_ex (max_ex (max_ex (max_ex (max_ex (max_ex (max_ex (max_ex (max_ex (⟨0, rfl⟩) ⟨1, rfl⟩) ⟨2, rfl⟩) ⟨3, rfl⟩) ⟨4, rfl⟩) ⟨5, rfl⟩) ⟨6, rfl⟩) ⟨7, rfl⟩) ⟨8, rfl⟩) ⟨9, rfl⟩

/-- A statement about every vertex class follows from the statements about each class. -/
theorem cls (P : Fin 7 → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (h6 : P 6) : ∀ s, P s := by
  intro s
  fin_cases s
  exacts [h0, h1, h2, h3, h4, h5, h6]

/-- The level of class s beyond which the far argument runs (the near box of class s covers the rest). -/
def R0c (s : Fin 7) : ℤ := tget 143235433 4 0 s.val

/-- The pairs (class s, potential t) and the classes whose rule, far, side and near checks are made;
the others follow by the symmetry sig. -/
def repB (s : Fin 7) (t : Fin 10) : Bool := decide (tgetN 1151795605772730367 1 (s.val * 10 + t.val) = 1)

def repC (s : Fin 7) : Bool := decide (tgetN 39 1 s.val = 1)

/-- A symmetry of order 2 of the graph that fixes v0 and permutes the potentials:
(x, y, s) ↦ ((-1) x + 0 y + tauX s, 0 x + (-1) y + tauY s, piS s), and potential t goes to rhoP t. -/
def piS (s : Fin 7) : Fin 7 := ⟨tgetN 1515787 3 s.val % 7, Nat.mod_lt _ (by norm_num)⟩

def tauX (s : Fin 7) : ℤ := tget 161061257 4 8 s.val

def tauY (s : Fin 7) : ℤ := tget 161061257 4 8 s.val

def rhoP (t : Fin 10) : Fin 10 := ⟨tgetN 288317081445 4 t.val % 10, Nat.mod_lt _ (by norm_num)⟩

def sig (v : V) : V :=
  ((-1) * v.1 + 0 * v.2.1 + tauX v.2.2, 0 * v.1 + (-1) * v.2.1 + tauY v.2.2, piS v.2.2)

/-- The change of the potential j along the edge e. -/
def dl (e : Fin 7 × Fin 7 × ℤ × ℤ) (j : Fin 10) : ℤ := Ac j * e.2.2.1 + Bc j * e.2.2.2 + Cc e.2.1 j - Cc e.1 j

theorem E_step : ∀ e ∈ E, ∀ j : Fin 10, dl e j ≤ 1 ∧ -dl e j ≤ 1 := by
  decide +kernel

theorem E_move : ∀ e ∈ E, e.2.2.1 ≠ 0 ∨ e.2.2.2 ≠ 0 ∨ e.1 ≠ e.2.1 := by
  decide +kernel

theorem adj_of_mem (e : Fin 7 × Fin 7 × ℤ × ℤ) (he : e ∈ E) (x y : ℤ) :
    G.Adj (x, y, e.1) (x + e.2.2.1, y + e.2.2.2, e.2.1) := by
  rw [G, SimpleGraph.fromRel_adj]
  refine ⟨?_, Or.inl ⟨e, he, rfl, rfl, rfl, rfl⟩⟩
  intro h
  simp only [Prod.mk.injEq] at h
  rcases E_move e he with h' | h' | h' <;> omega

/-- Along an edge e the potential j changes by dl e j. -/
theorem shift (x y : ℤ) (e : Fin 7 × Fin 7 × ℤ × ℤ) (j : Fin 10) :
    pot (x + e.2.2.1, y + e.2.2.2, e.2.1) j = pot (x, y, e.1) j + dl e j := by
  simp only [pot, dl]
  ring

theorem lip (u w : V) (h : G.Adj u w) : F w ≤ F u + 1 := by
  rw [G, SimpleGraph.fromRel_adj] at h
  obtain ⟨-, h | h⟩ := h
  · obtain ⟨e, he, h1, h2, h3, h4⟩ := h
    obtain ⟨x, y, s⟩ := u
    obtain ⟨x', y', s'⟩ := w
    simp only at h1 h2 h3 h4
    subst h1 h2 h3 h4
    apply F_le_all
    intro j
    have hs := (E_step e he j).1
    have hu := le_F (x, y, e.1) j
    rw [shift x y e j]
    omega
  · obtain ⟨e, he, h1, h2, h3, h4⟩ := h
    obtain ⟨x, y, s⟩ := w
    obtain ⟨x', y', s'⟩ := u
    simp only at h1 h2 h3 h4
    subst h1 h2 h3 h4
    apply F_le_all
    intro j
    have hs := (E_step e he j).2
    have hu := le_F (x + e.2.2.1, y + e.2.2.2, e.2.1) j
    rw [shift x y e j] at hu
    omega

theorem step_down (v w : V) (hadj : G.Adj v w) (h : ∀ j, pot w j ≤ F v - 1) : F w + 1 = F v := by
  have hw := F_le_all w (F v - 1) h
  have hl := lip w v hadj.symm
  omega

theorem pair_of {a f b : ℤ} (hl : a ≤ f) (hf : f = b) : a ≤ b + 0 := by omega

theorem bound_of {r f b : ℤ} (hr : r < f) (hf : f = b) : r + 1 ≤ b := by omega

theorem not_pair2 {a b : ℤ} (h : ¬ a ≤ b + (-2)) : b ≤ a + 1 := by omega

/-- Three facts pot a_k ≤ pot b_k + t_k and a bound r ≤ pot i0 at (x, y, s), with multipliers
whose x and y parts cancel and whose constants add up to a positive number, cannot hold together. -/
theorem farkas (x y : ℤ) (s : Fin 7) (a1 b1 a2 b2 a3 b3 i0 : Fin 10) (t1 t2 t3 r l1 l2 l3 l0 : ℤ)
    (hc : 0 ≤ l1 ∧ 0 ≤ l2 ∧ 0 ≤ l3 ∧ 0 ≤ l0 ∧
      l1 * (Ac a1 - Ac b1) + l2 * (Ac a2 - Ac b2) + l3 * (Ac a3 - Ac b3) - l0 * Ac i0 = 0 ∧
      l1 * (Bc a1 - Bc b1) + l2 * (Bc a2 - Bc b2) + l3 * (Bc a3 - Bc b3) - l0 * Bc i0 = 0 ∧
      0 < l1 * (Cc s a1 - Cc s b1 - t1) + l2 * (Cc s a2 - Cc s b2 - t2) +
        l3 * (Cc s a3 - Cc s b3 - t3) + l0 * (r - Cc s i0))
    (h1 : pot (x, y, s) a1 ≤ pot (x, y, s) b1 + t1) (h2 : pot (x, y, s) a2 ≤ pot (x, y, s) b2 + t2)
    (h3 : pot (x, y, s) a3 ≤ pot (x, y, s) b3 + t3) (h0 : r ≤ pot (x, y, s) i0) : False := by
  obtain ⟨hl1, hl2, hl3, hl0, hx, hy, hk⟩ := hc
  have e1 := mul_le_mul_of_nonneg_left h1 hl1
  have e2 := mul_le_mul_of_nonneg_left h2 hl2
  have e3 := mul_le_mul_of_nonneg_left h3 hl3
  have e0 := mul_le_mul_of_nonneg_left h0 hl0
  have hx' : (l1 * (Ac a1 - Ac b1) + l2 * (Ac a2 - Ac b2) + l3 * (Ac a3 - Ac b3) - l0 * Ac i0) * x = 0 := by
    rw [hx, zero_mul]
  have hy' : (l1 * (Bc a1 - Bc b1) + l2 * (Bc a2 - Bc b2) + l3 * (Bc a3 - Bc b3) - l0 * Bc i0) * y = 0 := by
    rw [hy, zero_mul]
  simp only [pot] at e1 e2 e3 e0
  nlinarith [e1, e2, e3, e0, hx', hy', hk]

/-- The neighbor slots of potential t: slots 0 and 1 on the side of the previous potentials and
slots 2 and 3 on the side of the next ones, nearest first; unused slots hold t itself. -/
def nb (t : Fin 10) (k : Fin 4) : Fin 10 :=
  ⟨(tget 825485214377624614016408041294936242747790590345 4 0 (t.val * 4 + k.val)).toNat % 10, Nat.mod_lt _ (by norm_num)⟩

/-- The slot k of t holds another potential. -/
def real (t : Fin 10) (k : Fin 4) : Bool := decide (nb t k ≠ t)

/-- The potential t is a facet: a slot on each side cannot both come within 1 of t beyond R0c. -/
def facetB (t : Fin 10) : Bool := decide (tget 495 1 0 t.val = 1)

/-- The potential j is neither t nor in a slot of t. -/
def nonadj (t j : Fin 10) : Bool :=
  decide (j ≠ t) && decide (j ≠ nb t 0) && decide (j ≠ nb t 1) && decide (j ≠ nb t 2) && decide (j ≠ nb t 3)

/-- Certificates of the far facts, the same for every class: for maximal potential t and a potential
j that is not a neighbor of t, the fields k1, k2, m1, m2, m0, mj of entry t * 10 + j give the facts
pot k1 ≤ pot t, pot k2 ≤ pot t, R0c s + 1 ≤ pot t and pot t ≤ pot j + 1 with multipliers m1, m2, m0, mj. -/
def fd (t j : Fin 10) (f : ℕ) : ℤ := tget 634958411437995962490463756347916048574721414328314999954777457761478124416474477400165616221247005479366442434603706944205640837893933118422564148802418165680985266050322277353924349529349427492535083560716728084639959762625851139646374914739244278841082270589295622274976317495561014855956119132555657190003721844876398295027320702488730670317155305729905346982880595172857211862366061596865557312051225182742769789147916664430813891030697293769383030013155045310041626910080733193112335958256841481561877056800387275094384506474350921975522597554584770846457772155375288994512584225792999749203369634800203064190426405006641967859023701572088914074126961362044554518035739675838809155043313553651047655083692018582986080399460926551168360651577296424293613371998385173162265838386862937349831993738361613660421598879185379259494242999938759435549671221679425744797045929880856119202987193437516218896 5 16 ((t.val * 10 + j.val) * 6 + f)

def fk1 (t j : Fin 10) : Fin 10 := ⟨(fd t j 0).toNat % 10, Nat.mod_lt _ (by norm_num)⟩

def fk2 (t j : Fin 10) : Fin 10 := ⟨(fd t j 1).toNat % 10, Nat.mod_lt _ (by norm_num)⟩

/-- The x and y parts of the far certificate of (t, j) cancel. -/
def farXY (t j : Fin 10) : Bool :=
  decide (0 ≤ fd t j 2 ∧ 0 ≤ fd t j 3 ∧ 0 ≤ fd t j 5 ∧ 0 ≤ fd t j 4 ∧
    fd t j 2 * (Ac (fk1 t j) - Ac t) + fd t j 3 * (Ac (fk2 t j) - Ac t) + fd t j 5 * (Ac t - Ac j) -
      fd t j 4 * Ac t = 0 ∧
    fd t j 2 * (Bc (fk1 t j) - Bc t) + fd t j 3 * (Bc (fk2 t j) - Bc t) + fd t j 5 * (Bc t - Bc j) -
      fd t j 4 * Bc t = 0)

/-- The constants of the far certificate of (t, j) at class s add up to a positive number. -/
def farC (s : Fin 7) (t j : Fin 10) : Bool :=
  decide (0 < fd t j 2 * (Cc s (fk1 t j) - Cc s t - 0) + fd t j 3 * (Cc s (fk2 t j) - Cc s t - 0) +
    fd t j 5 * (Cc s t - Cc s j - 1) + fd t j 4 * (R0c s + 1 - Cc s t))

/-- All far certificates are valid. -/
def farsOK : Bool :=
  (List.finRange 10).all fun t => (List.finRange 10).all fun j =>
    !nonadj t j || (farXY t j && (List.finRange 7).all fun s => !repB s t || farC s t j)

/-- Beyond F = R0c s, a potential that is not a neighbor of a maximal potential t has slack at least 2. -/
theorem far (s : Fin 7) (t j : Fin 10) (hxy : farXY t j = true) (hc0 : farC s t j = true) (x y : ℤ)
    (h : F (x, y, s) = pot (x, y, s) t) (hF : R0c s < F (x, y, s)) :
    pot (x, y, s) j ≤ pot (x, y, s) t + (-2) := by
  by_contra hc
  have q := of_decide_eq_true hxy
  exact farkas x y s (fk1 t j) t (fk2 t j) t t j t 0 0 1 (R0c s + 1) (fd t j 2) (fd t j 3) (fd t j 5) (fd t j 4)
    ⟨q.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2.1, q.2.2.2.2.2, of_decide_eq_true hc0⟩
    (pair_of (le_F _ _) h) (pair_of (le_F _ _) h) (not_pair2 hc) (bound_of hF h)

/-- Certificates of the side facts, the same for every class: for a facet t, entry i of t, for the
slots (0, 2), (0, 3), (1, 2), (1, 3), has fields k, mk, mL, mR, m0 for the facts pot k ≤ pot t,
pot t ≤ pot (left slot) + 1, pot t ≤ pot (right slot) + 1 and R0c s + 1 ≤ pot t. -/
def sd (t : Fin 10) (i f : ℕ) : ℤ := tget 5530367004832347462959613156438719022252411932830467613459275015915375687652241034734537235506454582218239047544063560561695488388967179606479280907416777714931222183877195244462118021111880440226795073286852439846214054490912894710163947746894295108500858615186452873886654304587435970428609840764432 5 16 ((t.val * 4 + i) * 5 + f)

def sk (t : Fin 10) (i : ℕ) : Fin 10 := ⟨(sd t i 0).toNat % 10, Nat.mod_lt _ (by norm_num)⟩

def sideXY (t : Fin 10) (kl kr : Fin 4) (i : ℕ) : Bool :=
  decide (0 ≤ sd t i 1 ∧ 0 ≤ sd t i 2 ∧ 0 ≤ sd t i 3 ∧ 0 ≤ sd t i 4 ∧
    sd t i 1 * (Ac (sk t i) - Ac t) + sd t i 2 * (Ac t - Ac (nb t kl)) + sd t i 3 * (Ac t - Ac (nb t kr)) -
      sd t i 4 * Ac t = 0 ∧
    sd t i 1 * (Bc (sk t i) - Bc t) + sd t i 2 * (Bc t - Bc (nb t kl)) + sd t i 3 * (Bc t - Bc (nb t kr)) -
      sd t i 4 * Bc t = 0)

def sideC (s : Fin 7) (t : Fin 10) (kl kr : Fin 4) (i : ℕ) : Bool :=
  decide (0 < sd t i 1 * (Cc s (sk t i) - Cc s t - 0) + sd t i 2 * (Cc s t - Cc s (nb t kl) - 1) +
    sd t i 3 * (Cc s t - Cc s (nb t kr) - 1) + sd t i 4 * (R0c s + 1 - Cc s t))

def sideOK (t : Fin 10) (kl kr : Fin 4) (i : ℕ) : Bool :=
  !(real t kl && real t kr) || (sideXY t kl kr i && (List.finRange 7).all fun s => !repB s t || sideC s t kl kr i)

/-- All side certificates are valid. -/
def sidesOK : Bool :=
  (List.finRange 10).all fun t =>
    !facetB t || (sideOK t 0 2 0 && sideOK t 0 3 1 && sideOK t 1 2 2 && sideOK t 1 3 3)

/-- Beyond F = R0c s, a facet t has no slot on each side within 1 of it. -/
theorem side (s : Fin 7) (t : Fin 10) (kl kr : Fin 4) (i : ℕ) (hxy : sideXY t kl kr i = true)
    (hc0 : sideC s t kl kr i = true) (x y : ℤ) (hL : pot (x, y, s) t ≤ pot (x, y, s) (nb t kl) + 1)
    (hR : pot (x, y, s) t ≤ pot (x, y, s) (nb t kr) + 1) (h : F (x, y, s) = pot (x, y, s) t)
    (hF : R0c s < F (x, y, s)) : False := by
  have q := of_decide_eq_true hxy
  exact farkas x y s (sk t i) t t (nb t kl) t (nb t kr) t 0 1 1 (R0c s + 1) (sd t i 1) (sd t i 2) (sd t i 3)
    (sd t i 4) ⟨q.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2.1, q.2.2.2.2.2, of_decide_eq_true hc0⟩
    (pair_of (le_F _ _) h) hL hR (bound_of hF h)

/-- The source class and the potential changes dl of the edges of E, by position: entry p and
p * 10 + j. -/
def srcv (p : ℕ) : ℕ := tgetN 16578879309045497543823360 3 p

/-- dlv p j + 8, as a natural number (the rule checks compare naturals). -/
def dlvN (p : ℕ) (j : Fin 10) : ℕ := tgetN 6650359991335255523435483724956479843303384295631698159577719063036221200778448424208916171762974086991383310213957091680332787222995983887475396248259251222963700532062214090804240806326901032084851974642258882562611840851497575173819248051214805947320843668003669901175783858274160947694149098780211570938771751194459221626617937299865 4 (p * 10 + j.val)

def dlv (p : ℕ) (j : Fin 10) : ℤ := (dlvN p j : ℤ) - 8

/-- The edge tables agree with E. -/
def dlOK : Bool :=
  (List.range 28).all fun p => decide (srcv p = (E.getD p (0, 0, 0, 0)).1.val) &&
    (List.finRange 10).all fun j => decide (dlv p j = dl (E.getD p (0, 0, 0, 0)) j)

/-- The slack class of a slack d ≥ 0: 2 when d ≥ 2, else d. -/
def scl (d : ℤ) : Fin 3 := if 2 ≤ d then 2 else if d = 1 then 1 else 0

theorem scl_le (d : ℤ) (hd : 0 ≤ d) : ((scl d).val : ℤ) ≤ d := by
  have e2 : ((2 : Fin 3).val : ℤ) = 2 := rfl
  have e1 : ((1 : Fin 3).val : ℤ) = 1 := rfl
  have e0 : ((0 : Fin 3).val : ℤ) = 0 := rfl
  unfold scl
  split_ifs <;> omega

theorem scl_eq (d : ℤ) (hd : 0 ≤ d) (h1 : (scl d).val ≤ 1) : d = (scl d).val := by
  have e2 : (2 : Fin 3).val = 2 := rfl
  have e1 : (1 : Fin 3).val = 1 := rfl
  have e0 : (0 : Fin 3).val = 0 := rfl
  unfold scl at *
  split_ifs at * <;> omega

/-- The pattern (c0, c1, c2, c3) of slack classes of the slots of t can occur beyond R0c: unused
slots have class 0, and a facet has no slot on each side of class at most 1. -/
def padOK (t : Fin 10) (c0 c1 c2 c3 : ℕ) : Bool :=
  (real t 0 || decide (c0 = 0)) && (real t 1 || decide (c1 = 0)) && (real t 2 || decide (c2 = 0)) &&
    (real t 3 || decide (c3 = 0))

def closeL (t : Fin 10) (c0 c1 : ℕ) : Bool := (real t 0 && decide (c0 ≤ 1)) || (real t 1 && decide (c1 ≤ 1))

def closeR (t : Fin 10) (c2 c3 : ℕ) : Bool := (real t 2 && decide (c2 ≤ 1)) || (real t 3 && decide (c3 ≤ 1))

def adm (t : Fin 10) (c0 c1 c2 c3 : ℕ) : Bool :=
  padOK t c0 c1 c2 c3 && (!facetB t || !closeL t c0 c1 || !closeR t c2 c3)

/-- Descent rules beyond F = R0c s, one word of 9 fields per class s, potential t and pattern
(c0, c1, c2, c3): kind 0 names an edge by its position in E; kind 1 is a Farkas certificate:
multipliers m1, m2, m3 of the slot facts of slots k1, k2, k3 (slack ≥ c for a multiplier ≥ 0,
slack ≤ c for a negative multiplier, where c ≤ 1) and l0 ≥ 0 of the bound R0c s + 1 ≤ pot t, whose x
and y parts cancel and whose constants add up to a positive number; kind 2 is a line of slot k1
without lattice points (modulus l0). -/
def ruleT : ℕ := 15350998694299948915861792261996325326887203070060674811030816830148201214550266627709610172787946790520414596562109975194467893478399747307909302718722323294620693175703529386375555578409766317468827259946023396711808010218428983827485102747417914807404612460254001733239127915400060522987788475576911275244448978061523173810890110030104820793520052651099783844850802505989163863788006129241361538128941743776344230104465130151185137448840215065842346433458672749828932085242577546409515099059029378420548637312675786902929153404469755519598485875957239461436542936299462565014285653449166763393515350141135044842324000060762706648453589068167482139029054776573911231524011423554314990658155124539305870891421157178863807036391215830599170353499994153380853935807312772806548861531350394651167410635275662987097661863777340301183713974423282414736419035540542524588876300499931465409987762297775164019524980549631467071704889349727800127136583478773105998406429000341684499028533777032452358604295303367373449306477079280977952988349081073360024403816283048154052844037018431703091920195631950925929027143973986456474177630434350056465643214061844943492186250061551281327620195860957288021205125103378563024416417365905557361370066891168586170465952884773651136688161494760134206894244667186542000167578642070399706639245843735685838817145418475009517339964189442092743927514773574942247133634649323021198442751660100299458661055198324260392523655068257119862968532972267584145634489114548930759766988905536885628630449832785811220206348674679391777760890544719390105947587919991813037602677252290784149696605339742148924513567667563596729763811381328050797361150408874249624323614007233079449122192339173480757249825461595690504023117844081808771914296539782854002262087817526997824465220437449216690060455499405445372290685687531175000732312725729641944870139209462606832692140184906661872954386906371063650216002769674295175519139765854971282403287615098645508359970324784272975312884207021161025417209827570988563364247312162788537431716794861849388623346649950741689257977417365979342624287435291277092906437592919743880142496928568143711645200873078861577268178977417656078991201000551785050980061864912912917161805336578869810282976539197488841275571109856283528323517123592932897841938269617921829417958251641704048296987525261990306538634307737523300239672598859581757287439911129422696034629086683225127963756513898485842979553025627743418542243243630814004764404186799507946716174750913131607806407204089599767428054381246340005468499958003091448280635815559681142900226167930912377322844146960506426535987498004828452449133227345104215864340124225825320189210328496256680551956344177756209016258182683794398750914729494023763114959039142040822198327915842924595003672138375074387380931802335644588961135691073842319997518555084716564377890506186461264337218975220805302365685398840304626481234245239950323261039716055841040104555173560306979114241843477140896305101286803044775740325911775034717676378469427163950758882483682622937826796330893961111632720379445757600118806427041816727275432342063681419660755964158107406119286235448018547855198328552078279735957488346857951028671577223549743076462236067692803199264230045242100873575319982751607436248231000403861435058965692073927799061243948563257464000409881766628507431066501170199812584799020702565527415085431043904244132255533811108634891727887875685461512725072724238014929197950317449341558105050468176606602710363034870018444576451635844996142897696517318412237756943828882349467016014508545866300111080570938425638905806067047786845260339411452463405599620492738011250652244009025643086620687194922828404105560385991673158867250498308330141927678037341320386641945117894440636547676898448113421923192791849721134119269770948784629699683516370483914918095062905973282831600958087508303239857956139183083208989643154548121739967032649838708522268832495276797432558256971898266379827259844521721629585826609403462194818250931096337915457587113868456153867337676010637361787796118189380227706209188420542800260723747758637166250314203091238244771320350885230808334565061889346286967772283858581430445327977700190095501054702497850438606338582401696487636341802081138383719621217260399066690721857691891240103630199953401656032238767504698846651533507202733337103692788085394263268419828182030783898199921090544534034261597032770266166153551707193058238515073195704122805273181422191323963347403070168516214458876898569100074532557646049773498603496872105458616171988939558710561944699477013828826915533865217925480985685423456939453327373049080093554708860400677236791094732962904391546315000032848678163433982193961332362920706413927106232401617770939131194613921800687793917482954108306696700799867878695645510328832146816785721224676049619791459037006628053622727917778095082607719117327772949655049455505470481927919138192873244338193845793087133857135699837283240947650960838712286590868585407777418444679273274541816720218057151361940982674174346326470381203077352257441295396054251199579220193141921703788043376069721680513407402629680766634854068344195292354288175681925853238442017299331590504869377180868060334110936095852236378556650829482032364407536816427027548386311216170864333853668412536165779748459268931110705804645187260351862602708089158680123750109396706107792745657484993077568156336993771938568630829072122928696946265078870622424599315671359624693539317954527941567565886698483867880054981681514090563663960941326594677789501509981494134141868544434747302734392024100886933479079442077399714059720953939141151045855740706656075835387473108254469533370529115839422541793928108485698191142897034113398358374043624914162467834524796069641147283406530940587146093141955803790776188402473318009915117531833193686042310625304865006889541055911819471095969077077084133575744851352688272926702905906583011933245809523345781519670218549599094998616102656560530141418158432030765993132225883433501696398208065988948564416002925422379367507716957783657663645932309431995657578191823930004779089442362190789212329840863239530465727683792613064762839385851246966338865733678616960182502150710954974630029660999391847123033316012930059276962214116691074004376818211732638331639260709329399887592567470145897658582572624977190594018134551625509932743257758238358349351453109987823350150554596234548106832112137374031753416345014443357391685776642835386842838915261358887302409004526317061273927797094362233128831798575707480362887171419226301597984314914419148719532677491522944004485793006199211826623465059304837703977875163683937970599382181465406909845355349722299506537004842547183372091756148565067341057544781222980011747346651228224490578373640007492232240778937779538469118626185934164270936433622726226482573228359218386131718771298835015734221087608960764620592426930051395186569123660850632403682786596380947011748773665297820789354851165998234544315538404396684231660444775105386720629264359457659080720572030586457038733827473815966676509387244101756510998490098993633584607034932528450090026584748577255029476192858899476462612238206558795917990608600321725946212564985562648692076680815882427421855952043510620883995384680984774124902090994830085646165590930392518723772334617238041904603110374758963942185960372747260078210908309971401146853213084857885535770919429601763593282674564829246600667218807567371488867539054058033428782711814014014090044409491467692390305243566618552050952041631992985639607020538939751393294494086828719512817841231390864259245043689528107218901756745088688279134576097265013575540749980766217123296353891250594683329928412795055311558381721885385334306763595986211194753037539545649824940695084310293054006033462769049464328128897942990913592662475597426547792480095860375642027832443216033406961300154291184837971593042105359031864045730190937240050988656358472083006011008802150541107972866500948128699792275570941190384740159682004779731105853930995083556662158380882587568207457391583779820404867104167741575661546563710903463198820227016253679829963493693174889730529714876365847372453383109906316768120240755623531978292995293827221663688315641971319951631896150217103971517982488856807683538235488468390914129757296126359327098995929895209701694343623030137633762662958207392113139079035256502730951367107393756767629846953794448700594606946199160941212418549272603671103008111852383783800022483409315230718279199721371192836529903820591703137226630715575885014353769516660523017484563234971290723
def ruleV : ℕ := 20275203144482955023380608666166314335439238265516284239046683467457055220863582870084480338836467393512174814478369593916089978091431519950456053897570320095233040589192379065502026203071367922149132964696025400523882138683274879093668733037313697274690251160797056789949030110877339301316641

def rword (s : Fin 7) (t : Fin 10) (c0 c1 c2 c3 : ℕ) : ℕ :=
  ruleV >>> (ruleT >>> ((s.val * 810 + t.val * 81 + c0 + 3 * c1 + 9 * c2 + 27 * c3) * 5) % 2 ^ 5 * 54) % 2 ^ 54

def rfN (s : Fin 7) (t : Fin 10) (c0 c1 c2 c3 : ℕ) (f : ℕ) : ℕ := rword s t c0 c1 c2 c3 >>> (6 * f) % 2 ^ 6

def rf (s : Fin 7) (t : Fin 10) (c0 c1 c2 c3 : ℕ) (f : ℕ) : ℤ := (rfN s t c0 c1 c2 c3 f : ℤ) - 32

def rk (s : Fin 7) (t : Fin 10) (c0 c1 c2 c3 : ℕ) : ℕ := rfN s t c0 c1 c2 c3 0 - 32

def re (s : Fin 7) (t : Fin 10) (c0 c1 c2 c3 : ℕ) : ℕ := rfN s t c0 c1 c2 c3 1 - 32

def rsl (s : Fin 7) (t : Fin 10) (c0 c1 c2 c3 : ℕ) (i : ℕ) : Fin 4 := ⟨(rf s t c0 c1 c2 c3 (2 + i)).toNat % 4, Nat.mod_lt _ (by norm_num)⟩

def rm (s : Fin 7) (t : Fin 10) (c0 c1 c2 c3 : ℕ) (i : ℕ) : ℤ := rf s t c0 c1 c2 c3 (5 + i)

def rl0 (s : Fin 7) (t : Fin 10) (c0 c1 c2 c3 : ℕ) : ℤ := rf s t c0 c1 c2 c3 8

/-- The class of slot k in the pattern (c0, c1, c2, c3). -/
def cv (c0 c1 c2 c3 : ℕ) (k : Fin 4) : ℕ := if k.val = 0 then c0 else if k.val = 1 then c1 else if k.val = 2 then c2 else c3

/-- The slack of the slot k below t in x and y, and its constant: pot t - pot (nb t k) at (x, y, s)
is dA t k * x + dB t k * y + dC s t k. -/
def dA (t : Fin 10) (k : Fin 4) : ℤ := Ac t - Ac (nb t k)

def dB (t : Fin 10) (k : Fin 4) : ℤ := Bc t - Bc (nb t k)

def dC (s : Fin 7) (t : Fin 10) (k : Fin 4) : ℤ := Cc s t - Cc s (nb t k)

/-- Kind 0: the edge at position re descends from class s for this pattern. -/
def ok0 (s : Fin 7) (t : Fin 10) (c0 c1 c2 c3 : ℕ) : Bool :=
  Nat.blt (re s t c0 c1 c2 c3) 28 && Nat.beq (srcv (re s t c0 c1 c2 c3)) s.val && Nat.ble (dlvN (re s t c0 c1 c2 c3) t + 1) 8 &&
    Nat.ble (dlvN (re s t c0 c1 c2 c3) (nb t 0) + 1) (c0 + 8) && Nat.ble (dlvN (re s t c0 c1 c2 c3) (nb t 1) + 1) (c1 + 8) &&
    Nat.ble (dlvN (re s t c0 c1 c2 c3) (nb t 2) + 1) (c2 + 8) && Nat.ble (dlvN (re s t c0 c1 c2 c3) (nb t 3) + 1) (c3 + 8)

/-- Kind 1: the Farkas certificate over the slot facts and the bound is valid. -/
def ok1 (s : Fin 7) (t : Fin 10) (c0 c1 c2 c3 : ℕ) : Bool :=
    decide (0 ≤ rl0 s t c0 c1 c2 c3 ∧
      (rm s t c0 c1 c2 c3 0 < 0 → cv c0 c1 c2 c3 (rsl s t c0 c1 c2 c3 0) ≤ 1) ∧ (rm s t c0 c1 c2 c3 1 < 0 → cv c0 c1 c2 c3 (rsl s t c0 c1 c2 c3 1) ≤ 1) ∧
      (rm s t c0 c1 c2 c3 2 < 0 → cv c0 c1 c2 c3 (rsl s t c0 c1 c2 c3 2) ≤ 1) ∧
      rm s t c0 c1 c2 c3 0 * dA t (rsl s t c0 c1 c2 c3 0) + rm s t c0 c1 c2 c3 1 * dA t (rsl s t c0 c1 c2 c3 1) + rm s t c0 c1 c2 c3 2 * dA t (rsl s t c0 c1 c2 c3 2) +
        rl0 s t c0 c1 c2 c3 * Ac t = 0 ∧
      rm s t c0 c1 c2 c3 0 * dB t (rsl s t c0 c1 c2 c3 0) + rm s t c0 c1 c2 c3 1 * dB t (rsl s t c0 c1 c2 c3 1) + rm s t c0 c1 c2 c3 2 * dB t (rsl s t c0 c1 c2 c3 2) +
        rl0 s t c0 c1 c2 c3 * Bc t = 0 ∧
      0 < rm s t c0 c1 c2 c3 0 * ((cv c0 c1 c2 c3 (rsl s t c0 c1 c2 c3 0) : ℤ) - dC s t (rsl s t c0 c1 c2 c3 0)) +
        rm s t c0 c1 c2 c3 1 * ((cv c0 c1 c2 c3 (rsl s t c0 c1 c2 c3 1) : ℤ) - dC s t (rsl s t c0 c1 c2 c3 1)) +
        rm s t c0 c1 c2 c3 2 * ((cv c0 c1 c2 c3 (rsl s t c0 c1 c2 c3 2) : ℤ) - dC s t (rsl s t c0 c1 c2 c3 2)) + rl0 s t c0 c1 c2 c3 * (R0c s + 1 - Cc s t))

/-- Kind 2: the line of slot k1 has no lattice points. -/
def ok2 (s : Fin 7) (t : Fin 10) (c0 c1 c2 c3 : ℕ) : Bool :=
  decide (cv c0 c1 c2 c3 (rsl s t c0 c1 c2 c3 0) ≤ 1 ∧ rl0 s t c0 c1 c2 c3 ∣ dA t (rsl s t c0 c1 c2 c3 0) ∧ rl0 s t c0 c1 c2 c3 ∣ dB t (rsl s t c0 c1 c2 c3 0) ∧
    ¬ rl0 s t c0 c1 c2 c3 ∣ (cv c0 c1 c2 c3 (rsl s t c0 c1 c2 c3 0) : ℤ) - dC s t (rsl s t c0 c1 c2 c3 0))

def ruleOK (s : Fin 7) (t : Fin 10) (c0 c1 c2 c3 : ℕ) : Bool :=
  if rk s t c0 c1 c2 c3 = 0 then ok0 s t c0 c1 c2 c3 else if rk s t c0 c1 c2 c3 = 1 then ok1 s t c0 c1 c2 c3 else if rk s t c0 c1 c2 c3 = 2 then ok2 s t c0 c1 c2 c3 else false

/-- Every pattern that can occur has a valid rule. -/
def rulesOK : Bool :=
  (List.finRange 10).all fun t => (List.range 3).all fun c0 => (List.range 3).all fun c1 =>
    (List.range 3).all fun c2 => (List.range 3).all fun c3 =>
      !adm t c0 c1 c2 c3 || (List.finRange 7).all fun s => !repB s t || ruleOK s t c0 c1 c2 c3

/-- All the tables: the far and side certificates, the edge tables and the descent rules. -/
theorem tables_ok : farsOK = true ∧ sidesOK = true ∧ dlOK = true ∧ rulesOK = true := by
  decide +kernel

theorem far_ok (s : Fin 7) (t j : Fin 10) (hrep : repB s t = true) (hjt : j ≠ t) (hjn : ∀ k, j ≠ nb t k) :
    farXY t j = true ∧ farC s t j = true := by
  have h := tables_ok.1
  unfold farsOK at h
  simp only [List.all_eq_true, List.mem_finRange, forall_const] at h
  have hn : nonadj t j = true := by simp [nonadj, hjt, hjn]
  have h' := h t j
  rw [hn] at h'
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    forall_const] at h'
  have h2 := h'.2 s
  rw [hrep] at h2
  exact ⟨h'.1, by simpa using h2⟩

theorem side_ok (s : Fin 7) (t : Fin 10) (kl kr : Fin 4) (i : ℕ) (hrep : repB s t = true) (hsp : facetB t = true)
    (hi : (kl = 0 ∧ kr = 2 ∧ i = 0) ∨ (kl = 0 ∧ kr = 3 ∧ i = 1) ∨ (kl = 1 ∧ kr = 2 ∧ i = 2) ∨
      (kl = 1 ∧ kr = 3 ∧ i = 3))
    (hl : real t kl = true) (hr : real t kr = true) : sideXY t kl kr i = true ∧ sideC s t kl kr i = true := by
  have h := tables_ok.2.1
  unfold sidesOK at h
  simp only [List.all_eq_true, List.mem_finRange, forall_const] at h
  have h' := h t
  rw [hsp] at h'
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at h'
  have key : sideOK t kl kr i = true := by
    rcases hi with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact h'.1.1.1
    · exact h'.1.1.2
    · exact h'.1.2
    · exact h'.2
  unfold sideOK at key
  rw [hl, hr] at key
  simp only [Bool.and_self, Bool.not_true, Bool.false_or, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    forall_const] at key
  have h2 := key.2 s
  rw [hrep] at h2
  exact ⟨key.1, by simpa using h2⟩

theorem rule_ok (s : Fin 7) (t : Fin 10) (c0 c1 c2 c3 : ℕ) (hrep : repB s t = true) (h0 : c0 < 3) (h1 : c1 < 3) (h2 : c2 < 3) (h3 : c3 < 3)
    (ha : adm t c0 c1 c2 c3 = true) : ruleOK s t c0 c1 c2 c3 = true := by
  have h := tables_ok.2.2.2
  unfold rulesOK at h
  simp only [List.all_eq_true, List.mem_finRange, List.mem_range, forall_const] at h
  have h' := h t c0 h0 c1 h1 c2 h2 c3 h3
  rw [ha] at h'
  simp only [Bool.not_true, Bool.false_or, List.all_eq_true, List.mem_finRange, forall_const] at h'
  have h4 := h' s
  rw [hrep] at h4
  simpa using h4

theorem edge_at (p : ℕ) (hp : p < 28) :
    srcv p = (E.getD p (0, 0, 0, 0)).1.val ∧ ∀ j, dlv p j = dl (E.getD p (0, 0, 0, 0)) j := by
  have h := tables_ok.2.2.1
  unfold dlOK at h
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, List.mem_finRange,
    forall_const] at h
  exact h p hp

/-- Slot facts m * c ≤ m * slack for three slots and the bound R0c s + 1 ≤ pot t, with multipliers
whose x and y parts cancel and whose constants add up to a positive number, cannot hold together. -/
theorem farkas_slot (x y : ℤ) (s : Fin 7) (t : Fin 10) (k1 k2 k3 : Fin 4) (c1 c2 c3 m1 m2 m3 l0 : ℤ)
    (hl0 : 0 ≤ l0)
    (ha : m1 * dA t k1 + m2 * dA t k2 + m3 * dA t k3 + l0 * Ac t = 0)
    (hb : m1 * dB t k1 + m2 * dB t k2 + m3 * dB t k3 + l0 * Bc t = 0)
    (hc : 0 < m1 * (c1 - dC s t k1) + m2 * (c2 - dC s t k2) + m3 * (c3 - dC s t k3) + l0 * (R0c s + 1 - Cc s t))
    (h1 : m1 * c1 ≤ m1 * (pot (x, y, s) t - pot (x, y, s) (nb t k1)))
    (h2 : m2 * c2 ≤ m2 * (pot (x, y, s) t - pot (x, y, s) (nb t k2)))
    (h3 : m3 * c3 ≤ m3 * (pot (x, y, s) t - pot (x, y, s) (nb t k3)))
    (hF : R0c s < pot (x, y, s) t) : False := by
  have e0 := mul_le_mul_of_nonneg_left (show R0c s + 1 ≤ pot (x, y, s) t by omega) hl0
  have ha' : (m1 * dA t k1 + m2 * dA t k2 + m3 * dA t k3 + l0 * Ac t) * x = 0 := by rw [ha, zero_mul]
  have hb' : (m1 * dB t k1 + m2 * dB t k2 + m3 * dB t k3 + l0 * Bc t) * y = 0 := by rw [hb, zero_mul]
  simp only [pot, dA, dB, dC] at h1 h2 h3 e0 ha' hb' hc
  linarith

theorem dvd_contra (x y : ℤ) (a b c g : ℤ) (ha : g ∣ a) (hb : g ∣ b) (hc : ¬ g ∣ c) (e : a * x + b * y = c) :
    False :=
  hc (e ▸ dvd_add (dvd_mul_of_dvd_left ha x) (dvd_mul_of_dvd_left hb y))

/-- Beyond F = R0c s every vertex of class s has a neighbor where F is one less. -/
theorem far_step (s : Fin 7) (t : Fin 10) (x y : ℤ) (h : F (x, y, s) = pot (x, y, s) t)
    (hF : R0c s < F (x, y, s)) (hrep : repB s t = true) : ∃ w, G.Adj (x, y, s) w ∧ F w + 1 = F (x, y, s) := by
  have p : ∀ k, 0 ≤ pot (x, y, s) t - pot (x, y, s) (nb t k) := fun k => by
    have := le_F (x, y, s) (nb t k)
    omega
  obtain ⟨c, hc⟩ : ∃ c : Fin 4 → ℕ, ∀ k, c k = (scl (pot (x, y, s) t - pot (x, y, s) (nb t k))).val :=
    ⟨_, fun _ => rfl⟩
  have c3 : ∀ k, c k < 3 := fun k => by
    rw [hc k]
    exact (scl _).isLt
  have q : ∀ k, (c k : ℤ) ≤ pot (x, y, s) t - pot (x, y, s) (nb t k) := fun k => by
    rw [hc k]
    exact scl_le _ (p k)
  have e : ∀ k, c k ≤ 1 → pot (x, y, s) t - pot (x, y, s) (nb t k) = c k := fun k hk => by
    rw [hc k] at hk ⊢
    exact scl_eq _ (p k) hk
  have hs : ∀ (m : ℤ) k, (m < 0 → c k ≤ 1) →
      m * (c k : ℤ) ≤ m * (pot (x, y, s) t - pot (x, y, s) (nb t k)) := fun m k hk => by
    by_cases hm : m < 0
    · exact le_of_eq (by rw [e k (hk hm)])
    · exact mul_le_mul_of_nonneg_left (q k) (by omega)
  have hcv : ∀ k, cv (c 0) (c 1) (c 2) (c 3) k = c k := by
    intro k
    fin_cases k <;> rfl
  have hpad : padOK t (c 0) (c 1) (c 2) (c 3) = true := by
    have hk : ∀ k, real t k = true ∨ c k = 0 := fun k => by
      by_cases hr : real t k = true
      · exact Or.inl hr
      right
      simp only [real, decide_eq_true_eq, not_not] at hr
      rw [hc k, hr, sub_self]
      rfl
    simp only [padOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨hk 0, hk 1⟩, hk 2⟩, hk 3⟩
  have hadm : adm t (c 0) (c 1) (c 2) (c 3) = true := by
    unfold adm
    rw [hpad, Bool.true_and]
    cases hsp : facetB t
    · rfl
    cases hl : closeL t (c 0) (c 1)
    · rfl
    cases hr : closeR t (c 2) (c 3)
    · rfl
    exfalso
    simp only [closeL, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hl
    simp only [closeR, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hr
    rcases hl with ⟨hl, hl1⟩ | ⟨hl, hl1⟩ <;> rcases hr with ⟨hr, hr1⟩ | ⟨hr, hr1⟩
    · obtain ⟨hxy, hc0⟩ := side_ok s t 0 2 0 hrep hsp (Or.inl ⟨rfl, rfl, rfl⟩) hl hr
      exact side s t 0 2 0 hxy hc0 x y (by have := e 0 hl1; omega) (by have := e 2 hr1; omega) h hF
    · obtain ⟨hxy, hc0⟩ := side_ok s t 0 3 1 hrep hsp (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) hl hr
      exact side s t 0 3 1 hxy hc0 x y (by have := e 0 hl1; omega) (by have := e 3 hr1; omega) h hF
    · obtain ⟨hxy, hc0⟩ := side_ok s t 1 2 2 hrep hsp (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) hl hr
      exact side s t 1 2 2 hxy hc0 x y (by have := e 1 hl1; omega) (by have := e 2 hr1; omega) h hF
    · obtain ⟨hxy, hc0⟩ := side_ok s t 1 3 3 hrep hsp (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))) hl hr
      exact side s t 1 3 3 hxy hc0 x y (by have := e 1 hl1; omega) (by have := e 3 hr1; omega) h hF
  have hv := rule_ok s t (c 0) (c 1) (c 2) (c 3) hrep (c3 0) (c3 1) (c3 2) (c3 3) hadm
  unfold ruleOK at hv
  split_ifs at hv with k0 k1 k2
  · -- an edge that descends
    simp only [ok0, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, Nat.ble_eq, and_assoc] at hv
    obtain ⟨hlen, hsrc, hdiN, hd0, hd1, hd2, hd3⟩ := hv
    have hdi : dlv (re s t (c 0) (c 1) (c 2) (c 3)) t ≤ -1 := by
      unfold dlv
      omega
    have hd' : ∀ k, dlvN (re s t (c 0) (c 1) (c 2) (c 3)) (nb t k) + 1 ≤ c k + 8 := by
      intro k
      fin_cases k
      exacts [hd0, hd1, hd2, hd3]
    have hdk : ∀ k, dlv (re s t (c 0) (c 1) (c 2) (c 3)) (nb t k) ≤ (c k : ℤ) - 1 := fun k => by
      have := hd' k
      unfold dlv
      omega
    obtain ⟨hs0, hdl⟩ := edge_at _ hlen
    have hmem : E.getD (re s t (c 0) (c 1) (c 2) (c 3)) (0, 0, 0, 0) ∈ E := by
      rw [List.getD_eq_getElem _ _ hlen]
      exact List.getElem_mem hlen
    rw [hdl] at hdi
    simp only [hdl] at hdk
    rw [hs0] at hsrc
    generalize E.getD (re s t (c 0) (c 1) (c 2) (c 3)) (0, 0, 0, 0) = e at hmem hsrc hdi hdk
    have hs' : e.1 = s := Fin.ext hsrc
    have ha := adj_of_mem e hmem x y
    rw [hs'] at ha
    refine ⟨_, ha, step_down _ _ ha (fun j => ?_)⟩
    have hsh := shift x y e j
    rw [hs'] at hsh
    rw [hsh]
    have hst := (E_step e hmem j).1
    have hj := le_F (x, y, s) j
    by_cases hjt : j = t
    · subst hjt
      omega
    by_cases hjn : ∃ k, j = nb t k
    · obtain ⟨k, rfl⟩ := hjn
      have := hdk k
      have := q k
      omega
    push Not at hjn
    have hf := far_ok s t j hrep hjt hjn
    have := far s t j hf.1 hf.2 x y h hF
    omega
  · -- a Farkas certificate over the slot facts and the bound
    simp only [ok1, decide_eq_true_eq, hcv] at hv
    obtain ⟨hl0, hn1, hn2, hn3, ha, hb, hcc⟩ := hv
    exact (farkas_slot x y s t _ _ _ _ _ _ _ _ _ _ hl0 ha hb hcc (hs _ _ hn1) (hs _ _ hn2) (hs _ _ hn3)
      (h ▸ hF)).elim
  · -- a line without lattice points
    simp only [ok2, decide_eq_true_eq, hcv] at hv
    obtain ⟨hc1, ha, hb, hcc⟩ := hv
    have e1 := e _ hc1
    simp only [pot] at e1
    exact (dvd_contra x y _ _ _ _ ha hb hcc (by simp only [dA, dB, dC]; linear_combination e1)).elim

theorem far_step' (v : V) (t : Fin 10) (h : F v = pot v t) (hF : R0c v.2.2 < F v) (hrep : repB v.2.2 t = true) :
    ∃ w, G.Adj v w ∧ F w + 1 = F v := by
  obtain ⟨x, y, s⟩ := v
  exact far_step s t x y h hF hrep

/-- The symmetry maps the edge table onto itself, is an involution, permutes the potentials with F
invariant, keeps R0c, fixes v0, and every pair and class has its checked representative. -/
theorem sym_ok : (∀ e ∈ E, (piS e.1, piS e.2.1, (-1) * e.2.2.1 + 0 * e.2.2.2 + tauX e.2.1 - tauX e.1,
      0 * e.2.2.1 + (-1) * e.2.2.2 + tauY e.2.1 - tauY e.1) ∈ E) ∧
    (∀ s, piS (piS s) = s ∧ (-1) * tauX s + 0 * tauY s + tauX (piS s) = 0 ∧
      0 * tauX s + (-1) * tauY s + tauY (piS s) = 0 ∧ R0c (piS s) = R0c s ∧
      (repC s = true ∨ repC (piS s) = true)) ∧
    (∀ t, rhoP (rhoP t) = t ∧ Ac (rhoP t) * (-1) + Bc (rhoP t) * 0 = Ac t ∧
      Ac (rhoP t) * 0 + Bc (rhoP t) * (-1) = Bc t) ∧
    (∀ s t, Ac (rhoP t) * tauX s + Bc (rhoP t) * tauY s + Cc (piS s) (rhoP t) = Cc s t ∧
      (repB s t = true ∨ repB (piS s) (rhoP t) = true)) ∧
    sig v0 = v0 := by
  decide +kernel

theorem sig_sig (v : V) : sig (sig v) = v := by
  obtain ⟨x, y, s⟩ := v
  obtain ⟨h1, h2, h3, -, -⟩ := sym_ok.2.1 s
  simp only [sig, Prod.mk.injEq]
  exact ⟨by linear_combination h2, by linear_combination h3, h1⟩

theorem sig_inj {u w : V} (h : sig u = sig w) : u = w := by
  rw [← sig_sig u, ← sig_sig w, h]

theorem sig_adj (u w : V) (h : G.Adj u w) : G.Adj (sig u) (sig w) := by
  rw [G, SimpleGraph.fromRel_adj] at h ⊢
  obtain ⟨hne, h | h⟩ := h
  · refine ⟨fun e => hne (sig_inj e), Or.inl ?_⟩
    obtain ⟨e, he, h1, h2, h3, h4⟩ := h
    obtain ⟨x, y, s⟩ := u
    obtain ⟨x', y', s'⟩ := w
    simp only at h1 h2 h3 h4
    subst h1 h2 h3 h4
    exact ⟨_, sym_ok.1 e he, rfl, rfl, by simp only [sig]; ring, by simp only [sig]; ring⟩
  · refine ⟨fun e => hne (sig_inj e), Or.inr ?_⟩
    obtain ⟨e, he, h1, h2, h3, h4⟩ := h
    obtain ⟨x, y, s⟩ := w
    obtain ⟨x', y', s'⟩ := u
    simp only at h1 h2 h3 h4
    subst h1 h2 h3 h4
    exact ⟨_, sym_ok.1 e he, rfl, rfl, by simp only [sig]; ring, by simp only [sig]; ring⟩

theorem sig_pot (v : V) (t : Fin 10) : pot (sig v) (rhoP t) = pot v t := by
  obtain ⟨x, y, s⟩ := v
  obtain ⟨-, ha, hb⟩ := sym_ok.2.2.1 t
  obtain ⟨hc, -⟩ := sym_ok.2.2.2.1 s t
  simp only [pot, sig]
  linear_combination x * ha + y * hb + hc

theorem sig_F (v : V) : F (sig v) = F v := by
  apply le_antisymm
  · apply F_le_all
    intro t
    have h := sig_pot v (rhoP t)
    rw [(sym_ok.2.2.1 t).1] at h
    rw [h]
    exact le_F v (rhoP t)
  · apply F_le_all
    intro t
    rw [← sig_pot v t]
    exact le_F (sig v) (rhoP t)

theorem far_desc (v : V) (hF : R0c v.2.2 < F v) : ∃ w, G.Adj v w ∧ F w + 1 = F v := by
  obtain ⟨x, y, s⟩ := v
  obtain ⟨t, ht⟩ := exists_F (x, y, s)
  rcases (sym_ok.2.2.2.1 s t).2 with hr | hr
  · exact far_step s t x y ht hF hr
  · obtain ⟨w, hw, he⟩ := far_step' (sig (x, y, s)) (rhoP t) (by rw [sig_F, sig_pot]; exact ht)
      (by rw [sig_F]; show R0c (piS s) < F (x, y, s); rw [(sym_ok.2.1 s).2.2.2.1]; exact hF) hr
    refine ⟨sig w, ?_, ?_⟩
    · have := sig_adj _ _ hw
      rwa [sig_sig] at this
    · rw [sig_F]
      rw [sig_F] at he
      exact he

/-- Three bounds pot a_k ≤ t and one linear fact px x + py y + q ≤ 0 at (x, y, s), with
multipliers whose x and y parts cancel and whose constants add up to a positive number, cannot
hold together. -/
theorem farkas_ub (x y : ℤ) (s : Fin 7) (a1 a2 a3 : Fin 10) (t l1 l2 l3 px py q lq : ℤ)
    (hc : 0 ≤ l1 ∧ 0 ≤ l2 ∧ 0 ≤ l3 ∧ 0 ≤ lq ∧
      l1 * Ac a1 + l2 * Ac a2 + l3 * Ac a3 + lq * px = 0 ∧
      l1 * Bc a1 + l2 * Bc a2 + l3 * Bc a3 + lq * py = 0 ∧
      0 < l1 * (Cc s a1 - t) + l2 * (Cc s a2 - t) + l3 * (Cc s a3 - t) + lq * q)
    (h1 : pot (x, y, s) a1 ≤ t) (h2 : pot (x, y, s) a2 ≤ t) (h3 : pot (x, y, s) a3 ≤ t)
    (h4 : px * x + py * y + q ≤ 0) : False := by
  obtain ⟨hl1, hl2, hl3, hlq, hx, hy, hk⟩ := hc
  have e1 := mul_le_mul_of_nonneg_left h1 hl1
  have e2 := mul_le_mul_of_nonneg_left h2 hl2
  have e3 := mul_le_mul_of_nonneg_left h3 hl3
  have e4 := mul_le_mul_of_nonneg_left h4 hlq
  have hx' : (l1 * Ac a1 + l2 * Ac a2 + l3 * Ac a3 + lq * px) * x = 0 := by rw [hx, zero_mul]
  have hy' : (l1 * Bc a1 + l2 * Bc a2 + l3 * Bc a3 + lq * py) * y = 0 := by rw [hy, zero_mul]
  simp only [pot] at e1 e2 e3
  nlinarith [e1, e2, e3, e4, hx', hy', hk]

/-- The near box of class s: the cells |x| ≤ BXn s, |y| ≤ BYn s hold its vertices with F ≤ R0c s. -/
def BXn (s : Fin 7) : ℕ := tgetN 936277 3 s.val

def BYn (s : Fin 7) : ℕ := tgetN 603275 3 s.val

theorem nb_c0 : ∀ s : Fin 7, 0 < 1 * (Cc s 9 - (R0c s)) + 0 * (Cc s 0 - (R0c s)) + 0 * (Cc s 0 - (R0c s)) + 2 * ((BXn s : ℤ) + 1) := by
  decide +kernel

theorem sb_c0 : ∀ s : Fin 7, 0 < 1 * (Cc s 9 - (2)) + 0 * (Cc s 0 - (2)) + 0 * (Cc s 0 - (2)) + 2 * (2) := by
  decide +kernel

theorem nb_c1 : ∀ s : Fin 7, 0 < 1 * (Cc s 4 - (R0c s)) + 0 * (Cc s 0 - (R0c s)) + 0 * (Cc s 0 - (R0c s)) + 2 * ((BXn s : ℤ) + 1) := by
  decide +kernel

theorem sb_c1 : ∀ s : Fin 7, 0 < 1 * (Cc s 4 - (2)) + 0 * (Cc s 0 - (2)) + 0 * (Cc s 0 - (2)) + 2 * (2) := by
  decide +kernel

theorem nb_c2 : ∀ s : Fin 7, 0 < 2 * (Cc s 1 - (R0c s)) + 1 * (Cc s 3 - (R0c s)) + 0 * (Cc s 0 - (R0c s)) + 11 * ((BYn s : ℤ) + 1) := by
  decide +kernel

theorem sb_c2 : ∀ s : Fin 7, 0 < 2 * (Cc s 3 - (2)) + 2 * (Cc s 9 - (2)) + 0 * (Cc s 0 - (2)) + 6 * (2) := by
  decide +kernel

theorem nb_c3 : ∀ s : Fin 7, 0 < 2 * (Cc s 6 - (R0c s)) + 1 * (Cc s 8 - (R0c s)) + 0 * (Cc s 0 - (R0c s)) + 11 * ((BYn s : ℤ) + 1) := by
  decide +kernel

theorem sb_c3 : ∀ s : Fin 7, 0 < 2 * (Cc s 6 - (2)) + 1 * (Cc s 9 - (2)) + 0 * (Cc s 0 - (2)) + 8 * (2) := by
  decide +kernel

theorem nn_c : ∀ s : Fin 7, 0 < 2 * (Cc s 4 - (-1)) + 2 * (Cc s 9 - (-1)) + 0 * (Cc s 0 - (-1)) + 0 * (0) := by
  decide +kernel

/-- Every vertex of class s with F at most R0c s lies in the near box of class s. -/
theorem near_box (x y : ℤ) (s : Fin 7) (hF : F (x, y, s) ≤ R0c s) :
    -(BXn s : ℤ) ≤ x ∧ x ≤ BXn s ∧ -(BYn s : ℤ) ≤ y ∧ y ≤ BYn s := by
  have u := fun k => (le_F (x, y, s) k).trans hF
  refine ⟨?_, ?_, ?_, ?_⟩ <;> by_contra hc
  · exact farkas_ub x y s 9 0 0 (R0c s) 1 0 0 (1) (0) ((BXn s : ℤ) + 1) 2 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, nb_c0 s⟩ (u _) (u _) (u _) (by omega)
  · exact farkas_ub x y s 4 0 0 (R0c s) 1 0 0 (-1) (0) ((BXn s : ℤ) + 1) 2 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, nb_c1 s⟩ (u _) (u _) (u _) (by omega)
  · exact farkas_ub x y s 1 3 0 (R0c s) 2 1 0 (0) (1) ((BYn s : ℤ) + 1) 11 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, nb_c2 s⟩ (u _) (u _) (u _) (by omega)
  · exact farkas_ub x y s 6 8 0 (R0c s) 2 1 0 (0) (-1) ((BYn s : ℤ) + 1) 11 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, nb_c3 s⟩ (u _) (u _) (u _) (by omega)

/-- Every vertex with F at most 2 lies in the cells |x| ≤ 1, |y| ≤ 1. -/
theorem small_box (x y : ℤ) (s : Fin 7) (hF : F (x, y, s) ≤ 2) :
    -1 ≤ x ∧ x ≤ 1 ∧ -1 ≤ y ∧ y ≤ 1 := by
  have u := fun k => (le_F (x, y, s) k).trans hF
  refine ⟨?_, ?_, ?_, ?_⟩ <;> by_contra hc
  · exact farkas_ub x y s 9 0 0 (2) 1 0 0 (1) (0) (2) 2 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, sb_c0 s⟩ (u _) (u _) (u _) (by omega)
  · exact farkas_ub x y s 4 0 0 (2) 1 0 0 (-1) (0) (2) 2 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, sb_c1 s⟩ (u _) (u _) (u _) (by omega)
  · exact farkas_ub x y s 3 9 0 (2) 2 2 0 (0) (1) (2) 6 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, sb_c2 s⟩ (u _) (u _) (u _) (by omega)
  · exact farkas_ub x y s 6 9 0 (2) 2 1 0 (0) (-1) (2) 8 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, sb_c3 s⟩ (u _) (u _) (u _) (by omega)

theorem F_nonneg (v : V) : 0 ≤ F v := by
  obtain ⟨x, y, s⟩ := v
  by_contra hc
  have u := fun k => (le_F (x, y, s) k).trans (show F (x, y, s) ≤ -1 by omega)
  exact farkas_ub x y s 4 9 0 (-1) 2 2 0 (0) (0) (0) 0 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, nn_c s⟩ (u _) (u _) (u _) (by norm_num)

/-- The vertices near v0 where the graph distance is not the largest potential, with the distance. -/
def O : List (V × ℤ) :=
  [((0, 0, 1), 0)]

/-- The distance formula: the value listed in O, and the largest potential off O. -/
def fv (v : V) : ℤ :=
  if 0 ≤ v.1 ∧ v.1 ≤ 0 ∧ 0 ≤ v.2.1 ∧ v.2.1 ≤ 0 then
    ((O.find? fun o => decide (o.1 = v)).map Prod.snd).getD (F v)
  else F v

theorem fv_of (v : V) (h : ∀ o ∈ O, o.1 ≠ v) : fv v = F v := by
  have hn : O.find? (fun o => decide (o.1 = v)) = none := by
    rw [List.find?_eq_none]
    intro o ho
    simpa using h o ho
  unfold fv
  split_ifs
  · simp [hn]
  · rfl

/-- The vertices of O have F and fv below 2 and fv nonnegative, and fv changes by at most one
along the edges at the vertices of O. -/
theorem O_ok : ∀ o ∈ O, F o.1 < 2 ∧ 0 ≤ fv o.1 ∧ fv o.1 < 2 ∧ ∀ e ∈ E,
    (e.1 = o.1.2.2 → fv (o.1.1 + e.2.2.1, o.1.2.1 + e.2.2.2, e.2.1) ≤ fv o.1 + 1 ∧
      fv o.1 ≤ fv (o.1.1 + e.2.2.1, o.1.2.1 + e.2.2.2, e.2.1) + 1) ∧
    (e.2.1 = o.1.2.2 → fv (o.1.1 - e.2.2.1, o.1.2.1 - e.2.2.2, e.1) ≤ fv o.1 + 1 ∧
      fv o.1 ≤ fv (o.1.1 - e.2.2.1, o.1.2.1 - e.2.2.2, e.1) + 1) := by
  decide +kernel

theorem adj_cases (u w : V) (h : G.Adj u w) : ∃ e ∈ E,
    (e.1 = u.2.2 ∧ w = (u.1 + e.2.2.1, u.2.1 + e.2.2.2, e.2.1)) ∨
    (e.2.1 = u.2.2 ∧ w = (u.1 - e.2.2.1, u.2.1 - e.2.2.2, e.1)) := by
  rw [G, SimpleGraph.fromRel_adj] at h
  obtain ⟨x, y, s⟩ := u
  obtain ⟨x', y', s'⟩ := w
  obtain ⟨-, ⟨e, he, h1, h2, h3, h4⟩ | ⟨e, he, h1, h2, h3, h4⟩⟩ := h
  · simp only at h1 h2 h3 h4
    exact ⟨e, he, Or.inl ⟨h1.symm, by rw [h2, h3, h4]⟩⟩
  · simp only at h1 h2 h3 h4
    refine ⟨e, he, Or.inr ⟨h2.symm, ?_⟩⟩
    rw [h1, h3, h4]
    simp

theorem lip_fv (u w : V) (h : G.Adj u w) : fv w ≤ fv u + 1 := by
  by_cases hu : ∃ o ∈ O, o.1 = u
  · obtain ⟨o, ho, rfl⟩ := hu
    obtain ⟨-, -, -, hO⟩ := O_ok o ho
    obtain ⟨e, he, ⟨h1, rfl⟩ | ⟨h1, rfl⟩⟩ := adj_cases o.1 w h
    · exact ((hO e he).1 h1).1
    · exact ((hO e he).2 h1).1
  by_cases hw : ∃ o ∈ O, o.1 = w
  · obtain ⟨o, ho, rfl⟩ := hw
    obtain ⟨-, -, -, hO⟩ := O_ok o ho
    obtain ⟨e, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := adj_cases o.1 u h.symm
    · rw [h2]
      exact ((hO e he).1 h1).2
    · rw [h2]
      exact ((hO e he).2 h1).2
  push Not at hu hw
  rw [fv_of u hu, fv_of w hw]
  exact lip u w h

theorem fv_nonneg (v : V) : 0 ≤ fv v := by
  by_cases hv : ∃ o ∈ O, o.1 = v
  · obtain ⟨o, ho, rfl⟩ := hv
    exact (O_ok o ho).2.1
  push Not at hv
  rw [fv_of v hv]
  exact F_nonneg v

theorem R0c_ge : ∀ s, 2 ≤ R0c s := by
  decide +kernel

/-- For each class s and each cell of its near box with F at most R0c s, other than v0, the position
in E of an edge along which fv decreases. -/
def nearT (s : ℕ) : ℕ :=
  match s with
  | 0 => 2404907604832584499278768217967229940215296095495093197553730566830320530471834894076243414884313444307022381056
  | 1 => 221584108858699284608
  | 2 => 16674077248723341242170406582014634593835745855042008692257107472234890831855616
  | 3 => 0
  | 4 => 0
  | 5 => 1087678544804693772825861872812767718945806717727177671098868170752
  | 6 => 0
  | _ => 0

def nearE (s : Fin 7) (a b : ℕ) : ℕ := tgetN (nearT s.val) 5 (a * (2 * BYn s + 1) + b)

def nearOK : Bool :=
  (List.finRange 7).all fun s => !repC s ||
    (List.range (2 * BXn s + 1)).all fun a => (List.range (2 * BYn s + 1)).all fun b =>
    decide (R0c s < F ((a : ℤ) - BXn s, (b : ℤ) - BYn s, s)) ||
      decide (((a : ℤ) - BXn s, (b : ℤ) - BYn s, s) = v0) ||
      decide (nearE s a b < 28 ∧ (E.getD (nearE s a b) (0, 0, 0, 0)).1 = s ∧
        fv ((a : ℤ) - BXn s + (E.getD (nearE s a b) (0, 0, 0, 0)).2.2.1,
          (b : ℤ) - BYn s + (E.getD (nearE s a b) (0, 0, 0, 0)).2.2.2, (E.getD (nearE s a b) (0, 0, 0, 0)).2.1) + 1 =
          fv ((a : ℤ) - BXn s, (b : ℤ) - BYn s, s))

theorem nearOK_eq : nearOK = true := by
  decide +kernel

/-- Every vertex of a checked class s with F at most R0c s, other than v0, has a neighbor where fv is
one less. -/
theorem near_desc_rep (v : V) (hF : F v ≤ R0c v.2.2) (hv : v ≠ v0) (hrep : repC v.2.2 = true) :
    ∃ w, G.Adj v w ∧ fv w + 1 = fv v := by
  obtain ⟨x, y, s⟩ := v
  change F (x, y, s) ≤ R0c s at hF
  change repC s = true at hrep
  obtain ⟨hx1, hx2, hy1, hy2⟩ := near_box x y s hF
  have h := nearOK_eq
  unfold nearOK at h
  simp only [List.all_eq_true, List.mem_finRange, forall_const] at h
  have h1 := h s
  rw [hrep] at h1
  simp only [Bool.not_true, Bool.false_or, List.all_eq_true, List.mem_range] at h1
  have h' := h1 (x + BXn s).toNat (by omega) (y + BYn s).toNat (by omega)
  have ex : (((x + BXn s).toNat : ℕ) : ℤ) - BXn s = x := by omega
  have ey : (((y + BYn s).toNat : ℕ) : ℤ) - BYn s = y := by omega
  rw [ex, ey] at h'
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h'
  rcases h' with (h1 | h1) | ⟨hlt, hs, hfe⟩
  · omega
  · exact absurd h1 hv
  · have hmem : E.getD (nearE s (x + BXn s).toNat (y + BYn s).toNat) (0, 0, 0, 0) ∈ E := by
      rw [List.getD_eq_getElem _ _ hlt]
      exact List.getElem_mem hlt
    generalize E.getD (nearE s (x + BXn s).toNat (y + BYn s).toNat) (0, 0, 0, 0) = e at hmem hs hfe
    subst hs
    exact ⟨_, adj_of_mem e hmem x y, hfe⟩

theorem sym_O : ∀ o ∈ O, (∃ o' ∈ O, o'.1 = sig o.1) ∧ fv (sig o.1) = fv o.1 := by
  decide +kernel

theorem sig_fv (v : V) : fv (sig v) = fv v := by
  by_cases hv : ∃ o ∈ O, o.1 = v
  · obtain ⟨o, ho, rfl⟩ := hv
    exact (sym_O o ho).2
  push Not at hv
  have hs : ∀ o ∈ O, o.1 ≠ sig v := by
    intro o ho he
    obtain ⟨o', ho', he'⟩ := (sym_O o ho).1
    apply hv o' ho'
    rw [he', he, sig_sig]
  rw [fv_of _ hs, fv_of _ hv, sig_F]

theorem near_desc (v : V) (hF : F v ≤ R0c v.2.2) (hv : v ≠ v0) : ∃ w, G.Adj v w ∧ fv w + 1 = fv v := by
  rcases (sym_ok.2.1 v.2.2).2.2.2.2 with hr | hr
  · exact near_desc_rep v hF hv hr
  · have hu : F (sig v) ≤ R0c (sig v).2.2 := by
      rw [sig_F]
      show F v ≤ R0c (piS v.2.2)
      rw [(sym_ok.2.1 v.2.2).2.2.2.1]
      exact hF
    have huv : sig v ≠ v0 := fun h => hv (by rw [← sig_sig v, h, sym_ok.2.2.2.2])
    obtain ⟨w, hw, he⟩ := near_desc_rep (sig v) hu huv hr
    refine ⟨sig w, ?_, ?_⟩
    · have := sig_adj _ _ hw
      rwa [sig_sig] at this
    · rw [sig_fv]
      rw [sig_fv] at he
      exact he

theorem desc (v : V) (hv : v ≠ v0) : ∃ w, G.Adj v w ∧ fv w + 1 = fv v := by
  by_cases hF : F v ≤ R0c v.2.2
  · exact near_desc v hF hv
  have hge := R0c_ge v.2.2
  have hvO : ∀ o ∈ O, o.1 ≠ v := fun o ho he => by
    have := (O_ok o ho).1
    rw [he] at this
    omega
  obtain ⟨w, hw, he⟩ := far_desc v (by omega)
  have hwO : ∀ o ∈ O, o.1 ≠ w := fun o ho hw' => by
    have := (O_ok o ho).1
    rw [hw'] at this
    omega
  exact ⟨w, hw, by rw [fv_of v hvO, fv_of w hwO]; exact he⟩

theorem dist_eq_of_potential {W : Type*} (H : SimpleGraph W) (w0 : W) (f : W → ℕ)
    (h0 : f w0 = 0) (hlip : ∀ u w, H.Adj u w → f w ≤ f u + 1)
    (hdesc : ∀ v, v ≠ w0 → ∃ w, H.Adj v w ∧ f w + 1 = f v) (v : W) :
    H.dist w0 v = f v := by
  have up : ∀ n, ∀ v, f v = n → ∃ p : H.Walk w0 v, p.length = n := by
    intro n
    induction n with
    | zero =>
      intro v hv
      by_cases hv0 : v = w0
      · subst hv0
        exact ⟨SimpleGraph.Walk.nil, rfl⟩
      · obtain ⟨w, -, hw⟩ := hdesc v hv0
        omega
    | succ n ih =>
      intro v hv
      have hv0 : v ≠ w0 := by
        rintro rfl
        omega
      obtain ⟨w, hvw, hw⟩ := hdesc v hv0
      obtain ⟨p, hp⟩ := ih w (by omega)
      exact ⟨p.concat hvw.symm, by rw [SimpleGraph.Walk.length_concat, hp]⟩
  have low : ∀ (u : W) (p : H.Walk u v), f v ≤ f u + p.length := by
    intro u p
    induction p with
    | nil => simp
    | cons h p ih =>
      rw [SimpleGraph.Walk.length_cons]
      have := hlip _ _ h
      omega
  obtain ⟨p, hp⟩ := up (f v) v rfl
  apply le_antisymm
  · exact (H.dist_le p).trans hp.le
  · obtain ⟨q, hq⟩ := SimpleGraph.Reachable.exists_walk_length_eq_dist (G := H) ⟨p⟩
    have := low w0 q
    omega

/-- The graph distance from v0 is fv: the value listed in O, and the largest potential off O. -/
theorem dist_eq (v : V) : G.dist v0 v = (fv v).toNat := by
  apply dist_eq_of_potential G v0 (fun v => (fv v).toNat)
  · show (fv v0).toNat = 0
    decide +kernel
  · intro u w h
    have := lip_fv u w h
    have := fv_nonneg w
    have := fv_nonneg u
    show (fv w).toNat ≤ (fv u).toNat + 1
    omega
  · intro v hv
    obtain ⟨w, hw, he⟩ := desc v hv
    refine ⟨w, hw, ?_⟩
    have := fv_nonneg w
    show (fv w).toNat + 1 = (fv v).toNat
    omega

/-- Off the list O the graph distance from v0 is the largest potential. -/
theorem dist_eq_F (v : V) (hv : ∀ o ∈ O, o.1 ≠ v) : G.dist v0 v = (F v).toNat := by
  rw [dist_eq v, fv_of v hv]

/-- From n = 2 on, the coordination sequence counts the level set F = n. -/
theorem a_eq_F (n : ℕ) (hn : 2 ≤ n) : a n = Set.ncard {v : V | (F v).toNat = n} := by
  unfold a
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq]
  rw [dist_eq v]
  by_cases hv : ∃ o ∈ O, o.1 = v
  · obtain ⟨o, ho, rfl⟩ := hv
    obtain ⟨h1, h2, h3, -⟩ := O_ok o ho
    omega
  push Not at hv
  rw [fv_of v hv]

/-- The cells |x| ≤ 1, |y| ≤ 1, every class. -/
def boxF : Finset V :=
  (Finset.range 3 ×ˢ Finset.range 3 ×ˢ (Finset.univ : Finset (Fin 7))).map
    ⟨fun p => ((p.1 : ℤ) - 1, (p.2.1 : ℤ) - 1, p.2.2), fun a b h => by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (by omega) (Prod.ext (by omega) h.2.2)⟩

theorem mem_boxF (v : V) (h : (fv v).toNat ≤ 2) : v ∈ boxF := by
  obtain ⟨x, y, s⟩ := v
  have hb : F (x, y, s) ≤ 2 := by
    by_cases hv : ∃ o ∈ O, o.1 = (x, y, s)
    · obtain ⟨o, ho, he⟩ := hv
      have := (O_ok o ho).1
      rw [he] at this
      omega
    push Not at hv
    rw [fv_of _ hv] at h
    have := F_nonneg (x, y, s)
    omega
  obtain ⟨h1, h2, h3, h4⟩ := small_box x y s hb
  rw [boxF, Finset.mem_map]
  refine ⟨((x + 1).toNat, (y + 1).toNat, s), ?_, ?_⟩
  · simp only [Finset.mem_product, Finset.mem_range, Finset.mem_univ, and_true]
    omega
  · show ((((x + 1).toNat : ℕ) : ℤ) - 1, (((y + 1).toNat : ℕ) : ℤ) - 1, s) = (x, y, s)
    rw [Prod.mk.injEq, Prod.mk.injEq]
    exact ⟨by omega, by omega, rfl⟩

/-- Up to n = 2, a n counts the cells of the box where fv = n. -/
theorem a_small (n : ℕ) (hn : n ≤ 2) : a n = (boxF.filter fun v => (fv v).toNat = n).card := by
  unfold a
  rw [← Set.ncard_coe_finset]
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq, Finset.coe_filter]
  rw [dist_eq v]
  constructor
  · intro h
    exact ⟨mem_boxF v (by omega), h⟩
  · rintro ⟨-, h⟩
    exact h

/-- The coordination sequence below n = 2. -/
theorem small_vals : (List.range 2).map a = [1, 4] := by
  rw [List.map_congr_left (fun n hn => a_small n (by rw [List.mem_range] at hn; omega))]
  decide +kernel


/-! ## Counting the spheres

The sphere F = n splits into pieces: class s and the first facet i attaining the maximum. The
gradient of facet i is gc i times the primitive vector (Ap i, Bp i), so the points of class s with
pot_i = n lie on the line Ap i x + Bp i y = c with c = lev s i n, and only when gc i divides
n - Cc s i. That line is par s i c u = (al i c + Bp i u, be i c - Ap i u), and potential j is
ka i j c + Dm i j u + Cc s j there (`pot_par`). The previous facet bounds u from above, the next one
from below, and for n ≥ 4 the other facets lie below by Farkas certificates (`cf1` .. `cf0`: the
gradient part is checked once by `certG_ok`, the constant part for every class by `certC_ok`). So
each piece is an interval of integers (`piece_eq`), the sphere size is a sum of floor quotients
(`cnt_eq_S`), and shifting n by 20 moves every quotient by an integer (`inner_shift`, `S_shift`).
The tables are fields of natural numbers (`ctab`), which the kernel reads in constant time. The
section lives in the namespace `Count`; `gf`, `recur`, `controls` and `a_step` (and `a_closed` for
a short period) are restated after it. -/

namespace Count

/-- Field k of the B-bit fields packed in T, each stored as value + off. -/
def ctab (T B off k : ℕ) : ℤ := ((T >>> (B * k) % 2 ^ B : ℕ) : ℤ) - (off : ℤ)

def gcN (k : ℕ) : ℤ := ctab 611925 2 0 k

def gc (i : Fin 10) : ℤ := gcN i.val

def ApN (k : ℕ) : ℤ := ctab 137246920 3 2 k

def Ap (i : Fin 10) : ℤ := ApN i.val

def BpN (k : ℕ) : ℤ := ctab 307231985665 4 4 k

def Bp (i : Fin 10) : ℤ := BpN i.val

def alN (k : ℕ) : ℤ := ctab 139810 2 1 k

def al (i : Fin 10) : ℤ := alN i.val

def beN (k : ℕ) : ℤ := ctab 416020 2 1 k

def be (i : Fin 10) : ℤ := beN i.val

theorem prim : ∀ i : Fin 10, Ac i = gc i * Ap i ∧ Bc i = gc i * Bp i ∧ 0 < gc i ∧
    al i * Ap i + be i * Bp i = 1 := by
  decide +kernel

/-- Potential j changes by Dm i j along the line of facet i, per lattice step. -/
def Dm (i j : Fin 10) : ℤ := Ac j * Bp i - Bc j * Ap i

def ka (i j : Fin 10) : ℤ := Ac j * al i + Bc j * be i

theorem orient : ∀ i : Fin 10, 0 < Dm i (i - 1) ∧ Dm i (i + 1) < 0 := by decide +kernel

/-- The point with parameter u on the line Ap i x + Bp i y = c, in class s. -/
def par (s : Fin 7) (i : Fin 10) (c u : ℤ) : V :=
  (al i * c + Bp i * u, be i * c - Ap i * u, s)

theorem pot_par (s : Fin 7) (i j : Fin 10) (c u : ℤ) :
    pot (par s i c u) j = ka i j * c + Dm i j * u + Cc s j := by
  simp only [pot, par, ka, Dm]
  ring

theorem par_inv (v : V) (i : Fin 10) :
    v = par v.2.2 i (Ap i * v.1 + Bp i * v.2.1) (be i * v.1 - al i * v.2.1) := by
  obtain ⟨x, y, s⟩ := v
  have hb := (prim i).2.2.2
  simp only [par, Prod.mk.injEq, and_true]
  constructor
  · linear_combination (-x) * hb
  · linear_combination (-y) * hb

theorem pot_lev (v : V) (i : Fin 10) : pot v i = gc i * (Ap i * v.1 + Bp i * v.2.1) + Cc v.2.2 i := by
  obtain ⟨h1, h2, -, -⟩ := prim i
  simp only [pot]
  rw [h1, h2]
  ring

theorem par_inj (s : Fin 7) (i : Fin 10) (c : ℤ) : Function.Injective (par s i c) := by
  intro u u' h
  simp only [par, Prod.mk.injEq] at h
  have hb := (prim i).2.2.2
  have h1 : Bp i * (u - u') = 0 := by linarith [h.1]
  have h2 : Ap i * (u - u') = 0 := by linarith [h.2.1]
  have h3 : (u - u') = (u - u') * (al i * Ap i + be i * Bp i) := by rw [hb, mul_one]
  have : u - u' = 0 := by
    rw [h3]
    linear_combination (al i) * h2 + (be i) * h1
  linarith

/-- Some facet attains the maximum. -/
theorem F_attained (v : V) : ∃ k : Fin 10, pot v k = F v := by
  by_contra hne
  have h : ∀ k, pot v k ≤ F v - 1 := fun k => by
    have h1 := le_F v k
    have h2 : pot v k ≠ F v := fun e => hne ⟨k, e⟩
    omega
  have := F_le v (F v - 1) (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7) (h 8) (h 9)
  omega

/-- The first facet attaining the maximum. -/
noncomputable def fi (v : V) : Fin 10 := Fin.find (fun k => pot v k = F v) (F_attained v)

theorem fi_spec (v : V) : pot v (fi v) = F v ∧ ∀ j, j < fi v → pot v j < F v :=
  ⟨Fin.find_spec (F_attained v), fun j hj =>
    lt_of_le_of_ne (le_F v j) (Fin.find_min (F_attained v) hj)⟩

theorem fi_iff (v : V) (i : Fin 10) : fi v = i ↔ pot v i = F v ∧ ∀ j, j < i → pot v j < F v := by
  constructor
  · rintro rfl
    exact fi_spec v
  · rintro ⟨h1, h2⟩
    obtain ⟨g1, g2⟩ := fi_spec v
    rcases lt_trichotomy (fi v) i with h | h | h
    · exact absurd g1 (ne_of_lt (h2 _ h))
    · exact h
    · exact absurd h1 (ne_of_lt (g2 _ h))

theorem ite01 (c : Prop) [Decidable c] : (0 : ℤ) ≤ (if c then 1 else 0) ∧ (if c then 1 else 0 : ℤ) ≤ 1 := by
  split_ifs <;> norm_num

/-- On the sphere F = n, the first maximal facet is i exactly when potential i is n and every
potential j is at most n - [j < i]. -/
theorem piece_iff (v : V) (i : Fin 10) (n : ℤ) :
    (F v = n ∧ fi v = i) ↔ (pot v i = n ∧ ∀ j, pot v j ≤ n - (if j < i then 1 else 0)) := by
  rw [fi_iff]
  constructor
  · rintro ⟨rfl, h1, h2⟩
    refine ⟨h1, fun j => ?_⟩
    split_ifs with hj
    · have := h2 j hj
      omega
    · have := le_F v j
      omega
  · rintro ⟨h1, h2⟩
    have h3 : ∀ j, pot v j ≤ n := fun j => le_trans (h2 j) (sub_le_self n (ite01 _).1)
    have hF : F v = n := le_antisymm (F_le_all v n h3) (h1 ▸ le_F v i)
    refine ⟨hF, hF ▸ h1, fun j hj => ?_⟩
    have := h2 j
    rw [if_pos hj] at this
    omega

/-! The Farkas multipliers (cf1, cf2, cf3, cf0) of the facet pair (i, j): cf1 times
(pot_(i-1) ≤ pot_i - [i-1 < i]) plus cf2 times (pot_(i+1) ≤ pot_i - [i+1 < i]) plus cf3 times
(pot_i ≤ pot_j) plus cf0 times (4 ≤ pot_i) is a contradiction, for every class. -/

def cf1N (k : ℕ) : ℤ := ctab 5361135468097260631726233486872181444823575634153841271945167641743728446898060365515211001474388035280032775914328064 4 0 k

def cf1 (i : Fin 10) (j : Fin 10) : ℤ := cf1N (j.val + 10 * i.val)

def cf2N (k : ℕ) : ℤ := ctab 14730059153492023446064951024138608314666699605395056694435657646072893506301133418892677764430893022893100657408 4 0 k

def cf2 (i : Fin 10) (j : Fin 10) : ℤ := cf2N (j.val + 10 * i.val)

def cf3N (k : ℕ) : ℤ := ctab 4021634623958242606207409133825698476848096174832612133342447577550345434777533626691157958512701390808147678442169600 4 0 k

def cf3 (i : Fin 10) (j : Fin 10) : ℤ := cf3N (j.val + 10 * i.val)

def cf0N (k : ℕ) : ℤ := ctab 2251172195175439121941715004305500990378595138183223695777974528197673845921712330717008863248069873152804126428566016 4 0 k

def cf0 (i : Fin 10) (j : Fin 10) : ℤ := cf0N (j.val + 10 * i.val)


/-- The class-independent part of the certificate of (i, j): nonnegative multipliers whose
combination of the gradients vanishes. -/
def certG (i j : Fin 10) : Prop :=
  let h := i - 1
  let k := i + 1
  0 ≤ cf1 i j ∧ 0 ≤ cf2 i j ∧ 0 ≤ cf3 i j ∧ 0 ≤ cf0 i j ∧
    cf1 i j * (Ac h - Ac i) + cf2 i j * (Ac k - Ac i) + cf3 i j * (Ac i - Ac j) - cf0 i j * Ac i = 0 ∧
    cf1 i j * (Bc h - Bc i) + cf2 i j * (Bc k - Bc i) + cf3 i j * (Bc i - Bc j) - cf0 i j * Bc i = 0

/-- The class constants Cc s i, packed for the kernel. -/
def cTN (k : ℕ) : ℤ := ctab 752278663397367349525574618516771912528613965166779636692391654449224051825628632712 4 4 k

def cT (s : Fin 7) (i : Fin 10) : ℤ := cTN (i.val + 10 * s.val)

theorem cT_eq : ∀ s : Fin 7, ∀ i : Fin 10, cT s i = Cc s i := by
  decide +kernel

/-- The part of the certificate of (i, j) for class s: the combination of the constants is positive. -/
def certC (s : Fin 7) (i j : Fin 10) : Prop :=
  let h := i - 1
  let k := i + 1
  0 < cf1 i j * (cT s h - cT s i + (if h < i then 1 else 0)) +
    cf2 i j * (cT s k - cT s i + (if k < i then 1 else 0)) + cf3 i j * (cT s i - cT s j) +
    cf0 i j * (4 - cT s i)

instance (i j : Fin 10) : Decidable (certG i j) := by
  unfold certG; infer_instance

theorem certG_ok : ∀ i j : Fin 10, j ≠ i - 1 → j ≠ i → j ≠ i + 1 → certG i j := by
  decide +kernel

/-- certC on the indices, for the kernel: the previous facet of i is (i + 9) % 10, the next
one (i + 1) % 10. -/
def certCN (s i j : ℕ) : Prop :=
  0 < cf1N (j + 10 * i) * (cTN ((i + 9) % 10 + 10 * s) - cTN (i + 10 * s) +
      (if (i + 9) % 10 < i then 1 else 0)) +
    cf2N (j + 10 * i) * (cTN ((i + 1) % 10 + 10 * s) - cTN (i + 10 * s) +
      (if (i + 1) % 10 < i then 1 else 0)) +
    cf3N (j + 10 * i) * (cTN (i + 10 * s) - cTN (j + 10 * s)) +
    cf0N (j + 10 * i) * (4 - cTN (i + 10 * s))

instance (s i j : ℕ) : Decidable (certCN s i j) := by
  unfold certCN; infer_instance

theorem certCN_ok : ∀ s, s < 7 → ∀ i, i < 10 → ∀ j, j < 10 →
    j = (i + 9) % 10 ∨ j = i ∨ j = (i + 1) % 10 ∨ certCN s i j := by
  decide +kernel

theorem fin_prev : ∀ i : Fin 10, (i - 1).val = (i.val + 9) % 10 := by decide +kernel

theorem fin_next : ∀ i : Fin 10, (i + 1).val = (i.val + 1) % 10 := by decide +kernel

theorem certC_ok (s : Fin 7) (i j : Fin 10) (e1 : j ≠ i - 1) (e2 : j ≠ i) (e3 : j ≠ i + 1) :
    certC s i j := by
  have a1 := fin_prev i
  have a2 := fin_next i
  rcases certCN_ok s.val s.isLt i.val i.isLt j.val j.isLt with h | h | h | h
  · exact absurd (Fin.ext (h.trans a1.symm)) e1
  · exact absurd (Fin.ext h) e2
  · exact absurd (Fin.ext (h.trans a2.symm)) e3
  · show 0 < cf1 i j * (cT s (i - 1) - cT s i + (if i - 1 < i then 1 else 0)) +
      cf2 i j * (cT s (i + 1) - cT s i + (if i + 1 < i then 1 else 0)) +
      cf3 i j * (cT s i - cT s j) + cf0 i j * (4 - cT s i)
    simp only [cf1, cf2, cf3, cf0, cT, Fin.lt_def, a1, a2]
    exact h

theorem farkas4 (v : V) (h i k j : Fin 10) (e1 e2 r l1 l2 l3 l0 : ℤ)
    (hl : 0 ≤ l1 ∧ 0 ≤ l2 ∧ 0 ≤ l3 ∧ 0 ≤ l0)
    (hx : l1 * (Ac h - Ac i) + l2 * (Ac k - Ac i) + l3 * (Ac i - Ac j) - l0 * Ac i = 0)
    (hy : l1 * (Bc h - Bc i) + l2 * (Bc k - Bc i) + l3 * (Bc i - Bc j) - l0 * Bc i = 0)
    (hc : 0 < l1 * (Cc v.2.2 h - Cc v.2.2 i + e1) + l2 * (Cc v.2.2 k - Cc v.2.2 i + e2) +
      l3 * (Cc v.2.2 i - Cc v.2.2 j) + l0 * (r - Cc v.2.2 i))
    (f1 : pot v h ≤ pot v i - e1) (f2 : pot v k ≤ pot v i - e2) (f3 : pot v i ≤ pot v j)
    (f0 : r ≤ pot v i) : False := by
  have g1 := mul_nonpos_of_nonneg_of_nonpos hl.1 (show pot v h - pot v i + e1 ≤ 0 by linarith)
  have g2 := mul_nonpos_of_nonneg_of_nonpos hl.2.1 (show pot v k - pot v i + e2 ≤ 0 by linarith)
  have g3 := mul_nonpos_of_nonneg_of_nonpos hl.2.2.1 (show pot v i - pot v j ≤ 0 by linarith)
  have g0 := mul_nonpos_of_nonneg_of_nonpos hl.2.2.2 (show r - pot v i ≤ 0 by linarith)
  have e : l1 * (pot v h - pot v i + e1) + l2 * (pot v k - pot v i + e2) +
      l3 * (pot v i - pot v j) + l0 * (r - pot v i) =
      l1 * (Cc v.2.2 h - Cc v.2.2 i + e1) + l2 * (Cc v.2.2 k - Cc v.2.2 i + e2) +
        l3 * (Cc v.2.2 i - Cc v.2.2 j) + l0 * (r - Cc v.2.2 i) := by
    simp only [pot]
    linear_combination v.1 * hx + v.2.1 * hy
  linarith

/-- The level of the line of facet i through the points of class s with pot_i = n. -/
def lev (s : Fin 7) (i : Fin 10) (n : ℤ) : ℤ := (n - Cc s i) / gc i

theorem lev_mul (s : Fin 7) (i : Fin 10) (n : ℤ) (hd : (n - Cc s i) % gc i = 0) :
    gc i * lev s i n = n - Cc s i :=
  Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hd)

/-- The bound R in Dm i j * u ≤ R that says pot_j ≤ n - [j < i] on the piece (s, i). -/
def Rb (s : Fin 7) (i j : Fin 10) (n : ℤ) : ℤ :=
  n - (if j < i then 1 else 0) - ka i j * lev s i n - Cc s j

def hi (s : Fin 7) (i : Fin 10) (n : ℤ) : ℤ := Rb s i (i - 1) n / Dm i (i - 1)

def lo (s : Fin 7) (i : Fin 10) (n : ℤ) : ℤ := -(Rb s i (i + 1) n / (-Dm i (i + 1)))

theorem pot_le_iff (s : Fin 7) (i j : Fin 10) (n u : ℤ) :
    pot (par s i (lev s i n) u) j ≤ n - (if j < i then 1 else 0) ↔ Dm i j * u ≤ Rb s i j n := by
  rw [pot_par, Rb]
  constructor <;> intro h <;> linarith

theorem le_hi_iff (s : Fin 7) (i : Fin 10) (n u : ℤ) :
    u ≤ hi s i n ↔ Dm i (i - 1) * u ≤ Rb s i (i - 1) n := by
  rw [hi, Int.le_ediv_iff_mul_le (orient i).1, mul_comm]

theorem lo_le_iff (s : Fin 7) (i : Fin 10) (n u : ℤ) :
    lo s i n ≤ u ↔ Dm i (i + 1) * u ≤ Rb s i (i + 1) n := by
  have hd : 0 < -Dm i (i + 1) := by linarith [(orient i).2]
  rw [lo, neg_le, Int.le_ediv_iff_mul_le hd]
  constructor <;> intro h <;> linarith

theorem ka_self (i : Fin 10) : ka i i = gc i := by
  obtain ⟨h1, h2, -, hb⟩ := prim i
  rw [ka, h1, h2]
  linear_combination (gc i) * hb

theorem Dm_self (i : Fin 10) : Dm i i = 0 := by
  obtain ⟨h1, h2, -, -⟩ := prim i
  rw [Dm, h1, h2]
  ring

theorem pot_par_self (s : Fin 7) (i : Fin 10) (n u : ℤ) (hd : (n - Cc s i) % gc i = 0) :
    pot (par s i (lev s i n) u) i = n := by
  rw [pot_par, ka_self, Dm_self, lev_mul s i n hd]
  ring

/-- From n = 4 on, the points of the interval [lo, hi] are the piece. -/
theorem par_piece (s : Fin 7) (i : Fin 10) (n u : ℤ) (hn : 4 ≤ n)
    (hd : (n - Cc s i) % gc i = 0) (h1 : lo s i n ≤ u) (h2 : u ≤ hi s i n) :
    ∀ j, pot (par s i (lev s i n) u) j ≤ n - (if j < i then 1 else 0) := by
  have hi' := pot_par_self s i n u hd
  have hh := (pot_le_iff s i (i - 1) n u).2 ((le_hi_iff s i n u).1 h2)
  have hk := (pot_le_iff s i (i + 1) n u).2 ((lo_le_iff s i n u).1 h1)
  intro j
  by_cases e1 : j = i - 1
  · rw [e1]; exact hh
  by_cases e2 : j = i
  · simp only [e2, hi', lt_irrefl, if_false, sub_zero, le_refl]
  by_cases e3 : j = i + 1
  · rw [e3]; exact hk
  obtain ⟨c1, c2, c3, c0, cx, cy⟩ := certG_ok i j e1 e2 e3
  have cc := certC_ok s i j e1 e2 e3
  simp only [certC, cT_eq] at cc
  by_contra hne
  have f3 : pot (par s i (lev s i n) u) i ≤ pot (par s i (lev s i n) u) j := by
    have := (ite01 (j < i)).2
    rw [hi']
    linarith [not_le.1 hne]
  exact farkas4 (par s i (lev s i n) u) (i - 1) i (i + 1) j _ _ 4 _ _ _ _ ⟨c1, c2, c3, c0⟩ cx cy cc
    (by rw [hi']; exact hh) (by rw [hi']; exact hk) f3 (by rw [hi']; exact hn)

/-- The box that holds the sphere F = n. -/
noncomputable def Bx (n : ℤ) : Finset V :=
  Finset.Icc (-(1 * n + 4)) (1 * n + 4) ×ˢ
    (Finset.Icc (-(1 * n + 4)) (1 * n + 4) ×ˢ Finset.univ)

theorem Cbound : ∀ s : Fin 7, ∀ j : Fin 10, -4 ≤ Cc s j ∧ Cc s j ≤ 4 := by decide +kernel

/-- Weighted pairs of facets whose gradients add up to a multiple of an axis direction. -/
theorem box_pairs : 1 * Ac 3 + 1 * Ac 5 = 4 ∧ 1 * Bc 3 + 1 * Bc 5 = 0 ∧
    1 * Ac 0 + 1 * Ac 8 = (-4) ∧ 1 * Bc 0 + 1 * Bc 8 = 0 ∧
    1 * Ac 6 + 1 * Ac 7 = 0 ∧ 1 * Bc 6 + 1 * Bc 7 = 8 ∧
    1 * Ac 1 + 1 * Ac 2 = 0 ∧ 1 * Bc 1 + 1 * Bc 2 = (-8) := by
  decide +kernel

/-- Each weighted pair of facets bounds one coordinate by F. -/
theorem coord_le (x y : ℤ) (s : Fin 7) :
    4 * x ≤ 2 * F (x, y, s) + 8 ∧
    4 * (-x) ≤ 2 * F (x, y, s) + 8 ∧
    8 * y ≤ 2 * F (x, y, s) + 8 ∧
    8 * (-y) ≤ 2 * F (x, y, s) + 8 := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := box_pairs
  have e0 : 1 * pot (x, y, s) 3 + 1 * pot (x, y, s) 5 =
      4 * x + 1 * Cc s 3 + 1 * Cc s 5 := by
    simp only [pot]; linear_combination x * p1 + y * p2
  have q0 := le_F (x, y, s) 3
  have r0 := le_F (x, y, s) 5
  have k0 := Cbound s 3
  have l0 := Cbound s 5
  have e1 : 1 * pot (x, y, s) 0 + 1 * pot (x, y, s) 8 =
      4 * (-x) + 1 * Cc s 0 + 1 * Cc s 8 := by
    simp only [pot]; linear_combination x * p3 + y * p4
  have q1 := le_F (x, y, s) 0
  have r1 := le_F (x, y, s) 8
  have k1 := Cbound s 0
  have l1 := Cbound s 8
  have e2 : 1 * pot (x, y, s) 6 + 1 * pot (x, y, s) 7 =
      8 * y + 1 * Cc s 6 + 1 * Cc s 7 := by
    simp only [pot]; linear_combination x * p5 + y * p6
  have q2 := le_F (x, y, s) 6
  have r2 := le_F (x, y, s) 7
  have k2 := Cbound s 6
  have l2 := Cbound s 7
  have e3 : 1 * pot (x, y, s) 1 + 1 * pot (x, y, s) 2 =
      8 * (-y) + 1 * Cc s 1 + 1 * Cc s 2 := by
    simp only [pot]; linear_combination x * p7 + y * p8
  have q3 := le_F (x, y, s) 1
  have r3 := le_F (x, y, s) 2
  have k3 := Cbound s 1
  have l3 := Cbound s 2
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem mem_Bx (v : V) (n : ℤ) (h : F v ≤ n) : v ∈ Bx n := by
  obtain ⟨x, y, s⟩ := v
  obtain ⟨b1, b2, b3, b4⟩ := coord_le x y s
  have h0 := F_nonneg (x, y, s)
  simp only [Bx, Finset.mem_product, Finset.mem_Icc, Finset.mem_univ, and_true]
  omega

/-- The piece of the sphere F = n with class s and first maximal facet i. -/
noncomputable def PF (s : Fin 7) (i : Fin 10) (n : ℤ) : Finset V :=
  (Bx n).filter (fun v => v.2.2 = s ∧ F v = n ∧ fi v = i)

theorem piece_eq (s : Fin 7) (i : Fin 10) (n : ℤ) (hn : 4 ≤ n) :
    PF s i n = if (n - Cc s i) % gc i = 0 then
      (Finset.Icc (lo s i n) (hi s i n)).image (par s i (lev s i n)) else ∅ := by
  split_ifs with hd
  · ext v
    simp only [PF, Finset.mem_filter, Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨-, hs, hv⟩
      obtain ⟨h1, h2⟩ := (piece_iff v i n).1 hv
      have hl : lev s i n = Ap i * v.1 + Bp i * v.2.1 := by
        rw [lev, ← h1, pot_lev, hs, Int.add_sub_cancel,
          Int.mul_ediv_cancel_left _ (ne_of_gt (prim i).2.2.1)]
      have hv' := par_inv v i
      rw [hs, ← hl] at hv'
      refine ⟨be i * v.1 - al i * v.2.1, ⟨?_, ?_⟩, hv'.symm⟩
      · rw [lo_le_iff, ← pot_le_iff, ← hv']
        exact h2 (i + 1)
      · rw [le_hi_iff, ← pot_le_iff, ← hv']
        exact h2 (i - 1)
    · rintro ⟨u, ⟨h1, h2⟩, rfl⟩
      have hp := par_piece s i n u hn hd h1 h2
      have hv := (piece_iff (par s i (lev s i n) u) i n).2 ⟨pot_par_self s i n u hd, hp⟩
      exact ⟨mem_Bx _ n (le_of_eq hv.1), rfl, hv⟩
  · rw [PF]
    apply Finset.filter_false_of_mem
    rintro v - ⟨hs, hv⟩
    obtain ⟨h1, -⟩ := (piece_iff v i n).1 hv
    apply hd
    rw [← hs, ← h1, pot_lev, Int.add_sub_cancel, Int.mul_emod_right]

/-- The length of the piece (s, i) at level n, as an integer. -/
def inner (s : Fin 7) (i : Fin 10) (n : ℤ) : ℤ :=
  if (n - Cc s i) % gc i = 0 then hi s i n + 1 - lo s i n else 0

theorem card_piece (s : Fin 7) (i : Fin 10) (n : ℤ) (hn : 4 ≤ n) :
    (PF s i n).card = (inner s i n).toNat := by
  rw [piece_eq s i n hn, inner]
  split_ifs
  · rw [Finset.card_image_of_injective _ (par_inj s i _), Int.card_Icc]
  · rfl

/-- The number of points with F = n. -/
noncomputable def cnt (n : ℤ) : ℕ := Set.ncard {v : V | F v = n}

theorem cnt_eq_card (n : ℤ) : cnt n = ((Bx n).filter (fun v => F v = n)).card := by
  rw [cnt, ← Set.ncard_coe_finset]
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq, Finset.coe_filter]
  exact ⟨fun h => ⟨mem_Bx v n (le_of_eq h), h⟩, fun h => h.2⟩

theorem cnt_eq_sum (n : ℤ) : cnt n = ∑ p : Fin 7 × Fin 10, (PF p.1 p.2 n).card := by
  rw [cnt_eq_card, Finset.card_eq_sum_card_fiberwise (f := fun v => (v.2.2, fi v))
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [PF, Finset.filter_filter]
  congr 1
  apply Finset.filter_congr
  intro v _
  constructor
  · rintro ⟨h1, h2⟩
    rw [← h2]
    exact ⟨rfl, h1, rfl⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h2, by rw [h1, h3]⟩

/-- The closed form of the sphere size: the sum of the piece lengths. -/
def S (n : ℤ) : ℤ := ∑ p : Fin 7 × Fin 10, inner p.1 p.2 n

/-! Shifting n by 20 = gc i * Lq i moves each quotient of a piece length by an integer. -/

def LqN (k : ℕ) : ℤ := ctab 374543305298580 5 0 k

def Lq (i : Fin 10) : ℤ := LqN i.val

def mhN (k : ℕ) : ℤ := ctab 281926560658578 5 8 k

def mh (i : Fin 10) : ℤ := mhN i.val

def mkN (k : ℕ) : ℤ := ctab 301417592590752 5 8 k

def mk (i : Fin 10) : ℤ := mkN i.val

theorem shift_ok : ∀ i : Fin 10, (20 : ℤ) = gc i * Lq i ∧
    20 - ka i (i - 1) * Lq i = Dm i (i - 1) * mh i ∧
    20 - ka i (i + 1) * Lq i = (-Dm i (i + 1)) * mk i := by
  decide +kernel

theorem inner_shift (s : Fin 7) (i : Fin 10) (n : ℤ) :
    inner s i (n + 20) = inner s i n + (if (n - Cc s i) % gc i = 0 then mh i + mk i else 0) := by
  obtain ⟨e0, e1, e2⟩ := shift_ok i
  have hg := (prim i).2.2.1
  have hx : n + 20 - Cc s i = (n - Cc s i) + gc i * Lq i := by linear_combination e0
  have hm : (n + 20 - Cc s i) % gc i = (n - Cc s i) % gc i := by
    rw [hx, Int.add_mul_emod_self_left]
  have hl : lev s i (n + 20) = lev s i n + Lq i := by
    rw [lev, lev, hx, Int.add_mul_ediv_left _ _ (ne_of_gt hg)]
  have r1 : Rb s i (i - 1) (n + 20) = Rb s i (i - 1) n + Dm i (i - 1) * mh i := by
    rw [← e1]; simp only [Rb, hl]; ring
  have r2 : Rb s i (i + 1) (n + 20) = Rb s i (i + 1) n + (-Dm i (i + 1)) * mk i := by
    rw [← e2]; simp only [Rb, hl]; ring
  rw [inner, inner, hm]
  split_ifs
  · simp only [hi, lo, r1, r2]
    rw [Int.add_mul_ediv_left _ _ (ne_of_gt (orient i).1),
      Int.add_mul_ediv_left _ _ (ne_of_gt (show 0 < -Dm i (i + 1) by linarith [(orient i).2]))]
    ring
  · ring

/-- The growth of S over one period, from the residue of n mod 2 = gc i * lgq i. -/
def Gs (n : ℤ) : ℤ :=
  ∑ q : Fin 7 × Fin 10, (if (n - Cc q.1 q.2) % gc q.2 = 0 then mh q.2 + mk q.2 else 0)

theorem S_shift (n : ℤ) : S (n + 20) = S n + Gs n := by
  simp only [S, Gs, inner_shift, Finset.sum_add_distrib]

def lgqN (k : ℕ) : ℤ := ctab 436650 2 0 k

def lgq (i : Fin 10) : ℤ := lgqN i.val

theorem lg_ok : ∀ i : Fin 10, (2 : ℤ) = gc i * lgq i := by
  decide +kernel

theorem Gs_periodic (x q : ℤ) : Gs (x + 2 * q) = Gs x := by
  simp only [Gs]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  have e : x + 2 * q - Cc r.1 r.2 = (x - Cc r.1 r.2) + gc r.2 * (lgq r.2 * q) := by
    linear_combination q * lg_ok r.2
  rw [e, Int.add_mul_emod_self_left]

theorem mhk_nonneg : ∀ i : Fin 10, 0 ≤ mh i + mk i := by decide +kernel

/-- The growth of the piece with index c = i + 10 s, read by the kernel from the tables. -/
def gsN (c : ℕ) (n : ℤ) : ℤ :=
  if (n - cTN c) % gcN (c % 10) = 0 then mhN (c % 10) + mkN (c % 10) else 0

theorem gsN_eq (s : Fin 7) (i : Fin 10) (n : ℤ) :
    gsN (i.val + 10 * s.val) n = (if (n - Cc s i) % gc i = 0 then mh i + mk i else 0) := by
  have hi := i.isLt
  have h : (i.val + 10 * s.val) % 10 = i.val := by omega
  rw [gsN, h, ← cT_eq]
  rfl

def GsN (n : ℤ) : ℤ := ((List.range (7 * 10)).map fun c => gsN c n).sum

/-! The piece length in table form, for the kernel: on a level with points, inner s i n is
(uh i c + vh s i) / dh i + (uk i c + vk s i) / dk i + 1 with c = lev s i n. -/

def uhN (k : ℕ) : ℤ := ctab 277258509 3 2 k

def uh (i : Fin 10) : ℤ := uhN i.val

def dhN (k : ℕ) : ℤ := ctab 229871147094 4 0 k

def dh (i : Fin 10) : ℤ := dhN i.val

def ukN (k : ℕ) : ℤ := ctab 355478112 3 2 k

def uk (i : Fin 10) : ℤ := ukN i.val

def dkN (k : ℕ) : ℤ := ctab 233410094469 4 0 k

def dk (i : Fin 10) : ℤ := dkN i.val

def vhN (k : ℕ) : ℤ := ctab 1347840023613147059793252296225836982061204982977592698189124702 3 4 k

def vh (s : Fin 7) (i : Fin 10) : ℤ := vhN (i.val + 10 * s.val)

def vkN (k : ℕ) : ℤ := ctab 419200196091644489367234819612355443417841090861772603998464811 3 3 k

def vk (s : Fin 7) (i : Fin 10) : ℤ := vkN (i.val + 10 * s.val)

def levT (s : Fin 7) (i : Fin 10) (n : ℤ) : ℤ := (n - cT s i) / gc i

def innerT (s : Fin 7) (i : Fin 10) (n : ℤ) : ℤ :=
  if (n - cT s i) % gc i = 0 then
    (uh i * levT s i n + vh s i) / dh i + (uk i * levT s i n + vk s i) / dk i + 1 else 0

theorem tab_ok : ∀ s : Fin 7, ∀ i : Fin 10, uh i = gc i - ka i (i - 1) ∧
    vh s i = Cc s i - Cc s (i - 1) - (if i - 1 < i then 1 else 0) ∧
    dh i = Dm i (i - 1) ∧ uk i = gc i - ka i (i + 1) ∧
    vk s i = Cc s i - Cc s (i + 1) - (if i + 1 < i then 1 else 0) ∧
    dk i = -Dm i (i + 1) := by
  decide +kernel

theorem inner_eq (s : Fin 7) (i : Fin 10) (n : ℤ) : inner s i n = innerT s i n := by
  have hl : levT s i n = lev s i n := by rw [levT, lev, cT_eq]
  rw [inner, innerT, cT_eq, hl]
  split_ifs with hd
  · obtain ⟨e1, e2, e3, e4, e5, e6⟩ := tab_ok s i
    have hc := lev_mul s i n hd
    have r1 : Rb s i (i - 1) n = uh i * lev s i n + vh s i := by
      rw [e1, e2, Rb]; linear_combination (-1 : ℤ) * hc
    have r2 : Rb s i (i + 1) n = uk i * lev s i n + vk s i := by
      rw [e4, e5, Rb]; linear_combination (-1 : ℤ) * hc
    rw [hi, lo, r1, r2, e3, e6]
    ring
  · rfl

/-- The closed form in table form. -/
def ST (n : ℤ) : ℤ := ∑ p : Fin 7 × Fin 10, innerT p.1 p.2 n

theorem S_eq_ST (n : ℤ) : S n = ST n := by
  simp only [S, ST, inner_eq]

/-- The piece length with index c = i + 10 s, read by the kernel from the tables directly. -/
def innerN (c : ℕ) (n : ℤ) : ℤ :=
  if (n - cTN c) % gcN (c % 10) = 0 then
    (uhN (c % 10) * ((n - cTN c) / gcN (c % 10)) + vhN c) / dhN (c % 10) +
      (ukN (c % 10) * ((n - cTN c) / gcN (c % 10)) + vkN c) / dkN (c % 10) + 1
  else 0

theorem innerN_eq (s : Fin 7) (i : Fin 10) (n : ℤ) :
    innerN (i.val + 10 * s.val) n = innerT s i n := by
  have hi := i.isLt
  have h : (i.val + 10 * s.val) % 10 = i.val := by omega
  rw [innerN, h]
  rfl

theorem sum_range_list (f : ℕ → ℤ) (N : ℕ) :
    ∑ c ∈ Finset.range N, f c = ((List.range N).map f).sum := by
  rw [Finset.sum_eq_multiset_sum, Finset.range_val, ← Multiset.coe_range, Multiset.map_coe,
    Multiset.sum_coe]

/-- The closed form over the indices of the pieces. -/
def STN (n : ℤ) : ℤ := ((List.range (7 * 10)).map fun c => innerN c n).sum

theorem ST_eq_STN (n : ℤ) : ST n = STN n := by
  rw [ST, STN, Fintype.sum_equiv finProdFinEquiv (fun q : Fin 7 × Fin 10 => innerT q.1 q.2 n)
    (fun c : Fin (7 * 10) => innerN c.val n) (fun q => (innerN_eq q.1 q.2 n).symm),
    Fin.sum_univ_eq_sum_range (fun c => innerN c n) (7 * 10), sum_range_list]

theorem Gs_eq_GsN (n : ℤ) : Gs n = GsN n := by
  rw [Gs, GsN, Fintype.sum_equiv finProdFinEquiv
    (fun q : Fin 7 × Fin 10 => if (n - Cc q.1 q.2) % gc q.2 = 0 then mh q.2 + mk q.2 else 0)
    (fun c : Fin (7 * 10) => gsN c.val n) (fun q => (gsN_eq q.1 q.2 n).symm),
    Fin.sum_univ_eq_sum_range (fun c => gsN c n) (7 * 10), sum_range_list]

/-- The step of the closed form at residue t mod 20. -/
def dv (t : ℕ) : ℕ := [84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84].getD (t % 20) 0

/-- The sequence in closed form: b(n + 20) = b(n) + dv (n - 2) for n ≥ 2. -/
def b (n : ℕ) : ℕ :=
  if n < 2 then [1, 4].getD n 0 else dv (n - 2) * ((n - 2) / 20) + [8, 14, 14, 22, 24, 34, 30, 38, 40, 50, 50, 54, 56, 66, 66, 74, 72, 82, 82, 90].getD ((n - 2) % 20) 0

theorem b_step (n : ℕ) (hn : 2 ≤ n) : b (n + 20) = b n + dv (n - 2) := by
  rw [b, b, if_neg (show ¬ (n + 20 < 2) by omega), if_neg (show ¬ (n < 2) by omega),
    show n + 20 - 2 = n - 2 + 20 by omega, dv, dv, Nat.add_mod_right,
    Nat.add_div_right _ (by norm_num : 0 < 20)]
  ring

theorem b_shift (n : ℕ) (hn : 2 ≤ n) : b (n + 20) = b n + 1 * dv (n - 2) := by
  rw [b, b, if_neg (show ¬ (n + 20 < 2) by omega), if_neg (show ¬ (n < 2) by omega),
    show n + 20 - 2 = n - 2 + 20 * 1 by omega, dv, dv, Nat.add_mul_mod_self_left,
    Nat.add_mul_div_left _ _ (by norm_num : 0 < 20)]
  ring

/-- The growth of b over 20 terms is that of S, on one period of the residues. -/
theorem grow_base : ∀ t : ℕ, t < 20 → 1 * (dv t : ℤ) = GsN (2 + (t : ℤ)) := by
  decide +kernel

theorem grow (n : ℕ) (hn : 2 ≤ n) : 1 * (dv (n - 2) : ℤ) = Gs n := by
  have h1 := grow_base ((n - 2) % 20) (Nat.mod_lt _ (by norm_num))
  have e1 : dv ((n - 2) % 20) = dv (n - 2) := by
    rw [dv, dv, Nat.mod_mod_of_dvd _ (by norm_num : 20 ∣ 20)]
  rw [e1, ← Gs_eq_GsN] at h1
  rw [h1]
  have e : (((2 : ℤ) + (((n - 2) % 20 : ℕ) : ℤ)) + 2 * (10 * (((n - 2) / 20 : ℕ) : ℤ))) = n := by
    have := Nat.mod_add_div (n - 2) 20
    omega
  rw [← e, Gs_periodic]

/-- One kernel pass over n = 4, ..., 23: every piece length is nonnegative and the
closed form agrees with b. -/
theorem period_ok : ∀ r : ℕ, r < 20 →
    ((List.range (7 * 10)).all fun c => decide (0 ≤ innerN c (4 + (r : ℤ)))) = true ∧
      STN (4 + (r : ℤ)) = b (4 + r) := by
  decide +kernel

/-- Every piece length is nonnegative from n = 4 on: checked on one period, then shifted. -/
theorem inner_nonneg (s : Fin 7) (i : Fin 10) (n : ℤ) (hn : 4 ≤ n) : 0 ≤ inner s i n := by
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, n = 4 + t := ⟨(n - 4).toNat, by omega⟩
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    by_cases ht : t < 20
    · rw [inner_eq, ← innerN_eq]
      have hc : i.val + 10 * s.val < 7 * 10 := by
        have := i.isLt
        have := s.isLt
        omega
      exact of_decide_eq_true (List.all_eq_true.1 (period_ok t ht).1 _ (List.mem_range.2 hc))
    · have := ih (t - 20) (by omega) (by omega)
      have e : (4 : ℤ) + t = (4 + (t - 20 : ℕ)) + 20 := by
        push_cast [Nat.cast_sub (by omega : 20 ≤ t)]; ring
      rw [e, inner_shift]
      have hpos := mhk_nonneg i
      split_ifs <;> linarith

theorem cnt_eq_S (n : ℤ) (hn : 4 ≤ n) : (cnt n : ℤ) = S n := by
  rw [cnt_eq_sum, S, Nat.cast_sum]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [card_piece p.1 p.2 n hn]
  exact Int.toNat_of_nonneg (inner_nonneg p.1 p.2 n hn)

theorem S_eq_b (n : ℕ) (hn : 4 ≤ n) : S n = b n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n < 24
    · obtain ⟨r, rfl⟩ : ∃ r, n = 4 + r := ⟨n - 4, by omega⟩
      rw [S_eq_ST, ST_eq_STN]
      push_cast
      exact (period_ok r (by omega)).2
    · have h1 := ih (n - 20) (by omega) (by omega)
      have h2 := S_shift ((n - 20 : ℕ) : ℤ)
      have h3 := b_shift (n - 20) (by omega)
      have h4 := grow (n - 20) (by omega)
      rw [show n - 20 + 20 = n by omega] at h3
      rw [show ((n - 20 : ℕ) : ℤ) + 20 = n by omega] at h2
      rw [h2, h1, h3]
      push_cast
      linarith

/-! ## The small spheres

The points with F ≤ 3 lie in the box -3 ≤ x ≤ 3, -1 ≤ y ≤ 1 (`small_box`), and
the kernel checks that those of the box are the 27 points of `smallL` (`smallOK_eq`). -/

theorem small_box (x y : ℤ) (s : Fin 7) (h : F (x, y, s) ≤ 3) :
    -3 ≤ x ∧ x ≤ 3 ∧ -1 ≤ y ∧ y ≤ 1 := by
  obtain ⟨b1, b2, b3, b4⟩ := coord_le x y s
  omega

/-- The points with F ≤ 3. -/
def smallL : List V :=
  [(0, 0, 1), (0, 0, 3), (0, 1, 4), (1, 0, 2), (1, 1, 0), (0, 0, 2), (0, 0, 6), (0, 1, 0), (0, 1, 6), (1, 0, 3), (1, 0, 5), (1, 1, 4), (1, 1, 5), ((-1), 0, 1), ((-1), 0, 3), ((-1), 1, 4), (0, 0, 4), (0, 0, 5), (0, 1, 3), (0, 1, 5), (1, 0, 0), (1, 0, 1), (1, 0, 6), (1, 1, 2), (1, 1, 6), (2, 0, 2), (2, 1, 0)]

def smallOK : Bool :=
  (List.range 7).all fun a => (List.range 3).all fun b => (List.finRange 7).all fun s =>
    decide (3 < F ((a : ℤ) - 3, (b : ℤ) - 1, s)) ||
      decide (((a : ℤ) - 3, (b : ℤ) - 1, s) ∈ smallL)

theorem smallOK_eq : smallOK = true := by
  decide +kernel

theorem small_mem (v : V) (hF : F v ≤ 3) : v ∈ smallL := by
  obtain ⟨x, y, s⟩ := v
  obtain ⟨hx1, hx2, hy1, hy2⟩ := small_box x y s hF
  have h := smallOK_eq
  unfold smallOK at h
  simp only [List.all_eq_true, List.mem_range, List.mem_finRange, forall_const] at h
  have h' := h (x + 3).toNat (by omega) (y + 1).toNat (by omega) s
  have ex : (((x + 3).toNat : ℕ) : ℤ) - 3 = x := by omega
  have ey : (((y + 1).toNat : ℕ) : ℤ) - 1 = y := by omega
  rw [ex, ey] at h'
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h'
  rcases h' with h1 | h1
  · omega
  · exact h1

theorem cnt_small (n : ℤ) (hn : n ≤ 3) :
    cnt n = ((smallL.filter (fun v => decide (F v = n))).toFinset).card := by
  rw [cnt, ← Set.ncard_coe_finset]
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq, List.coe_toFinset, List.mem_filter, decide_eq_true_eq]
  exact ⟨fun h => ⟨small_mem v (by omega), h⟩, fun h => h.2⟩

/-- The small spheres from 2 on, in closed form. -/
theorem small_ok : ∀ n : ℕ, 2 ≤ n → n < 4 →
    ((smallL.filter (fun v => decide (F v = (n : ℤ)))).toFinset).card = b n := by
  decide +kernel

/-! ## The coordination sequence

`a n` counts the level set F = n from n = 2 on (`a_eq_cnt`, from `a_eq_F`), and `small_vals`
lists the terms below 2. The terms from 2 to 3 are counted in `smallL`, those from 4 on
are S(n), and all agree with the closed form b (`a_eq_b`). The step from n to n + 20, the closed form
per residue (`a_closed`), the controls, the recurrence and the g.f. follow, their base cases checked by
the kernel on b. -/

theorem a_eq_cnt (n : ℕ) (hn : 2 ≤ n) : a n = cnt n := by
  rw [a_eq_F n hn, cnt]
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq]
  have := F_nonneg v
  omega

theorem a_eq_S (n : ℕ) (hn : 4 ≤ n) : (a n : ℤ) = S n := by
  rw [a_eq_cnt n (by omega)]
  exact cnt_eq_S n (by exact_mod_cast hn)

theorem a_lt_R0 (n : ℕ) (hn : n < 2) : a n = b n := by
  have h : (List.range 2).map a = (List.range 2).map b := by
    rw [small_vals]
    decide +kernel
  exact List.map_inj_left.1 h n (List.mem_range.2 hn)

/-- The coordination sequence in closed form. -/
theorem a_eq_b (n : ℕ) : a n = b n := by
  rcases (show n < 2 ∨ (2 ≤ n ∧ n < 4) ∨ 4 ≤ n by omega) with h | ⟨h1, h2⟩ | h
  · exact a_lt_R0 n h
  · rw [a_eq_cnt n h1, cnt_small _ (by omega)]
    exact small_ok n h1 h2
  · have h1 := a_eq_S n h
    rw [S_eq_b n h] at h1
    exact_mod_cast h1

theorem dconst_base : ∀ r : ℕ, r < 20 → [84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84].getD r 0 = 84 := by
  decide +kernel
theorem dv_const : ∀ t : ℕ, dv t = 84 := by
  intro t
  rw [dv]
  exact dconst_base _ (Nat.mod_lt _ (by norm_num))

/-- The step a(n + 20) = a(n) + 84 for n ≥ 2. -/
theorem a_step (n : ℕ) (hn : 2 ≤ n) : a (n + 20) = a n + 84 := by
  rw [a_eq_b, a_eq_b, b_step n hn, dv_const]

/-- The closed form per residue of n mod 20, for n ≥ 2. -/
theorem a_closed (k : ℕ) :
    a (20 * k + 2) = 84 * k + 8 ∧
    a (20 * k + 3) = 84 * k + 14 ∧
    a (20 * k + 4) = 84 * k + 14 ∧
    a (20 * k + 5) = 84 * k + 22 ∧
    a (20 * k + 6) = 84 * k + 24 ∧
    a (20 * k + 7) = 84 * k + 34 ∧
    a (20 * k + 8) = 84 * k + 30 ∧
    a (20 * k + 9) = 84 * k + 38 ∧
    a (20 * k + 10) = 84 * k + 40 ∧
    a (20 * k + 11) = 84 * k + 50 ∧
    a (20 * k + 12) = 84 * k + 50 ∧
    a (20 * k + 13) = 84 * k + 54 ∧
    a (20 * k + 14) = 84 * k + 56 ∧
    a (20 * k + 15) = 84 * k + 66 ∧
    a (20 * k + 16) = 84 * k + 66 ∧
    a (20 * k + 17) = 84 * k + 74 ∧
    a (20 * k + 18) = 84 * k + 72 ∧
    a (20 * k + 19) = 84 * k + 82 ∧
    a (20 * k + 20) = 84 * k + 82 ∧
    a (20 * k + 21) = 84 * k + 90 := by
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [b, if_neg (show ¬ (20 * k + 2 < 2) by omega),
      show 20 * k + 2 - 2 = 20 * k by omega, dv, show (20 * k) / 20 = k by omega,
      show (20 * k) % 20 = 0 by omega]
    rfl
  · rw [b, if_neg (show ¬ (20 * k + 3 < 2) by omega),
      show 20 * k + 3 - 2 = 20 * k + 1 by omega, dv, show (20 * k + 1) / 20 = k by omega,
      show (20 * k + 1) % 20 = 1 by omega]
    rfl
  · rw [b, if_neg (show ¬ (20 * k + 4 < 2) by omega),
      show 20 * k + 4 - 2 = 20 * k + 2 by omega, dv, show (20 * k + 2) / 20 = k by omega,
      show (20 * k + 2) % 20 = 2 by omega]
    rfl
  · rw [b, if_neg (show ¬ (20 * k + 5 < 2) by omega),
      show 20 * k + 5 - 2 = 20 * k + 3 by omega, dv, show (20 * k + 3) / 20 = k by omega,
      show (20 * k + 3) % 20 = 3 by omega]
    rfl
  · rw [b, if_neg (show ¬ (20 * k + 6 < 2) by omega),
      show 20 * k + 6 - 2 = 20 * k + 4 by omega, dv, show (20 * k + 4) / 20 = k by omega,
      show (20 * k + 4) % 20 = 4 by omega]
    rfl
  · rw [b, if_neg (show ¬ (20 * k + 7 < 2) by omega),
      show 20 * k + 7 - 2 = 20 * k + 5 by omega, dv, show (20 * k + 5) / 20 = k by omega,
      show (20 * k + 5) % 20 = 5 by omega]
    rfl
  · rw [b, if_neg (show ¬ (20 * k + 8 < 2) by omega),
      show 20 * k + 8 - 2 = 20 * k + 6 by omega, dv, show (20 * k + 6) / 20 = k by omega,
      show (20 * k + 6) % 20 = 6 by omega]
    rfl
  · rw [b, if_neg (show ¬ (20 * k + 9 < 2) by omega),
      show 20 * k + 9 - 2 = 20 * k + 7 by omega, dv, show (20 * k + 7) / 20 = k by omega,
      show (20 * k + 7) % 20 = 7 by omega]
    rfl
  · rw [b, if_neg (show ¬ (20 * k + 10 < 2) by omega),
      show 20 * k + 10 - 2 = 20 * k + 8 by omega, dv, show (20 * k + 8) / 20 = k by omega,
      show (20 * k + 8) % 20 = 8 by omega]
    rfl
  · rw [b, if_neg (show ¬ (20 * k + 11 < 2) by omega),
      show 20 * k + 11 - 2 = 20 * k + 9 by omega, dv, show (20 * k + 9) / 20 = k by omega,
      show (20 * k + 9) % 20 = 9 by omega]
    rfl
  · rw [b, if_neg (show ¬ (20 * k + 12 < 2) by omega),
      show 20 * k + 12 - 2 = 20 * k + 10 by omega, dv, show (20 * k + 10) / 20 = k by omega,
      show (20 * k + 10) % 20 = 10 by omega]
    rfl
  · rw [b, if_neg (show ¬ (20 * k + 13 < 2) by omega),
      show 20 * k + 13 - 2 = 20 * k + 11 by omega, dv, show (20 * k + 11) / 20 = k by omega,
      show (20 * k + 11) % 20 = 11 by omega]
    rfl
  · rw [b, if_neg (show ¬ (20 * k + 14 < 2) by omega),
      show 20 * k + 14 - 2 = 20 * k + 12 by omega, dv, show (20 * k + 12) / 20 = k by omega,
      show (20 * k + 12) % 20 = 12 by omega]
    rfl
  · rw [b, if_neg (show ¬ (20 * k + 15 < 2) by omega),
      show 20 * k + 15 - 2 = 20 * k + 13 by omega, dv, show (20 * k + 13) / 20 = k by omega,
      show (20 * k + 13) % 20 = 13 by omega]
    rfl
  · rw [b, if_neg (show ¬ (20 * k + 16 < 2) by omega),
      show 20 * k + 16 - 2 = 20 * k + 14 by omega, dv, show (20 * k + 14) / 20 = k by omega,
      show (20 * k + 14) % 20 = 14 by omega]
    rfl
  · rw [b, if_neg (show ¬ (20 * k + 17 < 2) by omega),
      show 20 * k + 17 - 2 = 20 * k + 15 by omega, dv, show (20 * k + 15) / 20 = k by omega,
      show (20 * k + 15) % 20 = 15 by omega]
    rfl
  · rw [b, if_neg (show ¬ (20 * k + 18 < 2) by omega),
      show 20 * k + 18 - 2 = 20 * k + 16 by omega, dv, show (20 * k + 16) / 20 = k by omega,
      show (20 * k + 16) % 20 = 16 by omega]
    rfl
  · rw [b, if_neg (show ¬ (20 * k + 19 < 2) by omega),
      show 20 * k + 19 - 2 = 20 * k + 17 by omega, dv, show (20 * k + 17) / 20 = k by omega,
      show (20 * k + 17) % 20 = 17 by omega]
    rfl
  · rw [b, if_neg (show ¬ (20 * k + 20 < 2) by omega),
      show 20 * k + 20 - 2 = 20 * k + 18 by omega, dv, show (20 * k + 18) / 20 = k by omega,
      show (20 * k + 18) % 20 = 18 by omega]
    rfl
  · rw [b, if_neg (show ¬ (20 * k + 21 < 2) by omega),
      show 20 * k + 21 - 2 = 20 * k + 19 by omega, dv, show (20 * k + 19) / 20 = k by omega,
      show (20 * k + 19) % 20 = 19 by omega]
    rfl

/-- Controls: the entry's data a(0..49). -/
theorem controls : (List.range 50).map a =
    [1, 4, 8, 14, 14, 22, 24, 34, 30, 38, 40, 50, 50, 54, 56, 66, 66, 74, 72, 82, 82, 90, 92, 98, 98, 106, 108, 118, 114, 122, 124, 134, 134, 138, 140, 150, 150, 158, 156, 166, 166, 174, 176, 182, 182, 190, 192, 202, 198, 206] := by
  rw [show a = b from funext a_eq_b]
  decide +kernel

/-- The steps satisfy the recurrence, on one period of the residues. -/
theorem drec_base : ∀ t : ℕ, t < 20 → (dv (t + 9) : ℤ) = (dv (t + 5) : ℤ) + (dv (t + 4) : ℤ) - (dv (t + 0) : ℤ) := by
  decide +kernel

theorem drec (t : ℕ) : (dv (t + 9) : ℤ) = (dv (t + 5) : ℤ) + (dv (t + 4) : ℤ) - (dv (t + 0) : ℤ) := by
  have e : ∀ o : ℕ, dv (t + o) = dv (t % 20 + o) := fun o => by
    rw [dv, dv, Nat.mod_add_mod]
  rw [e 0, e 4, e 5, e 9]
  exact drec_base (t % 20) (Nat.mod_lt _ (by norm_num))

/-- The recurrence on its first 20 terms, by the kernel. -/
theorem recur_base : ∀ q : ℕ, q < 20 → (b (q + 11) : ℤ) = b (q + 7) + b (q + 6) - b (q + 2) := by
  decide +kernel

theorem b_recur (q : ℕ) : (b (q + 11) : ℤ) = b (q + 7) + b (q + 6) - b (q + 2) := by
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    rcases (show q < 20 ∨ 20 ≤ q by omega) with hq | hq
    · exact recur_base q hq
    · obtain ⟨v, rfl⟩ : ∃ v, q = v + 20 := ⟨q - 20, by omega⟩
      have h0 : (b (v + 11) : ℤ) = b (v + 7) + b (v + 6) - b (v + 2) := ih (v + 0) (by omega)
      have s2 : b (v + 22) = b (v + 2) + dv (v + 0) := by
        have h := b_step (v + 2) (by omega)
        rw [show v + 2 + 20 = v + 22 by omega,
          show v + 2 - 2 = v + 0 by omega] at h
        exact h
      have s6 : b (v + 26) = b (v + 6) + dv (v + 4) := by
        have h := b_step (v + 6) (by omega)
        rw [show v + 6 + 20 = v + 26 by omega,
          show v + 6 - 2 = v + 4 by omega] at h
        exact h
      have s7 : b (v + 27) = b (v + 7) + dv (v + 5) := by
        have h := b_step (v + 7) (by omega)
        rw [show v + 7 + 20 = v + 27 by omega,
          show v + 7 - 2 = v + 5 by omega] at h
        exact h
      have s11 : b (v + 31) = b (v + 11) + dv (v + 9) := by
        have h := b_step (v + 11) (by omega)
        rw [show v + 11 + 20 = v + 31 by omega,
          show v + 11 - 2 = v + 9 by omega] at h
        exact h
      have hd := drec v
      show (b (v + 31) : ℤ) = b (v + 27) + b (v + 26) - b (v + 22)
      omega

/-- The recurrence. -/
theorem recur : ∀ n : ℕ, 10 < n → (a n : ℤ) = a (n - 4) + a (n - 5) - a (n - 9) := by
  intro n hn
  obtain ⟨q, rfl⟩ : ∃ q, n = q + 11 := ⟨n - 11, by omega⟩
  rw [show q + 11 - 4 = q + 7 by omega, show q + 11 - 5 = q + 6 by omega, show q + 11 - 9 = q + 2 by omega]
  simp only [a_eq_b]
  exact b_recur q

theorem bv0 : b 0 = 1 := by decide

theorem bv1 : b 1 = 4 := by decide

theorem bv2 : b 2 = 8 := by decide

theorem bv3 : b 3 = 14 := by decide

theorem bv4 : b 4 = 14 := by decide

theorem bv5 : b 5 = 22 := by decide

theorem bv6 : b 6 = 24 := by decide

theorem bv7 : b 7 = 34 := by decide

theorem bv8 : b 8 = 30 := by decide

theorem bv9 : b 9 = 38 := by decide

theorem bv10 : b 10 = 40 := by decide

open PowerSeries in
/-- The generating function. -/
theorem gf : PowerSeries.mk (fun n => (a n : ℚ)) * (X ^ 9 - X ^ 5 - X ^ 4 + 1) =
      -2 * X ^ 10 + 3 * X ^ 9 + 2 * X ^ 8 + 12 * X ^ 7 + 12 * X ^ 6 + 17 * X ^ 5 + 13 * X ^ 4 + 14 * X ^ 3 + 8 * X ^ 2 + 4 * X + 1 := by
  set A : ℚ⟦X⟧ := PowerSeries.mk (fun n => (a n : ℚ)) with hA
  have e1 : A * (X ^ 9 - X ^ 5 - X ^ 4 + 1) = C 1 * A - C 1 * (A * X ^ 4) - C 1 * (A * X ^ 5) + C 1 * (A * X ^ 9) := by
    simp only [map_one]
    ring
  have e2 : (-2 * X ^ 10 + 3 * X ^ 9 + 2 * X ^ 8 + 12 * X ^ 7 + 12 * X ^ 6 + 17 * X ^ 5 + 13 * X ^ 4 + 14 * X ^ 3 + 8 * X ^ 2 + 4 * X + 1 : ℚ⟦X⟧) = C 1 + X ^ 1 * C 4 + X ^ 2 * C 8 + X ^ 3 * C 14 + X ^ 4 * C 13 + X ^ 5 * C 17 + X ^ 6 * C 12 + X ^ 7 * C 12 + X ^ 8 * C 2 + X ^ 9 * C 3 - X ^ 10 * C 2 := by
    simp only [map_ofNat, map_one]
    ring
  rw [e1, e2]
  ext n
  have hc : ∀ k, coeff k A = (b k : ℚ) := fun k => by rw [hA, coeff_mk, a_eq_b]
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_C, coeff_X_pow, coeff_mul_X_pow',
    coeff_C, hc]
  rcases Nat.lt_or_ge n 11 with hn | hn
  · interval_cases n <;> norm_num [bv0, bv1, bv2, bv3, bv4, bv5, bv6, bv7, bv8, bv9, bv10]
  · obtain ⟨q, rfl⟩ : ∃ q, n = q + 11 := ⟨n - 11, by omega⟩
    have h : (b (q + 11) : ℤ) = b (q + 7) + b (q + 6) - b (q + 2) := b_recur (q + 0)
    have hq := congrArg (fun z : ℤ => (z : ℚ)) h
    push_cast at hq
    simp only [show q + 11 - 4 = q + 7 by omega, show q + 11 - 5 = q + 6 by omega, show q + 11 - 9 = q + 2 by omega, show 4 ≤ q + 11 by omega, show 5 ≤ q + 11 by omega, show 9 ≤ q + 11 by omega, show ¬ q + 11 = 0 by omega, show ¬ q + 11 = 1 by omega, show ¬ q + 11 = 2 by omega, show ¬ q + 11 = 3 by omega, show ¬ q + 11 = 4 by omega, show ¬ q + 11 = 5 by omega, show ¬ q + 11 = 6 by omega, show ¬ q + 11 = 7 by omega, show ¬ q + 11 = 8 by omega, show ¬ q + 11 = 9 by omega, show ¬ q + 11 = 10 by omega, if_true, if_false]
    linear_combination (1) * hq

end Count

open PowerSeries in
/-- The generating function. -/
theorem gf : PowerSeries.mk (fun n => (a n : ℚ)) * (X ^ 9 - X ^ 5 - X ^ 4 + 1) =
      -2 * X ^ 10 + 3 * X ^ 9 + 2 * X ^ 8 + 12 * X ^ 7 + 12 * X ^ 6 + 17 * X ^ 5 + 13 * X ^ 4 + 14 * X ^ 3 + 8 * X ^ 2 + 4 * X + 1 := Count.gf

/-- The recurrence. -/
theorem recur : ∀ n : ℕ, 10 < n → (a n : ℤ) = a (n - 4) + a (n - 5) - a (n - 9) := Count.recur

/-- Controls: the entry's data a(0..49). -/
theorem controls : (List.range 50).map a =
    [1, 4, 8, 14, 14, 22, 24, 34, 30, 38, 40, 50, 50, 54, 56, 66, 66, 74, 72, 82, 82, 90, 92, 98, 98, 106, 108, 118, 114, 122, 124, 134, 134, 138, 140, 150, 150, 158, 156, 166, 166, 174, 176, 182, 182, 190, 192, 202, 198, 206] := Count.controls

/-- The step a(n + 20) = a(n) + 84 for n ≥ 2. -/
theorem a_step (n : ℕ) (hn : 2 ≤ n) : a (n + 20) = a n + 84 := Count.a_step n hn

/-- The closed form per residue of n mod 20, for n ≥ 2. -/
theorem a_closed (k : ℕ) :
    a (20 * k + 2) = 84 * k + 8 ∧
    a (20 * k + 3) = 84 * k + 14 ∧
    a (20 * k + 4) = 84 * k + 14 ∧
    a (20 * k + 5) = 84 * k + 22 ∧
    a (20 * k + 6) = 84 * k + 24 ∧
    a (20 * k + 7) = 84 * k + 34 ∧
    a (20 * k + 8) = 84 * k + 30 ∧
    a (20 * k + 9) = 84 * k + 38 ∧
    a (20 * k + 10) = 84 * k + 40 ∧
    a (20 * k + 11) = 84 * k + 50 ∧
    a (20 * k + 12) = 84 * k + 50 ∧
    a (20 * k + 13) = 84 * k + 54 ∧
    a (20 * k + 14) = 84 * k + 56 ∧
    a (20 * k + 15) = 84 * k + 66 ∧
    a (20 * k + 16) = 84 * k + 66 ∧
    a (20 * k + 17) = 84 * k + 74 ∧
    a (20 * k + 18) = 84 * k + 72 ∧
    a (20 * k + 19) = 84 * k + 82 ∧
    a (20 * k + 20) = 84 * k + 82 ∧
    a (20 * k + 21) = 84 * k + 90 := Count.a_closed k

open PowerSeries in
/-- main of the statement, word for word. -/
theorem conjecture :
    PowerSeries.mk (fun n => (a n : ℚ)) * (X ^ 9 - X ^ 5 - X ^ 4 + 1) =
      -2 * X ^ 10 + 3 * X ^ 9 + 2 * X ^ 8 + 12 * X ^ 7 + 12 * X ^ 6 + 17 * X ^ 5 + 13 * X ^ 4 + 14 * X ^ 3 + 8 * X ^ 2 + 4 * X + 1 ∧
    ∀ n : ℕ, 10 < n → (a n : ℤ) = a (n - 4) + a (n - 5) - a (n - 9) :=
  ⟨gf, recur⟩

end OMA.S_oeis_a312226

theorem OMA.solution : type_of% @OMA.S_oeis_a312226.main :=
  OMA.S_oeis_a312226.conjecture
