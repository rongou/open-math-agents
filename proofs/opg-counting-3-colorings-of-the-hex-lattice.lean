import OMAStatements.S_opg_counting_3_colorings_of_the_hex_lattice

/-!
# Counting 3-colorings of the hex lattice: the limit exists

Problem: Counting 3-colorings of the hex lattice (Open Problem Garden). Credit: @PipeCruz.

Proof outline (elementary).
* The torus `Pt n` is identified with the fundamental domain `[0, 3n) × [0, n)` (basis `(3n, 0), (n, n)` of `Λ n`).
* Boxes: `Zb a` counts the proper colorings of the `a × a` axial parallelogram of the honeycomb.
* Upper bound: restricting to `⌊3n/m⌋ ⌊n/m⌋` disjoint boxes of side `m` and to the `O(mn)` leftover vertices is
  injective.
* Lower bound: boxes of side `a` at spacing `a + 2` extend to the whole torus by an explicit rule (non-box up
  triangles get `0`, or `1` next to a box vertex coloured `0`; non-box down triangles get a colour avoiding their
  three neighbours), so `Zb a ^ (number of boxes) ≤ numColorings n`.
* Hence `log numColorings n / (6 n^2)` tends to `inf_a log (Zb a) / (2 a^2)`.
-/

namespace HexProof
open OMA.S_opg_counting_3_colorings_of_the_hex_lattice

lemma mem_Λ_of (n : ℕ) (k l : ℤ) : ((3*n*k + n*l : ℤ), (n*l : ℤ)) ∈ Λ n := by
  have h1 : (((2 * n : ℕ) : ℤ), -((n:ℕ) : ℤ)) ∈ Λ n := AddSubgroup.subset_closure (by simp)
  have h2 : (((n:ℕ) : ℤ), ((n:ℕ) : ℤ)) ∈ Λ n := AddSubgroup.subset_closure (by simp)
  have h3 := AddSubgroup.add_mem _ h1 h2
  have e : ((3*n*k + n*l : ℤ), (n*l : ℤ)) =
      k • ((((2 * n : ℕ) : ℤ), -((n:ℕ) : ℤ)) + (((n:ℕ) : ℤ), ((n:ℕ) : ℤ))) + l • (((n:ℕ) : ℤ), ((n:ℕ) : ℤ)) := by
    ext <;> simp <;> ring
  rw [e]
  exact AddSubgroup.add_mem _ (AddSubgroup.zsmul_mem _ h3 k) (AddSubgroup.zsmul_mem _ h2 l)

lemma dvd_of_mem_Λ (n : ℕ) (p : ℤ × ℤ) (h : p ∈ Λ n) : (n:ℤ) ∣ p.2 ∧ (3*n:ℤ) ∣ p.1 - p.2 := by
  induction h using AddSubgroup.closure_induction with
  | mem x hx =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · refine ⟨⟨-1, by push_cast; ring⟩, ⟨1, by push_cast; ring⟩⟩
    · simp
  | zero => simp
  | add x y _ _ hx hy =>
    refine ⟨?_, ?_⟩
    · simpa using dvd_add hx.1 hy.1
    · simp only [Prod.fst_add, Prod.snd_add]
      rw [show x.1 + y.1 - (x.2 + y.2) = (x.1 - x.2) + (y.1 - y.2) by ring]
      exact dvd_add hx.2 hy.2
  | neg x _ hx =>
    refine ⟨by simpa using hx.1, ?_⟩
    simp only [Prod.fst_neg, Prod.snd_neg]
    rw [show -x.1 - -x.2 = -(x.1 - x.2) by ring]
    exact hx.2.neg_right

/-- canonical representative in the fundamental domain [0,3n) × [0,n) -/
def red (n : ℕ) (p : ℤ × ℤ) : ℕ × ℕ :=
  (((p.1 - n*(p.2 / n)) % (3*n)).toNat, (p.2 % n).toNat)

lemma red_eq_of_sub (n : ℕ) (p p' : ℤ × ℤ) (h : p - p' ∈ Λ n) : red n p = red n p' := by
  obtain ⟨⟨l, hl⟩, ⟨k, hk⟩⟩ := dvd_of_mem_Λ n _ h
  simp only [Prod.fst_sub, Prod.snd_sub] at hl hk
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp at hl hk
    have : p = p' := Prod.ext (by linarith) (by linarith)
    rw [this]
  have hn' : (n:ℤ) ≠ 0 := by omega
  have e2 : p.2 = p'.2 + n * l := by linarith
  have ed : p.2 / n = p'.2 / n + l := by rw [e2, Int.add_mul_ediv_left _ _ hn']
  unfold red
  congr 2
  · rw [ed]
    have : p.1 - n * (p'.2 / n + l) = (p'.1 - n * (p'.2 / n)) + (3*n) * k := by grind
    rw [this, Int.add_mul_emod_self_left]
  · aesop

/-- representative of a torus point -/
def rep (n : ℕ) (x : Pt n) : ℕ × ℕ :=
  Quotient.liftOn' x (red n) (fun a b hab => by
    have h := (QuotientAddGroup.leftRel_apply).1 hab
    have : a - b ∈ Λ n := by
      have := AddSubgroup.neg_mem _ h
      simpa [sub_eq_add_neg, add_comm] using this
    exact red_eq_of_sub n a b this)

/-- the torus point with FD coordinates (q, r) -/
def P (n q r : ℕ) : Pt n := QuotientAddGroup.mk ((q : ℤ), (r : ℤ))

lemma rep_mk (n : ℕ) (p : ℤ × ℤ) : rep n (QuotientAddGroup.mk p) = red n p := rfl

lemma red_fd (n q r : ℕ) (hq : q < 3*n) (hr : r < n) : red n ((q:ℤ), (r:ℤ)) = (q, r) := by
  unfold red
  have h1 : (r:ℤ) / n = 0 := Int.ediv_eq_zero_of_lt (by positivity) (by exact_mod_cast hr)
  have h2 : (r:ℤ) % n = r := Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hr)
  simp only [h1, h2, mul_zero, sub_zero]
  have h3 : (q:ℤ) % (3*n) = q := Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hq)
  grind

lemma rep_P (n q r : ℕ) (hq : q < 3*n) (hr : r < n) : rep n (P n q r) = (q, r) := red_fd n q r hq hr

lemma red_lt (n : ℕ) (hn : 0 < n) (p : ℤ × ℤ) : (red n p).1 < 3*n ∧ (red n p).2 < n := by
  have hn' : (0:ℤ) < n := by exact_mod_cast hn
  unfold red
  constructor
  · have a := Int.emod_nonneg (p.1 - n*(p.2 / n)) (show (3*n:ℤ) ≠ 0 by omega)
    have b := Int.emod_lt_of_pos (p.1 - n*(p.2 / n)) (show (0:ℤ) < 3*n by omega)
    simp only
    omega
  · have a := Int.emod_nonneg p.2 (show (n:ℤ) ≠ 0 by omega)
    have b := Int.emod_lt_of_pos p.2 hn'
    simp only
    omega

lemma P_red (n : ℕ) (hn : 0 < n) (p : ℤ × ℤ) : P n (red n p).1 (red n p).2 = QuotientAddGroup.mk p := by
  unfold P
  rw [QuotientAddGroup.eq]
  have a := Int.emod_nonneg (p.1 - n*(p.2 / n)) (show (3*n:ℤ) ≠ 0 by omega)
  have b := Int.emod_nonneg p.2 (show (n:ℤ) ≠ 0 by omega)
  unfold red
  simp only [Int.toNat_of_nonneg a, Int.toNat_of_nonneg b]
  have e1 := Int.emod_add_mul_ediv (p.1 - n*(p.2 / n)) (3*n)
  have e2 := Int.emod_add_mul_ediv p.2 n
  have := mem_Λ_of n ((p.1 - n*(p.2 / n)) / (3*n)) (p.2 / n)
  convert this using 1
  ext
  · grind [Prod.fst_add, Prod.fst_neg]
  · grind [Prod.snd_add, Prod.snd_neg]

lemma P_rep (n : ℕ) (hn : 0 < n) (x : Pt n) : P n (rep n x).1 (rep n x).2 = x := by
  induction x using QuotientAddGroup.induction_on with
  | H p => rw [rep_mk]; exact P_red n hn p

lemma rep_lt (n : ℕ) (hn : 0 < n) (x : Pt n) : (rep n x).1 < 3*n ∧ (rep n x).2 < n := by
  induction x using QuotientAddGroup.induction_on with
  | H p => rw [rep_mk]; exact red_lt n hn p

def ptEquiv (n : ℕ) (hn : 0 < n) : Pt n ≃ Fin (3*n) × Fin n where
  toFun x := (⟨(rep n x).1, (rep_lt n hn x).1⟩, ⟨(rep n x).2, (rep_lt n hn x).2⟩)
  invFun y := P n y.1 y.2
  left_inv x := P_rep n hn x
  right_inv y := by
    have := rep_P n y.1 y.2 y.1.2 y.2.2
    grind

lemma card_V (n : ℕ) (hn : 0 < n) : Nat.card (V n) = 6 * n ^ 2 := by
  rw [Nat.card_prod, Nat.card_congr (ptEquiv n hn)]
  simp [Nat.card_eq_fintype_card]
  ring

instance (n : ℕ) [NeZero n] : Finite (Pt n) := Finite.of_equiv _ (ptEquiv n (NeZero.pos n)).symm


/-! ## neighbours in FD coordinates -/

lemma P_eq_iff (n q r q' r' : ℕ) : P n q r = P n q' r' ↔ ((q:ℤ) - q', (r:ℤ) - r') ∈ Λ n := by
  unfold P; rw [QuotientAddGroup.eq]
  constructor
  · intro h; have := AddSubgroup.neg_mem _ h; convert this using 1; ext <;> simp <;> ring
  · intro h; have := AddSubgroup.neg_mem _ h; convert this using 1; ext <;> simp <;> ring

lemma mk_sub_e₁ (n : ℕ) (p : ℤ × ℤ) :
    (QuotientAddGroup.mk p : Pt n) - e₁ n = QuotientAddGroup.mk (p.1 - 1, p.2) := by
  unfold e₁; rw [← QuotientAddGroup.mk_sub]; congr 1; ext <;> simp
lemma mk_add_e₁ (n : ℕ) (p : ℤ × ℤ) :
    (QuotientAddGroup.mk p : Pt n) + e₁ n = QuotientAddGroup.mk (p.1 + 1, p.2) := by
  unfold e₁; rw [← QuotientAddGroup.mk_add]; congr 1; ext <;> simp
lemma mk_sub_e₂ (n : ℕ) (p : ℤ × ℤ) :
    (QuotientAddGroup.mk p : Pt n) - e₂ n = QuotientAddGroup.mk (p.1, p.2 - 1) := by
  unfold e₂; rw [← QuotientAddGroup.mk_sub]; congr 1; ext <;> simp
lemma mk_add_e₂ (n : ℕ) (p : ℤ × ℤ) :
    (QuotientAddGroup.mk p : Pt n) + e₂ n = QuotientAddGroup.mk (p.1, p.2 + 1) := by
  unfold e₂; rw [← QuotientAddGroup.mk_add]; congr 1; ext <;> simp

lemma P_succ_sub_e₁ (n q r : ℕ) : P n (q+1) r - e₁ n = P n q r := by simp [P, mk_sub_e₁]
lemma P_succ_sub_e₂ (n q r : ℕ) : P n q (r+1) - e₂ n = P n q r := by simp [P, mk_sub_e₂]

/-- cyclic predecessor / successor in `[0, L)` -/
def pr (L q : ℕ) : ℕ := if q = 0 then L - 1 else q - 1
def sc (L q : ℕ) : ℕ := if q + 1 = L then 0 else q + 1

lemma pr_lt (L q : ℕ) (h : q < L) : pr L q < L := by unfold pr; split_ifs <;> omega
lemma sc_lt (L q : ℕ) (h : q < L) : sc L q < L := by unfold sc; split_ifs <;> omega

section nb
variable (n : ℕ) (hn : 0 < n) (x : Pt n)
include hn

lemma rep_sub_e₁ : rep n (x - e₁ n) = (pr (3*n) (rep n x).1, (rep n x).2) := by
  obtain ⟨h1, h2⟩ := rep_lt n hn x
  conv_lhs => rw [← P_rep n hn x]
  set q := (rep n x).1; set r := (rep n x).2
  unfold P; rw [mk_sub_e₁]
  unfold pr; split_ifs with hq
  · have : (QuotientAddGroup.mk (((q:ℕ):ℤ) - 1, ((r:ℕ):ℤ)) : Pt n) = P n (3*n-1) r := by
      unfold P; rw [QuotientAddGroup.eq]
      have := mem_Λ_of n 1 0
      convert this using 1; ext <;> simp [hq] <;> omega
    rw [this, rep_P n _ _ (by omega) h2]
  · have : (QuotientAddGroup.mk (((q:ℕ):ℤ) - 1, ((r:ℕ):ℤ)) : Pt n) = P n (q-1) r := by
      unfold P; congr 1; ext <;> simp; omega
    rw [this, rep_P n _ _ (by omega) h2]

lemma rep_add_e₁ : rep n (x + e₁ n) = (sc (3*n) (rep n x).1, (rep n x).2) := by
  obtain ⟨h1, h2⟩ := rep_lt n hn x
  conv_lhs => rw [← P_rep n hn x]
  set q := (rep n x).1; set r := (rep n x).2
  unfold P; rw [mk_add_e₁]
  unfold sc; split_ifs with hq
  · have : (QuotientAddGroup.mk (((q:ℕ):ℤ) + 1, ((r:ℕ):ℤ)) : Pt n) = P n 0 r := by
      unfold P; rw [QuotientAddGroup.eq]
      have := mem_Λ_of n (-1) 0
      convert this using 1; ext <;> simp <;> omega
    rw [this, rep_P n _ _ (by omega) h2]
  · have : (QuotientAddGroup.mk (((q:ℕ):ℤ) + 1, ((r:ℕ):ℤ)) : Pt n) = P n (q+1) r := by
      unfold P; congr 1
    rw [this, rep_P n _ _ (by omega) h2]

lemma rep_sub_e₂_pos (h : (rep n x).2 ≠ 0) : rep n (x - e₂ n) = ((rep n x).1, (rep n x).2 - 1) := by
  obtain ⟨h1, h2⟩ := rep_lt n hn x
  conv_lhs => rw [← P_rep n hn x]
  set q := (rep n x).1; set r := (rep n x).2
  unfold P; rw [mk_sub_e₂]
  have : (QuotientAddGroup.mk (((q:ℕ):ℤ), ((r:ℕ):ℤ) - 1) : Pt n) = P n q (r-1) := by grind [P]
  rw [this, rep_P n _ _ h1 (by omega)]

lemma rep_sub_e₂_zero (h : (rep n x).2 = 0) : (rep n (x - e₂ n)).2 = n - 1 := by
  conv_lhs => rw [← P_rep n hn x]
  unfold P; rw [mk_sub_e₂, rep_mk]
  simp only [h]
  unfold red
  have : ((0:ℕ):ℤ) - 1 = ((n:ℤ) - 1) + n * (-1) := by push_cast; ring
  simp only
  rw [this, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
  simp

lemma rep_add_e₂_lt (h : (rep n x).2 + 1 < n) : rep n (x + e₂ n) = ((rep n x).1, (rep n x).2 + 1) := by
  obtain ⟨h1, h2⟩ := rep_lt n hn x
  conv_lhs => rw [← P_rep n hn x]
  set q := (rep n x).1; set r := (rep n x).2
  unfold P; rw [mk_add_e₂]
  have : (QuotientAddGroup.mk (((q:ℕ):ℤ), ((r:ℕ):ℤ) + 1) : Pt n) = P n q (r+1) := by tauto
  rw [this, rep_P n _ _ h1 h]

lemma rep_add_e₂_top (h : (rep n x).2 + 1 = n) : (rep n (x + e₂ n)).2 = 0 := by
  conv_lhs => rw [← P_rep n hn x]
  unfold P; rw [mk_add_e₂, rep_mk]
  unfold red
  have : (((rep n x).2 : ℕ):ℤ) + 1 = 0 + n * 1 := by push_cast; omega
  simp only
  rw [this, Int.add_mul_emod_self_left]
  simp

end nb

/-! ## 1D box sets -/

/-- `q` lies in one of the intervals `[i m, i m + a)`, `i < L / m` -/
def inS (L m a q : ℕ) : Prop := q / m < L / m ∧ q % m < a

instance (L m a q : ℕ) : Decidable (inS L m a q) := by unfold inS; infer_instance

lemma dm (m i s : ℕ) (h : s < m) : (m*i+s)/m = i ∧ (m*i+s)%m = s := by
  have hm : 0 < m := by omega
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt h]; simp
  · rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]

section oneD
variable {L m a : ℕ} (hm : a + 2 ≤ m)
include hm

lemma inS_lt {q : ℕ} (h : inS L m a q) : q + 2 < L := by
  obtain ⟨h1, h2⟩ := h
  have e := Nat.div_add_mod q m
  have e2 := Nat.div_add_mod L m
  have : m * (q / m) + m ≤ m * (L / m) := by nlinarith
  omega

lemma inS_gap {q : ℕ} (h0 : inS L m a q) (h1 : ¬ inS L m a (q+1)) : ¬ inS L m a (q+2) := by
  obtain ⟨i0, s0⟩ := h0
  have e := Nat.div_add_mod q m
  set i := q / m; set s := q % m
  have d1 := dm m i (s+1) (by omega)
  have d2 := dm m i (s+2) (by omega)
  unfold inS at *
  grind

lemma inS_succ {q : ℕ} (h0 : inS L m a q) (h1 : inS L m a (q+1)) :
    (q+1) / m = q / m ∧ (q+1) % m = q % m + 1 := by
  obtain ⟨i0, s0⟩ := h0
  have e := Nat.div_add_mod q m
  have d1 := dm m (q/m) (q % m + 1) (by omega)
  rw [show q + 1 = m * (q/m) + (q % m + 1) by omega]
  exact d1

/-- cyclic gap: no pattern in, out, in -/
lemma inS_cyc (hL : L ≠ 0) {q : ℕ} (hq : q < L) (h0 : inS L m a (pr L q)) (h1 : ¬ inS L m a q) :
    ¬ inS L m a (sc L q) := by
  unfold pr at h0; unfold sc
  split_ifs at h0 with hq0
  · have := inS_lt hm h0; omega
  · split_ifs with hq1
    · have := inS_lt hm h0; omega
    · intro h2
      have := inS_gap hm (q := q - 1) h0 (by rwa [show q - 1 + 1 = q by omega])
      exact this (by rwa [show q - 1 + 2 = q + 1 by omega])

end oneD


/-! ## the box set on the torus and the geometric claims -/

def Bx (n m a : ℕ) (x : Pt n) : Prop := inS (3*n) m a (rep n x).1 ∧ inS n m a (rep n x).2

instance (n m a : ℕ) (x : Pt n) : Decidable (Bx n m a x) := by unfold Bx; infer_instance

section claims
variable {n m a : ℕ} (hn : 0 < n) (hm : a + 2 ≤ m) (x : Pt n)
include hn hm

lemma claimA_up (hx : ¬ Bx n m a x) : ¬ (Bx n m a (x - e₁ n) ∧ Bx n m a (x - e₂ n)) := by
  rintro ⟨h1, h2⟩
  unfold Bx at *
  rw [rep_sub_e₁ n hn] at h1
  by_cases hr : (rep n x).2 = 0
  · have := rep_sub_e₂_zero n hn x hr
    rw [this] at h2; have := inS_lt hm h2.2; omega
  · rw [rep_sub_e₂_pos n hn x hr] at h2
    exact hx ⟨h2.1, h1.2⟩

lemma claimA_dn (hx : ¬ Bx n m a x) : ¬ (Bx n m a (x + e₁ n) ∧ Bx n m a (x + e₂ n)) := by
  rintro ⟨h1, h2⟩
  unfold Bx at *
  rw [rep_add_e₁ n hn] at h1
  have hr := (rep_lt n hn x).2
  by_cases hr' : (rep n x).2 + 1 < n
  · rw [rep_add_e₂_lt n hn x hr'] at h2
    exact hx ⟨h2.1, h1.2⟩
  · have := inS_lt hm h1.2; omega

lemma claimB1 (hx : ¬ Bx n m a x) (h : Bx n m a (x + e₁ n)) :
    ¬ Bx n m a (x - e₁ n) ∧ ¬ Bx n m a (x - e₂ n) ∧ ¬ Bx n m a (x + e₂ n - e₁ n) := by
  unfold Bx at *
  rw [rep_add_e₁ n hn] at h
  have hq := (rep_lt n hn x).1
  have hr := (rep_lt n hn x).2
  have hq' : ¬ inS (3*n) m a (rep n x).1 := fun hh => hx ⟨hh, h.2⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [rep_sub_e₁ n hn]
    exact fun hh => inS_cyc hm (by omega) hq hh.1 hq' h.1
  · by_cases hr0 : (rep n x).2 = 0
    · rw [rep_sub_e₂_zero n hn x hr0]; intro hh; have := inS_lt hm hh.2; omega
    · rw [rep_sub_e₂_pos n hn x hr0]; exact fun hh => hq' hh.1
  · by_cases hr' : (rep n x).2 + 1 < n
    · rw [rep_sub_e₁ n hn, rep_add_e₂_lt n hn x hr']
      exact fun hh => inS_cyc hm (by omega) hq hh.1 hq' h.1
    · have := inS_lt hm h.2; omega

lemma claimB2 (hx : ¬ Bx n m a x) (h : Bx n m a (x + e₂ n)) :
    ¬ Bx n m a (x - e₁ n) ∧ ¬ Bx n m a (x - e₂ n) ∧ ¬ Bx n m a (x + e₁ n - e₂ n) := by
  have hr := (rep_lt n hn x).2
  have hq := (rep_lt n hn x).1
  have hx1 : rep n (x + e₁ n) = (sc (3*n) (rep n x).1, (rep n x).2) := rep_add_e₁ n hn x
  -- the point (x + e₁) - e₂ has row (rep x).2 - 1, or n - 1
  by_cases hr' : (rep n x).2 + 1 < n
  · unfold Bx at *
    rw [rep_add_e₂_lt n hn x hr'] at h
    have hr0' : ¬ inS n m a (rep n x).2 := fun hh => hx ⟨h.1, hh⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [rep_sub_e₁ n hn]; exact fun hh => hr0' hh.2
    · by_cases hr0 : (rep n x).2 = 0
      · rw [rep_sub_e₂_zero n hn x hr0]; intro hh; have := inS_lt hm hh.2; omega
      · rw [rep_sub_e₂_pos n hn x hr0]; intro hh
        have := inS_gap hm hh.2 (by rwa [show (rep n x).2 - 1 + 1 = (rep n x).2 by omega])
        exact this (by rw [show (rep n x).2 - 1 + 2 = (rep n x).2 + 1 by omega]; exact h.2)
    · by_cases hr0 : (rep n x).2 = 0
      · have h0 : (rep n (x + e₁ n)).2 = 0 := by rw [hx1]; exact hr0
        rw [rep_sub_e₂_zero n hn _ h0]; intro hh; have := inS_lt hm hh.2; omega
      · have h0 : (rep n (x + e₁ n)).2 ≠ 0 := by rw [hx1]; exact hr0
        rw [rep_sub_e₂_pos n hn _ h0, hx1]; intro hh
        have := inS_gap hm hh.2 (by rwa [show (rep n x).2 - 1 + 1 = (rep n x).2 by omega])
        exact this (by rw [show (rep n x).2 - 1 + 2 = (rep n x).2 + 1 by omega]; exact h.2)
  · have htop : (rep n x).2 = n - 1 := by omega
    have bad : ∀ y : Pt n, (rep n y).2 = (rep n x).2 → ¬ Bx n m a (y - e₂ n) := by
      intro y hy hh
      unfold Bx at hh
      by_cases hr0 : (rep n y).2 = 0
      · rw [rep_sub_e₂_zero n hn _ hr0] at hh; have := inS_lt hm hh.2; omega
      · rw [rep_sub_e₂_pos n hn _ hr0] at hh; have := inS_lt hm hh.2; omega
    refine ⟨?_, bad x rfl, bad _ (by rw [hx1])⟩
    unfold Bx; rw [rep_sub_e₁ n hn]; intro hh; have := inS_lt hm hh.2; omega

/-- two adjacent box points (horizontally) lie in the same box -/
lemma same_e₁ (h1 : Bx n m a x) (h2 : Bx n m a (x - e₁ n)) :
    ∃ q, (rep n x).1 = q + 1 ∧ rep n (x - e₁ n) = (q, (rep n x).2) ∧
      (q+1) / m = q / m ∧ (q+1) % m = q % m + 1 := by
  unfold Bx at *
  rw [rep_sub_e₁ n hn] at h2 ⊢
  have hq := (rep_lt n hn x).1
  unfold pr at h2 ⊢
  split_ifs at h2 ⊢ with h0
  · have := inS_lt hm h2.1; omega
  · refine ⟨(rep n x).1 - 1, by omega, rfl, ?_⟩
    exact inS_succ hm h2.1 (by rw [show (rep n x).1 - 1 + 1 = (rep n x).1 by omega]; exact h1.1)

lemma same_e₂ (h1 : Bx n m a x) (h2 : Bx n m a (x - e₂ n)) :
    ∃ r, (rep n x).2 = r + 1 ∧ rep n (x - e₂ n) = ((rep n x).1, r) ∧
      (r+1) / m = r / m ∧ (r+1) % m = r % m + 1 := by
  unfold Bx at *
  by_cases hr0 : (rep n x).2 = 0
  · rw [rep_sub_e₂_zero n hn _ hr0] at h2; have := inS_lt hm h2.2; omega
  · rw [rep_sub_e₂_pos n hn _ hr0] at h2 ⊢
    refine ⟨(rep n x).2 - 1, by omega, rfl, ?_⟩
    exact inS_succ hm h2.2 (by rw [show (rep n x).2 - 1 + 1 = (rep n x).2 by omega]; exact h1.2)

end claims


/-! ## the box graph -/

abbrev BV (a : ℕ) := (Fin a × Fin a) × Bool

def BAdj (a : ℕ) (x y : BV a) : Prop :=
  (x.2 = true ∧ y.2 = false ∧ (y.1 = x.1 ∨ (y.1.1.val + 1 = x.1.1.val ∧ y.1.2 = x.1.2) ∨
    (y.1.1 = x.1.1 ∧ y.1.2.val + 1 = x.1.2.val))) ∨
  (y.2 = true ∧ x.2 = false ∧ (x.1 = y.1 ∨ (x.1.1.val + 1 = y.1.1.val ∧ x.1.2 = y.1.2) ∨
    (x.1.1 = y.1.1 ∧ x.1.2.val + 1 = y.1.2.val)))

def Proper (a : ℕ) (c : BV a → Fin 3) : Prop := ∀ x y, BAdj a x y → c x ≠ c y

lemma proper_up (a : ℕ) (c : BV a → Fin 3) (hc : Proper a c) (x y : BV a)
    (h : y.1 = x.1 ∨ (y.1.1.val + 1 = x.1.1.val ∧ y.1.2 = x.1.2) ∨
      (y.1.1 = x.1.1 ∧ y.1.2.val + 1 = x.1.2.val)) :
    c (x.1, true) ≠ c (y.1, false) := hc _ _ (Or.inl ⟨rfl, rfl, h⟩)

/-- the standard colouring: up 0, down 1 -/
lemma proper_std (a : ℕ) : Proper a (fun x => if x.2 then 0 else 1) := by
  rintro x y (⟨h1, h2, _⟩ | ⟨h1, h2, _⟩) <;> simp [h1, h2]

/-! ## the explicit extension -/

/-- the first colour (2, then 1, then 0) avoiding three colours -/
def avoid (u v w : Fin 3) : Fin 3 :=
  if u ≠ 2 ∧ v ≠ 2 ∧ w ≠ 2 then 2 else if u ≠ 1 ∧ v ≠ 1 ∧ w ≠ 1 then 1 else 0

lemma avoid_ne : ∀ u v w : Fin 3, (∃ k, u ≠ k ∧ v ≠ k ∧ w ≠ k) →
    avoid u v w ≠ u ∧ avoid u v w ≠ v ∧ avoid u v w ≠ w := by
  unfold avoid; decide

section ext
variable (n m a : ℕ) (β : ℕ × ℕ → BV a → Fin 3)

def idx (x : Pt n) : ℕ × ℕ := ((rep n x).1 / m, (rep n x).2 / m)
def off [NeZero a] (x : Pt n) : Fin a × Fin a := (Fin.ofNat a ((rep n x).1 % m), Fin.ofNat a ((rep n x).2 % m))
def col [NeZero a] (x : Pt n) (b : Bool) : Fin 3 := β (idx n m x) (off n m a x, b)

def upC [NeZero a] (x : Pt n) : Fin 3 :=
  if Bx n m a x then col n m a β x true
  else if (Bx n m a (x - e₁ n) ∧ col n m a β (x - e₁ n) false = 0) ∨
      (Bx n m a (x - e₂ n) ∧ col n m a β (x - e₂ n) false = 0) then 1 else 0

def dnC [NeZero a] (x : Pt n) : Fin 3 :=
  if Bx n m a x then col n m a β x false
  else avoid (upC n m a β x) (upC n m a β (x + e₁ n)) (upC n m a β (x + e₂ n))

def E [NeZero a] (x : V n) : Fin 3 := if x.2 then upC n m a β x.1 else dnC n m a β x.1

variable {n m a β} [NeZero a] (hn : 0 < n) (hm : a + 2 ≤ m) (hβ : ∀ ij, Proper a (β ij))
include hn hm

lemma upC_nb_ne2 (x : Pt n) (h : ¬ Bx n m a x) : upC n m a β x ≠ 2 := by grind [= upC]

lemma upC_zero (x : Pt n) (h : ¬ Bx n m a x) (h1 : ¬ Bx n m a (x - e₁ n))
    (h2 : ¬ Bx n m a (x - e₂ n)) : upC n m a β x = 0 := by
  unfold upC; simp [h, h1, h2]

lemma cover (d : Pt n) (hd : ¬ Bx n m a d) :
    ∃ k, upC n m a β d ≠ k ∧ upC n m a β (d + e₁ n) ≠ k ∧ upC n m a β (d + e₂ n) ≠ k := by
  by_cases h1 : Bx n m a (d + e₁ n)
  · obtain ⟨c1, c2, c3⟩ := claimB1 hn hm d hd h1
    have h2 : ¬ Bx n m a (d + e₂ n) := fun h2 => claimA_dn hn hm d hd ⟨h1, h2⟩
    rw [upC_zero hn hm d hd c1 c2,
      upC_zero hn hm (d + e₂ n) h2 c3 (by rwa [add_sub_cancel_right])]
    generalize upC n m a β (d + e₁ n) = g
    revert g; decide
  by_cases h2 : Bx n m a (d + e₂ n)
  · obtain ⟨c1, c2, c3⟩ := claimB2 hn hm d hd h2
    rw [upC_zero hn hm d hd c1 c2,
      upC_zero hn hm (d + e₁ n) h1 (by rwa [add_sub_cancel_right]) c3]
    generalize upC n m a β (d + e₂ n) = g
    revert g; decide
  exact ⟨2, upC_nb_ne2 hn hm d hd, upC_nb_ne2 hn hm _ h1, upC_nb_ne2 hn hm _ h2⟩

include hβ

lemma box_box (u d : Pt n) (hu : Bx n m a u) (hdb : Bx n m a d)
    (hd : d = u ∨ d = u - e₁ n ∨ d = u - e₂ n) : col n m a β u true ≠ col n m a β d false := by
  rcases hd with rfl | rfl | rfl
  · unfold col; exact proper_up a _ (hβ _) (off n m a d, true) (off n m a d, false) (Or.inl rfl)
  · obtain ⟨q, hq1, hq2, hq3, hq4⟩ := same_e₁ hn hm u hu hdb
    have hi : idx n m (u - e₁ n) = idx n m u := by simp [idx, hq2, hq1, hq3]
    unfold col; rw [hi]
    apply proper_up a _ (hβ _) (off n m a u, true) (off n m a (u - e₁ n), false)
    right; left
    unfold off; rw [hq2, hq1]
    have a1 := hdb.1; have a2 := hu.1
    rw [hq2] at a1; rw [hq1] at a2
    refine ⟨?_, rfl⟩
    simp only [Fin.val_ofNat]
    have : q % m < a := a1.2
    have : (q + 1) % m < a := a2.2
    rw [Nat.mod_eq_of_lt (by omega : q % m < a), Nat.mod_eq_of_lt (by omega : (q+1) % m < a)]
    omega
  · obtain ⟨r, hr1, hr2, hr3, hr4⟩ := same_e₂ hn hm u hu hdb
    have hi : idx n m (u - e₂ n) = idx n m u := by simp [idx, hr2, hr1, hr3]
    unfold col; rw [hi]
    apply proper_up a _ (hβ _) (off n m a u, true) (off n m a (u - e₂ n), false)
    right; right
    unfold off; rw [hr2, hr1]
    have a1 := hdb.2; have a2 := hu.2
    rw [hr2] at a1; rw [hr1] at a2
    refine ⟨rfl, ?_⟩
    simp only [Fin.val_ofNat]
    have : r % m < a := a1.2
    have : (r + 1) % m < a := a2.2
    rw [Nat.mod_eq_of_lt (by omega : r % m < a), Nat.mod_eq_of_lt (by omega : (r+1) % m < a)]
    omega

omit hβ in
lemma nb_box (u d : Pt n) (hu : ¬ Bx n m a u) (hdb : Bx n m a d)
    (hd : d = u - e₁ n ∨ d = u - e₂ n) : upC n m a β u ≠ col n m a β d false := by
  have hA := claimA_up hn hm u hu
  unfold upC; simp only [hu, if_false]
  rcases hd with rfl | rfl
  · grind
  · grind

lemma pair_ok (u d : Pt n) (hd : d = u ∨ d = u - e₁ n ∨ d = u - e₂ n) :
    upC n m a β u ≠ dnC n m a β d := by
  by_cases hdb : Bx n m a d
  · have : dnC n m a β d = col n m a β d false := by unfold dnC; simp [hdb]
    rw [this]
    by_cases hu : Bx n m a u
    · have : upC n m a β u = col n m a β u true := by unfold upC; simp [hu]
      rw [this]; exact box_box hn hm hβ u d hu hdb hd
    · have hd' : d = u - e₁ n ∨ d = u - e₂ n := by
        rcases hd with rfl | h | h
        · exact absurd hdb hu
        · exact Or.inl h
        · exact Or.inr h
      exact nb_box hn hm u d hu hdb hd'
  · have : dnC n m a β d = avoid (upC n m a β d) (upC n m a β (d + e₁ n)) (upC n m a β (d + e₂ n)) := by
      unfold dnC; simp [hdb]
    rw [this]
    obtain ⟨k1, k2, k3⟩ := avoid_ne _ _ _ (cover hn hm d hdb)
    rcases hd with rfl | rfl | rfl
    · exact k1.symm
    · rw [sub_add_cancel] at k2 ⊢; exact k2.symm
    · rw [sub_add_cancel] at k3 ⊢; exact k3.symm

theorem E_proper : ∀ x y : V n, Adj n x y → E n m a β x ≠ E n m a β y := by
  rintro ⟨x, bx⟩ ⟨y, b⟩ (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
  · simp only at h1 h2 h3; subst h1; subst h2
    unfold E; simp only [if_true]
    exact pair_ok hn hm hβ x y h3
  · simp only at h1 h2 h3; subst h1; subst h2
    unfold E; simp only [if_true]
    exact (pair_ok hn hm hβ y x h3).symm

end ext


/-! ## counting -/

noncomputable def Zb (a : ℕ) : ℕ := Nat.card {c : BV a → Fin 3 // Proper a c}

lemma Zb_pos (a : ℕ) : 0 < Zb a := by
  unfold Zb
  haveI : Nonempty {c : BV a → Fin 3 // Proper a c} := ⟨⟨_, proper_std a⟩⟩
  simp

/-- the box point (i, j; s, t) of the torus -/
lemma rep_box (n m i j s t : ℕ) (hm : 0 < m) (hs : s < m) (ht : t < m)
    (hi : i < 3*n/m) (hj : j < n/m) : rep n (P n (m*i + s) (m*j + t)) = (m*i + s, m*j + t) := by
  have h1 : m * (i+1) ≤ 3*n := by
    have := Nat.mul_le_mul_left m (show i + 1 ≤ 3*n/m by omega)
    have := Nat.mul_div_le (3*n) m
    omega
  have h2 : m * (j+1) ≤ n := by
    have := Nat.mul_le_mul_left m (show j + 1 ≤ n/m by omega)
    have := Nat.mul_div_le n m
    omega
  apply rep_P <;> nlinarith

section lower
variable {n a : ℕ} [NeZero a] (hn : 0 < n)
include hn

noncomputable def βof (f : Fin (3*n/(a+2)) × Fin (n/(a+2)) → {c : BV a → Fin 3 // Proper a c}) :
    ℕ × ℕ → BV a → Fin 3 := fun ij =>
  if h : ij.1 < 3*n/(a+2) ∧ ij.2 < n/(a+2) then (f (⟨ij.1, h.1⟩, ⟨ij.2, h.2⟩)).1
  else fun x => if x.2 then 0 else 1

omit hn in
lemma βof_proper (f : Fin (3*n/(a+2)) × Fin (n/(a+2)) → {c : BV a → Fin 3 // Proper a c}) :
    ∀ ij, Proper a (βof f ij) := by
  intro ij; unfold βof; split_ifs
  · exact (f _).2
  · exact proper_std a

lemma E_box (β : ℕ × ℕ → BV a → Fin 3) (i j : ℕ) (hi : i < 3*n/(a+2)) (hj : j < n/(a+2)) (v : BV a) :
    E n (a+2) a β (P n ((a+2)*i + v.1.1) ((a+2)*j + v.1.2), v.2) = β (i, j) v := by
  have hr := rep_box n (a+2) i j v.1.1 v.1.2 (by omega) (by omega) (by omega) hi hj
  have d1 := dm (a+2) i v.1.1 (by omega)
  have d2 := dm (a+2) j v.1.2 (by omega)
  have hB : Bx n (a+2) a (P n ((a+2)*i + v.1.1) ((a+2)*j + v.1.2)) := by simp_all [Bx, inS, d1.2, d2.2]
  have hc : ∀ b, col n (a+2) a β (P n ((a+2)*i + v.1.1) ((a+2)*j + v.1.2)) b = β (i, j) (v.1, b) := by simp [col, idx, off, hr, d1.1, d1.2, d2.1, d2.2]
  unfold E upC dnC
  cases hv : v.2 <;> simp [hB, hc, ← hv]

theorem lower_bound : Zb a ^ ((3*n/(a+2)) * (n/(a+2))) ≤ numColorings n := by
  haveI : Finite (Pt n) := Finite.of_equiv _ (ptEquiv n hn).symm
  let F : (Fin (3*n/(a+2)) × Fin (n/(a+2)) → {c : BV a → Fin 3 // Proper a c}) →
      {c : V n → Fin 3 // ∀ x y, Adj n x y → c x ≠ c y} := fun f =>
    ⟨E n (a+2) a (βof f), E_proper hn (by omega) (βof_proper f)⟩
  have hF : Function.Injective F := by
    intro f g hfg
    have h := congrArg Subtype.val hfg
    funext ij; apply Subtype.ext; funext v
    have e1 := E_box hn (βof f) ij.1 ij.2 ij.1.2 ij.2.2 v
    have e2 := E_box hn (βof g) ij.1 ij.2 ij.1.2 ij.2.2 v
    simp only [F] at h
    rw [h] at e1
    rw [e1] at e2
    unfold βof at e2
    grind
  have := Nat.card_le_card_of_injective F hF
  unfold numColorings
  convert this using 1
  rw [Nat.card_fun, Nat.card_prod]; simp [Zb]

end lower

section upper
variable {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
include hn hm

abbrev Rest (n m : ℕ) := ((Fin m × Fin n) ⊕ (Fin (3*n) × Fin m)) × Bool

def ρ (z : Rest n m) : V n :=
  match z with
  | (Sum.inl (u, r), b) => (P n (m*(3*n/m) + u) r, b)
  | (Sum.inr (q, v), b) => (P n q (m*(n/m) + v), b)

omit hn hm in
lemma restrict_proper (c : V n → Fin 3) (hc : ∀ x y, Adj n x y → c x ≠ c y) (i j : ℕ) :
    Proper m (fun v => c (P n (m*i + v.1.1) (m*j + v.1.2), v.2)) := by
  have key : ∀ x y : BV m, x.2 = true → y.2 = false →
      (y.1 = x.1 ∨ (y.1.1.val + 1 = x.1.1.val ∧ y.1.2 = x.1.2) ∨
        (y.1.1 = x.1.1 ∧ y.1.2.val + 1 = x.1.2.val)) →
      Adj n (P n (m*i + x.1.1) (m*j + x.1.2), x.2) (P n (m*i + y.1.1) (m*j + y.1.2), y.2) := by
    intro x y hx hy h
    left; refine ⟨hx, hy, ?_⟩
    simp only
    rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; rw [h]
    · right; left
      rw [← h1, h2, show m * i + (↑y.1.1 + 1) = (m*i + y.1.1) + 1 by ring, P_succ_sub_e₁]
    · right; right
      rw [← h2, h1, show m * j + (↑y.1.2 + 1) = (m*j + y.1.2) + 1 by ring, P_succ_sub_e₂]
  rintro x y (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
  · grind
  · grind

theorem upper_bound :
    numColorings n ≤ Zb m ^ ((3*n/m) * (n/m)) * 3 ^ ((m*n + 3*n*m) * 2) := by
  haveI : Finite (Pt n) := Finite.of_equiv _ (ptEquiv n hn).symm
  let G : {c : V n → Fin 3 // ∀ x y, Adj n x y → c x ≠ c y} →
      (Fin (3*n/m) × Fin (n/m) → {c : BV m → Fin 3 // Proper m c}) × (Rest n m → Fin 3) :=
    fun c => (fun ij => ⟨_, restrict_proper c.1 c.2 ij.1 ij.2⟩, fun z => c.1 (ρ z))
  have hG : Function.Injective G := by
    intro c c' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [G] at h1 h2
    apply Subtype.ext; funext x
    obtain ⟨pt, b⟩ := x
    rw [← P_rep n hn pt]
    obtain ⟨hq, hr⟩ := rep_lt n hn pt
    set q := (rep n pt).1; set r := (rep n pt).2
    have eq := Nat.div_add_mod q m
    have er := Nat.div_add_mod r m
    have mq := Nat.mod_lt q hm
    have mr := Nat.mod_lt r hm
    have e3 := Nat.div_add_mod (3*n) m
    have e1 := Nat.div_add_mod n m
    have m3 := Nat.mod_lt (3*n) hm
    have m1 := Nat.mod_lt n hm
    by_cases hqI : q < m*(3*n/m)
    · by_cases hrJ : r < m*(n/m)
      · have hi : q / m < 3*n/m := by
          rw [Nat.div_lt_iff_lt_mul hm]; linarith
        have hj : r / m < n/m := by
          rw [Nat.div_lt_iff_lt_mul hm]; linarith
        have := congrFun (congrArg Subtype.val (congrFun h1 (⟨q/m, hi⟩, ⟨r/m, hj⟩)))
          ((⟨q % m, mq⟩, ⟨r % m, mr⟩), b)
        simp only at this
        rw [eq, er] at this
        simpa [eq, er] using this
      · have := congrFun h2 (Sum.inr (⟨q, hq⟩, ⟨r - m*(n/m), by omega⟩), b)
        simp only [ρ] at this
        rwa [show m * (n / m) + (r - m * (n / m)) = r by omega] at this
    · have := congrFun h2 (Sum.inl (⟨q - m*(3*n/m), by omega⟩, ⟨r, hr⟩), b)
      simp only [ρ] at this
      rwa [show m * (3 * n / m) + (q - m * (3 * n / m)) = q by omega] at this
  have := Nat.card_le_card_of_injective G hG
  unfold numColorings
  convert this using 1
  rw [Nat.card_prod, Nat.card_fun, Nat.card_fun, Nat.card_prod]
  simp [Zb]

end upper


/-! ## analysis -/

open Filter Topology

noncomputable def hh (a : ℕ) : ℝ := Real.log (Zb a) / (2 * (a:ℝ)^2)

lemma one_le_Zb (a : ℕ) : (1:ℝ) ≤ Zb a := by exact_mod_cast Zb_pos a

lemma hh_nonneg (a : ℕ) : 0 ≤ hh a :=
  div_nonneg (Real.log_nonneg (one_le_Zb a)) (by positivity)

lemma log_Zb (a : ℕ) (ha : 0 < a) : Real.log (Zb a) = 2 * (a:ℝ)^2 * hh a := by
  unfold hh; have : (0:ℝ) < 2 * (a:ℝ)^2 := by positivity
  grind

noncomputable def sv : ℝ := ⨅ k : ℕ, hh (k+1)

lemma bdd : BddBelow (Set.range fun k : ℕ => hh (k+1)) :=
  ⟨0, by rintro _ ⟨k, rfl⟩; exact hh_nonneg _⟩

lemma sv_le (k : ℕ) : sv ≤ hh (k+1) := ciInf_le bdd k
lemma sv_nonneg : 0 ≤ sv := le_ciInf (fun k => hh_nonneg _)

lemma one_le_Z (n : ℕ) (hn : 0 < n) : (1:ℝ) ≤ numColorings n := by
  have h := lower_bound (a := 1) hn
  have : 1 ≤ numColorings n := le_trans (Nat.one_le_pow _ _ (Zb_pos 1)) h
  exact_mod_cast this

noncomputable def xs (n : ℕ) : ℝ := Real.log (numColorings n) / (6 * (n:ℝ)^2)

lemma xs_upper (n m : ℕ) (hn : 0 < n) (hm : 0 < m) :
    xs n ≤ hh m + 2 * m * Real.log 3 / n := by
  have hU := upper_bound hn hm
  have hU' : (numColorings n : ℝ) ≤ (Zb m : ℝ) ^ ((3*n/m) * (n/m)) * 3 ^ ((m*n + 3*n*m) * 2) := by
    exact_mod_cast hU
  have hZ := one_le_Z n hn
  have hlog := Real.log_le_log (by linarith) hU'
  rw [Real.log_mul (pow_pos (by have := one_le_Zb m; linarith) _).ne' (by positivity), Real.log_pow, Real.log_pow, log_Zb m hm] at hlog
  have hK : (((3*n/m) * (n/m) : ℕ) : ℝ) * (2 * (m:ℝ)^2) ≤ 6 * (n:ℝ)^2 := by
    have a1 := Nat.mul_div_le (3*n) m
    have a2 := Nat.mul_div_le n m
    have : (m * (3*n/m)) * (m * (n/m)) ≤ (3*n) * n := Nat.mul_le_mul a1 a2
    have : (((m * (3*n/m)) * (m * (n/m)) : ℕ) : ℝ) ≤ (((3*n) * n : ℕ) : ℝ) := by exact_mod_cast this
    grind
  have hh0 := hh_nonneg m
  have hnr : (0:ℝ) < n := by exact_mod_cast hn
  have key : Real.log (numColorings n) ≤ 6 * (n:ℝ)^2 * hh m + 8 * m * n * Real.log 3 := by
    have := mul_le_mul_of_nonneg_right hK hh0
    grind
  unfold xs
  rw [div_le_iff₀ (by positivity)]
  have : (hh m + 2 * m * Real.log 3 / n) * (6 * (n:ℝ)^2) = 6 * n^2 * hh m + 12 * m * n * Real.log 3 := by grind
  rw [this]
  have : (0:ℝ) ≤ 4 * m * n * Real.log 3 := by positivity
  linarith

lemma xs_lower (n k : ℕ) (hn : 2 * (k+3) ≤ n) :
    sv - xs n ≤ (hh 1 + 1) * (2 * (k+3) / n + 4 / (k+3)) := by
  have hn0 : 0 < n := by omega
  set a := k + 1 with ha
  set m := k + 3 with hm
  have hL := lower_bound (a := a) hn0
  have hL' : (Zb a : ℝ) ^ ((3*n/(a+2)) * (n/(a+2))) ≤ (numColorings n : ℝ) := by exact_mod_cast hL
  have hZ := one_le_Z n hn0
  have hlog := Real.log_le_log (by have := one_le_Zb a; positivity) hL'
  rw [Real.log_pow, log_Zb a (by omega)] at hlog
  have ham : a + 2 = m := by omega
  rw [ham] at hlog
  set I := 3*n/m
  set J := n/m
  have hmpos : 0 < m := by omega
  -- m I ≥ 3n - m, m J ≥ n - m
  have b1 : 3*n < m * I + m := by
    have := Nat.div_add_mod (3*n) m; have := Nat.mod_lt (3*n) hmpos; simp only [I]; linarith
  have b2 : n < m * J + m := by
    have := Nat.div_add_mod n m; have := Nat.mod_lt n hmpos; simp only [J]; linarith
  have b1' : (3*n:ℝ) - m ≤ m * I := by
    have : ((3*n : ℕ) : ℝ) < ((m * I + m : ℕ) : ℝ) := by exact_mod_cast b1
    grind
  have b2' : (n:ℝ) - m ≤ m * J := by
    have : ((n : ℕ) : ℝ) < ((m * J + m : ℕ) : ℝ) := by exact_mod_cast b2
    grind
  have hnr : (2 * m : ℝ) ≤ n := by exact_mod_cast hn
  have har : (a:ℝ) = m - 2 := by grind
  -- K * 2 a^2 ≥ 6 n^2 - 8 m n - 24 n^2 / m
  have hprod : ((3*n:ℝ) - m) * (n - m) ≤ (m * I) * (m * J) :=
    mul_le_mul b1' b2' (by linarith) (by positivity)
  have hK : 6 * (n:ℝ)^2 - 8 * m * n - 24 * (n:ℝ)^2 / m ≤ ((I * J : ℕ) : ℝ) * (2 * (a:ℝ)^2) := by
    push_cast
    rw [har]
    have hm2 : (0:ℝ) < m^2 := by positivity
    rw [← mul_le_mul_iff_of_pos_right hm2]
    have e : (6 * (n:ℝ)^2 - 8 * m * n - 24 * n^2 / m) * m^2 = 6*n^2*m^2 - 8*m^3*n - 24*n^2*m := by grind
    nlinarith
  have hs0 := sv_nonneg
  have hsa : sv ≤ hh a := sv_le k
  have hs1 : sv ≤ hh 1 := sv_le 0
  have hlow : ((I * J : ℕ) : ℝ) * (2 * (a:ℝ)^2) * sv ≤ Real.log (numColorings n) := by
    have : ((I * J : ℕ) : ℝ) * (2 * (a:ℝ)^2) * sv ≤ ((I * J : ℕ) : ℝ) * (2 * (a:ℝ)^2 * hh a) := by
      rw [mul_assoc]; apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith
    grind
  unfold xs
  have hD : sv * (6 * (n:ℝ)^2) - Real.log (numColorings n) ≤ (hh 1 + 1) * (8 * m * n + 24 * (n:ℝ)^2 / m) := by
    have h1 : sv * (6 * (n:ℝ)^2) - Real.log (numColorings n) ≤ sv * (8 * m * n + 24 * (n:ℝ)^2 / m) := by nlinarith
    have h2 : sv * (8 * m * n + 24 * (n:ℝ)^2 / m) ≤ (hh 1 + 1) * (8 * m * n + 24 * (n:ℝ)^2 / m) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    grind
  have e : (hh 1 + 1) * (2 * (m:ℝ) / n + 4 / m) = (hh 1 + 1) * (8 * m * n + 24 * (n:ℝ)^2 / m) / (6 * n^2) + (hh 1 + 1) * (2 * m / (3 * n)) := by grind
  have hm' : ((k:ℝ) + 3) = m := by grind
  rw [show (2 * ((k:ℝ) + 3) / n + 4 / (k + 3)) = 2 * (m:ℝ) / n + 4 / m by rw [hm']]
  rw [e]
  have hpos : 0 ≤ (hh 1 + 1) * (2 * m / (3 * n)) := by
    have := hh_nonneg 1; positivity
  have : sv - Real.log (numColorings n) / (6 * n^2) ≤ (hh 1 + 1) * (8 * m * n + 24 * (n:ℝ)^2 / m) / (6 * n^2) := by
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ (by positivity)]
    grind
  linarith

theorem xs_tendsto : Tendsto xs atTop (𝓝 sv) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set C := hh 1 + 1
  -- upper: pick m with hh m < sv + ε/2
  obtain ⟨k1, hk1⟩ := exists_lt_of_ciInf_lt (show ⨅ k : ℕ, hh (k+1) < sv + ε/2 by
    unfold sv; linarith)
  -- lower: pick k2 with 4 C / (k2+3) < ε/2
  obtain ⟨k2, hk2⟩ := exists_nat_gt (8 * C / ε)
  -- n large
  obtain ⟨N1, hN1⟩ := exists_nat_gt (4 * (k1+1) * Real.log 3 / ε)
  obtain ⟨N2, hN2⟩ := exists_nat_gt (4 * C * (k2+3) / ε)
  refine ⟨max (max N1 N2) (2 * (k2+3) + 1), fun n hn => ?_⟩
  have hn1 : N1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn2 : N2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn0 : 0 < n := by omega
  have hnr : (0:ℝ) < n := by exact_mod_cast hn0
  have hN1' : 4 * (k1+1) * Real.log 3 / ε < n := lt_of_lt_of_le hN1 (by exact_mod_cast hn1)
  have hN2' : 4 * C * (k2+3) / ε < n := lt_of_lt_of_le hN2 (by exact_mod_cast hn2)
  have up := xs_upper n (k1+1) hn0 (by omega)
  have lo := xs_lower n k2 (by omega)
  have t1 : 2 * ((k1+1 : ℕ) : ℝ) * Real.log 3 / n < ε / 2 := by
    rw [div_lt_iff₀ hnr]; push_cast
    rw [div_lt_iff₀ hε] at hN1'; nlinarith
  have t2 : C * (2 * ((k2:ℝ)+3) / n + 4 / ((k2:ℝ)+3)) < ε := by
    have hk : (0:ℝ) < (k2:ℝ) + 3 := by positivity
    rw [div_lt_iff₀ hε] at hN2' hk2
    have a1 : C * (2 * ((k2:ℝ)+3) / n) < ε / 2 := by
      rw [← mul_div_assoc, div_lt_iff₀ hnr]; nlinarith
    have a2 : C * (4 / ((k2:ℝ)+3)) < ε / 2 := by
      rw [← mul_div_assoc, div_lt_iff₀ hk]
      grind
    grind
  rw [Real.dist_eq, abs_lt]
  grind


theorem final : ∃ L : ℝ, Tendsto
    (fun n : ℕ => (numColorings n : ℝ) ^ ((1 : ℝ) / (Nat.card (V n) : ℝ))) atTop (𝓝 L) := by
  refine ⟨Real.exp sv, ?_⟩
  have h := (Real.continuous_exp.tendsto sv).comp xs_tendsto
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : 0 < n := by omega
  have hZ := one_le_Z n hn0
  simp only [Function.comp, xs]
  rw [card_V n hn0, Real.rpow_def_of_pos (by linarith)]
  congr 1
  push_cast
  ring

end HexProof

theorem OMA.solution : type_of% @OMA.S_opg_counting_3_colorings_of_the_hex_lattice.main := by
  exact HexProof.final

