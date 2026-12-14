import OMAStatements.S_mo_468217
import Mathlib

namespace OMA.S_mo_468217

lemma s_floor (n : ℕ) : s n = ⌊(n : ℝ) * Real.goldenRatio⌋₊ := by
  have h : Real.sqrt ((5 * n * n : ℕ) : ℝ) = (n : ℝ) * Real.sqrt 5 := by
    push_cast
    rw [show (5 : ℝ) * n * n = (n : ℝ)^2 * 5 by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg n)]
  rw [Real.goldenRatio, show (n : ℝ) * ((1 + Real.sqrt 5) / 2) =
      ((n : ℝ) + Real.sqrt ((5 * n * n : ℕ) : ℝ)) / 2 by rw [h]; ring,
    Nat.floor_div_ofNat, add_comm, Nat.floor_add_natCast,
    Real.nat_floor_real_sqrt_eq_nat_sqrt, add_comm]
  · rfl
  · exact Real.sqrt_nonneg _

lemma s_mono : StrictMono s := by
  intro i j hij
  rw [s_floor, s_floor]
  have h : (i : ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt hij
  have h1 := mul_le_mul_of_nonneg_right h Real.goldenRatio_pos.le
  have h2 : (i : ℝ) * Real.goldenRatio + 1 ≤ (j : ℝ) * Real.goldenRatio := by
    linarith [Real.one_lt_goldenRatio]
  have h3 := Nat.floor_mono h2
  rw [Nat.floor_add_one (by positivity)] at h3
  omega

lemma t_mono : StrictMono t := by
  intro i j hij
  unfold t
  have := s_mono hij
  omega

lemma t_floor (n : ℕ) : t n = ⌊(n : ℝ) * Real.goldenRatio ^ 2⌋₊ := by
  rw [t, s_floor, Real.goldenRatio_sq, mul_add, mul_one, Nat.floor_add_natCast]
  positivity

lemma flooraux (x : ℝ) (hx : 0 ≤ x) : ⌊x⌋ = (⌊x⌋₊ : ℤ) := by
  rw [← Int.floor_toNat, Int.toNat_of_nonneg (Int.floor_nonneg.mpr hx)]

lemma s_t_disjoint (i j : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) : s i ≠ t j := by
  intro he
  let g := Real.goldenRatio
  have hconj : g.HolderConjugate (g ^ 2) := by
    apply Real.holderConjugate_iff.mpr
    refine ⟨Real.one_lt_goldenRatio, ?_⟩
    have hg : g ≠ 0 := Real.goldenRatio_ne_zero
    field_simp
    nlinarith only [show g ^ 2 = g + 1 from Real.goldenRatio_sq]
  have H := Real.goldenRatio_irrational.beattySeq_symmDiff_beattySeq_pos hconj
  have hb : (s i : ℤ) ∈ {beattySeq g k | k > 0} := by
    refine ⟨(i : ℤ), by exact_mod_cast hi, ?_⟩
    rw [s_floor]
    change ⌊((i : ℤ) : ℝ) * g⌋ = (⌊(i : ℝ) * g⌋₊ : ℤ)
    rw [Int.cast_natCast]
    exact flooraux _ (mul_nonneg (Nat.cast_nonneg _) Real.goldenRatio_pos.le)
  have ht : (s i : ℤ) ∈ {beattySeq (g ^ 2) k | k > 0} := by
    rw [he]
    refine ⟨(j : ℤ), by exact_mod_cast hj, ?_⟩
    rw [t_floor]
    change ⌊((j : ℤ) : ℝ) * g ^ 2⌋ = (⌊(j : ℝ) * g ^ 2⌋₊ : ℤ)
    rw [Int.cast_natCast]
    exact flooraux _ (by positivity)
  have hx : (s i : ℤ) ∈ {n : ℤ | 0 < n} := by
    change (0 : ℤ) < s i
    rw [he, t]
    exact_mod_cast (show 0 < s j + j by omega)
  rw [← H, Set.mem_symmDiff] at hx
  exact hx.elim (fun h => h.2 ht) (fun h => h.2 hb)

lemma count_prev {u : ℕ → ℕ} (hu : StrictMono u) (k : ℕ) :
    ((Finset.Icc 1 (u (k+1)-1)).filter (fun i => u i ≤ u (k+1)-1)).card = k := by
  have h : k+1 ≤ u (k+1) := hu.id_le _
  have he : (Finset.Icc 1 (u (k+1)-1)).filter (fun i => u i ≤ u (k+1)-1) = Finset.Icc 1 k := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Icc]
    have hh : u i ≤ u (k+1)-1 ↔ i < k+1 := by rw [← hu.lt_iff_lt (a := i) (b := k+1)]; omega
    omega
  simp [he]

lemma s_one : s 1 = 1 := by
  have h : Nat.sqrt 5 = 2 := by
    have h₁ := (Nat.le_sqrt').2 (by decide : 2^2 ≤ 5)
    have h₂ := (Nat.sqrt_lt').2 (by decide : 5 < 3^2)
    omega
  change (1 + Nat.sqrt 5) / 2 = 1
  rw [h]

lemma s_two : s 2 = 3 := by
  have h : Nat.sqrt 20 = 4 := by
    have h₁ := (Nat.le_sqrt').2 (by decide : 4^2 ≤ 20)
    have h₂ := (Nat.sqrt_lt').2 (by decide : 20 < 5^2)
    omega
  change (2 + Nat.sqrt 20) / 2 = 3
  rw [h]

lemma w_zero : w 0 = [] := by rw [w.eq_def, if_pos rfl]

lemma w_s (k : ℕ) : w (s (k+1)) = false :: w k := by
  rcases k with _ | k
  · rw [s_one, w_zero, w.eq_def, if_neg (by decide : (1 : ℕ) ≠ 0), if_pos rfl]
  have h : 3 ≤ s (k+1+1) := s_two ▸ s_mono.monotone (show 2 ≤ k+1+1 by omega)
  have hmem : ∃ i ≤ s (k+1+1), 1 ≤ i ∧ s i = s (k+1+1) :=
    ⟨k+1+1, s_mono.id_le _, by omega, rfl⟩
  conv_lhs => rw [w.eq_def]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos hmem, sCount, count_prev s_mono]

lemma w_t (k : ℕ) : w (t (k+1)) = true :: w k := by
  rcases k with _ | k
  · rw [show t 1 = 2 by rw [t, s_one], w_zero, w.eq_def, if_neg (by decide : (2 : ℕ) ≠ 0),
      if_neg (by decide : (2 : ℕ) ≠ 1), if_pos rfl]
  have h : 3 ≤ t (k+1+1) := (show 3 ≤ t 2 by rw [t, s_two]; decide).trans (t_mono.monotone (by omega))
  have hmem : ¬ ∃ i ≤ t (k+1+1), 1 ≤ i ∧ s i = t (k+1+1) := by
    rintro ⟨i, _, hi, he⟩
    exact s_t_disjoint i _ hi (by omega) he
  conv_lhs => rw [w.eq_def]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg hmem, tCount, count_prev t_mono]

lemma s_children (x : ℕ) :
    s (s x + 1) = x + s x + 1 ∧ s (s x + x + 1) = x + 2 * s x + 1 := by
  let y := s x
  let g := Real.goldenRatio
  have hpos : 1 < g := Real.one_lt_goldenRatio
  have htwo : g < 2 := Real.goldenRatio_lt_two
  have hs : (x : ℝ) * g ^ 2 = x * (g + 1) := by rw [Real.goldenRatio_sq]
  have hy : (y : ℝ) ≤ x * g ∧ x * g < y + 1 :=
    (Nat.floor_eq_iff (mul_nonneg (Nat.cast_nonneg x) (by linarith))).mp (s_floor x).symm
  let e := (x : ℝ) * g - y
  have he : 0 ≤ e := sub_nonneg.mpr hy.1
  have he' : 0 < 1 - e := by dsimp [e]; linarith [hy.2]
  have hleft : ((y : ℝ) + 1) * g - (x + y) = g - (g - 1) * e := by
    dsimp [e]; nlinarith only [hs]
  have hright : ((y : ℝ) + x + 1) * g - (x + 2 * y) = g + (2 - g) * e := by
    dsimp [e]; nlinarith only [hs]
  rw [s_floor (s x + 1), s_floor (s x + x + 1)]
  change ⌊((y + 1 : ℕ) : ℝ) * g⌋₊ = x + y + 1 ∧
    ⌊((y + x + 1 : ℕ) : ℝ) * g⌋₊ = x + 2 * y + 1
  constructor
  · apply (Nat.floor_eq_iff' (by omega)).mpr
    push_cast
    constructor
    · nlinarith only [hleft, mul_pos (sub_pos.mpr hpos) he']
    · nlinarith only [hleft, htwo, mul_nonneg (sub_nonneg.mpr hpos.le) he]
  · apply (Nat.floor_eq_iff' (by omega)).mpr
    push_cast
    constructor
    · nlinarith only [hright, hpos, mul_nonneg (sub_nonneg.mpr htwo.le) he]
    · nlinarith only [hright, mul_pos (sub_pos.mpr htwo) he']

def step (e : Bool) : ℕ := if e then 2 else 1

def vf (k : ℕ) : List Bool → ℕ
  | [] => Nat.fib k
  | e :: l => Nat.fib k + vf (k + step e) l

abbrev v := vf 1

def tip (k : ℕ) (l : List Bool) : ℕ := k + (l.map step).sum

lemma tip_pos (l : List Bool) : 0 < tip 1 l := by simp [tip]

lemma step_pos (e : Bool) : 0 < step e := by cases e <;> decide

lemma tip_snoc (k : ℕ) (l : List Bool) (e : Bool) :
    tip k (l ++ [e]) = tip k l + step e := by simp [tip, Nat.add_assoc]

lemma vf_snoc (k : ℕ) (l : List Bool) (e : Bool) :
    vf k (l ++ [e]) = vf k l + Nat.fib (tip k l + step e) := by
  induction l generalizing k with
  | nil => simp [vf, tip]
  | cons c l ih => simp [vf, ih, tip, Nat.add_assoc]

lemma v_snoc (l : List Bool) (e : Bool) :
    v (l ++ [e]) = v l + Nat.fib (tip 1 l + step e) := vf_snoc 1 l e

lemma v_bounds (l : List Bool) :
    Nat.fib (tip 1 l + 1) ≤ v l ∧ v l < Nat.fib (tip 1 l + 2) := by
  induction l using List.reverseRecOn with
  | nil => decide
  | append_singleton l e ih =>
    let k := tip 1 l
    change Nat.fib (k + 1) ≤ v l ∧ v l < Nat.fib (k + 2) at ih
    rw [v_snoc, tip_snoc]
    change Nat.fib (k + step e + 1) ≤ v l + Nat.fib (k + step e) ∧
      v l + Nat.fib (k + step e) < Nat.fib (k + step e + 2)
    have f0 : Nat.fib (k+2) = Nat.fib k + Nat.fib (k+1) := Nat.fib_add_two
    have f1 : Nat.fib (k+3) = Nat.fib (k+1) + Nat.fib (k+2) := Nat.fib_add_two (n := k+1)
    have f2 : Nat.fib (k+4) = Nat.fib (k+2) + Nat.fib (k+3) := Nat.fib_add_two (n := k+2)
    have hm := Nat.fib_le_fib_succ (n := k)
    obtain ⟨hl, hu⟩ := ih
    cases e
    · change Nat.fib (k+2) ≤ v l + Nat.fib (k+1) ∧ v l + Nat.fib (k+1) < Nat.fib (k+3)
      omega
    · change Nat.fib (k+3) ≤ v l + Nat.fib (k+2) ∧ v l + Nat.fib (k+2) < Nat.fib (k+4)
      omega

lemma v_pos (l : List Bool) : 1 ≤ v l :=
  (Nat.fib_pos.mpr (by omega : 0 < tip 1 l + 1)).trans_le (v_bounds l).1

lemma v_greatest (l : List Bool) : Nat.greatestFib (v l) = tip 1 l + 1 := by
  obtain ⟨hl, hu⟩ := v_bounds l
  have h₁ := Nat.le_greatestFib.mpr hl
  have h₂ := Nat.greatestFib_lt.mpr hu
  omega

lemma v_surj (n : ℕ) (hn : 1 ≤ n) : ∃ l, v l = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases he : n = 1
    · subst n; exact ⟨[], rfl⟩
    have hg : 3 ≤ Nat.greatestFib n := Nat.le_greatestFib.mpr (by change 2 ≤ n; omega)
    let k := Nat.greatestFib n - 3
    have hk : Nat.greatestFib n = k + 3 := by dsimp [k]; omega
    have hnlo := Nat.fib_greatestFib_le n
    have hnhi := Nat.lt_fib_greatestFib_add_one n
    rw [hk] at hnlo hnhi
    let m := n - Nat.fib (k + 2)
    have hlow : Nat.fib (k + 1) ≤ m := by
      rw [show Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) from Nat.fib_add_two] at hnlo
      dsimp [m]; omega
    have hhigh : m < Nat.fib (k + 3) := by
      rw [show Nat.fib (k + 3 + 1) = Nat.fib (k + 2) + Nat.fib (k + 3) from Nat.fib_add_two] at hnhi
      have := Nat.fib_pos.mpr (show 0 < k + 3 by omega)
      dsimp [m]; omega
    have hmpos : 1 ≤ m := le_trans (Nat.fib_pos.mpr (by omega)) hlow
    have hsplit : m + Nat.fib (k + 2) = n := by
      have := Nat.fib_mono (show k + 2 ≤ k + 3 by omega)
      dsimp [m]; omega
    have hmlt : m < n := by
      have := Nat.fib_pos.mpr (show 0 < k + 2 by omega)
      omega
    obtain ⟨l, hl⟩ := ih m hmlt hmpos
    have ht := v_greatest l
    rw [hl] at ht
    have hle := Nat.le_greatestFib.mpr hlow
    have hlt := Nat.greatestFib_lt.mpr hhigh
    by_cases hlast : Nat.greatestFib m = k + 2
    · refine ⟨l ++ [false], ?_⟩
      rw [v_snoc, hl, show tip 1 l + step false = k + 2 by change tip 1 l + 1 = k + 2; omega]
      exact hsplit
    · refine ⟨l ++ [true], ?_⟩
      rw [v_snoc, hl, show tip 1 l + step true = k + 2 by change tip 1 l + 2 = k + 2; omega]
      exact hsplit

lemma vf_add_two (l : List Bool) (k : ℕ) : vf (k + 2) l = vf k l + vf (k + 1) l := by
  induction l generalizing k with
  | nil => exact Nat.fib_add_two
  | cons e l ih =>
    simp only [vf, Nat.fib_add_two]
    rw [show k + 2 + step e = (k + step e) + 2 by omega,
      show k + 1 + step e = (k + step e) + 1 by omega, ih (k + step e)]
    omega

lemma v_children (l : List Bool) :
    s (v l) = vf 2 l ∧ v (false :: l) = s (v l) + 1 ∧ v (true :: l) = s (v l) + v l + 1 := by
  suffices H : s (v l) = vf 2 l by
    have h := vf_add_two l 1
    change vf 3 l = v l + vf 2 l at h
    exact ⟨H, by change 1 + vf 2 l = s (v l) + 1; omega,
      by change 1 + vf 3 l = s (v l) + v l + 1; omega⟩
  induction l with
  | nil => exact s_one
  | cons e l ih =>
    obtain ⟨hL, hR⟩ := s_children (v l)
    have h3 : vf 3 l = v l + vf 2 l := vf_add_two l 1
    have h4 : vf 4 l = vf 2 l + vf 3 l := vf_add_two l 2
    cases e
    · change s (1 + vf 2 l) = 1 + vf 3 l
      rw [← ih, Nat.add_comm 1, hL, h3]
      omega
    · change s (1 + vf 3 l) = 1 + vf 4 l
      rw [h4, h3, ← ih, show 1 + (v l + s (v l)) = s (v l) + v l + 1 by omega, hR]
      omega

lemma w_v (l : List Bool) : w (v l - 1) = l := by
  induction l with
  | nil => exact w_zero
  | cons e l ih =>
    have h : v l - 1 + 1 = v l := Nat.sub_add_cancel (v_pos l)
    cases e
    · rw [(v_children l).2.1, Nat.add_sub_cancel]
      simpa only [h, ih] using w_s (v l - 1)
    · rw [(v_children l).2.2, Nat.add_sub_cancel, ← t]
      simpa only [h, ih] using w_t (v l - 1)

lemma v_w (n : ℕ) : v (w n) = n+1 := by
  obtain ⟨l, hl⟩ := v_surj (n+1) (by omega)
  have hw := w_v l
  rw [hl, Nat.add_sub_cancel] at hw
  rw [hw, hl]

lemma a_word (n : ℕ) (hn : 1 ≤ n) : a n = v ((w n).map Bool.not) - 1 := by
  let l := (w n).map Bool.not
  let p : Set ℕ := {m | 1 ≤ m ∧ w m = l}
  have hw : w n ≠ [] := by
    intro h
    have hv := v_w n
    rw [h] at hv
    change 1 = n+1 at hv
    omega
  have hp : 1 ≤ v l - 1 := by
    by_contra! H
    have he := w_v l
    rw [show v l - 1 = 0 by omega, w_zero] at he
    exact hw (by simpa [l] using he.symm)
  have hm : v l - 1 ∈ p := ⟨hp, w_v l⟩
  have hc : sInf p ∈ p := Nat.sInf_mem ⟨_, hm⟩
  change 1 ≤ sInf p ∧ w (sInf p) = l at hc
  have hv := v_w (sInf p)
  rw [hc.2] at hv
  change sInf p = v l - 1
  omega

lemma finv_v (l : List Bool) : finv (v l) = tip 1 l + 1 := by
  let p : Set ℕ := {k | v l < Nat.fib (k+1)}
  have hm : tip 1 l + 1 ∈ p := (v_bounds l).2
  have h₁ := Nat.sInf_le hm
  have h₂ : v l < Nat.fib (sInf p + 1) := Nat.sInf_mem ⟨_, hm⟩
  change sInf p = _
  by_contra! h
  have hlt : sInf p + 1 ≤ tip 1 l + 1 := by omega
  exact (not_lt_of_ge ((Nat.fib_mono hlt).trans (v_bounds l).1)) h₂

def addr (l : List Bool) : ℕ := Nat.ofDigits 2 ((l.map Bool.toNat).reverse ++ [1])

lemma addr_snoc (l : List Bool) (e : Bool) : addr (l ++ [e]) = e.toNat + 2 * addr l := by
  simp [addr, List.reverse_append, Nat.ofDigits_cons]

lemma addr_pos (l : List Bool) : 0 < addr l := by
  induction l using List.reverseRecOn with
  | nil => decide
  | append_singleton l e ih => rw [addr_snoc]; omega

lemma b_addr (l : List Bool) : b (addr l) = v l := by
  induction l using List.reverseRecOn with
  | nil => change b 1 = 1; rw [b.eq_def, if_pos (by decide : (1 : ℕ) ≤ 1)]
  | append_singleton l e ih =>
    have hp := addr_pos l
    have hz : e.toNat < 2 := by cases e <;> decide
    have hdiv : (e.toNat + 2 * addr l) / 2 = addr l := by omega
    have hmod : (e.toNat + 2 * addr l) % 2 = e.toNat := by omega
    rw [addr_snoc, v_snoc, b.eq_def, if_neg (by omega)]
    simp only [hdiv, hmod, ih, finv_v]
    cases e <;> rfl

def mid (l : List Bool) : List ℕ := l.map fun e => (!e).toNat

def raw (l : List Bool) : List ℕ := List.replicate ((mid l).count 0) 0 ++ 1 :: mid l

def bits (l : List Bool) : List ℕ := raw l ++ [1]

def code (l : List Bool) : ℕ := Nat.ofDigits 2 (bits l)

def good (m : ℕ) : Prop :=
  let ds := Nat.digits 2 m
  0 < m ∧ (ds.takeWhile (fun bit => bit == 0)).length = (ds.dropWhile (fun bit => bit == 0)).count 0

lemma good_iff (m : ℕ) : isBalancedZeros m = true ↔ good m := by
  simp [isBalancedZeros, good, Nat.succ_le_iff]

lemma mid_lt (l : List Bool) : ∀ x ∈ mid l, x < 2 := by
  simp only [mid, List.mem_map]
  rintro x ⟨e, _, rfl⟩
  cases e <;> decide

lemma raw_len (l : List Bool) : (raw l).length = tip 1 l := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    cases e <;> simp [raw, mid, step, tip] at ih ⊢ <;> omega

lemma raw_snoc (l : List Bool) (e : Bool) :
    raw (l ++ [e]) = if e then 0 :: (raw l ++ [0]) else raw l ++ [1] := by
  cases e <;> simp [raw, mid, List.map_append, List.count_append, List.replicate_succ, List.cons_append]

lemma code_form (l : List Bool) : code l = Nat.ofDigits 2 (raw l) + 2 ^ tip 1 l := by
  simp [code, bits, Nat.ofDigits_append, raw_len]

lemma code_snoc (l : List Bool) (e : Bool) :
    code (l ++ [e]) = (if e then 2 else 1) * code l + 2 ^ (tip 1 l + 1) := by
  rw [code_form, tip_snoc, raw_snoc, code_form]
  cases e <;> simp [step, Nat.ofDigits_cons, Nat.ofDigits_append, raw_len, pow_succ] <;> ring

lemma code_bound (l : List Bool) : 2 ^ tip 1 l ≤ code l ∧ code l < 2 ^ (tip 1 l + 1) := by
  induction l using List.reverseRecOn with
  | nil => decide
  | append_singleton l e ih =>
    rw [code_snoc, tip_snoc]
    cases e <;> simp [step, pow_succ, Nat.add_assoc] at * <;> omega

lemma bits_digits (l : List Bool) : Nat.digits 2 (code l) = bits l := by
  apply Nat.digits_ofDigits 2 (by decide)
  · intro x hx
    simp only [bits, raw, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with (h | h | h) | h
    · have := List.eq_of_mem_replicate h
      omega
    · omega
    · exact mid_lt l x h
    · omega
  · intro h
    simp [bits]

lemma take_rep (n : ℕ) (l : List ℕ) :
    (List.replicate n 0 ++ 1 :: l).takeWhile (· == 0) = List.replicate n 0 := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, ih]

lemma drop_rep (n : ℕ) (l : List ℕ) :
    (List.replicate n 0 ++ 1 :: l).dropWhile (· == 0) = 1 :: l := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, ih]

lemma good_code (l : List Bool) : good (code l) := by
  change 0 < code l ∧ _
  refine ⟨(Nat.two_pow_pos _).trans_le (code_bound l).1, ?_⟩
  rw [bits_digits]
  simp [bits, raw, List.count_append]

lemma good_split (l : List ℕ) (h : ∀ x ∈ l, x < 2) (hn : l ≠ [])
    (hl : l.getLast hn ≠ 0) : ∃ k r, l = List.replicate k 0 ++ 1 :: r := by
  induction l with
  | nil => contradiction
  | cons e l ih =>
    have he := h e (by simp)
    by_cases he0 : e = 0
    · subst e
      have hn' : l ≠ [] := by
        rintro rfl
        exact hl rfl
      obtain ⟨k,r,hr⟩ := ih (fun x hx => h x (by simp [hx])) hn' (by simpa [hn'] using hl)
      exact ⟨k+1, r, by simp [List.replicate_succ, ← hr]⟩
    · have : e = 1 := by omega
      subst e
      exact ⟨0, l, rfl⟩

lemma good_cases {m : ℕ} (hm : good m) : m = 1 ∨ ∃ l, code l = m := by
  have hp : 0 < m := hm.1
  let ds := Nat.digits 2 m
  have hds : ∀ x ∈ ds, x < 2 := fun _ hx => Nat.digits_lt_base (by decide) hx
  have hn : ds ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hp.ne'
  obtain ⟨k, r, he⟩ := good_split ds hds hn (Nat.getLast_digit_ne_zero 2 hp.ne')
  have hk := hm.2
  change (ds.takeWhile (· == 0)).length = (ds.dropWhile (· == 0)).count 0 at hk
  rw [he, take_rep, drop_rep] at hk
  simp at hk
  by_cases hr : r = []
  · subst r
    simp at hk
    subst k
    left
    have hh : Nat.digits 2 m = [1] := he
    rw [← Nat.ofDigits_digits 2 m, hh, Nat.ofDigits_singleton]
  · let u := r.dropLast
    let x := r.getLast hr
    have hru : u ++ [x] = r := List.dropLast_append_getLast hr
    have hlast : ds.getLast hn = x := by simp [he, ← hru]
    have hx : x ≠ 0 := hlast ▸ Nat.getLast_digit_ne_zero 2 hp.ne'
    have hx' : x < 2 := hds x (by simp [he, ← hru])
    have hx1 : x = 1 := by omega
    have hu : ∀ y ∈ u, y < 2 := fun y hy => hds y (by simp [he, ← hru, hy])
    have hmid : mid (u.map (· == 0)) = u := by
      unfold mid
      rw [List.map_map]
      conv_rhs => rw [← List.map_id u]
      apply List.map_congr_left
      intro y hy
      have := hu y hy
      interval_cases y <;> rfl
    right
    refine ⟨u.map (· == 0), ?_⟩
    have hh : k = u.count 0 := by simpa [← hru, hx1, List.count_append] using hk
    have hru' : u ++ [1] = r := by simpa only [hx1] using hru
    unfold code bits raw
    rw [hmid, ← hh, List.append_assoc, List.cons_append, hru', ← he]
    exact Nat.ofDigits_digits 2 m

lemma d_code (l : List Bool) : d (code l) = addr (l.map Bool.not) := by
  rw [d, bits_digits]
  have hb : (bits l).reverse = 1 :: (((mid l).reverse ++ [1]) ++ List.replicate ((mid l).count 0) 0) := by
    simp [bits, raw, List.reverse_append, List.reverse_cons, List.append_assoc]
  rw [hb, Nat.ofDigits_cons, Nat.ofDigits_append_replicate_zero]
  simp only [addr, List.map_map, Function.comp_def, mid]
  omega

lemma v_lt_tip {x y : List Bool} (h : tip 1 x < tip 1 y) : v x < v y :=
  (v_bounds x).2.trans_le ((Nat.fib_mono (by omega)).trans (v_bounds y).1)

lemma code_lt_tip {x y : List Bool} (h : tip 1 x < tip 1 y) : code x < code y :=
  (code_bound x).2.trans_le ((Nat.pow_le_pow_right (by decide) (by omega)).trans (code_bound y).1)

lemma code_cross {x y : List Bool} (h : tip 1 x + 1 = tip 1 y) :
    code (x ++ [true]) < code (y ++ [false]) := by
  have hx := (code_bound x).2
  have hy := (code_bound y).1
  rw [code_snoc, code_snoc, h, pow_succ]
  change 2 * code x + 2 ^ tip 1 y < 1 * code y + 2 ^ tip 1 y * 2
  rw [h] at hx
  omega

lemma code_lt_same (x : List Bool) : ∀ y : List Bool, tip 1 x = tip 1 y → v x < v y → code x < code y := by
  induction x using List.reverseRecOn with
  | nil =>
    intro y
    induction y using List.reverseRecOn with
    | nil => simp
    | append_singleton y e _ =>
      intro ht _
      rw [tip_snoc] at ht
      change 1 = _ at ht
      have := tip_pos y
      have := step_pos e
      omega
  | append_singleton x e ih =>
    intro y
    induction y using List.reverseRecOn with
    | nil =>
      intro _ hv
      have := v_pos (x ++ [e])
      change _ < 1 at hv
      omega
    | append_singleton y f _ =>
      intro ht hv
      rw [tip_snoc, tip_snoc] at ht
      rw [v_snoc, v_snoc, ht, Nat.add_lt_add_iff_right] at hv
      cases e <;> cases f
      · change tip 1 x + 1 = tip 1 y + 1 at ht
        have hxy : tip 1 x = tip 1 y := by omega
        have hc := ih y hxy hv
        rw [code_snoc, code_snoc, hxy]
        change 1 * code x + _ < 1 * code y + _
        omega
      · change tip 1 x + 1 = tip 1 y + 2 at ht
        exact False.elim ((v_lt_tip (x := y) (y := x) (by omega)).not_gt hv)
      · change tip 1 x + 2 = tip 1 y + 1 at ht
        exact code_cross (by omega)
      · change tip 1 x + 2 = tip 1 y + 2 at ht
        have hxy : tip 1 x = tip 1 y := by omega
        have hc := ih y hxy hv
        rw [code_snoc, code_snoc, hxy]
        change 2 * code x + _ < 2 * code y + _
        omega

lemma code_lt_v {x y : List Bool} (h : v x < v y) : code x < code y := by
  rcases lt_trichotomy (tip 1 x) (tip 1 y) with ht | ht | ht
  · exact code_lt_tip ht
  · exact code_lt_same x y ht h
  · exact False.elim ((v_lt_tip ht).not_gt h)

def enum : ℕ → ℕ
  | 0 => 1
  | n+1 => code (w n)

lemma enum_mono : StrictMono enum := by
  intro i j hij
  cases i with
  | zero =>
    cases j with
    | zero => omega
    | succ j =>
      change 1 < code (w j)
      have hp : (2:ℕ)^0 < 2 ^ tip 1 (w j) := pow_lt_pow_right₀ (by decide) (tip_pos _)
      exact hp.trans_le (code_bound _).1
  | succ i =>
    cases j with
    | zero => omega
    | succ j =>
      change code (w i) < code (w j)
      apply code_lt_v
      rw [v_w, v_w]
      exact hij

lemma good_enum (x : ℕ) : good x ↔ x ∈ Set.range enum := by
  constructor
  · intro hx
    rcases good_cases hx with rfl | ⟨l, rfl⟩
    · exact ⟨0, rfl⟩
    · refine ⟨v l - 1 + 1, ?_⟩
      change code (w (v l - 1)) = code l
      rw [w_v]
  · rintro ⟨k, rfl⟩
    cases k with
    | zero => change good 1; unfold good; decide
    | succ k => exact good_code (w k)

lemma card_enum (k : ℕ) :
    ((Finset.Icc 1 (enum k)).filter (fun j => isBalancedZeros j = true)).card = k + 1 := by
  have he : (Finset.Icc 1 (enum k)).filter (fun j => isBalancedZeros j = true) =
      (Finset.range (k+1)).image enum := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range, Finset.mem_image, good_iff, good_enum, Set.mem_range]
    constructor
    · rintro ⟨⟨_, hx⟩, j, rfl⟩
      exact ⟨j, Nat.lt_succ_of_le (enum_mono.le_iff_le.mp hx), rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨⟨enum_mono.monotone (Nat.zero_le j), enum_mono.monotone (Nat.le_of_lt_succ hj)⟩, j, rfl⟩
  rw [he, Finset.card_image_of_injective _ enum_mono.injective, Finset.card_range]

lemma c_word (n : ℕ) : c (n+2) = code (w n) := by
  let p : Set ℕ := {k | isBalancedZeros k = true ∧
    ((Finset.Icc 1 k).filter (fun j => isBalancedZeros j = true)).card = n+2}
  have hx : enum (n+1) ∈ p := ⟨(good_iff _).mpr ((good_enum _).mpr ⟨_, rfl⟩), card_enum _⟩
  have h : sInf p ∈ p := Nat.sInf_mem ⟨_, hx⟩
  change isBalancedZeros (sInf p) = true ∧
    ((Finset.Icc 1 (sInf p)).filter (fun j => isBalancedZeros j = true)).card = n+2 at h
  obtain ⟨j, hj⟩ := (good_enum _).mp ((good_iff _).mp h.1)
  have hc := card_enum j
  rw [hj, h.2] at hc
  change sInf p = enum (n+1)
  rw [← hj, show j = n+1 by omega]

end OMA.S_mo_468217

open OMA.S_mo_468217

theorem OMA.solution : type_of% @OMA.S_mo_468217.main := by
  intro n hn
  rw [a_word n hn, c_word, d_code, b_addr]