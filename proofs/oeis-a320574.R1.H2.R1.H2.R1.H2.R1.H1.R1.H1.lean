import OMAReductions.R_oeis_a320574_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Step oeis-a320574.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a320574.R1.H2.R1.H2.R1.H2.R1.H1.R1
-- Odd boards n = 7, 9, 11, 13: a centrally symmetric permutation is fixed by its first n/2 values.
-- A Bool search enumerates these prefixes (skipping values that clash with injectivity or symmetry),
-- and at every leaf checks one of the swaps (0,1), (0,2), (0,4): the squared distances of the old
-- permutation go into a bit mask, the new distances of the two swapped rows that miss the mask are
-- collected without repetition, and at least four must remain. Soundness lemmas turn a passing leaf
-- into the Finset statement; the search runs in the kernel, split into chunks by prefix.

namespace OMAa320574odd

def ad (a b : ℕ) : ℕ := a - b + (b - a)

def dq (i j a b : ℕ) : ℕ := ad i j * ad i j + ad a b * ad a b

def rowMask (i a : ℕ) : ℕ → List ℕ → ℕ → ℕ
  | _, [], acc => acc
  | j, b :: rest, acc => rowMask i a (j + 1) rest (acc ||| 1 <<< dq i j a b)

def maskL : ℕ → List ℕ → ℕ → ℕ
  | _, [], acc => acc
  | i, a :: rest, acc => maskL (i + 1) rest (rowMask i a (i + 1) rest acc)

def gS (s : List ℕ) (x y i : ℕ) : ℕ :=
  if i = x then s.getD y 0 else if i = y then s.getD x 0 else s.getD i 0

def tL (s : List ℕ) (x y : ℕ) : List ℕ := (List.range s.length).map (gS s x y)

def rowD (x a : ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | j, b :: rest => if j = x then rowD x a (j + 1) rest else dq x j a b :: rowD x a (j + 1) rest

def collect (m : ℕ) : List ℕ → ℕ → List ℕ → List ℕ
  | [], _, acc => acc
  | d :: l, seen, acc =>
    if m.testBit d || seen.testBit d then collect m l seen acc
    else collect m l (seen ||| 1 <<< d) (d :: acc)

def valid (n x y : ℕ) : Bool :=
  x < n && y < n && x != y && x + y != n - 1 && x + x != n - 1 && y + y != n - 1

def cnt (m x y : ℕ) (t : List ℕ) : ℕ :=
  (collect m (rowD x (t.getD x 0) 0 t ++ rowD y (t.getD y 0) 0 t) 0 []).length

def test (n : ℕ) (s : List ℕ) (m x y : ℕ) : Bool :=
  valid n x y && decide (4 ≤ cnt m x y (tL s x y))

def cands : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 4)]

def full (n : ℕ) (pre : List ℕ) : List ℕ :=
  pre ++ (if n % 2 = 1 then [n / 2] else []) ++ (pre.map (fun v => n - 1 - v)).reverse

def leafS (n : ℕ) (s : List ℕ) : Bool :=
  cands.any (fun c => test n s (maskL 0 s 0) c.1 c.2)

def leaf (n : ℕ) (pre : List ℕ) : Bool := leafS n (full n pre)

def conflict (n : ℕ) (pre : List ℕ) (v : ℕ) : Bool :=
  pre.any (fun u => u == v || u + v == n - 1) || v + v == n - 1

def enumB (n : ℕ) : ℕ → List ℕ → Bool
  | 0, pre => leaf n pre
  | r + 1, pre => (List.range n).all (fun v => conflict n pre v || enumB n r (pre ++ [v]))

-- Bit masks

lemma testBit_one_shl (e : ℕ) : (1 <<< e).testBit e = true := by
  rw [Nat.one_shiftLeft]; exact Nat.testBit_two_pow_self

lemma rowMask_mono (i a : ℕ) : ∀ (l : List ℕ) (j acc d : ℕ), acc.testBit d = true →
    (rowMask i a j l acc).testBit d = true
  | [], _, _, _, h => h
  | b :: rest, j, acc, d, h => by
    rw [rowMask]
    exact rowMask_mono i a rest (j + 1) _ d (by simp [Nat.testBit_or, h])

lemma rowMask_hit (i a : ℕ) : ∀ (l : List ℕ) (j acc q : ℕ), q < l.length →
    (rowMask i a j l acc).testBit (dq i (j + q) a (l.getD q 0)) = true
  | [], _, _, _, h => by simp at h
  | b :: rest, j, acc, 0, _ => by
    rw [rowMask]
    exact rowMask_mono i a rest (j + 1) _ _ (by simp [Nat.testBit_or, testBit_one_shl])
  | b :: rest, j, acc, q + 1, h => by
    rw [rowMask]
    have := rowMask_hit i a rest (j + 1) (acc ||| 1 <<< dq i j a b) q
      (by simp at h; omega)
    rw [show j + 1 + q = j + (q + 1) by omega] at this
    simpa using this

lemma maskL_mono : ∀ (l : List ℕ) (i acc d : ℕ), acc.testBit d = true →
    (maskL i l acc).testBit d = true
  | [], _, _, _, h => h
  | a :: rest, i, acc, d, h => by
    rw [maskL]
    exact maskL_mono rest (i + 1) _ d (rowMask_mono i a rest (i + 1) acc d h)

lemma maskL_hit : ∀ (l : List ℕ) (i acc p q : ℕ), p < q → q < l.length →
    (maskL i l acc).testBit (dq (i + p) (i + q) (l.getD p 0) (l.getD q 0)) = true
  | [], _, _, _, _, _, h => by simp at h
  | a :: rest, i, acc, 0, q + 1, _, h => by
    rw [maskL]
    apply maskL_mono
    have := rowMask_hit i a rest (i + 1) acc q (by simp at h; omega)
    rw [show i + 1 + q = i + (q + 1) by omega] at this
    simpa using this
  | a :: rest, i, acc, p + 1, q + 1, hpq, h => by
    rw [maskL]
    have := maskL_hit rest (i + 1) (rowMask i a (i + 1) rest acc) p q (by omega)
      (by simp at h; omega)
    rw [show i + 1 + p = i + (p + 1) by omega, show i + 1 + q = i + (q + 1) by omega] at this
    simpa using this
  | _ :: _, _, _, _ + 1, 0, hpq, _ => by omega
  | _ :: _, _, _, 0, 0, hpq, _ => by omega

lemma rowD_mem (x a : ℕ) : ∀ (l : List ℕ) (j d : ℕ), d ∈ rowD x a j l →
    ∃ q, q < l.length ∧ j + q ≠ x ∧ d = dq x (j + q) a (l.getD q 0)
  | [], _, _, h => by simp [rowD] at h
  | b :: rest, j, d, h => by
    rw [rowD] at h
    split_ifs at h with hj
    · obtain ⟨q, hq, hqx, rfl⟩ := rowD_mem x a rest (j + 1) d h
      exact ⟨q + 1, by simp; omega, by omega, by rw [show j + (q + 1) = j + 1 + q by omega]; simp⟩
    · rw [List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨0, by simp, by omega, by simp⟩
      · obtain ⟨q, hq, hqx, rfl⟩ := rowD_mem x a rest (j + 1) d h
        exact ⟨q + 1, by simp; omega, by omega, by rw [show j + (q + 1) = j + 1 + q by omega]; simp⟩

lemma collect_spec (m : ℕ) : ∀ (l : List ℕ) (seen : ℕ) (acc : List ℕ), acc.Nodup →
    (∀ e ∈ acc, seen.testBit e = true) →
    (collect m l seen acc).Nodup ∧
      ∀ e ∈ collect m l seen acc, e ∈ acc ∨ (e ∈ l ∧ m.testBit e = false)
  | [], _, acc, hn, _ => ⟨by simpa [collect] using hn, fun e he => Or.inl (by simpa [collect] using he)⟩
  | d :: l, seen, acc, hn, hs => by
    rw [collect]
    split_ifs with hc
    · obtain ⟨h1, h2⟩ := collect_spec m l seen acc hn hs
      refine ⟨h1, fun e he => ?_⟩
      rcases h2 e he with h | ⟨h, h'⟩
      · exact Or.inl h
      · exact Or.inr ⟨List.mem_cons_of_mem _ h, h'⟩
    · simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hc
      obtain ⟨hm, hsd⟩ := hc
      have hn' : (d :: acc).Nodup := by
        rw [List.nodup_cons]
        refine ⟨fun h => ?_, hn⟩
        have := hs d h
        rw [hsd] at this
        exact Bool.false_ne_true this
      have hs' : ∀ e ∈ d :: acc, (seen ||| 1 <<< d).testBit e = true := by
        intro e he
        rw [Nat.testBit_or]
        rcases List.mem_cons.mp he with rfl | he
        · simp [testBit_one_shl]
        · simp [hs e he]
      obtain ⟨h1, h2⟩ := collect_spec m l _ _ hn' hs'
      refine ⟨h1, fun e he => ?_⟩
      rcases h2 e he with h | ⟨h, h'⟩
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inr ⟨List.mem_cons_self .., hm⟩
        · exact Or.inl h
      · exact Or.inr ⟨List.mem_cons_of_mem _ h, h'⟩

lemma cast_dq (i j a b : ℕ) :
    ((dq i j a b : ℕ) : ℤ) = ((i : ℤ) - j) ^ 2 + ((a : ℤ) - b) ^ 2 := by
  have h1 : ((ad i j : ℕ) : ℤ) = i - j ∨ ((ad i j : ℕ) : ℤ) = j - i := by
    unfold ad; omega
  have h2 : ((ad a b : ℕ) : ℤ) = a - b ∨ ((ad a b : ℕ) : ℤ) = b - a := by
    unfold ad; omega
  unfold dq
  push_cast
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] <;> ring

lemma dq_comm (i j a b : ℕ) : dq i j a b = dq j i b a := by
  unfold dq
  rw [show ad j i = ad i j by unfold ad; omega, show ad b a = ad a b by unfold ad; omega]

-- From a permutation to Finsets

section perm

variable {n : ℕ}

def colors (τ : Equiv.Perm (Fin n)) : Finset ℤ :=
  (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)).image
    (fun p => ((p.1 : ℤ) - p.2) ^ 2 + ((τ p.1 : ℤ) - τ p.2) ^ 2)

lemma mem_colors (τ : Equiv.Perm (Fin n)) (i j : ℕ) (hi : i < n) (hj : j < n) (hij : i ≠ j) :
    ((dq i j (τ ⟨i, hi⟩).val (τ ⟨j, hj⟩).val : ℕ) : ℤ) ∈ colors τ := by
  unfold colors
  rw [Finset.mem_image]
  rcases lt_or_gt_of_ne hij with h | h
  · refine ⟨(⟨i, hi⟩, ⟨j, hj⟩), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact Fin.mk_lt_mk.mpr h
    · rw [cast_dq]
  · refine ⟨(⟨j, hj⟩, ⟨i, hi⟩), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact Fin.mk_lt_mk.mpr h
    · rw [dq_comm, cast_dq]

lemma not_mem_colors (σ : Equiv.Perm (Fin n)) (s : List ℕ)
    (hs : ∀ i (h : i < n), s.getD i 0 = (σ ⟨i, h⟩).val) (hlen : s.length = n) (d : ℕ)
    (hd : (maskL 0 s 0).testBit d = false) : (d : ℤ) ∉ colors σ := by
  unfold colors
  rw [Finset.mem_image]
  rintro ⟨⟨p, q⟩, hpq, he⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hpq
  have hit := maskL_hit s 0 0 p.val q.val hpq (by rw [hlen]; exact q.isLt)
  rw [hs p.val p.isLt, hs q.val q.isLt] at hit
  simp only [zero_add, Fin.eta] at hit
  have : dq p.val q.val (σ p).val (σ q).val = d := by
    have h2 : ((dq p.val q.val (σ p).val (σ q).val : ℕ) : ℤ) = d := by
      rw [cast_dq]; exact he
    exact_mod_cast h2
  rw [this, hd] at hit
  exact Bool.false_ne_true hit

lemma leaf_sound (σ : Equiv.Perm (Fin n)) (s : List ℕ)
    (hs : ∀ i (h : i < n), s.getD i 0 = (σ ⟨i, h⟩).val) (hlen : s.length = n) (x y : ℕ)
    (ht : test n s (maskL 0 s 0) x y = true) :
    ∃ x y : Fin n, x ≠ y ∧
      (∀ i : Fin n, (i = x ∨ i = y) → ¬ (i.rev = x ∨ i.rev = y)) ∧
      4 ≤ (colors (σ * Equiv.swap x y) \ colors σ).card := by
  unfold test valid at ht
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at ht
  obtain ⟨⟨⟨⟨⟨⟨hx, hy⟩, hxy⟩, hs1⟩, hs2⟩, hs3⟩, hcount⟩ := ht
  refine ⟨⟨x, hx⟩, ⟨y, hy⟩, ?_, ?_, ?_⟩
  · intro h; exact hxy (congrArg Fin.val h)
  · intro i hi hr
    have hn : 0 < n := by omega
    rcases hi with hi | hi <;> rcases hr with hr | hr <;>
      · have := congrArg Fin.val hi
        have := congrArg Fin.val hr
        simp only [Fin.val_rev] at *
        omega
  · set τ := σ * Equiv.swap (⟨x, hx⟩ : Fin n) ⟨y, hy⟩
    have hg : ∀ i (hi : i < n), gS s x y i = (τ ⟨i, hi⟩).val := by
      intro i hi
      show gS s x y i = (σ (Equiv.swap (⟨x, hx⟩ : Fin n) ⟨y, hy⟩ ⟨i, hi⟩)).val
      rw [Equiv.swap_apply_def]
      unfold gS
      by_cases h1 : i = x
      · have e : (⟨i, hi⟩ : Fin n) = ⟨x, hx⟩ := Fin.ext h1
        rw [if_pos h1, if_pos e, hs y hy]
      · have e1 : (⟨i, hi⟩ : Fin n) ≠ ⟨x, hx⟩ := fun h => h1 (congrArg Fin.val h)
        by_cases h2 : i = y
        · have e2 : (⟨i, hi⟩ : Fin n) = ⟨y, hy⟩ := Fin.ext h2
          rw [if_neg h1, if_pos h2, if_neg e1, if_pos e2, hs x hx]
        · have e2 : (⟨i, hi⟩ : Fin n) ≠ ⟨y, hy⟩ := fun h => h2 (congrArg Fin.val h)
          rw [if_neg h1, if_neg h2, if_neg e1, if_neg e2, hs i hi]
    set t := tL s x y with ht
    have htlen : t.length = n := by simp [t, tL, hlen]
    have htg : ∀ i (hi : i < n), t.getD i 0 = (τ ⟨i, hi⟩).val := by
      intro i hi
      rw [List.getD_eq_getElem _ _ (by rw [htlen]; exact hi)]
      simp only [t, tL, List.getElem_map, List.getElem_range]
      exact hg i hi
    set L := rowD x (t.getD x 0) 0 t ++ rowD y (t.getD y 0) 0 t
    set N := collect (maskL 0 s 0) L 0 []
    obtain ⟨hnd, hmem⟩ := collect_spec (maskL 0 s 0) L 0 [] List.nodup_nil (by simp)
    have hsub : N.toFinset.image (fun d : ℕ => (d : ℤ)) ⊆ colors τ \ colors σ := by
      intro z hz
      rw [Finset.mem_image] at hz
      obtain ⟨d, hd, rfl⟩ := hz
      rw [List.mem_toFinset] at hd
      rcases hmem d hd with h | ⟨hd1, hd2⟩
      · simp at h
      rw [Finset.mem_sdiff]
      refine ⟨?_, not_mem_colors σ s hs hlen d hd2⟩
      rcases List.mem_append.mp hd1 with hd1 | hd1
      · obtain ⟨q, hq, hqx, rfl⟩ := rowD_mem x _ t 0 d hd1
        rw [zero_add] at hqx ⊢
        rw [htlen] at hq
        rw [htg x hx, htg q hq]
        exact mem_colors τ x q hx hq (Ne.symm hqx)
      · obtain ⟨q, hq, hqx, rfl⟩ := rowD_mem y _ t 0 d hd1
        rw [zero_add] at hqx ⊢
        rw [htlen] at hq
        rw [htg y hy, htg q hq]
        exact mem_colors τ y q hy hq (Ne.symm hqx)
    calc 4 ≤ N.length := hcount
      _ = N.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
      _ = (N.toFinset.image (fun d : ℕ => (d : ℤ))).card :=
          (Finset.card_image_of_injective _ Nat.cast_injective).symm
      _ ≤ _ := Finset.card_le_card hsub

end perm

-- Enumeration

def okExt (n : ℕ) : List ℕ → List ℕ → Prop
  | _, [] => True
  | pre, v :: L => v < n ∧ conflict n pre v = false ∧ okExt n (pre ++ [v]) L

lemma enum_sound (n : ℕ) : ∀ (L pre : List ℕ), enumB n L.length pre = true → okExt n pre L →
    leaf n (pre ++ L) = true
  | [], pre, h, _ => by simpa [enumB] using h
  | v :: L, pre, h, hok => by
    obtain ⟨hv, hc, hrest⟩ := hok
    rw [List.length_cons, enumB, List.all_eq_true] at h
    have h2 := h v (List.mem_range.mpr hv)
    rw [hc, Bool.false_or] at h2
    have := enum_sound n L (pre ++ [v]) h2 hrest
    simpa using this

section sym

variable {n : ℕ} (σ : Equiv.Perm (Fin n))

def fσ (i : ℕ) : ℕ := if h : i < n then (σ ⟨i, h⟩).val else 0

variable {σ}

lemma fσ_lt (i : ℕ) (hi : i < n) : fσ σ i < n := by
  simp [fσ, hi]

lemma fσ_inj (i j : ℕ) (hi : i < n) (hj : j < n) (h : fσ σ i = fσ σ j) : i = j := by
  simp only [fσ, hi, hj, dite_true] at h
  have := σ.injective (Fin.ext h)
  simpa using this

lemma fσ_sym (hσ : Fin.revPerm * σ * Fin.revPerm = σ) (i : ℕ) (hi : i < n) :
    fσ σ (n - 1 - i) = n - 1 - fσ σ i := by
  have e := DFunLike.congr_fun hσ (Fin.rev ⟨i, hi⟩)
  change (σ (Fin.rev ⟨i, hi⟩).rev).rev = σ (Fin.rev ⟨i, hi⟩) at e
  rw [Fin.rev_rev] at e
  have e2 := congrArg Fin.val e
  simp only [Fin.val_rev] at e2
  have h1 : n - 1 - i < n := by omega
  simp only [fσ, hi, h1, dite_true]
  have : (Fin.rev (⟨i, hi⟩ : Fin n)) = ⟨n - 1 - i, h1⟩ := by
    ext; simp only [Fin.val_rev]; omega
  rw [this] at e2
  have := (σ ⟨i, hi⟩).isLt
  omega

lemma ok_sigma (hσ : Fin.revPerm * σ * Fin.revPerm = σ) (k : ℕ) (hn : n = 2 * k + 1) :
    ∀ b a, a + b = k → okExt n ((List.range a).map (fσ σ)) ((List.range' a b).map (fσ σ))
  | 0, _, _ => by simp [okExt]
  | b + 1, a, hab => by
    rw [List.range'_succ, List.map_cons, okExt]
    refine ⟨fσ_lt a (by omega), ?_, ?_⟩
    · unfold conflict
      rw [Bool.or_eq_false_iff, List.any_eq_false]
      refine ⟨?_, ?_⟩
      · intro u hu
        rw [List.mem_map] at hu
        obtain ⟨i, hi, rfl⟩ := hu
        rw [List.mem_range] at hi
        simp only [Bool.or_eq_true, beq_iff_eq, not_or]
        refine ⟨fun h => by have := fσ_inj i a (by omega) (by omega) h; omega, fun h => ?_⟩
        have hs := fσ_sym hσ i (by omega)
        have hlt := fσ_lt (σ := σ) i (by omega)
        have : fσ σ (n - 1 - i) = fσ σ a := by omega
        have := fσ_inj _ _ (by omega) (by omega) this
        omega
      · simp only [beq_eq_false_iff_ne, ne_eq]
        intro h
        have hs := fσ_sym hσ a (by omega)
        have hlt := fσ_lt (σ := σ) a (by omega)
        have : fσ σ (n - 1 - a) = fσ σ a := by omega
        have := fσ_inj _ _ (by omega) (by omega) this
        omega
    · have := ok_sigma hσ k hn b (a + 1) (by omega)
      rwa [List.range_succ, List.map_append] at this

lemma full_eq (hσ : Fin.revPerm * σ * Fin.revPerm = σ) (k : ℕ) (hn : n = 2 * k + 1) :
    full n ((List.range k).map (fσ σ)) = (List.range n).map (fσ σ) := by
  have hmod : n % 2 = 1 := by omega
  have hdiv : n / 2 = k := by omega
  unfold full
  rw [if_pos hmod, hdiv]
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp only [List.length_map, List.length_range] at h2
    rw [List.getElem_map, List.getElem_range]
    by_cases hik : i < k
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]
      simp
    · by_cases hik2 : i = k
      · subst hik2
        rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]
        simp only [List.length_map, List.length_range, Nat.sub_self, List.getElem_singleton]
        have hs := fσ_sym hσ i (by omega)
        have hlt := fσ_lt (σ := σ) i (by omega)
        rw [show n - 1 - i = i by omega] at hs
        omega
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_append, List.length_map, List.length_range, List.length_singleton,
          List.getElem_reverse, List.getElem_map, List.getElem_range]
        have hs := fσ_sym hσ i (by omega)
        have hlt := fσ_lt (σ := σ) i (by omega)
        rw [show k - 1 - (i - (k + 1)) = n - 1 - i by omega, hs]
        omega

theorem solve (k : ℕ) (hn : n = 2 * k + 1) (hE : enumB n k [] = true)
    (hσ : Fin.revPerm * σ * Fin.revPerm = σ) :
    ∃ x y : Fin n, x ≠ y ∧
      (∀ i : Fin n, (i = x ∨ i = y) → ¬ (i.rev = x ∨ i.rev = y)) ∧
      4 ≤ (colors (σ * Equiv.swap x y) \ colors σ).card := by
  have hok := ok_sigma hσ k hn k 0 (by omega)
  rw [← List.range_eq_range'] at hok
  have hl := enum_sound n ((List.range k).map (fσ σ)) [] (by simpa using hE) (by simpa using hok)
  rw [List.nil_append] at hl
  unfold leaf leafS at hl
  rw [List.any_eq_true] at hl
  obtain ⟨c, _, hc⟩ := hl
  rw [full_eq hσ k hn] at hc
  refine leaf_sound σ _ ?_ (by simp) c.1 c.2 hc
  intro i hi
  rw [List.getD_eq_getElem _ _ (by simpa using hi)]
  simp [fσ, hi]

end sym

lemma level (n r : ℕ) (pre : List ℕ)
    (h : ∀ v, v < n → conflict n pre v = false → enumB n r (pre ++ [v]) = true) :
    enumB n (r + 1) pre = true := by
  rw [enumB, List.all_eq_true]
  intro v hv
  rw [List.mem_range] at hv
  cases hc : conflict n pre v
  · rw [Bool.false_or]; exact h v hv hc
  · rfl

theorem e7_top : enumB 7 3 [] = true := by decide +kernel

theorem e9_top : enumB 9 4 [] = true := by decide +kernel

theorem e11_0 : enumB 11 4 [0] = true := by decide +kernel

theorem e11_1 : enumB 11 4 [1] = true := by decide +kernel

theorem e11_2 : enumB 11 4 [2] = true := by decide +kernel

theorem e11_3 : enumB 11 4 [3] = true := by decide +kernel

theorem e11_4 : enumB 11 4 [4] = true := by decide +kernel

theorem e11_6 : enumB 11 4 [6] = true := by decide +kernel

theorem e11_7 : enumB 11 4 [7] = true := by decide +kernel

theorem e11_8 : enumB 11 4 [8] = true := by decide +kernel

theorem e11_9 : enumB 11 4 [9] = true := by decide +kernel

theorem e11_10 : enumB 11 4 [10] = true := by decide +kernel

theorem e11_top : enumB 11 5 [] = true := by
  apply level
  intro v hv hc
  interval_cases v
  · exact e11_0
  · exact e11_1
  · exact e11_2
  · exact e11_3
  · exact e11_4
  · revert hc; decide
  · exact e11_6
  · exact e11_7
  · exact e11_8
  · exact e11_9
  · exact e11_10

theorem e13_0_1 : enumB 13 4 [0, 1] = true := by decide +kernel

theorem e13_0_2 : enumB 13 4 [0, 2] = true := by decide +kernel

theorem e13_0_3 : enumB 13 4 [0, 3] = true := by decide +kernel

theorem e13_0_4 : enumB 13 4 [0, 4] = true := by decide +kernel

theorem e13_0_5 : enumB 13 4 [0, 5] = true := by decide +kernel

theorem e13_0_7 : enumB 13 4 [0, 7] = true := by decide +kernel

theorem e13_0_8 : enumB 13 4 [0, 8] = true := by decide +kernel

theorem e13_0_9 : enumB 13 4 [0, 9] = true := by decide +kernel

theorem e13_0_10 : enumB 13 4 [0, 10] = true := by decide +kernel

theorem e13_0_11 : enumB 13 4 [0, 11] = true := by decide +kernel

theorem e13_1_0 : enumB 13 4 [1, 0] = true := by decide +kernel

theorem e13_1_2 : enumB 13 4 [1, 2] = true := by decide +kernel

theorem e13_1_3 : enumB 13 4 [1, 3] = true := by decide +kernel

theorem e13_1_4 : enumB 13 4 [1, 4] = true := by decide +kernel

theorem e13_1_5 : enumB 13 4 [1, 5] = true := by decide +kernel

theorem e13_1_7 : enumB 13 4 [1, 7] = true := by decide +kernel

theorem e13_1_8 : enumB 13 4 [1, 8] = true := by decide +kernel

theorem e13_1_9 : enumB 13 4 [1, 9] = true := by decide +kernel

theorem e13_1_10 : enumB 13 4 [1, 10] = true := by decide +kernel

theorem e13_1_12 : enumB 13 4 [1, 12] = true := by decide +kernel

theorem e13_2_0 : enumB 13 4 [2, 0] = true := by decide +kernel

theorem e13_2_1 : enumB 13 4 [2, 1] = true := by decide +kernel

theorem e13_2_3 : enumB 13 4 [2, 3] = true := by decide +kernel

theorem e13_2_4 : enumB 13 4 [2, 4] = true := by decide +kernel

theorem e13_2_5 : enumB 13 4 [2, 5] = true := by decide +kernel

theorem e13_2_7 : enumB 13 4 [2, 7] = true := by decide +kernel

theorem e13_2_8 : enumB 13 4 [2, 8] = true := by decide +kernel

theorem e13_2_9 : enumB 13 4 [2, 9] = true := by decide +kernel

theorem e13_2_11 : enumB 13 4 [2, 11] = true := by decide +kernel

theorem e13_2_12 : enumB 13 4 [2, 12] = true := by decide +kernel

theorem e13_3_0 : enumB 13 4 [3, 0] = true := by decide +kernel

theorem e13_3_1 : enumB 13 4 [3, 1] = true := by decide +kernel

theorem e13_3_2 : enumB 13 4 [3, 2] = true := by decide +kernel

theorem e13_3_4 : enumB 13 4 [3, 4] = true := by decide +kernel

theorem e13_3_5 : enumB 13 4 [3, 5] = true := by decide +kernel

theorem e13_3_7 : enumB 13 4 [3, 7] = true := by decide +kernel

theorem e13_3_8 : enumB 13 4 [3, 8] = true := by decide +kernel

theorem e13_3_10 : enumB 13 4 [3, 10] = true := by decide +kernel

theorem e13_3_11 : enumB 13 4 [3, 11] = true := by decide +kernel

theorem e13_3_12 : enumB 13 4 [3, 12] = true := by decide +kernel

theorem e13_4_0 : enumB 13 4 [4, 0] = true := by decide +kernel

theorem e13_4_1 : enumB 13 4 [4, 1] = true := by decide +kernel

theorem e13_4_2 : enumB 13 4 [4, 2] = true := by decide +kernel

theorem e13_4_3 : enumB 13 4 [4, 3] = true := by decide +kernel

theorem e13_4_5 : enumB 13 4 [4, 5] = true := by decide +kernel

theorem e13_4_7 : enumB 13 4 [4, 7] = true := by decide +kernel

theorem e13_4_9 : enumB 13 4 [4, 9] = true := by decide +kernel

theorem e13_4_10 : enumB 13 4 [4, 10] = true := by decide +kernel

theorem e13_4_11 : enumB 13 4 [4, 11] = true := by decide +kernel

theorem e13_4_12 : enumB 13 4 [4, 12] = true := by decide +kernel

theorem e13_5_0 : enumB 13 4 [5, 0] = true := by decide +kernel

theorem e13_5_1 : enumB 13 4 [5, 1] = true := by decide +kernel

theorem e13_5_2 : enumB 13 4 [5, 2] = true := by decide +kernel

theorem e13_5_3 : enumB 13 4 [5, 3] = true := by decide +kernel

theorem e13_5_4 : enumB 13 4 [5, 4] = true := by decide +kernel

theorem e13_5_8 : enumB 13 4 [5, 8] = true := by decide +kernel

theorem e13_5_9 : enumB 13 4 [5, 9] = true := by decide +kernel

theorem e13_5_10 : enumB 13 4 [5, 10] = true := by decide +kernel

theorem e13_5_11 : enumB 13 4 [5, 11] = true := by decide +kernel

theorem e13_5_12 : enumB 13 4 [5, 12] = true := by decide +kernel

theorem e13_7_0 : enumB 13 4 [7, 0] = true := by decide +kernel

theorem e13_7_1 : enumB 13 4 [7, 1] = true := by decide +kernel

theorem e13_7_2 : enumB 13 4 [7, 2] = true := by decide +kernel

theorem e13_7_3 : enumB 13 4 [7, 3] = true := by decide +kernel

theorem e13_7_4 : enumB 13 4 [7, 4] = true := by decide +kernel

theorem e13_7_8 : enumB 13 4 [7, 8] = true := by decide +kernel

theorem e13_7_9 : enumB 13 4 [7, 9] = true := by decide +kernel

theorem e13_7_10 : enumB 13 4 [7, 10] = true := by decide +kernel

theorem e13_7_11 : enumB 13 4 [7, 11] = true := by decide +kernel

theorem e13_7_12 : enumB 13 4 [7, 12] = true := by decide +kernel

theorem e13_8_0 : enumB 13 4 [8, 0] = true := by decide +kernel

theorem e13_8_1 : enumB 13 4 [8, 1] = true := by decide +kernel

theorem e13_8_2 : enumB 13 4 [8, 2] = true := by decide +kernel

theorem e13_8_3 : enumB 13 4 [8, 3] = true := by decide +kernel

theorem e13_8_5 : enumB 13 4 [8, 5] = true := by decide +kernel

theorem e13_8_7 : enumB 13 4 [8, 7] = true := by decide +kernel

theorem e13_8_9 : enumB 13 4 [8, 9] = true := by decide +kernel

theorem e13_8_10 : enumB 13 4 [8, 10] = true := by decide +kernel

theorem e13_8_11 : enumB 13 4 [8, 11] = true := by decide +kernel

theorem e13_8_12 : enumB 13 4 [8, 12] = true := by decide +kernel

theorem e13_9_0 : enumB 13 4 [9, 0] = true := by decide +kernel

theorem e13_9_1 : enumB 13 4 [9, 1] = true := by decide +kernel

theorem e13_9_2 : enumB 13 4 [9, 2] = true := by decide +kernel

theorem e13_9_4 : enumB 13 4 [9, 4] = true := by decide +kernel

theorem e13_9_5 : enumB 13 4 [9, 5] = true := by decide +kernel

theorem e13_9_7 : enumB 13 4 [9, 7] = true := by decide +kernel

theorem e13_9_8 : enumB 13 4 [9, 8] = true := by decide +kernel

theorem e13_9_10 : enumB 13 4 [9, 10] = true := by decide +kernel

theorem e13_9_11 : enumB 13 4 [9, 11] = true := by decide +kernel

theorem e13_9_12 : enumB 13 4 [9, 12] = true := by decide +kernel

theorem e13_10_0 : enumB 13 4 [10, 0] = true := by decide +kernel

theorem e13_10_1 : enumB 13 4 [10, 1] = true := by decide +kernel

theorem e13_10_3 : enumB 13 4 [10, 3] = true := by decide +kernel

theorem e13_10_4 : enumB 13 4 [10, 4] = true := by decide +kernel

theorem e13_10_5 : enumB 13 4 [10, 5] = true := by decide +kernel

theorem e13_10_7 : enumB 13 4 [10, 7] = true := by decide +kernel

theorem e13_10_8 : enumB 13 4 [10, 8] = true := by decide +kernel

theorem e13_10_9 : enumB 13 4 [10, 9] = true := by decide +kernel

theorem e13_10_11 : enumB 13 4 [10, 11] = true := by decide +kernel

theorem e13_10_12 : enumB 13 4 [10, 12] = true := by decide +kernel

theorem e13_11_0 : enumB 13 4 [11, 0] = true := by decide +kernel

theorem e13_11_2 : enumB 13 4 [11, 2] = true := by decide +kernel

theorem e13_11_3 : enumB 13 4 [11, 3] = true := by decide +kernel

theorem e13_11_4 : enumB 13 4 [11, 4] = true := by decide +kernel

theorem e13_11_5 : enumB 13 4 [11, 5] = true := by decide +kernel

theorem e13_11_7 : enumB 13 4 [11, 7] = true := by decide +kernel

theorem e13_11_8 : enumB 13 4 [11, 8] = true := by decide +kernel

theorem e13_11_9 : enumB 13 4 [11, 9] = true := by decide +kernel

theorem e13_11_10 : enumB 13 4 [11, 10] = true := by decide +kernel

theorem e13_11_12 : enumB 13 4 [11, 12] = true := by decide +kernel

theorem e13_12_1 : enumB 13 4 [12, 1] = true := by decide +kernel

theorem e13_12_2 : enumB 13 4 [12, 2] = true := by decide +kernel

theorem e13_12_3 : enumB 13 4 [12, 3] = true := by decide +kernel

theorem e13_12_4 : enumB 13 4 [12, 4] = true := by decide +kernel

theorem e13_12_5 : enumB 13 4 [12, 5] = true := by decide +kernel

theorem e13_12_7 : enumB 13 4 [12, 7] = true := by decide +kernel

theorem e13_12_8 : enumB 13 4 [12, 8] = true := by decide +kernel

theorem e13_12_9 : enumB 13 4 [12, 9] = true := by decide +kernel

theorem e13_12_10 : enumB 13 4 [12, 10] = true := by decide +kernel

theorem e13_12_11 : enumB 13 4 [12, 11] = true := by decide +kernel

theorem e13_0 : enumB 13 5 [0] = true := by
  apply level
  intro v hv hc
  interval_cases v
  · revert hc; decide
  · exact e13_0_1
  · exact e13_0_2
  · exact e13_0_3
  · exact e13_0_4
  · exact e13_0_5
  · revert hc; decide
  · exact e13_0_7
  · exact e13_0_8
  · exact e13_0_9
  · exact e13_0_10
  · exact e13_0_11
  · revert hc; decide

theorem e13_1 : enumB 13 5 [1] = true := by
  apply level
  intro v hv hc
  interval_cases v
  · exact e13_1_0
  · revert hc; decide
  · exact e13_1_2
  · exact e13_1_3
  · exact e13_1_4
  · exact e13_1_5
  · revert hc; decide
  · exact e13_1_7
  · exact e13_1_8
  · exact e13_1_9
  · exact e13_1_10
  · revert hc; decide
  · exact e13_1_12

theorem e13_2 : enumB 13 5 [2] = true := by
  apply level
  intro v hv hc
  interval_cases v
  · exact e13_2_0
  · exact e13_2_1
  · revert hc; decide
  · exact e13_2_3
  · exact e13_2_4
  · exact e13_2_5
  · revert hc; decide
  · exact e13_2_7
  · exact e13_2_8
  · exact e13_2_9
  · revert hc; decide
  · exact e13_2_11
  · exact e13_2_12

theorem e13_3 : enumB 13 5 [3] = true := by
  apply level
  intro v hv hc
  interval_cases v
  · exact e13_3_0
  · exact e13_3_1
  · exact e13_3_2
  · revert hc; decide
  · exact e13_3_4
  · exact e13_3_5
  · revert hc; decide
  · exact e13_3_7
  · exact e13_3_8
  · revert hc; decide
  · exact e13_3_10
  · exact e13_3_11
  · exact e13_3_12

theorem e13_4 : enumB 13 5 [4] = true := by
  apply level
  intro v hv hc
  interval_cases v
  · exact e13_4_0
  · exact e13_4_1
  · exact e13_4_2
  · exact e13_4_3
  · revert hc; decide
  · exact e13_4_5
  · revert hc; decide
  · exact e13_4_7
  · revert hc; decide
  · exact e13_4_9
  · exact e13_4_10
  · exact e13_4_11
  · exact e13_4_12

theorem e13_5 : enumB 13 5 [5] = true := by
  apply level
  intro v hv hc
  interval_cases v
  · exact e13_5_0
  · exact e13_5_1
  · exact e13_5_2
  · exact e13_5_3
  · exact e13_5_4
  · revert hc; decide
  · revert hc; decide
  · revert hc; decide
  · exact e13_5_8
  · exact e13_5_9
  · exact e13_5_10
  · exact e13_5_11
  · exact e13_5_12

theorem e13_7 : enumB 13 5 [7] = true := by
  apply level
  intro v hv hc
  interval_cases v
  · exact e13_7_0
  · exact e13_7_1
  · exact e13_7_2
  · exact e13_7_3
  · exact e13_7_4
  · revert hc; decide
  · revert hc; decide
  · revert hc; decide
  · exact e13_7_8
  · exact e13_7_9
  · exact e13_7_10
  · exact e13_7_11
  · exact e13_7_12

theorem e13_8 : enumB 13 5 [8] = true := by
  apply level
  intro v hv hc
  interval_cases v
  · exact e13_8_0
  · exact e13_8_1
  · exact e13_8_2
  · exact e13_8_3
  · revert hc; decide
  · exact e13_8_5
  · revert hc; decide
  · exact e13_8_7
  · revert hc; decide
  · exact e13_8_9
  · exact e13_8_10
  · exact e13_8_11
  · exact e13_8_12

theorem e13_9 : enumB 13 5 [9] = true := by
  apply level
  intro v hv hc
  interval_cases v
  · exact e13_9_0
  · exact e13_9_1
  · exact e13_9_2
  · revert hc; decide
  · exact e13_9_4
  · exact e13_9_5
  · revert hc; decide
  · exact e13_9_7
  · exact e13_9_8
  · revert hc; decide
  · exact e13_9_10
  · exact e13_9_11
  · exact e13_9_12

theorem e13_10 : enumB 13 5 [10] = true := by
  apply level
  intro v hv hc
  interval_cases v
  · exact e13_10_0
  · exact e13_10_1
  · revert hc; decide
  · exact e13_10_3
  · exact e13_10_4
  · exact e13_10_5
  · revert hc; decide
  · exact e13_10_7
  · exact e13_10_8
  · exact e13_10_9
  · revert hc; decide
  · exact e13_10_11
  · exact e13_10_12

theorem e13_11 : enumB 13 5 [11] = true := by
  apply level
  intro v hv hc
  interval_cases v
  · exact e13_11_0
  · revert hc; decide
  · exact e13_11_2
  · exact e13_11_3
  · exact e13_11_4
  · exact e13_11_5
  · revert hc; decide
  · exact e13_11_7
  · exact e13_11_8
  · exact e13_11_9
  · exact e13_11_10
  · revert hc; decide
  · exact e13_11_12

theorem e13_12 : enumB 13 5 [12] = true := by
  apply level
  intro v hv hc
  interval_cases v
  · revert hc; decide
  · exact e13_12_1
  · exact e13_12_2
  · exact e13_12_3
  · exact e13_12_4
  · exact e13_12_5
  · revert hc; decide
  · exact e13_12_7
  · exact e13_12_8
  · exact e13_12_9
  · exact e13_12_10
  · exact e13_12_11
  · revert hc; decide

theorem e13_top : enumB 13 6 [] = true := by
  apply level
  intro v hv hc
  interval_cases v
  · exact e13_0
  · exact e13_1
  · exact e13_2
  · exact e13_3
  · exact e13_4
  · exact e13_5
  · revert hc; decide
  · exact e13_7
  · exact e13_8
  · exact e13_9
  · exact e13_10
  · exact e13_11
  · exact e13_12

end OMAa320574odd

open OMAa320574odd in
theorem OMA.solution : OMA.R_oeis_a320574_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro n hodd h6 h13 σ hσ
  obtain ⟨k, rfl⟩ := hodd
  have hk : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
  rcases hk with rfl | rfl | rfl | rfl
  · exact solve 3 rfl e7_top hσ
  · exact solve 4 rfl e9_top hσ
  · exact solve 5 rfl e11_top hσ
  · exact solve 6 rfl e13_top hσ
