import OMAReductions.R_mo_72699_R1

-- Credit: @Oceanswave

/-!
Proof of `OMA.R_mo_72699_R1.H1`.

For every `n ≥ 2`, we construct a Hamiltonian path on the `n × n` grid attaining `f n` turns
(`n^2 - n` for even `n`, `n^2 - n - 1` for odd `n`) by strong induction with step `m ↦ m + 2`.
Base paths for `n = 2, 3` begin with `(0, 0), (1, 0)`. Given a path on `[0, m)^2` starting with
`(0, 0), (1, 0)`, we shift it to `[0, m) × [2, m + 2)`, prepend a 2-cell-wide L-shaped zigzag
covering the remaining `4m + 4` points with `4m + 2` additional turns, and rotate by 180 degrees.
-/

namespace OMAProof.Mo72699H1

open OMA.S_mo_72699

private abbrev Step (u v : ℤ × ℤ) : Prop := |u.1 - v.1| + |u.2 - v.2| = 1

private def shiftY (c : ℤ) (p : ℤ × ℤ) : ℤ × ℤ := (p.1, p.2 + c)
private def swap (p : ℤ × ℤ) : ℤ × ℤ := (p.2, p.1)
private def rot (n : ℕ) (p : ℤ × ℤ) : ℤ × ℤ := ((n : ℤ) - 1 - p.1, (n : ℤ) - 1 - p.2)

private lemma even_iff_mod (k : ℕ) : Even k ↔ k % 2 = 0 :=
  ⟨fun ⟨r, hr⟩ => by omega, fun h => ⟨k / 2, by omega⟩⟩

private lemma ne_of_fst {p q : ℤ × ℤ} (h : p.1 ≠ q.1) : p ≠ q :=
  fun e => h (congrArg Prod.fst e)

private lemma ne_of_snd {p q : ℤ × ℤ} (h : p.2 ≠ q.2) : p ≠ q :=
  fun e => h (congrArg Prod.snd e)

private lemma shiftY_inj (c : ℤ) : Function.Injective (shiftY c) := by
  rintro ⟨x1, y1⟩ ⟨x2, y2⟩ h; simp only [shiftY, Prod.mk.injEq] at h; exact Prod.ext h.1 (by omega)

private lemma swap_inj : Function.Injective swap := by
  rintro ⟨x1, y1⟩ ⟨x2, y2⟩ h; simp only [swap, Prod.mk.injEq] at h; exact Prod.ext h.2 h.1

private lemma rot_inj (n : ℕ) : Function.Injective (rot n) := by
  rintro ⟨x1, y1⟩ ⟨x2, y2⟩ h; simp only [rot, Prod.mk.injEq] at h
  exact Prod.ext (by omega) (by omega)

private lemma shiftY_step (c : ℤ) (u v : ℤ × ℤ) (h : Step u v) : Step (shiftY c u) (shiftY c v) := by
  simp only [Step, shiftY] at h ⊢
  rwa [show u.2 + c - (v.2 + c) = u.2 - v.2 by ring]

private lemma swap_step (u v : ℤ × ℤ) (h : Step u v) : Step (swap u) (swap v) := by
  simp only [Step, swap] at h ⊢; omega

private lemma rot_step (n : ℕ) (u v : ℤ × ℤ) (h : Step u v) : Step (rot n u) (rot n v) := by
  simp only [Step, rot] at h ⊢
  rw [show ((n : ℤ) - 1 - u.1) - ((n : ℤ) - 1 - v.1) = -(u.1 - v.1) by ring,
    show ((n : ℤ) - 1 - u.2) - ((n : ℤ) - 1 - v.2) = -(u.2 - v.2) by ring, abs_neg, abs_neg]
  exact h

private lemma shiftY_turn (c : ℤ) (u v w : ℤ × ℤ) :
    shiftY c w - shiftY c v ≠ shiftY c v - shiftY c u ↔ w - v ≠ v - u := by
  have hd : ∀ p q : ℤ × ℤ, shiftY c p - shiftY c q = p - q := fun p q =>
    Prod.ext rfl (by change p.2 + c - (q.2 + c) = p.2 - q.2; ring)
  rw [hd w v, hd v u]

private lemma swap_turn (u v w : ℤ × ℤ) :
    swap w - swap v ≠ swap v - swap u ↔ w - v ≠ v - u :=
  not_congr ⟨fun h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h),
    fun h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)⟩

private lemma rot_turn (n : ℕ) (u v w : ℤ × ℤ) :
    rot n w - rot n v ≠ rot n v - rot n u ↔ w - v ≠ v - u := by
  have hn : ∀ p q : ℤ × ℤ, rot n p - rot n q = -(p - q) := fun p q =>
    Prod.ext (by change ((n : ℤ) - 1 - p.1) - ((n : ℤ) - 1 - q.1) = -(p.1 - q.1); ring)
      (by change ((n : ℤ) - 1 - p.2) - ((n : ℤ) - 1 - q.2) = -(p.2 - q.2); ring)
  rw [hn w v, hn v u, ne_eq, ne_eq, neg_inj]

private lemma map_shiftY_cancel (c : ℤ) (l : List (ℤ × ℤ)) :
    (l.map (shiftY (-c))).map (shiftY c) = l := by
  induction l with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, ih]
    exact congrArg (· :: ps) (Prod.ext rfl (by dsimp [shiftY]; ring))

private lemma map_swap_swap (l : List (ℤ × ℤ)) : (l.map swap).map swap = l := by
  induction l with
  | nil => rfl
  | cons p ps ih => simp only [List.map_cons, ih]; rfl

private lemma turns_pair (a b : ℤ × ℤ) : turns [a, b] = 0 := by simp [turns]

private lemma turns_cons₃ (a b c : ℤ × ℤ) (xs : List (ℤ × ℤ)) :
    turns (a :: b :: c :: xs) =
      (if c - b ≠ b - a then 1 else 0) + turns (b :: c :: xs) := by
  unfold turns
  rw [Finset.card_filter, Finset.card_filter,
    show (a :: b :: c :: xs).length - 2 = xs.length + 1 by simp,
    show (b :: c :: xs).length - 2 = xs.length by simp, Finset.sum_range_succ', add_comm]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i _ => ?_)
  have e2 : (a :: b :: c :: xs).getD (i + 1 + 2) 0 = (b :: c :: xs).getD (i + 2) 0 := by
    rw [show i + 1 + 2 = (i + 2) + 1 by omega, List.getD_cons_succ]
  have e1 : (a :: b :: c :: xs).getD (i + 1 + 1) 0 = (b :: c :: xs).getD (i + 1) 0 := by
    rw [List.getD_cons_succ]
  have e0 : (a :: b :: c :: xs).getD (i + 1) 0 = (b :: c :: xs).getD i 0 := by
    rw [List.getD_cons_succ]
  rw [e2, e1, e0]

private lemma turns_map (f : ℤ × ℤ → ℤ × ℤ)
    (hf : ∀ u v w : ℤ × ℤ, f w - f v ≠ f v - f u ↔ w - v ≠ v - u)
    (l : List (ℤ × ℤ)) : turns (l.map f) = turns l := by
  unfold turns
  rw [List.length_map]
  congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  refine and_congr_right fun hi => ?_
  have h2 : i + 2 < l.length := by omega
  have h1 : i + 1 < l.length := by omega
  have h0 : i < l.length := by omega
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem h2, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h0,
    Option.map_some, Option.getD_some]
  exact hf _ _ _

/-- Alternating 2-column downward zigzag covering `{a, b} × [0, k)`. -/
private def zig (a b : ℤ) : ℕ → List (ℤ × ℤ)
  | 0 => []
  | k + 1 => (a, (k : ℤ)) :: (b, (k : ℤ)) :: zig b a k

private lemma zig_length (a b : ℤ) (k : ℕ) : (zig a b k).length = 2 * k := by
  induction k generalizing a b with
  | zero => rfl
  | succ k ih => simp only [zig, List.length_cons, ih]; omega

private lemma zig_mem (a b : ℤ) (k : ℕ) {p : ℤ × ℤ} (hp : p ∈ zig a b k) :
    (p.1 = a ∨ p.1 = b) ∧ 0 ≤ p.2 ∧ p.2 < (k : ℤ) := by
  induction k generalizing a b with
  | zero => simp [zig] at hp
  | succ k ih =>
    simp only [zig, List.mem_cons] at hp
    rcases hp with rfl | rfl | hp
    · exact ⟨Or.inl rfl, by omega, by omega⟩
    · exact ⟨Or.inr rfl, by omega, by omega⟩
    · obtain ⟨h1, h2, h3⟩ := ih b a hp; exact ⟨h1.symm, h2, by omega⟩

private lemma zig_nodup (a b : ℤ) (hab : a ≠ b) (k : ℕ) : (zig a b k).Nodup := by
  induction k generalizing a b with
  | zero => simp [zig]
  | succ k ih =>
    simp only [zig, List.nodup_cons, List.mem_cons, not_or]
    refine ⟨⟨ne_of_fst hab, fun h => ?_⟩, fun h => ?_, ih b a hab.symm⟩
    · have := (zig_mem b a k h).2.2; omega
    · have := (zig_mem b a k h).2.2; omega

private lemma zig_chain_append (a b : ℤ) (hab : |a - b| = 1) (k : ℕ) (hk : 1 ≤ k)
    (t : ℤ × ℤ) (ts : List (ℤ × ℤ))
    (ht : Step (if Even k then a else b, 0) t) (hts : List.IsChain Step (t :: ts)) :
    List.IsChain Step (zig a b k ++ t :: ts) := by
  induction k generalizing a b with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk'
    · have hne : ¬ Even (1 : ℕ) := by rw [even_iff_mod]; omega
      simp only [hne, ↓reduceIte] at ht
      simp only [zig, Nat.cast_zero, List.cons_append, List.nil_append, List.isChain_cons_cons]
      exact ⟨by simp only [Step, sub_self, abs_zero, add_zero]; exact hab, ht, hts⟩
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have htail : List.IsChain Step (zig b a (k' + 1) ++ t :: ts) := by
        apply ih b a (by rwa [abs_sub_comm]) (by omega)
        by_cases he : Even (k' + 1)
        · have he' : ¬ Even (k' + 2) := by rw [even_iff_mod] at he ⊢; omega
          simpa [he, he'] using ht
        · have he' : Even (k' + 2) := by rw [even_iff_mod] at he ⊢; omega
          simpa [he, he'] using ht
      change List.IsChain Step ((a, ((k' + 1 : ℕ) : ℤ)) :: (b, ((k' + 1 : ℕ) : ℤ)) ::
        (b, (k' : ℤ)) :: (a, (k' : ℤ)) :: (zig a b k' ++ t :: ts))
      rw [List.isChain_cons_cons, List.isChain_cons_cons]
      refine ⟨by simp only [Step, sub_self, abs_zero, add_zero]; exact hab, ?_, htail⟩
      simp only [Step, sub_self, abs_zero, zero_add]
      rw [show (((k' + 1 : ℕ) : ℤ) - (k' : ℤ)) = 1 by push_cast; ring]; norm_num

private lemma turns_zig_append (a b : ℤ) (k : ℕ) (hk : 1 ≤ k)
    (t0 t1 : ℤ × ℤ) (ts : List (ℤ × ℤ)) :
    turns (zig a b k ++ t0 :: t1 :: ts) = 2 * (k - 1) +
      (if t0 - (if Even k then a else b, 0) ≠
          (if Even k then a else b, 0) - (if Even k then b else a, 0) then 1 else 0) +
      (if t1 - t0 ≠ t0 - (if Even k then a else b, 0) then 1 else 0) +
      turns (t0 :: t1 :: ts) := by
  induction k generalizing a b with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk'
    · have hne : ¬ Even (1 : ℕ) := by rw [even_iff_mod]; omega
      simp only [zig, Nat.cast_zero, List.cons_append, List.nil_append, turns_cons₃, hne, ↓reduceIte]
      omega
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have hne1 : ((b, (k' : ℤ)) - (b, ((k' + 1 : ℕ) : ℤ))) ≠
          ((b, ((k' + 1 : ℕ) : ℤ)) - (a, ((k' + 1 : ℕ) : ℤ))) :=
        ne_of_snd (by change (k' : ℤ) - ((k' + 1 : ℕ) : ℤ) ≠ ((k' + 1 : ℕ) : ℤ) - ((k' + 1 : ℕ) : ℤ); omega)
      have hne2 : ((a, (k' : ℤ)) - (b, (k' : ℤ))) ≠
          ((b, (k' : ℤ)) - (b, ((k' + 1 : ℕ) : ℤ))) :=
        ne_of_snd (by change (k' : ℤ) - (k' : ℤ) ≠ (k' : ℤ) - ((k' + 1 : ℕ) : ℤ); omega)
      have hstep : turns (zig a b (k' + 2) ++ t0 :: t1 :: ts) =
          1 + (1 + turns (zig b a (k' + 1) ++ t0 :: t1 :: ts)) := by
        change turns ((a, ((k' + 1 : ℕ) : ℤ)) :: (b, ((k' + 1 : ℕ) : ℤ)) :: (b, (k' : ℤ)) ::
          (a, (k' : ℤ)) :: (zig a b k' ++ t0 :: t1 :: ts)) = _
        rw [turns_cons₃, turns_cons₃, if_pos hne1, if_pos hne2]; rfl
      rw [hstep, ih b a (by omega)]
      by_cases he : Even (k' + 1)
      · have he' : ¬ Even (k' + 2) := by rw [even_iff_mod] at he ⊢; omega
        simp only [he, he', ↓reduceIte]; omega
      · have he' : Even (k' + 2) := by rw [even_iff_mod] at he ⊢; omega
        simp only [he, he', ↓reduceIte]; omega

private lemma base2_spec :
    ∃ l, IsHamPath 2 l ∧ turns l = f 2 ∧ ∃ rest, l = (0, 0) :: (1, 0) :: rest := by
  let l : List (ℤ × ℤ) := [(0, 0), (1, 0), (1, 1), (0, 1)]
  refine ⟨l, ⟨by decide, by decide, ?_, ?_⟩, ?_, [(1, 1), (0, 1)], rfl⟩
  · intro v hv
    simp only [l, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> norm_num [InGrid]
  · change List.IsChain Step l
    simp only [l, List.isChain_cons_cons, List.isChain_singleton, and_true, Step]; norm_num
  · have hf2 : f 2 = 2 := by unfold f; rw [if_pos (by decide)]; norm_num
    rw [hf2]
    simp only [l, turns_cons₃, turns_pair]; decide

private lemma base3_spec :
    ∃ l, IsHamPath 3 l ∧ turns l = f 3 ∧ ∃ rest, l = (0, 0) :: (1, 0) :: rest := by
  let l : List (ℤ × ℤ) :=
    [(0, 0), (1, 0), (1, 1), (0, 1), (0, 2), (1, 2), (2, 2), (2, 1), (2, 0)]
  refine ⟨l, ⟨by decide, by decide, ?_, ?_⟩, ?_,
    [(1, 1), (0, 1), (0, 2), (1, 2), (2, 2), (2, 1), (2, 0)], rfl⟩
  · intro v hv
    simp only [l, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [InGrid]
  · change List.IsChain Step l
    simp only [l, List.isChain_cons_cons, List.isChain_singleton, and_true, Step]; norm_num
  · rw [show f 3 = 5 by unfold f; rw [if_neg (by rw [even_iff_mod]; omega)]; rfl]
    simp only [l, turns_cons₃, turns_pair]; decide

private lemma step_spec (m : ℕ) (hm : 2 ≤ m) (l : List (ℤ × ℤ))
    (hHam : IsHamPath m l) (hTurns : turns l = f m)
    (hHead : ∃ rest, l = (0, 0) :: (1, 0) :: rest) :
    ∃ l', IsHamPath (m + 2) l' ∧ turns l' = f (m + 2) ∧ ∃ rest', l' = (0, 0) :: (1, 0) :: rest' := by
  obtain ⟨rest, hrest⟩ := hHead
  obtain ⟨k, hk⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  let a₀ : ℤ := if Even m then 1 else 0
  let b₀ : ℤ := if Even m then 0 else 1
  let inner := l.map (shiftY 2)
  let bot := (zig a₀ b₀ m).map swap
  let corner : List (ℤ × ℤ) :=
    if Even m then [((m : ℤ) + 1, 1), ((m : ℤ) + 1, 0), ((m : ℤ), 0), ((m : ℤ), 1)]
    else [((m : ℤ), 1), ((m : ℤ) + 1, 1), ((m : ℤ) + 1, 0), ((m : ℤ), 0)]
  let right := (zig ((m : ℤ) + 1) (m : ℤ) m).map (shiftY 2)
  let full := right ++ (corner ++ (bot ++ inner))
  let l' := full.map (rot (m + 2))
  have hinner_m : ∀ p ∈ inner, 0 ≤ p.1 ∧ p.1 < (m : ℤ) ∧ 2 ≤ p.2 ∧ p.2 < (m : ℤ) + 2 := by
    intro p hp; rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
    obtain ⟨h1, h2, h3, h4⟩ := hHam.2.2.1 q hq
    exact ⟨h1, h2, by dsimp [shiftY]; omega, by dsimp [shiftY]; omega⟩
  have hbot_m : ∀ p ∈ bot, 0 ≤ p.1 ∧ p.1 < (m : ℤ) ∧ (p.2 = 0 ∨ p.2 = 1) := by
    intro p hp; rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
    obtain ⟨h1, h2, h3⟩ := zig_mem a₀ b₀ m hq
    exact ⟨h2, h3, by dsimp only [a₀, b₀] at h1; split_ifs at h1 <;> tauto⟩
  have hcor_m : ∀ p ∈ corner, (p.1 = (m : ℤ) ∨ p.1 = (m : ℤ) + 1) ∧ 0 ≤ p.2 ∧ p.2 < 2 := by
    intro p hp; dsimp only [corner] at hp
    split_ifs at hp <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hp <;>
      rcases hp with rfl | rfl | rfl | rfl <;> exact ⟨by omega, by omega, by omega⟩
  have hrig_m : ∀ p ∈ right, (p.1 = (m : ℤ) ∨ p.1 = (m : ℤ) + 1) ∧ 2 ≤ p.2 ∧ p.2 < (m : ℤ) + 2 := by
    intro p hp; rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
    obtain ⟨h1, h2, h3⟩ := zig_mem ((m : ℤ) + 1) (m : ℤ) m hq
    exact ⟨h1.symm, by dsimp [shiftY]; omega, by dsimp [shiftY]; omega⟩
  have hnodup_bi : (bot ++ inner).Nodup :=
    ((zig_nodup a₀ b₀ (by dsimp [a₀, b₀]; split_ifs <;> omega) m).map swap_inj).append
      (hHam.1.map (shiftY_inj 2)) fun p h1 h2 => by
        have := (hbot_m p h1).2.2; have := (hinner_m p h2).2.2.1; omega
  have hnodup_cbi : (corner ++ (bot ++ inner)).Nodup := by
    have hc : corner.Nodup := by
      dsimp only [corner]; split_ifs <;>
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, and_true, Prod.mk.injEq, not_and] <;>
        repeat (first | constructor | (intro _; omega))
    refine hc.append hnodup_bi fun p h1 h2 => ?_
    have := (hcor_m p h1).1
    rcases List.mem_append.mp h2 with h | h
    · have := (hbot_m p h).2.1; omega
    · have := (hinner_m p h).2.1; omega
  have hnodup_full : full.Nodup :=
    ((zig_nodup ((m : ℤ) + 1) (m : ℤ) (by omega) m).map (shiftY_inj 2)).append hnodup_cbi fun p h1 h2 => by
      have := hrig_m p h1
      rcases List.mem_append.mp h2 with h | h
      · have := (hcor_m p h).2.2; omega
      · rcases List.mem_append.mp h with h | h
        · have := (hbot_m p h).2.1; omega
        · have := (hinner_m p h).2.1; omega
  have hlen_full : full.length = (m + 2) ^ 2 := by
    have hcl : corner.length = 4 := by dsimp only [corner]; split_ifs <;> rfl
    simp only [full, List.length_append, right, bot, inner, List.length_map, zig_length, hcl,
      hHam.2.1]; ring
  have hgrid_l' : ∀ v ∈ l', InGrid (m + 2) v := by
    intro v hv; rcases List.mem_map.mp hv with ⟨p, hp, rfl⟩
    have hpg : 0 ≤ p.1 ∧ p.1 < (m : ℤ) + 2 ∧ 0 ≤ p.2 ∧ p.2 < (m : ℤ) + 2 := by
      rcases List.mem_append.mp hp with h | h
      · have := hrig_m p h; omega
      · rcases List.mem_append.mp h with h | h
        · have := hcor_m p h; omega
        · rcases List.mem_append.mp h with h | h
          · have := hbot_m p h; omega
          · have := hinner_m p h; omega
    dsimp only [InGrid, rot]; push_cast; omega
  have hinner_eq : inner = (0, 2) :: (1, 2) :: rest.map (shiftY 2) := by
    simp only [inner, hrest, List.map_cons, shiftY]
    exact congrArg₂ List.cons (Prod.ext rfl (by norm_num))
      (congrArg₂ List.cons (Prod.ext rfl (by norm_num)) rfl)
  have hbot_eq : bot = ((k : ℤ), a₀) :: ((k : ℤ), b₀) :: (zig b₀ a₀ k).map swap := by
    simp only [bot, hk, zig, List.map_cons, swap]
  have hbi_eq : bot ++ inner = (zig a₀ b₀ m ++ inner.map swap).map swap := by
    rw [List.map_append, map_swap_swap]
  have hfull_eq : full = (zig ((m : ℤ) + 1) (m : ℤ) m ++
      (corner ++ (bot ++ inner)).map (shiftY (-2))).map (shiftY 2) := by
    rw [List.map_append, map_shiftY_cancel]
  have hsw : inner.map swap = (2, 0) :: (2, 1) :: (rest.map (shiftY 2)).map swap := by
    simp only [hinner_eq, List.map_cons, swap]
  have hchain_bi : List.IsChain Step (bot ++ inner) := by
    rw [hbi_eq]; apply List.isChain_map_of_isChain swap swap_step; rw [hsw]
    apply zig_chain_append a₀ b₀ (by dsimp [a₀, b₀]; split_ifs <;> norm_num) m (by omega)
    · rw [show (if Even m then a₀ else b₀) = 1 by dsimp [a₀, b₀]; split_ifs <;> rfl]
      norm_num [Step]
    · rw [← hsw]
      exact List.isChain_map_of_isChain swap swap_step
        (List.isChain_map_of_isChain (shiftY 2) (shiftY_step 2) hHam.2.2.2)
  have hturns_bi : turns (bot ++ inner) = 2 * m - 1 + turns l := by
    rw [hbi_eq, turns_map swap swap_turn, hsw, turns_zig_append a₀ b₀ m (by omega),
      ← hsw, turns_map swap swap_turn, turns_map (shiftY 2) (shiftY_turn 2),
      show (if Even m then a₀ else b₀) = 1 by dsimp [a₀, b₀]; split_ifs <;> rfl,
      show (if Even m then b₀ else a₀) = 0 by dsimp [a₀, b₀]; split_ifs <;> rfl,
      if_neg (by decide : ¬ (((2 : ℤ), (0 : ℤ)) - (1, 0) ≠ (1, 0) - (0, 0))),
      if_pos (by decide : ((2 : ℤ), (1 : ℤ)) - (2, 0) ≠ (2, 0) - (1, 0))]
    omega
  have hmk : |(m : ℤ) - (k : ℤ)| = 1 := by rw [show (m : ℤ) - (k : ℤ) = 1 by omega]; norm_num
  have hmp : |((m : ℤ) + 1) - (m : ℤ)| = 1 := by rw [add_sub_cancel_left]; norm_num
  have hpm : |(m : ℤ) - ((m : ℤ) + 1)| = 1 := by rw [abs_sub_comm]; exact hmp
  have hct : List.IsChain Step full ∧ turns full = 4 * m + 2 + turns l := by
    rw [hfull_eq]
    by_cases he : Even m
    · have ha : a₀ = 1 := if_pos he; have hb : b₀ = 0 := if_pos he
      have hc : corner = [((m : ℤ) + 1, 1), ((m : ℤ) + 1, 0), ((m : ℤ), 0), ((m : ℤ), 1)] :=
        if_pos he
      have hcbi : List.IsChain Step (corner ++ (bot ++ inner)) := by
        rw [hc, hbot_eq, ha, hb]; simp only [List.cons_append, List.nil_append, List.isChain_cons_cons]
        exact ⟨by simp only [Step, sub_self, abs_zero, zero_add]; norm_num,
          by simp only [Step, sub_self, abs_zero, add_zero]; exact hmp,
          by simp only [Step, sub_self, abs_zero, zero_add]; norm_num,
          by simp only [Step, sub_self, abs_zero, add_zero]; exact hmk,
          List.isChain_cons_cons.mp (by rw [← ha, ← hb, ← List.cons_append, ← List.cons_append, ← hbot_eq]; exact hchain_bi)⟩
      have htc : turns (corner ++ (bot ++ inner)) = 4 + turns (bot ++ inner) := by
        rw [hc, hbot_eq, ha, hb]; simp only [List.cons_append, List.nil_append]
        rw [turns_cons₃, turns_cons₃, turns_cons₃, turns_cons₃,
          if_pos (ne_of_fst (by change (m : ℤ) - ((m : ℤ) + 1) ≠ ((m : ℤ) + 1) - ((m : ℤ) + 1); omega)),
          if_pos (ne_of_fst (by change (m : ℤ) - (m : ℤ) ≠ (m : ℤ) - ((m : ℤ) + 1); omega)),
          if_pos (ne_of_snd (by change (1 : ℤ) - 1 ≠ 1 - 0; omega)),
          if_pos (ne_of_snd (by change (0 : ℤ) - 1 ≠ 1 - 1; omega)),
          ← ha, ← hb, ← List.cons_append, ← List.cons_append, ← hbot_eq]; omega
      have hcm : (corner ++ (bot ++ inner)).map (shiftY (-2)) =
          ((m : ℤ) + 1, -1) :: ((m : ℤ) + 1, -2) ::
            (([((m : ℤ), 0), ((m : ℤ), 1)] ++ (bot ++ inner)).map (shiftY (-2))) := by
        rw [hc]; simp only [List.cons_append, List.nil_append, List.map_cons, shiftY]
        exact congrArg₂ List.cons (Prod.ext rfl (by norm_num))
          (congrArg₂ List.cons (Prod.ext rfl (by norm_num)) rfl)
      constructor
      · apply List.isChain_map_of_isChain (shiftY 2) (shiftY_step 2)
        have hu := List.isChain_map_of_isChain (shiftY (-2)) (shiftY_step (-2)) hcbi
        rw [hcm] at hu ⊢
        exact zig_chain_append ((m : ℤ) + 1) (m : ℤ) hmp m (by omega) _ _
          (by simp only [he, ↓reduceIte, Step, sub_self, abs_zero, zero_add]; norm_num) hu
      · rw [turns_map (shiftY 2) (shiftY_turn 2), hcm,
          turns_zig_append ((m : ℤ) + 1) (m : ℤ) m (by omega),
          ← hcm, turns_map (shiftY (-2)) (shiftY_turn (-2)), htc, hturns_bi]
        simp only [he, ↓reduceIte]
        rw [if_pos (by intro h; have := congrArg Prod.snd h; norm_num at this),
          if_neg (by push Not; ext <;> norm_num)]
        omega
    · have ha : a₀ = 0 := if_neg he; have hb : b₀ = 1 := if_neg he
      have hc : corner = [((m : ℤ), 1), ((m : ℤ) + 1, 1), ((m : ℤ) + 1, 0), ((m : ℤ), 0)] :=
        if_neg he
      have hcbi : List.IsChain Step (corner ++ (bot ++ inner)) := by
        rw [hc, hbot_eq, ha, hb]; simp only [List.cons_append, List.nil_append, List.isChain_cons_cons]
        exact ⟨by simp only [Step, sub_self, abs_zero, add_zero]; exact hpm,
          by simp only [Step, sub_self, abs_zero, zero_add]; norm_num,
          by simp only [Step, sub_self, abs_zero, add_zero]; exact hmp,
          by simp only [Step, sub_self, abs_zero, add_zero]; exact hmk,
          List.isChain_cons_cons.mp (by rw [← ha, ← hb, ← List.cons_append, ← List.cons_append, ← hbot_eq]; exact hchain_bi)⟩
      have htc : turns (corner ++ (bot ++ inner)) = 3 + turns (bot ++ inner) := by
        rw [hc, hbot_eq, ha, hb]; simp only [List.cons_append, List.nil_append]
        rw [turns_cons₃, turns_cons₃, turns_cons₃, turns_cons₃,
          if_pos (ne_of_snd (by change (0 : ℤ) - 1 ≠ 1 - 1; omega)),
          if_pos (ne_of_snd (by change (0 : ℤ) - 0 ≠ 0 - 1; omega)),
          if_neg (by push Not; exact Prod.ext (by dsimp; omega) rfl),
          if_pos (ne_of_snd (by change (1 : ℤ) - 0 ≠ 0 - 0; omega)),
          ← ha, ← hb, ← List.cons_append, ← List.cons_append, ← hbot_eq]; omega
      have hcm : (corner ++ (bot ++ inner)).map (shiftY (-2)) =
          ((m : ℤ), -1) :: ((m : ℤ) + 1, -1) ::
            (([((m : ℤ) + 1, 0), ((m : ℤ), 0)] ++ (bot ++ inner)).map (shiftY (-2))) := by
        rw [hc]; simp only [List.cons_append, List.nil_append, List.map_cons, shiftY]
        exact congrArg₂ List.cons (Prod.ext rfl (by norm_num))
          (congrArg₂ List.cons (Prod.ext rfl (by norm_num)) rfl)
      constructor
      · apply List.isChain_map_of_isChain (shiftY 2) (shiftY_step 2)
        have hu := List.isChain_map_of_isChain (shiftY (-2)) (shiftY_step (-2)) hcbi
        rw [hcm] at hu ⊢
        exact zig_chain_append ((m : ℤ) + 1) (m : ℤ) hmp m (by omega) _ _
          (by simp only [he, ↓reduceIte, Step, sub_self, abs_zero, zero_add]; norm_num) hu
      · rw [turns_map (shiftY 2) (shiftY_turn 2), hcm,
          turns_zig_append ((m : ℤ) + 1) (m : ℤ) m (by omega),
          ← hcm, turns_map (shiftY (-2)) (shiftY_turn (-2)), htc, hturns_bi]
        simp only [he, ↓reduceIte]
        rw [if_pos (by intro h; have := congrArg Prod.snd h; norm_num at this),
          if_pos (by intro h; have := congrArg Prod.snd h; norm_num at this)]
        omega
  have hturns_l' : turns l' = f (m + 2) := by
    rw [turns_map (rot (m + 2)) (rot_turn (m + 2)), hct.2, hTurns]; unfold f
    have hsq1 : m + 1 ≤ m ^ 2 := by nlinarith
    have hsq2 : (m + 2) ^ 2 = m ^ 2 + 4 * m + 4 := by ring
    by_cases he : Even m
    · have he' : Even (m + 2) := by rw [even_iff_mod] at he ⊢; omega
      simp only [he, he', ↓reduceIte]; omega
    · have he' : ¬ Even (m + 2) := by rw [even_iff_mod] at he ⊢; omega
      simp only [he, he', ↓reduceIte]; omega
  have hhead_l' : ∃ rest', l' = (0, 0) :: (1, 0) :: rest' := by
    have hrh : right = ((m : ℤ) + 1, (m : ℤ) + 1) :: ((m : ℤ), (m : ℤ) + 1) ::
        (zig (m : ℤ) ((m : ℤ) + 1) k).map (shiftY 2) := by
      simp only [right, hk, zig, List.map_cons, shiftY]
      exact congrArg₂ List.cons (Prod.ext rfl (by push_cast; ring))
        (congrArg₂ List.cons (Prod.ext rfl (by push_cast; ring)) rfl)
    refine ⟨(((zig (m : ℤ) ((m : ℤ) + 1) k).map (shiftY 2)) ++ (corner ++ (bot ++ inner))).map
        (rot (m + 2)), ?_⟩
    simp only [l', full, hrh, List.cons_append, List.map_cons, rot]
    exact congrArg₂ List.cons (Prod.ext (by push_cast; ring) (by push_cast; ring))
      (congrArg₂ List.cons (Prod.ext (by push_cast; ring) (by push_cast; ring)) rfl)
  exact ⟨l', ⟨hnodup_full.map (rot_inj (m + 2)), by rw [List.length_map, hlen_full],
    hgrid_l', List.isChain_map_of_isChain (rot (m + 2)) (rot_step (m + 2)) hct.1⟩,
    hturns_l', hhead_l'⟩

private lemma exists_ham_path (n : ℕ) (hn : 2 ≤ n) :
    ∃ l, IsHamPath n l ∧ turns l = f n ∧ ∃ rest, l = (0, 0) :: (1, 0) :: rest := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.eq_or_lt_of_le hn with rfl | hgt
    · exact base2_spec
    · rcases Nat.eq_or_lt_of_le (show 3 ≤ n by omega) with rfl | hgt3
      · exact base3_spec
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
        obtain ⟨l, hHam, hTurns, hHead⟩ := ih m (by omega) (by omega)
        exact step_spec m (by omega) l hHam hTurns hHead

end OMAProof.Mo72699H1

theorem OMA.solution : OMA.R_mo_72699_R1.H1 := by
  intro n hn
  obtain ⟨l, hHam, hTurns, _⟩ := OMAProof.Mo72699H1.exists_ham_path n hn
  exact ⟨l, hHam, hTurns⟩
