import OMAStatements.S_mo_469580

open OMA.S_mo_469580

/-! ### Section 1: Bergman Normal Form & `uv`-Free Word Enumeration (`hilbLoop`) -/

private def findUV : Word3 → Option (Word3 × Word3)
  | [] => none
  | [_] => none
  | a :: b :: rest =>
    if a = 0 ∧ b = 1 then some ([], rest)
    else (findUV (b :: rest)).map fun ps => (a :: ps.1, ps.2)

private lemma findUV_eq_none_iff : ∀ w : Word3, findUV w = none ↔ IsUVFree w
  | [] => by simp [findUV, IsUVFree]
  | [_] => by simp [findUV, IsUVFree]
  | a :: b :: rest => by
    simp only [findUV, IsUVFree]
    split_ifs with h
    · simp [h]
    · simp only [Option.map_eq_none_iff]
      exact ⟨fun hn => ⟨h, (findUV_eq_none_iff (b :: rest)).mp hn⟩,
             fun ⟨_, hf⟩ => (findUV_eq_none_iff (b :: rest)).mpr hf⟩

private lemma findUV_eq_some_append : ∀ {w p s : Word3},
    findUV w = some (p, s) → w = p ++ [0, 1] ++ s
  | [], _, _, h => by simp [findUV] at h
  | [_], _, _, h => by simp [findUV] at h
  | a :: b :: rest, p, s, h => by
    simp only [findUV] at h
    split_ifs at h with hab
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      rcases hab with ⟨rfl, rfl⟩
      rfl
    · simp only [Option.map_eq_some_iff] at h
      rcases h with ⟨⟨p', s'⟩, h', heq⟩
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      have ih := findUV_eq_some_append h'
      simp [ih]

private lemma findUV_append_cases : ∀ (p s : Word3),
    ∃ p' s', findUV (p ++ [0, 1] ++ s) = some (p', s') ∧
      ((p' = p ∧ s' = s) ∨ ∃ p₂ : Word3, p = p' ++ [0, 1] ++ p₂)
  | [], s => ⟨[], s, by simp [findUV], Or.inl ⟨rfl, rfl⟩⟩
  | [a], s => by
    refine ⟨[a], s, ?_, Or.inl ⟨rfl, rfl⟩⟩
    simp [findUV]
  | a :: b :: rest, s => by
    by_cases hab : a = 0 ∧ b = 1
    · rcases hab with ⟨rfl, rfl⟩
      refine ⟨[], rest ++ [0, 1] ++ s, ?_, Or.inr ⟨rest, by simp⟩⟩
      simp [findUV]
    · rcases findUV_append_cases (b :: rest) s with ⟨p', s', hfind, hcase⟩
      refine ⟨a :: p', s', ?_, ?_⟩
      · show findUV (a :: b :: (rest ++ [0, 1] ++ s)) = some (a :: p', s')
        simp only [findUV, hab, ↓reduceIte]
        have hfind' : findUV (b :: (rest ++ [0, 1] ++ s)) = some (p', s') := by
          simpa [List.cons_append] using hfind
        rw [hfind']
        rfl
      · rcases hcase with ⟨rfl, rfl⟩ | ⟨p₂, hp⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨p₂, by simp [hp]⟩

private lemma findUV_replace_suffix : ∀ (p₁ s₁ s₂ : Word3),
    findUV (p₁ ++ [0, 1] ++ s₁) = some (p₁, s₁) →
    findUV (p₁ ++ [0, 1] ++ s₂) = some (p₁, s₂)
  | [], _, _, _ => by simp [findUV]
  | [a], _, _, _ => by simp [findUV]
  | a :: b :: rest, s₁, s₂, h => by
    have h' : findUV (a :: b :: (rest ++ [0, 1] ++ s₁)) = some (a :: b :: rest, s₁) := by
      simpa [List.cons_append] using h
    have hab : ¬(a = 0 ∧ b = 1) := by
      intro hab
      simp [findUV, hab] at h'
    simp only [findUV, hab, ↓reduceIte, Option.map_eq_some_iff] at h'
    rcases h' with ⟨⟨p', s'⟩, hrec, heq⟩
    simp only [Prod.mk.injEq, List.cons.injEq] at heq
    rcases heq with ⟨⟨_, rfl⟩, rfl⟩
    have ih := findUV_replace_suffix (b :: rest) s' s₂ (by simpa [List.cons_append] using hrec)
    show findUV (a :: b :: (rest ++ [0, 1] ++ s₂)) = some (a :: b :: rest, s₂)
    simp only [findUV, hab, ↓reduceIte]
    have ih' : findUV (b :: (rest ++ [0, 1] ++ s₂)) = some (b :: rest, s₂) := by
      simpa [List.cons_append] using ih
    rw [ih']
    rfl

private def wordWeight : Word3 → ℕ
  | [] => 0
  | c :: rest => (2 - c.val) * 3 ^ rest.length + wordWeight rest

private lemma wordWeight_append : ∀ (p q : Word3),
    wordWeight (p ++ q) = wordWeight p * 3 ^ q.length + wordWeight q
  | [], q => by simp [wordWeight]
  | c :: rest, q => by
    simp only [List.cons_append, wordWeight, List.length_append, wordWeight_append rest q]
    rw [Nat.pow_add]
    ring

private lemma wordWeight_lt_10 (p s : Word3) :
    wordWeight (p ++ [1, 0] ++ s) < wordWeight (p ++ [0, 1] ++ s) := by
  simp only [List.append_assoc, wordWeight_append, List.length_append, List.length_cons,
    List.length_nil]
  have h10 : wordWeight ([1, 0] : Word3) = 5 := by decide
  have h01 : wordWeight ([0, 1] : Word3) = 7 := by decide
  rw [h10, h01]
  have hpos : 0 < 3 ^ s.length := Nat.pow_pos (by decide)
  omega

private lemma wordWeight_lt_22 (p s : Word3) :
    wordWeight (p ++ [2, 2] ++ s) < wordWeight (p ++ [0, 1] ++ s) := by
  simp only [List.append_assoc, wordWeight_append, List.length_append, List.length_cons,
    List.length_nil]
  have h22 : wordWeight ([2, 2] : Word3) = 0 := by decide
  have h01 : wordWeight ([0, 1] : Word3) = 7 := by decide
  rw [h22, h01]
  have hpos : 0 < 3 ^ s.length := Nat.pow_pos (by decide)
  omega

private def bergmanNF (w : Word3) (u : Word3) : ℚ :=
  match h : findUV w with
  | none => if u = w then 1 else 0
  | some (p, s) =>
    have hw : w = p ++ [0, 1] ++ s := findUV_eq_some_append h
    have _h1 : wordWeight (p ++ 1 :: 0 :: s) < wordWeight w := by
      rw [hw]; simpa [List.append_assoc] using wordWeight_lt_10 p s
    have _h2 : wordWeight (p ++ 2 :: 2 :: s) < wordWeight w := by
      rw [hw]; simpa [List.append_assoc] using wordWeight_lt_22 p s
    0 - bergmanNF (p ++ [1, 0] ++ s) u - 2 * bergmanNF (p ++ [2, 2] ++ s) u
termination_by wordWeight w

private lemma bergmanNF_eq_none {w : Word3} (h : findUV w = none) (u : Word3) :
    bergmanNF w u = if u = w then 1 else 0 := by
  set rhs : ℚ := if u = w then 1 else 0
  rw [bergmanNF.eq_1]
  split
  · rfl
  · next p s h' => rw [h] at h'; exact absurd h' (by simp)

private lemma bergmanNF_eq_some {w p s : Word3} (h : findUV w = some (p, s)) (u : Word3) :
    bergmanNF w u = -(bergmanNF (p ++ [1, 0] ++ s) u) - 2 * bergmanNF (p ++ [2, 2] ++ s) u := by
  conv_lhs => rw [bergmanNF.eq_1]
  split
  · next h' => rw [h] at h'; exact absurd h' (by simp)
  · next p' s' h' =>
    rw [h] at h'
    rcases Option.some.inj h' with ⟨rfl, rfl⟩
    ring

private lemma bergmanNF_support_length : ∀ (k : ℕ) (w u : Word3),
    wordWeight w ≤ k → bergmanNF w u ≠ 0 → IsUVFree u ∧ u.length = w.length := by
  intro k
  induction k with
  | zero =>
    intro w u hwk hne
    cases h : findUV w with
    | none =>
      rw [bergmanNF_eq_none h] at hne
      have huw : u = w := by by_contra h'; simp [h'] at hne
      subst huw
      exact ⟨(findUV_eq_none_iff u).mp h, rfl⟩
    | some ps =>
      have hw := findUV_eq_some_append h
      have hlt : wordWeight (ps.1 ++ [2, 2] ++ ps.2) < wordWeight w := by
        rw [hw]; exact wordWeight_lt_22 ps.1 ps.2
      omega
  | succ k ih =>
    intro w u hwk hne
    cases h : findUV w with
    | none =>
      rw [bergmanNF_eq_none h] at hne
      have huw : u = w := by by_contra h'; simp [h'] at hne
      subst huw
      exact ⟨(findUV_eq_none_iff u).mp h, rfl⟩
    | some ps =>
      rcases ps with ⟨p, s⟩
      rw [bergmanNF_eq_some h] at hne
      have hw := findUV_eq_some_append h
      have hlt1 : wordWeight (p ++ [1, 0] ++ s) ≤ k := by
        have := wordWeight_lt_10 p s; rw [← hw] at this; omega
      have hlt2 : wordWeight (p ++ [2, 2] ++ s) ≤ k := by
        have := wordWeight_lt_22 p s; rw [← hw] at this; omega
      by_cases h1 : bergmanNF (p ++ [1, 0] ++ s) u ≠ 0
      · rcases ih _ u hlt1 h1 with ⟨hf, hl⟩
        refine ⟨hf, ?_⟩
        rw [hl, hw]; simp
      · push Not at h1
        have h2 : bergmanNF (p ++ [2, 2] ++ s) u ≠ 0 := by
          intro h2; rw [h1, h2] at hne; simp at hne
        rcases ih _ u hlt2 h2 with ⟨hf, hl⟩
        refine ⟨hf, ?_⟩
        rw [hl, hw]; simp

private lemma bergmanNF_ideal_aux : ∀ (k : ℕ) (p s u : Word3),
    wordWeight (p ++ [0, 1] ++ s) ≤ k →
    bergmanNF (p ++ [0, 1] ++ s) u + bergmanNF (p ++ [1, 0] ++ s) u +
      2 * bergmanNF (p ++ [2, 2] ++ s) u = 0 := by
  intro k
  induction k with
  | zero =>
    intro p s u hwk
    have hlt := wordWeight_lt_22 p s
    omega
  | succ k ih =>
    intro p s u hwk
    rcases findUV_append_cases p s with ⟨p', s', hfind, hcase⟩
    rcases hcase with ⟨rfl, rfl⟩ | ⟨p₂, hp⟩
    · rw [bergmanNF_eq_some hfind]
      ring
    · have hw0 : p ++ [0, 1] ++ s = p' ++ [0, 1] ++ (p₂ ++ [0, 1] ++ s) := by
        rw [hp]; simp [List.append_assoc]
      have hw1 : p ++ [1, 0] ++ s = p' ++ [0, 1] ++ (p₂ ++ [1, 0] ++ s) := by
        rw [hp]; simp [List.append_assoc]
      have hw2 : p ++ [2, 2] ++ s = p' ++ [0, 1] ++ (p₂ ++ [2, 2] ++ s) := by
        rw [hp]; simp [List.append_assoc]
      have hfind0 : findUV (p' ++ [0, 1] ++ (p₂ ++ [0, 1] ++ s)) =
          some (p', p₂ ++ [0, 1] ++ s) := by
        rw [← hw0]
        have hs' : p' ++ [0, 1] ++ s' = p' ++ [0, 1] ++ (p₂ ++ [0, 1] ++ s) := by
          rw [← findUV_eq_some_append hfind, hw0]
        have heq : s' = p₂ ++ [0, 1] ++ s := by
          simpa [List.append_assoc] using hs'
        rwa [← heq]
      have hfind1 := findUV_replace_suffix p' (p₂ ++ [0, 1] ++ s) (p₂ ++ [1, 0] ++ s) hfind0
      have hfind2 := findUV_replace_suffix p' (p₂ ++ [0, 1] ++ s) (p₂ ++ [2, 2] ++ s) hfind0
      rw [hw0, hw1, hw2]
      rw [bergmanNF_eq_some hfind0, bergmanNF_eq_some hfind1, bergmanNF_eq_some hfind2]
      have hlt1 : wordWeight ((p' ++ [1, 0] ++ p₂) ++ [0, 1] ++ s) ≤ k := by
        have hlt := wordWeight_lt_10 p' (p₂ ++ [0, 1] ++ s)
        have hrew1 : p' ++ [1, 0] ++ (p₂ ++ [0, 1] ++ s) = (p' ++ [1, 0] ++ p₂) ++ [0, 1] ++ s := by
          simp [List.append_assoc]
        rw [hrew1, ← hw0] at hlt
        omega
      have hlt2 : wordWeight ((p' ++ [2, 2] ++ p₂) ++ [0, 1] ++ s) ≤ k := by
        have hlt := wordWeight_lt_22 p' (p₂ ++ [0, 1] ++ s)
        have hrew2 : p' ++ [2, 2] ++ (p₂ ++ [0, 1] ++ s) = (p' ++ [2, 2] ++ p₂) ++ [0, 1] ++ s := by
          simp [List.append_assoc]
        rw [hrew2, ← hw0] at hlt
        omega
      have hsum1 := ih (p' ++ [1, 0] ++ p₂) s u hlt1
      have hsum2 := ih (p' ++ [2, 2] ++ p₂) s u hlt2
      simp only [List.append_assoc, List.cons_append, List.nil_append] at hsum1 hsum2 ⊢
      calc -(bergmanNF (p' ++ 1 :: 0 :: (p₂ ++ 0 :: 1 :: s)) u) -
              2 * bergmanNF (p' ++ 2 :: 2 :: (p₂ ++ 0 :: 1 :: s)) u +
            (-(bergmanNF (p' ++ 1 :: 0 :: (p₂ ++ 1 :: 0 :: s)) u) -
              2 * bergmanNF (p' ++ 2 :: 2 :: (p₂ ++ 1 :: 0 :: s)) u) +
            2 * (-(bergmanNF (p' ++ 1 :: 0 :: (p₂ ++ 2 :: 2 :: s)) u) -
              2 * bergmanNF (p' ++ 2 :: 2 :: (p₂ ++ 2 :: 2 :: s)) u)
          = -(bergmanNF (p' ++ 1 :: 0 :: (p₂ ++ 0 :: 1 :: s)) u +
              bergmanNF (p' ++ 1 :: 0 :: (p₂ ++ 1 :: 0 :: s)) u +
              2 * bergmanNF (p' ++ 1 :: 0 :: (p₂ ++ 2 :: 2 :: s)) u) -
            2 * (bergmanNF (p' ++ 2 :: 2 :: (p₂ ++ 0 :: 1 :: s)) u +
              bergmanNF (p' ++ 2 :: 2 :: (p₂ ++ 1 :: 0 :: s)) u +
              2 * bergmanNF (p' ++ 2 :: 2 :: (p₂ ++ 2 :: 2 :: s)) u) := by ring
        _ = 0 := by rw [hsum1, hsum2]; ring

private lemma uvFreeWords_mem : ∀ (n : ℕ) (w : Word3),
    w ∈ uvFreeWords n ↔ w.length = n ∧ IsUVFree w
  | 0, w => by
    simp only [uvFreeWords, List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨rfl, trivial⟩
    · rintro ⟨hlen, _⟩; exact List.eq_nil_of_length_eq_zero hlen
  | n + 1, w => by
    simp only [uvFreeWords, List.mem_flatMap]
    constructor
    · rintro ⟨v, hv, hw⟩
      rcases (uvFreeWords_mem n v).mp hv with ⟨hvlen, hvfree⟩
      cases v with
      | nil =>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl <;> exact ⟨by simp [hvlen], trivial⟩
      | cons b rest =>
        have hfb : b = 0 ∨ b = 1 ∨ b = 2 := by
          rcases b with ⟨_ | _ | _ | k, hk⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
          · omega
        rcases hfb with rfl | rfl | rfl
        · change w ∈ [0 :: _, 1 :: _, 2 :: _] at hw
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl | rfl
          · exact ⟨by simp [← hvlen], ⟨by intro h; exact absurd h.2 (by decide), hvfree⟩⟩
          · exact ⟨by simp [← hvlen], ⟨by intro h; exact absurd h.1 (by decide), hvfree⟩⟩
          · exact ⟨by simp [← hvlen], ⟨by intro h; exact absurd h.1 (by decide), hvfree⟩⟩
        · change w ∈ [1 :: _, 2 :: _] at hw
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl
          · exact ⟨by simp [← hvlen], ⟨by intro h; exact absurd h.1 (by decide), hvfree⟩⟩
          · exact ⟨by simp [← hvlen], ⟨by intro h; exact absurd h.1 (by decide), hvfree⟩⟩
        · change w ∈ [0 :: _, 1 :: _, 2 :: _] at hw
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl | rfl
          · exact ⟨by simp [← hvlen], ⟨by intro h; exact absurd h.2 (by decide), hvfree⟩⟩
          · exact ⟨by simp [← hvlen], ⟨by intro h; exact absurd h.1 (by decide), hvfree⟩⟩
          · exact ⟨by simp [← hvlen], ⟨by intro h; exact absurd h.1 (by decide), hvfree⟩⟩
    · rintro ⟨hlen, hfree⟩
      cases w with
      | nil => simp at hlen
      | cons a v =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
        have hvfree : IsUVFree v := by
          cases v with
          | nil => trivial
          | cons b rest => exact hfree.2
        refine ⟨v, (uvFreeWords_mem n v).mpr ⟨hlen, hvfree⟩, ?_⟩
        cases v with
        | nil =>
          rcases a with ⟨_ | _ | _ | k, hk⟩ <;> [simp; simp; simp; omega]
        | cons b rest =>
          rcases b with ⟨_ | _ | _ | k, hk⟩
          · change a :: _ ∈ [0 :: _, 1 :: _, 2 :: _]
            rcases a with ⟨_ | _ | _ | j, hj⟩ <;> [simp; simp; simp; omega]
          · change a :: _ ∈ [1 :: _, 2 :: _]
            have ha0 : a ≠ 0 := fun ha => hfree.1 ⟨ha, rfl⟩
            rcases a with ⟨_ | _ | _ | j, hj⟩
            · exact absurd rfl ha0
            · simp
            · simp
            · omega
          · change a :: _ ∈ [0 :: _, 1 :: _, 2 :: _]
            rcases a with ⟨_ | _ | _ | j, hj⟩ <;> [simp; simp; simp; omega]
          · omega

private lemma uvFreeWords_nodup : ∀ n : ℕ, (uvFreeWords n).Nodup
  | 0 => by simp [uvFreeWords]
  | n + 1 => by
    simp only [uvFreeWords]
    rw [List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro w _
      cases w with
      | nil => decide
      | cons b rest =>
        rcases b with ⟨_ | _ | _ | k, hk⟩
        · simp [List.nodup_cons]
        · simp [List.nodup_cons]
        · simp [List.nodup_cons]
        · omega
    · apply (uvFreeWords_nodup n).imp
      intro w₁ w₂ hne x hx₁ hx₂
      have htl : ∀ (w : Word3) (y : Word3),
          y ∈ (match w with | 1 :: _ => [1 :: w, 2 :: w] | _ => [0 :: w, 1 :: w, 2 :: w]) →
          y.tail = w := by
        intro w y hy
        cases w with
        | nil =>
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl | rfl <;> rfl
        | cons b rest =>
          rcases b with ⟨_ | _ | _ | k, hk⟩
          · change y ∈ [0 :: _, 1 :: _, 2 :: _] at hy
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
            rcases hy with rfl | rfl | rfl <;> rfl
          · change y ∈ [1 :: _, 2 :: _] at hy
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
            rcases hy with rfl | rfl <;> rfl
          · change y ∈ [0 :: _, 1 :: _, 2 :: _] at hy
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
            rcases hy with rfl | rfl | rfl <;> rfl
          · omega
      exact hne ((htl w₁ x hx₁).symm.trans (htl w₂ x hx₂))

private lemma step_len_and_one (w : Word3) :
    let step : Word3 → List Word3 := fun w =>
      match w with | 1 :: _ => [1 :: w, 2 :: w] | _ => [0 :: w, 1 :: w, 2 :: w]
    (step w).length + (if decide (w.head? = some 1) then 1 else 0) = 3 ∧
    ((step w).filter (fun x => decide (x.head? = some 1))).length = 1 := by
  cases w with
  | nil => decide
  | cons b r =>
    have hfb : b = 0 ∨ b = 1 ∨ b = 2 := by
      rcases b with ⟨_ | _ | _ | k, hk⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · omega
    rcases hfb with rfl | rfl | rfl <;>
      exact ⟨by simp, by simp⟩

private lemma flatMap_extend_len_and_one (L : List Word3) :
    let step : Word3 → List Word3 := fun w =>
      match w with | 1 :: _ => [1 :: w, 2 :: w] | _ => [0 :: w, 1 :: w, 2 :: w]
    (L.flatMap step).length + (L.filter (fun w => decide (w.head? = some 1))).length =
      3 * L.length ∧
    ((L.flatMap step).filter (fun w => decide (w.head? = some 1))).length = L.length := by
  induction L with
  | nil => simp
  | cons w rest ih =>
    rcases ih with ⟨ih1, ih2⟩
    rcases step_len_and_one w with ⟨hw1, hw2⟩
    dsimp only at ih1 ih2 hw1 hw2 ⊢
    rw [List.flatMap_cons, List.length_append, List.filter_append, List.length_append,
        List.filter_cons, List.length_cons]
    by_cases hdec : w.head? = some 1
    · simp only [hdec, decide_true, ↓reduceIte, List.length_cons] at hw1 ⊢
      omega
    · simp only [hdec, decide_false, Bool.false_eq_true, ↓reduceIte] at hw1 ⊢
      omega

private lemma uvFreeWords_length (n : ℕ) : (uvFreeWords n).length = hilbLoop n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => rfl
    | 1 => rfl
    | k + 2 =>
      have h1 := flatMap_extend_len_and_one (uvFreeWords (k + 1))
      have h0 := flatMap_extend_len_and_one (uvFreeWords k)
      change (uvFreeWords (k + 2)).length +
          ((uvFreeWords (k + 1)).filter (fun w => decide (w.head? = some 1))).length =
          3 * (uvFreeWords (k + 1)).length ∧ _ at h1
      change _ ∧ ((uvFreeWords (k + 1)).filter (fun w => decide (w.head? = some 1))).length =
          (uvFreeWords k).length at h0
      have ih1 := ih (k + 1) (by omega)
      have ih0 := ih k (by omega)
      simp only [hilbLoop]
      omega

private lemma part1 :
    (∃ nf : Word3 → Word3 → ℚ,
      (∀ w u, nf w u ≠ 0 → IsUVFree u ∧ u.length = w.length) ∧
      (∀ w, IsUVFree w → ∀ u, nf w u = if u = w then 1 else 0) ∧
      (∀ p s u, nf (p ++ [0, 1] ++ s) u + nf (p ++ [1, 0] ++ s) u +
          2 * nf (p ++ [2, 2] ++ s) u = 0)) ∧
    (∀ n : ℕ, (uvFreeWords n).Nodup ∧
      (∀ w : Word3, w ∈ uvFreeWords n ↔ w.length = n ∧ IsUVFree w) ∧
      (uvFreeWords n).length = hilbLoop n) :=
  ⟨⟨bergmanNF,
    fun w u h => bergmanNF_support_length (wordWeight w) w u le_rfl h,
    fun w hw u => bergmanNF_eq_none ((findUV_eq_none_iff w).mpr hw) u,
    fun p s u => bergmanNF_ideal_aux (wordWeight (p ++ [0, 1] ++ s)) p s u le_rfl⟩,
   fun n => ⟨uvFreeWords_nodup n, uvFreeWords_mem n, uvFreeWords_length n⟩⟩

/-! ### Section 2: Logarithmic Derivative, PBW Moebius Inversion, Initial Generator Counts -/

private lemma hilbLoop_mono (n : ℕ) : hilbLoop n ≤ hilbLoop (n + 1) := by
  induction n with
  | zero => decide
  | succ k ih =>
    simp only [hilbLoop]
    omega

private lemma lucas2_mono (n : ℕ) : lucas2 n ≤ lucas2 (n + 1) := by
  induction n with
  | zero => decide
  | succ k ih =>
    simp only [lucas2]
    omega

private lemma hilbLoop_rec_int (n : ℕ) :
    (hilbLoop (n + 2) : ℤ) = 3 * (hilbLoop (n + 1) : ℤ) - (hilbLoop n : ℤ) := by
  have hle : hilbLoop n ≤ 3 * hilbLoop (n + 1) := by
    have := hilbLoop_mono n; omega
  simp only [hilbLoop]
  omega

private lemma lucas2_rec_int (n : ℕ) :
    (lucas2 (n + 2) : ℤ) = 3 * (lucas2 (n + 1) : ℤ) - (lucas2 n : ℤ) := by
  have hle : lucas2 n ≤ 3 * lucas2 (n + 1) := by
    have := lucas2_mono n; omega
  simp only [lucas2]
  omega

private lemma lucas2_eq_hilbLoop (n : ℕ) :
    (lucas2 (n + 1) : ℤ) = 3 * (hilbLoop n : ℤ) - 2 * (if n = 0 then 0 else (hilbLoop (n - 1) : ℤ)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => decide
    | 1 => decide
    | k + 2 =>
      rw [lucas2_rec_int (k + 1), ih (k + 1) (by omega), ih k (by omega)]
      cases k with
      | zero => decide
      | succ j =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, OfNat.ofNat_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel]
        have hsub : j + 1 + 2 - 1 = j + 1 + 1 := by omega
        rw [hsub]
        have h1 := hilbLoop_rec_int (j + 1)
        have h0 := hilbLoop_rec_int j
        linarith

private lemma log_deriv_identity (m : ℕ) (hm : 1 ≤ m) :
    (m : ℤ) * (hilbLoop m : ℤ) =
      ∑ k ∈ Finset.Icc 1 m, (lucas2 k : ℤ) * (hilbLoop (m - k) : ℤ) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 => omega
    | 1 => decide
    | 2 => decide
    | n + 3 =>
      have ih1 := ih (n + 2) (by omega) (by omega)
      have ih0 := ih (n + 1) (by omega) (by omega)
      have hsplit2 : ∑ k ∈ Finset.Icc 1 (n + 3), (lucas2 k : ℤ) * (hilbLoop (n + 3 - k) : ℤ) =
          (∑ k ∈ Finset.Icc 1 (n + 1), (lucas2 k : ℤ) * (hilbLoop (n + 3 - k) : ℤ)) +
          (lucas2 (n + 2) : ℤ) * (hilbLoop 1 : ℤ) +
          (lucas2 (n + 3) : ℤ) * (hilbLoop 0 : ℤ) := by
        have hA : Finset.Icc 1 (n + 3) = insert (n + 3) (Finset.Icc 1 (n + 2)) := by
          ext x; simp [Finset.mem_Icc]; omega
        have hB : Finset.Icc 1 (n + 2) = insert (n + 2) (Finset.Icc 1 (n + 1)) := by
          ext x; simp [Finset.mem_Icc]; omega
        rw [hA, Finset.sum_insert (by simp [Finset.mem_Icc]),
            hB, Finset.sum_insert (by simp [Finset.mem_Icc])]
        simp only [Nat.sub_self, show n + 3 - (n + 2) = 1 by omega]
        ring
      have hsplit1 : ∑ k ∈ Finset.Icc 1 (n + 2), (lucas2 k : ℤ) * (hilbLoop (n + 2 - k) : ℤ) =
          (∑ k ∈ Finset.Icc 1 (n + 1), (lucas2 k : ℤ) * (hilbLoop (n + 2 - k) : ℤ)) +
          (lucas2 (n + 2) : ℤ) * (hilbLoop 0 : ℤ) := by
        have hB : Finset.Icc 1 (n + 2) = insert (n + 2) (Finset.Icc 1 (n + 1)) := by
          ext x; simp [Finset.mem_Icc]; omega
        rw [hB, Finset.sum_insert (by simp [Finset.mem_Icc])]
        simp only [Nat.sub_self]
        ring
      have hrec_sum :
          (∑ k ∈ Finset.Icc 1 (n + 1), (lucas2 k : ℤ) * (hilbLoop (n + 3 - k) : ℤ)) =
          3 * (∑ k ∈ Finset.Icc 1 (n + 1), (lucas2 k : ℤ) * (hilbLoop (n + 2 - k) : ℤ)) -
          (∑ k ∈ Finset.Icc 1 (n + 1), (lucas2 k : ℤ) * (hilbLoop (n + 1 - k) : ℤ)) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro k hk
        simp only [Finset.mem_Icc] at hk
        have h1 : n + 3 - k = (n + 1 - k) + 2 := by omega
        have h2 : n + 2 - k = (n + 1 - k) + 1 := by omega
        rw [h1, h2, hilbLoop_rec_int (n + 1 - k)]
        ring
      have hL : (lucas2 (n + 3) : ℤ) = 3 * (hilbLoop (n + 2) : ℤ) - 2 * (hilbLoop (n + 1) : ℤ) := by
        have htmp := lucas2_eq_hilbLoop (n + 2)
        simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte] at htmp
        have hsub : n + 2 - 1 = n + 1 := by omega
        rw [hsub] at htmp
        exact htmp
      have hH : (hilbLoop (n + 3) : ℤ) = 3 * (hilbLoop (n + 2) : ℤ) - (hilbLoop (n + 1) : ℤ) :=
        hilbLoop_rec_int (n + 1)
      have hH0 : (hilbLoop 0 : ℤ) = 1 := rfl
      have hH1 : (hilbLoop 1 : ℤ) = 3 := rfl
      rw [hsplit2, hrec_sum, hH, hL, hH0, hH1]
      rw [hsplit1, hH0] at ih1
      push_cast at ih1 ih0 ⊢
      nlinarith

private lemma neg_one_pow_sub {m d : ℕ} (hd : d ≤ m) :
    (-1 : ℚ) ^ (m - d) = (-1 : ℚ) ^ m * (-1 : ℚ) ^ d := by
  have h1 : (-1 : ℚ) ^ (m - d) * (-1 : ℚ) ^ d = (-1 : ℚ) ^ m := by
    rw [← pow_add, Nat.sub_add_cancel hd]
  calc (-1 : ℚ) ^ (m - d) = (-1 : ℚ) ^ (m - d) * ((-1 : ℚ) ^ d * (-1 : ℚ) ^ d) := by
          rw [← mul_pow, show (-1 : ℚ) * (-1) = 1 by norm_num, one_pow, mul_one]
    _ = ((-1 : ℚ) ^ (m - d) * (-1 : ℚ) ^ d) * (-1 : ℚ) ^ d := (mul_assoc _ _ _).symm
    _ = (-1 : ℚ) ^ m * (-1 : ℚ) ^ d := by rw [h1]

private lemma pbw_moebius_iff (b : ℕ → ℚ) :
    (∀ m : ℕ, 1 ≤ m →
      ∑ d ∈ Nat.divisors m, (-1 : ℚ) ^ (m - d) * (d : ℚ) * b d = (lucas2 m : ℚ)) ↔
    (∀ n : ℕ, 1 ≤ n → b n = sullivanGen n) := by
  let f : ℕ → ℚ := fun d => (-1 : ℚ) ^ d * (d : ℚ) * b d
  let g : ℕ → ℚ := fun m => (-1 : ℚ) ^ m * (lucas2 m : ℚ)
  have h1 : (∀ m : ℕ, 1 ≤ m →
      ∑ d ∈ Nat.divisors m, (-1 : ℚ) ^ (m - d) * (d : ℚ) * b d = (lucas2 m : ℚ)) ↔
      (∀ m : ℕ, 1 ≤ m → ∑ d ∈ Nat.divisors m, f d = g m) := by
    constructor
    · intro H m hm
      have hsum : ∑ d ∈ Nat.divisors m, (-1 : ℚ) ^ (m - d) * (d : ℚ) * b d =
          (-1 : ℚ) ^ m * ∑ d ∈ Nat.divisors m, f d := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro d hd
        have hle : d ≤ m := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd)
        rw [neg_one_pow_sub hle]
        simp only [f]; ring
      have hHm := H m hm
      rw [hsum] at hHm
      calc ∑ d ∈ Nat.divisors m, f d
          = (-1 : ℚ) ^ m * ((-1 : ℚ) ^ m * ∑ d ∈ Nat.divisors m, f d) := by
              rw [← mul_assoc, ← mul_pow, show (-1 : ℚ) * (-1) = 1 by norm_num, one_pow, one_mul]
        _ = (-1 : ℚ) ^ m * (lucas2 m : ℚ) := by rw [hHm]
    · intro H m hm
      have hsum : ∑ d ∈ Nat.divisors m, (-1 : ℚ) ^ (m - d) * (d : ℚ) * b d =
          (-1 : ℚ) ^ m * ∑ d ∈ Nat.divisors m, f d := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro d hd
        have hle : d ≤ m := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd)
        rw [neg_one_pow_sub hle]
        simp only [f]; ring
      rw [hsum, H m hm]
      simp only [g, ← mul_assoc, ← mul_pow, show (-1 : ℚ) * (-1) = 1 by norm_num, one_pow, one_mul]
  have h2 : (∀ m : ℕ, 1 ≤ m → ∑ d ∈ Nat.divisors m, f d = g m) ↔
      (∀ n : ℕ, 1 ≤ n →
        f n = ∑ d ∈ Nat.divisors n, (ArithmeticFunction.moebius (n / d) : ℚ) * g d) := by
    have hFG := ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (f := f) (g := g)
    constructor
    · intro H n hn
      have hinv := hFG.mp (fun k hk => H k hk) n hn
      rw [← hinv, Nat.sum_divisorsAntidiagonal' (f := fun a b => (ArithmeticFunction.moebius a : ℚ) * g b)]
    · intro H m hm
      have hdir := hFG.mpr (fun k hk => by
        rw [Nat.sum_divisorsAntidiagonal' (f := fun a b => (ArithmeticFunction.moebius a : ℚ) * g b)]
        have hk' := (H k hk).symm
        simpa [mul_comm] using hk') m hm
      exact hdir
  have h3 : (∀ n : ℕ, 1 ≤ n →
      f n = ∑ d ∈ Nat.divisors n, (ArithmeticFunction.moebius (n / d) : ℚ) * g d) ↔
      (∀ n : ℕ, 1 ≤ n → b n = sullivanGen n) := by
    constructor
    · intro H n hn
      have hHn := H n hn
      have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp only [sullivanGen]
      rw [eq_div_iff hn0]
      have hsum : ∑ d ∈ Nat.divisors n, (ArithmeticFunction.moebius (n / d) : ℚ) * (-1 : ℚ) ^ (n - d) * (lucas2 d : ℚ) =
          (-1 : ℚ) ^ n * ∑ d ∈ Nat.divisors n, (ArithmeticFunction.moebius (n / d) : ℚ) * g d := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro d hd
        have hle : d ≤ n := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd)
        rw [neg_one_pow_sub hle]
        simp only [g]; ring
      rw [hsum, ← hHn]
      simp only [f]
      calc b n * (n : ℚ) = ((-1 : ℚ) ^ n * (-1 : ℚ) ^ n) * ((n : ℚ) * b n) := by
              rw [← mul_pow, show (-1 : ℚ) * (-1) = 1 by norm_num, one_pow, one_mul]; ring
        _ = (-1 : ℚ) ^ n * ((-1 : ℚ) ^ n * (n : ℚ) * b n) := by ring
    · intro H n hn
      have hHn := H n hn
      have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp only [sullivanGen] at hHn
      have hmul : b n * (n : ℚ) = ∑ d ∈ Nat.divisors n,
          (ArithmeticFunction.moebius (n / d) : ℚ) * (-1 : ℚ) ^ (n - d) * (lucas2 d : ℚ) :=
        (eq_div_iff hn0).mp hHn
      have hsum : ∑ d ∈ Nat.divisors n, (ArithmeticFunction.moebius (n / d) : ℚ) * (-1 : ℚ) ^ (n - d) * (lucas2 d : ℚ) =
          (-1 : ℚ) ^ n * ∑ d ∈ Nat.divisors n, (ArithmeticFunction.moebius (n / d) : ℚ) * g d := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro d hd
        have hle : d ≤ n := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd)
        rw [neg_one_pow_sub hle]
        simp only [g]; ring
      rw [hsum] at hmul
      calc f n = (-1 : ℚ) ^ n * (b n * (n : ℚ)) := by simp only [f]; ring
        _ = (-1 : ℚ) ^ n * ((-1 : ℚ) ^ n * ∑ d ∈ Nat.divisors n, (ArithmeticFunction.moebius (n / d) : ℚ) * g d) := by
              rw [hmul]
        _ = ∑ d ∈ Nat.divisors n, (ArithmeticFunction.moebius (n / d) : ℚ) * g d := by
              rw [← mul_assoc, ← mul_pow, show (-1 : ℚ) * (-1) = 1 by norm_num, one_pow, one_mul]
  exact h1.trans (h2.trans h3)

private lemma moebius_2 : (ArithmeticFunction.moebius 2 : ℚ) = -1 := by
  have h : ArithmeticFunction.moebius 2 = -1 :=
    ArithmeticFunction.moebius_apply_prime Nat.prime_two
  simp [h]

private lemma moebius_3 : (ArithmeticFunction.moebius 3 : ℚ) = -1 := by
  have h : ArithmeticFunction.moebius 3 = -1 :=
    ArithmeticFunction.moebius_apply_prime Nat.prime_three
  simp [h]

private lemma moebius_4 : (ArithmeticFunction.moebius 4 : ℚ) = 0 := by
  have h : ArithmeticFunction.moebius 4 = 0 := by
    rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree]
    intro hsf
    have h2 : 2 * 2 ∣ 4 := ⟨1, rfl⟩
    have hu := hsf 2 h2
    rw [Nat.isUnit_iff] at hu
    omega
  simp [h]

private lemma moebius_5 : (ArithmeticFunction.moebius 5 : ℚ) = -1 := by
  have h : ArithmeticFunction.moebius 5 = -1 :=
    ArithmeticFunction.moebius_apply_prime (by decide)
  simp [h]

private lemma moebius_6 : (ArithmeticFunction.moebius 6 : ℚ) = 1 := by
  have hcop : Nat.Coprime 2 3 := by decide
  have h : ArithmeticFunction.moebius 6 = ArithmeticFunction.moebius 2 * ArithmeticFunction.moebius 3 := by
    simpa using ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop
  have h2 : ArithmeticFunction.moebius 2 = -1 := ArithmeticFunction.moebius_apply_prime Nat.prime_two
  have h3 : ArithmeticFunction.moebius 3 = -1 := ArithmeticFunction.moebius_apply_prime Nat.prime_three
  rw [h, h2, h3]
  norm_num

private lemma sullivanGen_initial :
    sullivanGen 1 = 3 ∧ sullivanGen 2 = 5 ∧ sullivanGen 3 = 5 ∧
    sullivanGen 4 = 10 ∧ sullivanGen 5 = 24 ∧ sullivanGen 6 = 55 := by
  have hL1 : lucas2 1 = 3 := rfl
  have hL2 : lucas2 2 = 7 := rfl
  have hL3 : lucas2 3 = 18 := rfl
  have hL4 : lucas2 4 = 47 := rfl
  have hL5 : lucas2 5 = 123 := rfl
  have hL6 : lucas2 6 = 322 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [sullivanGen, show Nat.divisors 1 = {1} by decide, hL1]
  · simp [sullivanGen, show Nat.divisors 2 = {1, 2} by decide, moebius_2, hL1, hL2]
    norm_num
  · simp [sullivanGen, show Nat.divisors 3 = {1, 3} by decide, moebius_3, hL1, hL3]
    norm_num
  · simp [sullivanGen, show Nat.divisors 4 = {1, 2, 4} by decide, moebius_2, moebius_4, hL1, hL2, hL4]
    norm_num
  · simp [sullivanGen, show Nat.divisors 5 = {1, 5} by decide, moebius_5, hL1, hL5]
    norm_num
  · simp [sullivanGen, show Nat.divisors 6 = {1, 2, 3, 6} by decide, moebius_2, moebius_3, moebius_6, hL1, hL2, hL3, hL6]
    norm_num

private lemma part2 :
    (∀ m : ℕ, 1 ≤ m →
      (m : ℤ) * (hilbLoop m : ℤ) =
        ∑ k ∈ Finset.Icc 1 m, (lucas2 k : ℤ) * (hilbLoop (m - k) : ℤ)) ∧
    (∀ b : ℕ → ℚ,
      (∀ m : ℕ, 1 ≤ m →
        ∑ d ∈ Nat.divisors m, (-1 : ℚ) ^ (m - d) * (d : ℚ) * b d = (lucas2 m : ℚ)) ↔
      (∀ n : ℕ, 1 ≤ n → b n = sullivanGen n)) ∧
    (sullivanGen 1 = 3 ∧ sullivanGen 2 = 5 ∧ sullivanGen 3 = 5 ∧
     sullivanGen 4 = 10 ∧ sullivanGen 5 = 24 ∧ sullivanGen 6 = 55) :=
  ⟨log_deriv_identity, pbw_moebius_iff, sullivanGen_initial⟩

/-! ### Section 3: Binet Formula, Two-Sided Error Bound & Quantitative Lower Bound -/

private lemma sqrt5_gt_22 : (2.2 : ℝ) < Real.sqrt 5 := by
  have h : (2.2 : ℝ) ^ 2 < 5 := by norm_num
  calc (2.2 : ℝ) = Real.sqrt ((2.2 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
    _ < Real.sqrt 5 := Real.sqrt_lt_sqrt (by norm_num) h

private lemma sqrt5_lt_224 : Real.sqrt 5 < (2.24 : ℝ) := by
  have h : (5 : ℝ) < (2.24 : ℝ) ^ 2 := by norm_num
  calc Real.sqrt 5 < Real.sqrt ((2.24 : ℝ) ^ 2) := Real.sqrt_lt_sqrt (by norm_num) h
    _ = 2.24 := Real.sqrt_sq (by norm_num)

private lemma phi_gt_16 : (1.6 : ℝ) < phi := by
  simp only [phi]
  linarith [sqrt5_gt_22]

private lemma phi_lt_162 : phi < (1.62 : ℝ) := by
  simp only [phi]
  linarith [sqrt5_lt_224]

private lemma phi_pos : (0 : ℝ) < phi := by linarith [phi_gt_16]

private lemma phi_gt_one : (1 : ℝ) < phi := by linarith [phi_gt_16]

private lemma phi_sq_eq : phi ^ 2 = (3 + Real.sqrt 5) / 2 := by
  simp only [phi]
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  ring_nf
  rw [h5]
  ring

private lemma phi_sq_add_inv : phi ^ 2 + (phi ^ 2)⁻¹ = 3 := by
  have hne : phi ^ 2 ≠ 0 := pow_ne_zero 2 phi_pos.ne'
  have hprod : ((3 + Real.sqrt 5) / 2) * ((3 - Real.sqrt 5) / 2) = 1 := by
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    ring_nf; rw [h5]; ring
  have hinv : (phi ^ 2)⁻¹ = (3 - Real.sqrt 5) / 2 := by
    rw [phi_sq_eq]
    exact inv_eq_of_mul_eq_one_right hprod
  rw [hinv, phi_sq_eq]
  ring

private lemma lucas2_binet (n : ℕ) : (lucas2 n : ℝ) = phi ^ (2 * n) + (phi ^ (2 * n))⁻¹ := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [lucas2]; norm_num
    | 1 =>
      simp only [lucas2, Nat.cast_ofNat, mul_one]
      exact phi_sq_add_inv.symm
    | k + 2 =>
      have hrec : (lucas2 (k + 2) : ℝ) = 3 * (lucas2 (k + 1) : ℝ) - (lucas2 k : ℝ) := by
        exact_mod_cast lucas2_rec_int k
      rw [hrec, ih (k + 1) (by omega), ih k (by omega)]
      have hne : phi ≠ 0 := phi_pos.ne'
      have h3 : (3 : ℝ) = phi ^ 2 + (phi ^ 2)⁻¹ := phi_sq_add_inv.symm
      rw [h3]
      have hpow1 : phi ^ (2 * (k + 2)) = phi ^ 2 * phi ^ (2 * (k + 1)) := by
        rw [← pow_add]; congr 1; omega
      have hpow2 : phi ^ (2 * (k + 1)) = phi ^ 2 * phi ^ (2 * k) := by
        rw [← pow_add]; congr 1; omega
      have hinv1 : (phi ^ (2 * (k + 2)))⁻¹ = (phi ^ 2)⁻¹ * (phi ^ (2 * (k + 1)))⁻¹ := by
        rw [hpow1, mul_inv]
      have hinv2 : (phi ^ (2 * (k + 1)))⁻¹ = (phi ^ 2)⁻¹ * (phi ^ (2 * k))⁻¹ := by
        rw [hpow2, mul_inv]
      have hcancel1 : (phi ^ 2)⁻¹ * phi ^ (2 * (k + 1)) = phi ^ (2 * k) := by
        rw [hpow2, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hne), one_mul]
      have hcancel2 : phi ^ 2 * (phi ^ (2 * (k + 1)))⁻¹ = (phi ^ (2 * k))⁻¹ := by
        rw [hinv2, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hne), one_mul]
      rw [hinv1, hpow1]
      have hexp : (phi ^ 2 + (phi ^ 2)⁻¹) * (phi ^ (2 * (k + 1)) + (phi ^ (2 * (k + 1)))⁻¹) =
          phi ^ 2 * phi ^ (2 * (k + 1)) + phi ^ 2 * (phi ^ (2 * (k + 1)))⁻¹ +
          (phi ^ 2)⁻¹ * phi ^ (2 * (k + 1)) + (phi ^ 2)⁻¹ * (phi ^ (2 * (k + 1)))⁻¹ := by ring
      rw [hexp, hcancel1, hcancel2]
      ring

private lemma abs_moebius_le_one (k : ℕ) : |(ArithmeticFunction.moebius k : ℝ)| ≤ 1 := by
  by_cases hsf : Squarefree k
  · rw [ArithmeticFunction.moebius_apply_of_squarefree hsf]
    simp [abs_pow]
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]
    simp

private lemma sullivanGen_error_bound (n : ℕ) (hn : 1 ≤ n) :
    |(n : ℝ) * (sullivanGen n : ℝ) - phi ^ (2 * n)| ≤ 1 + (n : ℝ) * phi ^ n := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmul : (n : ℝ) * (sullivanGen n : ℝ) =
      ∑ d ∈ Nat.divisors n,
        (ArithmeticFunction.moebius (n / d) : ℝ) * (-1 : ℝ) ^ (n - d) * (lucas2 d : ℝ) := by
    simp only [sullivanGen]
    push_cast
    rw [mul_div_cancel₀ _ hn0]
  have hmem : n ∈ Nat.divisors n := Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩
  rw [hmul, ← Finset.add_sum_erase _ _ hmem]
  have hmain_term : (ArithmeticFunction.moebius (n / n) : ℝ) * (-1 : ℝ) ^ (n - n) * (lucas2 n : ℝ) =
      phi ^ (2 * n) + (phi ^ (2 * n))⁻¹ := by
    rw [Nat.div_self (by omega), Nat.sub_self, pow_zero, mul_one,
      ArithmeticFunction.moebius_apply_one, Int.cast_one, one_mul, lucas2_binet n]
  rw [hmain_term]
  have hdiff : phi ^ (2 * n) + (phi ^ (2 * n))⁻¹ +
      (∑ d ∈ (Nat.divisors n).erase n,
        (ArithmeticFunction.moebius (n / d) : ℝ) * (-1 : ℝ) ^ (n - d) * (lucas2 d : ℝ)) -
      phi ^ (2 * n) =
      (phi ^ (2 * n))⁻¹ +
      ∑ d ∈ (Nat.divisors n).erase n,
        (ArithmeticFunction.moebius (n / d) : ℝ) * (-1 : ℝ) ^ (n - d) * (lucas2 d : ℝ) := by ring
  rw [hdiff]
  have hinv_le : |(phi ^ (2 * n))⁻¹| ≤ 1 := by
    have hge1 : (1 : ℝ) ≤ phi ^ (2 * n) := one_le_pow₀ phi_gt_one.le
    rw [abs_of_nonneg (inv_nonneg.mpr (by linarith))]
    exact inv_le_one_of_one_le₀ hge1
  have hsum_le : |∑ d ∈ (Nat.divisors n).erase n,
      (ArithmeticFunction.moebius (n / d) : ℝ) * (-1 : ℝ) ^ (n - d) * (lucas2 d : ℝ)| ≤
      (n : ℝ) * phi ^ n := by
    calc |∑ d ∈ (Nat.divisors n).erase n,
          (ArithmeticFunction.moebius (n / d) : ℝ) * (-1 : ℝ) ^ (n - d) * (lucas2 d : ℝ)|
        ≤ ∑ d ∈ (Nat.divisors n).erase n,
          |(ArithmeticFunction.moebius (n / d) : ℝ) * (-1 : ℝ) ^ (n - d) * (lucas2 d : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _d ∈ (Nat.divisors n).erase n, (2 * phi ^ n) := by
          apply Finset.sum_le_sum
          intro d hd
          have hmemd : d ∈ Nat.divisors n := Finset.mem_of_mem_erase hd
          have hne : d ≠ n := Finset.ne_of_mem_erase hd
          have hdvd : d ∣ n := Nat.dvd_of_mem_divisors hmemd
          have h2d : 2 * d ≤ n := by
            rcases hdvd with ⟨q, hq⟩
            have hq2 : 2 ≤ q := by
              by_contra hlt
              push Not at hlt
              have hq1 : q = 0 ∨ q = 1 := by omega
              rcases hq1 with rfl | rfl
              · simp at hq; omega
              · simp at hq; exact hne hq.symm
            nlinarith
          rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one,
              abs_of_nonneg (a := (lucas2 d : ℝ)) (Nat.cast_nonneg _)]
          have hL : (lucas2 d : ℝ) ≤ 2 * phi ^ n := by
            rw [lucas2_binet d]
            have h1 : phi ^ (2 * d) ≤ phi ^ n := pow_le_pow_right₀ phi_gt_one.le h2d
            have h2 : (phi ^ (2 * d))⁻¹ ≤ 1 :=
              inv_le_one_of_one_le₀ (one_le_pow₀ phi_gt_one.le)
            have h3 : (1 : ℝ) ≤ phi ^ n := one_le_pow₀ phi_gt_one.le
            linarith
          have hmu : |(ArithmeticFunction.moebius (n / d) : ℝ)| ≤ 1 := abs_moebius_le_one _
          calc |(ArithmeticFunction.moebius (n / d) : ℝ)| * (lucas2 d : ℝ)
              ≤ 1 * (lucas2 d : ℝ) := mul_le_mul_of_nonneg_right hmu (Nat.cast_nonneg _)
            _ = (lucas2 d : ℝ) := one_mul _
            _ ≤ 2 * phi ^ n := hL
      _ = (((Nat.divisors n).erase n).card : ℝ) * (2 * phi ^ n) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) * phi ^ n := by
          have hsub : (Nat.divisors n).erase n ⊆ Finset.Icc 1 (n / 2) := by
            intro d hd
            have hmemd : d ∈ Nat.divisors n := Finset.mem_of_mem_erase hd
            have hne : d ≠ n := Finset.ne_of_mem_erase hd
            have hpos : 1 ≤ d := Nat.pos_of_mem_divisors hmemd
            have hdvd : d ∣ n := Nat.dvd_of_mem_divisors hmemd
            have h2d : 2 * d ≤ n := by
              rcases hdvd with ⟨q, hq⟩
              have hq2 : 2 ≤ q := by
                by_contra hlt; push Not at hlt
                have hq1 : q = 0 ∨ q = 1 := by omega
                rcases hq1 with rfl | rfl
                · simp at hq; omega
                · simp at hq; exact hne hq.symm
              nlinarith
            exact Finset.mem_Icc.mpr ⟨hpos, by omega⟩
          have hcard : ((Nat.divisors n).erase n).card ≤ n / 2 := by
            calc ((Nat.divisors n).erase n).card ≤ (Finset.Icc 1 (n / 2)).card :=
                  Finset.card_le_card hsub
              _ = n / 2 := by simp
          have hcard2 : 2 * (((Nat.divisors n).erase n).card : ℝ) ≤ (n : ℝ) := by
            exact_mod_cast (show 2 * ((Nat.divisors n).erase n).card ≤ n by omega)
          have hphi_nn : 0 ≤ phi ^ n := pow_nonneg phi_pos.le n
          nlinarith
  calc |(phi ^ (2 * n))⁻¹ + ∑ d ∈ (Nat.divisors n).erase n,
          (ArithmeticFunction.moebius (n / d) : ℝ) * (-1 : ℝ) ^ (n - d) * (lucas2 d : ℝ)|
      ≤ |(phi ^ (2 * n))⁻¹| + |∑ d ∈ (Nat.divisors n).erase n,
          (ArithmeticFunction.moebius (n / d) : ℝ) * (-1 : ℝ) ^ (n - d) * (lucas2 d : ℝ)| :=
        abs_add_le _ _
    _ ≤ 1 + (n : ℝ) * phi ^ n := add_le_add hinv_le hsum_le

private lemma two_mul_succ_le_phi_pow (n : ℕ) (hn : 6 ≤ n) :
    2 * ((n : ℝ) + 1) ≤ phi ^ n := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : k < 6
    · have hk5 : k = 5 := by omega
      subst hk5
      have hphi : (1.6 : ℝ) < phi := phi_gt_16
      have h6 : (1.6 : ℝ) ^ 6 < phi ^ 6 := pow_lt_pow_left₀ hphi (by norm_num) (by decide)
      norm_num at h6 ⊢
      linarith
    · push Not at hk
      have ihk := ih hk
      have hphi : (1.5 : ℝ) ≤ phi := by linarith [phi_gt_16]
      have hstep : 2 * ((k + 1 : ℕ) + 1 : ℝ) ≤ 1.5 * (2 * ((k : ℝ) + 1)) := by
        push_cast
        have hk6 : (6 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith
      calc 2 * (((k + 1 : ℕ) : ℝ) + 1) ≤ 1.5 * (2 * ((k : ℝ) + 1)) := by simpa using hstep
        _ ≤ phi * phi ^ k := mul_le_mul hphi ihk (by positivity) phi_pos.le
        _ = phi ^ (k + 1) := (pow_succ' phi k).symm

private lemma sullivanGen_lower_bound (n : ℕ) (hn : 1 ≤ n) :
    phi ^ (2 * n) / (2 * (n : ℝ)) ≤ (sullivanGen n : ℝ) := by
  have hinit := sullivanGen_initial
  have hphi_lt : phi < 1.62 := phi_lt_162
  by_cases hn6 : 6 ≤ n
  · have herr := sullivanGen_error_bound n hn
    have hlow : phi ^ (2 * n) - (1 + (n : ℝ) * phi ^ n) ≤ (n : ℝ) * (sullivanGen n : ℝ) := by
      have := (abs_le.mp herr).1
      linarith
    have h2 : 2 * ((n : ℝ) + 1) ≤ phi ^ n := two_mul_succ_le_phi_pow n hn6
    have hphi_ge1 : (1 : ℝ) ≤ phi ^ n := one_le_pow₀ phi_gt_one.le
    have hbound : 2 * (1 + (n : ℝ) * phi ^ n) ≤ phi ^ (2 * n) := by
      have hsq : phi ^ (2 * n) = phi ^ n * phi ^ n := by rw [← pow_add, two_mul]
      rw [hsq]
      nlinarith
    have hpos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
    rw [div_le_iff₀ hpos]
    nlinarith
  · push Not at hn6
    have hcases : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · rw [hinit.1]; norm_num
      have h : phi ^ 2 < 1.62 ^ 2 := pow_lt_pow_left₀ hphi_lt phi_pos.le (by decide)
      norm_num at h; linarith
    · rw [hinit.2.1]; norm_num
      have h : phi ^ 4 < 1.62 ^ 4 := pow_lt_pow_left₀ hphi_lt phi_pos.le (by decide)
      norm_num at h; linarith
    · rw [hinit.2.2.1]; norm_num
      have h : phi ^ 6 < 1.62 ^ 6 := pow_lt_pow_left₀ hphi_lt phi_pos.le (by decide)
      norm_num at h; linarith
    · rw [hinit.2.2.2.1]; norm_num
      have h : phi ^ 8 < 1.62 ^ 8 := pow_lt_pow_left₀ hphi_lt phi_pos.le (by decide)
      norm_num at h; linarith
    · rw [hinit.2.2.2.2.1]; norm_num
      have h : phi ^ 10 < 1.62 ^ 10 := pow_lt_pow_left₀ hphi_lt phi_pos.le (by decide)
      norm_num at h; linarith

private lemma part3 :
    (∀ n : ℕ, (lucas2 n : ℝ) = phi ^ (2 * n) + (phi ^ (2 * n))⁻¹) ∧
    (∀ n : ℕ, 1 ≤ n →
      |(n : ℝ) * (sullivanGen n : ℝ) - phi ^ (2 * n)| ≤ 1 + (n : ℝ) * phi ^ n) ∧
    (∀ n : ℕ, 1 ≤ n → phi ^ (2 * n) / (2 * (n : ℝ)) ≤ (sullivanGen n : ℝ)) :=
  ⟨lucas2_binet, sullivanGen_error_bound, sullivanGen_lower_bound⟩

/-! ### Section 4: Exact Asymptotic Formula & Exponential Growth Rate `phi^2` -/

private lemma bernoulli_linear (δ : ℝ) (hδ : 0 ≤ δ) (n : ℕ) :
    1 + (n : ℝ) * δ ≤ (1 + δ) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    have h1 : 0 ≤ (k : ℝ) * δ * δ := by positivity
    push_cast
    nlinarith

private lemma succ_le_four_mul_five_fourths_pow (n : ℕ) :
    ((n : ℝ) + 1) ≤ 4 * (5 / 4 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ]
    push_cast
    by_cases hk : k < 4
    · have h4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases h4 with rfl | rfl | rfl | rfl <;> norm_num
    · have hk4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 4 ≤ k by omega)
      nlinarith

private lemma part4_asymptotic (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 1 ≤ n →
      |(n : ℝ) * (sullivanGen n : ℝ) / phi ^ (2 * n) - 1| < ε := by
  obtain ⟨M, hM⟩ := exists_nat_gt (20 / ε)
  refine ⟨M + 1, fun n hn hn1 => ?_⟩
  have hpos : (0 : ℝ) < phi ^ (2 * n) := pow_pos phi_pos (2 * n)
  have herr := sullivanGen_error_bound n hn1
  have hrew : (n : ℝ) * (sullivanGen n : ℝ) / phi ^ (2 * n) - 1 =
      ((n : ℝ) * (sullivanGen n : ℝ) - phi ^ (2 * n)) / phi ^ (2 * n) := by
    field_simp [hpos.ne']
  rw [hrew, abs_div, abs_of_pos hpos]
  have hphi_ge : (3 / 2 : ℝ) ≤ phi := by linarith [phi_gt_16]
  have hpow_ge : (3 / 2 : ℝ) ^ n ≤ phi ^ n := pow_le_pow_left₀ (by norm_num) hphi_ge n
  have hnum : 1 + (n : ℝ) * phi ^ n ≤ ((n : ℝ) + 1) * phi ^ n := by
    have h1 : (1 : ℝ) ≤ phi ^ n := one_le_pow₀ phi_gt_one.le
    nlinarith
  have hsq : phi ^ (2 * n) = phi ^ n * phi ^ n := by rw [← pow_add, two_mul]
  have hdiv : (1 + (n : ℝ) * phi ^ n) / phi ^ (2 * n) ≤ ((n : ℝ) + 1) / phi ^ n := by
    rw [hsq, div_le_div_iff₀ (mul_pos (pow_pos phi_pos n) (pow_pos phi_pos n)) (pow_pos phi_pos n)]
    nlinarith [pow_pos phi_pos n]
  have h54 := succ_le_four_mul_five_fourths_pow n
  have h65 : (3 / 2 : ℝ) ^ n = (5 / 4 : ℝ) ^ n * (6 / 5 : ℝ) ^ n := by
    rw [← mul_pow]; norm_num
  have hbern : 1 + (n : ℝ) * (1 / 5 : ℝ) ≤ (6 / 5 : ℝ) ^ n := by
    have h := bernoulli_linear (1 / 5) (by norm_num) n
    rw [show (1 : ℝ) + 1 / 5 = 6 / 5 by norm_num] at h
    exact h
  have h5n : (4 : ℝ) < ε * (6 / 5 : ℝ) ^ n := by
    have hMn : (M : ℝ) < (n : ℝ) := by exact_mod_cast (show M < n by omega)
    have h20 : 20 / ε < (n : ℝ) := lt_trans hM hMn
    have h20' : 20 < (n : ℝ) * ε := (div_lt_iff₀ hε).mp h20
    nlinarith
  have hbound : ((n : ℝ) + 1) / phi ^ n < ε := by
    rw [div_lt_iff₀ (pow_pos phi_pos n)]
    have h54pos : (0 : ℝ) < (5 / 4 : ℝ) ^ n := by positivity
    calc (n : ℝ) + 1 ≤ 4 * (5 / 4 : ℝ) ^ n := h54
      _ < (ε * (6 / 5 : ℝ) ^ n) * (5 / 4 : ℝ) ^ n := mul_lt_mul_of_pos_right h5n h54pos
      _ = ε * ((5 / 4 : ℝ) ^ n * (6 / 5 : ℝ) ^ n) := by ring
      _ = ε * (3 / 2 : ℝ) ^ n := by rw [h65]
      _ ≤ ε * phi ^ n := mul_le_mul_of_nonneg_left hpow_ge hε.le
  calc |(n : ℝ) * (sullivanGen n : ℝ) - phi ^ (2 * n)| / phi ^ (2 * n)
      ≤ (1 + (n : ℝ) * phi ^ n) / phi ^ (2 * n) := div_le_div_of_nonneg_right herr hpos.le
    _ ≤ ((n : ℝ) + 1) / phi ^ n := hdiv
    _ < ε := hbound

private lemma part4_exp_rate (ε : ℝ) (hε : 0 < ε) (hεlt : ε < phi ^ 2) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (phi ^ 2 - ε) ^ n ≤ (sullivanGen n : ℝ) ∧ (sullivanGen n : ℝ) ≤ (phi ^ 2 + ε) ^ n := by
  have hbase_pos : 0 < phi ^ 2 - ε := sub_pos.mpr hεlt
  let δ : ℝ := ε / (phi ^ 2 - ε)
  have hδ : 0 < δ := div_pos hε hbase_pos
  have hr : phi ^ 2 / (phi ^ 2 - ε) = 1 + δ := by
    simp only [δ]
    field_simp [hbase_pos.ne']
    ring
  obtain ⟨M, hM⟩ := exists_nat_gt (8 / (δ ^ 2))
  refine ⟨max 6 (2 * M + 2), fun n hn => ?_⟩
  have hn6 : 6 ≤ n := le_trans (le_max_left _ _) hn
  have hnM : 2 * M + 2 ≤ n := le_trans (le_max_right _ _) hn
  have hn1 : 1 ≤ n := by omega
  constructor
  · have hlow := sullivanGen_lower_bound n hn1
    have hpow_eq : phi ^ (2 * n) = (phi ^ 2) ^ n := by rw [pow_mul]
    rw [hpow_eq] at hlow
    have h2n : 2 * (n : ℝ) ≤ (1 + δ) ^ n := by
      let k := n / 2
      have hk : 2 * k ≤ n := Nat.mul_div_le n 2
      have hkM : M < k := by omega
      have hkn : (n : ℝ) ≤ 2 * (k : ℝ) + 1 := by exact_mod_cast (show n ≤ 2 * k + 1 by omega)
      have h1 : 1 + (k : ℝ) * δ ≤ (1 + δ) ^ k := bernoulli_linear δ hδ.le k
      have h2 : (1 + (k : ℝ) * δ) ^ 2 ≤ ((1 + δ) ^ k) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h1 2
      have h3 : ((1 + δ) ^ k) ^ 2 = (1 + δ) ^ (2 * k) := by rw [← pow_mul, mul_comm]
      have h4 : (1 + δ) ^ (2 * k) ≤ (1 + δ) ^ n :=
        pow_le_pow_right₀ (by linarith) hk
      have hk_gt : 8 / δ ^ 2 < (k : ℝ) := lt_trans hM (by exact_mod_cast hkM)
      have hk_mul : 8 < (k : ℝ) * δ ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hδ)).mp hk_gt
      have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
      have hsq_gt : 2 * (n : ℝ) ≤ (k : ℝ) ^ 2 * δ ^ 2 := by nlinarith
      calc 2 * (n : ℝ) ≤ (k : ℝ) ^ 2 * δ ^ 2 := hsq_gt
        _ ≤ (1 + (k : ℝ) * δ) ^ 2 := by
            have h1 : (1 + (k : ℝ) * δ) ^ 2 = 1 + 2 * (k : ℝ) * δ + (k : ℝ) ^ 2 * δ ^ 2 := by ring
            have h2 : 0 ≤ 1 + 2 * (k : ℝ) * δ := by positivity
            linarith
        _ ≤ (1 + δ) ^ n := le_trans (h3 ▸ h2) h4
    have hratio : (phi ^ 2 - ε) ^ n * (1 + δ) ^ n = (phi ^ 2) ^ n := by
      rw [← mul_pow, ← hr, mul_div_cancel₀ _ hbase_pos.ne']
    have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
    have hstep : (phi ^ 2 - ε) ^ n ≤ (phi ^ 2) ^ n / (2 * (n : ℝ)) := by
      rw [le_div_iff₀ h2n_pos, ← hratio]
      exact mul_le_mul_of_nonneg_left h2n (pow_nonneg hbase_pos.le n)
    exact le_trans hstep hlow
  · have herr := sullivanGen_error_bound n hn1
    have hup : (n : ℝ) * (sullivanGen n : ℝ) ≤ phi ^ (2 * n) + (1 + (n : ℝ) * phi ^ n) := by
      have := (abs_le.mp herr).2
      linarith
    have h2 : 2 * ((n : ℝ) + 1) ≤ phi ^ n := two_mul_succ_le_phi_pow n hn6
    have hphi_ge1 : (1 : ℝ) ≤ phi ^ n := one_le_pow₀ phi_gt_one.le
    have hbound : 1 + (n : ℝ) * phi ^ n ≤ phi ^ (2 * n) := by
      have hsq : phi ^ (2 * n) = phi ^ n * phi ^ n := by rw [← pow_add, two_mul]
      rw [hsq]; nlinarith
    have hle_phi2n : (sullivanGen n : ℝ) ≤ phi ^ (2 * n) := by
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
      nlinarith [pow_pos phi_pos (2 * n)]
    have hpow_eq : phi ^ (2 * n) = (phi ^ 2) ^ n := by rw [pow_mul]
    rw [hpow_eq] at hle_phi2n
    exact le_trans hle_phi2n (pow_le_pow_left₀ (by positivity) (by linarith) n)

theorem OMA.solution : type_of% @OMA.S_mo_469580.main :=
  ⟨part1, part2, part3, ⟨part4_asymptotic, part4_exp_rate⟩⟩
