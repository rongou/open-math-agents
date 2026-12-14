import OMAReductions.R_arxiv_2402_01471_R2_H4_R1_H3_R1

namespace C1
open OMA.S_arxiv_2402_01471

private def mergeUniq : ℕ → List ℕ → List ℕ → List ℕ
  | 0, _, _ => []
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | n + 1, x :: xs, y :: ys =>
    if x < y then x :: mergeUniq n xs (y :: ys)
    else if y < x then y :: mergeUniq n (x :: xs) ys
    else x :: mergeUniq n xs ys

private lemma mergeUniq_mem {z : ℕ} : ∀ {n : ℕ} {xs ys : List ℕ},
    z ∈ mergeUniq n xs ys → z ∈ xs ∨ z ∈ ys
  | 0, _, _, h => by simp [mergeUniq] at h
  | _ + 1, [], _, h => Or.inr h
  | _ + 1, _ :: _, [], h => Or.inl h
  | _ + 1, x :: xs, y :: ys, h => by
    unfold mergeUniq at h
    split_ifs at h
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inl (by simp)
      · rcases mergeUniq_mem h with h | h
        · exact Or.inl (List.mem_cons_of_mem _ h)
        · exact Or.inr h
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr (by simp)
      · rcases mergeUniq_mem h with h | h
        · exact Or.inl h
        · exact Or.inr (List.mem_cons_of_mem _ h)
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inl (by simp)
      · rcases mergeUniq_mem h with h | h
        · exact Or.inl (List.mem_cons_of_mem _ h)
        · exact Or.inr (List.mem_cons_of_mem _ h)

private def pairsOf : List ℕ → List ℕ
  | [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11] =>
    let l0 := [b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11].map (b0 + ·) ++
              [b1,b2,b3,b4,b5,b6,b7,b8,b9,b10].map (· + b11)
    let l1 := [b2,b3,b4,b5,b6,b7,b8,b9,b10].map (b1 + ·)
    let l2 := [b2,b3,b4,b5,b6,b7,b8,b9].map (· + b10)
    let l3 := [b3,b4,b5,b6,b7,b8,b9].map (b2 + ·)
    let l4 := [b3,b4,b5,b6,b7,b8].map (· + b9)
    mergeUniq 52 l0 (mergeUniq 32 (mergeUniq 18 l1 l2) (mergeUniq 14 l3 l4))
  | _ => []

private def isStrict : List ℕ → Bool
  | [] => true
  | [_] => true
  | x :: y :: xs => decide (x < y) && isStrict (y :: xs)

private lemma isStrict_pairwise : ∀ {xs : List ℕ}, isStrict xs = true → xs.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | x :: y :: xs, h => by
    simp only [isStrict, Bool.and_eq_true, decide_eq_true_eq] at h
    have hp := isStrict_pairwise h.2
    refine List.pairwise_cons.mpr ⟨fun z hz => ?_, hp⟩
    rcases List.mem_cons.mp hz with rfl | hz
    · exact h.1
    · exact h.1.trans ((List.pairwise_cons.mp hp).1 z hz)

private lemma pairsOf_card (B : List ℕ) (S : Finset ℕ) (hB : ∀ x ∈ B, x ∈ S)
    (hBs : isStrict B = true) (hs : isStrict (pairsOf B) = true) :
    (pairsOf B).length ≤ (restrictedSumset S).card := by
  have hnodup : (pairsOf B).Nodup := (isStrict_pairwise hs).imp fun h => Nat.ne_of_lt h
  rw [← List.toFinset_card_of_nodup hnodup]
  apply Finset.card_le_card
  intro z hz
  have hz' := List.mem_toFinset.mp hz
  unfold pairsOf at hz'
  split at hz'
  · rename_i b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11
    simp only [isStrict, Bool.and_eq_true, decide_eq_true_eq] at hBs
    rcases hBs with ⟨h01,h12,h23,h34,h45,h56,h67,h78,h89,h9a,hab,-⟩
    have addS : ∀ x y, x ∈ S → y ∈ S → x ≠ y → x + y ∈ restrictedSumset S :=
      fun _ _ hx hy hne => OMA.R_arxiv_2402_01471_R2.add_mem_restrictedSumset hx hy hne
    rcases mergeUniq_mem hz' with h | h
    · rcases List.mem_append.mp h with h | h
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
          exact addS _ _ (hB _ (by simp)) (hB _ (by simp)) (by omega)
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
          exact addS _ _ (hB _ (by simp)) (hB _ (by simp)) (by omega)
    · rcases mergeUniq_mem h with h | h <;> rcases mergeUniq_mem h with h | h
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
          exact addS _ _ (hB _ (by simp)) (hB _ (by simp)) (by omega)
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
          exact addS _ _ (hB _ (by simp)) (hB _ (by simp)) (by omega)
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
          exact addS _ _ (hB _ (by simp)) (hB _ (by simp)) (by omega)
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl|rfl|rfl|rfl|rfl|rfl <;>
          exact addS _ _ (hB _ (by simp)) (hB _ (by simp)) (by omega)
  · simp at hz'

private def extend (r : List ℕ × ℕ) : List (List ℕ × ℕ) :=
  ((((r.1.tail.flatMap fun x => (r.1.tail.filter fun y => x < y).map fun y => x + y).eraseDups).filter
    (fun z => r.1.getLast! < z ∧ z + (12 - r.1.length - 1) ≤ r.2)).map fun z => (r.1 ++ [z], r.2))

private def rootsOf (x : ℕ) : List (List ℕ × ℕ) :=
  (List.range' (x + 1) (51 - x)).flatMap fun y =>
    if 0 < x ∧ Nat.gcd x y = 1 ∧ (x, y) ≠ (1, 2) ∧ (x, y) ≠ (1, 3) ∧ (x, y) ≠ (2, 3) then
      ([([0,x,y,x+y,2*x+y], min 60 (max (y + 14) (x + y + 12))),
        ([0,x,y,x+y,x+2*y], min 60 (y + 14))].filter
        fun r => 22 ≤ r.2 ∧ r.1.getLast! + 7 ≤ r.2)
    else []

private def roots : List (List ℕ × ℕ) :=
  [([0,1,2,3,4],233),([0,1,2,3,5],233),([0,1,3,4,5],233),([0,2,3,5,7,8,9],233)] ++
  ((List.range 6).flatMap rootsOf)

private def P : List (List ℕ × ℕ) :=
  [([0,1,2,3,4,5,6],233),([0,1,2,3,4,5,7],233),([0,1,2,3,4,5,8],233),([0,1,2,3,4,5,9],233),([0,1,2,3,4,6,7],233),([0,1,2,3,4,6,8],233),([0,1,2,3,4,6,9],233),([0,1,2,3,4,6,10],233),([0,1,2,3,4,7,8],233),([0,1,2,3,4,7,9],233),([0,1,2,3,4,7,10],233),([0,1,2,3,4,7,11],233),([0,1,2,3,5,6,7],233),([0,1,2,3,5,6,8],233),([0,1,2,3,5,6,9],233),([0,1,2,3,5,6,11],233),([0,1,2,3,5,7,8],233),([0,1,2,3,5,7,9],233),([0,1,2,3,5,7,10],233),([0,1,2,3,5,7,12],233),([0,1,2,3,5,8,9],233),([0,1,2,3,5,8,10],233),([0,1,2,3,5,8,11],233),([0,1,2,3,5,8,13],233),([0,1,3,4,5,6,7],233),([0,1,3,4,5,6,8],233),([0,1,3,4,5,6,9],233),([0,1,3,4,5,6,10],233),([0,1,3,4,5,6,11],233),([0,1,3,4,5,7,8],233),([0,1,3,4,5,7,9],233),([0,1,3,4,5,7,10],233),([0,1,3,4,5,7,11],233),([0,1,3,4,5,7,12],233),([0,1,3,4,5,8,9],233),([0,1,3,4,5,8,11],233),([0,1,3,4,5,8,12],233),([0,1,3,4,5,8,13],233),([0,1,3,4,5,9,10],233),([0,1,3,4,5,9,12],233),([0,1,3,4,5,9,13],233),([0,1,3,4,5,9,14],233),([0,1,8,9,10,11,12],22),([0,1,8,9,10,11,17],22)]
  ++ (List.range 43).map (fun k => ([0,1,k+9,k+10,k+11,k+12,k+13],min 60 (k+23)))
  ++ [([0,2,3,5,7,8,9],233)]
  ++ (List.range 20).map (fun k => ([0,2,2*k+9,2*k+11,2*k+13,2*k+15,2*k+17],min 60 (2*k+23)))
  ++ [([0,3,7,10,13,16,17],22)]

private lemma P_len : P.length = 109 := by decide +kernel

private def prefixCheck (r : List ℕ × ℕ) : Bool :=
  (if r.1.length = 7 then [r] else (extend r).flatMap extend).all fun p =>
    P.any fun q => decide (p.1 = q.1 ∧ p.2 ≤ q.2)

private lemma prefix_special :
    ([([0,1,2,3,4],233),([0,1,2,3,5],233),([0,1,3,4,5],233),([0,2,3,5,7,8,9],233)] : List (List ℕ × ℕ)).all prefixCheck = true := by
  decide +kernel

private lemma prefix_gen : ∀ x : Fin 6, (rootsOf x.1).all prefixCheck = true := by
  intro x; fin_cases x <;> decide +kernel

private def checkRow (p : List ℕ × ℕ) (qs : List (List ℕ × ℕ)) : Bool :=
  qs.all fun q =>
    let l := p.1[5]! + q.1[6]!
    if decide (p.1[6]! - p.1[5]! = q.1[6]! - q.1[5]! ∧ 22 ≤ l ∧ l ≤ p.2 ∧ l ≤ q.2) then
      let B := p.1 ++ q.1.reverse.tail.tail.map (l - ·)
      let s := pairsOf B
      isStrict B && decide (29 ≤ s.length) && isStrict s
    else true

private def checkAt (k : ℕ) : Bool :=
  match P.drop k with
  | [] => true
  | p :: ps => checkRow p (p :: ps)

private theorem ok0 : ∀ i : Fin 14, checkAt (8 * i.1 + 0) = true := by intro i; fin_cases i <;> decide +kernel
private theorem ok1 : ∀ i : Fin 14, checkAt (8 * i.1 + 1) = true := by intro i; fin_cases i <;> decide +kernel
private theorem ok2 : ∀ i : Fin 14, checkAt (8 * i.1 + 2) = true := by intro i; fin_cases i <;> decide +kernel
private theorem ok3 : ∀ i : Fin 14, checkAt (8 * i.1 + 3) = true := by intro i; fin_cases i <;> decide +kernel
private theorem ok4 : ∀ i : Fin 14, checkAt (8 * i.1 + 4) = true := by intro i; fin_cases i <;> decide +kernel
private theorem ok5 : ∀ i : Fin 14, checkAt (8 * i.1 + 5) = true := by intro i; fin_cases i <;> decide +kernel
private theorem ok6 : ∀ i : Fin 14, checkAt (8 * i.1 + 6) = true := by intro i; fin_cases i <;> decide +kernel
private theorem ok7 : ∀ i : Fin 14, checkAt (8 * i.1 + 7) = true := by intro i; fin_cases i <;> decide +kernel

private lemma checkAt_ok (k : ℕ) (hk : k < 109) : checkAt k = true := by
  have hq : k / 8 < 14 := by omega
  have hr : k % 8 < 8 := by omega
  have heq : 8 * (k / 8) + k % 8 = k := by omega
  rw [← heq]
  interval_cases r : k % 8
  · exact ok0 ⟨k / 8, hq⟩
  · exact ok1 ⟨k / 8, hq⟩
  · exact ok2 ⟨k / 8, hq⟩
  · exact ok3 ⟨k / 8, hq⟩
  · exact ok4 ⟨k / 8, hq⟩
  · exact ok5 ⟨k / 8, hq⟩
  · exact ok6 ⟨k / 8, hq⟩
  · exact ok7 ⟨k / 8, hq⟩

private lemma checkPair_sound (p q : List ℕ × ℕ) (l : ℕ) (hp : p ∈ P) (hq : q ∈ P)
    (hgap : p.1[6]! - p.1[5]! = q.1[6]! - q.1[5]!)
    (hl1 : p.1[5]! + q.1[6]! = l) (hl2 : q.1[5]! + p.1[6]! = l)
    (hl : 22 ≤ l) (hp2 : l ≤ p.2) (hq2 : l ≤ q.2) :
    (let B := p.1 ++ q.1.reverse.tail.tail.map (l - ·)
     isStrict B = true ∧ 29 ≤ (pairsOf B).length ∧ isStrict (pairsOf B) = true) ∨
    (let B := q.1 ++ p.1.reverse.tail.tail.map (l - ·)
     isStrict B = true ∧ 29 ≤ (pairsOf B).length ∧ isStrict (pairsOf B) = true) := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
  have step : ∀ (a b : ℕ) (ha : a < P.length) (hb : b < P.length), a ≤ b →
      let x := P[a]; let y := P[b]
      x.1[6]! - x.1[5]! = y.1[6]! - y.1[5]! →
      x.1[5]! + y.1[6]! = l → 22 ≤ l → l ≤ x.2 → l ≤ y.2 →
      let B := x.1 ++ y.1.reverse.tail.tail.map (l - ·)
      isStrict B = true ∧ 29 ≤ (pairsOf B).length ∧ isStrict (pairsOf B) = true := by
    intro a b ha hb hab x y hg hxy hl hx hy
    have hck : checkAt a = true := checkAt_ok a (P_len ▸ ha)
    have hdrop : P.drop a = P[a] :: P.drop (a + 1) := List.drop_eq_getElem_cons ha
    have hmem : P[b] ∈ P.drop a := by
      rw [List.mem_iff_getElem]
      refine ⟨b - a, by simp; omega, ?_⟩
      simp [show a + (b - a) = b by omega]
    rw [checkAt, hdrop] at hck
    rw [hdrop] at hmem
    have hr := List.all_eq_true.mp hck P[b] hmem
    dsimp only at hr
    rw [show P[a].1[5]! + P[b].1[6]! = l from hxy] at hr
    simpa only [x, y, hg, hl, hx, hy, and_self, decide_true, ite_true, Bool.and_eq_true,
      decide_eq_true_eq, and_assoc] using hr
  rcases Nat.le_total i j with hij | hji
  · exact Or.inl (step i j hi hj hij hgap hl1 hl hp2 hq2)
  · exact Or.inr (step j i hj hi hji hgap.symm hl2 hl hq2 hp2)

private lemma seven_union (a : ℕ → ℕ) (l : ℕ) (hb : ∀ i < 12, a i ≤ l) :
    (Finset.range 12).image a =
      ((List.range 7).map a).toFinset ∪
      (((List.range 7).map (fun i => l - a (11 - i))).toFinset.image (l - ·)) := by
  ext z
  simp only [Finset.mem_image, Finset.mem_range, Finset.mem_union, List.mem_toFinset,
    List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    by_cases hi7 : i < 7
    · exact Or.inl ⟨i, hi7, rfl⟩
    · exact Or.inr ⟨l - a i, ⟨11 - i, by omega, by rw [show 11 - (11 - i) = i by omega]⟩,
        Nat.sub_sub_self (hb i hi)⟩
  · rintro (⟨i, hi, rfl⟩ | ⟨w, ⟨i, hi, rfl⟩, rfl⟩)
    · exact ⟨i, by omega, rfl⟩
    · exact ⟨11 - i, by omega, (Nat.sub_sub_self (hb (11 - i) (by omega))).symm⟩

private lemma index_spacing (a : ℕ → ℕ) (hs : ∀ i j, i < j → j < 12 → a i < a j)
    (i j : ℕ) (hij : i ≤ j) (hj : j < 12) : a i + (j - i) ≤ a j := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    have := ih (by omega)
    have := hs j (j + 1) (by omega) hj
    omega

private lemma generation_prefix_mem (a : ℕ → ℕ) (m : ℕ)
    (hs : ∀ i j, i < j → j < 12 → a i < a j) (hm : m < 12)
    (hg : ∃ p q, 0 < p ∧ p < q ∧ q < m ∧ a m = a p + a q) :
    a m ∈ (((List.range m).map a).tail.flatMap fun x =>
      (((List.range m).map a).tail.filter fun y => x < y).map fun y => x + y) := by
  obtain ⟨p, q, hp, hpq, hq, he⟩ := hg
  have memTail : ∀ k, 0 < k → k < m → a k ∈ ((List.range m).map a).tail := fun k hk1 hk2 => by
    simp only [← List.map_tail, List.tail_range, List.mem_map, List.mem_range']
    exact ⟨k, ⟨k - 1, by omega, by omega⟩, rfl⟩
  exact List.mem_flatMap.mpr ⟨a p, memTail p hp (by omega),
    List.mem_map.mpr ⟨a q, List.mem_filter.mpr ⟨memTail q (by omega) hq,
      by simpa using hs p q hpq (by omega)⟩, he.symm⟩⟩

private lemma five_to_seven (a : ℕ → ℕ) (b : ℕ)
    (hs : ∀ i j, i < j → j < 12 → a i < a j) (hb : a 11 ≤ b)
    (hg : ∀ s, 3 ≤ s → s < 12 → ∃ p q, 0 < p ∧ p < q ∧ q < s ∧ a s = a p + a q) :
    ((List.range 7).map a, b) ∈ (extend ((List.range 5).map a, b)).flatMap extend := by
  have h5 := index_spacing a hs 5 11 (by omega) (by omega)
  have h6 := index_spacing a hs 6 11 (by omega) (by omega)
  refine List.mem_flatMap.mpr ⟨((List.range 6).map a, b), ?_, ?_⟩
  · refine List.mem_map.mpr ⟨a 5, List.mem_filter.mpr ⟨List.mem_eraseDups.mpr
      (generation_prefix_mem a 5 hs (by omega) (hg 5 (by omega) (by omega))), ?_⟩, rfl⟩
    change decide (a 4 < a 5 ∧ a 5 + (12 - 5 - 1) ≤ b) = true
    exact decide_eq_true ⟨hs 4 5 (by omega) (by omega), by omega⟩
  · refine List.mem_map.mpr ⟨a 6, List.mem_filter.mpr ⟨List.mem_eraseDups.mpr
      (generation_prefix_mem a 6 hs (by omega) (hg 6 (by omega) (by omega))), ?_⟩, rfl⟩
    change decide (a 5 < a 6 ∧ a 6 + (12 - 6 - 1) ≤ b) = true
    exact decide_eq_true ⟨hs 5 6 (by omega) (by omega), by omega⟩

private lemma prefix_of_residual (a : ℕ → ℕ)
    (h0 : a 0 = 0) (hs : ∀ i j, i < j → j < 12 → a i < a j)
    (hgen : ∀ s, 3 ≤ s → s < 12 → ∃ p q, 0 < p ∧ p < q ∧ q < s ∧ a s = a p + a q)
    (hcop : Nat.gcd (a 1) (a 2) = 1) (h3 : a 3 = a 1 + a 2)
    (h4 : a 4 = 2 * a 1 + a 2 ∨ a 4 = a 1 + 2 * a 2)
    (hshortA : a 4 = a 1 + 2 * a 2 → (a 1 ≠ 1 ∨ a 2 ≠ 2) → a 11 - a 2 ≤ 14)
    (hshortB : a 4 = 2 * a 1 + a 2 → (a 1 ≠ 1 ∨ a 2 ≠ 2) → (a 1 ≠ 1 ∨ a 2 ≠ 3) →
      (a 1 = 2 ∧ a 2 = 3 ∧ a 5 = 8 ∧ a 6 = 9) ∨ a 11 - a 2 ≤ 14 ∨ a 11 - a 1 - a 2 ≤ 12)
    (hl : 22 ≤ a 11) (hdiam : a 11 ≤ 233)
    (hnonspecial : (a 1, a 2) ≠ (1, 2) → (a 1, a 2) ≠ (1, 3) → (a 1, a 2) ≠ (2, 3) → a 11 ≤ 60) :
    ∃ b, ((List.range 7).map a, b) ∈ P ∧ a 11 ≤ b := by
  have cover : ∀ r ∈ roots, ∀ p ∈ (if r.1.length = 7 then [r] else (extend r).flatMap extend),
      ∃ q ∈ P, p.1 = q.1 ∧ p.2 ≤ q.2 := fun r hr p hp => by
    have hgood : prefixCheck r = true := by
      rcases List.mem_append.mp hr with h | h
      · exact List.all_eq_true.mp prefix_special r h
      · obtain ⟨x, hx, hrx⟩ := List.mem_flatMap.mp h
        exact List.all_eq_true.mp (prefix_gen ⟨x, List.mem_range.mp hx⟩) r hrx
    have h1 := List.all_eq_true.mp hgood p hp
    simpa only [List.any_eq_true, decide_eq_true_eq] using h1
  have five (b : ℕ) (hr : ((List.range 5).map a, b) ∈ roots) (hb : a 11 ≤ b) :
      ∃ c, ((List.range 7).map a, c) ∈ P ∧ a 11 ≤ c := by
    obtain ⟨q, hq, he, hbq⟩ := cover _ hr _ (five_to_seven a b hs hb hgen)
    have he' : ((List.range 7).map a, q.2) = q := Prod.ext he rfl
    exact ⟨q.2, he' ▸ hq, hb.trans hbq⟩
  have hx : 0 < a 1 := by have := hs 0 1 (by omega) (by omega); omega
  have hxy := hs 1 2 (by omega) (by omega)
  have fit := index_spacing a hs 4 11 (by omega) (by omega)
  by_cases hn12 : (a 1, a 2) = (1, 2)
  · have hseed := Prod.mk.inj hn12
    rcases h4 with h4 | h4 <;>
    · apply five 233 _ hdiam
      exact List.mem_append_left _ (by simp [List.range, List.range.loop, h0, hseed.1, hseed.2, h3, h4])
  by_cases hn13 : (a 1, a 2) = (1, 3)
  · have hseed := Prod.mk.inj hn13
    have h4' : a 4 = 5 := by
      rcases h4 with h | h
      · omega
      · have := hshortA h (by omega); omega
    apply five 233 _ hdiam
    exact List.mem_append_left _ (by simp [List.range, List.range.loop, h0, hseed.1, hseed.2, h3, h4'])
  by_cases hn23 : (a 1, a 2) = (2, 3)
  · have hseed := Prod.mk.inj hn23
    have h4' : a 4 = 7 := by
      rcases h4 with h | h
      · omega
      · have := hshortA h (by omega); omega
    have hh := hshortB (by omega) (by omega) (by omega)
    have h5 : a 5 = 8 := by omega
    have h6 : a 6 = 9 := by omega
    have he : (List.range 7).map a = [0, 2, 3, 5, 7, 8, 9] := by
      simp [List.range, List.range.loop, h0, hseed.1, hseed.2, h3, h4', h5, h6]
    obtain ⟨q, hq, heq, hbq⟩ := cover ([0, 2, 3, 5, 7, 8, 9], 233)
      (List.mem_append_left _ (by simp)) ([0, 2, 3, 5, 7, 8, 9], 233) (by simp)
    have he' : ((List.range 7).map a, q.2) = q := Prod.ext (he.trans heq) rfl
    exact ⟨q.2, he' ▸ hq, hdiam.trans hbq⟩
  have hn12' : a 1 ≠ 1 ∨ a 2 ≠ 2 := by by_contra h; push Not at h; exact hn12 (Prod.ext h.1 h.2)
  have hn13' : a 1 ≠ 1 ∨ a 2 ≠ 3 := by by_contra h; push Not at h; exact hn13 (Prod.ext h.1 h.2)
  have hcap := hnonspecial hn12 hn13 hn23
  have generic (b z : ℕ) (hz : a 4 = z) (hb : a 11 ≤ b) (hx6 : a 1 < 6) (hy52 : a 2 < 52)
      (hr : ([0, a 1, a 2, a 1 + a 2, z], b) ∈
        [([0, a 1, a 2, a 1 + a 2, 2 * a 1 + a 2], min 60 (max (a 2 + 14) (a 1 + a 2 + 12))),
         ([0, a 1, a 2, a 1 + a 2, a 1 + 2 * a 2], min 60 (a 2 + 14))]) :
      ∃ c, ((List.range 7).map a, c) ∈ P ∧ a 11 ≤ c := by
    apply five b _ hb
    rw [show (List.range 5).map a = [0, a 1, a 2, a 1 + a 2, z] by simp [List.range, List.range.loop, h0, h3, hz]]
    refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨a 1, List.mem_range.mpr hx6,
      List.mem_flatMap.mpr ⟨a 2, List.mem_range'.mpr ⟨a 2 - (a 1 + 1), by omega, by omega⟩, ?_⟩⟩)
    rw [if_pos ⟨hx, hcop, hn12, hn13, hn23⟩]
    refine List.mem_filter.mpr ⟨hr, ?_⟩
    change decide (22 ≤ b ∧ z + 7 ≤ b) = true
    exact decide_eq_true ⟨by omega, by omega⟩
  rcases h4 with h4 | h4
  · have hh := hshortB h4 hn12' hn13'
    have hc : a 11 - a 2 ≤ 14 ∨ a 11 - a 1 - a 2 ≤ 12 := by
      rcases hh with hh | hh
      · exact False.elim (hn23 (Prod.ext hh.1 hh.2.1))
      · exact hh
    exact generic (min 60 (max (a 2 + 14) (a 1 + a 2 + 12))) (2 * a 1 + a 2) h4 (by omega) (by omega) (by omega) (by simp)
  · have hh := hshortA h4 hn12'
    exact generic (min 60 (a 2 + 14)) (a 1 + 2 * a 2) h4 (by omega) (by omega) (by omega) (by simp)

private lemma card_restrictedSumset_image_sub_le (S : Finset ℕ) (l : ℕ) (hS : ∀ x ∈ S, x ≤ l) :
    (restrictedSumset (S.image (l - ·))).card ≤ (restrictedSumset S).card := by
  have hle : ∀ z ∈ restrictedSumset (S.image (l - ·)), 2 * l - z ∈ restrictedSumset S ∧ z ≤ 2 * l := by
    intro z hz
    simp only [restrictedSumset, Finset.mem_image, Finset.mem_filter, Finset.mem_product] at hz
    rcases hz with ⟨⟨x, y⟩, ⟨⟨⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩⟩, hne⟩, rfl⟩
    have hu' := hS u hu; have hv' := hS v hv
    refine ⟨?_, by omega⟩
    rw [show 2 * l - (l - u + (l - v)) = u + v by omega]
    exact OMA.R_arxiv_2402_01471_R2.add_mem_restrictedSumset hu hv (fun h => hne (by rw [h]))
  apply Finset.card_le_card_of_injOn (2 * l - ·) (fun z hz => (hle z hz).1)
  intro x hx y hy hxy
  dsimp only at hxy
  have := (hle x hx).2; have := (hle y hy).2; omega

private lemma card_restrictedSumset_rev_le (a : ℕ → ℕ) (l : ℕ) (hb : ∀ i < 12, a i ≤ l) :
    (restrictedSumset ((Finset.range 12).image (fun i => l - a (11 - i)))).card ≤
    (restrictedSumset ((Finset.range 12).image a)).card := by
  have himg : (Finset.range 12).image (fun i => l - a (11 - i)) =
      ((Finset.range 12).image a).image (l - ·) := by
    ext z; simp only [Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨a (11 - i), ⟨11 - i, by omega, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩; exact ⟨11 - i, by omega, by rw [show 11 - (11 - i) = i by omega]⟩
  rw [himg]
  exact card_restrictedSumset_image_sub_le _ l fun x hx => by
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    exact hb i (Finset.mem_range.mp hi)

theorem proved :
∀ (a : ℕ → ℕ), 2*12-2 ≤ a (12-1) →
  (∀ (b : ℕ → ℕ), (b = a ∨ b = (fun i => a (12-1)-a (12-1-i))) →
    b 0=0 ∧ (∀ i j, i<j → j<12 → b i<b j) ∧
    (∀ s, 3 ≤ s → s<12 → ∃ p q, 0<p ∧ p<q ∧ q<s ∧ b s=b p+b q) ∧
    Nat.gcd (b 1) (b 2)=1 ∧ b 3=b 1+b 2 ∧
    (b 4=2*b 1+b 2 ∨ b 4=b 1+2*b 2) ∧
    (b 4=b 1+2*b 2 → (b 1 ≠ 1 ∨ b 2 ≠ 2) → b (12-1)-b 2 ≤ 2*12-10) ∧
    (b 4=2*b 1+b 2 → (b 1 ≠ 1 ∨ b 2 ≠ 2) → (b 1 ≠ 1 ∨ b 2 ≠ 3) →
      (b 1=2 ∧ b 2=3 ∧ b 5=8 ∧ b 6=9) ∨
      b (12-1)-b 2 ≤ 2*12-10 ∨ b (12-1)-b 1-b 2 ≤ 2*12-12) ∧
    b (12-1) ≤ 233 ∧
    ((b 1,b 2) ≠ (1,2) → (b 1,b 2) ≠ (1,3) → (b 1,b 2) ≠ (2,3) → b (12-1) ≤ 60)) →
  3*12-7 ≤ (OMA.S_arxiv_2402_01471.restrictedSumset ((Finset.range 12).image a)).card := by
  intro a hl hall
  change 22 ≤ a 11 at hl
  let l := a 11
  let r := fun i : ℕ => l - a (11 - i)
  obtain ⟨h0, hs, hgen, hcop, h3, h4, hshortA, hshortB, hdiam, hcap⟩ := hall a (Or.inl rfl)
  obtain ⟨hr0, hrs, hrgen, hrcop, hr3, hr4, hrA, hrB, hrdiam, hrcap⟩ := hall r (Or.inr rfl)
  have hrl : r 11 = l := by simp [r, h0]
  obtain ⟨bp, hp, hbp⟩ := prefix_of_residual a h0 hs hgen hcop h3 h4 hshortA hshortB hl hdiam hcap
  obtain ⟨bq, hq, hbq⟩ := prefix_of_residual r hr0 hrs hrgen hrcop hr3 hr4 hrA hrB (hrl.symm ▸ hl) hrdiam hrcap
  rw [hrl] at hbq
  have hb : ∀ i < 12, a i ≤ l := fun i hi => by
    by_cases he : i = 11
    · rw [he]
    · exact Nat.le_of_lt (hs i 11 (by omega) (by omega))
  have hrb : ∀ i < 12, r i ≤ l := fun i _ => Nat.sub_le _ _
  have h5l := hb 5 (by omega)
  have h6l := hb 6 (by omega)
  have h56 := hs 5 6 (by omega) (by omega)
  have hsum1 : ((List.range 7).map a)[5]! + ((List.range 7).map r)[6]! = l := by
    dsimp only [List.range, List.range.loop, List.map]
    norm_num only [List.getElem!_cons_succ, List.getElem!_cons_zero]
    dsimp only [r]; rw [show (11 : ℕ) - 6 = 5 from rfl]; omega
  have hsum2 : ((List.range 7).map r)[5]! + ((List.range 7).map a)[6]! = l := by
    dsimp only [List.range, List.range.loop, List.map]
    norm_num only [List.getElem!_cons_succ, List.getElem!_cons_zero]
    dsimp only [r]; rw [show (11 : ℕ) - 5 = 6 from rfl]; omega
  have hgap : ((List.range 7).map a)[6]! - ((List.range 7).map a)[5]! =
      ((List.range 7).map r)[6]! - ((List.range 7).map r)[5]! := by
    dsimp only [List.range, List.range.loop, List.map]
    norm_num only [List.getElem!_cons_succ, List.getElem!_cons_zero]
    dsimp only [r]; rw [show (11 : ℕ) - 5 = 6 from rfl, show (11 : ℕ) - 6 = 5 from rfl]; omega
  have hpair := checkPair_sound _ _ l hp hq hgap hsum1 hsum2 hl hbp hbq
  have hbound : ∀ (p q : List ℕ),
      let B := p ++ q.reverse.tail.tail.map (l - ·)
      isStrict B = true ∧ 29 ≤ (pairsOf B).length ∧ isStrict (pairsOf B) = true →
      29 ≤ (restrictedSumset (p.toFinset ∪ q.toFinset.image (l - ·))).card := fun p q h =>
    h.2.1.trans (pairsOf_card _ _ (fun x hx => by
      simp only [List.mem_append, List.mem_map, Finset.mem_union, List.mem_toFinset, Finset.mem_image] at hx ⊢
      rcases hx with hx | ⟨y, hy, rfl⟩
      · exact Or.inl hx
      · exact Or.inr ⟨y, List.mem_reverse.mp (List.mem_of_mem_tail (List.mem_of_mem_tail hy)), rfl⟩) h.1 h.2.2)
  rcases hpair with h1 | h2
  · rw [seven_union a l hb]; exact hbound _ _ h1
  · refine (hbound _ _ h2).trans ?_
    have hrr : (List.range 7).map (fun i => l - r (11 - i)) = (List.range 7).map a :=
      List.map_congr_left fun i hi => by
        have hi' := List.mem_range.mp hi
        dsimp only [r]; rw [show 11 - (11 - i) = i by omega]; exact Nat.sub_sub_self (hb i (by omega))
    rw [← hrr, ← seven_union r l hrb]
    exact card_restrictedSumset_rev_le a l hb

end C1

theorem OMA.solution : OMA.R_arxiv_2402_01471_R2_H4_R1_H3_R1.H1 := C1.proved
