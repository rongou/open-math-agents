import OMAReductions.R_oeis_a227456_R1

/-- Each entry specifies where to insert the new vertex into the preceding cycle.
The rows with explicit seed cycles do not use their insertion entries. -/
private def insertionIndex : Array ℕ := #[
  0, 0, 1, 1, 3, 4, 2, 4, 4, 2, 8, 7, 1, 0, 6, 1, 12, 6, 3, 8,
  7, 1, 17, 18, 6, 22, 14, 1, 14, 13, 9, 12, 15, 1, 16, 34, 8, 19, 16, 11,
  0, 16, 3, 21, 29, 1, 34, 32, 2, 25, 19, 10, 23, 19, 8, 38, 30, 4, 27, 25,
  8, 52, 21, 3, 25, 27, 14, 26, 54, 8, 51, 24, 7, 27, 31, 12, 38, 28, 16, 43,
  28, 14, 44, 30, 10, 31, 29, 2, 34, 37, 1, 38, 41, 5, 49, 59, 1, 37, 44, 16,
  35, 38, 9, 42, 35, 1, 72, 43, 26, 41, 90, 2, 48, 49, 11, 46, 48, 13, 63, 40,
  2
]

private def cycle : ℕ → List ℕ
  | 0 => []
  | n + 1 =>
    if n + 1 = 1 then [0, 1]
    else
    if n + 1 = 13 then [0, 12, 3, 9, 6, 2, 7, 8, 13, 11, 4, 10, 5, 1]
    else
    if n + 1 = 40 then [0, 3, 33, 24, 36, 30, 18, 6, 9, 39, 15, 21, 27, 12, 38, 16, 37, 11, 40, 23, 34, 5, 8, 28, 14, 26, 35, 22, 13, 19, 17, 4, 10, 25, 20, 2, 7, 29, 32, 31, 1]
    else
      (cycle n).insertIdx insertionIndex[n + 1]! (n + 1)

private def CheckedCycle (n : ℕ) (xs : List ℕ) : Prop :=
  xs.length = n + 1 ∧ xs.Nodup ∧
    (∀ i : Fin (n + 1), xs[i.val]! < n + 1) ∧
    xs[0]! = 0 ∧ xs[n]! = 1 ∧
    ∀ i : Fin (n + 1), (4 * (xs[i.val]! ^ 2 + xs[(i + 1).val]!) - 1).Prime

/-- In-range distinct list entries give a bijection on the vertices of the cycle. -/
private theorem cycleOfList {n : ℕ} (hn : 0 < n) (xs : List ℕ) (h : CheckedCycle n xs) :
    ∃ s : Equiv.Perm (Fin (n + 1)), s 0 = 0 ∧ s (Fin.last n) = 1 ∧
      ∀ k : Fin (n + 1), (4 * ((s k).val ^ 2 + (s (k + 1)).val) - 1).Prime := by
  obtain ⟨hlen, hnodup, hinRange, hzero, hlast, hprime⟩ := h
  let f : Fin (n + 1) → Fin (n + 1) := fun i => ⟨xs[i.val]!, hinRange i⟩
  have hf : Function.Injective f := by
    intro i j hij
    have hi : i.val < xs.length := by rw [hlen]; exact i.isLt
    have hj : j.val < xs.length := by rw [hlen]; exact j.isLt
    have hval : xs[i.val]! = xs[j.val]! := congrArg Fin.val hij
    rw [getElem!_pos xs _ hi, getElem!_pos xs _ hj] at hval
    exact Fin.ext (hnodup.getElem_inj_iff.mp hval)
  let s := Equiv.ofBijective f ⟨hf, Finite.surjective_of_injective hf⟩
  refine ⟨s, Fin.ext ?_, Fin.ext ?_, hprime⟩
  · simpa [s, f] using hzero
  · simpa [s, f, Fin.val_one, Nat.mod_eq_of_lt (show 1 < n + 1 by omega)] using hlast

private def PrimeEdge (u v : ℕ) : Prop := (4 * (u ^ 2 + v) - 1).Prime

private def PrimePath (n : ℕ) (xs : List ℕ) : Prop :=
  xs.length = n + 1 ∧ xs.Nodup ∧ xs.head? = some 0 ∧ xs.getLast? = some 1 ∧
    xs.all (fun x => decide (x ≤ n)) = true ∧ xs.IsChain PrimeEdge

/-- Replacing one edge by two edges through the new largest vertex extends the path. -/
private theorem insertVertex (n : ℕ) (before : List ℕ) (u v : ℕ) (after : List ℕ)
    (old : PrimePath n (before ++ u :: v :: after))
    (enter : PrimeEdge u (n + 1)) (leave : PrimeEdge (n + 1) v) :
    PrimePath (n + 1) (before ++ u :: (n + 1) :: v :: after) := by
  rcases old with ⟨hlen, hnd, hfirst, hlast, hbound, hchain⟩
  have perm : (before ++ u :: (n + 1) :: v :: after).Perm
      ((n + 1) :: (before ++ u :: v :: after)) := by
    simpa only [List.append_assoc, List.singleton_append] using
      (List.perm_middle (a := n + 1) (l₁ := before ++ [u]) (l₂ := v :: after))
  have small (a : ℕ) (ha : a ∈ before ++ u :: v :: after) : a ≤ n :=
    of_decide_eq_true (List.all_eq_true.1 hbound a ha)
  have newAbsent : n + 1 ∉ before ++ u :: v :: after := by
    intro h
    exact (Nat.not_succ_le_self n) (small _ h)
  refine ⟨?_, perm.symm.nodup (List.nodup_cons.2 ⟨newAbsent, hnd⟩), ?_, ?_, ?_, ?_⟩
  · simp only [List.length_append, List.length_cons] at hlen ⊢
    omega
  · cases before <;> simpa using hfirst
  · simpa using hlast
  · apply List.all_eq_true.2
    intro a ha
    rcases List.mem_cons.1 (perm.mem_iff.1 ha) with rfl | ha
    · exact decide_eq_true le_rfl
    · exact decide_eq_true ((small _ ha).trans (Nat.le_succ _))
  · have oldParts := List.isChain_append_cons_cons.1 hchain
    exact List.isChain_append_cons_cons.2 ⟨oldParts.1, enter,
      List.isChain_cons_cons.2 ⟨leave, oldParts.2.2⟩⟩

private theorem checkedOfPath {n : ℕ} (xs : List ℕ) (h : PrimePath n xs) :
    CheckedCycle n xs := by
  rcases h with ⟨hlen, hnd, hfirst, hlast, hbound, hchain⟩
  have forwardFirst : xs[0]! = 0 := by
    cases xs with
    | nil => simp at hfirst
    | cons a xs => simpa using hfirst
  have forwardLast : xs[n]! = 1 := by
    have hne : xs ≠ [] := by
      intro he
      simp [he] at hlen
    have hlast' : xs.getLast hne = 1 := Option.some.inj
      ((List.getLast?_eq_some_getLast hne).symm.trans hlast)
    have hpos : xs.length - 1 < xs.length := by omega
    have hvalue : xs[xs.length - 1]! = 1 := by
      rw [getElem!_pos xs _ hpos, ← List.getLast_eq_getElem hne]
      exact hlast'
    simpa only [hlen, Nat.add_sub_cancel] using hvalue
  refine ⟨hlen, hnd, ?_, forwardFirst, forwardLast, ?_⟩
  · intro i
    have hi : i.val < xs.length := by rw [hlen]; exact i.isLt
    rw [getElem!_pos xs _ hi]
    exact Nat.lt_succ_of_le (of_decide_eq_true (List.all_eq_true.1 hbound _ (List.getElem_mem hi)))
  · intro i
    by_cases he : i = Fin.last n
    · subst i
      simp only [Fin.last_add_one, Fin.val_zero, Fin.val_last, forwardFirst, forwardLast]
      decide
    · have hlt := lt_of_le_of_ne (Fin.le_last i) he
      have hnext : i.val + 1 < xs.length := by
        change i.val < n at hlt
        omega
      have hcur : i.val < xs.length := by omega
      rw [Fin.val_add_one_of_lt hlt, getElem!_pos xs _ hcur, getElem!_pos xs _ hnext]
      exact List.isChain_iff_getElem.1 hchain i.val hnext

set_option maxRecDepth 8192 in
private theorem certified1 : PrimePath 1 (cycle 1) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
  norm_num [cycle, List.isChain_cons_cons, PrimeEdge]

set_option maxRecDepth 8192 in
private theorem certified2 : PrimePath 2 (cycle 2) := by
  exact insertVertex 1 ((cycle 1).take 0) 0 1
    ((cycle 1).drop 2) certified1 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified3 : PrimePath 3 (cycle 3) := by
  exact insertVertex 2 ((cycle 2).take 0) 0 2
    ((cycle 2).drop 2) certified2 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified4 : PrimePath 4 (cycle 4) := by
  exact insertVertex 3 ((cycle 3).take 2) 2 1
    ((cycle 3).drop 4) certified3 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified5 : PrimePath 5 (cycle 5) := by
  exact insertVertex 4 ((cycle 4).take 3) 4 1
    ((cycle 4).drop 5) certified4 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified6 : PrimePath 6 (cycle 6) := by
  exact insertVertex 5 ((cycle 5).take 1) 3 2
    ((cycle 5).drop 3) certified5 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified7 : PrimePath 7 (cycle 7) := by
  exact insertVertex 6 ((cycle 6).take 3) 2 4
    ((cycle 6).drop 5) certified6 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified8 : PrimePath 8 (cycle 8) := by
  exact insertVertex 7 ((cycle 7).take 3) 2 7
    ((cycle 7).drop 5) certified7 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified9 : PrimePath 9 (cycle 9) := by
  exact insertVertex 8 ((cycle 8).take 1) 3 6
    ((cycle 8).drop 3) certified8 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified10 : PrimePath 10 (cycle 10) := by
  exact insertVertex 9 ((cycle 9).take 7) 4 5
    ((cycle 9).drop 9) certified9 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified11 : PrimePath 11 (cycle 11) := by
  exact insertVertex 10 ((cycle 10).take 6) 7 4
    ((cycle 10).drop 8) certified10 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified12 : PrimePath 12 (cycle 12) := by
  exact insertVertex 11 ((cycle 11).take 0) 0 3
    ((cycle 11).drop 2) certified11 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified13 : PrimePath 13 (cycle 13) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
  norm_num [cycle, List.isChain_cons_cons, PrimeEdge]

set_option maxRecDepth 8192 in
private theorem certified14 : PrimePath 14 (cycle 14) := by
  exact insertVertex 13 ((cycle 13).take 5) 2 7
    ((cycle 13).drop 7) certified13 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified15 : PrimePath 15 (cycle 15) := by
  exact insertVertex 14 ((cycle 14).take 0) 0 12
    ((cycle 14).drop 2) certified14 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified16 : PrimePath 16 (cycle 16) := by
  exact insertVertex 15 ((cycle 15).take 11) 11 4
    ((cycle 15).drop 13) certified15 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified17 : PrimePath 17 (cycle 17) := by
  exact insertVertex 16 ((cycle 16).take 5) 6 2
    ((cycle 16).drop 7) certified16 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified18 : PrimePath 18 (cycle 18) := by
  exact insertVertex 17 ((cycle 17).take 2) 12 3
    ((cycle 17).drop 4) certified17 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified19 : PrimePath 19 (cycle 19) := by
  exact insertVertex 18 ((cycle 18).take 7) 17 2
    ((cycle 18).drop 9) certified18 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified20 : PrimePath 20 (cycle 20) := by
  exact insertVertex 19 ((cycle 19).take 6) 6 17
    ((cycle 19).drop 8) certified19 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified21 : PrimePath 21 (cycle 21) := by
  exact insertVertex 20 ((cycle 20).take 0) 0 15
    ((cycle 20).drop 2) certified20 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified22 : PrimePath 22 (cycle 22) := by
  exact insertVertex 21 ((cycle 21).take 16) 11 16
    ((cycle 21).drop 18) certified21 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified23 : PrimePath 23 (cycle 23) := by
  exact insertVertex 22 ((cycle 22).take 17) 22 16
    ((cycle 22).drop 19) certified22 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified24 : PrimePath 24 (cycle 24) := by
  exact insertVertex 23 ((cycle 23).take 5) 3 9
    ((cycle 23).drop 7) certified23 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified25 : PrimePath 25 (cycle 25) := by
  exact insertVertex 24 ((cycle 24).take 21) 4 10
    ((cycle 24).drop 23) certified24 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified26 : PrimePath 26 (cycle 26) := by
  exact insertVertex 25 ((cycle 25).take 13) 14 7
    ((cycle 25).drop 15) certified25 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified27 : PrimePath 27 (cycle 27) := by
  exact insertVertex 26 ((cycle 26).take 0) 0 21
    ((cycle 26).drop 2) certified26 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified28 : PrimePath 28 (cycle 28) := by
  exact insertVertex 27 ((cycle 27).take 13) 2 14
    ((cycle 27).drop 15) certified27 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified29 : PrimePath 29 (cycle 29) := by
  exact insertVertex 28 ((cycle 28).take 12) 19 2
    ((cycle 28).drop 14) certified28 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified30 : PrimePath 30 (cycle 30) := by
  exact insertVertex 29 ((cycle 29).take 8) 9 6
    ((cycle 29).drop 10) certified29 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified31 : PrimePath 31 (cycle 31) := by
  exact insertVertex 30 ((cycle 30).take 11) 20 17
    ((cycle 30).drop 13) certified30 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified32 : PrimePath 32 (cycle 32) := by
  exact insertVertex 31 ((cycle 31).take 14) 19 29
    ((cycle 31).drop 16) certified31 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified33 : PrimePath 33 (cycle 33) := by
  exact insertVertex 32 ((cycle 32).take 0) 0 27
    ((cycle 32).drop 2) certified32 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified34 : PrimePath 34 (cycle 34) := by
  exact insertVertex 33 ((cycle 33).take 15) 19 32
    ((cycle 33).drop 17) certified33 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified35 : PrimePath 35 (cycle 35) := by
  exact insertVertex 34 ((cycle 34).take 33) 5 1
    ((cycle 34).drop 35) certified34 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified36 : PrimePath 36 (cycle 36) := by
  exact insertVertex 35 ((cycle 35).take 7) 3 24
    ((cycle 35).drop 9) certified35 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified37 : PrimePath 37 (cycle 37) := by
  exact insertVertex 36 ((cycle 36).take 18) 32 29
    ((cycle 36).drop 20) certified36 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified38 : PrimePath 38 (cycle 38) := by
  exact insertVertex 37 ((cycle 37).take 15) 17 19
    ((cycle 37).drop 17) certified37 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified39 : PrimePath 39 (cycle 39) := by
  exact insertVertex 38 ((cycle 38).take 10) 9 30
    ((cycle 38).drop 12) certified38 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified40 : PrimePath 40 (cycle 40) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
  norm_num [cycle, List.isChain_cons_cons, PrimeEdge]

set_option maxRecDepth 8192 in
private theorem certified41 : PrimePath 41 (cycle 41) := by
  exact insertVertex 40 ((cycle 40).take 15) 16 37
    ((cycle 40).drop 17) certified40 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified42 : PrimePath 42 (cycle 42) := by
  exact insertVertex 41 ((cycle 41).take 2) 33 24
    ((cycle 41).drop 4) certified41 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified43 : PrimePath 43 (cycle 43) := by
  exact insertVertex 42 ((cycle 42).take 20) 40 23
    ((cycle 42).drop 22) certified42 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified44 : PrimePath 44 (cycle 44) := by
  exact insertVertex 43 ((cycle 43).take 28) 26 35
    ((cycle 43).drop 30) certified43 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified45 : PrimePath 45 (cycle 45) := by
  exact insertVertex 44 ((cycle 44).take 0) 0 3
    ((cycle 44).drop 2) certified44 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified46 : PrimePath 46 (cycle 46) := by
  exact insertVertex 45 ((cycle 45).take 33) 13 19
    ((cycle 45).drop 35) certified45 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified47 : PrimePath 47 (cycle 47) := by
  exact insertVertex 46 ((cycle 46).take 31) 35 22
    ((cycle 46).drop 33) certified46 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified48 : PrimePath 48 (cycle 48) := by
  exact insertVertex 47 ((cycle 47).take 1) 45 3
    ((cycle 47).drop 3) certified47 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified49 : PrimePath 49 (cycle 49) := by
  exact insertVertex 48 ((cycle 48).take 24) 23 34
    ((cycle 48).drop 26) certified48 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified50 : PrimePath 50 (cycle 50) := by
  exact insertVertex 49 ((cycle 49).take 18) 16 41
    ((cycle 49).drop 20) certified49 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified51 : PrimePath 51 (cycle 51) := by
  exact insertVertex 50 ((cycle 50).take 9) 18 6
    ((cycle 50).drop 11) certified50 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified52 : PrimePath 52 (cycle 52) := by
  exact insertVertex 51 ((cycle 51).take 22) 37 11
    ((cycle 51).drop 24) certified51 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified53 : PrimePath 53 (cycle 53) := by
  exact insertVertex 52 ((cycle 52).take 18) 38 16
    ((cycle 52).drop 20) certified52 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified54 : PrimePath 54 (cycle 54) := by
  exact insertVertex 53 ((cycle 53).take 7) 36 30
    ((cycle 53).drop 9) certified53 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified55 : PrimePath 55 (cycle 55) := by
  exact insertVertex 54 ((cycle 54).take 37) 44 35
    ((cycle 54).drop 39) certified54 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified56 : PrimePath 56 (cycle 56) := by
  exact insertVertex 55 ((cycle 55).take 29) 23 49
    ((cycle 55).drop 31) certified55 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified57 : PrimePath 57 (cycle 57) := by
  exact insertVertex 56 ((cycle 56).take 3) 3 33
    ((cycle 56).drop 5) certified56 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified58 : PrimePath 58 (cycle 58) := by
  exact insertVertex 57 ((cycle 57).take 26) 52 11
    ((cycle 57).drop 28) certified57 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified59 : PrimePath 59 (cycle 59) := by
  exact insertVertex 58 ((cycle 58).take 24) 41 37
    ((cycle 58).drop 26) certified58 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified60 : PrimePath 60 (cycle 60) := by
  exact insertVertex 59 ((cycle 59).take 7) 24 36
    ((cycle 59).drop 9) certified59 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified61 : PrimePath 61 (cycle 61) := by
  exact insertVertex 60 ((cycle 60).take 51) 4 10
    ((cycle 60).drop 53) certified60 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified62 : PrimePath 62 (cycle 62) := by
  exact insertVertex 61 ((cycle 61).take 20) 12 38
    ((cycle 61).drop 22) certified61 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified63 : PrimePath 63 (cycle 63) := by
  exact insertVertex 62 ((cycle 62).take 2) 48 3
    ((cycle 62).drop 4) certified62 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified64 : PrimePath 64 (cycle 64) := by
  exact insertVertex 63 ((cycle 63).take 24) 53 16
    ((cycle 63).drop 26) certified63 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified65 : PrimePath 65 (cycle 65) := by
  exact insertVertex 64 ((cycle 64).take 26) 16 50
    ((cycle 64).drop 28) certified64 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified66 : PrimePath 66 (cycle 66) := by
  exact insertVertex 65 ((cycle 65).take 13) 18 51
    ((cycle 65).drop 15) certified65 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified67 : PrimePath 67 (cycle 67) := by
  exact insertVertex 66 ((cycle 66).take 25) 53 64
    ((cycle 66).drop 27) certified66 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified68 : PrimePath 68 (cycle 68) := by
  exact insertVertex 67 ((cycle 67).take 53) 13 46
    ((cycle 67).drop 55) certified67 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified69 : PrimePath 69 (cycle 69) := by
  exact insertVertex 68 ((cycle 68).take 7) 42 24
    ((cycle 68).drop 9) certified68 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified70 : PrimePath 70 (cycle 70) := by
  exact insertVertex 69 ((cycle 69).take 50) 55 35
    ((cycle 69).drop 52) certified69 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified71 : PrimePath 71 (cycle 71) := by
  exact insertVertex 70 ((cycle 70).take 23) 12 62
    ((cycle 70).drop 25) certified70 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified72 : PrimePath 72 (cycle 72) := by
  exact insertVertex 71 ((cycle 71).take 6) 33 42
    ((cycle 71).drop 8) certified71 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified73 : PrimePath 73 (cycle 73) := by
  exact insertVertex 72 ((cycle 72).take 26) 62 38
    ((cycle 72).drop 28) certified72 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified74 : PrimePath 74 (cycle 74) := by
  exact insertVertex 73 ((cycle 73).take 30) 67 64
    ((cycle 73).drop 32) certified73 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified75 : PrimePath 75 (cycle 75) := by
  exact insertVertex 74 ((cycle 74).take 11) 60 36
    ((cycle 74).drop 13) certified74 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified76 : PrimePath 76 (cycle 76) := by
  exact insertVertex 75 ((cycle 75).take 37) 41 59
    ((cycle 75).drop 39) certified75 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified77 : PrimePath 77 (cycle 77) := by
  exact insertVertex 76 ((cycle 76).take 27) 62 73
    ((cycle 76).drop 29) certified76 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified78 : PrimePath 78 (cycle 78) := by
  exact insertVertex 77 ((cycle 77).take 15) 30 18
    ((cycle 77).drop 17) certified77 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified79 : PrimePath 79 (cycle 79) := by
  exact insertVertex 78 ((cycle 78).take 42) 37 52
    ((cycle 78).drop 44) certified78 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified80 : PrimePath 80 (cycle 80) := by
  exact insertVertex 79 ((cycle 79).take 27) 71 62
    ((cycle 79).drop 29) certified79 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified81 : PrimePath 81 (cycle 81) := by
  exact insertVertex 80 ((cycle 80).take 13) 36 54
    ((cycle 80).drop 15) certified80 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified82 : PrimePath 82 (cycle 82) := by
  exact insertVertex 81 ((cycle 81).take 43) 59 37
    ((cycle 81).drop 45) certified81 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified83 : PrimePath 83 (cycle 83) := by
  exact insertVertex 82 ((cycle 82).take 29) 80 62
    ((cycle 82).drop 31) certified82 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified84 : PrimePath 84 (cycle 84) := by
  exact insertVertex 83 ((cycle 83).take 9) 69 24
    ((cycle 83).drop 11) certified83 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified85 : PrimePath 85 (cycle 85) := by
  exact insertVertex 84 ((cycle 84).take 30) 80 83
    ((cycle 84).drop 32) certified84 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified86 : PrimePath 86 (cycle 86) := by
  exact insertVertex 85 ((cycle 85).take 28) 12 71
    ((cycle 85).drop 30) certified85 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified87 : PrimePath 87 (cycle 87) := by
  exact insertVertex 86 ((cycle 86).take 1) 45 48
    ((cycle 86).drop 3) certified86 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified88 : PrimePath 88 (cycle 88) := by
  exact insertVertex 87 ((cycle 87).take 33) 85 83
    ((cycle 87).drop 35) certified87 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified89 : PrimePath 89 (cycle 89) := by
  exact insertVertex 88 ((cycle 88).take 36) 62 77
    ((cycle 88).drop 38) certified88 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified90 : PrimePath 90 (cycle 90) := by
  exact insertVertex 89 ((cycle 89).take 0) 0 45
    ((cycle 89).drop 2) certified89 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified91 : PrimePath 91 (cycle 91) := by
  exact insertVertex 90 ((cycle 90).take 37) 62 89
    ((cycle 90).drop 39) certified90 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified92 : PrimePath 92 (cycle 92) := by
  exact insertVertex 91 ((cycle 91).take 40) 77 73
    ((cycle 91).drop 42) certified91 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified93 : PrimePath 93 (cycle 93) := by
  exact insertVertex 92 ((cycle 92).take 4) 48 63
    ((cycle 92).drop 6) certified92 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified94 : PrimePath 94 (cycle 94) := by
  exact insertVertex 93 ((cycle 93).take 48) 64 16
    ((cycle 93).drop 50) certified93 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified95 : PrimePath 95 (cycle 95) := by
  exact insertVertex 94 ((cycle 94).take 58) 79 52
    ((cycle 94).drop 60) certified94 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified96 : PrimePath 96 (cycle 96) := by
  exact insertVertex 95 ((cycle 95).take 0) 0 90
    ((cycle 95).drop 2) certified95 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified97 : PrimePath 97 (cycle 97) := by
  exact insertVertex 96 ((cycle 96).take 36) 85 88
    ((cycle 96).drop 38) certified96 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified98 : PrimePath 98 (cycle 98) := by
  exact insertVertex 97 ((cycle 97).take 43) 77 92
    ((cycle 97).drop 45) certified97 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified99 : PrimePath 99 (cycle 99) := by
  exact insertVertex 98 ((cycle 98).take 15) 24 60
    ((cycle 98).drop 17) certified98 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified100 : PrimePath 100 (cycle 100) := by
  exact insertVertex 99 ((cycle 99).take 34) 86 71
    ((cycle 99).drop 36) certified99 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified101 : PrimePath 101 (cycle 101) := by
  exact insertVertex 100 ((cycle 100).take 37) 80 85
    ((cycle 100).drop 39) certified100 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified102 : PrimePath 102 (cycle 102) := by
  exact insertVertex 101 ((cycle 101).take 8) 3 57
    ((cycle 101).drop 10) certified101 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified103 : PrimePath 103 (cycle 103) := by
  exact insertVertex 102 ((cycle 102).take 41) 97 88
    ((cycle 102).drop 43) certified102 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified104 : PrimePath 104 (cycle 104) := by
  exact insertVertex 103 ((cycle 103).take 34) 12 86
    ((cycle 103).drop 36) certified103 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified105 : PrimePath 105 (cycle 105) := by
  exact insertVertex 104 ((cycle 104).take 0) 0 96
    ((cycle 104).drop 2) certified104 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified106 : PrimePath 106 (cycle 106) := by
  exact insertVertex 105 ((cycle 105).take 71) 58 11
    ((cycle 105).drop 73) certified105 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified107 : PrimePath 107 (cycle 107) := by
  exact insertVertex 106 ((cycle 106).take 42) 85 97
    ((cycle 106).drop 44) certified106 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified108 : PrimePath 108 (cycle 108) := by
  exact insertVertex 107 ((cycle 107).take 25) 78 18
    ((cycle 107).drop 27) certified107 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified109 : PrimePath 109 (cycle 109) := by
  exact insertVertex 108 ((cycle 108).take 40) 71 80
    ((cycle 108).drop 42) certified108 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified110 : PrimePath 110 (cycle 110) := by
  exact insertVertex 109 ((cycle 109).take 89) 55 70
    ((cycle 109).drop 91) certified109 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified111 : PrimePath 111 (cycle 111) := by
  exact insertVertex 110 ((cycle 110).take 1) 105 96
    ((cycle 110).drop 3) certified110 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified112 : PrimePath 112 (cycle 112) := by
  exact insertVertex 111 ((cycle 111).take 47) 97 103
    ((cycle 111).drop 49) certified111 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified113 : PrimePath 113 (cycle 113) := by
  exact insertVertex 112 ((cycle 112).take 48) 112 103
    ((cycle 112).drop 50) certified112 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified114 : PrimePath 114 (cycle 114) := by
  exact insertVertex 113 ((cycle 113).take 10) 3 102
    ((cycle 113).drop 12) certified113 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified115 : PrimePath 115 (cycle 115) := by
  exact insertVertex 114 ((cycle 114).take 45) 101 85
    ((cycle 114).drop 47) certified114 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified116 : PrimePath 116 (cycle 116) := by
  exact insertVertex 115 ((cycle 115).take 47) 85 107
    ((cycle 115).drop 49) certified115 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified117 : PrimePath 117 (cycle 117) := by
  exact insertVertex 116 ((cycle 116).take 12) 102 57
    ((cycle 116).drop 14) certified116 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified118 : PrimePath 118 (cycle 118) := by
  exact insertVertex 117 ((cycle 117).take 62) 92 73
    ((cycle 117).drop 64) certified117 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified119 : PrimePath 119 (cycle 119) := by
  exact insertVertex 118 ((cycle 118).take 39) 12 104
    ((cycle 118).drop 41) certified118 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 8192 in
private theorem certified120 : PrimePath 120 (cycle 120) := by
  exact insertVertex 119 ((cycle 119).take 1) 105 111
    ((cycle 119).drop 3) certified119 (by norm_num [PrimeEdge])
    (by norm_num [PrimeEdge])

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem checkedPaths (n : ℕ) (positive : 0 < n) (upper : n ≤ 120) :
    PrimePath n (cycle n) := by
  interval_cases n
  · exact certified1
  · exact certified2
  · exact certified3
  · exact certified4
  · exact certified5
  · exact certified6
  · exact certified7
  · exact certified8
  · exact certified9
  · exact certified10
  · exact certified11
  · exact certified12
  · exact certified13
  · exact certified14
  · exact certified15
  · exact certified16
  · exact certified17
  · exact certified18
  · exact certified19
  · exact certified20
  · exact certified21
  · exact certified22
  · exact certified23
  · exact certified24
  · exact certified25
  · exact certified26
  · exact certified27
  · exact certified28
  · exact certified29
  · exact certified30
  · exact certified31
  · exact certified32
  · exact certified33
  · exact certified34
  · exact certified35
  · exact certified36
  · exact certified37
  · exact certified38
  · exact certified39
  · exact certified40
  · exact certified41
  · exact certified42
  · exact certified43
  · exact certified44
  · exact certified45
  · exact certified46
  · exact certified47
  · exact certified48
  · exact certified49
  · exact certified50
  · exact certified51
  · exact certified52
  · exact certified53
  · exact certified54
  · exact certified55
  · exact certified56
  · exact certified57
  · exact certified58
  · exact certified59
  · exact certified60
  · exact certified61
  · exact certified62
  · exact certified63
  · exact certified64
  · exact certified65
  · exact certified66
  · exact certified67
  · exact certified68
  · exact certified69
  · exact certified70
  · exact certified71
  · exact certified72
  · exact certified73
  · exact certified74
  · exact certified75
  · exact certified76
  · exact certified77
  · exact certified78
  · exact certified79
  · exact certified80
  · exact certified81
  · exact certified82
  · exact certified83
  · exact certified84
  · exact certified85
  · exact certified86
  · exact certified87
  · exact certified88
  · exact certified89
  · exact certified90
  · exact certified91
  · exact certified92
  · exact certified93
  · exact certified94
  · exact certified95
  · exact certified96
  · exact certified97
  · exact certified98
  · exact certified99
  · exact certified100
  · exact certified101
  · exact certified102
  · exact certified103
  · exact certified104
  · exact certified105
  · exact certified106
  · exact certified107
  · exact certified108
  · exact certified109
  · exact certified110
  · exact certified111
  · exact certified112
  · exact certified113
  · exact certified114
  · exact certified115
  · exact certified116
  · exact certified117
  · exact certified118
  · exact certified119
  · exact certified120

theorem OMA.solution : OMA.R_oeis_a227456_R1.H1 := by
  intro n hn hpos
  exact cycleOfList hpos (cycle n) (checkedOfPath _ (checkedPaths n hpos hn))
