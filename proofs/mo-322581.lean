import OMAStatements.S_mo_322581

namespace OMA.S_mo_322581

-- ============================================================================
-- Section 1: Part 1 — Disproof of Delta_{Gr C} = 0 on T^c_+(Z)
-- ============================================================================

private lemma part1_gr_comult_nonzero (n : Nat) (hn : n ≥ 2) :
    grDeconcatCoeff n 1 (n - 1) ≠ 0 := by
  dsimp only [grDeconcatCoeff, deconcatCoeff]
  have hcond : 1 ≥ 1 ∧ n - 1 ≥ 1 ∧ 1 + (n - 1) = n := by omega
  rw [if_pos hcond, if_pos hcond]
  omega

-- ============================================================================
-- Section 2: Part 2 — Weight-m Composition Complex & Contracting Homotopy
-- ============================================================================

private lemma part2a_comp_one (α : List Nat) : IsComp 1 α ↔ α = [1] := by
  constructor
  · rintro ⟨hpos, hsum⟩
    cases α with
    | nil => dsimp only [listSum] at hsum; omega
    | cons a rest =>
      have ha : a ≥ 1 := hpos a (List.Mem.head rest)
      dsimp only [listSum] at hsum
      cases rest with
      | nil =>
        dsimp only [listSum] at hsum
        have : a = 1 := by omega
        subst this; rfl
      | cons b rest' =>
        have hb : b ≥ 1 := hpos b (List.Mem.tail a (List.Mem.head rest'))
        dsimp only [listSum] at hsum
        omega
  · intro h
    subst h
    refine ⟨?_, rfl⟩
    intro x hx
    cases hx with
    | head => omega
    | tail _ h' => cases h'

private lemma altSign_succ (r : Nat) : altSign (r + 1) = -altSign r := by
  dsimp only [altSign]
  if hr : r % 2 = 0 then
    have h1 : ¬ ((r + 1) % 2 = 0) := by omega
    rw [if_pos hr, if_neg h1]
  else
    have h1 : (r + 1) % 2 = 0 := by omega
    rw [if_neg hr, if_pos h1]
    rfl

private lemma chainCoeff_append (c1 c2 : CompChain) (β : List Nat) :
    chainCoeff (c1 ++ c2) β = chainCoeff c1 β + chainCoeff c2 β := by
  induction c1 with
  | nil => dsimp only [List.nil_append, chainCoeff]; omega
  | cons p ps ih =>
    rcases p with ⟨k, α⟩
    dsimp only [List.cons_append, chainCoeff]
    rw [ih]
    omega

private lemma chainCoeff_scale (s : Int) (c : CompChain) (β : List Nat) :
    chainCoeff (chainScale s c) β = s * chainCoeff c β := by
  induction c with
  | nil => dsimp only [chainScale, List.map, chainCoeff]; exact (Int.mul_zero s).symm
  | cons p ps ih =>
    rcases p with ⟨k, α⟩
    change (if α = β then s * k else 0) + chainCoeff (chainScale s ps) β =
      s * ((if α = β then k else 0) + chainCoeff ps β)
    rw [ih, Int.mul_add]
    if h : α = β then
      rw [if_pos h, if_pos h]
    else
      rw [if_neg h, if_neg h, Int.mul_zero]

private lemma barDiff_append (c1 c2 : CompChain) :
    barDiff (c1 ++ c2) = barDiff c1 ++ barDiff c2 := by
  induction c1 with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨k, α⟩
    dsimp only [List.cons_append, barDiff]
    rw [ih, List.append_assoc]

private lemma barHomotopy_append (c1 c2 : CompChain) :
    barHomotopy (c1 ++ c2) = barHomotopy c1 ++ barHomotopy c2 := by
  induction c1 with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨k, α⟩
    dsimp only [List.cons_append, barHomotopy]
    rw [ih, List.append_assoc]

private lemma barHomotopy_barDiffAux_one (b : Nat) (hb : b ≥ 1) (rest : List Nat)
    (k : Nat) (β : List Nat) :
    chainCoeff (barHomotopy (barDiffAux (1 :: b :: rest) (k + 1))) β =
    chainCoeff [(1, 1 :: b :: rest)] β := by
  induction k with
  | zero =>
    dsimp only [barDiffAux, List.nil_append, mergeAt, barHomotopy, barHomotopySingle]
    have hge : 1 + b ≥ 2 := by omega
    rw [if_pos hge]
    have hsub : 1 + b - 1 = b := by omega
    rw [hsub]
    dsimp only [chainScale, List.map, altSign]
    rw [List.append_nil]
    rfl
  | succ k' ih =>
    change chainCoeff (barHomotopy (barDiffAux (1 :: b :: rest) (k' + 1) ++
      [(altSign (k' + 2), mergeAt (k' + 1) (1 :: b :: rest))])) β = _
    rw [barHomotopy_append, chainCoeff_append, ih]
    dsimp only [mergeAt, barHomotopy, barHomotopySingle]
    have hnot : ¬ (1 ≥ 2) := by omega
    rw [if_neg hnot]
    dsimp only [chainScale, List.map, List.nil_append, chainCoeff]
    omega

private lemma barHomotopy_barDiffAux_ge2 (a : Nat) (ha : a ≥ 2) (rest : List Nat)
    (k : Nat) (hk : k ≤ rest.length) (β : List Nat) :
    chainCoeff (chainScale (-1) (barDiffAux (1 :: (a - 1) :: rest) (k + 1)) ++
                barHomotopy (barDiffAux (a :: rest) k)) β =
    chainCoeff [(1, a :: rest)] β := by
  induction k with
  | zero =>
    dsimp only [barDiffAux, List.nil_append, mergeAt, barHomotopy, List.append_nil]
    have ha' : 1 + (a - 1) = a := by omega
    rw [ha']
    dsimp only [chainScale, List.map, altSign]
    rfl
  | succ k' ih =>
    have hk' : k' ≤ rest.length := by omega
    change chainCoeff
      (chainScale (-1) (barDiffAux (1 :: (a - 1) :: rest) (k' + 1) ++
                        [(altSign (k' + 2), mergeAt (k' + 1) (1 :: (a - 1) :: rest))]) ++
       barHomotopy (barDiffAux (a :: rest) k' ++
                    [(altSign (k' + 1), mergeAt k' (a :: rest))])) β =
      chainCoeff [(1, a :: rest)] β
    rw [chainCoeff_append, chainCoeff_scale, chainCoeff_append, barHomotopy_append,
        chainCoeff_append]
    have hih := ih hk'
    rw [chainCoeff_append, chainCoeff_scale] at hih
    have hcancel :
        (-1) * chainCoeff [(altSign (k' + 2), mergeAt (k' + 1) (1 :: (a - 1) :: rest))] β +
        chainCoeff (barHomotopy [(altSign (k' + 1), mergeAt k' (a :: rest))]) β = 0 := by
      cases k' with
      | zero =>
        cases rest with
        | nil => dsimp only [List.length] at hk; omega
        | cons b rest' =>
          dsimp only [mergeAt, barHomotopy, barHomotopySingle]
          have hab : a + b ≥ 2 := by omega
          rw [if_pos hab, List.append_nil]
          have hsub : a + b - 1 = a - 1 + b := by omega
          rw [hsub]
          dsimp only [chainScale, List.map, chainCoeff, altSign]
          if h : (1 :: (a - 1 + b) :: rest') = β then
            simp [h]
          else
            simp [h]
      | succ k'' =>
        cases rest with
        | nil => dsimp only [List.length] at hk; omega
        | cons b rest' =>
          dsimp only [mergeAt, barHomotopy, barHomotopySingle]
          rw [if_pos ha, List.append_nil]
          dsimp only [chainScale, List.map, chainCoeff]
          have hs : altSign (k'' + 1 + 2) = -altSign (k'' + 1 + 1) := altSign_succ (k'' + 1 + 1)
          rw [hs]
          if h : (1 :: (a - 1) :: mergeAt k'' (b :: rest')) = β then
            simp [h]
            omega
          else
            simp [h]
    rw [Int.mul_add]
    omega

private lemma part2b_contracting_homotopy (m : Nat) (hm : m ≥ 2) (α : List Nat)
    (hα : IsComp m α) (β : List Nat) :
    chainCoeff (barDiff (barHomotopySingle α) ++ barHomotopy (barDiffSingle α)) β =
    chainCoeff [(1, α)] β := by
  rcases hα with ⟨hpos, hsum⟩
  cases α with
  | nil => dsimp only [listSum] at hsum; omega
  | cons a rest =>
    have ha : a ≥ 1 := hpos a (List.Mem.head rest)
    if ha2 : a ≥ 2 then
      dsimp only [barHomotopySingle]
      rw [if_pos ha2]
      dsimp only [barDiff, barDiffSingle]
      rw [List.append_nil]
      have hlen1 : (1 :: (a - 1) :: rest).length - 1 = rest.length + 1 := by
        dsimp only [List.length]; omega
      have hlen2 : (a :: rest).length - 1 = rest.length := by
        dsimp only [List.length]; omega
      rw [hlen1, hlen2]
      exact barHomotopy_barDiffAux_ge2 a ha2 rest rest.length (Nat.le_refl _) β
    else
      have ha1 : a = 1 := by omega
      subst ha1
      cases rest with
      | nil => dsimp only [listSum] at hsum; omega
      | cons b rest' =>
        have hb : b ≥ 1 := hpos b (List.Mem.tail 1 (List.Mem.head rest'))
        dsimp only [barHomotopySingle]
        rw [if_neg ha2]
        dsimp only [barDiff, List.nil_append, barDiffSingle]
        have hlen : (1 :: b :: rest').length - 1 = rest'.length + 1 := by
          dsimp only [List.length]; omega
        rw [hlen]
        exact barHomotopy_barDiffAux_one b hb rest' rest'.length β

-- ============================================================================
-- Section 3: Part 2c — Simplicial Face Identity and d_mu^2 = 0
-- ============================================================================

private lemma mergeAt_length (r : Nat) (α : List Nat) (hr : r + 1 < α.length) :
    (mergeAt r α).length = α.length - 1 := by
  induction r generalizing α with
  | zero =>
    cases α with
    | nil => dsimp only [List.length] at hr; omega
    | cons a rest =>
      cases rest with
      | nil => dsimp only [List.length] at hr; omega
      | cons b rest' => dsimp only [mergeAt, List.length]; omega
  | succ r' ih =>
    cases α with
    | nil => dsimp only [List.length] at hr; omega
    | cons a rest =>
      cases rest with
      | nil => dsimp only [List.length] at hr; omega
      | cons b rest' =>
        dsimp only [mergeAt, List.length]
        have hr' : r' + 1 < (b :: rest').length := by dsimp only [List.length] at hr ⊢; omega
        rw [ih (b :: rest') hr']
        dsimp only [List.length]
        omega

private lemma mergeAt_cons_succ (r a : Nat) (xs : List Nat) (hxs : xs.length ≥ 1) :
    mergeAt (r + 1) (a :: xs) = a :: mergeAt r xs := by
  cases xs with
  | nil => dsimp only [List.length] at hxs; omega
  | cons _ _ => rfl

private lemma mergeAt_mergeAt_comm (i j : Nat) (hij : i ≤ j) (α : List Nat)
    (hj : j + 2 < α.length) :
    mergeAt i (mergeAt (j + 1) α) = mergeAt j (mergeAt i α) := by
  induction i generalizing j α with
  | zero =>
    cases j with
    | zero =>
      cases α with
      | nil => dsimp only [List.length] at hj; omega
      | cons a rest =>
        cases rest with
        | nil => dsimp only [List.length] at hj; omega
        | cons b rest' =>
          cases rest' with
          | nil => dsimp only [List.length] at hj; omega
          | cons c rest'' =>
            dsimp only [mergeAt]
            rw [Nat.add_assoc]
    | succ j' =>
      cases α with
      | nil => dsimp only [List.length] at hj; omega
      | cons a rest =>
        cases rest with
        | nil => dsimp only [List.length] at hj; omega
        | cons b rest' =>
          dsimp only [mergeAt]
          cases rest' with
          | nil => dsimp only [List.length] at hj; omega
          | cons c rest'' =>
            dsimp only [mergeAt]
  | succ i' ih =>
    cases j with
    | zero => omega
    | succ j' =>
      cases α with
      | nil => dsimp only [List.length] at hj; omega
      | cons a rest =>
        cases rest with
        | nil => dsimp only [List.length] at hj; omega
        | cons b rest' =>
          dsimp only [mergeAt]
          have hj' : j' + 2 < (b :: rest').length := by dsimp only [List.length] at hj ⊢; omega
          have hlen1 : (mergeAt (j' + 1) (b :: rest')).length ≥ 1 := by
            rw [mergeAt_length (j' + 1) (b :: rest') (by omega)]; omega
          have hlen2 : (mergeAt i' (b :: rest')).length ≥ 1 := by
            rw [mergeAt_length i' (b :: rest') (by omega)]; omega
          rw [mergeAt_cons_succ i' a _ hlen1, mergeAt_cons_succ j' a _ hlen2]
          exact congrArg (List.cons a) (ih j' (by omega) (b :: rest') hj')

private def sumNatInt : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumNatInt n f + f n

private lemma sumNatInt_congr (n : Nat) (f g : Nat → Int) (h : ∀ i, i < n → f i = g i) :
    sumNatInt n f = sumNatInt n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    dsimp only [sumNatInt]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

private lemma sumNatInt_add (n : Nat) (f g : Nat → Int) :
    sumNatInt n (fun i => f i + g i) = sumNatInt n f + sumNatInt n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    dsimp only [sumNatInt]
    rw [ih]
    omega

private lemma sumNatInt_zero (n : Nat) : sumNatInt n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => dsimp only [sumNatInt]; rw [ih]; rfl

private lemma sumNatInt_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    sumNatInt n (fun i => c * f i) = c * sumNatInt n f := by
  induction n with
  | zero => dsimp only [sumNatInt]; exact (Int.mul_zero c).symm
  | succ k ih => dsimp only [sumNatInt]; rw [ih, ← Int.mul_add]

private lemma chainCoeff_barDiffAux (α : List Nat) (n : Nat) (β : List Nat) :
    chainCoeff (barDiffAux α n) β =
    sumNatInt n (fun i => if mergeAt i α = β then altSign (i + 1) else 0) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    dsimp only [barDiffAux, sumNatInt]
    rw [chainCoeff_append, ih]
    dsimp only [chainCoeff]
    omega

private lemma chainCoeff_barDiff_barDiffAux (α : List Nat) (n : Nat) (β : List Nat)
    (hn : n ≤ α.length - 1) :
    chainCoeff (barDiff (barDiffAux α n)) β =
    sumNatInt n (fun i =>
      sumNatInt (α.length - 2) (fun j =>
        altSign (i + 1) * (if mergeAt j (mergeAt i α) = β then altSign (j + 1) else 0))) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    dsimp only [barDiffAux, sumNatInt]
    rw [barDiff_append, chainCoeff_append, ih (by omega)]
    congr 1
    dsimp only [barDiff, barDiffSingle]
    rw [List.append_nil, chainCoeff_scale, chainCoeff_barDiffAux, ← sumNatInt_mul_left]
    have hlen : (mergeAt k α).length - 1 = α.length - 2 := by
      rw [mergeAt_length k α (by omega)]
      omega
    rw [hlen]

/-- Skew-symmetric cancellation on the (m+1) x m grid:
    if F (j + 1) i = - F i j for all i <= j < m, then the full sum is 0. -/
private lemma sumPairs_skew_zero : ∀ (m : Nat) (F : Nat → Nat → Int),
    (∀ i j, i < m → j < m → i ≤ j → F (j + 1) i = -F i j) →
    sumNatInt (m + 1) (fun i => sumNatInt m (fun j => F i j)) = 0
  | 0, _, _ => rfl
  | m + 1, F, hskew => by
    -- Peel off row i = m + 1 and column j = m
    have hsplit : sumNatInt (m + 2) (fun i => sumNatInt (m + 1) (fun j => F i j)) =
        sumNatInt (m + 1) (fun i => sumNatInt m (fun j => F i j)) +
        sumNatInt (m + 1) (fun i => F i m + F (m + 1) i) := by
      change sumNatInt (m + 1) (fun i => sumNatInt m (fun j => F i j) + F i m) +
             (sumNatInt m (fun j => F (m + 1) j) + F (m + 1) m) =
             sumNatInt (m + 1) (fun i => sumNatInt m (fun j => F i j)) +
             sumNatInt (m + 1) (fun i => F i m + F (m + 1) i)
      have h1 : sumNatInt (m + 1) (fun i => sumNatInt m (fun j => F i j) + F i m) =
          sumNatInt (m + 1) (fun i => sumNatInt m (fun j => F i j)) +
          sumNatInt (m + 1) (fun i => F i m) :=
        sumNatInt_add (m + 1) (fun i => sumNatInt m (fun j => F i j)) (fun i => F i m)
      have h2 : sumNatInt (m + 1) (fun i => F i m + F (m + 1) i) =
          sumNatInt (m + 1) (fun i => F i m) + sumNatInt (m + 1) (fun i => F (m + 1) i) :=
        sumNatInt_add (m + 1) (fun i => F i m) (fun i => F (m + 1) i)
      have h3 : sumNatInt (m + 1) (fun i => F (m + 1) i) =
          sumNatInt m (fun j => F (m + 1) j) + F (m + 1) m := rfl
      rw [h1, h2, h3]
      omega
    rw [hsplit]
    have hih := sumPairs_skew_zero m F (fun i j hi hj hij =>
      hskew i j (Nat.lt_succ_of_lt hi) (Nat.lt_succ_of_lt hj) hij)
    have hborder : sumNatInt (m + 1) (fun i => F i m + F (m + 1) i) = 0 := by
      refine (sumNatInt_congr (m + 1) _ (fun _ => 0) ?_).trans (sumNatInt_zero (m + 1))
      intro i hi
      have h := hskew i m hi (Nat.lt_succ_self m) (by omega)
      omega
    rw [hih, hborder]
    rfl

private lemma part2c_barDiff_sq (α β : List Nat) :
    chainCoeff (barDiff (barDiffSingle α)) β = 0 := by
  dsimp only [barDiffSingle]
  if hlen : α.length < 2 then
    cases α with
    | nil => rfl
    | cons a rest =>
      cases rest with
      | nil => rfl
      | cons b rest' => dsimp only [List.length] at hlen; omega
  else
    rw [chainCoeff_barDiff_barDiffAux α (α.length - 1) β (Nat.le_refl _)]
    have hm : α.length - 1 = (α.length - 2) + 1 := by omega
    rw [hm]
    apply sumPairs_skew_zero (α.length - 2)
    intro i j hi hj hij
    have hcomm : mergeAt i (mergeAt (j + 1) α) = mergeAt j (mergeAt i α) :=
      mergeAt_mergeAt_comm i j hij α (by omega)
    rw [hcomm, altSign_succ (j + 1)]
    if h : mergeAt j (mergeAt i α) = β then
      rw [if_pos h, if_pos h, Int.neg_mul, Int.mul_comm (altSign (j + 1)) (altSign (i + 1))]
    else
      rw [if_neg h, if_neg h, Int.mul_zero, Int.mul_zero]
      rfl

-- ============================================================================
-- Section 4: Part 3 — Keller's Convergence Mechanism
-- ============================================================================

private lemma chain_zero_add (C : ChainComplex) (x : C.E) : C.add C.zero x = x := by
  -- Derive 0 + x = x? Wait: ChainComplex doesn't have zero_add directly; let's check!
  -- We only need (x + (-d y1)) + d y1 = x, which uses add_assoc, add_neg, add_zero, neg_add!
  -- Wait: we only need x + (-d y1) + d y1 = x. Let's check neg_add:
  -- Using add_assoc, add_zero, add_neg, we CAN prove neg_add_self and zero_add in any group!
  have hneg_add : ∀ a : C.E, C.add (C.neg a) a = C.zero := by
    intro a
    calc C.add (C.neg a) a
        = C.add (C.add (C.neg a) a) C.zero := (C.add_zero _).symm
      _ = C.add (C.add (C.neg a) a) (C.add (C.neg a) (C.neg (C.neg a))) := by rw [C.add_neg]
      _ = C.add (C.add (C.add (C.neg a) a) (C.neg a)) (C.neg (C.neg a)) := (C.add_assoc _ _ _).symm
      _ = C.add (C.add (C.neg a) (C.add a (C.neg a))) (C.neg (C.neg a)) := by rw [C.add_assoc (C.neg a) a]
      _ = C.add (C.add (C.neg a) C.zero) (C.neg (C.neg a)) := by rw [C.add_neg]
      _ = C.add (C.neg a) (C.neg (C.neg a)) := by rw [C.add_zero]
      _ = C.zero := C.add_neg (C.neg a)
  calc C.add C.zero x
      = C.add (C.add x (C.neg x)) x := by rw [C.add_neg]
    _ = C.add x (C.add (C.neg x) x) := C.add_assoc x (C.neg x) x
    _ = C.add x C.zero := by rw [hneg_add]
    _ = x := C.add_zero x

private lemma chain_neg_add_cancel (C : ChainComplex) (x y : C.E) :
    C.add (C.add x (C.neg y)) y = x := by
  have hneg_add : C.add (C.neg y) y = C.zero := by
    calc C.add (C.neg y) y
        = C.add (C.add (C.neg y) y) C.zero := (C.add_zero _).symm
      _ = C.add (C.add (C.neg y) y) (C.add (C.neg y) (C.neg (C.neg y))) := by rw [C.add_neg]
      _ = C.add (C.add (C.add (C.neg y) y) (C.neg y)) (C.neg (C.neg y)) := (C.add_assoc _ _ _).symm
      _ = C.add (C.add (C.neg y) (C.add y (C.neg y))) (C.neg (C.neg y)) := by rw [C.add_assoc (C.neg y) y]
      _ = C.add (C.add (C.neg y) C.zero) (C.neg (C.neg y)) := by rw [C.add_neg]
      _ = C.add (C.neg y) (C.neg (C.neg y)) := by rw [C.add_zero]
      _ = C.zero := C.add_neg (C.neg y)
  rw [C.add_assoc, hneg_add, C.add_zero]

private lemma part3a_finite_dec_filt_acyclic (C : ChainComplex) (N : Nat)
    (F : FiniteDecFilt C N) (hgr : GrAcyclic F) :
    ∀ x : C.E, C.d x = C.zero → ∃ y : C.E, x = C.d y := by
  have hstep : ∀ k : Nat, k ≤ N →
      ∀ x : C.E, F.mem (N - k) x → C.d x = C.zero →
        ∃ y : C.E, F.mem (N - k) y ∧ x = C.d y := by
    intro k
    induction k with
    | zero =>
      intro _ x hx _
      rw [Nat.sub_zero] at hx ⊢
      refine ⟨C.zero, F.zero_mem N, ?_⟩
      rw [C.d_zero]
      exact F.bot_eq x hx
    | succ k' ih =>
      intro hk x hx hdx
      have hl_lt : N - (k' + 1) < N := by omega
      have hsucc : (N - (k' + 1)) + 1 = N - k' := by omega
      have hdx_mem : F.mem ((N - (k' + 1)) + 1) (C.d x) := by
        rw [hdx]; exact F.zero_mem _
      rcases hgr (N - (k' + 1)) hl_lt x hx hdx_mem with ⟨y1, hy1_mem, hx'_mem⟩
      rw [hsucc] at hx'_mem
      let x' := C.add x (C.neg (C.d y1))
      have hdx' : C.d x' = C.zero := by
        dsimp only [x']
        rw [C.d_add, C.d_neg, C.d_sq, hdx, chain_zero_add]
        have hneg0 : C.neg C.zero = C.zero := by
          calc C.neg C.zero = C.add C.zero (C.neg C.zero) := (chain_zero_add C _).symm
            _ = C.zero := C.add_neg C.zero
        exact hneg0
      rcases ih (by omega) x' hx'_mem hdx' with ⟨y2, hy2_mem, hx'_eq⟩
      have hy2_l : F.mem (N - (k' + 1)) y2 := by
        rw [← hsucc] at hy2_mem
        exact F.antitone (N - (k' + 1)) y2 hy2_mem
      refine ⟨C.add y2 y1, F.add_mem _ y2 y1 hy2_l hy1_mem, ?_⟩
      rw [C.d_add, ← hx'_eq]
      exact (chain_neg_add_cancel C x (C.d y1)).symm
  intro x hdx
  rcases hstep N (Nat.le_refl N) x (by rw [Nat.sub_self]; exact F.top_eq x) hdx with ⟨y, _, hy⟩
  exact ⟨y, hy⟩

private lemma part3b_comp_length_le (m : Nat) (α : List Nat) (h : IsComp m α) :
    α.length ≤ m := by
  rcases h with ⟨hpos, hsum⟩
  have hgen : ∀ l : List Nat, (∀ x ∈ l, x ≥ 1) → l.length ≤ listSum l := by
    intro l
    induction l with
    | nil => intro _; exact Nat.le_refl 0
    | cons a rest ih =>
      intro hl
      have ha : a ≥ 1 := hl a (List.Mem.head rest)
      have hrest := ih (fun x hx => hl x (List.Mem.tail a hx))
      dsimp only [List.length, listSum]
      omega
  rw [← hsum]
  exact hgen α hpos

private lemma inc_filt_mono_le {C : ChainComplex} (F : ExhaustiveIncFilt C)
    {p q : Nat} (hpq : p ≤ q) {x : C.E} (hx : F.mem p x) : F.mem q x := by
  obtain ⟨d, rfl⟩ : ∃ d, q = p + d := ⟨q - p, by omega⟩
  induction d with
  | zero => exact hx
  | succ d' ih => exact F.monotone (p + d') x (ih (by omega))

private lemma part3c_exhaustive_inc_filt_qis (C D : ChainComplex) (f : ChainMap C D)
    (FC : ExhaustiveIncFilt C) (FD : ExhaustiveIncFilt D)
    (hstage : ∀ p, StageQuasiIso f FC FD p) :
    IsQuasiIso f := by
  constructor
  · intro y hdy
    rcases FD.exhaustive y with ⟨p, hp⟩
    rcases (hstage p).1 y hp hdy with ⟨x, _, hdx, z, _, hz⟩
    exact ⟨x, hdx, z, hz⟩
  · intro x hdx ⟨z, hz⟩
    rcases FC.exhaustive x with ⟨p1, hp1⟩
    rcases FD.exhaustive z with ⟨p2, hp2⟩
    let p := max p1 p2
    have hxp : FC.mem p x := inc_filt_mono_le FC (Nat.le_max_left p1 p2) hp1
    have hzp : FD.mem p z := inc_filt_mono_le FD (Nat.le_max_right p1 p2) hp2
    rcases (hstage p).2 x hxp hdx ⟨z, hzp, hz⟩ with ⟨w, _, hw⟩
    exact ⟨w, hw⟩

end OMA.S_mo_322581

-- ============================================================================
-- Final Exported Solution Theorem
-- ============================================================================

theorem OMA.solution : type_of% @OMA.S_mo_322581.main :=
  ⟨OMA.S_mo_322581.part1_gr_comult_nonzero,
   ⟨OMA.S_mo_322581.part2a_comp_one,
    OMA.S_mo_322581.part2b_contracting_homotopy,
    OMA.S_mo_322581.part2c_barDiff_sq⟩,
   ⟨OMA.S_mo_322581.part3a_finite_dec_filt_acyclic,
    OMA.S_mo_322581.part3b_comp_length_le,
    OMA.S_mo_322581.part3c_exhaustive_inc_filt_qis⟩⟩
