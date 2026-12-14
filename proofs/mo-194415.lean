import OMAStatements.S_mo_194415

namespace OMA.P_mo_194415

open OMA.S_mo_194415

/-!
## Part 1: Concrete Ackermann Model of `HF` and Von Neumann Ordinals
-/

private theorem memHF_ext (x y : Nat) (h : ∀ a : Nat, memHF a x = memHF a y) : x = y :=
  Nat.eq_of_testBit_eq h

private theorem memHF_ext_iff (x y : Nat)
    (h : ∀ a : Nat, memHF a x = true ↔ memHF a y = true) : x = y := by
  apply memHF_ext
  intro a
  have ha := h a
  cases hx : memHF a x <;> cases hy : memHF a y <;> simp_all

private theorem memHF_zero (a : Nat) : memHF a 0 = false :=
  Nat.zero_testBit a

private theorem memHF_two_pow (x a : Nat) : memHF a (2 ^ x) = decide (x = a) :=
  Nat.testBit_two_pow

private theorem memHF_or (x y a : Nat) : memHF a (x ||| y) = (memHF a x || memHF a y) :=
  Nat.testBit_or x y a

private theorem memHF_pair (x y a : Nat) :
    memHF a (pairHF x y) = true ↔ a = x ∨ a = y := by
  unfold pairHF
  rw [memHF_or, Bool.or_eq_true, memHF_two_pow, memHF_two_pow,
    decide_eq_true_eq, decide_eq_true_eq]
  constructor
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr rfl

private theorem memHF_lt (z y : Nat) (h : memHF z y = true) : z < y := by
  have h1 : y / 2 ^ z ≠ 0 := by
    intro h0
    have ht : memHF z y = false := by
      unfold memHF
      rw [Nat.testBit_eq_decide_div_mod_eq, h0]
      rfl
    rw [ht] at h
    exact Bool.false_ne_true h
  have h2 : 2 ^ z ≤ y := by
    cases Nat.lt_or_ge y (2 ^ z) with
    | inl hlt => exact False.elim (h1 (Nat.div_eq_of_lt hlt))
    | inr hge => exact hge
  exact Nat.lt_of_lt_of_le Nat.lt_two_pow_self h2

private theorem memHF_unionHFAux (x : Nat) :
    ∀ (k a : Nat),
      memHF a (unionHFAux x k) = true ↔
        ∃ y : Nat, y < k ∧ memHF y x = true ∧ memHF a y = true
  | 0, a => by
      simp [unionHFAux, memHF_zero]
  | k + 1, a => by
      simp only [unionHFAux]
      cases hk : memHF k x with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, memHF_unionHFAux x k a]
          constructor
          · rintro ⟨y, hyk, hyx, hay⟩
            exact ⟨y, Nat.lt_succ_of_lt hyk, hyx, hay⟩
          · rintro ⟨y, hyk, hyx, hay⟩
            cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hyk) with
            | inl hlt => exact ⟨y, hlt, hyx, hay⟩
            | inr heq =>
                subst heq
                rw [hk] at hyx
                exact False.elim (Bool.false_ne_true hyx)
      | true =>
          simp only [↓reduceIte, memHF_or, Bool.or_eq_true, memHF_unionHFAux x k a]
          constructor
          · rintro (⟨y, hyk, hyx, hay⟩ | hak)
            · exact ⟨y, Nat.lt_succ_of_lt hyk, hyx, hay⟩
            · exact ⟨k, Nat.lt_succ_self k, hk, hak⟩
          · rintro ⟨y, hyk, hyx, hay⟩
            cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hyk) with
            | inl hlt => exact Or.inl ⟨y, hlt, hyx, hay⟩
            | inr heq =>
                subst heq
                exact Or.inr hay

private theorem memHF_union (x a : Nat) :
    memHF a (unionHF x) = true ↔ ∃ y : Nat, memHF y x = true ∧ memHF a y = true := by
  unfold unionHF
  rw [memHF_unionHFAux]
  constructor
  · rintro ⟨y, _, hyx, hay⟩
    exact ⟨y, hyx, hay⟩
  · rintro ⟨y, hyx, hay⟩
    exact ⟨y, memHF_lt y x hyx, hyx, hay⟩

private theorem memHF_diff (x y a : Nat) :
    memHF a (diffHF x y) = true ↔ memHF a x = true ∧ memHF a y = false := by
  unfold diffHF memHF
  rw [Nat.testBit_bitwise (by rfl)]
  cases Nat.testBit x a <;> cases Nat.testBit y a <;> simp

private theorem memHF_vnOrd :
    ∀ (n z : Nat), memHF z (vnOrd n) = true ↔ ∃ k : Nat, k < n ∧ z = vnOrd k
  | 0, z => by
      simp [vnOrd, memHF_zero]
  | n + 1, z => by
      simp only [vnOrd, memHF_or, Bool.or_eq_true, memHF_two_pow, decide_eq_true_eq,
        memHF_vnOrd n z]
      constructor
      · rintro (⟨k, hkn, rfl⟩ | h)
        · exact ⟨k, Nat.lt_succ_of_lt hkn, rfl⟩
        · exact ⟨n, Nat.lt_succ_self n, h.symm⟩
      · rintro ⟨k, hkn, rfl⟩
        cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hkn) with
        | inl hlt => exact Or.inl ⟨k, hlt, rfl⟩
        | inr heq =>
            subst heq
            exact Or.inr rfl

private theorem vnOrd_strictMono {m n : Nat} (h : m < n) : vnOrd m < vnOrd n := by
  have hm : memHF (vnOrd m) (vnOrd n) = true := (memHF_vnOrd n (vnOrd m)).2 ⟨m, h, rfl⟩
  exact memHF_lt (vnOrd m) (vnOrd n) hm

private theorem vnOrd_inj (m n : Nat) (h : vnOrd m = vnOrd n) : m = n := by
  cases Nat.lt_trichotomy m n with
  | inl hlt => exact False.elim (Nat.ne_of_lt (vnOrd_strictMono hlt) h)
  | inr hge =>
      cases hge with
      | inl heq => exact heq
      | inr hgt => exact False.elim (Nat.ne_of_gt (vnOrd_strictMono hgt) h)

private theorem unionHF_vnOrd_succ (n : Nat) : unionHF (vnOrd (n + 1)) = vnOrd n := by
  apply memHF_ext_iff
  intro a
  rw [memHF_union, memHF_vnOrd]
  constructor
  · rintro ⟨y, hy, hay⟩
    rcases (memHF_vnOrd (n + 1) y).1 hy with ⟨k, hkn, rfl⟩
    rcases (memHF_vnOrd k a).1 hay with ⟨j, hjk, rfl⟩
    exact ⟨j, Nat.lt_of_lt_of_le hjk (Nat.le_of_lt_succ hkn), rfl⟩
  · rintro ⟨j, hjn, rfl⟩
    exact ⟨vnOrd n, (memHF_vnOrd (n + 1) (vnOrd n)).2 ⟨n, Nat.lt_succ_self n, rfl⟩,
      (memHF_vnOrd n (vnOrd j)).2 ⟨j, hjn, rfl⟩⟩

private theorem memHF_collectImage (y : Nat) :
    ∀ (k : Nat) (f : (j : Nat) → j < k → Nat) (a : Nat),
      memHF a (collectImage y k f) = true ↔
        ∃ (j : Nat) (hj : j < k), memHF j y = true ∧ a = f j hj
  | 0, _, a => by
      simp [collectImage, memHF_zero]
  | k + 1, f, a => by
      simp only [collectImage]
      cases hk : memHF k y with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, memHF_collectImage y k]
          constructor
          · rintro ⟨j, hjk, hjy, rfl⟩
            exact ⟨j, Nat.lt_succ_of_lt hjk, hjy, rfl⟩
          · rintro ⟨j, hjk, hjy, rfl⟩
            cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hjk) with
            | inl hlt => exact ⟨j, hlt, hjy, rfl⟩
            | inr heq =>
                subst heq
                rw [hk] at hjy
                exact False.elim (Bool.false_ne_true hjy)
      | true =>
          simp only [↓reduceIte, memHF_or, Bool.or_eq_true, memHF_two_pow, decide_eq_true_eq,
            memHF_collectImage y k]
          constructor
          · rintro (⟨j, hjk, hjy, rfl⟩ | h)
            · exact ⟨j, Nat.lt_succ_of_lt hjk, hjy, rfl⟩
            · exact ⟨k, Nat.lt_succ_self k, hk, h.symm⟩
          · rintro ⟨j, hjk, hjy, rfl⟩
            cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hjk) with
            | inl hlt => exact Or.inl ⟨j, hlt, hjy, rfl⟩
            | inr heq =>
                subst heq
                exact Or.inr rfl

private theorem evalEpsRec_unfold (step : Nat → Nat → Nat) (y : Nat) :
    evalEpsRec step y = step y (collectImage y y (fun j _ => evalEpsRec step j)) := by
  rw [evalEpsRec]

private theorem memHF_collectImage_evalEpsRec (step : Nat → Nat → Nat) (y a : Nat) :
    memHF a (collectImage y y (fun j _ => evalEpsRec step j)) = true ↔
      ∃ z : Nat, memHF z y = true ∧ a = evalEpsRec step z := by
  rw [memHF_collectImage]
  constructor
  · rintro ⟨j, _, hjy, rfl⟩
    exact ⟨j, hjy, rfl⟩
  · rintro ⟨z, hzy, rfl⟩
    exact ⟨z, memHF_lt z y hzy, hzy, rfl⟩

/-!
## Part 2: Exact Specialization (`PRNat ↪ PRSet` on `HF`)
-/

private def prPair {k : Nat} (a b : PRSet k) : PRSet k :=
  PRSet.comp PRSet.pair (fun i => if i.1 = 0 then a else b)

private def prSingle {k : Nat} (a : PRSet k) : PRSet k := prPair a a

private def prUnion {k : Nat} (a : PRSet k) : PRSet k :=
  PRSet.comp PRSet.union (fun _ => a)

private def prDiff {k : Nat} (a b : PRSet k) : PRSet k :=
  PRSet.comp PRSet.diff (fun i => if i.1 = 0 then a else b)

private def prCond {k : Nat} (a b c d : PRSet k) : PRSet k :=
  PRSet.comp PRSet.cond (fun i =>
    match i.1 with
    | 0 => a
    | 1 => b
    | 2 => c
    | _ => d)

private def prIfEq {k : Nat} (a b c d : PRSet k) : PRSet k :=
  prCond a (prSingle b) c d

private def prSucc {k : Nat} (a : PRSet k) : PRSet k :=
  prUnion (prPair a (prSingle a))

private def prKPair {k : Nat} (a b : PRSet k) : PRSet k :=
  prPair (prSingle a) (prPair a b)

private def prKPairSnd {k : Nat} (p u : PRSet k) : PRSet k :=
  let s := prSingle p
  let rem := prDiff u (prSingle s)
  prIfEq rem (PRSet.empty k) p (prUnion (prDiff (prUnion rem) s))

private theorem eval_prPair {k : Nat} (a b : PRSet k) (v : Fin k → Nat) :
    evalPRSet (prPair a b) v = pairHF (evalPRSet a v) (evalPRSet b v) := rfl

private theorem eval_prSingle {k : Nat} (a : PRSet k) (v : Fin k → Nat) :
    evalPRSet (prSingle a) v = pairHF (evalPRSet a v) (evalPRSet a v) := rfl

private theorem eval_prUnion {k : Nat} (a : PRSet k) (v : Fin k → Nat) :
    evalPRSet (prUnion a) v = unionHF (evalPRSet a v) := rfl

private theorem eval_prDiff {k : Nat} (a b : PRSet k) (v : Fin k → Nat) :
    evalPRSet (prDiff a b) v = diffHF (evalPRSet a v) (evalPRSet b v) := rfl

private theorem eval_prCond {k : Nat} (a b c d : PRSet k) (v : Fin k → Nat) :
    evalPRSet (prCond a b c d) v =
      if memHF (evalPRSet a v) (evalPRSet b v) then evalPRSet c v else evalPRSet d v := rfl

private theorem eval_prIfEq {k : Nat} (a b c d : PRSet k) (v : Fin k → Nat) :
    evalPRSet (prIfEq a b c d) v =
      if evalPRSet a v = evalPRSet b v then evalPRSet c v else evalPRSet d v := by
  change (if memHF (evalPRSet a v) (pairHF (evalPRSet b v) (evalPRSet b v))
    then evalPRSet c v else evalPRSet d v) = _
  by_cases heq : evalPRSet a v = evalPRSet b v
  · have hm : memHF (evalPRSet a v) (pairHF (evalPRSet b v) (evalPRSet b v)) = true :=
      (memHF_pair _ _ _).2 (Or.inl heq)
    rw [if_pos heq, hm]
    rfl
  · have hm : memHF (evalPRSet a v) (pairHF (evalPRSet b v) (evalPRSet b v)) = false := by
      cases h : memHF (evalPRSet a v) (pairHF (evalPRSet b v) (evalPRSet b v)) with
      | false => rfl
      | true =>
          rcases (memHF_pair _ _ _).1 h with h1 | h2
          · exact False.elim (heq h1)
          · exact False.elim (heq h2)
    rw [if_neg heq, hm]
    rfl

private theorem eval_prSucc {k : Nat} (a : PRSet k) (v : Fin k → Nat) :
    evalPRSet (prSucc a) v = evalPRSet a v ||| (2 ^ evalPRSet a v) := by
  simp only [prSucc, eval_prUnion, eval_prPair, eval_prSingle]
  apply memHF_ext_iff
  intro z
  rw [memHF_union, memHF_or, Bool.or_eq_true, memHF_two_pow, decide_eq_true_eq]
  constructor
  · rintro ⟨y, hy, hzy⟩
    rcases (memHF_pair _ _ _).1 hy with rfl | rfl
    · exact Or.inl hzy
    · rcases (memHF_pair _ _ _).1 hzy with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inr rfl
  · rintro (hz | rfl)
    · exact ⟨evalPRSet a v, (memHF_pair _ _ _).2 (Or.inl rfl), hz⟩
    · exact ⟨pairHF (evalPRSet a v) (evalPRSet a v),
        (memHF_pair _ _ _).2 (Or.inr rfl),
        (memHF_pair _ _ _).2 (Or.inl rfl)⟩

private def kpairHF (a b : Nat) : Nat := pairHF (pairHF a a) (pairHF a b)

private theorem eval_prKPair {k : Nat} (a b : PRSet k) (v : Fin k → Nat) :
    evalPRSet (prKPair a b) v = kpairHF (evalPRSet a v) (evalPRSet b v) := rfl

private theorem unionHF_single (q : Nat) : unionHF (pairHF q q) = q := by
  apply memHF_ext_iff
  intro a
  rw [memHF_union]
  constructor
  · rintro ⟨y, hy, hay⟩
    rcases (memHF_pair _ _ _).1 hy with rfl | rfl <;> exact hay
  · intro haq
    exact ⟨q, (memHF_pair _ _ _).2 (Or.inl rfl), haq⟩

private theorem memHF_single_kpair (p a b : Nat) :
    memHF (pairHF p p) (kpairHF a b) = true ↔ a = p := by
  unfold kpairHF
  rw [memHF_pair]
  constructor
  · rintro (h | h)
    · have ha : memHF a (pairHF p p) = true := by
        rw [h]
        exact (memHF_pair _ _ _).2 (Or.inl rfl)
      rcases (memHF_pair _ _ _).1 ha with rfl | rfl <;> rfl
    · have ha : memHF a (pairHF p p) = true := by
        rw [h]
        exact (memHF_pair _ _ _).2 (Or.inl rfl)
      rcases (memHF_pair _ _ _).1 ha with rfl | rfl <;> rfl
  · rintro rfl
    exact Or.inl rfl

private theorem eval_prKPairSnd {k : Nat} (p u : PRSet k) (v : Fin k → Nat) (q : Nat)
    (hu : evalPRSet u v = kpairHF (evalPRSet p v) q) :
    evalPRSet (prKPairSnd p u) v = q := by
  let pv := evalPRSet p v
  simp only [prKPairSnd, eval_prIfEq, eval_prDiff, eval_prSingle, eval_prUnion, evalPRSet, hu]
  change (if diffHF (kpairHF pv q) (pairHF (pairHF pv pv) (pairHF pv pv)) = 0
    then pv
    else unionHF (diffHF (unionHF (diffHF (kpairHF pv q) (pairHF (pairHF pv pv) (pairHF pv pv))))
      (pairHF pv pv))) = q
  by_cases hqp : q = pv
  · rw [hqp]
    have hrem : diffHF (kpairHF pv pv) (pairHF (pairHF pv pv) (pairHF pv pv)) = 0 := by
      apply memHF_ext_iff
      intro a
      rw [memHF_diff, memHF_zero]
      constructor
      · rintro ⟨h1, h2⟩
        unfold kpairHF at h1
        rcases (memHF_pair _ _ _).1 h1 with ha | ha
        · have ht : memHF a (pairHF (pairHF pv pv) (pairHF pv pv)) = true :=
            (memHF_pair _ _ _).2 (Or.inl ha)
          rw [ht] at h2
          exact False.elim (Bool.false_ne_true h2.symm)
        · have ht : memHF a (pairHF (pairHF pv pv) (pairHF pv pv)) = true :=
            (memHF_pair _ _ _).2 (Or.inl ha)
          rw [ht] at h2
          exact False.elim (Bool.false_ne_true h2.symm)
      · intro h
        exact False.elim (Bool.false_ne_true h)
    rw [hrem, if_pos rfl]
  · have hne : pairHF pv q ≠ pairHF pv pv := by
      intro heq
      have hq : memHF q (pairHF pv pv) = true := by
        rw [← heq]
        exact (memHF_pair _ _ _).2 (Or.inr rfl)
      rcases (memHF_pair _ _ _).1 hq with h1 | h2
      · exact hqp h1
      · exact hqp h2
    have hrem : diffHF (kpairHF pv q) (pairHF (pairHF pv pv) (pairHF pv pv)) =
        pairHF (pairHF pv q) (pairHF pv q) := by
      apply memHF_ext_iff
      intro a
      rw [memHF_diff, memHF_pair]
      unfold kpairHF
      rw [memHF_pair]
      constructor
      · rintro ⟨h1 | h1, h2⟩
        · have ht : memHF a (pairHF (pairHF pv pv) (pairHF pv pv)) = true :=
            (memHF_pair _ _ _).2 (Or.inl h1)
          rw [ht] at h2
          exact False.elim (Bool.false_ne_true h2.symm)
        · exact Or.inl h1
      · rintro (ha | ha) <;> rw [ha]
        · refine ⟨Or.inr rfl, ?_⟩
          cases hm : memHF (pairHF pv q) (pairHF (pairHF pv pv) (pairHF pv pv)) with
          | false => rfl
          | true =>
              rcases (memHF_pair _ _ _).1 hm with h1 | h2
              · exact False.elim (hne h1)
              · exact False.elim (hne h2)
        · refine ⟨Or.inr rfl, ?_⟩
          cases hm : memHF (pairHF pv q) (pairHF (pairHF pv pv) (pairHF pv pv)) with
          | false => rfl
          | true =>
              rcases (memHF_pair _ _ _).1 hm with h1 | h2
              · exact False.elim (hne h1)
              · exact False.elim (hne h2)
    have hrem_ne : pairHF (pairHF pv q) (pairHF pv q) ≠ 0 := by
      intro h0
      have hm : memHF (pairHF pv q) 0 = true := by
        rw [← h0]
        exact (memHF_pair _ _ _).2 (Or.inl rfl)
      rw [memHF_zero] at hm
      exact Bool.false_ne_true hm
    rw [hrem, if_neg hrem_ne, unionHF_single]
    have hdiff : diffHF (pairHF pv q) (pairHF pv pv) = pairHF q q := by
      apply memHF_ext_iff
      intro a
      rw [memHF_diff, memHF_pair, memHF_pair]
      constructor
      · rintro ⟨ha | ha, h2⟩
        · have ht : memHF a (pairHF pv pv) = true := (memHF_pair _ _ _).2 (Or.inl ha)
          rw [ht] at h2
          exact False.elim (Bool.false_ne_true h2.symm)
        · exact Or.inl ha
      · rintro (ha | ha) <;> rw [ha]
        · refine ⟨Or.inr rfl, ?_⟩
          cases hm : memHF q (pairHF pv pv) with
          | false => rfl
          | true =>
              rcases (memHF_pair _ _ _).1 hm with h1 | h2
              · exact False.elim (hqp h1)
              · exact False.elim (hqp h2)
        · refine ⟨Or.inr rfl, ?_⟩
          cases hm : memHF q (pairHF pv pv) with
          | false => rfl
          | true =>
              rcases (memHF_pair _ _ _).1 hm with h1 | h2
              · exact False.elim (hqp h1)
              · exact False.elim (hqp h2)
    rw [hdiff, unionHF_single]

/-- Given `g : PRSet (k + 1)`, `prImage g : PRSet (k + 1)` maps `(vec, target)` to
`{g(vec, z) | z ∈_HF target}`. -/
private def prImage {k : Nat} (g : PRSet (k + 1)) : PRSet (k + 1) :=
  let gLift : PRSet (k + 3) :=
    PRSet.comp g (fun i =>
      if h : i.1 < k then PRSet.proj ⟨i.1, by omega⟩
      else PRSet.proj ⟨k + 1, by omega⟩)
  let step : PRSet (k + 3) :=
    prIfEq (PRSet.proj ⟨k + 1, by omega⟩) (PRSet.proj ⟨k, by omega⟩)
      (PRSet.proj ⟨k + 2, by omega⟩) gLift
  let hRec : PRSet (k + 2) := PRSet.epsRec step
  PRSet.comp hRec (fun i =>
    if h : i.1 < k then PRSet.proj ⟨i.1, Nat.lt_succ_of_lt h⟩
    else PRSet.proj ⟨k, Nat.lt_succ_self k⟩)

private theorem memHF_eval_prImage {k : Nat} (g : PRSet (k + 1)) (v : Fin (k + 1) → Nat) (a : Nat) :
    memHF a (evalPRSet (prImage g) v) = true ↔
      ∃ z : Nat, memHF z (v ⟨k, Nat.lt_succ_self k⟩) = true ∧
        a = evalPRSet g (fun i => if h : i.1 < k then v ⟨i.1, Nat.lt_succ_of_lt h⟩ else z) := by
  let target := v ⟨k, Nat.lt_succ_self k⟩
  let gLift : PRSet (k + 3) :=
    PRSet.comp g (fun i =>
      if h : i.1 < k then PRSet.proj ⟨i.1, by omega⟩
      else PRSet.proj ⟨k + 1, by omega⟩)
  let step : PRSet (k + 3) :=
    prIfEq (PRSet.proj ⟨k + 1, by omega⟩) (PRSet.proj ⟨k, by omega⟩)
      (PRSet.proj ⟨k + 2, by omega⟩) gLift
  let stepFn : Nat → Nat → Nat := fun x recSet =>
    evalPRSet step (fun i =>
      if h : i.1 < k + 1 then
        (if h2 : i.1 < k then v ⟨i.1, Nat.lt_succ_of_lt h2⟩ else target)
      else if i.1 = k + 1 then x
      else recSet)
  have hstep_eval : ∀ x recSet,
      stepFn x recSet =
        if x = target then recSet
        else evalPRSet g (fun i => if h : i.1 < k then v ⟨i.1, Nat.lt_succ_of_lt h⟩ else x) := by
    intro x recSet
    let w : Fin (k + 3) → Nat := fun i =>
      if h : i.1 < k + 1 then
        (if h2 : i.1 < k then v ⟨i.1, Nat.lt_succ_of_lt h2⟩ else target)
      else if i.1 = k + 1 then x
      else recSet
    have hwx : w ⟨k + 1, by omega⟩ = x := by
      simp [w]
    have hwt : w ⟨k, by omega⟩ = target := by
      simp [w]
    have hwrec : w ⟨k + 2, by omega⟩ = recSet := by
      dsimp [w]
      rw [if_neg (by omega), if_neg (by omega)]
    change evalPRSet step w = _
    simp only [step, eval_prIfEq, evalPRSet, hwx, hwt, hwrec]
    by_cases hxt : x = target
    · simp [hxt]
    · simp only [hxt, ↓reduceIte, gLift, evalPRSet]
      congr 1
      funext i
      by_cases hi : i.1 < k
      · simp only [hi, ↓reduceDIte, evalPRSet]
        simp [w, hi, Nat.lt_succ_of_lt hi]
      · simp only [hi, ↓reduceDIte, evalPRSet, hwx]
  have hmain : evalPRSet (prImage g) v = evalEpsRec stepFn target := by
    simp only [prImage, evalPRSet, stepFn, step, gLift, target]
    congr 1
    · funext x recSet
      congr 1
      funext i
      by_cases h1 : i.1 < k + 1
      · by_cases h2 : i.1 < k
        · simp [h1, h2, evalPRSet]
        · simp [h1, h2, evalPRSet]
      · simp [h1]
    · rw [dif_neg (by omega)]
      rfl
  rw [hmain, evalEpsRec_unfold, hstep_eval, if_pos rfl, memHF_collectImage_evalEpsRec]
  constructor
  · rintro ⟨z, hzt, rfl⟩
    have hne : z ≠ target := Nat.ne_of_lt (memHF_lt z target hzt)
    rw [evalEpsRec_unfold, hstep_eval, if_neg hne]
    exact ⟨z, hzt, rfl⟩
  · rintro ⟨z, hzt, rfl⟩
    refine ⟨z, hzt, ?_⟩
    have hne : z ≠ target := Nat.ne_of_lt (memHF_lt z target hzt)
    rw [evalEpsRec_unfold, hstep_eval, if_neg hne]

private def prLookupPrev {k : Nat} : PRSet (k + 2) :=
  -- Inputs: (vec : Fin k, p : Nat, rec : Nat) -> union (union (Image (fun u => if {p} ∈ u then {kpairSnd p u} else 0) rec))
  let filterFn : PRSet (k + 2) :=
    prCond (prSingle (PRSet.proj ⟨k, by omega⟩)) (PRSet.proj ⟨k + 1, by omega⟩)
      (prSingle (prKPairSnd (PRSet.proj ⟨k, by omega⟩) (PRSet.proj ⟨k + 1, by omega⟩)))
      (PRSet.empty (k + 2))
  prUnion (prUnion (prImage filterFn))

private theorem eval_prLookupPrev {k : Nat} (v : Fin k → Nat) (p rec q : Nat)
    (hmem : memHF (kpairHF p q) rec = true)
    (huniq : ∀ u : Nat, memHF u rec = true → memHF (pairHF p p) u = true → u = kpairHF p q) :
    evalPRSet (prLookupPrev (k := k))
      (fun i => if h : i.1 < k then v ⟨i.1, h⟩ else if i.1 = k then p else rec) = q := by
  let w : Fin (k + 2) → Nat :=
    fun i => if h : i.1 < k then v ⟨i.1, h⟩ else if i.1 = k then p else rec
  let filterFn : PRSet (k + 2) :=
    prCond (prSingle (PRSet.proj ⟨k, by omega⟩)) (PRSet.proj ⟨k + 1, by omega⟩)
      (prSingle (prKPairSnd (PRSet.proj ⟨k, by omega⟩) (PRSet.proj ⟨k + 1, by omega⟩)))
      (PRSet.empty (k + 2))
  have hImg : ∀ a : Nat,
      memHF a (unionHF (evalPRSet (prImage filterFn) w)) = true ↔ a = q := by
    intro a
    rw [memHF_union]
    constructor
    · rintro ⟨y, hy, hay⟩
      rcases (memHF_eval_prImage filterFn w y).1 hy with ⟨u, hurec, rfl⟩
      have hrec_eq : w ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ = rec := by dsimp [w]; rw [dif_neg (by omega), if_neg (by omega)]
      rw [hrec_eq] at hurec
      let w' : Fin (k + 2) → Nat := fun i =>
        if h : i.1 < k + 1 then w ⟨i.1, Nat.lt_succ_of_lt h⟩ else u
      have hw'p : w' ⟨k, by omega⟩ = p := by simp [w', w]
      have hw'u : w' ⟨k + 1, by omega⟩ = u := by simp [w']
      change memHF a (evalPRSet filterFn w') = true at hay
      simp only [filterFn, eval_prCond, eval_prSingle, evalPRSet, hw'p, hw'u] at hay
      cases hpu : memHF (pairHF p p) u with
      | false =>
          rw [hpu] at hay
          simp [memHF_zero] at hay
      | true =>
          rw [hpu] at hay
          simp only [↓reduceIte] at hay
          have hu_eq : u = kpairHF p q := huniq u hurec hpu
          have hsnd : evalPRSet (prKPairSnd (PRSet.proj ⟨k, by omega⟩) (PRSet.proj ⟨k + 1, by omega⟩)) w' = q := by
            apply eval_prKPairSnd
            simp [evalPRSet, hw'p, hw'u, hu_eq]
          rw [hsnd] at hay
          rcases (memHF_pair q q a).1 hay with rfl | rfl <;> rfl
    · intro ha
      rw [ha]
      refine ⟨pairHF q q, ?_, (memHF_pair q q q).2 (Or.inl rfl)⟩
      rw [memHF_eval_prImage]
      have hrec_eq : w ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ = rec := by dsimp [w]; rw [dif_neg (by omega), if_neg (by omega)]
      refine ⟨kpairHF p q, by rw [hrec_eq]; exact hmem, ?_⟩
      let w' : Fin (k + 2) → Nat := fun i =>
        if h : i.1 < k + 1 then w ⟨i.1, Nat.lt_succ_of_lt h⟩ else kpairHF p q
      have hw'p : w' ⟨k, by omega⟩ = p := by simp [w', w]
      have hw'u : w' ⟨k + 1, by omega⟩ = kpairHF p q := by simp [w']
      change pairHF q q = evalPRSet filterFn w'
      simp only [filterFn, eval_prCond, eval_prSingle, evalPRSet, hw'p, hw'u]
      have hpu : memHF (pairHF p p) (kpairHF p q) = true := (memHF_single_kpair p p q).2 rfl
      rw [hpu, if_pos rfl]
      have hsnd : evalPRSet (prKPairSnd (PRSet.proj ⟨k, by omega⟩) (PRSet.proj ⟨k + 1, by omega⟩)) w' = q := by
        apply eval_prKPairSnd
        simp [evalPRSet, hw'p, hw'u]
      rw [hsnd]
  have hU : unionHF (evalPRSet (prImage filterFn) w) = pairHF q q := by
    apply memHF_ext_iff
    intro a
    rw [hImg a, memHF_pair]
    exact ⟨fun h => Or.inl h, fun h => h.elim id id⟩
  change unionHF (unionHF (evalPRSet (prImage filterFn) w)) = q
  rw [hU, unionHF_single]

private theorem fin_exists_fun :
    ∀ {m : Nat} {α : Type} {P : Fin m → α → Prop},
      (∀ j : Fin m, ∃ a, P j a) → ∃ F : Fin m → α, ∀ j : Fin m, P j (F j)
  | 0, _, _, _ => ⟨fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩
  | m + 1, _, P, hex => by
      rcases fin_exists_fun
        (P := fun j : Fin m => P ⟨j.1, Nat.lt_succ_of_lt j.2⟩)
        (fun j => hex ⟨j.1, Nat.lt_succ_of_lt j.2⟩) with ⟨F', hF'⟩
      rcases hex ⟨m, Nat.lt_succ_self m⟩ with ⟨am, ham⟩
      refine ⟨fun j => if h : j.1 < m then F' ⟨j.1, h⟩ else am, fun j => ?_⟩
      by_cases hj : j.1 < m
      · simp only [hj, ↓reduceDIte]
        exact hF' ⟨j.1, hj⟩
      · simp only [hj, ↓reduceDIte]
        have hj2 := j.2
        have hjm : j = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by dsimp; omega)
        rw [hjm]
        exact ham

private theorem prNat_to_prSet :
    ∀ {k : Nat} (f : PRNat k), ∃ F : PRSet k,
      ∀ v : Fin k → Nat, evalPRSet F (fun i => vnOrd (v i)) = vnOrd (evalPRNat f v)
  | 0, PRNat.zero => ⟨PRSet.empty 0, fun _ => rfl⟩
  | 1, PRNat.succ =>
      ⟨prSucc (PRSet.proj ⟨0, by decide⟩), fun v => by
        rw [eval_prSucc]
        rfl⟩
  | _, PRNat.proj i => ⟨PRSet.proj i, fun _ => by simp [evalPRSet, evalPRNat]⟩
  | k, PRNat.comp g hs => by
      rcases prNat_to_prSet g with ⟨G, hG⟩
      rcases fin_exists_fun (fun j => prNat_to_prSet (hs j)) with ⟨Hs, hHsEq⟩
      refine ⟨PRSet.comp G Hs, fun v => ?_⟩
      simp only [evalPRSet, evalPRNat]
      have hfun : (fun j => evalPRSet (Hs j) (fun i => vnOrd (v i))) =
          (fun j => vnOrd (evalPRNat (hs j) v)) := by
        funext j
        exact hHsEq j v
      rw [hfun, hG]
  | k + 1, PRNat.prec base step => by
      rcases prNat_to_prSet base with ⟨B, hB⟩
      rcases prNat_to_prSet step with ⟨S, hS⟩
      -- Build epsRec stepH on (vec : Fin k, y : Nat, rec : Nat)
      let yProj : PRSet (k + 2) := PRSet.proj ⟨k, by omega⟩
      let recProj : PRSet (k + 2) := PRSet.proj ⟨k + 1, by omega⟩
      let pExpr : PRSet (k + 2) := prUnion yProj
      let prevExpr : PRSet (k + 2) :=
        PRSet.comp (prLookupPrev (k := k)) (fun i =>
          if h : i.1 < k then PRSet.proj ⟨i.1, by omega⟩
          else if i.1 = k then pExpr
          else recProj)
      let bLift : PRSet (k + 2) :=
        PRSet.comp B (fun i => PRSet.proj ⟨i.1, by omega⟩)
      let sLift : PRSet (k + 2) :=
        PRSet.comp S (fun i =>
          if h : i.1 < k then PRSet.proj ⟨i.1, by omega⟩
          else if i.1 = k then pExpr
          else prevExpr)
      let stepH : PRSet (k + 2) :=
        prIfEq yProj (PRSet.empty (k + 2))
          (prKPair (PRSet.empty (k + 2)) bLift)
          (prKPair yProj sLift)
      let H : PRSet (k + 1) := PRSet.epsRec stepH
      let F : PRSet (k + 1) := prKPairSnd (PRSet.proj ⟨k, Nat.lt_succ_self k⟩) H
      refine ⟨F, fun v => ?_⟩
      let u : Fin k → Nat := fun i => v ⟨i.1, Nat.lt_succ_of_lt i.2⟩
      let n : Nat := v ⟨k, Nat.lt_succ_self k⟩
      let stepFn : Nat → Nat → Nat := fun y recSet =>
        evalPRSet stepH (fun i =>
          if h : i.1 < k then vnOrd (u ⟨i.1, h⟩)
          else if i.1 = k then y
          else recSet)
      have hH_rec : ∀ m : Nat,
          evalEpsRec stepFn (vnOrd m) =
            kpairHF (vnOrd m) (vnOrd (evalPRNatRec (evalPRNat base) (evalPRNat step) u m)) := by
        intro m
        induction m using Nat.strongRecOn with
        | ind m ih =>
            cases m with
            | zero =>
                rw [evalEpsRec_unfold]
                let w0 : Fin (k + 2) → Nat := fun i =>
                  if h : i.1 < k then vnOrd (u ⟨i.1, h⟩)
                  else if i.1 = k then 0
                  else collectImage 0 0 (fun j _ => evalEpsRec stepFn j)
                change evalPRSet stepH w0 = kpairHF 0 (vnOrd (evalPRNat base u))
                have hwy0 : evalPRSet yProj w0 = 0 := by simp [yProj, evalPRSet, w0]
                have hbv : evalPRSet bLift w0 = vnOrd (evalPRNat base u) := by
                  simp only [bLift, evalPRSet]
                  have hfn : (fun i : Fin k => w0 ⟨i.1, by omega⟩) = (fun i => vnOrd (u i)) := by
                    funext i
                    simp [w0, i.2]
                  rw [hfn, hB]
                simp only [stepH, eval_prIfEq, eval_prKPair, hwy0, evalPRSet, ↓reduceIte, hbv]
            | succ m =>
                rw [evalEpsRec_unfold]
                let recSet := collectImage (vnOrd (m + 1)) (vnOrd (m + 1)) (fun j _ => evalEpsRec stepFn j)
                have hne0 : vnOrd (m + 1) ≠ 0 := by
                  intro h0
                  have hm : memHF (vnOrd m) 0 = true := by
                    rw [← h0]
                    exact (memHF_vnOrd (m + 1) (vnOrd m)).2 ⟨m, Nat.lt_succ_self m, rfl⟩
                  rw [memHF_zero] at hm
                  exact Bool.false_ne_true hm
                let w : Fin (k + 2) → Nat := fun i =>
                  if h : i.1 < k then vnOrd (u ⟨i.1, h⟩)
                  else if i.1 = k then vnOrd (m + 1)
                  else recSet
                have hwy : evalPRSet yProj w = vnOrd (m + 1) := by simp [yProj, evalPRSet, w]
                have hwp : evalPRSet pExpr w = vnOrd m := by
                  simp only [pExpr, eval_prUnion, hwy]
                  exact unionHF_vnOrd_succ m
                have hwrec : evalPRSet recProj w = recSet := by dsimp [recProj, evalPRSet, w]; rw [dif_neg (by omega), if_neg (by omega)]
                have hmem_m : memHF (kpairHF (vnOrd m)
                    (vnOrd (evalPRNatRec (evalPRNat base) (evalPRNat step) u m))) recSet = true := by
                  rw [memHF_collectImage_evalEpsRec]
                  refine ⟨vnOrd m, (memHF_vnOrd (m + 1) (vnOrd m)).2 ⟨m, Nat.lt_succ_self m, rfl⟩, ?_⟩
                  exact (ih m (Nat.lt_succ_self m)).symm
                have huniq_m : ∀ x : Nat, memHF x recSet = true →
                    memHF (pairHF (vnOrd m) (vnOrd m)) x = true →
                    x = kpairHF (vnOrd m) (vnOrd (evalPRNatRec (evalPRNat base) (evalPRNat step) u m)) := by
                  intro x hx hpx
                  rcases (memHF_collectImage_evalEpsRec stepFn (vnOrd (m + 1)) x).1 hx with ⟨z, hz, rfl⟩
                  rcases (memHF_vnOrd (m + 1) z).1 hz with ⟨j, hjm, rfl⟩
                  rw [ih j hjm] at hpx ⊢
                  have hjm_eq : vnOrd j = vnOrd m := (memHF_single_kpair _ _ _).1 hpx
                  have hjeq : j = m := vnOrd_inj j m hjm_eq
                  subst hjeq
                  rfl
                have hprev : evalPRSet prevExpr w =
                    vnOrd (evalPRNatRec (evalPRNat base) (evalPRNat step) u m) := by
                  simp only [prevExpr, evalPRSet]
                  have hfn : (fun i : Fin (k + 2) =>
                      evalPRSet (if h : i.1 < k then PRSet.proj ⟨i.1, by omega⟩
                        else if i.1 = k then pExpr else recProj) w) =
                      (fun i : Fin (k + 2) =>
                        if h : i.1 < k then vnOrd (u ⟨i.1, h⟩)
                        else if i.1 = k then vnOrd m else recSet) := by
                    funext i
                    by_cases h1 : i.1 < k
                    · simp [h1, evalPRSet, w]
                    · by_cases h2 : i.1 = k
                      · simp [h2, hwp]
                      · simp [h1, h2, hwrec]
                  rw [hfn]
                  exact eval_prLookupPrev (fun i => vnOrd (u i)) (vnOrd m) recSet
                    (vnOrd (evalPRNatRec (evalPRNat base) (evalPRNat step) u m)) hmem_m huniq_m
                have hsval : evalPRSet sLift w =
                    vnOrd (evalPRNatRec (evalPRNat base) (evalPRNat step) u (m + 1)) := by
                  simp only [sLift, evalPRSet, evalPRNatRec]
                  have hfn : (fun i : Fin (k + 2) =>
                      evalPRSet (if h : i.1 < k then PRSet.proj ⟨i.1, by omega⟩
                        else if i.1 = k then pExpr else prevExpr) w) =
                      (fun i : Fin (k + 2) => vnOrd (
                        if h : i.1 < k then u ⟨i.1, h⟩
                        else if i.1 = k then m
                        else evalPRNatRec (evalPRNat base) (evalPRNat step) u m)) := by
                    funext i
                    by_cases h1 : i.1 < k
                    · simp [h1, evalPRSet, w]
                    · by_cases h2 : i.1 = k
                      · simp [h2, hwp]
                      · simp [h1, h2, hprev]
                  rw [hfn, hS]
                change evalPRSet stepH w = _
                simp only [stepH, eval_prIfEq, eval_prKPair, hwy, evalPRSet, hne0, ↓reduceIte, hsval]
      have hH_v : evalPRSet H (fun i => vnOrd (v i)) =
          kpairHF (vnOrd n) (vnOrd (evalPRNatRec (evalPRNat base) (evalPRNat step) u n)) := by
        simp only [H, evalPRSet]
        have hstep_eq : (fun y recSet =>
            evalPRSet stepH (fun i =>
              if h : i.1 < k then vnOrd (v ⟨i.1, Nat.lt_succ_of_lt h⟩)
              else if i.1 = k then y else recSet)) = stepFn := rfl
        rw [hstep_eq]
        exact hH_rec n
      simp only [evalPRNat]
      apply eval_prKPairSnd
      simpa [evalPRSet, n] using hH_v

/-!
## Part 3: Properness / Ackermann Separation
-/

private theorem ack_gt_right : ∀ (m n : Nat), n < ack m n
  | 0, n => by
      simp only [ack]
      exact Nat.lt_succ_self n
  | m + 1, 0 => by
      simp only [ack]
      exact Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_of_lt (ack_gt_right m 1))
  | m + 1, n + 1 => by
      simp only [ack]
      have h1 : n + 1 ≤ ack (m + 1) n := ack_gt_right (m + 1) n
      exact Nat.lt_of_le_of_lt h1 (ack_gt_right m (ack (m + 1) n))

private theorem ack_strictMono_right (m n : Nat) : ack m n < ack m (n + 1) := by
  cases m with
  | zero =>
      simp only [ack]
      exact Nat.lt_succ_self (n + 1)
  | succ m =>
      simp only [ack]
      exact ack_gt_right m (ack (m + 1) n)

private theorem ack_mono_right {m n₁ n₂ : Nat} (h : n₁ ≤ n₂) : ack m n₁ ≤ ack m n₂ := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_of_lt (ack_strictMono_right m _))

private theorem ack_succ_le_left (m : Nat) : ∀ n : Nat, ack m (n + 1) ≤ ack (m + 1) n
  | 0 => by
      simp only [ack]
      exact Nat.le_refl _
  | n + 1 => by
      simp only [ack]
      have h1 : n + 2 ≤ ack (m + 1) n := by
        induction n with
        | zero =>
            simp only [ack]
            exact ack_gt_right m 1
        | succ k ih =>
            exact Nat.le_trans (Nat.succ_le_succ ih) (ack_strictMono_right (m + 1) k)
      exact ack_mono_right h1

private theorem ack_mono_left {m₁ m₂ : Nat} (n : Nat) (h : m₁ ≤ m₂) : ack m₁ n ≤ ack m₂ n := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih =>
      exact Nat.le_trans ih
        (Nat.le_trans (Nat.le_of_lt (ack_strictMono_right _ n)) (ack_succ_le_left _ n))

private theorem ack_one : ∀ x : Nat, ack 1 x = x + 2
  | 0 => by simp [ack]
  | x + 1 => by simp [ack, ack_one x]

private theorem ack_two_ge_double : ∀ n : Nat, 2 * n ≤ ack 2 n
  | 0 => Nat.zero_le _
  | n + 1 => by
      have ih := ack_two_ge_double n
      have hstep : ack 2 (n + 1) = ack 1 (ack 2 n) := by simp [ack]
      rw [hstep, ack_one]
      omega

private theorem le_maxTuple : ∀ {k : Nat} (v : Fin k → Nat) (i : Fin k), v i ≤ maxTuple v
  | 0, _, i => Fin.elim0 i
  | k + 1, v, i => by
      simp only [maxTuple]
      by_cases hi : i.1 < k
      · have h1 := le_maxTuple (fun j : Fin k => v ⟨j.1, Nat.lt_succ_of_lt j.2⟩) ⟨i.1, hi⟩
        exact Nat.le_trans h1 (Nat.le_max_left _ _)
      · have hi2 := i.2
        have heq : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by dsimp; omega)
        rw [heq]
        exact Nat.le_max_right _ _

private theorem maxTuple_le : ∀ {k : Nat} (v : Fin k → Nat) (M : Nat),
    (∀ i : Fin k, v i ≤ M) → maxTuple v ≤ M
  | 0, _, _, _ => Nat.zero_le _
  | k + 1, v, M, h => by
      simp only [maxTuple]
      exact Nat.max_le.2 ⟨maxTuple_le _ M (fun i => h ⟨i.1, Nat.lt_succ_of_lt i.2⟩),
        h ⟨k, Nat.lt_succ_self k⟩⟩

private theorem fin_exists_max :
    ∀ {m : Nat} {P : Fin m → Nat → Prop},
      (∀ j r₁ r₂, r₁ ≤ r₂ → P j r₁ → P j r₂) →
      (∀ j : Fin m, ∃ r, P j r) →
      ∃ R, ∀ j : Fin m, P j R
  | 0, _, _, _ => ⟨0, fun j => Fin.elim0 j⟩
  | m + 1, P, hmono, hex => by
      rcases fin_exists_max
        (P := fun j : Fin m => P ⟨j.1, Nat.lt_succ_of_lt j.2⟩)
        (fun j => hmono ⟨j.1, Nat.lt_succ_of_lt j.2⟩)
        (fun j => hex ⟨j.1, Nat.lt_succ_of_lt j.2⟩) with ⟨R₁, hR₁⟩
      rcases hex ⟨m, Nat.lt_succ_self m⟩ with ⟨R₂, hR₂⟩
      refine ⟨Nat.max R₁ R₂, fun j => ?_⟩
      by_cases hj : j.1 < m
      · exact hmono j R₁ _ (Nat.le_max_left R₁ R₂) (hR₁ ⟨j.1, hj⟩)
      · have hj2 := j.2
        have heq : j = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by dsimp; omega)
        rw [heq]
        exact hmono _ R₂ _ (Nat.le_max_right R₁ R₂) hR₂

private theorem prNat_ack_bounded :
    ∀ {k : Nat} (f : PRNat k), ∃ R : Nat, ∀ v : Fin k → Nat,
      evalPRNat f v < ack R (maxTuple v)
  | 0, PRNat.zero => ⟨0, fun _ => by simp [evalPRNat, maxTuple, ack]⟩
  | 1, PRNat.succ =>
      ⟨1, fun v => by
        simp only [evalPRNat, maxTuple, Nat.zero_max, ack_one]
        omega⟩
  | _, PRNat.proj i =>
      ⟨0, fun v => by
        simp only [evalPRNat]
        exact Nat.lt_of_le_of_lt (le_maxTuple v i) (ack_gt_right 0 (maxTuple v))⟩
  | k, PRNat.comp g hs => by
      rcases prNat_ack_bounded g with ⟨Rg, hRg⟩
      have hHs : ∃ Rh : Nat, ∀ (j : Fin _) (v : Fin k → Nat),
          evalPRNat (hs j) v < ack Rh (maxTuple v) := by
        apply fin_exists_max
        · intro j r₁ r₂ hr h v
          exact Nat.lt_of_lt_of_le (h v) (ack_mono_left (maxTuple v) hr)
        · intro j
          exact prNat_ack_bounded (hs j)
      rcases hHs with ⟨Rh, hRh⟩
      let K := Nat.max Rg Rh
      refine ⟨K + 2, fun v => ?_⟩
      simp only [evalPRNat]
      have hmax : maxTuple (fun j => evalPRNat (hs j) v) ≤ ack K (maxTuple v) := by
        apply maxTuple_le
        intro j
        exact Nat.le_trans (Nat.le_of_lt (hRh j v)) (ack_mono_left _ (Nat.le_max_right Rg Rh))
      have h1 : evalPRNat g (fun j => evalPRNat (hs j) v) <
          ack K (ack K (maxTuple v)) := by
        exact Nat.lt_of_lt_of_le (hRg _)
          (Nat.le_trans (ack_mono_left _ (Nat.le_max_left Rg Rh)) (ack_mono_right hmax))
      have h2 : ack K (ack K (maxTuple v)) ≤ ack (K + 1) (maxTuple v + 1) := by
        simp only [ack]
        exact ack_mono_right (ack_mono_left _ (Nat.le_succ K))
      have h3 : ack (K + 1) (maxTuple v + 1) ≤ ack (K + 2) (maxTuple v) :=
        ack_succ_le_left (K + 1) (maxTuple v)
      exact Nat.lt_of_lt_of_le h1 (Nat.le_trans h2 h3)
  | k + 1, PRNat.prec base step => by
      rcases prNat_ack_bounded base with ⟨Rb, hRb⟩
      rcases prNat_ack_bounded step with ⟨Rs, hRs⟩
      let K := Nat.max Rb Rs
      have hrec : ∀ (u : Fin k → Nat) (n : Nat),
          evalPRNatRec (evalPRNat base) (evalPRNat step) u n <
            ack (K + 1) (maxTuple u + n) := by
        intro u n
        induction n with
        | zero =>
            simp only [evalPRNatRec, Nat.add_zero]
            have h1 : evalPRNat base u < ack K (maxTuple u) :=
              Nat.lt_of_lt_of_le (hRb u) (ack_mono_left _ (Nat.le_max_left Rb Rs))
            exact Nat.lt_of_lt_of_le h1 (ack_mono_left _ (Nat.le_succ K))
        | succ n ih =>
            simp only [evalPRNatRec]
            let prev := evalPRNatRec (evalPRNat base) (evalPRNat step) u n
            let w : Fin (k + 2) → Nat := fun i =>
              if h : i.1 < k then u ⟨i.1, h⟩ else if i.1 = k then n else prev
            have hw : maxTuple w ≤ ack (K + 1) (maxTuple u + n) := by
              apply maxTuple_le
              intro i
              simp only [w]
              by_cases h1 : i.1 < k
              · simp only [h1, ↓reduceDIte]
                exact Nat.le_trans (le_maxTuple u ⟨i.1, h1⟩)
                  (Nat.le_trans (Nat.le_add_right _ n) (Nat.le_of_lt (ack_gt_right _ _)))
              · by_cases h2 : i.1 = k
                · rw [dif_neg h1, if_pos h2]
                  exact Nat.le_trans (Nat.le_add_left n _) (Nat.le_of_lt (ack_gt_right _ _))
                · rw [dif_neg h1, if_neg h2]
                  exact Nat.le_of_lt ih
            have hs : evalPRNat step w < ack K (ack (K + 1) (maxTuple u + n)) :=
              Nat.lt_of_lt_of_le (hRs w)
                (Nat.le_trans (ack_mono_left _ (Nat.le_max_right Rb Rs)) (ack_mono_right hw))
            have hack : ack K (ack (K + 1) (maxTuple u + n)) =
                ack (K + 1) (maxTuple u + (n + 1)) := by
              rw [← Nat.add_assoc]
              simp only [ack]
            rw [← hack]
            exact hs
      refine ⟨K + 3, fun v => ?_⟩
      simp only [evalPRNat]
      let u : Fin k → Nat := fun i => v ⟨i.1, Nat.lt_succ_of_lt i.2⟩
      let n : Nat := v ⟨k, Nat.lt_succ_self k⟩
      have h1 : evalPRNatRec (evalPRNat base) (evalPRNat step) u n <
          ack (K + 1) (maxTuple u + n) := hrec u n
      have hsum : maxTuple u + n ≤ 2 * maxTuple v := by
        have hmu : maxTuple u ≤ maxTuple v := Nat.le_max_left _ _
        have hn : n ≤ maxTuple v := Nat.le_max_right _ _
        omega
      have h2 : ack (K + 1) (maxTuple u + n) ≤ ack (K + 1) (ack (K + 2) (maxTuple v)) := by
        apply ack_mono_right
        exact Nat.le_trans hsum
          (Nat.le_trans (ack_two_ge_double (maxTuple v)) (ack_mono_left _ (by omega)))
      have h3 : ack (K + 1) (ack (K + 2) (maxTuple v)) ≤ ack (K + 3) (maxTuple v) := by
        have hstep : ack (K + 1) (ack (K + 2) (maxTuple v)) = ack (K + 2) (maxTuple v + 1) := by
          simp only [ack]
        rw [hstep]
        exact ack_succ_le_left (K + 2) (maxTuple v)
      exact Nat.lt_of_lt_of_le h1 (Nat.le_trans h2 h3)

private theorem ack_diag_not_prNat :
    ¬ ∃ f : PRNat 1, ∀ n : Nat, evalPRNat f (fun _ => n) = ack n n := by
  rintro ⟨f, hf⟩
  rcases prNat_ack_bounded f with ⟨R, hR⟩
  have h1 := hR (fun _ => R)
  have hm : maxTuple (fun _ : Fin 1 => R) = R := by
    simp [maxTuple]
  rw [hf R, hm] at h1
  exact Nat.lt_irrefl (ack R R) h1

end OMA.P_mo_194415

theorem OMA.solution : type_of% @OMA.S_mo_194415.main :=
  ⟨⟨OMA.P_mo_194415.memHF_ext,
    OMA.P_mo_194415.memHF_zero,
    OMA.P_mo_194415.memHF_pair,
    OMA.P_mo_194415.memHF_union,
    OMA.P_mo_194415.memHF_diff,
    OMA.P_mo_194415.memHF_lt,
    OMA.P_mo_194415.vnOrd_inj,
    OMA.P_mo_194415.memHF_vnOrd,
    OMA.P_mo_194415.unionHF_vnOrd_succ⟩,
   fun _ f => OMA.P_mo_194415.prNat_to_prSet f,
   ⟨fun _ f => OMA.P_mo_194415.prNat_ack_bounded f,
    OMA.P_mo_194415.ack_diag_not_prNat⟩⟩
