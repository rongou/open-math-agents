import OMAStatements.S_mo_272620
import Mathlib

namespace OMA.Mo272620
open OMA.S_mo_272620

private theorem mutation {V : Type} [DecidableEq V] (S : Seed V) (k : V)
    (hS : ValidSeed S) (hk : S.isFrozen k = false) :
    ValidSeed (mutateSeed S k) ∧ mutateSeed (mutateSeed S k) k = S := by
  have neg_even (x : ℤ) (h : x % 2 = 0) : (-x) / 2 = -(x / 2) := by omega
  have row_even (v : V) : S.eps2 k v % 2 = 0 := by
    have := hS.2 v k hk
    have := hS.1 k v
    omega
  have step (u v : V) (hu : u ≠ k) (hv : v ≠ k) :
      (mutateSeed S k).eps2 u v = S.eps2 u v +
        (if 0 ≤ S.eps2 u k then (S.eps2 u k / 2) * max 0 (S.eps2 k v)
         else (S.eps2 u k / 2) * max 0 (-S.eps2 k v)) := by
    simp [mutateSeed, mutateEps2, hu, hv, add_ite]
  have col (u : V) : (mutateSeed S k).eps2 u k = -S.eps2 u k := by
    simp [mutateSeed, mutateEps2]
  have row (v : V) : (mutateSeed S k).eps2 k v = -S.eps2 k v := by
    simp [mutateSeed, mutateEps2]
  have corr (a b : ℤ) (ha : a % 2 = 0) (hb : b % 2 = 0) :
      (if 0 ≤ a then (a / 2) * max 0 b else (a / 2) * max 0 (-b)) =
      -(if 0 ≤ -b then ((-b) / 2) * max 0 (-a) else ((-b) / 2) * max 0 a) := by
    rw [neg_even _ hb]
    have ea : a = 2 * (a / 2) := by omega
    have eb : b = 2 * (b / 2) := by omega
    have prod : (a / 2) * b = (b / 2) * a := calc
      _ = (a / 2) * (2 * (b / 2)) := congrArg (fun x => (a / 2) * x) eb
      _ = (b / 2) * (2 * (a / 2)) := by ring
      _ = _ := congrArg (fun x => (b / 2) * x) ea.symm
    rcases lt_trichotomy a 0 with h | h | h <;>
      rcases lt_trichotomy b 0 with i | i | i
    all_goals
      first
      | subst a; simp
      | subst b; simp
      | have a' : (0 ≤ a) ↔ 0 < a := by omega
        have b' : (0 ≤ -b) ↔ b < 0 := by omega
        have an : (0 ≤ -a) ↔ a ≤ 0 := by omega
        have bn : (0 ≤ -b) ↔ b ≤ 0 := by omega
        simp [a', b', h, i, not_lt_of_ge, not_lt_of_gt, le_of_lt,
          max_eq_left, max_eq_right, an, bn, le_neg, neg_le,
          show (a ≤ 0) ↔ a < 0 by omega, show (b ≤ 0) ↔ b < 0 by omega]
        all_goals nlinarith only [prod]
  constructor
  · constructor
    · intro u v
      by_cases hu : u = k
      · subst u
        rw [row, col, hS.1 k v]
      by_cases hv : v = k
      · subst v
        rw [col, row, hS.1 u k]
      rw [step u v hu hv, step v u hv hu, hS.1 v k, hS.1 k u,
        corr _ _ (hS.2 u k hk) (row_even v), hS.1 v u]
      ring
    · intro u v hv
      have e := hS.2 u v hv
      by_cases hu : u = k
      · subst u
        rw [row]
        omega
      by_cases h : v = k
      · subst v
        rw [col]
        omega
      rw [step u v hu h]
      have f := hS.2 k v hv
      split <;> rename_i hh
      · by_cases hb : 0 ≤ S.eps2 k v
        · rw [max_eq_right hb]
          rw [Int.add_emod, Int.mul_emod, f, mul_zero, e]
          decide
        · rw [max_eq_left (by omega), mul_zero, add_zero, e]
      · by_cases hb : 0 ≤ -S.eps2 k v
        · rw [max_eq_right hb]
          have fn : (-S.eps2 k v) % 2 = 0 := by omega
          rw [Int.add_emod, Int.mul_emod, fn, mul_zero, e]
          decide
        · rw [max_eq_left (by omega), mul_zero, add_zero, e]
  · have eq (u v : V) : (mutateSeed (mutateSeed S k) k).eps2 u v = S.eps2 u v := by
      by_cases h : u = k ∨ v = k
      · simp [mutateSeed, mutateEps2, h]
      have hu : u ≠ k := fun e => h (Or.inl e)
      have hv : v ≠ k := fun e => h (Or.inr e)
      change mutateEps2 (mutateSeed S k) k u v = _
      simp only [mutateEps2, h, if_false, col, row, step u v hu hv,
        neg_even _ (hS.2 u k hk), neg_neg]
      rcases lt_trichotomy (S.eps2 u k) 0 with a | a | a
      · have ha : ¬ 0 ≤ S.eps2 u k := by omega
        have hb : 0 ≤ -S.eps2 u k := by omega
        simp only [if_neg ha, if_pos hb]
        ring
      · simp [a]
      · have ha : 0 ≤ S.eps2 u k := by omega
        have hb : ¬ 0 ≤ -S.eps2 u k := by omega
        simp only [if_pos ha, if_neg hb]
        ring
    have e : (mutateSeed (mutateSeed S k) k).eps2 = S.eps2 :=
      funext fun u => funext (eq u)
    cases S
    simp only [mutateSeed] at e ⊢
    rw [e]

private theorem cartan_symm (a b : RootA3) : cartanA3 a b = cartanA3 b a := by
  cases a <;> cases b <;> rfl

private def hit (cur : RootA3 → ℕ) (u : RootA3 × ℕ) : ℤ :=
  if u.2 = cur u.1 then 1 else 0

private def potential (cur : RootA3 → ℕ) (u v : RootA3 × ℕ) : ℤ :=
  cartanA3 u.1 v.1 * (hit cur u * hit cur v)

private theorem elem_cross (r : RootA3) (s : Bool) (cur : RootA3 → ℕ)
    (u v : RootA3 × ℕ) (h : u.1 ≠ v.1) :
    elemEps2 r s cur u v =
      (if u.1 = r then letterSign s else -letterSign s) *
        (potential cur u v - potential (bumpCount cur r) u v) := by
  obtain ⟨a,i⟩ := u
  obtain ⟨b,j⟩ := v
  change a ≠ b at h
  by_cases ha : a = r
  · subst r
    simp [elemEps2, potential, hit, bumpCount, Ne.symm h]
    split_ifs <;> first | omega | simp_all [mul_comm]
  by_cases hb : b = r
  · subst r
    simp [elemEps2, potential, hit, bumpCount, ha, cartan_symm b a]
    split_ifs <;> first | omega | simp_all [mul_comm]
  · simp [elemEps2, potential, hit, bumpCount, ha, hb]

private theorem elem_same (r : RootA3) (s : Bool) (cur : RootA3 → ℕ)
    (a : RootA3) (i j : ℕ) :
    elemEps2 r s cur (a,i) (a,j) =
      if a = r ∧ i = cur a ∧ j = cur a + 1 then 2 * letterSign s
      else if a = r ∧ i = cur a + 1 ∧ j = cur a then -2 * letterSign s
      else 0 := by
  by_cases h : a = r
  · subst r
    simp [elemEps2]
  · simp [elemEps2, h]

private theorem elem_skew (r : RootA3) (s : Bool) (cur : RootA3 → ℕ)
    (u v : RootA3 × ℕ) :
    elemEps2 r s cur u v = -elemEps2 r s cur v u := by
  obtain ⟨a,i⟩ := u
  obtain ⟨b,j⟩ := v
  by_cases h : a = b
  · subst b
    rw [elem_same, elem_same]
    split_ifs <;> first | omega | simp_all
  · rw [elem_cross _ _ _ _ _ h, elem_cross _ _ _ _ _ (Ne.symm h)]
    have symm (c : RootA3 → ℕ) : potential c (b,j) (a,i) = potential c (a,i) (b,j) := by
      simp only [potential, cartan_symm b a]
      rw [mul_comm (hit c (b,j))]
    rw [symm, symm]
    by_cases ha : a = r
    · have hb : b ≠ r := fun e => h (ha.trans e.symm)
      simp [ha, hb]
    by_cases hb : b = r
    · simp [ha, hb]
    have eq : potential cur (a,i) (b,j) = potential (bumpCount cur r) (a,i) (b,j) := by
      simp [potential, hit, bumpCount, ha, hb]
    simp [eq]

private theorem word_skew (D : WordA3) (cur : RootA3 → ℕ) (u v : RootA3 × ℕ) :
    wordEps2Aux D cur u v = -wordEps2Aux D cur v u := by
  induction D generalizing cur with
  | nil => simp [wordEps2Aux]
  | cons l D ih =>
    obtain ⟨r,s⟩ := l
    simp only [wordEps2Aux]
    rw [elem_skew r s cur u v, ih]
    ring

private theorem next_count (D : WordA3) (cur : RootA3 → ℕ) (r a : RootA3) (s : Bool) :
    bumpCount cur r a + rootCount D a = cur a + rootCount ((r,s) :: D) a := by
  by_cases h : a = r
  · subst r
    simp [bumpCount, rootCount]
    omega
  · simp [bumpCount, rootCount, h, Ne.symm h]

private theorem word_parity (D : WordA3) (cur : RootA3 → ℕ) (u v : RootA3 × ℕ) :
    wordEps2Aux D cur u v % 2 =
      (if u.1 = v.1 then 0 else
        potential cur u v - potential (fun a => cur a + rootCount D a) u v) % 2 := by
  induction D generalizing cur with
  | nil => simp [wordEps2Aux, rootCount]
  | cons l D ih =>
    obtain ⟨r,s⟩ := l
    obtain ⟨a,i⟩ := u
    obtain ⟨b,j⟩ := v
    simp only [wordEps2Aux, Int.add_emod (a := elemEps2 r s cur (a,i) (b,j)), ih]
    by_cases h : a = b
    · subst b
      rw [elem_same]
      simp only [if_pos rfl]
      split_ifs <;> omega
    · have hc : (fun t => bumpCount cur r t + rootCount D t) =
          fun t => cur t + rootCount ((r,s) :: D) t :=
        funext fun t => next_count D cur r t s
      rw [hc, elem_cross _ _ _ _ _ h]
      simp only [if_neg h]
      cases s <;> by_cases hr : a = r <;> simp [hr, letterSign] <;> omega

private theorem word_valid (D : WordA3) : ValidSeed (wordSeed D) := by
  constructor
  · intro u v
    exact word_skew D _ _ _
  · intro u v hv
    have H : ¬ (v.val.2 = 0 ∨ v.val.2 = rootCount D v.val.1) := by
      simpa [wordSeed] using hv
    change wordEps2Aux D (fun _ => 0) u.val v.val % 2 = 0
    rw [word_parity]
    simp [potential, hit, not_or.mp H]

private theorem bump_swap (cur : RootA3 → ℕ) :
    bumpCount (bumpCount cur .eta) .gamma = bumpCount (bumpCount cur .gamma) .eta := by
  funext a
  cases a <;> simp [bumpCount]

private theorem elem_swap (s : Bool) (cur : RootA3 → ℕ) (u v : RootA3 × ℕ) :
    (elemEps2 .eta s (bumpCount cur .gamma) u v = elemEps2 .eta s cur u v) ∧
    (elemEps2 .gamma s (bumpCount cur .eta) u v = elemEps2 .gamma s cur u v) := by
  obtain ⟨a,i⟩ := u
  obtain ⟨b,j⟩ := v
  by_cases h : a = b
  · subst b
    simp only [elem_same]
    cases a <;> simp [bumpCount]
  · simp only [elem_cross _ _ _ (a,i) (b,j) h]
    cases a <;> cases b <;> simp_all [potential, hit, bumpCount, cartanA3]

private theorem commute_count (A B : WordA3) (s t : Bool) (r : RootA3) :
    rootCount (A ++ [(.eta,s),(.gamma,t)] ++ B) r =
      rootCount (A ++ [(.gamma,t),(.eta,s)] ++ B) r := by
  induction A with
  | nil => simp [rootCount]; omega
  | cons l A ih =>
    obtain ⟨a,b⟩ := l
    simpa only [List.cons_append, rootCount] using congrArg (fun n => (if a = r then 1 else 0) + n) ih

private theorem commute_aux (A B : WordA3) (s t : Bool) (cur : RootA3 → ℕ)
    (u v : RootA3 × ℕ) :
    wordEps2Aux (A ++ [(.eta,s),(.gamma,t)] ++ B) cur u v =
      wordEps2Aux (A ++ [(.gamma,t),(.eta,s)] ++ B) cur u v := by
  induction A generalizing cur with
  | nil =>
    simp only [List.nil_append, List.cons_append, wordEps2Aux, List.nil_append,
      bump_swap, (elem_swap s cur u v).1, (elem_swap t cur u v).2]
    ring
  | cons l A ih =>
    obtain ⟨a,b⟩ := l
    simp only [List.cons_append, wordEps2Aux, ih]

private theorem edge_support (D : WordA3) (cur : RootA3 → ℕ) (u v : RootA3 × ℕ)
    (h : wordEps2Aux D cur u v ≠ 0) :
    (u.1 = v.1 ∧ (u.2 + 1 = v.2 ∨ v.2 + 1 = u.2)) ∨
      (u.1 ≠ v.1 ∧ cartanA3 u.1 v.1 ≠ 0) := by
  induction D generalizing cur with
  | nil => exact False.elim (h rfl)
  | cons l D ih =>
    obtain ⟨r,s⟩ := l
    by_cases he : elemEps2 r s cur u v = 0
    · apply ih (bumpCount cur r)
      simpa [wordEps2Aux, he] using h
    obtain ⟨a,i⟩ := u
    obtain ⟨b,j⟩ := v
    by_cases hab : a = b
    · subst b
      left
      refine ⟨rfl, ?_⟩
      rw [elem_same] at he
      split_ifs at he <;> simp_all <;> omega
    · right
      refine ⟨hab, ?_⟩
      intro hc
      exact he (by simp [elem_cross _ _ _ (a,i) (b,j) hab, potential, hc])

private theorem onD1 (P : WordVertex wordD1 → Prop)
    (h0 : P vGamma0) (h1 : P vGamma1) (h2 : P vGamma2) (h3 : P vGamma3)
    (h4 : P vDelta0) (h5 : P vDelta1) (h6 : P vDelta2)
    (h7 : P vEta0) (h8 : P vEta1) (v : WordVertex wordD1) : P v := by
  obtain ⟨⟨r,i⟩,h⟩ := v
  cases r
  · change i ≤ 3 at h
    interval_cases i <;> assumption
  · change i ≤ 2 at h
    interval_cases i <;> assumption
  · change i ≤ 1 at h
    interval_cases i <;> assumption

private theorem right_inverse (v : WordVertex wordD2) :
    gamma1ToD2Fun (d2ToGamma1Fun v) = v := by
  obtain ⟨⟨r,i⟩,h⟩ := v
  cases r
  · change i ≤ 2 at h
    interval_cases i <;> rfl
  · change i ≤ 3 at h
    interval_cases i <;> rfl
  · change i ≤ 1 at h
    interval_cases i <;> rfl

private def M := mutateSeed (wordSeed wordD1) vDelta1

private def frozenD1 : Finset (WordVertex wordD1) :=
  {vGamma0, vGamma3, vDelta0, vDelta2, vEta0, vEta1}

private theorem frozen_pos (D : WordA3) (iso : SeedIso M (wordSeed D)) (r : RootA3) :
    0 < rootCount D r := by
  let f : WordVertex wordD1 → RootA3 × ℕ := fun v => (iso.toFun v).val
  have inj : Function.Injective f := by
    intro a b h
    have e : iso.toFun a = iso.toFun b := Subtype.ext h
    simpa only [iso.left_inv] using congrArg iso.invFun e
  have le : (frozenD1.image f).card ≤
      ([ (.gamma,0), (.gamma, rootCount D .gamma), (.delta,0), (.delta, rootCount D .delta),
         (.eta,0), (.eta, rootCount D .eta)] : List (RootA3 × ℕ)).toFinset.card := by
    apply Finset.card_le_card
    intro p hp
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hp
    have hf : M.isFrozen v = true := by
      revert hv
      apply onD1 (fun v => v ∈ frozenD1 → M.isFrozen v = true) <;> decide
    have ht := (iso.map_frozen v).trans hf
    have H : (f v).2 = 0 ∨ (f v).2 = rootCount D (f v).1 := by
      simpa [f, wordSeed] using ht
    cases e : f v with
    | mk a i =>
      rw [e] at H
      cases a <;> simpa using H
  rw [Finset.card_image_of_injective _ inj] at le
  have hc : frozenD1.card = 6 := by decide
  rw [hc] at le
  by_contra! h
  have hz : rootCount D r = 0 := by omega
  cases r
  · have hh : ([ (.gamma,0), (.gamma, rootCount D .gamma), (.delta,0),
         (.delta, rootCount D .delta), (.eta,0), (.eta, rootCount D .eta)] :
         List (RootA3 × ℕ)).toFinset =
        ([ (.gamma,0), (.delta,0), (.delta, rootCount D .delta), (.eta,0),
         (.eta, rootCount D .eta)] : List (RootA3 × ℕ)).toFinset := by
      ext p
      simp [hz]
    rw [hh] at le
    have hn := List.toFinset_card_le ([ (.gamma,0), (.delta,0), (.delta, rootCount D .delta),
      (.eta,0), (.eta, rootCount D .eta)] : List (RootA3 × ℕ))
    simp only [List.length_cons, List.length_nil] at hn
    omega
  · have hh : ([ (.gamma,0), (.gamma, rootCount D .gamma), (.delta,0),
         (.delta, rootCount D .delta), (.eta,0), (.eta, rootCount D .eta)] :
         List (RootA3 × ℕ)).toFinset =
        ([ (.gamma,0), (.gamma, rootCount D .gamma), (.delta,0), (.eta,0),
         (.eta, rootCount D .eta)] : List (RootA3 × ℕ)).toFinset := by
      ext p
      simp [hz, or_assoc]
    rw [hh] at le
    have hn := List.toFinset_card_le ([ (.gamma,0), (.gamma, rootCount D .gamma), (.delta,0),
      (.eta,0), (.eta, rootCount D .eta)] : List (RootA3 × ℕ))
    simp only [List.length_cons, List.length_nil] at hn
    omega
  · have hh : ([ (.gamma,0), (.gamma, rootCount D .gamma), (.delta,0),
         (.delta, rootCount D .delta), (.eta,0), (.eta, rootCount D .eta)] :
         List (RootA3 × ℕ)).toFinset =
        ([ (.gamma,0), (.gamma, rootCount D .gamma), (.delta,0), (.delta, rootCount D .delta),
         (.eta,0)] : List (RootA3 × ℕ)).toFinset := by
      ext p
      simp [hz, or_assoc]
    rw [hh] at le
    have hn := List.toFinset_card_le ([ (.gamma,0), (.gamma, rootCount D .gamma), (.delta,0),
      (.delta, rootCount D .delta), (.eta,0)] : List (RootA3 × ℕ))
    simp only [List.length_cons, List.length_nil] at hn
    omega

private theorem odd_edge (D : WordA3) (a b : WordVertex D)
    (h : (wordSeed D).eps2 a b % 2 = 1) :
    a.val.1 ≠ b.val.1 ∧ cartanA3 a.val.1 b.val.1 ≠ 0 ∧
      ((a.val.2 = 0 ∧ b.val.2 = 0) ∨
       (a.val.2 = rootCount D a.val.1 ∧ b.val.2 = rootCount D b.val.1)) := by
  change wordEps2Aux D (fun _ => 0) a.val b.val % 2 = 1 at h
  rw [word_parity] at h
  have hr : a.val.1 ≠ b.val.1 := by
    intro e
    simp [e] at h
  have hc : cartanA3 a.val.1 b.val.1 ≠ 0 := by
    intro e
    simp [hr, potential, e] at h
  refine ⟨hr, hc, ?_⟩
  by_contra! hh
  simp only [if_neg hr, potential, hit, zero_add] at h
  split_ifs at h <;> simp_all

private theorem odd_center (D : WordA3) (pos : ∀ r, 0 < rootCount D r)
    (a b c : WordVertex D) (hn : b ≠ c)
    (hb : (wordSeed D).eps2 a b % 2 = 1) (hc : (wordSeed D).eps2 a c % 2 = 1) :
    a.val.1 = .delta := by
  obtain ⟨rb,cb,eb⟩ := odd_edge D a b hb
  obtain ⟨rc,cc,ec⟩ := odd_edge D a c hc
  by_contra ha
  have br : b.val.1 = .delta := by
    cases ea : a.val.1 <;> cases e : b.val.1 <;> simp_all [cartanA3]
  have cr : c.val.1 = .delta := by
    cases ea : a.val.1 <;> cases e : c.val.1 <;> simp_all [cartanA3]
  apply hn
  apply Subtype.ext
  apply Prod.ext (br.trans cr.symm)
  change b.val.2 = c.val.2
  have hp := pos a.val.1
  rw [br] at eb
  rw [cr] at ec
  rcases eb with ⟨ab,bb⟩ | ⟨ab,bb⟩ <;> rcases ec with ⟨ac,bc⟩ | ⟨ac,bc⟩
  · exact bb.trans bc.symm
  · exact False.elim ((Nat.ne_of_gt hp) (ac.symm.trans ab))
  · exact False.elim ((Nat.ne_of_gt hp) (ab.symm.trans ac))
  · exact bb.trans bc.symm

private theorem nonadjacent (a b : RootA3) (ha : a ≠ .delta) (hb : b ≠ .delta)
    (h : a ≠ b ∧ cartanA3 a b ≠ 0) : False := by
  cases a <;> cases b <;> simp_all [cartanA3]

set_option maxHeartbeats 1500000 in
private theorem no_iso (D : WordA3) (iso : SeedIso M (wordSeed D)) : False := by
  let f := iso.toFun
  have inj : Function.Injective f := Function.LeftInverse.injective iso.left_inv
  have pos := frozen_pos D iso
  have support (a b : WordVertex wordD1) (h : M.eps2 a b ≠ 0) :
      ((f a).val.1 = (f b).val.1 ∧
        ((f a).val.2 + 1 = (f b).val.2 ∨ (f b).val.2 + 1 = (f a).val.2)) ∨
      ((f a).val.1 ≠ (f b).val.1 ∧ cartanA3 (f a).val.1 (f b).val.1 ≠ 0) := by
    apply edge_support D (fun _ => 0)
    change (wordSeed D).eps2 (f a) (f b) ≠ 0
    rwa [iso.map_eps2]
  have odd (a b : WordVertex wordD1) (h : M.eps2 a b % 2 = 1) :
      (wordSeed D).eps2 (f a) (f b) % 2 = 1 := (congrArg (fun x : ℤ => x % 2)
        (iso.map_eps2 a b)).trans h
  have frozen (a : WordVertex wordD1) (h : M.isFrozen a = true) :
      (f a).val.2 = 0 ∨ (f a).val.2 = rootCount D (f a).val.1 := by
    have e := (iso.map_frozen a).trans h
    simpa [wordSeed, f] using e
  have interior (a : WordVertex wordD1) (h : M.isFrozen a = false) :
      0 < (f a).val.2 ∧ (f a).val.2 < rootCount D (f a).val.1 := by
    have e := (iso.map_frozen a).trans h
    have n : ¬ ((f a).val.2 = 0 ∨ (f a).val.2 = rootCount D (f a).val.1) := by
      simpa [wordSeed, f] using e
    have := (f a).property
    omega
  have index_ne (a b : WordVertex wordD1) (h : a ≠ b)
      (e : (f a).val.1 = (f b).val.1) : (f a).val.2 ≠ (f b).val.2 := by
    intro i
    exact h (inj (Subtype.ext (Prod.ext e i)))
  have d0 : (f vDelta0).val.1 = .delta :=
    odd_center D pos _ _ _ (fun h => (by decide : vGamma0 ≠ vEta0) (inj h))
      (odd vDelta0 vGamma0 (by decide)) (odd vDelta0 vEta0 (by decide))
  have d2 : (f vDelta2).val.1 = .delta :=
    odd_center D pos _ _ _ (fun h => (by decide : vGamma3 ≠ vEta1) (inj h))
      (odd vDelta2 vGamma3 (by decide)) (odd vDelta2 vEta1 (by decide))
  have fd0 := frozen vDelta0 (by decide)
  have fd2 := frozen vDelta2 (by decide)
  rw [d0] at fd0
  rw [d2] at fd2
  have de := d0.trans d2.symm
  have ne := index_ne vDelta0 vDelta2 (by decide) de
  have nd : rootCount D .delta = 1 := by
    have s := (support vDelta0 vDelta2 (by decide)).resolve_right (fun h => h.1 de)
    omega
  have non_delta (a : WordVertex wordD1) (h : M.isFrozen a = false) : (f a).val.1 ≠ .delta := by
    intro e
    have i := interior a h
    rw [e, nd] at i
    omega
  have e0 : (f vEta0).val.1 ≠ .delta := by
    intro e
    have i := frozen vEta0 (by decide)
    rw [e] at i
    have h0 := index_ne vEta0 vDelta0 (by decide) (e.trans d0.symm)
    have h2 := index_ne vEta0 vDelta2 (by decide) (e.trans d2.symm)
    omega
  have along (a b : WordVertex wordD1) (ha : (f a).val.1 ≠ .delta)
      (hb : (f b).val.1 ≠ .delta) (h : M.eps2 a b ≠ 0) :
      (f a).val.1 = (f b).val.1 ∧
        ((f a).val.2 + 1 = (f b).val.2 ∨ (f b).val.2 + 1 = (f a).val.2) := by
    apply (support a b h).resolve_right
    intro hh
    exact nonadjacent _ _ ha hb hh
  have hu := non_delta vDelta1 (by decide)
  obtain ⟨r1,a1⟩ := along vDelta1 vGamma1 hu (non_delta vGamma1 (by decide)) (by decide)
  obtain ⟨r2,a2⟩ := along vDelta1 vGamma2 hu (non_delta vGamma2 (by decide)) (by decide)
  obtain ⟨r3,a3⟩ := along vDelta1 vEta0 hu e0 (by decide)
  have i1 := interior vGamma1 (by decide)
  have i2 := interior vGamma2 (by decide)
  have i3 := frozen vEta0 (by decide)
  rw [← r1] at i1
  rw [← r2] at i2
  rw [← r3] at i3
  have ie := index_ne vGamma1 vGamma2 (by decide) (r1.symm.trans r2)
  omega

set_option maxHeartbeats 1500000 in
private theorem braid :
    (∀ v, d2ToGamma1Fun (gamma1ToD2Fun v) = v) ∧
    (∀ v, gamma1ToD2Fun (d2ToGamma1Fun v) = v) ∧
    (∀ v, (wordSeed wordD2).isFrozen (gamma1ToD2Fun v) =
          (mutateSeed (wordSeed wordD1) vGamma1).isFrozen v) ∧
    (∀ u v, (wordSeed wordD2).eps2 (gamma1ToD2Fun u) (gamma1ToD2Fun v) =
            (mutateSeed (wordSeed wordD1) vGamma1).eps2 u v) := by
  refine ⟨?_, right_inverse, ?_, ?_⟩
  · apply onD1 <;> decide
  · apply onD1 <;> decide
  · apply onD1 <;> (apply onD1 <;> decide)
end OMA.Mo272620

open OMA.S_mo_272620 OMA.Mo272620

theorem OMA.solution : type_of% @OMA.S_mo_272620.main := by
  refine ⟨?_, word_valid, ?_, braid, ?_, no_iso⟩
  · intro V inst S k hS hk
    exact mutation S k hS hk
  · intro A B s t
    exact ⟨commute_count A B s t, fun u v => commute_aux A B s t (fun _ => 0) u v⟩
  · decide
