import OMAStatements.S_mo_121491
import Mathlib

open OMA.S_mo_121491

namespace OMA.P_mo_121491

def bag {A : Type} {n : Nat} (u : Fin n → A) : Multiset A := List.ofFn u

lemma bagSnoc {A : Type} {n : Nat} (u : Fin (n+1) → A) :
    bag u = bag (fun i => u i.castSucc) + {u (Fin.last n)} := by
  unfold bag
  rw [List.ofFn_succ' u, List.concat_eq_append]
  rfl

lemma bagMap {A B : Type} {n : Nat} (f : A → B) (u : Fin n → A) :
    bag (fun i => f (u i)) = (bag u).map f := by
  simp [bag, List.ofFn_comp']

lemma bagPerm {A : Type} {n : Nat} (u : Fin n → A) (e : Equiv.Perm (Fin n)) :
    bag (u ∘ e) = bag u :=
  Multiset.coe_eq_coe.mpr (e.ofFn_comp_perm u)

variable {Q : Type} (o : OrdDivGrp Q)

lemma countBag {n : Nat} (u : Fin n → Q) (q : Q) :
    @Multiset.count Q o.decEq q (bag u) = finCount o u q := by
  let := o.decEq
  induction n with
  | zero => simp [bag, finCount]
  | succ n ih =>
    rw [bagSnoc, Multiset.count_add, ih, finCount]
    by_cases h : u (Fin.last n) = q
    · simp [h]
    · simp [Multiset.count_singleton, h, Ne.symm h]

lemma sameBag {n : Nat} {u v : Fin n → Q} :
    SameMultiset o u v ↔ bag u = bag v := by
  let := o.decEq
  rw [Multiset.ext]
  simp only [countBag, SameMultiset]

abbrev valueGroup : AddCommGroup Q :=
  letI : Add Q := ⟨o.add⟩
  letI : Zero Q := ⟨o.zero⟩
  letI : Neg Q := ⟨o.neg⟩
  { AddGroup.ofLeftAxioms o.add_assoc o.zero_add
      (fun a => (o.add_comm _ _).trans (o.add_neg a)) with
    add_comm := o.add_comm }

abbrev valueOrder : LinearOrder Q where
  le := o.le
  le_refl := o.le_refl
  le_trans := o.le_trans
  le_antisymm := o.le_antisymm
  le_total := o.le_total
  toDecidableLE := o.decLe

abbrev valueOrdered :
    letI := valueGroup o
    letI := valueOrder o
    IsOrderedAddMonoid Q := by
  let := valueGroup o
  let := valueOrder o
  exact {
    add_le_add_left := fun a b h c => by
      change o.le (o.add a c) (o.add b c)
      rw [o.add_comm a c, o.add_comm b c]
      exact o.add_le_add_left a b c h
  }

lemma reflTwice (c x : Q) : sub o c (sub o c x) = x := by
  let := valueGroup o
  change c - (c - x) = x
  abel

lemma fixed (c x : Q) : sub o c x = x ↔ o.add x x = c := by
  let := valueGroup o
  change c - x = x ↔ x + x = c
  rw [sub_eq_iff_eq_add, eq_comm]

lemma pairBag {n : Nat} (u : Fin n → Q) (c : Q) :
    bag (pairedSlopes o u c) = bag u + (bag u).map (sub o c) := by
  have h : pairedSlopes o u c = Fin.append u (fun i => sub o c (u i)) := by
    funext k
    refine Fin.addCases (fun i => ?_) (fun i => ?_) k
    · simp [pairedSlopes, i.isLt]
    · rw [Fin.append_right]
      simp [pairedSlopes]
  rw [h]
  unfold bag
  rw [List.ofFn_fin_append, List.ofFn_comp' u (sub o c)]
  rfl

lemma pairSum {n : Nat} (u : Fin n → Q) (c : Q) :
    letI := valueGroup o
    (bag u + (bag u).map (sub o c)).sum = n • c := by
  let := valueGroup o
  change (bag u + (bag u).map (sub o c)).sum = n • c
  induction n with
  | zero => simp [bag]
  | succ n ih =>
    rw [bagSnoc, Multiset.map_add, Multiset.map_singleton]
    rw [add_add_add_comm, Multiset.sum_add, ih, Multiset.sum_add]
    simp only [Multiset.sum_singleton]
    change n • c + (u (Fin.last n) + (c - u (Fin.last n))) = (n+1) • c
    rw [succ_nsmul]
    abel

lemma sameC {n : Nat} (hn : 1 ≤ n) {u v : Fin n → Q} {c d : Q}
    (h : SameMultiset o (pairedSlopes o u c) (pairedSlopes o v d)) : c = d := by
  let := valueGroup o
  let := valueOrder o
  let := valueOrdered o
  have h := (sameBag o).mp h
  rw [pairBag, pairBag] at h
  have hs := congrArg Multiset.sum h
  rw [pairSum o, pairSum o] at hs
  exact (nsmul_right_strictMono (by omega : n ≠ 0)).injective hs

lemma flipBag {n : Nat} (u : Fin n → Q) (c : Q) (s : Fin n → Bool) :
    bag (pairedSlopes o (signFlip o s c u) c) = bag (pairedSlopes o u c) := by
  rw [pairBag, pairBag]
  induction n with
  | zero => simp [bag]
  | succ n ih =>
    simp only [bagSnoc, Multiset.map_add, Multiset.map_singleton]
    conv_lhs => rw [add_add_add_comm]
    conv_rhs => rw [add_add_add_comm]
    have hprev :
        bag (fun i => signFlip o s c u i.castSucc) +
          (bag (fun i => signFlip o s c u i.castSucc)).map (sub o c) =
        bag (fun i => u i.castSucc) + (bag (fun i => u i.castSucc)).map (sub o c) :=
      ih (fun i => u i.castSucc) (fun i => s i.castSucc)
    rw [hprev]
    cases h : s (Fin.last n) <;> simp [signFlip, h, reflTwice, add_comm]

lemma flipMatch {n : Nat} {u v : Fin n → Q} {c : Q}
    (h : bag (pairedSlopes o u c) = bag (pairedSlopes o v c)) :
    ∃ s, bag (signFlip o s c u) = bag v := by
  let := valueOrder o
  let r := sub o c
  let f : Q → Q := fun a => min a (r a)
  have hf : ∀ a, f (r a) = f a := fun a => by
    simp only [f, r, reflTwice, min_comm]
  have hmap := congrArg (Multiset.map f) h
  rw [pairBag, pairBag, Multiset.map_add, Multiset.map_add] at hmap
  have hf' : (fun x => f (sub o c x)) = f := funext hf
  simp only [Multiset.map_map, Function.comp_def, hf'] at hmap
  have hm : bag (f ∘ u) = bag (f ∘ v) := by
    simp only [Function.comp_def, bagMap]
    apply Multiset.ext'
    intro a
    have ha := congrArg (Multiset.count a) hmap
    simp only [Multiset.count_add] at ha
    omega
  let p := Tuple.sort (f ∘ u)
  let q := Tuple.sort (f ∘ v)
  have hsort : (f ∘ u) ∘ p = (f ∘ v) ∘ q := by
    apply List.ofFn_injective
    apply List.Perm.eq_of_pairwise' (r := (· ≤ ·))
    · exact (Tuple.monotone_sort (f ∘ u)).sortedLE_ofFn.pairwise
    · exact (Tuple.monotone_sort (f ∘ v)).sortedLE_ofFn.pairwise
    · exact Multiset.coe_eq_coe.mp ((bagPerm _ p).trans (hm.trans (bagPerm _ q).symm))
  let e := p.symm.trans q
  have he (i : Fin n) : f (u i) = f (v (e i)) := by
    simpa [Function.comp_def, e] using congrFun hsort (p.symm i)
  refine ⟨fun i => decide (u i ≠ v (e i)), ?_⟩
  have heq : signFlip o (fun i => decide (u i ≠ v (e i))) c u = v ∘ e := by
    funext i
    have hi := he i
    change min (u i) (r (u i)) = min (v (e i)) (r (v (e i))) at hi
    have hr : ∀ x, r (r x) = x := reflTwice o c
    have hmatch : u i = v (e i) ∨ r (u i) = v (e i) := by
      simp only [min_def] at hi
      split_ifs at hi
      · exact Or.inl hi
      · exact Or.inr (by simpa only [hr] using congrArg r hi)
      · exact Or.inr hi
      · exact Or.inl (by simpa only [hr] using congrArg r hi)
    by_cases hh : u i = v (e i)
    · simp [signFlip, hh]
    · simpa [signFlip, Function.comp_def, hh, r] using hmatch.resolve_left hh
  rw [heq, bagPerm]

lemma symplectic {n : Nat} (hn : 1 ≤ n) (u v : Fin n → Q) (c d : Q) :
    SameMultiset o (pairedSlopes o u c) (pairedSlopes o v d) ↔ GSpOrbitEquiv o u c v d := by
  constructor
  · intro h
    have hd := sameC o hn h
    subst d
    obtain ⟨s, hs⟩ := flipMatch o ((sameBag o).mp h)
    exact ⟨rfl, s, (sameBag o).mpr hs⟩
  · rintro ⟨rfl, s, hs⟩
    apply (sameBag o).mpr
    have hh := flipBag o u c s
    rw [pairBag, (sameBag o).mp hs, ← pairBag] at hh
    exact hh.symm

lemma inert {n : Nat} (hn : 1 ≤ n) (u v : Fin n → Q) (c d : Q)
    (hu : IsInertGaloisInvariant o u c) (hv : IsInertGaloisInvariant o v d) :
    SameMultiset o (pairedSlopes o u c) (pairedSlopes o v d) ↔ GUOrbitEquiv o u c v d := by
  have hu' := (sameBag o).mp hu
  have hv' := (sameBag o).mp hv
  rw [bagMap (sub o c) u] at hu'
  rw [bagMap (sub o d) v] at hv'
  classical
  constructor
  · intro h
    refine ⟨sameC o hn h, (sameBag o).mpr ?_⟩
    have h := (sameBag o).mp h
    rw [pairBag, pairBag, ← hu', ← hv'] at h
    exact Multiset.ext' (fun x => by
      have hx := congrArg (Multiset.count x) h
      simp only [Multiset.count_add] at hx
      omega)
  · rintro ⟨rfl, h⟩
    exact (sameBag o).mpr (by rw [pairBag, pairBag, (sameBag o).mp h])

lemma xorFour (a b c d : Bool) : xor (xor a b) (xor c d) = xor (xor a c) (xor b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

lemma parityXor {n : Nat} (s t : Fin n → Bool) :
    parityBool (fun i => xor (s i) (t i)) = xor (parityBool s) (parityBool t) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [parityBool, ih, xorFour]

lemma parityCount {n : Nat} (s : Fin n → Bool) :
    parityBool s = decide ((bag s).count true % 2 = 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [parityBool, ih, bagSnoc, Multiset.count_add]
    cases h : s (Fin.last n) with
    | false => simp
    | true =>
      simp only [Multiset.count_singleton_self, Bool.xor_true, ← decide_not]
      have hmod : (¬ (bag (fun i => s i.castSucc)).count true % 2 = 1) ↔
          ((bag (fun i => s i.castSucc)).count true + 1) % 2 = 1 := by omega
      simp only [hmod]

lemma paritySingle {n : Nat} (j : Fin n) : parityBool (fun i => decide (i = j)) = true := by
  induction n with
  | zero => exact j.elim0
  | succ n ih =>
    induction j using Fin.lastCases with
    | last =>
      simp only [parityBool, Fin.castSucc_ne_last, decide_false, decide_true]
      have hz : ∀ k, parityBool (fun _ : Fin k => false) = false := by
        intro k
        induction k <;> simp [parityBool, *]
      simp [hz]
    | cast j =>
      simp only [parityBool, Fin.castSucc_inj, Ne.symm (Fin.castSucc_ne_last j),
        decide_false, Bool.xor_false, ih]

lemma midpoint {n : Nat} (hn : 1 ≤ n) (u v : Fin n → Q) (c d : Q)
    (hj : ∃ j, o.add (u j) (u j) = c)
    (h : SameMultiset o (pairedSlopes o u c) (pairedSlopes o v d)) : GSOOrbitEquiv o u c v d := by
  obtain ⟨rfl, s, hs⟩ := (symplectic o hn u v c d).mp h
  obtain ⟨j, hj⟩ := hj
  cases hp : parityBool s with
  | false => exact ⟨rfl, s, hp, hs⟩
  | true =>
    refine ⟨rfl, (fun i => xor (s i) (decide (i = j))), ?_, ?_⟩
    · rw [parityXor, paritySingle, hp]; rfl
    · suffices he : signFlip o (fun i => xor (s i) (decide (i = j))) c u =
          signFlip o s c u by rwa [he]
      funext i
      by_cases hij : i = j
      · subst i
        simp [signFlip, (fixed o c (u j)).mpr hj]
      · simp [signFlip, hij]

lemma noMidpoint {n : Nat} (hn : 1 ≤ n) (u : Fin n → Q) (c : Q)
    (hj : ∀ j, o.add (u j) (u j) ≠ c) :
    ∃ v, SameMultiset o (pairedSlopes o u c) (pairedSlopes o v c) ∧ ¬ GSOOrbitEquiv o u c v c := by
  let j : Fin n := ⟨0, by omega⟩
  let t : Fin n → Bool := fun i => decide (i = j)
  refine ⟨signFlip o t c u, (sameBag o).mpr (flipBag o u c t).symm, ?_⟩
  rintro ⟨_, s, hp, hs⟩
  let := valueOrder o
  let side : Q → Bool := fun x => decide (x < sub o c x)
  have sideFlip (x : Q) (hx : sub o c x ≠ x) : side (sub o c x) = !side x := by
    simp only [side, reflTwice]
    rcases lt_or_gt_of_ne hx with h | h <;> simp [h, h.not_gt]
  have turn (a : Fin n → Bool) :
      (fun i => side (signFlip o a c u i)) = fun i => xor (side (u i)) (a i) := by
    funext i
    cases hi : a i <;> simp [signFlip, hi, sideFlip _ (mt (fixed o c (u i)).mp (hj i))]
  have hb := congrArg (Multiset.map side) ((sameBag o).mp hs)
  rw [← bagMap, ← bagMap, turn s, turn t] at hb
  have he : parityBool (fun i => xor (side (u i)) (s i)) =
      parityBool (fun i => xor (side (u i)) (t i)) := by
    rw [parityCount, parityCount, hb]
  have ht : parityBool t = true := paritySingle j
  rw [parityXor, parityXor, hp, ht] at he
  have hxor : ∀ b : Bool, xor b false ≠ xor b true := by decide
  exact hxor _ he

end OMA.P_mo_121491

open OMA.P_mo_121491

theorem OMA.solution : type_of% @OMA.S_mo_121491.main := by
  refine ⟨fun _ o _ => symplectic o, ⟨fun _ o _ => inert o, ?_, ?_⟩,
    fun _ o _ => midpoint o, fun _ o _ => noMidpoint o, ?_⟩
  · refine ⟨(sameBag intOrdGrp).mpr ?_, ?_⟩
    · change ((([1, 1, 0, 0] : List Int) : Multiset Int) = (([1, 0, 0, 1] : List Int) : Multiset Int))
      decide
    · rintro ⟨_, h⟩
      have hb := (sameBag intOrdGrp).mp h
      change ((([1, 1] : List Int) : Multiset Int) = (([1, 0] : List Int) : Multiset Int)) at hb
      exact (by decide : ¬ (((([1, 1] : List Int) : Multiset Int) = (([1, 0] : List Int) : Multiset Int)))) hb
  · refine ⟨rfl, (sameBag intOrdGrp).mpr ?_, ?_⟩
    · change ((([5, 2, 2, 1, 4, 4] : List Int) : Multiset Int) = (([4, 4, 1, 2, 2, 5] : List Int) : Multiset Int))
      decide
    · rintro ⟨_, h⟩
      have hb := (sameBag intOrdGrp).mp h
      change ((([5, 2, 2] : List Int) : Multiset Int) = (([4, 4, 1] : List Int) : Multiset Int)) at hb
      exact (by decide : ¬ (((([5, 2, 2] : List Int) : Multiset Int) = (([4, 4, 1] : List Int) : Multiset Int)))) hb
  · intro n hn
    obtain ⟨v, hv⟩ := noMidpoint intOrdGrp hn (fun _ => 0) 1 (fun _ => by decide)
    exact ⟨_, v, hv⟩
