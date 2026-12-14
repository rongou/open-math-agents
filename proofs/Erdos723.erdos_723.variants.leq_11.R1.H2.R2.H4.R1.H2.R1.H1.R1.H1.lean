import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H1_R1
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.IntervalCases

-- Credit: @avivorly

namespace WeightNineteenCliqueGeometry

open Finset
open scoped BigOperators

def columns (A : Fin 6 → Fin 19 → Bool) (p : Fin 19) : Finset (Fin 6) :=
  Finset.univ.filter fun v => A v p = true

def sharedPoints (A : Fin 6 → Fin 19 → Bool) : Finset (Fin 19) :=
  Finset.univ.filter fun p => 2 ≤ (columns A p).card

def cliques (A : Fin 6 → Fin 19 → Bool) : Finset (Finset (Fin 6)) :=
  (sharedPoints A).image (columns A)

lemma columns_one_to_one (A : Fin 6 → Fin 19 → Bool)
    (at_most_once : ∀ p q, p ≠ q → (columns A p ∩ columns A q).card ≤ 1) :
    (sharedPoints A : Set (Fin 19)).InjOn (columns A) := by
  intro p hp q hq same
  by_contra different
  have common := at_most_once p q different
  rw [same,Finset.inter_self] at common
  have two := (Finset.mem_filter.mp hq).2
  omega

lemma total_entries (A : Fin 6 → Fin 19 → Bool)
    (row_sizes : ∀ v, (Finset.univ.filter fun p => A v p = true).card = 5) :
    (∑ p : Fin 19, (columns A p).card) = 30 := by
  calc
    _ = ∑ p : Fin 19, ∑ v : Fin 6, if A v p = true then (1 : ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro p _
      rw [← Finset.sum_filter]
      simp [columns]
    _ = ∑ v : Fin 6, ∑ p : Fin 19, if A v p = true then (1 : ℕ) else 0 :=
      Finset.sum_comm
    _ = ∑ _v : Fin 6, (5 : ℕ) := by
      apply Finset.sum_congr rfl
      intro v _
      rw [← Finset.sum_filter]
      simpa using row_sizes v
    _ = _ := by simp

lemma savings_bound (A : Fin 6 → Fin 19 → Bool)
    (total : (∑ p : Fin 19, (columns A p).card) = 30) :
    11 ≤ ∑ p ∈ sharedPoints A, ((columns A p).card - 1) := by
  let nonzero : Finset (Fin 19) := Finset.univ.filter fun p => 0 < (columns A p).card
  have split_count (p : Fin 19) :
      (columns A p).card = (if 0 < (columns A p).card then 1 else 0) +
        (if 2 ≤ (columns A p).card then (columns A p).card-1 else 0) := by
    by_cases zero : (columns A p).card = 0
    · rw [zero]
      decide
    have positive : 0 < (columns A p).card := by omega
    by_cases many : 2 ≤ (columns A p).card
    · rw [if_pos positive, if_pos many]
      omega
    · rw [if_pos positive, if_neg many]
      omega
  have split_sum :
      (∑ p : Fin 19, (columns A p).card) =
        nonzero.card + ∑ p ∈ sharedPoints A, ((columns A p).card-1) := by
    calc
      _ = ∑ p : Fin 19, ((if 0 < (columns A p).card then 1 else 0) +
          (if 2 ≤ (columns A p).card then (columns A p).card-1 else 0)) :=
        Finset.sum_congr rfl (fun p _ => split_count p)
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
        simp [nonzero,sharedPoints]
  have count : nonzero.card ≤ 19 :=
    (Finset.card_le_card (Finset.subset_univ nonzero)).trans_eq (by simp)
  omega

theorem clique_projection (A : Fin 6 → Fin 19 → Bool)
    (row_sizes : ∀ v, (Finset.univ.filter fun p => A v p = true).card = 5)
    (point_sizes : ∀ p, (columns A p).card ≤ 4)
    (at_most_once : ∀ p q, p ≠ q → (columns A p ∩ columns A q).card ≤ 1) :
    (∀ s ∈ cliques A, 2 ≤ s.card ∧ s.card ≤ 4) ∧
    (∀ s ∈ cliques A, ∀ t ∈ cliques A, s ≠ t → (s ∩ t).card ≤ 1) ∧
    (∀ v : Fin 6, ((cliques A).filter fun s => v ∈ s).card ≤ 5) ∧
    11 ≤ ∑ s ∈ cliques A, (s.card-1) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro s hs
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hs
    exact ⟨(Finset.mem_filter.mp hp).2,point_sizes p⟩
  · intro s hs t ht different
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp ht
    exact at_most_once p q (fun eq => different (congrArg (columns A) eq))
  · intro v
    let incident := (sharedPoints A).filter fun p => A v p = true
    have equal : (cliques A).filter (fun s => v ∈ s) = incident.image (columns A) := by
      ext s
      constructor
      · intro hs
        obtain ⟨h,yes⟩ := Finset.mem_filter.mp hs
        obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp h
        exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp,(Finset.mem_filter.mp yes).2⟩,rfl⟩
      · intro hs
        obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hs
        obtain ⟨many,present⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ many,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,present⟩⟩
    have bound : incident ⊆ Finset.univ.filter (fun p => A v p = true) := by
      intro p hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hp).2⟩
    rw [equal]
    exact Finset.card_image_le.trans ((Finset.card_le_card bound).trans_eq (row_sizes v))
  · have extra := savings_bound A (total_entries A row_sizes)
    unfold cliques
    rw [Finset.sum_image (columns_one_to_one A at_most_once)]
    exact extra

end WeightNineteenCliqueGeometry


namespace FiniteSearchMasks

variable {α : Type}

def bitMask (xs : List α) (chosen : α → Bool) : Nat :=
  (xs.zipIdx.map fun (x, i) => if chosen x then 2^i else 0).foldr Nat.lor 0

lemma foldr_or_testBit (words : List Nat) (i : Nat) :
    (words.foldr Nat.lor 0).testBit i = true ↔ ∃ n ∈ words, n.testBit i = true := by
  induction words with
  | nil => simp
  | cons word words ih =>
      change (word ||| words.foldr Nat.lor 0).testBit i = true ↔ _
      simp only [Nat.testBit_lor, Bool.or_eq_true, ih, List.mem_cons]
      constructor
      · intro h
        rcases h with bit | ⟨n, hn, bit⟩
        · exact ⟨word, Or.inl rfl, bit⟩
        · exact ⟨n, Or.inr hn, bit⟩
      · rintro ⟨n, h, bit⟩
        rcases h with rfl | mem
        · exact Or.inl bit
        · exact Or.inr ⟨n, mem, bit⟩

theorem bitMask_testBit (xs : List α) (chosen : α → Bool) (i : Nat) :
    (bitMask xs chosen).testBit i = true ↔ ∃ x, xs[i]? = some x ∧ chosen x = true := by
  rw [bitMask, foldr_or_testBit]
  constructor
  · rintro ⟨n, member, set⟩
    obtain ⟨⟨x,j⟩, hxj, rfl⟩ := List.mem_map.mp member
    cases hx : chosen x with
    | false => simp [hx] at set
    | true =>
      have ji : j = i := by simpa [hx, Nat.testBit_two_pow] using set
      subst j
      exact ⟨x, List.mk_mem_zipIdx_iff_getElem?.mp hxj, hx⟩
  · rintro ⟨x, hx, chosen_x⟩
    refine ⟨2^i, ?_, Nat.testBit_two_pow_self⟩
    apply List.mem_map.mpr
    exact ⟨(x,i), List.mk_mem_zipIdx_iff_getElem?.mpr hx, by simp [chosen_x]⟩

lemma bitMask_getElem_testBit (xs : List α) (chosen : α → Bool) (i : ℕ) (in_list : i < xs.length) :
    (bitMask xs chosen).testBit i = chosen xs[i] := by
  apply Bool.eq_iff_iff.mpr
  rw [bitMask_testBit]
  simp [List.getElem?_eq_getElem in_list]

end FiniteSearchMasks


namespace WeightNineteenPairGraphs

open Finset FiniteSearchMasks WeightNineteenCliqueGeometry
open scoped BigOperators

def countBits : Nat → Nat → Nat
  | 0, _ => 0
  | fuel+1, w =>
    if w = 0 then 0 else 1 + countBits fuel (w ^^^ 2^w.log2)

lemma countBits_correct (steps w : Nat) (S : Finset Nat) (size : S.card ≤ steps)
    (agreement : ∀ i, w.testBit i = true ↔ i ∈ S) : countBits steps w = S.card := by
  induction steps generalizing w S with
  | zero =>
    have empty : S.card = 0 := by omega
    exact empty.symm
  | succ n ih =>
    by_cases zero : w = 0
    · have none : S = ∅ := by
        ext i
        rw [← agreement i, zero]
        simp
      simp [countBits, zero, none]
    · let i := w.log2
      have chosen : i ∈ S := (agreement i).mp (Nat.testBit_log2 zero)
      have bit : w.testBit i = true := Nat.testBit_log2 zero
      have size' : (S.erase i).card ≤ n := by
        rw [Finset.card_erase_of_mem chosen]
        omega
      have reduced (j : Nat) :
          (w ^^^ 2^i).testBit j = true ↔ j ∈ S.erase i := by
        by_cases same : j = i
        · subst j
          simp [Nat.testBit_xor, Nat.testBit_two_pow_self, bit]
        · simp only [Nat.testBit_xor, Nat.testBit_two_pow, Ne.symm same, decide_false,
            Bool.xor_false, Finset.mem_erase]
          exact (agreement j).trans ⟨fun hit => ⟨same,hit⟩, fun hit => hit.2⟩
      simp only [countBits, if_neg zero]
      change 1 + countBits n (w ^^^ 2^i) = _
      rw [ih _ _ size' reduced, Finset.card_erase_of_mem chosen]
      have positive := Finset.card_pos.mpr ⟨i, chosen⟩
      omega


def pairs : List (Fin 6 × Fin 6) := [(0,1), (0,2), (0,3), (0,4), (0,5), (1,2), (1,3), (1,4), (1,5), (2,3), (2,4), (2,5), (3,4), (3,5), (4,5)]

lemma pairs_length : pairs.length = 15 := rfl

def pairOf (i : Fin 15) : Fin 6 × Fin 6 := pairs[i.val]'(by simpa only [pairs_length] using i.isLt)

def pairSet (i : Fin 15) : Finset (Fin 6) := {(pairOf i).1,(pairOf i).2}

lemma pairSet_size : ∀ i : Fin 15, (pairSet i).card = 2 := by decide +kernel

lemma pairSet_injective : Function.Injective pairSet := by
  have numeric : ∀ i j : Fin 15, pairSet i = pairSet j → i = j := by decide +kernel
  exact numeric

lemma pairSet_covers : ∀ s : Finset (Fin 6), s.card = 2 → ∃ i : Fin 15, pairSet i = s := by
  decide +kernel

def graphWord (chosen : Finset (Fin 15)) : Nat :=
  bitMask (List.finRange 15) (fun i => decide (i ∈ chosen))

lemma graphWord_bit (chosen : Finset (Fin 15)) (i : Fin 15) :
    (graphWord chosen).testBit i.val = true ↔ i ∈ chosen := by
  have within : i.val < (List.finRange 15).length := by simp
  unfold graphWord
  rw [bitMask_getElem_testBit _ _ _ within]
  simp

lemma graphWord_outside (chosen : Finset (Fin 15)) (i : Nat) (large : 15 ≤ i) :
    (graphWord chosen).testBit i = false := by
  cases bit : (graphWord chosen).testBit i
  · rfl
  · obtain ⟨v, found, _⟩ := (bitMask_testBit _ _ _).mp bit
    rw [List.getElem?_eq_none (by simpa using large)] at found
    contradiction

lemma graphWord_small (chosen : Finset (Fin 15)) : graphWord chosen < 2^15 := by
  by_cases empty : graphWord chosen = 0
  · simp [empty]
  · apply (Nat.log2_lt empty).mp
    by_contra outside
    exact Bool.false_ne_true
      ((graphWord_outside chosen _ (Nat.le_of_not_gt outside)).symm.trans (Nat.testBit_log2 empty))

lemma graphWord_count (chosen : Finset (Fin 15)) : countBits 15 (graphWord chosen) = chosen.card := by
  let values : Finset Nat := chosen.image Fin.val
  have cardEq : values.card = chosen.card := Finset.card_image_of_injective _ Fin.val_injective
  have bound : chosen.card ≤ 15 :=
    (Finset.card_le_card (Finset.subset_univ chosen)).trans_eq (by simp)
  have agreement (j : Nat) : (graphWord chosen).testBit j = true ↔ j ∈ values := by
    constructor
    · intro on
      have inner : j < 15 := by
        by_contra no
        exact Bool.false_ne_true ((graphWord_outside chosen j (Nat.le_of_not_gt no)).symm.trans on)
      exact Finset.mem_image.mpr ⟨⟨j,inner⟩,(graphWord_bit chosen ⟨j,inner⟩).mp on,rfl⟩
    · intro h
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
      exact (graphWord_bit chosen i).mpr hi
  exact (countBits_correct _ _ values (cardEq.symm ▸ bound) agreement).trans cardEq

theorem encode_pair_layout (A : Fin 6 → Fin 19 → Bool)
    (sizes : ∀ v, (Finset.univ.filter fun p => A v p = true).card = 5)
    (max_two : ∀ p, (columns A p).card ≤ 2)
    (overlap : ∀ p q, p ≠ q → (columns A p ∩ columns A q).card ≤ 1) :
    ∃ word : Nat, word < 2^15 ∧ 11 ≤ countBits 15 word ∧
      ∀ i : Fin 15, word.testBit i.val = true ↔ ∃ p, A (pairOf i).1 p = true ∧ A (pairOf i).2 p = true := by
  let chosen : Finset (Fin 15) := Finset.univ.filter fun i => pairSet i ∈ cliques A
  have pair_card (s : Finset (Fin 6)) (hs : s ∈ cliques A) : s.card = 2 := by
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hs
    exact Nat.le_antisymm (max_two p) (Finset.mem_filter.mp hp).2
  have same : chosen.image pairSet = cliques A := by
    ext s
    constructor
    · rintro h
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
      exact (Finset.mem_filter.mp hi).2
    · intro hs
      obtain ⟨i,rep⟩ := pairSet_covers s (pair_card s hs)
      exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rep.symm ▸ hs⟩,rep⟩
  have chosenCount : chosen.card = (cliques A).card :=
    (Finset.card_image_of_injective _ pairSet_injective).symm.trans (congrArg Finset.card same)
  have savings := (clique_projection A sizes (fun p => (max_two p).trans (by decide)) overlap).2.2.2
  have saved : (∑ s ∈ cliques A, (s.card-1)) = (cliques A).card := by
    calc
      _ = ∑ _s ∈ cliques A, (1 : Nat) :=
        Finset.sum_congr rfl (fun s hs => by rw [pair_card s hs])
      _ = _ := by simp
  rw [saved, ← chosenCount, ← graphWord_count chosen] at savings
  refine ⟨graphWord chosen, graphWord_small _, savings, ?_⟩
  intro i
  rw [graphWord_bit]
  constructor
  · intro h
    obtain ⟨p,_,eq⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h).2
    have first : (pairOf i).1 ∈ columns A p := by rw [eq]; simp [pairSet]
    have second : (pairOf i).2 ∈ columns A p := by rw [eq]; simp [pairSet]
    exact ⟨p, (Finset.mem_filter.mp first).2, (Finset.mem_filter.mp second).2⟩
  · rintro ⟨p,first,second⟩
    have included : pairSet i ⊆ columns A p := by
      intro a ha
      have eq : a = (pairOf i).1 ∨ a = (pairOf i).2 := by simpa [pairSet] using ha
      rcases eq with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,first⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,second⟩
    have eq := Finset.eq_of_subset_of_card_le included ((max_two p).trans_eq (pairSet_size i).symm)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_image.mpr ⟨p,?_,eq.symm⟩⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, eq ▸ Nat.le_of_eq (pairSet_size i).symm⟩


def image (word index : Nat) : Nat := ((word >>> (3*index)) &&& 7) % 6

def edgeIndex (a b : Nat) : Nat :=
  let i := min a b
  let j := max a b
  i*(11-i)/2 + (j-i-1)

def edges : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (1,2), (1,3), (1,4), (1,5), (2,3), (2,4), (2,5), (3,4), (3,5), (4,5)]

def moveWord (graph word : Nat) : Nat :=
  (edges.zipIdx.map fun ((a,b),j) =>
    if graph.testBit j then 2^edgeIndex (image word a) (image word b) else 0).foldr Nat.lor 0

def representatives : List Nat := [0x7ff, 0xfdf, 0xfff, 0x16ff, 0x177f, 0x17fe, 0x17ff, 0x19ff, 0x1bbf, 0x1bfe, 0x1bff, 0x1fdd, 0x1fdf, 0x1fff, 0x3dfe, 0x3dff, 0x3fff, 0x7fff]

def catalogue : Nat := 0x2c6888ffff688b21fff9a34487ffd44475bfff1aa4487ffb46075bffe918c56fff922354dffe1d44487ff750875bffd942c56fff530354dffd146456fff331854dffc8c68537ff111a347ffc2b44487fef88875bffba22c56ffed84354dffb226456ffeb85854dffaa168537fe981a347ffa234456ffe78c854dff9a328537fe58c2347ff92344537fe38d0347ff8a34451ffe168d821ff7d112b6ffde4458dbff75116317fdc21d89fff6c86a557fda21c555ff64851d07fd82c589fff5cb0a557fd62c4555ff54a11d07fd411a359ff4c346527fd20d4349ff4591627ffcf642955ff39911557fcd444741ff32068d67fcb611949ff29850d27fc98c2359ff1da06527fc6684349ff1634452ffc36a9821fefd182b6ffbe22b89ffef486ac57fbc4688dbfeed1a2317fba223555fee4889d07fb82e889ffedcb42557fb6113359fed432a527fb42e0555fecca81d07fb20e2349fec59a227ffaf650955feba04cd67fad60a949feb1981557fab460741fea9888d27fa98d0359fe9da22527fa68ca14bfe95a80d27fa3463a1bfe7c88ea37f9e21ca95fe74852b07f9c223a95fe6c88ab07f9a223a8ffe6428e967f9705ab09fe58235c47f950a9711fe4d08e967f8f21ab09fe39035c47f8d429711fe2e32155ff87751821fdfd422b6ff7e34389ffdf4b0ac57f7c35889ffdecb42c57f7a0a3359fde416a527f785488dbfddd522317f76303555fdd4c09d07f74318555fdccc41d07f7211a349fdc5d2227ff6f688955fdba20cd67f6d642949fdb2260d67f6b650949fdaa16852ff69708555fd9d421d07f66702349fd95c40d27f6350ba1bfd7cc0ea37f5e2c4a95fd74a12b07f5c113a59fd6c32ac27f5a08d8d1fd64c0ea57f57302ac1fd58c0ea3ff55151711fd4d40e967f4f2c2b09fd39115c47f4d858557fd2d505c47f47519a1bfcfcc62a37f3e11aa59fcf4346c27f3c2e0a95fceca82b07f3a0a98d1fce4c62a57f37310ac1fcd8546347f35318a8ffccd462967f2f2d0b09fcb8c62a5ff2d468711fcad521c47f2731aa0dfc7c46a91ff1e0d4a49fc7438a927f1b11aa49fc5cc6a82ff0fad1821fbfe222b6fefea4389ffbf590ac57efca5889ffbed942c57efa423359fbe486a527ef8ac889ffbdda22c57ef6503359fbd4b0a527ef4518359fbccb42527ef231a14bfbc6a2236feefa888c5fbba10d557eed842741fbb2161557eeb850741fbaa068d27ee98c8555fb9e221d07ee68c2349fb96340d27ee388ba1bfb7e10ea37ede644a95fb75112b07edc813a59fb6d82ac27eda40d8d1fb6620e967ed7642b09fb59116347ed5318557fb4e10ea57ecf842ac1fb3a10ea3fecda11711fb2ea05c47ec7899a1bfafe162a37ebe81aa59faf5846c27ebc660a95faed182b07eba4298d1fae6262967eb7650b09fada162a5feb54688d1face162a57eaf850ac1faba846347ead858a8ffaaea21c47ea785aa0dfa7e06a91fe9e614a49fa7588a927e9b85aa0bfa5e06a927e8f8d1a1bf9fe322a37e7e8c2a59f9f5a06c27e7c8d0a59f9eda22c27e7a8c8a97f9e5c22a57e77508ac1f9d9506347e755488d1f9ce322a57e6f888ac1f9baa06347e6da888d1f9ae322a3fe678caa0df97e30a91fe5e684a49f97632a82fe5b702a49f95e30a927e4f8d1a0df8fe34291fe3e8d1a0bf8f5a82927e3b710a49f8de342927e2f8d1a07f87dab0887dff22c69ff7f919436fdfd21d515f7f11b036fdfb22b515f7e91b0317df9223541f7e0bb027fdf7111759f7d8b50557df50cc549f7d0b88557df30e1549f7c8a8c507df166c09ff7be045d67dee654155f7b5831527dec662155f7ad885527dea463141f7a6344567de78c854bf799a30527de56a1149f78d19586fddf21d895f778895a37ddd2158c1f770895a57ddb22568ff768895307dd90a5659f75c22ec47dd605d509f7542acc47dd3425659f73d02ec47dce21d509f7350acc47dcb8ca157f71d1b186fdbf22b895f6f88b1a57dbd22c68ff6f08b1a37dbb22a8c1f6e88b1307db90ac659f6dc266c47db609d311f6d41ad427db342c659f6bd066c47dae41d311f6b48ad427dab8d1157f69d1b1817d9f223a81f678895a07d9d22c681f66c2b190fd9742c643f63cbb107fd7f111ad9f5f8294b67d7d08b951f5f02b0b67d7b099951f5e82b0b0fd791518d9f5dc54630fd760d4351f5d4388d47d732ec41df5bda2254fd6e654153f5b598854fd6b708553f59cb52857d5f0cca89f578176227d5d09d851f56c352947d572d4a13f53cb8a857d3f0e1a89f4f82ae147d3d06b889f4ec38a947d372e2a13f4bca8e807d1f66c41ff3fe046b67cfe4252d9f3f502e547cfc42c2d9f3ed066547cfa42c2c3f3e59b1077cf7688b13f3d8b5054fcf52e2153f3ce846367cefa118c3f3b9850d47ced622351f3ae32154fce7654a15f37d832a27cde21d889f375076147cdb654a13f35d852947ccf662a15f2fd886a27cbe42b851f2f48ae227cbb662a13f2dd88a947caf463a01f27e346867c7f8c8a8bf1fa32a85fc7d8d1a17f1edc22a4fc778c8a93f1bda32827c5f6a1a09f0fdd50887bff34469feff943436fbfd2c5515eff0d7027fbfb0a1759efe8b54457bf905c549efe153036fbf7343515efd9530317bf5303541efd0c68557bf3119549efc8c4c507bf174c09fefbe205d67bee68c155efb5911527bec899159efae16152fbea654149efa5c28557be7701549ef9942c507be5711149ef8d43586fbdf2c5895ef78c15a37bdd2858c1ef70455967bdb08cad1ef68335427bd9305695ef5cc15a3fbd63054c1ef5454cc47bd3505659ef3d10ec47bce2c5509ef3616855fbcb543311ef1cd7107fbbf0a1ad9eef8454b67bbd08c751eef02a6367bbb0a98c3eee8270d47bb91542d9eedc346547bb61542c3eed4468d47bb335c41deebd94254fbae68c153eeb598154fbab70a153ee9cb56057b9f05ca89ee78336227b9d09ca51ee6c356147b972d5813ee3d53186fb7f343895edf8d11a57b7d34468fedf0551967b7b0d1b11ede8354c47b7934468deddcd0a307b763444c1edd452d427b73544659edbd306c47b6e4c5311edb626455fb6b343509ed9d531817b5f303a81ed78c15a07b5d154643ed6cd11a07b57544643ed3cc6a857b3f119a89ecf854e147b3d11aa51ecec52e227b3731aa13ecbcc4e807b1f74c41febfe206b67afe5052d9ebf510e547afc74c41debed942c4fafa2d5113ebe5510b67af74c1951ebd9510b0faf531a153ebcea06367aefa818c3ebb9a10d47aed858553ebadc08d47ae768ca15eb7d912a27ade2c5889eb75a3284fadb4c5851eb5da12947acf899a19eafe162a2fabe85aa17eaf5982a4fabb899a17eade162a4faaf654a09ea7dc2a857a7f701a89e9f950e147a7d70aa13e9ecd0e227a77702a51e9bd42e807a5f711a09e8fd47486f9ff11d459e7f8c742379fd0d5309e7f0b942579fb0ac2d1e7e8a943079f931d095e7dc550b479f63150c1e7d4c7423f9f351d059e7bcc7425f9ee2d5109e7b51ac4479eb54b111e79cc750379df0d5849e77847511f9dd0e5449e76c4751279d731d40be73cb950579bf0ac651e6f8394a279bd06c689e6ec3951479b72e5413e6bca9580799f31d415e5fc55194797e11d289e5f447514797b14c689e5dcc7504f96f315601e57cc7503f93f51d219e3fcc7505f8fe31d08be3f4b9424f8fb31d093e3dd47485f8ef2d5809e37d1ae0478bf54b811e1feb508877ffa4469fdffa23436f7fd645515dff297027f7fb421759dfe99544577f921c549dfe2b3027f7f7501759dfd9a344577f52c4549dfd14645677f331854bdfc8b505277f1a8c0dbdfbe90d4577eea8c0c5dfb610d5077ec85a155dfae0655277ea853141dfa63285577e78c1549df9a22c5077e58d1149df8e23586f7df645895df7a115a377dd4458c1df720559677db40cad1df698354277d9885659df5d112b477d6645509df54c6855f7d3845695df3e115a3f7ce8454c1df3684cc477cba83311df1e97107f7bf421ad9defa054b677bd40c751def10a63677bb4298c3dee9070d477b9a5c41ddedcb4254f7b668d113ded4b8154f7b3a142d9debd8465477aea142c3deb6068d477ab8ca153de9d95605779f21ca89de7983622779d41ca51de6d95604f797615851de3eb3107f77f501ad9ddfa214b6777d444751ddf2b3107777b2d0b13dde995444f7795418d9dddd50630f7764c4351ddd4c6154f773a842d9ddbda0654776ea842c3ddb616854f76b8c2351dd9da3605775f2c4a89dd7991622775d68d813dd6d312947757685851dd3d46686773f318a8bdcf8c6a85f73d2e0a93dcecc62a4f737519a17dcbcb5282771fa8c61bdbfe90e2576fea44695dbf6911a3f6fca14659dbed846c476fa615311dbe6a119676f7681b11dbd9a14c476f5519157dbce911a376efa428c1dbba9113076eda0b509dbae90d4276e7a8c605db7e10ea076de845681db7685190f6dba84643db5e911a076cf85aa15dafe066a276bea13851daf606a9476bb85aa13dade82e2276af853a01da7e32a85767f8c1a89d9faa0e14767d8caa13d9ee30a947677a43889d9be22e80765f8d1a09d8fe27486f5ff81d459d7fa1742375fd615309d7f19942575fb42c2d1d7e91943075f989d059d7de17425f5f6655109d7d51b03475f385d095d7be850b475ee8550c1d7b617423f5eba8b111d79e1750375df615849d77a07511f5dd625449d76e17502f5d781d449d73d9950575bf42c651d6f9894a275bd22c689d6ed99504f5b7625451d6bd19580759f89d219d5fe17505f57e85d08bd5f599424f57b89d217d5de17424f56f655809d57d1b184753f85d415d3fe8519474fe81d289d3f60751474fb85d413d3de831a274ef855601d37e17503f4bfa8b811d1fe35486f3ff8c5459cffa3342373fd685309cff23541673fb8cd097cfe9a344273f970d095cfdd510b473f650d0c1cfd55303473f38cd095cfbea10b473ee88d0c1cfb6a303473eb8cd08fcf9e3350373df685849cf7a31511f3dd8cd40bcf6dc151273d78c5449cf3e3548673bf8cd417cefa33422f3bd8d5217ceedc3424f3b78cd093cebda3602739f70d415cdfd51194737e705289cdf5c3504f37b344689cdddc1514736f50d601cd7d53184733f8cd415cbfea119472fe8c5289cbf633504f2fb8c5451cbde911a272ef88d601cb7ea318472bf8cd40fc9fe3548371ff8d520bc7fa35411f1fd6a5049c7edc541271f78d5049c7be35481f1df6a5209c6fdc5482717f8d5209c3fdd88886fff36069fbff8d8c27effd08c759bff14a436effb2e8515bfe8ba8456ff9063549bfe158436eff7358515bfd8d68456ff510b549bfd1584316ff3318541bfc8c68506ff176109fbfbe221d66fee88b159bfb610d52efec6a1155bfad981526fea662149bfa5c44556fe7708549bf99c28526fe5519141bf8cd8d07efdf08cad9bf78236366fdd08d8c3bf704a8b66fdb0a1751bf6828cd46fd91622d9bf5c445d46fd6113351bf54588b0efd336341dbf3d90a54efce644553bf35a8454efcb711153bf1d4a586efbf2e8895bef84a9966fbd0a1ad1bef0ca1a36fbb2a88c1bee83a5426fb9328695bedcca1a3efb615a311bed4ca1306fb3528659bebd162c46fae853157beb4ba1426fab558311be9cbaa056f9f063a89be7828e946f9d0e9889be6c3aa146f972ea813be3d58586ef7f358895bdf8589966f7d111ad1bdf0d81a56f7b36068fbde83a8c46f7936068dbddcd42306f76159509bdd4d81306f73560659bdbd322c46f6e88b157bdb53a0c46f6b358509bd9cd6a056f5f10ba89bd7844e946f5d15a851bd6c566226f5735a813bd3d585816f3f318a81bcf858990ef3d328681bcecd81a06f37560643bcbcc6a806f1f76141fbbfe222b66efe76141dbbf590ac4eefc5282d9bbed162546efa2ea113bbe5580b66ef74c8951bbd8d6844eef55602c3bbcea22366eefa888c3bbba10d54eeed6a0351bbadc40d46ee788ba19bb7e10ea2eede644a93bb7614e85eedb88ba17bb5e10ea4eecf6a1a15bafd982a26ebe6a1a13baf4ba2226ebb4e8851badda82946eaf662a09ba7dc46856e7f708a89b9f9c4684ee7d558851b9ecd62226e77710a51b9bdc2a826e5f519a01b8fd4ac86edff12b459b7f8bb0256dfd0a52d1b7f0cac236dfb0ea309b7e8ab0306df932b095b7dc588b46df632b08fb7d4ca8306df352b059b7bccac25edee45d111b7b4ba8426deb559111b79cbb1056ddf0a5651b778195a26ddd0ec289b76c3b1146dd72ec413b73ccad036dbf0ea849b6f83b1126dbd12b447b6ec4ad126db732b40bb6bcab1806d9f32b415b5fc589946d7e12b451b5f44aca26d7b161689b5dccad04ed6f32b40fb57cca9806d3f52b219b3fccad05ecfe2ec093b3f4cac22ecfb32b093b3dd4ac85ecef45d811b37cbaa026cbf559811b1fd58c86ebff163459aff8d70256bfd1152d1aff0d8c256bfb12a2d1afe8d8c23ebf936308dafdc568c26bf63540c1afd4d88306bf3563059afbcd8c25ebee4cd111afb53a4446beb35a109af9cd71056bdf115651af78435a26bdd15c451af6c570a26bd735c413af3cd8d056bbf12a651aef858d146bbd129689aeec58ca26bb7363413aebcd8d03eb9f36340dadfc56a126b7e15c449adf458d126b7b163447addcd8d02eb6f354601ad7cd89806b3f563219abfcd8d05eafe35c093abf4d8c24eafb36308babdd58c85eaef4cd811ab7d3a6046abf35a809a9fd58c8169ff163443a7f8c742069fd32b081a7ecd8c2069f7563043a7bcc750069df32b401a6fcd8d00697f563203a3fdd8887e7ff76221d9ffa2343667fd6455139ff14a43667fb2e85139fe91705467f95610d99fdcd6144e7f64cc1519fd558430e7f3a8c0d99fbe90d44e7eea8c0c39fb5a845467eb7111519f9e2358667df6458939f7a115a2e7dd8556179f6e23585e7d78456939f3d4a58667bf2e88939ef8ca985e7bd32868b9eecca1a4e7b75296179ebd17284679f5616199dfcd6224e77e3626179df4d81a4e77b36068b9ddd58585e76f4cca119d7d58580e73fa8c6199bfe90e24e6fea446939bf695185e6fba8c6179bde911a2e6efa8c6039b7da868466bf711a1199fda948565ff6a521397f99942265fd2ec08997ed3b01465f76a505197bd9950265df2ec40996fd3b084657f6a521193fdc548563ff7152138ff9c342263fd55c0518fecd702263f77150518fbdc350263df55c2118efcd7102637f7152118bfd4748061ffae22217ffe981a7dffea6309f7ff5031d65ffc8a90db7fed9a1455ffa66a1157fe488d525ff8ae109f7fdd421d65ff650b1597fd4c0d52dff46a91157fccb81525ff22e21497fc6a8436dfefa585157fba968455fed80b5497fb2a84315feb8585417faa168505fe98d11557f9e321525fe68ca1497f96264505fe3a6341f7f7d032b65fde40d8d97f7503630dfdc82a2d97f6d085d45fda4233517f6698d075fd72c29537f58b1154dfd56a91137f4e888b65fcf8117517f3a04cd45fcda222c37f2e34454dfc78a961b7efd9a2255fbe82a6597ef5086b45fbc86868d7eed1a2305fba6295097ee62a1965fb7460ad17ed8c4c55dfb56685097ece1a1a55faf86868f7eba868c45fad8684c17eaea60c45fa766a8157e7c88ea25f9e423a517e758a6225f9b66a8137e5d8aa145f8fae141f7dfd422b65f7eae141d7df4b0ac4df7c8a82d97ded181d45f7a66a1137de5522365f775488c37dd8c0d54df754e03517dcea80b65f6f6889517dba96844df6daa02c37dae340d45f6750ba197d7cc0ea2df5e2c4a937d74c4e85df5b303a937d5d42e85df4f6a98157cfcb82a25f3e6a98137cf59a2225f3b4e0a517cddaa2145f2f2e2a097c7ea8586deffa588957bfa889965efd811ad17bf2981a55efba6068f7be98a8c45ef9aa06597bdda22c45ef650b1577bd5aa0c45ef3a6068d7bbe942305eeea195097bb6981305eeba585097b9e96a055edf80ba897b7a04e945edda1a8517b6e96a04ded7a198897b3ea85815ebf858a817afa88990debd8686817aeea8190deb7a606817abe16a805e9f8d1a1579fe322a25e7e8d1a1379f6a62145e7b8d0a5179de962225e6f8caa09797e266805e3f8ab21b77fe0ad165dfe66c09577f5094b45dfc86b08d77ed8a8c25dfa46c0c177e62ac165df786b09777d9194345df566a10977ce1ac255defa222d177ba1ac23dded86a0c177aea64445de766c415777d095945dde22568977758b0a25ddb66c413775d8b1145dcf86b40d76fd8aa125dbe62c44976f60ad11ddbb86b40b76de0ad125daf46c601767e2ac865d7f86b41775f99b024dd7d86b08b75ee2ac85dd7786b09375bd195845d5f66a80974fe1ad055cffa2265173fa0ad145cfd82b28973ee1ad04dcf7a2168973be1ad03dcdf86a60172fea66045c7fae221f6ffeb88875bfe50d0d96ff4b1544dbfc8a90d96fed9a144dbfa4631516fe5530365bf73435136fd953030dbf54e11516fcea84365befa585136fb9a30545bedaa10c36fae344545be750d6196f7cb1624dbde30568b6f74c5585dbdb3056936f5d43585dbcf8a96196efd9a224dbbe86a6176ef61a1a2dbbb8a96176ede1a1a4dbaf463a116e7d531865b7f3438936df8d11a4db7d3546176decd11a2db7754c6176dbd53180db5f4e1a116cfea85865affa588936bfa98985dafda606936beea8585daf7a6068b6bbda32845adfaa16036afe346845a7f6ac21567fdab084d9fe2e508967f59b02259fb4e505167ddab01459ef2e5409677d9b10259bf4e521165fdab08458ffaa321b5ffe88d1657fea5c0955ff6054b457fca630955fee0a8b457faa6308f5fe6a8c1657f7a630975fd9a344457f56a91115fce98c2357efa1a3095fba9503057eda620c15fae9684257e7a5c4155f7e0559457de80d6895f768711457dba5c4135f5e870a257cfa634155efe0a99457bea234515ef60a5a257bba634135ede88ca257afa6340f5e7ea8c86577fa634175dfa97024d77da630935deea8c85d777a6308b5dbda3604575f6a98115cfe98d0356ffa1a8495bfa8711256fda234495bee98d02d6f7a234475bbe9518056dfa626015afe96a02567faa320557fe88d10d5fe85d08157f61ac2055fbaa304357de98c2055ef85d401577e1ad0055bfaa320355fe98d0054ff8d52154ffe35484d3fe8cd0894ff6a701453fb8d50514fde9702253ef8cd4094f7ea708453bf8d52114dfe9710252ff89d20147fe3a886cfff8e84593ffa3a8164ffd8e90973ff23a4234ffb6a83093fe9aa4424ff97290953fdd580b44ff65610d13fd54a4304ff38e90953fbea80b44feeaa10d13fb62a4304feb8e908f3f9e3a8864fdf8e94173f7a3a885cfdd8e908b3f6dca424cfd78e90933f3e3a5034fbf6a88493efa3a502cfbd8e84473eedca1124fb78e84493ebdaa6024f9f7294153dfd581944f7e7294133df5ca0a24f7b3606893dddca1144f6f5616113d7d4a5804f3f8e94153bfea81944efe8e94133bf63a0a24efb8e84513bde981a24eefaa16113b7e2a5804ebf8e940f39fe3a8834dff8ea20b37f9ab0124dfd8ea04737edca8124df78ea04937bdab0824ddf8ea20736fdca8824d7f8ea20933fdca8854bff72a2132ff958c144bfd7290892fecd8c224bf772a0512fbd58c844bdf7294092efcd8d024b7f72a2112bfd4ac8049ff8ea2151ffe3a884c7feaa30511ff63a42247fb8ea0511fde98c2247efaa32111f7e3a50247bf8ea2111dfe98d0246ff8ab20117fe3a883c3ffb1a220fffec21a7bffeb0b09efff5111d63ffcb1909effed181d63ffa463158ffe488d52bff89510daffddd21453ff674a114ffd4c0d523ff4751114ffccc61523ff231a148ffc6c4436bfefac8514ffbab28453fed843548ffb2b44453feb858548ffaa168523fe9b110c4ff9e321503fe68ca140ff96344503fe3b0b41eff7d112b63fde4458d8ff7511630bfdcb0b41cff6c86a54bfda21c552ff66508b63fd7501750ff5940cd43fd5751112ff4ec08b63fcf881750ff3a20cd43fcdad1112ff2ec08b0bfc7b1941efefd182b63fbeb1941cfef486ac4bfbc4688d8feed1a230bfba223552fee6540b63fb7508750fed9d2844bfb5518350fecec40b63faf888750febab2844bfad898350feaec40b0bfa7463a18fe7c88ea2bf9e21ca92fe7488ea4bf9b2a3a16fe5d18e85bf8f95161afdfdd22253f7e942658fdf5406b43f7c950658fded422b43f7a2a3156fde6521a33f775488c0fdd9d05423f75748508fdce521a53f6f94868efdbab08c43f6dad0310fdae521303f6774a814fd7cc0ea23f5e503a50fd75d2a04bf5b741888fd5dd0a143f4f751814fcfcc62a23f3e751812fcf5462943f3b748888fcddd42143f2f31aa08fc7ec4586beffac8894fbfac09963efd881ad0fbf2c41963efb888ad0fbe918c55bef9b08694fbdec21a3bef6742310fbd5d40c43ef3b0868cfbbea22303eeeac1508fbb6b21423eebb084c0fb9eb2a053edf843a88fb7a20e943eddaca812fb6eb0a143ed7ac1888fb3eb46053ebf858a88fafab4604bebd898a50faeeb42143eb7ac8888fabe16a823e9fb11604f9fe322a03e7eb02642f9f6c4190be7b948680f9dec21a03e6f8caa00f97e346803e3fb1a21ef7fec68873dfe4650d8f7f487544bdfc46c0d8f7ec8ad44bdfa46c0c2f7e6544363df7748512f7d942c543df5519150f7cec44363defac8512f7ba22c543ded899150f7aec4430bde7465618f77c87624bdde22568af774895a4bddb2a5616f75d19585bdcf46c618f6fc8ae24bdbe22c692f6f48b1a2bdbb2ac616f6dd1b185bdaf46c602f67e545863d7f748892f5fa52985bd7d951616f5ee521a2bd77948692f5bd42e843d5f519a10f4fec45863cffac8892f3fac2985bcfdb11616f3eec21a4bcf7b0868af3be22e843cdf899a10f2fec4580bc7f95321aeffe50d163bfe74c094eff5414b43bfc953058efee52c25bbfa50d0d0efe652c233bf7742308efd9530303bf574a108efce52c253befb022d0efba52c23bbedad1110efae528303be774c414ef7d415943bde305688ef75d3104bbdb744288ef5dd11143bcf953218eefe52d05bbbe74c092eef654c85bbbb94b08aeede52c24bbaf50d610ee7e52d033b7f742848edf9d11123b7d94b40aedee50d11bb77943448edbd531803b5f74a808ecfe52d053affb02650ebfa50d143afd94b412ebee50ca23af7b01688ebbe52d03badfad1810eafe529803a7f754214e7fdd5084b9fe31d088e7f54741439fb74c088e7ddd501439ef31d408e77d4748439bf74c408e5fdd508438ffb1321adffec0d1637feacc094dff6214b437fcb13058dfeec2c25b7fa88d0d0dfe6c2c2537f79422d0dfdac2c23b7f5751110dfcec2c2337efac2308dfbaa303037edaca108dfaec283037e7acc414df7e2159437de845688df76b3104b7dbac4450df5eb10a237cfb13218defec2d05b7beacc092def6c4c85b7bbb0b092dedec2c22b7af88d610de7ec2d05377f942650ddfac0d14377db0b412ddee505a23777b03288ddbec2d03b75f751810dcfec2d0336ffac2848dbfab111236fdb0b40adbeec0d1236f7b03446dbbea318036dfaca808dafec2980367fad4214d7feb5084b5fe85d088d7f62741435fbad4050d7deb302235ef85d408d77e2748435bfad4210d5feb310234ffb13204cffec0d10b3fe8cd080cff6c4c10b3fb94b080cfdec2c2033ef8cd400cf7ec4c80b3bf94b400cdfec2d0032ff8d5200c7fe56886afff958458bffa568162ffd959096bff1d84252ffb5282d0bfe94a4342ff995908cbfddd40c22ff6751108bfd5584302ff3959094bfbec40b42feeb110d0bfb656423afeb9510c0bf9e568862fdf959416bf7a56885afdd761092bf6e56422afd7959092bf3dd85052fbf528650bef9d8504afbd328688beedd80a22fb7760450bebd4a5842f9f95940cbdfdd42122f7e95940abdf5d81122f7b958446bdde561122f6f751808bd7d585802f3f959414bbfec41942efe959412bbf6561142efb958288bbdec21a22eefb11610bb7e56503aebf951600b9fdd88852dff762212b7f94ac142dfd32b088b7edd84222df7762050b7bd4ac842ddf32b408b6fdd85022d7f762210b3fe568832bff95a20aaff9d50122bfd762048afee56811abf795a048afbdd50822bdf762208aefe56881ab7f95a208abfd58c8029ff95a2149ffe56884a7feb130509ff65681427fb9590889fdec2c2227efb132109f7e5688427bf9594089dfec2d0226ff95a20e97fe54c8023ffb1a21a7ffec61161ffeb1a0587ff6c64259ffcae10947fee2a0b41ffa8a90d07fe6c64251ff79502d07fda544341ff5b1908e7fcec64231fefad03087fbab44421fedaa10c07faec44301fe7b1a2187f7ec65059fdeb1a2167f76b84249fdbb190927f5ec64229fcfae14147efe2a1941fbeae14127ef61a1a21fbbae04507edeb80a21faf8a96107e7ec65051f7f9506507dfac65049f7db184507dee521a21f77b182887dbe545841f5fb1940e7cfec65031effad08487bfac65029efdae04487beec61121ef7b184467bbeb46021edfaa16007afec45801e7fae221477feb88849dfe8ab05077f61ac221dfbae205077deb84221def8ab210777e1ad021dbfae221075feb85021cffb1a2146ffec68849bfe9530506ff6c68141bfb94b0886fdec64221bef9532106f7ec68841bbf94b4086dfec65021affb1a20e67fec688317ffb1a20a5ffab501217fdae20485feec681217f7b1a0465fbeb508217dfae22085efec6882177fb1a2065bfea8c8015ffb132004ffec68810fffb184423ffac68108ffd8e90803fee564200ff7b190803fbec68808fdf8e94003efe565000f7fb194003bfe3a8800dff95a2002ffec688007ff

def entry (i : Nat) : Nat := (catalogue >>> (38 * i)) &&& 0x3fffffffff

def catAux (code : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel + 1, start, n =>
    if n ≤ 1 then entry start
    else
      let nl := n >>> 1
      if code < ((entry (start + nl)) &&& 32767) then catAux code fuel start nl
      else catAux code fuel (start + nl) (n - nl)

def catGet (code : Nat) : Nat := catAux code 12 0 1941

def original (record : Nat) : Nat := record &&& 32767
def orbit (record : Nat) : Nat := (record >>> 15) &&& 31
def relabel (record : Nat) : Nat := record >>> 20

def checkWord (w : Nat) : Bool :=
  if 11 ≤ countBits 15 w then
    let record := catGet w
    (original record == w) &&
      decide (((List.range 6).map (image (relabel record))).Nodup) &&
      representatives[orbit record]? == some (moveWord w (relabel record))
  else true

def checkBlock (b : Nat) : Bool :=
  (List.range 256).all fun i => checkWord (256*b+i)


set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem allBlocks (b : Nat) (small : b < 128) : checkBlock b = true :=
  List.all_eq_true.mp (show (List.range 128).all checkBlock = true by decide +kernel) b (List.mem_range.mpr small)

theorem dense_graph_representatives (w : Nat) (small : w < 2^15) (large : 11 ≤ countBits 15 w) :
    ∃ rep ∈ representatives, ∃ move, ((List.range 6).map (image move)).Nodup ∧ moveWord w move = rep := by
  have block := allBlocks (w/256) (by omega)
  have tested := List.all_eq_true.mp block (w%256) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have eq : 256*(w/256)+w%256 = w := by omega
  change checkWord (256*(w/256)+w%256) = true at tested
  rw [eq] at tested
  simp only [checkWord, if_pos large, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at tested
  exact ⟨_,List.mem_of_getElem? tested.2,relabel (catGet w),tested.1.2,rfl⟩


end WeightNineteenPairGraphs

theorem OMA.solution : OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H1_R1.H1 := by
  intro A size maxPair overlap
  obtain ⟨w,small,large,atPair⟩ := WeightNineteenPairGraphs.encode_pair_layout A size maxPair overlap
  obtain ⟨rep,good,move,permutation,image⟩ := WeightNineteenPairGraphs.dense_graph_representatives w small large
  refine ⟨w,small,?_ ,rep,good,move,permutation,?_⟩
  · intro i
    have within : i.val < WeightNineteenPairGraphs.pairs.length := by
      simpa only [WeightNineteenPairGraphs.pairs_length] using i.isLt
    change w.testBit i.val = true ↔ ∃ p,
      A (WeightNineteenPairGraphs.pairs[i.val]!).1 p = true ∧
      A (WeightNineteenPairGraphs.pairs[i.val]!).2 p = true
    have pair_eq : WeightNineteenPairGraphs.pairs[i.val]! = WeightNineteenPairGraphs.pairOf i :=
      getElem!_pos WeightNineteenPairGraphs.pairs i.val within
    rw [pair_eq]
    exact atPair i
  · exact image
