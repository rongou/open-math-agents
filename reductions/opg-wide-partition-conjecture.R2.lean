import OMAStatements.S_opg_wide_partition_conjecture

/-!
# A wide-partition reduction by multiplicities

A partition with distinct parts has the reversed row filling. A partition with just one
duplicated minimum length q ≥ 3 embeds into the staircase with minimum q repeated twice.
Extend that staircase by adding one top row and reserving a last-column symbol from {1,2}
different from the last symbol of the preceding top row. Hall's condition follows by counting
the possible common forbidden symbols in any set of columns. The only tight range uses all
rows for each such symbol, so the old last-column symbol can be excluded or is the sole
forbidden symbol. This produces the claimed fillings.

The reverse implication follows from counting symbols ≤ k in columns and restricting rows.
The remaining cases are a part of multiplicity three or two distinct repeated sizes, and a
unique repeated part that is not minimal. See Chow–Fan–Goemans–Vondrák (2003)
for the reverse direction. Daugherty et al. (arXiv:2610.29291), Theorem 3.2, handles one
repeated part under a missing-length condition. Here the construction allows all larger
lengths to occur, and an arbitrary duplicated minimum at least three.
-/

-- Credit: @Air-crypto
namespace OMA.R_opg_wide_partition_conjecture_R2

open OMA.S_opg_wide_partition_conjecture
open Finset

private theorem latin_of_unique_repeated_minimum {lam : Multiset ℕ} {q : ℕ} (hq : 3 ≤ q)
    (hmin : ∀ a ∈ lam, q ≤ a) (hqcount : lam.count q ≤ 2)
    (hrest : ∀ a ≠ q, lam.count a ≤ 1) : IsLatin lam := by
  /- Row lengths from the top for the staircase with a second final row of length q. -/
  let row (q t i : ℕ) : ℕ := q + (t - i)

  /- Zero-based Latin symbols, available in each row up to its length. -/
  let Filled (q t : ℕ) (T : ℕ → ℕ → ℕ) : Prop :=
    (∀ i < t+2, ∀ j < row q t i, T i j < row q t i) ∧
    (∀ i < t+2, ∀ j k, j < row q t i → k < row q t i → T i j = T i k → j = k) ∧
    (∀ i < t+2, ∀ j < t+2, ∀ c, c < row q t i → c < row q t j →
      T i c = T j c → i = j)

  have occurrences {q t : ℕ} {T : ℕ → ℕ → ℕ} (hT : Filled q t T)
      (a : ℕ) {J : Finset (Fin (q+t))}
      (hJ : ∀ j ∈ J, ∃ i < t+2, j.val < row q t i ∧ T i j.val = a) :
      J.card ≤ ((Finset.range (t+2)).filter (fun i => a < row q t i)).card := by
    classical
    let f (j : J) : ℕ := Classical.choose (hJ j.1 j.2)
    have hf (j : J) := Classical.choose_spec (hJ j.1 j.2)
    let g (j : J) : ↥((Finset.range (t+2)).filter (fun i => a < row q t i)) := by
      refine ⟨f j,mem_filter.mpr ⟨mem_range.mpr (hf j).1,?_⟩⟩
      rw [← (hf j).2.2]
      exact hT.1 _ (hf j).1 _ (hf j).2.1
    have hinj : Function.Injective g := by
      intro j k he
      have hfk : f j = f k := congrArg Subtype.val he
      have hs := hf k
      change f k < t+2 ∧ k.1.val < row q t (f k) ∧ T (f k) k.1.val = a at hs
      rw [← hfk] at hs
      have hk := hf j
      have h := hT.2.1 _ hk.1 j.1.val k.1.val hk.2.1 hs.2.1 (hk.2.2.trans hs.2.2.symm)
      exact Subtype.ext (Fin.ext h)
    simpa using Fintype.card_le_of_injective g hinj

  have extend {q t : ℕ} (hq : 3 ≤ q) (ht : 1 ≤ t)
      {T : ℕ → ℕ → ℕ} (hT : Filled q t T) (hLast : T 0 (q+t-1) < 2) :
      ∃ S, Filled q (t+1) S ∧ S 0 (q+t) < 2 := by
    classical
    let w := q+t
    let r := t+2
    let l : Fin w := ⟨w-1, by omega⟩
    let prev := T 0 l.val
    let v := 1-prev
    have hprev : prev < 2 := hLast
    have hv : v < 2 := by dsimp [v]; omega
    have hne : v ≠ prev := by dsimp [v]; omega
    let A (j : Fin w) := (range (w+1)).filter fun a =>
      a ≠ v ∧ ∀ i < r, j.val < row q t i → T i j.val ≠ a
    have hall : ∀ J : Finset (Fin w), J.card ≤ (J.biUnion A).card := by
      intro J
      by_cases he : J = ∅
      · simp [he]
      let P := (range (w+1)).erase v
      have hP : P.card = w := by
        simp [P,card_erase_of_mem,mem_range,show v < w+1 by omega]
      let B := P \ (J.biUnion A)
      have hsub : J.biUnion A ⊆ P := by
        intro a ha
        obtain ⟨j,_,hj⟩ := mem_biUnion.mp ha
        obtain ⟨h1,h2,_⟩ := mem_filter.mp hj
        exact mem_erase.mpr ⟨h2,h1⟩
      have hB : B.card = w-(J.biUnion A).card := by
        rw [card_sdiff_of_subset hsub,hP]
      have hocc (a : ℕ) (ha : a ∈ B) (j : Fin w) (hj : j ∈ J) :
          ∃ i < r, j.val < row q t i ∧ T i j.val = a := by
        by_contra! hn
        have hpa := mem_sdiff.mp ha
        have hh := mem_erase.mp hpa.1
        exact hpa.2 (mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨hh.2,hh.1,hn⟩⟩)
      have hJw : J.card ≤ w := by
        simpa [w] using Finset.card_le_univ J
      have hBbound : B.card ≤ w-J.card := by
        by_cases hs : J.card < r
        · have hBa (a : ℕ) (ha : a ∈ B) : a ≤ w-J.card := by
            by_cases hq' : a < q
            · dsimp [w,r] at *
              omega
            · have hsub' :
                  ((range (t+2)).filter fun i => a < row q t i) ⊆ range (w-a) := by
                intro i hi
                have hh := (mem_filter.mp hi).2
                simp only [mem_range]
                dsimp [row,w] at *
                omega
              have hh := (occurrences hT a (hocc a ha)).trans (card_le_card hsub')
              simp only [card_range] at hh
              have hjpos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he)
              omega
          have hBset : B ⊆ (range (w-J.card+1)).erase v := by
            intro a ha
            exact mem_erase.mpr ⟨(mem_erase.mp (mem_sdiff.mp ha).1).1,mem_range.mpr (by have := hBa a ha; omega)⟩
          have hvm : v ∈ range (w-J.card+1) := by
            rw [mem_range]
            dsimp [w,r] at *
            omega
          have hbc := card_le_card hBset
          rwa [card_erase_of_mem hvm,card_range,Nat.add_sub_cancel] at hbc
        · have hlow (a : ℕ) (ha : a ∈ B) : a < q ∧ J.card = r := by
            have hbound := occurrences hT a (hocc a ha)
            have hrbound : ((range r).filter fun i => a < row q t i).card ≤ r := by
              exact (card_filter_le _ _).trans_eq (card_range _)
            have hr' : J.card = r := by dsimp [r] at *; omega
            refine ⟨?_,hr'⟩
            by_contra! hqa
            have hsmall : ((range r).filter fun i => a < row q t i) ⊆ range t := by
              intro i hi
              have ha' := (mem_filter.mp hi).2
              rw [mem_range]
              dsimp [row] at ha'
              omega
            have hcard := card_le_card hsmall
            rw [card_range] at hcard
            dsimp [r] at *
            omega
          by_cases hl : l ∈ J
          · have hbs : B ⊆ {prev} := by
              intro a ha
              obtain ⟨i,_,hi,hval⟩ := hocc a ha l hl
              have hi0 : i = 0 := by
                change w-1 < q+(t-i) at hi
                dsimp [w] at *
                omega
              subst i
              exact mem_singleton.mpr hval.symm
            have hcard := card_le_card hbs
            simp only [card_singleton] at hcard
            by_cases hb : B.Nonempty
            · obtain ⟨a,ha⟩ := hb
              have hr' := (hlow a ha).2
              dsimp [w,r] at *
              omega
            · simp [Finset.not_nonempty_iff_eq_empty.mp hb]
          · have hprevB : prev ∉ B := by
              intro hp
              have hocc' (j : Fin w) (hj : j ∈ insert l J) :
                  ∃ i < t+2, j.val < row q t i ∧ T i j.val = prev := by
                rcases mem_insert.mp hj with rfl | hj
                · exact ⟨0,by omega,by simp [row,l,w]; omega,rfl⟩
                · exact hocc prev hp j hj
              have hbig := occurrences hT prev hocc'
              have hcap : ((range (t+2)).filter fun i => prev < row q t i).card ≤ r := by
                exact (card_filter_le _ _).trans_eq (card_range _)
              rw [card_insert_of_notMem hl] at hbig
              have hr' := (hlow prev hp).2
              omega
            have hbs : B ⊆ ((range q).erase v).erase prev := by
              intro a ha
              have hv' := (mem_erase.mp (mem_sdiff.mp ha).1).1
              refine mem_erase.mpr ⟨fun h => hprevB (h ▸ ha),mem_erase.mpr ⟨hv',?_⟩⟩
              exact mem_range.mpr (hlow a ha).1
            have hvc : v ∈ range q := mem_range.mpr (by omega)
            have hpr : prev ∈ (range q).erase v :=
              mem_erase.mpr ⟨hne.symm,mem_range.mpr (by omega)⟩
            have hcard := card_le_card hbs
            rw [card_erase_of_mem hpr,card_erase_of_mem hvc,card_range] at hcard
            by_cases hb : B.Nonempty
            · obtain ⟨a,ha⟩ := hb
              have hr' := (hlow a ha).2
              dsimp [w,r] at *
              omega
            · simp [Finset.not_nonempty_iff_eq_empty.mp hb]
      omega
    obtain ⟨f,hf,hA⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' A).mp hall
    let U : ℕ → ℕ → ℕ
      | 0,j => if hj : j < w then f ⟨j,hj⟩ else v
      | i+1,j => T i j
    have hF (j : Fin w) := mem_filter.mp (hA j)
    have htop : row q (t+1) 0 = w+1 := by simp [row,w]; omega
    have hshift (i : ℕ) : row q (t+1) (i+1) = row q t i := by simp [row]
    refine ⟨U,⟨?_,?_,?_⟩,?_⟩
    · intro i hi j hj
      cases i with
      | zero =>
        rw [htop] at hj ⊢
        change (if h : j < w then f ⟨j,h⟩ else v) < w+1
        split
        · exact mem_range.mp (hF _).1
        · omega
      | succ i =>
        rw [hshift] at hj ⊢
        exact hT.1 i (by omega) j hj
    · intro i hi j k hj hk hh
      cases i with
      | zero =>
        rw [htop] at hj hk
        change (if h : j < w then f ⟨j,h⟩ else v) =
          (if h : k < w then f ⟨k,h⟩ else v) at hh
        split at hh <;> split at hh
        · exact congrArg Fin.val (hf hh)
        · exact ((hF _).2.1 hh).elim
        · exact ((hF _).2.1 hh.symm).elim
        · omega
      | succ i =>
        rw [hshift] at hj hk
        exact hT.2.1 i (by omega) j k hj hk hh
    · intro i hi j hj c hci hcj he
      cases i with
      | zero =>
        cases j with
        | zero => rfl
        | succ j =>
          rw [hshift] at hcj
          have hc : c < w := by dsimp [row,w] at *; omega
          have hh : f ⟨c,hc⟩ = T j c := by simpa only [U,dif_pos hc] using he
          exact ((hF ⟨c,hc⟩).2.2 j (by omega) hcj hh.symm).elim
      | succ i =>
        cases j with
        | zero =>
          rw [hshift] at hci
          have hc : c < w := by dsimp [row,w] at *; omega
          have hh : T i c = f ⟨c,hc⟩ := by simpa only [U,dif_pos hc] using he
          exact ((hF ⟨c,hc⟩).2.2 i (by omega) hci hh).elim
        | succ j =>
          rw [hshift] at hci hcj
          exact congrArg Nat.succ (hT.2.2 i (by omega) j (by omega) c hci hcj he)
    · change (if h : w < w then f ⟨w,h⟩ else v) < 2
      simpa using hv


  have shift_inj {q j k d : ℕ} (hj : j < q) (hk : k < q)
      (h : (j+d)%q = (k+d)%q) : j = k := by
    have hh : j+d ≡ k+d [MOD q] := h
    have ht := Nat.ModEq.add_right_cancel (Nat.ModEq.refl d) hh
    have he : j%q = k%q := ht
    simpa only [Nat.mod_eq_of_lt hj,Nat.mod_eq_of_lt hk] using he

  have shift_distinct {q j a b : ℕ} (ha : a < q) (hb : b < q)
      (hne : a ≠ b) : (j+a)%q ≠ (j+b)%q := by
    intro h
    rw [add_comm j a,add_comm j b] at h
    exact hne (shift_inj ha hb h)

  have base {q : ℕ} (hq : 3 ≤ q) : ∃ T, Filled q 1 T ∧ T 0 q < 2 := by
    let T : ℕ → ℕ → ℕ
      | 0,j => if j = q then 0 else if (j+2)%q = 0 then q else (j+2)%q
      | 1,j => j
      | _,j => (j+1)%q
    have hqpos : 0 < q := by omega
    have hr (i : ℕ) (hi : 0 < i) : row q 1 i = q := by simp [row]; omega
    have ht0 : row q 1 0 = q+1 := rfl
    have htpos (j : ℕ) (hj : j < q) : 0 < T 0 j := by
      simp only [T,if_neg (Nat.ne_of_lt hj)]
      split <;> omega
    have htne (j : ℕ) (hj : j < q) (a : ℕ) (ha : a < q) (hne : (j+2)%q ≠ a) :
        T 0 j ≠ a := by
      simp only [T,if_neg (Nat.ne_of_lt hj)]
      split
      · omega
      · exact hne
    have ht1 (j : ℕ) (hj : j < q) : T 0 j ≠ j :=
      htne j hj j hj (by
        simpa only [Nat.add_zero,Nat.mod_eq_of_lt hj] using
          (shift_distinct (j:=j) (by omega : 2 < q) (by omega : 0 < q) (by decide : (2:ℕ) ≠ 0)))
    have ht2 (j : ℕ) (hj : j < q) : T 0 j ≠ (j+1)%q :=
      htne j hj _ (Nat.mod_lt _ hqpos) (shift_distinct (by omega) (by omega) (by decide : (2:ℕ) ≠ 1))
    have hb12 (j : ℕ) (hj : j < q) : j ≠ (j+1)%q := by
      simpa only [Nat.add_zero,Nat.mod_eq_of_lt hj] using
        (shift_distinct (j:=j) (by omega : 0 < q) (by omega : 1 < q) (by decide : (0:ℕ) ≠ 1))
    refine ⟨T,⟨?_,?_,?_⟩,?_⟩
    · intro i hi j hj
      have hii : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases hii with rfl | rfl | rfl
      · rw [ht0]
        simp only [T]
        split
        · omega
        · split
          · omega
          · exact (Nat.mod_lt _ hqpos).trans (by omega)
      · exact hj
      · exact Nat.mod_lt _ hqpos
    · intro i hi j k hj hk he
      have hii : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases hii with rfl | rfl | rfl
      · rw [ht0] at hj hk
        by_cases hjq : j = q
        · subst j
          by_contra hne
          have hk' : k < q := by omega
          have := htpos k hk'
          have hz : T 0 q = 0 := by simp [T]
          rw [hz] at he
          omega
        by_cases hkq : k = q
        · subst k
          have hj' : j < q := by omega
          have := htpos j hj'
          have hz : T 0 q = 0 := by simp [T]
          rw [hz] at he
          omega
        have hj' : j < q := by omega
        have hk' : k < q := by omega
        simp only [T,if_neg hjq,if_neg hkq] at he
        split at he <;> split at he
        · exact shift_inj hj' hk' (by omega : (j+2)%q = (k+2)%q)
        · have := Nat.mod_lt (k+2) hqpos
          omega
        · have := Nat.mod_lt (j+2) hqpos
          omega
        · exact shift_inj hj' hk' he
      · exact he
      · exact shift_inj hj hk he
    · intro i hi i' hi' j hj hj' he
      have hii : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      have hii' : i' = 0 ∨ i' = 1 ∨ i' = 2 := by omega
      rcases hii with rfl | rfl | rfl <;> rcases hii' with rfl | rfl | rfl
      · rfl
      · exact (ht1 j hj' he).elim
      · exact (ht2 j hj' he).elim
      · exact (ht1 j hj he.symm).elim
      · rfl
      · exact (hb12 j hj he).elim
      · exact (ht2 j hj he.symm).elim
      · exact (hb12 j hj' he.symm).elim
      · rfl
    · simp [T]

  /- A descending staircase with an additional smallest row is Latin for every smallest length
  at least three. The two-row rectangle cases are covered by the same cyclic shift. -/
  have double_minimum_staircase (q t : ℕ) (hq : 3 ≤ q) : ∃ T, Filled q t T := by
    cases t with
    | zero =>
      let T (i j : ℕ) := if i = 0 then j else (j+1)%q
      refine ⟨T,?_,?_,?_⟩
      · intro i hi j hj
        by_cases he : i = 0
        · simpa [T,he] using hj
        · simpa [T,he,row] using Nat.mod_lt (j+1) (by omega : 0 < q)
      · intro i hi j k hj hk he
        by_cases hz : i = 0
        · simpa [T,hz] using he
        · simp only [T,if_neg hz] at he
          exact shift_inj (by simpa [row] using hj) (by simpa [row] using hk) he
      · intro i hi j hj c hc hc' he
        by_contra hne
        have hcomp : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by omega
        have hcl : c < q := by simpa [row] using hc
        have hdist : c ≠ (c+1)%q := by
          simpa only [Nat.add_zero,Nat.mod_eq_of_lt hcl] using
            (shift_distinct (j:=c) (by omega : 0 < q) (by omega : 1 < q) (by decide : (0:ℕ) ≠ 1))
        rcases hcomp with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact hdist he
        · exact hdist he.symm
    | succ t =>
      have hAll (m : ℕ) : ∃ T, Filled q (m+1) T ∧ T 0 (q+m) < 2 := by
        induction m with
        | zero => simpa using base hq
        | succ m ih =>
          obtain ⟨T,hT,hL⟩ := ih
          exact extend hq (by omega) hT (by simpa using hL)
      obtain ⟨T,hT,_⟩ := hAll t
      exact ⟨T,hT⟩



  /- Multiset of lengths in the double-minimum staircase. -/
  let staircase (q t : ℕ) : Multiset ℕ :=
    (List.ofFn (fun i : Fin (t+2) => row q t i) : Multiset ℕ)

  have isLatin_of_substaircase {lam : Multiset ℕ} {q t : ℕ} (hq : 3 ≤ q)
      (hsub : lam ≤ staircase q t) : IsLatin lam := by
    let L := sortedParts lam
    let M := List.ofFn (fun i : Fin (t+2) => row q t i)
    have hL : L.Pairwise (· ≥ ·) := Multiset.pairwise_sort _ _
    have hM : M.Pairwise (· ≥ ·) := by
      change M.Pairwise (· ≥ ·)
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      simp only [M,List.getElem_ofFn]
      dsimp [row]
      omega
    have hs : List.Sublist L M := by
      apply List.sublist_of_subperm_of_pairwise _ hL hM
      apply Multiset.coe_le.mp
      simpa only [L,M,staircase,sortedParts,Multiset.sort_eq] using hsub
    obtain ⟨e,he⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp hs
    obtain ⟨T,hT⟩ := double_minimum_staircase q t hq
    let f (i : ℕ) : ℕ := if hi : i < L.length then (e ⟨i,hi⟩).val else 0
    have fit (i j : ℕ) (hj : j < rowLen lam i) :
        i < L.length ∧ f i < t+2 ∧ rowLen lam i = row q t (f i) := by
      have hi : i < L.length := by
        by_contra! hn
        change j < L.getD i 0 at hj
        rw [List.getD_eq_default _ _ hn] at hj
        omega
      have hf : f i = (e ⟨i,hi⟩).val := dif_pos hi
      have bound : f i < t+2 := by
        rw [hf]
        have := (e ⟨i,hi⟩).isLt
        simpa only [M,List.length_ofFn] using this
      refine ⟨hi,bound,?_⟩
      have hshape := he ⟨i,hi⟩
      simp only [M,List.get_eq_getElem,List.getElem_ofFn] at hshape
      simpa only [rowLen,← show L = sortedParts lam from rfl,List.getD_eq_getElem _ _ hi,hf]
        using hshape
    refine ⟨fun i j => T (f i) j + 1,?_,?_⟩
    · intro i
      constructor
      · intro j hj
        obtain ⟨_,hi,hr⟩ := fit i j hj
        rw [Finset.mem_Icc,hr]
        have hv := hT.1 _ hi j (hr ▸ hj)
        change 1 ≤ T (f i) j + 1 ∧ T (f i) j + 1 ≤ row q t (f i)
        omega
      · intro j hj k hk he
        have ⟨_,hi,hr⟩ := fit i j hj
        exact hT.2.1 _ hi j k (hr ▸ hj) (hr ▸ hk) (by exact Nat.add_right_cancel he)
    · intro i i' j hne hj hj' he'
      have ⟨hi,hi',hr⟩ := fit i j hj
      have ⟨hi₂,hi₂',hr₂⟩ := fit i' j hj'
      have heq := hT.2.2 _ hi' _ hi₂' j (hr ▸ hj) (hr₂ ▸ hj') (Nat.add_right_cancel he')
      simp only [f,dif_pos hi,dif_pos hi₂] at heq
      exact hne (congrArg Fin.val (e.injective (Fin.ext heq)))


  let t := lam.sup - q
  apply isLatin_of_substaircase (q:=q) (t:=t) hq
  apply Multiset.le_iff_count.2
  intro a
  by_cases ha : a ∈ lam
  · have hb : a ≤ lam.sup := Multiset.le_sup ha
    have hqa := hmin a ha
    have haj : q ≤ a ∧ a ≤ q+t := by dsimp [t]; omega
    by_cases he : a = q
    · subst a
      apply hqcount.trans
      unfold staircase
      rw [List.ofFn_succ',List.ofFn_succ']
      simp [row]
    · have ham : a ∈ staircase q t := by
        unfold staircase
        rw [Multiset.mem_coe, List.mem_ofFn]
        refine ⟨⟨q+t-a,by omega⟩,?_⟩
        dsimp [row]
        omega
      exact (hrest a he).trans (Nat.succ_le_of_lt (Multiset.count_pos.mpr ham))
  · rw [Multiset.count_eq_zero_of_notMem ha]
    exact Nat.zero_le _

private theorem latin_of_distinct {lam : Multiset ℕ} (hd : lam.Nodup) : IsLatin lam := by
  let L := sortedParts lam
  have hL : L.Nodup := by
    show (↑L : Multiset ℕ).Nodup
    simpa [L,sortedParts] using hd
  have hn (i j : ℕ) (hj : j < rowLen lam i) : i < L.length := by
    by_contra! hi
    change j < L.getD i 0 at hj
    rw [List.getD_eq_default _ _ hi] at hj
    omega
  refine ⟨fun i j => rowLen lam i-j,?_,?_⟩
  · intro i
    constructor
    · intro j hj
      rw [mem_Icc]
      change 1 ≤ rowLen lam i - j ∧ rowLen lam i - j ≤ rowLen lam i
      exact ⟨by omega,by omega⟩
    · intro j hj k hk he
      change j < rowLen lam i at hj
      change k < rowLen lam i at hk
      change rowLen lam i-j = rowLen lam i-k at he
      omega
  · intro i i' j hne hj hj' he
    have hi := hn i j hj
    have hi' := hn i' j hj'
    change rowLen lam i-j = rowLen lam i'-j at he
    have heq : rowLen lam i = rowLen lam i' := by omega
    change L.getD i 0 = L.getD i' 0 at heq
    rw [List.getD_eq_getElem _ _ hi,List.getD_eq_getElem _ _ hi'] at heq
    exact hne ((List.Nodup.getElem_inj_iff hL).mp heq)


open scoped BigOperators

private theorem sum_take_get (L : List ℕ) (k : ℕ) :
    (L.take k).sum = ∑ i ∈ range k, L.getD i 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ,← ih]
    by_cases hk : k < L.length
    · rw [List.sum_take_succ _ _ hk,List.getD_eq_getElem _ _ hk]
    · have h := Nat.le_of_not_gt hk
      rw [(List.take_eq_self_iff L).mpr h, (List.take_eq_self_iff L).mpr (h.trans (Nat.le_succ _)),
        List.getD_eq_default _ _ h,add_zero]

private theorem countP_get (L : List ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (↑L : Multiset ℕ).countP P =
      ((range L.length).filter fun i => P (L.getD i 0)).card := by
  have h : (List.range L.length).map (fun i => L.getD i 0) = L := by
    apply List.ext_getElem
    · simp
    · intro i hi hi'
      simp only [List.getElem_map,List.getElem_range]
      exact List.getD_eq_getElem _ _ hi'
  conv_lhs => rw [← h]
  rw [Multiset.coe_countP,List.countP_map]
  have he : (List.range L.length).toFinset = range L.length := by ext i; simp
  simpa only [he,Function.comp_def] using ((List.nodup_range (n := L.length)).card_eq_countP
    (P := fun i => P (L.getD i 0))).symm

private theorem downset_eq_range (S : Finset ℕ) (h : ∀ i ∈ S, ∀ j ≤ i, j ∈ S) :
    S = range S.card := by
  by_cases hn : S.Nonempty
  · let m := S.max' hn
    have he : S = range (m+1) := by
      ext i
      rw [mem_range]
      exact ⟨fun hi => Nat.lt_succ_of_le (Finset.le_max' _ _ hi),
        fun hi => h _ (Finset.max'_mem S hn) _ (Nat.le_of_lt_succ hi)⟩
    conv_rhs => rw [he,card_range]
    exact he
  · simp [Finset.not_nonempty_iff_eq_empty.mp hn]

private theorem dominates_of_latin {m : Multiset ℕ} (h : IsLatin m) :
    Dominates (sortedParts m) (conjugate m) := by
  classical
  obtain ⟨T,hTr,hTc⟩ := h
  intro k
  let L := sortedParts m
  let r := L.length
  let w := m.sup
  let lengthAt : ℕ → ℕ := fun i => L.getD i 0
  have hsort : L.Pairwise (· ≥ ·) := Multiset.pairwise_sort _ _
  have hget (i : ℕ) : lengthAt i ≤ w := by
    by_cases hi : i < r
    · rw [show lengthAt i = L[i] from List.getD_eq_getElem _ _ hi]
      apply Multiset.le_sup
      have hm : ↑L = m := Multiset.sort_eq _ _
      rw [← hm,Multiset.mem_coe]
      exact List.getElem_mem hi
    · simp [lengthAt,show L.length ≤ i from Nat.le_of_not_gt hi]
  have hzero (i : ℕ) (hi : r ≤ i) : lengthAt i = 0 := List.getD_eq_default _ _ hi
  let col (j : ℕ) := (range r).filter fun i => j < lengthAt i
  have hcol (j : ℕ) : col j = range (col j).card := by
    apply downset_eq_range
    intro a ha b hab
    obtain ⟨hr,hl⟩ := mem_filter.mp ha
    have ha' := mem_range.mp hr
    have hb' : b < r := lt_of_le_of_lt hab ha'
    refine mem_filter.mpr ⟨mem_range.mpr hb',?_⟩
    by_cases hb : b = a
    · simpa [hb] using hl
    · have hba : b < a := lt_of_le_of_ne hab hb
      have hlen := List.pairwise_iff_getElem.mp hsort b a hb' ha' hba
      change j < L.getD b 0
      change j < L.getD a 0 at hl
      rw [List.getD_eq_getElem _ _ hb']
      rw [List.getD_eq_getElem _ _ ha'] at hl
      omega
  have conj (j : ℕ) (hj : j < w) : (conjugate m).getD j 0 = (col j).card := by
    have hj' : j < (conjugate m).length := by simpa [conjugate,w] using hj
    rw [List.getD_eq_getElem _ _ hj']
    have hc : (conjugate m)[j] = m.countP (fun p => j < p) := by
      simp only [conjugate,List.getElem_map,List.getElem_range]
    rw [hc]
    have hm : ↑L = m := Multiset.sort_eq _ _
    rw [← hm,countP_get]
  have conj0 (j : ℕ) (hj : w ≤ j) : (conjugate m).getD j 0 = 0 := by
    apply List.getD_eq_default
    simpa [conjugate,w] using hj
  let small (i j : ℕ) : Prop := j < lengthAt i ∧ T i j ≤ k
  have hrow (i : ℕ) :
      ((range w).filter (small i)).card = min k (lengthAt i) := by
    let I := range (lengthAt i)
    have hinj : Set.InjOn (T i) (↑I : Set ℕ) := by
      intro j hj l hl
      exact (hTr i).2 (mem_range.mp hj) (mem_range.mp hl)
    have himage : I.image (T i) = Icc 1 (lengthAt i) := by
      apply eq_of_subset_of_card_le
      · intro a ha
        obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
        exact (hTr i).1 j (mem_range.mp hj)
      · rw [card_image_of_injOn hinj,card_range,Nat.card_Icc]
        omega
    have hfs : ((range w).filter (small i)).image (T i) = Icc 1 (min k (lengthAt i)) := by
      ext a
      rw [mem_Icc]
      constructor
      · intro ha
        obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
        have hc := (mem_filter.mp hj).2
        have hmr := mem_Icc.mp ((hTr i).1 j hc.1)
        exact ⟨hmr.1,le_min hc.2 hmr.2⟩
      · intro ha
        have hmem : a ∈ I.image (T i) := by
          rw [himage,mem_Icc]
          exact ⟨ha.1,le_trans ha.2 (min_le_right _ _)⟩
        obtain ⟨j,hj,he⟩ := mem_image.mp hmem
        have hl := mem_range.mp hj
        exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_range.mpr (lt_of_lt_of_le hl (hget i)),
          hl,he ▸ le_trans ha.2 (min_le_left _ _)⟩,he⟩
    have hfi : Set.InjOn (T i) (↑((range w).filter (small i)) : Set ℕ) :=
      hinj.mono (fun _ hj => mem_range.mpr (mem_filter.mp hj).2.1)
    rw [← card_image_of_injOn hfi,hfs,Nat.card_Icc]
    omega
  have hsmallcol (j : ℕ) : ((range r).filter fun i => small i j).card ≤ min k (col j).card := by
    let S := (range r).filter fun i => small i j
    apply le_min
    · have hcinj : Set.InjOn (fun i => T i j) (↑S : Set ℕ) := by
        intro i hi i' hi' hh
        by_contra hn
        exact hTc i i' j hn (mem_filter.mp hi).2.1 (mem_filter.mp hi').2.1 hh
      have hmap : S.image (fun i => T i j) ⊆ Icc 1 k := by
        intro a ha
        obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
        have hp := (mem_filter.mp hi).2
        exact mem_Icc.mpr ⟨(mem_Icc.mp ((hTr i).1 j hp.1)).1,hp.2⟩
      have hc := card_le_card hmap
      rwa [card_image_of_injOn hcinj,Nat.card_Icc,show k+1-1 = k by omega] at hc
    · apply card_le_card
      intro i hi
      exact mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.1⟩
  have hcap (j : ℕ) :
      ((range k).filter fun i => j < lengthAt i).card = min k (col j).card := by
    have he : ((range k).filter fun i => j < lengthAt i) = range (min k (col j).card) := by
      ext i
      have hi : j < lengthAt i ↔ i ∈ col j := by
        constructor
        · intro h
          have hip : i < r := by
            by_contra! hir
            rw [hzero i hir] at h
            omega
          exact mem_filter.mpr ⟨mem_range.mpr hip,h⟩
        · exact fun h => (mem_filter.mp h).2
      have hm : i ∈ col j ↔ i < (col j).card := by
        conv_lhs => rw [hcol j]
        exact mem_range
      simp only [mem_filter,mem_range,hi,hm,lt_min_iff]
    rw [he,card_range]
  have hrect :
      ∑ i ∈ range r, min k (lengthAt i) ≤ ∑ i ∈ range k, lengthAt i := by
    calc
      _ = ∑ i ∈ range r, ∑ j ∈ range w, if small i j then (1 : ℕ) else 0 := by
        apply sum_congr rfl
        intro i _
        rw [← sum_filter, sum_const, nsmul_eq_mul,mul_one,hrow]
        rfl
      _ = ∑ j ∈ range w, ∑ i ∈ range r, if small i j then (1 : ℕ) else 0 := sum_comm
      _ ≤ ∑ j ∈ range w, ∑ i ∈ range k, if j < lengthAt i then (1 : ℕ) else 0 := by
        apply sum_le_sum
        intro j _
        rw [← sum_filter, ← sum_filter, sum_const, sum_const, nsmul_eq_mul,nsmul_eq_mul,
          mul_one,mul_one,hcap]
        exact hsmallcol j
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro i _
        rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
        have hi : ((range w).filter fun j => j < lengthAt i) = range (lengthAt i) := by
          ext j
          simp only [mem_filter,mem_range]
          exact ⟨And.right,fun hj => ⟨hj.trans_le (hget i),hj⟩⟩
        rw [hi,card_range]
        rfl
  have hleft : ((conjugate m).take k).sum = ∑ i ∈ range r, min k (lengthAt i) := by
    rw [sum_take_get]
    calc
      _ = ∑ j ∈ range k, (col j).card := by
        apply sum_congr rfl
        intro j _
        by_cases hj : j < w
        · exact conj j hj
        · rw [conj0 j (Nat.le_of_not_gt hj)]
          have hn : col j = ∅ := by
            apply Finset.eq_empty_iff_forall_notMem.mpr
            intro i hi
            have hp := (mem_filter.mp hi).2
            have ht := hget i
            omega
          simp [hn]
      _ = ∑ j ∈ range k, ∑ i ∈ range r, if j < lengthAt i then (1 : ℕ) else 0 := by
        apply sum_congr rfl
        intro j _
        rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
        rfl
      _ = ∑ i ∈ range r, ∑ j ∈ range k, if j < lengthAt i then (1 : ℕ) else 0 := sum_comm
      _ = _ := by
        apply sum_congr rfl
        intro i _
        rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
        have hi : ((range k).filter fun j => j < lengthAt i) = range (min k (lengthAt i)) := by
          ext j
          simp
        rw [hi,card_range]
        rfl
  rw [hleft,sum_take_get]
  exact hrect


private theorem latin_subpartition {m lam : Multiset ℕ} (he : m ≤ lam) (hl : IsLatin lam) :
    IsLatin m := by
  let L := sortedParts m
  let M := sortedParts lam
  have hL : L.Pairwise (· ≥ ·) := Multiset.pairwise_sort _ _
  have hM : M.Pairwise (· ≥ ·) := Multiset.pairwise_sort _ _
  have hs : List.Sublist L M := by
    apply List.sublist_of_subperm_of_pairwise _ hL hM
    apply Multiset.coe_le.mp
    simpa only [L,M,sortedParts,Multiset.sort_eq] using he
  obtain ⟨e,he'⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp hs
  obtain ⟨T,hTr,hTc⟩ := hl
  let f (i : ℕ) : ℕ := if hi : i < L.length then (e ⟨i,hi⟩).val else 0
  have fit (i j : ℕ) (hj : j < rowLen m i) :
      i < L.length ∧ rowLen m i = rowLen lam (f i) := by
    have hi : i < L.length := by
      by_contra! hn
      change j < L.getD i 0 at hj
      rw [List.getD_eq_default _ _ hn] at hj
      omega
    refine ⟨hi,?_⟩
    have hf : f i = (e ⟨i,hi⟩).val := dif_pos hi
    have hshape := he' ⟨i,hi⟩
    change L.getD i 0 = M.getD (f i) 0
    rw [hf, List.getD_eq_get _ _ ⟨i,hi⟩, List.getD_eq_get _ _ (e ⟨i,hi⟩)]
    exact hshape
  refine ⟨fun i j => T (f i) j,?_,?_⟩
  · intro i
    constructor
    · intro j hj
      have hr := (fit i j hj).2
      rw [hr]
      exact (hTr (f i)).1 j (hr ▸ hj)
    · intro j hj k hk he
      have hr := (fit i j hj).2
      exact (hTr (f i)).2 (hr ▸ hj) (hr ▸ hk) he
  · intro i i' j hne hj hj' hev
    obtain ⟨hi,hr⟩ := fit i j hj
    obtain ⟨hi',hr'⟩ := fit i' j hj'
    have hneq : f i ≠ f i' := by
      intro heq
      simp only [f,dif_pos hi,dif_pos hi'] at heq
      exact hne (congrArg Fin.val (e.injective (Fin.ext heq)))
    exact hTc _ _ j hneq (hr ▸ hj) (hr' ▸ hj') hev

private theorem wide_of_latin {lam : Multiset ℕ} (h : IsLatin lam) : IsWide lam :=
  fun _ hm => dominates_of_latin (latin_subpartition hm h)

private theorem latin_of_repeated_two {m : Multiset ℕ}
    (hmin : ∀ a ∈ m, 2 ≤ a) (h2 : m.count 2 = 2)
    (hd : ∀ a ≠ 2, m.count a ≤ 1) (h3 : 3 ∉ m) : IsLatin m := by
  classical
  let L := sortedParts m
  let r := L.length
  let len (i : ℕ) := rowLen m i
  have hL : (L : Multiset ℕ) = m := Multiset.sort_eq _ _
  have hcount (a : ℕ) :
      ((range r).filter fun i => len i = a).card = m.count a := by
    rw [← hL,Multiset.count,countP_get]
    apply congrArg Finset.card
    ext i
    change (i ∈ (range r).filter fun j => len j = a) ↔
      i ∈ (range r).filter (fun j => a = len j)
    simp only [mem_filter,eq_comm]
  let S := (range r).filter fun i => len i = 2
  have hS : S.card = 2 := (hcount 2).trans h2
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  have hlenp : len p = 2 := (mem_filter.mp hp).2
  have idx (i j : ℕ) (h : j < len i) : i < r := by
    by_contra! hi
    change j < L.getD i 0 at h
    rw [List.getD_eq_default _ _ hi] at h
    omega
  have sizes (i j : ℕ) (h : j < len i) : len i = 2 ∨ 4 ≤ len i := by
    have hi := idx i j h
    have hm : len i ∈ m := by
      rw [← hL,Multiset.mem_coe]
      change L.getD i 0 ∈ L
      rw [List.getD_eq_getElem _ _ hi]
      exact List.getElem_mem hi
    have hmin' := hmin _ hm
    have hthree : len i ≠ 3 := fun he => h3 (he ▸ hm)
    omega
  let T (i j : ℕ) := if i = p then j+1 else len i-j
  refine ⟨T,?_,?_⟩
  · intro i
    constructor
    · intro j hj
      change j < len i at hj
      change T i j ∈ Icc 1 (len i)
      rw [mem_Icc]
      by_cases he : i = p
      · subst i
        simp only [T,if_pos rfl]
        omega
      · simp only [T,if_neg he]
        omega
    · intro j hj k hk he
      change j < len i at hj
      change k < len i at hk
      change T i j = T i k at he
      by_cases ht : i = p <;> simp only [T,ht,if_true,if_false] at he <;> omega
  · intro i i' j hne hj hk he
    change T i j = T i' j at he
    change j < len i at hj
    change j < len i' at hk
    have hi := idx i j hj
    have hi' := idx i' j hk
    have h2nd (x y : ℕ) (hx : x ≠ p) (hy : y ≠ p) (hxy : x ≠ y) :
        ¬(x ∈ S ∧ y ∈ S) := by
      rintro ⟨hs,hs'⟩
      have hsub : ({x,y,p} : Finset ℕ) ⊆ S := by
        intro a
        simp only [mem_insert,mem_singleton]
        rintro (rfl|rfl|rfl) <;> assumption
      have hc := card_le_card hsub
      rw [hS] at hc
      simp [hxy,hx,hy] at hc
    by_cases hip : i = p
    · subst i
      simp only [T,if_pos rfl,if_neg hne.symm] at he
      rcases sizes i' j hk with ht|ht <;> omega
    by_cases hjp : i' = p
    · subst i'
      simp only [T,if_pos rfl,if_neg hne] at he
      rcases sizes i j hj with ht|ht <;> omega
    simp only [T,if_neg hip,if_neg hjp] at he
    have hh : len i = len i' := by omega
    by_cases hz : len i = 2
    · exact h2nd i i' hip hjp hne
        ⟨mem_filter.mpr ⟨mem_range.mpr hi,hz⟩,
          mem_filter.mpr ⟨mem_range.mpr hi',hh.symm.trans hz⟩⟩
    · let A := (range r).filter fun a => len a = len i
      have hsub : ({i,i'} : Finset ℕ) ⊆ A := by
        intro a
        simp only [mem_insert,mem_singleton]
        rintro (rfl|rfl)
        · exact mem_filter.mpr ⟨mem_range.mpr hi,rfl⟩
        · exact mem_filter.mpr ⟨mem_range.mpr hi',hh.symm⟩
      have hcc := card_le_card hsub
      have hh' : A.card ≤ 1 := (hcount (len i)).trans_le (hd _ hz)
      simp [hne] at hcc
      omega

private theorem latin_of_any_unique_repeated_minimum {n : ℕ} (lam : Nat.Partition n)
    {a : ℕ} (hmin : ∀ b ∈ lam.parts, a ≤ b) (ha : lam.parts.count a = 2)
    (hrest : ∀ b ≠ a, lam.parts.count b ≤ 1) (hw : IsWide lam.parts) :
    IsLatin lam.parts := by
  by_cases hsmall : 3 ≤ a
  · exact latin_of_unique_repeated_minimum hsmall hmin (by omega) hrest
  have ha' : a ∈ lam.parts := Multiset.count_pos.mp (by omega)
  have hpos := lam.parts_pos ha'
  have hc : a = 1 ∨ a = 2 := by omega
  rcases hc with rfl|rfl
  · have hsub : ({1,1} : Multiset ℕ) ≤ lam.parts := by
      apply Multiset.le_iff_count.mpr
      intro k
      by_cases hk : k=1
      · subst k
        simp [ha]
      · simp [hk]
    have hf := hw _ hsub 1
    change ((conjugate ([1,1] : List ℕ)).take 1).sum ≤
      ((sortedParts ([1,1] : List ℕ)).take 1).sum at hf
    have hs : sortedParts ([1,1] : List ℕ) = [1,1] :=
      List.mergeSort_eq_self (r := (· ≥ ·)) (by decide)
    rw [hs] at hf
    norm_num [conjugate,Multiset.sup_cons] at hf
  · have h3 : 3 ∉ lam.parts := by
      intro h3
      have hp : 1 ≤ lam.parts.count 3 := Multiset.one_le_count_iff_mem.mpr h3
      have hm : ({3,2,2} : Multiset ℕ) ≤ lam.parts := by
        apply Multiset.le_iff_count.mpr
        intro k
        by_cases h2 : k=2
        · subst k
          simp [ha]
        by_cases h3k : k=3
        · subst k
          simpa using hp
        · simp [h2,h3k]
      have hf := hw _ hm 2
      change ((conjugate ([3,2,2] : List ℕ)).take 2).sum ≤
        ((sortedParts ([3,2,2] : List ℕ)).take 2).sum at hf
      have hs : sortedParts ([3,2,2] : List ℕ) = [3,2,2] :=
        List.mergeSort_eq_self (r := (· ≥ ·)) (by decide)
      rw [hs] at hf
      norm_num [conjugate,Multiset.sup_cons] at hf
    exact latin_of_repeated_two hmin ha hrest h3

/-- Some part occurs at least three times, or two distinct parts occur at least twice. -/
def H1 : Prop :=
  ∀ (n : ℕ) (lam : Nat.Partition n),
    (∃ a, 3 ≤ lam.parts.count a) ∨
      (∃ a b, a ≠ b ∧ 2 ≤ lam.parts.count a ∧ 2 ≤ lam.parts.count b) →
    IsWide lam.parts → IsLatin lam.parts

/-- The unique repeated part exceeds the smallest part and occurs exactly twice. -/
def H2 : Prop :=
  ∀ (n : ℕ) (lam : Nat.Partition n) (a : ℕ),
    lam.parts.count a = 2 → (∀ b ≠ a, lam.parts.count b ≤ 1) →
    (∃ b ∈ lam.parts, b < a) →
    IsWide lam.parts → IsLatin lam.parts

theorem main : H1 → H2 → type_of% @OMA.S_opg_wide_partition_conjecture.main := by
  intro hMulti hNonmin n lam
  refine ⟨?_,wide_of_latin⟩
  intro hw
  by_cases hbig : ∃ a, 3 ≤ lam.parts.count a
  · exact hMulti n lam (Or.inl hbig) hw
  by_cases htwo : ∃ a b, a ≠ b ∧ 2 ≤ lam.parts.count a ∧ 2 ≤ lam.parts.count b
  · exact hMulti n lam (Or.inr htwo) hw
  by_cases hrepeat : ∃ a, 2 ≤ lam.parts.count a
  · obtain ⟨a,ha⟩ := hrepeat
    have hau : lam.parts.count a = 2 := by
      have hn : ¬ 3 ≤ lam.parts.count a := fun ha' => hbig ⟨a,ha'⟩
      omega
    have hb (b : ℕ) (hne : b ≠ a) : lam.parts.count b ≤ 1 := by
      by_contra! hh
      exact htwo ⟨b,a,hne,hh,ha⟩
    by_cases hc : ∃ b ∈ lam.parts, b < a
    · exact hNonmin n lam a hau hb hc hw
    · push Not at hc
      exact latin_of_any_unique_repeated_minimum lam hc hau hb hw
  · apply latin_of_distinct
    rw [Multiset.nodup_iff_count_le_one]
    intro a
    exact Nat.le_of_lt_succ (Nat.lt_of_not_ge fun ha => hrepeat ⟨a,ha⟩)

end OMA.R_opg_wide_partition_conjecture_R2
