import OMAReductions.R_oeis_a121571_R1_H2_R1

/-! Fixed-cardinality subset-sum certificates for distinct prime fourth powers.
Every prime above five has fourth power 1 modulo 240. The size of a selected
subset determines its residue, and the primes 2, 3, 5 supply eight offsets.
The exceptional low end for ranks 72 through 74 is a small-deletion problem
on the first 82 primes above five. -/

open private fourth_unbounded_coverage fourth_concrete_budget fourth_dyadic_mass from OMAReductions.R_oeis_a121571_R1_H2_R1

namespace OMA.R_oeis_a121571_R1_H2_R1_H1_R1
open Finset

/-- The remaining central ranks after the interval certificate. -/
def H1 : Prop := ∀ k q : ℕ, ((11 ≤ k ∧ k ≤ 13) ∨ (69 ≤ k ∧ k ≤ 71)) →
    1949626367 ≤ q → q ≤ 3898621695 →
    ∃ s ⊆ (823 : ℕ).primesLE \ {2,3,5}, s.card = k ∧
      (∑ p ∈ s, (p^4-1)/240) = q

/-- The four boundary ranks at the high end and the spare rank at the low end. -/
def H2 : Prop := ∀ k q : ℕ, 1949626367 ≤ q → q ≤ 3898621695 →
    ((k = 10 ∧ q ≤ 3000000000) ∨ (k = 75 ∧ 2500000000 ≤ q) ∨
     (72 ≤ k ∧ k ≤ 74 ∧ 2290000000 ≤ q)) →
    ∃ s ⊆ (823 : ℕ).primesLE \ {2,3,5}, s.card = k ∧
      (∑ p ∈ s, (p^4-1)/240) = q

/-- Quotient sums obtained by omitting eight to ten of the first 82 primes
above five. These complete the low end at ranks 72, 73 and 74. -/
def H3 : Prop := ∀ h u : ℕ, 8 ≤ h → h ≤ 10 → 34382136 ≤ u → u ≤ 374762136 →
    ∃ s ⊆ (439 : ℕ).primesLE \ {2,3,5}, s.card = h ∧
      (∑ p ∈ s, (p^4-1)/240) = u

lemma missing_ranks (cert : H3) {k q : ℕ} (hk : 72 ≤ k) (hk' : k ≤ 74)
    (hq : 1949626367 ≤ q) (hq' : q ≤ 2290000000) :
    ∃ s ⊆ (823 : ℕ).primesLE \ {2,3,5}, s.card = k ∧
      (∑ p ∈ s, (p^4-1)/240) = q := by
  let P := (439 : ℕ).primesLE \ {2,3,5}
  have hc : P.card = 82 := by decide +kernel
  have ht : (∑ p ∈ P, (p^4-1)/240) = 2324382136 := by decide +kernel
  have inc : P ⊆ (823 : ℕ).primesLE \ {2,3,5} := by
    intro p hp
    exact mem_sdiff.mpr ⟨Nat.primesLE_mono (by decide : 439 ≤ 823) (mem_sdiff.mp hp).1,
      (mem_sdiff.mp hp).2⟩
  obtain ⟨s, hs, sc, sw⟩ := cert (82-k) (2324382136-q) (by omega) (by omega) (by omega) (by omega)
  change s ⊆ P at hs
  refine ⟨P \ s, sdiff_subset.trans inc, ?_, ?_⟩
  · rw [card_sdiff_of_subset hs, hc, sc]; omega
  · have h := sum_sdiff (f := fun p : ℕ => (p^4-1)/240) hs
    omega

lemma offsets (a : ℕ) (ha : a ≤ 240) (r : Fin 240) :
    ∃ k e : ℕ, a ≤ k ∧ k ≤ a+64 ∧ e ∈ ([0,16,81,97,625,641,706,722] : List ℕ) ∧
      (k+e)%240 = r.val := by
  let d := (r.val+240-a)%240
  let e : ℕ := if d<2 then 0 else if d<16 then 722 else if d<81 then 16
    else if d<97 then 81 else if d<145 then 97 else if d<161 then 625
    else if d<226 then 641 else 706
  have hd : d<240 := Nat.mod_lt _ (by decide)
  have h : e ∈ ([0,16,81,97,625,641,706,722] : List ℕ) ∧ e%240 ≤ d ∧ d-e%240 ≤ 64 := by
    dsimp only [e]
    split_ifs <;> norm_num <;> omega
  refine ⟨a+(d-e%240),e,by omega,by omega,h.1,?_⟩
  dsimp only [d] at *
  omega

lemma small_subset {e : ℕ} (he : e ∈ ([0,16,81,97,625,641,706,722] : List ℕ)) :
    ∃ s ⊆ ({2,3,5} : Finset ℕ), (∑ p ∈ s, p^4) = e := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨∅, by decide, by decide⟩
  · exact ⟨{2}, by decide, by decide⟩
  · exact ⟨{3}, by decide, by decide⟩
  · exact ⟨{2,3}, by decide, by decide⟩
  · exact ⟨{5}, by decide, by decide⟩
  · exact ⟨{2,5}, by decide, by decide⟩
  · exact ⟨{3,5}, by decide, by decide⟩
  · exact ⟨{2,3,5}, by decide, by decide⟩

lemma quotient {m b : ℕ} (hb : b ≤ m) (hr : b%240=m%240) :
    ∃ q : ℕ, m=240*q+b := by
  refine ⟨m/240-b/240, ?_⟩
  have hm := Nat.mod_add_div m 240
  have h := Nat.mod_add_div b 240
  have le : b/240 ≤ m/240 := Nat.div_le_div_right hb
  omega

lemma normalized_power {p : ℕ} (hp : p.Prime) (h2 : p≠2) (h3 : p≠3) (h5 : p≠5) :
    p^4 = 240*((p^4-1)/240)+1 := by
  have tab : (List.range 240).all (fun r => r%2 == 0 || r%3 == 0 || r%5 == 0 ||
      r^4%240 == 1) = true := by decide +kernel
  have nonzero (d : ℕ) (hd : 1<d) (hpd : p≠d) : p%d≠0 := by
    intro h
    have := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  have eqv := List.all_eq_true.mp tab (p%240) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  simp only [Nat.mod_mod_of_dvd p (by decide : 2 ∣ 240), Nat.mod_mod_of_dvd p (by decide : 3 ∣ 240),
    Nat.mod_mod_of_dvd p (by decide : 5 ∣ 240), Bool.or_eq_true, beq_iff_eq] at eqv
  have r : (p%240)^4%240=1 := by
    rcases eqv with ((a|b)|c)|h
    · exact False.elim (nonzero 2 (by decide) h2 a)
    · exact False.elim (nonzero 3 (by decide) h3 b)
    · exact False.elim (nonzero 5 (by decide) h5 c)
    · exact h
  have hr : p^4%240=1 := (Nat.pow_mod p 4 240).trans r
  omega

/- Two uniform bands of fixed-cardinality quotient sums. A short exact
seed uses the first 33 primes above five. Contiguous intervals are then extended by
keeping or adding each subsequent prime. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 200000000 in
lemma certified_central {k q : ℕ} (window : (14 ≤ k ∧ k ≤ 68 ∧ 1949626367 ≤ q ∧ q ≤ 3898621695) ∨
    (15 ≤ k ∧ k ≤ 79 ∧ 3874999995 ≤ q ∧ q ≤ 5823995323)) :
    ∃ s ⊆ (823 : ℕ).primesLE \ {2,3,5}, s.card=k ∧ (∑ p ∈ s, (p^4-1)/240)=q := by
  let wt (p : ℕ) := (p^4-1)/240

  let step (mask shift : ℕ) (rows : List ℕ) : List ℕ :=
    rows.zipWith (fun x y => x ||| ((y <<< shift) &&& mask)) (0 :: rows)

  let rows (ps : List ℕ) (slots cap : ℕ) : List ℕ :=
    ps.foldl (fun bs p => step ((1 <<< cap) - 1) (wt p) bs) (1 :: List.replicate slots 0)

  let fills (bits lo len : ℕ) : Bool :=
    (((bits >>> lo) &&& ((1 <<< len)-1)) == ((1 <<< len)-1))

  let Can (P : Finset ℕ) (k q : ℕ) : Prop :=
    ∃ s ⊆ P, s.card = k ∧ ∑ p ∈ s, wt p = q

  have can_mono {P Q : Finset ℕ} {k q : ℕ} (h : Can P k q) (hp : P ⊆ Q) :
      Can Q k q := by
    obtain ⟨s,hs,hk,hq⟩ := h
    exact ⟨s,hs.trans hp,hk,hq⟩

  have can_take {P : Finset ℕ} {p k q : ℕ} (h : Can P k q) (hp : p ∉ P) :
      Can (insert p P) (k+1) (q+wt p) := by
    obtain ⟨s,hs,rfl,rfl⟩ := h
    have fresh : p ∉ s := fun e => hp (hs e)
    exact ⟨insert p s, insert_subset_insert _ hs, card_insert_of_notMem fresh,
      by rw [sum_insert fresh, Nat.add_comm]⟩

  have fills_sound {b lo len q : ℕ} (h : fills b lo len = true)
      (hl : lo ≤ q) (hu : q < lo+len) : b.testBit q = true := by
    have e := congrArg (fun v : ℕ => v.testBit (q-lo)) (beq_iff_eq.mp h)
    change (((b >>> lo) &&& ((1 <<< len)-1)).testBit (q-lo)) = ((1 <<< len)-1).testBit (q-lo) at e
    rw [show (1 : ℕ) <<< len = 2^len by simp [Nat.shiftLeft_eq]] at e
    simpa only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
      decide_eq_true (show q-lo<len by omega), Bool.and_true, show lo+(q-lo)=q by omega] using e

  let Sound (P : Finset ℕ) (bs : List ℕ) : Prop :=
    ∀ (i : ℕ) (hi : i < bs.length) (q : ℕ), bs[i].testBit q = true → Can P i q

  have step_sound {P : Finset ℕ} {bs : List ℕ} {mask p : ℕ}
      (h : Sound P bs) (hp : p ∉ P) : Sound (insert p P) (step mask (wt p) bs) := by
    intro i hi q hbit
    have ib : i < bs.length := by simpa [step] using hi
    simp only [step, List.getElem_zipWith, Nat.testBit_or, Bool.or_eq_true] at hbit
    rcases hbit with old | new
    · exact can_mono (h i ib q old) (subset_insert _ _)
    · simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at new
      obtain ⟨hshift, _⟩ := new
      cases i with
      | zero => simp at hshift
      | succ i =>
        have hprev := h i (by omega) (q-wt p) hshift.2
        simpa only [show q-wt p+wt p=q by omega] using can_take hprev hp

  have fold_sound (ps : List ℕ) {P : Finset ℕ} {bs : List ℕ} (mask : ℕ)
      (hn : ps.Nodup) (hd : Disjoint P ps.toFinset) (hs : Sound P bs) :
      Sound (P ∪ ps.toFinset) (ps.foldl (fun v p => step mask (wt p) v) bs) := by
    induction ps generalizing P bs with
    | nil => simpa using hs
    | cons p ps ih =>
      have fresh : p ∉ P := fun e => (disjoint_left.mp hd) e (by simp)
      have tail : Disjoint (insert p P) ps.toFinset := by
        rw [disjoint_left]
        intro i hi htail
        rcases mem_insert.mp hi with rfl | hP
        · exact (List.nodup_cons.mp hn).1 (List.mem_toFinset.mp htail)
        · exact disjoint_left.mp hd hP (by simp [htail])
      simpa only [List.foldl_cons, List.toFinset_cons, union_insert, insert_union] using
        ih (List.nodup_cons.mp hn).2 tail (step_sound (mask := mask) hs fresh)

  have rows_sound (ps : List ℕ) (slots cap : ℕ) (nd : ps.Nodup) :
      Sound ps.toFinset (rows ps slots cap) := by
    have init : Sound ∅ (1 :: List.replicate slots 0) := by
      intro i hi q hbit
      cases i with
      | zero =>
        have hq : q=0 := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hbit
        subst q
        exact ⟨∅,Subset.rfl,rfl,by simp⟩
      | succ i => simp at hbit
    simpa only [rows, empty_union] using
      fold_sound ps ((1 <<< cap)-1) nd (by simp) init

  let Band := ℕ × ℕ

  let Covers (P : Finset ℕ) (k : ℕ) (b : Band) : Prop :=
    ∀ q, b.1 ≤ q → q ≤ b.2 → Can P k q

  let united (a b : Band) : Band :=
    if a.2 < a.1 then b else if b.2 < b.1 then a
    else if a.1 ≤ b.2+1 ∧ b.1 ≤ a.2+1 then (min a.1 b.1, max a.2 b.2)
    else if b.2-b.1 ≤ a.2-a.1 then a else b

  have united_sound {P : Finset ℕ} {k : ℕ} {a b : Band}
      (ha : Covers P k a) (hb : Covers P k b) : Covers P k (united a b) := by
    unfold united
    split_ifs with e f g h
    · exact hb
    · exact ha
    · intro q l u
      change min a.1 b.1 ≤ q at l
      change q ≤ max a.2 b.2 at u
      by_cases inA : a.1 ≤ q ∧ q ≤ a.2
      · exact ha q inA.1 inA.2
      · exact hb q (by omega) (by omega)
    · exact ha
    · exact hb

  let bstep (p : ℕ) (bs : List Band) : List Band :=
    bs.zipWith united ((1,0) :: (bs.map fun b => (b.1+wt p,b.2+wt p)))

  let BandSound (P : Finset ℕ) (bs : List Band) : Prop :=
    ∀ (k : ℕ) (hk : k < bs.length), Covers P k bs[k]

  have bstep_sound {P : Finset ℕ} {p : ℕ} {bs : List Band}
      (hs : BandSound P bs) (hp : p ∉ P) : BandSound (insert p P) (bstep p bs) := by
    intro i hi
    have h : i < bs.length := by simpa [bstep] using hi
    simp only [bstep,List.getElem_zipWith]
    apply united_sound
    · intro q hq hu
      exact can_mono (hs i h q hq hu) (subset_insert _ _)
    · cases i with
      | zero => intro q hq hu; change 1 ≤ q at hq; change q ≤ 0 at hu; omega
      | succ i =>
        simp only [List.getElem_cons_succ, List.getElem_map]
        intro q hq hu
        change bs[i].1+wt p ≤ q at hq
        change q ≤ bs[i].2+wt p at hu
        have prev := hs i (by omega) (q-wt p) (by omega) (by omega)
        simpa only [show q-wt p+wt p=q by omega] using can_take prev hp

  have band_fold_sound (ps : List ℕ) {P : Finset ℕ} {bs : List Band}
      (hn : ps.Nodup) (hd : Disjoint P ps.toFinset) (hs : BandSound P bs) :
      BandSound (P ∪ ps.toFinset) (ps.foldl (fun v p => bstep p v) bs) := by
    induction ps generalizing P bs with
    | nil => simpa using hs
    | cons p ps ih =>
      have fresh : p ∉ P := fun e => disjoint_left.mp hd e (by simp)
      have tail : Disjoint (insert p P) ps.toFinset := by
        rw [disjoint_left]
        intro i hi htail
        rcases mem_insert.mp hi with rfl | hP
        · exact (List.nodup_cons.mp hn).1 (List.mem_toFinset.mp htail)
        · exact disjoint_left.mp hd hP (by simp [htail])
      simpa only [List.foldl_cons,List.toFinset_cons,union_insert,insert_union] using
        ih (List.nodup_cons.mp hn).2 tail (bstep_sound hs fresh)

  have seed_sound {ps : List ℕ} {v : List Band} {slots cap : ℕ} (nd : ps.Nodup)
      (cert : ∀ i : Fin v.length, v[i].1 ≤ v[i].2 →
        i.val < (rows ps slots cap).length ∧
        fills ((rows ps slots cap).getD i.val 0) v[i].1 (v[i].2-v[i].1+1) = true) :
      BandSound ps.toFinset v := by
    intro k hk q hq hu
    obtain ⟨hb,hc⟩ := cert ⟨k,hk⟩ (hq.trans hu)
    change k < (rows ps slots cap).length at hb
    change fills ((rows ps slots cap).getD k 0) v[k].1 (v[k].2-v[k].1+1) = true at hc
    have hbit := fills_sound (q := q) hc hq (by omega)
    apply rows_sound ps slots cap nd k hb q
    simpa [List.getD, List.getElem?_eq_getElem hb] using hbit

  let firstPrimes : List ℕ := [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151]

  let laterPrimes : List ℕ := [157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823]

  let initial : List Band := [(0, 0), (10, 10), (71, 71), (14603, 14604), (34934, 34936), (134093, 134096), (2382572, 2382582), (2251996, 2252023), (2870661, 2871045), (3505545, 3534517), (2094317, 5905977), (1796974, 7302665), (1664574, 8510898), (1625470, 9222267), (1737921, 9953400), (2020438, 10561978), (2258117, 11147251), (2625876, 11515010), (3211149, 11752689), (3819727, 12035206), (4550860, 12147657), (5262229, 12108553), (6470462, 11976153), (7867150, 11678810), (10238610, 10267582), (10902082, 10902466), (10876158, 10876185), (11390545, 11390555), (10606311, 10606314), (11704837, 11704839), (12100684, 12100685), (9553252, 9553252), (11606937, 11606937), (13773127, 13773127)] ++ List.replicate 107 (1,0)

  let finalBands : List Band := laterPrimes.foldl (fun bs p => bstep p bs) initial

  have initial_ok : BandSound firstPrimes.toFinset initial := by
    let data := rows firstPrimes 33 13773128
    have checks : (List.range initial.length).all (fun i =>
        let b := initial.getD i (1,0)
        decide (b.2 < b.1) || (decide (i < data.length) && fills (data.getD i 0) b.1 (b.2-b.1+1))) = true := by
      decide +kernel
    apply seed_sound (slots := 33) (cap := 13773128) (by decide +kernel)
    intro i hvalid
    have hi := List.all_eq_true.mp checks i.val (List.mem_range.mpr i.isLt)
    have ident : initial.getD i.val (1,0) = initial[i] := by simp [List.getD]
    simp only [ident, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hi
    exact hi.resolve_left (Nat.not_lt.mpr hvalid)

  have sound : BandSound (firstPrimes.toFinset ∪ laterPrimes.toFinset) finalBands :=
    band_fold_sound laterPrimes (by decide +kernel) (by decide +kernel) initial_ok
  have size : finalBands.length=141 := by decide +kernel
  have hk : k<finalBands.length := by omega
  have rb : (finalBands.getD k (1,0)).1 ≤ q ∧ q ≤ (finalBands.getD k (1,0)).2 := by
    rcases window with ⟨hl,hu,hq,hq'⟩ | ⟨hl,hu,hq,hq'⟩
    · have hc : ∀ i : Fin 55, (finalBands.getD (14+i.val) (1,0)).1 ≤ 1949626367 ∧
          3898621695 ≤ (finalBands.getD (14+i.val) (1,0)).2 := by decide +kernel
      let i : Fin 55 := ⟨k-14,by omega⟩
      have b := hc i
      rw [show 14+i.val=k by dsimp [i]; omega] at b
      exact ⟨b.1.trans hq,hq'.trans b.2⟩
    · have hc : ∀ i : Fin 65, (finalBands.getD (15+i.val) (1,0)).1 ≤ 3874999995 ∧
          5823995323 ≤ (finalBands.getD (15+i.val) (1,0)).2 := by decide +kernel
      let i : Fin 65 := ⟨k-15,by omega⟩
      have b := hc i
      rw [show 15+i.val=k by dsimp [i]; omega] at b
      exact ⟨b.1.trans hq,hq'.trans b.2⟩
  simp only [List.getD,List.getElem?_eq_getElem hk,Option.getD_some] at rb
  have own := sound k hk q rb.1 rb.2
  apply can_mono own
  intro p hp
  have primeTable : (firstPrimes++laterPrimes).all (fun p =>
      decide (7≤p ∧ p≤823) && (List.range 27).all (fun d =>
        decide (p < (d+2)^2) || p%(d+2) != 0)) = true := by decide +kernel
  have hp' : p ∈ firstPrimes++laterPrimes := by simpa using hp
  have dat := List.all_eq_true.mp primeTable p hp'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at dat
  obtain ⟨⟨hmin,hmax⟩,screen⟩ := dat
  have hpr : p.Prime := by
    refine Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩
    intro d hd hds hdiv
    have hmax' : p.sqrt<29 := Nat.sqrt_lt.mpr (by omega)
    have hit := List.all_eq_true.mp screen (d-2) (List.mem_range.mpr (by omega))
    have hsq := Nat.le_sqrt'.mp hds
    have hm := Nat.mod_eq_zero_of_dvd hdiv
    rw [show d-2+2=d by omega] at hit
    simp [show ¬ p<d^2 by omega,hm] at hit
  refine mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨hmax,hpr⟩,?_⟩
  simp only [mem_insert,mem_singleton]
  omega

lemma assemble_small {m k q e : ℕ} (he : e ∈ ([0,16,81,97,625,641,706,722] : List ℕ))
    (assembly : m=240*q+k+e)
    (hit : ∃ s ⊆ (823 : ℕ).primesLE \ {2,3,5}, s.card=k ∧ (∑ p ∈ s, (p^4-1)/240)=q) :
    ∃ s ⊆ (823 : ℕ).primesLE, m=∑ p ∈ s,p^4 := by
  obtain ⟨s,hs,hcard,hq⟩ := hit
  obtain ⟨v,hv,hvsum⟩ := small_subset he
  have small : ({2,3,5} : Finset ℕ) ⊆ (823 : ℕ).primesLE := by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> norm_num [Nat.mem_primesLE]
  have separate : Disjoint s v := disjoint_left.mpr fun p hp hp' =>
    (mem_sdiff.mp (hs hp)).2 (hv hp')
  have norm : ∀ p ∈ (823 : ℕ).primesLE \ {2,3,5}, p^4=240*((p^4-1)/240)+1 := by
    intro p hp
    obtain ⟨hp',hne⟩ := mem_sdiff.mp hp
    obtain ⟨hb,hpr⟩ := Nat.mem_primesLE.mp hp'
    simp only [mem_insert,mem_singleton,not_or] at hne
    exact normalized_power hpr hne.1 hne.2.1 hne.2.2
  have hsum : (∑ p ∈ s, p^4) = 240*q+k := by
    calc
      _ = ∑ p ∈ s, (240*((p^4-1)/240)+1) := sum_congr rfl (fun p hp => norm p (hs hp))
      _ = _ := by rw [sum_add_distrib, ← mul_sum, hq]; simp [hcard]
  refine ⟨s ∪ v, union_subset (hs.trans sdiff_subset) (hv.trans small), ?_⟩
  rw [sum_union separate, hsum, hvsum]
  exact assembly

/-- The unconditional part of the finite interval, expressed in the original units. -/
lemma represented_in_220_classes {m : ℕ} (hl : 467910329514 ≤ m) (hu : m ≤ 935669206554)
    (hr : m%240 ≤ 84 ∨ (95 ≤ m%240 ∧ m%240 ≤ 229)) :
    ∃ s ⊆ (823 : ℕ).primesLE, m=∑ p ∈ s,p^4 := by
  let r := m%240
  let d := (r+226)%240
  have dr : d≤70 ∨ (81≤d ∧ d≤215) ∨ 226≤d := by dsimp [d,r]; omega
  have hd : d<240 := Nat.mod_lt _ (by decide)
  let e : ℕ := if d<2 then 0 else if d<16 then 722 else if d<81 then 16
    else if d<97 then 81 else if d<145 then 97 else if d<161 then 625
    else if d<226 then 641 else 706
  have h : e ∈ ([0,16,81,97,625,641,706,722] : List ℕ) ∧
      e≤722 ∧ e%240≤d ∧ d-e%240≤54 := by
    dsimp only [e]
    split_ifs <;> norm_num <;> omega
  let k := 14+(d-e%240)
  have kl : 14≤k := by dsimp [k]; omega
  have ku : k≤68 := by dsimp [k]; omega
  have rem : (k+e)%240=m%240 := by
    dsimp only [k,d,r] at *
    omega
  obtain ⟨q,eq⟩ := quotient (show k+e ≤ m by omega) rem
  exact assemble_small h.1 (by omega : m=240*q+k+e)
    (certified_central (Or.inl ⟨kl,ku,by omega,by omega⟩))

lemma number_of_certified_residues :
    ((range 240).filter (fun r => r≤84 ∨ (95≤r ∧ r≤229))).card = 220 := by
  decide +kernel

/-- The preceding reduction supplies the interval-extension lemma, the explicit
prime chain up to 2^65, and the dyadic budget thereafter (upstream PR 112906).
Here the higher base interval itself is certified without reduction hypotheses. -/
lemma every_integer_from_930_billion {m : ℕ} (hm : 930000000000 ≤ m) :
    OMA.S_oeis_a121571.Rep m := by
  apply fourth_unbounded_coverage 823 930000000000 1397758877040 (by decide) ?_ ?_ m hm
  · intro z hl hu
    obtain ⟨k,e,kl,ku,he,hr⟩ := offsets 15 (by decide) ⟨z%240,Nat.mod_lt _ (by decide)⟩
    change (k+e)%240=z%240 at hr
    have eb : e≤722 := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      omega
    obtain ⟨q,eq⟩ := quotient (show k+e ≤ z by omega) hr
    exact assemble_small he (by omega : z=240*q+k+e)
      (certified_central (Or.inr ⟨kl,ku,by omega,by omega⟩))
  · intro p hp _
    by_cases small : p ≤ 2^65
    · have h := fourth_concrete_budget p hp small
      omega
    · obtain ⟨T,hT,hw⟩ := fourth_dyadic_mass (p := p) (by omega)
      have sub : T ⊆ (p-1).primesLE \ (823 : ℕ).primesLE := by
        intro z hz
        obtain ⟨pr,hlo,hhi⟩ := hT z hz
        exact mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨by omega,pr⟩,
          fun h => by have := Nat.le_of_mem_primesLE h; omega⟩
      have hs := sum_le_sum_of_subset_of_nonneg (f := fun z : ℕ => z^4) sub (fun _ _ _ => Nat.zero_le _)
      omega

theorem main : H1 → H2 → H3 → OMA.R_oeis_a121571_R1_H2_R1.H1 := by
  intro middle edge holes m hl hu
  let a := if m ≤ 720000000000 then 10 else 11
  have ha : a=10 ∨ a=11 := by unfold a; split <;> simp
  obtain ⟨k,e,hk,hk',he,hr⟩ := offsets a (by omega) ⟨m%240, Nat.mod_lt _ (by decide)⟩
  change (k+e)%240=m%240 at hr
  have eb : e ≤ 722 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    omega
  obtain ⟨q, hqM⟩ := quotient (show k+e ≤ m by omega) hr
  have assembly : m=240*q+k+e := by omega
  have lq : 1949626367 ≤ q := by omega
  have uq : q ≤ 3898621695 := by omega
  have hit : ∃ s ⊆ (823 : ℕ).primesLE \ {2,3,5}, s.card=k ∧
      (∑ p ∈ s, (p^4-1)/240) = q := by
    by_cases mid : 11 ≤ k ∧ k ≤ 71
    · by_cases core : 14 ≤ k ∧ k ≤ 68
      · exact certified_central (Or.inl ⟨core.1,core.2,lq,uq⟩)
      · exact middle k q (by omega) lq uq
    by_cases rest : 72 ≤ k ∧ k ≤ 74 ∧ q ≤ 2290000000
    · exact missing_ranks holes rest.1 rest.2.1 lq rest.2.2
    apply edge k q lq uq
    by_cases low : m ≤ 720000000000
    · have aval : a=10 := if_pos low
      omega
    · have aval : a=11 := if_neg low
      omega
  exact assemble_small he assembly hit

end OMA.R_oeis_a121571_R1_H2_R1_H1_R1
