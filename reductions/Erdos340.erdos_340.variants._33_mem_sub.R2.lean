import FormalConjectures.ErdosProblems.«340»

/-!
The bits of a natural number encode a finite set. Left shifts form pair sums and
right shifts detect collisions with old pair sums. A contiguous run of set bits
certifies all rejected candidate integers in one greedy step.
-/
namespace OMA.R_Erdos340_erdos_340_variants__33_mem_sub_R2
open Finset

private theorem joinMask_spec (s : List ℕ) (f : ℕ → ℕ) (x : ℕ) :
    (s.foldr (fun a r => f a ||| r) 0).testBit x = true ↔ ∃ a ∈ s, (f a).testBit x = true := by
  induction s with
  | nil => simp
  | cons a s ih => simp [← ih]

private theorem singleBit_eq (k : ℕ) : (1 <<< k) = 2^k := by simp [Nat.shiftLeft_eq]

private theorem sumMask_spec (s : List ℕ) (x : ℕ) :
    (let bits : ℕ := s.foldr (fun a r => (1 <<< a) ||| r) 0
     s.foldr (fun b r => (bits <<< b) ||| r) 0).testBit x = true ↔ ∃ b ∈ s, ∃ c ∈ s, b + c = x := by
  simp only [joinMask_spec, Nat.testBit_shiftLeft, Bool.and_eq_true,
    decide_eq_true_eq, singleBit_eq, Nat.testBit_two_pow]
  constructor
  · rintro ⟨b,hb,hxb,c,hc,h⟩
    exact ⟨b,hb,c,hc,by omega⟩
  · rintro ⟨b,hb,c,hc,rfl⟩
    exact ⟨b,hb,by omega,c,hc,by omega⟩

private theorem blocked_spec (s : List ℕ) (x : ℕ) :
    (let bits : ℕ := s.foldr (fun a r => (1 <<< a) ||| r) 0
     let sums : ℕ := s.foldr (fun b r => (bits <<< b) ||| r) 0
     s.foldr (fun a r => (sums >>> a) ||| r) 0).testBit x = true ↔ ∃ a ∈ s, ∃ b ∈ s, ∃ c ∈ s, b + c = a + x := by
  simp only [Nat.testBit_shiftRight, sumMask_spec, joinMask_spec]

private lemma covered {m t x mask : ℕ} (hmx : m+1 ≤ x) (hxt : x < t)
    (h : (mask >>> (m+1)) % (1 <<< (t-(m+1))) = (1 <<< (t-(m+1)))-1) :
    mask.testBit x = true := by
  have hx := congrArg (fun v : ℕ => v.testBit (x-(m+1))) h
  simp only [singleBit_eq, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one] at hx
  have hsize : x-(m+1) < t-(m+1) := by omega
  have heq : m+1+(x-(m+1)) = x := by omega
  simpa [hsize, heq] using hx

private lemma step {n m t : ℕ} {s : List ℕ} (hA : (greedySidon.aux n).1.1 = s.toFinset)
    (hm : s.toFinset.max = m) (hmt : m < t)
    (good : (let bits : ℕ := s.foldr (fun a r => (1 <<< a) ||| r) 0
     let sums : ℕ := s.foldr (fun b r => (bits <<< b) ||| r) 0
     s.foldr (fun a r => (sums >>> a) ||| r) 0).testBit t = false)
    (bad : (((let bits : ℕ := s.foldr (fun a r => (1 <<< a) ||| r) 0
             let sums : ℕ := s.foldr (fun b r => (bits <<< b) ||| r) 0
             s.foldr (fun a r => (sums >>> a) ||| r) 0) >>> (m+1)) % ((1 : ℕ) <<< (t-(m+1)))) = ((1 : ℕ) <<< (t-(m+1)))-1) :
    greedySidon (n+1) = t := by
  have hne : ((greedySidon.aux n).1.1).Nonempty := by
    rw [hA]
    by_contra! h
    simp [h] at hm
  have hmax : ((greedySidon.aux n).1.1).max' hne = m := by
    have h := Finset.coe_max' hne
    rw [← hA] at hm
    exact WithBot.coe_injective (h.trans hm)
  have search : greedySidon (n+1) = (greedySidon.go ((greedySidon.aux n).1.1) (greedySidon.aux n).1.2 (m+1)).1 := by
    change (greedySidon.go _ _ (if h : ((greedySidon.aux n).1.1).Nonempty then ((greedySidon.aux n).1.1).max' h + 1 else _)).1 = _
    rw [dif_pos hne, hmax]
  have hle {a : ℕ} (ha : a ∈ (greedySidon.aux n).1.1) : a ≤ m := hmax ▸ Finset.le_max' _ _ ha
  have hs {a : ℕ} : a ∈ (greedySidon.aux n).1.1 ↔ a ∈ s := by simp [hA]
  rw [search]
  simp only [greedySidon.go, dif_pos hne, Nat.find_eq_iff]
  constructor
  · refine ⟨hmt, fun h => (not_le_of_gt hmt) (hle h), ?_⟩
    rw [Finset.coe_union, Finset.coe_singleton, Set.IsSidon.insert (greedySidon.aux n).1.2]
    refine Or.inr fun a ha b hb => ⟨by have := hle ha; have := hle hb; omega, fun c hc => ?_⟩
    intro heq
    have := (blocked_spec s t).mpr ⟨a, hs.mp ha, b, hs.mp hb, c, hs.mp hc, by omega⟩
    exact Bool.false_ne_true (good.symm.trans this)
  · intro x hxt ⟨hmx, hnot, hsid⟩
    have hx := covered hmx hxt bad
    rw [Finset.coe_union, Finset.coe_singleton, Set.IsSidon.insert (greedySidon.aux n).1.2] at hsid
    have hs' := hsid.resolve_left hnot
    obtain ⟨a, ha, b, hb, c, hc, e⟩ := (blocked_spec s x).mp hx
    exact (hs' a (hs.mpr ha) b (hs.mpr hb)).2 c (hs.mpr hc) (by omega)

private lemma term0 : greedySidon 0 = 1 := rfl
private lemma prefix0 : (greedySidon.aux 0).1.1 = [1].toFinset := rfl

private lemma term1 : greedySidon 1 = 2 :=
  step (m := 1) prefix0 (by decide) (by decide) (by decide) (by decide)

private lemma prefix1 : (greedySidon.aux 1).1.1 = ([2, 1] : List ℕ).toFinset := by
  change (greedySidon.aux 0).1.1 ∪ {greedySidon 1} = _
  rw [prefix0, term1]
  decide

private lemma term2 : greedySidon 2 = 4 :=
  step (m := 2) prefix1 (by decide) (by decide) (by decide) (by decide)

private lemma prefix2 : (greedySidon.aux 2).1.1 = ([4, 2, 1] : List ℕ).toFinset := by
  change (greedySidon.aux 1).1.1 ∪ {greedySidon 2} = _
  rw [prefix1, term2]
  decide

private lemma term3 : greedySidon 3 = 8 :=
  step (m := 4) prefix2 (by decide) (by decide) (by decide) (by decide)

private lemma prefix3 : (greedySidon.aux 3).1.1 = ([8, 4, 2, 1] : List ℕ).toFinset := by
  change (greedySidon.aux 2).1.1 ∪ {greedySidon 3} = _
  rw [prefix2, term3]
  decide

private lemma term4 : greedySidon 4 = 13 :=
  step (m := 8) prefix3 (by decide) (by decide) (by decide) (by decide)

private lemma prefix4 : (greedySidon.aux 4).1.1 = ([13, 8, 4, 2, 1] : List ℕ).toFinset := by
  change (greedySidon.aux 3).1.1 ∪ {greedySidon 4} = _
  rw [prefix3, term4]
  decide

private lemma term5 : greedySidon 5 = 21 :=
  step (m := 13) prefix4 (by decide) (by decide) (by decide) (by decide)

private lemma prefix5 : (greedySidon.aux 5).1.1 = ([21, 13, 8, 4, 2, 1] : List ℕ).toFinset := by
  change (greedySidon.aux 4).1.1 ∪ {greedySidon 5} = _
  rw [prefix4, term5]
  decide

private lemma term6 : greedySidon 6 = 31 :=
  step (m := 21) prefix5 (by decide) (by decide) (by decide) (by decide)

private lemma prefix6 : (greedySidon.aux 6).1.1 = ([31, 21, 13, 8, 4, 2, 1] : List ℕ).toFinset := by
  change (greedySidon.aux 5).1.1 ∪ {greedySidon 6} = _
  rw [prefix5, term6]
  decide

private lemma term7 : greedySidon 7 = 45 :=
  step (m := 31) prefix6 (by decide) (by decide) (by decide) (by decide)

private lemma prefix7 : (greedySidon.aux 7).1.1 = ([45, 31, 21, 13, 8, 4, 2, 1] : List ℕ).toFinset := by
  change (greedySidon.aux 6).1.1 ∪ {greedySidon 7} = _
  rw [prefix6, term7]
  decide

private lemma term8 : greedySidon 8 = 66 :=
  step (m := 45) prefix7 (by decide) (by decide) (by decide) (by decide)

private lemma prefix8 : (greedySidon.aux 8).1.1 = ([66, 45, 31, 21, 13, 8, 4, 2, 1] : List ℕ).toFinset := by
  change (greedySidon.aux 7).1.1 ∪ {greedySidon 8} = _
  rw [prefix7, term8]
  decide

private lemma term9 : greedySidon 9 = 81 :=
  step (m := 66) prefix8 (by decide) (by decide) (by decide) (by decide)

private lemma prefix9 : (greedySidon.aux 9).1.1 = ([81, 66, 45, 31, 21, 13, 8, 4, 2, 1] : List ℕ).toFinset := by
  change (greedySidon.aux 8).1.1 ∪ {greedySidon 9} = _
  rw [prefix8, term9]
  decide

private lemma term10 : greedySidon 10 = 97 :=
  step (m := 81) prefix9 (by decide) (by decide) (by decide) (by decide)

private lemma prefix10 : (greedySidon.aux 10).1.1 = ([97, 81, 66, 45, 31, 21, 13, 8, 4, 2, 1] : List ℕ).toFinset := by
  change (greedySidon.aux 9).1.1 ∪ {greedySidon 10} = _
  rw [prefix9, term10]
  decide

private lemma term11 : greedySidon 11 = 123 :=
  step (m := 97) prefix10 (by decide) (by decide) (by decide) (by decide)

private lemma prefix11 : (greedySidon.aux 11).1.1 = ([123, 97, 81, 66, 45, 31, 21, 13, 8, 4, 2, 1] : List ℕ).toFinset := by
  change (greedySidon.aux 10).1.1 ∪ {greedySidon 11} = _
  rw [prefix10, term11]
  decide

private lemma term12 : greedySidon 12 = 148 :=
  step (m := 123) prefix11 (by decide) (by decide) (by decide) (by decide)

private lemma prefix12 : (greedySidon.aux 12).1.1 = ([148, 123, 97, 81, 66, 45, 31, 21, 13, 8, 4, 2, 1] : List ℕ).toFinset := by
  change (greedySidon.aux 11).1.1 ∪ {greedySidon 12} = _
  rw [prefix11, term12]
  decide

private lemma term13 : greedySidon 13 = 182 :=
  step (m := 148) prefix12 (by decide) (by decide) (by decide) (by decide)

private lemma prefix13 : (greedySidon.aux 13).1.1 = ([182, 148, 123, 97, 81, 66, 45, 31, 21, 13, 8, 4, 2, 1] : List ℕ).toFinset := by
  change (greedySidon.aux 12).1.1 ∪ {greedySidon 13} = _
  rw [prefix12, term13]
  decide

private lemma term14 : greedySidon 14 = 204 :=
  step (m := 182) prefix13 (by decide) (by decide) (by decide) (by decide)

private lemma prefix14 : (greedySidon.aux 14).1.1 = ([204, 182, 148, 123, 97, 81, 66, 45, 31, 21, 13, 8, 4, 2, 1] : List ℕ).toFinset := by
  change (greedySidon.aux 13).1.1 ∪ {greedySidon 14} = _
  rw [prefix13, term14]
  decide

private lemma term15 : greedySidon 15 = 252 :=
  step (m := 204) prefix14 (by decide) (by decide) (by decide) (by decide)

private lemma prefix15 : (greedySidon.aux 15).1.1 = ([252, 204, 182, 148, 123, 97, 81, 66, 45, 31, 21, 13, 8, 4, 2, 1] : List ℕ).toFinset := by
  change (greedySidon.aux 14).1.1 ∪ {greedySidon 15} = _
  rw [prefix14, term15]
  decide

private lemma term16 : greedySidon 16 = 290 :=
  step (m := 252) prefix15 (by decide) (by decide) (by decide) (by decide)

private lemma prefix16 : (greedySidon.aux 16).1.1 = ([290, 252, 204, 182, 148, 123, 97, 81, 66, 45, 31, 21, 13, 8, 4, 2, 1] : List ℕ).toFinset := by
  change (greedySidon.aux 15).1.1 ∪ {greedySidon 16} = _
  rw [prefix15, term16]
  decide

private lemma term17 : greedySidon 17 = 361 :=
  step (m := 290) prefix16 (by decide) (by decide) (by decide) (by decide)

private lemma prefix17 : (greedySidon.aux 17).1.1 = ([361, 290, 252, 204, 182, 148, 123, 97, 81, 66, 45, 31, 21, 13, 8, 4, 2, 1] : List ℕ).toFinset := by
  change (greedySidon.aux 16).1.1 ∪ {greedySidon 17} = _
  rw [prefix16, term17]
  decide

private lemma term18 : greedySidon 18 = 401 :=
  step (m := 361) prefix17 (by decide) (by decide) (by decide) (by decide)

private lemma prefix18 : (greedySidon.aux 18).1.1 = ([401, 361, 290, 252, 204, 182, 148, 123, 97, 81, 66, 45, 31, 21, 13, 8, 4, 2, 1] : List ℕ).toFinset := by
  change (greedySidon.aux 17).1.1 ∪ {greedySidon 18} = _
  rw [prefix17, term18]
  decide

private lemma term19 : greedySidon 19 = 475 :=
  step (m := 401) prefix18 (by decide) (by decide) (by decide) (by decide)

private lemma prefix19 : (greedySidon.aux 19).1.1 = ([475, 401, 361, 290, 252, 204, 182, 148, 123, 97, 81, 66, 45, 31, 21, 13, 8, 4, 2, 1] : List ℕ).toFinset := by
  change (greedySidon.aux 18).1.1 ∪ {greedySidon 19} = _
  rw [prefix18, term19]
  decide

private lemma term20 : greedySidon 20 = 565 :=
  step (m := 475) prefix19 (by decide) (by decide) (by decide) (by decide)

private lemma prefix20 : (greedySidon.aux 20).1.1 = ([565, 475, 401, 361, 290, 252, 204, 182, 148, 123, 97, 81, 66, 45, 31, 21, 13, 8, 4, 2, 1] : List ℕ).toFinset := by
  change (greedySidon.aux 19).1.1 ∪ {greedySidon 20} = _
  rw [prefix19, term20]
  decide

private lemma term21 : greedySidon 21 = 593 :=
  step (m := 565) prefix20 (by decide) (by decide) (by decide) (by decide)

private lemma prefix21 : (greedySidon.aux 21).1.1 = ([593, 565, 475, 401, 361, 290, 252, 204, 182, 148, 123, 97, 81, 66, 45, 31, 21, 13, 8, 4, 2, 1] : List ℕ).toFinset := by
  change (greedySidon.aux 20).1.1 ∪ {greedySidon 21} = _
  rw [prefix20, term21]
  decide

private theorem latest_mem (n : ℕ) : greedySidon n ∈ (greedySidon.aux n).1.1 := by
  cases n with
  | zero => decide
  | succ n =>
    change greedySidon (n+1) ∈ (greedySidon.aux n).1.1 ∪ {greedySidon (n+1)}
    simp

private theorem grow {i j : ℕ} (h : i ≤ j) : (greedySidon.aux i).1.1 ⊆ (greedySidon.aux j).1.1 := by
  induction h with
  | refl => exact fun _ h => h
  | step _ ih =>
    intro x hx
    apply Finset.mem_union_left
    exact ih hx

private theorem strict : StrictMono greedySidon := by
  apply strictMono_nat_of_lt_succ
  intro n
  have hn : ((greedySidon.aux n).1.1).Nonempty := ⟨_, latest_mem n⟩
  have hle := Finset.le_max' _ _ (latest_mem n)
  change greedySidon n < (greedySidon.go _ _ (if h : ((greedySidon.aux n).1.1).Nonempty then
    ((greedySidon.aux n).1.1).max' h + 1 else _)).1
  rw [dif_pos hn]
  exact lt_of_lt_of_le (Nat.lt_succ_of_le hle) (greedySidon.go _ _ _).2.1

private theorem prefix_bound {x n : ℕ} (hx : x ∈ (greedySidon.aux n).1.1) : x ≤ greedySidon n := by
  induction n with
  | zero => have hx' : x = 1 := Finset.mem_singleton.mp hx
            exact hx'.le
  | succ n ih =>
    change x ∈ (greedySidon.aux n).1.1 ∪ {greedySidon (n+1)} at hx
    rcases Finset.mem_union.mp hx with h | h
    · exact (ih h).trans (strict (Nat.lt_succ_self n)).le
    · exact le_of_eq (Finset.mem_singleton.mp h)

private theorem smallDiff_spec (s : List ℕ) (d : ℕ) :
    (let bits : ℕ := s.foldr (fun a r => (1 <<< a) ||| r) 0
     s.foldr (fun b r => (bits >>> b) ||| r) 0).testBit d = true ↔ ∃ b ∈ s, ∃ a ∈ s, a = b+d := by
  simp only [joinMask_spec, Nat.testBit_shiftRight,
    singleBit_eq, Nat.testBit_two_pow, decide_eq_true_eq]

private theorem holes {i j : ℕ} (hij : i < j) (hj : 21 < j)
    (hshort : greedySidon j - greedySidon i ≤ 45) :
    greedySidon j - greedySidon i = 33 ∨ greedySidon j - greedySidon i = 39 := by
  let d := greedySidon j - greedySidon i
  have hpos : 0 < d := Nat.sub_pos_of_lt (strict hij)
  change d = 33 ∨ d = 39
  by_contra! h
  let s : List ℕ := [593, 565, 475, 401, 361, 290, 252, 204, 182, 148, 123, 97, 81, 66, 45, 31, 21, 13, 8, 4, 2, 1]
  have table : ∀ k : Fin 46, 0 < k.val → k.val ≠ 33 → k.val ≠ 39 →
      (let bits : ℕ := s.foldr (fun a r => (1 <<< a) ||| r) 0
       s.foldr (fun b r => (bits >>> b) ||| r) 0).testBit k.val = true := by decide
  have hd := table ⟨d, by dsimp [d]; omega⟩ hpos h.1 h.2
  obtain ⟨b,hb,a,ha,hab⟩ := (smallDiff_spec s d).mp hd
  have hb' : b ∈ (greedySidon.aux 21).1.1 := by rw [prefix21]; exact List.mem_toFinset.mpr hb
  have ha' : a ∈ (greedySidon.aux 21).1.1 := by rw [prefix21]; exact List.mem_toFinset.mpr ha
  have he := Finset.IsSidon.eq_of_tsub (greedySidon.aux j).1.2 (latest_mem j)
    (grow hij.le (latest_mem i)) (grow hj.le ha') (grow hj.le hb') (strict hij)
    (show b < a by omega) (show greedySidon j - greedySidon i = a-b by omega)
  exact (not_le_of_gt (strict hj)) (he.1 ▸ prefix_bound ha')

/-- A pair at distance at most 45 has its upper index between 22 and 87. -/
def H1 : Prop :=
  ∃ i j : ℕ, i < j ∧ 21 < j ∧ j ≤ 87 ∧ greedySidon j - greedySidon i ≤ 45

/-- A second pair at distance at most 45 has its upper index beyond 87. -/
def H2 : Prop :=
  ∃ i j : ℕ, i < j ∧ 87 < j ∧ greedySidon j - greedySidon i ≤ 45

open scoped Pointwise

theorem main : H1 → H2 → type_of% @Erdos340.erdos_340.variants._33_mem_sub := by
  rintro ⟨a,b,hab,hb,hb',hshort⟩ ⟨c,d,hcd,hd,hshort'⟩
  have hbd : b < d := by omega
  rcases holes hab hb hshort with h | h
  · rw [← h]
    exact Set.sub_mem_sub (Set.mem_range_self _) (Set.mem_range_self _)
  rcases holes hcd (by omega) hshort' with h' | h'
  · rw [← h']
    exact Set.sub_mem_sub (Set.mem_range_self _) (Set.mem_range_self _)
  have he := Finset.IsSidon.eq_of_tsub (greedySidon.aux d).1.2
    (grow hbd.le (latest_mem b)) (grow (hab.trans hbd).le (latest_mem a))
    (latest_mem d) (grow hcd.le (latest_mem c)) (strict hab) (strict hcd) (h.trans h'.symm)
  exact ((strict hbd).ne he.1).elim

end OMA.R_Erdos340_erdos_340_variants__33_mem_sub_R2
