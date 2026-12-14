import OMAReductions.R_Erdos340_erdos_340_variants__33_mem_sub_R2

/-!
The bits of a natural number encode a finite set. Left shifts form pair sums and
right shifts detect collisions with old pair sums. A contiguous run of set bits
certifies all rejected candidate integers in one greedy step.
-/
namespace SidonWindow
open Finset

private abbrev A (n : ℕ) := (greedySidon.aux n).1.1

private def joinMask (s : List ℕ) (f : ℕ → ℕ) : ℕ :=
  s.foldr (fun a r => f a ||| r) 0

private theorem joinMask_spec (s : List ℕ) (f : ℕ → ℕ) (x : ℕ) :
    (joinMask s f).testBit x = true ↔ ∃ a ∈ s, (f a).testBit x = true := by
  induction s with
  | nil => simp [joinMask]
  | cons a s ih => simp [joinMask, ← ih]

private def singleBit (k : ℕ) : ℕ := 1 <<< k

private theorem singleBit_eq (k : ℕ) : singleBit k = 2^k := by simp [singleBit, Nat.shiftLeft_eq]

private def sumMask (s : List ℕ) : ℕ :=
  let bits := joinMask s (singleBit)
  joinMask s (fun b => bits <<< b)

private theorem sumMask_spec (s : List ℕ) (x : ℕ) :
    (sumMask s).testBit x = true ↔ ∃ b ∈ s, ∃ c ∈ s, b + c = x := by
  simp only [sumMask, joinMask_spec, Nat.testBit_shiftLeft, Bool.and_eq_true,
    decide_eq_true_eq, singleBit_eq, Nat.testBit_two_pow]
  constructor
  · rintro ⟨b,hb,hxb,c,hc,h⟩
    exact ⟨b,hb,c,hc,by omega⟩
  · rintro ⟨b,hb,c,hc,rfl⟩
    exact ⟨b,hb,by omega,c,hc,by omega⟩

private def blocked (s : List ℕ) : ℕ :=
  let sums := sumMask s
  joinMask s (fun a => sums >>> a)

private theorem blocked_spec (s : List ℕ) (x : ℕ) :
    (blocked s).testBit x = true ↔ ∃ a ∈ s, ∃ b ∈ s, ∃ c ∈ s, b + c = a + x := by
  simp only [blocked, joinMask_spec, Nat.testBit_shiftRight, sumMask_spec]

private lemma step {n m t : ℕ} {s : List ℕ} (hA : A n = s.toFinset)
    (hm : s.toFinset.max = m) (hmt : m < t)
    (good : (blocked s).testBit t = false)
    (bad : ((blocked s >>> (m+1)) % singleBit (t-(m+1))) = singleBit (t-(m+1))-1) :
    greedySidon (n+1) = t := by
  have hne : (A n).Nonempty := by
    rw [hA]
    by_contra! h
    simp [h] at hm
  have hmax : (A n).max' hne = m := by
    have h := Finset.coe_max' hne
    rw [← hA] at hm
    exact WithBot.coe_injective (h.trans hm)
  have search : greedySidon (n+1) = (greedySidon.go (A n) (greedySidon.aux n).1.2 (m+1)).1 := by
    change (greedySidon.go _ _ (if h : (A n).Nonempty then (A n).max' h + 1 else _)).1 = _
    rw [dif_pos hne, hmax]
  have hle {a : ℕ} (ha : a ∈ A n) : a ≤ m := hmax ▸ Finset.le_max' _ _ ha
  have hs {a : ℕ} : a ∈ A n ↔ a ∈ s := by simp [hA]
  rw [search]
  simp only [greedySidon.go, dif_pos hne, Nat.find_eq_iff]
  constructor
  · refine ⟨hmt, fun h => (not_le_of_gt hmt) (hle h), ?_⟩
    rw [Finset.coe_union, Finset.coe_singleton, Set.IsSidon.insert (greedySidon.aux n).1.2]
    refine Or.inr fun a ha b hb => ⟨by have := hle ha; have := hle hb; omega, fun c hc => ?_⟩
    intro heq
    have := (blocked_spec s t).mpr ⟨a, hs.mp ha, b, hs.mp hb, c, hs.mp hc, by omega⟩
    simp_all
  · intro x hxt ⟨hmx, hnot, hsid⟩
    have hx := congrArg (fun v : ℕ => v.testBit (x-(m+1))) bad
    simp only [singleBit_eq, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one] at hx
    have hsize : x-(m+1) < t-(m+1) := by omega
    have heq : m+1+(x-(m+1)) = x := by omega
    simp [hsize, heq] at hx
    rw [Finset.coe_union, Finset.coe_singleton, Set.IsSidon.insert (greedySidon.aux n).1.2] at hsid
    have hs' := hsid.resolve_left hnot
    obtain ⟨a, ha, b, hb, c, hc, e⟩ := (blocked_spec _ _).mp hx
    exact (hs' a (hs.mpr ha) b (hs.mpr hb)).2 c (hs.mpr hc) (by omega)
private def replay (s : List ℕ) (m : ℕ) : List ℕ → Bool
  | [] => true
  | t :: ts =>
    let mask := blocked s
    let run := singleBit (t-(m+1))
    decide (m < t) && !(mask.testBit t) &&
      decide ((mask >>> (m+1)) % run = run-1) && replay (t::s) t ts

private theorem replay_correct {n m : ℕ} {s rest : List ℕ}
    (hA : A n = s.toFinset) (hm : s.toFinset.max = m) (hg : greedySidon n = m)
    (valid : replay s m rest = true) :
    greedySidon (n+rest.length) = rest.getLastD m := by
  induction rest generalizing n m s with
  | nil => simpa using hg
  | cons t ts ih =>
    simp only [replay, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at valid
    obtain ⟨⟨⟨hmt,good⟩,bad⟩,tail⟩ := valid
    have ht := step hA hm hmt good bad
    have hA' : A (n+1) = (t::s).toFinset := by
      change A n ∪ {greedySidon (n+1)} = _
      simp [hA, ht]
    have hm' : (t::s).toFinset.max = t := by
      simp [hm]
      exact max_eq_left (WithBot.coe_le_coe.mpr hmt.le)
    have hrec := ih hA' hm' ht tail
    rw [List.getLastD_cons]
    simpa only [List.length_cons, Nat.add_right_comm n 1, Nat.add_assoc] using hrec


set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem term86 : greedySidon 86 = 19631 :=
  replay_correct (n := 0) (m := 1) (s := [1]) (rest := [2, 4, 8, 13, 21, 31, 45, 66, 81, 97, 123, 148, 182, 204, 252, 290, 361, 401, 475, 565, 593, 662, 775, 822, 916, 970, 1016, 1159, 1312, 1395, 1523, 1572, 1821, 1896, 2029, 2254, 2379, 2510, 2780, 2925, 3155, 3354, 3591, 3797, 3998, 4297, 4433, 4779, 4851, 5123, 5243, 5298, 5751, 5998, 6374, 6801, 6925, 7460, 7547, 7789, 8220, 8503, 8730, 8942, 9882, 10200, 10587, 10898, 11289, 11614, 11876, 12034, 12931, 13394, 14047, 14534, 14901, 15166, 15688, 15972, 16619, 17355, 17932, 18845, 19071, 19631])
    rfl (by decide) rfl (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem term87 : greedySidon 87 = 19670 :=
  replay_correct (n := 0) (m := 1) (s := [1]) (rest := [2, 4, 8, 13, 21, 31, 45, 66, 81, 97, 123, 148, 182, 204, 252, 290, 361, 401, 475, 565, 593, 662, 775, 822, 916, 970, 1016, 1159, 1312, 1395, 1523, 1572, 1821, 1896, 2029, 2254, 2379, 2510, 2780, 2925, 3155, 3354, 3591, 3797, 3998, 4297, 4433, 4779, 4851, 5123, 5243, 5298, 5751, 5998, 6374, 6801, 6925, 7460, 7547, 7789, 8220, 8503, 8730, 8942, 9882, 10200, 10587, 10898, 11289, 11614, 11876, 12034, 12931, 13394, 14047, 14534, 14901, 15166, 15688, 15972, 16619, 17355, 17932, 18845, 19071, 19631, 19670])
    rfl (by decide) rfl (by decide)

end SidonWindow

theorem OMA.solution : OMA.R_Erdos340_erdos_340_variants__33_mem_sub_R2.H1 := by
  refine ⟨86, 87, by decide, by decide, by decide, ?_⟩
  rw [SidonWindow.term87, SidonWindow.term86]
  decide
