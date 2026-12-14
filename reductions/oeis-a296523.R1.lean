import OMAStatements.S_oeis_a296523

/-!
Reduce the conjecture to two distinct residual ranges. In the first,
three squares face no mod-8 obstruction. In the second they do, so that
every possible q is at least 18. A practical q permits scaling by every
s through the divisor sum plus one. Thus every small square factor
can be stripped, unless its removal lands on an exceptional base.
Those 268 first lifts are certified here, along with all 16 bases and
the 12 dyadic boundary cases. No representability theorem is assumed.
-/
namespace OMA.R_oeis_a296523_R1
open OMA.S_oeis_a296523

private theorem covered_mul {A H m : ℕ} (hA : 0 < A) (hm : 0 < m)
    (hAH : A ≤ H) (hmH : m ≤ H+1) (hc : ∀ k ≤ H, ∃ S : Finset ℕ, (∀ d ∈ S, d ∣ A) ∧ S.sum id = k)
    (k : ℕ) (hk : k ≤ A*m) : ∃ S : Finset ℕ, (∀ d ∈ S, d ∣ A*m) ∧ S.sum id = k := by
  have hq : k/m ≤ A := Nat.div_le_of_le_mul (by simpa [Nat.mul_comm] using hk)
  have hr : k%m < m := Nat.mod_lt _ hm
  obtain ⟨L, hL, eL⟩ := hc (k%m) (by omega)
  obtain ⟨H, hH, eH⟩ := hc (k/m) (hq.trans hAH)
  let f : ℕ ↪ ℕ := ⟨fun d => d*m, fun _ _ hh => Nat.eq_of_mul_eq_mul_right hm hh⟩
  have hdis : Disjoint L (H.map f) := by
    rw [Finset.disjoint_left]
    intro d hd hd'
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hd'
    have hp : 0 < a := Nat.pos_of_dvd_of_pos (hH a ha) hA
    have hg : a*m ≤ L.sum id := Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hd
    have hg' : m ≤ a*m := by simpa using Nat.mul_le_mul_right m hp
    omega
  refine ⟨L ∪ H.map f, ?_, ?_⟩
  · intro d hd
    rcases Finset.mem_union.mp hd with hd|hd
    · exact (hL d hd).trans (dvd_mul_right _ _)
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hd
      exact Nat.mul_dvd_mul_right (hH a ha) m
  · rw [Finset.sum_union hdis, Finset.sum_map]
    change L.sum id + (H.sum fun d => d*m) = k
    rw [← Finset.sum_mul]
    change L.sum id + H.sum id * m = k
    rw [eH, eL, Nat.mul_comm (k/m), Nat.mod_add_div]

private theorem cover_insert {D : Finset ℕ} {b d : ℕ} (h : (∀ k ≤ b, ∃ S : Finset ℕ, S ⊆ D ∧ (∑ j ∈ S, j) = k))
    (hd : d ∉ D) (hdb : d ≤ b+1) : (∀ k ≤ (b+d), ∃ S : Finset ℕ, S ⊆ (insert d D) ∧ (∑ j ∈ S, j) = k) := by
  intro k hk
  by_cases hh : k ≤ b
  · obtain ⟨S,hS,hs⟩ := h k hh
    exact ⟨S,fun i hi => Finset.mem_insert_of_mem (hS hi),hs⟩
  · obtain ⟨S,hS,hs⟩ := h (k-d) (by omega)
    have hnot : d ∉ S := fun hi => hd (hS hi)
    refine ⟨insert d S, ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl|hi
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (hS hi)
    · rw [Finset.sum_insert hnot, hs]
      omega

private theorem fullCoverage {q : ℕ} (hq : 0 < q) (hc : ∀ k ≤ q, ∃ S : Finset ℕ, (∀ d ∈ S, d ∣ q) ∧ S.sum id = k) :
    ∀ k ≤ q.divisors.sum id, ∃ T ⊆ q.divisors, T.sum id = k := by
  have hp (S : Finset ℕ) : S ⊆ q.divisors →
      (∀ a ∈ S, ∀ b ∈ q.divisors, b ∉ S → a < b) →
      ∀ k ≤ S.sum id, ∃ T ⊆ S, T.sum id = k := by
    induction S using Finset.induction_on_max with
    | empty =>
      intro _ _ k hk
      have h : k = 0 := by simpa using hk
      exact ⟨∅, Finset.Subset.rfl, by simp [h]⟩
    | insert a S hmax ih =>
      intro hsub hprefix
      have hain : a ∈ insert a S := Finset.mem_insert_self _ _
      have hd := (Nat.mem_divisors.mp (hsub hain)).1
      have haQ := Nat.le_of_dvd hq hd
      have haS : a ∉ S := fun ha => (lt_irrefl _ (hmax a ha))
      have hSmem : S ⊆ insert a S := fun _ h => Finset.mem_insert_of_mem h
      have hSm : S ⊆ q.divisors := hSmem.trans hsub
      have hSc := ih hSm (by
        intro x hx y hy hyn
        by_cases he : y = a
        · simpa [he] using hmax x hx
        · exact hprefix x (hSmem hx) y hy (by simpa [he] using hyn))
      have hgap : a ≤ S.sum id + 1 := by
        by_contra! hh
        obtain ⟨T, hT, hsum⟩ := hc (S.sum id + 1) (by omega)
        have hTS : T ⊆ S := by
          intro t ht
          have htQ := Nat.mem_divisors.mpr ⟨hT t ht, Nat.ne_of_gt hq⟩
          have hsmall : t ≤ T.sum id :=
            Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) ht
          by_contra hnot
          have hta : t ≠ a := by omega
          have hout : t ∉ insert a S := by simpa [hta] using hnot
          have hlarge := hprefix a hain t htQ hout
          omega
        have hs := Finset.sum_le_sum_of_subset_of_nonneg (f := id)
          hTS (fun _ _ _ => Nat.zero_le _)
        change T.sum id ≤ S.sum id at hs
        rw [hsum] at hs
        omega
      have hf := cover_insert hSc haS hgap
      rwa [Finset.sum_insert haS, add_comm]
  exact hp _ Finset.Subset.rfl (fun _ _ _ hy hn => False.elim (hn hy))

private theorem mul_small (A m : ℕ) (hA : Practical A) (hm : 0 < m)
    (hb : m ≤ A.divisors.sum id+1) : Practical (A*m) := by
  have hAM : 0 < A*m := Nat.mul_pos hA.1 hm
  have hsum : A ≤ A.divisors.sum id :=
    Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _)
      (Nat.mem_divisors.mpr ⟨dvd_rfl,hA.1.ne'⟩)
  refine ⟨hAM,fullCoverage hAM (covered_mul hA.1 hm hsum hb ?_)⟩
  intro k hk
  obtain ⟨S,hS,he⟩ := hA.2 k hk
  exact ⟨S,fun d hd => (Nat.mem_divisors.mp (hS hd)).1,he⟩

private theorem practical1 : Practical 1 := by
  refine ⟨by decide, ?_⟩
  intro i hi
  have hi' : i ≤ 1 := hi.trans (by decide +kernel)
  rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
  · exact ⟨∅,by decide,by decide⟩
  · exact ⟨{1},by decide +kernel,by decide⟩

private theorem practical2 : Practical 2 :=
  mul_small 1 2 practical1 (by decide) (by decide +kernel)
private theorem practical4 : Practical 4 :=
  mul_small 2 2 practical2 (by decide) (by decide +kernel)
private theorem practical6 : Practical 6 :=
  mul_small 2 3 practical2 (by decide) (by decide +kernel)
private theorem practical8 : Practical 8 :=
  mul_small 4 2 practical4 (by decide) (by decide +kernel)
private theorem practical12 : Practical 12 :=
  mul_small 6 2 practical6 (by decide) (by decide +kernel)
private theorem practical16 : Practical 16 :=
  mul_small 8 2 practical8 (by decide) (by decide +kernel)
private theorem practical18 : Practical 18 :=
  mul_small 6 3 practical6 (by decide) (by decide +kernel)
private theorem practical464 : Practical 464 :=
  mul_small 16 29 practical16 (by decide) (by decide +kernel)
private theorem practical228 : Practical 228 :=
  mul_small 12 19 practical12 (by decide) (by decide +kernel)
private theorem practical276 : Practical 276 :=
  mul_small 12 23 practical12 (by decide) (by decide +kernel)
private theorem practical72 : Practical 72 :=
  mul_small 18 4 practical18 (by decide) (by decide +kernel)
private theorem practical144 : Practical 144 :=
  mul_small 18 8 practical18 (by decide) (by decide +kernel)
private theorem practical216 : Practical 216 :=
  mul_small 18 12 practical18 (by decide) (by decide +kernel)
private theorem practical342 : Practical 342 :=
  mul_small 18 19 practical18 (by decide) (by decide +kernel)
private theorem practical360 : Practical 360 :=
  mul_small 18 20 practical18 (by decide) (by decide +kernel)
private theorem practical432 : Practical 432 :=
  mul_small 18 24 practical18 (by decide) (by decide +kernel)
private theorem practical864 : Practical 864 :=
  mul_small 144 6 practical144 (by decide) (by decide +kernel)

private theorem smallQ {x y q : ℕ}
    (hx : 0<x) (he : 64*x^2+65*y^2=q^2) (hq : q<52) :
    (x%2=0 ∨ y%2=0) ∧ (y=0 ∨ q=18 ∨ 26≤q) := by
  have q2 := Nat.pow_le_pow_left (show q≤51 by omega) 2
  have hx' : x<7 := by
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    omega
  have hy' : y<7 := by
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    omega
  have h : ∀ i j : Fin 7, let r := 64*i.val^2+65*j.val^2;
      0 < i.val → r=(Nat.sqrt r)^2 → Nat.sqrt r<52 →
      (i.val%2=0 ∨ j.val%2=0) ∧ (j.val=0 ∨ Nat.sqrt r=18 ∨ 26≤Nat.sqrt r) := by
    decide +kernel
  have h' := h ⟨x,hx'⟩ ⟨y,hy'⟩
  simp only [he,Nat.sqrt_eq'] at h'
  exact h' hx trivial hq

private theorem sqMod8 (x : ℕ) :
    (x%2=0 ∧ (x^2%8=0 ∨ x^2%8=4)) ∨ (x%2=1 ∧ x^2%8=1) := by
  rw [Nat.pow_mod]
  have hh : ∀ t : Fin 8, (t.val%2=0 ∧ (t.val^2%8=0 ∨ t.val^2%8=4)) ∨
      (t.val%2=1 ∧ t.val^2%8=1) := by decide
  have h := hh ⟨x%8,Nat.mod_lt _ (by decide)⟩
  rwa [show x%2=x%8%2 by omega]

/-- To cover q-1 the full divisor q cannot occur. -/
private theorem practicalReach {q : ℕ} (hp : Practical q) : 2*q ≤ q.divisors.sum id+1 := by
  have hq := hp.1
  have hterm : q ∈ q.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl,hq.ne'⟩
  have hsum : q ≤ q.divisors.sum id :=
    Finset.single_le_sum (f:=id) (fun _ _ => Nat.zero_le _) hterm
  obtain ⟨T,hT,he⟩ := hp.2 (q-1) (by simpa using (Nat.sub_le q 1).trans hsum)
  have hn : q ∉ T := by
    intro ht
    have hle : q ≤ ∑ d ∈ T, d :=
      Finset.single_le_sum (f:=id) (fun _ _ => Nat.zero_le _) ht
    omega
  have hsub : insert q T ⊆ q.divisors := Finset.insert_subset hterm hT
  have h := Finset.sum_le_sum_of_subset (f:=id) hsub
  rw [Finset.sum_insert hn] at h
  change q + (∑ d ∈ T, d) ≤ q.divisors.sum id at h
  omega

private theorem reach {m x y z w q : ℕ}
    (hx : 0<x) (hn : x^2+y^2+z^2+w^2=m)
    (hq : Practical q) (he : 64*x^2+65*y^2=q^2) :
    (if m%8=7 then 40 else 16) ≤ q.divisors.sum id+1 := by
  have h := practicalReach hq
  split
  next hm =>
    by_cases hs : q<52
    · rcases (smallQ hx he hs).2 with hy|rfl|hr
      · rw [hy] at hn
        have h₁ := sqMod8 x
        have h₂ := sqMod8 z
        have h₃ := sqMod8 w
        omega
      · decide +kernel
      · omega
    · omega
  next =>
    have hx' := Nat.pow_le_pow_left (show 1≤x by omega) 2
    have hq' : 8≤q := by
      apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
      omega
    omega

private theorem finiteP (N : ℕ) :
    {t : ℕ × ℕ × ℕ × ℕ | P N t.1 t.2.1 t.2.2.1 t.2.2.2}.Finite := by
  have hf := Set.finite_Iic N
  apply (hf.prod (hf.prod (hf.prod hf))).subset
  rintro ⟨x,y,z,w⟩ h
  have he : x^2+y^2+z^2+w^2=N := h.1
  have hsq (v : ℕ) : v ≤ v^2 := by
    rw [pow_two]
    cases v with
    | zero => simp
    | succ n => simp
  change x ≤ N ∧ y ≤ N ∧ z ≤ N ∧ w ≤ N
  exact ⟨by have := hsq x; omega, by have := hsq y; omega,
    by have := hsq z; omega, by have := hsq w; omega⟩

/-- No assumption that m is small, squarefree, or 4-free. -/
private theorem smallSquareLift {m s : ℕ} (hs : 0<s) (hr : s ≤ (if m%8=7 then 40 else 16)) :
    a m ≤ a (s^2*m) := by
  let f (t : ℕ × ℕ × ℕ × ℕ) := (s*t.1,s*t.2.1,s*t.2.2.1,s*t.2.2.2)
  have hinj : Function.Injective f := by
    rintro ⟨x,y,z,w⟩ ⟨X,Y,Z,W⟩ h
    simp only [f,Prod.mk.injEq] at h ⊢
    exact ⟨Nat.mul_left_cancel hs h.1,Nat.mul_left_cancel hs h.2.1,
      Nat.mul_left_cancel hs h.2.2.1,Nat.mul_left_cancel hs h.2.2.2⟩
  unfold a
  rw [← Set.ncard_image_of_injective _ hinj]
  apply Set.ncard_le_ncard _ (finiteP _)
  rintro _ ⟨⟨x,y,z,w⟩,⟨hn,hx,hzw,q,hq,he⟩,rfl⟩
  change P _ (s*x) (s*y) (s*z) (s*w)
  have hb := hr.trans (reach hx hn hq he)
  refine ⟨?_,Nat.mul_pos hs hx,Nat.mul_le_mul_left s hzw,q*s,mul_small _ _ hq hs hb,?_⟩
  · calc
      _ = s^2*(x^2+y^2+z^2+w^2) := by ring
      _ = _ := by rw [hn]
  · calc
      _ = s^2*(64*x^2+65*y^2) := by ring
      _ = _ := by rw [he]; ring

private theorem two_reps {n : ℕ} {u v : ℕ × ℕ × ℕ × ℕ}
    (hu : P n u.1 u.2.1 u.2.2.1 u.2.2.2)
    (hv : P n v.1 v.2.1 v.2.2.1 v.2.2.2) (hne : u ≠ v) : 2 ≤ a n := by
  rw [← Set.ncard_pair hne]
  apply Set.ncard_le_ncard _ (finiteP n)
  intro v hv'
  rcases Set.mem_insert_iff.mp hv' with rfl | hh
  · exact hu
  · have ev := Set.mem_singleton_iff.mp hh
    subst v
    exact hv

private theorem certRep (t n : ℕ) (v : ℕ × ℕ × ℕ)
    (hv : (0 < v.1 ∧ v.2.1 ≤ v.2.2 ∧
      (if t ≤ 3 then v.1 ≤ 16 ∧ v.1^2+v.2.1^2+v.2.2^2=n
       else v.1 ≤ 40 ∧ 5*v.1^2+v.2.1^2+v.2.2^2=n))) :
    P n v.1 (if t≤3 then 0 else 2*v.1) v.2.1 v.2.2 := by
  obtain ⟨hx,hzw,he⟩ := hv
  by_cases hh : t≤3
  · rw [if_pos hh] at he ⊢
    exact ⟨by simpa using he.2,hx,hzw,8*v.1,
      mul_small 8 _ practical8 hx (he.1.trans (by decide +kernel)),by ring⟩
  · rw [if_neg hh] at he ⊢
    exact ⟨by rw [← he.2]; ring,hx,hzw,18*v.1,
      mul_small 18 _ practical18 hx (he.1.trans (by decide +kernel)),by ring⟩

private theorem basePositive {t : ℕ} (ht : t ∈ ({1,2,3,7,47,15,23,31,39,71,87,111,119,159,191,311} : Finset ℕ)) : 0 < a t := by
  suffices hh : ∃ x y z w, P t x y z w by
    obtain ⟨x,y,z,w,hp⟩ := hh
    exact Set.ncard_pos (finiteP t) |>.mpr ⟨(x,y,z,w),hp⟩
  simp only [Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,_,_,_,certRep 1 1 (1,0,0) (by decide)⟩
  · exact ⟨_,_,_,_,certRep 2 2 (1,0,1) (by decide)⟩
  · exact ⟨_,_,_,_,certRep 3 3 (1,1,1) (by decide)⟩
  · exact ⟨_,_,_,_,certRep 7 7 (1,1,1) (by decide)⟩
  · exact ⟨_,_,_,_,certRep 47 47 (3,1,1) (by decide)⟩
  · exact ⟨_,_,_,_,certRep 15 15 (1,1,3) (by decide)⟩
  · exact ⟨_,_,_,_,certRep 23 23 (1,3,3) (by decide)⟩
  · exact ⟨_,_,_,_,certRep 31 31 (1,1,5) (by decide)⟩
  · exact ⟨_,_,_,_,certRep 39 39 (1,3,5) (by decide)⟩
  · exact ⟨_,_,_,_,certRep 71 71 (3,1,5) (by decide)⟩
  · exact ⟨_,_,_,_,certRep 87 87 (1,1,9) (by decide)⟩
  · exact ⟨_,_,_,_,certRep 111 111 (1,5,9) (by decide)⟩
  · exact ⟨_,_,_,_,certRep 119 119 (3,5,7) (by decide)⟩
  · exact ⟨_,_,_,_,certRep 159 159 (5,3,5) (by decide)⟩
  · exact ⟨_,_,_,_,certRep 191 191 (3,5,11) (by decide)⟩
  · exact ⟨_,_,_,_,certRep 311 311 (1,9,15) (by decide)⟩

/- Rows indexed by the sixteen bases; columns by odd s = 3, 5, ...,
15 or 39 depending on the row. Each entry gives two sorted (x,z,w)
triples; y is determined by the row as either zero or twice x. -/
set_option maxHeartbeats 2000000 in
private theorem firstLifts {s t : ℕ} (ht : t ∈ ({1,2,3,7,47,15,23,31,39,71,87,111,119,159,191,311} : Finset ℕ))
    (h4 : ¬ 4 ∣ s^2*t) (hs : 2 ≤ s) (hb : s ≤ (if t%8=7 then 40 else 16)) :
    2 ≤ a (s^2*t) := by
  have ho : s%2=1 := by
    by_contra! hh
    obtain ⟨u,rfl⟩ := Nat.dvd_of_mod_eq_zero (by omega : s%2=0)
    exact h4 ⟨u^2*t,by ring⟩
  have h40 : s≤40 := by split at hb <;> omega
  let nums : List ℕ := [1,2,3,7,15,23,31,39,47,71,87,111,119,159,191,311]
  let rows : List (List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ))) := [
    [((1,2,2),(2,1,2)),
     ((3,0,4),(4,0,3)),
     ((2,3,6),(3,2,6)),
     ((1,4,8),(3,6,6)),
     ((2,6,9),(6,2,9)),
     ((3,4,12),(4,3,12)),
     ((2,5,14),(2,10,11))],
    [((1,1,4),(3,0,3)),
     ((1,0,7),(3,4,5)),
     ((1,4,9),(3,5,8)),
     ((3,3,12),(4,5,11)),
     ((1,4,15),(3,8,13)),
     ((1,9,16),(5,12,13)),
     ((1,7,20),(3,0,21))],
    [((1,1,5),(3,3,3)),
     ((1,5,7),(5,1,7)),
     ((1,5,11),(5,1,11)),
     ((1,11,11),(3,3,15)),
     ((1,1,19),(5,7,17)),
     ((5,11,19),(7,13,17)),
     ((1,7,25),(3,15,21))],
    [((1,3,7),(3,3,3)),
     ((1,1,13),(1,7,11)),
     ((1,7,17),(1,13,13)),
     ((1,11,21),(3,9,21)),
     ((1,1,29),(3,19,21)),
     ((3,7,33),(5,23,23)),
     ((1,7,39),(1,27,29)),
     ((1,13,43),(5,7,43)),
     ((1,11,49),(1,29,41)),
     ((3,21,51),(3,39,39)),
     ((1,43,43),(5,37,47)),
     ((3,19,63),(3,39,53)),
     ((1,43,57),(3,33,63)),
     ((1,29,71),(1,49,59)),
     ((1,41,71),(3,11,81)),
     ((1,7,87),(1,27,83)),
     ((1,17,91),(1,41,83)),
     ((1,13,97),(5,7,97)),
     ((1,21,101),(1,29,99))],
    [((1,3,11),(1,7,9)),
     ((1,3,19),(1,9,17)),
     ((1,1,27),(1,17,21)),
     ((1,11,33),(3,9,33)),
     ((1,17,39),(1,21,37)),
     ((5,3,49),(5,27,41)),
     ((1,11,57),(1,39,43)),
     ((1,19,63),(1,39,53)),
     ((1,9,73),(1,51,53)),
     ((1,7,81),(1,43,69)),
     ((1,3,89),(1,19,87)),
     ((1,33,91),(1,53,81)),
     ((1,27,101),(1,39,97)),
     ((1,17,111),(1,27,109)),
     ((5,39,113),(5,67,99)),
     ((3,51,117),(3,63,111)),
     ((5,5,135),(5,33,131)),
     ((1,9,143),(1,93,109)),
     ((1,3,151),(1,93,119))],
    [((1,9,11),(3,9,9)),
     ((3,1,23),(3,13,19)),
     ((3,11,31),(7,21,21)),
     ((1,3,43),(3,27,33)),
     ((3,23,47),(3,37,37)),
     ((3,11,61),(3,19,59)),
     ((5,3,71),(5,17,69)),
     ((1,9,81),(3,19,79)),
     ((1,27,87),(3,37,83)),
     ((1,27,97),(1,57,83)),
     ((9,59,91),(13,39,99)),
     ((3,13,119),(3,61,103)),
     ((1,11,129),(1,51,119)),
     ((3,23,137),(7,63,123)),
     ((3,77,127),(3,103,107)),
     ((5,71,141),(5,91,129)),
     ((1,69,153),(1,81,147)),
     ((9,91,151),(17,69,159)),
     ((1,3,187),(5,37,183))],
    [((1,7,15),(3,3,15)),
     ((3,1,27),(3,17,21)),
     ((1,17,35),(5,5,37)),
     ((3,21,45),(5,19,45)),
     ((1,5,61),(3,15,59)),
     ((1,47,55),(3,35,63)),
     ((1,9,83),(1,27,79)),
     ((1,55,77),(3,45,83)),
     ((3,11,105),(7,55,89)),
     ((1,21,115),(3,51,105)),
     ((3,15,127),(3,27,125)),
     ((1,7,139),(1,41,133)),
     ((5,45,143),(5,105,107)),
     ((1,71,145),(5,5,161)),
     ((1,35,169),(1,119,125)),
     ((3,15,183),(7,5,183)),
     ((1,77,179),(1,97,169)),
     ((1,35,203),(5,17,205)),
     ((3,141,165),(9,105,189))],
    [((1,11,15),(3,9,15)),
     ((1,3,31),(1,21,23)),
     ((1,15,41),(7,21,35)),
     ((3,33,45),(5,3,55)),
     ((1,15,67),(5,25,63)),
     ((1,5,81),(1,31,75)),
     ((1,11,93),(1,47,81)),
     ((5,11,105),(7,1,105)),
     ((5,27,115),(7,53,105)),
     ((1,63,115),(3,45,123)),
     ((1,49,135),(5,25,141)),
     ((1,31,153),(1,67,141)),
     ((1,75,151),(1,101,135)),
     ((5,93,155),(7,35,177)),
     ((1,15,193),(1,57,185)),
     ((1,21,205),(1,115,171)),
     ((1,49,213),(1,57,211)),
     ((1,5,231),(5,155,171)),
     ((3,15,243),(3,93,225))],
    [((5,3,17),(7,3,13)),
     ((1,9,33),(1,21,27)),
     ((3,7,47),(5,33,33)),
     ((1,9,61),(7,9,59)),
     ((13,9,69),(15,29,61)),
     ((1,63,63),(9,47,73)),
     ((3,27,99),(3,63,81)),
     ((15,43,103),(21,67,83)),
     ((3,71,109),(7,9,129)),
     ((1,29,141),(1,81,119)),
     ((1,57,147),(3,13,157)),
     ((5,3,171),(5,45,165)),
     ((3,27,183),(5,53,177)),
     ((21,29,191),(33,109,149)),
     ((1,69,201),(1,141,159)),
     ((1,133,183),(5,63,217)),
     ((7,63,231),(7,147,189)),
     ((3,17,253),(3,113,227)),
     ((3,189,189),(19,51,259))],
    [((1,3,25),(5,15,17)),
     ((3,7,41),(3,19,37)),
     ((1,15,57),(3,25,53)),
     ((1,11,75),(1,39,65)),
     ((1,45,81),(3,25,89)),
     ((7,27,105),(15,43,95)),
     ((1,29,123),(1,81,97)),
     ((3,5,143),(3,95,107)),
     ((5,15,159),(5,75,141)),
     ((3,45,171),(7,21,175)),
     ((3,83,175),(9,85,173)),
     ((1,39,207),(1,63,201)),
     ((1,15,227),(1,45,223)),
     ((3,85,229),(9,35,241)),
     ((11,51,255),(11,75,249)),
     ((3,135,243),(5,145,237)),
     ((3,101,277),(3,161,247)),
     ((5,195,243),(9,163,265)),
     ((1,219,245),(7,105,311))],
    [((1,7,27),(3,3,27)),
     ((5,5,45),(5,23,39)),
     ((1,17,63),(5,13,63)),
     ((3,21,81),(5,19,81)),
     ((1,51,89),(7,9,101)),
     ((1,57,107),(5,63,103)),
     ((5,35,135),(5,53,129)),
     ((1,107,117),(11,97,123)),
     ((5,121,129),(7,51,169)),
     ((1,99,169),(3,51,189)),
     ((5,23,213),(5,93,193)),
     ((1,9,233),(1,147,181)),
     ((1,117,223),(1,173,183)),
     ((1,71,261),(1,181,201)),
     ((1,9,289),(7,159,241)),
     ((3,153,267),(5,53,303)),
     ((1,111,307),(1,179,273)),
     ((17,3,343),(17,153,307)),
     ((1,231,281),(3,171,321))],
    [((3,15,27),(7,5,27)),
     ((1,13,51),(1,33,41)),
     ((5,33,65),(7,35,63)),
     ((1,65,69),(7,39,85)),
     ((1,49,105),(5,9,115)),
     ((1,23,135),(7,17,135)),
     ((3,39,153),(3,99,123)),
     ((5,25,177),(5,45,173)),
     ((5,65,189),(7,15,199)),
     ((1,115,189),(5,51,215)),
     ((5,115,213),(7,57,235)),
     ((5,9,263),(5,65,255)),
     ((3,195,207),(11,15,283)),
     ((7,9,305),(7,109,285)),
     ((11,21,325),(11,55,321)),
     ((1,43,345),(1,93,335)),
     ((1,113,351),(1,213,301)),
     ((5,165,353),(5,245,303)),
     ((3,69,405),(11,95,399))],
    [((1,15,29),(1,21,25)),
     ((3,11,53),(3,23,49)),
     ((5,9,75),(9,49,55)),
     ((1,15,97),(3,45,87)),
     ((3,73,95),(5,57,105)),
     ((1,15,141),(17,21,135)),
     ((1,63,151),(1,83,141)),
     ((3,11,185),(3,61,175)),
     ((9,23,205),(11,105,177)),
     ((1,43,225),(5,145,177)),
     ((1,111,225),(1,165,189)),
     ((3,91,257),(3,151,227)),
     ((3,45,291),(5,201,215)),
     ((5,27,315),(13,3,315)),
     ((1,123,315),(3,185,283)),
     ((1,225,281),(9,219,285)),
     ((9,79,373),(9,251,287)),
     ((3,121,385),(9,191,355)),
     ((3,45,423),(5,93,415))],
    [((5,9,35),(7,15,31)),
     ((1,1,63),(1,37,51)),
     ((1,35,81),(1,55,69)),
     ((1,43,105),(1,65,93)),
     ((7,15,137),(13,13,135)),
     ((7,51,155),(17,99,125)),
     ((1,7,189),(1,119,147)),
     ((1,89,195),(7,45,209)),
     ((1,35,237),(7,75,227)),
     ((3,105,243),(3,165,207)),
     ((5,175,231),(17,179,225)),
     ((5,5,315),(5,93,301)),
     ((3,129,315),(3,195,279)),
     ((5,87,355),(17,195,307)),
     ((1,55,387),(1,145,363)),
     ((1,65,411),(7,75,409)),
     ((1,17,441),(1,251,363)),
     ((11,29,465),(13,99,455)),
     ((1,205,447),(7,165,463))],
    [((1,25,33),(5,15,37)),
     ((1,3,69),(1,39,57)),
     ((3,17,95),(9,55,77)),
     ((3,75,99),(5,55,111)),
     ((5,69,135),(9,41,145)),
     ((9,85,157),(15,23,175)),
     ((1,11,207),(1,133,159)),
     ((9,113,205),(11,63,225)),
     ((9,155,211),(11,15,261)),
     ((7,175,231),(9,51,285)),
     ((3,55,313),(15,83,305)),
     ((3,41,343),(3,173,299)),
     ((5,183,325),(7,85,363)),
     ((5,141,375),(5,255,309)),
     ((3,175,391),(9,239,355)),
     ((1,137,435),(7,27,455)),
     ((3,67,479),(3,101,473)),
     ((15,73,505),(15,323,395)),
     ((1,159,515),(5,145,519))],
    [((3,27,45),(7,23,45)),
     ((3,29,83),(3,49,73)),
     ((7,63,105),(9,65,103)),
     ((1,105,119),(7,75,139)),
     ((3,95,169),(11,99,165)),
     ((9,25,227),(9,77,215)),
     ((1,43,261),(1,183,191)),
     ((1,93,285),(3,53,295)),
     ((3,1,335),(9,79,325)),
     ((17,191,315),(21,189,315)),
     ((3,265,307),(5,213,345)),
     ((3,137,419),(3,253,361)),
     ((1,33,475),(3,315,357)),
     ((7,225,459),(9,5,511)),
     ((15,85,539),(27,215,499)),
     ((5,75,577),(5,255,523)),
     ((17,93,609),(17,291,543)),
     ((9,373,535),(19,423,495)),
     ((7,95,681),(7,131,675))]]
  have idx : ∃ i : Fin 16, nums.getD i.val 0=t := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at ht
    unfold nums
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  have entries : ∀ i : Fin 16, ∀ j : Fin 19,
      let b := nums.getD i.val 0
      let r := 2*j.val+3
      let uv := ((rows.getD i.val []).getD j.val ((0,0,0),(0,0,0)))
      let v := uv.1
      let w := uv.2
      r ≤ (if b%8=7 then 40 else 16) →
      (0 < v.1 ∧ v.2.1 ≤ v.2.2 ∧
      (if b ≤ 3 then v.1 ≤ 16 ∧ v.1^2+v.2.1^2+v.2.2^2=r^2*b
       else v.1 ≤ 40 ∧ 5*v.1^2+v.2.1^2+v.2.2^2=r^2*b)) ∧
      (0 < w.1 ∧ w.2.1 ≤ w.2.2 ∧
      (if b ≤ 3 then w.1 ≤ 16 ∧ w.1^2+w.2.1^2+w.2.2^2=r^2*b
       else w.1 ≤ 40 ∧ 5*w.1^2+w.2.1^2+w.2.2^2=r^2*b)) ∧ v≠w := by
    unfold nums rows
    decide +kernel
  obtain ⟨i,hi⟩ := idx
  let j : Fin 19 := ⟨(s-3)/2,by omega⟩
  have hh : 2*j.val+3=s := by dsimp [j]; omega
  let uv := ((rows.getD i.val []).getD j.val ((0,0,0),(0,0,0)))
  have h := entries i j
  dsimp only at h
  rw [hh,hi] at h
  obtain ⟨hv,hw,hne⟩ := h hb
  apply two_reps (u:=(uv.1.1,if t≤3 then 0 else 2*uv.1.1,uv.1.2.1,uv.1.2.2))
      (v:=(uv.2.1,if t≤3 then 0 else 2*uv.2.1,uv.2.2.1,uv.2.2.2))
      (certRep _ _ uv.1 hv) (certRep _ _ uv.2 hw)
  intro h
  simp only [Prod.mk.injEq] at h
  exact hne (Prod.ext h.1 (Prod.ext h.2.2.1 h.2.2.2))

private theorem fourFree
    (h1 : ∀ n : ℕ, 0 < n → ¬ 4 ∣ n → n % 8 ≠ 7 →
      n ∉ ({1,2,3,7,47,15,23,31,39,71,87,111,119,159,191,311} : Finset ℕ) →
      (∀ s : ℕ, 2 ≤ s → s ≤ 16 → ¬ s^2 ∣ n) → 2 ≤ a n)
    (h2 : ∀ n : ℕ, 0 < n → ¬ 4 ∣ n → n % 8 = 7 →
      n ∉ ({1,2,3,7,47,15,23,31,39,71,87,111,119,159,191,311} : Finset ℕ) →
      (∀ s : ℕ, 2 ≤ s → s ≤ 40 → ¬ s^2 ∣ n) → 2 ≤ a n)
    (m : ℕ) (hm : 0 < m) (h4 : ¬ 4 ∣ m) :
    (if m ∈ ({1,2,3,7,47,15,23,31,39,71,87,111,119,159,191,311} : Finset ℕ) then 1 else 2) ≤ a m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    split
    next hb => exact basePositive hb
    next hb =>
      by_cases hc : ∀ s : ℕ, 2 ≤ s → s≤(if m%8=7 then 40 else 16) → ¬ s^2 ∣ m
      · by_cases h7 : m%8=7
        · exact h2 m hm h4 h7 hb (by simpa only [if_pos h7] using hc)
        · exact h1 m hm h4 h7 hb (by simpa only [if_neg h7] using hc)
      push Not at hc
      obtain ⟨s,hs,hr,t,rfl⟩ := hc
      have ht : 0<t := Nat.pos_of_mul_pos_left hm
      have ht4 : ¬ 4 ∣ t := fun h => h4 (dvd_mul_of_dvd_right h _)
      have hlt : t<s^2*t := by
        have hsq := Nat.pow_le_pow_left hs 2
        simpa using Nat.mul_lt_mul_of_pos_right (by omega : 1<s^2) ht
      have ho : s%2=1 := by
        by_contra! hh
        obtain ⟨u,rfl⟩ := Nat.dvd_of_mod_eq_zero (by omega : s%2=0)
        exact h4 ⟨u^2*t,by ring⟩
      have hs8 : s^2%8=1 := by
        rw [Nat.pow_mod]
        have h : s%8=1 ∨ s%8=3 ∨ s%8=5 ∨ s%8=7 := by omega
        rcases h with h|h|h|h <;> rw [h]
      rw [Nat.mul_mod,hs8,one_mul,Nat.mod_mod] at hr
      have hh := ih t hlt ht ht4
      split at hh
      next hbase => exact firstLifts hbase h4 hs hr
      next => exact hh.trans (smallSquareLift (by omega : 0<s) hr)

private theorem a_four (m : ℕ) : a m ≤ a (4*m) :=
  smallSquareLift (s:=2) (by decide) (by split <;> decide)

private theorem finite_thresholds : ∀ n ∈ ({12032,960,1472,1984,2496,4544,1392,1776,1904,2544,3056,4976} : Finset ℕ), 2 ≤ a n := by
  intro n hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact two_reps (u := (32,48,48,80)) (v := (48,96,16,16))
      ⟨by decide, by decide, by decide, 464, practical464, by decide⟩
      ⟨by decide, by decide, by decide, 864, practical864, by decide⟩ (by decide)
  · exact two_reps (u := (4,28,4,12)) (v := (8,16,8,24))
      ⟨by decide, by decide, by decide, 228, practical228, by decide⟩
      ⟨by decide, by decide, by decide, 144, practical144, by decide⟩ (by decide)
  · exact two_reps (u := (8,16,24,24)) (v := (28,20,12,12))
      ⟨by decide, by decide, by decide, 144, practical144, by decide⟩
      ⟨by decide, by decide, by decide, 276, practical276, by decide⟩ (by decide)
  · exact two_reps (u := (4,28,20,28)) (v := (8,16,8,40))
      ⟨by decide, by decide, by decide, 228, practical228, by decide⟩
      ⟨by decide, by decide, by decide, 144, practical144, by decide⟩ (by decide)
  · exact two_reps (u := (4,28,20,36)) (v := (8,16,24,40))
      ⟨by decide, by decide, by decide, 228, practical228, by decide⟩
      ⟨by decide, by decide, by decide, 144, practical144, by decide⟩ (by decide)
  · exact two_reps (u := (4,28,12,60)) (v := (24,48,8,40))
      ⟨by decide, by decide, by decide, 228, practical228, by decide⟩
      ⟨by decide, by decide, by decide, 432, practical432, by decide⟩ (by decide)
  · exact two_reps (u := (4,8,4,36)) (v := (4,28,4,24))
      ⟨by decide, by decide, by decide, 72, practical72, by decide⟩
      ⟨by decide, by decide, by decide, 228, practical228, by decide⟩ (by decide)
  · exact two_reps (u := (4,8,20,36)) (v := (4,28,20,24))
      ⟨by decide, by decide, by decide, 72, practical72, by decide⟩
      ⟨by decide, by decide, by decide, 228, practical228, by decide⟩ (by decide)
  · exact two_reps (u := (6,42,2,10)) (v := (12,24,20,28))
      ⟨by decide, by decide, by decide, 342, practical342, by decide⟩
      ⟨by decide, by decide, by decide, 216, practical216, by decide⟩ (by decide)
  · exact two_reps (u := (4,28,12,40)) (v := (20,40,12,20))
      ⟨by decide, by decide, by decide, 228, practical228, by decide⟩
      ⟨by decide, by decide, by decide, 360, practical360, by decide⟩ (by decide)
  · exact two_reps (u := (6,42,10,34)) (v := (12,24,20,44))
      ⟨by decide, by decide, by decide, 342, practical342, by decide⟩
      ⟨by decide, by decide, by decide, 216, practical216, by decide⟩ (by decide)
  · exact two_reps (u := (4,8,36,60)) (v := (4,28,24,60))
      ⟨by decide, by decide, by decide, 72, practical72, by decide⟩
      ⟨by decide, by decide, by decide, 228, practical228, by decide⟩ (by decide)

def H1 : Prop := ∀ n : ℕ, 0 < n → ¬ 4 ∣ n → n % 8 ≠ 7 →
  n ∉ ({1,2,3,7,47,15,23,31,39,71,87,111,119,159,191,311} : Finset ℕ) →
  (∀ s : ℕ, 2 ≤ s → s ≤ 16 → ¬ s^2 ∣ n) → 2 ≤ a n

def H2 : Prop := ∀ n : ℕ, 0 < n → ¬ 4 ∣ n → n % 8 = 7 →
  n ∉ ({1,2,3,7,47,15,23,31,39,71,87,111,119,159,191,311} : Finset ℕ) →
  (∀ s : ℕ, 2 ≤ s → s ≤ 40 → ¬ s^2 ∣ n) → 2 ≤ a n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a296523.main := by
  intro hc1 hc2
  have h1 (n : ℕ) (hn : 0<n) (h4 : ¬ 4 ∣ n) : 0 < a n := by
    have hh := fourFree hc1 hc2 n hn h4
    split at hh <;> omega
  have h2base (n : ℕ) (hn : 0<n) (h4 : ¬ 4 ∣ n) (hu : a n=1) :
      n ∈ ({1,2,3,7,47,15,23,31,39,71,87,111,119,159,191,311} : Finset ℕ) := by
    have hh := fourFree hc1 hc2 n hn h4
    by_contra ha
    rw [if_neg ha] at hh
    omega
  have h2 := finite_thresholds
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hd : 4 ∣ n
    · obtain ⟨m,rfl⟩ := hd
      have hm : 0 < m := by omega
      have hlo := a_four m
      obtain ⟨hpos,huniq⟩ := ih m (by omega) hm
      refine ⟨by omega, fun he => ?_⟩
      rcases huniq (by omega) with ⟨k,hk⟩|⟨k,hk⟩|⟨k,hk,hm'⟩|⟨k,s,hk,hs,hm'⟩|⟨k,t,hk,ht,hm'⟩
      · left
        refine ⟨k+2, ?_⟩
        rw [hk,pow_add]
        ring
      · right; left
        refine ⟨k+1,?_⟩
        rcases hk with h|h
        · left; rw [h,pow_succ]; ring
        · right; rw [h,pow_succ]; ring
      · by_cases hh : k < 3
        · right; right; left
          refine ⟨k+1,by omega,?_⟩
          rw [hm',pow_succ]; ring
        · have ek : k=3 := by omega
          have em : 4*m = 12032 := by rw [hm',ek]; decide
          have hc := h2 12032 (by decide)
          rw [em] at he
          omega
      · by_cases hh : k < 2
        · right; right; right; left
          refine ⟨k+1,s,by omega,hs,?_⟩
          rw [hm',pow_succ]; ring
        · have ek : k=2 := by omega
          have hh' : 4*m ∈ ({12032,960,1472,1984,2496,4544,1392,1776,1904,2544,3056,4976} : Finset ℕ) := by
            rw [hm',ek]
            simp only [Finset.mem_insert, Finset.mem_singleton] at hs
            rcases hs with rfl|rfl|rfl|rfl|rfl <;> decide
          have hc := h2 _ hh'
          omega
      · by_cases hh : k < 1
        · right; right; right; right
          refine ⟨k+1,t,by omega,ht,?_⟩
          rw [hm',pow_succ]; ring
        · have ek : k=1 := by omega
          have hh' : 4*m ∈ ({12032,960,1472,1984,2496,4544,1392,1776,1904,2544,3056,4976} : Finset ℕ) := by
            rw [hm',ek]
            simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          have hc := h2 _ hh'
          omega
    · refine ⟨h1 n hn hd,fun he => ?_⟩
      have hh := h2base n hn hd he
      simp only [Finset.mem_insert, Finset.mem_singleton] at hh
      rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact Or.inl ⟨0,by decide⟩
      · exact Or.inl ⟨1,by decide⟩
      · exact Or.inr (Or.inl ⟨0,Or.inl (by decide)⟩)
      · exact Or.inr (Or.inl ⟨0,Or.inr (by decide)⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨0,by decide,by decide⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨0,15,by decide,by decide,by decide⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨0,23,by decide,by decide,by decide⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨0,31,by decide,by decide,by decide⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨0,39,by decide,by decide,by decide⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨0,71,by decide,by decide,by decide⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨0,87,by decide,by decide,by decide⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨0,111,by decide,by decide,by decide⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨0,119,by decide,by decide,by decide⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨0,159,by decide,by decide,by decide⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨0,191,by decide,by decide,by decide⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨0,311,by decide,by decide,by decide⟩)))
end OMA.R_oeis_a296523_R1

