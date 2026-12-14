import OMAReductions.R_arxiv_2607_23004_R1
import Mathlib

/-!
# Nonstarred families of sets with arithmetic-progression intersections

At N = 13, the 7,814 sets with at least four points admit a weighted cover by 756
independent sets. The total weight is 76,892 and every eligible set receives at least 1,000.
Each qualifying family meets each independent set at most once, so it has at most
76 such members. This strengthens the all-large estimate of 79 proposed in PR #164512.

For every N ≥ 6, Erdős–Ko–Rado bounds the two- and three-element layers by C(N,2)
in total. A nonstarred family with more than one member contains no singleton.
These estimates leave the two mixed-family hypotheses stated below.

Mathematical context: Zhanfu Yang, arXiv:2607.23004, Theorem 1.4 and §7.
The integer-weight certificate for thirteen points was constructed for this reduction.
-/

namespace OMA.R_arxiv_2607_23004_R1_H4_R2

namespace FiniteInterval13.Pure
private theorem and_pow (v i : ℕ) :
    v &&& 2^i = if v.testBit i then 2^i else 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hij : i=j
  · subst j
    cases h : v.testBit i <;> simp [h,Nat.testBit_and,Nat.testBit_two_pow]
  · cases h : v.testBit i <;> simp [h,hij,Nat.testBit_and,Nat.testBit_two_pow]

private theorem and_high (v j i : ℕ) (hj : j < 2^i) :
    v &&& (j+2^i) = (v &&& j) + (if v.testBit i then 2^i else 0) := by
  rw [←Nat.or_two_pow_eq_add_of_lt hj,Nat.and_or_distrib_left,and_pow]
  cases h : v.testBit i <;> simp [Nat.or_two_pow_eq_add_of_lt (Nat.and_lt_two_pow v hj)]

theorem lookup_bit (lookup : ℕ → ℕ → ℕ → ℕ)
    (base : ∀ v t, lookup 0 v t = t % 2)
    (next : ∀ d v t, lookup (d+1) v t =
      let b := 2^d
      let lo := lookup d v t % 2^b
      if v.testBit d then lo ||| (lookup d v (t >>> b) <<< b) else lo ||| (lo <<< b))
    (d v t x : ℕ) (hx : x < 2^d) :
    (lookup d v t).testBit x = t.testBit (v &&& x) := by
  induction d generalizing t x with
  | zero =>
    have : x=0 := by simpa using hx
    subst x
    simp only [base, Nat.and_zero]
    exact Nat.testBit_mod_two_pow t 1 0
  | succ d ih =>
    by_cases hlt : x < 2^d
    · cases hb : v.testBit d <;>
        simp [next,hb,hlt,show ¬2^d≤x by omega,ih _ _ hlt]
    · obtain ⟨j,hj,rfl⟩ : ∃ j, j<2^d ∧ x=j+2^d := by
        refine ⟨x-2^d, ?_, by omega⟩
        rw [pow_succ] at hx
        omega
      have hnot : ¬j+2^d<2^d := by omega
      have hge : j+2^d≥2^d := by omega
      rw [and_high _ _ _ hj]
      cases hb : v.testBit d <;>
        simp [next,hb,hnot,hge,hj,ih _ _ hj, Nat.add_comm]

theorem hull_no_edge_with {w t s h x y : Nat} {up : Nat → Nat}
    (hu : ∀ s x, x < 2^w → ((up s).testBit x = true ↔ s &&& x = s))
    (hx : x < 2^w) (hy : y < 2^w)
    (test : (t &&& up s) &&& up h = t &&& up s)
    (sx : (up s).testBit x = true) (sy : (up s).testBit y = true)
    (miss : (up h).testBit x = false) : t.testBit (x &&& y) = false := by
  by_contra! bad
  have hz := Nat.and_lt_two_pow x hy
  have hs : (up s).testBit (x &&& y) = true := (hu _ _ hz).mpr (by
    rw [← Nat.and_assoc,(hu _ _ hx).mp sx,(hu _ _ hy).mp sy])
  have ht := congrArg (fun n : Nat => n.testBit (x &&& y)) test
  simp only [Nat.testBit_and,bad,hs,Bool.true_and] at ht
  have hab := (hu _ _ hz).mp ht
  have hcontain : h &&& x = h := by
    calc
      h &&& x = (h &&& (x &&& y)) &&& x := congrArg (· &&& x) hab.symm
      _ = h &&& (x &&& y) := by simp [Nat.and_left_comm,Nat.and_comm]
      _ = h := hab
  have := (hu _ _ hx).mpr hcontain
  simp_all

private theorem outside_bit (p q x : Nat) :
    (p ^^^ (p &&& q)).testBit x = true ↔ p.testBit x = true ∧ q.testBit x = false := by
  simp only [Nat.testBit_xor,Nat.testBit_and]
  cases p.testBit x <;> cases q.testBit x <;> decide

private theorem bitOr {m n i : Nat} : (m ||| n).testBit i = true ↔
    m.testBit i = true ∨ n.testBit i = true := by simp [Nat.testBit_or]


/-- The recipe records individual vertices and cones above possible intersections.
Each operation removes every possible neighbor of the vertices it contributes. -/
theorem recipeSound {w t : ℕ} (up edge member hull : ℕ → ℕ)
    (hupp : ∀ s x, x < 2^w → ((up s).testBit x = true ↔ s &&& x = s))
    (he : ∀ v y, y < 2^w → (edge v).testBit y = t.testBit (v &&& y))
    (run : List ℕ → ℕ → ℕ) (empty : ∀ p, run [] p = 0)
    (step : ∀ op ops p, run (op::ops) p =
      let u := member op
      if op%2=0 then
        if p.testBit u then
          2^u ||| run ops (p ^^^ (p &&& (2^u ||| edge u)))
        else run ops p
      else
        let lo := up u
        let hi := up (hull op)
        if (t &&& lo) &&& hi = t &&& lo then
          let q := p &&& lo
          (q ^^^ (q &&& hi)) ||| run ops (q &&& hi)
        else 0)
    (ops : List ℕ) (p : ℕ) (hp : ∀ x, p.testBit x = true → x < 2^w) :
    (∀ x, (run ops p).testBit x = true → p.testBit x = true) ∧
      ∀ x y, (run ops p).testBit x = true → (run ops p).testBit y = true →
        x ≠ y → t.testBit (x &&& y) = false := by
  let rowValid (pool m : Nat) : Prop :=
    (∀ x, m.testBit x = true → pool.testBit x = true) ∧
    ∀ x y, m.testBit x = true → m.testBit y = true → x ≠ y → t.testBit (x &&& y) = false
  change rowValid p (run ops p)
  induction ops generalizing p with
  | nil => simp [rowValid,empty]
  | cons op ops ih =>
    let u := member op
    by_cases even : op%2=0
    · by_cases hu : p.testBit u = true
      · let q := p ^^^ (p &&& (2^u ||| edge u))
        have incl {x : Nat} (hx : q.testBit x = true) := (outside_bit _ _ _ |>.mp hx).1
        have nonedge {x : Nat} (hx : q.testBit x = true) : t.testBit (u &&& x) = false := by
          have hn := (outside_bit _ _ _ |>.mp hx).2
          rw [←he _ _ (hp x (incl hx))]
          exact (Bool.or_eq_false_iff.mp (by simpa only [Nat.testBit_or] using hn)).2
        have tail := ih q (fun x hx => hp x (incl hx))
        simp only [step,if_pos even,show member op=u from rfl,hu,if_true]
        change rowValid p (2^u ||| run ops q)
        constructor
        · intro x hx
          simp only [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq] at hx
          rcases hx with rfl | hx
          · exact hu
          · exact incl (tail.1 _ hx)
        · intro x y hx hy hne
          simp only [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq] at hx hy
          rcases hx with rfl | hx <;> rcases hy with rfl | hy
          · exact (hne rfl).elim
          · exact nonedge (tail.1 _ hy)
          · simpa [Nat.and_comm] using nonedge (tail.1 _ hx)
          · exact tail.2 _ _ hx hy hne
      · simpa [step,even,show member op=u from rfl,hu] using ih p hp
    · let low := up u
      let high := up (hull op)
      let q := p &&& low
      by_cases test : (t &&& low) &&& high = t &&& low
      · have inside {x : Nat} (hx : (q &&& high).testBit x = true) :
            p.testBit x = true ∧ low.testBit x = true := by
          have ht : (p.testBit x = true ∧ low.testBit x = true) ∧ high.testBit x = true := by
            simpa only [q,Nat.testBit_and,Bool.and_eq_true] using hx
          exact ht.1
        have chosen {x : Nat} (hx : ((q ^^^ (q &&& high))).testBit x = true) :
            (p.testBit x = true ∧ low.testBit x = true) ∧ high.testBit x = false := by
          simpa only [q,Nat.testBit_and,Bool.and_eq_true] using (outside_bit _ _ _).mp hx
        have tail := ih (q &&& high) (fun x hx => hp _ (inside hx).1)
        simp only [step,if_neg even,show member op=u from rfl,show up u=low from rfl,
          show up (hull op)=high from rfl,if_pos test]
        change rowValid p ((q ^^^ (q &&& high)) ||| run ops (q &&& high))
        constructor
        · intro x hx
          rcases bitOr.mp hx with hx | hx
          · exact (chosen hx).1.1
          · exact (inside (tail.1 _ hx)).1
        · intro x y hx hy hne
          have both {z : Nat} (hz : ((q ^^^ (q &&& high)) ||| run ops (q &&& high)).testBit z = true) :
              p.testBit z = true ∧ low.testBit z = true := by
            rcases bitOr.mp hz with hz | hz
            · exact (chosen hz).1
            · exact inside (tail.1 _ hz)
          have sx := both hx
          have sy := both hy
          rcases bitOr.mp hx with bx | tx
          · exact hull_no_edge_with hupp (hp _ sx.1) (hp _ sy.1) test sx.2 sy.2 (chosen bx).2
          rcases bitOr.mp hy with by' | ty
          · simpa [Nat.and_comm] using hull_no_edge_with hupp (hp _ sy.1) (hp _ sx.1) test sy.2 sx.2 (chosen by').2
          · exact tail.2 _ _ tx ty hne
      · simp only [step,if_neg even,show member op=u from rfl,show up u=low from rfl,
          show up (hull op)=high from rfl,if_neg test]
        simp [rowValid]


end FiniteInterval13.Pure

namespace FiniteInterval13.Pure
open Finset OMA.S_arxiv_2607_23004

private theorem setMaskBit (s : Finset ℕ) (i : ℕ) :
    (equivBitIndices.symm s).testBit i = true ↔ i ∈ s := by
  rw [← Nat.mem_bitIndices, ← List.mem_toFinset]
  exact Iff.of_eq (congrArg (i ∈ ·) (equivBitIndices.apply_symm_apply s))

private theorem setMaskInter (s t : Finset ℕ) :
    equivBitIndices.symm (s ∩ t) = equivBitIndices.symm s &&& equivBitIndices.symm t := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  simp only [Nat.testBit_and,Bool.and_eq_true,setMaskBit,mem_inter]

private theorem setMaskSmall {s : Finset ℕ} {n : ℕ} (hs : s ⊆ Icc 1 n) :
    equivBitIndices.symm s < 2^(n+1) := by
  change (∑ x ∈ s, 2^x) < _
  have h : s ⊆ range (n+1) := fun i hi => mem_range.mpr (by have := (mem_Icc.mp (hs hi)).2; omega)
  have sum := sum_le_sum_of_subset_of_nonneg (f := fun x : ℕ => (2:ℕ)^x) h (by simp)
  have geom : ∀ k : ℕ, (∑ x ∈ range k, 2^x)+1=2^k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ,pow_succ]; omega
  have := geom (n+1)
  omega

/-- Checking the possible starting terms, differences, and lengths covers every progression. -/
theorem liftAP {n t : ℕ} (hn : 1 ≤ n)
    (check : ∀ a d k : Fin (n+1), 0<a.val ∧ 0<d.val ∧ 0<k.val ∧
      a.val+(k.val-1)*d.val ≤ n →
      t.testBit (equivBitIndices.symm ((range k.val).image (fun i => a.val+i*d.val)) / 2) = true)
    {S : Finset ℕ} (hs : S ⊆ Icc 1 n) (ap : IsAP S) :
    t.testBit (equivBitIndices.symm S/2) = true := by
  obtain ⟨a,d,k,hk,hd,rfl⟩ := ap
  have first : 1≤a ∧ a≤n := mem_Icc.mp (hs (mem_image.mpr ⟨0,mem_range.mpr hk,by simp⟩))
  have last := (mem_Icc.mp (hs (mem_image.mpr ⟨k-1,mem_range.mpr (by omega),rfl⟩))).2
  by_cases hk1 : k=1
  · subst k
    have tested := check ⟨a,by omega⟩ ⟨1,by omega⟩ ⟨1,by omega⟩
    simpa using tested ⟨first.1,Nat.zero_lt_one,Nat.zero_lt_one,by simpa using first.2⟩
  · have hd' : d ≤ (k-1)*d := Nat.le_mul_of_pos_left d (by omega)
    have hk' : k-1 ≤ (k-1)*d := Nat.le_mul_of_pos_right _ hd
    exact check ⟨a,by omega⟩ ⟨d,by omega⟩ ⟨k,by omega⟩ ⟨first.1,hd,hk,last⟩

/-- Encode members of an interval family as binary words and apply the clique bound. -/
theorem liftBound {n m k t pool : ℕ}
    (hAP : ∀ S : Finset ℕ, S ⊆ Icc 1 n → IsAP S → t.testBit (equivBitIndices.symm S/2) = true)
    (contains : (List.range (2^n)).all (fun x =>
      !(decide (m ≤ (2*x).bitIndices.length)) || pool.testBit x) = true)
    (bounded : ∀ V : Finset ℕ, (∀ x ∈ V, x<2^n ∧ pool.testBit x = true) →
      (∀ x ∈ V, ∀ y ∈ V, x ≠ y → t.testBit (x &&& y) = true) → V.card ≤ k)
    (F : Finset (Finset ℕ)) (hf : IsArithInterFamily n F) (hsizes : ∀ S ∈ F, m ≤ S.card) :
    F.card ≤ k := by
  classical
  let code := fun s : Finset ℕ => equivBitIndices.symm s / 2
  have sub {s} (hs : s ∈ F) : s ⊆ Icc 1 n := mem_powerset.mp (hf.1 hs)
  have small {s} (hs : s ∈ F) : code s < 2^n := by
    have h := setMaskSmall (sub hs)
    rw [pow_succ] at h
    dsimp [code]
    omega
  have twice {s} (hs : s ∈ F) : 2*code s = equivBitIndices.symm s := by
    have z : (equivBitIndices.symm s).testBit 0 = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      have := (mem_Icc.mp (sub hs ((setMaskBit _ _).mp h))).1
      omega
    have hm : equivBitIndices.symm s%2=0 := by simpa [Nat.testBit_zero,Bool.decide_eq_false] using z
    dsimp [code]
    omega
  have result := bounded (F.image code) (by
    intro x hx
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hx
    have card : (equivBitIndices.symm s).bitIndices.length = s.card := by
      calc
        _ = (equivBitIndices.symm s).bitIndices.toFinset.card :=
          (List.toFinset_card_of_nodup Nat.bitIndices_nodup).symm
        _ = s.card := congrArg Finset.card (equivBitIndices.apply_symm_apply s)
    have check := List.all_eq_true.mp contains (code s) (List.mem_range.mpr (small hs))
    rw [twice hs,card] at check
    exact ⟨small hs,by simpa [hsizes s hs] using check⟩) (by
    intro x hx y hy hxy
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hy
    have intersect := hAP (s∩u) (inter_subset_left.trans (sub hs))
      (hf.2 s hs u hu (fun h => hxy (congrArg code h)))
    have hmul : 2*(code s &&& code u) = equivBitIndices.symm (s∩u) := by
      rw [setMaskInter, ←twice hs, ←twice hu]
      simpa [Nat.shiftLeft_eq,Nat.mul_comm] using
        (Nat.shiftLeft_and_distrib (a:=code s) (b:=code u) (i:=1))
    rwa [←hmul,Nat.mul_div_cancel_left _ (by decide)] at intersect)
  rwa [card_image_of_injOn (by
    intro a ha b hb eq
    apply equivBitIndices.symm.injective
    rw [←twice ha,←twice hb,eq])] at result

end FiniteInterval13.Pure

namespace FamilyFolded

/-- A weighted list of masks bounds a family that meets each mask at most once. -/
theorem weightedMaskBound (V : Finset ℕ) (rows : List (ℕ × ℕ)) (d k : ℕ)
    (hrow : ∀ r ∈ rows, (V.filter (fun v => r.2.testBit v)).card ≤ 1)
    (hcover : ∀ v ∈ V, d ≤ (rows.map (fun r => if r.2.testBit v then r.1 else 0)).sum)
    (hd : 0 < d) (htotal : (rows.map Prod.fst).sum < (k+1)*d) : V.card ≤ k := by
  classical
  have count (rs : List (ℕ × ℕ))
      (hs : ∀ r ∈ rs, (V.filter (fun v => r.2.testBit v)).card ≤ 1) :
      (∑ v ∈ V, (rs.map (fun r => if r.2.testBit v then r.1 else 0)).sum)
        ≤ (rs.map Prod.fst).sum := by
    induction rs with
    | nil => simp
    | cons r rs ih =>
      have once : (∑ v ∈ V, if r.2.testBit v then r.1 else 0) ≤ r.1 := by
        rw [← Finset.sum_filter]
        simpa using Nat.mul_le_mul_right r.1 (hs r (by simp))
      simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
      exact Nat.add_le_add once (ih (fun s h => hs s (List.mem_cons_of_mem _ h)))
  have lower : V.card*d ≤ (rows.map Prod.fst).sum := by
    calc
      _ = ∑ _v ∈ V, d := by simp
      _ ≤ _ := (Finset.sum_le_sum hcover).trans (count rows hrow)
  by_contra! h
  have upper := Nat.mul_le_mul_right d (show k+1 ≤ V.card by omega)
  omega

end FamilyFolded

namespace FamilyFolded

/-- The bitplane threshold test certifies the total covering weight at every pool vertex. -/
theorem weightedPlanesCover (rows : List (ℕ × ℕ)) (pool d : ℕ) :
    let carry (xs : List ℕ) (c : ℕ) := List.rec (motive := fun _ => ℕ → List ℕ)
      (fun z => if z = 0 then [] else [z])
      (fun x tail go z => if z = 0 then x :: tail else (x ^^^ z) :: go (x &&& z)) xs c
    let add (fuel m w : ℕ) (xs : List ℕ) := Nat.rec (motive := fun _ => ℕ → List ℕ → List ℕ)
      (fun _ ys => ys) (fun _ go weight ys => if weight = 0 then ys else
        let b := if weight % 2 = 1 then carry ys m else ys
        b.headD 0 :: go (weight / 2) b.tail) fuel w xs
    let planes (rs : List (ℕ × ℕ)) := rs.foldr (fun r ys => add r.1 r.2 r.1 ys) []
    let threshold (xs : List ℕ) (b state : ℕ) := xs.foldr
      (fun x go t s => go (t/2) (if t%2=1 then x &&& s else x ||| s))
      (fun t s => if t=0 then s else 0) b state
    threshold (planes rows) d pool &&& pool = pool →
      ∀ v, pool.testBit v = true →
        d ≤ (rows.map (fun r => if r.2.testBit v then r.1 else 0)).sum := by
  intro carry add planes threshold h v hv
  let value (xs : List ℕ) (j : ℕ) :=
    xs.foldr (fun x n => (x.testBit j).toNat + 2*n) 0
  have carryVal (xs : List ℕ) (c j : ℕ) :
      value (carry xs c) j = value xs j + (c.testBit j).toNat := by
    induction xs generalizing c with
    | nil => by_cases hz : c=0 <;> simp [carry,value,hz]
    | cons x tail ih =>
      by_cases hz : c=0
      · simp [carry,value,hz]
      · change value (if c=0 then x::tail else (x ^^^ c)::carry tail (x &&& c)) j = _
        rw [if_neg hz]
        change ((x ^^^ c).testBit j).toNat + 2*value (carry tail (x &&& c)) j =
          (x.testBit j).toNat + 2*value tail j + (c.testBit j).toNat
        rw [ih,Nat.testBit_xor,Nat.testBit_and]
        cases x.testBit j <;> cases c.testBit j <;> simp <;> omega
  have headVal (xs : List ℕ) (j : ℕ) :
      value xs j = ((xs.headD 0).testBit j).toNat + 2*value xs.tail j := by
    cases xs <;> simp [value]
  have addVal (fuel m w : ℕ) (xs : List ℕ) (j : ℕ) (hw : w < 2^fuel) :
      value (add fuel m w xs) j = value xs j + w*(m.testBit j).toNat := by
    induction fuel generalizing w xs with
    | zero =>
      have hz : w=0 := by simpa using hw
      simp [add,hz]
    | succ fuel ih =>
      by_cases hz : w=0
      · subst w
        change value xs j = value xs j + 0 * (m.testBit j).toNat
        simp
      have half : w/2 < 2^fuel := by rw [pow_succ] at hw; omega
      let b := if w%2=1 then carry xs m else xs
      change value (if w=0 then xs else b.headD 0 :: add fuel m (w/2) b.tail) j = _
      rw [if_neg hz]
      change ((b.headD 0).testBit j).toNat + 2*value (add fuel m (w/2) b.tail) j = _
      rw [ih _ _ half]
      have hb : value b j = value xs j + (w%2)*(m.testBit j).toNat := by
        change value (if w%2=1 then carry xs m else xs) j = _
        by_cases hodd : w%2=1
        · rw [if_pos hodd,hodd,Nat.one_mul]
          exact carryVal _ _ _
        · have he : w%2=0 := by omega
          rw [if_neg hodd,he,Nat.zero_mul,Nat.add_zero]
      have hb' := headVal b j
      cases hm : m.testBit j <;> simp [hm] at hb hb' ⊢ <;> omega
  have planesVal (rs : List (ℕ × ℕ)) :
      value (planes rs) v = (rs.map (fun r => if r.2.testBit v then r.1 else 0)).sum := by
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      change value (add r.1 r.2 r.1 (planes rs)) v = _
      rw [addVal _ _ _ _ _ (show r.1 < 2^r.1 from Nat.lt_two_pow_self),ih]
      cases hr : r.2.testBit v <;> simp [hr,Nat.add_comm]
  have compare (xs : List ℕ) (b state : ℕ) :
      (threshold xs b state).testBit v = true ↔
        b < value xs v ∨ (b = value xs v ∧ state.testBit v = true) := by
    induction xs generalizing b state with
    | nil => by_cases hz : b=0 <;> simp [threshold,value,hz]
    | cons x xs ih =>
      change (threshold xs (b/2) (if b%2=1 then x &&& state else x ||| state)).testBit v = true ↔
        b < (x.testBit v).toNat + 2*value xs v ∨
        (b = (x.testBit v).toNat + 2*value xs v ∧ state.testBit v = true)
      rw [ih]
      by_cases hd : b%2=1 <;> cases hx : x.testBit v <;> cases hs : state.testBit v <;>
        simp [hd,Nat.testBit_and,Nat.testBit_or,hx,hs] <;> omega
  have hb := congrArg (fun z : ℕ => z.testBit v) h
  have hc : (threshold (planes rows) d pool).testBit v = true := by
    simpa [Nat.testBit_and,hv] using hb
  rw [compare,planesVal] at hc
  omega

end FamilyFolded

namespace FiniteInterval13

open Finset OMA.S_arxiv_2607_23004

private theorem meet {n : ℕ} {F : Finset (Finset ℕ)} (hf : IsArithInterFamily n F)
    {S T : Finset ℕ} (hs : S ∈ F) (ht : T ∈ F) (hne : S ≠ T) :
    ∃ a, a ∈ S ∧ a ∈ T := by
  obtain ⟨a,d,k,hk,_,h⟩ := hf.2 S hs T ht hne
  have ha : a ∈ S ∩ T := by
    rw [h]
    exact mem_image.mpr ⟨0,mem_range.mpr hk,by simp⟩
  exact ⟨a,mem_inter.mp ha⟩

private theorem layerBound {n r : ℕ} (hn : 0 < n) (hr : 0 < r) (half : r ≤ n/2)
    (F : Finset (Finset ℕ)) (hf : IsArithInterFamily n F) :
    (F.filter (fun S => S.card = r)).card ≤ (n-1).choose (r-1) := by
  classical
  let A := F.filter (fun S => S.card = r)
  let code (a : ℕ) : Fin n := ⟨(a-1)%n,Nat.mod_lt _ hn⟩
  let back (x : Fin n) : ℕ := x.val+1
  let G := A.image (fun S => S.image code)
  have inv {S : Finset ℕ} (hS : S ∈ A) {a : ℕ} (ha : a ∈ S) : back (code a) = a := by
    have sub := mem_powerset.mp (hf.1 (mem_filter.mp hS).1)
    obtain ⟨lo,hi⟩ := mem_Icc.mp (sub ha)
    change (a-1)%n+1=a
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have inj {S : Finset ℕ} (hS : S ∈ A) : Set.InjOn code (S : Set ℕ) := by
    intro a ha b hb h
    simpa [inv hS ha,inv hS hb] using congrArg back h
  have undo {S : Finset ℕ} (hS : S ∈ A) : (S.image code).image back = S := by
    ext a
    constructor
    · intro ha
      obtain ⟨v,hv,rfl⟩ := mem_image.mp ha
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hv
      rwa [inv hS hb]
    · intro ha
      exact mem_image.mpr ⟨code a,mem_image_of_mem _ ha,inv hS ha⟩
  have sizeG : G.card = A.card := by
    apply card_image_of_injOn
    intro S hS T hT h
    exact (undo hS).symm.trans ((congrArg (fun X : Finset (Fin n) => X.image back) h).trans (undo hT))
  have hG : (G : Set (Finset (Fin n))).Intersecting := by
    intro U hU V hV hdis
    obtain ⟨S,hS,rfl⟩ := mem_image.mp hU
    obtain ⟨T,hT,rfl⟩ := mem_image.mp hV
    have pair : ∃ a, a ∈ S ∧ a ∈ T := by
      by_cases eq : S=T
      · subst T
        obtain ⟨a,ha⟩ := card_pos.mp (by rw [(mem_filter.mp hS).2]; exact hr)
        exact ⟨a,ha,ha⟩
      · exact meet hf (mem_filter.mp hS).1 (mem_filter.mp hT).1 eq
    obtain ⟨a,hs,ht⟩ := pair
    exact disjoint_left.mp hdis (mem_image_of_mem code hs) (mem_image_of_mem code ht)
  have hsized : (G : Set (Finset (Fin n))).Sized r := by
    intro U hU
    obtain ⟨S,hS,rfl⟩ := mem_image.mp hU
    rw [card_image_of_injOn (inj hS)]
    exact (mem_filter.mp hS).2
  rw [←show G.card = (F.filter (fun S => S.card=r)).card from sizeG]
  exact erdos_ko_rado hG hsized half

/-- A counterexample with no common point needs more than one plus its linear margin
of members of cardinality at least four. -/
theorem fewLarge {n : ℕ} (hn : 6 ≤ n) (F : Finset (Finset ℕ)) (hf : IsArithInterFamily n F)
    (nostar : ¬ ∃ a, ∀ S ∈ F, a ∈ S)
    (few : (F.filter (fun S => 4 ≤ S.card)).card ≤ 1 + (n-1)/4) :
    F.card ≤ n.choose 2 + 1 + (n-1)/4 := by
  classical
  by_cases hempty : ∅ ∈ F
  · have only : F ⊆ {∅} := by
      intro S hs
      by_contra! h
      have hne : S ≠ ∅ := fun e => h (by simp [e])
      obtain ⟨a,_,ha⟩ := meet hf hs hempty hne
      simp at ha
    have h := card_le_card only
    simp at h
    omega
  have lower {S} (hS : S ∈ F) : 2 ≤ S.card := by
    by_contra! bad
    have h0 : S.card ≠ 0 := fun h => hempty (card_eq_zero.mp h ▸ hS)
    obtain ⟨a,eq⟩ := card_eq_one.mp (show S.card=1 by omega)
    apply nostar
    refine ⟨a,fun T hT => ?_⟩
    by_cases h : S=T
    · simp [←h,eq]
    · obtain ⟨b,hb,hbT⟩ := meet hf hS hT h
      simpa [show b=a by simpa [eq] using hb] using hbT
  let pairs := F.filter (fun S => S.card=2)
  let triples := F.filter (fun S => S.card=3)
  let big := F.filter (fun S => 4≤S.card)
  have cover : F ⊆ pairs ∪ triples ∪ big := by
    intro S hs
    have := lower hs
    simp only [pairs,triples,big,mem_union,mem_filter,hs,true_and]
    omega
  have hcard := (card_le_card cover).trans (card_union_le _ _)
  have hboth := card_union_le pairs triples
  have hp : pairs.card ≤ (n-1).choose 1 := layerBound (by omega) (by decide) (by omega) F hf
  have ht : triples.card ≤ (n-1).choose 2 := layerBound (by omega) (by decide) (by omega) F hf
  have hb : big.card ≤ 1+(n-1)/4 := few
  have identity : n.choose 2 = (n-1).choose 1 + (n-1).choose 2 := by
    simpa only [show (n-1).succ=n by omega] using Nat.choose_succ_succ (n-1) 1
  omega

end FiniteInterval13

namespace FiniteInterval13.Pure
open Finset OMA.S_arxiv_2607_23004
set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
/-- The verified weighted bound for thirteen-point families with member size at least 4. -/
theorem pureBound4 (F : Finset (Finset ℕ)) (hf : IsArithInterFamily 13 F)
    (sizes : ∀ S ∈ F, 4 ≤ S.card) : F.card ≤ 76 := by
  let t : ℕ := 0xd101000100000001000000000000000100000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000310001000000000000000100000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000301000000000000000100000000000000000000000000000000000000000000000000000000000300010000000000000000000000000000001100000000000000030000000100010117d1010001000000010000000000000001000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000501000000010000000000000000000000000000000100000000000000000000000000000000000000000000000000000011000000010000000000000000000000000000010100000000000000050000000100010117d101000100000001000000000000000100000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000031000100000000000000010000000000000000000000000005000100000000000000110000000300010117d1010001000000010000000000000001000000000000000000000000000000010000000000000000000005010000000100000000000003010000000500010117d101000100000001000000000000000100000000003100010000001100030117d1010001000000010000050100050117d101000100310317d1010517d137d7fe
  let pool : ℕ := 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffefffffffefffefee8fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffefffffffefffefee8fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffefffffffefffefee8fffffffffffffffffffffffffffffffefffffffffffffffefffffffefffefee8fffffffffffffffefffffffefffefee8fffffffefffefee8fffefee8fee8e880fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffefffffffefffefee8fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffefffffffefffefee8fffffffffffffffffffffffffffffffefffffffffffffffefffffffefffefee8fffffffffffffffefffffffefffefee8fffffffefffefee8fffefee8fee8e880fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffefffffffefffefee8fffffffffffffffffffffffffffffffefffffffffffffffefffffffefffefee8fffffffffffffffefffffffefffefee8fffffffefffefee8fffefee8fee8e880fffffffffffffffffffffffffffffffefffffffffffffffefffffffefffefee8fffffffffffffffefffffffefffefee8fffffffefffefee8fffefee8fee8e880fffffffffffffffefffffffefffefee8fffffffefffefee8fffefee8fee8e880fffffffefffefee8fffefee8fee8e880fffefee8fee8e880fee8e880e8808000
  let recipes : List (ℕ × List ℕ) := [
    (28, [4680,8484,10500,10528,10276,10532,1170,67097611]),
    (178, [6720,7680,14848,14912,245787,30]),
    (14, [5440,5696,7232,7744,245787,62]),
    (175, [5696,5888,7680,5952,1392779,170]),
    (20, [30,58,154,186,44569665,5440]),
    (124, [340,356,1348,1380,89139329,10880]),
    (85, [60,116,308,372,125840385,15360]),
    (172, [46,60,300,302,125840385,15360]),
    (106, [4432,4928,5440,4944,1392779,170]),
    (26, [154,170,8330,8346,44569665,5440]),
    (29, [13314,13440,15360,13442,983129,120]),
    (66, [92,120,4184,4188,4204,89137793,10880]),
    (19, [11392,11776,15360,11904,366,11630,11758,12142,12270,983129,120]),
    (54, [60,116,308,372,14006,14070,14262,14326,62921217,7680]),
    (8, [1108,1112,1360,1116,1308,15606,15610,15614,15806,22284833,2720]),
    (21, [92,120,344,348,364,14046,14298,14302,14318,62921217,7680]),
    (39, [1360,5392,5200,89137793,10880]),
    (10, [8738,10274,10754,11142225,1360]),
    (19, [340,788,836,125842433,15360]),
    (112, [8738,12322,12802,11142225,1360]),
    (3, [30,278,282,62921217,7680]),
    (76, [11272,13320,15360,1966289,240]),
    (30, [11520,13568,15360,5571113,680]),
    (67, [8230,8710,8738,11142417,1360]),
    (7, [340,1300,1348,89137793,10880]),
    (9, [92,108,120,89137793,10880]),
    (3, [8242,8722,8738,6604,14846,15326,44569665,5440]),
    (40, [5188,5440,7232,7236,1392803,170]),
    (78, [11272,11776,15360,11784,3932513,496]),
    (21, [11272,11776,15360,11784,1966289,240]),
    (27, [4200,4648,4680,11542,15742,16190,76685457,9360]),
    (13, [2340,10276,10500,5834,16110,16334,9585683,1170]),
    (34, [340,1348,2372,3396,1392803,170]),
    (150, [2092,2316,2340,15998,16222,76685457,9360]),
    (195, [2086,2310,2340,15614,15838,38343177,4680]),
    (28, [2340,2596,2820,15998,16222,9585795,1170]),
    (128, [4200,4648,4680,15742,16190,9585795,1170]),
    (23, [120,216,232,15326,15342,31460609,3840]),
    (91, [4880,5648,5888,7936,5904,6928,1392779,170]),
    (124, [1076,1108,1136,1364,1140,1332,89139329,10880]),
    (40, [58,62,2074,2098,2102,2106,15730049,1920]),
    (2, [6672,12816,14848,15872,13840,14864,3932577,480]),
    (24, [78,90,92,124,94,110,15730305,1920]),
    (99, [46,62,550,556,558,566,125842433,15360]),
    (121, [10784,10912,14368,6688,14496,14880,1370,8058,12154,15738,15866,16250,245783,30]),
    (66, [5392,5456,9488,13328,13392,13584,2606,7998,12094,15934,15998,16190,22284449,2720]),
    (159, [284,340,4372,4380,11710,15798,15806,22284833,2720]),
    (33, [526,554,556,682,558,654,11600,12126,12154,12156,12158,12254,125842433,15360]),
    (39, [464,496,720,912,944,976,11278,11742,11998,12190,12222,12254,125842433,15360]),
    (121, [1304,1360,5392,5400,11702,11710,15614,15798,15806,22284833,2720]),
    (24, [2944,3840,11008,11136,7022,7150,15214,15342,15854,983129,120]),
    (9, [4424,4680,6216,6472,13438,13694,15486,15742,16190,9585795,1170]),
    (208, [3344,5392,5456,7184,7248,7440,12190,14238,16030,16094,16286,5571113,680]),
    (64, [232,248,8296,8392,8408,8424,7150,15214,15310,15326,15342,31460609,3840]),
    (50, [674,682,1186,1666,1674,1698,15334,15846,16326,16334,16358,2785557,340]),
    (89, [116,124,180,228,236,244,15222,15286,15334,15342,15350,31460609,3840]),
    (16, [306,354,368,496,370,434,14142,14190,14204,14206,14270,62921217,7680]),
    (49, [58,62,4122,4146,4150,4154,11770,15834,15858,15862,15866,31460097,3840]),
    (113, [12864,13824,14848,15872,13888,14912,245787,30]),
    (134, [30,150,278,406,130036225,15872]),
    (92, [142,170,8330,8334,65016577,7936]),
    (67, [1106,1108,1360,1110,1302,89401377,10912]),
    (56, [106,120,232,218,234,130033153,15872]),
    (21, [3330,6402,7424,7936,6914,7426,92,124,8268,8280,220,8284,8300,8396,8408,8412,8428,33491273]),
    (12, [3968,6528,6912,7424,7040,7552,116,124,8244,8292,118,8246,8294,8300,8302,8308,8310,67082533]),
    (283, [4680,6216,6664,76702723,9362]),
    (18, [284,340,332,130033153,15872]),
    (133, [8738,12322,12802,11174933,1364]),
    (73, [340,4372,4420,89399457,10912]),
    (78, [180,212,240,65018113,7936]),
    (31, [11280,13328,15360,8127073,992]),
    (121, [2092,2316,2340,76701715,9362]),
    (15, [8840,10376,10880,11175173,1364]),
    (6, [11328,13376,15360,5587587,682]),
    (63, [30,86,90,130033153,15872]),
    (34, [30,2070,2074,16254145,1984]),
    (69, [2148,2340,2372,76701715,9362]),
    (39, [8738,10274,10754,11174933,1364]),
    (114, [46,54,60,65016577,7936]),
    (51, [30,278,282,130036225,15872]),
    (53, [2148,2340,2372,76702723,9362]),
    (29, [2340,2596,2820,76701715,9362]),
    (32, [4680,6216,6664,76701715,9362]),
    (33, [11272,11776,15360,11784,4063537,496]),
    (37, [116,124,180,228,236,244,65018113,7936]),
    (36, [7424,7936,11520,14592,15104,15616,507955,62]),
    (159, [78,90,92,124,94,110,32509057,3968]),
    (74, [46,62,4134,4140,4142,4150,32508289,3968]),
    (22, [6672,6720,7680,14848,6736,14864,14912,14928,270,298,300,302,398,426,428,430,67050249]),
    (6, [60,116,108,130033153,133185153,16256]),
    (73, [5640,9736,13320,15872,11784,12808,13824,13832,14856,1966289,240]),
    (148, [5648,9744,12816,13328,15872,11792,13824,13840,14864,3932577,480]),
    (29, [5634,9730,12802,13314,15872,11778,13824,13826,14850,3932513,480]),
    (48, [11268,13316,15360,8127073,8324073,1016]),
    (24, [3360,3392,3840,3424,2080903,33541631]),
    (146, [120,344,600,856,15366,15454,15710,15966,16222,134193285]),
    (120, [8770,10306,10816,10818,491565,60]),
    (54, [8338,8340,8214,8342,31460609,3840]),
    (6, [5384,12552,13320,13576,1966257,240]),
    (66, [184,2200,2224,2232,44569665,5440]),
    (182, [6210,12354,14338,14402,15730305,1920]),
    (4, [6408,12552,14344,14600,1966257,240]),
    (70, [46,8230,8236,8238,11142417,1360]),
    (95, [270,8454,8460,8462,1966257,240]),
    (171, [6658,12802,14848,14850,11142225,1360]),
    (14, [3344,6416,7424,7440,71589923,8738]),
    (99, [1038,1094,1098,1102,22284833,2720]),
    (21, [3344,6416,7424,7440,1392803,170]),
    (133, [3360,5408,7200,7456,245783,30]),
    (70, [540,588,596,604,125842433,15360]),
    (27, [92,1100,1112,1116,71590403,8738]),
    (15, [4230,8326,12294,12422,983145,120]),
    (50, [298,8458,8482,8490,62921217,7680]),
    (29, [2062,2122,2124,2126,15730305,1920]),
    (37, [2824,8968,11008,11016,1966289,240]),
    (51, [2062,2122,2124,2126,15730049,1920]),
    (16, [6688,12832,14848,14880,1438,8126,14270,16286,16318,2785605,340]),
    (10, [6432,12576,14368,14624,1742,8174,14318,16110,16366,9585683,1170]),
    (2, [6688,10784,14368,14880,1486,8174,12270,15854,16366,9585683,1170]),
    (24, [4674,6210,6658,6722,8636,13310,14846,15294,15358,76686353,9360]),
    (7, [3204,6276,7172,7300,9050,12254,15326,16222,16350,71589923,8738]),
    (8, [12294,12418,12420,12422,3704,15998,16122,16124,16126,11142417,1360]),
    (12, [4236,6156,6280,6284,9586,13822,15742,15866,15870,71590403,8738]),
    (45, [12384,12832,12864,12896,3470,15854,16302,16334,16366,9585683,1170]),
    (38, [2188,6156,6276,6284,9586,11774,15742,15862,15870,71590403,8738]),
    (28, [4704,8800,12384,12896,3470,8174,12270,15854,16366,9585683,1170]),
    (104, [90,106,120,66065025,16256]),
    (5, [154,184,2200,186,2202,2232,2234,7865153,8324057,1016]),
    (62, [60,4140,4148,33032513,4032]),
    (50, [60,8236,8244,33033281,8128]),
    (20, [8386,10306,12354,10434,12482,14402,14530,491565,60]),
    (71, [3208,3712,11392,3720,11400,11904,11912,3932513,33295841,4064]),
    (58, [3360,3392,3840,3424,15646,15678,15710,15742,67096707]),
    (185, [116,1076,1124,1140,4212,5172,5220,5236,4129161,508]),
    (60, [4420,5188,5440,10906,15326,16094,89464873,10922]),
    (63, [13314,15360,11266,988,12254,14302,2064549,508]),
    (37, [2200,3096,3216,3224,15326,16222,16342,16350,71589923,8738]),
    (48, [2824,10504,11008,11016,8062,15742,16246,16254,9585795,1170]),
    (31, [2070,2130,2132,2134,16190,16250,16252,16254,5571209,680]),
    (2, [4432,5440,5200,14846,15614,22366723,10922]),
    (13, [340,1348,1300,16190,16238,89464969,10922]),
    (73, [46,60,54,15342,15350,132130049,16256]),
    (7, [1554,8722,9362,9730,9744,8850,9234,9746,9858,7806,14974,15102,15486,15982,15996,15998,16110,19171589,2340]),
    (10, [1074,9250,9264,9362,8242,8370,9234,9266,9378,7998,15166,15294,16158,16174,16188,16190,16302,38342729,4680]),
    (23, [46,62,54,8230,8238,8246,65016577,8064]),
    (17, [658,674,1666,690,1682,1698,1714,7118,7134,8142,8158,89466889,10922]),
    (9, [1360,5392,5200,10922,10918,16118,16310,134193165]),
    (31, [142,652,4236,654,4238,4748,4750,4063537,508]),
    (18, [2062,2074,2122,2078,2126,2138,2142,89137793,89467529,10922]),
    (28, [9360,9488,8592,1032267,134209919]),
    (149, [8864,9088,9856,10880,9120,9888,10112,10144,4110,4118,4122,4124,4126,4174,4182,4186,4188,4190,133182081]),
    (101, [9360,12432,13328,22366243,134216379]),
    (7, [9360,12432,13328,1032267,134213759]),
    (26, [1050,1162,1170,89401377,134213291]),
    (18, [1106,1170,1218,132131073,134217539]),
    (46, [8592,9360,9488,8372803,134210559]),
    (44, [1170,5138,5250,133964065,134217699]),
    (6, [1074,1170,1186,6988,8062,8174,89466889,134213291]),
    (13, [8368,9264,9360,6926,15294,16190,67096643]),
    (49, [1136,1328,1360,10894,12030,12222,134197253]),
    (9, [9360,12432,13328,2924,15356,16252,22366219,134216379]),
    (41, [9360,12432,13328,2894,15326,16222,4178211,134214143]),
    (49, [5760,6784,7680,8318,14078,15102,134193413]),
    (71, [1170,5138,5250,10860,15998,16110,134193413]),
    (35, [8482,8738,8962,7260,15742,16222,33523845]),
    (152, [58,538,562,570,2064581,254]),
    (248, [9760,11296,11776,11808,66064769,16256]),
    (220, [848,1616,1856,1872,66066561,8128]),
    (103, [1170,1298,1410,15742,15854,133702209,134217667]),
    (64, [2272,2720,2656,15614,15998,67047689]),
    (2, [1170,1554,1666,15998,16110,134193413]),
    (37, [60,172,180,16302,16310,67096643]),
    (68, [736,2656,2752,2784,4129049,1016]),
    (78, [6178,10274,12322,14338,14370,7865153,960]),
    (25, [6162,10258,12306,14338,14354,3932577,480]),
    (2, [10756,12804,14340,6660,14852,1966289,240]),
    (227, [7172,11268,13316,14340,15364,5571113,680]),
    (8, [2062,2070,2076,2074,2078,7865025,1984]),
    (174, [7184,11280,13328,14352,15376,7865025,960]),
    (24, [8206,8214,8218,8220,8222,44569665,5440]),
    (12, [8206,8214,8218,8220,8222,31460609,7936]),
    (18, [6658,10754,12802,14338,14850,2785605,1364]),
    (125, [5250,12418,13314,13440,13442,491573,60]),
    (182, [3336,5384,7176,6408,7432,71590403,8738]),
    (21, [106,4170,4194,4200,4202,15730305,3968]),
    (135, [4110,12294,12298,12300,12302,1966289,240]),
    (21, [8206,9222,9226,9228,9230,3932577,496]),
    (3, [1052,3084,3092,3096,3100,7865025,992]),
    (82, [1796,2820,3332,3588,3844,1966257,240]),
    (148, [1352,4424,5192,5384,5448,89137793,10880]),
    (117, [6180,10276,12324,14368,14372,15730049,1920]),
    (97, [402,8466,8578,8592,8594,62920193,7680]),
    (36, [1304,4376,5144,5384,5400,71590403,8738]),
    (140, [4234,12298,12418,12424,12426,2785605,340]),
    (303, [1298,4370,5138,5378,5394,5571209,680]),
    (191, [1050,1066,1074,1080,1082,7865025,960]),
    (108, [6404,10500,12548,14340,14596,1966257,240]),
    (126, [6660,10756,12804,14340,14852,1966257,240]),
    (40, [4110,4118,4124,4122,4126,89137793,10912]),
    (269, [2076,2092,2100,2104,2108,15730049,1920]),
    (80, [3090,5138,6162,7170,7186,3932577,480]),
    (200, [8206,8214,8220,8218,8222,3932577,480]),
    (99, [4148,4180,4196,4208,4212,15730305,1920]),
    (189, [106,4170,4194,4200,4202,15730305,1920]),
    (67, [526,8710,8714,8716,8718,3932513,480]),
    (56, [1668,4740,5636,5760,5764,33032513,8128]),
    (154, [526,534,538,540,542,3932513,480]),
    (19, [7176,11272,13320,14344,15368,3932577,480]),
    (126, [4482,8578,12546,12672,12674,983129,120]),
    (49, [390,4230,4358,4482,4486,983145,120]),
    (11, [3330,5378,6402,7170,7426,983145,120]),
    (48, [3330,5378,6402,7170,7426,983129,120]),
    (158, [1038,1046,1050,1052,1054,7865025,960]),
    (25, [7170,11266,13314,14338,15362,983145,120]),
    (10, [2062,2070,2074,2076,2078,7865153,960]),
    (19, [8220,8236,8244,8248,8252,7865153,960]),
    (49, [540,556,564,568,572,125842433,15360]),
    (47, [294,4134,4358,4386,4390,89139329,10880]),
    (91, [2132,2324,2372,2384,2388,71589923,8738]),
    (63, [1188,1316,1412,1440,1444,33032769,4064]),
    (160, [1038,1062,1066,1068,1070,7865153,960]),
    (163, [6192,10288,12336,14352,14384,7865153,960]),
    (49, [4642,6178,6658,6688,6690,11142225,1360]),
    (115, [1158,8326,9222,9348,9350,983129,120]),
    (57, [8466,12306,12546,12560,12562,5571209,680]),
    (92, [8220,8236,8244,8248,8252,62920193,7680]),
    (121, [8276,9236,9284,9296,9300,22284449,2720]),
    (69, [8276,9284,9296,9236,9300,7050,15326,16286,16334,16346,16350,1392803,170]),
    (57, [7170,11266,13314,14338,15362,956,8126,12222,14270,15294,16318,1966289,240]),
    (8, [4194,6178,6210,6240,6242,9116,13310,15294,15326,15356,15358,76686353,9360]),
    (59, [8608,8864,9088,9120,15868,16348,22366219,10922]),
    (61, [8776,12360,12808,12864,12872,3254,12030,15614,16062,16118,16126,19171589,2340]),
    (8, [6660,10756,12804,14340,14852,1466,8126,12222,14270,15806,16318,3932513,480]),
    (75, [3216,10384,11280,11392,11408,4462,7678,14846,15742,15854,15870,38343177,4680]),
    (86, [6164,10260,12308,14340,14356,1898,8062,12158,14206,16238,16254,3932577,480]),
    (184, [4388,6180,6404,6432,6436,9818,14206,15998,16222,16250,16254,76685457,9360]),
    (42, [4134,4614,4642,4644,4646,10712,14846,15326,15354,15356,15358,76686353,9360]),
    (24, [4134,4358,4386,4388,4390,11864,15998,16222,16250,16252,16254,76685457,9360]),
    (39, [2628,4676,6212,6660,6724,9530,12158,14206,15742,16190,16254,76685457,9360]),
    (101, [1314,4386,5154,5408,5410,8924,10238,13310,14078,14332,14334,89139329,10880]),
    (4, [3616,10784,10912,11296,11424,11808,4430,8046,15214,15726,15854,16238,67047449]),
    (127, [4392,12328,12552,12576,12584,3782,8174,16110,16334,16358,16366,9585683,1170]),
    (83, [2692,8836,10372,10756,10884,5242,7934,14078,15614,15998,16126,44568897,5440]),
    (3, [2340,10276,10500,5338,15614,15838,1754,12030,12254,67097091]),
    (63, [8220,8268,8276,8280,8284,7074,15294,15342,15350,15354,15358,62920193,7680]),
    (87, [8304,8368,8400,8416,8432,6926,15230,15294,15326,15342,15358,62920193,7680]),
    (21, [2212,2340,2436,15614,15838,12030,12254,66982417]),
    (217, [184,664,688,696,15806,16286,16310,16318,1032263,254]),
    (1, [8248,8488,12328,8504,12344,12584,12600,1734,9966,9982,10222,10238,14062,14078,14318,14326,14334,22366723,10922]),
    (20, [1696,3232,3712,3744,14078,15614,16094,16126,132133121,16256]),
    (35, [1416,2440,8584,3464,9608,10632,11656,5054,6078,7102,8126,13246,14270,15294,16310,16318,8258129,1016]),
    (69, [232,2152,2248,2280,14078,15998,16094,16126,8258321,1016]),
    (5, [680,904,4744,5000,11934,12190,16030,16190,16286,33523781]),
    (37, [4234,4264,6280,4266,6282,6312,6314,340,836,1348,8516,1860,9028,9540,10052,44732677]),
    (18, [2196,3092,3204,3216,3220,14846,15742,15854,15866,15870,38343177,4680]),
    (36, [898,1410,1666,1794,1922,15342,15854,16110,16238,16366,491573,60]),
    (100, [582,4166,4614,4674,4678,11262,14846,15294,15354,15358,76686353,9360]),
    (156, [550,8710,8740,8230,8742,7934,15614,16094,16124,16126,44568897,5440]),
    (158, [596,8724,8772,8784,8788,8182,16310,16358,16370,16374,1392779,170]),
    (124, [2632,6216,6664,6720,6728,12158,15742,16190,16246,16254,9585795,1170]),
    (32, [402,8466,8578,8592,8594,7678,15742,15854,15868,15870,38343177,4680]),
    (3, [418,8482,8578,8608,8610,7678,15742,15838,15868,15870,38343177,4680]),
    (140, [804,2596,2820,2848,2852,14206,15998,16222,16250,16254,9585795,1170]),
    (45, [3616,5664,6688,7200,7712,12270,14318,15342,15854,16366,2785557,340]),
    (117, [4124,4140,4148,4152,4156,15838,15854,15862,15866,15870,31460097,3840]),
    (75, [1314,2338,3106,3330,3362,13822,14846,15614,15838,15870,38343177,4680]),
    (85, [4258,4642,4738,4768,4770,15806,16190,16286,16316,16318,11142225,1360]),
    (23, [676,8356,8740,8836,8868,7934,15614,15998,16094,16126,11142417,1360]),
    (1, [1066,1546,1570,1576,1578,15806,16286,16310,16316,16318,2785605,340]),
    (101, [4110,4134,4138,4140,4142,15838,15862,15866,15868,15870,31460097,3840]),
    (119, [586,4170,4618,4674,4682,12254,15838,16286,16342,16350,19171365,2340]),
    (73, [588,4172,4620,4676,4684,12158,15742,16190,16246,16254,76685457,9360]),
    (68, [840,4424,4872,4928,4936,12158,15742,16190,16246,16254,76685457,9360]),
    (16, [326,2310,2370,2372,2374,13310,15294,15354,15356,15358,76686353,9360]),
    (13, [420,2212,2464,2436,2468,13822,15614,15838,15866,15870,38343177,4680]),
    (33, [2194,3090,3216,3202,3218,14846,15742,15854,15868,15870,38343177,4680]),
    (80, [1094,8262,9222,9282,9286,8062,15230,16190,16250,16254,5571209,680]),
    (60, [652,2188,2572,2692,2700,14078,15614,15998,16118,16126,44568897,5440]),
    (49, [1608,5192,5640,5696,5704,12030,15614,16062,16118,16126,19171589,2340]),
    (51, [86,1046,1094,1106,1110,15230,16190,16238,16250,16254,5571209,680]),
    (1, [712,4296,4744,4800,4808,12030,15614,16062,16118,16126,19171589,2340]),
    (2, [2440,2944,2824,2952,7614,7998,8118,8126,15806,16190,16310,16318,16516193,4064]),
    (38, [1298,1360,1808,5392,1810,5394,5904,5906,172,2092,2188,2212,2220,8364,10284,10380,10404,10412,11174933]),
    (2, [8206,9222,9226,9228,9230,7056,7088,15262,15294,16278,16282,16284,16286,16310,16314,16316,16318,1966289,496]),
    (65, [2372,3140,3392,3332,3396,15198,15326,15966,16094,16158,16218,16222,16286,16346,16350,5571113,682]),
    (74, [2104,2216,2224,2728,2232,2616,15678,15790,15798,15806,16190,14718,14830,14838,14846,15230,16761923]),
    (31, [5250,5252,5312,5254,5314,5316,5318,132131073,16256]),
    (1, [1672,2696,2728,3592,3624,3720,14286,15310,16206,16238,16334,14046,15070,15966,15998,16094,134095121]),
    (7, [1186,9250,9346,9362,9266,9378,8110,16174,16190,16270,16302,7662,15726,15742,15822,15854,8356421]),
    (88, [452,1348,1364,1412,1428,1476,15310,16206,16270,16286,16334,14830,15726,15790,15806,15854,66851361,67084261]),
    (14, [2104,2216,2224,2728,2232,2616,15678,15790,15798,15806,16190,14718,14830,14838,14846,15230,133702721]),
    (50, [300,4392,8488,4396,8492,12584,12588,3962,3966,8058,8062,12154,12158,15998,16250,16254,8258193,1016]),
    (70, [2626,2632,2634,66065537,8128]),
    (37, [2062,2188,2182,2190,10254,10374,10380,10382,44699729,5456]),
    (82, [1038,1052,1100,1054,1102,1114,1116,1118,89401377,10912]),
    (14, [78,1098,1100,94,1102,1114,1116,1118,89401377,10912]),
    (125, [8206,8326,10246,8334,10254,10374,10380,10382,44699729,5456]),
    (11, [10370,10372,10376,10254,10374,10378,10380,10382,44699729,5456]),
    (104, [5126,9222,12294,13314,13316,13330,5142,9238,12310,13318,13332,13334,22284449,2720]),
    (19, [912,2832,4880,2960,5008,6928,7056,9086,11134,13182,15102,15230,10046,10174,12094,12222,14142,14270,16062,16190,16318,16516193,2032]),
    (266, [4184,12312,12360,8280,12368,12376,31460097,3840]),
    (37, [1046,9222,9236,8214,9234,9238,7865025,992]),
    (35, [5126,9222,12294,13314,13316,13318,7865025,992]),
    (47, [2070,4118,6150,6162,6164,6166,7865153,960]),
    (135, [4626,8722,12306,12802,12816,12818,3932513,480]),
    (47, [2578,4626,6162,6658,6672,6674,3932513,480]),
    (125, [4118,8214,12294,12306,12308,12310,22284449,2720]),
    (39, [8340,10260,10372,10384,2196,10388,5482,7678,13822,15742,15854,15866,15870,38343177,4680]),
    (13, [326,1094,1286,1346,1350,4422,5190,5382,5442,5446,2104,2216,2224,10920,2232,2616,10296,10408,10416,10424,10808,22366243]),
    (18, [5188,6212,7232,7236,5587587,682]),
    (68, [2690,8834,10754,10882,1015909,124]),
    (5, [4180,4432,4420,4436,89399457,10912]),
    (81, [1098,4170,5130,5186,5192,5194,12030,15102,16062,16118,16124,16126,19171589,2340]),
    (19, [4264,6184,6280,6304,6312,836,1348,1364,1796,838,1350,1798,1812,1814,1860,1862,9028,9030,9540,9542,9988,9990,10004,10006,10052,10054,44732677]),
    (94, [7176,11272,13320,14344,15368,418,802,928,992,422,434,438,806,818,822,866,870,882,886,930,932,934,944,946,948,950,4129065]),
    (29, [5144,9240,12312,13320,13328,13336,2662,2918,7806,8062,11902,12158,14974,15230,15982,15990,15998,16238,16246,16254,7865025,992]),
    (181, [6416,7424,14592,7440,14608,15616,15632,5587467,682]),
    (49, [596,4688,4692,4129065,1016]),
    (10, [368,8544,8560,2064525,508]),
    (79, [368,2352,2416,2080903,1022]),
    (110, [774,1286,1542,1794,1798,8966,9478,9734,9986,9990,6248,7022,7534,7790,8042,8046,15214,15726,15982,16234,16238,2031817,248]),
    (10, [1046,2070,3078,3090,3092,3094,14718,15726,15738,15742,14142,14270,15166,15294,16174,16186,16188,16190,16302,16314,16316,16318,7865153,992]),
    (82, [720,8400,8784,8848,728,8408,8792,8856,8896,8904,8912,8920,7926,7934,15606,15614,15990,15998,16054,16062,16102,16110,16118,16126,16516385,2032]),
    (70, [1424,4496,5504,5520,11774,14846,15854,15870,133702209,16352]),
    (48, [12354,12356,12384,4198,8294,12326,12358,12386,12388,12390,32509057,3968]),
    (14, [9730,11266,11776,11778,2064581,508]),
    (44, [6162,10258,12306,14352,14354,1452,7614,11710,13758,15804,15806,16254145,1984]),
    (9, [8776,8800,10816,8808,10344,10824,10848,10856,66982033,16376]),
    (43, [3140,7172,7236,5587587,682]),
    (8, [2704,3216,3600,3728,4129065,33491449,4088]),
    (42, [4180,12308,12356,12368,12372,22349865,2728]),
    (119, [1794,4866,5378,5634,5890,1015909,124]),
    (13, [418,2210,2338,2434,2466,1015885,4178303,510]),
    (168, [4388,6180,6404,6432,6436,76702723,9362]),
    (122, [8244,8276,8304,8292,8308,32509057,3968]),
    (25, [10504,10528,11008,10536,11016,11040,11048,2064533,134195709,16380]),
    (241, [338,4178,4370,4418,4434,22350345,2728]),
    (2, [3084,6156,7176,5132,7180,4063633,496]),
    (77, [4358,5126,5380,1286,5382,2031817,248]),
    (52, [1796,4868,5380,5636,5892,2031769,248]),
    (11, [1108,1136,3152,1140,3124,3156,3184,3188,5002,6110,6138,6142,8126,8154,8158,8186,8190,134209795]),
    (213, [3096,5144,6168,7176,7192,8127265,992]),
    (185, [4138,6154,6178,6184,6186,16254145,1984]),
    (212, [4122,4138,4146,4152,4154,16254529,1984]),
    (38, [4122,4138,4146,4152,4154,16254145,1984]),
    (225, [8276,9236,9284,9296,9300,22349865,2728]),
    (68, [2062,2070,2074,2076,2078,8127265,992]),
    (238, [6212,10308,12356,14400,14404,5587587,682]),
    (115, [6150,10246,12294,14340,14342,2031817,248]),
    (96, [6660,10756,12804,14340,14852,4063633,496]),
    (267, [3586,9730,10754,11266,11778,4063537,496]),
    (5, [840,4424,4872,4928,4936,76702723,9362]),
    (90, [4744,6280,6664,6784,6792,11175173,1364]),
    (58, [616,4200,4648,4704,4712,76701715,9362]),
    (55, [2376,2632,2824,2880,2888,76702723,9362]),
    (192, [2062,6150,6154,6156,6158,16254145,1984]),
    (106, [3588,9732,10756,11268,11780,2031817,248]),
    (77, [420,4260,4512,4516,9818,10238,14078,14330,14334,133703745,16352]),
    (64, [588,4172,4620,4676,4684,76701715,9362]),
    (36, [1038,5126,5130,5132,5134,4063537,496]),
    (12, [5378,9474,12546,13314,13570,22349865,2728]),
    (18, [1680,3712,3728,14062,14078,16110,16126,133964065,16352]),
    (14, [1352,9288,9480,9544,8062,15998,16190,16254,8356485,2044]),
    (10, [298,8482,8488,8490,16745605,2046]),
    (36, [1316,5156,5408,5412,33491017,4092]),
    (34, [904,2696,2824,2952,16122,16250,15102,15230,16745509,2044]),
    (2, [2130,2322,2384,2386,15998,16190,16252,16254,66850977,8176]),
    (70, [1416,8584,9352,9608,8372803,2046]),
    (6, [664,2200,2584,2704,2712,15230,14270,15806,16190,16310,16318,16516193,2040]),
    (17, [464,720,912,976,11774,12030,12222,14846,15102,15294,15358,66851873,8176]),
    (13, [1416,9352,9480,9608,8372803,2046]),
    (26, [556,8716,8740,8236,8748,4063633,4162037,16745981,2044]),
    (26, [226,610,2146,738,2274,2658,2786,13438,13566,13950,14078,15486,15614,15998,16126,67047689,67100667,8190]),
    (40, [12552,13320,13568,13576,2742,15294,16062,16310,16318,33425489,16368]),
    (19, [9282,9474,9536,8514,9538,6716,15230,15998,16190,16252,16254,66066561,133971873,16352]),
    (26, [4118,8214,12294,12306,12308,12310,3932577,33294817,4064]),
    (4, [2070,2118,2132,2134,16190,16238,16252,16254,16712841,4092]),
    (5, [1696,3232,3712,3744,14078,15614,16094,16126,134095121,16368]),
    (13, [1100,1548,1608,1612,13822,14270,14330,14334,66852897,67051497,16376]),
    (298, [6156,10252,12300,14344,14348,4063633,16647665,2032]),
    (11, [8416,9312,9376,9440,6926,15342,16238,16302,16366,67047449,16376]),
    (45, [3078,5126,6150,7170,7174,8127073,8324073,1016]),
    (14, [4388,5408,5156,5412,10968,15356,16124,134209603,16382]),
    (23, [338,1298,1346,1106,1362,15230,15998,16190,16238,16254,2064525,8372991,1022]),
    (141, [6210,12354,14400,14402,1724,7934,14078,16124,16126,8356613,67081213,8190]),
    (23, [8304,8752,8784,8816,2064525,134193405,16380]),
    (22, [4376,12312,12552,12568,1032291,67096703,8190]),
    (34, [4118,4230,4242,4246,4129097,67097083,8190]),
    (15, [8236,8460,8484,8492,33541123,134213631,16382]),
    (32, [12312,12552,12560,12568,3750,16062,16302,16310,16318,33523781,16380]),
    (69, [4400,6192,6432,6448,8910,13310,15102,15342,15358,134194181,16380]),
    (123, [8472,12312,12560,12568,22366723,134212283,16382]),
    (39, [8326,12294,12420,12422,3896,12222,16190,16316,16318,16712777,134195197,16380]),
    (46, [10372,12420,14340,14468,1402,11774,13822,15742,15870,16713225,134195197,16380]),
    (20, [4674,6210,6658,6722,1468,6142,7678,8126,8190,134161417,16378]),
    (13, [1352,1608,1800,1864,10422,11774,12030,12222,12286,134197253,16380]),
    (38, [12294,12418,12420,12422,3448,15742,15866,15868,15870,16713225,134166521,134217723,16382]),
    (25, [2692,6276,6660,6788,9338,12030,15614,15998,16126,133701953,134201285,16380]),
    (68, [2704,3216,3600,3728,15350,15862,16246,16374,4178187,33540607,4094]),
    (51, [8248,8728,8752,8760,7558,15806,16286,16310,16318,16761923,134211583,16382]),
    (46, [3078,3138,3140,3142,16302,16362,16364,16366,67047449,67100667,8190]),
    (3, [8520,9288,9536,9544,6710,15230,15998,16246,16254,67096707,16382]),
    (16, [9288,9480,9536,9544,6710,15998,16190,16246,16254,67096707,16382]),
    (14, [9348,12420,13316,13444,890,10238,13310,14206,14334,33540355,134213631,16382]),
    (121, [1186,1570,1666,1696,1698,4129049,16713209,4088]),
    (219, [1824,2848,3616,3872,14206,15230,15998,16254,67096707,8190]),
    (66, [1548,1604,1608,1612,16302,16358,16362,16366,67096595,8190]),
    (26, [2704,3216,3600,3728,15102,15614,15998,16126,134193413,16380]),
    (66, [2160,2352,2384,2416,16122,16314,16346,16378,67096583,8190]),
    (8, [4118,4230,4242,4246,15998,16110,16122,16126,33491209,67100667,8190]),
    (24, [1808,5392,5648,5904,12284,15868,16124,134209603,16382]),
    (21, [4118,4230,4242,4246,16190,16302,16314,16318,16712777,67098619,8190]),
    (10, [202,2122,2186,2250,14302,16222,16286,16350,134193189,16382]),
    (22, [150,4230,8326,4246,8342,12422,12438,3566,3582,7662,7678,11758,11774,15742,15854,15870,16713225,2046]),
    (28, [1124,1316,1376,1380,16124,16316,16110,16302,16362,16366,67096595,8190]),
    (15, [5186,6210,7170,7234,9144,14330,15354,16314,16378,9132,14318,15342,16302,16366,134193173,16382]),
    (38, [688,2224,2608,2704,2736,14078,15614,15998,16094,16126,16712969,2044]),
    (51, [344,4184,4376,4424,4440,11774,15614,15806,15854,15870,16516641,16713705,2044]),
    (140, [3106,5154,6178,7200,3618,5666,6690,7202,7712,7714,8412,11518,12030,13566,14078,14590,15102,15612,15614,16124,16126,133701953,16352]),
    (26, [2104,2160,2352,2168,2360,2416,2424,15926,15934,15990,15998,16182,16190,16222,16246,16254,2080903,33540351,4094]),
    (34, [3078,5126,6150,7172,7174,4129161,1016]),
    (266, [834,1346,1794,1602,1858,2064525,8372991,1022]),
    (17, [1052,1068,1080,1076,1084,33032769,33492937,4088]),
    (110, [3078,5126,6150,7170,7174,4129097,504]),
    (132, [8468,12308,12548,12560,12564,22366219,2730]),
    (13, [8304,8496,8528,8544,8560,66066561,133971873,16352]),
    (39, [8242,8274,8290,8304,8306,66066561,8064]),
    (18, [8248,8280,8296,8304,8312,66064769,8064]),
    (47, [1542,2566,3078,3586,3590,4129049,504]),
    (6, [556,4644,8740,4652,8748,12836,12844,4022,4030,8118,8126,12214,12222,15806,16286,16310,16318,4178243,1022]),
    (30, [3078,5126,6150,7170,7174,4129161,1016]),
    (90, [3336,10504,11272,11520,11528,4726,8062,15230,15998,16246,16254,66850977,16352]),
    (25, [2100,4148,6164,6180,6192,6196,16254529,1984]),
    (46, [1542,8710,9222,9730,9732,9734,2031769,248]),
    (42, [4656,8752,12336,12816,12848,3470,8126,12222,15806,16286,16318,33032513,66985937,8176]),
    (1, [2122,2152,10312,2154,10314,10344,10346,66064769,67051401,8184]),
    (67, [564,8244,8724,8740,8756,8126,15806,16286,16302,16318,4178243,1022]),
    (1, [8230,8454,8482,8484,8486,22350345,134195885,16380]),
    (10, [4258,4642,4738,4768,4770,11548,15806,16190,16316,16318,10588,14846,15230,15326,15356,15358,133702721,16352]),
    (50, [8206,12294,12298,12300,12302,4064,3792,11998,16086,16090,16092,16094,33425457]),
    (24, [2608,8752,10768,10288,10800,1486,4094,11774,12254,66065537,66985873,67100659]),
    (14, [2146,4194,6178,6240,6242,132130049,133971745,16352]),
    (46, [3108,5156,7200,6180,7204,8922,12030,14078,15102,16122,16126,133701953,16352]),
    (52, [9536,10560,11328,11520,11584,4670,14206,15230,15998,16190,16254,66850977,16352]),
    (207, [3600,9744,10768,11280,11792,4462,8062,14206,15230,15742,16254,66850977,16376]),
    (23, [1124,8292,9252,9312,9316,2970,4094,11262,12222,7050,8174,15342,16302,16366,66982417,67084277]),
    (8, [8776,12360,12864,12808,12872,3478,12254,15838,3254,12030,15614,16062,16118,16126,16516385,133965793,16352]),
    (2, [2608,8752,10288,10768,2672,8816,10352,10800,10832,10864,5514,8122,8186,14266,14330,15802,15866,16282,16314,16346,16378,67096583,8190]),
    (80, [1176,9240,9352,8344,9368,8158,15326,16222,16334,16350,4178211,16762367,2046]),
    (2, [4392,12328,12552,12576,12584,3670,8062,15998,16222,16246,16254,33425553,16376]),
    (111, [2132,10260,10308,10320,10324,7678,15806,15854,15866,15870,16516641,33525733,4092]),
    (35, [2076,2124,2132,2136,2140,15806,15854,15862,15866,15870,16516641,33525733,4092]),
    (45, [6672,10768,12816,14352,14864,1486,8158,12254,14302,15838,16350,983145,10874,10876,10878,11000,11002,11004,11006,11128,11130,11132,11134,11256,11258,11260,11262,11896,11898,11900,11902,12024,12026,12028,12030,12152,12154,12156,12158,67047545,8184]),
    (10, [2580,8724,10260,10768,10772,8158,14302,15838,16346,16350,8062,14206,15742,16250,16254,16516257,16746485,4092]),
    (2, [2376,8520,10312,10560,10568,16124,8372755,33541119,4094]),
    (5, [1164,5132,5252,5256,5260,12030,15998,16118,16122,16126,33425681,33525749,4092]),
    (120, [1106,3090,3138,3152,3154,14206,16190,16238,16252,16254,8356485,2046]),
    (179, [2212,6180,6276,6304,6308,12030,15998,16094,16122,16126,16712969,4092]),
    (27, [2076,6156,6164,6168,6172,89137793,14996,14998,15028,15030,15060,15062,15092,15094,15252,15254,15284,15286,15316,15318,15348,15350,16020,16022,16052,16054,16084,16086,16116,16118,16276,16278,16308,16310,16340,16342,89467529,16376,15032,15034,15096,15098,15288,15290,15352,15354,16056,16058,16120,16122,16312,16314,134195885]),
    (82, [582,2566,2626,2628,2630,5560,6142,8126,8186,8190,134161417,16378]),
    (29, [4392,12328,12552,12576,12584,3796,16124,16348,33540115,8190]),
    (47, [4242,6162,6274,6288,6290,10084,14326,16246,16374,134160457,134217723,16382]),
    (38, [9488,12560,13328,13568,13584,33491017,134164473,16376]),
    (35, [4242,5138,5250,5264,5266,15102,15998,16110,16124,16126,33491209,8184]),
    (27, [2118,4166,6150,6212,6214,12158,14206,16190,16252,16254,16712841,4094]),
    (7, [4242,12306,12418,12432,12434,11175173,13780,13788,13812,13820,14292,14300,14324,14332,15828,15836,15860,15868,16340,16348,16372,67097943,8190]),
    (134, [562,8242,8722,8752,8754,44733445,14196,14204,14324,14332,16244,16252,16372,67097943,8190]),
    (46, [2596,8740,10276,10756,10788,5578,8174,14318,15854,16334,16366,66982033,67084277,8188]),
    (27, [1080,1112,1128,1136,1144,16190,16222,16238,16246,16254,33523845,4092]),
    (59, [4656,8752,12336,12816,12848,22366219,33540795,8190]),
    (123, [786,1298,1554,1808,1810,15230,15742,15998,16252,16254,67047561,16376]),
    (42, [2118,8262,10246,10308,10310,8062,14206,16190,16252,16254,16712841,4094]),
    (82, [4242,12306,12418,12432,12434,2924,7166,15230,15342,15356,15358,16745989,67082237,8190]),
    (125, [1062,1542,1570,1572,1574,89466889,134164137,134217723,16382]),
    (2, [8544,9312,9504,9536,9568,6810,15354,16122,16314,16346,16378,67080205,16382]),
    (51, [1080,3096,3112,3120,3128,12254,12270,12278,44732485,7540,7542,7668,7670,8052,8054,8180,8182,15732,15734,15860,15862,16244,16246,16372,16374,67081565,8188]),
    (94, [2316,8460,10252,10500,10508,5362,7678,13822,15614,15862,15870,67097091,8190]),
    (11, [8274,10258,10306,10320,10322,5932,14206,16190,16238,16252,16254,8356485,134194173,16380]),
    (34, [3216,10384,11280,11392,11408,15356,16252,16364,8372743,33541119,4094]),
    (51, [8304,8496,8528,8544,8560,7694,15998,16190,16222,16238,16254,33523845,134197245,16380]),
    (29, [3588,5636,6660,7172,7684,8570,12158,14206,15230,15742,16254,133701825,134201285,16380]),
    (64, [8528,9296,9488,9536,9552,6702,15230,15998,16190,16238,16254,33523845,134197245,16380]),
    (38, [2580,8724,10260,10768,10772,5608,8188,14332,15868,5578,8158,14302,15838,16346,16350,67096611]),
    (73, [8836,12420,12804,12928,12932,1402,10238,13822,14206,14330,14334,33540355,134213631,16382]),
    (55, [1066,5130,5154,5160,1578,5162,5642,5666,5672,5674,11758,12270,15822,15846,15852,15854,16334,16358,16366,11710,12222,15774,15798,15804,15806,16286,16310,16316,16318,33425489,33542131,4094]),
    (14, [8516,9284,9476,9536,9540,6834,15350,16118,16310,6714,15230,15998,16190,16250,16254,67047561,16376]),
    (12, [4388,6180,6404,6432,9240,6436,9304,9752,9816,13628,13692,14140,14204,15420,15484,15644,15672,15676,15708,15736,15740,15932,15996,16156,16184,16188,16220,16248,16252,1050,1114,1562,1626,5438,5502,5950,6014,7230,7294,7454,7482,7486,7518,7546,7550,7742,7806,7966,7994,7998,8030,8058,8062,9234,9362,9298,9746,9810,13622,13686,14134,14198,15414,15478,15638,15666,15670,15702,15730,15734,15926,15990,16150,16178,16182,16214,16242,16246,89481227,134216363]),
    (135, [2118,8262,10246,10308,10310,8182,14326,16310,16372,16374,8158,14302,16286,16348,16350,16712745,4094]),
    (9, [646,4614,4738,4740,4742,12278,16246,16370,16374,134160409,134217723,16382]),
    (60, [1290,4362,5130,5378,5386,14078,14326,11774,14846,15614,15862,15870,33524229,4094]),
    (6, [4138,4642,4648,4618,4650,15866,16346,15806,16286,16310,16316,16318,33523781,8188]),
    (127, [154,1050,1162,1176,1178,15326,16222,16334,16348,16350,134193189,16380]),
    (26, [1808,2832,3344,3600,3856,14206,15230,15742,15998,16254,134193285,16380]),
    (130, [540,556,564,568,572,14302,14318,14326,14330,14334,67098627,8190]),
    (97, [676,2212,2596,2692,2724,14078,15614,15998,16094,16126,132133121,134201093,16380]),
    (58, [550,1062,1542,1572,1574,15102,15614,16094,16124,16126,134095121,134201333,16380]),
    (57, [226,418,450,354,482,13852,14078,14206,14270,14302,14334,7708,7934,8062,8126,8158,8190,134096913,134217715]),
    (20, [594,4178,4626,4674,4690,12030,15614,16062,16110,16126,133964065,134217699,16382]),
    (68, [394,2186,2314,2434,2442,14302,16094,16222,16342,16350,134094897,134217715,16382]),
    (29, [390,4230,4358,4482,4486,12254,16094,16222,16346,16350,134094897,134217715,16382]),
    (21, [646,4230,4614,4738,4742,12278,15862,16246,16370,16374,134160409,134217723,16382]),
    (92, [786,4370,4626,4866,4882,11262,14846,15102,15342,15358,134194181,16382]),
    (50, [452,836,900,708,964,11774,12030,12158,12222,14846,15102,15230,15294,15358,66851873,67084261,8188]),
    (94, [1066,1546,1570,1576,1578,15866,16346,16378,15742,16222,16246,16252,16254,134193285,16382]),
    (55, [1176,9240,9352,8344,9368,15356,16252,16364,8158,15326,16222,16334,16350,67096611,8190]),
    (11, [12298,12306,12312,4122,8218,12314,4064,33523781]),
    (31, [2322,8466,10258,10498,10512,10514,5740,8062,14206,15998,16238,16252,16254,66850977,16368]),
    (4, [7200,13344,14368,11296,15392,836,838,844,846,8036,8038,8044,8046,12132,12134,12140,12142,14180,14182,14188,14190,15204,15206,15212,15214,16228,16230,16236,16238,452,900,454,460,462,468,470,476,478,708,710,716,718,724,726,732,734,902,908,910,916,918,924,926,964,966,972,974,980,982,988,990,2064549,11772,11774,12028,12030,67080445,8188]),
    (99, [1068,2092,3084,3108,3112,3116,14206,15230,16222,16246,16250,16254,4178307,16762367,2046]),
    (95, [4420,8516,12356,12548,12608,12612,3642,8062,12158,15998,16190,16250,16254,33425553,33525749,8188]),
    (64, [9252,12324,13316,13344,5156,13348,3032,8188,15356,16348,33540115]),
    (38, [6672,10768,12816,14352,14864,1248,8176,1250,1252,1254,1504,1506,1508,1510,7920,7922,7924,7926,12016,12018,12020,12022,14064,14066,14068,14070,14320,14322,14324,14326,15600,15602,15604,15606,15856,15858,15860,15862,16112,16114,16116,16118,1128,1192,1130,1132,1134,1194,1196,1198,1224,1226,1228,1230,1256,1258,1260,1262,1384,1386,1388,1390,1448,1450,1452,1454,1480,1482,1484,1486,1512,1514,1516,1518,16712729,134166521]),
    (34, [4632,4760,8728,8856,12312,12440,12808,12816,12824,12936,12944,12952,6014,6142,10110,13694,13822,14190,14198,14206,14318,14326,14334,33540355,8190]),
    (101, [9252,12324,13316,13344,5156,13348,2970,8126,12222,15294,16286,16314,16318,4178243,9726,11774,67097087,8190]),
    (130, [534,1046,1554,1556,1542,1558,6632,7166,7678,8174,8186,8190,134164489,16378]),
    (130, [5192,9288,12360,13320,13376,13384,2870,8062,12158,15230,16190,16246,16254,2486,7678,11774,14846,15806,15862,15870,8356485,67081213,8188]),
    (32, [534,4118,4614,4626,4628,4630,12158,15742,16238,16250,16252,16254,133701825,16340,16348,134217667,16382]),
    (84, [8484,10276,10500,10528,10532,4618,4634,4746,4762,5642,5658,5770,5786,13102,13118,13230,13246,14126,14142,14254,14270,14894,14910,15118,15134,15146,15150,15162,15166,15246,15262,15278,15294,15918,15934,16142,16158,16170,16174,16186,16190,16270,16286,16302,16318,586,4170,4674,602,714,730,1610,1626,1738,1754,4186,4298,4314,4682,4690,4698,4802,4810,4818,4826,5194,5210,5322,5338,5698,5706,5714,5722,5826,5834,5842,5850,134209603,16382]),
    (112, [774,8454,8710,8962,8964,8966,8182,15862,16118,16374,8158,15838,16094,16346,16348,16350,67047465,67100667,8190]),
    (73, [1966257,240]),
    (93, [62921217,7680]),
    (18, [983129,120]),
    (27, [1966289,240]),
    (102, [31460609,3840]),
    (46, [491565,60]),
    (96, [983145,120]),
    (58, [89137793,10880]),
    (113, [89139329,10880]),
    (122, [44568897,5440]),
    (60, [245787,30]),
    (188, [1392803,170]),
    (82, [22284833,2720]),
    (74, [11142417,1360]),
    (51, [22284449,2720]),
    (29, [31460097,3840]),
    (218, [44569665,5440]),
    (157, [71589923,8738]),
    (8, [5571113,680]),
    (90, [245783,30]),
    (157, [2785557,340]),
    (107, [2785605,340]),
    (230, [2031769,248]),
    (131, [4063633,496]),
    (187, [130033153,15872]),
    (256, [65018113,7936]),
    (266, [65016577,7936]),
    (126, [130036225,15872]),
    (396, [1015885,124]),
    (203, [2031817,248]),
    (339, [32508289,3968]),
    (279, [4063537,496]),
    (178, [16254529,1984]),
    (225, [32509057,3968]),
    (84, [16254145,1984]),
    (32, [76701715,9362]),
    (191, [11174933,1364]),
    (118, [8127265,992]),
    (329, [507943,62]),
    (77, [1015909,124]),
    (338, [507955,62]),
    (155, [22349865,2728]),
    (285, [11175173,1364]),
    (379, [89399457,10912]),
    (293, [44699729,5456]),
    (261, [44700689,5456]),
    (217, [89401377,10912]),
    (120, [5587587,682]),
    (236, [22350345,2728]),
    (364, [8127073,992]),
    (248, [5587467,682]),
    (45, [16254529,66590657,8128]),
    (50, [8127265,33295329,4064]),
    (107, [1015909,4161917,508]),
    (156, [5587587,89481899,10922]),
    (174, [66064769,8064]),
    (149, [2064525,252]),
    (155, [22366219,2730]),
    (156, [4129049,504]),
    (283, [66065537,8064]),
    (163, [66066561,8064]),
    (277, [33032385,4032]),
    (169, [4129097,504]),
    (180, [1032267,126]),
    (236, [4129161,504]),
    (192, [1032263,126]),
    (245, [44732677,5460]),
    (245, [44732485,5460]),
    (195, [44733445,5460]),
    (258, [2064549,252]),
    (238, [2064581,252]),
    (207, [33032513,4032]),
    (353, [1032275,126]),
    (275, [1032291,126]),
    (322, [89464873,10920]),
    (182, [89466889,10920]),
    (183, [22366243,2730]),
    (267, [33033281,4032]),
    (312, [132129537,16128]),
    (213, [132131073,16128]),
    (221, [22366723,2730]),
    (312, [22366339,2730]),
    (189, [33032769,4032]),
    (337, [89465353,10920]),
    (302, [66065025,8064]),
    (293, [132130049,16128]),
    (184, [132133121,16128]),
    (355, [2064533,252]),
    (284, [4129065,504]),
    (148, [89464969,10920]),
    (316, [44732437,5460]),
    (63, [33033281,4064]),
    (217, [16254,8258193,1008]),
    (158, [15870,16516641,2016]),
    (266, [16318,8258129,1008]),
    (288, [16254,16516257,2016]),
    (245, [16126,16516385,2016]),
    (242, [16350,8258097,1008]),
    (277, [16126,8258321,1008]),
    (310, [16318,16516193,2016]),
    (261, [66590785,8128]),
    (262, [133177729,16256]),
    (349, [89481227,10922]),
    (316, [8323849,1016]),
    (278, [4161805,508]),
    (256, [133181569,16256]),
    (412, [2080963,254]),
    (308, [16647217,2032]),
    (315, [4161925,508]),
    (381, [33294433,4064]),
    (294, [16647697,2032]),
    (286, [33295393,4064]),
    (253, [8323609,1016]),
    (300, [66588865,8128]),
    (220, [2080903,254]),
    (316, [89483267,10922]),
    (175, [14334,133703745,16320]),
    (177, [15870,133702209,16320]),
    (195, [16366,8356373,1020]),
    (157, [16318,4178243,510]),
    (227, [16318,8356421,1020]),
    (226, [16254,33425553,4080]),
    (151, [16374,8356365,1020]),
    (285, [16378,4178183,510]),
    (314, [16254,16712841,2040]),
    (252, [16374,4178187,510]),
    (215, [15870,16713225,2040]),
    (248, [16318,66850913,8160]),
    (304, [15870,66851361,8160]),
    (195, [16350,8356389,1020]),
    (124, [16254,66850977,8160]),
    (238, [16318,33425489,4080]),
    (103, [16254,4178307,510]),
    (202, [16318,16712777,2040]),
    (91, [14334,66852897,8160]),
    (236, [16126,133701953,16320]),
    (138, [16126,16712969,2040]),
    (197, [16126,66851105,8160]),
    (192, [16350,4178211,510]),
    (280, [16126,33425681,4080]),
    (107, [15358,33426449,4080]),
    (188, [12286,133705793,16320]),
    (126, [16366,16712729,2040]),
    (89, [16254,8356485,1020]),
    (258, [16254,133701825,16320]),
    (144, [16126,8356613,1020]),
    (192, [15358,66851873,8160]),
    (151, [15870,33425937,4080]),
    (180, [15358,133702721,16320]),
    (115, [15870,33425937,134098929,16368]),
    (28, [7678,15870,16713225,67049465,8184]),
    (199, [16350,33425457,134098929,16368]),
    (5, [16126,16712969,134162425,16376]),
    (145, [16350,16712745,134162425,16376]),
    (296, [66982033,8176]),
    (250, [66983953,8176]),
    (222, [33491977,4088]),
    (250, [16745605,2044]),
    (119, [16366,4178195,134210047,16382]),
    (242, [33490969,4088]),
    (245, [133964833,16352]),
    (253, [16745485,2044]),
    (186, [8372995,1022]),
    (164, [66982417,8176]),
    (190, [33491017,4088]),
    (26, [16350,4178211,134210047,16382]),
    (132, [8372743,1022]),
    (198, [133964065,16352]),
    (203, [33491209,4088]),
    (192, [16745989,2044]),
    (142, [16745509,2044]),
    (135, [8372755,1022]),
    (108, [8372803,1022]),
    (191, [66981937,8176]),
    (239, [8190,133967905,134217699]),
    (151, [16761923,2046]),
    (153, [33523781,4092]),
    (52, [134098961,16368]),
    (95, [67049481,8184]),
    (150, [16761891,2046]),
    (137, [134095377,16368]),
    (189, [134094897,16368]),
    (159, [134094929,16368]),
    (177, [134096913,16368]),
    (112, [33523725,4092]),
    (231, [33523733,4092]),
    (173, [67048457,8184]),
    (204, [16350,133963873,134217699,16382]),
    (98, [33523845,4092]),
    (185, [67047689,8184]),
    (205, [134095121,16368]),
    (161, [16762371,2046]),
    (124, [16762115,2046]),
    (159, [67047561,8184]),
    (3, [33524741,4092]),
    (163, [67047449,8184]),
    (121, [67047465,8184]),
    (202, [33524229,134197245,16380]),
    (6, [16761863,67098623,8190]),
    (307, [33524741,134197245,16380]),
    (68, [16761923,134211583,16382]),
    (207, [16761867,134211583,16382]),
    (202, [67080205,8188]),
    (159, [67080229,8188]),
    (142, [33540355,4094]),
    (22, [67082245,8188]),
    (188, [134161417,16376]),
    (32, [134164489,16376]),
    (190, [134160409,16376]),
    (189, [134160457,16376]),
    (295, [67080709,8188]),
    (169, [33541123,4094]),
    (195, [33540103,4094]),
    (243, [33540115,134213631,16382]),
    (27, [33540355,134213631,16382]),
    (25, [16366,67096595,8190]),
    (69, [8190,134213635]),
    (85, [16350,67096611,8190]),
    (88, [16378,67096583,8190]),
    (246, [134209603,16382]),
    (209, [16374,134193165,16380]),
    (146, [15358,134194181,16380]),
    (28, [12286,134197253,16380]),
    (216, [16374,67096587,8190]),
    (180, [16366,134193173,16380]),
    (146, [16350,134193189,16380]),
    (65, [16318,134193221,16380]),
    (170, [16254,134193285,16380]),
    (172, [15358,67097603,8190]),
    (100, [14334,67098627,8190]),
    (69, [16318,67096643,8190]),
    (182, [15870,67097091,8190]),
    (271, [134209795,16382]),
    (161, [16126,134193413,16380]),
    (155, [16126,67096835,8190]),
    (202, [15870,134193669,16380]),
    (74, [14334,134195205,16380]),
  ]
  let lookup : ℕ → ℕ → ℕ → ℕ := Nat.rec (motive := fun _ => ℕ → ℕ → ℕ)
    (fun _ raw => raw%2) (fun depth smaller v raw =>
      let stride := 2^depth
      let lo := smaller v raw % 2^stride
      if v.testBit depth then lo ||| (smaller v (raw >>> stride) <<< stride)
      else lo ||| (lo <<< stride))
  have lookupBit := lookup_bit lookup (by intros; rfl) (by intros; rfl)
  let up := fun v : ℕ => lookup 13 v (2^v)
  let edge := fun v : ℕ => lookup 13 v t
  have hup (s x : ℕ) (hx : x<2^13) : (up s).testBit x = true ↔ s &&& x=s := by
    rw [show (up s).testBit x = (2^s : ℕ).testBit (s &&& x) from lookupBit 13 _ _ _ hx,
      Nat.testBit_two_pow]
    simp [eq_comm]
  have hedge (v y : ℕ) (hy : y<2^13) : (edge v).testBit y = t.testBit (v &&& y) :=
    lookupBit 13 _ _ _ hy
  let member (op : ℕ) := op/2%8192
  let required (op : ℕ) := op/16384
  let process (op : ℕ) (remaining : ℕ → ℕ) (p : ℕ) : ℕ :=
    let u := member op
    if op%2=0 then
      if p.testBit u then 2^u ||| remaining (p ^^^ (p &&& (2^u ||| edge u)))
      else remaining p
    else
      let lo := up u
      let hi := up (required op)
      if (t &&& lo) &&& hi = t &&& lo then
        let q := p &&& lo
        (q ^^^ (q &&& hi)) ||| remaining (q &&& hi)
      else 0
  let run (ops : List ℕ) : ℕ → ℕ := ops.foldr process (fun _ => 0)
  have poolSmall : ∀ x, pool.testBit x = true → x < 2^13 := by
    intro x hx
    by_contra! large
    have hlt : pool < 2^(2^13) := by decide +kernel
    have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) large))
    simp [z] at hx
  have sound := recipeSound up edge member required hup hedge run (by intros; rfl)
    (by intros; rfl)
  let rows : List (ℕ × ℕ) := recipes.map (fun a => (a.1,run a.2 pool))
  have safe (r : ℕ × ℕ) (hr : r ∈ rows) (x y : ℕ) (hx : r.2.testBit x = true)
      (hy : r.2.testBit y = true) (hne : x≠y) : t.testBit (x &&& y) = false := by
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hr
    exact (sound a.2 pool poolSmall).2 x y hx hy hne
  apply liftBound (n := 13) (m := 4) (k := 76) (t := t) (pool := pool)
    (fun S => liftAP (n := 13) (t := t) (S := S) (by decide) (by decide +kernel))
    (by decide +kernel) _ F hf sizes
  intro V hv adj
  apply FamilyFolded.weightedMaskBound V rows 1000 76 _ _ (by decide) (by decide +kernel)
  · intro r hr
    apply Finset.card_le_one.mpr
    intro x hx y hy
    by_contra hne
    obtain ⟨vx,bx⟩ := mem_filter.mp hx
    obtain ⟨vy,by'⟩ := mem_filter.mp hy
    have invalid := safe r hr x y bx by' hne
    simp [adj x vx y vy hne] at invalid
  · have coverage := FamilyFolded.weightedPlanesCover rows pool 1000 (by decide +kernel)
    exact fun v hv' => coverage v (hv v hv').2

end FiniteInterval13.Pure

end OMA.R_arxiv_2607_23004_R1_H4_R2

namespace OMA.R_arxiv_2607_23004_R1_H4_R2
open Finset OMA.S_arxiv_2607_23004

/-- On thirteen points, handle the mixed case with at least seven small
members and at least five members of size four or more. -/
def H1 : Prop :=
  ∀ A : Finset (Finset ℕ), IsArithInterFamily 13 A →
    (¬ ∃ x : ℕ, ∀ S ∈ A, x ∈ S) →
    7 ≤ (A.filter (fun S => S.card < 4)).card →
    5 ≤ (A.filter (fun S => 4 ≤ S.card)).card → A.card ≤ 82

/-- On longer intervals, the number of larger members must exceed the
contribution already controlled by the two uniform intersecting layers. -/
def H2 : Prop :=
  ∀ n : ℕ, 14 ≤ n →
    ∀ A : Finset (Finset ℕ), IsArithInterFamily n A →
    (¬ ∃ x : ℕ, ∀ S ∈ A, x ∈ S) →
    (n-1)/4+2 ≤ (A.filter (fun S => 4 ≤ S.card)).card →
    A.card ≤ n.choose 2+1+(n-1)/4

theorem main : H1 → H2 → OMA.R_arxiv_2607_23004_R1.H4 := by
  intro h13 hlong n hn A hA hnstar
  classical
  by_cases few : (A.filter (fun S => 4≤S.card)).card ≤ 1+(n-1)/4
  · exact FiniteInterval13.fewLarge (by omega) A hA hnstar few
  have many : (n-1)/4+2 ≤ (A.filter (fun S => 4 ≤ S.card)).card := by omega
  by_cases ended : n=13
  · subst n
    change A.card ≤ 82
    by_cases small : (A.filter (fun S => S.card < 4)).card ≤ 6
    · let L := A.filter (fun S => ¬ S.card < 4)
      have hin : L ⊆ A := filter_subset _ _
      have good : IsArithInterFamily 13 L :=
        ⟨hin.trans hA.1,fun _ hx _ hy => hA.2 _ (hin hx) _ (hin hy)⟩
      have upper := FiniteInterval13.Pure.pureBound4 L good (fun S hS => by
        have := (mem_filter.mp hS).2
        omega)
      have sum := card_filter_add_card_filter_not (s := A) (fun S => S.card<4)
      change (A.filter (fun S => S.card < 4)).card + L.card = A.card at sum
      omega
    · exact h13 A hA hnstar (by omega) many
  · exact hlong _ (by omega) A hA hnstar many

end OMA.R_arxiv_2607_23004_R1_H4_R2
