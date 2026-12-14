import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib.Tactic

/-!
List the indices of positive ascents. If the next ascent begins no higher
than the current one, the current rise must be followed by a plateau and
then a strict drop. An earlier upward departure would itself be an intervening
positive ascent. A nonzero increment modulo 7 permits at most six equal
increments, and an increment confined to the modulo-17 coordinate permits
at most sixteen. Only these short local peaks need uniform counting bounds.
The finite height argument uses the disjoint-block lemma from the ancestor.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
open Nat Finset
open scoped BigOperators Classical

/-- Peaks with nonzero modulo-seven drift and a plateau of at most six gaps. -/
def H1 : Prop := ∀ c : ℕ, Odd c → (∀ p∈c.primeFactors, 2≤c.factorization p) →
  ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
    let b := 2^a*c
    let u := ∏ p∈b.primeFactors,(1+p^b.factorization p)
    5≤a → 4≤S.card → S⊆Icc 3 u → (∀ p∈S, p.Prime ∧ ¬p∣b) →
    u*(∏ p∈S,(1+p))=(2*b)*(∏ p∈S,p) →
    ∀ L : ℕ, ∀ g M : ℕ → ℕ, (∀ i≤L, g i∈S) →
    (∀ i<L, g i%480=223 ∧ 1+g i=M i*g (i+1) ∧ (M i=128 ∨ M i=2048)) →
    let E := (range L).filter (fun i => i+3<L ∧ M i=M (i+1) ∧ M (i+1)=M (i+2) ∧ M (i+2)≠M (i+3))
    ∀ x : ℕ → ℕ, (∀ j<E.card, x j ∈ E) → (∀ i j : ℕ, i<j → j<E.card → x i<x j) →
    let S₀ (j : ℕ) := ∑ t∈range (x j), ∏ h∈range t, M h
    let d (j : ℕ) := (((S₀ (j+1) : ZMod 7) - S₀ j).val) +
      7*(((S₀ (j+1) : ZMod 17) - S₀ j).val)
    ((range (E.card-2)).filter (fun i => 0 < d i ∧ d i < d (i+1) ∧ d (i+1)%7≠0 ∧
      ∃ h : ℕ, 0 < h ∧ h ≤ 6 ∧ i+1+h < E.card-1 ∧
        (∀ t < h,d (i+1+t)=d (i+1)) ∧ d (i+1+h) < d (i+1))).card ≤ K

/-- Peaks with zero modulo-seven drift and a plateau of at most sixteen gaps. -/
def H2 : Prop := ∀ c : ℕ, Odd c → (∀ p∈c.primeFactors, 2≤c.factorization p) →
  ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
    let b := 2^a*c
    let u := ∏ p∈b.primeFactors,(1+p^b.factorization p)
    5≤a → 4≤S.card → S⊆Icc 3 u → (∀ p∈S, p.Prime ∧ ¬p∣b) →
    u*(∏ p∈S,(1+p))=(2*b)*(∏ p∈S,p) →
    ∀ L : ℕ, ∀ g M : ℕ → ℕ, (∀ i≤L, g i∈S) →
    (∀ i<L, g i%480=223 ∧ 1+g i=M i*g (i+1) ∧ (M i=128 ∨ M i=2048)) →
    let E := (range L).filter (fun i => i+3<L ∧ M i=M (i+1) ∧ M (i+1)=M (i+2) ∧ M (i+2)≠M (i+3))
    ∀ x : ℕ → ℕ, (∀ j<E.card, x j ∈ E) → (∀ i j : ℕ, i<j → j<E.card → x i<x j) →
    let S₀ (j : ℕ) := ∑ t∈range (x j), ∏ h∈range t, M h
    let d (j : ℕ) := (((S₀ (j+1) : ZMod 7) - S₀ j).val) +
      7*(((S₀ (j+1) : ZMod 17) - S₀ j).val)
    ((range (E.card-2)).filter (fun i => 0 < d i ∧ d i < d (i+1) ∧ d (i+1)%7=0 ∧
      ∃ h : ℕ, 0 < h ∧ h ≤ 16 ∧ i+1+h < E.card-1 ∧
        (∀ t < h,d (i+1+t)=d (i+1)) ∧ d (i+1+h) < d (i+1))).card ≤ K

theorem no_between (E : Finset ℕ) (x : ℕ → ℕ) (mem : ∀ j < E.card, x j∈E)
    (inc : ∀ i j : ℕ, i < j → j < E.card → x i < x j) {j y : ℕ} (room : j+1 < E.card)
    (inside : x j < y ∧ y < x (j+1)) : y∉E := by
  intro hy
  have inj : Set.InjOn x (range E.card : Set ℕ) := by
    intro a ha b hb eq
    rcases lt_trichotomy a b with lt|same|gt
    · exact False.elim ((inc a b lt (mem_range.mp hb)).ne eq)
    · exact same
    · exact False.elim ((inc b a gt (mem_range.mp ha)).ne eq.symm)
  have whole : (range E.card).image x=E := by
    apply eq_of_subset_of_card_le
    · exact image_subset_iff.mpr (fun i hi => mem _ (mem_range.mp hi))
    · rw [Finset.card_image_of_injOn inj,card_range]
  obtain ⟨a,ha,eq⟩ := mem_image.mp (whole.symm ▸ hy : y∈(range E.card).image x)
  have ar := mem_range.mp ha
  by_cases right : j+1 < a
  · have := inc _ _ right ar; omega
  by_cases left : a < j
  · have := inc _ _ left (by omega); omega
  rcases (show a=j ∨ a=j+1 by omega) with rfl|rfl <;> omega


theorem count_exits {p K n : ℕ} (pp : 0<p) (v : ℕ → ℕ) (bounded : ∀ i < n, v i < p)
    (budget : ((range (n-1)).filter (fun i => v (i+1) ≤ v i)).card ≤ K) :
    n ≤ p*(K+1) := by
  by_contra! many
  let bad (i : ℕ) := v (i+1) ≤ v i
  have size : p*(K+1) ≤ n-1 := by omega
  obtain ⟨s,room,clear⟩ := OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H2_R1.clean_block bad pp
    ((card_le_card (filter_subset_filter bad (range_mono size))).trans budget)
  have climb (j : ℕ) (hj : j≤p) : j ≤ v (s+j) := by
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      have before := ih (by omega)
      have next : v (s+j) < v (s+j+1) := Nat.lt_of_not_ge (clear j (by omega))
      rw [show s+(j+1)=s+j+1 by omega]
      omega
  have last := climb p le_rfl
  have limit := bounded (s+p) (by omega)
  omega


theorem first_departure (d : ℕ → ℕ) {i j : ℕ} (order : i < j)
    (rise : 0 < d i ∧ d i < d (i+1)) (reset : d j ≤ d i)
    (empty : ∀ k, i < k → k < j → ¬(0 < d k ∧ d k < d (k+1))) :
    ∃ h : ℕ, 0 < h ∧ i+1+h ≤ j ∧ (∀ t < h,d (i+1+t)=d (i+1)) ∧ d (i+1+h) < d (i+1) := by
  let s := i+1
  have room : s ≤ j := by dsimp [s];omega
  have endEq : s+(j-s)=j := by omega
  have ex : ∃ t : ℕ,d (s+t)≠d s := ⟨j-s,by rw [endEq];dsimp only [s];omega⟩
  let h := Nat.find ex
  have diff : d (s+h)≠d s := Nat.find_spec ex
  have cap : h ≤ j-s := Nat.find_min' ex (by rw [endEq];dsimp only [s];omega)
  have pos : 0 < h := Nat.pos_of_ne_zero (fun zero => by rw [zero,add_zero] at diff; exact diff rfl)
  have flat (t : ℕ) (ht : t < h) : d (s+t)=d s := by
    by_contra neq
    exact Nat.find_min ex ht neq
  refine ⟨h,pos,by change s+h ≤ j;omega,flat,?_⟩
  change d (s+h) < d s
  by_contra! up
  have previous := flat (h-1) (by omega)
  have hit := empty (s+(h-1)) (by dsimp [s];omega) (by omega)
  apply hit
  rw [previous,show s+(h-1)+1=s+h by omega]
  exact ⟨by change 0 < d (i+1);omega,by omega⟩

theorem drift_width {p n s h : ℕ} [Fact p.Prime] (v : ℕ → ZMod p) (a k : ZMod p)
    (nonzero : ∀ i < n,a+v i≠0) (room : s+h ≤ n) (nk : k≠0)
    (flat : ∀ t < h, v (s+t+1)-v (s+t)=k) : h < p := by
  by_contra! long
  obtain ⟨j,hj,zero⟩ := OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R1_H1_R1.visits_zero (fun t => a+v (s+t)) k nk
    (fun t ht => by
      have move := sub_eq_iff_eq_add.mp (flat t (by omega))
      rw [show s+(t+1)=s+t+1 by omega,move]
      ring)
  exact nonzero (s+j) (by omega) zero

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  classical
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  intro lower upper c odd factors
  obtain ⟨A,shortPeaks⟩ := lower c odd factors
  obtain ⟨B,longPeaks⟩ := upper c odd factors
  refine ⟨119*(A+B+1),?_⟩
  intro a S b u ha hs inside primes balance L g M member chain E x selected increasing
  let pre (i : ℕ) := ∑ t∈range (x i),∏ h∈range t,M h
  let X (i : ℕ) : ZMod 7 := pre i
  let Y (i : ℕ) : ZMod 17 := pre i
  let d (i : ℕ) := (X (i+1)-X i).val+7*(Y (i+1)-Y i).val
  let R := (range (E.card-2)).filter (fun i => 0 < d i ∧ d i < d (i+1))
  let y (i : ℕ) := if h : i < R.card then R.orderEmbOfFin rfl ⟨i,h⟩ else 0
  have mem (i : ℕ) (hi : i < R.card) : y i∈R := by
    simpa only [y,dif_pos hi] using orderEmbOfFin_mem R rfl ⟨i,hi⟩
  have inc (i j : ℕ) (ij : i < j) (hj : j < R.card) : y i < y j := by
    simp only [y,dif_pos (ij.trans hj),dif_pos hj]
    exact (R.orderEmbOfFin rfl).strictMono ij
  have digit (i : ℕ) : d i < 119 := by
    have := ZMod.val_lt (X (i+1)-X i)
    have := ZMod.val_lt (Y (i+1)-Y i)
    dsimp only [d];omega
  have nz {p : ℕ} [Fact p.Prime] (p2 : p≠2) (small : p < 223) (i : ℕ) (hi : i < E.card) :
      (g 0 : ZMod p)+(pre i : ZMod p)≠0 := by
    have live := mem_range.mp (mem_filter.mp (selected i hi)).1
    have pr := (primes _ (member _ live.le)).1
    have res := (chain _ live).1
    have unit : (g (x i) : ZMod p)≠0 := by
      intro zero
      have same := (Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) pr).mp
        ((ZMod.natCast_eq_zero_iff _ p).mp zero)
      omega
    have val := OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R1_H1_R1.prefix_identity g M (x i) (fun t ht => (chain _ (ht.trans live)).2.1)
    change (∏ t∈range (x i),M t)*g (x i)=g 0+pre i at val
    have cast := congrArg (Nat.cast : ℕ → ZMod p) val
    rw [Nat.cast_mul,Nat.cast_add] at cast
    rw [←cast]
    exact mul_ne_zero (OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R1_H1_R1.binary_prefix_unit p2 M _ (fun t ht => (chain _ (ht.trans live)).2.2)) unit
  let peak (i lim : ℕ) := ∃ h : ℕ, 0 < h ∧ h ≤ lim ∧ i+1+h < E.card-1 ∧
    (∀ t < h,d (i+1+t)=d (i+1)) ∧ d (i+1+h) < d (i+1)
  let Aset := (range (E.card-2)).filter (fun i => 0 < d i ∧ d i < d (i+1) ∧ d (i+1)%7≠0 ∧ peak i 6)
  let Bset := (range (E.card-2)).filter (fun i => 0 < d i ∧ d i < d (i+1) ∧ d (i+1)%7=0 ∧ peak i 16)
  let bad := (range (R.card-1)).filter (fun i => d (y (i+1)) ≤ d (y i))
  have covered (i : ℕ) (hi : i∈bad) : y i∈Aset∪Bset := by
    obtain ⟨memIndex,reset⟩ := mem_filter.mp hi
    have live := mem_range.mp memIndex
    have cur := mem_filter.mp (mem i (by omega))
    have next := mem_filter.mp (mem (i+1) (by omega))
    have nextRoom := mem_range.mp next.1
    have forward := inc i (i+1) (by omega) (by omega)
    have empty (k : ℕ) (lo : y i < k) (high : k < y (i+1)) : ¬(0 < d k ∧ d k < d (k+1)) :=
      fun yes => no_between R y mem inc (by omega) ⟨lo,high⟩ (mem_filter.mpr ⟨mem_range.mpr (by omega),yes⟩)
    obtain ⟨h,hpos,endAt,flat,drop⟩ := first_departure d forward cur.2 reset empty
    let s := y i+1
    let v := X (s+1)-X s
    let w := Y (s+1)-Y s
    have small := ZMod.val_lt v
    have coords (t : ℕ) (ht : t < h) :
        X (s+t+1)-X (s+t)=v ∧ Y (s+t+1)-Y (s+t)=w := by
      have same := flat t ht
      change (X (s+t+1)-X (s+t)).val+7*(Y (s+t+1)-Y (s+t)).val=v.val+7*w.val at same
      have other := ZMod.val_lt (X (s+t+1)-X (s+t))
      constructor
      · apply ZMod.val_injective 7;omega
      · apply ZMod.val_injective 17;omega
    have base : d (y i+1)=v.val+7*w.val := rfl
    have room : s+h ≤ E.card := by dsimp [s];omega
    by_cases zero : v=0
    · have nzW : w≠0 := by
        intro eq
        simp only [zero,eq,ZMod.val_zero,mul_zero,add_zero] at base
        omega
      have length := drift_width Y (g 0) w (fun j hj => nz (p:=17) (by decide) (by decide) j hj)
        room nzW (fun t ht => (coords t ht).2)
      have low : d (y i+1)%7=0 := by simp [base,zero]
      exact mem_union_right _ (mem_filter.mpr ⟨cur.1,cur.2.1,cur.2.2,low,h,hpos,by omega,by omega,flat,drop⟩)
    · have length := drift_width X (g 0) v (fun j hj => nz (p:=7) (by decide) (by decide) j hj)
        room zero (fun t ht => (coords t ht).1)
      have low : d (y i+1)%7≠0 := by
        have off : v.val≠0 := fun hit => zero ((ZMod.val_eq_zero v).mp hit)
        omega
      exact mem_union_left _ (mem_filter.mpr ⟨cur.1,cur.2.1,cur.2.2,low,h,hpos,by omega,by omega,flat,drop⟩)
  have count : bad.card ≤ (Aset∪Bset).card := by
    apply card_le_card_of_injOn y covered
    intro i hi j hj eq
    have a' := mem_range.mp (mem_filter.mp hi).1
    have b' := mem_range.mp (mem_filter.mp hj).1
    rcases lt_trichotomy i j with lt|same|gt
    · exact False.elim ((inc _ _ lt (by omega)).ne eq)
    · exact same
    · exact False.elim ((inc _ _ gt (by omega)).ne eq.symm)
  have first := shortPeaks a S ha hs inside primes balance L g M member chain x selected increasing
  have second := longPeaks a S ha hs inside primes balance L g M member chain x selected increasing
  exact count_exits (by decide : 0 < 119) (fun i=>d (y i)) (fun i _ => digit (y i))
    (count.trans ((card_union_le ..).trans (Nat.add_le_add first second)))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
