import OMAStatements.S_oeis_a046160
import Mathlib

namespace OMA.R_oeis_a046160_R1
open OMA.S_oeis_a046160

private def unitRow (a : Fin 5) : Column := fun j => if j=a then 1 else 0
private def fire (u : Column) (i : Fin 5) : Column := fun j =>
  if j=i then -u i else u j + u i

private theorem fire_twice (u : Column) (i : Fin 5) : fire (fire u i) i = u := by
  funext j
  by_cases h : j=i <;> simp [fire,h]

private theorem fire_zero (u : Column) {i : Fin 5} (h : u i=0) : fire u i = u := by
  funext j
  by_cases e : j=i <;> simp [fire,e,h]

private theorem braid (u : Column) {i j : Fin 5} (h : i≠j) :
    fire (fire (fire u i) j) i = fire (fire (fire u j) i) j := by
  funext k
  have hj : j ≠ i := Ne.symm h
  by_cases a:k=i <;> by_cases b:k=j <;> simp_all [fire] <;> ring

private inductive Asc (a : Fin 5) : ℕ → Column → Prop
  | base : Asc a 0 (unitRow a)
  | step {n u} (i : Fin 5) : Asc a n u → 0 < u i → Asc a (n+1) (fire u i)

/-- A negative firing from an ascending path can be reached by a shorter ascending path. -/
private theorem exchange (a : Fin 5) (n : ℕ) : ∀ (u : Column), Asc a n u →
    ∀ i, u i < 0 → ∃ t < n, Asc a t (fire u i) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro u hu i hi
    cases hu with
    | base => by_cases e:i=a <;> simp [unitRow,e] at hi
    | @step k v j hv hj =>
      by_cases he : j=i
      · subst j
        exact ⟨k,by omega,by simpa [fire_twice] using hv⟩
      · have neg : v i + v j < 0 := by simpa [fire, Ne.symm he] using hi
        have hvi : v i < 0 := by omega
        obtain ⟨t,ht,htv⟩ := ih k (by omega) v hv i hvi
        have hj' : fire v i j < 0 := by simpa [fire,he,add_comm] using neg
        obtain ⟨s,hs,hsv⟩ := ih t (by omega) (fire v i) htv j hj'
        have hpos : 0 < fire (fire v i) j i := by
          simp [fire,he,Ne.symm he]; omega
        have hpos' : 0 < fire (fire (fire v i) j) i j := by
          simp [fire,he,Ne.symm he]; omega
        refine ⟨s+2,by omega,?_⟩
        have hr := Asc.step j (Asc.step i hsv hpos) hpos'
        rw [braid v (Ne.symm he),fire_twice] at hr
        exact hr

private def rowAfter (a : Fin 5) : List (Fin 5) → Column
  | [] => unitRow a
  | i :: w => fire (rowAfter a w) i

private theorem accessible (a : Fin 5) (w : List (Fin 5)) : ∃ n, Asc a n (rowAfter a w) := by
  induction w with
  | nil => exact ⟨0,.base⟩
  | cons i w ih =>
    obtain ⟨n,hn⟩ := ih
    rcases lt_trichotomy (rowAfter a w i) 0 with h|h|h
    · obtain ⟨t,_,ht⟩ := exchange a n _ hn i h
      exact ⟨t,ht⟩
    · exact ⟨n,by simpa [rowAfter,fire_zero _ h] using hn⟩
    · exact ⟨n+1,.step i hn h⟩

private def pair (u c : Column) : ℤ := u 0*c 0 + u 1*c 1 + u 2*c 2 + u 3*c 3 + u 4*c 4
private def total (c : Column) : ℤ := c 0 + c 1 + c 2 + c 3 + c 4

private theorem pair_fire (u c : Column) (i : Fin 5) :
    pair (fire u i) c = pair u c + u i*(total c-3*c i) := by
  fin_cases i <;> simp +decide [pair,fire,total] <;> ring

private theorem dual (u c : Column) (i : Fin 5) : pair (fire u i) c = pair u (reflect c i) := by
  fin_cases i <;> simp +decide [pair,fire,reflect,Function.update] <;> ring

private theorem pair_unit (a : Fin 5) (c : Column) : pair (unitRow a) c = c a := by
  fin_cases a <;> simp +decide [unitRow,pair]

private theorem col_append (c : Column) (a b : List (Fin 5)) :
    columnAfter c (a++b) = columnAfter (columnAfter c b) a := by
  induction a with
  | nil => rfl
  | cons i a ih => simp only [List.cons_append,columnAfter,ih]

private theorem pair_after (a : Fin 5) (w : List (Fin 5)) (c : Column) :
    pair (rowAfter a w) c = columnAfter c w.reverse a := by
  induction w generalizing c with
  | nil => exact pair_unit a c
  | cons i w ih =>
    rw [rowAfter, dual, ih]
    rw [List.reverse_cons,col_append]
    rfl


private theorem pair_gain (a : Fin 5) {n : ℕ} {u : Column} (path : Asc a n u) :
    (pair u bends) % 3 = (bends a) % 3 ∧
    pair u weightedHeights - weightedHeights a ≤ pair u bends - bends a ∧
    weightedHeights a - pair u weightedHeights ≤ pair u bends - bends a := by
  induction path with
  | base => simp only [pair_unit,sub_self,le_refl,and_self]
  | @step n u i path h ih =>
    obtain ⟨hm,h1,h2⟩ := ih
    rw [pair_fire,pair_fire]
    fin_cases i <;>
      norm_num +decide [total,bends,weightedHeights] at * <;> omega

private theorem necessary {b : ℤ} (ho : occursOffPlane b) :
    0 < b ∧ b ≠ 3 ∧ (b%3=0 ∨ b%3=2) := by
  obtain ⟨w,a,hw,hh⟩ := ho
  obtain ⟨n,path⟩ := accessible a w.reverse
  have gain := pair_gain a path
  simp only [pair_after,List.reverse_reverse,hw] at gain
  fin_cases a <;>
    norm_num +decide [bends,weightedHeights] at gain hh <;> omega

private def debt (u : Column) : ℤ :=
  (if u 3 < 0 then 1 else 0) + (if u 4 < 0 then 1 else 0) +
  (if u 3 + u 4 < 0 then 1 else 0)

private theorem debt_bounds (u : Column) : 0 ≤ debt u ∧ debt u ≤ 3 := by
  unfold debt
  split_ifs <;> omega

private theorem debt_at_zero_cost (u : Column) (i : Fin 5) (hi : i=3 ∨ i=4) (h : 0<u i) :
    debt (fire u i) = debt u + 1 := by
  rcases hi with rfl|rfl <;>
    simp +decide [debt,fire] <;> split_ifs <;> omega

private theorem depth_bound (a : Fin 5) {n : ℕ} {u : Column} (path : Asc a n u) :
    3*(n:ℤ) ≤ 4*(pair u bends - bends a) + 3*debt u := by
  induction path with
  | base =>
    rw [pair_unit]
    have := debt_bounds (unitRow a)
    omega
  | @step n u i path h ih =>
    rw [Nat.cast_succ,pair_fire]
    by_cases hi : i=3 ∨ i=4
    · rw [debt_at_zero_cost u i hi h]
      have hz : total bends - 3*bends i = 0 := by rcases hi with rfl|rfl <;> decide
      rw [hz]; omega
    · have b1 := debt_bounds u
      have b2 := debt_bounds (fire u i)
      fin_cases i <;> norm_num +decide [total,bends] at * <;> omega

private theorem word_of_asc {a : Fin 5} {n : ℕ} {u : Column} (h : Asc a n u) :
    ∃ w : List (Fin 5), w.length=n ∧ rowAfter a w=u := by
  induction h with
  | base => exact ⟨[],rfl,rfl⟩
  | step i _ _ ih =>
    obtain ⟨w,hw,rfl⟩ := ih
    exact ⟨i::w,by simp [hw],rfl⟩

private theorem short_word (w : List (Fin 5)) (a : Fin 5) :
    ∃ v : List (Fin 5), 3*(v.length:ℤ) ≤ 4*(columnAfter bends w a+1)+9 ∧
      ∀ c, columnAfter c v a = columnAfter c w a := by
  obtain ⟨n,path⟩ := accessible a w.reverse
  obtain ⟨v,hv,he⟩ := word_of_asc path
  have hb := depth_bound a path
  have hd := (debt_bounds (rowAfter a w.reverse)).2
  have low : -1 ≤ bends a := by fin_cases a <;> decide
  simp only [pair_after,List.reverse_reverse] at hb
  refine ⟨v.reverse,by rw [List.length_reverse,hv]; omega,?_⟩
  intro c
  rw [← pair_after,he,pair_after,List.reverse_reverse]


private def tag (t : Option (Fin 5)) : Column := fun j => if t = some j then 1 else 3

private theorem tag_rule : ∀ (t : Option (Fin 5)) (i j : Fin 5),
    (reflect (tag t) i j)%4 = tag (Equiv.swap none (some i) t) j := by decide

private def tagAfter : List (Fin 5) → Option (Fin 5) → Option (Fin 5)
  | [], t => t
  | i::w, t => Equiv.swap none (some i) (tagAfter w t)

private theorem tag_injective (w : List (Fin 5)) : Function.Injective (tagAfter w) := by
  induction w with
  | nil => exact fun _ _ h => h
  | cons i w ih => exact (Equiv.swap none (some i)).injective.comp ih

private theorem mod_reflect (x y : Column) (h : ∀ j, x j % 4 = y j % 4) (i j : Fin 5) :
    reflect x i j % 4 = reflect y i j % 4 := by
  by_cases he:j=i
  · subst j
    simp only [reflect,Function.update_self]
    have h0:=h 0; have h1:=h 1; have h2:=h 2; have h3:=h 3; have h4:=h 4
    have hi:=h i
    omega
  · simp [reflect,he,h]

private theorem tag_invariant (c : Column) (t : Option (Fin 5))
    (h : ∀ j, c j % 4 = tag t j) (w : List (Fin 5)) (j : Fin 5) :
    (columnAfter c w j)%4 = tag (tagAfter w t) j := by
  induction w generalizing j with
  | nil => exact h j
  | cons i w ih =>
    change (reflect (columnAfter c w) i j)%4 = tag (Equiv.swap none (some i) (tagAfter w t)) j
    rw [← tag_rule (tagAfter w t) i j]
    apply mod_reflect
    intro k
    rw [ih]
    unfold tag
    split <;> decide

private theorem plane_residue (w : List (Fin 5)) (a : Fin 5)
    (hz : columnAfter weightedHeights w a = 0) : columnAfter bends w a % 4 = 3 := by
  let plus : Column := fun j => bends j + weightedHeights j
  let minus : Column := fun j => bends j - weightedHeights j
  have hp0 : ∀ j, plus j % 4 = tag (some 2) j := by decide
  have hm0 : ∀ j, minus j % 4 = tag (some 1) j := by decide
  have hp := tag_invariant plus (some 2) hp0 w a
  have hm := tag_invariant minus (some 1) hm0 w a
  have eval (c : Column) : columnAfter c w a = pair (rowAfter a w.reverse) c := by
    rw [pair_after,List.reverse_reverse]
  have hp' : columnAfter plus w a = columnAfter bends w a + columnAfter weightedHeights w a := by
    simp only [eval,plus,pair]; ring
  have hm' : columnAfter minus w a = columnAfter bends w a - columnAfter weightedHeights w a := by
    simp only [eval,minus,pair]; ring
  rw [hp',hz,add_zero] at hp
  rw [hm',hz,sub_zero] at hm
  have hne : tagAfter w (some 2) ≠ tagAfter w (some 1) :=
    (tag_injective w).ne (by decide)
  unfold tag at hp hm
  split at hp <;> split at hm <;> simp_all

private theorem bend_residue (w : List (Fin 5)) (a : Fin 5) :
    columnAfter bends w a % 3 = 0 ∨ columnAfter bends w a % 3 = 2 := by
  obtain ⟨n,path⟩ := accessible a w.reverse
  have hm := (pair_gain a path).1
  simp only [pair_after,List.reverse_reverse] at hm
  rw [hm]
  fin_cases a <;> decide

/-- Finite unrestricted bend search. The two height columns are unnecessary here. -/
def H1 : Prop :=
  ∀ b : ℤ, 0 < b → b ≠ 3 → (b%3=0 ∨ b%3=2) →
    ∃ (w : List (Fin 5)) (i : Fin 5), 3*(w.length:ℤ) ≤ 4*(b+1)+9 ∧ columnAfter bends w i = b

/-- Only bends already realized on the equator need a second representative. -/
def H2 : Prop :=
  ∀ (w : List (Fin 5)) (i : Fin 5), columnAfter weightedHeights w i = 0 →
    3 < columnAfter bends w i → columnAfter bends w i % 4 = 3 →
    ∃ (v : List (Fin 5)) (j : Fin 5), 3*(v.length:ℤ) ≤ 4*(columnAfter bends w i+1)+9 ∧
      columnAfter bends v j = columnAfter bends w i ∧ columnAfter weightedHeights v j ≠ 0

theorem criteria_iff : (type_of% @OMA.S_oeis_a046160.main) ↔ H1 ∧ H2 := by
  constructor
  · intro full
    constructor
    · intro b hb h3 hm
      obtain ⟨w,a,hw,_⟩ := (full b).mpr ⟨hb,h3,hm⟩
      obtain ⟨v,hv,he⟩ := short_word w a
      exact ⟨v,a,hw ▸ hv,(he bends).trans hw⟩
    · intro w a _ hb _
      obtain ⟨v,j,hv,hh⟩ := (full _).mpr ⟨by omega,by omega,bend_residue w a⟩
      obtain ⟨t,ht,he⟩ := short_word v j
      exact ⟨t,j,hv ▸ ht,(he bends).trans hv,(he weightedHeights) ▸ hh⟩
  · rintro ⟨unrestricted,equatorial⟩ b
    refine ⟨necessary,?_⟩
    rintro ⟨hb,h3,hm⟩
    obtain ⟨w,a,_,hw⟩ := unrestricted b hb h3 hm
    by_cases hz : columnAfter weightedHeights w a=0
    · have hr := plane_residue w a hz
      have hbig : 3 < columnAfter bends w a := by omega
      obtain ⟨v,j,_,hv,hh⟩ := equatorial w a hz hbig hr
      exact ⟨v,j,hv.trans hw,hh⟩
    · exact ⟨w,a,hw,hz⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a046160.main := by
  intro h₁ h₂
  exact criteria_iff.mpr ⟨h₁,h₂⟩

end OMA.R_oeis_a046160_R1
