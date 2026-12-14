import OMAReductions.R_oeis_a268084_R1_H2_R1

/-!
# Equality without a mixed abelian square

A word with no abelian square containing both letters has at most four
maximal constant runs. In the four-run case each outer run is strictly
shorter than the inner run of the same letter. The monochromatic-square
count then forces every equality word of length 4k+3 to be centered.
-/

namespace AbelianSquareObstruction

open OMA.S_oeis_a268084

def types (w : List Bool) : Set (Multiset Bool) :=
  ((↑) : List Bool → Multiset Bool) '' abSq w

theorem squareSet_finite (w : List Bool) : (abSq w).Finite := by
  apply (w.sublists.toFinset.finite_toSet).subset
  intro u hu
  simpa only [Finset.mem_coe, List.mem_toFinset, List.mem_sublists] using hu.1.sublist

theorem types_finite (w : List Bool) : (types w).Finite :=
  (squareSet_finite w).image _

theorem replicate_square_mem {w : List Bool} (a : Bool) {r i : ℕ}
    (hw : List.replicate r a <:+: w) (hpos : 0 < i) (hi : 2 * i ≤ r) :
    Multiset.replicate (2*i) a ∈ types w := by
  let s := List.replicate (2*i) a
  have hsub : s <:+: List.replicate r a := by
    refine ⟨[],List.replicate (r-2*i) a,?_⟩
    simp [s, Nat.add_sub_of_le hi]
  refine ⟨s,⟨hsub.trans hw, i, hpos, by simp [s], ?_⟩,rfl⟩
  have hr : 2*i-i=i := by omega
  simp [s,List.take_replicate,List.drop_replicate,hr,show min i (2*i) = i by omega]

/-- Opposite constant runs force disjoint families of abelian-square types. -/
theorem two_pure_runs {w : List Bool} (a : Bool) {r s : ℕ}
    (hr : List.replicate r a <:+: w) (hs : List.replicate s (!a) <:+: w) :
    r/2 + s/2 ≤ numNonequiv w := by
  classical
  let t (i : ℕ) := if i < r/2 then Multiset.replicate (2*(i+1)) a
    else Multiset.replicate (2*(i-r/2+1)) (!a)
  let I := Finset.range (r/2+s/2)
  have ing (i : ℕ) (hi : i∈I) : t i ∈ types w := by
    have hu : i < r/2+s/2 := Finset.mem_range.mp hi
    by_cases hh : i < r/2
    · simp only [t, if_pos hh]
      exact replicate_square_mem (i:=i+1) a hr (by omega) (by omega)
    · simp only [t, if_neg hh]
      exact replicate_square_mem (i:=i-r/2+1) (!a) hs (by omega) (by omega)
  have hinj : Set.InjOn t (I : Set ℕ) := by
    intro i _ j _ he
    have hv := congrArg (Multiset.count a) he
    have hc := congrArg Multiset.card he
    have hna : (!a) ≠ a := by cases a <;> decide
    by_cases hi : i < r/2 <;> by_cases hj : j < r/2 <;>
      simp only [t,hi,hj,if_true,if_false,Multiset.count_replicate,
        if_neg hna,Multiset.card_replicate] at hv hc <;> omega
  have hind : ((I.image t : Finset _) : Set _) ⊆ types w := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact ing i hi
  have bound := Set.ncard_le_ncard hind (types_finite w)
  rwa [Set.ncard_coe_finset, Finset.card_image_iff.mpr hinj, Finset.card_range] at bound

end AbelianSquareObstruction

namespace AbelianUnaryCenter
open OMA.S_oeis_a268084 AbelianSquareObstruction

private abbrev R (a : Bool) (n : ℕ) := List.replicate n a
private def four (a : Bool) (x y z t : ℕ) :=
  R a x ++ R (!a) y ++ R a z ++ R (!a) t

private theorem trim {a : Bool} {x y z t p q : ℕ} (hx : p≤x) (ht : q≤t) :
    four a p y z q <:+: four a x y z t := by
  refine ⟨R a (x-p), R (!a) (t-q), ?_⟩
  have ha : R a (x-p) ++ R a p = R a x := by rw [← List.replicate_add]; congr 1; omega
  have hb : R (!a) q ++ R (!a) (t-q) = R (!a) t := by rw [← List.replicate_add]; congr 1; omega
  simpa only [four,List.append_assoc] using
    congrArg₂ (fun left right => left ++ R (!a) y ++ R a z ++ right) ha hb

private theorem joined {s v : List Bool} (hp : 0<s.length) (hperm : s.Perm v) :
    IsAbSq (s++v) := by
  refine ⟨s.length,hp,?_,?_⟩
  · simp only [List.length_append]; have := hperm.length_eq; omega
  · simpa using hperm

private theorem at_right (a : Bool) {y z : ℕ} (hy : 0<y) (hz : 0<z) :
    IsAbSq (four a (z%2) y z y) := by
  let e := z%2
  let h := z/2
  let b := !a
  let s := R a e ++ R b y ++ R a h
  let v := R a (e+h) ++ R b y
  have sz : z = h+(e+h) := by dsimp [e,h]; omega
  have rep : R a z = R a h ++ R a (e+h) := by
    change List.replicate z a = List.replicate h a ++ List.replicate (e+h) a
    rw [←List.replicate_add,sz]
  have split : four a e y z y = s ++ v := by
    rw [four,rep]
    simp only [s,v,b,List.append_assoc]
  rw [show z%2=e by rfl,split]
  apply joined
  · simp [s]; omega
  · apply List.perm_iff_count.mpr
    intro c
    simp only [s,v,R,List.count_append,List.count_replicate]
    split_ifs <;> omega

private theorem at_left (a : Bool) {y z : ℕ} (hy : 0<y) (hz : 0<z) :
    IsAbSq (four a z y z (y%2)) := by
  let e := y%2
  let h := y/2
  let b := !a
  let s := R a z ++ R b (h+e)
  let v := R b h ++ R a z ++ R b e
  have sy : y = (h+e)+h := by dsimp [e,h]; omega
  have rep : R (!a) y = R (!a) (h+e) ++ R (!a) h := by
    change List.replicate y (!a) = List.replicate (h+e) (!a) ++ List.replicate h (!a)
    rw [←List.replicate_add,sy]
  have split : four a z y z e = s ++ v := by
    rw [four,rep]
    simp only [s,v,b,List.append_assoc]
  rw [show y%2=e by rfl,split]
  apply joined
  · simp [s]; omega
  · apply List.perm_iff_count.mpr
    intro c
    simp only [s,v,R,List.count_append,List.count_replicate]
    split_ifs <;> omega

private theorem both (a : Bool) {x y z t : ℕ} (hy : 0<y) (hz : 0<z) :
    false ∈ four a x y z t ∧ true ∈ four a x y z t := by
  have a_mem : a ∈ R a z := List.mem_replicate.mpr ⟨by omega,rfl⟩
  have b_mem : (!a) ∈ R (!a) y := List.mem_replicate.mpr ⟨by omega,rfl⟩
  cases a <;> simp_all [four,List.mem_append, Bool.not_true, Bool.not_false]

private theorem inequalities {w : List Bool}
    (hu : ¬ ∃ u ∈ abSq w, false ∈ u ∧ true ∈ u)
    {a : Bool} {x y z t : ℕ} (hx : 0<x) (hy : 0<y) (hz : 0<z) (ht : 0<t)
    (hf : four a x y z t <:+: w) : x<z ∧ t<y := by
  constructor
  · by_contra! bad
    exact hu ⟨_,⟨(trim bad (by omega : y%2≤t)).trans hf,at_left a hy hz⟩,both a hy hz⟩
  · by_contra! bad
    exact hu ⟨_,⟨(trim (by omega : z%2≤x) bad).trans hf,at_right a hy hz⟩,both a hy hz⟩

private theorem split_run (a : Bool) (u : List Bool) :
    ∃ x v, 0<x ∧ a::u = R a x ++ v ∧ (v=[] ∨ ∃ s, v=(!a)::s) := by
  induction u with
  | nil => exact ⟨1,[],by decide,by simp [R],Or.inl rfl⟩
  | cons b u ih =>
    by_cases h : b=a
    · subst b
      obtain ⟨x,v,hx,hv,ht⟩ := ih
      exact ⟨x+1,v,by omega,by simpa [R,List.replicate_succ] using congrArg (List.cons a) hv,ht⟩
    · have hb : b = !a := by cases a <;> cases b <;> simp_all
      exact ⟨1,b::u,by decide,by simp [R],Or.inr ⟨u,by rw [hb]⟩⟩

private theorem from_three {w : List Bool} {k : ℕ} (hlen : w.length = 4*k+3)
    (hc : numNonequiv w = k) (a : Bool) (x y z : ℕ)
    (eqw : w=R a x ++ R (!a) y ++ R a z) :
    ∃ a : Bool, w=R a (2*k+1) ++ [!a] ++ R a (2*k+1) := by
  have ha : R a x <:+: w := ⟨[],R (!a) y++R a z,by simp [eqw,List.append_assoc]⟩
  have hb : R (!a) y <:+: w := ⟨R a x,R a z,by simp [eqw]⟩
  have hd : R a z <:+: w := ⟨R a x++R (!a) y,[],by simp [eqw]⟩
  have h1 := two_pure_runs a ha hb
  have h2 := two_pure_runs a hd hb
  have len : w.length=x+y+z := by simp [eqw,R,Nat.add_assoc]
  have yh : y=1 := by omega
  have xh : x=2*k+1 := by omega
  have zh : z=2*k+1 := by omega
  exact ⟨a,by simpa [xh,yh,zh,R] using eqw⟩

theorem centered_of_all_unary {k : ℕ} {w : List Bool} (hlen : w.length=4*k+3)
    (hc : numNonequiv w=k) (hu : ¬∃ u ∈ abSq w, false ∈ u ∧ true ∈ u) :
    ∃ a : Bool, w=List.replicate (2*k+1) a ++ [!a] ++ List.replicate (2*k+1) a := by
  obtain ⟨a,u,hw⟩ : ∃ a u,w=a::u := by cases w with
    | nil => simp at hlen
    | cons a u => exact ⟨a,u,rfl⟩
  obtain ⟨x,v,hx,e1,t1⟩ := split_run a u
  rcases t1 with nil1|⟨u2,e2⟩
  · apply from_three hlen hc a x 0 0
    simpa [hw,e1,nil1,R]
  obtain ⟨y,v2,hy,e3,t2⟩ := split_run (!a) u2
  rcases t2 with nil2|⟨u3,e4⟩
  · apply from_three hlen hc a x y 0
    simp [hw,e1,e2,e3,nil2,R]
  simp only [Bool.not_not] at e4
  obtain ⟨z,v3,hz,e5,t3⟩ := split_run a u3
  rcases t3 with nil3|⟨u4,e6⟩
  · apply from_three hlen hc a x y z
    simp [hw,e1,e2,e3,e4,e5,nil3,List.append_assoc]
  obtain ⟨t,v4,ht,e7,t4⟩ := split_run (!a) u4
  have ew : w=four a x y z t ++ v4 := by
    simp [hw,e1,e2,e3,e4,e5,e6,e7,four,List.append_assoc]
  have hf : four a x y z t <:+: w := ⟨[],v4,by simp [ew]⟩
  obtain ⟨hxz,hty⟩ := inequalities hu hx hy hz ht hf
  rcases t4 with nil4|⟨u5,e8⟩
  · have es : w=four a x y z t := by simpa [nil4] using ew
    have hr : R a z <:+: w := ⟨R a x++R (!a) y,R (!a) t,by simp [es,four]⟩
    have hs : R (!a) y <:+: w := ⟨R a x,R a z++R (!a) t,by simp [es,four,List.append_assoc]⟩
    have hh := two_pure_runs a hr hs
    have len : w.length=x+y+z+t := by simp [es,four,R,Nat.add_assoc]
    omega
  simp only [Bool.not_not] at e8
  obtain ⟨p,v5,hp,e9,_⟩ := split_run a u5
  have hs : four (!a) y z t p <:+: w := by
    refine ⟨R a x,v5,?_⟩
    simp [ew,four,e8,e9,List.append_assoc]
  have hb := (inequalities hu hy hz ht hp hs).1
  omega

end AbelianUnaryCenter


theorem OMA.solution : OMA.R_oeis_a268084_R1_H2_R1.H1 := by
  intro k w hlen hc hu
  exact AbelianUnaryCenter.centered_of_all_unary hlen hc hu
