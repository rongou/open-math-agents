import OMAReductions.R_oeis_a268084_R1

/-!
# Equality at length 4k+3 implies the general lower bound

The two shapes are the extremizers predicted by the Fraenkel--Paterson--Simpson
conjecture. The hypotheses assert only the shape of a word with exactly k
types; they assume no lower bound for its length or for any other length.

A shortest failure at a multiple of four and its prefix of length one less
have the same set of types. None of the two shapes can be such a prefix.
-/

namespace OMA.R_oeis_a268084_R1_H2_R1

open OMA.S_oeis_a268084

/-- Equality without an abelian square containing both letters. -/
def H1 : Prop :=
  ∀ (k : ℕ) (w : List Bool), w.length = 4*k+3 → numNonequiv w = k →
    (¬∃ u ∈ abSq w, false ∈ u ∧ true ∈ u) →
    ∃ a : Bool, w = List.replicate (2*k+1) a ++ [!a] ++ List.replicate (2*k+1) a

/-- Equality in the presence of an abelian square containing both letters. -/
def H2 : Prop :=
  ∀ (k : ℕ) (w : List Bool), w.length = 4*k+3 → numNonequiv w = k →
    (∃ u ∈ abSq w, false ∈ u ∧ true ∈ u) →
    ∃ a : Bool, w = (List.replicate (2*k+1) [a,!a]).flatten ++ [a]

theorem other_letter {a c : Bool} (hc : c ≠ a) : c = !a := by
  cases a <;> cases c <;> simp_all

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem main : H1 → H2 → OMA.R_oeis_a268084_R1.H2 := by
  classical

  let types (w : List Bool) : Set (Multiset Bool) :=
    ((↑) : List Bool → Multiset Bool) '' abSq w

  have squareSet_finite (w : List Bool) : (abSq w).Finite := by
    apply (w.sublists.toFinset.finite_toSet).subset
    intro u hu
    simpa only [Finset.mem_coe, List.mem_toFinset, List.mem_sublists] using hu.1.sublist

  have types_finite (w : List Bool) : (types w).Finite :=
    (squareSet_finite w).image _

  have nonequiv_le_distinct (w : List Bool) : numNonequiv w ≤ numDistinct w :=
    Set.ncard_image_le (squareSet_finite w)

  have types_mono {u w : List Bool} (hu : u <:+: w) : types u ⊆ types w := by
    rintro _ ⟨s,hs,rfl⟩
    exact ⟨s,⟨hs.1.trans hu,hs.2⟩,rfl⟩

  have nonequiv_mono {u w : List Bool} (hu : u <:+: w) : numNonequiv u ≤ numNonequiv w :=
    Set.ncard_le_ncard (types_mono hu) (types_finite w)

  have minCount_iff (f : List Bool → ℕ) (n k : ℕ) :
      k ≤ sInf {v | ∃ w : List Bool, w.length=n ∧ f w=v} ↔
      ∀ w : List Bool, w.length=n → k ≤ f w := by
    let s : Set ℕ := {v | ∃ w : List Bool, w.length=n ∧ f w=v}
    have hs : s.Nonempty := ⟨_, List.replicate n false, List.length_replicate, rfl⟩
    constructor
    · intro hk w hw
      exact hk.trans (Nat.sInf_le (s:=s) ⟨w,hw,rfl⟩)
    · intro hk
      obtain ⟨w,hw,he⟩ := Nat.sInf_mem hs
      exact he ▸ hk w hw

  have h2_iff_all_types : OMA.R_oeis_a268084_R1.H2 ↔
      ∀ w : List Bool, w.length / 4 ≤ numNonequiv w := by
    constructor
    · intro h w
      by_cases hz : w.length = 0
      · simp [hz]
      exact (minCount_iff numNonequiv w.length _).mp (h w.length (by omega)).2 w rfl
    · intro h n hn
      constructor
      · apply (minCount_iff numDistinct n _).mpr
        intro w hw
        exact hw ▸ (h w).trans (nonequiv_le_distinct w)
      · apply (minCount_iff numNonequiv n _).mpr
        intro w hw
        exact hw ▸ h w

  have h2_iff_four : OMA.R_oeis_a268084_R1.H2 ↔
      ∀ k (w : List Bool), w.length = 4*k → k ≤ numNonequiv w := by
    rw [h2_iff_all_types]
    constructor
    · intro h k w hw
      have hh := h w
      rwa [hw, Nat.mul_div_cancel_left _ (by decide : 0 < 4)] at hh
    · intro h w
      let k := w.length / 4
      have hlen : 4*k ≤ w.length := by dsimp [k]; omega
      exact (h k (w.take (4*k)) (by simp [Nat.min_eq_left hlen])).trans
        (nonequiv_mono (List.take_prefix _ _).isInfix)

  let obstruction (k : ℕ) (w : List Bool) : Prop :=
    w.length = 4*(k+1) ∧ numNonequiv w = k ∧
    ∀ v : List Bool, v <:+: w → 4*k ≤ v.length → v.length < w.length →
      types v = types w

  have obstruction_of_failure (h : ¬OMA.R_oeis_a268084_R1.H2) :
      ∃ k w, obstruction k w := by
    classical
    rw [h2_iff_four] at h
    push Not at h
    let P (k : ℕ) := ∃ w : List Bool, w.length = 4*k ∧ numNonequiv w < k
    have hex : ∃ k, P k := h
    let j := Nat.find hex
    obtain ⟨w,hw,hwlt⟩ := Nat.find_spec hex
    have hj : j ≠ 0 := by change numNonequiv w < j at hwlt; omega
    let k := j-1
    have hjk : j = k+1 := by dsimp [k]; omega
    have hc : ∀ v : List Bool, v.length = 4*k → k ≤ numNonequiv v := by
      intro v hv
      by_contra! hbad
      exact Nat.find_min hex (show k < j by omega) (show P k from ⟨v,hv,hbad⟩)
    have hwlen : w.length = 4*(k+1) := hw.trans (congrArg (4*·) hjk)
    change numNonequiv w < j at hwlt
    have lower (v : List Bool) (hv : 4*k≤v.length) : k ≤ numNonequiv v :=
      (hc (v.take (4*k)) (by simp [Nat.min_eq_left hv])).trans
        (nonequiv_mono (List.take_prefix _ _).isInfix)
    have hweq : numNonequiv w = k := by have := lower w (by omega); omega
    refine ⟨k,w,hwlen,hweq,?_⟩
    intro v hv hlen _
    exact Set.eq_of_subset_of_ncard_le (types_mono hv)
      (show numNonequiv w ≤ numNonequiv v by simpa only [hweq] using lower v hlen) (types_finite w)

  have obstruction_short_squares {k : ℕ} {w u : List Bool}
      (hw : obstruction k w) (hu : u ∈ abSq w) : u.length ≤ 4*k := by
    obtain ⟨hwlen,_,hall⟩ := hw
    let v := w.take (4*k)
    have hvlen : v.length = 4*k := by simp [v, Nat.min_eq_left (show 4*k ≤ w.length by omega)]
    have hsame := hall v (List.take_prefix _ _).isInfix (by omega) (by omega)
    have hm : (↑u : Multiset Bool) ∈ types v := hsame.symm ▸ ⟨u,hu,rfl⟩
    obtain ⟨u',hu',he⟩ := hm
    have hl : u'.length = u.length := congrArg Multiset.card he
    have le := hu'.1.length_le
    omega

  have replicate_square_mem {w : List Bool} (a : Bool) {r i : ℕ}
      (hw : List.replicate r a <:+: w) (hpos : 0 < i) (hi : 2 * i ≤ r) :
      Multiset.replicate (2*i) a ∈ types w := by
    let s := List.replicate (2*i) a
    have hsub : s <:+: List.replicate r a := by
      refine ⟨[],List.replicate (r-2*i) a,?_⟩
      simp [s, Nat.add_sub_of_le hi]
    refine ⟨s,⟨hsub.trans hw, i, hpos, by simp [s], ?_⟩,rfl⟩
    have hr : 2*i-i=i := by omega
    simp [s,List.take_replicate,List.drop_replicate,hr,show min i (2*i) = i by omega]

  /- Opposite constant runs force disjoint families of abelian-square types. -/
  have two_pure_runs {w : List Bool} (a : Bool) {r s : ℕ}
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

  have three_runs (a : Bool) (x y z : ℕ) :
      let w := List.replicate x a ++ List.replicate y (!a) ++ List.replicate z a
      w.length / 4 ≤ numNonequiv w := by
    dsimp only
    let X := List.replicate x a
    let Y := List.replicate y (!a)
    let Z := List.replicate z a
    have hY : Y <:+: X ++ Y ++ Z := ⟨X,Z,by simp⟩
    have hX : X <:+: X ++ Y ++ Z := ⟨[],Y++Z,by simp⟩
    have hZ : Z <:+: X ++ Y ++ Z := ⟨X++Y,[],by simp⟩
    have hx := two_pure_runs a hX hY
    have hz := two_pure_runs a hZ hY
    change x/2+y/2 ≤ numNonequiv (X++Y++Z) at hx
    change z/2+y/2 ≤ numNonequiv (X++Y++Z) at hz
    change (X++Y++Z).length/4 ≤ numNonequiv (X++Y++Z)
    have len : (X++Y++Z).length = x+y+z := by simp [X,Y,Z,Nat.add_assoc]
    rw [len]
    omega

  have chain_factor {v u : List Bool} (hv : v.IsChain (· ≠ ·)) (hu : u <:+: v) :
      u.IsChain (· ≠ ·) := by
    rcases hu with ⟨pre,post,rfl⟩
    exact hv.left_of_append.right_of_append

  have double_is_square (v : List Bool) (hn : 0 < v.length) : IsAbSq (v++v) := by
    refine ⟨v.length,hn,by simp; omega,?_⟩
    simp

  have obstruction_not_double {k : ℕ} {w v : List Bool} (hw : obstruction k w) (he : w=v++v) : False := by
    have hwlen := hw.1
    have hn : 0 < v.length := by rw [he,List.length_append] at hwlen; omega
    have hs : w ∈ abSq w := ⟨⟨[],[],by simp⟩,he ▸ double_is_square v hn⟩
    have hsmall := obstruction_short_squares hw hs
    omega

  have centered_extension {k : ℕ} (a c : Bool) :
      let R := List.replicate (2*k+1) a
      ¬ obstruction k (R ++ [!a] ++ R ++ [c]) := by
    dsimp only
    let R := List.replicate (2*k+1) a
    intro hw
    by_cases hc : c=a
    · subst c
      have rep : R ++ [a] = List.replicate (2*k+2) a := by
        simpa [R] using (List.replicate_add (2*k+1) 1 a).symm
      have ha := three_runs a (2*k+1) 1 (2*k+2)
      have equ : R ++ [!a] ++ R ++ [a] = R ++ List.replicate 1 (!a) ++ List.replicate (2*k+2) a := by
        simpa only [List.replicate_one, List.append_assoc] using congrArg (fun tail => R ++ [!a] ++ tail) rep
      have hcount := hw.2.1
      change numNonequiv (R ++ [!a] ++ R ++ [a]) = k at hcount
      rw [equ] at hcount
      change (R ++ List.replicate 1 (!a) ++ List.replicate (2*k+2) a).length / 4 ≤
        numNonequiv (R ++ List.replicate 1 (!a) ++ List.replicate (2*k+2) a) at ha
      rw [hcount] at ha
      simp [R] at ha
      omega
    · have hother : c = !a := other_letter hc
      subst c
      exact obstruction_not_double (v:=R++[!a]) hw (by simp [R,List.append_assoc])

  have alt_extension {k : ℕ} (a c : Bool) :
      let b := fun (j : ℕ) => (List.replicate j [a,!a]).flatten
      ¬ obstruction k (b (2*k+1) ++ [a] ++ [c]) := by
    let b := fun (j : ℕ) => (List.replicate j [a,!a]).flatten
    change ¬obstruction k (b (2*k+1) ++ [a] ++ [c])
    have hb (i j : ℕ) : b (i+j) = b i ++ b j := by simp only [b,List.replicate_add,List.flatten_append]
    have hc (j : ℕ) : ∃ tail, b j ++ [a] = a::tail ∧ (a::tail).IsChain (· ≠ ·) := by
      induction j with
      | zero => exact ⟨[],rfl,.singleton _⟩
      | succ j ih =>
        obtain ⟨tail,he,hchain⟩ := ih
        refine ⟨(!a)::a::tail,?_,?_⟩
        · rw [show j+1=1+j by omega,hb,List.append_assoc,he]
          rfl
        · rw [List.isChain_cons_cons,List.isChain_cons_cons]
          exact ⟨by cases a <;> decide,by cases a <;> decide,hchain⟩
    intro hw
    by_cases hlast : c = a
    · subst c
      let v := b (2*k+1) ++ [a]
      have hl : v.length = 4*k+3 := by
        have := hw.1
        change (v++[a]).length = _ at this
        simp only [List.length_append,List.length_singleton] at this
        omega
      have heq : types v = types (v++[a]) := hw.2.2 v (show v <:+: v++[a] from ⟨[],[a],by simp⟩)
        (by omega) (show v.length < (v++[a]).length by simp)
      have hd : [a,a] <:+: (v++[a]) := ⟨b (2*k+1),[],by simp [v,List.append_assoc]⟩
      have hm : (([a,a] : List Bool) : Multiset Bool) ∈ types v := by
        rw [heq]
        exact ⟨[a,a],⟨hd,double_is_square [a] (by simp)⟩,rfl⟩
      obtain ⟨s,hs,he⟩ := hm
      have hu : s = List.replicate 2 a := List.perm_replicate.mp (Multiset.coe_eq_coe.mp he)
      change s = [a,a] at hu
      subst s
      obtain ⟨tail,ht,hchain⟩ := hc (2*k+1)
      have hv : v.IsChain (· ≠ ·) := by change (b (2*k+1) ++ [a]).IsChain _; rwa [ht]
      exact (List.isChain_pair.mp (chain_factor hv hs.1)) rfl
    · have hother : c = !a := other_letter hlast
      subst c
      apply obstruction_not_double (v:=b (k+1)) hw
      calc
        _ = b ((2*k+1)+1) := by rw [hb (2*k+1) 1]; simp only [List.append_assoc]; rfl
        _ = b (k+1) ++ b (k+1) := by rw [← hb]; congr 1; omega

  intro h1 h2
  by_contra hfail
  obtain ⟨k,w,hw⟩ := obstruction_of_failure hfail
  obtain ⟨v,c,rfl⟩ : ∃ (v : List Bool) (c : Bool), w=v++[c] := by
    have hne : w≠[] := by have := hw.1; rintro rfl; simp at this
    exact ⟨w.dropLast,w.getLast hne,(List.dropLast_append_getLast hne).symm⟩
  have hvlen : v.length = 4*k+3 := by
    have hlen := hw.1
    simp only [List.length_append,List.length_singleton] at hlen
    omega
  have hvset : types v = types (v++[c]) := hw.2.2 v
    (show v <:+: v++[c] from ⟨[],[c],by simp⟩) (by omega) (by simp)
  have hvcount : numNonequiv v = k := (congrArg Set.ncard hvset).trans hw.2.1
  by_cases hm : ∃ u ∈ abSq v, false ∈ u ∧ true ∈ u
  · obtain ⟨a,rfl⟩ := h2 k v hvlen hvcount hm
    exact alt_extension a c hw
  · obtain ⟨a,rfl⟩ := h1 k v hvlen hvcount hm
    exact centered_extension a c hw

end OMA.R_oeis_a268084_R1_H2_R1
