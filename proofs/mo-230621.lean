import OMAStatements.S_mo_230621
import Mathlib

open OMA.S_mo_230621
namespace OMA.P_mo_230621

def cut (X : ConstructibleSpace) (A : X.CSet) (L : List (Int × X.CSet)) :=
  L.map fun (a, W) => (a, X.inter W A)

def scale (X : ConstructibleSpace) (a : Int) (L : List (Int × X.CSet)) :=
  L.map fun (b, W) => (a*b, W)

lemma cut_eval (X : ConstructibleSpace) (A : X.CSet) (L : List (Int × X.CSet)) (x : X.Pt) :
    evalComb X (cut X A L) x = if X.mem A x then evalComb X L x else 0 := by
  induction L with
  | nil => simp [cut, evalComb]
  | cons p L ih =>
    obtain ⟨a,W⟩ := p
    change (if X.mem (X.inter W A) x then a else 0) + evalComb X (cut X A L) x = _
    rw [X.mem_inter, ih]
    cases h : X.mem A x <;> simp [h, evalComb]

lemma split_cut (X : ConstructibleSpace) (A B : X.CSet) (L : List (Int × X.CSet)) :
    eulerIntegral X (cut X A L) =
      eulerIntegral X (cut X (X.inter A B) L) + eulerIntegral X (cut X (X.diff A B) L) := by
  induction L with
  | nil => simp [cut, eulerIntegral]
  | cons p L ih =>
    obtain ⟨a,W⟩ := p
    have h₁ : X.chi (X.inter (X.inter W A) B) = X.chi (X.inter W (X.inter A B)) :=
      X.chi_ext _ _ fun x => by simp [X.mem_inter, Bool.and_assoc]
    have h₂ : X.chi (X.diff (X.inter W A) B) = X.chi (X.inter W (X.diff A B)) :=
      X.chi_ext _ _ fun x => by simp [X.mem_inter, X.mem_diff, Bool.and_assoc]
    have hs := X.chi_split (X.inter W A) B
    rw [h₁,h₂] at hs
    change a * X.chi (X.inter W A) + eulerIntegral X (cut X A L) =
      (a * X.chi (X.inter W (X.inter A B)) + eulerIntegral X (cut X (X.inter A B) L)) +
      (a * X.chi (X.inter W (X.diff A B)) + eulerIntegral X (cut X (X.diff A B) L))
    rw [ih, hs]
    ring

lemma const_cut (X : ConstructibleSpace) (L : List (Int × X.CSet)) (A : X.CSet) (c : Int)
    (h : ∀ x, X.mem A x = true → evalComb X L x = c) :
    eulerIntegral X (cut X A L) = c * X.chi A := by
  induction L generalizing A c with
  | nil =>
    by_cases hc : c = 0
    · simp [cut, eulerIntegral, hc]
    · have he : X.chi A = 0 := X.chi_empty_of_forall_false A (fun x => by
        cases hx : X.mem A x
        · rfl
        · exact (hc ((h x hx).symm)).elim)
      simp [cut, eulerIntegral, he]
  | cons p L ih =>
    obtain ⟨a,W⟩ := p
    have h₁ (x : X.Pt) (hx : X.mem (X.inter A W) x = true) : evalComb X L x = c-a := by
      simp [X.mem_inter] at hx
      have hh := h x hx.1
      simp [evalComb, hx.2] at hh
      omega
    have h₂ (x : X.Pt) (hx : X.mem (X.diff A W) x = true) : evalComb X L x = c := by
      simp [X.mem_diff] at hx
      simpa [evalComb, hx.2] using h x hx.1
    have hh : X.chi (X.inter W A) = X.chi (X.inter A W) := X.chi_ext _ _ fun x => by
      simp [X.mem_inter, Bool.and_comm]
    change a * X.chi (X.inter W A) + eulerIntegral X (cut X A L) = c * X.chi A
    rw [hh, split_cut X A W L, ih _ _ h₁, ih _ _ h₂, X.chi_split A W]
    ring

lemma univ_cut (X : ConstructibleSpace) (L : List (Int × X.CSet)) :
    eulerIntegral X (cut X X.univ L) = eulerIntegral X L := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    obtain ⟨a,W⟩ := p
    have hh : X.chi (X.inter W X.univ) = X.chi W := X.chi_ext _ _ fun x => by
      simp [X.mem_inter, X.mem_univ]
    change a * X.chi (X.inter W X.univ) + eulerIntegral X (cut X X.univ L) = _
    rw [hh, ih]
    rfl

lemma eval_app (X : ConstructibleSpace) (L M : List (Int × X.CSet)) (x : X.Pt) :
    evalComb X (L ++ M) x = evalComb X L x + evalComb X M x := by
  induction L with
  | nil => simp [evalComb]
  | cons p L ih => obtain ⟨a,W⟩ := p; simp [evalComb, ih, add_assoc]

lemma int_app (X : ConstructibleSpace) (L M : List (Int × X.CSet)) :
    eulerIntegral X (L ++ M) = eulerIntegral X L + eulerIntegral X M := by
  induction L with
  | nil => simp [eulerIntegral]
  | cons p L ih => obtain ⟨a,W⟩ := p; simp [eulerIntegral, ih, add_assoc]

lemma eval_scale (X : ConstructibleSpace) (a : Int) (L : List (Int × X.CSet)) (x : X.Pt) :
    evalComb X (scale X a L) x = a * evalComb X L x := by
  induction L with
  | nil => simp [scale, evalComb]
  | cons p L ih =>
    obtain ⟨b,W⟩ := p
    change (if X.mem W x then a*b else 0) + evalComb X (scale X a L) x = _
    rw [ih]
    cases h : X.mem W x <;> simp [evalComb, h, mul_add]

lemma int_scale (X : ConstructibleSpace) (a : Int) (L : List (Int × X.CSet)) :
    eulerIntegral X (scale X a L) = a * eulerIntegral X L := by
  induction L with
  | nil => simp [scale, eulerIntegral]
  | cons p L ih =>
    obtain ⟨b,W⟩ := p
    change (a*b) * X.chi W + eulerIntegral X (scale X a L) = _
    rw [ih]
    simp [eulerIntegral, mul_add, mul_assoc]

lemma int_ext (X : ConstructibleSpace) (L M : List (Int × X.CSet))
    (h : ∀ x, evalComb X L x = evalComb X M x) : eulerIntegral X L = eulerIntegral X M := by
  have hz := const_cut X (L ++ scale X (-1) M) X.univ 0 (fun x _ => by
    rw [eval_app, eval_scale, h x]; ring)
  rw [univ_cut, int_app, int_scale] at hz
  omega

lemma eval_strata_list (Y : ConstructibleSpace) (l : List Y.CSet) (c : Y.CSet → Int)
    (p : Y.Pt) (v : Int) (hd : l.Pairwise (fun S T => Y.mem S p = true → Y.mem T p = false))
    (hc : ∀ S ∈ l, Y.mem S p = true → v = c S) :
    evalComb Y (l.map fun S => (c S,S)) p =
      if ∃ S ∈ l, Y.mem S p = true then v else 0 := by
  classical
  induction l with
  | nil => simp [evalComb]
  | cons S l ih =>
    obtain ⟨hd₁,hd₂⟩ := List.pairwise_cons.mp hd
    have hh := ih hd₂ (fun T ht => hc T (List.mem_cons_of_mem _ ht))
    cases hs : Y.mem S p
    · simp [evalComb, hs, hh]
    · have hn : ¬ ∃ T ∈ l, Y.mem T p = true := by
        rintro ⟨T, ht, ht'⟩
        simp [hd₁ T ht hs] at ht'
      simp [evalComb, hs, hh, hn, ← hc S (by simp) hs]

lemma strata_eval (Y : ConstructibleSpace) (T : Y.CSet) (st : Stratification Y T)
    (c : Y.CSet → Int) (v : Y.Pt → Int)
    (hc : ∀ S ∈ st.strata, ∀ p, Y.mem S p = true → v p = c S) (p : Y.Pt) :
    evalComb Y (st.strata.map fun S => (c S,S)) p = if Y.mem T p then v p else 0 := by
  classical
  have hd : st.strata.Pairwise (fun S U => Y.mem S p = true → Y.mem U p = false) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    exact st.disjoint i j hi hj (by omega) p
  rw [eval_strata_list Y _ c p (v p) hd (fun S hs => hc S hs p)]
  cases ht : Y.mem T p
  · have hn : ¬ ∃ S ∈ st.strata, Y.mem S p = true := by
      rintro ⟨S, hS, hp⟩
      simpa [ht] using st.subset S hS p hp
    simp [hn, ht]
  · simp [ht, st.cover p ht]

lemma push_cons {X Y : ConstructibleSpace} (f : Morphism X Y) (a : Int) (W : X.CSet)
    (L : List (Int × X.CSet)) (p : Y.Pt) :
    pushforwardComb f ((a,W)::L) p = a * X.chi (X.inter W (f.fiber p)) + pushforwardComb f L p := rfl

lemma push_one {X Y : ConstructibleSpace} (f : Morphism X Y) (W : X.CSet) (p : Y.Pt) :
    pushforwardComb f [(1,W)] p = X.chi (X.inter W (f.fiber p)) := by
  simp [pushforwardComb, eulerIntegral]

end OMA.P_mo_230621
open OMA.P_mo_230621

theorem OMA.solution : type_of% @OMA.S_mo_230621.main := by
  refine ⟨int_ext, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro X Y f
    refine ⟨?_, ?_, push_one f⟩
    · intro L M he p
      apply int_ext X (cut X (f.fiber p) L) (cut X (f.fiber p) M)
      intro x
      rw [cut_eval, cut_eval, he x]
    · intro L M p
      simp [pushforwardComb, List.map_append, int_app]
  · intro X Y f W st c hc
    refine ⟨st.strata.map (fun S => (c S,S)), fun p => ?_⟩
    rw [strata_eval Y Y.univ st c _ hc p, Y.mem_univ, push_one]
    rfl
  · intro X Y f h L
    induction L with
    | nil => exact ⟨[], fun p => rfl⟩
    | cons q L ih =>
      obtain ⟨a,W⟩ := q
      obtain ⟨M,hM⟩ := h W
      obtain ⟨N,hN⟩ := ih
      refine ⟨scale Y a M ++ N, fun p => ?_⟩
      rw [eval_app, eval_scale, hM, hN, push_one, push_cons]
  · intro X Y f Φ h0 hc h1 L p
    induction L with
    | nil => exact h0 p
    | cons q L ih =>
      obtain ⟨a,W⟩ := q
      rw [hc, h1, ih, push_cons]
  · intro X f hid hchi L x
    induction L with
    | nil => rfl
    | cons q L ih =>
      obtain ⟨a,W⟩ := q
      have hf (y : X.Pt) : X.mem (f.fiber x) y = true ↔ y = x := by rw [f.mem_fiber, hid]
      rw [push_cons, ih]
      cases hx : X.mem W x
      · have he : X.chi (X.inter W (f.fiber x)) = 0 := X.chi_empty_of_forall_false _ (fun y => by
          cases hy : X.mem (f.fiber x) y
          · simp [X.mem_inter, hy]
          · have h := (hf y).mp hy
            subst y
            simp [X.mem_inter, hy, hx])
        simp [evalComb, hx, he]
      · have he : X.chi (X.inter W (f.fiber x)) = X.chi (f.fiber x) := X.chi_ext _ _ (fun y => by
          cases hy : X.mem (f.fiber x) y
          · simp [X.mem_inter, hy]
          · have h := (hf y).mp hy
            subst y
            simp [X.mem_inter, hy, hx])
        simp [evalComb, hx, he, hchi]
  · intro X Y Z f g h L z Lf hLf hs
    have hex : ∃ M : List (Int × Y.CSet),
        (∀ y, evalComb Y M y = if Y.mem (g.fiber z) y then pushforwardComb f L y else 0) ∧
        eulerIntegral Y M = pushforwardComb h L z := by
      clear hLf Lf
      induction L with
      | nil => exact ⟨[], fun y => by simp [evalComb, pushforwardComb, eulerIntegral], rfl⟩
      | cons q L ih =>
        obtain ⟨a,W⟩ := q
        obtain ⟨st,c,hc,he⟩ := hs W
        obtain ⟨N,hN,hiN⟩ := ih
        let M := st.strata.map fun S => (c S,S)
        refine ⟨scale Y a M ++ N, fun y => ?_, ?_⟩
        · rw [eval_app, eval_scale, hN, show evalComb Y M y = _ from strata_eval Y _ st c _ hc y,
            push_cons]
          cases hy : Y.mem (g.fiber z) y <;> simp [hy]
        · rw [int_app, int_scale, hiN, push_cons]
          exact congrArg (fun k => a*k + pushforwardComb h L z) he.symm
    obtain ⟨M,hm,hi⟩ := hex
    rw [← hi]
    apply int_ext Y M (cut Y (g.fiber z) Lf)
    intro y
    rw [hm, cut_eval, hLf]
