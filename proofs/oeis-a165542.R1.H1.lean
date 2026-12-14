import OMAReductions.R_oeis_a165542_R1
import Mathlib.Data.Fintype.Perm
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Analytic.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Algebra.Polynomial.Sequence
import Mathlib.Tactic.Push
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Data.Set.Card
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a165542.lean (author @namgnal)
-- The declarations below are copied verbatim from that merged proof, trimmed to the ones this step uses.


-- Credit: @namgnal

namespace A165542
open List

def top (M : Nat) (l : List Nat) : Prop := ∀ a ∈ l, a < M
def good (l : List Nat) : Prop :=
  ∀ a b c : Nat, [a,b,c] <+ l → a < b → ¬ (b < c ∨ c < a)
def dec (l : List Nat) : Prop := l.Pairwise (fun a b => b < a)
def below (X Y : List Nat) : Prop := ∀ a ∈ X, ∀ b ∈ Y, a < b

theorem good_of_sublist {l l' : List Nat} (h : l <+ l') (hg : good l') : good l :=
  fun a b c hsub hab => hg a b c (hsub.trans h) hab

theorem split_marker {M : Nat} {A B X Y : List Nat}
    (hX : M ∉ X) (hY : M ∉ Y)
    (hs : A ++ M :: B <+ X ++ M :: Y) : A <+ X ∧ B <+ Y := by
  induction X generalizing A with
  | nil =>
    simp only [nil_append] at hs
    rcases sublist_cons_iff.mp hs with h | ⟨R, he, hR⟩
    · exact False.elim (hY (h.subset (by simp)))
    · cases A with
      | nil =>
        simp only [nil_append, cons.injEq, true_and] at he
        subst R
        exact ⟨Sublist.refl [],hR⟩
      | cons a A =>
        simp only [cons_append, cons.injEq] at he
        have hh : M ∈ R := by rw [← he.2]; simp
        exact False.elim (hY (hR.subset hh))
  | cons x X ih =>
    have hX' : M ∉ X := by simpa using fun hm : M ∈ X => hX (mem_cons_of_mem _ hm)
    have hx : M ≠ x := by
      intro he
      exact hX (he ▸ mem_cons_self)
    simp only [cons_append] at hs
    rcases sublist_cons_iff.mp hs with h | ⟨R, he, hR⟩
    · obtain ⟨hA,hB⟩ := ih hX' h
      exact ⟨hA.cons _,hB⟩
    · cases A with
      | nil =>
        simp only [nil_append, cons.injEq] at he
        exact False.elim (hx he.1)
      | cons a A =>
        simp only [cons_append, cons.injEq] at he
        obtain ⟨ha, rfl⟩ := he
        obtain ⟨hA,hB⟩ := ih hX' hR
        exact ⟨ha ▸ hA.cons_cons _,hB⟩

theorem marker_deleted {M : Nat} {U X Y : List Nat}
    (hX : M ∉ X) (hY : M ∉ Y) (hU : M ∉ U)
    (hs : U <+ X ++ M :: Y) : U <+ X ++ Y := by
  let p : Nat → Bool := fun a => decide (a ≠ M)
  have hf (l : List Nat) (hn : M ∉ l) : l.filter p = l := by
    apply filter_eq_self.mpr
    intro a ha
    simp only [p, decide_eq_true_eq]
    intro he
    exact hn (he ▸ ha)
  have h := hs.filter p
  rw [hf U hU, filter_append, hf X hX] at h
  rw [filter_cons_of_neg (by simp [p]), hf Y hY] at h
  exact h
 
theorem insertion_criterion {M : Nat} {X Y : List Nat}
    (hX : top M X) (hY : top M Y) (hN : (X ++ Y).Nodup) :
    good (X ++ M :: Y) ↔ good (X ++ Y) ∧ dec X ∧ below X Y := by
  have hMX : M ∉ X := fun hm => Nat.lt_irrefl M (hX M hm)
  have hMY : M ∉ Y := fun hm => Nat.lt_irrefl M (hY M hm)
  constructor
  · intro hg
    refine ⟨good_of_sublist (Sublist.append (Sublist.refl X) ((Sublist.refl Y).cons M)) hg, ?_, ?_⟩
    · apply pairwise_of_forall_sublist
      intro a b hab
      have haX : a ∈ X := hab.subset (by simp)
      have hbX : b ∈ X := hab.subset (by simp)
      have hne : a ≠ b := by
        have hd : [a,b].Nodup := hN.sublist (sublist_append_of_sublist_left hab)
        simpa [Nodup, pairwise_cons] using hd
      have h3 : [a,b,M] <+ X ++ M :: Y :=
        Sublist.append hab (singleton_sublist.mpr mem_cons_self)
      have hh := hg a b M h3
      have hb := hX b hbX
      omega
    · intro a ha b hb
      have hne : a ≠ b := by
        have hsub : [a,b] <+ X ++ Y :=
          (singleton_sublist.mpr ha).append (singleton_sublist.mpr hb)
        have hd : [a,b].Nodup := hN.sublist hsub
        simpa [Nodup, pairwise_cons] using hd
      have h3 : [a,M,b] <+ X ++ M :: Y :=
        (singleton_sublist.mpr ha).append ((singleton_sublist.mpr hb).cons_cons M)
      have hh := hg a M b h3 (hX a ha)
      omega
  · rintro ⟨hG,hD,hB⟩ a b c habc hab hbad
    by_cases ha : a = M
    · subst a
      have hm : b ∈ X ++ M :: Y := habc.subset (by simp)
      rcases mem_append.mp hm with hm | hm
      · exact Nat.not_lt_of_ge (Nat.le_of_lt (hX b hm)) hab
      · rcases mem_cons.mp hm with h | h
        · omega
        · exact Nat.not_lt_of_ge (Nat.le_of_lt (hY b h)) hab
    by_cases hb : b = M
    · subst b
      change [a] ++ M :: [c] <+ X ++ M :: Y at habc
      obtain ⟨haa,hcc⟩ := split_marker hMX hMY habc
      have h := hB a (singleton_sublist.mp haa) c (singleton_sublist.mp hcc)
      have h' := hY c (singleton_sublist.mp hcc)
      omega
    by_cases hc : c = M
    · subst c
      change [a,b] ++ M :: [] <+ X ++ M :: Y at habc
      have hd := hD.forall_sublist (split_marker hMX hMY habc).1
      omega
    · have hU : M ∉ [a,b,c] := by simp [Ne.symm ha, Ne.symm hb, Ne.symm hc]
      exact hG a b c (marker_deleted hMX hMY hU habc) hab hbad

theorem dec_good {Y : List Nat} (hY : dec Y) : good Y := by
  intro a b c habc hab _
  have hsub : [a,b] <+ [a,b,c] := sublist_append_left [a,b] [c]
  have h := hY.forall_sublist (hsub.trans habc)
  omega

theorem dec_blocks_good {X Y : List Nat} (hX : dec X) (hY : dec Y)
    (hXY : below X Y) : good (X ++ Y) := by
  intro a b c habc hab hbad
  obtain ⟨A,B,he,hA,hB⟩ := sublist_append_iff.mp habc
  cases A with
  | nil =>
    simp only [nil_append] at he
    exact dec_good hY a b c (he ▸ hB) hab hbad
  | cons x A =>
    simp only [cons_append, cons.injEq] at he
    obtain ⟨rfl,he⟩ := he
    cases A with
    | nil =>
      simp only [nil_append] at he
      have hbc : [b,c] <+ Y := he ▸ hB
      have hca := hXY a (singleton_sublist.mp hA) c (hbc.subset (by simp))
      have hcb := hY.forall_sublist hbc
      omega
    | cons y A =>
      simp only [cons_append, cons.injEq] at he
      obtain ⟨rfl,_⟩ := he
      have hsub : [a,b] <+ a :: b :: A := sublist_append_left [a,b] A
      have h := hX.forall_sublist (hsub.trans hA)
      omega

theorem dec_right_if_nonempty_left {X Y : List Nat}
    (hN : Y.Nodup) (hX : X ≠ []) (hg : good (X ++ Y)) (hb : below X Y) :
    dec Y := by
  apply pairwise_of_forall_sublist
  intro b c hbc
  have hne : b ≠ c := by
    have h := hN.sublist hbc
    simpa [Nodup,pairwise_cons] using h
  obtain ⟨a,ha⟩ : ∃ a, a ∈ X := by
    cases X with
    | nil => contradiction
    | cons a X => exact ⟨a, mem_cons_self⟩
  have ha' := hb a ha b (hbc.subset (by simp))
  have hsub : [a,b,c] <+ X ++ Y := (singleton_sublist.mpr ha).append hbc
  have h := hg a b c hsub ha'
  omega

theorem exact_extension_criterion {M : Nat} {X Y : List Nat}
    (hX : top M X) (hY : top M Y) (hN : (X ++ Y).Nodup) :
    good (X ++ M :: Y) ↔ good Y ∧ dec X ∧ below X Y ∧ (X ≠ [] → dec Y) := by
  rw [insertion_criterion hX hY hN]
  constructor
  · rintro ⟨hg,hD,hB⟩
    refine ⟨good_of_sublist (sublist_append_right ..) hg,hD,hB,?_⟩
    intro hnon
    exact dec_right_if_nonempty_left (hN.sublist (sublist_append_right ..)) hnon hg hB
  · rintro ⟨hg,hD,hB,hcond⟩
    refine ⟨?_,hD,hB⟩
    by_cases hen : X=[]
    · simpa [hen] using hg
    · exact dec_blocks_good hD (hcond hen) hB

def shape (w : List Nat) : Prop :=
  dec w ∨ ∃ P L H, w = P ++ L ++ H ∧ dec P ∧ dec L ∧ dec H ∧
    L ≠ [] ∧ H ≠ [] ∧ below (L ++ H) P ∧ below L H

theorem good_shape (w : List Nat) (hN : w.Nodup) (hg : good w) : shape w := by
  by_cases hw0 : w = []
  · subst w
    exact Or.inl Pairwise.nil
  have hm := max_mem hw0
  obtain ⟨X,Y,hw,hMX⟩ := eq_append_cons_of_mem hm
  let M := w.max hw0
  change w = X ++ M :: Y at hw
  change M ∉ X at hMX
  have hNY : (M :: Y).Nodup := hN.sublist (hw ▸ sublist_append_right ..)
  have hMY : M ∉ Y := (nodup_cons.mp hNY).1
  have hltX : top M X := by
    intro a ha
    have hmem : a ∈ w := by rw [hw]; exact mem_append_left _ ha
    have hle : a ≤ M := le_max_of_mem hmem
    have hne : a ≠ M := fun he => hMX (he ▸ ha)
    omega
  have hltY : top M Y := by
    intro a ha
    have hmem : a ∈ w := by rw [hw]; exact mem_append_right _ (mem_cons_of_mem M ha)
    have hle : a ≤ M := le_max_of_mem hmem
    have hne : a ≠ M := fun he => hMY (he ▸ ha)
    omega
  have hNXY : (X ++ Y).Nodup :=
    hN.sublist (hw ▸ (Sublist.refl X).append ((Sublist.refl Y).cons M))
  have hx := (exact_extension_criterion hltX hltY hNXY).mp (hw ▸ hg)
  by_cases hX0 : X = []
  · subst X
    have hlen : Y.length < w.length := by simp [hw]
    rcases good_shape Y (nodup_cons.mp hNY).2 hx.1 with hdec | ⟨P,L,H,he,hP,hL,hH,hL0,hH0,hPLH,hLH⟩
    · left
      rw [hw]
      exact pairwise_cons.mpr ⟨hltY,hdec⟩
    · right
      refine ⟨M :: P,L,H,?_,pairwise_cons.mpr ⟨?_,hP⟩,hL,hH,hL0,hH0,?_,hLH⟩
      · simp [hw,he]
      · intro a ha
        exact hltY a (he ▸ mem_append_left _ (mem_append_left _ ha))
      · intro a ha b hb
        rcases mem_cons.mp hb with h | h
        · subst b
          exact hltY a (by simpa [he, append_assoc] using mem_append_right P ha)
        · exact hPLH a ha b h
  · right
    refine ⟨[],X,M :: Y,by simpa using hw,Pairwise.nil,hx.2.1,
      pairwise_cons.mpr ⟨hltY,hx.2.2.2 hX0⟩,hX0,by simp,by simp [below],?_⟩
    intro a ha b hb
    rcases mem_cons.mp hb with h | h
    · subst b
      exact hltX a ha
    · exact hx.2.2.1 a ha b h
termination_by w.length

def avoids (l : List Nat) : Prop :=
  ∀ m a b c : Nat, [m,a,b,c] <+ l → a < m → b < m → c < m →
    a < b → ¬ (b < c ∨ c < a)

theorem avoids_of_sublist {l l' : List Nat} (h : l <+ l')
    (hg : avoids l') : avoids l :=
  fun m a b c hsub => hg m a b c (hsub.trans h)

theorem max_insert_avoids_iff {M : Nat} {X Y : List Nat}
    (hX : top M X) (hY : top M Y) :
    avoids (X ++ M :: Y) ↔ avoids (X ++ Y) ∧ good Y := by
  have hMX : M ∉ X := fun hm => Nat.lt_irrefl M (hX M hm)
  have hMY : M ∉ Y := fun hm => Nat.lt_irrefl M (hY M hm)
  constructor
  · intro ha
    refine ⟨avoids_of_sublist ((Sublist.refl X).append ((Sublist.refl Y).cons M)) ha,?_⟩
    intro a b c hh hab
    exact ha M a b c (sublist_append_of_sublist_right (hh.cons_cons M))
      (hY a (hh.subset (by simp))) (hY b (hh.subset (by simp))) (hY c (hh.subset (by simp))) hab
  · rintro ⟨ha,hg⟩ m a b c hs ham hbm hcm hab hbad
    by_cases hm : m = M
    · subst m
      change [] ++ M :: [a,b,c] <+ X ++ M :: Y at hs
      have hTail := (split_marker hMX hMY hs).2
      exact hg a b c hTail hab hbad
    · have hm' : m ≤ M := by
        have hh : m ∈ X ++ M :: Y := hs.subset (by simp)
        rcases mem_append.mp hh with hh | hh
        · exact Nat.le_of_lt (hX m hh)
        · rcases mem_cons.mp hh with he | he
          · omega
          · exact Nat.le_of_lt (hY m he)
      have han : a ≠ M := by omega
      have hbn : b ≠ M := by omega
      have hcn : c ≠ M := by omega
      have h4 : M ∉ [m,a,b,c] := by simp [Ne.symm hm, Ne.symm han, Ne.symm hbn, Ne.symm hcn]
      exact ha m a b c (marker_deleted hMX hMY h4 hs) ham hbm hcm hab hbad

def active (l s : List Nat) : Prop :=
  s <:+ l ∧ good s ∧ ∀ z, z <:+ l → good z → z.length ≤ s.length

theorem active_unique {l s t : List Nat} (hs : active l s) (ht : active l t) : s = t := by
  have hst := ht.2.2 s hs.1 hs.2.1
  have hts := hs.2.2 t ht.1 ht.2.1
  exact (suffix_of_suffix_length_le hs.1 ht.1 hst).eq_of_length (Nat.le_antisymm hst hts)

theorem active_after_insert {M : Nat} {P X Y W : List Nat}
    (h0 : active ((P ++ X) ++ Y) (X ++ Y))
    (hW : W <:+ X) (hgood : good (W ++ M :: Y))
    (hWmax : ∀ V, V <:+ X → good (V ++ M :: Y) → V.length ≤ W.length) :
    active ((P ++ X) ++ M :: Y) (W ++ M :: Y) := by
  refine ⟨suffix_append_self_iff.mpr (hW.trans ⟨P,rfl⟩),hgood,?_⟩
  intro Z hZ hG
  by_cases hshort : Z.length ≤ Y.length
  · simp; omega
  have hm : M :: Y <:+ (P ++ X) ++ M :: Y := ⟨P ++ X,rfl⟩
  have hmz : M :: Y <:+ Z := suffix_of_suffix_length_le hm hZ (by simp; omega)
  obtain ⟨V,he⟩ := hmz
  subst Z
  have hVp : V <:+ P ++ X := suffix_append_self_iff.mp hZ
  have hVY : V ++ Y <:+ (P ++ X) ++ Y := suffix_append_self_iff.mpr hVp
  have hVdel : V ++ Y <+ V ++ M :: Y := (Sublist.refl V).append ((Sublist.refl Y).cons M)
  have hvold := h0.2.2 (V ++ Y) hVY (good_of_sublist hVdel hG)
  have hVlen : V.length ≤ X.length := by simp only [length_append] at hvold; omega
  have hVx : V <:+ X := suffix_of_suffix_length_le hVp ⟨P,rfl⟩ hVlen
  have hb := hWmax V hVx hG
  simp; omega

theorem no_extension_if_nondec {M : Nat} {X Y : List Nat}
    (hX : top M X) (hY : top M Y) (hN : (X ++ Y).Nodup) (hdec : ¬ dec Y) :
    ∀ V, V <:+ X → good (V ++ M :: Y) → V = [] := by
  intro V hV hG
  have hNV : (V ++ Y).Nodup := hN.sublist (hV.sublist.append (Sublist.refl Y))
  have hXV : top M V := fun a ha => hX a (hV.subset ha)
  have h := ((exact_extension_criterion hXV hY hNV).mp hG).2.2.2
  by_cases hnon : V = []
  · exact hnon
  · exact False.elim (hdec (h hnon))

theorem no_extension_if_bad_last {M a b : Nat} {X Y : List Nat}
    (hX : top M (X ++ [a])) (hY : top M Y) (hN : ((X ++ [a]) ++ Y).Nodup)
    (hb : b ∈ Y) (hbad : b ≤ a) :
    ∀ V, V <:+ X ++ [a] → good (V ++ M :: Y) → V = [] := by
  intro V hV hG
  by_cases hnon : V=[]
  · exact hnon
  exfalso
  have hNV : (V ++ Y).Nodup := hN.sublist (hV.sublist.append (Sublist.refl Y))
  have hXV : top M V := fun a ha => hX a (hV.subset ha)
  have hL : [a] <:+ V := suffix_of_suffix_length_le ⟨X,rfl⟩ hV (by
    cases V <;> simp_all)
  have ha : a ∈ V := hL.subset (by simp)
  have hBl := ((exact_extension_criterion hXV hY hNV).mp hG).2.2.1 a ha b hb
  omega

theorem optimal_low_extension {M : Nat} {P L H : List Nat}
    (hP : top M (P ++ L)) (hH : top M H) (hN : ((P ++ L) ++ H).Nodup)
    (hHigh : below H P) (hH0 : H ≠ []) :
    ∀ V, V <:+ P ++ L → good (V ++ M :: H) → V.length ≤ L.length := by
  intro V hV hG
  by_cases hnot : V.length ≤ L.length
  · exact hnot
  exfalso
  have hNV : (V ++ H).Nodup := hN.sublist (hV.sublist.append (Sublist.refl H))
  have hXV : top M V := fun a ha => hP a (hV.subset ha)
  have hd : L <:+ V := suffix_of_suffix_length_le ⟨P,rfl⟩ hV (by omega)
  obtain ⟨Z,he⟩ := hd
  subst V
  have hZ : Z <:+ P := suffix_append_self_iff.mp hV
  have hZ0 : Z ≠ [] := by
    intro hz
    simp [hz] at hnot
  obtain ⟨a,ha⟩ : ∃ a, a ∈ Z := by
    cases Z with
    | nil => contradiction
    | cons a Z => exact ⟨a,mem_cons_self⟩
  obtain ⟨b,hb⟩ : ∃ b, b ∈ H := by
    cases H with
    | nil => contradiction
    | cons b H => exact ⟨b,mem_cons_self⟩
  have h1 := hHigh b hb a (hZ.subset ha)
  have h2 := ((exact_extension_criterion hXV hH hNV).mp hG).2.2.1 a (mem_append_left _ ha) b hb
  omega

theorem active_exists (w : List Nat) : ∃ s, active w s := by
  classical
  induction w with
  | nil =>
    have he : good [] := dec_good Pairwise.nil
    exact ⟨[],⟨[],rfl⟩,he,fun z hz _ => hz.length_le⟩
  | cons a w ih =>
    by_cases hg : good (a :: w)
    · exact ⟨a::w,⟨[],rfl⟩,hg,fun z hz _ => hz.length_le⟩
    obtain ⟨S,hS⟩ := ih
    have hw : w <:+ a :: w := ⟨[a],rfl⟩
    refine ⟨S,hS.1.trans hw,hS.2.1,?_⟩
    intro z hz hG
    have hl := hz.length_le
    have hneq : z.length ≠ (a::w).length := by
      intro he
      exact hg (hz.eq_of_length he ▸ hG)
    have hz' : z <:+ w := suffix_of_suffix_length_le hz hw (by simpa using show z.length ≤ w.length from by simp at hl hneq; omega)
    exact hS.2.2 z hz' hG

theorem good_prepend_max {M : Nat} {Y : List Nat} (hM : top M Y) (hN : Y.Nodup) (hgood : good Y) :
    good (M :: Y) := by
  have h := exact_extension_criterion (X:=[]) (M:=M) (Y:=Y) (by simp [top]) hM (by simpa using hN)
  exact h.mpr ⟨hgood,Pairwise.nil,by simp [below],by simp⟩

theorem active_nondecreasing_right {M : Nat} {P X Y : List Nat}
    (h0 : active ((P ++ X) ++ Y) (X ++ Y))
    (hX : top M X) (hY : top M Y) (hN : (X ++ Y).Nodup) (hdec : ¬ dec Y) :
    active ((P ++ X) ++ M :: Y) (M :: Y) := by
  apply active_after_insert (W:=[]) h0 ⟨X,by simp⟩
  · exact good_prepend_max hY (hN.sublist (sublist_append_right ..)) (good_of_sublist (sublist_append_right ..) h0.2.1)
  · intro V hV hVg
    simp [no_extension_if_nondec hX hY hN hdec V hV hVg]

theorem active_last_bad {M a b : Nat} {P X Y : List Nat}
    (h0 : active ((P ++ (X++[a])) ++ Y) ((X++[a]) ++ Y))
    (hX : top M (X++[a])) (hY : top M Y) (hN : ((X++[a]) ++ Y).Nodup)
    (hb : b ∈ Y) (hbad : b ≤ a) :
    active ((P ++ (X++[a])) ++ M :: Y) (M :: Y) := by
  apply active_after_insert (W:=[]) h0 ⟨X++[a],by simp⟩
  · exact good_prepend_max hY (hN.sublist (sublist_append_right ..)) (good_of_sublist (sublist_append_right ..) h0.2.1)
  · intro V hV hVg
    simp [no_extension_if_bad_last hX hY hN hb hbad V hV hVg]

theorem active_critical_low_high {M : Nat} {P A L H : List Nat}
    (h0 : active ((P ++ (A++L)) ++ H) ((A++L) ++ H))
    (hM1 : top M (A++L)) (hM2 : top M H) (hN : ((A++L) ++ H).Nodup)
    (hL : dec L) (hD : dec H) (hH0 : H ≠ []) (hLH : below L H) (hHA : below H A) :
    active ((P ++ (A++L)) ++ M :: H) (L ++ M :: H) := by
  apply active_after_insert h0 ⟨A,rfl⟩
  · have hN' : (L++H).Nodup := hN.sublist ((sublist_append_right A L).append (Sublist.refl H))
    exact (exact_extension_criterion (fun a ha => hM1 a (mem_append_right _ ha)) hM2 hN').mpr
      ⟨dec_good hD,hL,hLH,fun _ => hD⟩
  · exact optimal_low_extension hM1 hM2 hN hHA hH0

def decActive (l s : List Nat) : Prop :=
  s <:+ l ∧ dec s ∧ ∀ z, z <:+ l → dec z → z.length ≤ s.length

theorem decActive_of_blocks {P L H : List Nat} (hL0 : L ≠ []) (hH0 : H ≠ [])
    (hH : dec H) (hLH : below L H) : decActive ((P++L)++H) H := by
  have h0 : H <:+ (P++L)++H := ⟨P++L,rfl⟩
  refine ⟨h0,hH,?_⟩
  intro z hz hd
  by_cases hlen : z.length ≤ H.length
  · exact hlen
  exfalso
  let a := L.getLast hL0
  have he : L.dropLast ++ [a] = L := dropLast_concat_getLast hL0
  have ha : a ∈ L := by rw [← he]; simp
  have hs : a :: H <:+ (P++L)++H := by
    refine ⟨P++L.dropLast,?_⟩
    rw [← he]; simp [append_assoc]
  have hhz : a :: H <:+ z := suffix_of_suffix_length_le hs hz (by simp; omega)
  obtain ⟨b,hb⟩ : ∃ b, b ∈ H := by
    cases H with
    | nil => contradiction
    | cons b H => exact ⟨b,mem_cons_self⟩
  have hab : [a,b] <+ a::H := (singleton_sublist.mpr hb).cons_cons a
  have h1 := hd.forall_sublist (hab.trans hhz.sublist)
  have h2 := hLH a ha b hb
  omega

theorem active_rightmost_cut {M : Nat} {P X W : List Nat}
    (hAct : active (P++X) X) (hM : top M X) (hN : X.Nodup) (hD : decActive X W) :
    active ((P++X) ++ [M]) (W ++ [M]) := by
  have hAct' : active ((P++X) ++ []) (X++[]) := by simpa using hAct
  apply active_after_insert (Y:=[]) hAct' hD.1
  · have hN' := hN.sublist hD.1.sublist
    have hE := exact_extension_criterion (M:=M) (X:=W) (Y:=[])
      (fun a ha => hM a (hD.1.subset ha)) (by simp [top]) (by simpa using hN')
    exact hE.mpr ⟨dec_good Pairwise.nil,hD.2.1,by simp [below],fun _ => Pairwise.nil⟩
  · intro V hV hG
    have hN' := hN.sublist hV.sublist
    have hE := exact_extension_criterion (M:=M) (X:=V) (Y:=[])
      (fun a ha => hM a (hV.subset ha)) (by simp [top]) (by simpa using hN')
    exact hD.2.2 V hV (hE.mp hG).2.1

def Blocks (P L H : List Nat) : Prop :=
  dec P ∧ dec L ∧ dec H ∧ L ≠ [] ∧ H ≠ [] ∧ below (L++H) P ∧ below L H

theorem block_not_dec {P L H : List Nat} (h : Blocks P L H) :
    ¬ dec ((P++L)++H) := by
  intro hd
  obtain ⟨a,ha⟩ : ∃ a, a ∈ L := by
    have h0 := h.2.2.2.1
    cases L with
    | nil => contradiction
    | cons a L => exact ⟨a,mem_cons_self⟩
  obtain ⟨b,hb⟩ : ∃ b, b ∈ H := by
    have h0 := h.2.2.2.2.1
    cases H with
    | nil => contradiction
    | cons b H => exact ⟨b,mem_cons_self⟩
  have hh : [a,b] <+ (P++L)++H :=
    (singleton_sublist.mpr (mem_append_right P ha)).append (singleton_sublist.mpr hb)
  have h1 := hd.forall_sublist hh
  have h2 := h.2.2.2.2.2.2 a ha b hb
  omega

theorem blocks_unique {P L H P' L' H' : List Nat}
    (h : Blocks P L H) (h' : Blocks P' L' H')
    (he : (P++L)++H = (P'++L')++H') : P=P' ∧ L=L' ∧ H=H' := by
  have hD := decActive_of_blocks (P:=P) h.2.2.2.1 h.2.2.2.2.1 h.2.2.1 h.2.2.2.2.2.2
  have hD' := decActive_of_blocks (P:=P') h'.2.2.2.1 h'.2.2.2.2.1 h'.2.2.1 h'.2.2.2.2.2.2
  rw [← he] at hD'
  have hle := hD'.2.2 H hD.1 hD.2.1
  have hge := hD.2.2 H' hD'.1 hD'.2.1
  have hh := (suffix_of_suffix_length_le hD.1 hD'.1 hle).eq_of_length (Nat.le_antisymm hle hge)
  subst H'
  have hp : P++L=P'++L' := List.append_cancel_right he
  obtain ⟨b,hb⟩ : ∃ b, b ∈ H := by
    have h0 := h.2.2.2.2.1
    cases H with
    | nil => contradiction
    | cons b H => exact ⟨b,mem_cons_self⟩
  let f : Nat → Bool := fun v => decide (v < b)
  have hFilt (A C : List Nat) (hA : below H A) (hC : below C H) :
      (A++C).filter f = C := by
    have hAf : A.filter f = [] := by
      rw [filter_eq_nil_iff]
      intro v hv
      simp only [f, decide_eq_true_eq]
      have h := hA b hb v hv
      omega
    have hCf : C.filter f = C := by
      rw [filter_eq_self]
      intro v hv
      exact decide_eq_true (hC v hv b hb)
    simp [filter_append,hAf,hCf]
  have hL : L=L' := by
    have hpp := congrArg (List.filter f) hp
    rw [hFilt P L (fun a ha => h.2.2.2.2.2.1 a (mem_append_right L ha)) h.2.2.2.2.2.2,
      hFilt P' L' (fun a ha => h'.2.2.2.2.2.1 a (mem_append_right L' ha)) h'.2.2.2.2.2.2] at hpp
    exact hpp
  subst L'
  exact ⟨List.append_cancel_right hp,rfl,rfl⟩

theorem membership_of_nonempty {l : List Nat} (h : l ≠ []) : ∃ a, a ∈ l := by
  cases l with
  | nil => contradiction
  | cons a l => exact ⟨a,mem_cons_self⟩

theorem blocks_prepend_high {M : Nat} {P L H : List Nat}
    (h : Blocks P L H) (hM : top M ((P++L)++H)) : Blocks (M::P) L H := by
  rcases h with ⟨hP,hL,hH,hL0,hH0,hPLH,hLH⟩
  refine ⟨pairwise_cons.mpr ⟨fun a ha => hM a (mem_append_left _ (mem_append_left _ ha)),hP⟩,
    hL,hH,hL0,hH0,?_,hLH⟩
  intro a ha b hb
  rcases mem_cons.mp hb with h | h
  · subst b
    exact hM a (by simpa [append_assoc] using mem_append_right P ha)
  · exact hPLH a ha b h

theorem new_high_blocks {M : Nat} {L H : List Nat}
    (hL : dec L) (hH : dec H) (hL0 : L ≠ []) (hLH : below L H)
    (hM1 : top M L) (hM2 : top M H) : Blocks [] L (M::H) := by
  refine ⟨Pairwise.nil,hL,pairwise_cons.mpr ⟨hM2,hH⟩,hL0,by simp,by simp [below],?_⟩
  intro a ha b hb
  rcases mem_cons.mp hb with h | h
  · subst b
    exact hM1 a ha
  · exact hLH a ha b h

theorem rightmost_block_label {M : Nat} {P X W : List Nat}
    (hAct : active (P++X) X) (hM : top M X) (hN : X.Nodup) (hD : decActive X W)
    (hW0 : W ≠ []) :
    active ((P++X) ++ [M]) (W ++ [M]) ∧ Blocks [] W [M] := by
  refine ⟨active_rightmost_cut hAct hM hN hD,?_⟩
  refine ⟨Pairwise.nil,hD.2.1,by simp [dec],hW0,by simp,by simp [below],?_⟩
  intro a ha m hm
  have hme : m = M := by simpa using hm
  subst m
  exact hM a (hD.1.subset ha)

theorem rightmost_dec_label {M : Nat} {P X : List Nat}
    (hAct : active (P++X) X) (hM : top M X) (hN : X.Nodup)
    (hDX : dec X) (hX0 : X ≠ []) :
    active ((P++X) ++ [M]) (X ++ [M]) ∧ Blocks [] X [M] :=
  rightmost_block_label hAct hM hN ⟨⟨[],rfl⟩,hDX,fun _ hz _ => hz.length_le⟩ hX0

theorem rightmost_three_block_label {M : Nat} {P A L H : List Nat}
    (hAct : active (P++((A++L)++H)) ((A++L)++H))
    (hM : top M ((A++L)++H)) (hN : ((A++L)++H).Nodup) (hB : Blocks A L H) :
    active ((P++((A++L)++H)) ++ [M]) (H ++ [M]) ∧ Blocks [] H [M] :=
  rightmost_block_label hAct hM hN
    (decActive_of_blocks hB.2.2.2.1 hB.2.2.2.2.1 hB.2.2.1 hB.2.2.2.2.2.2)
    hB.2.2.2.2.1

theorem critical_three_block_label {M : Nat} {P A L H : List Nat}
    (h0 : active ((P ++ (A++L)) ++ H) ((A++L) ++ H))
    (hM1 : top M (A++L)) (hM2 : top M H) (hN : ((A++L) ++ H).Nodup)
    (hB : Blocks A L H) :
    active ((P ++ (A++L)) ++ M :: H) (L ++ M :: H) ∧ Blocks [] L (M::H) := by
  rcases hB with ⟨hA,hL,hH,hL0,hH0,hALH,hLH⟩
  have hLHm : top M L := fun a ha => hM1 a (mem_append_right A ha)
  exact ⟨active_critical_low_high h0 hM1 hM2 hN hL hH hH0 hLH
     (fun a ha => hALH a (mem_append_right L ha)),
     new_high_blocks hL hH hL0 hLH hLHm hM2⟩

theorem nondec_three_block_label {M : Nat} {P X A L H : List Nat}
    (h0 : active ((P++X)++((A++L)++H)) (X++((A++L)++H)))
    (hX : top M X) (hY : top M ((A++L)++H)) (hN : (X++((A++L)++H)).Nodup)
    (hB : Blocks A L H) :
    active ((P++X)++M::((A++L)++H)) (M::((A++L)++H)) ∧ Blocks (M::A) L H :=
  ⟨active_nondecreasing_right h0 hX hY hN (block_not_dec hB),blocks_prepend_high hB hY⟩

theorem dec_cut_label {M : Nat} {P X Y : List Nat}
    (h0 : active ((P++X)++Y) (X++Y)) (hM1 : top M X) (hM2 : top M Y)
    (hN : (X++Y).Nodup) (hD : dec (X++Y)) (hY0 : Y ≠ []) :
    active ((P++X)++M::Y) (M::Y) ∧ dec (M::Y) := by
  have hD' := pairwise_append.mp hD
  refine ⟨?_,pairwise_cons.mpr ⟨hM2,hD'.2.1⟩⟩
  by_cases hx : X = []
  · subst X
    apply active_after_insert (W:=[]) h0 ⟨[],rfl⟩
    · exact dec_good (pairwise_cons.mpr ⟨hM2,hD'.2.1⟩)
    · intro V hV _
      simpa using hV.length_le
  · obtain ⟨b,hb⟩ := membership_of_nonempty hY0
    have hx' : ∃ Q a, X=Q++[a] := ⟨X.dropLast,X.getLast hx,(dropLast_concat_getLast hx).symm⟩
    obtain ⟨Q,a,rfl⟩ := hx'
    have hba := hD'.2.2 a (by simp) b hb
    exact active_last_bad h0 hM1 hM2 hN hb (Nat.le_of_lt hba)

theorem split_high_label {M : Nat} {P X A B : List Nat}
    (h0 : active ((P++(X++A))++B) ((X++A)++B)) (hM1 : top M (X++A))
    (hM2 : top M B) (hN : ((X++A)++B).Nodup) (hD : dec (A++B))
    (hA0 : A ≠ []) (hB0 : B ≠ []) :
    active ((P++(X++A))++M::B) (M::B) ∧ dec (M::B) := by
  have hD' := pairwise_append.mp hD
  refine ⟨?_,pairwise_cons.mpr ⟨hM2,hD'.2.1⟩⟩
  obtain ⟨b,hb⟩ := membership_of_nonempty hB0
  have ha' : ∃ Q a, A=Q++[a] := ⟨A.dropLast,A.getLast hA0,(dropLast_concat_getLast hA0).symm⟩
  obtain ⟨Q,a,rfl⟩ := ha'
  have hba := hD'.2.2 a (by simp) b hb
  have h0' : active ((P++((X++Q)++[a]))++B) (((X++Q)++[a])++B) := by simpa [append_assoc] using h0
  have h1 : top M ((X++Q)++[a]) := by simpa [append_assoc] using hM1
  have h2 : (((X++Q)++[a])++B).Nodup := by simpa [append_assoc] using hN
  simpa [append_assoc] using active_last_bad h0' h1 hM2 h2 hb (Nat.le_of_lt hba)

inductive Label where
  | down (l : Nat)
  | three (i j k : Nat)
deriving DecidableEq

def HasLabel (l : List Nat) : Label → Prop
  | .down n => dec l ∧ l.length=n
  | .three i j k => ∃ P L H, l = (P++L)++H ∧ Blocks P L H ∧
      P.length=i ∧ L.length=j ∧ H.length=k

def childD (l i : Nat) : Label :=
  if i=l then .three 0 l 1 else .down (l-i+1)

def childT (p l h i : Nat) : Label :=
  if i=p+l+h then .three 0 h 1
  else if i<p then .three (1+(p-i)) l h
  else if i<p+l then .three 1 (p+l-i) h
  else if i=p+l then .three 0 l (h+1)
  else .down (p+l+h-i+1)

def site (M i : Nat) (P S : List Nat) : List Nat :=
  (P ++ S.take i) ++ M :: S.drop i

theorem site_eq_of_split {M i : Nat} {P S A B : List Nat}
    (he : S=A++B) (hlen : A.length=i) : site M i P S = (P++A)++M::B := by
  simp [site,he,take_left' hlen,drop_left' hlen]

theorem has_down {l : List Nat} (hd : dec l) : HasLabel l (.down l.length) :=
  ⟨hd,rfl⟩

theorem has_three {P L H : List Nat} (hb : Blocks P L H) :
    HasLabel ((P++L)++H) (.three P.length L.length H.length) :=
  ⟨P,L,H,rfl,hb,rfl,rfl,rfl⟩

theorem all_dec_children {M i : Nat} {P S : List Nat}
    (ha : active (P++S) S) (hM : top M S) (hN : S.Nodup) (hd : dec S)
    (hS0 : S ≠ []) (hi : i≤S.length) :
    ∃ W, active (site M i P S) W ∧ HasLabel W (childD S.length i) := by
  by_cases hn : i=S.length
  · subst i
    rw [site_eq_of_split (S:=S) (A:=S) (B:=[]) (by simp) rfl]
    simp only [childD]
    obtain ⟨hact,hb⟩ := rightmost_dec_label ha hM hN hd hS0
    refine ⟨S++[M],hact,?_⟩
    simpa [append_assoc] using has_three hb
  · let A := S.take i
    let B := S.drop i
    have hs : S=A++B := (take_append_drop i S).symm
    have hL : A.length=i := by simp [A,Nat.min_eq_left hi]
    have hR : B.length=S.length-i := by simp [B]
    have hB0 : B ≠ [] := by
      intro he
      simp [he] at hR
      omega
    rw [site_eq_of_split hs hL]
    have hA : active ((P++A)++B) (A++B) := by simpa [append_assoc,← hs] using ha
    have hM1 : top M A := fun a he => hM a (by rw [hs]; exact mem_append_left _ he)
    have hM2 : top M B := fun a he => hM a (by rw [hs]; exact mem_append_right _ he)
    obtain ⟨hact,hdec⟩ := dec_cut_label hA hM1 hM2 (hs ▸ hN) (hs ▸ hd) hB0
    refine ⟨M::B,hact,?_⟩
    simpa [childD,hn,hR,Nat.add_comm] using has_down hdec

theorem blocks_trim_P {P L H P' : List Nat}
    (hb : Blocks P L H) (hp : P' <:+ P) : Blocks P' L H := by
  refine ⟨hb.1.sublist hp.sublist,hb.2.1,hb.2.2.1,hb.2.2.2.1,hb.2.2.2.2.1,?_,hb.2.2.2.2.2.2⟩
  intro a ha b hh
  exact hb.2.2.2.2.2.1 a ha b (hp.subset hh)

theorem blocks_trim_L_drop_P {P L H L' : List Nat}
    (hb : Blocks P L H) (hL' : L' <:+ L) (hL0 : L' ≠ []) : Blocks [] L' H := by
  refine ⟨Pairwise.nil,hb.2.1.sublist hL'.sublist,hb.2.2.1,hL0,hb.2.2.2.2.1,by simp [below],?_⟩
  intro a ha b hh
  exact hb.2.2.2.2.2.2 a (hL'.subset ha) b hh

theorem all_three_children {M i : Nat} {Q P L H : List Nat}
    (ha : active (Q++((P++L)++H)) ((P++L)++H))
    (hM : top M ((P++L)++H)) (hN : ((P++L)++H).Nodup) (hb : Blocks P L H)
    (hi : i≤P.length+L.length+H.length) :
    ∃ W, active (site M i Q ((P++L)++H)) W ∧
      HasLabel W (childT P.length L.length H.length i) := by
  let S := (P++L)++H
  have hS : S.length=P.length+L.length+H.length := by simp [S,Nat.add_assoc]
  change ∃ W, active (site M i Q S) W ∧ HasLabel W (childT P.length L.length H.length i)
  by_cases hend : i=P.length+L.length+H.length
  · rw [site_eq_of_split (A:=S) (B:=[]) (by simp) (hS.trans hend.symm)]
    obtain ⟨hact,hnew⟩ := rightmost_three_block_label ha hM hN hb
    refine ⟨H++[M],hact,?_⟩
    simpa [childT,hend,append_assoc] using has_three hnew
  by_cases hpr : i<P.length
  · let A := P.take i
    let B := P.drop i
    have hP : P=A++B := (take_append_drop i P).symm
    have hA : A.length=i := by simp [A,Nat.min_eq_left (Nat.le_of_lt hpr)]
    have hB : B.length=P.length-i := by simp [B]
    have hsp : S=A++((B++L)++H) := by simp [S,hP,append_assoc]
    rw [site_eq_of_split hsp hA]
    have ha' : active ((Q++A)++((B++L)++H)) (A++((B++L)++H)) :=
      by simpa [append_assoc,hP] using ha
    have hm1 : top M A := fun a hh => hM a (by change a ∈ S; rw [hsp]; exact mem_append_left _ hh)
    have hm2 : top M ((B++L)++H) := fun a hh => hM a (by change a ∈ S; rw [hsp]; exact mem_append_right _ hh)
    obtain ⟨hact,hnew⟩ := nondec_three_block_label ha' hm1 hm2 (hsp ▸ hN) (blocks_trim_P hb (drop_suffix ..))
    refine ⟨M::((B++L)++H),hact,?_⟩
    simpa [childT,hend,hpr,hB,append_assoc,Nat.add_comm] using has_three hnew
  by_cases hl : i<P.length+L.length
  · let j := i-P.length
    have hj : j < L.length := by dsimp [j]; omega
    let A := L.take j
    let B := L.drop j
    have hL : L=A++B := (take_append_drop j L).symm
    have hA : (P++A).length=i := by simp [A,j,Nat.min_eq_left (Nat.le_of_lt hj)]; omega
    have hB : B.length=P.length+L.length-i := by simp [B,j]; omega
    have hB0 : B ≠ [] := by
      intro he
      simp [he] at hB
      omega
    have hsp : S=(P++A)++(([]++B)++H) := by simp [S,hL,append_assoc]
    rw [site_eq_of_split hsp hA]
    have ha' : active ((Q++(P++A))++(([]++B)++H)) ((P++A)++(([]++B)++H)) :=
      by simpa [append_assoc,hL] using ha
    have hm1 : top M (P++A) := fun a hh => hM a (by change a ∈ S; rw [hsp]; exact mem_append_left _ hh)
    have hm2 : top M (([]++B)++H) := fun a hh => hM a (by change a ∈ S; rw [hsp]; exact mem_append_right _ hh)
    obtain ⟨hact,hnew⟩ := nondec_three_block_label ha' hm1 hm2 (hsp ▸ hN)
      (blocks_trim_L_drop_P hb (drop_suffix ..) hB0)
    refine ⟨M::(([]++B)++H),hact,?_⟩
    simpa [childT,hend,hpr,hl,hB,append_assoc,Nat.add_comm] using has_three hnew
  by_cases hcrit : i=P.length+L.length
  · have hs : S=(P++L)++H := rfl
    have hlen : (P++L).length=i := by simp [hcrit]
    rw [site_eq_of_split hs hlen]
    have ha' : active ((Q++(P++L))++H) ((P++L)++H) := by simpa [append_assoc] using ha
    have hm1 : top M (P++L) := fun a hh => hM a (mem_append_left H hh)
    have hm2 : top M H := fun a hh => hM a (mem_append_right (P++L) hh)
    obtain ⟨hact,hnew⟩ := critical_three_block_label ha' hm1 hm2 hN hb
    refine ⟨L++M::H,hact,?_⟩
    simp only [childT,if_neg hend,if_neg hpr,if_neg hl,if_pos hcrit]
    simpa [Nat.add_comm] using has_three hnew
  · let j := i-(P.length+L.length)
    have hjp : 0<j := by dsimp [j]; omega
    have hj : j<H.length := by dsimp [j]; omega
    let A := H.take j
    let B := H.drop j
    have hH : H=A++B := (take_append_drop j H).symm
    have hA : ((P++L)++A).length=i := by simp [A,j,Nat.min_eq_left (Nat.le_of_lt hj)]; omega
    have hB : B.length=P.length+L.length+H.length-i := by simp [B,j]; omega
    have hA0 : A ≠ [] := by
      intro he
      have hlen : A.length=j := by simp [A,Nat.min_eq_left (Nat.le_of_lt hj)]
      simp [he] at hlen; omega
    have hB0 : B ≠ [] := by
      intro he
      simp [he] at hB
      omega
    have hsp : S=((P++L)++A)++B := by simp [S,hH,append_assoc]
    rw [site_eq_of_split hsp hA]
    have ha' : active ((Q++((P++L)++A))++B) (((P++L)++A)++B) :=
      by simpa [append_assoc,hH] using ha
    have hm1 : top M ((P++L)++A) := fun a hh => hM a (by change a ∈ S; rw [hsp]; exact mem_append_left _ hh)
    have hm2 : top M B := fun a hh => hM a (by change a ∈ S; rw [hsp]; exact mem_append_right _ hh)
    obtain ⟨hact,hnew⟩ := split_high_label ha' hm1 hm2 (hsp ▸ hN) (hH ▸ hb.2.2.1) hA0 hB0
    refine ⟨M::B,hact,?_⟩
    simpa [childT,hend,hpr,hl,hcrit,hB,Nat.add_comm] using has_down hnew

theorem hasLabel_exists {w : List Nat} (hn : w.Nodup) (hg : good w) :
    ∃ v, HasLabel w v := by
  rcases good_shape w hn hg with hD | ⟨P,L,H,rfl,hP,hL,hH,hL0,hH0,hPLH,hLH⟩
  · exact ⟨.down w.length,has_down hD⟩
  · exact ⟨.three P.length L.length H.length,has_three ⟨hP,hL,hH,hL0,hH0,hPLH,hLH⟩⟩
 
theorem hasLabel_unique {w : List Nat} {v v' : Label} (ha : HasLabel w v)
    (hb : HasLabel w v') : v=v' := by
  cases v with
  | down n =>
    cases v' with
    | down k => exact congrArg Label.down (ha.2.symm.trans hb.2)
    | three i j k =>
      obtain ⟨P,L,H,rfl,h,_,_,_⟩ := hb
      exact False.elim (block_not_dec h ha.1)
  | three i j k =>
    cases v' with
    | down n =>
      obtain ⟨P,L,H,rfl,h,_,_,_⟩ := ha
      exact False.elim (block_not_dec h hb.1)
    | three i' j' k' =>
      obtain ⟨P,L,H,hw,h,hPi,hLj,hHk⟩ := ha
      obtain ⟨P',L',H',hw',h',hPi',hLj',hHk'⟩ := hb
      obtain ⟨rfl,rfl,rfl⟩ := blocks_unique h h' (hw.symm.trans hw')
      simp [← hPi,← hLj,← hHk,← hPi',← hLj',← hHk']

theorem marked_split_unique {M : Nat} {A B C D : List Nat}
    (hA : M∉A) (hB : M∉B) (hC : M∉C) (hD : M∉D)
    (he : A++M::B=C++M::D) : A=C ∧ B=D := by
  have h1 : A++M::B <+ C++M::D := he ▸ Sublist.refl _
  have h2 : C++M::D <+ A++M::B := he ▸ Sublist.refl _
  obtain ⟨h1a,h1b⟩ := split_marker hC hD h1
  obtain ⟨h2a,h2b⟩ := split_marker hA hB h2
  exact ⟨h1a.eq_of_length (Nat.le_antisymm h1a.length_le h2a.length_le),
    h1b.eq_of_length (Nat.le_antisymm h1b.length_le h2b.length_le)⟩
 
def wordInv (n : Nat) (w : List Nat) : Prop :=
  w.Nodup ∧ (∀ a, a ∈ w ↔ a < n) ∧ avoids w

theorem max_rank_parent (n : Nat) (w : List Nat) :
    wordInv (n+1) w ↔ ∃ A B, w=A++n::B ∧ wordInv n (A++B) ∧ good B := by
  constructor
  · rintro ⟨hnd,hm,hav⟩
    have hn : n ∈ w := (hm n).2 (Nat.lt_succ_self n)
    obtain ⟨A,B,rfl,hA⟩ := eq_append_cons_of_mem hn
    have hB : n ∉ B := (nodup_cons.mp (hnd.sublist (sublist_append_right ..))).1
    have hsub : A++B <+ A++n::B := (Sublist.refl A).append ((Sublist.refl B).cons n)
    have htop : top n (A++B) := by
      intro a ha
      have h := (hm a).1 (hsub.subset ha)
      have han : a ≠ n := by
        intro he
        subst a
        exact (mem_append.mp ha).elim hA hB
      omega
    have hsplit := (max_insert_avoids_iff
        (fun a ha => htop a (mem_append_left _ ha))
        (fun b hb => htop b (mem_append_right _ hb))).mp hav
    refine ⟨A,B,rfl,⟨hnd.sublist hsub,?_,hsplit.1⟩,hsplit.2⟩
    intro a
    refine ⟨htop a,?_⟩
    intro hh
    have ha := (hm a).2 (Nat.lt_trans hh (Nat.lt_succ_self n))
    rcases mem_append.mp ha with ha | hb
    · exact mem_append_left _ ha
    · rcases mem_cons.mp hb with hh' | hb
      · omega
      · exact mem_append_right _ hb
  · rintro ⟨A,B,rfl,⟨hnd,hm,ha⟩,hgood⟩
    have htA : top n A := fun a hh => (hm a).1 (mem_append_left _ hh)
    have htB : top n B := fun a hh => (hm a).1 (mem_append_right _ hh)
    have hnB : n ∉ B := fun hh => Nat.lt_irrefl _ (htB n hh)
    have hnd' := nodup_append.mp hnd
    refine ⟨nodup_append.mpr ⟨hnd'.1,nodup_cons.mpr ⟨hnB,hnd'.2.1⟩,?_⟩,
      ?_,(max_insert_avoids_iff htA htB).mpr ⟨ha,hgood⟩⟩
    · intro a hA b hB
      rcases mem_cons.mp hB with hb | hb
      · subst b
        exact Nat.ne_of_lt (htA a hA)
      · exact hnd'.2.2 a hA b hb
    · intro a
      constructor
      · intro hm
        rcases mem_append.mp hm with hh | hh
        · exact Nat.lt_trans (htA a hh) (Nat.lt_succ_self n)
        · rcases mem_cons.mp hh with h | h
          · omega
          · exact Nat.lt_trans (htB a h) (Nat.lt_succ_self n)
      · intro hh
        by_cases he : a=n
        · subst a
          exact mem_append_cons_self
        have hlt : a<n := by omega
        rcases mem_append.mp ((hm a).2 hlt) with ha' | hb'
        · exact mem_append_left _ ha'
        · exact mem_append_right _ (mem_cons_of_mem n hb')

theorem max_rank_parent_unique (n : Nat) {w A B A' B' : List Nat}
    (he : w=A++n::B) (he' : w=A'++n::B')
    (h : wordInv n (A++B)) (h' : wordInv n (A'++B')) : A=A' ∧ B=B' := by
  have hN := fun hh => Nat.lt_irrefl n ((h.2.1 n).1 hh)
  have hN' := fun hh => Nat.lt_irrefl n ((h'.2.1 n).1 hh)
  exact marked_split_unique (fun ha => hN (mem_append_left _ ha))
    (fun hb => hN (mem_append_right _ hb)) (fun ha => hN' (mem_append_left _ ha))
    (fun hb => hN' (mem_append_right _ hb)) (he.symm.trans he')

theorem four_sublist_ofFn {n : Nat} {f : Fin n → Nat} {a b c d : Nat} :
    [a,b,c,d] <+ List.ofFn f ↔
      ∃ i j k l : Fin n, i<j ∧ j<k ∧ k<l ∧ f i=a ∧ f j=b ∧ f k=c ∧ f l=d := by
  let w := List.ofFn f
  have nW : w.length=n := length_ofFn
  let cast : Fin w.length → Fin n := Fin.cast nW
  have hget (i : Fin w.length) : w[i] = f (cast i) := by simp [w,cast,List.getElem_ofFn,Fin.cast]
  change [a,b,c,d] <+ w ↔ _
  constructor
  · intro hh
    obtain ⟨indices,hh,hInc⟩ := sublist_eq_map_getElem hh
    rcases indices with ⟨⟩ | ⟨i, ⟨⟩ | ⟨j, ⟨⟩ | ⟨k, ⟨⟩ | ⟨l, ⟨⟩ | ⟨e,es⟩⟩⟩⟩⟩
    all_goals try simp [hget] at hh
    simp [pairwise_cons] at hInc
    refine ⟨cast i,cast j,cast k,cast l,hInc.1.1,hInc.2.1.1,hInc.2.2,?_,?_,?_,?_⟩
    · exact hh.1.symm
    · exact hh.2.1.symm
    · exact hh.2.2.1.symm
    · exact hh.2.2.2.symm
  · rintro ⟨i,j,k,l,hij,hjk,hkl,rfl,rfl,rfl,rfl⟩
    let ic := Fin.cast nW.symm i
    let jc := Fin.cast nW.symm j
    let kc := Fin.cast nW.symm k
    let lc := Fin.cast nW.symm l
    have hie : ic < jc := hij
    have hje : jc < kc := hjk
    have hke : kc < lc := hkl
    have hik : ic < kc := Nat.lt_trans hie hje
    have hjl : jc < lc := Nat.lt_trans hje hke
    have hil : ic < lc := Nat.lt_trans hik hke
    have hs : [ic,jc,kc,lc].Pairwise (fun a b => a < b) := by
      simp [pairwise_cons,hie,hje,hke,hik,hjl,hil]
    simpa only [map_cons,map_nil,hget,cast,ic,jc,kc,lc,Fin.cast_cast,Fin.cast_refl,id]
      using map_getElem_sublist hs

def idxAvoid {n : Nat} (f : Fin n → Fin n) : Prop :=
  ∀ i j k l : Fin n, i<j → j<k → k<l →
    f j<f i → f k<f i → f l<f i → f j<f k → ¬ (f k<f l ∨ f l<f j)

theorem idxAvoid_iff {n : Nat} (f : Fin n → Fin n) :
    idxAvoid f ↔ avoids (List.ofFn (fun i => (f i).val)) := by
  constructor
  · intro h m a b c hs ham hbm hcm hab
    obtain ⟨i,j,k,l,hi,hj,hk,rfl,rfl,rfl,rfl⟩ := four_sublist_ofFn.mp hs
    exact h i j k l hi hj hk ham hbm hcm hab
  · intro h i j k l hij hjk hkl ham hbm hcm hab
    apply h _ _ _ _ (four_sublist_ofFn.mpr ⟨i,j,k,l,hij,hjk,hkl,rfl,rfl,rfl,rfl⟩)
      ham hbm hcm hab

theorem rank_list_normalization {n : Nat} (f : Fin n → Fin n)
    (hI : ∀ i j, f i=f j → i=j) (hSurj : ∀ y, ∃ x, f x=y) :
    idxAvoid f ↔ wordInv n (List.ofFn (fun i => (f i).val)) := by
  have hN : (List.ofFn (fun i => (f i).val)).Nodup := by
    rw [List.Nodup, List.pairwise_iff_getElem]
    intro i j hi hj hij he
    simp only [List.getElem_ofFn] at he
    have h := congrArg Fin.val (hI _ _ (Fin.ext he))
    simp only at h
    omega
  have hM (a : Nat) : a ∈ List.ofFn (fun i => (f i).val) ↔ a<n := by
    rw [mem_ofFn]
    constructor
    · rintro ⟨i,rfl⟩; exact (f i).isLt
    · intro ha
      obtain ⟨i,hi⟩ := hSurj ⟨a,ha⟩
      exact ⟨i,congrArg Fin.val hi⟩
  exact ⟨fun hh => ⟨hN,hM,(idxAvoid_iff f).mp hh⟩,fun hh => (idxAvoid_iff f).mpr hh.2.2⟩

theorem word_length {n : Nat} {w : List Nat} (h : wordInv n w) : w.length=n := by
  have hperm : w ~ List.range n :=
    (List.perm_ext_iff_of_nodup h.1 List.nodup_range).mpr (by
      intro a
      rw [List.mem_range]
      exact h.2.1 a)
  simpa using hperm.length_eq

def rankFn {n : Nat} {w : List Nat} (h : wordInv n w) (i : Fin n) : Fin n :=
  let ii : i.val < w.length := word_length h ▸ i.isLt
  ⟨w[i.val]'ii, (h.2.1 _).mp (List.mem_of_getElem (i:=i.val) (h:=ii) rfl)⟩

theorem rankFn_word {n : Nat} {w : List Nat} (h : wordInv n w) :
    List.ofFn (fun i => (rankFn h i).val) = w := by
  apply List.ext_getElem
  · simp [word_length h]
  · intro i h1 h2
    simp [List.getElem_ofFn,rankFn]

theorem rankFn_injective {n : Nat} {w : List Nat} (h : wordInv n w) :
    ∀ i j, rankFn h i=rankFn h j → i=j := by
  intro i j he
  have hI := congrArg Fin.val he
  simp [rankFn] at hI
  have h1 : i.val < w.length := word_length h ▸ i.isLt
  have h2 : j.val < w.length := word_length h ▸ j.isLt
  have hP := (List.pairwise_iff_getElem.mp h.1)
  apply Fin.ext
  apply Nat.le_antisymm
  · exact Nat.le_of_not_gt (fun hj => hP j.val i.val h2 h1 hj hI.symm)
  · exact Nat.le_of_not_gt (fun hi => hP i.val j.val h1 h2 hi hI)

theorem rankFn_surjective {n : Nat} {w : List Nat} (h : wordInv n w) :
    ∀ y, ∃ x, rankFn h x=y := by
  intro y
  have hy := (h.2.1 y.val).mpr y.isLt
  obtain ⟨i,hi,he⟩ := List.getElem_of_mem hy
  let fi : Fin n := ⟨i,word_length h ▸ hi⟩
  refine ⟨fi,?_⟩
  apply Fin.ext
  simpa [rankFn,fi] using he

theorem rankFn_avoids {n : Nat} {w : List Nat} (h : wordInv n w) :
    idxAvoid (rankFn h) := by
  apply (idxAvoid_iff (rankFn h)).mpr
  rw [rankFn_word]
  exact h.2.2

theorem rank_list_injective {n : Nat} {f g : Fin n → Fin n}
    (he : List.ofFn (fun i => (f i).val) = List.ofFn (fun i => (g i).val)) : f=g := by
  funext i
  apply Fin.ext
  have h := congrArg (fun w : List Nat => w[i.val]?) he
  simpa [List.getElem?_ofFn,i.isLt] using h

def goodB (l : List Nat) : Bool :=
  l.all (fun a => l.all (fun b => l.all (fun c =>
    !(List.isSublist [a,b,c] l && decide (a < b) && decide (b < c ∨ c < a)))))

theorem goodB_spec (w : List Nat) : goodB w = true ↔ good w := by
  have htest (a b c : Nat) :
      (List.isSublist [a,b,c] w && decide (a < b) && decide (b < c ∨ c < a)) = true
        ↔ ([a,b,c] <+ w ∧ a < b) ∧ (b < c ∨ c < a) := by
    rw [Bool.and_eq_true_iff, Bool.and_eq_true_iff, decide_eq_true_eq,
      decide_eq_true_eq]
    exact and_congr (and_congr List.isSublist_iff_sublist Iff.rfl) Iff.rfl
  simp only [goodB, List.all_eq_true, Bool.not_eq_true', Bool.eq_false_iff]
  constructor
  · intro h a b c hs hab hc
    have hm : ∀ d ∈ [a,b,c], d ∈ w := fun _ hd => hs.subset hd
    exact h a (hm a (by simp)) b (hm b (by simp)) c (hm c (by simp))
      ((htest a b c).mpr ⟨⟨hs,hab⟩,hc⟩)
  · intro h a _ b _ c _ ht
    obtain ⟨⟨hs,hab⟩,hc⟩ := (htest a b c).mp ht
    exact h a b c hs hab hc

def insertion (n i : Nat) (w : List Nat) : List Nat := w.take i ++ n :: w.drop i
def legalIndices (w : List Nat) : List Nat :=
  (List.range (w.length+1)).filter (fun i => goodB (w.drop i))
def children (n : Nat) (w : List Nat) : List (List Nat) :=
  (legalIndices w).map (fun i => insertion n i w)

theorem legalIndices_spec {w : List Nat} {i : Nat} :
    i ∈ legalIndices w ↔ i ≤ w.length ∧ good (w.drop i) := by
  simp only [legalIndices, List.mem_filter, List.mem_range, goodB_spec]
  rw [Nat.lt_succ_iff]

def levels : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => (levels n).flatMap (children n)

theorem mem_levels (n : Nat) (w : List Nat) : w ∈ levels n ↔ wordInv n w := by
  induction n generalizing w with
  | zero =>
    constructor
    · intro hw
      have he : w=[] := by simpa [levels] using hw
      subst w
      simp [wordInv, avoids]
    · intro hw
      have hlen := word_length hw
      exact by simpa [levels] using List.length_eq_zero_iff.mp hlen
  | succ n ih =>
    constructor
    · intro hw
      change w ∈ (levels n).flatMap (children n) at hw
      rcases List.mem_flatMap.mp hw with ⟨v, hv, hchild⟩
      rcases List.mem_map.mp hchild with ⟨i, hi, he⟩
      obtain ⟨hil, hg⟩ := legalIndices_spec.mp hi
      have hinv := (ih v).mp hv
      apply (max_rank_parent n w).mpr
      refine ⟨v.take i,v.drop i,he.symm,?_,hg⟩
      rwa [List.take_append_drop]
    · intro hw
      obtain ⟨A, B, he, hp, hg⟩ := (max_rank_parent n w).mp hw
      change w ∈ (levels n).flatMap (children n)
      apply List.mem_flatMap.mpr
      refine ⟨A++B,(ih _).mpr hp,List.mem_map.mpr ⟨A.length, ?_, ?_⟩⟩
      · apply legalIndices_spec.mpr
        rw [List.drop_left, List.length_append]
        exact ⟨by omega, hg⟩
      · simpa [insertion, List.take_left, List.drop_left] using he.symm

theorem insertion_eq_injective {n i i' : Nat} {v v' : List Nat}
    (hv : wordInv n v) (hv' : wordInv n v')
    (hi : i≤v.length) (hi' : i'≤v'.length)
    (he : insertion n i v=insertion n i' v') : v=v' ∧ i=i' := by
  obtain ⟨ha, hb⟩ := max_rank_parent_unique n (w:=insertion n i v) rfl he
    (by simpa only [List.take_append_drop] using hv)
    (by simpa only [List.take_append_drop] using hv')
  constructor
  · have h : v.take i ++ v.drop i = v'.take i' ++ v'.drop i' := by rw [ha,hb]
    simpa only [List.take_append_drop] using h
  · have h := congrArg List.length ha
    simpa only [List.length_take, Nat.min_eq_left hi, Nat.min_eq_left hi'] using h

theorem nodup_map_local {α β : Type} {f : α → β} {l : List α} (hd : l.Nodup)
    (hf : ∀ a ∈ l, ∀ b ∈ l, f a=f b → a=b) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp hd
    apply List.nodup_cons.mpr
    refine ⟨?_,ih hl (fun b hb c hc => hf b (by simp [hb]) c (by simp [hc]))⟩
    intro hm
    obtain ⟨b,hb,he⟩ := List.mem_map.mp hm
    exact ha (hf a (by simp) b (by simp [hb]) he.symm ▸ hb)

theorem nodup_children {n : Nat} {w : List Nat} (h : wordInv n w) :
    (children n w).Nodup := by
  apply nodup_map_local (List.nodup_range.sublist (List.filter_sublist))
  intro i hi i' hi' he
  exact (insertion_eq_injective h h (legalIndices_spec.mp hi).1 (legalIndices_spec.mp hi').1 he).2

theorem children_parent_injective {n : Nat} {v v' w : List Nat} (hv : wordInv n v)
    (hv' : wordInv n v') (h : w ∈ children n v) (h' : w ∈ children n v') : v=v' := by
  obtain ⟨i,hi,he⟩ := List.mem_map.mp h
  obtain ⟨i',hi',he'⟩ := List.mem_map.mp h'
  exact (insertion_eq_injective hv hv' (legalIndices_spec.mp hi).1
    (legalIndices_spec.mp hi').1 (he.trans he'.symm)).1

theorem nodup_flatMap_local {α β : Type} {f : α → List β} {l : List α}
    (hd : l.Nodup) (hch : ∀ a ∈ l, (f a).Nodup)
    (hf : ∀ a ∈ l, ∀ b ∈ l, ∀ c, c ∈ f a → c ∈ f b → a=b) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp hd
    apply List.nodup_append.mpr
    refine ⟨hch a (by simp),ih hl (fun b hb => hch b (by simp [hb]))
      (fun b hb c hc => hf b (by simp [hb]) c (by simp [hc])),?_⟩
    intro x hx y hy hxy
    subst y
    obtain ⟨b,hb,hxb⟩ := List.mem_flatMap.mp hy
    exact ha (hf a (by simp) b (by simp [hb]) x hx hxb ▸ hb)

theorem nodup_levels (n : Nat) : (levels n).Nodup := by
  induction n with
  | zero => decide
  | succ n ih =>
    apply nodup_flatMap_local ih (fun v hv => nodup_children ((mem_levels n v).mp hv))
    exact fun v hv v' hv' _ h h' =>
      children_parent_injective ((mem_levels n v).mp hv) ((mem_levels n v').mp hv') h h'

theorem good_drop_iff_of_active {P S : List Nat} (ha : active (P++S) S) (i : Nat) :
    good ((P++S).drop i) ↔ P.length ≤ i := by
  constructor
  · intro hg
    have h := ha.2.2 _ (List.drop_suffix _ _) hg
    rw [List.length_drop, List.length_append] at h
    omega
  · intro hi
    have he : i=P.length+(i-P.length) := by omega
    rw [he, ← List.drop_drop, List.drop_left]
    exact good_of_sublist (List.drop_suffix _ _).sublist ha.2.1

theorem legalIndices_eq {P S : List Nat} (ha : active (P++S) S) :
    legalIndices (P++S) = (List.range (S.length+1)).map (P.length+·) := by
  simp only [legalIndices, List.length_append]
  rw [Nat.add_assoc, List.range_add, List.filter_append]
  have h₁ : ((List.range P.length).filter (fun i => goodB ((P++S).drop i)))=[] := by
    apply List.filter_eq_nil_iff.mpr
    intro i hi hg
    have a := (good_drop_iff_of_active ha i).mp ((goodB_spec _).mp hg)
    have b := List.mem_range.mp hi
    omega
  have h₂ : (((List.range (S.length+1)).map (P.length+·)).filter
      (fun i => goodB ((P++S).drop i)))=(List.range (S.length+1)).map (P.length+·) := by
    apply List.filter_eq_self.mpr
    intro i hi
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
    exact (goodB_spec _).mpr ((good_drop_iff_of_active ha _).mpr (by omega))
  rw [h₁,h₂,List.nil_append]

theorem insertion_at_site (M i : Nat) (P S : List Nat) :
    insertion M (P.length+i) (P++S) = site M i P S := by
  simp only [insertion, site, List.take_append, List.drop_append, Nat.add_sub_cancel_left]
  rw [List.take_of_length_le (by omega), List.drop_of_length_le (by omega), List.nil_append]

theorem children_at_sites {n : Nat} {P S : List Nat} (ha : active (P++S) S) :
    children n (P++S) = (List.range (S.length+1)).map (fun i => site n i P S) := by
  simp only [children, legalIndices_eq ha, List.map_map]
  exact List.map_congr_left fun i _ => insertion_at_site n i P S

noncomputable def getActive (w : List Nat) : List Nat := (active_exists w).choose
theorem getActive_spec (w : List Nat) : active w (getActive w) := (active_exists w).choose_spec

noncomputable def labelOf (w : List Nat) : Label :=
  by
    classical
    exact if h : ∃ l, HasLabel (getActive w) l then h.choose else .down 0

theorem labelOf_eq {w s : List Nat} {l : Label} (ha : active w s) (hl : HasLabel s l) :
    labelOf w=l := by
  have hs := active_unique (getActive_spec w) ha
  have he : ∃ l', HasLabel (getActive w) l' := ⟨l,hs.symm ▸ hl⟩
  unfold labelOf
  rw [dif_pos he]
  exact hasLabel_unique (hs ▸ he.choose_spec) hl

theorem active_nonempty {w s : List Nat} (h0 : w ≠ []) (h : active w s) : s ≠ [] := by
  have hgood : good [w.getLast h0] := dec_good (by simp [dec])
  have hsub : [w.getLast h0] <:+ w :=
    ⟨w.take (w.length - 1), List.take_append_getLast w h0⟩
  have hlen := h.2.2 _ hsub hgood
  intro hs
  simp [hs] at hlen

def labelChildren : Label → List Label
  | .down l => (List.range (l+1)).map (childD l)
  | .three p l h => (List.range (p+l+h+1)).map (childT p l h)

theorem label_children_eq {n : Nat} {w : List Nat} (hn : n≠0) (hw : wordInv n w) :
    (children n w).map labelOf = labelChildren (labelOf w) := by
  let S := getActive w
  have ha : active w S := getActive_spec w
  have hw0 : w ≠ [] := by
    intro hnil
    have h := word_length hw
    simp [hnil] at h
    omega
  have hS0 : S ≠ [] := active_nonempty hw0 ha
  have hN : S.Nodup := hw.1.sublist ha.1.sublist
  have htop : top n S := fun a hm => (hw.2.1 a).1 (ha.1.sublist.subset hm)
  obtain ⟨P,hP⟩ := ha.1
  have hwPS : w = P++S := hP.symm
  have ha' : active (P++S) S := hwPS ▸ ha
  rcases hasLabel_exists hN ha.2.1 with ⟨v,hv⟩
  rw [labelOf_eq ha hv, hwPS, children_at_sites ha', List.map_map]
  cases v with
  | down k =>
    obtain ⟨hd,hk⟩ := hv
    subst k
    apply List.map_congr_left
    intro i hi
    have hil : i≤S.length := by have h := List.mem_range.mp hi; omega
    obtain ⟨W,hW,hWl⟩ := all_dec_children ha' htop hN hd hS0 hil
    exact labelOf_eq hW hWl
  | three p l h =>
    obtain ⟨A,L,H,he,hb,hp,hl,hh⟩ := hv
    subst p; subst l; subst h
    have hlen : S.length=A.length+L.length+H.length := by rw [he]; simp [Nat.add_assoc]
    rw [labelChildren, ← hlen]
    apply List.map_congr_left
    intro i hi
    have hil : i≤A.length+L.length+H.length := by have h := List.mem_range.mp hi; omega
    rw [he] at ha' htop hN ⊢
    obtain ⟨W,hW,hWl⟩ := all_three_children ha' htop hN hb hil
    exact labelOf_eq hW hWl

theorem flatMap_congr_local {α β : Type} {xs : List α} {f g : α → List β}
    (h : ∀ a ∈ xs, f a=g a) : xs.flatMap f=xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.flatMap_cons, h a (by simp),
      ih (fun x hx => h x (by simp [hx]))]

def labelLevels : Nat → List Label
  | 0 => [.down 1]
  | n+1 => (labelLevels n).flatMap labelChildren

theorem levels_labels_exact (n : Nat) :
    (levels (n+1)).map labelOf = labelLevels n := by
  induction n with
  | zero =>
    change (children 0 []).map labelOf = [.down 1]
    have h : labelOf [0] = .down 1 := by
      apply labelOf_eq (s:=[0])
      · refine ⟨⟨[],rfl⟩,dec_good (by simp [dec]),?_⟩
        intro z hz _
        exact hz.sublist.length_le
      · simp [HasLabel,dec]
    change [labelOf [0]]=[.down 1]
    rw [h]
  | succ n ih =>
    change ((levels (n+1)).flatMap (children (n+1))).map labelOf =
      (labelLevels n).flatMap labelChildren
    rw [List.map_flatMap, ← ih, List.flatMap_map]
    apply flatMap_congr_local
    intro w hw
    exact label_children_eq (by omega) ((mem_levels _ _).mp hw)

theorem levels_counts (n : Nat) : (levels (n+1)).length = (labelLevels n).length := by
  have h := congrArg List.length (levels_labels_exact n)
  simpa only [List.length_map] using h

end A165542

namespace A165542
open Filter
open scoped Topology

noncomputable def evalWord (W : Label→ℂ) (l : List Label) : ℂ := (l.map W).sum
noncomputable def evalSeries (t : ℂ) (W : Label→ℂ) : ℂ :=
  ∑' n, t^(n+1)*evalWord W (labelLevels n)

end A165542

namespace A165542
open Filter
open scoped Topology BigOperators

noncomputable def dStat (y : ℂ) : Label→ℂ
  | .down l => y^l
  | .three _ _ _ => 0

noncomputable def hStat (x y z : ℂ) : Label→ℂ
  | .down _ => 0
  | .three p l h => x^p*y^l*z^h

end A165542

namespace A165542
open Filter
open scoped Topology BigOperators

end A165542

namespace A165542
open Filter
open scoped Topology BigOperators

noncomputable def D (t y : ℂ) : ℂ := evalSeries t (dStat y)
noncomputable def H (t x y z : ℂ) : ℂ := evalSeries t (hStat x y z)
end A165542

namespace A165542
open Filter
open scoped Topology BigOperators

noncomputable def Q (t y : ℂ) : ℂ := D t y+H t 1 1 y

end A165542

namespace A165542
open Filter
open scoped Topology BigOperators

def seq (n : ℕ) : ℕ := (levels n).length

end A165542

namespace A165542
open Filter
open scoped Topology BigOperators

end A165542

namespace A165542Analytic
open Filter Set
open scoped Topology BigOperators ComplexOrder

end A165542Analytic

namespace A165542Scalar
open Filter
open scoped Topology

end A165542Scalar

namespace A165542Scalar
open Filter Set A165542Analytic
open scoped Topology BigOperators

end A165542Scalar

namespace A165542Scalar
open Filter Set A165542Analytic
open scoped Topology BigOperators

end A165542Scalar

namespace A165542Scalar
open Filter Set A165542Analytic
open scoped Topology BigOperators

end A165542Scalar

namespace A165542Scalar
open Filter Set A165542Analytic
open scoped Topology BigOperators

end A165542Scalar

namespace A165542Scalar
open Filter Set A165542Analytic
open scoped Topology BigOperators

end A165542Scalar

namespace A165542Connection
open A165542Analytic A165542Scalar Filter Set
open scoped Topology BigOperators

end A165542Connection

namespace A165542Recurrence
open Polynomial Module Filter
open scoped BigOperators Topology

end A165542Recurrence

namespace A165542Connection
open A165542Analytic A165542Scalar A165542Recurrence Filter Set
open scoped Topology BigOperators

end A165542Connection

namespace A165542
open scoped BigOperators

def contains4123 {n : ℕ} (f : Fin n → Fin n) : Prop :=
  ∃ (i j k l : Fin n), i<j ∧ j<k ∧ k<l ∧ f j<f k ∧ f k<f l ∧ f l<f i

def contains4231 {n : ℕ} (f : Fin n → Fin n) : Prop :=
  ∃ (i j k l : Fin n), i<j ∧ j<k ∧ k<l ∧ f l<f j ∧ f j<f k ∧ f k<f i

theorem idxAvoid_iff_two_patterns {n : ℕ} (f : Fin n → Fin n) :
    idxAvoid f ↔ ¬contains4123 f ∧ ¬contains4231 f := by
  constructor
  · intro h
    constructor
    · rintro ⟨i,j,k,l,hij,hjk,hkl,hfv,hfw,hfx⟩
      exact (h i j k l hij hjk hkl (hfv.trans (hfw.trans hfx)) (hfw.trans hfx) hfx hfv)
        (Or.inl hfw)
    · rintro ⟨i,j,k,l,hij,hjk,hkl,hfv,hfw,hfx⟩
      exact (h i j k l hij hjk hkl (hfw.trans hfx) hfx (hfv.trans (hfw.trans hfx)) hfw)
        (Or.inr hfv)
  · rintro ⟨h₄,h₃⟩ i j k l hij hjk hkl hv hw hx hy (hz | hz)
    · exact h₄ ⟨i,j,k,l,hij,hjk,hkl,hy,hz,hx⟩
    · exact h₃ ⟨i,j,k,l,hij,hjk,hkl,hz,hy,hw⟩

noncomputable def patternEquiv (n : ℕ) :
    {p : Equiv.Perm (Fin n) // ¬contains4123 p ∧ ¬contains4231 p} ≃
      {w : List Nat // w∈levels n} where
  toFun p :=
    ⟨List.ofFn (fun i => (p.1 i).val),
      (mem_levels _ _).mpr ((rank_list_normalization p.1
        (fun i j h => p.1.injective h) p.1.surjective).mp
        ((idxAvoid_iff_two_patterns p.1).mpr p.2))⟩
  invFun w :=
    let h := (mem_levels _ _).mp w.2
    ⟨Equiv.ofBijective (rankFn h)
      ⟨fun i j he => rankFn_injective h i j he,rankFn_surjective h⟩,
      (idxAvoid_iff_two_patterns (rankFn h)).mp (rankFn_avoids h)⟩
  left_inv p := by
    apply Subtype.ext
    apply Equiv.ext
    intro i
    have hw := (rank_list_normalization p.1 (fun i j he => p.1.injective he)
      p.1.surjective).mp ((idxAvoid_iff_two_patterns p.1).mpr p.2)
    change rankFn hw i=p.1 i
    have hf := rank_list_injective (rankFn_word hw)
    exact congrFun hf i
  right_inv w := by
    apply Subtype.ext
    exact rankFn_word ((mem_levels _ _).mp w.2)

noncomputable def patternCount (n : ℕ) : ℕ :=
  Nat.card {p : Equiv.Perm (Fin n) // ¬contains4123 p ∧ ¬contains4231 p}

theorem patternCount_eq_seq (n : ℕ) : patternCount n=seq n := by
  classical
  unfold patternCount
  rw [Nat.card_congr (patternEquiv n)]
  let s := (levels n).toFinset
  have hm : ∀ w : List Nat, w∈s ↔ w∈levels n := fun w => List.mem_toFinset
  let : Fintype {w : List Nat // w∈levels n} := Fintype.ofFinset s hm
  rw [Nat.card_eq_fintype_card]
  exact (Fintype.card_ofFinset s hm).trans (List.toFinset_card_of_nodup (nodup_levels n))

end A165542

namespace A165542Connection
open scoped BigOperators

end A165542Connection

namespace A165542Connection
open scoped BigOperators

end A165542Connection

namespace A165542OfficialBridge

open OMA.S_oeis_a165542
open scoped BigOperators

theorem pat4123 {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Contains σ p4123 ↔ A165542.contains4123 σ := by
  constructor
  · rintro ⟨f,hf,hp⟩
    refine ⟨f 0, f 1, f 2, f 3, hf (by decide), hf (by decide), hf (by decide), ?_, ?_, ?_⟩
    · exact (hp 1 2).2 (by decide)
    · exact (hp 2 3).2 (by decide)
    · exact (hp 3 0).2 (by decide)
  · rintro ⟨i,j,k,l,hij,hjk,hkl,hjk',hkl',hli'⟩
    refine ⟨![i,j,k,l], ?_, ?_⟩
    · intro x y hxy
      fin_cases x <;> fin_cases y <;> simp_all <;> omega
    · intro x y
      fin_cases x <;> fin_cases y <;> simp_all [p4123] <;> omega

theorem pat4231 {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Contains σ p4231 ↔ A165542.contains4231 σ := by
  constructor
  · rintro ⟨f,hf,hp⟩
    refine ⟨f 0, f 1, f 2, f 3, hf (by decide), hf (by decide), hf (by decide), ?_, ?_, ?_⟩
    · exact (hp 3 1).2 (by decide)
    · exact (hp 1 2).2 (by decide)
    · exact (hp 2 0).2 (by decide)
  · rintro ⟨i,j,k,l,hij,hjk,hkl,hlj',hjk',hki'⟩
    refine ⟨![i,j,k,l], ?_, ?_⟩
    · intro x y hxy
      fin_cases x <;> fin_cases y <;> simp_all <;> omega
    · intro x y
      fin_cases x <;> fin_cases y <;> simp_all [p4231] <;> omega

theorem countMatch (n : ℕ) : a n = A165542.patternCount n := by
  unfold a A165542.patternCount
  rw [← Nat.card_coe_set_eq]
  apply Nat.card_congr (Equiv.subtypeEquivRight _)
  intro σ
  simp only [Set.mem_ofPred_eq, pat4231, pat4123, and_comm]

end A165542OfficialBridge

-- Step proof (proverF2r for @YevhenDiachenko0): a consequence of the copied lemmas.
namespace F2rA165542

open A165542 Finset

/-- The state of the reduction's path count that a label of the parent's tree stands for. -/
def enc : Label → ℕ ⊕ (ℕ × ℕ × ℕ)
  | .down l => Sum.inl l
  | .three p l h => Sum.inr (p, l, h)

/-- Labels reachable from `down 1`: positive down length, positive low and middle blocks. -/
def Good : Label → Prop
  | .down l => 1 ≤ l
  | .three _ l h => 1 ≤ l ∧ 1 ≤ h

/-- Levels of the label tree grown from an arbitrary root. -/
def LL (v : Label) : ℕ → List Label
  | 0 => [v]
  | n+1 => (LL v n).flatMap labelChildren

theorem LL_succ' (v : Label) : ∀ n, LL v (n+1) = (labelChildren v).flatMap (fun c => LL c n)
  | 0 => by simp [LL]
  | n+1 => by
      rw [LL, LL_succ' v n, List.flatMap_assoc]
      rfl

theorem labelLevels_eq : ∀ n, labelLevels n = LL (.down 1) n
  | 0 => rfl
  | n+1 => by
      show (labelLevels n).flatMap labelChildren = (LL (.down 1) n).flatMap labelChildren
      rw [labelLevels_eq n]

theorem lsum_range (g : ℕ → ℕ) : ∀ n, ((List.range n).map g).sum = ∑ i ∈ range n, g i
  | 0 => by simp
  | n+1 => by
      rw [List.range_succ, List.map_append, List.sum_append, lsum_range g n,
        Finset.sum_range_succ]
      simp

theorem good_childD {L i : ℕ} (hL : 1 ≤ L) : Good (childD L i) := by
  unfold childD
  split_ifs
  · exact ⟨hL, le_refl 1⟩
  · show 1 ≤ L - i + 1
    omega

theorem good_childT {p l h i : ℕ} (hl : 1 ≤ l) (hh : 1 ≤ h) : Good (childT p l h i) := by
  unfold childT
  split_ifs
  · exact ⟨hh, le_refl 1⟩
  · exact ⟨hl, hh⟩
  · exact ⟨by omega, hh⟩
  · exact ⟨hl, by omega⟩
  · show 1 ≤ p + l + h - i + 1
    omega

theorem good_of_mem {v c : Label} (hv : Good v) (hc : c ∈ labelChildren v) : Good c := by
  cases v with
  | down L =>
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
    exact good_childD hv
  | three p l h =>
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
    exact good_childT hv.1 hv.2

theorem step_down (f : ℕ ⊕ (ℕ × ℕ × ℕ) → ℕ) (l : ℕ) :
    ((labelChildren (.down (l+1))).map (fun c => f (enc c))).sum =
      (∑ j ∈ range (l+1), f (Sum.inl (j+2))) + f (Sum.inr (0, l+1, 1)) := by
  simp only [labelChildren, List.map_map]
  rw [lsum_range, Finset.sum_range_succ]
  congr 1
  · conv_rhs => rw [← Finset.sum_range_reflect]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    simp only [Function.comp, childD, if_neg (show i ≠ l + 1 by omega), enc]
    congr 2
    omega
  · simp [childD, enc]

theorem step_three (f : ℕ ⊕ (ℕ × ℕ × ℕ) → ℕ) (p l h : ℕ) (hl : 1 ≤ l) (hh : 1 ≤ h) :
    ((labelChildren (.three p l h)).map (fun c => f (enc c))).sum =
      (∑ j ∈ range (p+1), f (Sum.inr (j+1, l, h))) +
      (∑ j ∈ range (l-1), f (Sum.inr (1, j+1, h))) +
      f (Sum.inr (0, l, h+1)) +
      (∑ j ∈ range (h-1), f (Sum.inl (j+2))) + f (Sum.inr (0, h, 1)) := by
  obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
  obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
  simp only [labelChildren, List.map_map, Nat.add_sub_cancel]
  rw [lsum_range]
  set F : ℕ → ℕ := (fun c => f (enc c)) ∘ childT p (l'+1) (h'+1) with hF
  have e0 : ∑ i ∈ range (p + (l'+1) + (h'+1) + 1), F i =
      (∑ i ∈ range p, F i) + (∑ k ∈ range (l'+1), F (p + k)) + F (p + (l'+1)) +
      (∑ k ∈ range h', F (p + (l'+1) + 1 + k)) + F (p + (l'+1) + (h'+1)) := by
    rw [Finset.sum_range_succ]
    have e1 : p + (l'+1) + (h'+1) = (p + (l'+1) + 1) + h' := by omega
    rw [e1, Finset.sum_range_add, Finset.sum_range_succ, Finset.sum_range_add]
  have hA : ∑ i ∈ range p, F i = ∑ j ∈ range p, f (Sum.inr (j+2, l'+1, h'+1)) := by
    conv_rhs => rw [← Finset.sum_range_reflect]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hc : childT p (l'+1) (h'+1) i = .three (1 + (p - i)) (l'+1) (h'+1) := by
      unfold childT
      split_ifs <;> first | rfl | omega
    simp only [hF, Function.comp, hc, enc]
    congr 2
    ext <;> simp <;> omega
  have hB : ∑ k ∈ range (l'+1), F (p + k) = ∑ j ∈ range (l'+1), f (Sum.inr (1, j+1, h'+1)) := by
    conv_rhs => rw [← Finset.sum_range_reflect]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' := Finset.mem_range.mp hk
    have hc : childT p (l'+1) (h'+1) (p + k) = .three 1 (p + (l'+1) - (p + k)) (h'+1) := by
      unfold childT
      split_ifs <;> first | rfl | omega
    simp only [hF, Function.comp, hc, enc]
    congr 2
    ext <;> simp <;> omega
  have hC : F (p + (l'+1)) = f (Sum.inr (0, l'+1, h'+1+1)) := by
    have hc : childT p (l'+1) (h'+1) (p + (l'+1)) = .three 0 (l'+1) (h'+1+1) := by
      unfold childT
      split_ifs <;> first | rfl | omega
    simp only [hF, Function.comp, hc, enc]
  have hD : ∑ k ∈ range h', F (p + (l'+1) + 1 + k) = ∑ j ∈ range h', f (Sum.inl (j+2)) := by
    conv_rhs => rw [← Finset.sum_range_reflect]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' := Finset.mem_range.mp hk
    have hc : childT p (l'+1) (h'+1) (p + (l'+1) + 1 + k) =
        .down (p + (l'+1) + (h'+1) - (p + (l'+1) + 1 + k) + 1) := by
      unfold childT
      split_ifs <;> first | rfl | omega
    simp only [hF, Function.comp, hc, enc]
    congr 2
    omega
  have hE : F (p + (l'+1) + (h'+1)) = f (Sum.inr (0, h'+1, 1)) := by
    have hc : childT p (l'+1) (h'+1) (p + (l'+1) + (h'+1)) = .three 0 (h'+1) 1 := by
      unfold childT
      split_ifs <;> first | rfl | omega
    simp only [hF, Function.comp, hc, enc]
  rw [e0, hA, hB, hC, hD, hE, Finset.sum_range_succ' (fun j => f (Sum.inr (j+1, l'+1, h'+1))),
    Finset.sum_range_succ (fun j => f (Sum.inr (1, j+1, h'+1)))]
  ring

theorem key (paths : ℕ → ℕ ⊕ (ℕ × ℕ × ℕ) → ℕ)
    (h0 : ∀ x, paths 0 x = 1)
    (hD : ∀ n l, paths (n+1) (Sum.inl (l+1)) =
      (∑ j ∈ range (l+1), paths n (Sum.inl (j+2))) + paths n (Sum.inr (0, l+1, 1)))
    (hT : ∀ n h l m, paths (n+1) (Sum.inr (h, l, m)) =
      (∑ j ∈ range (h+1), paths n (Sum.inr (j+1, l, m))) +
      (∑ j ∈ range (l-1), paths n (Sum.inr (1, j+1, m))) +
      paths n (Sum.inr (0, l, m+1)) +
      (∑ j ∈ range (m-1), paths n (Sum.inl (j+2))) + paths n (Sum.inr (0, m, 1))) :
    ∀ n v, Good v → (LL v n).length = paths n (enc v) := by
  intro n
  induction n with
  | zero => intro v _; simp [LL, h0]
  | succ n ih =>
    intro v hv
    rw [LL_succ', List.length_flatMap]
    have hmap : (labelChildren v).map (fun c => (LL c n).length) =
        (labelChildren v).map (fun c => paths n (enc c)) := by
      apply List.map_congr_left
      intro c hc
      exact ih c (good_of_mem hv hc)
    rw [hmap]
    cases v with
    | down L =>
      obtain ⟨l, rfl⟩ : ∃ l, L = l + 1 := ⟨L - 1, by have : 1 ≤ L := hv; omega⟩
      rw [step_down (paths n) l]
      simp only [enc]
      rw [hD]
    | three p l h =>
      rw [step_three (paths n) p l h hv.1 hv.2]
      simp only [enc]
      rw [hT]

theorem final (P : ℕ → ℕ ⊕ (ℕ × ℕ × ℕ) → ℕ)
    (h0 : ∀ x, P 0 x = 1)
    (hD0 : ∀ n, P (n+1) (Sum.inl 0) = P n (Sum.inl 1))
    (hD : ∀ n l, P (n+1) (Sum.inl (l+1)) =
      (∑ j ∈ range (l+1), P n (Sum.inl (j+2))) + P n (Sum.inr (0, l+1, 1)))
    (hT : ∀ n h l m, P (n+1) (Sum.inr (h, l, m)) =
      (∑ j ∈ range (h+1), P n (Sum.inr (j+1, l, m))) +
      (∑ j ∈ range (l-1), P n (Sum.inr (1, j+1, m))) +
      P n (Sum.inr (0, l, m+1)) +
      (∑ j ∈ range (m-1), P n (Sum.inl (j+2))) + P n (Sum.inr (0, m, 1))) :
    ∀ n, OMA.S_oeis_a165542.a n = P n (Sum.inl 0) := by
  intro n
  rw [A165542OfficialBridge.countMatch, A165542.patternCount_eq_seq]
  cases n with
  | zero =>
    rw [h0]
    rfl
  | succ n =>
    rw [hD0]
    show (A165542.levels (n+1)).length = P n (Sum.inl 1)
    rw [A165542.levels_counts, labelLevels_eq]
    exact key P h0 hD hT n (.down 1) (le_refl 1)

end F2rA165542

theorem OMA.solution : OMA.R_oeis_a165542_R1.H1 := by
  unfold OMA.R_oeis_a165542_R1.H1
  apply F2rA165542.final
  · intro x
    rfl
  · intro n
    rfl
  · intro n l
    rfl
  · intro n h l m
    rfl
