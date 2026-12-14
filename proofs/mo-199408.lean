import OMAStatements.S_mo_199408
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Continuous functions on four-branching trees

Problem asked by Joe Miller, recorded at https://mathoverflow.net/questions/199408.
Credit: @UlteriorAI.

The proof first derives simultaneous clopen splitting at a finite set of stems
from the Kneser–Lovász coloring theorem. Baire category then supplies one
binary-branching rule on which all input digits are determined by the output.
If simultaneous splitting fails, compactness instead gives a constant subtree.

Will Sawin's MathOverflow answer points out the local two-versus-three branching
argument. The finite coloring proof used below is credited with its license
in the second part of this file.
-/

namespace MillerBushy

open Set Function
open OMA.S_mo_199408
open scoped Topology

abbrev Word := List (Fin 4)
abbrev X := ℕ → Fin 4
abbrev Y := ℕ → Fin 2

def seg {α : Type} (x : ℕ → α) (n : ℕ) := List.ofFn (fun i : Fin n => x i)

@[simp] lemma seg_len {α} (x : ℕ → α) (n) : (seg x n).length = n := by simp [seg]

lemma seg_succ {α} (x : ℕ → α) (n) : seg x (n+1) = seg x n ++ [x n] := by
  unfold seg
  rw [List.ofFn_succ']
  exact List.concat_eq_append ..

lemma seg_le {α} (x : ℕ → α) {n m : ℕ} (h : n ≤ m) : seg x n <+: seg x m := by
  induction m, h using Nat.le_induction with
  | base => rfl
  | succ k hk ih => exact (seg_succ x k) ▸ ih.trans (List.prefix_append ..)

lemma cont_seg {α} [TopologicalSpace α] [DiscreteTopology α] (n : ℕ) :
    Continuous (fun x : ℕ → α => (fun i : Fin n => x i)) := by fun_prop

def cyl (s : Word) : Set X := {x | seg x s.length = s}

lemma cyl_eq {x : X} (n : ℕ) : cyl (seg x n) = PiNat.cylinder x n := by
  ext y
  change seg y (seg x n).length = seg x n ↔ _
  rw [seg_len, PiNat.mem_cylinder_iff]
  unfold seg
  rw [List.ofFn_inj]
  exact ⟨fun h i hi => congrFun h ⟨i,hi⟩, fun h => funext fun i => h i i.isLt⟩

lemma cyl_anti {s t : Word} (hst : s <+: t) : cyl t ⊆ cyl s := by
  intro x hx
  change seg x t.length = t at hx
  change seg x s.length = s
  apply List.IsPrefix.eq_of_length
  · exact List.prefix_of_prefix_length_le (hx ▸ seg_le x hst.length_le) hst (by simp)
  · simp

lemma cylinder_nhds {x : X} {U : Set X} (hU : IsOpen U) (hx : x ∈ U) :
    ∃ n, cyl (seg x n) ⊆ U := by
  obtain ⟨V, ⟨y,n,rfl⟩, hxV, hVU⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ => Fin 4)).exists_subset_of_mem_open hx hU
  refine ⟨n, ?_⟩
  rw [cyl_eq, (PiNat.mem_cylinder_iff_eq.mp hxV)]
  exact hVU

abbrev Move := {p : Fin 4 → Bool // ∃ a b, a ≠ b ∧ p a = true ∧ p b = true}
abbrev Rule := Word → Move

instance : Inhabited Move := ⟨⟨fun _ => true, 0, 1, by decide, rfl, rfl⟩⟩

/-- A rule allows at least two digits at each word. Its branches above a stem follow
the rule starting with the next digit after that stem. -/
def fits (s : Word) (p : Rule) (x : X) : Prop :=
  x ∈ cyl s ∧ ∀ n, s.length ≤ n → (p (seg x n)).1 (x n) = true

def tree (s : Word) (p : Rule) : Set Word :=
  {t | (t <+: s ∨ s <+: t) ∧
    ∀ u a, u ++ [a] <+: t → s.length ≤ u.length → (p u).1 a = true}

lemma tree_ok (s : Word) (p : Rule) : IsTree (tree s p) := by
  rintro u t hut ⟨h, h'⟩
  refine ⟨h.elim (fun h => Or.inl (hut.trans h)) (List.prefix_or_prefix_of_prefix hut), ?_⟩
  exact fun v a hv => h' v a (hv.trans hut)

lemma stem_mem (s : Word) (p : Rule) : s ∈ tree s p := by
  refine ⟨Or.inl (by rfl), fun u a h h' => ?_⟩
  have h := h.length_le
  simp only [List.length_append, List.length_cons, List.length_nil] at h
  omega

lemma extend_mem {s t : Word} {p : Rule} (ht : t ∈ tree s p) (hst : s <+: t)
    {a : Fin 4} (ha : (p t).1 a = true) : t ++ [a] ∈ tree s p := by
  refine ⟨Or.inr (hst.trans (List.prefix_append ..)), fun u b hu hlen => ?_⟩
  by_cases h : (u ++ [b]).length ≤ t.length
  · exact ht.2 u b (List.prefix_of_prefix_length_le hu (List.prefix_append ..) h) hlen
  · have he := hu.eq_of_length_le (by simpa using (show t.length ≤ u.length by simpa using h))
    obtain ⟨rfl, hb⟩ := List.append_inj' he rfl
    have : b = a := by simpa using hb
    subst b
    exact ha

lemma tree_bushy (s : Word) (p : Rule) : Bushy2 (tree s p) := by
  refine ⟨s, stem_mem s p, fun t ht hst => ?_⟩
  obtain ⟨a,b,hab,ha,hb⟩ := (p t).2
  exact ⟨a,b,hab,extend_mem ht hst ha,extend_mem ht hst hb⟩

lemma branch_fits {s : Word} {p : Rule} {x : X} (hx : x ∈ branches (tree s p)) :
    fits s p x := by
  change ∀ n, seg x n ∈ tree s p at hx
  refine ⟨?_, fun n hn => (hx (n+1)).2 (seg x n) (x n) (by rw [seg_succ]) (by simpa)⟩
  exact (hx s.length).1.elim (fun h => h.eq_of_length (by simp))
    (fun h => (h.eq_of_length (by simp)).symm)

def X88 (f : X → Y) : Prop := ∃ T, IsTree T ∧ Bushy2 T ∧
    ∃ c : Y, ∀ x ∈ branches T, f x = c

lemma mono_of_rule {f : X → Y} {s : Word} {p : Rule} {c : Y}
    (h : ∀ x, fits s p x → f x = c) : X88 f :=
  ⟨tree s p, tree_ok s p, tree_bushy s p, c, fun x hx => h x (branch_fits hx)⟩

lemma fits_deeper {s : Word} {p : Rule} {x y : X} (hx : fits s p x) {n : ℕ}
    (hn : s.length ≤ n) (hy : fits (seg x n) p y) : fits s p y := by
  have hxy : ∀ i < n, y i = x i := PiNat.mem_cylinder_iff.mp (cyl_eq n ▸ hy.1)
  have hseg : ∀ i ≤ n, seg y i = seg x i := fun i hi =>
    congrArg List.ofFn (funext fun j : Fin i => hxy j (j.isLt.trans_le hi))
  refine ⟨(hseg _ hn).trans hx.1, fun i hi => ?_⟩
  by_cases hin : i < n
  · rw [hseg _ hin.le, hxy _ hin]
    exact hx.2 _ hi
  · exact hy.2 _ (by simp; omega)

/-- A finite image becomes a singleton above a longer stem by continuity. -/
lemma mono_of_finite {f : X → Y} (hf : Continuous f) {s : Word} {p : Rule} {K : Set Y}
    (hK : K.Finite) (h : ∀ x, fits s p x → f x ∈ K) : X88 f := by
  classical
  by_cases he : ∃ x, fits s p x
  · obtain ⟨x,hx⟩ := he
    let U := (f ⁻¹' (K \ {f x}))ᶜ
    have hU : IsOpen U := (hK.subset sdiff_subset).isClosed.preimage hf |>.isOpen_compl
    obtain ⟨n,hn⟩ := cylinder_nhds hU (x := x) (by simp [U])
    let m := max n s.length
    apply mono_of_rule (s := seg x m) (p := p) (c := f x)
    intro y hy
    have hfK := h y (fits_deeper hx (le_max_right n s.length) hy)
    have hyU := hn (cyl_anti (seg_le x (le_max_left n s.length)) hy.1)
    by_contra hne
    exact hyU ⟨hfK,hne⟩
  · exact mono_of_rule (s := s) (p := p) (c := fun _ => 0)
      fun x hx => (he ⟨x,hx⟩).elim

lemma at_prefix {α : Type} (x y : ℕ → α) (n : ℕ) :
    seg x n = seg y n ↔ ∀ j < n, x j = y j := by
  unfold seg
  rw [List.ofFn_inj]
  exact ⟨fun h j hj => congrFun h ⟨j,hj⟩, fun h => funext fun j => h _ j.isLt⟩

noncomputable def digit (p : Move) : Fin 4 := p.2.choose

lemma digit_ok (p : Move) : p.1 (digit p) = true := p.2.choose_spec.choose_spec.2.1

noncomputable def X89 (s : Word) (p : Rule) (n : ℕ) : Fin 4 :=
  if h : n < s.length then s[n] else
    digit (p (List.ofFn fun i : Fin n => X89 s p i.val))
termination_by n

lemma follow_fits (s : Word) (p : Rule) : fits s p (X89 s p) := by
  constructor
  · change List.ofFn _ = s
    apply List.ext_getElem
    · simp
    · intro i hi hi'
      simp only [List.getElem_ofFn]
      rw [X89, dif_pos hi']
  · intro n hn
    conv in X89 s p n => rw [X89]
    simpa [dif_neg (by omega : ¬ n < s.length), seg] using digit_ok (p (seg (X89 s p) n))

lemma fits_graft {s : Word} {p q : Rule} {x y : X} (hx : fits s p x) {m : ℕ}
    (hm : s.length ≤ m) (he : ∀ i < m, q (seg x i) = p (seg x i))
    (hy : fits (seg x m) q y) : fits s q y := by
  have hxy : ∀ i < m, y i = x i := PiNat.mem_cylinder_iff.mp (cyl_eq m ▸ hy.1)
  have hseg : ∀ i ≤ m, seg y i = seg x i := fun i hi =>
    (at_prefix ..).2 fun j hj => hxy _ (hj.trans_le hi)
  refine ⟨(hseg _ hm).trans hx.1, fun i hi => ?_⟩
  by_cases him : i < m
  · rw [hseg _ him.le, he _ him, hxy _ him]
    exact hx.2 _ hi
  · exact hy.2 _ (by simp; omega)

def Big (s : Word) (U : Set X) : Prop := ∃ p : Rule, ∀ x, fits s p x → x ∈ U

lemma big_cyl {s : Word} {U : Set X} (h : cyl s ⊆ U) : Big s U :=
  ⟨default, fun _ hx => h hx.1⟩

lemma big_two {s : Word} {U : Set X} {a b : Fin 4} (hab : a ≠ b)
    (ha : Big (s ++ [a]) U) (hb : Big (s ++ [b]) U) : Big s U := by
  classical
  obtain ⟨pa,ha⟩ := ha
  obtain ⟨pb,hb⟩ := hb
  let p : Rule := fun t => if t = s then
    ⟨fun c => decide (c = a ∨ c = b), a,b,hab, by simp,by simp⟩
    else if t[s.length]! = a then pa t else pb t
  refine ⟨p, fun x hx => ?_⟩
  have hroot := hx.2 s.length le_rfl
  have hs : seg x s.length = s := hx.1
  have hc : x s.length = a ∨ x s.length = b := by simpa [hs, p] using hroot
  have child : x ∈ cyl (s ++ [x s.length]) := by
    change seg x (s ++ [_]).length = _
    simp [seg_succ, hs]
  have hp : ∀ i, s.length < i → p (seg x i) =
      (if x s.length = a then pa else pb) (seg x i) := by
    intro i hi
    have hne : seg x i ≠ s := fun he => hi.ne' ((seg_len x i).symm.trans (congrArg List.length he))
    have hxat : (seg x i)[s.length]! = x s.length := by
      rw [getElem!_pos _ _ (by simpa using hi)]; simp [seg]
    dsimp only [p]
    rw [if_neg hne, hxat]
    split <;> rfl
  rcases hc with h | h
  · apply ha x
    refine ⟨h ▸ child, fun i hi => ?_⟩
    have := hx.2 i (by simp_all; omega)
    rwa [hp i (by simpa using hi),if_pos h] at this
  · apply hb x
    refine ⟨h ▸ child, fun i hi => ?_⟩
    have := hx.2 i (by simp_all; omega)
    rwa [hp i (by simpa using hi),if_neg (h ▸ Ne.symm hab)] at this

lemma trapped (P : Word → Prop) (s : Word) (hs : P s)
    (step : ∀ t, P t → ∃ a b : Fin 4, a ≠ b ∧ P (t ++ [a]) ∧ P (t ++ [b])) :
    ∃ p : Rule, ∀ x, fits s p x → ∀ n, s.length ≤ n → P (seg x n) := by
  classical
  let p : Rule := fun t => if ht : P t then
    ⟨fun a => decide (P (t ++ [a])), by simpa using step t ht⟩ else default
  refine ⟨p, fun x hx n hn => ?_⟩
  induction n, hn using Nat.le_induction with
  | base => rw [show seg x s.length = s from hx.1]; exact hs
  | succ k hk ih =>
    have ha := hx.2 k hk
    simpa [seg_succ, p, ih] using ha

/-- Failure for an open set can cost at most one child, since two successful
children would give a successful parent. Two failures leave at least two children. -/
lemma avoid_pair {s : Word} {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (hu : ¬ Big s U) (hv : ¬ Big s V) : Big s (U ∪ V)ᶜ := by
  classical
  let P : Word → Prop := fun t => ¬ Big t U ∧ ¬ Big t V
  have step : ∀ t, P t → ∃ a b : Fin 4, a ≠ b ∧ P (t ++ [a]) ∧ P (t ++ [b]) := by
    intro t ht
    have uniq (W : Set X) (hw : ¬Big t W) :
        ∃ c : Fin 4, ∀ a, a ≠ c → ¬ Big (t ++ [a]) W := by
      by_cases hh : ∃ c : Fin 4, Big (t ++ [c]) W
      · obtain ⟨c,hc⟩ := hh
        exact ⟨c, fun a hn ha => hw (big_two hn ha hc)⟩
      · exact ⟨0, fun a _ h => hh ⟨a,h⟩⟩
    obtain ⟨c,hc⟩ := uniq U ht.1
    obtain ⟨d,hd⟩ := uniq V ht.2
    have H : ∀ c d : Fin 4, ∃ a b : Fin 4,
        a ≠ b ∧ (a ≠ c ∧ a ≠ d) ∧ (b ≠ c ∧ b ≠ d) := by decide
    obtain ⟨a,b,hab,ha,hb⟩ := H c d
    exact ⟨a,b,hab,⟨hc _ ha.1,hd _ ha.2⟩,hc _ hb.1,hd _ hb.2⟩
  obtain ⟨p,hp⟩ := trapped P s ⟨hu,hv⟩ step
  refine ⟨p, fun x hx h => ?_⟩
  rcases h with h | h
  · obtain ⟨k,hk⟩ := cylinder_nhds hU h
    exact (hp x hx (max k s.length) (le_max_right ..)).1
      (big_cyl ((cyl_anti (seg_le x (le_max_left ..))).trans hk))
  · obtain ⟨k,hk⟩ := cylinder_nhds hV h
    exact (hp x hx (max k s.length) (le_max_right ..)).2
      (big_cyl ((cyl_anti (seg_le x (le_max_left ..))).trans hk))

open Filter

lemma near_eq {Z D : Type*} [TopologicalSpace Z] [TopologicalSpace D] [DiscreteTopology D]
    {g : Z → D} (hg : Continuous g) (z : Z) : ∀ᶠ w in 𝓝 z, g w = g z :=
  hg.continuousAt ((isOpen_discrete ({g z} : Set D)).mem_nhds rfl)

lemma fits_closed (s : Word) : IsClosed {v : Rule × X | fits s v.1 v.2} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro v hv
  change ¬ (_ ∧ _) at hv
  have hseg (n : ℕ) : ∀ᶠ w : Rule × X in 𝓝 v, seg w.2 n = seg v.2 n := by
    filter_upwards [near_eq ((cont_seg n).comp (continuous_snd : Continuous (@Prod.snd Rule X))) v] with w hw
    exact congrArg List.ofFn hw
  by_cases hs : v.2 ∈ cyl s
  · obtain ⟨n,hn,hv'⟩ : ∃ n, s.length ≤ n ∧ (v.1 (seg v.2 n)).1 (v.2 n) ≠ true := by
      by_contra! hc
      exact hv ⟨hs,hc⟩
    have hp := near_eq ((continuous_apply (seg v.2 n)).comp (continuous_fst : Continuous (@Prod.fst Rule X))) v
    have hx := near_eq ((continuous_apply n).comp (continuous_snd : Continuous (@Prod.snd Rule X))) v
    filter_upwards [hseg n, hp, hx] with w hw hwp hwx
    intro h
    apply hv'
    change w.1 (seg v.2 n) = v.1 (seg v.2 n) at hwp
    change w.2 n = v.2 n at hwx
    simpa only [hw, hwp, hwx] using h.2 n hn
  · filter_upwards [hseg s.length] with w hw
    intro h
    exact hs (hw.symm.trans h.1)

lemma closed_all_paths {Z : Type*} [TopologicalSpace Z] (s : Word) {C : Set (Z × X)}
    (hC : IsClosed C) :
    IsClosed {v : Z × Rule | ∀ x, fits s v.2 x → (v.1,x) ∈ C} := by
  classical
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  rintro ⟨z,p⟩ (hv : ¬ ∀ x, fits s p x → (z,x) ∈ C)
  push Not at hv
  obtain ⟨x,hx,hout⟩ := hv
  obtain ⟨A,hA,B,hB,hAB⟩ := mem_nhds_prod_iff.mp (hC.isOpen_compl.mem_nhds hout)
  obtain ⟨V,hVB,hVo,hxV⟩ := mem_nhds_iff.mp hB
  obtain ⟨n,hn⟩ := cylinder_nhds hVo hxV
  let m := max n s.length
  have hfix : ∀ᶠ q : Z × Rule in 𝓝 (z,p), ∀ j : Fin m, q.2 (seg x j) = p (seg x j) :=
    Filter.eventually_all.mpr fun j => near_eq
      ((continuous_apply (seg x j)).comp (continuous_snd : Continuous (@Prod.snd Z Rule))) (z,p)
  filter_upwards [hfix, (continuous_fst : Continuous (@Prod.fst Z Rule)).continuousAt hA] with q hq hz
  let y := X89 (seg x m) q.2
  have hy := follow_fits (seg x m) q.2
  intro bad
  exact @hAB (q.1,y) ⟨hz, hVB (hn (cyl_anti (seg_le x (le_max_left ..)) hy.1))⟩
    (bad y (fits_graft hx (le_max_right ..) (fun i hi => hq ⟨i,hi⟩) hy))

abbrev Tag (n : ℕ) := Fin n → Fin 2

def tag (n : ℕ) (x : Y) : Tag n := fun i => x i

lemma tag_mono {x y : Y} {n m : ℕ} (hm : n ≤ m) (h : tag m x = tag m y) :
    tag n x = tag n y := funext fun i => congrFun h ⟨i,i.isLt.trans_le hm⟩

lemma big_mono {s : Word} {U V : Set X} (h : U ⊆ V) : Big s U → Big s V :=
  fun ⟨p,hp⟩ => ⟨p,fun x hx => h (hp x hx)⟩

/-- Without a constant subtree, at each stem and for each fixed count there is an
output length at which that many prefixes cannot cover the image of a binary subtree.
Otherwise compactness gives a single rule whose image is finite. -/
lemma small_tags {f : X → Y} (hf : Continuous f) (hno : ¬ X88 f) (s : Word) (m : ℕ) :
    ∃ n, ∀ z : Fin m → Y, ¬ Big s {x | ∃ j, tag n (f x) = tag n (z j)} := by
  classical
  by_contra! hn
  let C (n : ℕ) : Set ((Fin m → Y) × Rule) :=
    {v | ∀ x, fits s v.2 x → ∃ j, tag n (f x) = tag n (v.1 j)}
  have hclosed (n) : IsClosed (C n) := by
    apply closed_all_paths (s := s) (C := {v : (Fin m → Y) × X | ∃ j, tag n (f v.2) = tag n (v.1 j)})
    simp only [ofPred_exists]
    apply isClosed_iUnion_of_finite
    intro j
    apply isClosed_eq
    · exact (cont_seg n).comp (hf.comp continuous_snd)
    · exact (cont_seg n).comp ((continuous_apply j).comp continuous_fst)
  have hdec (n) : C (n+1) ⊆ C n := by
    rintro v hv x hx
    obtain ⟨j,hj⟩ := hv x hx
    exact ⟨j,tag_mono (Nat.le_succ _) hj⟩
  have hne (n) : (C n).Nonempty := by
    obtain ⟨z,p,hp⟩ := hn n
    exact ⟨(z,p),hp⟩
  obtain ⟨⟨z,p⟩,hall⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    C hdec hne (hclosed 0).isCompact hclosed
  apply hno
  apply mono_of_finite hf (s := s) (p := p) (K := range z) (finite_range z)
  intro x hx
  by_contra h
  have hh (j : Fin m) : ∃ i, f x i ≠ z j i := by
    by_contra! he
    exact h ⟨j,(funext he).symm⟩
  choose d hd using hh
  let n := Finset.univ.sup d + 1
  obtain ⟨j,hj⟩ := (mem_iInter.mp hall n) x hx
  exact hd j (congrFun hj ⟨d j, Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ j))⟩)

def KneserBound : Prop := ∀ k m : ℕ, 0 < k →
    ∀ color : {A : Finset (Fin (2 * k + m)) // A.card = k} → Fin m,
    ∃ A B, color A = color B ∧ Disjoint A.1 B.1

lemma small_colors {f : X → Y} {s : Word} {n m : ℕ}
    (hs : ∀ z : Fin m → Y, ¬Big s {x | ∃ j, tag n (f x) = tag n (z j)})
    {α : Type} (e : Tag n ↪ α) (E : Finset α) (hE : E.card ≤ m) :
    ¬Big s {x | e (tag n (f x)) ∈ E} := by
  classical
  let idx : E ↪ Fin m := (Fintype.equivFin E).toEmbedding.trans (Fin.castLEEmb (by simpa using hE))
  let dec (d : E) : Y := fun i => if hi : i < n then (Function.invFun e d.1) ⟨i,hi⟩ else 0
  let z : Fin m → Y := Function.extend idx dec (fun _ _ => 0)
  intro h
  apply hs z
  apply big_mono _ h
  intro x (hx : e (tag n (f x)) ∈ E)
  let d : E := ⟨_,hx⟩
  refine ⟨idx d, ?_⟩
  have hz : z (idx d) = dec d := idx.injective.extend_apply ..
  rw [hz]
  funext i
  simp only [tag, dec, d, dif_pos i.isLt]
  rw [Function.leftInverse_invFun e.injective]
  rfl

/-- Given one prescribed side at each of finitely many stems, a single clopen
output test realizes all prescriptions. Color each candidate set by a failing
stem. Two disjoint sets of the same color either force an empty image or force an
image covered by the few labels left outside their union. -/
lemma split_forest (kn : KneserBound) {f : X → Y} (hf : Continuous f) (hno : ¬X88 f)
    {ι : Type} [Fintype ι] (s : ι → Word) (b : ι → Prop) :
    ∃ U : Set Y, IsClopen U ∧ ∀ i, Big (s i) {x | b i ↔ f x ∈ U} := by
  classical
  let m := Fintype.card ι
  choose n hn using fun i => small_tags hf hno (s i) m
  let N := Finset.univ.sup n
  have hs (i : ι) (z : Fin m → Y) : ¬Big (s i) {x | ∃ j, tag N (f x) = tag N (z j)} := by
    intro h
    apply hn i z
    refine big_mono ?_ h
    rintro x ⟨j,hj⟩
    exact ⟨j,tag_mono (Finset.le_sup (Finset.mem_univ i)) hj⟩
  let k := Fintype.card (Tag N) + 1
  let e : Tag N ↪ Fin (2*k+m) := (Fintype.equivFin _).toEmbedding.trans
    (Fin.castLEEmb (by dsimp [k]; omega))
  let U (A : Finset (Fin (2*k+m))) : Set Y := {y | e (tag N y) ∈ A}
  have hU (A) : IsClopen (U A) :=
    (isClopen_discrete {t : Tag N | e t ∈ A}).preimage (cont_seg N)
  by_contra! h
  have bad (A : {A : Finset (Fin (2*k+m)) // A.card = k}) :
      ∃ i, ¬ Big (s i) {x | b i ↔ f x ∈ U A.1} := by
    exact h (U A.1) (hU _)
  choose i hi using bad
  obtain ⟨A,B,he,hAB⟩ := kn k m (by dsimp [k]; omega) (fun A => Fintype.equivFin ι (i A))
  have heq : i A = i B := (Fintype.equivFin ι).injective he
  let j := i A
  have hA := hi A
  have hB := hi B
  rw [← heq] at hB
  by_cases hb : b (i A)
  · simp only [hb, true_iff] at hA hB
    have hh := avoid_pair ((hU A.1).isOpen.preimage hf) ((hU B.1).isOpen.preimage hf) hA hB
    let E := (A.1 ∪ B.1)ᶜ
    have hcard : E.card ≤ m := by
      rw [show E = (A.1 ∪ B.1)ᶜ from rfl, Finset.card_compl,Finset.card_union_of_disjoint hAB,A.2,B.2,Fintype.card_fin]
      omega
    apply small_colors (hs j) e E hcard
    apply big_mono _ hh
    intro x hx
    simpa [E,U] using hx
  · simp only [hb, false_iff] at hA hB
    have hh := avoid_pair ((hU A.1).isClosed.preimage hf).isOpen_compl
      ((hU B.1).isClosed.preimage hf).isOpen_compl hA hB
    apply small_colors (hs j) e ∅ (by simp)
    apply big_mono _ hh
    intro x hx
    change ¬(f x ∉ U A.1 ∨ f x ∉ U B.1) at hx
    push Not at hx
    exact (Finset.disjoint_left.mp hAB hx.1 hx.2).elim

lemma uniform_rule_open (s : Word) {V : Set X} (hV : IsOpen V) :
    IsOpen {p : Rule | ∀ x, fits s p x → x ∈ V} := by
  have h := isClosedMap_fst_of_compactSpace (X := Rule) (Y := X) _
    ((fits_closed s).inter (hV.isClosed_compl.preimage continuous_snd))
  convert h.isOpen_compl using 1
  ext p
  simp [Set.mem_image, not_exists, not_and]

def decodeSet (f : X → Y) (n : ℕ) (d : Fin 4) : Set Rule :=
  {p | ∃ U : Set Y, IsClopen U ∧ ∀ x, fits [] p x → (x n = d ↔ f x ∈ U)}

lemma decode_open {f : X → Y} (hf : Continuous f) (n : ℕ) (d : Fin 4) :
    IsOpen (decodeSet f n d) := by
  rw [isOpen_iff_mem_nhds]
  rintro p ⟨U,hU,hp⟩
  let A : Set X := {x | x n = d}
  let B := f ⁻¹' U
  have hA : IsClopen A := (isClopen_discrete {d}).preimage (continuous_apply n)
  have hB : IsClopen B := hU.preimage hf
  let V := (A ∩ B) ∪ (Aᶜ ∩ Bᶜ)
  have hV : IsOpen V := (hA.isOpen.inter hB.isOpen).union (hA.compl.isOpen.inter hB.compl.isOpen)
  have eqv (x : X) : x ∈ V ↔ (x n = d ↔ f x ∈ U) := by
    change ((_ ∧ _) ∨ (¬_ ∧ ¬_)) ↔ _
    tauto
  have hmem : p ∈ {q : Rule | ∀ x, fits [] q x → x ∈ V} :=
    fun x hx => (eqv x).2 (hp x hx)
  filter_upwards [(uniform_rule_open [] hV).mem_nhds hmem] with q hq
  exact ⟨U,hU,fun x hx => (eqv x).1 (hq x hx)⟩

/-- Keep any finite set of rule entries, then split at a deeper level according
to the desired input digit. This makes that digit test recoverable from the output. -/
lemma decode_dense (kn : KneserBound) {f : X → Y} (hf : Continuous f) (hno : ¬X88 f)
    (n : ℕ) (d : Fin 4) : Dense (decodeSet f n d) := by
  classical
  rw [dense_iff_inter_open]
  intro W hW hnW
  obtain ⟨p,hp⟩ := hnW
  have hn := hW.mem_nhds hp
  rw [nhds_pi, Filter.mem_pi'] at hn
  obtain ⟨I,V,hV,hIW⟩ := hn
  let L := max n (I.sup List.length) + 1
  have hnL : n < L := Nat.lt_succ_of_le (le_max_left ..)
  let stem (w : Fin L → Fin 4) := List.ofFn w
  obtain ⟨U,hU,H⟩ := split_forest kn hf hno stem (fun w => w ⟨n,hnL⟩ = d)
  choose q hq using H
  let key (t : Word) (i : Fin L) : Fin 4 := t[i.val]!
  let r : Rule := fun t => if t.length < L then p t else q (key t) t
  have hrW : r ∈ W := by
    apply hIW
    intro t ht
    change r t ∈ V t
    have hlt : t.length < L := Nat.lt_succ_of_le
      ((Finset.le_sup (f := List.length) (Finset.mem_coe.mp ht)).trans (le_max_right ..))
    simpa [r,hlt] using mem_of_mem_nhds (hV t)
  refine ⟨r,hrW,U,hU,fun x hx => ?_⟩
  let w : Fin L → Fin 4 := fun i => x i
  apply hq w x
  refine ⟨?_,fun j hj => ?_⟩
  · change seg x (List.ofFn w).length = List.ofFn w
    simp [seg,w]
  · have hLj : L ≤ j := by simpa only [stem, List.length_ofFn] using hj
    have hkey : key (seg x j) = w := by
      funext i
      change (seg x j)[i.val]! = x i
      rw [getElem!_pos _ _ (by simpa using i.isLt.trans_le hLj)]
      simp [seg]
    have hj' := hx.2 j (by simp)
    simpa [r, seg_len, Nat.not_lt.mpr hLj, hkey] using hj'

lemma miller_of_kneser (kn : KneserBound) : type_of% @OMA.S_mo_199408.main := by
  classical
  intro f hf
  by_cases hm : X88 f
  · obtain ⟨T,hT,hB,hc⟩ := hm
    exact ⟨T,hT,hB,Or.inr hc⟩
  have hd := dense_iInter_of_isOpen
    (ι := ℕ × Fin 4) (f := fun i => decodeSet f i.1 i.2)
    (fun i => decode_open hf i.1 i.2) (fun i => decode_dense kn hf hm i.1 i.2)
  obtain ⟨p,hp⟩ := hd.nonempty
  refine ⟨tree [] p, tree_ok [] p, tree_bushy [] p, Or.inl ?_⟩
  intro x hx y hy hxy
  funext n
  obtain ⟨U,_,hU⟩ := mem_iInter.mp hp (n,x n)
  exact ((hU y (branch_fits hy)).mpr (hxy ▸ (hU x (branch_fits hx)).mp rfl)).symm

end MillerBushy

/-!
The finite coloring lemma below is from Chapters 39 and 39Tucker of
xiangyazi24/proof_in_the_book, revision 88d88d141768cded75e782c525ef1bf04b8fe220.
https://github.com/xiangyazi24/proof_in_the_book/tree/88d88d141768cded75e782c525ef1bf04b8fe220/ProofsInTheBook
The repository's README specifies the MIT License.

Copyright (c) the proof_in_the_book authors and contributors.

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in
all copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN
THE SOFTWARE.
-/

namespace ProofsInTheBook.Chapter39

abbrev X33 (n k : ℕ) : Type := {s : Finset (Fin n) // s.card = k}

instance (n k : ℕ) : Fintype (X33 n k) := by
  dsimp [X33]
  infer_instance

instance (n k : ℕ) : DecidableEq (X33 n k) := by
  dsimp [X33]
  infer_instance

def X78 (n k : ℕ) : SimpleGraph (X33 n k) where
  Adj a b := a ≠ b ∧ Disjoint (a : Finset (Fin n)) (b : Finset (Fin n))
  symm := ⟨by
    intro a b h
    exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by
    intro a h
    exact h.1 rfl⟩

structure X5 (n : ℕ) where
  pos : Finset (Fin n)
  neg : Finset (Fin n)
  disjoint : Disjoint pos neg

end ProofsInTheBook.Chapter39

namespace ProofsInTheBook.Chapter39.X5

def X11 {n : ℕ} (X : X5 n) : X5 n where
  pos := X.neg
  neg := X.pos
  disjoint := X.disjoint.symm

def X72 {n : ℕ} (X : X5 n) : Prop :=
  X.pos.Nonempty ∨ X.neg.Nonempty

theorem antipode_nonzero {n : ℕ} (X : X5 n) :
    X.X11.X72 ↔ X.X72 := by
  simp [X72, X11, or_comm]

def card {n : ℕ} (X : X5 n) : ℕ :=
  X.pos.card + X.neg.card

theorem card_antipode {n : ℕ} (X : X5 n) :
    X.X11.card = X.card := by
  simp [card, X11, Nat.add_comm]

theorem card_pos_of_nonzero {n : ℕ} {X : X5 n} (hX : X.X72) :
    0 < X.card := by
  rcases hX with hpos | hneg
  · simp [card, Finset.card_pos.2 hpos]
  · simp [card, Finset.card_pos.2 hneg]

def X31 {n : ℕ} (X : X5 n) : Finset (Fin n) :=
  X.pos ∪ X.neg

theorem support_antipode {n : ℕ} (X : X5 n) :
    X.X11.X31 = X.X31 := by
  ext i
  simp [X31, X11, or_comm]

theorem support_nonempty_iff_nonzero {n : ℕ} (X : X5 n) :
    X.X31.Nonempty ↔ X.X72 := by
  simp [X31, X72]

noncomputable def X83 {n : ℕ} (X : X5 n) (hX : X.X72) : Fin n :=
  X.X31.max' ((support_nonempty_iff_nonzero X).mpr hX)

theorem maxSupport_mem_support {n : ℕ} (X : X5 n) (hX : X.X72) :
    X.X83 hX ∈ X.X31 := by
  exact Finset.max'_mem _ _

theorem maxSupport_antipode {n : ℕ} (X : X5 n) (hX : X.X72) :
    X.X11.X83 ((antipode_nonzero X).mpr hX) = X.X83 hX := by
  apply le_antisymm
  · apply Finset.max'_le
    intro y hy
    have hy' : y ∈ X.X31 := by
      simpa [support_antipode] using hy
    exact Finset.le_max' _ y hy'
  · apply Finset.max'_le
    intro y hy
    have hy' : y ∈ X.X11.X31 := by
      simpa [support_antipode] using hy
    exact Finset.le_max' _ y hy'

noncomputable def X70 {n : ℕ} (X : X5 n) (hX : X.X72) : Bool :=
  decide (X.X83 hX ∈ X.pos)

theorem maxSupportPositive_antipode {n : ℕ} (X : X5 n) (hX : X.X72) :
    X.X11.X70 ((antipode_nonzero X).mpr hX) =
      !(X.X70 hX) := by
  unfold X70
  rw [maxSupport_antipode]
  change decide (X.X83 hX ∈ X.neg) = !decide (X.X83 hX ∈ X.pos)
  by_cases hpos : X.X83 hX ∈ X.pos
  · have hnotneg : X.X83 hX ∉ X.neg := by
      intro hneg
      exact (Finset.disjoint_left.mp X.disjoint) hpos hneg
    simp [hpos, hnotneg]
  · have hneg : X.X83 hX ∈ X.neg := by
      have hmem := X.maxSupport_mem_support hX
      exact (Finset.mem_union.mp hmem).resolve_left hpos
    simp [hpos, hneg]

def Le {n : ℕ} (X Y : X5 n) : Prop :=
  X.pos ⊆ Y.pos ∧ X.neg ⊆ Y.neg

def side {n : ℕ} (X : X5 n) (positive : Bool) : Finset (Fin n) :=
  if positive then X.pos else X.neg

@[simp]
theorem side_true {n : ℕ} (X : X5 n) : X.side true = X.pos := by
  simp [side]

@[simp]
theorem side_false {n : ℕ} (X : X5 n) : X.side false = X.neg := by
  simp [side]

theorem side_antipode_not {n : ℕ} (X : X5 n) (positive : Bool) :
    X.X11.side (!positive) = X.side positive := by
  cases positive <;> simp [side, X11]

theorem side_disjoint_of_le_not {n : ℕ} {X Y : X5 n}
    (hXY : Le X Y) (positive : Bool) :
    Disjoint (X.side positive) (Y.side (!positive)) := by
  cases positive
  · simp [side]
    exact Disjoint.mono hXY.2 (fun _ h => h) Y.disjoint.symm
  · simp [side]
    exact Disjoint.mono hXY.1 (fun _ h => h) Y.disjoint

theorem eq_of_le_card_eq {n : ℕ} {X Y : X5 n}
    (hXY : Le X Y) (hcard : X.card = Y.card) : X = Y := by
  have hpos_le : X.pos.card ≤ Y.pos.card := Finset.card_le_card hXY.1
  have hneg_le : X.neg.card ≤ Y.neg.card := Finset.card_le_card hXY.2
  have hsum : X.pos.card + X.neg.card = Y.pos.card + Y.neg.card := by
    simpa [card] using hcard
  have hpos_ge : Y.pos.card ≤ X.pos.card := by omega
  have hneg_ge : Y.neg.card ≤ X.neg.card := by omega
  have hpos_eq : X.pos = Y.pos := Finset.eq_of_subset_of_card_le hXY.1 hpos_ge
  have hneg_eq : X.neg = Y.neg := Finset.eq_of_subset_of_card_le hXY.2 hneg_ge
  cases X with
  | mk xpos xneg xdisj =>
      cases Y with
      | mk ypos yneg ydisj =>
          dsimp at hpos_eq hneg_eq
          subst ypos
          subst yneg
          simp

end ProofsInTheBook.Chapter39.X5

namespace ProofsInTheBook.Chapter39

abbrev X1 (n : ℕ) :=
  {X : X5 n // X.X72}

end ProofsInTheBook.Chapter39

namespace ProofsInTheBook.Chapter39.X1

def X11 {n : ℕ} (X : X1 n) : X1 n :=
  ⟨X.1.X11, (X5.antipode_nonzero X.1).mpr X.2⟩

end ProofsInTheBook.Chapter39.X1

namespace ProofsInTheBook.Chapter39

structure X2 (m : ℕ) where
  positive : Bool
  index : Fin m
  deriving DecidableEq, Repr

end ProofsInTheBook.Chapter39

namespace ProofsInTheBook.Chapter39.X2

def neg {m : ℕ} (L : X2 m) : X2 m where
  positive := !L.positive
  index := L.index

theorem ext {m : ℕ} {L M : X2 m}
    (hpositive : L.positive = M.positive) (hindex : L.index = M.index) : L = M := by
  cases L
  cases M
  simp at hpositive hindex
  subst hpositive
  subst hindex
  rfl

end ProofsInTheBook.Chapter39.X2

namespace ProofsInTheBook.Chapter39

abbrev X76 (n k : ℕ) (X31 : Finset (Fin n)) : Type :=
  {A : X33 n k // (A.1 : Finset (Fin n)) ⊆ X31}

instance (n k : ℕ) (X31 : Finset (Fin n)) :
    Fintype (X76 n k X31) := by
  dsimp [X76, X33]
  infer_instance

instance (n k : ℕ) (X31 : Finset (Fin n)) :
    DecidableEq (X76 n k X31) := by
  dsimp [X76, X33]
  infer_instance

theorem X76.nonempty_of_le_card {n k : ℕ} {X31 : Finset (Fin n)}
    (hcard : k ≤ X31.card) :
    Nonempty (X76 n k X31) := by
  obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq hcard
  exact ⟨⟨⟨A, hAcard⟩, hAsub⟩⟩

noncomputable def colorsInSupport {n k q : ℕ} (C : X33 n k → Fin q)
    (X31 : Finset (Fin n)) : Finset (Fin q) :=
  Finset.univ.image fun A : X76 n k X31 => C A.1

theorem colorsInSupport_nonempty {n k q : ℕ} (C : X33 n k → Fin q)
    {X31 : Finset (Fin n)} (hcard : k ≤ X31.card) :
    (colorsInSupport C X31).Nonempty := by
  classical
  obtain ⟨A⟩ := X76.nonempty_of_le_card (n := n) (k := k) hcard
  exact ⟨C A.1, by simp [colorsInSupport]⟩

noncomputable def X34 {n k q : ℕ} (C : X33 n k → Fin q)
    (X31 : Finset (Fin n)) (hcard : k ≤ X31.card) : Fin q :=
  (colorsInSupport C X31).min' (colorsInSupport_nonempty C hcard)

theorem exists_kneserVertexIn_color_eq_minColorInSupport {n k q : ℕ}
    (C : X33 n k → Fin q) {X31 : Finset (Fin n)}
    (hcard : k ≤ X31.card) :
    ∃ A : X76 n k X31, C A.1 = X34 C X31 hcard := by
  classical
  have hmem :
      X34 C X31 hcard ∈ colorsInSupport C X31 :=
    Finset.min'_mem _ _
  rcases Finset.mem_image.mp hmem with ⟨A, _hA, hAeq⟩
  exact ⟨A, hAeq⟩

@[simp]
theorem minColorInSupport_congr_card {n k q : ℕ}
    (C : X33 n k → Fin q) (X31 : Finset (Fin n))
    (h₁ h₂ : k ≤ X31.card) :
    X34 C X31 h₁ = X34 C X31 h₂ := by
  unfold X34
  congr

theorem minColorInSupport_ne_of_disjoint {n k q : ℕ} (hk : 1 ≤ k)
    (C : X33 n k → Fin q)
    (hC : ∀ a b, (X78 n k).Adj a b → C a ≠ C b)
    {left right : Finset (Fin n)}
    (hdisj : Disjoint left right)
    (hleft : k ≤ left.card) (hright : k ≤ right.card) :
    X34 C left hleft ≠ X34 C right hright := by
  classical
  obtain ⟨A, hAcolor⟩ := exists_kneserVertexIn_color_eq_minColorInSupport C hleft
  obtain ⟨B, hBcolor⟩ := exists_kneserVertexIn_color_eq_minColorInSupport C hright
  have hABdisj : Disjoint (A.1.1 : Finset (Fin n)) (B.1.1 : Finset (Fin n)) :=
    Disjoint.mono A.2 B.2 hdisj
  have hABne : A.1 ≠ B.1 := by
    intro h
    have hself : Disjoint (A.1.1 : Finset (Fin n)) (A.1.1 : Finset (Fin n)) := by
      simpa [h] using hABdisj
    have hempty : (A.1.1 : Finset (Fin n)) = ∅ := by
      exact (Finset.disjoint_self_iff_empty _).mp hself
    have hzero : (A.1.1 : Finset (Fin n)).card = 0 := by simp [hempty]
    have hAcard : (A.1.1 : Finset (Fin n)).card = k := A.1.2
    omega
  intro hmin
  exact hC A.1 B.1 ⟨hABne, hABdisj⟩ (hAcolor.trans (hmin.trans hBcolor.symm))

def X36 {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n)
    (X : X5 n) (hX : X.X72) (hsmall : X.card ≤ 2 * k - 2) :
    Fin (n - 1) :=
  ⟨X.card - 1, by
    have hpos : 0 < X.card := X5.card_pos_of_nonzero hX
    omega⟩

noncomputable def X35 {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n)
    (X : X5 n) (hX : X.X72) (hsmall : X.card ≤ 2 * k - 2) :
    X2 (n - 1) where
  positive := X.X70 hX
  index := X36 hk hn X hX hsmall

theorem matousekSmallSupportLabel_antipode {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n)
    (X : X5 n) (hX : X.X72) (hsmall : X.card ≤ 2 * k - 2) :
    X35 hk hn X.X11 ((X5.antipode_nonzero X).mpr hX)
        (by simpa [X5.card_antipode] using hsmall) =
      (X35 hk hn X hX hsmall).neg := by
  change X2.mk
      (X.X11.X70 ((X5.antipode_nonzero X).mpr hX))
      (X36 hk hn X.X11 ((X5.antipode_nonzero X).mpr hX)
        (by simpa [X5.card_antipode] using hsmall)) =
    X2.mk (!(X.X70 hX)) (X36 hk hn X hX hsmall)
  have hpositive :
      X.X11.X70 ((X5.antipode_nonzero X).mpr hX) =
        !(X.X70 hX) :=
    X5.maxSupportPositive_antipode X hX
  have hindex :
      X36 hk hn X.X11 ((X5.antipode_nonzero X).mpr hX)
          (by simpa [X5.card_antipode] using hsmall) =
        X36 hk hn X hX hsmall := by
    apply Fin.ext
    simp [X36, X5.card_antipode]
  exact X2.ext hpositive hindex

theorem matousekSmallSupportLabel_congr_proof {n k : ℕ} (hk : 1 ≤ k)
    (hn : 2 * k ≤ n) (X : X5 n)
    (hX₁ hX₂ : X.X72)
    (hsmall₁ hsmall₂ : X.card ≤ 2 * k - 2) :
    X35 hk hn X hX₁ hsmall₁ =
      X35 hk hn X hX₂ hsmall₂ := rfl

theorem matousekSmallSupportLabel_ne_neg_of_le {n k : ℕ} (hk : 1 ≤ k)
    (hn : 2 * k ≤ n) {X Y : X5 n}
    (hX : X.X72) (hY : Y.X72)
    (hXsmall : X.card ≤ 2 * k - 2) (hYsmall : Y.card ≤ 2 * k - 2)
    (hXY : X5.Le X Y) :
    X35 hk hn X hX hXsmall ≠
      (X35 hk hn Y hY hYsmall).neg := by
  intro hcomp
  have hindex :
      X36 hk hn X hX hXsmall =
        X36 hk hn Y hY hYsmall := by
    have := congrArg X2.index hcomp
    simpa [X35, X2.neg] using this
  have hindex_val := congrArg Fin.val hindex
  have hXpos : 0 < X.card := X5.card_pos_of_nonzero hX
  have hYpos : 0 < Y.card := X5.card_pos_of_nonzero hY
  have hcard : X.card = Y.card := by
    simp [X36] at hindex_val
    omega
  have hXYeq : X = Y := X5.eq_of_le_card_eq hXY hcard
  subst Y
  have hpositive := congrArg X2.positive hcomp
  simp [X35, X2.neg] at hpositive

def X41 {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n)
    (color : Fin (n - 2 * k + 1)) : Fin (n - 1) :=
  ⟨2 * k - 2 + color.val, by
    have hcolor := color.isLt
    omega⟩

theorem signedSubset_large_support_has_k_side {n k : ℕ} {X : X5 n}
    (hlarge : 2 * k - 1 ≤ X.card) :
    k ≤ X.pos.card ∨ k ≤ X.neg.card := by
  by_contra h
  push Not at h
  simp [X5.card] at hlarge
  omega

theorem decide_lt_swap_eq_not {α : Type*} [LinearOrder α] [DecidableRel ((· < ·) : α → α → Prop)]
    {a b : α} (hne : a ≠ b) : decide (b < a) = !decide (a < b) := by
  by_cases hab : a < b
  · have hba : ¬ b < a := not_lt_of_ge hab.le
    simp [hab, hba]
  · have hba : b < a := lt_of_le_of_ne (le_of_not_gt hab) hne.symm
    simp [hab, hba]

noncomputable def X14 {n k q : ℕ}
    (C : X33 n k → Fin q) (X : X5 n)
    (_hlarge : 2 * k - 1 ≤ X.card) : Bool :=
  if hpos : k ≤ X.pos.card then
    if hneg : k ≤ X.neg.card then
      decide (X34 C X.pos hpos < X34 C X.neg hneg)
    else true
  else false

theorem matousekLargeSupportPositive_card {n k q : ℕ}
    (C : X33 n k → Fin q) (X : X5 n)
    (hlarge : 2 * k - 1 ≤ X.card) :
    k ≤ (X.side (X14 C X hlarge)).card := by
  unfold X14
  by_cases hpos : k ≤ X.pos.card
  · by_cases hneg : k ≤ X.neg.card
    · by_cases hlt : X34 C X.pos hpos < X34 C X.neg hneg
      · simp [hpos, hneg, hlt]
      · simp [hpos, hneg, hlt]
    · simp [hpos, hneg]
  · have hside := signedSubset_large_support_has_k_side (X := X) hlarge
    have hneg : k ≤ X.neg.card := hside.resolve_left hpos
    simp [hpos, hneg]

theorem matousekLargeSupportPositive_antipode {n k q : ℕ} (hk : 1 ≤ k)
    (C : X33 n k → Fin q)
    (hC : ∀ a b, (X78 n k).Adj a b → C a ≠ C b)
    (X : X5 n) (hlarge : 2 * k - 1 ≤ X.card) :
    X14 C X.X11
        (by simpa [X5.card_antipode] using hlarge) =
      !(X14 C X hlarge) := by
  by_cases hpos : k ≤ X.pos.card
  · by_cases hneg : k ≤ X.neg.card
    · have hne :
          X34 C X.pos hpos ≠ X34 C X.neg hneg :=
        minColorInSupport_ne_of_disjoint hk C hC X.disjoint hpos hneg
      have hswap :
          decide (X34 C X.neg hneg < X34 C X.pos hpos) =
            !decide (X34 C X.pos hpos < X34 C X.neg hneg) :=
        decide_lt_swap_eq_not hne
      simpa [X14, X5.X11, hpos, hneg] using hswap
    · simp [X14, X5.X11, hpos, hneg]
  · have hside := signedSubset_large_support_has_k_side (X := X) hlarge
    have hneg : k ≤ X.neg.card := hside.resolve_left hpos
    simp [X14, X5.X11, hpos, hneg]

noncomputable def X22 {n k q : ℕ}
    (C : X33 n k → Fin q) (X : X5 n)
    (hlarge : 2 * k - 1 ≤ X.card) : Fin q :=
  X34 C (X.side (X14 C X hlarge))
    (matousekLargeSupportPositive_card C X hlarge)

theorem matousekLargeSupportColor_antipode {n k q : ℕ} (hk : 1 ≤ k)
    (C : X33 n k → Fin q)
    (hC : ∀ a b, (X78 n k).Adj a b → C a ≠ C b)
    (X : X5 n) (hlarge : 2 * k - 1 ≤ X.card) :
    X22 C X.X11
        (by simpa [X5.card_antipode] using hlarge) =
      X22 C X hlarge := by
  have hpositive := matousekLargeSupportPositive_antipode hk C hC X hlarge
  simp [X22, hpositive, X5.side_antipode_not]

noncomputable def X37 {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n)
    (C : X33 n k → Fin (n - 2 * k + 1)) (X : X5 n)
    (hlarge : 2 * k - 1 ≤ X.card) : X2 (n - 1) where
  positive := X14 C X hlarge
  index := X41 hk hn (X22 C X hlarge)

theorem matousekLargeSupportLabel_congr_proof {n k : ℕ} (hk : 1 ≤ k)
    (hn : 2 * k ≤ n)
    (C : X33 n k → Fin (n - 2 * k + 1)) (X : X5 n)
    (hlarge₁ hlarge₂ : 2 * k - 1 ≤ X.card) :
    X37 hk hn C X hlarge₁ =
      X37 hk hn C X hlarge₂ := rfl

theorem matousekLargeSupportLabel_antipode {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n)
    (C : X33 n k → Fin (n - 2 * k + 1))
    (hC : ∀ a b, (X78 n k).Adj a b → C a ≠ C b)
    (X : X5 n) (hlarge : 2 * k - 1 ≤ X.card) :
    X37 hk hn C X.X11
        (by simpa [X5.card_antipode] using hlarge) =
      (X37 hk hn C X hlarge).neg := by
  change X2.mk
      (X14 C X.X11
        (by simpa [X5.card_antipode] using hlarge))
      (X41 hk hn
        (X22 C X.X11
          (by simpa [X5.card_antipode] using hlarge))) =
    X2.mk (!(X14 C X hlarge))
      (X41 hk hn (X22 C X hlarge))
  have hpositive :
      X14 C X.X11
          (by simpa [X5.card_antipode] using hlarge) =
        !(X14 C X hlarge) :=
    matousekLargeSupportPositive_antipode hk C hC X hlarge
  have hindex :
      X41 hk hn
          (X22 C X.X11
            (by simpa [X5.card_antipode] using hlarge)) =
        X41 hk hn (X22 C X hlarge) := by
    rw [matousekLargeSupportColor_antipode hk C hC X hlarge]
  exact X2.ext hpositive hindex

theorem matousekLargeSupportLabel_ne_neg_of_le {n k : ℕ} (hk : 1 ≤ k)
    (hn : 2 * k ≤ n)
    (C : X33 n k → Fin (n - 2 * k + 1))
    (hC : ∀ a b, (X78 n k).Adj a b → C a ≠ C b)
    {X Y : X5 n}
    (hXlarge : 2 * k - 1 ≤ X.card) (hYlarge : 2 * k - 1 ≤ Y.card)
    (hXY : X5.Le X Y) :
    X37 hk hn C X hXlarge ≠
      (X37 hk hn C Y hYlarge).neg := by
  intro hcomp
  have hpositive :
      X14 C X hXlarge =
        !(X14 C Y hYlarge) := by
    have := congrArg X2.positive hcomp
    simpa [X37, X2.neg] using this
  have hindex :
      X41 hk hn (X22 C X hXlarge) =
        X41 hk hn (X22 C Y hYlarge) := by
    have := congrArg X2.index hcomp
    simpa [X37, X2.neg] using this
  have hcolor : X22 C X hXlarge =
      X22 C Y hYlarge := by
    apply Fin.ext
    have hindex_val := congrArg Fin.val hindex
    simp [X41] at hindex_val
    omega
  have hdisj :
      Disjoint
        (X.side (X14 C X hXlarge))
        (Y.side (X14 C Y hYlarge)) := by
    cases hYpos : X14 C Y hYlarge
    · have hXpos : X14 C X hXlarge = true := by
        simpa [hYpos] using hpositive
      simpa [hXpos, hYpos] using X5.side_disjoint_of_le_not hXY true
    · have hXpos : X14 C X hXlarge = false := by
        simpa [hYpos] using hpositive
      simpa [hXpos, hYpos] using X5.side_disjoint_of_le_not hXY false
  have hmin_ne :
      X34 C
          (X.side (X14 C X hXlarge))
          (matousekLargeSupportPositive_card C X hXlarge) ≠
        X34 C
          (Y.side (X14 C Y hYlarge))
          (matousekLargeSupportPositive_card C Y hYlarge) :=
    minColorInSupport_ne_of_disjoint hk C hC hdisj
      (matousekLargeSupportPositive_card C X hXlarge)
      (matousekLargeSupportPositive_card C Y hYlarge)
  exact hmin_ne (by simpa [X22] using hcolor)

theorem matousekSmallSupportLabel_ne_neg_large {n k : ℕ} (hk : 1 ≤ k)
    (hn : 2 * k ≤ n)
    (C : X33 n k → Fin (n - 2 * k + 1))
    {X Y : X5 n}
    (hX : X.X72) (hXsmall : X.card ≤ 2 * k - 2)
    (hYlarge : 2 * k - 1 ≤ Y.card) :
    X35 hk hn X hX hXsmall ≠
      (X37 hk hn C Y hYlarge).neg := by
  intro hcomp
  have hindex :
      X36 hk hn X hX hXsmall =
        X41 hk hn (X22 C Y hYlarge) := by
    have := congrArg X2.index hcomp
    simpa [X35, X37, X2.neg] using this
  have hindex_val := congrArg Fin.val hindex
  have hXpos : 0 < X.card := X5.card_pos_of_nonzero hX
  have hcolor := (X22 C Y hYlarge).isLt
  simp [X36, X41] at hindex_val
  omega

theorem matousekLargeSupportLabel_ne_neg_small {n k : ℕ} (hk : 1 ≤ k)
    (hn : 2 * k ≤ n)
    (C : X33 n k → Fin (n - 2 * k + 1))
    {X Y : X5 n}
    (hXlarge : 2 * k - 1 ≤ X.card)
    (hY : Y.X72) (hYsmall : Y.card ≤ 2 * k - 2) :
    X37 hk hn C X hXlarge ≠
      (X35 hk hn Y hY hYsmall).neg := by
  intro hcomp
  have hindex :
      X41 hk hn (X22 C X hXlarge) =
        X36 hk hn Y hY hYsmall := by
    have := congrArg X2.index hcomp
    simpa [X35, X37, X2.neg] using this
  have hindex_val := congrArg Fin.val hindex
  have hYpos : 0 < Y.card := X5.card_pos_of_nonzero hY
  have hcolor := (X22 C X hXlarge).isLt
  simp [X36, X41] at hindex_val
  omega

noncomputable def X71 {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n)
    (C : X33 n k → Fin (n - 2 * k + 1)) :
    X1 n → X2 (n - 1) :=
  fun X =>
    if hsmall : X.1.card ≤ 2 * k - 2 then
      X35 hk hn X.1 X.2 hsmall
    else
      X37 hk hn C X.1 (by omega)

theorem matousekTuckerLabel_antipode {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n)
    (C : X33 n k → Fin (n - 2 * k + 1))
    (hC : ∀ a b, (X78 n k).Adj a b → C a ≠ C b)
    (X : X1 n) :
    X71 hk hn C X.X11 = (X71 hk hn C X).neg := by
  unfold X71
  by_cases hsmall : X.1.card ≤ 2 * k - 2
  · have hsmall_ant : X.X11.1.card ≤ 2 * k - 2 := by
      simpa [X1.X11, X5.card_antipode] using hsmall
    rw [dif_pos hsmall, dif_pos hsmall_ant]
    simpa [X1.X11,
      matousekSmallSupportLabel_congr_proof hk hn X.1.X11] using
      matousekSmallSupportLabel_antipode hk hn X.1 X.2 hsmall
  · have hlarge : 2 * k - 1 ≤ X.1.card := by omega
    have hsmall_ant : ¬ X.X11.1.card ≤ 2 * k - 2 := by
      simpa [X1.X11, X5.card_antipode] using hsmall
    rw [dif_neg hsmall, dif_neg hsmall_ant]
    simpa [X1.X11,
      matousekLargeSupportLabel_congr_proof hk hn C X.1,
      matousekLargeSupportLabel_congr_proof hk hn C X.1.X11] using
      matousekLargeSupportLabel_antipode hk hn C hC X.1 hlarge

theorem matousekTuckerLabel_no_complementary {n k : ℕ} (hk : 1 ≤ k)
    (hn : 2 * k ≤ n)
    (C : X33 n k → Fin (n - 2 * k + 1))
    (hC : ∀ a b, (X78 n k).Adj a b → C a ≠ C b)
    (X Y : X1 n) :
    X5.Le X.1 Y.1 →
      X71 hk hn C X ≠ (X71 hk hn C Y).neg := by
  intro hXY
  unfold X71
  by_cases hXsmall : X.1.card ≤ 2 * k - 2
  · by_cases hYsmall : Y.1.card ≤ 2 * k - 2
    · simpa [hXsmall, hYsmall] using
        matousekSmallSupportLabel_ne_neg_of_le hk hn X.2 Y.2 hXsmall hYsmall hXY
    · have hYlarge : 2 * k - 1 ≤ Y.1.card := by omega
      simpa [hXsmall, hYsmall, matousekLargeSupportLabel_congr_proof hk hn C Y.1] using
        matousekSmallSupportLabel_ne_neg_large hk hn C X.2 hXsmall hYlarge
  · have hXlarge : 2 * k - 1 ≤ X.1.card := by omega
    by_cases hYsmall : Y.1.card ≤ 2 * k - 2
    · simpa [hXsmall, hYsmall, matousekLargeSupportLabel_congr_proof hk hn C X.1] using
        matousekLargeSupportLabel_ne_neg_small hk hn C hXlarge Y.2 hYsmall
    · have hYlarge : 2 * k - 1 ≤ Y.1.card := by omega
      simpa [hXsmall, hYsmall, matousekLargeSupportLabel_congr_proof hk hn C X.1,
        matousekLargeSupportLabel_congr_proof hk hn C Y.1] using
        matousekLargeSupportLabel_ne_neg_of_le hk hn C hC hXlarge hYlarge hXY

def X68 (n : ℕ) : Prop :=
  ∀ label : X1 n → X2 (n - 1),
    (∀ X, label X.X11 = (label X).neg) →
      ∃ X Y : X1 n,
        X5.Le X.1 Y.1 ∧ label X = (label Y).neg

def X20 {n m : ℕ}
    (label : X1 n → X2 m) : Prop :=
  ∀ X Y : X1 n,
    X5.Le X.1 Y.1 → label X ≠ (label Y).neg

structure X0 (n : ℕ) where
  order : Equiv.Perm (Fin n)
  positive : Fin n → Bool
  deriving DecidableEq

def signedPermutationEquiv (n : ℕ) :
    X0 n ≃ Equiv.Perm (Fin n) × (Fin n → Bool) where
  toFun P := (P.order, P.positive)
  invFun data := { order := data.1, positive := data.2 }
  left_inv := by
    intro P
    cases P
    rfl
  right_inv := by
    intro data
    cases data
    rfl

noncomputable instance (n : ℕ) : Fintype (X0 n) :=
  Fintype.ofEquiv (Equiv.Perm (Fin n) × (Fin n → Bool)) (signedPermutationEquiv n).symm

end ProofsInTheBook.Chapter39

namespace ProofsInTheBook.Chapter39.X0

def X11 {n : ℕ} (P : X0 n) : X0 n where
  order := P.order
  positive := fun i => !P.positive i

theorem antipode_involutive {n : ℕ} : Function.Involutive (@X11 n) := by
  intro P
  cases P
  simp [X11]

def X55 {n : ℕ} (P : X0 n) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun x => P.order.symm x ≤ i ∧ P.positive (P.order.symm x)

def X45 {n : ℕ} (P : X0 n) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun x => P.order.symm x ≤ i ∧ !P.positive (P.order.symm x)

theorem prefix_disjoint {n : ℕ} (P : X0 n) (i : Fin n) :
    Disjoint (P.X55 i) (P.X45 i) := by
  rw [Finset.disjoint_left]
  intro x hxpos hxneg
  simp [X55, X45] at hxpos hxneg
  cases h : P.positive (P.order.symm x) <;> simp [h] at hxpos hxneg

def X4 {n : ℕ} (P : X0 n) (i : Fin n) : X5 n where
  pos := P.X55 i
  neg := P.X45 i
  disjoint := P.prefix_disjoint i

theorem prefix_nonzero {n : ℕ} (P : X0 n) (i : Fin n) :
    (P.X4 i).X72 := by
  let x : Fin n := P.order i
  have hxuniv : x ∈ (Finset.univ : Finset (Fin n)) := by simp
  have hsymm : P.order.symm x = i := by simp [x]
  have hle : P.order.symm x ≤ i := le_of_eq hsymm
  by_cases hpos : P.positive (P.order.symm x) = true
  · left
    exact ⟨x, by simp [X4, X55, hxuniv, hle, hpos]⟩
  · right
    exact ⟨x, by simp [X4, X45, hxuniv, hle, hpos]⟩

def X3 {n : ℕ} (P : X0 n) (i : Fin n) : X1 n :=
  ⟨P.X4 i, P.prefix_nonzero i⟩

theorem prefixSignedSubset_antipode {n : ℕ} (P : X0 n) (i : Fin n) :
    P.X11.X4 i = (P.X4 i).X11 := by
  cases P with
  | mk order positive =>
      simp [X11, X4, X55, X45, X5.X11]

theorem prefixChain_antipode {n : ℕ} (P : X0 n) (i : Fin n) :
    P.X11.X3 i = (P.X3 i).X11 := by
  apply Subtype.ext
  exact P.prefixSignedSubset_antipode i

theorem prefixChain_le {n : ℕ} (P : X0 n) {i j : Fin n} (hij : i ≤ j) :
    X5.Le (P.X3 i).1 (P.X3 j).1 := by
  constructor
  · intro x hx
    simp [X3, X4, X55] at hx ⊢
    exact ⟨hx.1.trans hij, hx.2⟩
  · intro x hx
    simp [X3, X4, X45] at hx ⊢
    exact ⟨hx.1.trans hij, hx.2⟩

end ProofsInTheBook.Chapter39.X0

namespace ProofsInTheBook.Chapter39

theorem label_prefixChain_antipode {n m : ℕ}
    (label : X1 n → X2 m)
    (hantipodal : ∀ X, label X.X11 = (label X).neg)
    (P : X0 n) (i : Fin n) :
    label (P.X11.X3 i) = (label (P.X3 i)).neg := by
  rw [X0.prefixChain_antipode]
  exact hantipodal (P.X3 i)

theorem prefix_strictMono_antipode_iff {n m : ℕ}
    (label : X1 n → X2 m)
    (hantipodal : ∀ X, label X.X11 = (label X).neg)
    (P : X0 n) :
    (StrictMono fun i => (label (P.X11.X3 i)).index) ↔
      StrictMono fun i => (label (P.X3 i)).index := by
  simp [label_prefixChain_antipode label hantipodal P, X2.neg]

def X32 {n m : ℕ}
    (label : X1 n → X2 m) (P : X0 n) : Prop :=
  (StrictMono fun i => (label (P.X3 i)).index) ∧
    ∀ i : Fin n, (label (P.X3 i)).positive = decide (Even i.val)

def X58 {n m : ℕ}
    (label : X1 n → X2 m) (P : X0 n) : Prop :=
  (StrictMono fun i => (label (P.X3 i)).index) ∧
    ∀ i : Fin n, (label (P.X3 i)).positive = !decide (Even i.val)

theorem positiveAlternatingPrefixLabels_antipode_iff {n m : ℕ}
    (label : X1 n → X2 m)
    (hantipodal : ∀ X, label X.X11 = (label X).neg)
    (P : X0 n) :
    X32 label P.X11 ↔
      X58 label P := by
  constructor
  · intro h
    refine ⟨(prefix_strictMono_antipode_iff label hantipodal P).mp h.1, ?_⟩
    intro i
    have hsign := h.2 i
    rw [label_prefixChain_antipode label hantipodal P i] at hsign
    simpa [X58, X32, X2.neg]
      using hsign
  · intro h
    refine ⟨(prefix_strictMono_antipode_iff label hantipodal P).mpr h.1, ?_⟩
    intro i
    have hsign := h.2 i
    rw [label_prefixChain_antipode label hantipodal P i]
    simp [X2.neg, hsign]

theorem positive_negative_alternating_disjoint {n m : ℕ} (hn : 0 < n)
    (label : X1 n → X2 m) (P : X0 n) :
    X32 label P →
      X58 label P → False := by
  intro hpos hneg
  let i : Fin n := ⟨0, hn⟩
  have hp := hpos.2 i
  have hn' := hneg.2 i
  simp [i] at hp hn'
  rw [hp] at hn'
  simp at hn'

noncomputable def X16 {n m : ℕ}
    (label : X1 n → X2 m) : Finset (X0 n) :=
  by
    classical
    exact Finset.univ.filter fun P => X32 label P

noncomputable def X50 {n m : ℕ}
    (label : X1 n → X2 m) : Finset (X0 n) :=
  by
    classical
    exact Finset.univ.filter fun P => X58 label P

theorem positiveAlternatingPrefixLabelChains_card_eq_negative {n m : ℕ}
    (label : X1 n → X2 m)
    (hantipodal : ∀ X, label X.X11 = (label X).neg) :
    (X16 label).card =
      (X50 label).card := by
  classical
  refine Finset.card_bij (fun P _ => X0.X11 P) ?mem ?inj ?surj
  · intro P hP
    have hpos : X32 label P := by
      simpa [X16] using hP
    have hneg : X58 label P.X11 := by
      have hiff := positiveAlternatingPrefixLabels_antipode_iff label hantipodal P.X11
      have hpos' : X32 label P.X11.X11 := by
        simpa [X0.antipode_involutive P] using hpos
      exact hiff.mp hpos'
    simpa [X50] using hneg
  · intro P hP Q hQ hPQ
    have h := congrArg X0.X11 hPQ
    simpa [X0.antipode_involutive P, X0.antipode_involutive Q] using h
  · intro Q hQ
    have hneg : X58 label Q := by
      simpa [X50] using hQ
    refine ⟨Q.X11, ?_, ?_⟩
    · have hpos : X32 label Q.X11 := by
        exact (positiveAlternatingPrefixLabels_antipode_iff label hantipodal Q).mpr hneg
      simpa [X16] using hpos
    · exact X0.antipode_involutive Q

theorem positive_negativeAlternatingPrefixLabelChains_disjoint {n m : ℕ} (hn : 0 < n)
    (label : X1 n → X2 m) :
    Disjoint (X16 label)
      (X50 label) := by
  classical
  rw [Finset.disjoint_left]
  intro P hpos hneg
  exact positive_negative_alternating_disjoint hn label P
    (by simpa [X16] using hpos)
    (by simpa [X50] using hneg)

noncomputable def alternatingPrefixLabelChains {n m : ℕ}
    (label : X1 n → X2 m) : Finset (X0 n) :=
  X16 label ∪ X50 label

theorem alternatingPrefixLabelChains_card {n m : ℕ} (hn : 0 < n)
    (label : X1 n → X2 m)
    (hantipodal : ∀ X, label X.X11 = (label X).neg) :
    (alternatingPrefixLabelChains label).card =
      2 * (X16 label).card := by
  classical
  rw [alternatingPrefixLabelChains,
    Finset.card_union_of_disjoint (positive_negativeAlternatingPrefixLabelChains_disjoint hn label),
    positiveAlternatingPrefixLabelChains_card_eq_negative label hantipodal]
  omega

theorem tuckerLemmaStatement_one : X68 1 := by
  intro label _
  let z : Fin 1 := ⟨0, by omega⟩
  let X : X1 1 :=
    ⟨{ pos := {z}, neg := ∅, disjoint := by simp },
      by simp [X5.X72]⟩
  exact Fin.elim0 (label X).index

def KneserColoringProducesTuckerCounterexample (n k : ℕ) : Prop :=
  ∀ C : X33 n k → Fin (n - 2 * k + 1),
    (∀ a b, (X78 n k).Adj a b → C a ≠ C b) →
      ∃ label : X1 n → X2 (n - 1),
        (∀ X, label X.X11 = (label X).neg) ∧
          ∀ X Y : X1 n,
            X5.Le X.1 Y.1 → label X ≠ (label Y).neg

theorem kneserColoringProducesTuckerCounterexample_of_matousek (n k : ℕ)
    (hk : 1 ≤ k) (hn : 2 * k ≤ n) :
    KneserColoringProducesTuckerCounterexample n k := by
  intro C hC
  refine ⟨X71 hk hn C, ?_, ?_⟩
  · intro X
    exact matousekTuckerLabel_antipode hk hn C hC X
  · intro X Y hXY
    exact matousekTuckerLabel_no_complementary hk hn C hC X Y hXY

theorem kneser_chromatic_lower_bound_from_tucker (n k : ℕ)
    (htucker : X68 n)
    (hbridge : KneserColoringProducesTuckerCounterexample n k) :
    ¬ ∃ C : X33 n k → Fin (n - 2 * k + 1),
      ∀ a b, (X78 n k).Adj a b → C a ≠ C b := by
  rintro ⟨C, hC⟩
  obtain ⟨label, hantipodal, hno_complementary⟩ := hbridge C hC
  obtain ⟨X, Y, hXY, hcomp⟩ := htucker label hantipodal
  exact hno_complementary X Y hXY hcomp

theorem kneser_chromatic_lower_bound_from_tucker_matousek (n k : ℕ)
    (hk : 1 ≤ k) (hn : 2 * k ≤ n)
    (htucker : X68 n) :
    ¬ ∃ C : X33 n k → Fin (n - 2 * k + 1),
      ∀ a b, (X78 n k).Adj a b → C a ≠ C b :=
  kneser_chromatic_lower_bound_from_tucker n k htucker
    (kneserColoringProducesTuckerCounterexample_of_matousek n k hk hn)

open X0

theorem tuckerLemmaStatement_of_chain_complementary_of_no_complementary {n : ℕ}
    (h : ∀ label : X1 n → X2 (n - 1),
          (∀ X, label X.X11 = (label X).neg) →
          X20 label →
          ∃ (P : X0 n) (i j : Fin n), i < j ∧
            (label (P.X3 i)).index = (label (P.X3 j)).index ∧
            (label (P.X3 i)).positive ≠ (label (P.X3 j)).positive) :
    X68 n := by
  intro label hanti
  by_contra hnone
  have hno : X20 label := by
    intro X Y hXY hcomp
    exact hnone ⟨X, Y, hXY, hcomp⟩
  obtain ⟨P, i, j, hij, hidx, hsign⟩ := h label hanti hno
  have hcomp : label (P.X3 i) = (label (P.X3 j)).neg := by
    refine X2.ext ?_ ?_
    · simp only [X2.neg]
      revert hsign
      cases hpi : (label (P.X3 i)).positive <;>
        cases hpj : (label (P.X3 j)).positive <;> simp
    · simp only [X2.neg]
      exact hidx
  exact hno (P.X3 i) (P.X3 j)
    (prefixChain_le P (le_of_lt hij)) hcomp

theorem signedSubset_ext_pos_neg {n : ℕ} {X Y : X5 n}
    (hpos : X.pos = Y.pos) (hneg : X.neg = Y.neg) : X = Y := by
  cases X with
  | mk xpos xneg xdisj =>
      cases Y with
      | mk ypos yneg ydisj =>
          dsimp at hpos hneg
          subst ypos
          subst yneg
          simp

def X62 {r : ℕ} (X : X1 (r + 1)) : Prop :=
  Fin.last r ∉ X.1.neg

def X87 {r : ℕ} (X : X1 (r + 1)) : Prop :=
  Fin.last r ∉ X.1.pos ∧ Fin.last r ∉ X.1.neg

theorem equator_subset_upperHemisphere {r : ℕ} {X : X1 (r + 1)}
    (hX : X87 X) : X62 X :=
  hX.2

theorem upperHemisphere_of_le {r : ℕ} {X Y : X1 (r + 1)}
    (hXY : X5.Le X.1 Y.1) (hY : X62 Y) :
    X62 X := by
  intro hneg
  exact hY (hXY.2 hneg)

def X25 {r : ℕ} (X : X5 r) : X5 (r + 1) where
  pos := X.pos.image Fin.castSucc
  neg := X.neg.image Fin.castSucc
  disjoint := by
    rw [Finset.disjoint_left]
    intro y hypos hyneg
    rcases Finset.mem_image.mp hypos with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hyneg with ⟨b, hbmem, hb⟩
    have hba : b = a := by
      apply Fin.ext
      simpa using congrArg Fin.val hb
    subst b
    exact (Finset.disjoint_left.mp X.disjoint) ha hbmem

def X19 {r : ℕ} (X : X1 r) : X1 (r + 1) :=
  ⟨X25 X.1, by
    rcases X.2 with hpos | hneg
    · rcases hpos with ⟨i, hi⟩
      left
      exact ⟨Fin.castSucc i, by simp [X25, hi]⟩
    · rcases hneg with ⟨i, hi⟩
      right
      exact ⟨Fin.castSucc i, by simp [X25, hi]⟩⟩

theorem equatorEmbed_mem_equator {r : ℕ} (X : X1 r) :
    X87 (X19 X) := by
  constructor
  · intro hlast
    rcases Finset.mem_image.mp hlast with ⟨i, _hi, hi⟩
    have hval := congrArg Fin.val hi
    simp [Fin.last] at hval
    omega
  · intro hlast
    rcases Finset.mem_image.mp hlast with ⟨i, _hi, hi⟩
    have hval := congrArg Fin.val hi
    simp [Fin.last] at hval
    omega

def X38 {r : ℕ} (i : Fin (r + 1)) (hi : i ≠ Fin.last r) : Fin r :=
  ⟨i.val, by
    have hle : i.val ≤ r := Nat.lt_succ_iff.mp i.isLt
    have hne : i.val ≠ r := by
      intro hval
      exact hi (Fin.ext hval)
    omega⟩

@[simp]
theorem castSucc_finPredOfNotLast {r : ℕ} (i : Fin (r + 1)) (hi : i ≠ Fin.last r) :
    Fin.castSucc (X38 i hi) = i := by
  apply Fin.ext
  rfl

def X57 {r : ℕ} (X : X1 (r + 1)) : X5 r where
  pos := Finset.univ.filter fun i : Fin r => Fin.castSucc i ∈ X.1.pos
  neg := Finset.univ.filter fun i : Fin r => Fin.castSucc i ∈ X.1.neg
  disjoint := by
    rw [Finset.disjoint_left]
    intro i hip hin
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hip hin
    exact (Finset.disjoint_left.mp X.1.disjoint) hip hin

theorem equatorDrop_nonzero {r : ℕ} (X : X1 (r + 1))
    (hX : X87 X) : (X57 X).X72 := by
  rcases X.2 with hpos | hneg
  · rcases hpos with ⟨i, hi⟩
    have hine : i ≠ Fin.last r := by
      intro hlast
      exact hX.1 (by simpa [hlast] using hi)
    left
    exact ⟨X38 i hine, by
      simp [X57, hi]⟩
  · rcases hneg with ⟨i, hi⟩
    have hine : i ≠ Fin.last r := by
      intro hlast
      exact hX.2 (by simpa [hlast] using hi)
    right
    exact ⟨X38 i hine, by
      simp [X57, hi]⟩

def X81 {r : ℕ} (X : X1 (r + 1)) (hX : X87 X) :
    X1 r :=
  ⟨X57 X, equatorDrop_nonzero X hX⟩

theorem equatorDrop_equatorEmbed {r : ℕ} (X : X1 r) :
    X81 (X19 X) (equatorEmbed_mem_equator X) = X := by
  apply Subtype.ext
  apply signedSubset_ext_pos_neg
  · ext i
    simp [X81, X57, X19, X25]
  · ext i
    simp [X81, X57, X19, X25]

theorem equatorEmbed_equatorDrop {r : ℕ} (X : X1 (r + 1))
    (hX : X87 X) :
    X19 (X81 X hX) = X := by
  apply Subtype.ext
  apply signedSubset_ext_pos_neg
  · ext y
    constructor
    · intro hy
      rcases Finset.mem_image.mp hy with ⟨i, hi, hiy⟩
      simp only [X81, X57, Finset.mem_filter, Finset.mem_univ,
        true_and] at hi
      simpa [hiy] using hi
    · intro hy
      by_cases hlast : y = Fin.last r
      · exact False.elim (hX.1 (by simpa [hlast] using hy))
      · refine Finset.mem_image.mpr ⟨X38 y hlast, ?_, ?_⟩
        · simp [X81, X57, hy]
        · exact castSucc_finPredOfNotLast y hlast
  · ext y
    constructor
    · intro hy
      rcases Finset.mem_image.mp hy with ⟨i, hi, hiy⟩
      simp only [X81, X57, Finset.mem_filter, Finset.mem_univ,
        true_and] at hi
      simpa [hiy] using hi
    · intro hy
      by_cases hlast : y = Fin.last r
      · exact False.elim (hX.2 (by simpa [hlast] using hy))
      · refine Finset.mem_image.mpr ⟨X38 y hlast, ?_, ?_⟩
        · simp [X81, X57, hy]
        · exact castSucc_finPredOfNotLast y hlast

noncomputable def X66 (r : ℕ) :
    X1 r ≃ {X : X1 (r + 1) // X87 X} where
  toFun X := ⟨X19 X, equatorEmbed_mem_equator X⟩
  invFun X := X81 X.1 X.2
  left_inv := by
    intro X
    exact equatorDrop_equatorEmbed X
  right_inv := by
    intro X
    cases X with
    | mk X hX =>
        apply Subtype.ext
        exact equatorEmbed_equatorDrop X hX

theorem equatorEmbed_le {r : ℕ} {X Y : X1 r}
    (hXY : X5.Le X.1 Y.1) :
    X5.Le (X19 X).1 (X19 Y).1 := by
  constructor
  · intro z hz
    rcases Finset.mem_image.mp hz with ⟨i, hi, rfl⟩
    exact Finset.mem_image.mpr ⟨i, hXY.1 hi, rfl⟩
  · intro z hz
    rcases Finset.mem_image.mp hz with ⟨i, hi, rfl⟩
    exact Finset.mem_image.mpr ⟨i, hXY.2 hi, rfl⟩

theorem signedSubsetEquatorEmbed_antipode {r : ℕ} (X : X5 r) :
    X25 X.X11 = (X25 X).X11 := by
  apply signedSubset_ext_pos_neg
  · ext i
    simp [X25, X5.X11]
  · ext i
    simp [X25, X5.X11]

theorem equatorEmbed_antipode {r : ℕ} (X : X1 r) :
    X19 X.X11 = (X19 X).X11 := by
  apply Subtype.ext
  exact signedSubsetEquatorEmbed_antipode X.1

noncomputable def X52 {d : ℕ}
    (label : X1 (d + 1) → X2 d) :
    X1 d → X2 d :=
  fun X => label ((X66 d) X).1

noncomputable def X26 {r m : ℕ}
    (label : X1 (r + 1) → X2 m) :
    X1 r → X2 m :=
  fun X => label ((X66 r) X).1

theorem equatorRestrictedLabelOf_antipodal {r m : ℕ}
    {label : X1 (r + 1) → X2 m}
    (hantipodal : ∀ X, label X.X11 = (label X).neg) :
    ∀ X, X26 label X.X11 =
      (X26 label X).neg := by
  intro X
  simpa [X26, X66, equatorEmbed_antipode] using
    hantipodal (X19 X)

theorem equatorRestrictedLabelOf_noComplementary {r m : ℕ}
    {label : X1 (r + 1) → X2 m}
    (hno : X20 label) :
    X20 (X26 label) := by
  intro X Y hXY hcomp
  have hcomp' : label (X19 X) = (label (X19 Y)).neg := by
    simpa [X26, X66] using hcomp
  exact hno (X19 X) (X19 Y) (equatorEmbed_le hXY) hcomp'

theorem equatorRestrictedLabel_antipodal {d : ℕ}
    {label : X1 (d + 1) → X2 d}
    (hantipodal : ∀ X, label X.X11 = (label X).neg) :
    ∀ X, X52 label X.X11 =
      (X52 label X).neg := by
  intro X
  simpa [X52, X66, equatorEmbed_antipode] using
    hantipodal (X19 X)

theorem equatorRestrictedLabel_noComplementary {d : ℕ}
    {label : X1 (d + 1) → X2 d}
    (hno : X20 label) :
    X20 (X52 label) := by
  intro X Y hXY hcomp
  have hcomp' : label (X19 X) = (label (X19 Y)).neg := by
    simpa [X52, X66] using hcomp
  exact hno (X19 X) (X19 Y) (equatorEmbed_le hXY) hcomp'

def X30 (k : Fin d) : X2 d where
  positive := decide (Even k.val)
  index := k

@[simp]
theorem alternatingLabel_positive (k : Fin d) :
    (X30 k).positive = decide (Even k.val) := rfl

theorem alternatingLabel_inj {d : ℕ} {a b : Fin d} :
    X30 a = X30 b ↔ a = b := by
  constructor
  · intro h
    have hidx := congrArg X2.index h
    simpa [X30] using hidx
  · intro h
    subst h
    rfl

theorem alternatingLabel_neg_ne {d : ℕ} (a b : Fin d) :
    (X30 a).neg ≠ X30 b := by
  intro h
  have hidx : a = b := by
    have hidx' := congrArg X2.index h
    simpa [X30, X2.neg] using hidx'
  subst b
  have hpos := congrArg X2.positive h
  simp [X30, X2.neg] at hpos

theorem signedLabel_eq_alternating_or_neg {d : ℕ} (L : X2 d) :
    L = X30 L.index ∨ L = (X30 L.index).neg := by
  cases L with
  | mk positive index =>
      by_cases h : positive = decide (Even index.val)
      · left
        apply X2.ext
        · exact h
        · rfl
      · right
        apply X2.ext
        · cases positive <;> cases hidx : decide (Even index.val) <;>
            simp [hidx, X2.neg] at h ⊢
        · rfl

noncomputable def X64 (d : ℕ) : Finset (X2 d) :=
  Finset.univ.image fun k : Fin d => X30 k

theorem alternatingLabelSetA_card (d : ℕ) :
    (X64 d).card = d := by
  classical
  rw [X64, Finset.card_image_of_injective]
  · simp
  · intro a b h
    exact alternatingLabel_inj.mp h

def X8 {r m : ℕ} (idx : Fin r → Fin m) (a : Fin r) :
    X2 m where
  positive := decide (Even a.val)
  index := idx a

theorem alternatingLabelOf_inj {r m : ℕ} {idx : Fin r → Fin m}
    (hidx : Function.Injective idx) {a b : Fin r} :
    X8 idx a = X8 idx b ↔ a = b := by
  constructor
  · intro h
    apply hidx
    simpa [X8] using congrArg X2.index h
  · intro h
    subst h
    rfl

noncomputable def X6 {r m : ℕ} (idx : Fin r → Fin m) :
    Finset (X2 m) :=
  Finset.univ.image fun a : Fin r => X8 idx a

theorem alternatingLabelSetOf_card {r m : ℕ} {idx : Fin r → Fin m}
    (hidx : Function.Injective idx) :
    (X6 idx).card = r := by
  classical
  rw [X6, Finset.card_image_of_injective]
  · simp
  · intro a b h
    exact (alternatingLabelOf_inj hidx).mp h

noncomputable def X53 {r m : ℕ} (idx : Fin r → Fin m) :
    Finset (X2 m) :=
  Finset.univ.image fun a : Fin r => (X8 idx a).neg

theorem alternatingNegLabelOf_inj {r m : ℕ} {idx : Fin r → Fin m}
    (hidx : Function.Injective idx) {a b : Fin r} :
    (X8 idx a).neg = (X8 idx b).neg ↔ a = b := by
  constructor
  · intro h
    apply hidx
    have hidx' := congrArg X2.index h
    simpa [X8, X2.neg] using hidx'
  · intro h
    subst h
    rfl

theorem alternatingNegLabelSetOf_card {r m : ℕ} {idx : Fin r → Fin m}
    (hidx : Function.Injective idx) :
    (X53 idx).card = r := by
  classical
  rw [X53, Finset.card_image_of_injective]
  · simp
  · intro a b h
    exact (alternatingNegLabelOf_inj hidx).mp h

noncomputable def X51 {k m n : ℕ}
    (label : X1 n → X2 m)
    (sigma : Fin k → X1 n) : Finset (X2 m) :=
  Finset.univ.image fun a : Fin k => label (sigma a)

def X63 {k m n : ℕ}
    (label : X1 n → X2 m)
    (sigma : Fin k → X1 n) : Prop :=
  ∃ idx : Fin k → Fin m,
    StrictMono idx ∧ X51 label sigma = X6 idx

def X86 {k m n : ℕ}
    (label : X1 n → X2 m)
    (sigma : Fin k → X1 n) : Prop :=
  ∃ idx : Fin k → Fin m,
    StrictMono idx ∧ X51 label sigma = X53 idx

noncomputable instance isAltPos_decidable {k m n : ℕ}
    (label : X1 n → X2 m)
    (sigma : Fin k → X1 n) :
    Decidable (X63 label sigma) := by
  classical
  unfold X63
  infer_instance

def signSeqAltPos {n : ℕ} (s : Fin n → Bool) : Prop :=
  ∀ i : Fin n, s i = decide (Even i.val)

def X85 {n : ℕ} (s : Fin n → Bool) : Prop :=
  ∀ i : Fin n, s i = !decide (Even i.val)

def X56 {k : ℕ} (s : Fin (k + 1) → Bool) (i : Fin (k + 1)) : Prop :=
  (∀ j : Fin (k + 1), j < i → s j = decide (Even j.val)) ∧
    (∀ j : Fin (k + 1), i < j → s j = !decide (Even j.val))

noncomputable def X29 {k : ℕ} (s : Fin (k + 1) → Bool) :
    Finset (Fin (k + 1)) := by
  classical
  exact Finset.univ.filter (X56 s)

def X79 {k : ℕ} (s : Fin (k + 1) → Bool) (i : Fin (k + 1)) : Prop :=
  s i = !decide (Even i.val)

theorem signSeq_not_bad_iff {k : ℕ} (s : Fin (k + 1) → Bool) (i : Fin (k + 1)) :
    ¬ X79 s i ↔ s i = decide (Even i.val) := by
  unfold X79
  cases h : decide (Even i.val) <;> cases hs : s i <;> simp [h, hs]

theorem signSeq_bad_iff_not_altPos {k : ℕ} (s : Fin (k + 1) → Bool)
    (i : Fin (k + 1)) :
    X79 s i ↔ ¬ s i = decide (Even i.val) := by
  unfold X79
  cases h : decide (Even i.val) <;> cases hs : s i <;> simp [h, hs]

theorem signSeqDoor_iff_bad_cut {k : ℕ} (s : Fin (k + 1) → Bool) (i : Fin (k + 1)) :
    X56 s i ↔
      (∀ j : Fin (k + 1), j < i → ¬ X79 s j) ∧
        (∀ j : Fin (k + 1), i < j → X79 s j) := by
  constructor
  · intro h
    constructor
    · intro j hji
      exact (signSeq_not_bad_iff s j).mpr (h.1 j hji)
    · intro j hij
      exact h.2 j hij
  · intro h
    constructor
    · intro j hji
      exact (signSeq_not_bad_iff s j).mp (h.1 j hji)
    · intro j hij
      exact h.2 j hij

theorem signSeq_not_even_succ_decide (a : ℕ) :
    (!decide (Even (a + 1))) = decide (Even a) := by
  by_cases ha : Even a <;> simp [ha, Nat.even_add_one]

theorem signSeqDoor_iff_remove_altPos {k : ℕ} (s : Fin (k + 1) → Bool)
    (i : Fin (k + 1)) :
    X56 s i ↔ signSeqAltPos (fun a : Fin k => s (i.succAbove a)) := by
  constructor
  · intro h a
    by_cases hlt : i.succAbove a < i
    · have hs := h.1 (i.succAbove a) hlt
      have hcastlt : Fin.castSucc a < i :=
        (Fin.succAbove_lt_iff_castSucc_lt i a).mp hlt
      have hsa := Fin.succAbove_of_castSucc_lt i a hcastlt
      have hval : (i.succAbove a).val = a.val := by
        rw [hsa]
        rfl
      simpa [hval] using hs
    · have hgt : i < i.succAbove a := by
        have hne : i ≠ i.succAbove a := Fin.ne_succAbove i a
        exact lt_of_le_of_ne (le_of_not_gt hlt) hne
      have hs := h.2 (i.succAbove a) hgt
      have hlecast : i ≤ Fin.castSucc a :=
        (Fin.lt_succAbove_iff_le_castSucc i a).mp hgt
      have hsa := Fin.succAbove_of_le_castSucc i a hlecast
      have hval : (i.succAbove a).val = a.val + 1 := by
        rw [hsa]
        rfl
      change s (i.succAbove a) = decide (Even a.val)
      rw [hs, hval]
      exact signSeq_not_even_succ_decide a.val
  · intro h
    constructor
    · intro j hji
      have hne : j ≠ i := ne_of_lt hji
      rcases Fin.exists_succAbove_eq hne with ⟨a, ha⟩
      have hdel := h a
      have hsa_lt : i.succAbove a < i := by
        simpa [ha] using hji
      have hcastlt : Fin.castSucc a < i :=
        (Fin.succAbove_lt_iff_castSucc_lt i a).mp hsa_lt
      have hsa := Fin.succAbove_of_castSucc_lt i a hcastlt
      have hval : a.val = j.val := by
        have hv := congrArg Fin.val (hsa.symm.trans ha)
        simpa using hv
      have hs_j : s j = decide (Even a.val) := by
        simpa [ha] using hdel
      simpa [hval] using hs_j
    · intro j hij
      have hne : j ≠ i := ne_of_gt hij
      rcases Fin.exists_succAbove_eq hne with ⟨a, ha⟩
      have hdel := h a
      have hsa_gt : i < i.succAbove a := by
        simpa [ha] using hij
      have hlecast : i ≤ Fin.castSucc a :=
        (Fin.lt_succAbove_iff_le_castSucc i a).mp hsa_gt
      have hsa := Fin.succAbove_of_le_castSucc i a hlecast
      have hval : j.val = a.val + 1 := by
        have hv := congrArg Fin.val (hsa.symm.trans ha)
        simpa using hv.symm
      have hs_j : s j = decide (Even a.val) := by
        simpa [ha] using hdel
      rw [hs_j, hval]
      exact (signSeq_not_even_succ_decide a.val).symm

theorem signSeqDoor_nonadjacent_false {k : ℕ} {s : Fin (k + 1) → Bool}
    {i j : Fin (k + 1)} (hi : X56 s i) (hj : X56 s j)
    (_hij : i < j) :
    j.val ≤ i.val + 1 := by
  by_contra hle
  have hlt : i.val + 1 < j.val := by omega
  let t : Fin (k + 1) := ⟨i.val + 1, by omega⟩
  have hit : i < t := by
    exact Fin.lt_iff_val_lt_val.mpr (by simp [t])
  have htj : t < j := by
    exact Fin.lt_iff_val_lt_val.mpr (by simpa [t] using hlt)
  have hbad : X79 s t := (signSeqDoor_iff_bad_cut s i).mp hi |>.2 t hit
  have hnot : ¬ X79 s t := (signSeqDoor_iff_bad_cut s j).mp hj |>.1 t htj
  exact hnot hbad

theorem signSeqDoorSet_card_le_two {k : ℕ} (s : Fin (k + 1) → Bool) :
    (X29 s).card ≤ 2 := by
  classical
  by_contra hle
  have htwo : 2 < (X29 s).card := by omega
  rcases Finset.two_lt_card.mp htwo with
    ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩
  have hdoor_a : X56 s a := by simpa [X29] using ha
  have hdoor_b : X56 s b := by simpa [X29] using hb
  have hdoor_c : X56 s c := by simpa [X29] using hc
  have hcontr_pair :
      ∀ {x y : Fin (k + 1)}, X56 s x → X56 s y → x < y →
        x.val + 1 < y.val → False := by
    intro x y hx hy hxy hgap
    have hle' := signSeqDoor_nonadjacent_false hx hy hxy
    omega
  rcases lt_or_gt_of_ne hab with hablt | hbalt
  · rcases lt_trichotomy c a with hca | hcaeq | haclt
    · exact hcontr_pair hdoor_c hdoor_b (lt_trans hca hablt) (by
        have h1 := Fin.lt_iff_val_lt_val.mp hca
        have h2 := Fin.lt_iff_val_lt_val.mp hablt
        omega)
    · exact hac hcaeq.symm
    · rcases lt_trichotomy c b with hcb | hcbeq | hbclt
      · exact hcontr_pair hdoor_a hdoor_b hablt (by
          have h1 := Fin.lt_iff_val_lt_val.mp haclt
          have h2 := Fin.lt_iff_val_lt_val.mp hcb
          omega)
      · exact hbc hcbeq.symm
      · exact hcontr_pair hdoor_a hdoor_c (lt_trans hablt hbclt) (by
          have h1 := Fin.lt_iff_val_lt_val.mp hablt
          have h2 := Fin.lt_iff_val_lt_val.mp hbclt
          omega)
  · rcases lt_trichotomy c b with hcb | hcbeq | hbclt
    · exact hcontr_pair hdoor_c hdoor_a (lt_trans hcb hbalt) (by
        have h1 := Fin.lt_iff_val_lt_val.mp hcb
        have h2 := Fin.lt_iff_val_lt_val.mp hbalt
        omega)
    · exact hbc hcbeq.symm
    · rcases lt_trichotomy c a with hca | hcaeq | haclt
      · exact hcontr_pair hdoor_b hdoor_a hbalt (by
          have h1 := Fin.lt_iff_val_lt_val.mp hbclt
          have h2 := Fin.lt_iff_val_lt_val.mp hca
          omega)
      · exact hac hcaeq.symm
      · exact hcontr_pair hdoor_b hdoor_c (lt_trans hbalt haclt) (by
          have h1 := Fin.lt_iff_val_lt_val.mp hbalt
          have h2 := Fin.lt_iff_val_lt_val.mp haclt
          omega)

theorem signSeqDoor_next_of_not_bad {k : ℕ} {s : Fin (k + 1) → Bool}
    {i : Fin (k + 1)} (hi : X56 s i)
    (hnot : ¬ X79 s i) (hik : i.val < k) :
    X56 s ⟨i.val + 1, by omega⟩ := by
  rw [signSeqDoor_iff_bad_cut] at hi ⊢
  constructor
  · intro j hj
    have hjv : j.val < i.val + 1 := Fin.lt_iff_val_lt_val.mp hj
    by_cases hji : j < i
    · exact hi.1 j hji
    · have hji_eq : j = i := by
        apply Fin.ext
        have hle : i.val ≤ j.val := by
          exact le_of_not_gt (by
            intro hv
            exact hji (Fin.lt_iff_val_lt_val.mpr hv))
        omega
      simpa [hji_eq] using hnot
  · intro j hj
    apply hi.2
    exact Fin.lt_iff_val_lt_val.mpr (by
      have hjv : i.val + 1 < j.val := Fin.lt_iff_val_lt_val.mp hj
      omega)

theorem signSeqDoor_prev_of_bad {k : ℕ} {s : Fin (k + 1) → Bool}
    {i : Fin (k + 1)} (hi : X56 s i)
    (hbad : X79 s i) (hi0 : 0 < i.val) :
    X56 s ⟨i.val - 1, by omega⟩ := by
  rw [signSeqDoor_iff_bad_cut] at hi ⊢
  constructor
  · intro j hj
    apply hi.1
    exact Fin.lt_iff_val_lt_val.mpr (by
      have hjv : j.val < i.val - 1 := Fin.lt_iff_val_lt_val.mp hj
      omega)
  · intro j hj
    have hjv : i.val - 1 < j.val := Fin.lt_iff_val_lt_val.mp hj
    by_cases hij : i < j
    · exact hi.2 j hij
    · have hji_eq : j = i := by
        apply Fin.ext
        have hle : j.val ≤ i.val := by
          exact le_of_not_gt (by
            intro hv
            exact hij (Fin.lt_iff_val_lt_val.mpr hv))
        omega
      simpa [hji_eq] using hbad

theorem signSeqDoorSet_eq_singleton_last_of_altPos {k : ℕ}
    {s : Fin (k + 1) → Bool} (hpos : signSeqAltPos s) :
    X29 s = {Fin.last k} := by
  classical
  ext i
  constructor
  · intro hi
    have hdoor : X56 s i := by simpa [X29] using hi
    by_cases hilast : i = Fin.last k
    · simp [hilast]
    · have hlt : i < Fin.last k := Fin.lt_last_iff_ne_last.mpr hilast
      have hsuf := hdoor.2 (Fin.last k) hlt
      have hposlast := hpos (Fin.last k)
      have hbad : decide (Even (Fin.last k).val) = !decide (Even (Fin.last k).val) :=
        hposlast.symm.trans hsuf
      cases decide (Even (Fin.last k).val) <;> simp at hbad
  · intro hi
    simp only [Finset.mem_singleton] at hi
    subst i
    have hdoor : X56 s (Fin.last k) := by
      constructor
      · intro j _hj
        exact hpos j
      · intro j hj
        exact False.elim ((not_lt_of_ge (Fin.le_last j)) hj)
    simpa [X29] using hdoor

theorem signSeqDoorSet_eq_singleton_zero_of_altNeg {k : ℕ}
    {s : Fin (k + 1) → Bool} (hneg : X85 s) :
    X29 s = {0} := by
  classical
  ext i
  constructor
  · intro hi
    have hdoor : X56 s i := by simpa [X29] using hi
    by_cases hi0 : i = 0
    · simp [hi0]
    · have hlt : (0 : Fin (k + 1)) < i := Fin.pos_iff_ne_zero.mpr hi0
      have hpref := hdoor.1 0 hlt
      have hneg0 := hneg 0
      have hbad : decide (Even (0 : Fin (k + 1)).val) =
          !decide (Even (0 : Fin (k + 1)).val) :=
        hpref.symm.trans hneg0
      cases decide (Even (0 : Fin (k + 1)).val) <;> simp at hbad
  · intro hi
    simp only [Finset.mem_singleton] at hi
    subst i
    have hdoor : X56 s (0 : Fin (k + 1)) := by
      constructor
      · intro j hj
        exact False.elim ((not_lt_of_ge (Fin.zero_le j)) hj)
      · intro j _hj
        exact hneg j
    simpa [X29] using hdoor

theorem signSeqDeletionParity {k : ℕ} (s : Fin (k + 1) → Bool) :
    Odd (X29 s).card ↔ signSeqAltPos s ∨ X85 s := by
  classical
  constructor
  · intro hodd
    have hle := signSeqDoorSet_card_le_two s
    have hcard : (X29 s).card = 1 := by
      rcases hodd with ⟨a, ha⟩
      omega
    have hposcard : 0 < (X29 s).card := by omega
    obtain ⟨i, hi_mem⟩ := Finset.card_pos.mp hposcard
    have hi : X56 s i := by simpa [X29] using hi_mem
    by_cases hk0 : k = 0
    · subst k
      fin_cases i
      by_cases hs0 : s 0 = true
      · left
        intro j
        fin_cases j
        simpa [hs0]
      · right
        have hsfalse : s 0 = false := by
          cases h : s 0 <;> simp [h] at hs0 ⊢
        intro j
        fin_cases j
        simpa [hsfalse]
    · have hend : i = 0 ∨ i = Fin.last k := by
        by_contra hend
        push_neg at hend
        have hi0v : 0 < i.val := Fin.pos_iff_ne_zero.mpr hend.1
        have hikv : i.val < k := by
          have hilast : i ≠ Fin.last k := hend.2
          have hlelast : i ≤ Fin.last k := Fin.le_last i
          have hneval : i.val ≠ k := by
            intro hv
            exact hilast (Fin.ext (by simpa [Fin.last] using hv))
          have hleval : i.val ≤ k := hlelast
          omega
        by_cases hbad : X79 s i
        · let p : Fin (k + 1) := ⟨i.val - 1, by omega⟩
          have hp : X56 s p := signSeqDoor_prev_of_bad hi hbad hi0v
          have hp_mem : p ∈ X29 s := by simpa [X29] using hp
          have hp_ne : p ≠ i := by
            intro hpi
            have hv := congrArg Fin.val hpi
            dsimp [p] at hv
            omega
          have htwo : 1 < (X29 s).card :=
            Finset.one_lt_card.mpr ⟨p, hp_mem, i, hi_mem, hp_ne⟩
          omega
        · let q : Fin (k + 1) := ⟨i.val + 1, by omega⟩
          have hq : X56 s q := signSeqDoor_next_of_not_bad hi hbad hikv
          have hq_mem : q ∈ X29 s := by simpa [X29] using hq
          have hq_ne : q ≠ i := by
            intro hqi
            have hv := congrArg Fin.val hqi
            dsimp [q] at hv
            omega
          have htwo : 1 < (X29 s).card :=
            Finset.one_lt_card.mpr ⟨q, hq_mem, i, hi_mem, hq_ne⟩
          omega
      rcases hend with hi0 | hilast
      · right
        intro j
        subst i
        by_cases hj0 : j = 0
        · subst j
          by_contra hnot
          let q : Fin (k + 1) := ⟨1, by omega⟩
          have hnext : X56 s q := by
            have hkpos : 0 < k := by omega
            have hzero : (0 : Fin (k + 1)).val < k := by simpa using hkpos
            exact signSeqDoor_next_of_not_bad hi
              (by
                intro hb
                exact hnot hb) hzero
          have hnext_mem : q ∈ X29 s := by
            simpa [X29] using hnext
          have hne : q ≠ 0 := by
            intro h
            have hv := congrArg Fin.val h
            dsimp [q] at hv
            omega
          have htwo : 1 < (X29 s).card :=
            Finset.one_lt_card.mpr ⟨q, hnext_mem, 0, hi_mem, hne⟩
          omega
        · have hlt : (0 : Fin (k + 1)) < j := Fin.pos_iff_ne_zero.mpr hj0
          exact hi.2 j hlt
      · left
        intro j
        subst i
        by_cases hjlast : j = Fin.last k
        · subst j
          by_contra hnot
          let p : Fin (k + 1) := ⟨k - 1, by omega⟩
          have hprev : X56 s p := by
            exact signSeqDoor_prev_of_bad hi
              ((signSeq_bad_iff_not_altPos s (Fin.last k)).mpr hnot)
              (by simp [Fin.last]; omega)
          have hprev_mem : p ∈ X29 s := by
            simpa [X29] using hprev
          have hne : p ≠ Fin.last k := by
            intro h
            have hv := congrArg Fin.val h
            dsimp [p] at hv
            change k - 1 = k at hv
            omega
          have htwo : 1 < (X29 s).card :=
            Finset.one_lt_card.mpr ⟨p, hprev_mem, Fin.last k, hi_mem, hne⟩
          omega
        · have hlt : j < Fin.last k := Fin.lt_last_iff_ne_last.mpr hjlast
          exact hi.1 j hlt
  · intro h
    rcases h with hpos | hneg
    · rw [signSeqDoorSet_eq_singleton_last_of_altPos hpos]
      simp
    · rw [signSeqDoorSet_eq_singleton_zero_of_altNeg hneg]
      simp

noncomputable def X23 {k m : ℕ} (L : Fin k → X2 m) :
    Finset (X2 m) :=
  Finset.univ.image L

def X21 {k m : ℕ} (L : Fin k → X2 m) : Prop :=
  ∃ idx : Fin k → Fin m, StrictMono idx ∧ X23 L = X6 idx

def X39 {k m : ℕ} (L : Fin k → X2 m) : Prop :=
  ∃ idx : Fin k → Fin m, StrictMono idx ∧ X23 L = X53 idx

noncomputable instance isAltPosLabelSeq_decidable {k m : ℕ}
    (L : Fin k → X2 m) : Decidable (X21 L) := by
  classical
  unfold X21
  infer_instance

noncomputable instance isAltNegLabelSeq_decidable {k m : ℕ}
    (L : Fin k → X2 m) : Decidable (X39 L) := by
  classical
  unfold X39
  infer_instance

theorem sortedLabelSeq_isAltPos_iff_signSeqAltPos {k m : ℕ}
    {idx : Fin k → Fin m} (hidx : StrictMono idx)
    {sgn : Fin k → Bool} {L : Fin k → X2 m}
    (hL : ∀ a : Fin k, L a = { positive := sgn a, index := idx a }) :
    X21 L ↔ signSeqAltPos sgn := by
  classical
  constructor
  · rintro ⟨eta, heta, hset⟩
    have hrange : Set.range idx = Set.range eta := by
      ext x
      constructor
      · rintro ⟨a, rfl⟩
        have hmem : L a ∈ X6 eta := by
          rw [← hset]
          simp [X23]
        rcases Finset.mem_image.mp hmem with ⟨b, _hb, hb⟩
        exact ⟨b, by
          have hidxeq := congrArg X2.index hb
          simpa [hL a, X8] using hidxeq⟩
      · rintro ⟨b, rfl⟩
        have hmem : X8 eta b ∈ X23 L := by
          rw [hset]
          simp [X6]
        rcases Finset.mem_image.mp hmem with ⟨a, _ha, ha⟩
        exact ⟨a, by
          have hidxeq := congrArg X2.index ha
          simpa [hL a, X8] using hidxeq⟩
    have heta_eq : idx = eta := (StrictMono.range_inj hidx heta).mp hrange
    subst eta
    intro a
    have hmem : L a ∈ X6 idx := by
      rw [← hset]
      simp [X23]
    rcases Finset.mem_image.mp hmem with ⟨b, _hb, hb⟩
    have hba : b = a := by
      apply hidx.injective
      have hidxeq := congrArg X2.index hb
      simpa [hL a, X8] using hidxeq
    have hpos := congrArg X2.positive hb
    subst b
    simpa [hL a, X8] using hpos.symm
  · intro hsgn
    refine ⟨idx, hidx, ?_⟩
    ext x
    constructor
    · intro hx
      rcases Finset.mem_image.mp hx with ⟨a, _ha, ha⟩
      refine Finset.mem_image.mpr ⟨a, Finset.mem_univ a, ?_⟩
      rw [← ha, hL a]
      apply X2.ext
      · simp [X8, hsgn a]
      · simp [X8]
    · intro hx
      rcases Finset.mem_image.mp hx with ⟨a, _ha, ha⟩
      refine Finset.mem_image.mpr ⟨a, Finset.mem_univ a, ?_⟩
      rw [← ha, hL a]
      apply X2.ext
      · simp [X8, hsgn a]
      · simp [X8]

theorem sortedLabelSeq_isAltNeg_iff_signSeqAltNeg {k m : ℕ}
    {idx : Fin k → Fin m} (hidx : StrictMono idx)
    {sgn : Fin k → Bool} {L : Fin k → X2 m}
    (hL : ∀ a : Fin k, L a = { positive := sgn a, index := idx a }) :
    X39 L ↔ X85 sgn := by
  classical
  constructor
  · rintro ⟨eta, heta, hset⟩
    have hrange : Set.range idx = Set.range eta := by
      ext x
      constructor
      · rintro ⟨a, rfl⟩
        have hmem : L a ∈ X53 eta := by
          rw [← hset]
          simp [X23]
        rcases Finset.mem_image.mp hmem with ⟨b, _hb, hb⟩
        exact ⟨b, by
          have hidxeq := congrArg X2.index hb
          simpa [hL a, X8, X2.neg] using hidxeq⟩
      · rintro ⟨b, rfl⟩
        have hmem : (X8 eta b).neg ∈ X23 L := by
          rw [hset]
          simp [X53]
        rcases Finset.mem_image.mp hmem with ⟨a, _ha, ha⟩
        exact ⟨a, by
          have hidxeq := congrArg X2.index ha
          simpa [hL a, X8, X2.neg] using hidxeq⟩
    have heta_eq : idx = eta := (StrictMono.range_inj hidx heta).mp hrange
    subst eta
    intro a
    have hmem : L a ∈ X53 idx := by
      rw [← hset]
      simp [X23]
    rcases Finset.mem_image.mp hmem with ⟨b, _hb, hb⟩
    have hba : b = a := by
      apply hidx.injective
      have hidxeq := congrArg X2.index hb
      simpa [hL a, X8, X2.neg] using hidxeq
    have hpos := congrArg X2.positive hb
    subst b
    simpa [hL a, X8, X2.neg] using hpos.symm
  · intro hsgn
    refine ⟨idx, hidx, ?_⟩
    ext x
    constructor
    · intro hx
      rcases Finset.mem_image.mp hx with ⟨a, _ha, ha⟩
      refine Finset.mem_image.mpr ⟨a, Finset.mem_univ a, ?_⟩
      rw [← ha, hL a]
      apply X2.ext
      · simp [X8, X2.neg, hsgn a]
      · simp [X8, X2.neg]
    · intro hx
      rcases Finset.mem_image.mp hx with ⟨a, _ha, ha⟩
      refine Finset.mem_image.mpr ⟨a, Finset.mem_univ a, ?_⟩
      rw [← ha, hL a]
      apply X2.ext
      · simp [X8, X2.neg, hsgn a]
      · simp [X8, X2.neg]

noncomputable def X12 {k m : ℕ}
    (L : Fin (k + 1) → X2 m) : Finset (Fin (k + 1)) := by
  classical
  exact Finset.univ.filter fun j => X21 (fun a : Fin k => L (j.succAbove a))

theorem sortedLabelSeq_deletion_iff_signSeqDoor {k m : ℕ}
    {idx : Fin (k + 1) → Fin m} (hidx : StrictMono idx)
    {sgn : Fin (k + 1) → Bool} {L : Fin (k + 1) → X2 m}
    (hL : ∀ a : Fin (k + 1), L a = { positive := sgn a, index := idx a })
    (j : Fin (k + 1)) :
    X21 (fun a : Fin k => L (j.succAbove a)) ↔ X56 sgn j := by
  have hidx_del : StrictMono fun a : Fin k => idx (j.succAbove a) :=
    hidx.comp (Fin.strictMono_succAbove j)
  have hL_del :
      ∀ a : Fin k,
        (fun a : Fin k => L (j.succAbove a)) a =
          { positive := (fun a : Fin k => sgn (j.succAbove a)) a,
            index := (fun a : Fin k => idx (j.succAbove a)) a } := by
    intro a
    exact hL (j.succAbove a)
  exact (sortedLabelSeq_isAltPos_iff_signSeqAltPos hidx_del hL_del).trans
    (signSeqDoor_iff_remove_altPos sgn j).symm

theorem sortedLabelSeq_deletionParity {k m : ℕ}
    {idx : Fin (k + 1) → Fin m} (hidx : StrictMono idx)
    {sgn : Fin (k + 1) → Bool} {L : Fin (k + 1) → X2 m}
    (hL : ∀ a : Fin (k + 1), L a = { positive := sgn a, index := idx a }) :
    Odd (X12 L).card ↔
      X21 L ∨ X39 L := by
  classical
  have hset : X12 L = X29 sgn := by
    ext j
    simp [X12, X29,
      sortedLabelSeq_deletion_iff_signSeqDoor hidx hL j]
  rw [hset, signSeqDeletionParity]
  constructor
  · intro h
    rcases h with hpos | hneg
    · left
      exact (sortedLabelSeq_isAltPos_iff_signSeqAltPos hidx hL).mpr hpos
    · right
      exact (sortedLabelSeq_isAltNeg_iff_signSeqAltNeg hidx hL).mpr hneg
  · intro h
    rcases h with hpos | hneg
    · left
      exact (sortedLabelSeq_isAltPos_iff_signSeqAltPos hidx hL).mp hpos
    · right
      exact (sortedLabelSeq_isAltNeg_iff_signSeqAltNeg hidx hL).mp hneg

theorem IsAltPos_iff_labelSeq {k m n : ℕ}
    {label : X1 n → X2 m}
    {sigma : Fin k → X1 n} :
    X63 label sigma ↔ X21 (fun a : Fin k => label (sigma a)) := by
  rfl

theorem IsAltNeg_iff_labelSeq {k m n : ℕ}
    {label : X1 n → X2 m}
    {sigma : Fin k → X1 n} :
    X86 label sigma ↔ X39 (fun a : Fin k => label (sigma a)) := by
  rfl

noncomputable def X73 {k m n : ℕ}
    (label : X1 n → X2 m)
    (sigma : Fin (k + 1) → X1 n) : Finset (Fin (k + 1)) := by
  classical
  exact Finset.univ.filter fun j => X63 label (fun a : Fin k => sigma (j.succAbove a))

theorem simplexAltPosDeletionSet_eq_labelSeqAltPosDeletionSet {k m n : ℕ}
    (label : X1 n → X2 m)
    (sigma : Fin (k + 1) → X1 n) :
    X73 label sigma =
      X12 (fun a : Fin (k + 1) => label (sigma a)) := by
  classical
  ext j
  simp [X73, X12, IsAltPos_iff_labelSeq]

theorem labelSeqSet_comp_perm {k m : ℕ} (L : Fin k → X2 m)
    (e : Equiv.Perm (Fin k)) :
    X23 (fun a : Fin k => L (e a)) = X23 L := by
  classical
  ext x
  constructor
  · intro hx
    rcases Finset.mem_image.mp hx with ⟨a, _ha, ha⟩
    exact Finset.mem_image.mpr ⟨e a, Finset.mem_univ _, ha⟩
  · intro hx
    rcases Finset.mem_image.mp hx with ⟨a, _ha, ha⟩
    exact Finset.mem_image.mpr ⟨e.symm a, Finset.mem_univ _, by simpa using ha⟩

theorem IsAltPosLabelSeq_comp_perm {k m : ℕ} (L : Fin k → X2 m)
    (e : Equiv.Perm (Fin k)) :
    X21 (fun a : Fin k => L (e a)) ↔ X21 L := by
  unfold X21
  rw [labelSeqSet_comp_perm L e]

theorem IsAltNegLabelSeq_comp_perm {k m : ℕ} (L : Fin k → X2 m)
    (e : Equiv.Perm (Fin k)) :
    X39 (fun a : Fin k => L (e a)) ↔ X39 L := by
  unfold X39
  rw [labelSeqSet_comp_perm L e]

theorem labelSeqSet_delete_comp_perm_eq {k m : ℕ}
    (L : Fin (k + 1) → X2 m) (e : Equiv.Perm (Fin (k + 1)))
    (j : Fin (k + 1)) :
    X23 (fun a : Fin k => L (e (j.succAbove a))) =
      X23 (fun a : Fin k => L ((e j).succAbove a)) := by
  classical
  ext x
  constructor
  · intro hx
    rcases Finset.mem_image.mp hx with ⟨a, _ha, ha⟩
    have hne : e (j.succAbove a) ≠ e j :=
      e.injective.ne (Fin.succAbove_ne j a)
    rcases Fin.exists_succAbove_eq hne with ⟨b, hb⟩
    exact Finset.mem_image.mpr ⟨b, Finset.mem_univ _, by simpa [← hb] using ha⟩
  · intro hx
    rcases Finset.mem_image.mp hx with ⟨b, _hb, hb⟩
    let y : Fin (k + 1) := (e j).succAbove b
    have hne_pre : e.symm y ≠ j := by
      intro hy
      have hy' : y = e j := by
        calc
          y = e (e.symm y) := by simp [y]
          _ = e j := by rw [hy]
      exact Fin.succAbove_ne (e j) b (by simpa [y] using hy')
    rcases Fin.exists_succAbove_eq hne_pre with ⟨a, ha⟩
    have hey : e (j.succAbove a) = y := by
      rw [ha]
      simp [y]
    exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, by simpa [y, ← hey] using hb⟩

theorem IsAltPosLabelSeq_delete_comp_perm_iff {k m : ℕ}
    (L : Fin (k + 1) → X2 m) (e : Equiv.Perm (Fin (k + 1)))
    (j : Fin (k + 1)) :
    X21 (fun a : Fin k => L (e (j.succAbove a))) ↔
      X21 (fun a : Fin k => L ((e j).succAbove a)) := by
  unfold X21
  rw [labelSeqSet_delete_comp_perm_eq L e j]

theorem labelSeqAltPosDeletionSet_comp_perm_card {k m : ℕ}
    (L : Fin (k + 1) → X2 m) (e : Equiv.Perm (Fin (k + 1))) :
    (X12 (fun a : Fin (k + 1) => L (e a))).card =
      (X12 L).card := by
  classical
  have hmap :
      (X12 (fun a : Fin (k + 1) => L (e a))).map e.toEmbedding =
        X12 L := by
    ext j
    constructor
    · intro hj
      rcases Finset.mem_map.mp hj with ⟨i, hi, hij⟩
      subst j
      have hi' : X21 (fun a : Fin k => L (e (i.succAbove a))) := by
        simpa [X12] using hi
      have hiff := IsAltPosLabelSeq_delete_comp_perm_iff L e i
      simpa [X12] using hiff.mp hi'
    · intro hj
      have hj' : X21 (fun a : Fin k => L (j.succAbove a)) := by
        simpa [X12] using hj
      let i : Fin (k + 1) := e.symm j
      have hiff := IsAltPosLabelSeq_delete_comp_perm_iff L e i
      have hi' : X21 (fun a : Fin k => L (e (i.succAbove a))) := by
        apply hiff.mpr
        simpa [i] using hj'
      refine Finset.mem_map.mpr ⟨i, ?_, by simp [i]⟩
      simpa [X12] using hi'
  calc
    (X12 (fun a : Fin (k + 1) => L (e a))).card =
        ((X12 (fun a : Fin (k + 1) => L (e a))).map e.toEmbedding).card := by
          rw [Finset.card_map]
    _ = (X12 L).card := by rw [hmap]

theorem permutedSortedLabelSeq_deletionParity {k m : ℕ}
    (L : Fin (k + 1) → X2 m) (e : Equiv.Perm (Fin (k + 1)))
    {idx : Fin (k + 1) → Fin m} (hidx : StrictMono idx)
    {sgn : Fin (k + 1) → Bool}
    (hLsort :
      ∀ a : Fin (k + 1), L (e a) = { positive := sgn a, index := idx a }) :
    Odd (X12 L).card ↔
      X21 L ∨ X39 L := by
  have hsorted :=
    sortedLabelSeq_deletionParity (idx := idx) hidx
      (sgn := sgn) (L := fun a : Fin (k + 1) => L (e a)) hLsort
  rw [labelSeqAltPosDeletionSet_comp_perm_card L e] at hsorted
  exact hsorted.trans
    (or_congr (IsAltPosLabelSeq_comp_perm L e) (IsAltNegLabelSeq_comp_perm L e))

def X77 {k m : ℕ} (L : Fin k → X2 m) : Prop :=
  ∀ i j : Fin k, L i ≠ (L j).neg

theorem signedLabel_eq_or_eq_neg_of_index_eq {m : ℕ} (A B : X2 m)
    (hidx : A.index = B.index) : A = B ∨ A = B.neg := by
  cases A with
  | mk apos aidx =>
      cases B with
      | mk bpos bidx =>
          dsimp at hidx
          subst aidx
          cases apos <;> cases bpos <;>
            simp [X2.neg]

theorem labelSeq_index_injective_of_injective_of_noOpposite {k m : ℕ}
    {L : Fin k → X2 m} (hinj : Function.Injective L)
    (hno : X77 L) :
    Function.Injective fun i : Fin k => (L i).index := by
  intro i j hidx
  rcases signedLabel_eq_or_eq_neg_of_index_eq (L i) (L j) hidx with h | h
  · exact hinj h
  · exact False.elim (hno i j h)

theorem labelSeq_deletionParity_of_injective_of_noOpposite {k m : ℕ}
    {L : Fin (k + 1) → X2 m} (hinj : Function.Injective L)
    (hno : X77 L) :
    Odd (X12 L).card ↔
      X21 L ∨ X39 L := by
  classical
  let idxOf : Fin (k + 1) → Fin m := fun a => (L a).index
  let e : Equiv.Perm (Fin (k + 1)) := Tuple.sort idxOf
  let idx : Fin (k + 1) → Fin m := fun a => idxOf (e a)
  let sgn : Fin (k + 1) → Bool := fun a => (L (e a)).positive
  have hidxOf : Function.Injective idxOf :=
    labelSeq_index_injective_of_injective_of_noOpposite
      (L := L) hinj hno
  have hidx_inj : Function.Injective idx := by
    intro a b hab
    apply e.injective
    exact hidxOf hab
  have hidx_mono : Monotone idx := by
    exact Tuple.monotone_sort idxOf
  have hidx : StrictMono idx :=
    hidx_mono.strictMono_of_injective hidx_inj
  have hLsort :
      ∀ a : Fin (k + 1), L (e a) = { positive := sgn a, index := idx a } := by
    intro a
    apply X2.ext <;> rfl
  exact permutedSortedLabelSeq_deletionParity
    (L := L) e (idx := idx) hidx (sgn := sgn) hLsort

def KyFanParityStatement (r m : ℕ) : Prop :=
  1 ≤ r →
    r ≤ m →
      ∀ label : X1 r → X2 m,
        (∀ X, label X.X11 = (label X).neg) →
          X20 label →
            Odd (X16 label).card

theorem alternatingPrefixLabelChains_card_one_any {m : ℕ}
    (label : X1 1 → X2 m) :
    (alternatingPrefixLabelChains label).card = 2 := by
  classical
  have huniv : alternatingPrefixLabelChains label = (Finset.univ : Finset (X0 1)) := by
    ext P
    change (P ∈ (X16 label ∪ X50 label)) ↔ _
    rw [Finset.mem_union]
    change (P ∈ Finset.univ.filter (X32 label) ∨
      P ∈ Finset.univ.filter (X58 label)) ↔ P ∈ Finset.univ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro _
      trivial
    · intro _
      have hstrict : StrictMono fun i : Fin 1 => (label (P.X3 i)).index := by
        intro a b hab
        fin_cases a
        fin_cases b
        omega
      cases h : (label (P.X3 0)).positive
      · right
        refine ⟨hstrict, ?_⟩
        intro i
        fin_cases i
        simp [h]
      · left
        refine ⟨hstrict, ?_⟩
        intro i
        fin_cases i
        simp [h]
  rw [huniv]
  calc
    (Finset.univ : Finset (X0 1)).card =
        Fintype.card (X0 1) := by
      simp
    _ = Fintype.card (Equiv.Perm (Fin 1) × (Fin 1 → Bool)) :=
      Fintype.card_congr (signedPermutationEquiv 1)
    _ = 2 := by simp

theorem kyFanParityStatement_one {m : ℕ} (_hm : 1 ≤ m) :
    KyFanParityStatement 1 m := by
  intro _hr _hm label hantipodal _hno
  have halt := alternatingPrefixLabelChains_card_one_any label
  have htwice := alternatingPrefixLabelChains_card (n := 1) (m := m) (by omega) label hantipodal
  rw [halt] at htwice
  have hpos : (X16 label).card = 1 := by
    omega
  rw [hpos]
  exact odd_one

def X7 {d : ℕ}
    (sigmaLabel : Fin (d + 1) → X2 d) (j : Fin (d + 1)) : Prop :=
  ∀ a : Fin d, ∃ t : Fin (d + 1), t ≠ j ∧ sigmaLabel t = X30 a

noncomputable def X46 {d : ℕ}
    (sigmaLabel : Fin (d + 1) → X2 d) : Finset (Fin (d + 1)) :=
  by
    classical
    exact Finset.univ.filter fun j => X7 sigmaLabel j

def X24 {r m : ℕ} (idx : Fin r → Fin m)
    (sigmaLabel : Fin (r + 1) → X2 m) (j : Fin (r + 1)) : Prop :=
  ∀ a : Fin r, ∃ t : Fin (r + 1), t ≠ j ∧
    sigmaLabel t = X8 idx a

noncomputable def X75 {r m : ℕ} (idx : Fin r → Fin m)
    (sigmaLabel : Fin (r + 1) → X2 m) : Finset (Fin (r + 1)) :=
  by
    classical
    exact Finset.univ.filter fun j => X24 idx sigmaLabel j

theorem sigmaDeletionHasAlternatingLabelSetOf_duplicate_of_door {r m : ℕ}
    {idx : Fin r → Fin m} (hidx : Function.Injective idx)
    {sigmaLabel : Fin (r + 1) → X2 m} {extra t : Fin (r + 1)} {k : Fin r}
    (hdoor : X24 idx sigmaLabel extra)
    (hextra : sigmaLabel extra = X8 idx k)
    (htne : t ≠ extra)
    (htlabel : sigmaLabel t = X8 idx k) :
    X24 idx sigmaLabel t := by
  intro a
  by_cases hak : a = k
  · subst a
    exact ⟨extra, by simpa [ne_eq, eq_comm] using htne, hextra⟩
  · rcases hdoor a with ⟨u, hune, hulabel⟩
    refine ⟨u, ?_, hulabel⟩
    intro hut
    subst u
    have hka : k = a := by
      apply (alternatingLabelOf_inj hidx).mp
      exact htlabel.symm.trans hulabel
    exact hak hka.symm

theorem sigmaDeletionHasAlternatingLabelSetOf_retained_image_eq {r m : ℕ}
    {idx : Fin r → Fin m} (hidx : Function.Injective idx)
    {sigmaLabel : Fin (r + 1) → X2 m} {extra : Fin (r + 1)}
    (hdoor : X24 idx sigmaLabel extra) :
    ((Finset.univ.erase extra).image sigmaLabel) = X6 idx := by
  classical
  let retained : Finset (Fin (r + 1)) := Finset.univ.erase extra
  have hA_subset :
      X6 idx ⊆ retained.image sigmaLabel := by
    intro L hL
    rcases (by simpa [X6] using hL) with ⟨a, ha⟩
    rcases hdoor a with ⟨t, htne, htlabel⟩
    exact Finset.mem_image.mpr ⟨t, by simp [retained, htne], htlabel.trans ha⟩
  have hcard_le :
      (retained.image sigmaLabel).card ≤ (X6 idx).card := by
    have himage_le : (retained.image sigmaLabel).card ≤ retained.card :=
      Finset.card_image_le
    have hretained : retained.card = r := by
      simp [retained]
    simpa [alternatingLabelSetOf_card hidx, hretained] using himage_le
  have hEq : X6 idx = retained.image sigmaLabel :=
    Finset.eq_of_subset_of_card_le hA_subset hcard_le
  exact hEq.symm

theorem sigmaDeletionHasAlternatingLabelSetOf_retained_injOn {r m : ℕ}
    {idx : Fin r → Fin m} (hidx : Function.Injective idx)
    {sigmaLabel : Fin (r + 1) → X2 m} {extra : Fin (r + 1)}
    (hdoor : X24 idx sigmaLabel extra) :
    Set.InjOn sigmaLabel (Finset.univ.erase extra) := by
  classical
  let retained : Finset (Fin (r + 1)) := Finset.univ.erase extra
  have himage := sigmaDeletionHasAlternatingLabelSetOf_retained_image_eq
    (idx := idx) hidx (sigmaLabel := sigmaLabel) (extra := extra) hdoor
  have hcard :
      (retained.image sigmaLabel).card = retained.card := by
    rw [himage, alternatingLabelSetOf_card hidx]
    simp [retained]
  exact (Finset.card_image_iff).mp hcard

theorem sigmaDoorSetOf_card_duplicate_of_door {r m : ℕ}
    {idx : Fin r → Fin m} (hidx : Function.Injective idx)
    {sigmaLabel : Fin (r + 1) → X2 m} {extra : Fin (r + 1)} {k : Fin r}
    (hdoorExtra : X24 idx sigmaLabel extra)
    (hextra : sigmaLabel extra = X8 idx k) :
    (X75 idx sigmaLabel).card = 2 := by
  classical
  rcases hdoorExtra k with ⟨t, htne, htlabel⟩
  have htDoor : X24 idx sigmaLabel t :=
    sigmaDeletionHasAlternatingLabelSetOf_duplicate_of_door
      (idx := idx) hidx (extra := extra) (t := t) (k := k)
      hdoorExtra hextra htne htlabel
  have hinj :=
    sigmaDeletionHasAlternatingLabelSetOf_retained_injOn
      (idx := idx) hidx (sigmaLabel := sigmaLabel) (extra := extra) hdoorExtra
  have himage :=
    sigmaDeletionHasAlternatingLabelSetOf_retained_image_eq
      (idx := idx) hidx (sigmaLabel := sigmaLabel) (extra := extra) hdoorExtra
  have hmem_imp :
      ∀ j, j ∈ X75 idx sigmaLabel → j = extra ∨ j = t := by
    intro j hj
    have hdoorj : X24 idx sigmaLabel j := by
      simpa [X75] using hj
    by_cases hjextra : j = extra
    · exact Or.inl hjextra
    · right
      have hjret : j ∈ (Finset.univ.erase extra : Finset (Fin (r + 1))) := by
        simp [hjextra]
      have hjimage : sigmaLabel j ∈ (Finset.univ.erase extra).image sigmaLabel :=
        Finset.mem_image.mpr ⟨j, hjret, rfl⟩
      rw [himage] at hjimage
      rcases (by simpa [X6] using hjimage) with ⟨b, hjlabel⟩
      by_cases hbk : b = k
      · subst b
        exact hinj hjret (by simp [htne]) (hjlabel.symm.trans htlabel.symm)
      · rcases hdoorj b with ⟨u, hune, hulabel⟩
        have huneExtra : u ≠ extra := by
          intro hue
          subst u
          have hkb : k = b := (alternatingLabelOf_inj hidx).mp
            (hextra.symm.trans hulabel)
          exact hbk hkb.symm
        have huret : u ∈ (Finset.univ.erase extra : Finset (Fin (r + 1))) := by
          simp [huneExtra]
        have huj : u = j :=
          hinj huret hjret (hulabel.trans hjlabel)
        exact False.elim (hune huj)
  have hset : X75 idx sigmaLabel = {extra, t} := by
    ext j
    constructor
    · intro hj
      rcases hmem_imp j hj with rfl | rfl <;> simp
    · intro hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · simpa [X75] using hdoorExtra
      · simpa [X75] using htDoor
  rw [hset]
  exact Finset.card_pair htne.symm

theorem labelSeqSet_delete_eq_erase_image {k m : ℕ}
    (L : Fin (k + 1) → X2 m) (j : Fin (k + 1)) :
    X23 (fun a : Fin k => L (j.succAbove a)) =
      (Finset.univ.erase j).image L := by
  classical
  ext x
  constructor
  · intro hx
    rcases Finset.mem_image.mp hx with ⟨a, _ha, ha⟩
    exact Finset.mem_image.mpr
      ⟨j.succAbove a, by simp [Fin.succAbove_ne], ha⟩
  · intro hx
    rcases Finset.mem_image.mp hx with ⟨t, ht, htlabel⟩
    have htne : t ≠ j := by
      simpa using ht
    rcases Fin.exists_succAbove_eq htne with ⟨a, ha⟩
    exact Finset.mem_image.mpr
      ⟨a, Finset.mem_univ _, by simpa [← ha] using htlabel⟩

theorem SigmaDeletionHasAlternatingLabelSetOf_iff_subset_erase_image {r m : ℕ}
    {idx : Fin r → Fin m} {sigmaLabel : Fin (r + 1) → X2 m}
    {j : Fin (r + 1)} :
    X24 idx sigmaLabel j ↔
      X6 idx ⊆ (Finset.univ.erase j).image sigmaLabel := by
  classical
  constructor
  · intro hdoor x hx
    rcases (by simpa [X6] using hx) with ⟨a, ha⟩
    rcases hdoor a with ⟨t, htne, htlabel⟩
    exact Finset.mem_image.mpr
      ⟨t, by simp [htne], htlabel.trans ha⟩
  · intro hsub a
    have hmem : X8 idx a ∈ X6 idx := by
      simp [X6]
    have himage := hsub hmem
    rcases Finset.mem_image.mp himage with ⟨t, ht, htlabel⟩
    have htne : t ≠ j := by
      simpa using ht
    exact ⟨t, htne, htlabel⟩

theorem X21.injective {k m : ℕ}
    {L : Fin k → X2 m} (h : X21 L) :
    Function.Injective L := by
  classical
  rcases h with ⟨idx, hidx, hset⟩
  have hcard : (X23 L).card = k := by
    rw [hset, alternatingLabelSetOf_card hidx.injective]
  have hcard_image :
      (Finset.univ.image L).card =
        (Finset.univ : Finset (Fin k)).card := by
    simpa [X23] using hcard
  have hinjOn : Set.InjOn L (Finset.univ : Finset (Fin k)) :=
    (Finset.card_image_iff).mp hcard_image
  intro a b hab
  exact hinjOn (by simp) (by simp) hab

theorem X39.injective {k m : ℕ}
    {L : Fin k → X2 m} (h : X39 L) :
    Function.Injective L := by
  classical
  rcases h with ⟨idx, hidx, hset⟩
  have hcard : (X23 L).card = k := by
    rw [hset, alternatingNegLabelSetOf_card hidx.injective]
  have hcard_image :
      (Finset.univ.image L).card =
        (Finset.univ : Finset (Fin k)).card := by
    simpa [X23] using hcard
  have hinjOn : Set.InjOn L (Finset.univ : Finset (Fin k)) :=
    (Finset.card_image_iff).mp hcard_image
  intro a b hab
  exact hinjOn (by simp) (by simp) hab

theorem IsAltPosLabelSeq_delete_iff_sigmaDeletionOf_of_original_alt {k m : ℕ}
    {idx : Fin k → Fin m} (hidx : StrictMono idx)
    {L : Fin (k + 1) → X2 m}
    (horig : X23 L = X6 idx)
    (j : Fin (k + 1)) :
    X21 (fun a : Fin k => L (j.succAbove a)) ↔
      X24 idx L j := by
  classical
  constructor
  · intro hdel
    rcases hdel with ⟨eta, heta, hdelSet⟩
    let retained : Finset (Fin (k + 1)) := Finset.univ.erase j
    have hret_eq_del :
        X23 (fun a : Fin k => L (j.succAbove a)) =
          retained.image L := by
      simpa [retained] using labelSeqSet_delete_eq_erase_image L j
    have hret_subset :
        retained.image L ⊆ X6 idx := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨t, _ht, htlabel⟩
      have hxorig : x ∈ X23 L := by
        rw [← htlabel]
        simp [X23]
      simpa [horig] using hxorig
    have hret_card : (retained.image L).card = k := by
      rw [← hret_eq_del, hdelSet, alternatingLabelSetOf_card heta.injective]
    have halt_card : (X6 idx).card = k :=
      alternatingLabelSetOf_card hidx.injective
    have hret_eq_alt : retained.image L = X6 idx := by
      apply Finset.eq_of_subset_of_card_le hret_subset
      rw [hret_card, halt_card]
    exact SigmaDeletionHasAlternatingLabelSetOf_iff_subset_erase_image.mpr
      (by simpa [retained, hret_eq_alt])
  · intro hdoor
    refine ⟨idx, hidx, ?_⟩
    have himage :=
      sigmaDeletionHasAlternatingLabelSetOf_retained_image_eq
        (idx := idx) hidx.injective (sigmaLabel := L) (extra := j) hdoor
    rw [labelSeqSet_delete_eq_erase_image, himage]

theorem labelSeq_deletionParity_of_not_injective_of_noOpposite {k m : ℕ}
    {L : Fin (k + 1) → X2 m} (hnot : ¬ Function.Injective L)
    (_hno : X77 L) :
    Even (X12 L).card ∧
      ¬ X21 L ∧ ¬ X39 L := by
  classical
  have hnotAltPos : ¬ X21 L := by
    intro h
    exact hnot h.injective
  have hnotAltNeg : ¬ X39 L := by
    intro h
    exact hnot h.injective
  have heven : Even (X12 L).card := by
    by_cases hnonempty : (X12 L).Nonempty
    · rcases hnonempty with ⟨j0, hj0⟩
      have hdel0 :
          X21 (fun a : Fin k => L (j0.succAbove a)) := by
        simpa [X12] using hj0
      rcases hdel0 with ⟨idx, hidx, hdelSet⟩
      let retained : Finset (Fin (k + 1)) := Finset.univ.erase j0
      have hret_eq_del :
          X23 (fun a : Fin k => L (j0.succAbove a)) =
            retained.image L := by
        simpa [retained] using labelSeqSet_delete_eq_erase_image L j0
      have hret_eq_alt : retained.image L = X6 idx := by
        rw [← hret_eq_del, hdelSet]
      have hret_subset_orig : retained.image L ⊆ X23 L := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨t, _ht, htlabel⟩
        rw [← htlabel]
        simp [X23]
      have hcard_orig_le : (X23 L).card ≤ k := by
        have himage_le :
            (X23 L).card ≤ k + 1 := by
          simpa [X23] using
            (Finset.card_image_le :
              (Finset.univ.image L).card ≤
                (Finset.univ : Finset (Fin (k + 1))).card)
        have hneq : (X23 L).card ≠ k + 1 := by
          intro hcard
          have hcard_image :
              (Finset.univ.image L).card =
                (Finset.univ : Finset (Fin (k + 1))).card := by
            simpa [X23] using hcard
          have hinjOn : Set.InjOn L (Finset.univ : Finset (Fin (k + 1))) :=
            (Finset.card_image_iff).mp hcard_image
          exact hnot (by
            intro a b hab
            exact hinjOn (by simp) (by simp) hab)
        omega
      have hcard_ret : (retained.image L).card = k := by
        rw [hret_eq_alt, alternatingLabelSetOf_card hidx.injective]
      have hcard_orig_ge : k ≤ (X23 L).card := by
        have hle : (retained.image L).card ≤ (X23 L).card :=
          Finset.card_le_card hret_subset_orig
        omega
      have hcard_orig : (X23 L).card = k := by
        omega
      have hret_eq_orig : retained.image L = X23 L := by
        apply Finset.eq_of_subset_of_card_le hret_subset_orig
        rw [hcard_orig, hcard_ret]
      have horig : X23 L = X6 idx := by
        rw [← hret_eq_orig, hret_eq_alt]
      have hdoor0 : X24 idx L j0 := by
        exact (IsAltPosLabelSeq_delete_iff_sigmaDeletionOf_of_original_alt
          (idx := idx) hidx (L := L) horig j0).mp
          ⟨idx, hidx, hdelSet⟩
      have hextra_mem : L j0 ∈ X6 idx := by
        have hmem : L j0 ∈ X23 L := by
          simp [X23]
        simpa [horig] using hmem
      rcases (by simpa [X6] using hextra_mem) with ⟨a, ha⟩
      have hextra : L j0 = X8 idx a := ha.symm
      have hfixedCard :
          (X75 idx L).card = 2 :=
        sigmaDoorSetOf_card_duplicate_of_door
          (idx := idx) hidx.injective (sigmaLabel := L) (extra := j0)
          (k := a) hdoor0 hextra
      have hset :
          X12 L = X75 idx L := by
        ext j
        simp [X12, X75,
          IsAltPosLabelSeq_delete_iff_sigmaDeletionOf_of_original_alt
            (idx := idx) hidx (L := L) horig j]
      rw [hset, hfixedCard]
      simp
    · have hempty : X12 L = ∅ :=
        Finset.not_nonempty_iff_eq_empty.mp hnonempty
      rw [hempty]
      simp
  exact ⟨heven, hnotAltPos, hnotAltNeg⟩

theorem labelSeq_deletionParity_of_noOpposite {k m : ℕ}
    {L : Fin (k + 1) → X2 m} (hno : X77 L) :
    Odd (X12 L).card ↔
      X21 L ∨ X39 L := by
  classical
  by_cases hinj : Function.Injective L
  · exact labelSeq_deletionParity_of_injective_of_noOpposite
      (L := L) hinj hno
  · rcases labelSeq_deletionParity_of_not_injective_of_noOpposite
      (L := L) hinj hno with ⟨heven, hnotPos, hnotNeg⟩
    constructor
    · intro hodd
      rcases hodd with ⟨a, ha⟩
      rcases heven with ⟨b, hb⟩
      omega
    · intro h
      rcases h with hpos | hneg
      · exact False.elim (hnotPos hpos)
      · exact False.elim (hnotNeg hneg)

theorem simplex_deletionParity_of_noOpposite {k m n : ℕ}
    {label : X1 n → X2 m}
    {sigma : Fin (k + 1) → X1 n}
    (hno : X77 (fun a : Fin (k + 1) => label (sigma a))) :
    Odd (X73 label sigma).card ↔
      X63 label sigma ∨ X86 label sigma := by
  rw [simplexAltPosDeletionSet_eq_labelSeqAltPosDeletionSet]
  exact (labelSeq_deletionParity_of_noOpposite
    (L := fun a : Fin (k + 1) => label (sigma a)) hno).trans
    (or_congr IsAltPos_iff_labelSeq.symm IsAltNeg_iff_labelSeq.symm)

theorem finset_card_filter_cast_zmod_two {α : Type*}
    (s : Finset α) (p : α → Prop) [DecidablePred p] :
    ((s.filter p).card : ZMod 2) =
      ∑ x ∈ s, if p x then (1 : ZMod 2) else 0 := by
  rw [Finset.sum_boole]

theorem fintype_card_subtype_cast_zmod_two {α : Type*} [Fintype α]
    (p : α → Prop) [DecidablePred p] :
    (Fintype.card {x : α // p x} : ZMod 2) =
      ∑ x : α, if p x then (1 : ZMod 2) else 0 := by
  classical
  rw [← finset_card_filter_cast_zmod_two (Finset.univ : Finset α) p]
  exact congrArg (fun n : ℕ => (n : ZMod 2)) (Fintype.card_subtype p)

theorem bipartite_odd_degree_card_eq_mod_two
    {R S : Type*} [Fintype R] [Fintype S]
    (edge : R → S → Prop) [DecidableRel edge] :
    (Fintype.card {r : R // Odd (Fintype.card {s : S // edge r s})} : ZMod 2) =
      (Fintype.card {s : S // Odd (Fintype.card {r : R // edge r s})} : ZMod 2) := by
  classical
  rw [fintype_card_subtype_cast_zmod_two, fintype_card_subtype_cast_zmod_two]
  calc
    (∑ r : R, if Odd (Fintype.card {s : S // edge r s}) then (1 : ZMod 2) else 0)
        = ∑ r : R, (Fintype.card {s : S // edge r s} : ZMod 2) := by
          refine Finset.sum_congr rfl ?_
          intro r _hr
          by_cases hodd : Odd (Fintype.card {s : S // edge r s})
          · rw [if_pos hodd]
            exact hodd.natCast_zmod_two.symm
          · rw [if_neg hodd]
            have heven : Even (Fintype.card {s : S // edge r s}) :=
              Nat.not_odd_iff_even.mp hodd
            exact heven.natCast_zmod_two.symm
    _ = ∑ r : R, ∑ s : S, if edge r s then (1 : ZMod 2) else 0 := by
          refine Finset.sum_congr rfl ?_
          intro r _hr
          rw [← fintype_card_subtype_cast_zmod_two (fun s : S => edge r s)]
    _ = ∑ s : S, ∑ r : R, if edge r s then (1 : ZMod 2) else 0 := by
          rw [Finset.sum_comm]
    _ = ∑ s : S, (Fintype.card {r : R // edge r s} : ZMod 2) := by
          refine Finset.sum_congr rfl ?_
          intro s _hs
          rw [← fintype_card_subtype_cast_zmod_two (fun r : R => edge r s)]
    _ = ∑ s : S, if Odd (Fintype.card {r : R // edge r s}) then (1 : ZMod 2) else 0 := by
          refine Finset.sum_congr rfl ?_
          intro s _hs
          by_cases hodd : Odd (Fintype.card {r : R // edge r s})
          · rw [if_pos hodd]
            exact hodd.natCast_zmod_two
          · rw [if_neg hodd]
            have heven : Even (Fintype.card {r : R // edge r s}) :=
              Nat.not_odd_iff_even.mp hodd
            exact heven.natCast_zmod_two

theorem bipartite_boundary_top_parity
    {R S : Type*} [Fintype R] [Fintype S]
    (edge : R → S → Prop) [DecidableRel edge]
    (boundary : R → Prop) [DecidablePred boundary]
    (topOdd : S → Prop) [DecidablePred topOdd]
    (hr :
      ∀ r : R,
        (Odd (Fintype.card {s : S // edge r s}) ↔ boundary r))
    (hs :
      ∀ s : S,
        (Odd (Fintype.card {r : R // edge r s}) ↔ topOdd s)) :
    (Fintype.card {r : R // boundary r} : ZMod 2) =
      (Fintype.card {s : S // topOdd s} : ZMod 2) := by
  classical
  have hodd := bipartite_odd_degree_card_eq_mod_two (R := R) (S := S) edge
  have hR :
      Fintype.card {r : R // Odd (Fintype.card {s : S // edge r s})} =
        Fintype.card {r : R // boundary r} := by
    exact Fintype.card_congr
      { toFun := fun r => ⟨r.1, (hr r.1).mp r.2⟩
        invFun := fun r => ⟨r.1, (hr r.1).mpr r.2⟩
        left_inv := by intro r; cases r; rfl
        right_inv := by intro r; cases r; rfl }
  have hS :
      Fintype.card {s : S // Odd (Fintype.card {r : R // edge r s})} =
        Fintype.card {s : S // topOdd s} := by
    exact Fintype.card_congr
      { toFun := fun s => ⟨s.1, (hs s.1).mp s.2⟩
        invFun := fun s => ⟨s.1, (hs s.1).mpr s.2⟩
        left_inv := by intro s; cases s; rfl
        right_inv := by intro s; cases s; rfl }
  simpa [hR, hS] using hodd

structure X47 (R S : Type*) [Fintype R] [Fintype S] where
  edge : R → S → Prop
  edge_decidable : DecidableRel edge
  boundary : R → Prop
  boundary_decidable : DecidablePred boundary
  nonempty_R : Nonempty R
  degree_card :
    ∀ r : R,
      Fintype.card {s : S // edge r s} = if boundary r then 1 else 2

end ProofsInTheBook.Chapter39

namespace ProofsInTheBook.Chapter39.X47

instance edgeDecision {R S : Type*} [Fintype R] [Fintype S]
    (D : X47 R S) : DecidableRel D.edge := D.edge_decidable

instance boundaryDecision {R S : Type*} [Fintype R] [Fintype S]
    (D : X47 R S) : DecidablePred D.boundary := D.boundary_decidable

theorem odd_degree_iff_boundary
    {R S : Type*} [Fintype R] [Fintype S]
    (D : X47 R S) (r : R) :
    Odd (Fintype.card {s : S // D.edge r s}) ↔ D.boundary r := by
  rw [D.degree_card r]
  by_cases hb : D.boundary r <;> simp [hb]

theorem boundary_top_parity
    {R S : Type*} [Fintype R] [Fintype S]
    (D : X47 R S)
    (topOdd : S → Prop) [DecidablePred topOdd]
    (hs :
      ∀ s : S,
        (Odd (Fintype.card {r : R // D.edge r s}) ↔ topOdd s)) :
    (Fintype.card {r : R // D.boundary r} : ZMod 2) =
      (Fintype.card {s : S // topOdd s} : ZMod 2) := by
  classical
  exact bipartite_boundary_top_parity D.edge D.boundary topOdd
    (D.odd_degree_iff_boundary) hs

end ProofsInTheBook.Chapter39.X47

namespace ProofsInTheBook.Chapter39

theorem sigmaDeletionHasAlternatingLabelSet_duplicate_of_door {d : ℕ}
    {sigmaLabel : Fin (d + 1) → X2 d} {extra t : Fin (d + 1)} {k : Fin d}
    (hdoor : X7 sigmaLabel extra)
    (hextra : sigmaLabel extra = X30 k)
    (htne : t ≠ extra)
    (htlabel : sigmaLabel t = X30 k) :
    X7 sigmaLabel t := by
  intro a
  by_cases hak : a = k
  · subst a
    exact ⟨extra, by simpa [ne_eq, eq_comm] using htne, hextra⟩
  · rcases hdoor a with ⟨u, hune, hulabel⟩
    refine ⟨u, ?_, hulabel⟩
    intro hut
    subst u
    have hka : k = a := by
      apply alternatingLabel_inj.mp
      exact htlabel.symm.trans hulabel
    exact hak hka.symm

theorem sigmaDeletionHasAlternatingLabelSet_retained_image_eq {d : ℕ}
    {sigmaLabel : Fin (d + 1) → X2 d} {extra : Fin (d + 1)}
    (hdoor : X7 sigmaLabel extra) :
    ((Finset.univ.erase extra).image sigmaLabel) = X64 d := by
  classical
  let retained : Finset (Fin (d + 1)) := Finset.univ.erase extra
  have hA_subset :
      X64 d ⊆ retained.image sigmaLabel := by
    intro L hL
    rcases (by simpa [X64] using hL) with ⟨a, ha⟩
    rcases hdoor a with ⟨t, htne, htlabel⟩
    exact Finset.mem_image.mpr ⟨t, by simp [retained, htne], htlabel.trans ha⟩
  have hcard_le :
      (retained.image sigmaLabel).card ≤ (X64 d).card := by
    have himage_le : (retained.image sigmaLabel).card ≤ retained.card :=
      Finset.card_image_le
    have hretained : retained.card = d := by
      simp [retained]
    simpa [alternatingLabelSetA_card, hretained] using himage_le
  have hEq : X64 d = retained.image sigmaLabel :=
    Finset.eq_of_subset_of_card_le hA_subset hcard_le
  exact hEq.symm

theorem sigmaDeletionHasAlternatingLabelSet_retained_injOn {d : ℕ}
    {sigmaLabel : Fin (d + 1) → X2 d} {extra : Fin (d + 1)}
    (hdoor : X7 sigmaLabel extra) :
    Set.InjOn sigmaLabel (Finset.univ.erase extra) := by
  classical
  let retained : Finset (Fin (d + 1)) := Finset.univ.erase extra
  have himage := sigmaDeletionHasAlternatingLabelSet_retained_image_eq
    (sigmaLabel := sigmaLabel) (extra := extra) hdoor
  have hcard :
      (retained.image sigmaLabel).card = retained.card := by
    rw [himage, alternatingLabelSetA_card]
    simp [retained]
  exact (Finset.card_image_iff).mp hcard

theorem sigmaDoorSet_card_duplicate_of_door {d : ℕ}
    {sigmaLabel : Fin (d + 1) → X2 d} {extra : Fin (d + 1)} {k : Fin d}
    (hdoorExtra : X7 sigmaLabel extra)
    (hextra : sigmaLabel extra = X30 k) :
    (X46 sigmaLabel).card = 2 := by
  classical
  rcases hdoorExtra k with ⟨t, htne, htlabel⟩
  have htDoor : X7 sigmaLabel t :=
    sigmaDeletionHasAlternatingLabelSet_duplicate_of_door
      (extra := extra) (t := t) (k := k) hdoorExtra hextra htne htlabel
  have hinj :=
    sigmaDeletionHasAlternatingLabelSet_retained_injOn
      (sigmaLabel := sigmaLabel) (extra := extra) hdoorExtra
  have himage :=
    sigmaDeletionHasAlternatingLabelSet_retained_image_eq
      (sigmaLabel := sigmaLabel) (extra := extra) hdoorExtra
  have hmem_imp :
      ∀ j, j ∈ X46 sigmaLabel → j = extra ∨ j = t := by
    intro j hj
    have hdoorj : X7 sigmaLabel j := by
      simpa [X46] using hj
    by_cases hjextra : j = extra
    · exact Or.inl hjextra
    · right
      have hjret : j ∈ (Finset.univ.erase extra : Finset (Fin (d + 1))) := by
        simp [hjextra]
      have hjimage : sigmaLabel j ∈ (Finset.univ.erase extra).image sigmaLabel :=
        Finset.mem_image.mpr ⟨j, hjret, rfl⟩
      rw [himage] at hjimage
      rcases (by simpa [X64] using hjimage) with ⟨b, hjlabel⟩
      by_cases hbk : b = k
      · subst b
        exact hinj hjret (by simp [htne]) (hjlabel.symm.trans htlabel.symm)
      · rcases hdoorj b with ⟨u, hune, hulabel⟩
        have huneExtra : u ≠ extra := by
          intro hue
          subst u
          have hkb : k = b := alternatingLabel_inj.mp (hextra.symm.trans hulabel)
          exact hbk hkb.symm
        have huret : u ∈ (Finset.univ.erase extra : Finset (Fin (d + 1))) := by
          simp [huneExtra]
        have huj : u = j :=
          hinj huret hjret (hulabel.trans hjlabel)
        exact False.elim (hune huj)
  have hset : X46 sigmaLabel = {extra, t} := by
    ext j
    constructor
    · intro hj
      rcases hmem_imp j hj with rfl | rfl <;> simp
    · intro hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · simpa [X46] using hdoorExtra
      · simpa [X46] using htDoor
  rw [hset]
  exact Finset.card_pair htne.symm

theorem sigmaDoorSet_card_opposite_of_door {d : ℕ}
    {sigmaLabel : Fin (d + 1) → X2 d} {extra : Fin (d + 1)} {k : Fin d}
    (hdoorExtra : X7 sigmaLabel extra)
    (hextra : sigmaLabel extra = (X30 k).neg) :
    (X46 sigmaLabel).card = 1 := by
  classical
  have hinj :=
    sigmaDeletionHasAlternatingLabelSet_retained_injOn
      (sigmaLabel := sigmaLabel) (extra := extra) hdoorExtra
  have himage :=
    sigmaDeletionHasAlternatingLabelSet_retained_image_eq
      (sigmaLabel := sigmaLabel) (extra := extra) hdoorExtra
  have hmem_imp :
      ∀ j, j ∈ X46 sigmaLabel → j = extra := by
    intro j hj
    have hdoorj : X7 sigmaLabel j := by
      simpa [X46] using hj
    by_cases hjextra : j = extra
    · exact hjextra
    · have hjret : j ∈ (Finset.univ.erase extra : Finset (Fin (d + 1))) := by
        simp [hjextra]
      have hjimage : sigmaLabel j ∈ (Finset.univ.erase extra).image sigmaLabel :=
        Finset.mem_image.mpr ⟨j, hjret, rfl⟩
      rw [himage] at hjimage
      rcases (by simpa [X64] using hjimage) with ⟨b, hjlabel⟩
      rcases hdoorj b with ⟨u, hune, hulabel⟩
      have huneExtra : u ≠ extra := by
        intro hue
        subst u
        exact alternatingLabel_neg_ne k b (hextra.symm.trans hulabel)
      have huret : u ∈ (Finset.univ.erase extra : Finset (Fin (d + 1))) := by
        simp [huneExtra]
      have huj : u = j :=
        hinj huret hjret (hulabel.trans hjlabel)
      exact False.elim (hune huj)
  have hset : X46 sigmaLabel = {extra} := by
    ext j
    constructor
    · intro hj
      exact by simpa using hmem_imp j hj
    · intro hj
      simp only [Finset.mem_singleton] at hj
      subst j
      simpa [X46] using hdoorExtra
  rw [hset]
  simp

theorem sigmaDoorSet_odd_iff_card_one_of_door {d : ℕ}
    {sigmaLabel : Fin (d + 1) → X2 d} {extra : Fin (d + 1)}
    (hdoorExtra : X7 sigmaLabel extra) :
    Odd (X46 sigmaLabel).card ↔ (X46 sigmaLabel).card = 1 := by
  rcases signedLabel_eq_alternating_or_neg (sigmaLabel extra) with hpos | hneg
  · have hcard :=
      sigmaDoorSet_card_duplicate_of_door (sigmaLabel := sigmaLabel)
        (extra := extra) (k := (sigmaLabel extra).index) hdoorExtra hpos
    rw [hcard]
    simp
  · have hcard :=
      sigmaDoorSet_card_opposite_of_door (sigmaLabel := sigmaLabel)
        (extra := extra) (k := (sigmaLabel extra).index) hdoorExtra hneg
    rw [hcard]
    simp

theorem sigmaDoorSet_card_one_gives_chain_complementary_pair_of_door {d : ℕ}
    {sigmaLabel : Fin (d + 1) → X2 d} {extra : Fin (d + 1)}
    (hdoorExtra : X7 sigmaLabel extra)
    (hcard : (X46 sigmaLabel).card = 1) :
    ∃ i j : Fin (d + 1), i ≠ j ∧
      (sigmaLabel i).index = (sigmaLabel j).index ∧
      (sigmaLabel i).positive ≠ (sigmaLabel j).positive := by
  classical
  have hextra_mem : extra ∈ X46 sigmaLabel := by
    simpa [X46] using hdoorExtra
  rcases signedLabel_eq_alternating_or_neg (sigmaLabel extra) with hpos | hneg
  · let k : Fin d := (sigmaLabel extra).index
    rcases hdoorExtra k with ⟨t, htne, htlabel⟩
    have htdoor : X7 sigmaLabel t :=
      sigmaDeletionHasAlternatingLabelSet_duplicate_of_door
        (extra := extra) (t := t) (k := k) hdoorExtra hpos htne htlabel
    have ht_mem : t ∈ X46 sigmaLabel := by
      simpa [X46] using htdoor
    have hle : (X46 sigmaLabel).card ≤ 1 := by omega
    have hteq : t = extra :=
      (Finset.card_le_one_iff.mp hle) ht_mem hextra_mem
    exact False.elim (htne hteq)
  · let k : Fin d := (sigmaLabel extra).index
    rcases hdoorExtra k with ⟨t, htne, htlabel⟩
    refine ⟨extra, t, htne.symm, ?_, ?_⟩
    · have hcomp : sigmaLabel extra = (sigmaLabel t).neg := by
        rw [htlabel]
        exact hneg
      have hidx := congrArg X2.index hcomp
      simpa [X2.neg] using hidx
    · have hcomp : sigmaLabel extra = (sigmaLabel t).neg := by
        rw [htlabel]
        exact hneg
      have hpos' := congrArg X2.positive hcomp
      cases h₁ : (sigmaLabel extra).positive <;>
        cases h₂ : (sigmaLabel t).positive <;>
          simp [X2.neg, h₁, h₂] at hpos' ⊢

theorem sigmaDoorSet_card_one_gives_ordered_chain_complementary_pair_of_door {d : ℕ}
    {sigmaLabel : Fin (d + 1) → X2 d} {extra : Fin (d + 1)}
    (hdoorExtra : X7 sigmaLabel extra)
    (hcard : (X46 sigmaLabel).card = 1) :
    ∃ i j : Fin (d + 1), i < j ∧
      (sigmaLabel i).index = (sigmaLabel j).index ∧
      (sigmaLabel i).positive ≠ (sigmaLabel j).positive := by
  obtain ⟨i, j, hij, hidx, hsign⟩ :=
    sigmaDoorSet_card_one_gives_chain_complementary_pair_of_door hdoorExtra hcard
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact ⟨i, j, hlt, hidx, hsign⟩
  · exact ⟨j, i, hgt, hidx.symm, hsign.symm⟩

theorem sigmaDoorSet_card_one_gives_prefixChain_complementary_pair_of_door {d : ℕ}
    {label : X1 (d + 1) → X2 d}
    {P : X0 (d + 1)} {extra : Fin (d + 1)}
    (hdoorExtra :
      X7 (fun i => label (P.X3 i)) extra)
    (hcard : (X46 (fun i => label (P.X3 i))).card = 1) :
    ∃ i j : Fin (d + 1), i < j ∧
      (label (P.X3 i)).index = (label (P.X3 j)).index ∧
      (label (P.X3 i)).positive ≠ (label (P.X3 j)).positive :=
  sigmaDoorSet_card_one_gives_ordered_chain_complementary_pair_of_door
    (sigmaLabel := fun i => label (P.X3 i)) hdoorExtra hcard

end ProofsInTheBook.Chapter39

namespace ProofsInTheBook.Chapter39.X0

theorem ext_order_positive {n : ℕ} {P Q : X0 n}
    (horder : P.order = Q.order) (hpositive : P.positive = Q.positive) : P = Q := by
  cases P
  cases Q
  simp at horder hpositive
  subst horder
  subst hpositive
  rfl

def X44 {n : ℕ} (P : X0 n) (τ : Equiv.Perm (Fin n)) :
    X0 n where
  order := τ.trans P.order
  positive := fun i => P.positive (τ i)

theorem reindexPositions_swap_ne_self {n : ℕ}
    (P : X0 n) {a b : Fin n} (hab : a ≠ b) :
    P.X44 (Equiv.swap a b) ≠ P := by
  intro h
  have horder := congrArg X0.order h
  have hfun := congrArg (fun e : Equiv.Perm (Fin n) => e a) horder
  simp [X44] at hfun
  exact hab hfun.symm

def X80 {n : ℕ} (gap : Fin (n + 1)) (hgap : gap.val < n) : Fin (n + 1) :=
  ⟨gap.val + 1, by omega⟩

theorem gapNext_val {n : ℕ} (gap : Fin (n + 1)) (hgap : gap.val < n) :
    (X80 gap hgap).val = gap.val + 1 :=
  rfl

theorem reindexPositions_swap_gap_ne_self {n : ℕ}
    (P : X0 (n + 1)) (gap : Fin (n + 1)) (hgap : gap.val < n) :
    P.X44 (Equiv.swap gap (X80 gap hgap)) ≠ P := by
  apply P.reindexPositions_swap_ne_self
  intro h
  have hval := congrArg Fin.val h
  simp [X80] at hval

def X65 {n : ℕ} (P : X0 n) (j : Fin n) : X0 n where
  order := P.order
  positive := fun i => if i = j then !P.positive i else P.positive i

theorem flipSignAt_ne_self {n : ℕ} (P : X0 n) (j : Fin n) :
    P.X65 j ≠ P := by
  intro h
  have hpositive := congrArg X0.positive h
  have hj := congrFun hpositive j
  cases hsign : P.positive j <;> simp [X65, hsign] at hj

theorem prefixSignedSubset_support {n : ℕ} (P : X0 n) (i : Fin n) :
    (P.X4 i).X31 =
      Finset.univ.filter fun x : Fin n => P.order.symm x ≤ i := by
  ext x
  by_cases hpos : P.positive (P.order.symm x)
  · simp [X5.X31, X4, X55, X45, hpos]
  · simp [X5.X31, X4, X55, X45, hpos]

theorem prefix_support_eq_order_image_Iic {n : ℕ} (P : X0 n) (i : Fin n) :
    (Finset.univ.filter fun x : Fin n => P.order.symm x ≤ i) =
      (Finset.Iic i).map P.order.toEmbedding := by
  ext x
  constructor
  · intro hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    refine Finset.mem_map.mpr ⟨P.order.symm x, ?_, by simp⟩
    simpa using hx
  · intro hx
    rcases Finset.mem_map.mp hx with ⟨j, hj, rfl⟩
    simpa using hj

theorem prefix_support_card {n : ℕ} (P : X0 n) (i : Fin n) :
    (Finset.univ.filter fun x : Fin n => P.order.symm x ≤ i).card = i.val + 1 := by
  rw [prefix_support_eq_order_image_Iic P i, Finset.card_map]
  simp

theorem prefixSignedSubset_card {n : ℕ} (P : X0 n) (i : Fin n) :
    (P.X4 i).card = i.val + 1 := by
  have hsupport_card :
      (P.X4 i).X31.card = (P.X4 i).card := by
    simp [X5.X31, X5.card, X4,
      Finset.card_union_of_disjoint (P.prefix_disjoint i)]
  rw [← hsupport_card, prefixSignedSubset_support, prefix_support_card]

theorem prefixChain_card {n : ℕ} (P : X0 n) (i : Fin n) :
    (P.X3 i).1.card = i.val + 1 :=
  P.prefixSignedSubset_card i

theorem prefixChain_card_lt_of_lt {n : ℕ} (P : X0 n) {i j : Fin n}
    (hij : i < j) :
    (P.X3 i).1.card < (P.X3 j).1.card := by
  rw [P.prefixChain_card i, P.prefixChain_card j]
  omega

theorem prefixChain_ne_of_lt {n : ℕ} (P : X0 n) {i j : Fin n}
    (hij : i < j) :
    P.X3 i ≠ P.X3 j := by
  intro h
  have hcard := congrArg (fun X : X1 n => X.1.card) h
  have hlt := P.prefixChain_card_lt_of_lt hij
  exact (ne_of_lt hlt) hcard

theorem prefixChain_injective {n : ℕ} (P : X0 n) :
    Function.Injective P.X3 := by
  intro i j hij
  by_cases h : i = j
  · exact h
  · rcases lt_or_gt_of_ne h with hlt | hgt
    · exact (P.prefixChain_ne_of_lt hlt hij).elim
    · exact (P.prefixChain_ne_of_lt hgt hij.symm).elim

theorem order_mem_prefixPos_iff {n : ℕ} (P : X0 n) (i j : Fin n) :
    P.order i ∈ P.X55 j ↔ i ≤ j ∧ P.positive i := by
  simp [X55]

theorem order_mem_prefixNeg_iff {n : ℕ} (P : X0 n) (i j : Fin n) :
    P.order i ∈ P.X45 j ↔ i ≤ j ∧ !P.positive i := by
  simp [X45]

theorem order_mem_prefix_support_iff {n : ℕ} (P : X0 n) (i j : Fin n) :
    P.order i ∈ (P.X4 j).X31 ↔ i ≤ j := by
  by_cases hpos : P.positive i
  · simp [X5.X31, X4, order_mem_prefixPos_iff,
      order_mem_prefixNeg_iff, hpos]
  · simp [X5.X31, X4, order_mem_prefixPos_iff,
      order_mem_prefixNeg_iff, hpos]

theorem prefix_support_mem_order_iff {n : ℕ} (P : X0 n)
    (x : Fin n) (j : Fin n) :
    x ∈ (P.X4 j).X31 ↔ P.order.symm x ≤ j := by
  simpa using
    (order_mem_prefix_support_iff P (P.order.symm x) j :
      P.order (P.order.symm x) ∈ (P.X4 j).X31 ↔
        P.order.symm x ≤ j)

theorem order_positive_eq_of_prefixChain_eq_of_prev_eq {n : ℕ}
    (P Q : X0 n) (i : Fin n)
    (hcur : Q.X3 i = P.X3 i)
    (hprev :
      ∀ j : Fin n, j.val + 1 = i.val →
        Q.X3 j = P.X3 j) :
    Q.order i = P.order i ∧ Q.positive i = P.positive i := by
  let x : Fin n := Q.order i
  have hxQ : x ∈ (Q.X4 i).X31 := by
    simpa [x, X3] using
      ((order_mem_prefix_support_iff Q i i).mpr le_rfl)
  have hsupport_cur :
      (Q.X4 i).X31 = (P.X4 i).X31 := by
    simpa [X3] using
      congrArg (fun X : X1 n => X.1.X31) hcur
  have hxP : x ∈ (P.X4 i).X31 := by
    simpa [hsupport_cur] using hxQ
  have hle : P.order.symm x ≤ i :=
    (prefix_support_mem_order_iff P x i).mp hxP
  have hnotlt : ¬ P.order.symm x < i := by
    intro hlt
    have hi_pos : 0 < i.val := by
      have hvlt := Fin.lt_iff_val_lt_val.mp hlt
      omega
    let ipred : Fin n := ⟨i.val - 1, by omega⟩
    have hipred_val : ipred.val + 1 = i.val := by
      dsimp [ipred]
      omega
    have hlePred : P.order.symm x ≤ ipred := by
      exact Fin.le_iff_val_le_val.mpr (by
        have hvlt := Fin.lt_iff_val_lt_val.mp hlt
        dsimp [ipred]
        omega)
    have hxPprev : x ∈ (P.X4 ipred).X31 :=
      (prefix_support_mem_order_iff P x ipred).mpr hlePred
    have hsupport_prev :
        (Q.X4 ipred).X31 =
          (P.X4 ipred).X31 := by
      simpa [X3] using
        congrArg (fun X : X1 n => X.1.X31)
          (hprev ipred hipred_val)
    have hxQprev : x ∈ (Q.X4 ipred).X31 := by
      simpa [hsupport_prev] using hxPprev
    have hqle : i ≤ ipred := by
      simpa [x] using (prefix_support_mem_order_iff Q x ipred).mp hxQprev
    have hvle := Fin.le_iff_val_le_val.mp hqle
    dsimp [ipred] at hvle
    omega
  have hsymm : P.order.symm x = i := le_antisymm hle (le_of_not_gt hnotlt)
  have horder : Q.order i = P.order i := by
    change x = P.order i
    simpa [x] using congrArg P.order hsymm
  have hsign : Q.positive i = P.positive i := by
    by_cases hqpos : Q.positive i
    · have hxQpos : x ∈ Q.X55 i := by
        simpa [x, order_mem_prefixPos_iff, hqpos]
      have hpos_cur : Q.X55 i = P.X55 i := by
        simpa [X3, X4] using
          congrArg (fun X : X1 n => X.1.pos) hcur
      have hxPpos : P.order i ∈ P.X55 i := by
        simpa [x, horder, hpos_cur] using hxQpos
      have hppos : P.positive i := (order_mem_prefixPos_iff P i i).mp hxPpos |>.2
      simp [hqpos, hppos]
    · have hxQneg : x ∈ Q.X45 i := by
        simpa [x, order_mem_prefixNeg_iff, hqpos]
      have hneg_cur : Q.X45 i = P.X45 i := by
        simpa [X3, X4] using
          congrArg (fun X : X1 n => X.1.neg) hcur
      have hxPneg : P.order i ∈ P.X45 i := by
        simpa [x, horder, hneg_cur] using hxQneg
      have hpneg : !P.positive i := (order_mem_prefixNeg_iff P i i).mp hxPneg |>.2
      cases hp : P.positive i <;> simp [hqpos, hp] at hpneg ⊢
  exact ⟨horder, hsign⟩

theorem positive_eq_of_order_eq_of_prefixChain_eq {n : ℕ}
    (P Q : X0 n) {i p j : Fin n}
    (horder : Q.order i = P.order p) (hij : i ≤ j) (hpj : p ≤ j)
    (hprefix : Q.X3 j = P.X3 j) :
    Q.positive i = P.positive p := by
  by_cases hqpos : Q.positive i
  · have hxQpos : Q.order i ∈ Q.X55 j := by
      simpa [order_mem_prefixPos_iff, hij, hqpos]
    have hpos_eq : Q.X55 j = P.X55 j := by
      simpa [X3, X4] using
        congrArg (fun X : X1 n => X.1.pos) hprefix
    have hxPpos : P.order p ∈ P.X55 j := by
      simpa [horder, hpos_eq] using hxQpos
    have hppos : P.positive p := (order_mem_prefixPos_iff P p j).mp hxPpos |>.2
    simp [hqpos, hppos]
  · have hxQneg : Q.order i ∈ Q.X45 j := by
      simpa [order_mem_prefixNeg_iff, hij, hqpos]
    have hneg_eq : Q.X45 j = P.X45 j := by
      simpa [X3, X4] using
        congrArg (fun X : X1 n => X.1.neg) hprefix
    have hxPneg : P.order p ∈ P.X45 j := by
      simpa [horder, hneg_eq] using hxQneg
    have hpneg : !P.positive p := (order_mem_prefixNeg_iff P p j).mp hxPneg |>.2
    cases hp : P.positive p <;> simp [hqpos, hp] at hpneg ⊢

theorem prefixSignedSubset_reindexPositions_of_symm_le_iff {n : ℕ}
    (P : X0 n) (τ : Equiv.Perm (Fin n)) (i : Fin n)
    (hτ : ∀ k : Fin n, τ.symm k ≤ i ↔ k ≤ i) :
    (P.X44 τ).X4 i = P.X4 i := by
  cases P with
  | mk order positive =>
      simp [X4, X55, X45, X44, hτ]

theorem prefixChain_reindexPositions_of_symm_le_iff {n : ℕ}
    (P : X0 n) (τ : Equiv.Perm (Fin n)) (i : Fin n)
    (hτ : ∀ k : Fin n, τ.symm k ≤ i ↔ k ≤ i) :
    (P.X44 τ).X3 i = P.X3 i := by
  apply Subtype.ext
  exact P.prefixSignedSubset_reindexPositions_of_symm_le_iff τ i hτ

theorem swap_adjacent_symm_le_iff_of_ne_left {n : ℕ} {a b i : Fin n}
    (hab : b.val = a.val + 1) (hi : i ≠ a) :
    ∀ k : Fin n, (Equiv.swap a b).symm k ≤ i ↔ k ≤ i := by
  have habne : a ≠ b := by
    intro h
    have hval := congrArg Fin.val h
    omega
  intro k
  by_cases hka : k = a
  · subst k
    have hswap : (Equiv.swap a b).symm a = b := by
      simp
    rw [hswap]
    constructor
    · intro h
      exact le_trans (Fin.le_iff_val_le_val.mpr (by omega)) h
    · intro h
      exact Fin.le_iff_val_le_val.mpr (by
        have hle : a.val ≤ i.val := Fin.le_iff_val_le_val.mp h
        have hne : i.val ≠ a.val := by
          intro hval
          exact hi (Fin.ext hval)
        omega)
  · by_cases hkb : k = b
    · subst k
      have hswap : (Equiv.swap a b).symm b = a := by
        simp
      rw [hswap]
      constructor
      · intro h
        exact Fin.le_iff_val_le_val.mpr (by
          have hle : a.val ≤ i.val := Fin.le_iff_val_le_val.mp h
          have hne : i.val ≠ a.val := by
            intro hval
            exact hi (Fin.ext hval)
          omega)
      · intro h
        exact le_trans (Fin.le_iff_val_le_val.mpr (by omega)) h
    · have hswap : (Equiv.swap a b).symm k = k := by
        simp [Equiv.swap_apply_def, hka, hkb]
      rw [hswap]

theorem prefixChain_reindexPositions_swap_adjacent_of_ne_left {n : ℕ}
    (P : X0 n) {a b i : Fin n}
    (hab : b.val = a.val + 1) (hi : i ≠ a) :
    (P.X44 (Equiv.swap a b)).X3 i = P.X3 i :=
  P.prefixChain_reindexPositions_of_symm_le_iff (Equiv.swap a b) i
    (swap_adjacent_symm_le_iff_of_ne_left hab hi)

theorem prefixChain_reindexPositions_swap_gap_succAbove {n : ℕ}
    (P : X0 (n + 1)) (gap : Fin (n + 1)) (hgap : gap.val < n)
    (i : Fin n) :
    (P.X44 (Equiv.swap gap (X80 gap hgap))).X3 (gap.succAbove i) =
      P.X3 (gap.succAbove i) := by
  apply P.prefixChain_reindexPositions_swap_adjacent_of_ne_left
  · exact gapNext_val gap hgap
  · exact Fin.succAbove_ne gap i

theorem prefixPos_flipSignAt_of_lt {n : ℕ}
    (P : X0 n) {i j : Fin n} (hij : i < j) :
    (P.X65 j).X55 i = P.X55 i := by
  ext x
  by_cases hle : P.order.symm x ≤ i
  · have hne : P.order.symm x ≠ j := by
      intro hxj
      have hji : j ≤ i := by
        simpa [hxj] using hle
      exact (not_le_of_gt hij) hji
    simp [X55, X65, hle, hne]
  · simp [X55, X65, hle]

theorem prefixNeg_flipSignAt_of_lt {n : ℕ}
    (P : X0 n) {i j : Fin n} (hij : i < j) :
    (P.X65 j).X45 i = P.X45 i := by
  ext x
  by_cases hle : P.order.symm x ≤ i
  · have hne : P.order.symm x ≠ j := by
      intro hxj
      have hji : j ≤ i := by
        simpa [hxj] using hle
      exact (not_le_of_gt hij) hji
    simp [X45, X65, hle, hne]
  · simp [X45, X65, hle]

theorem prefixSignedSubset_flipSignAt_of_lt {n : ℕ}
    (P : X0 n) {i j : Fin n} (hij : i < j) :
    (P.X65 j).X4 i = P.X4 i := by
  exact signedSubset_ext_pos_neg
    (P.prefixPos_flipSignAt_of_lt hij)
    (P.prefixNeg_flipSignAt_of_lt hij)

theorem prefixChain_flipSignAt_of_lt {n : ℕ}
    (P : X0 n) {i j : Fin n} (hij : i < j) :
    (P.X65 j).X3 i = P.X3 i := by
  apply Subtype.ext
  exact P.prefixSignedSubset_flipSignAt_of_lt hij

theorem prefixChain_flipSignAt_last_succAbove {n : ℕ}
    (P : X0 (n + 1)) (i : Fin n) :
    (P.X65 (Fin.last n)).X3 ((Fin.last n).succAbove i) =
      P.X3 ((Fin.last n).succAbove i) := by
  simpa [Fin.succAbove_last] using
    (P.prefixChain_flipSignAt_of_lt (j := Fin.last n) (Fin.castSucc_lt_last i))

end ProofsInTheBook.Chapter39.X0

namespace ProofsInTheBook.Chapter39

open X0

def X18 {n : ℕ} (P : X0 (n + 1)) : Prop :=
  ∀ i : Fin (n + 1), X62 (P.X3 i)

open X0

def X9 {n : ℕ}
    (P : X0 (n + 1)) (gap : Fin (n + 1)) : Prop :=
  gap = Fin.last n ∧ P.order.symm (Fin.last n) = Fin.last n

noncomputable instance representedUpperRidgeBoundary_decidable {n : ℕ}
    (P : X0 (n + 1)) (gap : Fin (n + 1)) :
    Decidable (X9 P gap) := by
  classical
  exact inferInstance

noncomputable def X43 {n : ℕ}
    (P : X0 (n + 1)) (gap : Fin (n + 1)) :
    X0 (n + 1) :=
  if hgap : gap.val < n then
    P.X44 (Equiv.swap gap (X0.X80 gap hgap))
  else
    P.X65 (Fin.last n)

theorem representedRidgePartner_ne_self {n : ℕ}
    (P : X0 (n + 1)) (gap : Fin (n + 1)) :
    X43 P gap ≠ P := by
  unfold X43
  by_cases hgap : gap.val < n
  · simpa [hgap] using X0.reindexPositions_swap_gap_ne_self P gap hgap
  · simpa [hgap] using X0.flipSignAt_ne_self P (Fin.last n)

theorem representedRidgePartner_deletion_eq {n : ℕ}
    (P : X0 (n + 1)) (gap : Fin (n + 1)) (i : Fin n) :
    (X43 P gap).X3 (gap.succAbove i) =
      P.X3 (gap.succAbove i) := by
  unfold X43
  by_cases hgap : gap.val < n
  · simpa [hgap] using
      P.prefixChain_reindexPositions_swap_gap_succAbove gap hgap i
  · have hlast : gap = Fin.last n := by
      apply Fin.ext
      have hle : gap.val ≤ n := Nat.lt_succ_iff.mp gap.isLt
      simp [Fin.last]
      omega
    subst gap
    simpa [hgap] using P.prefixChain_flipSignAt_last_succAbove i

theorem deletion_gap_eq_of_prefixChain_eq {d : ℕ} (hd : 0 < d)
    {P Q : X0 (d + 1)} {gap eta : Fin (d + 1)}
    (hdel :
      ∀ a : Fin d,
        Q.X3 (eta.succAbove a) =
          P.X3 (gap.succAbove a)) :
    eta = gap := by
  apply Fin.succAbove_left_injective
  funext a
  apply Fin.ext
  have hcard :=
    congrArg (fun X : X1 (d + 1) => X.1.card) (hdel a)
  have hcard' :
      (eta.succAbove a).val + 1 = (gap.succAbove a).val + 1 := by
    simpa [X0.prefixChain_card] using hcard
  omega

theorem eq_or_flipSignAt_last_of_deletion_eq {n : ℕ}
    (P Q : X0 (n + 1))
    (hdel :
      ∀ a : Fin n,
        Q.X3 ((Fin.last n).succAbove a) =
          P.X3 ((Fin.last n).succAbove a)) :
    Q = P ∨ Q = P.X65 (Fin.last n) := by
  have hprefix_ne_last :
      ∀ i : Fin (n + 1), i ≠ Fin.last n → Q.X3 i = P.X3 i := by
    intro i hi
    rcases Fin.exists_succAbove_eq hi with ⟨a, ha⟩
    simpa [← ha] using hdel a
  have hatom_ne_last :
      ∀ i : Fin (n + 1), i ≠ Fin.last n →
        Q.order i = P.order i ∧ Q.positive i = P.positive i := by
    intro i hi
    apply order_positive_eq_of_prefixChain_eq_of_prev_eq P Q i
    · exact hprefix_ne_last i hi
    · intro j hj
      apply hprefix_ne_last
      intro hjlast
      have hivallast : i.val = n + 1 := by
        rw [← hj, hjlast]
        simp [Fin.last]
      exact Nat.ne_of_lt i.isLt hivallast
  have horder_last : Q.order (Fin.last n) = P.order (Fin.last n) := by
    let k : Fin (n + 1) := P.order.symm (Q.order (Fin.last n))
    by_cases hk : k = Fin.last n
    · change Q.order (Fin.last n) = P.order (Fin.last n)
      calc
        Q.order (Fin.last n) = P.order k := by
          dsimp [k]
          simp
        _ = P.order (Fin.last n) := congrArg P.order hk
    · have hkorder : Q.order k = P.order k := (hatom_ne_last k hk).1
      have hPk : P.order k = Q.order (Fin.last n) := by
        dsimp [k]
        simp
      have hQeq : Q.order k = Q.order (Fin.last n) := hkorder.trans hPk
      exact False.elim (hk (Q.order.injective hQeq))
  by_cases hlastSign : Q.positive (Fin.last n) = P.positive (Fin.last n)
  · left
    apply X0.ext_order_positive
    · apply Equiv.ext
      intro i
      by_cases hi : i = Fin.last n
      · subst i
        exact horder_last
      · exact (hatom_ne_last i hi).1
    · funext i
      by_cases hi : i = Fin.last n
      · subst i
        exact hlastSign
      · exact (hatom_ne_last i hi).2
  · right
    apply X0.ext_order_positive
    · apply Equiv.ext
      intro i
      by_cases hi : i = Fin.last n
      · subst i
        exact horder_last
      · exact (hatom_ne_last i hi).1
    · funext i
      by_cases hi : i = Fin.last n
      · subst i
        cases hq : Q.positive (Fin.last n) <;>
          cases hp : P.positive (Fin.last n) <;>
            simp [X65, hq, hp] at hlastSign ⊢
      · simp [X65, hi, (hatom_ne_last i hi).2]

theorem eq_or_reindex_swap_of_internal_deletion_eq {n : ℕ}
    (P Q : X0 (n + 1)) (gap : Fin (n + 1)) (hgap : gap.val < n)
    (hdel :
      ∀ a : Fin n,
        Q.X3 (gap.succAbove a) =
          P.X3 (gap.succAbove a)) :
    Q = P ∨
      Q = P.X44 (Equiv.swap gap (X0.X80 gap hgap)) := by
  let next : Fin (n + 1) := X0.X80 gap hgap
  have hnext_val : next.val = gap.val + 1 := rfl
  have hnext_ne_gap : next ≠ gap := by
    intro h
    have hval := congrArg Fin.val h
    dsimp [next, X0.X80] at hval
    omega
  have hgap_le_next : gap ≤ next := by
    exact Fin.le_iff_val_le_val.mpr (by dsimp [next, X0.X80]; omega)
  have hprefix_ne_gap :
      ∀ i : Fin (n + 1), i ≠ gap → Q.X3 i = P.X3 i := by
    intro i hi
    rcases Fin.exists_succAbove_eq hi with ⟨a, ha⟩
    simpa [← ha] using hdel a
  have hprefix_next : Q.X3 next = P.X3 next :=
    hprefix_ne_gap next hnext_ne_gap
  have hatom_fixed :
      ∀ i : Fin (n + 1), i ≠ gap → i ≠ next →
        Q.order i = P.order i ∧ Q.positive i = P.positive i := by
    intro i hig hinext
    apply order_positive_eq_of_prefixChain_eq_of_prev_eq P Q i
    · exact hprefix_ne_gap i hig
    · intro j hj
      apply hprefix_ne_gap
      intro hjgap
      apply hinext
      apply Fin.ext
      rw [← hj, hjgap]
      dsimp [next, X0.X80]
  let xgap : Fin (n + 1) := Q.order gap
  have hxQnext : xgap ∈ (Q.X4 next).X31 := by
    exact (prefix_support_mem_order_iff Q xgap next).mpr (by
      change Q.order.symm (Q.order gap) ≤ next
      simpa [xgap] using hgap_le_next)
  have hsupport_next :
      (Q.X4 next).X31 = (P.X4 next).X31 := by
    simpa [X3] using
      congrArg (fun X : X1 (n + 1) => X.1.X31) hprefix_next
  have hxPnext : xgap ∈ (P.X4 next).X31 := by
    simpa [hsupport_next] using hxQnext
  have hPgap_le_next : P.order.symm xgap ≤ next :=
    (prefix_support_mem_order_iff P xgap next).mp hxPnext
  have hnot_lt_gap : ¬ P.order.symm xgap < gap := by
    intro hlt
    let j : Fin (n + 1) := P.order.symm xgap
    have hjne : j ≠ gap := by
      intro hj
      exact (ne_of_lt hlt) hj
    have hxPj : xgap ∈ (P.X4 j).X31 := by
      exact (prefix_support_mem_order_iff P xgap j).mpr (by simp [j])
    have hsupport_j :
        (Q.X4 j).X31 = (P.X4 j).X31 := by
      simpa [X3] using
        congrArg (fun X : X1 (n + 1) => X.1.X31)
          (hprefix_ne_gap j hjne)
    have hxQj : xgap ∈ (Q.X4 j).X31 := by
      simpa [hsupport_j] using hxPj
    have hqle : gap ≤ j := by
      simpa [xgap, j] using (prefix_support_mem_order_iff Q xgap j).mp hxQj
    exact not_lt_of_ge hqle hlt
  have hgap_le_Pgap : gap ≤ P.order.symm xgap := le_of_not_gt hnot_lt_gap
  have hPgap_cases :
      P.order.symm xgap = gap ∨ P.order.symm xgap = next := by
    have hge := Fin.le_iff_val_le_val.mp hgap_le_Pgap
    have hle := Fin.le_iff_val_le_val.mp hPgap_le_next
    have hnextv : next.val = gap.val + 1 := by
      dsimp [next, X0.X80]
    by_cases hv : (P.order.symm xgap).val = gap.val
    · left
      exact Fin.ext hv
    · right
      apply Fin.ext
      omega
  have horder_gap_cases : Q.order gap = P.order gap ∨ Q.order gap = P.order next := by
    rcases hPgap_cases with hsymm | hsymm
    · left
      change xgap = P.order gap
      calc
        xgap = P.order (P.order.symm xgap) := by simp [xgap]
        _ = P.order gap := congrArg P.order hsymm
    · right
      change xgap = P.order next
      calc
        xgap = P.order (P.order.symm xgap) := by simp [xgap]
        _ = P.order next := congrArg P.order hsymm
  rcases horder_gap_cases with hgapOrder | hgapOrder
  · have hnextOrder : Q.order next = P.order next := by
      let k : Fin (n + 1) := P.order.symm (Q.order next)
      by_cases hknext : k = next
      · calc
          Q.order next = P.order k := by dsimp [k]; simp
          _ = P.order next := congrArg P.order hknext
      · by_cases hkgap : k = gap
        · have hPk : P.order k = Q.order next := by dsimp [k]; simp
          have hQeq : Q.order gap = Q.order next := by
            calc
              Q.order gap = P.order gap := hgapOrder
              _ = P.order k := by rw [hkgap]
              _ = Q.order next := hPk
          exact False.elim (hnext_ne_gap.symm (Q.order.injective hQeq))
        · have hkfixed : Q.order k = P.order k := (hatom_fixed k hkgap hknext).1
          have hPk : P.order k = Q.order next := by dsimp [k]; simp
          have hQeq : Q.order k = Q.order next := hkfixed.trans hPk
          exact False.elim (hknext (Q.order.injective hQeq))
    have hgapSign : Q.positive gap = P.positive gap :=
      positive_eq_of_order_eq_of_prefixChain_eq P Q hgapOrder hgap_le_next hgap_le_next
        hprefix_next
    have hnextSign : Q.positive next = P.positive next :=
      positive_eq_of_order_eq_of_prefixChain_eq P Q hnextOrder le_rfl le_rfl hprefix_next
    left
    apply X0.ext_order_positive
    · apply Equiv.ext
      intro i
      by_cases hig : i = gap
      · subst i
        exact hgapOrder
      · by_cases hin : i = next
        · subst i
          exact hnextOrder
        · exact (hatom_fixed i hig hin).1
    · funext i
      by_cases hig : i = gap
      · subst i
        exact hgapSign
      · by_cases hin : i = next
        · subst i
          exact hnextSign
        · exact (hatom_fixed i hig hin).2
  · have hnextOrder : Q.order next = P.order gap := by
      let k : Fin (n + 1) := P.order.symm (Q.order next)
      by_cases hkgap : k = gap
      · calc
          Q.order next = P.order k := by dsimp [k]; simp
          _ = P.order gap := congrArg P.order hkgap
      · by_cases hknext : k = next
        · have hPk : P.order k = Q.order next := by dsimp [k]; simp
          have hQeq : Q.order gap = Q.order next := by
            calc
              Q.order gap = P.order next := hgapOrder
              _ = P.order k := by rw [hknext]
              _ = Q.order next := hPk
          exact False.elim (hnext_ne_gap (Q.order.injective hQeq).symm)
        · have hkfixed : Q.order k = P.order k := (hatom_fixed k hkgap hknext).1
          have hPk : P.order k = Q.order next := by dsimp [k]; simp
          have hQeq : Q.order k = Q.order next := hkfixed.trans hPk
          exact False.elim (hknext (Q.order.injective hQeq))
    have hgapSign : Q.positive gap = P.positive next :=
      positive_eq_of_order_eq_of_prefixChain_eq P Q hgapOrder hgap_le_next le_rfl
        hprefix_next
    have hnextSign : Q.positive next = P.positive gap :=
      positive_eq_of_order_eq_of_prefixChain_eq P Q hnextOrder le_rfl hgap_le_next
        hprefix_next
    right
    apply X0.ext_order_positive
    · apply Equiv.ext
      intro i
      by_cases hig : i = gap
      · subst i
        simp [X0.X44, hgapOrder, next]
      · by_cases hin : i = next
        · subst i
          simp [X0.X44, hnextOrder, next]
        · have hswap : Equiv.swap gap next i = i := by
            simp [Equiv.swap_apply_def, hig, hin]
          rw [(hatom_fixed i hig hin).1]
          change P.order i = P.order ((Equiv.swap gap next) i)
          rw [hswap]
    · funext i
      by_cases hig : i = gap
      · subst i
        simp [X0.X44, hgapSign, next]
      · by_cases hin : i = next
        · subst i
          simp [X0.X44, hnextSign, next]
        · have hswap : Equiv.swap gap next i = i := by
            simp [Equiv.swap_apply_def, hig, hin]
          rw [(hatom_fixed i hig hin).2]
          change P.positive i = P.positive ((Equiv.swap gap next) i)
          rw [hswap]

theorem eq_or_representedRidgePartner_of_deletion_eq {n : ℕ}
    (P Q : X0 (n + 1)) (gap : Fin (n + 1))
    (hdel :
      ∀ a : Fin n,
        Q.X3 (gap.succAbove a) =
          P.X3 (gap.succAbove a)) :
    Q = P ∨ Q = X43 P gap := by
  unfold X43
  by_cases hgap : gap.val < n
  · rcases eq_or_reindex_swap_of_internal_deletion_eq P Q gap hgap hdel with h | h
    · exact Or.inl h
    · exact Or.inr (by simpa [hgap] using h)
  · have hlast : gap = Fin.last n := by
      apply Fin.ext
      have hle : gap.val ≤ n := Nat.lt_succ_iff.mp gap.isLt
      simp [Fin.last]
      omega
    subst gap
    rcases eq_or_flipSignAt_last_of_deletion_eq P Q hdel with h | h
    · exact Or.inl h
    · exact Or.inr (by simpa [hgap] using h)

theorem reindex_swap_gap_prefix_le_next {n : ℕ}
    (P : X0 (n + 1)) (gap : Fin (n + 1)) (hgap : gap.val < n) :
    X5.Le
      ((P.X44 (Equiv.swap gap (X0.X80 gap hgap))).X3 gap).1
      (P.X3 (X0.X80 gap hgap)).1 := by
  let next : Fin (n + 1) := X0.X80 gap hgap
  have hgap_le_next : gap ≤ next := by
    exact Fin.le_iff_val_le_val.mpr (by dsimp [next, X0.X80]; omega)
  have hswap_le :
      ∀ k : Fin (n + 1), (Equiv.swap gap next) k ≤ gap → k ≤ next := by
    intro k hk
    by_cases hkg : k = gap
    · subst k
      exact hgap_le_next
    · by_cases hkn : k = next
      · subst k
        exact le_rfl
      · have hswap : (Equiv.swap gap next) k = k := by
          simp [Equiv.swap_apply_def, hkg, hkn]
        exact le_trans (by simpa [hswap] using hk) hgap_le_next
  constructor
  · intro x hx
    simp [X0.X3, X0.X4,
      X0.X55, X0.X44, next] at hx ⊢
    exact ⟨hswap_le (P.order.symm x) hx.1, hx.2⟩
  · intro x hx
    simp [X0.X3, X0.X4,
      X0.X45, X0.X44, next] at hx ⊢
    exact ⟨hswap_le (P.order.symm x) hx.1, hx.2⟩

theorem flipSignAt_last_upperPrefixChain_of_not_boundary {n : ℕ}
    (P : X0 (n + 1)) (hP : X18 P)
    (hnot : ¬ X9 P (Fin.last n)) :
    X18 (P.X65 (Fin.last n)) := by
  have hcoord : P.order.symm (Fin.last n) ≠ Fin.last n := by
    intro hcoord
    exact hnot ⟨rfl, hcoord⟩
  intro i
  by_cases hi : i = Fin.last n
  · subst i
    intro hneg
    exact hP (Fin.last n) (by
      simpa [X62, X0.X3,
        X0.X4, X0.X45,
        X0.X65, hcoord] using hneg)
  · have hlt : i < Fin.last n := Fin.lt_last_iff_ne_last.mpr hi
    have heq :
        (P.X65 (Fin.last n)).X3 i = P.X3 i :=
      P.prefixChain_flipSignAt_of_lt (j := Fin.last n) hlt
    simpa [heq] using hP i

theorem flipSignAt_last_not_upperPrefixChain_of_boundary {n : ℕ}
    (P : X0 (n + 1)) (hP : X18 P)
    (hcoord : P.order.symm (Fin.last n) = Fin.last n) :
    ¬ X18 (P.X65 (Fin.last n)) := by
  have hposLast : P.positive (Fin.last n) := by
    by_contra hpos
    exact hP (Fin.last n) (by
      simpa [X62, X0.X3,
        X0.X4, X0.X45, hcoord] using hpos)
  intro hflip
  exact hflip (Fin.last n) (by
    simp [X62, X0.X3,
      X0.X4, X0.X45,
      X0.X65, hcoord, hposLast])

theorem representedRidgePartner_upperPrefixChain {n : ℕ}
    (P : X0 (n + 1)) (gap : Fin (n + 1))
    (hP : X18 P) (hnot : ¬ X9 P gap) :
    X18 (X43 P gap) := by
  unfold X43
  by_cases hgap : gap.val < n
  · intro i
    by_cases hi : i = gap
    · subst i
      simpa [hgap] using
        upperHemisphere_of_le (reindex_swap_gap_prefix_le_next P gap hgap)
          (hP (X0.X80 gap hgap))
    · have heq :
          (P.X44 (Equiv.swap gap (X0.X80 gap hgap))).X3 i =
            P.X3 i := by
        apply P.prefixChain_reindexPositions_swap_adjacent_of_ne_left
        · exact X0.gapNext_val gap hgap
        · exact hi
      simpa [hgap, heq] using hP i
  · have hlast : gap = Fin.last n := by
      apply Fin.ext
      have hle : gap.val ≤ n := Nat.lt_succ_iff.mp gap.isLt
      simp [Fin.last]
      omega
    subst gap
    simpa [hgap] using flipSignAt_last_upperPrefixChain_of_not_boundary P hP hnot

theorem representedRidgePartner_not_upperPrefixChain_of_boundary {n : ℕ}
    (P : X0 (n + 1)) (gap : Fin (n + 1))
    (hP : X18 P) (hb : X9 P gap) :
    ¬ X18 (X43 P gap) := by
  rcases hb with ⟨hgapEq, hcoord⟩
  subst gap
  unfold X43
  have hgapLast : ¬ (Fin.last n).val < n := by
    simp [Fin.last]
  simpa [hgapLast] using flipSignAt_last_not_upperPrefixChain_of_boundary P hP hcoord

theorem last_mem_prefixPos_of_upper_of_order_le {n : ℕ}
    (P : X0 (n + 1)) (i : Fin (n + 1))
    (hupper : X62 (P.X3 i))
    (hle : P.order.symm (Fin.last n) ≤ i) :
    Fin.last n ∈ (P.X3 i).1.pos := by
  by_cases hpos : P.positive (P.order.symm (Fin.last n))
  · simpa [X0.X3, X0.X4,
      X0.X55, hle, hpos]
  · have hneg : Fin.last n ∈ (P.X3 i).1.neg := by
      simpa [X0.X3, X0.X4,
        X0.X45, hle, hpos]
    exact False.elim (hupper hneg)

noncomputable def X10 {n : ℕ}
    (P : X0 (n + 1)) (gap : Fin (n + 1)) :
    Finset (X0 (n + 1)) :=
  by
    classical
    exact
      if X9 P gap then
        {P}
      else
        {P, X43 P gap}

theorem representedUpperRidgeLocalCofaces_card {n : ℕ}
    (P : X0 (n + 1)) (gap : Fin (n + 1)) :
    (X10 P gap).card =
      if X9 P gap then 1 else 2 := by
  classical
  by_cases hb : X9 P gap
  · rw [X10, if_pos hb, if_pos hb]
    simp
  · rw [X10, if_neg hb, if_neg hb]
    exact Finset.card_pair (representedRidgePartner_ne_self P gap).symm

noncomputable instance nonzeroSignedSubset_fintype (n : ℕ) :
    Fintype (X1 n) := by
  classical
  refine Fintype.ofInjective
    (fun X : X1 n => (X.1.pos, X.1.neg)) ?_
  intro X Y h
  apply Subtype.ext
  exact signedSubset_ext_pos_neg (congrArg Prod.fst h) (congrArg Prod.snd h)

def X15 {d : ℕ}
    (label : X1 (d + 1) → X2 d) :=
  {rho : Fin d → X1 (d + 1) //
    (∀ a : Fin d, X62 (rho a)) ∧
      (∃ P : X0 (d + 1), X18 P ∧
        ∃ gap : Fin (d + 1), ∀ a : Fin d,
          rho a = P.X3 (gap.succAbove a)) ∧
      ∀ a : Fin d, ∃ t : Fin d, label (rho t) = X30 a}

noncomputable instance actualHemisphereARidge_fintype {d : ℕ}
    (label : X1 (d + 1) → X2 d) :
    Fintype (X15 label) := by
  classical
  dsimp [X15]
  infer_instance

def X27 {d : ℕ}
    (label : X1 (d + 1) → X2 d) :=
  {P : X0 (d + 1) //
    X18 P ∧
      ∃ gap : Fin (d + 1), ∀ a : Fin d,
        ∃ t : Fin d, label (P.X3 (gap.succAbove t)) = X30 a}

noncomputable instance actualHemisphereAChain_fintype {d : ℕ}
    (label : X1 (d + 1) → X2 d) :
    Fintype (X27 label) := by
  classical
  dsimp [X27]
  infer_instance

def X59 {d : ℕ}
    {label : X1 (d + 1) → X2 d}
    (rho : X15 label) (sigma : X27 label) : Prop :=
  ∃ gap : Fin (d + 1), ∀ a : Fin d,
    rho.1 a = sigma.1.X3 (gap.succAbove a)

noncomputable instance actualHemisphereAEdge_decidable {d : ℕ}
    {label : X1 (d + 1) → X2 d} :
    DecidableRel (X59 (label := label)) := by
  classical
  exact inferInstance

def X42 {d : ℕ}
    {label : X1 (d + 1) → X2 d}
    (rho : X15 label) : Prop :=
  ∀ a : Fin d, X87 (rho.1 a)

noncomputable instance actualHemisphereABoundary_decidable {d : ℕ}
    {label : X1 (d + 1) → X2 d} :
    DecidablePred (X42 (label := label)) := by
  classical
  exact inferInstance

def X67 {d : ℕ}
    (label : X1 d → X2 d) :=
  {rho : Fin d → X1 d //
    (∃ P : X0 (d + 1), X18 P ∧
      X9 P (Fin.last d) ∧
        ∀ a : Fin d,
          X19 (rho a) = P.X3 ((Fin.last d).succAbove a)) ∧
      ∀ a : Fin d, ∃ t : Fin d, label (rho t) = X30 a}

noncomputable instance equatorActualARidge_fintype {d : ℕ}
    (label : X1 d → X2 d) :
    Fintype (X67 label) := by
  classical
  dsimp [X67]
  infer_instance

theorem actualHemisphereABoundary_iff_represented {d : ℕ}
    {label : X1 (d + 1) → X2 d}
    (rho : X15 label)
    (P : X0 (d + 1)) (hP : X18 P) (gap : Fin (d + 1))
    (hrho : ∀ a : Fin d, rho.1 a = P.X3 (gap.succAbove a)) :
    X42 rho ↔ X9 P gap := by
  constructor
  · intro hb
    have hgap_last : gap = Fin.last d := by
      by_contra hne
      have hlast_ne_gap : Fin.last d ≠ gap := by
        intro h
        exact hne h.symm
      rcases Fin.exists_succAbove_eq hlast_ne_gap with ⟨a, ha⟩
      have hposTop :
          Fin.last d ∈ (P.X3 (Fin.last d)).1.pos :=
        last_mem_prefixPos_of_upper_of_order_le P (Fin.last d) (hP (Fin.last d))
          (Fin.le_last _)
      exact (hb a).1 (by
        rw [hrho a]
        simpa [← ha] using hposTop)
    subst gap
    have hcoord : P.order.symm (Fin.last d) = Fin.last d := by
      by_contra hcoord
      rcases Fin.exists_succAbove_eq hcoord with ⟨a, ha⟩
      have hpos :
          Fin.last d ∈ (P.X3 (P.order.symm (Fin.last d))).1.pos :=
        last_mem_prefixPos_of_upper_of_order_le P (P.order.symm (Fin.last d))
          (hP (P.order.symm (Fin.last d))) le_rfl
      exact (hb a).1 (by
        rw [hrho a]
        simpa [← ha] using hpos)
    exact ⟨rfl, hcoord⟩
  · rintro ⟨hgap, hcoord⟩ a
    subst gap
    constructor
    · intro hpos
      rw [hrho a] at hpos
      simpa [X0.X3, X0.X4,
        X0.X55, hcoord] using hpos
    · intro hneg
      rw [hrho a] at hneg
      simpa [X0.X3, X0.X4,
        X0.X45, hcoord] using hneg

noncomputable def equatorBoundaryARidgeEquiv {d : ℕ}
    (label : X1 (d + 1) → X2 d) :
    {rho : X15 label // X42 rho} ≃
      X67 (X52 label) where
  toFun rho := by
    classical
    let dropped : Fin d → X1 d :=
      fun a => (X66 d).symm ⟨rho.1.1 a, rho.2 a⟩
    have hrepr :
        ∃ P : X0 (d + 1), X18 P ∧
          X9 P (Fin.last d) ∧
            ∀ a : Fin d,
              X19 (dropped a) =
                P.X3 ((Fin.last d).succAbove a) := by
      rcases rho.1.2.2.1 with ⟨P, hP, gap, hrho⟩
      have hb := (actualHemisphereABoundary_iff_represented rho.1 P hP gap hrho).mp rho.2
      rcases hb with ⟨hgap, hcoord⟩
      subst gap
      refine ⟨P, hP, ⟨rfl, hcoord⟩, ?_⟩
      intro a
      calc
        X19 (dropped a) = rho.1.1 a := by
          dsimp [dropped, X66]
          exact equatorEmbed_equatorDrop (rho.1.1 a) (rho.2 a)
        _ = P.X3 ((Fin.last d).succAbove a) := hrho a
    refine ⟨dropped, hrepr, ?_⟩
    intro a
    rcases rho.1.2.2.2 a with ⟨t, ht⟩
    refine ⟨t, ?_⟩
    dsimp [dropped, X52, X66]
    simpa [equatorEmbed_equatorDrop (rho.1.1 t) (rho.2 t)] using ht
  invFun rho := by
    classical
    let lifted : Fin d → X1 (d + 1) := fun a => X19 (rho.1 a)
    have hupper : ∀ a : Fin d, X62 (lifted a) := by
      intro a
      exact equator_subset_upperHemisphere (equatorEmbed_mem_equator (rho.1 a))
    let hactual : X15 label :=
      ⟨lifted, by
        refine ⟨hupper, ?_, ?_⟩
        · rcases rho.2.1 with ⟨P, hP, _hb, hrepr⟩
          exact ⟨P, hP, ⟨Fin.last d, hrepr⟩⟩
        · intro a
          rcases rho.2.2 a with ⟨t, ht⟩
          refine ⟨t, ?_⟩
          dsimp [lifted, X52, X66] at ht ⊢
          simpa using ht⟩
    refine ⟨hactual, ?_⟩
    intro a
    change X87 (X19 (rho.1 a))
    exact equatorEmbed_mem_equator (rho.1 a)
  left_inv := by
    intro rho
    apply Subtype.ext
    apply Subtype.ext
    funext a
    dsimp
    exact equatorEmbed_equatorDrop (rho.1.1 a) (rho.2 a)
  right_inv := by
    intro rho
    apply Subtype.ext
    funext a
    dsimp
    exact equatorDrop_equatorEmbed (rho.1 a)

def X69 (d : ℕ) : Prop :=
  ∀ label : X1 d → X2 d,
    (∀ X, label X.X11 = (label X).neg) →
      X20 label →
        Odd (Fintype.card (X67 label))

theorem equatorRestrictedLabel_unordered_odd {d : ℕ}
    (hKy : X69 d)
    {label : X1 (d + 1) → X2 d}
    (hantipodal : ∀ X, label X.X11 = (label X).neg)
    (hno : X20 label) :
    Odd (Fintype.card (X67 (X52 label))) :=
  hKy (X52 label)
    (equatorRestrictedLabel_antipodal hantipodal)
    (equatorRestrictedLabel_noComplementary hno)

def X74 {d : ℕ}
    {label : X1 (d + 1) → X2 d}
    (sigma : X27 label) : Prop :=
  (X46 (fun i => label (sigma.1.X3 i))).card = 1

noncomputable instance actualHemisphereAOneDoor_decidable {d : ℕ}
    {label : X1 (d + 1) → X2 d} :
    DecidablePred (X74 (label := label)) := by
  classical
  exact inferInstance

noncomputable def actualHemisphereAIncidentRepresentedCofaceEquiv {d : ℕ} (hd : 0 < d)
    {label : X1 (d + 1) → X2 d}
    (rho : X15 label)
    (P : X0 (d + 1)) (hP : X18 P) (gap : Fin (d + 1))
    (hrho : ∀ a : Fin d, rho.1 a = P.X3 (gap.succAbove a)) :
    {sigma : X27 label // X59 rho sigma} ≃
      {Q : X0 (d + 1) // Q ∈ X10 P gap} where
  toFun sigma := by
    classical
    let eta : Fin (d + 1) := Classical.choose sigma.2
    have heta : ∀ a : Fin d, rho.1 a = sigma.1.1.X3 (eta.succAbove a) :=
      Classical.choose_spec sigma.2
    have heta_eq_gap : eta = gap := by
      apply deletion_gap_eq_of_prefixChain_eq hd (P := P) (Q := sigma.1.1)
      intro a
      exact (heta a).symm.trans (hrho a)
    have hdel :
        ∀ a : Fin d,
          sigma.1.1.X3 (gap.succAbove a) =
            P.X3 (gap.succAbove a) := by
      intro a
      have ha := heta a
      rw [heta_eq_gap] at ha
      exact ha.symm.trans (hrho a)
    have hcases :=
      eq_or_representedRidgePartner_of_deletion_eq P sigma.1.1 gap hdel
    refine ⟨sigma.1.1, ?_⟩
    by_cases hb : X9 P gap
    · rcases hcases with hQ | hQ
      · simpa [X10, hb, hQ]
      · exact False.elim
          (representedRidgePartner_not_upperPrefixChain_of_boundary P gap hP hb
            (by simpa [hQ] using sigma.1.2.1))
    · rcases hcases with hQ | hQ
      · simpa [X10, hb, hQ]
      · simpa [X10, hb, hQ]
  invFun Q := by
    classical
    have hQcases : Q.1 = P ∨ Q.1 = X43 P gap := by
      by_cases hb : X9 P gap
      · left
        simpa [X10, hb] using Q.2
      · simpa [X10, hb] using Q.2
    have hQupper : X18 Q.1 := by
      by_cases hb : X9 P gap
      · have hQ : Q.1 = P := by
          simpa [X10, hb] using Q.2
        simpa [hQ] using hP
      · rcases hQcases with hQ | hQ
        · simpa [hQ] using hP
        · simpa [hQ] using representedRidgePartner_upperPrefixChain P gap hP hb
    have hQdel :
        ∀ a : Fin d, Q.1.X3 (gap.succAbove a) = rho.1 a := by
      intro a
      rcases hQcases with hQ | hQ
      · simpa [hQ] using (hrho a).symm
      · simpa [hQ, representedRidgePartner_deletion_eq P gap a] using (hrho a).symm
    let sigma : X27 label :=
      ⟨Q.1, hQupper, ⟨gap, fun a => by
        rcases rho.2.2.2 a with ⟨t, ht⟩
        exact ⟨t, by simpa [hQdel t] using ht⟩⟩⟩
    exact ⟨sigma, ⟨gap, fun a => (hQdel a).symm⟩⟩
  left_inv := by
    intro sigma
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inv := by
    intro Q
    apply Subtype.ext
    rfl

theorem actualHemisphereA_rho_degree_card {d : ℕ} (hd : 0 < d)
    {label : X1 (d + 1) → X2 d}
    (rho : X15 label) :
    Fintype.card
        {sigma : X27 label //
          X59 rho sigma} =
      if X42 rho then 1 else 2 := by
  classical
  rcases rho.2.2.1 with ⟨P, hP, gap, hrho⟩
  have hcongr :=
    Fintype.card_congr
      (actualHemisphereAIncidentRepresentedCofaceEquiv hd rho P hP gap hrho)
  have hlocal :
      Fintype.card
          {Q : X0 (d + 1) // Q ∈ X10 P gap} =
        (X10 P gap).card := by
    rw [Fintype.card_subtype]
    simp
  have hbiff := actualHemisphereABoundary_iff_represented rho P hP gap hrho
  rw [hcongr, hlocal, representedUpperRidgeLocalCofaces_card]
  by_cases hb : X42 rho
  · have hbr : X9 P gap := hbiff.mp hb
    simp [hb, hbr]
  · have hbr : ¬ X9 P gap := by
      intro h
      exact hb (hbiff.mpr h)
    simp [hb, hbr]

def actualRidgeOfChainGap {d : ℕ}
    {label : X1 (d + 1) → X2 d}
    (sigma : X27 label)
    (gap : {j : Fin (d + 1) //
      X7 (fun i => label (sigma.1.X3 i)) j}) :
    X15 label :=
  ⟨fun a : Fin d => sigma.1.X3 (gap.1.succAbove a),
    ⟨fun a => sigma.2.1 (gap.1.succAbove a),
      ⟨sigma.1, sigma.2.1, ⟨gap.1, fun a => rfl⟩⟩,
      fun a => by
        rcases gap.2 a with ⟨t, htne, htlabel⟩
        rcases Fin.exists_succAbove_eq htne with ⟨b, hb⟩
        exact ⟨b, by simpa [← hb] using htlabel⟩⟩⟩

theorem actualRidgeOfChainGap_edge {d : ℕ}
    {label : X1 (d + 1) → X2 d}
    (sigma : X27 label)
    (gap : {j : Fin (d + 1) //
      X7 (fun i => label (sigma.1.X3 i)) j}) :
    X59 (actualRidgeOfChainGap sigma gap) sigma := by
  exact ⟨gap.1, fun a => rfl⟩

theorem actualHemisphereAEdge_gives_door {d : ℕ}
    {label : X1 (d + 1) → X2 d}
    {rho : X15 label} {sigma : X27 label}
    (hedge : X59 rho sigma) :
    ∃ gap : {j : Fin (d + 1) //
      X7 (fun i => label (sigma.1.X3 i)) j},
      rho = actualRidgeOfChainGap sigma gap := by
  rcases hedge with ⟨gap, hgap⟩
  have hdoor : X7
      (fun i => label (sigma.1.X3 i)) gap := by
    intro a
    rcases rho.2.2.2 a with ⟨b, hb⟩
    exact ⟨gap.succAbove b, Fin.succAbove_ne gap b, by
      simpa [← hgap b] using hb⟩
  refine ⟨⟨gap, hdoor⟩, ?_⟩
  apply Subtype.ext
  funext a
  exact hgap a

theorem actualRidgeOfChainGap_injective {d : ℕ}
    {label : X1 (d + 1) → X2 d}
    (sigma : X27 label) :
    Function.Injective (actualRidgeOfChainGap sigma) := by
  intro gap eta heq
  apply Subtype.ext
  apply Fin.succAbove_left_injective
  funext a
  apply sigma.1.prefixChain_injective
  have hfun := congrArg Subtype.val heq
  exact congrFun hfun a

noncomputable def actualHemisphereAIncidentDoorEquiv {d : ℕ}
    {label : X1 (d + 1) → X2 d}
    (sigma : X27 label) :
    {rho : X15 label // X59 rho sigma} ≃
      {j : Fin (d + 1) //
        X7
          (fun i => label (sigma.1.X3 i)) j} where
  toFun rho :=
    Classical.choose (actualHemisphereAEdge_gives_door rho.2)
  invFun gap :=
    ⟨actualRidgeOfChainGap sigma gap, actualRidgeOfChainGap_edge sigma gap⟩
  left_inv := by
    intro rho
    have hspec := Classical.choose_spec (actualHemisphereAEdge_gives_door rho.2)
    apply Subtype.ext
    exact hspec.symm
  right_inv := by
    intro gap
    have hspec :=
      Classical.choose_spec
        (actualHemisphereAEdge_gives_door (actualRidgeOfChainGap_edge sigma gap))
    apply actualRidgeOfChainGap_injective sigma
    exact hspec.symm

theorem actualHemisphereA_sigma_degree_card {d : ℕ}
    {label : X1 (d + 1) → X2 d}
    (sigma : X27 label) :
    Fintype.card
        {rho : X15 label // X59 rho sigma} =
      (X46 (fun i => label (sigma.1.X3 i))).card := by
  classical
  have hcongr :=
    Fintype.card_congr (actualHemisphereAIncidentDoorEquiv sigma)
  have hdoor :
      Fintype.card
          {j : Fin (d + 1) //
            X7
              (fun i => label (sigma.1.X3 i)) j} =
        (X46 (fun i => label (sigma.1.X3 i))).card := by
    rw [Fintype.card_subtype]
    rfl
  exact hcongr.trans hdoor

theorem actualHemisphereA_sigma_odd_degree_iff_oneDoor {d : ℕ}
    {label : X1 (d + 1) → X2 d}
    (sigma : X27 label) :
    Odd
        (Fintype.card
          {rho : X15 label // X59 rho sigma}) ↔
      X74 sigma := by
  rcases sigma.2.2 with ⟨gap, hgap⟩
  have hdoorExtra :
      X7 (fun i => label (sigma.1.X3 i)) gap := by
    intro a
    rcases hgap a with ⟨t, ht⟩
    exact ⟨gap.succAbove t, Fin.succAbove_ne gap t, ht⟩
  rw [actualHemisphereA_sigma_degree_card sigma, X74]
  exact sigmaDoorSet_odd_iff_card_one_of_door hdoorExtra

theorem actualHemisphereARidge_nonempty_of_boundary_odd {d : ℕ}
    {label : X1 (d + 1) → X2 d}
    (hboundaryOdd :
      Odd (Fintype.card
        {rho : X15 label //
          X42 rho})) :
    Nonempty (X15 label) := by
  rcases hboundaryOdd with ⟨k, hk⟩
  have hpos :
      0 < Fintype.card
        {rho : X15 label //
          X42 rho} := by
    omega
  obtain ⟨rho⟩ := Fintype.card_pos_iff.mp hpos
  exact ⟨rho.1⟩

noncomputable def actualHemisphereRhoDegreeDataOfDegreeCard {d : ℕ}
    {label : X1 (d + 1) → X2 d}
    (hR : Nonempty (X15 label))
    (hdegree :
      ∀ rho : X15 label,
        Fintype.card
            {sigma : X27 label //
              X59 rho sigma} =
          if X42 rho then 1 else 2) :
    X47
      (X15 label) (X27 label) where
  edge := X59
  edge_decidable := actualHemisphereAEdge_decidable
  boundary := X42
  boundary_decidable := actualHemisphereABoundary_decidable
  nonempty_R := hR
  degree_card := hdegree

noncomputable def actualHemisphereRhoDegreeData {d : ℕ} (hd : 0 < d)
    {label : X1 (d + 1) → X2 d}
    (hR : Nonempty (X15 label)) :
    X47
      (X15 label) (X27 label) :=
  actualHemisphereRhoDegreeDataOfDegreeCard hR
    (actualHemisphereA_rho_degree_card hd)

def X13 {r m : ℕ}
    (label : X1 (r + 1) → X2 m) :=
  {rho : Fin r → X1 (r + 1) //
    (∀ a : Fin r, X62 (rho a)) ∧
      (∃ P : X0 (r + 1), X18 P ∧
        ∃ gap : Fin (r + 1), ∀ a : Fin r,
          rho a = P.X3 (gap.succAbove a)) ∧
      X63 label rho}

noncomputable instance actualHemisphereAltRidge_fintype {r m : ℕ}
    (label : X1 (r + 1) → X2 m) :
    Fintype (X13 label) := by
  classical
  dsimp [X13]
  infer_instance

def X17 {r m : ℕ}
    (_label : X1 (r + 1) → X2 m) :=
  {P : X0 (r + 1) // X18 P}

noncomputable instance actualHemisphereAltChain_fintype {r m : ℕ}
    (label : X1 (r + 1) → X2 m) :
    Fintype (X17 label) := by
  classical
  dsimp [X17]
  infer_instance

def X60 {r m : ℕ}
    {label : X1 (r + 1) → X2 m}
    (rho : X13 label)
    (sigma : X17 label) : Prop :=
  ∃ gap : Fin (r + 1), ∀ a : Fin r,
    rho.1 a = sigma.1.X3 (gap.succAbove a)

noncomputable instance actualHemisphereAltEdge_decidable {r m : ℕ}
    {label : X1 (r + 1) → X2 m} :
    DecidableRel (X60 (label := label)) := by
  classical
  exact inferInstance

def X28 {r m : ℕ}
    {label : X1 (r + 1) → X2 m}
    (rho : X13 label) : Prop :=
  ∀ a : Fin r, X87 (rho.1 a)

noncomputable instance actualHemisphereAltBoundary_decidable {r m : ℕ}
    {label : X1 (r + 1) → X2 m} :
    DecidablePred (X28 (label := label)) := by
  classical
  exact inferInstance

theorem actualHemisphereAltBoundary_iff_represented {r m : ℕ}
    {label : X1 (r + 1) → X2 m}
    (rho : X13 label)
    (P : X0 (r + 1)) (hP : X18 P) (gap : Fin (r + 1))
    (hrho : ∀ a : Fin r, rho.1 a = P.X3 (gap.succAbove a)) :
    X28 rho ↔ X9 P gap := by
  constructor
  · intro hb
    have hgap_last : gap = Fin.last r := by
      by_contra hne
      have hlast_ne_gap : Fin.last r ≠ gap := by
        intro h
        exact hne h.symm
      rcases Fin.exists_succAbove_eq hlast_ne_gap with ⟨a, ha⟩
      have hposTop :
          Fin.last r ∈ (P.X3 (Fin.last r)).1.pos :=
        last_mem_prefixPos_of_upper_of_order_le P (Fin.last r) (hP (Fin.last r))
          (Fin.le_last _)
      exact (hb a).1 (by
        rw [hrho a]
        simpa [← ha] using hposTop)
    subst gap
    have hcoord : P.order.symm (Fin.last r) = Fin.last r := by
      by_contra hcoord
      rcases Fin.exists_succAbove_eq hcoord with ⟨a, ha⟩
      have hpos :
          Fin.last r ∈ (P.X3 (P.order.symm (Fin.last r))).1.pos :=
        last_mem_prefixPos_of_upper_of_order_le P (P.order.symm (Fin.last r))
          (hP (P.order.symm (Fin.last r))) le_rfl
      exact (hb a).1 (by
        rw [hrho a]
        simpa [← ha] using hpos)
    exact ⟨rfl, hcoord⟩
  · rintro ⟨hgap, hcoord⟩ a
    subst gap
    constructor
    · intro hpos
      rw [hrho a] at hpos
      simpa [X0.X3, X0.X4,
        X0.X55, hcoord] using hpos
    · intro hneg
      rw [hrho a] at hneg
      simpa [X0.X3, X0.X4,
        X0.X45, hcoord] using hneg

def X54 {r m : ℕ}
    {label : X1 (r + 1) → X2 m}
    (sigma : X17 label) : Prop :=
  X63 label (fun i : Fin (r + 1) => sigma.1.X3 i) ∨
    X86 label (fun i : Fin (r + 1) => sigma.1.X3 i)

noncomputable instance actualHemisphereAltTop_decidable {r m : ℕ}
    {label : X1 (r + 1) → X2 m} :
    DecidablePred (X54 (label := label)) := by
  classical
  exact inferInstance

noncomputable def actualHemisphereAltIncidentRepresentedCofaceEquiv {r m : ℕ}
    (hr : 0 < r)
    {label : X1 (r + 1) → X2 m}
    (rho : X13 label)
    (P : X0 (r + 1)) (hP : X18 P) (gap : Fin (r + 1))
    (hrho : ∀ a : Fin r, rho.1 a = P.X3 (gap.succAbove a)) :
    {sigma : X17 label // X60 rho sigma} ≃
      {Q : X0 (r + 1) // Q ∈ X10 P gap} where
  toFun sigma := by
    classical
    let eta : Fin (r + 1) := Classical.choose sigma.2
    have heta : ∀ a : Fin r, rho.1 a = sigma.1.1.X3 (eta.succAbove a) :=
      Classical.choose_spec sigma.2
    have heta_eq_gap : eta = gap := by
      apply deletion_gap_eq_of_prefixChain_eq hr (P := P) (Q := sigma.1.1)
      intro a
      exact (heta a).symm.trans (hrho a)
    have hdel :
        ∀ a : Fin r,
          sigma.1.1.X3 (gap.succAbove a) =
            P.X3 (gap.succAbove a) := by
      intro a
      have ha := heta a
      rw [heta_eq_gap] at ha
      exact ha.symm.trans (hrho a)
    have hcases :=
      eq_or_representedRidgePartner_of_deletion_eq P sigma.1.1 gap hdel
    refine ⟨sigma.1.1, ?_⟩
    by_cases hb : X9 P gap
    · rcases hcases with hQ | hQ
      · simpa [X10, hb, hQ]
      · exact False.elim
          (representedRidgePartner_not_upperPrefixChain_of_boundary P gap hP hb
            (by simpa [hQ] using sigma.1.2))
    · rcases hcases with hQ | hQ
      · simpa [X10, hb, hQ]
      · simpa [X10, hb, hQ]
  invFun Q := by
    classical
    have hQcases : Q.1 = P ∨ Q.1 = X43 P gap := by
      by_cases hb : X9 P gap
      · left
        simpa [X10, hb] using Q.2
      · simpa [X10, hb] using Q.2
    have hQupper : X18 Q.1 := by
      by_cases hb : X9 P gap
      · have hQ : Q.1 = P := by
          simpa [X10, hb] using Q.2
        simpa [hQ] using hP
      · rcases hQcases with hQ | hQ
        · simpa [hQ] using hP
        · simpa [hQ] using representedRidgePartner_upperPrefixChain P gap hP hb
    have hQdel :
        ∀ a : Fin r, Q.1.X3 (gap.succAbove a) = rho.1 a := by
      intro a
      rcases hQcases with hQ | hQ
      · simpa [hQ] using (hrho a).symm
      · simpa [hQ, representedRidgePartner_deletion_eq P gap a] using (hrho a).symm
    exact ⟨⟨Q.1, hQupper⟩, ⟨gap, fun a => (hQdel a).symm⟩⟩
  left_inv := by
    intro sigma
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inv := by
    intro Q
    apply Subtype.ext
    rfl

theorem actualHemisphereAlt_rho_degree_card {r m : ℕ} (hr : 0 < r)
    {label : X1 (r + 1) → X2 m}
    (rho : X13 label) :
    Fintype.card
        {sigma : X17 label //
          X60 rho sigma} =
      if X28 rho then 1 else 2 := by
  classical
  rcases rho.2.2.1 with ⟨P, hP, gap, hrho⟩
  have hcongr :=
    Fintype.card_congr
      (actualHemisphereAltIncidentRepresentedCofaceEquiv hr rho P hP gap hrho)
  have hlocal :
      Fintype.card
          {Q : X0 (r + 1) // Q ∈ X10 P gap} =
        (X10 P gap).card := by
    rw [Fintype.card_subtype]
    simp
  have hbiff := actualHemisphereAltBoundary_iff_represented rho P hP gap hrho
  rw [hcongr, hlocal, representedUpperRidgeLocalCofaces_card]
  by_cases hb : X28 rho
  · have hbr : X9 P gap := hbiff.mp hb
    simp [hb, hbr]
  · have hbr : ¬ X9 P gap := by
      intro h
      exact hb (hbiff.mpr h)
    simp [hb, hbr]

def actualAltRidgeOfChainGap {r m : ℕ}
    {label : X1 (r + 1) → X2 m}
    (sigma : X17 label)
    (gap : {j : Fin (r + 1) //
      X63 label (fun a : Fin r => sigma.1.X3 (j.succAbove a))}) :
    X13 label :=
  ⟨fun a : Fin r => sigma.1.X3 (gap.1.succAbove a),
    ⟨fun a => sigma.2 (gap.1.succAbove a),
      ⟨sigma.1, sigma.2, ⟨gap.1, fun a => rfl⟩⟩,
      gap.2⟩⟩

theorem actualAltRidgeOfChainGap_edge {r m : ℕ}
    {label : X1 (r + 1) → X2 m}
    (sigma : X17 label)
    (gap : {j : Fin (r + 1) //
      X63 label (fun a : Fin r => sigma.1.X3 (j.succAbove a))}) :
    X60 (actualAltRidgeOfChainGap sigma gap) sigma := by
  exact ⟨gap.1, fun a => rfl⟩

theorem actualHemisphereAltEdge_gives_gap {r m : ℕ}
    {label : X1 (r + 1) → X2 m}
    {rho : X13 label}
    {sigma : X17 label}
    (hedge : X60 rho sigma) :
    ∃ gap : {j : Fin (r + 1) //
      X63 label (fun a : Fin r => sigma.1.X3 (j.succAbove a))},
      rho = actualAltRidgeOfChainGap sigma gap := by
  rcases hedge with ⟨gap, hgap⟩
  have hdel : X63 label (fun a : Fin r => sigma.1.X3 (gap.succAbove a)) := by
    have hfun :
        (fun a : Fin r => sigma.1.X3 (gap.succAbove a)) = rho.1 := by
      funext a
      exact (hgap a).symm
    rw [hfun]
    exact rho.2.2.2
  refine ⟨⟨gap, hdel⟩, ?_⟩
  apply Subtype.ext
  funext a
  exact hgap a

theorem actualAltRidgeOfChainGap_injective {r m : ℕ}
    {label : X1 (r + 1) → X2 m}
    (sigma : X17 label) :
    Function.Injective (actualAltRidgeOfChainGap sigma) := by
  intro gap eta heq
  apply Subtype.ext
  apply Fin.succAbove_left_injective
  funext a
  apply sigma.1.prefixChain_injective
  have hfun := congrArg Subtype.val heq
  exact congrFun hfun a

noncomputable def actualHemisphereAltIncidentDeletionEquiv {r m : ℕ}
    {label : X1 (r + 1) → X2 m}
    (sigma : X17 label) :
    {rho : X13 label // X60 rho sigma} ≃
      {j : Fin (r + 1) //
        X63 label (fun a : Fin r => sigma.1.X3 (j.succAbove a))} where
  toFun rho :=
    Classical.choose (actualHemisphereAltEdge_gives_gap rho.2)
  invFun gap :=
    ⟨actualAltRidgeOfChainGap sigma gap, actualAltRidgeOfChainGap_edge sigma gap⟩
  left_inv := by
    intro rho
    have hspec := Classical.choose_spec (actualHemisphereAltEdge_gives_gap rho.2)
    apply Subtype.ext
    exact hspec.symm
  right_inv := by
    intro gap
    have hspec :=
      Classical.choose_spec
        (actualHemisphereAltEdge_gives_gap (actualAltRidgeOfChainGap_edge sigma gap))
    apply actualAltRidgeOfChainGap_injective sigma
    exact hspec.symm

theorem actualHemisphereAlt_sigma_degree_card {r m : ℕ}
    {label : X1 (r + 1) → X2 m}
    (sigma : X17 label) :
    Fintype.card
        {rho : X13 label // X60 rho sigma} =
      (X73 label
        (fun i : Fin (r + 1) => sigma.1.X3 i)).card := by
  classical
  have hcongr :=
    Fintype.card_congr (actualHemisphereAltIncidentDeletionEquiv sigma)
  have hdoor :
      Fintype.card
          {j : Fin (r + 1) //
            X63 label (fun a : Fin r => sigma.1.X3 (j.succAbove a))} =
        (X73 label
          (fun i : Fin (r + 1) => sigma.1.X3 i)).card := by
    rw [Fintype.card_subtype]
    rfl
  exact hcongr.trans hdoor

theorem noOppositeLabelSeq_of_chain_of_noComplementary {r m : ℕ}
    {label : X1 (r + 1) → X2 m}
    (hno : X20 label)
    (P : X0 (r + 1)) :
    X77 (fun i : Fin (r + 1) => label (P.X3 i)) := by
  intro i j hcomp
  by_cases hij : i ≤ j
  · exact hno (P.X3 i) (P.X3 j) (P.prefixChain_le hij) hcomp
  · have hji : j ≤ i := le_of_not_ge hij
    have hcomp' :
        label (P.X3 j) = (label (P.X3 i)).neg := by
      apply X2.ext
      · have hp := congrArg X2.positive hcomp
        cases hi : (label (P.X3 i)).positive <;>
          cases hj : (label (P.X3 j)).positive <;>
            simp [X2.neg, hi, hj] at hp ⊢
      · have hidx := congrArg X2.index hcomp
        simpa [X2.neg] using hidx.symm
    exact hno (P.X3 j) (P.X3 i) (P.prefixChain_le hji) hcomp'

theorem actualHemisphereAlt_sigma_odd_degree_iff_top {r m : ℕ}
    {label : X1 (r + 1) → X2 m}
    (hno : X20 label)
    (sigma : X17 label) :
    Odd
        (Fintype.card
          {rho : X13 label //
            X60 rho sigma}) ↔
      X54 sigma := by
  rw [actualHemisphereAlt_sigma_degree_card sigma, X54]
  exact simplex_deletionParity_of_noOpposite
    (label := label) (sigma := fun i : Fin (r + 1) => sigma.1.X3 i)
    (noOppositeLabelSeq_of_chain_of_noComplementary hno sigma.1)

theorem actualHemisphereAltRidge_nonempty_of_boundary_odd {r m : ℕ}
    {label : X1 (r + 1) → X2 m}
    (hboundaryOdd :
      Odd (Fintype.card
        {rho : X13 label //
          X28 rho})) :
    Nonempty (X13 label) := by
  rcases hboundaryOdd with ⟨k, hk⟩
  have hpos :
      0 < Fintype.card
        {rho : X13 label //
          X28 rho} := by
    omega
  obtain ⟨rho⟩ := Fintype.card_pos_iff.mp hpos
  exact ⟨rho.1⟩

noncomputable def actualHemisphereAltRhoDegreeData {r m : ℕ} (hr : 0 < r)
    {label : X1 (r + 1) → X2 m}
    (hR : Nonempty (X13 label)) :
    X47
      (X13 label) (X17 label) where
  edge := X60
  edge_decidable := actualHemisphereAltEdge_decidable
  boundary := X28
  boundary_decidable := actualHemisphereAltBoundary_decidable
  nonempty_R := hR
  degree_card := actualHemisphereAlt_rho_degree_card hr

theorem ball_parity {r m : ℕ} (hr : 0 < r)
    {label : X1 (r + 1) → X2 m}
    (hno : X20 label)
    (hboundaryOdd :
      Odd (Fintype.card
        {rho : X13 label //
          X28 rho})) :
    Odd (Fintype.card
      {sigma : X17 label //
        X54 sigma}) := by
  classical
  let D : X47
      (X13 label) (X17 label) :=
    actualHemisphereAltRhoDegreeData hr
      (actualHemisphereAltRidge_nonempty_of_boundary_odd hboundaryOdd)
  have hmod := D.boundary_top_parity
    (topOdd := X54 (label := label))
    (actualHemisphereAlt_sigma_odd_degree_iff_top hno)
  have hb :
      (Fintype.card
        {rho : X13 label //
          X28 rho} : ZMod 2) = 1 :=
    hboundaryOdd.natCast_zmod_two
  have hbD :
      (Fintype.card
        {rho : X13 label // D.boundary rho} : ZMod 2) = 1 := by
    exact hb
  have ht :
      (Fintype.card
        {sigma : X17 label //
          X54 sigma} : ZMod 2) = 1 := by
    simpa [hbD] using hmod.symm
  exact (ZMod.natCast_eq_one_iff_odd).mp ht

def X49 {r m : ℕ}
    (label : X1 r → X2 m) :=
  {rho : Fin r → X1 r //
    (∃ P : X0 (r + 1), X18 P ∧
      X9 P (Fin.last r) ∧
        ∀ a : Fin r,
          X19 (rho a) = P.X3 ((Fin.last r).succAbove a)) ∧
      X63 label rho}

noncomputable instance equatorActualAltRidge_fintype {r m : ℕ}
    (label : X1 r → X2 m) :
    Fintype (X49 label) := by
  classical
  dsimp [X49]
  infer_instance

noncomputable def equatorBoundaryAltRidgeToEquator {r m : ℕ}
    {label : X1 (r + 1) → X2 m}
    (rho : {rho : X13 label //
      X28 rho}) :
    X49 (X26 label) := by
  classical
  let dropped : Fin r → X1 r :=
    fun a => (X66 r).symm ⟨rho.1.1 a, rho.2 a⟩
  have hrepr :
      ∃ P : X0 (r + 1), X18 P ∧
        X9 P (Fin.last r) ∧
          ∀ a : Fin r,
            X19 (dropped a) =
              P.X3 ((Fin.last r).succAbove a) := by
    rcases rho.1.2.2.1 with ⟨P, hP, gap, hrho⟩
    have hb := (actualHemisphereAltBoundary_iff_represented rho.1 P hP gap hrho).mp rho.2
    rcases hb with ⟨hgap, hcoord⟩
    subst gap
    refine ⟨P, hP, ⟨rfl, hcoord⟩, ?_⟩
    intro a
    calc
      X19 (dropped a) = rho.1.1 a := by
        dsimp [dropped, X66]
        exact equatorEmbed_equatorDrop (rho.1.1 a) (rho.2 a)
      _ = P.X3 ((Fin.last r).succAbove a) := hrho a
  have halt : X63 (X26 label) dropped := by
    rcases rho.1.2.2.2 with ⟨idx, hidx, hset⟩
    refine ⟨idx, hidx, ?_⟩
    ext x
    constructor
    · intro hx
      rcases Finset.mem_image.mp hx with ⟨a, _ha, ha⟩
      have hx' : label (rho.1.1 a) ∈ X51 label rho.1.1 := by
        simp [X51]
      rw [hset] at hx'
      convert hx' using 1
      dsimp [dropped, X26, X66] at ha ⊢
      simpa [equatorEmbed_equatorDrop (rho.1.1 a) (rho.2 a)] using ha.symm
    · intro hx
      have hx' : x ∈ X51 label rho.1.1 := by
        rw [hset]
        exact hx
      rcases Finset.mem_image.mp hx' with ⟨t, _ht, ht⟩
      refine Finset.mem_image.mpr ⟨t, Finset.mem_univ _, ?_⟩
      dsimp [dropped, X26, X66]
      simpa [equatorEmbed_equatorDrop (rho.1.1 t) (rho.2 t)] using ht
  exact ⟨dropped, hrepr, halt⟩

noncomputable def equatorBoundaryAltRidgeFromEquator {r m : ℕ}
    {label : X1 (r + 1) → X2 m}
    (rho : X49 (X26 label)) :
    {rho : X13 label // X28 rho} := by
  classical
  let lifted : Fin r → X1 (r + 1) := fun a => X19 (rho.1 a)
  have hupper : ∀ a : Fin r, X62 (lifted a) := by
    intro a
    exact equator_subset_upperHemisphere (equatorEmbed_mem_equator (rho.1 a))
  have halt : X63 label lifted := by
    rcases rho.2.2 with ⟨idx, hidx, hset⟩
    refine ⟨idx, hidx, ?_⟩
    ext x
    constructor
    · intro hx
      rcases Finset.mem_image.mp hx with ⟨a, _ha, ha⟩
      have hx' :
          X26 label (rho.1 a) ∈
            X51 (X26 label) rho.1 := by
        simp [X51]
      rw [hset] at hx'
      convert hx' using 1
      dsimp [lifted, X26, X66] at ha ⊢
      simpa using ha.symm
    · intro hx
      have hx' :
          x ∈
            X51 (X26 label) rho.1 := by
        rw [hset]
        exact hx
      rcases Finset.mem_image.mp hx' with ⟨t, _ht, ht⟩
      refine Finset.mem_image.mpr ⟨t, Finset.mem_univ _, ?_⟩
      exact ht
  let hactual : X13 label :=
    ⟨lifted, by
      refine ⟨hupper, ?_, halt⟩
      rcases rho.2.1 with ⟨P, hP, _hb, hrepr⟩
      exact ⟨P, hP, ⟨Fin.last r, hrepr⟩⟩⟩
  refine ⟨hactual, ?_⟩
  intro a
  change X87 (X19 (rho.1 a))
  exact equatorEmbed_mem_equator (rho.1 a)

noncomputable def equatorBoundaryAltRidgeEquiv {r m : ℕ}
    (label : X1 (r + 1) → X2 m) :
    {rho : X13 label // X28 rho} ≃
      X49 (X26 label) where
  toFun := equatorBoundaryAltRidgeToEquator
  invFun := equatorBoundaryAltRidgeFromEquator
  left_inv := by
    intro rho
    apply Subtype.ext
    apply Subtype.ext
    funext a
    dsimp [equatorBoundaryAltRidgeToEquator, equatorBoundaryAltRidgeFromEquator]
    exact equatorEmbed_equatorDrop (rho.1.1 a) (rho.2 a)
  right_inv := by
    intro rho
    apply Subtype.ext
    funext a
    dsimp [equatorBoundaryAltRidgeToEquator, equatorBoundaryAltRidgeFromEquator]
    exact equatorDrop_equatorEmbed (rho.1 a)

theorem equatorBoundaryAltCardBridge {r m : ℕ}
    (label : X1 (r + 1) → X2 m) :
    Fintype.card
        {rho : X13 label //
          X28 rho} =
      Fintype.card (X49 (X26 label)) :=
  Fintype.card_congr (equatorBoundaryAltRidgeEquiv label)

theorem labelSeqSet_alternatingLabelOf {k m : ℕ} (idx : Fin k → Fin m) :
    X23 (fun a : Fin k => X8 idx a) = X6 idx := by
  simp [X23, X6]

theorem X21.not_isAltNeg {k m : ℕ} (hk : 0 < k)
    {L : Fin k → X2 m} :
    X21 L → X39 L → False := by
  classical
  rintro ⟨idx, hidx, hsetPos⟩ hneg
  let Lpos : Fin k → X2 m := fun a => X8 idx a
  have hLposSet : X23 Lpos = X23 L := by
    rw [hsetPos]
    exact labelSeqSet_alternatingLabelOf idx
  have hnegPos : X39 Lpos := by
    rcases hneg with ⟨eta, heta, hsetNeg⟩
    exact ⟨eta, heta, hLposSet.trans hsetNeg⟩
  let sgn : Fin k → Bool := fun a => decide (Even a.val)
  have hLpos :
      ∀ a : Fin k, Lpos a = { positive := sgn a, index := idx a } := by
    intro a
    rfl
  have hsgnNeg : X85 sgn :=
    (sortedLabelSeq_isAltNeg_iff_signSeqAltNeg hidx hLpos).mp hnegPos
  let i : Fin k := ⟨0, hk⟩
  have hi := hsgnNeg i
  simp [X85, sgn, i] at hi

theorem X63.not_isAltNeg {k m n : ℕ} (hk : 0 < k)
    {label : X1 n → X2 m}
    {sigma : Fin k → X1 n} :
    X63 label sigma → X86 label sigma → False :=
  X21.not_isAltNeg hk

theorem IsAltPosLabelSeq_neg_iff_isAltNeg {k m : ℕ} {L : Fin k → X2 m} :
    X21 (fun a => (L a).neg) ↔ X39 L := by
  classical
  constructor
  · rintro ⟨idx, hidx, hset⟩
    refine ⟨idx, hidx, ?_⟩
    ext x
    constructor
    · intro hx
      have hxneg : x.neg ∈ X23 (fun a : Fin k => (L a).neg) := by
        rcases Finset.mem_image.mp hx with ⟨a, _ha, ha⟩
        refine Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ?_⟩
        rw [← ha]
      rw [hset] at hxneg
      rcases (by simpa [X6] using hxneg) with ⟨a, ha⟩
      refine Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ?_⟩
      rw [ha]
      simp [X2.neg]
    · intro hx
      rcases Finset.mem_image.mp hx with ⟨a, _ha, ha⟩
      have hxpos : X8 idx a ∈ X6 idx := by
        simp [X6]
      rw [← hset] at hxpos
      rcases Finset.mem_image.mp hxpos with ⟨b, _hb, hb⟩
      refine Finset.mem_image.mpr ⟨b, Finset.mem_univ _, ?_⟩
      rw [← ha]
      have hb' := congrArg X2.neg hb
      apply X2.ext
      · simpa [X2.neg] using congrArg X2.positive hb'
      · simpa [X2.neg] using congrArg X2.index hb'
  · rintro ⟨idx, hidx, hset⟩
    refine ⟨idx, hidx, ?_⟩
    ext x
    constructor
    · intro hx
      rcases Finset.mem_image.mp hx with ⟨a, _ha, ha⟩
      have hxneg : L a ∈ X53 idx := by
        rw [← hset]
        simp [X23]
      rcases (by simpa [X53] using hxneg) with ⟨b, hb⟩
      refine Finset.mem_image.mpr ⟨b, Finset.mem_univ _, ?_⟩
      rw [← ha, ← hb]
      simp [X2.neg, X8]
    · intro hx
      rcases Finset.mem_image.mp hx with ⟨a, _ha, ha⟩
      have hxorig : (X8 idx a).neg ∈ X23 L := by
        rw [hset]
        simp [X53]
      rcases Finset.mem_image.mp hxorig with ⟨b, _hb, hb⟩
      refine Finset.mem_image.mpr ⟨b, Finset.mem_univ _, ?_⟩
      rw [← ha, hb]
      simp [X2.neg, X8]

theorem IsAltNegLabelSeq_neg_iff_isAltPos {k m : ℕ} {L : Fin k → X2 m} :
    X39 (fun a => (L a).neg) ↔ X21 L := by
  constructor
  · intro h
    have h' :=
      (IsAltPosLabelSeq_neg_iff_isAltNeg
        (L := fun a : Fin k => (L a).neg)).mpr h
    simpa [X2.neg] using h'
  · intro h
    apply (IsAltPosLabelSeq_neg_iff_isAltNeg
      (L := fun a : Fin k => (L a).neg)).mp
    simpa [X2.neg] using h

theorem IsAltPos_antipode_iff_isAltNeg {m n : ℕ}
    {label : X1 n → X2 m}
    (hantipodal : ∀ X, label X.X11 = (label X).neg)
    (P : X0 n) :
    X63 label (fun i : Fin n => P.X11.X3 i) ↔
      X86 label (fun i : Fin n => P.X3 i) := by
  have hfun :
      (fun i : Fin n => label (P.X11.X3 i)) =
        fun i : Fin n => (label (P.X3 i)).neg := by
    funext i
    rw [X0.prefixChain_antipode]
    exact hantipodal (P.X3 i)
  change
    X21 (fun i : Fin n => label (P.X11.X3 i)) ↔
      X39 (fun i : Fin n => label (P.X3 i))
  rw [hfun]
  exact IsAltPosLabelSeq_neg_iff_isAltNeg

theorem IsAltNeg_antipode_iff_isAltPos {m n : ℕ}
    {label : X1 n → X2 m}
    (hantipodal : ∀ X, label X.X11 = (label X).neg)
    (P : X0 n) :
    X86 label (fun i : Fin n => P.X11.X3 i) ↔
      X63 label (fun i : Fin n => P.X3 i) := by
  have hfun :
      (fun i : Fin n => label (P.X11.X3 i)) =
        fun i : Fin n => (label (P.X3 i)).neg := by
    funext i
    rw [X0.prefixChain_antipode]
    exact hantipodal (P.X3 i)
  change
    X39 (fun i : Fin n => label (P.X11.X3 i)) ↔
      X21 (fun i : Fin n => label (P.X3 i))
  rw [hfun]
  exact IsAltNegLabelSeq_neg_iff_isAltPos

theorem upperPrefixChain_iff_last_positive {n : ℕ} (P : X0 (n + 1)) :
    X18 P ↔ P.positive (P.order.symm (Fin.last n)) := by
  constructor
  · intro hupper
    by_contra hpos
    exact hupper (P.order.symm (Fin.last n)) (by
      simp [X62, X0.X3,
        X0.X4, X0.X45, hpos])
  · intro hpos i hneg
    have hmem : Fin.last n ∈ (P.X3 i).1.neg := hneg
    simp [X0.X3, X0.X4,
      X0.X45, hpos] at hmem

theorem upperPrefixChain_antipode_iff_not {n : ℕ} (P : X0 (n + 1)) :
    X18 P.X11 ↔ ¬ X18 P := by
  rw [upperPrefixChain_iff_last_positive P.X11,
    upperPrefixChain_iff_last_positive P]
  simp [X0.X11]

@[simp]
theorem finPredOfNotLast_castSucc {r : ℕ} (i : Fin r)
    (h : Fin.castSucc i ≠ Fin.last r) :
    X38 (Fin.castSucc i) h = i := by
  apply Fin.ext
  rfl

noncomputable def X82 {r : ℕ} (e : Equiv.Perm (Fin r)) :
    Equiv.Perm (Fin (r + 1)) where
  toFun i :=
    if hi : i = Fin.last r then
      Fin.last r
    else
      Fin.castSucc (e (X38 i hi))
  invFun i :=
    if hi : i = Fin.last r then
      Fin.last r
    else
      Fin.castSucc (e.symm (X38 i hi))
  left_inv := by
    intro i
    by_cases hi : i = Fin.last r
    · subst i
      simp
    · have hnot :
        Fin.castSucc (e (X38 i hi)) ≠ Fin.last r := by
        exact (Fin.castSucc_lt_last _).ne
      simp [hi, hnot]
  right_inv := by
    intro i
    by_cases hi : i = Fin.last r
    · subst i
      simp
    · have hnot :
        Fin.castSucc (e.symm (X38 i hi)) ≠ Fin.last r := by
        exact (Fin.castSucc_lt_last _).ne
      simp [hi, hnot]

@[simp]
theorem equatorExtendOrder_symm_apply_last {r : ℕ} (e : Equiv.Perm (Fin r)) :
    (X82 e).symm (Fin.last r) = Fin.last r := by
  simp [X82]

@[simp]
theorem equatorExtendOrder_symm_apply_castSucc {r : ℕ} (e : Equiv.Perm (Fin r))
    (i : Fin r) :
    (X82 e).symm (Fin.castSucc i) = Fin.castSucc (e.symm i) := by
  have h : Fin.castSucc i ≠ Fin.last r := (Fin.castSucc_lt_last i).ne
  simp [X82, h]

noncomputable def X40 {r : ℕ}
    (P : X0 r) : X0 (r + 1) where
  order := X82 P.order
  positive := fun i =>
    if hi : i = Fin.last r then true
    else P.positive (X38 i hi)

theorem signedPermutationEquatorExtend_upperPrefixChain {r : ℕ}
    (P : X0 r) :
    X18 (X40 P) := by
  rw [upperPrefixChain_iff_last_positive]
  simp [X40]

theorem signedPermutationEquatorExtend_boundary {r : ℕ}
    (P : X0 r) :
    X9 (X40 P) (Fin.last r) := by
  exact ⟨rfl, by simp [X40]⟩

theorem signedPermutationEquatorExtend_prefixChain_castSucc {r : ℕ}
    (P : X0 r) (i : Fin r) :
    (X40 P).X3 (Fin.castSucc i) =
      X19 (P.X3 i) := by
  apply Subtype.ext
  apply signedSubset_ext_pos_neg
  · ext x
    by_cases hxlast : x = Fin.last r
    · subst x
      simp [X0.X3, X0.X4,
        X0.X55, X25, X19,
        X40]
    · rcases Fin.exists_succAbove_eq hxlast with ⟨y, hy⟩
      have hcast : Fin.castSucc y = x := by
        simpa [Fin.succAbove_last] using hy
      subst x
      simp [X0.X3, X0.X4,
        X0.X55, X25, X19,
        X40, Fin.castSucc_le_castSucc_iff]
  · ext x
    by_cases hxlast : x = Fin.last r
    · subst x
      simp [X0.X3, X0.X4,
        X0.X45, X25, X19,
        X40]
    · rcases Fin.exists_succAbove_eq hxlast with ⟨y, hy⟩
      have hcast : Fin.castSucc y = x := by
        simpa [Fin.succAbove_last] using hy
      subst x
      simp [X0.X3, X0.X4,
        X0.X45, X25, X19,
        X40, Fin.castSucc_le_castSucc_iff]

theorem equatorEmbed_injective {r : ℕ} :
    Function.Injective (@X19 r) := by
  intro X Y h
  exact (X66 r).injective (Subtype.ext h)

theorem signedPermutation_eq_of_prefixChain_eq {n : ℕ}
    (P Q : X0 n)
    (hprefix : ∀ i : Fin n, Q.X3 i = P.X3 i) :
    Q = P := by
  apply X0.ext_order_positive
  · apply Equiv.ext
    intro i
    exact (order_positive_eq_of_prefixChain_eq_of_prev_eq P Q i
      (hprefix i) (fun j _hj => hprefix j)).1
  · funext i
    exact (order_positive_eq_of_prefixChain_eq_of_prev_eq P Q i
      (hprefix i) (fun j _hj => hprefix j)).2

theorem perm_apply_last_of_symm_last {r : ℕ}
    (e : Equiv.Perm (Fin (r + 1)))
    (hcoord : e.symm (Fin.last r) = Fin.last r) :
    e (Fin.last r) = Fin.last r := by
  calc
    e (Fin.last r) = e (e.symm (Fin.last r)) := by rw [hcoord]
    _ = Fin.last r := by simp

theorem perm_apply_castSucc_ne_last_of_symm_last {r : ℕ}
    (e : Equiv.Perm (Fin (r + 1)))
    (hcoord : e.symm (Fin.last r) = Fin.last r) (i : Fin r) :
    e (Fin.castSucc i) ≠ Fin.last r := by
  intro hlast
  have h := congrArg e.symm hlast
  have hcast : Fin.castSucc i = Fin.last r := by
    simpa [hcoord] using h
  exact (Fin.castSucc_lt_last i).ne hcast

theorem perm_symm_apply_castSucc_ne_last_of_symm_last {r : ℕ}
    (e : Equiv.Perm (Fin (r + 1)))
    (hcoord : e.symm (Fin.last r) = Fin.last r) (i : Fin r) :
    e.symm (Fin.castSucc i) ≠ Fin.last r := by
  intro hlast
  have h := congrArg e hlast
  have hcast : Fin.castSucc i = Fin.last r := by
    simpa [perm_apply_last_of_symm_last e hcoord] using h
  exact (Fin.castSucc_lt_last i).ne hcast

noncomputable def X84 {r : ℕ} (e : Equiv.Perm (Fin (r + 1)))
    (hcoord : e.symm (Fin.last r) = Fin.last r) :
    Equiv.Perm (Fin r) where
  toFun i :=
    X38 (e (Fin.castSucc i))
      (perm_apply_castSucc_ne_last_of_symm_last e hcoord i)
  invFun i :=
    X38 (e.symm (Fin.castSucc i))
      (perm_symm_apply_castSucc_ne_last_of_symm_last e hcoord i)
  left_inv := by
    intro i
    apply Fin.castSucc_injective
    calc
      Fin.castSucc
          (X38
            (e.symm
              (Fin.castSucc
                (X38 (e (Fin.castSucc i))
                  (perm_apply_castSucc_ne_last_of_symm_last e hcoord i))))
            (perm_symm_apply_castSucc_ne_last_of_symm_last e hcoord
              (X38 (e (Fin.castSucc i))
                (perm_apply_castSucc_ne_last_of_symm_last e hcoord i)))) =
        e.symm
          (Fin.castSucc
            (X38 (e (Fin.castSucc i))
              (perm_apply_castSucc_ne_last_of_symm_last e hcoord i))) := by
          rw [castSucc_finPredOfNotLast]
      _ = e.symm (e (Fin.castSucc i)) := by
          rw [castSucc_finPredOfNotLast]
      _ = Fin.castSucc i := by simp
  right_inv := by
    intro i
    apply Fin.castSucc_injective
    calc
      Fin.castSucc
          (X38
            (e
              (Fin.castSucc
                (X38 (e.symm (Fin.castSucc i))
                  (perm_symm_apply_castSucc_ne_last_of_symm_last e hcoord i))))
            (perm_apply_castSucc_ne_last_of_symm_last e hcoord
              (X38 (e.symm (Fin.castSucc i))
                (perm_symm_apply_castSucc_ne_last_of_symm_last e hcoord i)))) =
        e
          (Fin.castSucc
            (X38 (e.symm (Fin.castSucc i))
              (perm_symm_apply_castSucc_ne_last_of_symm_last e hcoord i))) := by
          rw [castSucc_finPredOfNotLast]
      _ = e (e.symm (Fin.castSucc i)) := by
          rw [castSucc_finPredOfNotLast]
      _ = Fin.castSucc i := by simp

@[simp]
theorem equatorDropOrder_symm_apply_castSucc {r : ℕ}
    (e : Equiv.Perm (Fin (r + 1)))
    (hcoord : e.symm (Fin.last r) = Fin.last r) (i : Fin r) :
    Fin.castSucc ((X84 e hcoord).symm i) =
      e.symm (Fin.castSucc i) := by
  dsimp [X84]
  rw [castSucc_finPredOfNotLast]

noncomputable def X61 {r : ℕ}
    (P : X0 (r + 1))
    (hcoord : P.order.symm (Fin.last r) = Fin.last r) :
    X0 r where
  order := X84 P.order hcoord
  positive := fun i => P.positive (Fin.castSucc i)

theorem signedPermutationEquatorDrop_prefixChain_castSucc {r : ℕ}
    (P : X0 (r + 1))
    (hcoord : P.order.symm (Fin.last r) = Fin.last r) (i : Fin r) :
    X19 ((X61 P hcoord).X3 i) =
      P.X3 (Fin.castSucc i) := by
  apply Subtype.ext
  apply signedSubset_ext_pos_neg
  · ext x
    by_cases hxlast : x = Fin.last r
    · subst x
      simp [X0.X3, X0.X4,
        X0.X55, X25, X19,
        X61, hcoord]
    · rcases Fin.exists_succAbove_eq hxlast with ⟨y, hy⟩
      have hcast : Fin.castSucc y = x := by
        simpa [Fin.succAbove_last] using hy
      subst x
      have hleiff :
          ((X84 P.order hcoord).symm y ≤ i) ↔
            P.order.symm (Fin.castSucc y) ≤ Fin.castSucc i := by
        constructor
        · intro hle
          rw [← equatorDropOrder_symm_apply_castSucc P.order hcoord y]
          exact Fin.castSucc_le_castSucc_iff.mpr hle
        · intro hle
          apply Fin.castSucc_le_castSucc_iff.mp
          rwa [equatorDropOrder_symm_apply_castSucc P.order hcoord y]
      simp [X0.X3, X0.X4,
        X0.X55, X25, X19,
        X61, hleiff]
  · ext x
    by_cases hxlast : x = Fin.last r
    · subst x
      simp [X0.X3, X0.X4,
        X0.X45, X25, X19,
        X61, hcoord]
    · rcases Fin.exists_succAbove_eq hxlast with ⟨y, hy⟩
      have hcast : Fin.castSucc y = x := by
        simpa [Fin.succAbove_last] using hy
      subst x
      have hleiff :
          ((X84 P.order hcoord).symm y ≤ i) ↔
            P.order.symm (Fin.castSucc y) ≤ Fin.castSucc i := by
        constructor
        · intro hle
          rw [← equatorDropOrder_symm_apply_castSucc P.order hcoord y]
          exact Fin.castSucc_le_castSucc_iff.mpr hle
        · intro hle
          apply Fin.castSucc_le_castSucc_iff.mp
          rwa [equatorDropOrder_symm_apply_castSucc P.order hcoord y]
      simp [X0.X3, X0.X4,
        X0.X45, X25, X19,
        X61, hleiff]

def X48 {r m : ℕ}
    (label : X1 r → X2 m) :=
  {P : X0 r // X63 label (fun i : Fin r => P.X3 i)}

noncomputable instance fullAltPosChain_fintype {r m : ℕ}
    (label : X1 r → X2 m) :
    Fintype (X48 label) := by
  classical
  dsimp [X48]
  infer_instance

noncomputable def fullAltPosToEquatorActualAltRidge {r m : ℕ}
    {label : X1 r → X2 m}
    (P : X48 label) :
    X49 label := by
  classical
  refine ⟨fun i : Fin r => P.1.X3 i, ?_, P.2⟩
  refine ⟨X40 P.1,
    signedPermutationEquatorExtend_upperPrefixChain P.1,
    signedPermutationEquatorExtend_boundary P.1, ?_⟩
  intro a
  simpa [Fin.succAbove_last] using
    (signedPermutationEquatorExtend_prefixChain_castSucc P.1 a).symm

noncomputable def equatorActualAltRidgeToFullAltPos {r m : ℕ}
    {label : X1 r → X2 m}
    (rho : X49 label) :
    X48 label := by
  classical
  let P : X0 (r + 1) := Classical.choose rho.2.1
  have hspec :
      X18 P ∧ X9 P (Fin.last r) ∧
        ∀ a : Fin r,
          X19 (rho.1 a) = P.X3 ((Fin.last r).succAbove a) :=
    Classical.choose_spec rho.2.1
  let Q : X0 r := X61 P hspec.2.1.2
  have hprefix : ∀ a : Fin r, Q.X3 a = rho.1 a := by
    intro a
    apply equatorEmbed_injective
    calc
      X19 (Q.X3 a) = P.X3 (Fin.castSucc a) := by
        exact signedPermutationEquatorDrop_prefixChain_castSucc P hspec.2.1.2 a
      _ = P.X3 ((Fin.last r).succAbove a) := by
        simp [Fin.succAbove_last]
      _ = X19 (rho.1 a) := (hspec.2.2 a).symm
  refine ⟨Q, ?_⟩
  have hfun : (fun i : Fin r => Q.X3 i) = rho.1 := by
    funext i
    exact hprefix i
  simpa [hfun] using rho.2.2

theorem equatorActualAltRidgeToFullAltPos_prefixChain {r m : ℕ}
    {label : X1 r → X2 m}
    (rho : X49 label) (i : Fin r) :
    (equatorActualAltRidgeToFullAltPos rho).1.X3 i = rho.1 i := by
  classical
  unfold equatorActualAltRidgeToFullAltPos
  dsimp
  let P : X0 (r + 1) := Classical.choose rho.2.1
  have hspec :
      X18 P ∧ X9 P (Fin.last r) ∧
        ∀ a : Fin r,
          X19 (rho.1 a) = P.X3 ((Fin.last r).succAbove a) :=
    Classical.choose_spec rho.2.1
  apply equatorEmbed_injective
  calc
    X19 ((X61 P hspec.2.1.2).X3 i) =
        P.X3 (Fin.castSucc i) := by
      exact signedPermutationEquatorDrop_prefixChain_castSucc P hspec.2.1.2 i
    _ = P.X3 ((Fin.last r).succAbove i) := by
      simp [Fin.succAbove_last]
    _ = X19 (rho.1 i) := (hspec.2.2 i).symm

noncomputable def equatorActualAltRidgeEquivFullAltPos {r m : ℕ}
    (label : X1 r → X2 m) :
    X49 label ≃ X48 label where
  toFun := equatorActualAltRidgeToFullAltPos
  invFun := fullAltPosToEquatorActualAltRidge
  left_inv := by
    intro rho
    apply Subtype.ext
    funext i
    exact equatorActualAltRidgeToFullAltPos_prefixChain rho i
  right_inv := by
    intro P
    apply Subtype.ext
    apply signedPermutation_eq_of_prefixChain_eq P.1
    intro i
    simpa [fullAltPosToEquatorActualAltRidge] using
      equatorActualAltRidgeToFullAltPos_prefixChain
        (fullAltPosToEquatorActualAltRidge P) i

theorem equatorActualAlt_card_eq_full_alt_pos {r m : ℕ}
    (label : X1 r → X2 m) :
    Fintype.card (X49 label) =
      Fintype.card (X48 label) :=
  Fintype.card_congr (equatorActualAltRidgeEquivFullAltPos label)

noncomputable def upperTopToFullAltPos {r m : ℕ}
    {label : X1 (r + 1) → X2 m}
    (hantipodal : ∀ X, label X.X11 = (label X).neg)
    (sigma : {sigma : X17 label //
      X54 sigma}) :
    X48 label := by
  classical
  let P : X0 (r + 1) := sigma.1.1
  by_cases hpos : X63 label (fun i : Fin (r + 1) => P.X3 i)
  · exact ⟨P, hpos⟩
  · have hneg : X86 label (fun i : Fin (r + 1) => P.X3 i) := by
      rcases sigma.2 with h | h
      · exact False.elim (hpos h)
      · exact h
    exact ⟨P.X11, (IsAltPos_antipode_iff_isAltNeg hantipodal P).mpr hneg⟩

noncomputable def fullAltPosToUpperTop {r m : ℕ}
    {label : X1 (r + 1) → X2 m}
    (hantipodal : ∀ X, label X.X11 = (label X).neg)
    (P : X48 label) :
    {sigma : X17 label // X54 sigma} := by
  classical
  by_cases hupper : X18 P.1
  · exact ⟨⟨P.1, hupper⟩, Or.inl P.2⟩
  · have hupperAnti : X18 P.1.X11 :=
      (upperPrefixChain_antipode_iff_not P.1).mpr hupper
    have hnegAnti :
        X86 label (fun i : Fin (r + 1) => P.1.X11.X3 i) :=
      (IsAltNeg_antipode_iff_isAltPos hantipodal P.1).mpr P.2
    exact ⟨⟨P.1.X11, hupperAnti⟩, Or.inr hnegAnti⟩

noncomputable def upperTopEquivFullAltPos {r m : ℕ}
    {label : X1 (r + 1) → X2 m}
    (hantipodal : ∀ X, label X.X11 = (label X).neg) :
    {sigma : X17 label // X54 sigma} ≃
      X48 label where
  toFun := upperTopToFullAltPos hantipodal
  invFun := fullAltPosToUpperTop hantipodal
  left_inv := by
    intro sigma
    classical
    dsimp [upperTopToFullAltPos, fullAltPosToUpperTop]
    let P : X0 (r + 1) := sigma.1.1
    have hupper : X18 P := sigma.1.2
    by_cases hpos : X63 label (fun i : Fin (r + 1) => P.X3 i)
    · simp [P, hpos, hupper] <;> rfl
    · have hnotUpperAnti : ¬ X18 P.X11 := by
        intro h
        exact (upperPrefixChain_antipode_iff_not P).mp h hupper
      simp [P, hpos, hnotUpperAnti]
      apply Subtype.ext
      apply Subtype.ext
      exact X0.antipode_involutive P
  right_inv := by
    intro P
    classical
    dsimp [upperTopToFullAltPos, fullAltPosToUpperTop]
    by_cases hupper : X18 P.1
    · have hposP : X63 label (fun i : Fin (r + 1) => P.1.X3 i) := P.2
      simp [hupper, hposP] <;> rfl
    · have hupperAnti : X18 P.1.X11 :=
        (upperPrefixChain_antipode_iff_not P.1).mpr hupper
      have hnotPosAnti :
          ¬ X63 label (fun i : Fin (r + 1) => P.1.X11.X3 i) := by
        intro hposAnti
        have hnegP :
            X86 label (fun i : Fin (r + 1) => P.1.X3 i) :=
          (IsAltPos_antipode_iff_isAltNeg hantipodal P.1).mp hposAnti
        exact X63.not_isAltNeg (Nat.succ_pos r) P.2 hnegP
      simp [hupper, hupperAnti, hnotPosAnti]
      apply Subtype.ext
      exact X0.antipode_involutive P.1

theorem upper_top_card_eq_full_alt_pos {r m : ℕ}
    {label : X1 (r + 1) → X2 m}
    (hantipodal : ∀ X, label X.X11 = (label X).neg) :
    Fintype.card
        {sigma : X17 label // X54 sigma} =
      Fintype.card (X48 label) :=
  Fintype.card_congr (upperTopEquivFullAltPos hantipodal)

theorem IsAltPos_one_iff_positiveAlternatingPrefixLabels {m : ℕ}
    (label : X1 1 → X2 m)
    (P : X0 1) :
    X63 label (fun i : Fin 1 => P.X3 i) ↔
      X32 label P := by
  classical
  constructor
  · rintro ⟨idx, _hidx, hset⟩
    refine ⟨?_, ?_⟩
    · intro a b hab
      fin_cases a
      fin_cases b
      omega
    · intro i
      fin_cases i
      have hmem :
          label (P.X3 0) ∈
            X6 idx := by
        have hmemSimplex :
            label (P.X3 0) ∈
              X51 label (fun i : Fin 1 => P.X3 i) := by
          simp [X51]
        simpa [hset] using hmemSimplex
      have hlabel :
          label (P.X3 0) = X8 idx 0 := by
        simpa [X6] using hmem
      simpa [X8] using
        congrArg X2.positive hlabel
  · rintro ⟨hstrict, hsign⟩
    refine ⟨fun i : Fin 1 => (label (P.X3 i)).index, hstrict, ?_⟩
    have hlabel :
        label (P.X3 0) =
          X8
            (fun i : Fin 1 => (label (P.X3 i)).index) 0 := by
      apply X2.ext
      · simpa [X8] using hsign 0
      · rfl
    ext x
    constructor
    · intro hx
      have hx0 : x = label (P.X3 0) := by
        simpa [X51] using hx
      rw [hx0]
      simp [X6, hlabel]
    · intro hx
      have hx0 :
          x =
            X8
              (fun i : Fin 1 => (label (P.X3 i)).index) 0 := by
        simpa [X6] using hx
      rw [hx0]
      simp [X51, hlabel]

noncomputable def fullAltPosChainEquivPositiveAlternatingPrefixLabelChains_one
    {m : ℕ} (label : X1 1 → X2 m) :
    X48 label ≃
      {P : X0 1 // P ∈ X16 label} where
  toFun P :=
    ⟨P.1, by
      classical
      have hpos :
          X32 label P.1 :=
        (IsAltPos_one_iff_positiveAlternatingPrefixLabels label P.1).mp P.2
      simpa [X16, hpos]⟩
  invFun P :=
    ⟨P.1, by
      classical
      apply (IsAltPos_one_iff_positiveAlternatingPrefixLabels label P.1).mpr
      have hmem := P.2
      change P.1 ∈
        (Finset.univ.filter fun P : X0 1 =>
          X32 label P) at hmem
      exact (Finset.mem_filter.mp hmem).2⟩
  left_inv := by
    intro P
    rfl
  right_inv := by
    intro P
    rfl

theorem fullAltPosChain_card_eq_positiveAlternatingPrefixLabelChains_one
    {m : ℕ} (label : X1 1 → X2 m) :
    Fintype.card (X48 label) =
      (X16 label).card := by
  calc
    Fintype.card (X48 label) =
        Fintype.card
          {P : X0 1 // P ∈ X16 label} :=
      Fintype.card_congr
        (fullAltPosChainEquivPositiveAlternatingPrefixLabelChains_one label)
    _ = (X16 label).card := by
      rw [Fintype.card_subtype]
      simp

theorem fullAltPosChain_one_odd {m : ℕ} (hm : 1 ≤ m)
    {label : X1 1 → X2 m}
    (hantipodal : ∀ X, label X.X11 = (label X).neg)
    (hno : X20 label) :
    Odd (Fintype.card (X48 label)) := by
  have hposOdd :=
    (kyFanParityStatement_one (m := m) hm) (by omega) hm
      label hantipodal hno
  rw [fullAltPosChain_card_eq_positiveAlternatingPrefixLabelChains_one]
  exact hposOdd

theorem fan_sphere_parity :
    ∀ r m : ℕ,
      1 ≤ r →
        r ≤ m →
          ∀ label : X1 r → X2 m,
            (∀ X, label X.X11 = (label X).neg) →
              X20 label →
                Odd (Fintype.card (X48 label)) := by
  intro r
  induction r with
  | zero =>
      intro m hr _hm _label _hantipodal _hno
      omega
  | succ r ih =>
      cases r with
      | zero =>
          intro m _hr hm label hantipodal hno
          exact fullAltPosChain_one_odd hm hantipodal hno
      | succ r =>
          intro m _hr hm label hantipodal hno
          let labelEq : X1 (r + 1) → X2 m :=
            X26 label
          have heqOdd :
              Odd (Fintype.card (X48 labelEq)) := by
            exact ih m (by omega) (by omega) labelEq
              (equatorRestrictedLabelOf_antipodal hantipodal)
              (equatorRestrictedLabelOf_noComplementary hno)
          have hboundaryOdd :
              Odd (Fintype.card
                {rho : X13 label //
                  X28 rho}) := by
            have hboundaryCard := equatorBoundaryAltCardBridge label
            have heqCard := equatorActualAlt_card_eq_full_alt_pos labelEq
            rw [hboundaryCard, heqCard]
            exact heqOdd
          have htopOdd :
              Odd (Fintype.card
                {sigma : X17 label //
                  X54 sigma}) :=
            ball_parity (hr := by omega) hno hboundaryOdd
          rw [upper_top_card_eq_full_alt_pos hantipodal] at htopOdd
          exact htopOdd

theorem strictMono_fin_self_eq_id {d : ℕ} {idx : Fin d → Fin d}
    (hidx : StrictMono idx) :
    idx = fun i => i := by
  funext i
  exact le_antisymm (StrictMono.le_id hidx i) (StrictMono.id_le hidx i)

theorem IsAltPos_iff_label_set_A {d : ℕ}
    {label : X1 d → X2 d}
    {rho : Fin d → X1 d} :
    X63 label rho ↔
      ∀ a : Fin d, ∃ t : Fin d, label (rho t) = X30 a := by
  classical
  constructor
  · rintro ⟨idx, hidx, hset⟩ a
    have hidxId : idx = fun i : Fin d => i :=
      strictMono_fin_self_eq_id hidx
    subst idx
    have hmemAlt :
        X30 a ∈
          X6 (fun i : Fin d => i) := by
      simp [X6, X8, X30]
    have hmemSimplex :
        X30 a ∈ X51 label rho := by
      simpa [hset] using hmemAlt
    rcases (by simpa [X51] using hmemSimplex) with ⟨t, ht⟩
    exact ⟨t, ht⟩
  · intro hA
    refine ⟨fun i : Fin d => i, (fun _ _ h => h), ?_⟩
    have hsubset :
        X6 (fun i : Fin d => i) ⊆
          X51 label rho := by
      intro x hx
      rcases (by simpa [X6] using hx) with ⟨a, ha⟩
      rcases hA a with ⟨t, ht⟩
      refine Finset.mem_image.mpr ⟨t, Finset.mem_univ _, ?_⟩
      rw [← ha]
      simpa [X8, X30] using ht
    have hsimplexCard :
        (X51 label rho).card ≤ d := by
      dsimp [X51]
      calc
        (Finset.univ.image fun a : Fin d => label (rho a)).card ≤
            (Finset.univ : Finset (Fin d)).card :=
          Finset.card_image_le
        _ = d := by simp
    have hAltCard :
        (X6 (fun i : Fin d => i)).card = d :=
      alternatingLabelSetOf_card (Function.injective_id)
    have hcard :
        (X51 label rho).card ≤
          (X6 (fun i : Fin d => i)).card := by
      simpa [hAltCard] using hsimplexCard
    exact (Finset.eq_of_subset_of_card_le hsubset hcard).symm

noncomputable def equatorActualARidgeEquivEquatorActualAltRidge {d : ℕ}
    (label : X1 d → X2 d) :
    X67 label ≃ X49 label where
  toFun rho :=
    ⟨rho.1, rho.2.1, (IsAltPos_iff_label_set_A).mpr rho.2.2⟩
  invFun rho :=
    ⟨rho.1, rho.2.1, (IsAltPos_iff_label_set_A).mp rho.2.2⟩
  left_inv := by
    intro rho
    rfl
  right_inv := by
    intro rho
    rfl

theorem equatorActualARidge_card_eq_full_alt_pos {d : ℕ}
    (label : X1 d → X2 d) :
    Fintype.card (X67 label) =
      Fintype.card (X48 label) := by
  calc
    Fintype.card (X67 label) =
        Fintype.card (X49 label) :=
      Fintype.card_congr (equatorActualARidgeEquivEquatorActualAltRidge label)
    _ = Fintype.card (X48 label) :=
      equatorActualAlt_card_eq_full_alt_pos label

theorem kyFan_parity_step_from_rho_sigma_data
    {R S : Type*} [Fintype R] [Fintype S]
    (D : X47 R S)
    (topAlternating : S → Prop) [DecidablePred topAlternating]
    (hs :
      ∀ s : S,
        (Odd (Fintype.card {r : R // D.edge r s}) ↔ topAlternating s))
    (hboundary :
      Odd (Fintype.card {r : R // D.boundary r})) :
    Odd (Fintype.card {s : S // topAlternating s}) := by
  have hmod := D.boundary_top_parity topAlternating hs
  have hb : (Fintype.card {r : R // D.boundary r} : ZMod 2) = 1 :=
    hboundary.natCast_zmod_two
  have ht : (Fintype.card {s : S // topAlternating s} : ZMod 2) = 1 := by
    simpa [hb] using hmod.symm
  exact (ZMod.natCast_eq_one_iff_odd).mp ht

theorem final_reduction_from_label_set_A_graph
    {R M : Type*} [Fintype R] [Fintype M]
    (D : X47 R M)
    (oneDoor : M → Prop) [DecidablePred oneDoor]
    (hm :
      ∀ m : M,
        (Odd (Fintype.card {r : R // D.edge r m}) ↔ oneDoor m))
    (hboundaryOdd : Odd (Fintype.card {r : R // D.boundary r})) :
    ∃ m : M, oneDoor m := by
  have hodd : Odd (Fintype.card {m : M // oneDoor m}) :=
    kyFan_parity_step_from_rho_sigma_data D oneDoor hm hboundaryOdd
  have hpos : 0 < Fintype.card {m : M // oneDoor m} := by
    rcases hodd with ⟨a, ha⟩
    omega
  obtain ⟨m⟩ := Fintype.card_pos_iff.mp hpos
  exact ⟨m.1, m.2⟩

theorem actualHemisphereA_boundary_odd_gives_prefixChain_complementary_pair {d : ℕ}
    (hd : 0 < d)
    {label : X1 (d + 1) → X2 d}
    (hboundaryOdd :
      Odd (Fintype.card
        {rho : X15 label //
          X42 rho})) :
    ∃ P : X0 (d + 1), ∃ i j : Fin (d + 1), i < j ∧
      (label (P.X3 i)).index = (label (P.X3 j)).index ∧
      (label (P.X3 i)).positive ≠ (label (P.X3 j)).positive := by
  classical
  let D : X47
      (X15 label) (X27 label) :=
    actualHemisphereRhoDegreeData hd
      (actualHemisphereARidge_nonempty_of_boundary_odd hboundaryOdd)
  obtain ⟨sigma, hsigmaOneDoor⟩ :=
    final_reduction_from_label_set_A_graph
      (D := D)
      (oneDoor := X74 (label := label))
      (hm := actualHemisphereA_sigma_odd_degree_iff_oneDoor)
      hboundaryOdd
  rcases sigma.2.2 with ⟨gap, hgap⟩
  have hdoorExtra :
      X7
        (fun i => label (sigma.1.X3 i)) gap := by
    intro a
    rcases hgap a with ⟨t, ht⟩
    exact ⟨gap.succAbove t, Fin.succAbove_ne gap t, ht⟩
  have hdoorCard :
      (X46 (fun i => label (sigma.1.X3 i))).card = 1 := by
    simpa [X74] using hsigmaOneDoor
  obtain ⟨i, j, hij, hidx, hsign⟩ :=
    sigmaDoorSet_card_one_gives_prefixChain_complementary_pair_of_door
      (label := label) (P := sigma.1) (extra := gap)
      hdoorExtra hdoorCard
  exact ⟨sigma.1, i, j, hij, hidx, hsign⟩

def ActualHemisphereBoundaryOddStatement (d : ℕ) : Prop :=
  ∀ label : X1 (d + 1) → X2 d,
    (∀ X, label X.X11 = (label X).neg) →
      X20 label →
        Odd (Fintype.card
          {rho : X15 label //
            X42 rho})

def EquatorBoundaryCardBridgeStatement (d : ℕ) : Prop :=
  ∀ label : X1 (d + 1) → X2 d,
    (∀ X, label X.X11 = (label X).neg) →
      X20 label →
        Fintype.card
            {rho : X15 label //
              X42 rho} =
          Fintype.card (X67 (X52 label))

theorem equatorBoundaryCardBridge (d : ℕ) :
    EquatorBoundaryCardBridgeStatement d := by
  intro label _hantipodal _hno
  exact Fintype.card_congr (equatorBoundaryARidgeEquiv label)

theorem actualHemisphereBoundaryOdd_of_equator_card_bridge {d : ℕ}
    (hKy : X69 d)
    (hbridge : EquatorBoundaryCardBridgeStatement d) :
    ActualHemisphereBoundaryOddStatement d := by
  intro label hantipodal hno
  have hodd :=
    equatorRestrictedLabel_unordered_odd hKy hantipodal hno
  have hcard := hbridge label hantipodal hno
  simpa [hcard] using hodd

theorem tuckerLemmaStatement_succ_of_actualHemisphere_boundary_odd {d : ℕ}
    (hd : 0 < d)
    (hboundaryOdd : ActualHemisphereBoundaryOddStatement d) :
    X68 (d + 1) := by
  apply tuckerLemmaStatement_of_chain_complementary_of_no_complementary
  intro label hantipodal hno
  exact actualHemisphereA_boundary_odd_gives_prefixChain_complementary_pair hd
    (hboundaryOdd label hantipodal hno)

theorem tuckerLemmaStatement_succ_of_equator_boundary_card_bridge {d : ℕ}
    (hd : 1 ≤ d) (hKy : X69 d)
    (hbridge : EquatorBoundaryCardBridgeStatement d) :
    X68 (d + 1) :=
  tuckerLemmaStatement_succ_of_actualHemisphere_boundary_odd hd
    (actualHemisphereBoundaryOdd_of_equator_card_bridge hKy hbridge)

theorem tuckerLemma_pos_of_kyFanUnordered
    (hKy : ∀ d : ℕ, 1 ≤ d → X69 d) :
    ∀ n : ℕ, 1 ≤ n → X68 n := by
  intro n hn
  cases n with
  | zero =>
      omega
  | succ d =>
      cases d with
      | zero =>
          exact tuckerLemmaStatement_one
      | succ e =>
          exact tuckerLemmaStatement_succ_of_equator_boundary_card_bridge
            (d := e + 1) (by omega) (hKy (e + 1) (by omega))
            (equatorBoundaryCardBridge (e + 1))

theorem kyFanUnordered_all :
    ∀ d : ℕ, 1 ≤ d → X69 d := by
  intro d hd label hantipodal hno
  have hfull :
      Odd (Fintype.card (X48 label)) :=
    fan_sphere_parity d d hd le_rfl label hantipodal hno
  rw [equatorActualARidge_card_eq_full_alt_pos label]
  exact hfull

theorem tuckerLemma_pos :
    ∀ n : ℕ, 1 ≤ n → X68 n :=
  tuckerLemma_pos_of_kyFanUnordered kyFanUnordered_all

end ProofsInTheBook.Chapter39

namespace MillerBushy

open ProofsInTheBook.Chapter39

lemma kneser_bound : KneserBound := by
  classical
  intro k m hk color
  let n := 2*k+m
  have hn : 2*k ≤ n := by dsimp [n]; omega
  have lower := kneser_chromatic_lower_bound_from_tucker_matousek n k hk hn
    (tuckerLemma_pos n (by dsimp [n]; omega))
  by_contra! h
  let lift : Fin m ↪ Fin (n - 2*k + 1) := Fin.castLEEmb (by dsimp [n]; omega)
  apply lower
  refine ⟨fun A => lift (color A), fun A B hab hc => ?_⟩
  exact h A B (lift.injective hc) hab.2

end MillerBushy

theorem OMA.solution : type_of% @OMA.S_mo_199408.main := by
  exact MillerBushy.miller_of_kneser MillerBushy.kneser_bound
