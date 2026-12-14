import OMAReductions.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H2_R1
import Mathlib

/-! Alspach even -/

namespace A
open SimpleGraph Multiset AlspachConjecture
open scoped Classical
abbrev Ὓ := Multiset
abbrev ὜ := Finset
abbrev Ὕ := List
abbrev ὞ := Sym2
abbrev Ὗ := Option
abbrev ὠ := Bool
abbrev ὡ := DecidableEq
abbrev ὢ := Fintype
abbrev ὣ := SimpleGraph
abbrev ὤ := completeGraph
abbrev ὥ : type_of% @SimpleGraph.Cycle := @SimpleGraph.Cycle
abbrev ὦ : type_of% @SimpleGraph.Cycle.length := @SimpleGraph.Cycle.length
abbrev ὧ : type_of% @Equiv.Perm := @Equiv.Perm
abbrev Ὠ : type_of% @Function.Involutive := @Function.Involutive
abbrev Ὡ : type_of% @Relation.EqvGen := @Relation.EqvGen
abbrev Ὢ : type_of% @Prod.fst := @Prod.fst
abbrev Ὣ : type_of% @congrArg := @congrArg
abbrev Ὤ : type_of% @Sum.elim := @Sum.elim
abbrev Ὥ : type_of% @Fin.last := @Fin.last
abbrev Ὦ : type_of% @Fin.cast := @Fin.cast
abbrev Ὧ : type_of% @finRotate := @finRotate
abbrev ὰ : type_of% @Function.Embedding.inr := @Function.Embedding.inr
lemma ά : type_of% @Sym2.eq_swap := @Sym2.eq_swap
lemma ὲ : type_of% @Sym2.ind := @Sym2.ind
lemma έ : type_of% @Equiv.swap_apply_of_ne_of_ne := @Equiv.swap_apply_of_ne_of_ne
lemma ὴ : type_of% @Multiset.nodup_iff_count_eq_one := @Multiset.nodup_iff_count_eq_one
lemma ή : type_of% @Multiset.nodup_iff_count_le_one := @Multiset.nodup_iff_count_le_one
lemma ὶ : type_of% @Multiset.map_congr := @Multiset.map_congr
lemma ί : type_of% @Multiset.induction_on := @Multiset.induction_on
lemma ὸ : type_of% @List.nodup_append := @List.nodup_append
lemma ό : type_of% @List.nodup_map_iff := @List.nodup_map_iff
lemma ὺ : type_of% @List.mem_of_mem_tail := @List.mem_of_mem_tail
lemma ύ : type_of% @List.toFinset_card_of_nodup := @List.toFinset_card_of_nodup
lemma ὼ : type_of% @List.exists_cons_of_ne_nil := @List.exists_cons_of_ne_nil
lemma ώ : type_of% @List.mem_cons_of_mem := @List.mem_cons_of_mem
lemma ὾ : type_of% @List.map_eq_cons_iff := @List.map_eq_cons_iff
lemma ὿ : type_of% @Finset.sum_insert := @Finset.sum_insert
lemma ᾀ : type_of% @Finset.sum_add_distrib := @Finset.sum_add_distrib
lemma ᾁ : type_of% @Finset.sum_filter := @Finset.sum_filter
lemma ᾂ : type_of% @Finset.inter_subset_right := @Finset.inter_subset_right
lemma ᾃ : type_of% @Finset.inter_subset_left := @Finset.inter_subset_left
lemma ᾄ : type_of% @Finset.induction := @Finset.induction
lemma ᾅ : type_of% @List.nodup_cons := @List.nodup_cons
lemma ᾆ : type_of% @List.mem_toFinset := @List.mem_toFinset
lemma ᾇ : type_of% @List.mem_map := @List.mem_map
lemma ᾈ : type_of% @List.mem_cons := @List.mem_cons
lemma ᾉ : type_of% @List.mem_flatMap := @List.mem_flatMap
lemma ᾊ : type_of% @List.all_eq_true := @List.all_eq_true
lemma ᾋ : type_of% @SimpleGraph.mem_edgeFinset := @SimpleGraph.mem_edgeFinset
lemma ᾌ : type_of% @Multiset.count_eq_zero := @Multiset.count_eq_zero
lemma ᾍ : type_of% @Multiset.map_add := @Multiset.map_add
lemma ᾎ : type_of% @Multiset.count_add := @Multiset.count_add
lemma ᾏ : type_of% @Multiset.singleton_add := @Multiset.singleton_add
lemma ᾐ : type_of% @Bool.and_eq_true := @Bool.and_eq_true
lemma ᾑ : type_of% @Function.comp_def := @Function.comp_def
lemma ᾒ : type_of% @List.map_map := @List.map_map
lemma ᾓ : type_of% @List.map_cons := @List.map_cons
lemma ᾔ : type_of% @decide_eq_true_eq := @decide_eq_true_eq
abbrev ᾕ := Fin
section
variable {V : Type*} [ὡ V]
abbrev Ì (V : Type*) := Ὓ (ὥ (ὤ V))
def Â (P : Ì V) : Ὓ (὞ V) := P.bind λ C => (C.edges : Ὓ (὞ V))
abbrev î (V : Type*) [ὢ V] [ὡ V] : Ὓ (὞ V) := (ὤ V).edgeFinset.val
def ĵ (M : Ὓ (὞ V)) : Prop :=
  ∃ mate : V → V, Ὠ mate ∧ (∀ a, mate a ≠ a) ∧
    ∀ a b, M.count s(a,b) = if mate a = b then 1 else 0
def ἓ (A B : Ὓ (὞ V)) : Prop := ∃ M, ĵ M ∧ A + M = B
def Æ (V : Type*) [ὢ V] [ὡ V] : Set (Ὓ (὞ V)) := {A | ἓ A (î V)}
lemma Ģ [ὢ V] {A : Ὓ (὞ V)} (h : A ∈ Æ V) : A ≤ î V := by
  obtain ⟨M,_,h⟩ := h; exact h ▸ Multiset.le_add_right ..
end
def û {V : Type*} (b : Ὕ (V × V)) : Ὕ V :=
  b.flatMap λ p => [p.1, p.2]
section
variable {V : Type*} [ὢ V] (G : ὣ V) [DecidableRel G.Adj]
lemma Ŝ (H : G.Connected) (A : ∀ v, G.degree v ≤ 2)
    (x : V) (K : G.degree x = 1) : ∃! y, y ≠ x ∧ G.degree y = 1 := by
  let j := Finset.univ.filter (λ v => G.degree v = 1)
  have M := H.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← G.edgeFinset_card] at M
  have B := Finset.sum_le_sum (s := Finset.univ) (λ v _ =>
    show G.degree v + (if G.degree v = 1 then 1 else 0) ≤ 2 by
      split_ifs with h <;> have := A v <;> omega)
  rw [ᾀ, G.sum_degrees_eq_twice_card_edges] at B
  have hend : j.card ≤ 2 := by
    simp [j] at B ⊢
    omega
  obtain ⟨y, J, k, hodd⟩ := G.exists_ne_odd_degree_of_exists_odd_degree x (by simp [K])
  have E : G.degree y = 1 := by have := A y; omega
  have D : x ∈ j := by simp [j, K]
  have he := Finset.card_erase_of_mem D
  have ὆ := Finset.card_le_one.mp (by omega : (j.erase x).card ≤ 1)
  refine ⟨y, ⟨J, E⟩, ?_⟩
  rintro z ⟨hz, hz1⟩
  exact ὆ z (by simp [j, hz, hz1]) y (by simp [j, J, E])
lemma Ŷ (D : ∀ v, G.degree v ≤ 2) (x : V) (J : G.degree x = 1) :
    ∃! y, y ≠ x ∧ G.Reachable x y ∧ G.degree y = 1 := by
  let C := G.connectedComponentMk x
  let : ὢ C := Subtype.fintype _
  have deg (v : C) : C.toSimpleGraph.degree v = G.degree v.val := by
    have L : G.neighborSet v.val ⊆ C.supp := by
      intro w K
      exact (ConnectedComponent.sound (show G.Adj v.val w from K).reachable.symm).trans v.property
    convert! degree_induce_of_neighborSet_subset (v := v) L using 1
    unfold SimpleGraph.degree
    congr 1
    ext w
    simp only [mem_neighborFinset]
    rfl
  let B : C := ⟨x, rfl⟩
  obtain ⟨y, ⟨E, H⟩, unique⟩ := Ŝ C.toSimpleGraph C.connected_toSimpleGraph
    (λ v => (deg v).trans_le (D _)) B ((deg B).trans J)
  refine ⟨y.val, ⟨λ e => E (Subtype.ext e), C.reachable_of_mem_supp B.property y.property,
    (deg y).symm.trans H⟩, ?_⟩
  rintro z ⟨hz, hr, hz1⟩
  let z' : C := ⟨z, ConnectedComponent.sound hr.symm⟩
  exact Ὣ Subtype.val (unique z' ⟨λ e => hz (Ὣ Subtype.val e), (deg z').trans hz1⟩)
end
section
variable {V : Type*}
def À (a : V) : Ὕ V → V → Ὓ (὞ V)
  | [], b => {s(a,b)}
  | x :: c, b => s(a,x) ::ₘ À x c b
lemma á (a b c : V) (f j : Ὕ V) :
    À a (f ++ b :: j) c = À a f b + À b j c := by
  induction f generalizing a with
  | nil => simp [À]
  | cons x f k => simp [À, k]
lemma ĥ (a b : V) (f : Ὕ V) :
    À a f.reverse b = À b f a := by
  induction f generalizing a b with
  | nil => simp [À, ά]
  | cons x f j =>
    rw [List.reverse_cons, á, j, À, À, add_comm, ᾏ]
    congr 1
    exact ά
lemma ϱ (a b : V) (d : Ὕ V) :
    (List.zipWith (s(·,·)) (a :: (d ++ [b])) (d ++ [b]) : Ὕ (὞ V)) =
      (match d with
        | [] => [s(a,b)]
        | x :: g => s(a,x) :: List.zipWith (s(·,·)) (x :: (g ++ [b])) (g ++ [b])) := by
  cases d <;> rfl
lemma ŝ (a b : V) (j : Ὕ V) :
    (↑(List.zipWith (s(·,·)) (a :: (j ++ [b])) (j ++ [b])) : Ὓ (὞ V)) =
      À a j b := by
  induction j generalizing a with
  | nil => rfl
  | cons x j k => rw [ϱ]; exact Ὣ (s(a,x) ::ₘ ·) (k x)
lemma ã (u : V) (B : Ὕ V) (G : (u :: B).Nodup) (K : 2 ≤ B.length) :
    ∃ C : ὥ (ὤ V), C.length = B.length + 1 ∧
      (C.edges : Ὓ (὞ V)) = À u B u := by
  have J : (B ++ [u]).Nodup := by
    simp [ὸ]
    exact ⟨(ᾅ.mp G).2, λ _ h e => (ᾅ.mp G).1 (e ▸ h)⟩
  have E : (u :: (B ++ [u])).IsChain (ὤ V).Adj := by
    cases B with
    | nil => simp at K
    | cons x B =>
      apply List.isChain_cons_cons.mpr
      exact ⟨λ e => (ᾅ.mp G).1 (ᾈ.mpr (Or.inl e)), J.isChain⟩
  let p := Walk.ofSupport (u :: (B ++ [u])) (by simp) E
  let q : (ὤ V).Walk u u := p.copy rfl (by simp)
  have D : q.support = u :: (B ++ [u]) := by rw [show q.support = p.support from Walk.support_copy .., Walk.support_ofSupport]
  have F : q.length = B.length + 1 := by
    have h := q.length_support
    rw [D] at h
    simp at h
    omega
  have H : q.IsCycle := by
    apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    refine ⟨?_, by omega⟩
    rw [Walk.isPath_def, q.support_tail_of_not_nil (Walk.not_nil_iff_lt_length.mpr (by omega)),
      D, List.tail_cons]
    exact J
  refine ⟨⟨u, q, H⟩, F, ?_⟩
  change (q.edges : Ὓ (὞ V)) = _
  rw [Walk.edges_eq_zipWith_support, D, List.tail_cons, ŝ]
lemma í [ὡ V] (C : ὥ (ὤ V)) (u : V)
    (B : u ∈ C.walk.support) :
    ∃ j : Ὕ V, (u :: j).Nodup ∧ 2 ≤ j.length ∧
      C.length = j.length + 1 ∧ (C.edges : Ὓ (὞ V)) = À u j u ∧
      ∀ x, x ∈ u :: j ↔ x ∈ C.walk.support := by
  let p := C.walk.rotate u B
  have h := C.isCycle.rotate B
  change p.IsCycle at h
  let j := p.tail.support.dropLast
  have A : p.support = u :: (j ++ [u]) := by
    rw [← p.cons_tail_support, ← p.support_tail_of_not_nil h.not_nil, ← p.tail.dropLast_support_concat]
  have D := h.nodup_dropLast_support
  rw [A, ← List.cons_append, List.dropLast_concat] at D
  have E : C.length = j.length + 1 := by
    have e := p.length_support
    rw [A] at e
    change C.walk.length = _
    simpa [p, Nat.add_assoc] using e.symm
  have F := C.isCycle.three_le_length
  change 3 ≤ C.length at F
  refine ⟨j, D, by omega, E, ?_, ?_⟩
  · change (C.walk.edges : Ὓ (὞ V)) = _
    rw [← Multiset.coe_eq_coe.mpr (C.walk.rotate_edges u B).perm]
    change (p.edges : Ὓ (὞ V)) = _
    rw [Walk.edges_eq_zipWith_support, A, List.tail_cons, ŝ]
  · intro x
    rw [← C.walk.mem_support_rotate_iff u B]
    change _ ↔ x ∈ p.support
    simp [A, or_comm]
lemma ΢ (u v : V) (A B : Ὕ V) (h : (u :: (A ++ v :: B)).Nodup)
    (H : 2 ≤ (A ++ v :: B).length) (i j : ὠ) :
    ∃ C : ὥ (ὤ V), C.length = (A ++ v :: B).length + 1 ∧
      (C.edges : Ὓ (὞ V)) =
        (if i then À v A u else À u A v) +
        (if j then À u B v else À v B u) := by
  let k (z : ὠ) (E : Ὕ V) := if z then E.reverse else E
  have D (z : ὠ) (E : Ὕ V) : (k z E).Perm E := by
    cases z <;> simp [k]
  have G := (D i A).append ((D j B).cons v)
  obtain ⟨C, F, J⟩ := ã u _ (((G.cons u).nodup_iff).mpr h)
    (G.length_eq.symm ▸ H)
  refine ⟨C, F.trans (Ὣ (· + 1) G.length_eq), ?_⟩
  rw [J, á]
  cases i <;> cases j <;> simp [k, ĥ]
end
section
variable {V : Type*} [ὡ V]
def Å (u v x : V) : Prop := x ≠ u ∧ x ≠ v
instance (u v x : V) : Decidable (Å u v x) := inferInstanceAs (Decidable (_ ∧ _))
def Ã (u v x : V) (E : Ὓ (὞ V)) : ℕ :=
  if Å u v x then E.count s(u,x) + E.count s(v,x) else 0
lemma å (u v x : V) (E F : Ὓ (὞ V)) :
    Ã u v x (E + F) = Ã u v x E + Ã u v x F := by
  by_cases h : Å u v x <;> simp [Ã, h]
  omega
lemma ĺ {u v a x : V} (j : u ≠ v)
    (q : a = u ∨ a = v) (k : Å u v x) (t : V) :
    Ã u v t {s(a,x)} = if x = t then 1 else 0 := by
  rcases q with rfl | rfl <;> unfold Å at k <;>
    simp [Ã, Å, count_singleton, j, Ne.symm j] <;> grind
lemma ŉ {u v a b : V}
    (h : (Å u v a ∧ Å u v b) ∨
      ((a = u ∨ a = v) ∧ (b = u ∨ b = v))) (t : V) :
    Ã u v t {s(a,b)} = 0 := by
  simp [Ã, Å, count_singleton]
  unfold Å at h
  grind
def Ă (x : V) : Ὕ V → Ὓ (὞ V)
  | [] => 0
  | y :: a => s(x,y) ::ₘ Ă y a
omit [ὡ V] in
lemma Ś (a b x : V) (f : Ὕ V) :
    À a (x :: f) b =
      {s(a,x)} + {s(b,(x :: f).getLast (by simp))} + Ă x f := by
  induction f generalizing a x with
  | nil => simp [À, Ă, ά]
  | cons y f j =>
    rw [À, j x y]
    simp [Ă, add_comm]
structure Ľ (u v : V) (S : Set V) (f : ὞ V → ὞ V) : Prop where
  Ὀ (a b : V) : ((Å u v a ∧ Å u v b) ∨
    ((a = u ∨ a = v) ∧ (b = u ∨ b = v))) → f s(a,b) = s(a,b)
  Ὁ (a x : V) : (a = u ∨ a = v) → Å u v x →
    x ∈ S → f s(a,x) = s(Equiv.swap u v a,x)
  Ὂ (a x : V) : (a = u ∨ a = v) → Å u v x →
    x ∉ S → f s(a,x) = s(a,x)
lemma Γ {u v x : V} {S : Set V} {f : ὞ V → ὞ V}
    (k : Ľ u v S f) (j : Ὕ V) (h : ∀ t ∈ x :: j, Å u v t) :
    (Ă x j).map f = Ă x j := by
  induction j generalizing x with
  | nil => simp [Ă]
  | cons y j q =>
    simp only [Ă, map_cons]
    rw [k.Ὀ x y (Or.inl ⟨h _ (by simp), h _ (by simp)⟩),
      q (λ t A => h t (ώ _ A))]
lemma Ψ {u v x : V} (t : V) (f : Ὕ V)
    (h : ∀ k ∈ x :: f, Å u v k) : Ã u v t (Ă x f) = 0 := by
  induction f generalizing x with
  | nil => simp [Ă, Ã]
  | cons y f j =>
    rw [Ă, ← ᾏ, å,
      ŉ (Or.inl ⟨h _ (by simp), h _ (by simp)⟩),
      j (λ k q => h k (ώ _ q)), zero_add]
def į (S : Set V) (a : Ὕ (V × V)) : Prop :=
  ∀ p ∈ a, p.1 ∈ S ↔ p.2 ∈ S
lemma ŵ {u v : V} (D : u ≠ v) (a b : V) (G : a = u ∨ a = v)
    (F : b = u ∨ b = v) (A : Ὕ V) (j : ∀ t ∈ A, Å u v t) :
    ∃ ps : Ὕ (V × V),
      (∀ t, (û ps).count t = Ã u v t (À a A b)) ∧
      ∀ (S : Set V) (f : ὞ V → ὞ V), Ľ u v S f → į S ps →
        ∃ i : ὠ, (À a A b).map f =
          if i then À (Equiv.swap u v a) A (Equiv.swap u v b) else À a A b := by
  cases A with
  | nil =>
    refine ⟨[], λ t => ?_, λ S f k _ => ⟨false, ?_⟩⟩
    · simp [À, û, ŉ (Or.inr ⟨G, F⟩)]
    · simp [À, k.Ὀ a b (Or.inr ⟨G, F⟩)]
  | cons x H =>
    let y := (x :: H).getLast (by simp)
    have K := j x (by simp)
    have J := j y (List.getLast_mem _)
    refine ⟨[(x,y)], ?_, ?_⟩
    · intro t
      rw [Ś, å, å, ĺ D G K,
        ĺ D F J, Ψ t H j]
      by_cases e : x = t <;> by_cases e' : y = t <;> simp_all [û, y]
    · intro S f k M
      have C : x ∈ S ↔ y ∈ S := M (x,y) (by simp)
      by_cases z : x ∈ S
      · refine ⟨true, ?_⟩
        simp only [if_true, Ś, ᾍ, map_singleton]
        rw [k.Ὁ a x G K z, k.Ὁ b y F J (C.mp z),
          Γ k H j]
      · refine ⟨false, ?_⟩
        simp only [Bool.false_eq_true, if_false, Ś, ᾍ, map_singleton]
        rw [k.Ὂ a x G K z, k.Ὂ b y F J (λ h => z (C.mpr h)),
          Γ k H j]
def ι (u v : V) (C : ὥ (ὤ V)) (b : Ὕ (V × V)) : Prop :=
  (∀ t, (û b).count t = Ã u v t (C.edges : Ὓ (὞ V))) ∧
  ∀ (S : Set V) (f : ὞ V → ὞ V), Ľ u v S f → į S b →
    ∃ C' : ὥ (ὤ V), C'.length = C.length ∧
      (C'.edges : Ὓ (὞ V)) = (C.edges : Ὓ (὞ V)).map f
lemma Ġ {u v a b : V} (J : u ≠ v)
    (ὖ : (a = u ∧ b = v) ∨ (a = v ∧ b = u)) (C : ὥ (ὤ V))
    (ᾞ : a ∈ C.walk.support) : ∃ M, ι u v C M := by
  have U : a = u ∨ a = v := by tauto
  have ᾙ : b = u ∨ b = v := by tauto
  have G : Equiv.swap u v a = b := by rcases ὖ with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp
  have H : Equiv.swap u v b = a := by rcases ὖ with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp
  obtain ⟨T, N, ᾘ, P, K, _⟩ := í C a ᾞ
  by_cases D : b ∈ T
  · obtain ⟨A, B, rfl⟩ := List.mem_iff_append.mp D
    have R : ∀ t ∈ A, Å u v t := by
      simp [ὸ] at N
      unfold Å
      grind
    have Q : ∀ t ∈ B, Å u v t := by
      simp [ὸ] at N
      unfold Å
      grind
    obtain ⟨M, X, W⟩ := ŵ J a b U ᾙ A R
    obtain ⟨ᾛ, ᾜ, ᾚ⟩ := ŵ J b a ᾙ U B Q
    rw [á] at K
    refine ⟨M ++ ᾛ, ?_, ?_⟩
    · intro t
      rw [K, å, ← X, ← ᾜ]
      simp [û]
    · intro S f F comp
      obtain ⟨i, Z⟩ := W S f F (λ p h => comp p (List.mem_append_left _ h))
      obtain ⟨j, ᾝ⟩ := ᾚ S f F (λ p h => comp p (List.mem_append_right _ h))
      obtain ⟨ᾗ, Y, ᾖ⟩ := ΢ a b A B N ᾘ i j
      refine ⟨ᾗ, Y.trans P.symm, ?_⟩
      rw [K, ᾍ, Z, ᾝ, G, H, ᾖ]
  · have ext : ∀ t ∈ T, Å u v t := by
      have := (ᾅ.mp N).1
      unfold Å
      grind
    obtain ⟨M, X, W⟩ := ŵ J a a U U T ext
    refine ⟨M, λ t => K ▸ X t, ?_⟩
    intro S f F comp
    obtain ⟨i, Z⟩ := W S f F comp
    rw [K, Z, G]
    cases i with
    | false => exact ⟨C, rfl, K⟩
    | true =>
      obtain ⟨ᾗ, Y, ᾖ⟩ := ã b T
        (ᾅ.mpr ⟨D, (ᾅ.mp N).2⟩) ᾘ
      exact ⟨ᾗ, Y.trans P.symm, ᾖ⟩
lemma ϧ {u v : V} (z : u ≠ v) (C : ὥ (ὤ V)) :
    ∃ ps, ι u v C ps := by
  by_cases B : u ∈ C.walk.support
  · exact Ġ z (Or.inl ⟨rfl,rfl⟩) C B
  by_cases A : v ∈ C.walk.support
  · exact Ġ z (Or.inr ⟨rfl,rfl⟩) C A
  have j (a b : V) (h : s(a,b) ∈ C.edges) : Å u v a ∧ Å u v b := by
    have := C.walk.fst_mem_support_of_mem_edges h
    have := C.walk.snd_mem_support_of_mem_edges h
    unfold Å
    grind
  refine ⟨[], ?_, ?_⟩
  · intro t
    have h₁ : s(u,t) ∉ C.edges := λ h => (j _ _ h).1.1 rfl
    have h₂ : s(v,t) ∉ C.edges := λ h => (j _ _ h).1.2 rfl
    simp [û, Ã, h₁, h₂]
  · intro S f q _
    refine ⟨C, rfl, ?_⟩
    conv_lhs => rw [← Multiset.map_id (C.edges : Ὓ (὞ V))]
    apply ὶ rfl
    intro e D
    induction e using ὲ with
    | h a b => exact (q.Ὀ _ _ (Or.inl (j _ _ D))).symm
end
section
def ě {V D : Type*} (q : D → V) (k : D → D)
    (inv : Ὠ k) (z : ∀ d, k d ≠ d) : ὣ (V ⊕ D) where
  Adj a b := match a, b with
    | .inl _, .inl _ => False
    | .inl x, .inr d | .inr d, .inl x => q d = x
    | .inr c, .inr d => k c = d
  symm := by
    constructor
    rintro (_ | a) (_ | b) h <;> try exact h
    change k a = b at h
    subst b
    exact inv a
  loopless := by
    constructor
    rintro (_ | d)
    · exact id
    · exact z d
lemma ϛ {V D : Type*} [ὢ V] [ὢ D] [ὡ V]
    (k : D → V) (B : D → D) (inv : Ὠ B)
    (E : ∀ d, B d ≠ d)
    (count : V → ℕ) (N : ∀ v, count v = (Finset.univ.filter (k · = v)).card)
    (C : ∀ v, count v ≤ 2) (w : V) (L : count w = 1) :
    ∃ z : V, z ≠ w ∧ count z = 1 ∧ ∃ S : Set V,
      (∀ d, k d ∈ S ↔ k (B d) ∈ S) ∧
      ∀ x, count x = 1 → (x ∈ S ↔ x = w ∨ x = z) := by
  let G := ě k B inv E
  have left (v : V) : G.degree (.inl v) = count v := by
    have h : G.neighborFinset (.inl v) =
        (Finset.univ.filter (k · = v)).map (ὰ) := by
      ext x
      cases x <;> rw [SimpleGraph.mem_neighborFinset] <;> simp [G, ě]
    rw [← G.card_neighborFinset_eq_degree, h, Finset.card_map, ← N]
  have right (d : D) : G.degree (.inr d) = 2 := by
    have h : G.neighborFinset (.inr d) = {Sum.inl (k d), Sum.inr (B d)} := by
      ext x
      cases x <;> rw [SimpleGraph.mem_neighborFinset] <;> simp [G, ě, eq_comm]
    rw [← G.card_neighborFinset_eq_degree, h]
    simp
  have P : ∀ v, G.degree v ≤ 2 := by
    rintro (x | d)
    · exact (left x).trans_le (C x)
    · exact (right d).le
  obtain ⟨y, ⟨H, M, J⟩, unique⟩ := Ŷ G P (.inl w) ((left w).trans L)
  cases y with
  | inr d => simp [right] at J
  | inl z =>
    refine ⟨z, λ h => H (Ὣ Sum.inl h), (left z).symm.trans J,
      {x | G.Reachable (.inl w) (.inl x)}, ?_, ?_⟩
    · intro d
      have h₁ : G.Adj (.inl (k d)) (.inr d) := rfl
      have h₂ : G.Adj (.inr d) (.inr (B d)) := rfl
      have h₃ : G.Adj (.inr (B d)) (.inl (k (B d))) := rfl
      have h := (h₁.reachable.trans h₂.reachable).trans h₃.reachable
      exact ⟨(·.trans h), (·.trans h.symm)⟩
    · intro x K
      constructor
      · intro h
        by_cases e : x = w
        · exact Or.inl e
        · exact Or.inr (Sum.inl.inj (unique (.inl x) ⟨λ q => e (Sum.inl.inj q), h,
              (left x).trans K⟩))
      · rintro (rfl | rfl)
        · exact Reachable.rfl
        · exact M
def Ϥ {V : Type*} (b : Ὕ (V × V)) (d : ᾕ b.length × ὠ) : V :=
  if d.2 then b[d.1].1 else b[d.1].2
lemma ϲ {V : Type*} [ὡ V] (j : Ὕ (V × V)) (v : V) :
    (Finset.univ.filter (λ d => Ϥ j d = v)).card = (û j).count v := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  induction j with
  | nil => simp [û]
  | cons p k q =>
    erw [Fin.sum_univ_succ (n := k.length) (λ x => ∑ y : ὠ, if Ϥ (p :: k) (x, y) = v then 1 else 0)]
    simp only [Ϥ, Fin.getElem_fin, List.getElem_cons_succ, Fin.val_succ,
      Fin.val_zero, List.getElem_cons_zero] at q ⊢
    rw [q]
    by_cases h₁ : p.1 = v <;> by_cases h₂ : p.2 = v <;>
      simp [û, h₁, h₂] <;> omega
lemma Ÿ {V : Type*} [ὢ V] [ὡ V] (j : Ὕ (V × V))
    (q : ∀ x, (û j).count x ≤ 2) (w : V) (B : (û j).count w = 1) :
    ∃ z, z ≠ w ∧ (û j).count z = 1 ∧ ∃ S : Set V,
      (∀ p ∈ j, p.1 ∈ S ↔ p.2 ∈ S) ∧
      ∀ x, (û j).count x = 1 → (x ∈ S ↔ x = w ∨ x = z) := by
  let k (d : ᾕ j.length × ὠ) := (d.1, !d.2)
  obtain ⟨z, v, A, S, D, C⟩ := ϛ (Ϥ j) k
    (by rintro ⟨i,b⟩; cases b <;> rfl)
    (by rintro ⟨i,b⟩; cases b <;> simp [k]) _ (λ x => (ϲ j x).symm)
    q w B
  refine ⟨z, v, A, S, ?_, C⟩
  intro p h
  obtain ⟨i, G, rfl⟩ := List.getElem_of_mem h
  exact D (⟨i, G⟩, true)
variable {V : Type*} [ὡ V]
lemma ϟ {u v : V} (A : u ≠ v) (P : Ì V) :
    ∃ k : Ὕ (V × V), (∀ x, (û k).count x = Ã u v x (Â P)) ∧
      ∀ (S : Set V) (f : ὞ V → ὞ V), Ľ u v S f → į S k →
        ∃ z : Ì V, z.map ὦ = P.map ὦ ∧
          Â z = (Â P).map f := by
  induction P using ί with
  | empty => exact ⟨[], by simp [û, Ã, Â], λ _ _ _ _ => ⟨0, by simp, by simp [Â]⟩⟩
  | cons C P K =>
    obtain ⟨k, N, J⟩ := ϧ A C
    obtain ⟨G, M, H⟩ := K
    refine ⟨k ++ G, ?_, ?_⟩
    · intro x
      simp only [Â, cons_bind, å, ← N, show Ã u v x
        (P.bind λ c => (c.edges : Ὓ (὞ V))) = (û G).count x from (M x).symm]
      simp [û]
    · intro S f j comp
      obtain ⟨Q, D, F⟩ := J S f j (λ p h => comp p (List.mem_append_left _ h))
      obtain ⟨z, B, E⟩ := H S f j (λ p h => comp p (List.mem_append_right _ h))
      exact ⟨Q ::ₘ z, by simp [D, B], by
        simp only [Â, cons_bind, ᾍ] at *
        rw [F, E]⟩
noncomputable def Ô (u v : V) (S : Set V) (e : ὞ V) : ὞ V := by
  exact if ∃ x ∈ e, Å u v x ∧ x ∈ S then e.map (Equiv.swap u v) else e
lemma é (u v : V) (S : Set V) : Ľ u v S (Ô u v S) := by
  constructor
  · intro a b h
    rcases h with ⟨d, q⟩ | ⟨d, q⟩
    · simp [Ô, έ d.1 d.2, έ q.1 q.2]
    · rcases d with rfl | rfl <;> rcases q with rfl | rfl <;> simp [Ô, Å]
  · intro a x d j A
    rw [Ô, if_pos ⟨x, Sym2.mem_mk_right .., j, A⟩, Sym2.map_mk,
      έ j.1 j.2]
  · intro a x d j A
    rw [Ô, if_neg]
    rintro ⟨t, C, z, B⟩
    rcases Sym2.mem_iff.mp C with rfl | rfl
    · rcases d with rfl | rfl <;> simp [Å] at z
    · exact A B
lemma ś (u v : V) (S : Set V) :
    Ὠ (Ô u v S) := by
  let g := Equiv.swap u v
  have k (x : V) : Å u v (g x) ↔ Å u v x := by
    by_cases e : x = u
    · simp [g, e, Å]
    by_cases D : x = v
    · simp [g, D, Å]
    simp [g, έ e D]
  intro e
  let z (e : ὞ V) := ∃ x ∈ e, Å u v x ∧ x ∈ S
  have G : z (e.map g) ↔ z e := by
    constructor
    · rintro ⟨x, B, A, C⟩
      obtain ⟨y, F, rfl⟩ := Sym2.mem_map.mp B
      have h := (k y).mp A
      exact ⟨y, F, h, by simpa [g, έ h.1 h.2] using C⟩
    · rintro ⟨x, B, A, C⟩
      exact ⟨x, Sym2.mem_map.mpr ⟨x, B, έ A.1 A.2⟩, A, C⟩
  by_cases h : z e
  · have j : Ô u v S e = e.map g := if_pos h
    rw [j, Ô, if_pos (G.mpr h)]
    induction e using ὲ with
    | h a b => simp [g]
  · have j : Ô u v S e = e := if_neg h
    rw [j, j]
lemma ĳ {u v : V} (S : Set V) (E : Ὓ (὞ V)) (e : ὞ V) :
    (E.map (Ô u v S)).count e = E.count (Ô u v S e) := by
  let f := Ô u v S
  have inv := ś u v S
  exact (Ὣ (λ k => (E.map f).count k) (inv e)).symm.trans
    (count_map_eq_count' f E inv.injective (f e))
lemma Ζ {u v : V} (E : Ὓ (὞ V)) (G : E.Nodup)
    (S T : Set V) (A : ∀ x, Ã u v x E = 1 → (x ∈ S ↔ x ∈ T)) :
    E.map (Ô u v S) = E.map (Ô u v T) := by
  let D := é u v S
  let C := é u v T
  have k (a x : V) (j : a = u ∨ a = v) (z : Å u v x) :
      E.count (Ô u v S s(a,x)) = E.count (Ô u v T s(a,x)) := by
    by_cases e : Ã u v x E = 1
    · by_cases h : x ∈ S
      · rw [D.Ὁ _ _ j z h, C.Ὁ _ _ j z ((A x e).mp h)]
      · rw [D.Ὂ _ _ j z h, C.Ὂ _ _ j z (λ K => h ((A x e).mpr K))]
    · have h₁ := ή.mp G s(u,x)
      have h₂ := ή.mp G s(v,x)
      simp [Ã, z] at e
      have eq : E.count s(u,x) = E.count s(v,x) := by omega
      by_cases J : x ∈ S <;> by_cases H : x ∈ T <;>
        simp only [D.Ὁ _ _ j z, C.Ὁ _ _ j z, D.Ὂ _ _ j z,
          C.Ὂ _ _ j z, J, H, not_false_eq_true] <;>
        rcases j with rfl | rfl <;> simp_all
  ext e
  rw [ĳ, ĳ]
  induction e using ὲ with
  | h a b =>
    by_cases j : Å u v a <;> by_cases F : Å u v b
    · rw [D.Ὀ _ _ (Or.inl ⟨j,F⟩), C.Ὀ _ _ (Or.inl ⟨j,F⟩)]
    · rw [ά (a := a)]
      exact k b a (by unfold Å at F; tauto) j
    · exact k a b (by unfold Å at j; tauto) F
    · have B : (a = u ∨ a = v) ∧ (b = u ∨ b = v) := by unfold Å at *; tauto
      rw [D.Ὀ _ _ (Or.inr B), C.Ὀ _ _ (Or.inr B)]
end
section
variable {V : Type*} [ὢ V] [ὡ V]
lemma ė (a b : V) :
    (î V).count s(a,b) = if a = b then 0 else 1 := by
  by_cases h : a = b
  · simp [î, h]
  · rw [if_neg h]
    exact ὴ.mp (ὤ V).edgeFinset.nodup _ (ᾋ.mpr h)
lemma ϵ (u v : V) (S : Set V) : (î V).map (Ô u v S) = î V := by
  apply Multiset.ext.mpr
  intro e
  rw [ĳ]
  induction e using ὲ with
  | h a b =>
    rw [Ô]
    split
    · simp [Sym2.map_mk, ė]
    · rfl
end
section
variable {V : Type*} [ὡ V]
lemma ν (u v : V) (M : Ὓ (὞ V)) (j : V → V)
    (inv : Ὠ j) (F : ∀ a, j a ≠ a)
    (B : ∀ a b, M.count s(a,b) = if j a = b then 1 else 0) :
    ∃ H : Ὕ (V × V), (∀ t, (û H).count t = Ã u v t M) ∧
      ∀ S, į S H →
        M.map (Ô u v S) = M ∨ M.map (Ô u v S) = M.map (Sym2.map (Equiv.swap u v)) := by
  let H : Ὕ (V × V) := if j u = v then [] else [(j u,j v)]
  have symm : j u = v ↔ j v = u := ⟨λ h => h ▸ inv u, λ h => h ▸ inv v⟩
  refine ⟨H,?_,?_⟩
  · intro t
    by_cases h : j u = v
    · simp [H,h,û,Ã,B,symm.mp h,Å]
      grind
    · have h' := mt symm.mpr h
      by_cases U : Å u v t
      · by_cases T : j u = t <;> by_cases R : j v = t <;> simp [H,h,û,Ã,U,B,T,R,U.2]
      · unfold Å at U
        have T := F u
        have R := F v
        rcases (show t = u ∨ t = v by tauto) with rfl|rfl <;>
          simp [H,h,û,Ã,Å,h',T,R]
  · intro S comp
    have K : j u ≠ v → (j u ∈ S ↔ j v ∈ S) := by
      intro h
      exact comp (j u,j v) (by simp [H,h])
    let L := j u ∈ S ∧ j u ≠ v
    let z : V ≃ V := if L then Equiv.swap u v else Equiv.refl V
    have G (a x : V) (D : a = u ∨ a = v) (Q : Å u v x) (N : s(a,x) ∈ M) :
        Ô u v S s(a,x) = s(z a,z x) := by
      have W := count_pos.mpr N
      rw [B] at W
      have m : j a = x := by split at W <;> simp_all
      have h : j u ≠ v := by rcases D with rfl|rfl <;> grind [Å]
      have J : x ∈ S ↔ L := by
        rcases D with rfl|rfl <;> subst x <;> simp [L,h,K h]
      have Z : z x = x := by
        dsimp [z]; split <;> simp [έ Q.1 Q.2]
      rw [Z]
      by_cases C : L
      · rw [(é u v S).Ὁ a x D Q (J.mpr C)]
        simp [z,C]
      · rw [(é u v S).Ὂ a x D Q (mt J.mp C)]
        simp [z,C]
    have A : M.map (Ô u v S) = M.map (Sym2.map z) := by
      apply ὶ rfl
      intro e N
      induction e using ὲ with
      | h a b =>
        rw [Sym2.map_mk]
        by_cases D : Å u v a <;> by_cases P : Å u v b
        · rw [(é ..).Ὀ _ _ (.inl ⟨D,P⟩)]
          dsimp [z]; split <;> simp [έ D.1 D.2,
            έ P.1 P.2]
        · rw [ά (a := a)] at N ⊢
          rw [ά (a := z a)]
          exact G b a (by unfold Å at P; tauto) D N
        · exact G a b (by unfold Å at D; tauto) P N
        · have Y : a = u ∨ a = v := by unfold Å at D; tauto
          have X : b = u ∨ b = v := by unfold Å at P; tauto
          rw [(é ..).Ὀ _ _ (.inr ⟨Y,X⟩)]
          have ne : a ≠ b := by
            rintro rfl
            have := count_pos.mpr N
            simp [B,F] at this
          by_cases C : L <;> rcases Y with rfl|rfl <;> rcases X with rfl|rfl <;>
            simp_all [z]
    by_cases h : L
    · exact Or.inr (by simpa [z,h] using A)
    · exact Or.inl (by simpa [z,h] using A)
lemma ĕ [ὢ V] {u v : V} (R : u ≠ v) (P : Ì V)
    (M : Ὓ (὞ V)) (k : V → V) (inv : Ὠ k)
    (D : ∀ a, k a ≠ a) (G : ∀ a b, M.count s(a,b) = if k a = b then 1 else 0)
    (J : (Â P + M).Nodup) (w : V) (Y : Ã u v w (Â P + M) = 1) :
    ∃ z, z ≠ w ∧ Ã u v z (Â P + M) = 1 ∧ ∃ Q N,
      Q.map ὦ = P.map ὦ ∧
      (N = M ∨ N = M.map (Sym2.map (Equiv.swap u v))) ∧
      Â Q + N = (Â P + M).map (Ô u v {w,z}) := by
  obtain ⟨U,ᾗ,A⟩ := ϟ R P
  obtain ⟨T,ᾖ,x⟩ := ν u v M k inv D G
  have j (t) : (û (U ++ T)).count t = Ã u v t (Â P + M) := by
    rw [å, ← ᾗ, ← ᾖ]
    simp [û]
  have B (t) : (û (U ++ T)).count t ≤ 2 := by
    rw [j,Ã]
    have h₁ := ή.mp J s(u,t)
    have h₂ := ή.mp J s(v,t)
    split <;> omega
  obtain ⟨z,W,X,S,comp,F⟩ := Ÿ _ B w ((j w).trans Y)
  obtain ⟨Q,H,eq⟩ := A S _ (é ..)
    (λ p K => comp p (List.mem_append_left _ K))
  refine ⟨z,W,(j z).symm.trans X,Q,M.map (Ô u v S),
    H,
    x S (λ p K => comp p (List.mem_append_right _ K)),?_⟩
  rw [eq, ← ᾍ]
  apply Ζ _ J
  intro t Z
  simpa using F t ((j t).trans Z)
lemma ž {M : Ὓ (὞ V)} (h : ĵ M) (g : V ≃ V) :
    ĵ (M.map (Sym2.map g)) := by
  obtain ⟨m,d,z,A⟩ := h
  refine ⟨λ x => g (m (g.symm x)),λ x => by simp [d _],
    λ x h => z (g.symm x) (g.eq_symm_apply.mpr h),?_⟩
  intro a b
  obtain ⟨a,rfl⟩ := g.surjective a
  obtain ⟨b,rfl⟩ := g.surjective b
  rw [← Sym2.map_mk g a b, count_map_eq_count' _ M (Sym2.map.injective g.injective),A]
  simp
variable [ὢ V]
lemma Ϙ {u v : V} (C : u ≠ v) (P : Ì V) (E : Ὓ (὞ V))
    (full : Â P + E ∈ Æ V) (w : V) (H : Ã u v w E = 1) :
    ∃ z, z ≠ w ∧ Ã u v z E = 1 ∧ ∃ P' : Ì V,
      P'.map ὦ = P.map ὦ ∧ Â P' + E.map (Ô u v {w,z}) ∈ Æ V := by
  obtain ⟨M,⟨m,inv,j,k⟩,cov⟩ := full
  have full : (Â P + M) + E = î V := by convert cov using 1; abel
  have D := Multiset.nodup_of_le (show Â P + M ≤ î V by
    rw [← full]; exact Multiset.le_add_right ..) (ὤ V).edgeFinset.nodup
  have A (x) : Ã u v x E = 1 ↔ Ã u v x (Â P + M) = 1 := by
    by_cases B : Å u v x
    · have h := Ὣ (Ã u v x) full
      rw [å] at h
      have ht : Ã u v x (î V) = 2 := by
        simp [Ã,B,ė,Ne.symm B.1,Ne.symm B.2]
      omega
    · simp [Ã,B]
  obtain ⟨z,G,L,Q,N,K,J,eq⟩ := ĕ C P M m inv j k D w ((A w).mp H)
  refine ⟨z,G,(A z).mpr L,Q,K,N,?_,?_⟩
  · rcases J with rfl|rfl
    · exact ⟨m,inv,j,k⟩
    · exact ž ⟨m,inv,j,k⟩ _
  · calc _ = (Â Q + N) + E.map (Ô u v {w,z}) := by abel
         _ = _ := by rw [eq,← ᾍ,full,ϵ]
end
abbrev Ø {n : ℕ} (P : Ì (ᾕ n)) := Â P ∈ Æ (ᾕ n)
abbrev Õ (n : ℕ) (m : Ὓ ℕ) : Prop :=
  ∃ C : Ὓ (ὥ (ὤ (ᾕ n))),
    Ø C ∧ lengths C = m
abbrev ľ (n : ℕ) (m : Ὓ ℕ) : Prop := ∀ x ∈ m, 3 ≤ x ∧ x ≤ n
abbrev Ť (n : ℕ) (m : Ὓ ℕ) : Prop :=
  (m.filter (λ x => 6 ≤ x ∧ x < n)).card ≤ 1 ∧
  (3 ≤ m.count 5 → 2 * m.count 4 + 6 ≤ n) ∧
  (2 ≤ m.count 5 → 3 * m.count 3 + 10 ≤ n) ∧
  (1 ≤ m.count 4 → 1 ≤ m.count 5 → 3 * m.count 3 + 9 ≤ n) ∧
  (1 ≤ m.count 4 → ∀ x : ℕ, n ≤ x + 2 → x < n → m.count x = 0) ∧
  (1 ≤ m.count 5 → ∀ x : ℕ, n ≤ x + 4 → x < n → m.count x = 0)
inductive ļ (n : ℕ) (r : Ὓ ℕ) : Ὓ ℕ → Ὓ ℕ → Prop
  | Ἱ (a b : ℕ) (ha : 3 ≤ a) (hab : a + 1 ≤ b) (hb : b < n)
      (overlap : n + 2 ≤ a + 1 + b) :
      ļ n r ((a + 1) ::ₘ b ::ₘ r) (a ::ₘ (b + 1) ::ₘ r)
  | ἵ (a b : ℕ) (ha : 3 ≤ a) (hab : 3 + a ≤ b) (hb : b < n)
      (room : 3 + a + b ≤ n + 1) :
      ļ n r ((3 + a) ::ₘ b ::ₘ r) (3 ::ₘ a ::ₘ b ::ₘ r)
  | Ἲ (b : ℕ) (hb : b + 4 = n) :
      ļ n r (5 ::ₘ b ::ₘ r) (4 ::ₘ (b + 1) ::ₘ r)
  | ἶ (Ἳ : n < 2 * r.count 4 + 6) :
      ļ n r (5 ::ₘ 5 ::ₘ 5 ::ₘ r) (4 ::ₘ 4 ::ₘ 4 ::ₘ 3 ::ₘ r)
  | ἷ (Ἳ : n < 3 * r.count 3 + 10) :
      ļ n r (5 ::ₘ 5 ::ₘ r) (4 ::ₘ 3 ::ₘ 3 ::ₘ r)
  | Ἰ (Ἳ : n < 3 * r.count 3 + 9) :
      ļ n r (4 ::ₘ 5 ::ₘ r) (3 ::ₘ 3 ::ₘ 3 ::ₘ r)
lemma ϗ {p : ℕ → Prop} [DecidablePred p] {m : Ὓ ℕ}
    (h : 1 < (m.filter p).card) :
    ∃ x y r, p x ∧ p y ∧ x ≤ y ∧ m = x ::ₘ y ::ₘ r := by
  obtain ⟨x, u⟩ := card_pos_iff_exists_mem.mp (by omega : 0 < (m.filter p).card)
  obtain ⟨u, j⟩ := mem_filter.mp u
  obtain ⟨s, rfl⟩ := exists_cons_of_mem u
  simp [j] at h
  obtain ⟨y, k⟩ := card_pos_iff_exists_mem.mp (by omega : 0 < (s.filter p).card)
  obtain ⟨k, v⟩ := mem_filter.mp k
  obtain ⟨r, rfl⟩ := exists_cons_of_mem k
  rcases le_total x y with q | hyx
  · exact ⟨x, y, r, j, v, q, rfl⟩
  · exact ⟨y, x, r, v, j, hyx, cons_swap ..⟩
lemma ſ {m : Ὓ ℕ} {x : ℕ} (h : 0 < m.count x) :
    ∃ r, m = x ::ₘ r := exists_cons_of_mem (count_pos.mp h)
lemma ϡ {n k x : ℕ} {m : Ὓ ℕ} (hn : 15 ≤ n)
    (C : 0 < m.count k) (B : 0 < m.count x) (j : x < n)
    (h : (k = 4 ∧ n ≤ x + 2) ∨ (k = 5 ∧ n ≤ x + 4)) :
    ∃ r m', ļ n r m m' := by
  have z : x ≠ k := by rcases h with h | h <;> omega
  obtain ⟨s, rfl⟩ := ſ C
  simp [z] at B
  obtain ⟨r, rfl⟩ := ſ B
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · exact ⟨_, _, .Ἱ 3 x (by decide) (by omega) j (by omega)⟩
  · by_cases A : x + 4 = n
    · exact ⟨_, _, .Ἲ x A⟩
    · exact ⟨_, _, .Ἱ 4 x (by decide) (by omega) j (by omega)⟩
lemma Ν {n : ℕ} (z : 15 ≤ n) (m : Ὓ ℕ) :
    Ť n m ∨ ∃ r m', ļ n r m m' := by
  by_cases q : Ť n m
  · exact Or.inl q
  right
  unfold Ť at q
  push +distrib Not at q
  rcases q with h | ⟨j, h⟩ | ⟨j, h⟩ | ⟨j, A, h⟩ | ⟨j, x, h, k, v⟩ | ⟨j, x, h, k, v⟩
  · obtain ⟨x, y, r, ⟨v, _⟩, ⟨_, hy⟩, hxy, rfl⟩ := ϗ h
    by_cases B : n + 2 ≤ x + y
    · obtain ⟨a, rfl⟩ : ∃ a, x = a + 1 := ⟨x - 1, by omega⟩
      exact ⟨_, _, .Ἱ a y (by omega) hxy hy B⟩
    · obtain ⟨a, rfl⟩ : ∃ a, x = 3 + a := ⟨x - 3, by omega⟩
      exact ⟨_, _, .ἵ a y (by omega) hxy hy (by omega)⟩
  · obtain ⟨s, rfl⟩ := ſ (by omega : 0 < m.count 5)
    simp at j h
    obtain ⟨t, rfl⟩ := ſ (by omega : 0 < s.count 5)
    simp at j h
    obtain ⟨r, rfl⟩ := ſ (by omega : 0 < t.count 5)
    exact ⟨_, _, .ἶ (by simpa using h)⟩
  · obtain ⟨s, rfl⟩ := ſ (by omega : 0 < m.count 5)
    simp at j h
    obtain ⟨r, rfl⟩ := ſ (by omega : 0 < s.count 5)
    exact ⟨_, _, .ἷ (by simpa using h)⟩
  · obtain ⟨s, rfl⟩ := ſ j
    simp at A h
    obtain ⟨r, rfl⟩ := ſ A
    exact ⟨_, _, .Ἰ (by simpa using h)⟩
  · exact ϡ z j (by omega) k (Or.inl ⟨rfl, h⟩)
  · exact ϡ z j (by omega) k (Or.inr ⟨rfl, h⟩)
abbrev Ϻ := Prod.Lex (· < · : ℕ → ℕ → Prop) (· < · : ℕ → ℕ → Prop)
def Ϡ (n : ℕ) (m : Ὓ ℕ) : ℕ × ℕ :=
  ((m.map (λ x => x - 1)).sum, (m.map (λ x => x * (n - x))).sum)
lemma ἕ {a b n : ℕ} (hab : a < b) (hb : b < n) :
    a * (n - a) + (b + 1) * (n - (b + 1)) <
      (a + 1) * (n - (a + 1)) + b * (n - b) := by
  have h₁ : n - a = n - (a + 1) + 1 := by omega
  have h₂ : n - b = n - (b + 1) + 1 := by omega
  have h₃ : n - (a + 1) + a = n - (b + 1) + b := by omega
  rw [h₁, h₂]
  nlinarith
lemma Ž {a b n : ℕ} (r : Ὓ ℕ)
    (ha : 1 ≤ a) (f : a < b) (k : b < n) :
    Ϻ (Ϡ n (a ::ₘ (b + 1) ::ₘ r)) (Ϡ n ((a + 1) ::ₘ b ::ₘ r)) := by
  simp only [Ϡ, Multiset.map_cons, sum_cons, Nat.add_sub_cancel]
  have j : a - 1 + (b + (r.map (λ x => x - 1)).sum) =
      a + (b - 1 + (r.map (λ x => x - 1)).sum) := by omega
  rw [j]
  apply Prod.Lex.right
  have := ἕ f k
  omega
lemma ļ.ἳ {n : ℕ} {r m j : Ὓ ℕ} (hn : 15 ≤ n)
    (h : ļ n r m j) : Ϻ (Ϡ n j) (Ϡ n m) := by
  cases h with
  | Ἱ a b ha hab hb _ => exact Ž r (by omega) (by omega) hb
  | Ἲ b hb => exact Ž (a := 4) r (by decide) (by omega) (by omega)
  | _ =>
    apply Prod.Lex.left
    simp
    omega
lemma ļ.ἴ {n : ℕ} {r m f : Ὓ ℕ} (hn : 15 ≤ n)
    (h : ļ n r m f) (hb : ľ n m) : ľ n f ∧ f.sum = m.sum := by
  cases h <;> simp [ľ] at * <;> grind
def ρ : Prop :=
  ∀ (n : ℕ), Even n → 15 ≤ n → ∀ r m m', ļ n r m m' →
    Õ n m' → Õ n m
abbrev ì := ∀ (n : ℕ), Even n → 15 ≤ n →
  (∀ m, ľ n m → m.sum = n.choose 2 - n / 2 → Ť n m → Õ n m) →
  ∀ m, ľ n m → m.sum = n.choose 2 - n / 2 → Õ n m
lemma Ω (k : ρ) :
    ì := by
  intro n q z j
  have p (m : Ὓ ℕ) (D : ľ n m) (C : m.sum = n.choose 2 - n / 2) :
      Õ n m := by
    induction m using (InvImage.wf (Ϡ n)
      (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf).induction with
    | h m E =>
      obtain ha | ⟨r, m', h⟩ := Ν z m
      · exact j m D C ha
      · obtain ⟨B, A⟩ := h.ἴ z D
        exact k n q z r m m' h (E m' (h.ἳ z) B (A.trans C))
  exact p
abbrev Ë (n : ℕ) := ὥ (ὤ (ᾕ n))
def Á {n : ℕ} (c : Ë n) : ὜ (ᾕ n) :=
  c.walk.support.tail.toFinset
@[simp] theorem ϕ {n : ℕ} (c : Ë n) : (Á c).card = c.length := by
  rw [Á, ύ c.isCycle.support_nodup,
    List.length_tail, c.walk.length_support, Nat.add_sub_cancel]
  rfl
lemma œ {n : ℕ} (a b : Ë n) :
    a.length + b.length ≤ n + ((Á a) ∩ (Á b)).card := by
  have h := Finset.card_union_add_card_inter (Á a) (Á b)
  have j := Finset.card_le_univ (Á a ∪ Á b)
  simp only [Fintype.card_fin, ϕ] at j h
  omega
def ĩ {n : ℕ} (C : Ὓ (Ë n)) (v : ᾕ n) : ℕ :=
  (C.map (λ c => if v ∈ Á c then 1 else 0)).sum
lemma ἀ {n : ℕ} (C : Ὓ (Ë n)) :
    ∑ v, ĩ C v = (lengths C).sum := by
  induction C using ί with
  | empty => simp [ĩ, lengths]
  | cons c C j =>
    have k : (∑ v : ᾕ n, if v ∈ Á c then 1 else 0 : ℕ) = c.length := by
      simp
    simpa only [ĩ, lengths, Multiset.map_cons, sum_cons, ᾀ, k] using
      Ὣ (c.length + ·) j
lemma Ĝ {n k : ℕ} (C : Ὓ (Ë n))
    (h : n * k < (lengths C).sum) : ∃ v, k < ĩ C v := by
  by_contra! hnone
  have d := Finset.sum_le_sum (s := Finset.univ) (λ (v : ᾕ n) _ => hnone v)
  rw [ἀ] at d
  simp at d
  omega
def ç {n : ℕ} (k : ℕ) (C : Ὓ (Ë n)) := C.filter (λ c => c.length = k)
lemma ý {n : ℕ} (k : ℕ) (C : Ὓ (Ë n)) :
    (lengths (ç k C)).sum = k * (lengths C).count k := by
  induction C using ί with
  | empty => simp [ç, lengths]
  | cons c C j =>
    by_cases f : c.length = k
    · simpa [ç, lengths, f, Nat.mul_add, Nat.add_comm] using
        Ὣ (k + ·) j
    · simpa [ç, lengths, f, Ne.symm f] using j
lemma ô {n k : ℕ} {C : Ὓ (Ë n)} {r : Ὓ ℕ}
    (h : lengths C = k ::ₘ r) :
    ∃ c P, C = c ::ₘ P ∧ c.length = k ∧ lengths P = r := by
  obtain ⟨c, j, f, d⟩ := (map_eq_cons ὦ C r k).mpr h
  exact ⟨c, C.erase c, (cons_erase j).symm, f, d⟩
lemma Ϣ {n : ℕ} (k : ℕ) (v : ᾕ n) (A : Ë n)
    (P : Ὓ (Ë n)) :
    ĩ (ç k (A ::ₘ P)) v =
      (if A.length = k ∧ v ∈ Á A then 1 else 0) + ĩ (ç k P) v := by
  by_cases d : A.length = k <;> simp [ç, ĩ, d]
lemma ϭ {n k : ℕ} (v : ᾕ n) (C : Ὓ (Ë n))
    (h : 0 < ĩ (ç k C) v) : ∃ a ∈ C, a.length = k ∧ v ∈ Á a := by
  induction C using ί with
  | empty => simp [ç, ĩ] at h
  | cons a P A =>
    by_cases q : a.length = k ∧ v ∈ Á a
    · exact ⟨a, mem_cons_self .., q⟩
    · rw [Ϣ, if_neg q, zero_add] at h
      obtain ⟨b, B, j⟩ := A h
      exact ⟨b, mem_cons_of_mem B, j⟩
lemma ą {n k t : ℕ} {C : Ὓ (Ë n)} {r : Ὓ ℕ}
    {v : ᾕ n} (A : lengths C = k ::ₘ r) (z : t + 1 ≤ ĩ (ç k C) v) :
    ∃ a P, C = a ::ₘ P ∧ a.length = k ∧ lengths P = r ∧
      v ∈ Á a ∧ t ≤ ĩ (ç k P) v := by
  obtain ⟨a, B, d, q⟩ := ϭ v C (by omega : 0 < ĩ (ç k C) v)
  obtain ⟨P, rfl⟩ := exists_cons_of_mem B
  have j : lengths P = r := by simpa [lengths, d] using A
  rw [Ϣ, if_pos ⟨d, q⟩] at z
  exact ⟨a, P, rfl, d, j, q, by omega⟩
structure ς (n : ℕ) : Prop where
  Ἱ (P : Ὓ (Ë n)) (a b : Ë n) :
    Ø (a ::ₘ b ::ₘ P) → a.length + 2 ≤ b.length →
    2 ≤ (Á a ∩ Á b).card →
    Õ n ((a.length + 1) ::ₘ (b.length - 1) ::ₘ lengths P)
  ἵ (r : Ὓ ℕ) (a b : ℕ) :
    3 ≤ a → 3 + a ≤ b → b < n → 3 + a + b ≤ n + 1 →
    Õ n (3 ::ₘ a ::ₘ b ::ₘ r) → Õ n ((3 + a) ::ₘ b ::ₘ r)
  flower (P : Ὓ (Ë n)) (a b : Ë n) :
    Ø (a ::ₘ b ::ₘ P) → a.length = 4 → b.length + 3 = n →
    (Á a ∩ Á b).card = 1 →
    Õ n (5 ::ₘ (b.length - 1) ::ₘ lengths P)
  ἶ (P : Ὓ (Ë n)) (a b c d : Ë n) (v : ᾕ n) :
    Ø (a ::ₘ b ::ₘ c ::ₘ d ::ₘ P) →
    a.length = 4 → b.length = 4 → c.length = 4 → d.length = 3 →
    v ∈ Á a → v ∈ Á b → v ∈ Á c →
    Õ n (5 ::ₘ 5 ::ₘ 5 ::ₘ lengths P)
  ἷ (P : Ὓ (Ë n)) (a b c : Ë n) (v : ᾕ n) :
    Ø (a ::ₘ b ::ₘ c ::ₘ P) → a.length = 4 → b.length = 3 → c.length = 3 →
    v ∈ Á b → (v ∈ Á a ∨ v ∈ Á c) →
    Õ n (5 ::ₘ 5 ::ₘ lengths P)
  Ἰ (P : Ὓ (Ë n)) (a b c : Ë n) (v : ᾕ n) :
    Ø (a ::ₘ b ::ₘ c ::ₘ P) → a.length = 3 → b.length = 3 → c.length = 3 →
    v ∈ Á a → v ∈ Á b → Õ n (4 ::ₘ 5 ::ₘ lengths P)
lemma Ņ (j : ∀ n, Even n → 15 ≤ n → ς n) :
    ì := by
  apply Ω
  intro n Z ᾚ r m m' h q
  have L := j n Z ᾚ
  cases h with
  | Ἱ a b _ hab _ hover =>
    obtain ⟨C, J, H⟩ := q
    obtain ⟨A, S, rfl, G, X⟩ := ô H
    obtain ⟨B, P, rfl, D, Q⟩ := ô X
    have K := œ A B
    simpa [G, D, Q] using L.Ἱ P A B J (by omega) (by omega)
  | ἵ a b ha hab hb room => exact L.ἵ r a b ha hab hb room q
  | Ἲ b hb =>
    obtain ⟨C, J, H⟩ := q
    obtain ⟨A, S, rfl, G, X⟩ := ô H
    obtain ⟨B, P, rfl, D, Q⟩ := ô X
    have K := œ A B
    by_cases ᾖ : 2 ≤ (Á A ∩ Á B).card
    · simpa [G, D, Q] using L.Ἱ P A B J (by omega) ᾖ
    · simpa [D, Q] using L.flower P A B J G (by omega) (by omega)
  | ἶ Ἳ =>
    obtain ⟨C, J, H⟩ := q
    obtain ⟨v, N⟩ := Ĝ (k := 2) (ç 4 C) (by
      rw [ý, H]
      simp
      omega)
    obtain ⟨A, S, rfl, G, X, V, ᾙ⟩ := ą H N
    obtain ⟨B, T, rfl, D, W, R, ᾘ⟩ := ą X ᾙ
    obtain ⟨E, U, rfl, Y, ᾛ, ᾗ, _⟩ := ą W ᾘ
    obtain ⟨F, P, rfl, ᾜ, rfl⟩ := ô ᾛ
    exact L.ἶ P A B E F v J G D Y ᾜ V R ᾗ
  | ἷ Ἳ =>
    obtain ⟨C, J, H⟩ := q
    obtain ⟨A, P, rfl, G, Q⟩ := ô H
    obtain ⟨v, N⟩ := Ĝ (k := 1) (A ::ₘ ç 3 P) (by
      rw [show lengths (A ::ₘ ç 3 P) = A.length ::ₘ lengths (ç 3 P) from
        Multiset.map_cons ..]
      rw [sum_cons, ý, G, Q]
      simp
      omega)
    rw [show ĩ (A ::ₘ ç 3 P) v = (if v ∈ Á A then 1 else 0) +
        ĩ (ç 3 P) v by simp [ĩ]] at N
    by_cases V : v ∈ Á A
    · rw [if_pos V] at N
      obtain ⟨B, T, rfl, D, W, R, _⟩ := ą (t := 0) (v := v) Q (by omega)
      obtain ⟨E, U, rfl, Y, rfl⟩ := ô W
      exact L.ἷ U A B E v J G D Y R (Or.inl V)
    · rw [if_neg V, zero_add] at N
      obtain ⟨B, T, rfl, D, W, R, ᾘ⟩ := ą Q N
      obtain ⟨E, U, rfl, Y, rfl, ᾗ, _⟩ := ą W ᾘ
      exact L.ἷ U A B E v J G D Y R (Or.inr ᾗ)
  | Ἰ Ἳ =>
    obtain ⟨C, J, H⟩ := q
    obtain ⟨v, N⟩ := Ĝ (k := 1) (ç 3 C) (by
      rw [ý, H]
      simp
      omega)
    obtain ⟨A, S, rfl, G, X, V, ᾙ⟩ := ą H N
    obtain ⟨B, T, rfl, D, W, R, _⟩ := ą X ᾙ
    obtain ⟨E, P, rfl, Y, rfl⟩ := ô W
    exact L.Ἰ P A B E v J G D Y V R
lemma Í {n : ℕ} (P : Ì (ᾕ n)) :
    Ø P ↔ Â P ∈ Æ (ᾕ n) := Iff.rfl
def Ü {V : Type*} [ὡ V] (u v w z : V) : ὞ V → ὞ V :=
  Sym2.lift ⟨λ a b =>
    if a = w ∨ a = z ∨ b = w ∨ b = z then s(Equiv.swap u v a, Equiv.swap u v b) else s(a,b),
    λ a b => by
      dsimp only
      by_cases h : a = w ∨ a = z ∨ b = w ∨ b = z
      · rw [if_pos h, if_pos (by tauto), ά]
      · rw [if_neg h, if_neg (by tauto), ά]⟩
lemma ä {V W : Type*} (f : V → W) (a b : V) (j : Ὕ V) :
    (À a j b).map (Sym2.map f) = À (f a) (j.map f) (f b) := by
  induction j generalizing a with
  | nil => simp [À]
  | cons x j k => simp [À, k]
lemma ĭ {V W : Type*} [ὡ V] [ὡ W] (f : V ↪ W)
    (u v w z : V) (E : Ὓ (὞ V)) :
    (E.map (Sym2.map f)).map (Ü (f u) (f v) (f w) (f z)) =
      (E.map (Ü u v w z)).map (Sym2.map f) := by
  have A (x : V) : (Equiv.swap (f u) (f v)) (f x) = f (Equiv.swap u v x) := by
    by_cases C : x = u <;> by_cases B : x = v <;> simp [Equiv.swap_apply_def, C, B, f.injective.eq_iff]
  simp only [Multiset.map_map]
  apply ὶ rfl
  intro e _
  induction e using ὲ with
  | h a b =>
    simp only [Function.comp_apply, Sym2.map_mk, Ü, Sym2.lift_mk,
      f.injective.eq_iff]
    split <;> simp [A]
abbrev ñ : Ὓ (὞ (ᾕ 8)) :=
  À 0 [1,2,3] 0 + À 0 [4,5,6] 7
lemma δ : ∀ t : ᾕ 8,
    t ≠ 2 ∧ t ≠ 6 ∧ ñ.count s(2,t) + ñ.count s(6,t) = 1 ↔
      t = 1 ∨ t = 3 ∨ t = 5 ∨ t = 7 := by decide
lemma ŗ :
    ñ.map (Ü 2 6 1 3) = À 0 [1,6,5,4] 0 + À 0 [3,6] 7 := by decide
lemma ŧ :
    ñ.map (Ü 2 6 1 5) = À 0 [3,2,5,4] 0 + À 0 [1,6] 7 := by decide
lemma Ř :
    ñ.map (Ü 2 6 1 7) = À 0 [1,6,5,4] 0 + À 0 [3,2] 7 := by decide
section
variable {V W : Type*} [ὡ V] [ὡ W]
lemma ď (f : V ↪ W) (u v x : V) (E : Ὓ (὞ V)) :
    Ã (f u) (f v) (f x) (E.map (Sym2.map f)) = Ã u v x E := by
  have k : Å (f u) (f v) (f x) ↔ Å u v x := by
    simp [Å]
  unfold Ã
  simp only [k]
  split <;> try rfl
  exact congrArg₂ (· + ·)
    (count_map_eq_count' _ E (Sym2.map.injective f.injective) s(u,x))
    (count_map_eq_count' _ E (Sym2.map.injective f.injective) s(v,x))
omit [ὡ V] in
lemma Ć (f : V ↪ W) (u v : V) (x : W) (j : x ∉ Set.range f)
    (E : Ὓ (὞ V)) :
    Ã (f u) (f v) x (E.map (Sym2.map f)) = 0 := by
  have d (a : V) : s(f a,x) ∉ E.map (Sym2.map f) := by
    rintro h
    obtain ⟨e, _, A⟩ := Multiset.mem_map.mp h
    have w : x ∈ e.map f := A ▸ Sym2.mem_mk_right ..
    obtain ⟨b, _, e⟩ := Sym2.mem_map.mp w
    exact j ⟨b,e⟩
  simp [Ã, count_eq_zero_of_notMem (d u), count_eq_zero_of_notMem (d v)]
lemma ό {u v w z : V} (hw : Å u v w) (hz : Å u v z) :
    Ô u v {w,z} = Ü u v w z := by
  funext e
  induction e using ὲ with
  | h a b =>
    simp only [Ô, Sym2.mem_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      Ü, Sym2.lift_mk, Sym2.map_mk]
    split <;> split <;> first | rfl | grind
lemma Ā {u v a b : V} (k : Ὕ V) (A : Å u v a)
    (D : Å u v b) (C : ∀ t ∈ k, Å u v t) :
    (∀ x, Ã u v x (À a k b) = 0) ∧
      ∀ S : Set V, (À a k b).map (Ô u v S) = À a k b := by
  have q (i j : V) (H : Å u v i) (G : Å u v j) (x : V) :
      Ã u v x {s(i,j)} = 0 := by
    simp [Ã, Å, count_singleton]
    unfold Å at H G
    grind
  induction k generalizing a with
  | nil =>
    exact ⟨q _ _ A D, λ S => by simp [À, (é u v S).Ὀ a b (Or.inl ⟨A,D⟩)]⟩
  | cons c cs E =>
    have B := C c (by simp)
    obtain ⟨h₁, h₂⟩ := E B (λ t F => C t (ώ _ F))
    refine ⟨λ x => ?_, λ S => ?_⟩
    · rw [À, ← ᾏ, å, q _ _ A B, h₁, zero_add]
    · rw [À, map_cons, (é u v S).Ὀ _ _ (Or.inl ⟨A,B⟩), h₂]
lemma Đ [ὢ W] (f : V ↪ W) (u v w : V) (C : u ≠ v)
    (E : Ὓ (὞ V)) (H : Ã u v w E = 1) (D : Ὓ (὞ W))
    (clear : ∀ t, Ã (f u) (f v) t D = 0)
    (Ὀ : ∀ S, D.map (Ô (f u) (f v) S) = D)
    (P : Ì W) (full : Â P + (E.map (Sym2.map f) + D) ∈ Æ W) :
    ∃ z, z ≠ w ∧ Ã u v z E = 1 ∧ ∃ B : Ì W,
      B.map ὦ = P.map ὦ ∧
      Â B + ((E.map (Ü u v w z)).map (Sym2.map f) + D) ∈ Æ W := by
  have h (t : V) : Ã (f u) (f v) (f t) (E.map (Sym2.map f) + D) = Ã u v t E := by
    rw [å, clear, ď, Nat.add_zero]
  obtain ⟨x, A, G, B, K, L⟩ := Ϙ (λ e => C (f.injective e)) P _ full (f w)
    ((h w).trans H)
  have k : x ∈ Set.range f := by
    by_contra off
    rw [å, clear, Ć f u v x off E] at G
    omega
  obtain ⟨z, rfl⟩ := k
  have F := (h z).symm.trans G
  have q (t : V) (J : Ã u v t E = 1) : Å (f u) (f v) (f t) := by
    have base : Å u v t := by
      by_contra bad
      simp [Ã, bad] at J
    exact ⟨λ e => base.1 (f.injective e), λ e => base.2 (f.injective e)⟩
  refine ⟨z, λ e => A (Ὣ f e), F, B, K, ?_⟩
  rwa [Multiset.map_add, Ὀ, ό (q w H) (q z F), ĭ] at L
end
lemma Ϟ {n : ℕ} (f : ᾕ 8 ↪ ᾕ n) (T : Ὕ (ᾕ n))
    (Z : T.Nodup) (k : ∀ i, f i ∉ T) (P : Ì (ᾕ n))
    (full : Â P + (ñ.map (Sym2.map f) + À (f 7) T (f 0)) ∈ Æ (ᾕ n)) :
    ∃ C : Ì (ᾕ n), Â C ∈ Æ (ᾕ n) ∧
      C.map ὦ = 5 ::ₘ (T.length + 4) ::ₘ P.map ὦ := by
  have H (i : ᾕ 8) (h₁ : i ≠ 2) (h₂ : i ≠ 6) : Å (f 2) (f 6) (f i) :=
    ⟨λ e => h₁ (f.injective e), λ e => h₂ (f.injective e)⟩
  have Y (t : ᾕ n) (h : t ∈ T) : Å (f 2) (f 6) t :=
    ⟨λ e => k 2 (e ▸ h), λ e => k 6 (e ▸ h)⟩
  obtain ⟨clear,Ὀ⟩ := Ā T (H 7 (by decide) (by decide))
    (H 0 (by decide) (by decide)) Y
  obtain ⟨z, hz, J, Q, ᾘ, M⟩ := Đ f 2 6 1 (by decide) ñ
    (by decide) _ clear Ὀ P full
  have G : Å 2 6 z := by
    by_contra h
    simp [Ã, h] at J
  have D := (δ z).mp ⟨G.1, G.2, by simpa [Ã,G] using J⟩
  have Ὄ (A B : Ὕ (ᾕ 8)) (ᾗ : (0 :: A).Nodup) (ᾖ : (0 :: (B ++ [7])).Nodup)
      (W : A.length = 4) (V : B.length = 2)
      (eq : ñ.map (Ü 2 6 1 z) = À 0 A 0 + À 0 B 7) :
      ∃ C : Ì (ᾕ n), Â C ∈ Æ (ᾕ n) ∧
      C.map ὦ = 5 ::ₘ (T.length + 4) ::ₘ P.map ὦ := by
    obtain ⟨C, ᾛ, ᾜ⟩ := ã (f 0) (A.map f)
      ((ό f.injective).mpr ᾗ) (by simp [W])
    have K : ((0 :: (B ++ [7])).map f ++ T).Nodup := by
      rw [ὸ]
      exact ⟨(ό f.injective).mpr ᾖ, Z,
        λ t ᾙ _ ᾚ R => by obtain ⟨i, _, rfl⟩ := ᾇ.mp ᾙ; exact k i (R ▸ ᾚ)⟩
    obtain ⟨X, L, U⟩ := ã (f 0) (B.map f ++ f 7 :: T)
      (by simpa using K) (by simp [V])
    refine ⟨C ::ₘ X ::ₘ Q, ?_, ?_⟩
    · rw [eq, ᾍ, ä, ä] at M
      simp only [Â, cons_bind] at M ⊢
      rw [ᾜ, U, á]
      convert M using 1
      abel
    · have h₁ : C.length = 5 := by simpa [W] using ᾛ
      have h₂ : X.length = T.length + 4 := by simp [V] at L; omega
      simp [h₁,h₂,ᾘ]
  rcases D with e | rfl | rfl | rfl
  · contradiction
  · exact Ὄ [1,6,5,4] [3,6] (by decide) (by decide) rfl rfl ŗ
  · exact Ὄ [3,2,5,4] [1,6] (by decide) (by decide) rfl rfl ŧ
  · exact Ὄ [1,6,5,4] [3,2] (by decide) (by decide) rfl rfl Ř
lemma ξ {n : ℕ} (hn : 15 ≤ n) (P : Ì (ᾕ n))
    (C D : ὥ (ὤ (ᾕ n))) (u : ᾕ n)
    (all : Â (C ::ₘ D ::ₘ P) ∈ Æ (ᾕ n))
    (hC : C.length = 4) (hD : D.length + 3 = n)
    (ᾗ : u ∈ C.walk.support) (ᾖ : u ∈ D.walk.support)
    (only : ∀ t, t ∈ C.walk.support → t ∈ D.walk.support → t = u) :
    ∃ Q : Ì (ᾕ n), Â Q ∈ Æ (ᾕ n) ∧
      Q.map ὦ = 5 ::ₘ (D.length - 1) ::ₘ P.map ὦ := by
  obtain ⟨A, S, _, lA, ᾚ, W⟩ := í C u ᾗ
  obtain ⟨B, M, _, Z, ᾙ, V⟩ := í D u ᾖ
  have R : ∀ t ∈ u :: A, t ∉ B := by
    intro t U h
    have e := only t ((W t).mp U) ((V t).mp (ώ _ h))
    exact (ᾅ.mp M).1 (e ▸ h)
  have H : ((u :: A) ++ B).Nodup := by
    rw [ὸ]
    exact ⟨S, (ᾅ.mp M).2, λ _ U _ h e => R _ U (e ▸ h)⟩
  obtain ⟨a,b,c,rfl⟩ : ∃ a b c, A = [a,b,c] :=
    ⟨_, _, _, List.eq_getElem_of_length_eq_three A (by omega)⟩
  obtain ⟨d,e,k,g,T,rfl⟩ : ∃ d e k g T, B = d :: e :: k :: g :: T := by
    have G : 4 ≤ B.length := by omega
    cases B with
    | nil => simp at G
    | cons d B =>
      cases B with
      | nil => simp at G
      | cons e B =>
        cases B with
        | nil => simp at G
        | cons k B =>
          cases B with
          | nil => simp at G
          | cons g T => exact ⟨d,e,k,g,T,rfl⟩
  let z := [u,a,b,c,d,e,k,g]
  change (z ++ T).Nodup at H
  have J := ὸ.mp H
  let f : ᾕ 8 ↪ ᾕ n := ⟨z.get, List.nodup_iff_injective_get.mp J.1⟩
  have K (i : ᾕ 8) : f i ∉ T := λ h =>
    J.2.2 _ (List.get_mem z i) _ h rfl
  simp only [Â, cons_bind] at all
  change (C.edges : Ὓ _) + ((D.edges : Ὓ _) + Â P) ∈ Æ _ at all
  rw [ᾚ,ᾙ, show À u (d :: e :: k :: g :: T) u =
    À u [d,e,k] g + À g T u from á u g u [d,e,k] T] at all
  obtain ⟨Q,ᾘ,Y⟩ := Ϟ f T J.2.1 K P (by
    unfold ñ
    rw [ᾍ, ä, ä]
    change Â P + ((À u [a,b,c] u + À u [d,e,k] g) + À g T u) ∈ Æ _
    convert all using 1
    abel)
  have X : D.length - 1 = T.length + 4 := by simp at Z; omega
  exact ⟨Q, ᾘ, by simpa only [X] using Y⟩
lemma ü {n : ℕ} (C : Ë n) (t : ᾕ n) :
    t ∈ Á C ↔ t ∈ C.walk.support := by
  simp only [Á, ᾆ]
  constructor
  · exact ὺ
  · intro h
    rw [← C.walk.cons_tail_support, ᾈ] at h
    rcases h with rfl | h
    · rw [← C.walk.support_tail_of_not_nil C.isCycle.not_nil]
      exact C.walk.tail.end_mem_support
    · exact h
lemma γ {n : ℕ} (z : 15 ≤ n) (P : Ì (ᾕ n)) (C D : Ë n)
    (j : Ø (C ::ₘ D ::ₘ P)) (J : C.length = 4) (H : D.length + 3 = n)
    (inter : (Á C ∩ Á D).card = 1) :
    Õ n (5 ::ₘ (D.length - 1) ::ₘ lengths P) := by
  obtain ⟨u, k⟩ := Finset.card_eq_one.mp inter
  have only (x : ᾕ n) : (x ∈ Á C ∧ x ∈ Á D) ↔ x = u := by
    rw [← Finset.mem_inter, k, Finset.mem_singleton]
  obtain ⟨E, B⟩ := (only u).mpr rfl
  obtain ⟨Q, G, A⟩ := ξ z P C D u ((Í _).mp j)
    J H ((ü C u).mp E) ((ü D u).mp B)
    (λ t h₁ h₂ => (only t).mp ⟨(ü C t).mpr h₁, (ü D t).mpr h₂⟩)
  exact ⟨Q, (Í _).mpr G, A⟩
lemma Η {n k : ℕ} (A : Ὕ (ᾕ n)) (nodup : A.Nodup)
    (S : ὜ (ᾕ n)) (sub : A.toFinset ⊆ S) (὆ : S.card ≤ k) (Q : k ≤ n) :
    ∃ f : ᾕ k ↪ ᾕ n, (∀ (i : ℕ) (H : i < A.length),
      ∃ h : i < k, f ⟨i,h⟩ = A[i]) ∧ ∀ x ∈ S, x ∈ Set.range f := by
  obtain ⟨U, G, _, M⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ S) ὆
    (by simpa using Q)
  let C := U \ A.toFinset
  let z := A ++ C.toList
  have B : A.toFinset ⊆ U := sub.trans G
  have P : z.Nodup := by
    rw [ὸ]
    refine ⟨nodup, C.nodup_toList, ?_⟩
    intro x J y R e
    subst y
    exact (Finset.mem_sdiff.mp ((Finset.mem_toList).mp R)).2 (ᾆ.mpr J)
  have D : z.length = k := by
    simp only [z, List.length_append, Finset.length_toList, C,
      Finset.card_sdiff_of_subset B, ύ nodup, M]
    have K := Finset.card_le_card B
    rw [ύ nodup, M] at K
    omega
  let f : ᾕ k ↪ ᾕ n :=
    ⟨λ i => z.get (i.cast D.symm), λ i j h => Fin.ext (Ὣ (λ t : ᾕ z.length => t.val) (P.injective_get h))⟩
  refine ⟨f, ?_, ?_⟩
  · intro i H
    have hi' : i < k := by rw [← D]; exact Nat.lt_of_lt_of_le H (by simp [z])
    exact ⟨hi', by simp [f,z, List.getElem_append_left H]⟩
  · intro x J
    have mem : x ∈ z := by
      by_cases h : x ∈ A
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (Finset.mem_toList.mpr
          (Finset.mem_sdiff.mpr ⟨G J, by simpa using h⟩))
    obtain ⟨i,H,e⟩ := List.getElem_of_mem mem
    exact ⟨⟨i, by omega⟩, e⟩
structure Ú (V : Type*) where
  first : V
  ὃ : Ὕ V
deriving DecidableEq
def Ú.edges {V : Type*} (p : Ú V) := À p.first p.ὃ p.first
def Ú.ὄ {V : Type*} [ὡ V] (p : Ú V) : ὠ :=
  decide ((p.first :: p.ὃ).Nodup ∧ 2 ≤ p.ὃ.length)
def Ù {V : Type*} (b : Ὕ (Ú V)) : Ὓ (὞ V) := (b.map Ú.edges).sum
def ć {V : Type*} (b : Ὕ (Ú V)) : Ὓ ℕ :=
  (b.map (λ p => p.ὃ.length + 1) : Ὕ ℕ)
lemma ϋ {k n : ℕ} (f : ᾕ k ↪ ᾕ n) (A : Ὕ (Ú (ᾕ k)))
    (G : A.all Ú.ὄ = true) :
    ∃ C : Ì (ᾕ n), C.map ὦ = ć A ∧
      Â C = (Ù A).map (Sym2.map f) := by
  induction A with
  | nil => exact ⟨0, rfl, by simp [Â, Ù]⟩
  | cons p A J =>
    obtain ⟨L, K⟩ := Bool.and_eq_true_iff.mp G
    obtain ⟨H,E⟩ := of_decide_eq_true L
    obtain ⟨C, P, D⟩ := J K
    obtain ⟨c, M, N⟩ := ã (f p.first) (p.ὃ.map f)
      ((ό f.injective).mpr H) (by simpa using E)
    refine ⟨c ::ₘ C, ?_, ?_⟩
    · simp [ć, P, M]
    · simp only [Â, cons_bind] at D ⊢
      rw [D, N]
      simp [Ù, Ú.edges, ä]
inductive Ñ (k : ℕ)
  | Ὄ (ps : Ὕ (Ú (ᾕ k)))
  | Ὅ (u v w : ᾕ k) (next : ᾕ k → Ñ k)
def Ñ.ὅ {k : ℕ} (M : Ὓ ℕ) (E : Ὓ (὞ (ᾕ k))) :
    Ñ k → ὠ
  | .Ὄ ps => ps.all Ú.ὄ && decide (ć ps = M ∧ Ù ps = E)
  | .Ὅ u v w next =>
    decide (u ≠ v ∧ Ã u v w E = 1) &&
      decide (∀ z : ᾕ k, z ≠ w → Ã u v z E = 1 →
        (next z).ὅ M (E.map (Ü u v w z)) = true)
lemma Ñ.sound {k n : ℕ} (f : ᾕ k ↪ ᾕ n) (M : Ὓ ℕ)
    (E : Ὓ (὞ (ᾕ k))) (s : Ñ k) (q : s.ὅ M E = true)
    (P : Ì (ᾕ n)) (full : Â P + E.map (Sym2.map f) ∈ Æ (ᾕ n)) :
    ∃ C : Ì (ᾕ n), Â C ∈ Æ (ᾕ n) ∧
      C.map ὦ = M + P.map ὦ := by
  induction s generalizing P E with
  | Ὄ ps =>
    simp only [ὅ, ᾐ, ᾔ] at q
    obtain ⟨C, G, J⟩ := ϋ f ps q.1
    refine ⟨C + P, ?_, ?_⟩
    · rw [show Â (C + P) = Â C + Â P by simp [Â], J, q.2.2, add_comm]
      exact full
    · simp only [ᾍ]
      rw [G, q.2.1]
  | Ὅ u v w next ih =>
    simp only [ὅ, ᾐ, ᾔ] at q
    obtain ⟨z, A, D, Q, B, H⟩ := Đ f u v w q.1.1 E q.1.2 0
      (by simp [Ã]) (by simp) P (by simpa using full)
    have j := q.2 z A D
    simpa [B] using ih z _ j Q (by simpa using H)
def Ï {V : Type*} (a b c : V) := À a [b,c] a
def Ð (a b c : ᾕ 8) :=
  Ï 0 1 2 + Ï 0 3 4 + Ï a b c
lemma ŀ {n : ℕ} (C : ὥ (ὤ (ᾕ n))) (u : ᾕ n)
    (v : u ∈ C.walk.support) (hc : C.length = 3) :
    ∃ a b, [u,a,b].Nodup ∧ (C.edges : Ὓ (὞ (ᾕ n))) = Ï u a b := by
  obtain ⟨L, j, _, hs, e, _⟩ := í C u v
  obtain ⟨a,b,rfl⟩ : ∃ a b, L = [a,b] := ⟨_,_, List.eq_getElem_of_length_eq_two L (by omega)⟩
  exact ⟨a,b,j,e⟩
lemma ω (i j k : Fin 8) (A : [i,j,k].Nodup) :
    ∃ a b c, a < b ∧ b < c ∧ Ï i j k = Ï a b c := by
  have w (x y z : Fin 8) : Ï x y z = Ï x z y := by
    simpa [Ï] using (ĥ x x [y,z]).symm
  have q (x y z : Fin 8) : Ï x y z = Ï y z x := by
    simp only [Ï, À, ← ᾏ]
    abel
  simp at A
  by_cases hij : i < j <;> by_cases hjk : j < k <;> by_cases hik : i < k
  all_goals first
    | exact ⟨i,j,k,by omega,by omega,rfl⟩
    | exact ⟨i,k,j,by omega,by omega,w ..⟩
    | exact ⟨j,k,i,by omega,by omega,q ..⟩
    | exact ⟨j,i,k,by omega,by omega,(q i j k).trans (w ..)⟩
    | exact ⟨k,i,j,by omega,by omega,(q k i j).symm⟩
    | exact ⟨k,j,i,by omega,by omega,(q k i j).symm.trans (w ..)⟩
lemma Ε {n : ℕ} (hn : 15 ≤ n) (P : Ì (ᾕ n))
    (A B C : ὥ (ὤ (ᾕ n))) (u : ᾕ n)
    (ᾖ : Â (A ::ₘ B ::ₘ C ::ₘ P) ∈ Æ (ᾕ n))
    (ᾥ : A.length = 3) (ᾤ : B.length = 3) (ᾣ : C.length = 3)
    (ᾡ : u ∈ A.walk.support) (ᾠ : u ∈ B.walk.support)
    (U : ∀ a b c : ᾕ 8, a < b → b < c → (Ð a b c).Nodup → ∃ s : Ñ 8,
      s.ὅ (4 ::ₘ 5 ::ₘ 0) (Ð a b c) = true) :
    ∃ Q : Ì (ᾕ n), Â Q ∈ Æ (ᾕ n) ∧
      Q.map ὦ = 4 ::ₘ 5 ::ₘ P.map ὦ := by
  obtain ⟨a,b,ndA,ᾨ⟩ := ŀ A u ᾡ ᾥ
  obtain ⟨c,d,ndB,ᾧ⟩ := ŀ B u ᾠ ᾤ
  let x := C.base
  obtain ⟨y,z,Y,ᾦ⟩ := ŀ C x C.walk.start_mem_support ᾣ
  let H := Ï u a b + Ï u c d + Ï x y z
  have K : Â P + H ∈ Æ (ᾕ n) := by
    have h := ᾖ
    simp only [Â, cons_bind] at h
    rw [ᾨ,ᾧ,ᾦ] at h
    unfold H Â
    convert h using 1
    abel
  have J : H.Nodup := by
    apply ή.mpr
    intro e
    have h := ή.mp (ὤ (ᾕ n)).edgeFinset.nodup e
    change (î (ᾕ n)).count e ≤ 1 at h
    have Z := le_iff_count.mp (Ģ K) e
    rw [ᾎ] at Z
    omega
  let G := [u,a,b,c,d]
  have X : G.Nodup := by
    have different (i j : ᾕ n) (W : i = a ∨ i = b) (V : j = c ∨ j = d) : i ≠ j := by
      intro eq
      subst j
      have h := ή.mp J s(u,i)
      have h₁ : s(u,i) ∈ Ï u a b := by
        rcases W with rfl | rfl <;> simp [Ï,À,ά]
      have h₂ : s(u,i) ∈ Ï u c d := by
        rcases V with rfl | rfl <;> simp [Ï,À,ά]
      have := count_pos.mpr h₁
      have := count_pos.mpr h₂
      simp only [H,ᾎ] at h
      omega
    simp [G] at *
    grind
  let E := (G ++ [x,y,z]).toFinset
  obtain ⟨f, T, R⟩ := Η G X E
    (by intro t ᾞ; simp [E, ᾆ.mp ᾞ])
    (show E.card ≤ 8 from (List.toFinset_card_le _).trans (by rfl))
    (show 8 ≤ n by omega)
  have D (i : ᾕ 5) : f ⟨i,by omega⟩ = G[i] := (T i i.isLt).choose_spec
  obtain ⟨i, W⟩ := R x (by simp [E])
  obtain ⟨j, V⟩ := R y (by simp [E])
  obtain ⟨k, ᾚ⟩ := R z (by simp [E])
  obtain ⟨ᾙ,ᾘ,ᾗ,ᾝ,ᾜ,eq⟩ := ω i j k ((ό f.injective).mp (by simpa [W,V,ᾚ] using Y))
  have M : (Ð ᾙ ᾘ ᾗ).map (Sym2.map f) = H := by
    unfold Ð H
    rw [← eq]
    simp only [Ï, ᾍ, ä, ᾓ, List.map_nil]
    change À (f 0) [f 1,f 2] (f 0) + À (f 0) [f 3,f 4] (f 0) + À (f i) [f j,f k] (f i) = _
    rw [show f 0 = u from D 0, show f 1 = a from D 1, show f 2 = b from D 2,
      show f 3 = c from D 3, show f 4 = d from D 4, W, V, ᾚ]
  have ὄ := (nodup_map_iff_of_injective (Sym2.map.injective f.injective)).mp (M ▸ J)
  obtain ⟨s,ᾟ⟩ := U ᾙ ᾘ ᾗ ᾝ ᾜ ὄ
  obtain ⟨Q,ᾢ,ᾛ⟩ := Ñ.sound f _ _ s ᾟ P (M ▸ K)
  exact ⟨Q, ᾢ, by simpa using ᾛ⟩
def ŏ (a b c d e f g : ᾕ 8) : Ñ 8 := .Ὄ [⟨0,[a,b,c]⟩,⟨0,[d,e,f,g]⟩]
def χ (u v w : ᾕ 8) (l : Ὕ (ᾕ 8 × Ñ 8)) : Ñ 8 :=
  .Ὅ u v w λ z => (l.lookup z).getD (.Ὄ [])
def Ἀ : Ñ 8 := χ 0 1 3 [
  (4, χ 3 5 0 [(1, ŏ 1 4 3 2 1 5 6), (4, ŏ 2 1 3 1 4 5 6), (6, ŏ 1 3 6 2 1 4 3)]),
  (5, ŏ 1 3 4 2 1 5 6), (6, ŏ 1 3 4 2 1 6 5)]
def ἇ : Ñ 8 := ŏ 1 3 4 2 1 5 3
def ἆ : Ñ 8 := χ 3 5 0 [(1, ŏ 1 3 4 2 1 6 5), (4, ŏ 1 5 4 2 1 6 5), (6, ŏ 2 1 5 1 6 3 4)]
def ἅ : Ñ 8 := χ 1 5 0 [
  (2, χ 3 6 0 [(4, ŏ 2 5 6 4 6 7 5), (5, ŏ 4 3 5 2 5 7 6), (7, ŏ 2 5 6 4 3 7 5)]),
  (6, χ 3 6 0 [(1, ŏ 5 7 6 2 1 3 4), (4, ŏ 2 1 6 4 6 7 5), (7, ŏ 2 1 6 4 3 7 5)]),
  (7, χ 3 7 0 [(1, ŏ 5 6 7 2 1 3 4), (4, ŏ 2 1 7 4 7 6 5), (6, ŏ 2 1 7 4 3 6 5)])]
lemma Ἒ : Ἀ.ὅ (4 ::ₘ 5 ::ₘ 0) (Ð 0 5 6) = true := by decide
lemma Ἑ : ἇ.ὅ (4 ::ₘ 5 ::ₘ 0) (Ð 1 3 5) = true := by decide
lemma Ἐ : ἆ.ὅ (4 ::ₘ 5 ::ₘ 0) (Ð 1 5 6) = true := by decide
lemma ἗ : ἅ.ὅ (4 ::ₘ 5 ::ₘ 0) (Ð 5 6 7) = true := by decide
def ϥ (a b c : ᾕ 8) : ᾕ 8 → ᾕ 8 :=
  let (x1, x2, x3, x4) : ᾕ 8 × ᾕ 8 × ᾕ 8 × ᾕ 8 :=
    if a = 2 then (2, 1, 3, 4) else if a = 3 then (3, 4, 1, 2) else if a = 4 then (4, 3, 1, 2) else (1, 2, 3, 4)
  let (y3, y4) := if b = 4 then (x4, x3) else (x3, x4)
  let (z5, z6, z7) : ᾕ 8 × ᾕ 8 × ᾕ 8 :=
    if b = 5 ∧ c = 7 then (5, 7, 6) else if b = 6 ∧ c = 7 then (6, 7, 5)
    else if c = 6 then (6, 5, 7) else if c = 7 ∧ b < 5 then (7, 5, 6) else (5, 6, 7)
  λ i => match i.val with
    | 0 => 0 | 1 => x1 | 2 => x2 | 3 => y3 | 4 => y4 | 5 => z5 | 6 => z6 | _ => z7
lemma ἖ : ∀ a b c : ᾕ 8, a < b → b < c → (Ð a b c).Nodup →
    Function.Injective (ϥ a b c) ∧
    (Ð a b c = (Ð 0 5 6).map (Sym2.map (ϥ a b c)) ∨
     Ð a b c = (Ð 1 3 5).map (Sym2.map (ϥ a b c)) ∨
     Ð a b c = (Ð 1 5 6).map (Sym2.map (ϥ a b c)) ∨
     Ð a b c = (Ð 5 6 7).map (Sym2.map (ϥ a b c))) := by
  intro a; fin_cases a <;> decide
def Ú.ἤ {V : Type*} (w : Ú V) := w.first :: w.ὃ
def Ú.map {V W : Type*} (f : V → W) (p : Ú V) : Ú W := ⟨f p.first, p.ὃ.map f⟩
@[simp] theorem Ú.vertices_map {V W : Type*} (f : V → W) (p : Ú V) :
    (p.map f).ἤ = p.ἤ.map f := rfl
lemma Ú.edges_map {V W : Type*} (f : V → W) (p : Ú V) :
    (p.map f).edges = p.edges.map (Sym2.map f) := (ä f p.first p.first p.ὃ).symm
lemma Ĩ {V W : Type*} (f : V → W) (j : Ὕ (Ú V)) :
    Ù (j.map (Ú.map f)) = (Ù j).map (Sym2.map f) := by
  induction j with
  | nil => simp [Ù]
  | cons p j k =>
    simp only [Ù,ᾓ,List.sum_cons,ᾍ] at k ⊢
    rw [Ú.edges_map,k]
lemma Ϝ {k n : ℕ} (K : k ≤ n) (B : Ὕ (Ú (ᾕ n)))
    (A : (B.flatMap Ú.ἤ).length ≤ k) :
    ∃ (f : ᾕ k ↪ ᾕ n) (G : Ὕ (Ú (ᾕ k))), B = G.map (Ú.map f) := by
  let S := (B.flatMap Ú.ἤ).toFinset
  obtain ⟨f, _, C⟩ := Η [] List.nodup_nil S (by simp)
    ((List.toFinset_card_le _).trans A) K
  by_cases h : 0 < k
  · let : Nonempty (ᾕ k) := ⟨⟨0,h⟩⟩
    let g := Function.invFun f
    have left (x : ᾕ n) (H : x ∈ S) : f (g x) = x :=
      Function.invFun_eq (C x H)
    refine ⟨f, B.map (.map g), ?_⟩
    rw [ᾒ]
    conv_lhs => rw [← List.map_id B]
    apply List.map_congr_left
    intro p J
    obtain ⟨a, E⟩ := p
    have j (t : ᾕ n) (D : t ∈ a :: E) : t ∈ S :=
      ᾆ.mpr (ᾉ.mpr ⟨_, J, D⟩)
    dsimp [Ú.map]
    congr 1
    · exact (left a (j a (by simp))).symm
    · rw [ᾒ]
      conv_lhs => rw [← List.map_id E]
      exact List.map_congr_left λ t D => (left t (j t (ώ _ D))).symm
  · cases B with
    | nil => exact ⟨f, [], rfl⟩
    | cons p B => simp [Ú.ἤ] at A; omega
lemma κ {k n : ℕ} (f : ᾕ k ↪ ᾕ n) (j : Ὕ (Ú (ᾕ k)))
    (P : Ì (ᾕ n)) (full : Â P + Ù (j.map (.map f)) ∈ Æ (ᾕ n))
    (m : Ὓ ℕ) (g : ∃ s : Ñ k, s.ὅ m (Ù j) = true) :
    ∃ Q : Ì (ᾕ n), Â Q ∈ Æ (ᾕ n) ∧
      Q.map ὦ = m + P.map ὦ := by
  obtain ⟨s, v⟩ := g
  exact s.sound f m _ v P ((Ĩ f j) ▸ full)
lemma ï {n : ℕ} (C : ὥ (ὤ (ᾕ n))) :
    ∃ p : Ú (ᾕ n), p.ὄ = true ∧ p.ὃ.length + 1 = C.length ∧
      (C.edges : Ὓ (὞ (ᾕ n))) = p.edges ∧
      ∀ x, x ∈ p.ἤ ↔ x ∈ C.walk.support := by
  obtain ⟨v, A, f, j, B, mem⟩ := í C C.base C.walk.start_mem_support
  exact ⟨⟨C.base,v⟩, decide_eq_true ⟨A,f⟩, j.symm, B, mem⟩
def Ń {V : Type*} [ὡ V] (b : Ὕ (Ú V)) (v : V) : Ὕ ὠ :=
  b.map λ p => decide (v ∈ p.ἤ)
def Ξ {k : ℕ} (q : Ὕ ℕ) (b : Ὕ (Ὕ ὠ)) (m : Ὓ ℕ) : Prop :=
  ∀ (j : Ὕ (Ú (ᾕ k))) (v : ᾕ k), (j.map λ p => p.ὃ.length + 1) = q →
    j.all Ú.ὄ = true → Ń j v ∈ b → (Ù j).Nodup →
    ∃ s : Ñ k, s.ὅ m (Ù j) = true
lemma Ű {n k : ℕ} (V : k ≤ n) {E : Ὕ ℕ} {A : Ὕ (Ὕ ὠ)}
    {m : Ὓ ℕ} (C : Ξ (k := k) E A m)
    (P : Ì (ᾕ n)) (D : Ὕ (Ú (ᾕ n))) (v : ᾕ n)
    (full : Â P + Ù D ∈ Æ (ᾕ n)) (U : D.all Ú.ὄ = true)
    (K : (D.map λ p => p.ὃ.length + 1) = E) (J : Ń D v ∈ A)
    (B : v ∈ D.flatMap Ú.ἤ) (G : (D.flatMap Ú.ἤ).length ≤ k) :
    ∃ Q : Ì (ᾕ n), Â Q ∈ Æ (ᾕ n) ∧
      Q.map ὦ = m + P.map ὦ := by
  obtain ⟨f,T,rfl⟩ := Ϝ V D G
  obtain ⟨p,X,W⟩ := ᾉ.mp B
  obtain ⟨q,hq,rfl⟩ := ᾇ.mp X
  obtain ⟨z,_,rfl⟩ := ᾇ.mp (show v ∈ q.ἤ.map f from W)
  apply κ f T P full m
  apply C T z
  · simpa [List.map_map, Ú.map, Function.comp_def] using K
  · apply ᾊ.mpr
    intro p h
    have := ᾊ.mp U (p.map f) (List.mem_map_of_mem h)
    exact decide_eq_true (show p.ἤ.Nodup ∧ 2 ≤ p.ὃ.length from
      ⟨(ό f.injective).mp (of_decide_eq_true this).1,
        by simpa [Ú.map] using (of_decide_eq_true this).2⟩)
  · simpa [Ń, List.map_map, Function.comp_def] using J
  · rw [Ĩ] at full
    apply (nodup_map_iff_of_injective (Sym2.map.injective f.injective)).mp
    apply ή.mpr
    intro e
    have h := ή.mp (ὤ (ᾕ n)).edgeFinset.nodup e
    change (î (ᾕ n)).count e ≤ 1 at h
    have R := le_iff_count.mp (Ģ full) e
    rw [ᾎ] at R
    omega
abbrev Ğ := Ξ (k := 15) [4,3,3]
  [[true,true,false],[false,true,true],[true,true,true]] (5 ::ₘ 5 ::ₘ 0)
abbrev Č := Ξ (k := 15) [4,4,4,3]
  [[true,true,true,false],[true,true,true,true]] (5 ::ₘ 5 ::ₘ 5 ::ₘ 0)
lemma ť {n : ℕ} (X : 15 ≤ n) (q : Ğ)
    (P : Ì (ᾕ n)) (A B C : ὥ (ὤ (ᾕ n))) (v : ᾕ n)
    (full : Â (A ::ₘ B ::ₘ C ::ₘ P) ∈ Æ (ᾕ n))
    (hA : A.length = 4) (hB : B.length = 3) (hC : C.length = 3)
    (W : v ∈ B.walk.support) (x : v ∈ A.walk.support ∨ v ∈ C.walk.support) :
    ∃ Q : Ì (ᾕ n), Â Q ∈ Æ (ᾕ n) ∧
      Q.map ὦ = 5 ::ₘ 5 ::ₘ P.map ὦ := by
  obtain ⟨a, M, lena, S, H⟩ := ï A
  have V : a.ὃ.length = 3 := by omega
  obtain ⟨b, K, lenb, R, G⟩ := ï B
  have U : b.ὃ.length = 2 := by omega
  obtain ⟨c, J, lenc, N, E⟩ := ï C
  have T : c.ὃ.length = 2 := by omega
  have j := (G v).mpr W
  have D : Â P + Ù [a, b, c] ∈ Æ (ᾕ n) := by
    simp only [Â, cons_bind, S, R, N] at full
    simp only [Â, Ù, ᾓ, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    convert full using 1
    abel
  apply (show (∃ Q : Ì (ᾕ n), Â Q ∈ Æ (ᾕ n) ∧
    Q.map ὦ = (5 ::ₘ 5 ::ₘ 0) + P.map ὦ) → _ by simp)
  apply Ű X q P [a, b, c] v D (by simp [M, K, J])
    (by simp [V, U, T])
  · rcases x with Y | hc
    · have h := (H v).mpr Y
      by_cases e : v ∈ c.ἤ <;> simp [Ń, h, j, e]
    · have h := (E v).mpr hc
      by_cases e : v ∈ a.ἤ <;> simp [Ń, h, j, e]
  · simp [j]
  · simp [Ú.ἤ, V, U, T]
lemma ŋ {n : ℕ} (ᾚ : 15 ≤ n) (q : Č)
    (P : Ì (ᾕ n)) (A B C D : ὥ (ὤ (ᾕ n))) (v : ᾕ n)
    (full : Â (A ::ₘ B ::ₘ C ::ₘ D ::ₘ P) ∈ Æ (ᾕ n))
    (hA : A.length = 4) (hB : B.length = 4) (hC : C.length = 4) (hD : D.length = 3)
    (ᾙ : v ∈ A.walk.support) (ᾘ : v ∈ B.walk.support) (ᾗ : v ∈ C.walk.support) :
    ∃ Q : Ì (ᾕ n), Â Q ∈ Æ (ᾕ n) ∧
      Q.map ὦ = 5 ::ₘ 5 ::ₘ 5 ::ₘ P.map ὦ := by
  obtain ⟨a, S, lena, W, H⟩ := ï A
  have ᾖ : a.ὃ.length = 3 := by omega
  obtain ⟨b, R, lenb, V, G⟩ := ï B
  have Z : b.ὃ.length = 3 := by omega
  obtain ⟨c, N, lenc, U, E⟩ := ï C
  have Y : c.ὃ.length = 3 := by omega
  obtain ⟨d, M, lend, T, memd⟩ := ï D
  have X : d.ὃ.length = 2 := by omega
  have j := (G v).mpr ᾘ
  have K := (H v).mpr ᾙ
  have J := (E v).mpr ᾗ
  have x : Â P + Ù [a, b, c, d] ∈ Æ (ᾕ n) := by
    simp only [Â, cons_bind, W, V, U, T] at full
    simp only [Â, Ù, ᾓ, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    convert full using 1
    abel
  apply (show (∃ Q : Ì (ᾕ n), Â Q ∈ Æ (ᾕ n) ∧
    Q.map ὦ = (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) + P.map ὦ) → _ by simp)
  apply Ű ᾚ q P [a, b, c, d] v x (by simp [S, R, N, M])
    (by simp [ᾖ, Z, Y, X])
  · by_cases e : v ∈ d.ἤ <;> simp [Ń, K, j, J, e]
  · simp [j]
  · simp [Ú.ἤ, ᾖ, Z, Y, X]
lemma Ñ.ἲ {k l : ℕ} (f : ᾕ k ↪ ᾕ l) (s : Ñ k)
    (m : Ὓ ℕ) (E : Ὓ (὞ (ᾕ k))) (D : s.ὅ m E = true) :
    ∃ t : Ñ l, t.ὅ m (E.map (Sym2.map f)) = true := by
  induction s generalizing E with
  | Ὄ ps =>
    refine ⟨.Ὄ (ps.map (Ú.map f)), ?_⟩
    simp only [Ñ.ὅ, ᾐ, ᾔ] at D ⊢
    refine ⟨ᾊ.mpr ?_, ?_, (Ĩ f ps).trans (Ὣ _ D.2.2)⟩
    · intro p N
      obtain ⟨q,M,rfl⟩ := ᾇ.mp N
      obtain ⟨K,J⟩ := of_decide_eq_true (ᾊ.mp D.1 q M)
      exact decide_eq_true ⟨(ό f.injective).mpr K, by simpa [Ú.map] using J⟩
    · simpa [ć,Ú.map,Function.comp_def] using D.2.1
  | Ὅ u v w next ih =>
    simp only [Ñ.ὅ, ᾐ, ᾔ] at D
    let F := E.map (Sym2.map f)
    have A (x : ᾕ l) (H : x ≠ f w) (G : Ã (f u) (f v) x F = 1) :
        ∃ t : Ñ l, t.ὅ m (F.map (Ü (f u) (f v) (f w) x)) = true := by
      have C : x ∈ Set.range f := by
        by_contra off
        have h := Ć f u v x off E
        change Ã (f u) (f v) x F = 0 at h
        omega
      obtain ⟨z,rfl⟩ := C
      have L : Ã u v z E = 1 := (ď f u v z E).symm.trans G
      rw [show F.map (Ü (f u) (f v) (f w) (f z)) = _ from ĭ f u v w z E]
      exact ih z _ (D.2 z (λ e => H (Ὣ f e)) L)
    let B (x : ᾕ l) := if h : x ≠ f w ∧ Ã (f u) (f v) x F = 1 then
      (A x h.1 h.2).choose else Ñ.Ὄ []
    refine ⟨.Ὅ (f u) (f v) (f w) B, ?_⟩
    simp only [Ñ.ὅ, ᾐ, ᾔ]
    refine ⟨⟨λ h => D.1.1 (f.injective h), (ď ..).trans D.1.2⟩, ?_⟩
    intro x h G
    simpa only [B, dif_pos (show x ≠ f w ∧ Ã (f u) (f v) x F = 1 from ⟨h,G⟩)]
      using (A x h G).choose_spec
abbrev þ (k : ℕ) (m : Ὓ ℕ) :=
  {E : Ὓ (὞ (ᾕ k)) // ∃ s : Ñ k, s.ὅ m E = true}
def Ἓ {k : ℕ} {m : Ὓ ℕ} (x : Ὕ (þ k m))
    (z : Ὕ ℕ) (j : Ὕ (Ὕ ὠ)) : Prop :=
  ∀ (q : Ὕ (Ú (ᾕ k))) (v : ᾕ k), (q.map λ p => p.ὃ.length + 1) = z →
    q.all Ú.ὄ = true → Ń q v ∈ j → (Ù q).Nodup →
    ∃ c ∈ x, ∃ f : ᾕ k ↪ ᾕ k, Ù q = c.val.map (Sym2.map f)
lemma ī {k : ℕ} {m src allowed} (g : Ὕ (þ k m))
    (h : Ἓ g src allowed) : Ξ (k := k) src allowed m := by
  intro j v A q z C
  obtain ⟨c,_,f,B⟩ := h j v A q z C
  obtain ⟨s,u⟩ := c.property
  rw [B]
  exact s.ἲ f m c.val u
lemma Ŗ : ∀ a b c : ᾕ 8, a < b → b < c → (Ð a b c).Nodup →
    ∃ s : Ñ 8, s.ὅ (4 ::ₘ 5 ::ₘ 0) (Ð a b c) = true := by
  intro a b c q k g
  obtain ⟨f, h|h|h|h⟩ := ἖ a b c q k g
  · rw [h]; exact Ἀ.ἲ ⟨ϥ a b c, f⟩ _ _ Ἒ
  · rw [h]; exact ἇ.ἲ ⟨ϥ a b c, f⟩ _ _ Ἑ
  · rw [h]; exact ἆ.ἲ ⟨ϥ a b c, f⟩ _ _ Ἐ
  · rw [h]; exact ἅ.ἲ ⟨ϥ a b c, f⟩ _ _ ἗
lemma ų {n : ℕ} (j : 15 ≤ n) (P : Ì (ᾕ n)) (A B C : Ë n)
    (u : ᾕ n) (f : Ø (A ::ₘ B ::ₘ C ::ₘ P))
    (E : A.length = 3) (D : B.length = 3) (z : C.length = 3)
    (q : u ∈ Á A) (k : u ∈ Á B) : Õ n (4 ::ₘ 5 ::ₘ lengths P) := by
  obtain ⟨Q, v, w⟩ := Ε j P A B C u ((Í _).mp f) E D z
    (ὺ (ᾆ.mp q))
    (ὺ (ᾆ.mp k)) Ŗ
  exact ⟨Q, (Í _).mpr v, w⟩
structure ū (n : ℕ) : Prop where
  Ἱ (P : Ὓ (Ë n)) (a b : Ë n) :
    Ø (a ::ₘ b ::ₘ P) → a.length + 2 ≤ b.length →
    2 ≤ (Á a ∩ Á b).card →
    Õ n ((a.length + 1) ::ₘ (b.length - 1) ::ₘ lengths P)
  ἵ (r : Ὓ ℕ) (a b : ℕ) :
    3 ≤ a → 3 + a ≤ b → b < n → 3 + a + b ≤ n + 1 →
    Õ n (3 ::ₘ a ::ₘ b ::ₘ r) → Õ n ((3 + a) ::ₘ b ::ₘ r)
  ἶ (P : Ὓ (Ë n)) (a b c d : Ë n) (v : ᾕ n) :
    Ø (a ::ₘ b ::ₘ c ::ₘ d ::ₘ P) →
    a.length = 4 → b.length = 4 → c.length = 4 → d.length = 3 →
    v ∈ Á a → v ∈ Á b → v ∈ Á c →
    Õ n (5 ::ₘ 5 ::ₘ 5 ::ₘ lengths P)
  ἷ (P : Ὓ (Ë n)) (a b c : Ë n) (v : ᾕ n) :
    Ø (a ::ₘ b ::ₘ c ::ₘ P) → a.length = 4 → b.length = 3 → c.length = 3 →
    v ∈ Á b → (v ∈ Á a ∨ v ∈ Á c) →
    Õ n (5 ::ₘ 5 ::ₘ lengths P)
lemma Ī (f : ∀ n, Even n → 15 ≤ n → ū n) :
    ì := by
  apply Ņ
  intro n j k
  have r := f n j k
  exact ⟨r.Ἱ, r.ἵ, γ k,
    r.ἶ, r.ἷ, ų k⟩
structure š (n : ℕ) : Prop where
  Ἱ (P : Ὓ (Ë n)) (a b : Ë n) :
    Ø (a ::ₘ b ::ₘ P) → a.length + 2 ≤ b.length →
    2 ≤ (Á a ∩ Á b).card →
    Õ n ((a.length + 1) ::ₘ (b.length - 1) ::ₘ lengths P)
  ἵ (r : Ὓ ℕ) (a b : ℕ) :
    3 ≤ a → 3 + a ≤ b → b < n → 3 + a + b ≤ n + 1 →
    Õ n (3 ::ₘ a ::ₘ b ::ₘ r) → Õ n ((3 + a) ::ₘ b ::ₘ r)
lemma ń (k : ∀ n, Even n → 15 ≤ n → š n)
    (s : Ğ) (j : Č) :
    ì := by
  apply Ī
  intro n S z
  have r := k n S z
  refine ⟨r.Ἱ, r.ἵ, ?_, ?_⟩
  · intro P A B C D v F M K J T R q N
    obtain ⟨Q,G,H⟩ := ŋ z j P A B C D v
      ((Í _).mp F) M K J T
      (ὺ (ᾆ.mp R))
      (ὺ (ᾆ.mp q))
      (ὺ (ᾆ.mp N))
    exact ⟨Q, (Í _).mpr G, H⟩
  · intro P A B C v F M K J q u
    obtain ⟨Q,G,H⟩ := ť z s P A B C v
      ((Í _).mp F) M K J
      (ὺ (ᾆ.mp q))
      (u.imp (λ h => ὺ (ᾆ.mp h))
        (λ h => ὺ (ᾆ.mp h)))
    exact ⟨Q, (Í _).mpr G, H⟩
abbrev ß := ᾕ 15
abbrev ę := Ὓ (὞ ß)
abbrev Ý := Ὕ (ß × ß)
abbrev è (E : ę) (f : ß → ß) := E.map (Sym2.map f)
def đ (E : ę) := E.Nodup ∧ ∀ e ∈ E, ¬e.IsDiag
lemma Τ {E : ę} (f : ß → ß) (b : đ (è E f)) : đ E :=
  ⟨b.1.of_map _, λ _ c g => b.2 _ (Multiset.mem_map_of_mem _ c) g.map⟩
def Ο {m} (B : Ὕ (þ 15 m)) (E : ę) := ∃ c ∈ B, ∃ f : ß ↪ ß, E = è c.val f
def ϻ {m} (B : Ὕ (þ 15 m)) (E : ę) := ∀ f : ß → ß, đ (è E f) → Ο B (è E f)
def Ĺ (i j x : ß) := if x = j then i else x
def ἂ (w : ℕ) (x : ß) : ß := ⟨(w / 16 ^ x.val % 16) % 15, Nat.mod_lt _ (by decide)⟩
def Θ (p : ß × ß) : ὞ ß := s(p.1, p.2)
def Ò (L : Ý) : ę := ↑(L.map Θ)
def ł (a b : ß) : ß × ß := if a ≤ b then (a, b) else (b, a)
def ĉ (f : ß → ß) (p : ß × ß) : ß × ß := ł (f p.1) (f p.2)
lemma ŭ (E : ę) (f g : ß → ß) : è (è E f) g = è E (g ∘ f) := by
  simp only [è, Multiset.map_map, ᾑ, Sym2.map_map]
lemma ģ (a b : ß) : Θ (ł a b) = s(a, b) := by
  unfold ł Θ; split <;> first | rfl | exact ά
lemma ϐ (f : ß → ß) (L : Ý) : Ò (L.map (ĉ f)) = è (Ò L) f := by
  simp only [Ò, è, ᾒ, Multiset.map_coe, ᾑ, ĉ, ģ]; rfl
def Ė (n : ℕ) : ß := ⟨n % 15, Nat.mod_lt _ (by decide)⟩
def Ţ {α : Type*} [BEq α] : Ὕ α → ὠ
  | [] => true
  | x :: b => !b.any (· == x) && Ţ b
lemma ŕ {α : Type*} [BEq α] [LawfulBEq α] : ∀ {l : Ὕ α}, Ţ l = true ↔ l.Nodup
  | [] => by simp [Ţ]
  | x :: xs => by simp only [Ţ, ᾐ, Bool.not_eq_true', List.any_eq_false, beq_iff_eq, ᾅ, ŕ]; grind
def ķ (L : Ý) : ὠ := L.all (λ p => p.1 != p.2) && Ţ L
lemma ϩ (L : Ý) (h : đ (Ò L)) : ķ L = true := by
  simp only [ķ, ᾐ, ᾊ, bne_iff_ne, ŕ]
  exact ⟨λ p g => h.2 (Θ p) (List.mem_map_of_mem g), List.Nodup.of_map Θ h.1⟩
def ê : ℕ → ℕ → Ý
  | 0, _ => []
  | k + 1, w => (Ė (w % 16), Ė ((w / 16) % 16)) :: ê k (w / 256)
def ϣ (w : ℕ) : Ú ß :=
  ⟨Ė (w % 16), [Ė ((w / 16) % 16), Ė ((w / 256) % 16), Ė ((w / 4096) % 16), Ė ((w / 65536) % 16)]⟩
def ņ : ℕ → ℕ → Ὕ (Ú ß)
  | 0, _ => []
  | k + 1, w => ϣ w :: ņ k (w / 1048576)
def Ἄ : Ὕ (Ú ß) := ņ 224 0x845206452069120694509761049230498109832081650894707421064810893218942023910985427641089450892308924079240798407981072150418204152082170821605142072310871308321075610581206412073240871607546061420682306871067850763216742165120567103261031420432107ba507ba6078210873209ab809ab608792098760a1250a95217254087a506752087a408a1209a8208a9409874089270842609326067930874206721086570981605912081320983214891087210876503542154231842306234087640751205823048120417204672067810548106873057230562405612041620987109456023a10a28909a160a325098450762509426089620879504512085470932406241072640413205321054610ac890acb70acb909813054832a23809a521842506742067240692509123091250912605923082450954709827087630654108427038120541207245046120627407523056230761204312078560a9421a12308125087240421306451078120652109b7809ba806a920625409a78078130672509238094270932707456054320423109a4219a120832503291081260764209ba608326091240623103241067230712305123042910891205241065420812704523064210ba230512405214075420872308124067320784506145081230612309678041230742306791052130981208762098230523108712087610985606245065230872506423083270764507823045210671205421054230
def ÿ : ℕ → ℕ → Ὕ (Ú ß) × ℕ
  | 0, w => ([], w)
  | k + 1, w =>
    if w % 16 == 14 then
      let r := ÿ k (w / 16777216)
      (ϣ (w / 16) :: r.1, r.2)
    else
      let r := ÿ k (w / 256)
      (Ἄ.getD (w % 16 + 14 * ((w / 16) % 16)) ⟨0, [0, 0, 0, 0]⟩ :: r.1, r.2)
def Ἔ : ℕ → ℕ → Ὕ ß × ℕ
  | 0, w => ([], w)
  | f + 1, w => if w % 16 == 0 then ([], w / 16) else
    let r := Ἔ f (w / 16); (Ė (w % 16 - 1) :: r.1, r.2)
def ź (a : ß) : Ὕ ß → ß → Ý
  | [], b => [ł a b]
  | x :: c, b => ł a x :: ź x c b
def Œ (b : Ὕ (Ú ß)) : Ý := b.flatMap λ p => ź p.first p.ὃ p.first
def τ (a b : ß) (L : Ý) : ℕ :=
  L.countP λ p => (p.1 == a && p.2 == b) || (p.1 == b && p.2 == a)
def ϸ (u v x : ß) (L : Ý) : ℕ :=
  if x == u || x == v then 0 else τ u x L + τ v x L
def Ϸ (u v x : ß) : ß := if x == u then v else if x == v then u else x
def ħ (u v w z : ß) (p : ß × ß) : ß × ß :=
  if p.1 == w || p.1 == z || p.2 == w || p.2 == z then
    ł (Ϸ u v p.1) (Ϸ u v p.2)
  else ł p.1 p.2
lemma Ϧ (L : Ý) : Ò (L.map λ p => ł p.1 p.2) = Ò L := by
  simp only [Ò, ᾒ, ᾑ, ģ]; rfl
lemma ϝ (a b : ß) (f : Ὕ ß) : Ò (ź a f b) = À a f b := by
  induction f generalizing a with
  | nil => simp [ź, Ò, À, ģ]
  | cons x f j => simp [ź, Ò, À, ģ, ← j x]
lemma Δ (j : Ὕ (Ú ß)) : Ò (Œ j) = Ù j := by
  induction j with
  | nil => rfl
  | cons p j k =>
    simp only [Œ, Ù, List.flatMap_cons, ᾓ, List.sum_cons, Ò, List.map_append, ← Multiset.coe_add, Ú.edges]
    exact congrArg₂ (· + ·) (ϝ ..) k
lemma ύ (a b : ß) (L : Ý) : τ a b L = (Ò L).count s(a, b) := by
  induction L with
  | nil => rfl
  | cons p j k =>
    rcases p with ⟨x, y⟩
    have A : (Ò ((x, y) :: j)).count s(a, b) = (if s(x, y) = s(a, b) then 1 else 0) + (Ò j).count s(a, b) := by
      change (s(x, y) ::ₘ Ò j).count s(a, b) = _
      rw [count_cons]; by_cases z : s(a, b) = s(x, y) <;> simp [z, eq_comm]; omega
    rw [A, ← k]; unfold τ; rw [List.countP_cons]
    have h2 : (((x == a && y == b) || (x == b && y == a)) = true) ↔ s(x, y) = s(a, b) := by
      simp [Sym2.eq, Sym2.rel_iff']
    split_ifs <;> simp_all; omega
lemma ϫ (u v x : ß) (L : Ý) : ϸ u v x L = Ã u v x (Ò L) := by
  unfold ϸ Ã Å
  rw [ύ, ύ]
  by_cases j : x = u <;> by_cases g : x = v <;> simp [j, g]
lemma Ϯ (u v w z : ß) (p : ß × ß) : Θ (ħ u v w z p) = Ü u v w z (Θ p) := by
  rcases p with ⟨a, b⟩
  have j (x : ß) : Ϸ u v x = Equiv.swap u v x := by
    unfold Ϸ; by_cases D : x = u <;> by_cases C : x = v <;> simp [Equiv.swap_apply_def, D, C]
  change Θ (ħ u v w z (a, b)) = Ü u v w z s(a, b)
  simp only [ħ, Ü, Sym2.lift_mk]
  by_cases h : a = w ∨ a = z ∨ b = w ∨ b = z
  · have A : ((a == w || a == z || b == w || b == z) = true) := by simp; tauto
    simp only [A, ↓reduceIte, if_pos h, ģ, j]
  · have A : ((a == w || a == z || b == w || b == z) = false) := by simp; tauto
    simp only [A, Bool.false_eq_true, ↓reduceIte, if_neg h, ģ]
lemma Ϗ (u v w z : ß) (L : Ý) :
    Ò (L.map (ħ u v w z)) = (Ò L).map (Ü u v w z) := by
  simp [Ò, List.map_map, Function.comp_def, Ϯ]
def Κ (b : Ý → ℕ → ὠ × ℕ) (u v w : ß) (L : Ý) :
    Ὕ ß → ℕ → ὠ × ℕ
  | [], s => (true, s)
  | z :: c, s =>
    let r := b (L.map (ħ u v w z)) s
    if !r.1 then (false, r.2) else Κ b u v w L c r.2
def ş (j : ℕ) : ℕ → Ý → ℕ → ὠ × ℕ
  | 0, _, s => (false, s)
  | fuel + 1, L, s =>
    if s % 16 == 15 then
      let u := Ė ((s / 16) % 16)
      let v := Ė ((s / 256) % 16)
      let w := Ė ((s / 4096) % 16)
      let dz := Ἔ 16 (s / 65536)
      let k := Κ (ş j fuel) u v w L dz.1 dz.2
      let c := (List.finRange 15).all λ z =>
        (z == w || ϸ u v z L != 1) || dz.1.any (· == z)
      (u != v && ϸ u v w L == 1 && c && k.1, k.2)
    else
      let r := ÿ j s
      (r.1.all (λ p => Ţ (p.first :: p.ὃ)) &&
       (Œ r.1).isPerm (L.map λ p => ł p.1 p.2), r.2)
lemma Į : ∀ k w p, p ∈ ņ k w → p.ὃ.length = 4
  | 0, _, _, h => by cases h
  | k + 1, w, p, h => by
    rcases ᾈ.mp h with rfl | h
    · rfl
    · exact Į k _ p h
lemma Ĵ : ∀ k w, (ÿ k w).1.length = k ∧ ∀ p ∈ (ÿ k w).1, p.ὃ.length = 4
  | 0, _ => ⟨rfl, λ _ h => by cases h⟩
  | k + 1, w => by
    unfold ÿ
    split
    · obtain ⟨v, j⟩ := Ĵ k (w / 16777216)
      exact ⟨by simp [v], λ p hp => by rcases ᾈ.mp hp with rfl | hp; rfl; exact j p hp⟩
    · obtain ⟨v, j⟩ := Ĵ k (w / 256)
      refine ⟨by simp [v], λ p hp => ?_⟩
      rcases ᾈ.mp hp with rfl | hp
      · simp only [List.getD_eq_getElem?_getD]
        cases z : Ἄ[w % 16 + 14 * (w / 16 % 16)]? with
        | none => rfl
        | some q => exact Į 224 _ q (List.mem_of_getElem? z)
      · exact j p hp
lemma Š {M : Ὓ ℕ} (g : Ý → ℕ → ὠ × ℕ)
    (j : ∀ L s, (g L s).1 = true → ∃ st : Ñ 15, st.ὅ M (Ò L) = true)
    (u v w : ß) (L : Ý) : ∀ k s, (Κ g u v w L k s).1 = true →
      ∀ z ∈ k, ∃ st : Ñ 15, st.ὅ M (Ò (L.map (ħ u v w z))) = true
  | [], _, _, _, hm => by cases hm
  | z0 :: k, s, A, z, hz => by
    simp only [Κ] at A
    by_cases C : (g (L.map (ħ u v w z0)) s).1 = true
    · simp only [C, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at A
      rcases ᾈ.mp hz with rfl | hz
      · exact j _ _ C
      · exact Š g j u v w L k _ A z hz
    · simp [C] at A
lemma Ş (k : ℕ) : ∀ fuel L s, (ş k fuel L s).1 = true →
    ∃ st : Ñ 15, st.ὅ (replicate k 5) (Ò L) = true
  | 0, _, _, h => by simp [ş] at h
  | fuel + 1, L, s, h => by
    unfold ş at h
    split at h
    · simp only [ᾐ, bne_iff_ne, beq_iff_eq, ᾊ] at h
      rcases h with ⟨⟨⟨K, hw⟩, J⟩, N⟩
      let u := Ė ((s / 16) % 16)
      let v := Ė ((s / 256) % 16)
      let w := Ė ((s / 4096) % 16)
      have D : ∀ z : ß, z ≠ w → Ã u v z (Ò L) = 1 →
          ∃ st : Ñ 15, st.ὅ (replicate k 5) ((Ò L).map (Ü u v w z)) = true := by
        intro z C G
        have U := J z (List.mem_finRange z)
        rw [← ϫ] at G
        simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, List.any_eq_true] at U
        obtain (rfl | hne) | ⟨z', hz', rfl⟩ := U
        · exact absurd rfl C
        · exact absurd G hne
        · rw [← Ϗ]
          exact Š _ (Ş k fuel) u v w L _ _ N z' hz'
      refine ⟨.Ὅ u v w λ z => if hh : z ≠ w ∧ Ã u v z (Ò L) = 1 then
        (D z hh.1 hh.2).choose else .Ὄ [], ?_⟩
      simp only [Ñ.ὅ, ᾐ, ᾔ]
      refine ⟨⟨K, by rwa [← ϫ]⟩, λ z C G => ?_⟩
      simpa only [dif_pos (And.intro C G)] using (D z C G).choose_spec
    · simp only [ᾐ, ᾊ, ŕ] at h
      rcases h with ⟨M, F⟩
      obtain ⟨H, j⟩ := Ĵ k s
      refine ⟨.Ὄ (ÿ k s).1, ?_⟩
      simp only [Ñ.ὅ, ᾐ, ᾊ, ᾔ]
      refine ⟨λ p S => by simp [Ú.ὄ, M p S, j p S], ?_, ?_⟩
      · have : (ÿ k s).1.map (λ p => p.ὃ.length + 1) = List.replicate k 5 := by
          apply List.ext_getElem (by simp [H])
          intro i T _
          simp only [List.getElem_map, List.getElem_replicate]
          have hi' : i < (ÿ k s).1.length := by simp at T; exact T
          have := j _ (List.getElem_mem hi'); omega
        rw [ć, this, coe_replicate]
      · rw [← Δ, ← Ϧ L]
        exact Quot.sound ((List.isPerm_iff.mp F).map _)
def Ϭ (L : Ý) : ℕ := L.foldl (λ m p => max m (max p.1.val p.2.val)) 0
lemma Ἁ (L : Ý) : ∀ p ∈ L, p.1.val ≤ Ϭ L ∧ p.2.val ≤ Ϭ L := by
  have A : ∀ (j : ℕ) (L : Ý),
      (j ≤ L.foldl (λ m p => max m (max p.1.val p.2.val)) j) ∧
      ∀ p ∈ L, p.1.val ≤ L.foldl (λ m p => max m (max p.1.val p.2.val)) j ∧
               p.2.val ≤ L.foldl (λ m p => max m (max p.1.val p.2.val)) j := by
    intro j L
    induction L generalizing j with
    | nil => exact ⟨le_rfl, λ _ h => by cases h⟩
    | cons p ps B =>
      obtain ⟨k, C⟩ := B (max j (max p.1.val p.2.val))
      refine ⟨(le_max_left ..).trans k, λ q hq => ?_⟩
      rcases ᾈ.mp hq with rfl | hq
      · exact ⟨((le_max_left ..).trans (le_max_right ..)).trans k,
               ((le_max_right ..).trans (le_max_right ..)).trans k⟩
      · exact C q hq
  exact (A 0 L).2
def Ϲ (j s b : ℕ) : ß → ß :=
  let c (x : ß) : ß := Ė (if x.val < j then x.val else x.val + 1)
  if 130 ≤ b then c
  else if s % 16 == 15 then
    let a := (s / 16) % 16; let d := (s / 256) % 16
    λ x => c (if x.val == a then Ė d else if x.val == d then Ė a else x)
  else ἂ s
def ϴ (g : Ὕ Ý) (k : ℕ) (L : Ý) (j : ℕ) : ℕ → ℕ → ὠ × ℕ
  | 0, s => (true, s)
  | i + 1, s =>
    let r := ϴ g k L j i s
    if !r.1 then (false, r.2)
    else
      let Q := L.map (ĉ (Ĺ (Ė i) (Ė j)))
      if !ķ Q then (true, r.2)
      else
        let b := r.2 % 256
        let c := if 130 ≤ b then b - 130 else b
        match g[c]? with
        | none => (false, 0)
        | some y =>
          let t := r.2 / 256
          let q := if 130 ≤ b then 0 else if t % 16 == 15 then 3 else Ϭ y + 1
          (c < k && Q.isPerm (y.map (ĉ (Ϲ j t b))), t / 16 ^ q)
def Ἃ (b : Ὕ Ý) (c : ℕ) (L : Ý) : ℕ → ℕ → ὠ × ℕ
  | 0, s => (true, s)
  | j + 1, s =>
    let r := Ἃ b c L j s
    if !r.1 then (false, r.2)
    else ϴ b c L j j r.2
lemma ϒ (z : Ὕ Ý) (A : ℕ) (L : Ý) (j : ℕ) :
    ∀ m s, (ϴ z A L j m s).1 = true → ∀ i < m,
      let Q := L.map (ĉ (Ĺ (Ė i) (Ė j)))
      ķ Q = true → ∃ c < A, ∃ C, z[c]? = some C ∧ ∃ g : ß → ß, Q.isPerm (C.map (ĉ g)) = true
  | 0, _, _, _, F, _ => by omega
  | m + 1, s, h, i, F, E => by
    simp only [ϴ] at h
    split at h
    · simp at h
    · rename_i hok
      have hok' : (ϴ z A L j m s).1 = true := by simp_all
      by_cases D : i < m
      · exact ϒ z A L j m s hok' i D E
      · have : m = i := by omega
        subst this
        simp only [E, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        let b := (ϴ z A L j m s).2 % 256
        let c := if 130 ≤ b then b - 130 else b
        cases hlc : z[c]? with
        | none => simp [c, b, hlc] at h
        | some C =>
          simp only [c, b, hlc, ᾐ, ᾔ] at h
          exact ⟨c, h.1, C, hlc, Ϲ j ((ϴ z A L j m s).2 / 256) b, h.2⟩
lemma ϑ (f : Ὕ Ý) (q : ℕ) (L : Ý) :
    ∀ k s, (Ἃ f q L k s).1 = true → ∀ i j, i < j → j < k →
      let Q := L.map (ĉ (Ĺ (Ė i) (Ė j)))
      ķ Q = true → ∃ c < q, ∃ cl, f[c]? = some cl ∧ ∃ g : ß → ß, Q.isPerm (cl.map (ĉ g)) = true
  | 0, _, _, _, _, _, hj, _ => by omega
  | k + 1, s, h, i, j, z, hjk, A => by
    simp only [Ἃ] at h
    split at h
    · simp at h
    · rename_i hok
      have hok' : (Ἃ f q L k s).1 = true := by simp_all
      by_cases w : j < k
      · exact ϑ f q L k s hok' i j z w A
      · have : k = j := by omega
        subst this
        exact ϒ f q L k k _ h i z A
def ø (g ne : ℕ) (b : Ὕ Ý) (p : ℕ × ℕ) : ὠ :=
  let L := ê ne p.1
  let k := Ϭ L + 1
  let c := ş g 20 L (p.1 / 16 ^ (2 * ne))
  c.1 && k ≤ 15 && (Ἃ b p.2 L k c.2).1
lemma Ļ {U ne : ℕ} (A : Ὕ ℕ)
    (ᾖ : (A.zipIdx 0).all (ø U ne (A.map (ê ne))) = true) :
    ∃ B : Ὕ (þ 15 (replicate U 5)),
      ∀ C (h : C < A.length), ϻ B (Ò (ê ne (A[C]'h))) := by
  let G := A.map (ê ne)
  have K : ∀ C (h : C < A.length), ø U ne G (A[C]'h, C) = true := by
    intro C h
    exact ᾊ.mp ᾖ _ (by rw [List.mem_zipIdx_iff_getElem?]; simp [h])
  have hst' : ∀ d ∈ A, ∃ s : Ñ 15, s.ὅ (replicate U 5) (Ò (ê ne d)) = true := by
    intro d ᾙ
    obtain ⟨C, D, rfl⟩ := List.getElem_of_mem ᾙ
    have ᾝ := K C D
    simp only [ø, ᾐ] at ᾝ
    exact Ş U 20 _ _ ᾝ.1.1
  let B : Ὕ (þ 15 (replicate U 5)) :=
    A.attach.map λ ⟨d, ᾙ⟩ => ⟨Ò (ê ne d), hst' d ᾙ⟩
  refine ⟨B, λ C => ?_⟩
  induction C using Nat.strong_induction_on with
  | h C ᾞ =>
    intro D f Y
    let d := A[C]'D
    let L := ê ne d
    let k := Ϭ L + 1
    have T := K C D
    simp only [ø, ᾐ, ᾔ] at T
    have V : k ≤ 15 := T.1.2
    let g (i : ᾕ k) := f (i.castLE V)
    by_cases inj : Function.Injective g
    · obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair (Fin.castLE V) g (Fin.castLE_injective V) inj
      have ᾛ : (⟨Ò L, hst' d (List.getElem_mem D)⟩ : þ 15 _) ∈ B :=
        ᾇ.mpr ⟨⟨d, List.getElem_mem D⟩, List.mem_attach _ _, rfl⟩
      refine ⟨_, ᾛ, σ.toEmbedding, ?_⟩
      apply ὶ rfl
      intro e ᾢ
      obtain ⟨p, ᾡ, rfl⟩ := ᾇ.mp (show e ∈ L.map Θ from ᾢ)
      apply Sym2.map_congr
      intro v ᾠ
      have hmv := Ἁ L p ᾡ
      have hv' : v.val < k := by rcases Sym2.mem_iff.mp ᾠ with rfl | rfl <;> omega
      exact (hσ ⟨v.val, hv'⟩).symm
    · simp only [Function.Injective] at inj; push Not at inj
      obtain ⟨i, j, eq, X⟩ := inj
      obtain ⟨a, b, ᾜ, ᾗ⟩ : ∃ a b : ᾕ k, a < b ∧ g a = g b :=
        (lt_or_gt_of_ne X).elim (λ h => ⟨i, j, h, eq⟩) (λ h => ⟨j, i, h, eq.symm⟩)
      have J (x : ᾕ k) : Ė x.val = x.castLE V := Fin.ext (Nat.mod_eq_of_lt (lt_of_lt_of_le x.isLt V))
      let Q := L.map (ĉ (Ĺ (Ė a.val) (Ė b.val)))
      have H : è (Ò Q) f = è (Ò L) f := by
        rw [ϐ, ŭ]; congr 1; funext x
        rw [J, J]
        by_cases ᾟ : x = b.castLE V
        · subst x; simpa [Ĺ, g] using ᾗ
        · simp [Ĺ, ᾟ]
      have M : đ (è (Ò Q) f) := H.symm ▸ Y
      have Z : ķ Q = true := ϩ Q (Τ f M)
      obtain ⟨c, ᾛ, ᾣ, W, w, R⟩ := ϑ G C L k _ T.2 a.val b.val ᾜ b.isLt Z
      have hc' : c < A.length := by omega
      have ᾚ : ᾣ = ê ne (A[c]'hc') := by
        simp [G, hc'] at W; exact W.symm
      subst ᾚ
      have ᾘ : Ò Q = è (Ò (ê ne (A[c]'hc'))) w := by
        rw [← ϐ]; exact Quot.sound ((List.isPerm_iff.mp R).map _)
      rw [ᾘ, ŭ] at M H
      exact H ▸ ᾞ c ᾛ hc' (f ∘ w) M
lemma Ŭ (v : Ὕ (Ú ß)) (ὄ : v.all Ú.ὄ = true)
    (z : (Ù v).Nodup) : đ (Ù v) := by
  refine ⟨z,?_⟩
  clear z
  induction v with
  | nil => simp [Ù]
  | cons p v E =>
    obtain ⟨A,F⟩ := Bool.and_eq_true_iff.mp ὄ
    obtain ⟨C,_,eq⟩ := ã p.first p.ὃ (of_decide_eq_true A).1 (of_decide_eq_true A).2
    change ∀ e ∈ p.edges + Ù v, ¬ e.IsDiag
    intro e G
    rcases Multiset.mem_add.mp G with h|h
    · rw [show p.edges = _ from eq.symm] at h
      induction e using ὲ with
      | _ x y => exact (C.walk.adj_of_mem_edges h).ne
    · exact E F _ h
lemma η (p : Ú ß) (z : ß) (j : z ∈ p.ἤ) :
    ∃ l : Ὕ ß, l.length = p.ὃ.length ∧ p.edges = À z l z := by
  obtain ⟨u,r⟩ := p
  rcases ᾈ.mp j with rfl|h
  · exact ⟨r,rfl,rfl⟩
  · obtain ⟨L,R,rfl⟩ := List.append_of_mem h
    refine ⟨R ++ u :: L,by simp; omega,?_⟩
    change À u (L ++ z :: R) u = _
    rw [á,á,add_comm]
lemma ἔ (p : Ú ß) (z : ß) (j : z ∈ p.ἤ) (h : p.ὃ.length + 1 = 3) :
    ∃ a b, p.edges = À z [a,b] z := by
  obtain ⟨l,hl,e⟩ := η p z j
  exact ⟨_,_,List.eq_getElem_of_length_eq_two l (by omega) ▸ e⟩
lemma Ϫ (p : Ú ß) (z : ß) (j : z ∈ p.ἤ) (h : p.ὃ.length + 1 = 4) :
    ∃ a b c, p.edges = À z [a,b,c] z := by
  obtain ⟨l,hl,e⟩ := η p z j
  exact ⟨_,_,_,List.eq_getElem_of_length_eq_three l (by omega) ▸ e⟩
lemma ε {m} {B : Ὕ (þ 15 m)} {E F : ę}
    (b : ϻ B E) (f : ß → ß) (g : đ F) (h : è E f = F) :
    Ο B F := h ▸ b f (h.symm ▸ g)
def ϔ : Ὕ ℕ := [0xc8c743423241312140302010,0x8231520ec743523251312140302010,0x51630e5761530e5761340e2d0763130f43615121605040302010,0x52134001835735610e65534361312140302010,0x43f018343f018343620e32510e43520ec99032510e0765231f43625261512140302010,0x36120e43510e63534361512140302010,0x53127400254127300257431200252437100257ca5776510e9173410e5853410e5856410e0865163f0865310f76654321705040302010,0x56342100365f0343f058765f0452437100243f0385cb43710e0243510e0246510e0865063f76654371512140302010,0x316520404415620304346510202345620104346512002315720404417520304347510202345720104347512002316720404417620304347610202346720104347612002923076421e59cd920854260f57240e19cc9367321e57240e0754270f925a57642e5957632e920854260f0873051f76756542322140302010,0x326140503235061403624531004327140503235071403724531004346720104536720104307971630e7a71630e010763043fcd45610ecd790865360f76543271612150403010,0x31624050531625040563451200231724050531725040537451200234761020253761020274562e2d5b2d74532e62150e0754150f3156210e31010863064f76547262322150403010,0x5671234007567124300756743120078988658123400765812430076584312007658432100765f0678512340077851243007587431200776f0776f068761234007678124300721f0775f0775f0678340e9158340e5876340e910864186f56340e4d56740e4d0975073f61850e43720ed043720e61340e58720e0974271fd05cd0570852063f58340e76520e56340e78520e58740e76520e0975073f0973051f87768565432140302010,0x3217640507321675040767541230098c8b123456700632186405073216850407685412300976f0a8b123685400632187405073218750407785412300976f0a76f0912345870068a43f083195009667830e950854182fd254710e00d19454710e0954172fd2ca59d194ca0974172f0986064f87867654322150403010]
def ἒ : Ὕ ℕ := [0x61540ec87a545342326151413121605040302010,0x45630ed37a655463534232614121605040302010,0x8261730e7b01547342327161413121605040302010,0x838245730ed37a755473534232614121605040302010,0x5c8c7766454434232413121705040302010,0x7425130008245130e377a766454534232513121705040302010,0x76130e46320e01766454634232613121705040302010,0x46730e71320e01766454734232713121705040302010,0x742513000005846510e766564544232615121705040302010,0x24537100157640e3024510e767564544232715121705040302010,0x76230e46520e01766564546252423221705040302010,0x1435720003574120005a9701767564547252423221705040302010,0x74130e64320e01746454434232413121706050302010,0x74530e51320e26746454534232513121706050302010,0x57640e16cb47532e05cb56742ed42d0543150f767565746454423221706050302010,0xd49132756564544232614121706050302010,0x87140e005887540e30d3d51660d5d660d55d17076543170f875442326141218070605040302010,0x76325410028486325410028478140e000278160e0047120e78160e00980753071f875442328171614121605040302010,0x7532614003857561324002848532614003858561324002841b42830e73210e1b47830e73210e1bd638710e0952072f875483734232614121605040302010,0x2776820e262786720e2686230e37030987520f867664544232218070605040302010,0x8988878631f028405613d766454834232813121705040302010,0x6532714002868573124002059932768464544232814121705040302010,0x8b8a8731f0387325410022d3745810e768564544232815121705040302010,0x8a8831f02005846810e867664544232816121705040302010,0x8b6532714002898573124003004d46710e877664544232817121705040302010]
def ἑ : Ὕ ℕ := [0x8d8c817354200283715420029a3703768564548252423221705040302010,0x8c76230e46820e01867664548262423221705040302010,0x8d81547320028354712002049701877664548272423221705040302010,0x651273400265327140028512734002853271400287654e165c47632e1c5ccc1c46230e0643160f877684746454423221705040302010,0x76531240088c8a8712543002873254100285670e005c45632e76850e5c65421e76850e46230e0943160f867685656454423221705040302010,0x31f098d8b817354200383547120039c009b67854e53240e9b67854e75240e2d0943150f877685756454423221705040302010,0x5ba0607ca060629d600874140f845472624232218070605040302010,0x54623710045472631004453160720a543162700a5d6133548372624232813121706050302010,0x547162300a546132700a543162700a28407d84721e407d84621e4072410e0987340f845472624232814121706050302010,0x652437100d65f0d8f8e1683120e5074231e615064231e6174510e0987510f746454834232813121706050302010,0x8e16d795847464544232814121706050302010,0x643251700674326150068f16d850857464544232815121706050302010,0x645732100a64f0a9a74520e26857464548252423221706050302010,0x90741253600664f0a743261500678654e07d846832e41d886421e419a0843180f868565746454423221706050302010,0x24653710072475361007423160750a123465700e75130e29daa16165710ea161d90987510f756554834232813121706050302010,0x76f0f91123465700e939963599975410e5a99630876420f756584544232814121706050302010,0x54326170079124753610070068120ed9867565544232816121706050302010,0x5a65820e01857565548252423221706050302010,0x76f04123465800e658432100c542163800a543182600a543261800a86db407d071254310e63450e12320854261f877654434232413121806050302010,0x76f05423160850a76f0d241563800b453180620a243561800b87a187530e02a187350e02a287150e310643170f877654534232513121806050302010,0x76f072485361007586432100d5482631004866461320e01877654634232613121806050302010,0x76f06423160850a658432100c88db1d01877654734232713121806050302010,0x7532614002915416832008546182300a07600c877664544232614121806050302010,0x542163800a87450e0232877674544232714121806050302010,0x76f0984326150065412836009456180320aa31924510e877665544232615121806050302010]
def ἐ : Ὕ ℕ := [0x76f08241563800b8a000d67510e877675544232715121806050302010,0x71260ee31072160ee310e4e3330876421f389810e0981082150e98330976421f289010e1901082150e90dc0986421f28e233e1e233e0e2dc0987421f28dd33e1dd33e0dddc0987521f098765310f827262524232218070605040302010,0x465237100c745263100c746235100c42f0c2862430e102862830e100662130e2a0432084f837262524232813121706050403010,0x673152400a423165800a523184600a873152400a08511d87150e511d87140e141d0865021f877673524232713121806050403010,0x8735461201287632541012875326140119478354612011939279354612012796325410129753261401187f127935461201187f119289354612012896325410129853261401187f129835461201187f1187f101b78240e93210e1b78940e93210e1b8078910e0952092f1be7da1be6da1b83240ee50a52082f1be7a41be6a41b52e50a52082f0a93073f989787544232614121605040302010,0x95958917354201087f109c001398540e1a3784670e00130583240e130598240e1a086543180f987664544232219080705040302010,0x9a999897969a999897968957312401287f11052039051aa5052038910e0a54082f987664544232918121705040302010,0x9d9c9b9d9c9b981735420119835471201105e948210e05e838210e05e832810e0542082f987664549282423221705040302010,0x9e31f159786f1c31f1597985731240119853271401184670e0049120eea1737ea48230e370a53081f987694846454423221705040302010,0xa09f31f169b98a09f31f169b988917354201289732541012273758910e273759810e59240e85230eeb59840e85230eeb85240e59830eeb0a54082f0a95251f987695856454423221705040302010,0x9f31f179c99959f31f179c99958975412301187f110076820e46910e0086720e46910e2786420e76910e0986120f89670e005c89670e0046820e0a73081f989686766454423221705040302010,0xa09e31f189d9aa086f1c31f189d9a9815473201298354712012009778910e0097e5e72179e621795279830e790a54082f0a97271f989787766454423221705040302010,0xa185f1f87260e001386270e0013ec97260e1aec96270e1aec42380874290f060a13650a1a087643180f985472624232219080706050302010,0x73f2063f2087645301221a3a273f2063f2097645301221a3a2280aed5d2b62810e5d2b330a32083f985472624232918121706050302010,0x71f218135472602181654723021a3a171f219135472602191654723021a385f1f5d9d2b98421e5b4098421e7c400987340f5d9d1389421e5b4089421e7c400a87340f6262150e49320ee49df0e462840ef00a53083f0a96041f989484547262423221706050302010,0x3681254701f3951264701f87460e110186470e1101811126a697460e67a696470e67a66682460e0876190ff197460e67f196470e67f16682460e0876390f087642280f987464544232219080706050302010,0x8657432102465f24a6a5a49657432102465f24a6a5a466a72695471ea72695461ea7f30a87310f162bf2162b500a52085f987464544232918121706050302010,0x8657432102565f25a79657432102565f25a79a74920e260458920e26d258920ef30a87584f987464549282423221706050302010,0x31f23a53681254701f31f23a53951264701ff4682684970e682684960e68f30987594ff464830e01f407950a42082f989484746454423221706050302010,0x86574321026a831f24a7a69657432102665f2631f24a7a68107a8162b5016d789510e1689520e500a53051f810759820e0a63081f989585746454423221706050302010,0x675843210136759432101387560e0013aa001398570e1a29a681570e2975421e81560ef665421e81570ef60a87510faaa90082570ea900d4f511a96775630ef51122096541162f087643180f987565544232219080706050302010,0x76f29ab3428160751aaaa976f29ab3429160751aaaa91a2256910e002b75810e002bd90a62086f987565544232918121706050302010,0x6458730121a7458630121aac6459730121a7459630121aac96542e0457120e96542e82370e57120e96572e67300943170fe975820e01e975620e010a63086f987565549282423221706050302010,0x813246570288132475602831f28aa67584321013913246570289132475602831f28aa675943210139329a55922a55a29a50876120f9329f75922f75a29f70876120f56940ea09b58940ea09b75640e2df00a65086f0a96041f987565948454423221706050302010,0x31254876013685943210133681254901f683125490135389462101f59432618013f885420eabf829a4f8acab0975275f2767820e94210e271294210e0a97520f877694544232219080605040302010]
def Ἇ : Ὕ ℕ := [0x31254876013312546790133681254901f312548790130079120e0c004df90097120e0c79230e820c0482f997230e820c0a98420fa279320e0ca278320ef9a297320e0c0a98530f0a9864610f978776544232219080706050302010,0x86f2db0afaead76f14a9965843210229541263801976f209543261801996001269310e0adbed0a64ed0a84261f877654934232913121806050302010,0x86f2fb2b1ad76f15aa965843210239541263801d938546210219543261801a97ea0232fa0d3287450e02320975197f877694544232914121806050302010,0x86f31b4b3ae76f163429160851a76f249541263801e938456012219543261801b9831a884510e21a85021a867510e0976274f877695544232915121806050302010,0x75432816014b3b1af76f18ab9586432102495412836016938546210209700fb0c879676544232916121806050302010,0xb4b2b076f173429160851a965843210239541263801999000d15978776544232917121806050302010,0x46758321019468573210254875632101976f19ac76f259541263801c9384560121f9543261801c9b68fdab68fca46887520eab0976274f877695549252423221806050302010,0x713548260204875632101976f1b8459630121a95864321025954128360159543281601569230e1201879676549262423221806050302010,0x4685732102576f1aac9c2167920e01978776549272423221806050302010,0x7586432102631f2fb17695432101c9132485602895412836017918543260219543281601796754e070d46732efa0d76421efa210643170f879676946454423221806050302010,0x31f30b2312548760139541263801a9543261801a94780e310194780ead0194780e00150842092f978776947454423221806050302010,0x7132465802731f3148756321019b376f1e65f2695412836018918453062219543281601898765e00fb45932ea3fb95421ea369230e0943190f879676956554423221806050302010,0x31f3246857321025b476f1d9541263801b9384560121f9543261801b9f95780e000245732e830275421e83310a43170f978776957554423221806050302010,0x71324658027758643210267541263801471354826020754328160147695432101c913246580279586432102695412638014913548260209543281601486f1c001268910e0084960084d10a98261f988796867654423221806050302010,0xb55796432103378962e93250e2078952eb02078942eb0530765390f79862e93250e2068952e422068942e42530865390f79852eb02069852e422058942e42380875390f79842eb05369842e425359842e42380876390f79832e855369832e435359832e43380876490f087654180f987262524232219080706050403010,0x8465372103463f348736452103443f34b69465372103463f349736452103443f34b642382a93271e382a93261e282a93251e287d93281e87260e2a93281e86270e2a93281e85270e7d0876280f0a8763410f626952810eb26952810e65382a0932094f62691098721eb11098621e621098521e623379842e381069842e281059842e28330876190f0a8762480f0a32083f987262524232918121706050403010,0x8456732101f6498532101f8356492101f6458392101f846539210336358192401f3a022c63250e0d2c08022c0973173f6a7b9692140e67820e1092150e7b960a96421f6a7b0c92140e121092150e7b0c0a76421f440242510e92360e0d42510e92780e0242510e0973173f44022a92360e0d2a92780e022a0973173f0a9765310f877692524232219080605040302010,0x8456732101f6459732101f846539210338459732101f97852e76240e1a97842e861a97832e86200654180f87952e76240e6b87942e866b87932e86340654190f97650e52c997250e9cc997250e6442610e0654162f0a98620f978776524232219080706050403010,0x5246738102eb75248736102e8764235102b42f2b945673210209431265802695312846026945126380259458632103494532618025945873210206a87930e3d6a643d93250e510c0842096f877693524232913121806050403010,0x743528160223248756102e5238746102e5248736102e945763012219431285602493512846024945128360249458362103463250e340c6c340c1861250e3d0732093f879676524232916121806050403010,0x53f3543f35b7945673210219431265802593512846025945126380259458732102153240e0d1552340e0d1591780e453d75231e521574231e08150a65270f0652032f978776524232917121806050403010,0x713548260349457630121f914328560239135284602391452836023943528160236c76240e1a68732e6c2068752e96732e2068742e96732e530765370f67852e69240e1a67842e6c1a67832e6c20087654180f879676926252423221806050403010,0x8456732101f836d390867940e3908ad2c0654192f978776927252423221806050403010,0x71432658022713528460227145263802271354826034743528160229457630121f91432658022913528460229145263802291354826034943528160229457830121f2468930e122469830e122494840a98263f2368930e122369830e122394840a98263f68940e141269840e141268740e14840a98264f0654021f988796867652423221806050403010,0x3217865403165478321031321459670316593241702e654129370319236574102e54f31987126340316239847102eb33063988765745432714121907060403010]
def Ἆ : Ὕ ℕ := [0x3217865402f6547832102f53241967019265149370193219865402f6549832102f54f329871263403243f350b1c17a91c178778140e090973051f988765845432814121907060403010,0x65478321030246159370256549832103054f3027918634025b20b04820b274d0b46820964021f988785655432815121907060403010,0xb0403988785655482523221907060403010,0xbfbebdbc31f38bbbab9bfbebdbc31f38bbbab998f3dbebd98f3a31f3898f39ba98f37a8917354203687f3605e8540589a40e5405a1240e89a30e0a540a2f058a240e6b05b46b05348a930e0b54092f058a240e1105b4110598240e8a930e0b54092f0ba3081fa9a898766454423221705040302010,0x89165432703f98135472603f897645301240c298165472303f98764530123ec1c08a165432703fa8135472603f8a7645301240c2a8165472303fa8764530123ec1c071f3fa9135472603f9a764530124098f40a9165472303f9a764530123ec198f3ea3270e0a3ba1270e0af6a3270e0a130a420a8f060a3bb20a3b0b93093f91270e0a8a320e91270e0a8a920e8a270e0a91320e9a270e0aa79a270e0a8a320e0a942a1f0b32093f650a8a320e060ab5b20ab50b93093f0ba3081fa9a898547262423221706050302010,0x89657432104565f45c7c631f42c5c4c38a657432104565f45c7c631f42c5c4c3a9657432104565f45c798f4431f4298f43c498f41a5470e072ba5470e072b8107a9120ea9470e072b0b95195fa5470e0789a20e0a630a1f6607b66607b681073b9a470e07b60a951a5f66078a920e0b63091f98470e07b6163bf216d79a810e16b5f20b53081f98470e078a920e0b93091f0ba5085fa9a898746454423221706050302010,0x891324657047981324756047891324657048cb31f47cac9c88a1324657047a813247560478a1324657048cb31f47cac9c8a91324657047a913247560479a132465704898f4931f4798f48c998f46a6570e003b98650e5422a6570e00130a720a8faa003b89570e003b0b96096f8a650e6b228a950e6b2291650e8a230e22f59a230e229a650e8a230e220a972a1f0b62096f8a650e1122aa00b58a950e11220b96096f0ba3081fa9a898756554423221706050302010,0xcdcccd18763254a04a9a675432103798f469a65843210419a54126380379a385462103e9a543261803798f37a9670e0013a9870e0096120ea9870e0096720e0973071f18a9230e0118a9530e011800a9510e0a42052f18a9320e0118a9230e011800a9120e096432690fa9877654423221a090806050302010,0x86f4fd2d1d0cfce86f4fd2d1d0cfce76f38c9a96584321042a9541263803ba9385462103f9a5432618039ba000d67a10e000289a10e000d69a10e0b97197fa98776544232a19121806050302010,0x86f52d5d4d386f52d5d4d39a675432103998f489a65843210439a541263803a9a384560123e9a543261803a98f392167a20e013189a20e012169a20e010b97297fa9877654a292423221806050302010,0x86f54d7d631f4dcfcc86f54d7d631f4dcf18763254a04a76f3acba965843210449a541263803ca938546210409a543261803cbc87940e0002b400026a940e000d0a971a7fb7000289a40e000269a40e000d0b97197fb72d7089a40e2d7069a40e2dac0b97497f0ba6041fa98776a49454423221806050302010,0x86f56d9d831f4ed3d086f56d9d831f4ed3d076f3b9a132465804876f459a541263803d9a38456012409a543261803dbd31fd59a10e21fc59a10e21b859a10e0976274f31fd5a910e21fc5a910e21b85a910e0976274fb9b83289a50eb83269a50e87520e320b97597f0ba5251fa98776a59554423221806050302010,0xdad8d631f4fd4d197f58d8d631f4fd4d19a675432103da91324856047a95864321045a95412836038a9185432603fa9543281603898f3a001269a10e00126a910e87a60e0026910e89a60e0026910e00126a910e0b97197f0ba8261fa987a6967654423221806050302010,0xd9d731f50d5d2cdd9d731f50d5d2cd76f3c9a13246580489a65843210449a54126380399a384560123e9a5432618039be47000297a80e000297a60e000d0a971a7f470002470067920e0b83091fa9a797877654423221806050302010,0x89165432705a98135742605a98136742505a89165732405a98165742305a20f59dcdb8a165432705aa8135742605aa8136742505a8a165732405aa8165742305a20f59dcdb71f5aa9135742605aa9136742505aa9165732405aa9165742305a9a7654301259dc98f595506487443a1260e74a9721e8574a9621e430b87490fa4721e4448a9721e4448bb445b0b86294fa4621e44baa9621e44babb447c0b76294f06483b0a9873540f78942e35bc78962e553a78952e55350b76490f68942e06bc79862e553a68952e55060b86490f58942e06a1260e79852e553569852e55060b87490f59842e06a1260e79842ebb3569842ebb060b87590f0a8765380f3c064874a4270e69749a721ea4260e749a621ea4270e0a874a0f94721e73489a721e734872735b0a862a4f94621e73ba9a621e73ba72737c0a762a4f0648a9120e0b9873540f78a42e356a78a62e3c3a78a52e3c350a764a0f68a42e066a7a862e3c3a68a52e3c060a864a0f58a42e06697a852e3c356a852e3c060a874a0f5a842e06697a842e72356a842e72060a875a0f0b8765380f65b18878a32e98260e7168a32e657158a32e65b198a32e97260e7198a32e96270e7198a32e95270eb10876290f0b8763480fa8270e853a89a52e433589a72e5a832e8589a62e5a832e4309875a0f8a972e853a8a962e433a8a952e43350b9876490fb2a8260e94250ea9270e98260e718a270ea9260e98250e0a930a4f0b93093f0ba3081fa9a898726252423221706050403010,0xdeddde93f5b9a456732103e9a14326580419a13528460419a14526380419a45836210599a43526180419a458732103ea9876e883472bda3240e3cbd8807653a0f9a876e88347218a3240e3c188809653a0fa9780e6d95230ea9180e6d95230ea9160e5295230e0a97271fa9780e4594230ea9180e4594230ea9160e0894230e0a97271fa9780e4580a9180e4580a9160e08800a97271f097654190fa9877652423221a090806050403010,0x86f5ee1e053f5d43f5ddf86f5ee1e053f5d43f5ddfa9456732103fa94312658045a93512846045a94512638045a9458362105a9a4352618043a9458732103f083467a10e453483a10e083463a10e0b97273f18bc2c47bc2ca9250e340c0a820a6f89083d89a33d899c1064250e9a130e0c89641089642a0732043fa8761e9a250e3da5231e9a240e0ca4231e9a250e0c09652a0f086541162f0b32093fa98776524232a19121806050403010,0x86f60e3e2dd86f60e3e293f5b9a457630123e9a14326580449a13528460449a14526380449a45836012599a43526180449a457830123e836d398a950e6d396a950e52390a972a7f0867940e3945b439086a940e390a972a7f08ad2c458a930e2c086a930e2c0a972a7f0654192fa98776a29252423221806050403010,0xe498763142505e41f5e98765142305ee2e097f62a8763142505e41f5ea8765142305ee2e09a4576301240a91432856042a91352846042a91452836042a9158432605aa943528160429a457830123e186a250e51186a150e51186a140e140b65321fa9876e73250e61240e67521e89a60ed6cc89a60e73250e0965370f9a680e86519a680e76150e519a680e76140e140765321f9a670e85240e199a670e71199a670e3a61240e0a7654780fa6780e6c8018a9250e63240ea6780e9a250e69240e0a730a3f0b73091fa987a6967652423221806050403010,0x98763142505f41f5f98765142305fe3e1dea8763142505f41f5fa8765142305fe3e1de9a45673210409a14326580439a13528460439a14526380439a45836012599a43526180439a45873210400842a30e15b942a30e15b752a30e1508653a2f0867a30e2cb96d3a910e0867a40e3a910e0a653a2f8367a30e2c5259a30e1559a40e87a30e150a853a2f87940e67a30e52910e0849a30e155a940e87a30e150a863a2fb7ad52910e084a930e15b94a930e150a864a2f0b8654192fa9a797877652423221806050403010,0x76549832104a49876532104a132a7865404b132a4596704b132a6495705c132a6594704b765493a2104a365497a2105ba6543291704a132a9865404b498763a2104a93f5ba9873261404a9a560e04037a560e11030b04030a862a8fa9870e0945910ea2870e0945910ea2560e78930e45910e0b94192fa7890e0945710e8a0945710ea2560e98730e45710e0b94172fa2870e93560e038a73560e038a56030a86283fa2870e91560e278a71560e278a56270a86281f0ba842250f98876554a23221a090706040302010,0x26547839104c26549738105d26549837104c29874536104c29876435105d29876534104ca32178654058a6547832104ca32145967058a32164957062a32165947058a65412937051a6549732105da65432917051a32198654058a6549832104c54f4ca98712634051dfa98732614051ce0998720e7a310e72560e758b72560e98730e8b0b94271f8c3a120e78310e413a120e98310e0b3a120e78310e0a86384f8c468b41758b0b468b0a86184f0642042f98876554a332a13121907060403010,0x654789321063e6e559873261404c29876534104ca3217865404fa6547832104fa32145967056a3216795405ea32165947052a65412937056a6549732105ea65432917052a3219865404fa6549832104f54f4ea9871263404e43f5d98a40e5463b35463a4560e178d09520a7f988765a45432a14121907060403010,0x654789321064e765498732106429876435105da32178654052a65478321050a32145967054a32164957060a32165947054a65412937057a6549732105fa65432917053a32198654052a6549832105054f4da98712634051cf41548d7a560e548da7890e306308620a4f0b3045a10ebd3045a10eb33065a10e78921e0065a10ea5621e008da5421e098d0a76420f0b9751175f9887a5655432a15121907060403010,0x654321789065e865432198706549876532104aa32178654053a65478321053a32145967055a32164957061a32165947055a65412937055a65497321061a65432917055a32198654053a654983210539a560e04037a560e11030b04030a862a8f9887a56554a2523221907060403010]
def Ἅ : Ὕ ℕ := [0x86f70f3f2f1a9f6e31f6cefeeed86f70f3a9f70a9f6fa9f6e31f6cefa9f6ced86f70f3f2f1a9f6e31f6cefeeeda9b6754321067a9b865432106aa9b6584321069a9b5412638067a9b3854621068a9b5432618067a9b8754321067470002c20002c1000d0b971b7f4b00024a000236000d0c971a7f4b00493600c04a00490ca96a7f0cb3091fbab9a9877654423221806050302010,0x86f76f9f8a98763142507441f74a987651423074f7f6f586f76f9a9f769b8763142507441f74b987651423074f7a9f74f586f76f9f8ba8763142507441f74ba87651423074f7f6f5a9b4567321068a9b1432658069a9b1352846069a9b1452638069a9b4583621072a9b4352618069a9b458732106847241dc2241dc124c30b973b7f4b241d4a241d3624c30c973a7f4b24493624c04a24490ca96a7f0cb3093f47231dc2231dc123c30b973b7f4b231d4a231d3623c30c973a7f4b23493623c04a23490ca96a7f0cb3093f471470c21470c114ac0b974b7f4b14704a14703614ac0c974a7f4b14493614c04a14490ca96a7f0cb3094f0654021fbab9a9877652423221806050403010,0xa654321987078a987321654078fa9654321b87078b987321654078a3f78ba3217865406bba6547832106bba3214596706bba32164957073ba3216594706bba6541293706bba65497321073ba6543291706bba3219865406bba6549832106b54f6bba9871263406bf5ba9873261406bed9b560e04037b560e11030b04030a862b8f98a60e0403360403c511030ba82b8f98a40e044c9ba40e044c7ba40e114c0ba82b8f0c752a5f56250378960e250378940e254c0975295f0b2503bd2503b3254c0975275f96540e25c476540e2598210e98540e25c40a86286f8c25c4412598210e0b25c40a86284f0ca875a20fba988765543221b0a0907060403010,0xa65478932107aa65498732107ba65498732107a64f7afdfcfbb65478932107ab65498732107bb65498732107a64f7afdfcfbba32178654070ba6547832106cba32145967070ba32164957076ba32165947070ba6541293706fba65497321074ba6543291706dba32198654070ba6549832106c54f6cba9871263406ff6ba9873261406dee091378b10e094d9ab10e09137ab10e0ca81a8f65430e1378b10e65430e4d9ab10e65430e137ab10e0ca81a8f8c462ba10e41752ba10e0b462ba10e0a86184f8c462ab10e41752ab10e0b462ab10e0a86184f752978b10e46299ab10e75297ab10e0ca81a8f0cb5321f0642042fba9887655432b1a121907060403010,0xa65432178907ba65498732107ca65432198707ba98732145607bfea98732165407bfab65432178907bb65498732107cb65432198707bb98732145607bfeb98732165407ba3f78ba32178654071ba6547832106dba32145967071ba32164957077ba32165947071ab6541293706eba65497321075ab6543291706eba32198654071ba6549832106d54f6dab9871263406ef7ab9873261406eef9b560e04037b560e11030b04030a862b8f98a60e0403360403c511030ba82b8f98a40e044c9ba40e044c7ba40e114c0ba82b8f0c752a5fba98876554b2a23221907060403010,0xba654321789080ba654321987081ba654321987080ba987321456080ba987321654081ba98732165408031f80ba987654321081ba987654321080ba98765432107fca654321789080ca654321987081ca654321987080ac987321456080ca987321654081ca98732165408031f80ca987654321081baf80ca98765432107fbc654321789080cb654321987081cb654321987080bc987321456080cb987321654081bc98732165408031f80cb987654321081baf80cb98765432107fcba3217865407dcba6547832107dcba3214596707dcba3216495707ecba3216594707dcba6541293707dcba6549732107ecba6543291707dcba3219865407dcba6549832107d54f7dcba9871263407dcba9876432107ecba9873261407dffab890e1c19abc90e1c19abc70e87190ca84c8f781c19761c197787190da84b8f78c6197798a50e1976c6190dba7b8f0dc60a4fab890e5617abc90e5617abc70e0b170ca85c8f785617765617770b170da85b8f78c5177798a60e1776c5170dba7b8f0dc70a5fab890e1c09abc90e1c09abc70e87090ca84c8f781c09761c097787090da84b8f78c6097798a50e0976c6090dba7b8f0dc60a4f0753051fcbcaba988765543221907060403010]
def ϓ := ἒ ++ ἑ ++ ἐ ++ Ἇ ++ Ἆ ++ Ἅ
def Ἂ := ϔ.map (ê 10)
def ó := ϓ.map (ê 15)
lemma ἣ : (ϔ.zipIdx 0).all (ø 2 10 Ἂ) = true := by decide +kernel
lemma ἢ : (ἒ.zipIdx 0).all (ø 3 15 ó) = true := by decide +kernel
lemma ἡ : (ἑ.zipIdx 25).all (ø 3 15 ó) = true := by decide +kernel
lemma ἠ : (ἐ.zipIdx 50).all (ø 3 15 ó) = true := by decide +kernel
lemma ἟ : (Ἇ.zipIdx 75).all (ø 3 15 ó) = true := by decide +kernel
lemma ἞ : (Ἆ.zipIdx 100).all (ø 3 15 ó) = true := by decide +kernel
lemma Ἕ : (Ἅ.zipIdx 125).all (ø 3 15 ó) = true := by decide +kernel
lemma Ŀ : Ğ := by
  obtain ⟨B, M⟩ := Ļ ϔ ἣ
  apply ī B
  intro ps z j ὄ E N
  obtain ⟨p,_,rfl,J,j⟩ := ὾.mp j
  obtain ⟨q,_,rfl,P,j⟩ := ὾.mp j
  obtain ⟨r,rfl,H⟩ := List.map_eq_singleton_iff.mp j
  have simple := Ŭ _ ὄ N
  have K : z ∈ q.ἤ ∧ (z ∈ p.ἤ ∨ z ∈ r.ἤ) := by simp [Ń] at E; tauto
  obtain ⟨d,e,eq⟩ := ἔ q z K.1 P
  rcases K.2 with C|C
  · obtain ⟨a,b,c,G⟩ := Ϫ p z C J
    obtain ⟨x,y,F⟩ := ἔ r r.first (by simp [Ú.ἤ]) H
    let f (i : ß) := [z,a,b,c,d,e,r.first,x,y][i.val]?.getD z
    apply ε (M 12 (by decide)) f simple
    have A : Ò (ê 10 (ϔ[12]'(by decide))) =
        À (0:ß) [1,2,3] 0 + (À 0 [4,5] 0 + À 6 [7,8] 6) := by decide +kernel
    rw [A]; change _ = p.edges + (q.edges + (r.edges + 0))
    rw [G,eq,F,add_zero]; simp only [è,ᾍ,ä]; rfl
  · obtain ⟨g,h,F⟩ := ἔ r z C H
    obtain ⟨a,b,c,G⟩ := Ϫ p p.first (by simp [Ú.ἤ]) J
    let f (i : ß) := [z,d,e,g,h,p.first,a,b,c][i.val]?.getD z
    apply ε (M 11 (by decide)) f simple
    have A : Ò (ê 10 (ϔ[11]'(by decide))) =
        À (5:ß) [6,7,8] 5 + (À 0 [1,2] 0 + À 0 [3,4] 0) := by decide +kernel
    rw [A]; change _ = p.edges + (q.edges + (r.edges + 0))
    rw [G,eq,F,add_zero]; simp only [è,ᾍ,ä]; rfl
lemma Ĳ : Č := by
  have F : (ϓ.zipIdx 0).all (ø 3 15 ó) = true := by
    simp only [ϓ, List.zipIdx_append, List.all_append, List.length_append]
    change ((((((ἒ.zipIdx 0).all (ø 3 15 ó) && (ἑ.zipIdx 25).all (ø 3 15 ó)) &&
      (ἐ.zipIdx 50).all (ø 3 15 ó)) && (Ἇ.zipIdx 75).all (ø 3 15 ó)) &&
      (Ἆ.zipIdx 100).all (ø 3 15 ó)) && (Ἅ.zipIdx 125).all (ø 3 15 ó)) = true
    rw [ἢ, ἡ, ἠ, ἟, ἞, Ἕ]; rfl
  obtain ⟨B, P⟩ := Ļ ϓ F
  apply ī B
  intro ps z A ὄ C H
  obtain ⟨p,_,rfl,N,A⟩ := ὾.mp A
  obtain ⟨q,_,rfl,M,A⟩ := ὾.mp A
  obtain ⟨r,_,rfl,K,A⟩ := ὾.mp A
  obtain ⟨s,rfl,J⟩ := List.map_eq_singleton_iff.mp A
  have G : z ∈ p.ἤ ∧ z ∈ q.ἤ ∧ z ∈ r.ἤ := by
    simp [Ń] at C
    rcases C with ⟨a,b,c,_⟩|⟨a,b,c,_⟩ <;> exact ⟨a,b,c⟩
  obtain ⟨a,b,c,S⟩ := Ϫ p z G.1 N
  obtain ⟨d,e,f,eq⟩ := Ϫ q z G.2.1 M
  obtain ⟨g,h,i,R⟩ := Ϫ r z G.2.2 K
  obtain ⟨x,y,Q⟩ := ἔ s s.first (by simp [Ú.ἤ]) J
  let φ (j : ß) := [z,a,b,c,d,e,f,g,h,i,s.first,x,y][j.val]?.getD z
  apply ε (P 130 (by decide +kernel)) φ (Ŭ _ ὄ H)
  have E : Ò (ê 15 (ϓ[130]'(by decide +kernel))) =
      À (0:ß) [1,2,3] 0 + (À 0 [4,5,6] 0 +
      (À 0 [7,8,9] 0 + À 10 [11,12] 10)) := by decide +kernel
  rw [E]; change _ = p.edges + (q.edges + (r.edges + (s.edges + 0)))
  rw [S,eq,R,Q,add_zero]; simp only [è,ᾍ,ä]; rfl
abbrev Ĥ : Ὓ (὞ (ᾕ 6)) :=
  À 2 [0] 3 + À 4 [0,1] 5
lemma Ų {n : ℕ} (f : ᾕ 6 ↪ ᾕ n) (A B : Ὕ (ᾕ n))
    (J : (f 2 :: f 0 :: f 3 :: A).Nodup) (q : f 1 ∉ A)
    (E : (f 4 :: f 0 :: f 1 :: f 5 :: B).Nodup)
    (P : Ì (ᾕ n))
    (full : Â P + (Ĥ.map (Sym2.map f) +
      (À (f 3) A (f 2) + À (f 5) B (f 4))) ∈ Æ (ᾕ n)) :
    (∃ C : Ì (ᾕ n), Â C ∈ Æ (ᾕ n) ∧
      C.map ὦ = (A.length+4) ::ₘ (B.length+3) ::ₘ P.map ὦ) ∨
    (∃ Q : Ì (ᾕ n), Q.map ὦ = P.map ὦ ∧
      Â Q + ((À (2 : ᾕ 6) [1] 3 + À 4 [0,1] 5).map (Sym2.map f) +
        (À (f 3) A (f 2) + À (f 5) B (f 4))) ∈ Æ (ᾕ n)) := by
  have W : f 0 ∉ A := λ h => (ᾅ.mp (ᾅ.mp J).2).1 (by simp [h])
  have V : f 0 ∉ B := λ h => (ᾅ.mp (ᾅ.mp E).2).1 (by simp [h])
  have hb' : f 1 ∉ B := λ h => (ᾅ.mp (ᾅ.mp (ᾅ.mp E).2).2).1 (by simp [h])
  have ext (i : ᾕ 6) (h₁ : i ≠ 0) (h₂ : i ≠ 1) : Å (f 0) (f 1) (f i) :=
    ⟨λ e => h₁ (f.injective e),λ e => h₂ (f.injective e)⟩
  obtain ⟨a₀,a₁⟩ := Ā A (ext 3 (by decide) (by decide))
    (ext 2 (by decide) (by decide)) (λ t G => ⟨λ e => W (e ▸ G),λ e => q (e ▸ G)⟩)
  obtain ⟨b₀,b₁⟩ := Ā B (ext 5 (by decide) (by decide))
    (ext 4 (by decide) (by decide)) (λ t G => ⟨λ e => V (e ▸ G),λ e => hb' (e ▸ G)⟩)
  obtain ⟨z,M,T,Q,K,H⟩ := Đ f 0 1 2 (by decide) Ĥ (by decide) _
    (λ t => by rw [å,a₀,b₀,zero_add])
    (λ S => by rw [ᾍ,a₁,b₁]) P full
  have k : ∀ i : ᾕ 6, i ≠ 2 → Ã 0 1 i Ĥ = 1 → i=3 ∨ i=4 ∨ i=5 := by decide
  rcases k z M T with h|h
  · subst z
    right
    exact ⟨Q,K,(show Ĥ.map (Ü 0 1 2 3) = À 2 [1] 3 + À 4 [0,1] 5 by decide) ▸ H⟩
  · left
    obtain ⟨s,R,U⟩ : ∃ s : ᾕ 6, (s=0 ∨ s=1) ∧ Ĥ.map (Ü 0 1 2 z) =
        À 2 [1,0] 3 + À 4 [s] 5 := by
      rcases h with rfl|rfl
      · exact ⟨1,Or.inr rfl,by decide⟩
      · exact ⟨0,Or.inl rfl,by decide⟩
    have n₁ : (f 2 :: f 1 :: f 0 :: f 3 :: A).Nodup := by
      simp_all [List.nodup_cons]
    have n₂ : (f 4 :: f s :: f 5 :: B).Nodup := by
      rcases R with rfl|rfl <;> simp_all [List.nodup_cons]
    obtain ⟨C,Y,ᾖ⟩ := ã (f 2) (f 1 :: f 0 :: f 3 :: A) n₁ (by simp)
    obtain ⟨D,X,Z⟩ := ã (f 4) (f s :: f 5 :: B) n₂ (by simp)
    refine ⟨C ::ₘ D ::ₘ Q,?_,?_⟩
    · rw [U,ᾍ,ä,ä] at H
      simp only [Â,cons_bind] at H ⊢
      rw [ᾖ,Z,show À (f 2) (f 1 :: f 0 :: f 3 :: A) (f 2) =
        À (f 2) [f 1,f 0] (f 3) + À (f 3) A (f 2) from á (f 2) (f 3) (f 2) [f 1,f 0] A,
        show À (f 4) (f s :: f 5 :: B) (f 4) =
        À (f 4) [f s] (f 5) + À (f 5) B (f 4) from á (f 4) (f 5) (f 4) [f s] B]
      simp only [ᾓ,List.map_nil] at H
      convert H using 1
      abel
    · simp [Y,X,K]
lemma π {n : ℕ} (p u q b v w : ᾕ n) (A B : Ὕ (ᾕ n))
    (V : (p :: u :: q :: A).Nodup) (U : (b :: u :: v :: w :: B).Nodup)
    (M : v ∉ p :: u :: q :: A) (P : Ì (ᾕ n))
    (full : Â P + (À p (u :: q :: A) p + À b (u :: v :: w :: B) b) ∈ Æ (ᾕ n)) :
    (∃ C : Ì (ᾕ n), Â C ∈ Æ (ᾕ n) ∧ C.map ὦ =
      (A.length + 4) ::ₘ (B.length + 3) ::ₘ P.map ὦ) ∨
    (∃ Q : Ì (ᾕ n), Q.map ὦ = P.map ὦ ∧
      Â Q + (À p (v :: q :: A) p + À b (u :: v :: w :: B) b) ∈ Æ (ᾕ n)) := by
  have ndB' : (b :: u :: w :: B).Nodup := by simp_all [List.nodup_cons]
  have E (T : Ὕ (ᾕ n)) (Y : (p :: T).Nodup) (X : T.length = A.length + 3)
      (edges : À p T p + À b (u :: w :: B) b =
        À p (u :: q :: A) p + À b (u :: v :: w :: B) b) :
      ∃ C : Ì (ᾕ n), Â C ∈ Æ (ᾕ n) ∧ C.map ὦ =
        (A.length + 4) ::ₘ (B.length + 3) ::ₘ P.map ὦ := by
    obtain ⟨C,ᾖ,ᾙ⟩ := ã p T Y (by omega)
    obtain ⟨D,Z,ᾘ⟩ := ã b (u :: w :: B) ndB' (by simp)
    refine ⟨C ::ₘ D ::ₘ P,?_,by simp [ᾖ,Z,X]⟩
    simp only [Â,cons_bind]
    rw [ᾙ,ᾘ]
    convert full using 1
    rw [←edges]
    abel
  by_cases wp : w = p
  · subst w
    left
    apply E (v :: u :: q :: A) (by simp_all [List.nodup_cons]; grind) (by simp)
    simp only [À,← ᾏ]
    rw [show s(p,v) = s(v,p) from ά,show s(v,u) = s(u,v) from ά,
      show s(p,u) = s(u,p) from ά]
    abel
  by_cases wq : w = q
  · subst w
    left
    apply E (u :: v :: q :: A) (by simp_all [List.nodup_cons]; grind) (by simp)
    simp only [À,← ᾏ]
    abel
  have k (t) (ᾗ : t = p ∨ t = q) : b ≠ t := by
    intro eq
    have R := ή.mp (ὤ (ᾕ n)).edgeFinset.nodup s(b,u)
    change (î _).count s(b,u) ≤ 1 at R
    have W := le_iff_count.mp (Ģ full) s(b,u)
    rw [ᾎ,ᾎ] at W
    have h₁ : s(b,u) ∈ À p (u :: q :: A) p := by
      rcases ᾗ with rfl|rfl <;> simp [eq,À,ά]
    have h₂ : s(b,u) ∈ À b (u :: v :: w :: B) b := by simp [À]
    have := count_pos.mpr h₁
    have := count_pos.mpr h₂
    omega
  have H : [u,v,p,q,b,w].Nodup := by
    have := k p (Or.inl rfl)
    have := k q (Or.inr rfl)
    simp [List.nodup_cons] at *; grind
  let f : ᾕ 6 ↪ ᾕ n := ⟨[u,v,p,q,b,w].get,H.injective_get⟩
  have J (t) : À p (t :: q :: A) p = À p [t] q + À q A p :=
    á p q p [t] A
  have G : À b (u :: v :: w :: B) b = À b [u,v] w + À w B b :=
    á b w b [u,v] B
  rw [J,G] at full
  have K : Â P + ((À (2 : ᾕ 6) [0] 3 + À 4 [0,1] 5).map (Sym2.map f) +
      (À (f 3) A (f 2) + À (f 5) B (f 4))) ∈ Æ (ᾕ n) := by
    rw [ᾍ,ä,ä]
    change Â P + ((À p [u] q + À b [u,v] w) + (À q A p + À w B b)) ∈ Æ _
    convert full using 1; abel
  obtain done|⟨Q,lQ,hQ⟩ := Ų f A B V (by simpa [f] using
    (show v ∉ A from λ h => M (by simp [h]))) U P K
  · exact Or.inl done
  · refine Or.inr ⟨Q,lQ,?_⟩
    rw [ᾍ,ä,ä] at hQ
    change Â Q + ((À p [v] q + À b [u,v] w) + (À q A p + À w B b)) ∈ Æ _ at hQ
    rw [J,G]
    convert hQ using 1; abel
lemma Ħ {s : ℕ} (R : Ὓ (ᾕ s) → Prop)
    (C : ∀ (i j : ᾕ s) X, (i.val + 1 = j.val ∨ j.val + 1 = i.val) →
      R (i ::ₘ X) → R (j ::ₘ X))
    (X Y : Ὓ (ᾕ s)) (Q : X.card = Y.card) (H : R X) : R Y := by
  have A (i j : ᾕ s) (Z) (M : i.val ≤ j.val) :
      R (i ::ₘ Z) ↔ R (j ::ₘ Z) := by
    obtain ⟨k,N⟩ := j
    induction k with
    | zero =>
      have eq : i = ⟨0,N⟩ := Fin.ext (by simpa using M)
      rw [eq]
    | succ k L =>
      by_cases e : i = ⟨k+1,N⟩
      · rw [e]
      · have ne : i.val ≠ k+1 := λ h => e (Fin.ext h)
        have J : k < s := by omega
        have lt : i.val ≤ k := by change i.val ≤ k+1 at M; omega
        exact (L J lt).trans ⟨C ⟨k,J⟩ _ _ (.inl rfl),C _ ⟨k,J⟩ _ (.inr rfl)⟩
  have G (i j : ᾕ s) (Z) : R (i ::ₘ Z) → R (j ::ₘ Z) := by
    rcases le_total i.val j.val with h|h
    · exact (A i j Z h).mp
    · exact (A j i Z h).mpr
  have B (U W K : Ὓ (ᾕ s)) (D : U.card = W.card) :
      R (U + K) → R (W + K) := by
    induction U using ί generalizing W K with
    | empty =>
      have eq : W = 0 := card_eq_zero.mp (by simpa using D.symm)
      simp [eq]
    | cons i U L =>
      obtain ⟨j,S⟩ := card_pos_iff_exists_mem.mp (show 0 < W.card by simp at D; omega)
      obtain ⟨W,rfl⟩ := exists_cons_of_mem S
      intro h
      have h' := G i j (U + K) (by simpa using h)
      have E := L W (j ::ₘ K) (by simpa using D) (by simpa using h')
      simpa using E
  exact add_zero Y ▸ B X Y 0 Q (by simpa using H)
lemma Ę {s : ℕ} (G : Prop) (R : Ὓ (ᾕ s) → Prop)
    (x : ὜ (ᾕ s)) (D J : ᾕ s) (N : D ∈ x) (Q : J ∉ x)
    (X : Ὓ (ᾕ s)) (base q : ℕ)
    (lo : base ≤ q) (hi : q ≤ base + X.card) (E : R X)
    (὚ : ∀ (i j : ᾕ s) Z, (i.val + 1 = j.val ∨ j.val + 1 = i.val) →
      R (i ::ₘ Z) → G ∨ R (j ::ₘ Z))
    (A : ∀ Z, R Z → base + (Z.filter (· ∈ x)).card = q → G) : G := by
  by_contra h
  let H := q - base
  let Y := replicate H D + replicate (X.card - H) J
  have le : H ≤ X.card := by dsimp [H]; omega
  have L : X.card = Y.card := by simp [Y]; omega
  apply h
  apply A Y (Ħ R
    (λ i j Z adj M => (὚ i j Z adj M).resolve_left h) X Y L E)
  have C (k : ℕ) : ((replicate k D).filter (· ∈ x)).card = k := by
    induction k with
    | zero => simp
    | succ k K => simp [replicate_succ,N,K]
  have B (k : ℕ) : ((replicate k J).filter (· ∈ x)).card = 0 := by
    induction k with
    | zero => simp
    | succ k K => simp [replicate_succ,Q,K]
  simp [Y,C,B,H]
  omega
section
open Matrix
variable {V R : Type*} [ὡ V] [ὢ V] [CommRing R] [IsDomain R]
def ð (i : V) (x : Ὗ V) : R := if some i = x then 1 else 0
omit [IsDomain R] in
lemma ψ (f : V → R) (x : Ὗ V) :
    ∑ i, f i * ð i x = x.elim 0 f := by
  cases x with
  | none => simp [ð]
  | some x => simp [ð,mul_ite]
def Ě (w : Ὗ V → R) (x y : V ⊕ V → Ὗ V) :
    Matrix (V ⊕ V) (V ⊕ V) R :=
  λ Ὃ e => match Ὃ with
    | .inl i => ð i (x e) - ð i (y e)
    | .inr i => ð i (x e) * w (y e) - ð i (y e) * w (x e)
lemma ű (w : Ὗ V → R) (x y : V ⊕ V → Ὗ V)
    (j : ∃ i, w (some i) ≠ w none) : (Ě w x y).det = 0 := by
  let a (i : V) := w none * (w none - w (some i))
  let b (i : V) := w (some i) - w none
  let k : V ⊕ V → R := Ὤ a b
  apply Matrix.exists_vecMul_eq_zero_iff.mp
  refine ⟨k,?_,?_⟩
  · obtain ⟨i,A⟩ := j
    intro eq
    exact A (sub_eq_zero.mp (congrFun eq (Sum.inr i)))
  · funext e
    change ∑ i, k i * Ě w x y i e = 0
    rw [Fintype.sum_sum_type]
    change (∑ i, a i * (ð i (x e) - ð i (y e))) +
      (∑ i, b i * (ð i (x e) * w (y e) - ð i (y e) * w (x e))) = 0
    simp only [mul_sub,Finset.sum_sub_distrib,←mul_assoc,←Finset.sum_mul,ψ]
    cases hx : x e <;> cases hy : y e <;> simp [a,b] <;> ring
def Î (x y : V ⊕ V → Ὗ V) (S : ὜ (V ⊕ V)) :
    Matrix (V ⊕ V) (V ⊕ V) R := λ e Ὃ =>
  match Ὃ with
  | .inl i => if e ∈ S then 0 else ð i (x e) - ð i (y e)
  | .inr i => if e ∈ S then ð i (x e) - ð i (y e) else 0
omit [ὢ V] [IsDomain R] in
lemma Ŧ {K : Type*} [CommRing K] (f : R →+* K)
    (x y : V ⊕ V → Ὗ V) (S : ὜ (V ⊕ V)) :
    (Î x y S : Matrix _ _ R).map f = Î x y S := by
  ext e Ὃ
  cases Ὃ with
  | inl i =>
    by_cases h : e ∈ S <;> by_cases l : some i = x e <;> by_cases r : some i = y e <;>
      simp [Matrix.map_apply,Î,ð,h,l,r]
  | inr i =>
    by_cases h : e ∈ S <;> by_cases l : some i = x e <;> by_cases r : some i = y e <;>
      simp [Matrix.map_apply,Î,ð,h,l,r]
omit [IsDomain R] in
lemma õ (x y : V ⊕ V → Ὗ V) (S : ὜ (V ⊕ V))
    (f : V ⊕ V → R) (e : V ⊕ V) :
    (Î x y S).mulVec f e = if e ∈ S then
      (x e).elim 0 (f ∘ Sum.inr) - (y e).elim 0 (f ∘ Sum.inr) else
      (x e).elim 0 (f ∘ Sum.inl) - (y e).elim 0 (f ∘ Sum.inl) := by
  change (∑ i, Î x y S e i * f i) = _
  rw [Fintype.sum_sum_type]
  by_cases h : e ∈ S <;>
    simp [Î,h,Function.comp_def,sub_mul,Finset.sum_sub_distrib] <;>
    simp only [mul_comm (ð _ _),ψ]
lemma ı (w : Ὗ V → R) (x y : V ⊕ V → Ὗ V)
    (B : ∃ i, w (some i) ≠ w none) :
    ∑ S : ὜ (V ⊕ V), (∏ e ∈ S, (w (x e) * w (y e))) *
      (Î x y S : Matrix _ _ R).det = 0 := by
  let j : Matrix (V ⊕ V) (V ⊕ V) R := Î x y ∅
  let k : Matrix (V ⊕ V) (V ⊕ V) R := λ e i =>
    (w (x e) * w (y e)) * Î x y Finset.univ e i
  let E : V ⊕ V → R := Ὤ (λ _ => 1) (λ i => w (some i))
  have D : (k + j).transpose = Matrix.diagonal E * Ě w x y := by
    ext Ὃ e
    rw [Matrix.diagonal_mul]
    cases Ὃ with
    | inl i =>
      change k e (.inl i) + j e (.inl i) = 1 * (ð i (x e) - ð i (y e))
      simp [k,j,Î]
    | inr i =>
      change k e (.inr i) + j e (.inr i) = w (some i) *
        (ð i (x e) * w (y e) - ð i (y e) * w (x e))
      simp only [k,j,Î,Finset.mem_univ,Finset.notMem_empty,
        ite_true,ite_false,add_zero]
      unfold ð
      split_ifs <;> grind
  have z : (k + j).det = 0 := by
    rw [←Matrix.det_transpose,D,Matrix.det_mul,ű _ _ _ B,mul_zero]
  have C := (Matrix.detRowAlternating (n := V ⊕ V) (R := R)).toMultilinearMap.map_add_univ k j
  change (k + j).det = ∑ S : ὜ (V ⊕ V), Matrix.det (S.piecewise k j) at C
  rw [←z,C]
  apply Finset.sum_congr rfl
  intro S _
  let g (e : V ⊕ V) := if e ∈ S then w (x e) * w (y e) else 1
  have eq : S.piecewise k j =
      Matrix.diagonal g * (Î x y S : Matrix _ _ R) := by
    ext e Ὃ
    rw [Matrix.diagonal_mul]
    by_cases h : e ∈ S <;> cases Ὃ <;>
      simp [Finset.piecewise,k,j,g,Î,h]
  rw [eq,Matrix.det_mul,Matrix.det_diagonal]
  congr 1
  simp [g,Finset.prod_ite_mem]
end
section
open Matrix MvPolynomial
variable {V : Type*} [ὢ V] [ὡ V]
noncomputable def Ç (x y : V ⊕ V → Ὗ V) (S : ὜ (V ⊕ V)) : Ὗ V →₀ ℕ :=
  ∑ e ∈ S, (Finsupp.single (x e) 1 + Finsupp.single (y e) 1)
lemma ò (x y : V ⊕ V → Ὗ V) (S : ὜ (V ⊕ V)) :
    ∑ v, Ç x y S v = 2 * S.card := by
  induction S using ᾄ with
  | empty => simp [Ç]
  | insert e S j ih =>
    simp only [Ç,὿ j,Finsupp.add_apply,
      ᾀ,Finsupp.single_apply,Finset.sum_ite_eq,Finset.mem_univ,
      ite_true,Finset.card_insert_of_notMem j] at *
    omega
omit [ὢ V] in
lemma ώ (x y : V ⊕ V → Ὗ V) (S : ὜ (V ⊕ V)) (a : ℤ) :
    (∏ e ∈ S, (X (x e) * X (y e) : MvPolynomial (Ὗ V) ℤ)) * C a =
      monomial (Ç x y S) a := by
  induction S using ᾄ with
  | empty => simp [Ç]
  | insert e S f j =>
    rw [Finset.prod_insert f,mul_assoc,j]
    simp [X,monomial_mul,Ç,὿ f]
lemma ă [Nonempty V] (x y : V ⊕ V → Ὗ V)
    (S : ὜ (V ⊕ V)) (A : (Î x y S : Matrix _ _ ℤ).det ≠ 0) :
    ∃ T : ὜ (V ⊕ V), T ≠ S ∧ Ç x y T = Ç x y S ∧
      (Î x y T : Matrix _ _ ℤ).det ≠ 0 := by
  let P := MvPolynomial (Ὗ V) ℤ
  have z := ı (X : Ὗ V → P) x y
    (show ∃ i : V, (X (some i) : P) ≠ X none from
      ⟨Classical.arbitrary V,by exact X_injective.ne (by simp)⟩)
  have eq (T : ὜ (V ⊕ V)) :
      (Î x y T : Matrix _ _ P).det = C (Î x y T : Matrix _ _ ℤ).det := by
    rw [RingHom.map_det]
    exact Ὣ Matrix.det (Ŧ C x y T).symm
  simp only [eq,ώ] at z
  let d := Ç x y S
  have B := Ὣ (coeff d) z
  simp only [coeff_sum,coeff_zero,coeff_monomial] at B
  by_contra! unique
  apply A
  have k : (∑ T : ὜ (V ⊕ V), if Ç x y T = d then
      (Î x y T : Matrix _ _ ℤ).det else 0) =
      (Î x y S : Matrix _ _ ℤ).det := by
    rw [Finset.sum_eq_single S]
    · simp [d]
    · intro T _ ne
      split_ifs with h
      · exact unique T ne h
      · rfl
    · simp
  simpa [←k,eq_comm] using B
def Ó (x y : V ⊕ V → Ὗ V) (S : ὜ (V ⊕ V)) : Prop :=
  ∀ v, Ὡ (λ a b => ∃ e ∈ S, x e = a ∧ y e = b) none v
omit [ὢ V] [ὡ V] in
lemma Ą (x y : V ⊕ V → Ὗ V) (S : ὜ (V ⊕ V)) :
    Ó x y S ↔ ∀ f : V → ℤ,
      (∀ e ∈ S, (x e).elim 0 f = (y e).elim 0 f) → ∀ i, f i = 0 := by
  constructor
  · intro B f C i
    have D (u v) (h : Ὡ (λ a b => ∃ e ∈ S, x e = a ∧ y e = b) u v) :
        u.elim 0 f = v.elim 0 f := by
      induction h with
      | rel _ _ h => obtain ⟨e,H,rfl,rfl⟩ := h; exact C e H
      | refl => rfl
      | symm _ _ _ F => exact F.symm
      | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂
    exact (D _ _ (B (some i))).symm
  · intro j
    let rel := Ὡ (λ a b => ∃ e ∈ S, x e = a ∧ y e = b)
    let f (v : V) : ℤ := if rel none (some v) then 0 else 1
    have k (t : Ὗ V) : t.elim 0 f = if rel none t then 0 else 1 := by
      cases t with
      | none => simp [rel,Relation.EqvGen.refl]
      | some => rfl
    have eq (e) (h : e ∈ S) : rel none (x e) ↔ rel none (y e) := by
      have A : rel (x e) (y e) := .rel _ _ ⟨e,h,rfl,rfl⟩
      exact ⟨λ a => .trans _ _ _ a A,λ a => .trans _ _ _ a (.symm _ _ A)⟩
    have zero := j f (λ e h => by rw [k,k,eq e h])
    intro v
    cases v with
    | none => exact .refl _
    | some v =>
      by_contra h
      have := zero v
      simp [f,show ¬rel none (some v) from h] at this
lemma ú (x y : V ⊕ V → Ὗ V) (S : ὜ (V ⊕ V)) :
    (Î x y S : Matrix _ _ ℤ).det ≠ 0 ↔
      Ó x y S ∧ Ó x y Sᶜ := by
  rw [Ą,Ą,ne_eq,←Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · intro j
    constructor
    · intro f h i
      by_contra nz
      let g : V ⊕ V → ℤ := Ὤ (λ _ => 0) f
      apply j
      refine ⟨g,λ z => nz (congrFun z (Sum.inr i)),?_⟩
      funext e
      rw [õ]
      by_cases k : e ∈ S
      · exact (if_pos k).trans (sub_eq_zero.mpr (h e k))
      · rw [if_neg k]; cases x e <;> cases y e <;> simp [g]
    · intro f h i
      by_contra nz
      let g : V ⊕ V → ℤ := Ὤ f (λ _ => 0)
      apply j
      refine ⟨g,λ z => nz (congrFun z (Sum.inl i)),?_⟩
      funext e
      rw [õ]
      by_cases k : e ∈ S
      · rw [if_pos k]; cases x e <;> cases y e <;> simp [g]
      · exact (if_neg k).trans (sub_eq_zero.mpr (h e (by simpa using k)))
  · rintro ⟨B,C⟩ ⟨g,ne,eq⟩
    apply ne
    have A (e) := (õ x y S g e).symm.trans (congrFun eq e)
    funext i
    cases i with
    | inr i => exact B (g ∘ Sum.inr) (λ e h => sub_eq_zero.mp ((if_pos h).symm.trans (A e))) i
    | inl i => exact C (g ∘ Sum.inl) (λ e h =>
        sub_eq_zero.mp ((if_neg (Finset.mem_compl.mp h)).symm.trans (A e))) i
lemma ĝ [Nonempty V] (x y : V ⊕ V → Ὗ V)
    (S : ὜ (V ⊕ V)) (h : Ó x y S) (j : Ó x y Sᶜ) :
    ∃ T : ὜ (V ⊕ V), T ≠ S ∧ Ç x y T = Ç x y S ∧
      Ó x y T ∧ Ó x y Tᶜ := by
  obtain ⟨T,ne,f,q⟩ := ă x y S
    ((ú x y S).mpr ⟨h,j⟩)
  exact ⟨T,ne,f,(ú x y T).mp q⟩
lemma ř {s : ℕ} [Nonempty (ᾕ s)]
    (A B : ᾕ (s+1) ≃ Ὗ (ᾕ s)) :
    let left : ᾕ s ⊕ ᾕ s → Ὗ (ᾕ s) :=
      Ὤ (λ i => A i.castSucc) (λ i => B i.castSucc)
    let right : ᾕ s ⊕ ᾕ s → Ὗ (ᾕ s) :=
      Ὤ (λ i => A i.succ) (λ i => B i.succ)
    let k := Finset.univ.map (ὰ (α := ᾕ s) (β := ᾕ s))
    ∃ T : ὜ (ᾕ s ⊕ ᾕ s), T ≠ k ∧
      Ç left right T = Ç left right k ∧
      Ó left right T ∧ Ó left right Tᶜ ∧
      (∃ i : ᾕ s, Sum.inr i ∉ T) ∧ (∃ j : ᾕ s, Sum.inl j ∈ T) := by
  intro left right k
  suffices both : Ó left right k ∧ Ó left right kᶜ by
    obtain ⟨T,ne,d,D,C⟩ := ĝ left right k both.1 both.2
    have card : T.card = k.card := by
      have h := ò left right T
      rw [d,ò] at h
      omega
    refine ⟨T,ne,d,D,C,?_,?_⟩
    · by_contra! all
      apply ne
      apply Eq.symm
      apply Finset.eq_of_subset_of_card_le _ card.le
      intro e H
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp H
      exact all i
    · by_contra! none
      apply ne
      apply Finset.eq_of_subset_of_card_le _ card.ge
      rintro (i|i) hi
      · exact False.elim (none i hi)
      · simp [k]
  constructor
  all_goals rw [Ą]; intro f H i
  · have G (j : ᾕ s) : (B j.castSucc).elim 0 f = (B j.succ).elim 0 f :=
      H (.inr j) (by simp [k])
    have all (j : ᾕ (s+1)) : (B 0).elim 0 f = (B j).elim 0 f := by
      induction j using Fin.induction with
      | zero => rfl
      | succ j J => exact J.trans (G j)
    simpa using (all (B.symm (some i))).symm.trans (all (B.symm none))
  · have G (j : ᾕ s) : (A j.castSucc).elim 0 f = (A j.succ).elim 0 f :=
      H (.inl j) (by simp [k])
    have all (j : ᾕ (s+1)) : (A 0).elim 0 f = (A j).elim 0 f := by
      induction j using Fin.induction with
      | zero => rfl
      | succ j J => exact J.trans (G j)
    simpa using (all (A.symm (some i))).symm.trans (all (A.symm none))
end
section
variable {V : Type*} [ὢ V] [ὡ V]
def Û (E : Ὓ (὞ V)) : Ὓ V := E.bind Sym2.toMultiset
end
lemma Ŏ {V : Type*} [ὢ V] [ὡ V]
    (G : ὣ V) [DecidableRel G.Adj] (deg : G.IsCycles) (v : V)
    (E : (G.neighborSet v).Nonempty) (B : ∀ a b, G.Adj a b → G.Reachable v a) :
    ∃ C : ὥ (ὤ V), C.length = G.edgeFinset.card ∧
      (C.edges : Ὓ (὞ V)) = G.edgeFinset.val := by
  let K := G.connectedComponentMk v
  obtain ⟨p,J,verts⟩ := deg.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (c := K) (v := v) rfl E
  have mem (e : ὞ V) : e ∈ p.edges ↔ e ∈ G.edgeFinset := by
    constructor
    · exact λ h => ᾋ.mpr (p.edges_subset_edgeSet h)
    · intro h
      induction e using ὲ with
      | h a b =>
        have adj := ᾋ.mp h
        have L : a ∈ p.toSubgraph.verts := by
          rw [verts]
          exact ConnectedComponent.sound (B a b adj).symm
        have := (J.adj_toSubgraph_iff_of_isCycles deg L b).mpr adj
        exact p.mem_edges_toSubgraph.mp this
  have edges : (p.edges : Ὓ (὞ V)) = G.edgeFinset.val := by
    apply Multiset.ext.mpr
    intro e
    by_cases h : e ∈ p.edges
    · exact (ὴ.mp (show (p.edges : Ὓ (὞ V)).Nodup from J.isTrail.edges_nodup) _ h).trans
        (ὴ.mp G.edgeFinset.nodup _ ((mem e).mp h)).symm
    · exact (ᾌ.mpr h).trans (ᾌ.mpr (λ Y => h ((mem e).mpr Y))).symm
  have sub (e) (U : e ∈ p.edges) : e ∈ (ὤ V).edgeSet := by
    induction e using ὲ with
    | h a b => exact (show G.Adj a b from p.edges_subset_edgeSet U).ne
  let q := p.transfer (ὤ V) sub
  have X : q.IsCycle := by
    apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    have H := Walk.isCycle_iff_isPath_tail_and_le_length.mp J
    refine ⟨?_,by simpa [q] using H.2⟩
    rw [Walk.isPath_def, q.support_tail_of_not_nil (Walk.not_nil_iff_lt_length.mpr (by simp [q]; have := J.three_le_length; omega))]
    simpa [q] using J.support_nodup
  refine ⟨⟨v,q,X⟩,?_,?_⟩
  · have Q := Ὣ Multiset.card edges
    change q.length = _
    simpa [q] using Q
  · change (q.edges : Ὓ (὞ V)) = _
    simpa [q] using edges
lemma ũ {V : Type*} [ὡ V] [ὢ V]
    (E : Ὓ (὞ V)) (simple : ∀ z, s(z,z) ∉ E) (x : V) :
    (∑ y, E.count s(x,y)) = (Û E).count x := by
  induction E using ί with
  | empty => simp [Û]
  | cons e E B =>
    induction e using ὲ with
    | h a b =>
      have ne : a ≠ b := by rintro rfl; exact simple a (by simp)
      have tail (z : V) : s(z,z) ∉ E := λ h => simple z (by simp [h])
      have j : Û (s(a,b) ::ₘ E) = a ::ₘ b ::ₘ Û E := by
        rw [Û,cons_bind]
        change ({a,b} : Ὓ V) + E.bind Sym2.toMultiset = _
        simp [Û]
      simp only [count_cons,ᾀ,B tail,j]
      by_cases k : x = a
      · subst x
        have eq (y : V) : s(a,y) = s(a,b) ↔ y = b := by simp [ne]
        simp [eq,ne]
      by_cases A : x = b
      · subst x
        have eq (y : V) : s(b,y) = s(a,b) ↔ y = a := by simp [k]
        simp [eq,k]
      · have eq (y : V) : s(x,y) ≠ s(a,b) := by simp [k,A]
        simp [eq,k,A]
lemma ż {V : Type*} [ὡ V] [ὢ V]
    (E : Ὓ (὞ V)) (P : E.Nodup) (simple : ∀ z, s(z,z) ∉ E)
    (H : ∀ x ∈ Û E, (Û E).count x = 2)
    (v w : V) (K : s(v,w) ∈ E)
    (D : ∀ x y, s(x,y) ∈ E → Relation.ReflTransGen (λ a b => s(a,b) ∈ E) v x) :
    ∃ C : ὥ (ὤ V), C.length = E.card ∧ (C.edges : Ὓ _) = E := by
  let G : ὣ V := {
    Adj := λ a b => s(a,b) ∈ E
    symm := ⟨λ a b h => ά ▸ h⟩
    loopless := ⟨simple⟩ }
  have mem (e : ὞ V) : e ∈ G.edgeFinset ↔ e ∈ E := by
    induction e using ὲ with
    | h a b => exact mem_edgeFinset
  have edges : G.edgeFinset.val = E := by
    apply Multiset.ext.mpr
    intro e
    by_cases h : e ∈ E
    · exact (ὴ.mp G.edgeFinset.nodup e ((mem e).mpr h)).trans
        (ὴ.mp P e h).symm
    · exact (ᾌ.mpr (λ X => h ((mem e).mp X))).trans (ᾌ.mpr h).symm
  have deg : G.IsCycles := by
    intro x J
    obtain ⟨a,Y⟩ := J
    have W : x ∈ Û E := mem_bind.mpr
      ⟨s(x,a),Y,Sym2.mem_toMultiset.mpr (Sym2.mem_mk_left ..)⟩
    have B : G.neighborFinset x = Finset.univ.filter (λ y => s(x,y) ∈ E) := by
      ext y; simp only [mem_neighborFinset,Finset.mem_filter,Finset.mem_univ,true_and]; rfl
    have count (y : V) : E.count s(x,y) = if s(x,y) ∈ E then 1 else 0 := by
      split_ifs with h
      · exact ὴ.mp P _ h
      · exact ᾌ.mpr h
    have eq := ũ E simple x
    simp_rw [count] at eq
    rw [←Finset.card_filter,←B,H x W] at eq
    rw [Set.ncard_eq_toFinset_card,←eq]
    congr 1
    ext y; simp
  have L (x y : V) (h : G.Adj x y) : G.Reachable v x := by
    have Q := D x y h
    clear h
    induction Q with
    | refl => exact .rfl
    | tail _ last U => exact U.trans (show G.Adj _ _ from last).reachable
  obtain ⟨C,l,e⟩ := Ŏ G deg v ⟨w,K⟩ L
  exact ⟨C,l.trans (Ὣ Multiset.card edges),e.trans edges⟩
section
variable {V D : Type*} [ὡ V] [ὡ D]
def Þ (S : ὜ D) (a b : D → V) (L : D → Ὕ V) :=
  ∑ e ∈ S, À (a e) (L e) (b e)
def Ö (S : ὜ D) (a b : D → V) : Ὓ V :=
  ∑ e ∈ S, ({a e,b e} : Ὓ V)
def à (S : ὜ D) (L : D → Ὕ V) : Ὓ V :=
  ∑ e ∈ S, (L e : Ὓ V)
omit [ὡ V] [ὡ D] in
lemma Ź (a b : V) (L : Ὕ V) :
    Û (À a L b) = a ::ₘ b ::ₘ ((L : Ὓ V) + L) := by
  induction L generalizing a with
  | nil => simp [À,Û]; rfl
  | cons t L j =>
    change Û (s(a,t) ::ₘ À t L b) = _
    rw [Û,cons_bind]
    change ({a,t} : Ὓ V) + Û (À t L b) = _
    rw [j,show ({a,t} : Ὓ V) = {a} + {t} from (ᾏ ..).symm]
    simp only [←Multiset.cons_coe,←ᾏ]; abel
omit [ὡ V] in
lemma Ŋ (S : ὜ D) (a b : D → V) (L : D → Ὕ V) :
    Û (Þ S a b L) = Ö S a b + à S L + à S L := by
  induction S using ᾄ with
  | empty => simp [Þ,Ö,à,Û]
  | insert t S k j =>
    simp only [Þ,Ö,à,὿ k] at j ⊢
    rw [show ∀ E F : Ὓ (὞ V), Û (E+F) = Û E + Û F
      from λ E F => add_bind E F Sym2.toMultiset,Ź,j]
    rw [show ({a t,b t} : Ὓ V) = {a t} + {b t} from (ᾏ ..).symm]
    simp only [←ᾏ]; abel
omit [ὡ V] [ὡ D] in
lemma Ů (E : Ὓ (὞ V)) (a b : V) (L : Ὕ V)
    (sub : ∀ e ∈ À a L b, e ∈ E) :
    ∀ t ∈ a :: (L ++ [b]), Relation.ReflTransGen (λ i j => s(i,j) ∈ E) a t := by
  induction L generalizing a with
  | nil =>
    intro t k
    simp at k
    rcases k with rfl|rfl
    · exact .refl
    · exact .single (sub _ (by simp [À]))
  | cons w L q =>
    intro t k
    rcases ᾈ.mp k with rfl|h
    · exact .refl
    · exact (.single (sub _ (by simp [À])) : Relation.ReflTransGen _ a w).trans
        (q w (λ e v => sub e (by simp [À,v])) t h)
omit [ὡ V] [ὡ D] in
lemma Ρ (a b t u : V) (L : Ὕ V) (h : s(t,u) ∈ À a L b) :
    t ∈ a :: (L ++ [b]) := by
  induction L generalizing a with
  | nil => simp [À] at h ⊢; grind
  | cons w L f =>
    rcases Multiset.mem_cons.mp h with eq|tail
    · simp at eq ⊢; grind
    · exact ώ _ (f w tail)
omit [ὡ V] in
lemma ἃ (S : ὜ D) (a b : D → V) (L : D → Ὕ V) :
    (Þ S a b L).card = ∑ e ∈ S, ((L e).length+1) := by
  have j (x y : V) (K : Ὕ V) : (À x K y).card = K.length + 1 := by
    induction K generalizing x with
    | nil => simp [À]
    | cons v K k => simp [À,k]
  change (Þ S a b L).card = _
  induction S using ᾄ with
  | empty => simp [Þ]
  | insert i S q k =>
    unfold Þ at k ⊢
    rw [὿ q,card_add,j,k,὿ q]
lemma Ĭ [ὢ V] (S : ὜ D) (a b : D → V) (L : D → Ὕ V)
    (ᾙ : (Þ S a b L).Nodup) (A : ∀ z, s(z,z) ∉ Þ S a b L)
    (deg : ∀ z ∈ Ö S a b, (Ö S a b).count z = 2)
    (q : (à S L).Nodup) (X : Disjoint (Ö S a b) (à S L))
    (e₀ : D) (W : e₀ ∈ S)
    (Y : ∀ e ∈ S, Ὡ (λ u v => ∃ i ∈ S, a i = u ∧ b i = v) (a e₀) (a e)) :
    ∃ C : ὥ (ὤ V), (C.edges : Ὓ _) = Þ S a b L ∧
      C.length = ∑ e ∈ S, ((L e).length+1) := by
  let E := Þ S a b L
  let Q := Relation.ReflTransGen (λ i j => s(i,j) ∈ E)
  have sub (i) (K : i ∈ S) (k) (ᾛ : k ∈ À (a i) (L i) (b i)) : k ∈ E :=
    Multiset.mem_of_le (Finset.single_le_sum (f := λ i => À (a i) (L i) (b i))
      (λ _ _ => zero_le _) K) ᾛ
  have symm (u v : V) (h : Q u v) : Q v u := by
    induction h with
    | refl => exact .refl
    | tail prev last P => exact (.single (ά ▸ last) : Q _ _).trans P
  have U (u v : V) (h : Ὡ (λ u v => ∃ i ∈ S, a i = u ∧ b i = v) u v) :
      Q u v := by
    induction h with
    | rel _ _ h =>
      obtain ⟨i,K,rfl,rfl⟩ := h
      exact Ů E _ _ _ (sub i K) _ (by simp)
    | refl => exact .refl
    | symm _ _ _ P => exact symm _ _ P
    | trans _ _ _ _ _ P ᾗ => exact P.trans ᾗ
  have H (x y : V) (h : s(x,y) ∈ E) : Q (a e₀) x := by
    have J (ᾖ : ὜ D) (m : s(x,y) ∈ Þ ᾖ a b L) :
        ∃ i ∈ ᾖ, s(x,y) ∈ À (a i) (L i) (b i) := by
      induction ᾖ using ᾄ with
      | empty => simp [Þ] at m
      | insert i ᾖ K P =>
        simp only [Þ,὿ K,mem_add] at m
        rcases m with h|h
        · exact ⟨i,Finset.mem_insert_self ..,h⟩
        · obtain ⟨j,ᾜ,ᾗ⟩ := P h
          exact ⟨j,Finset.mem_insert_of_mem ᾜ,ᾗ⟩
    obtain ⟨i,K,h⟩ := J S h
    exact (U _ _ (Y i K)).trans
      (Ů _ _ _ _ (sub i K) _ (Ρ _ _ _ _ _ h))
  have B (t : V) (h : t ∈ Û E) : (Û E).count t = 2 := by
    change t ∈ Û (Þ S a b L) at h
    rw [Ŋ] at h
    change (Û (Þ S a b L)).count t = _
    rw [Ŋ,ᾎ,ᾎ]
    by_cases Z : t ∈ Ö S a b
    · have ᾘ : t ∉ à S L := Multiset.disjoint_left.mp X Z
      simp [deg _ Z,ᾌ.mpr ᾘ]
    · have mem : t ∈ à S L := by simpa [Z] using h
      simp [ᾌ.mpr Z,ὴ.mp q _ mem]
  have first : ∃ w, s(a e₀,w) ∈ E := by
    cases h : L e₀ with
    | nil => exact ⟨b e₀,sub _ W _ (by simp [h,À])⟩
    | cons t ts => exact ⟨t,sub _ W _ (by simp [h,À])⟩
  obtain ⟨w,ᾚ⟩ := first
  obtain ⟨C,l,e⟩ := ż E ᾙ A B _ _ ᾚ H
  refine ⟨C,e,l.trans ?_⟩
  exact ἃ S a b L
lemma Ł [ὢ V] (S T : ὜ D) (sub : T ⊆ S)
    (a b : D → V) (L : D → Ὕ V) (J : Ὓ V) (Z : J.Nodup)
    (H : Ö S a b = (J+J)+(J+J)) (G : Ö T a b = J+J)
    (Y : (à S L).Nodup) (R : Disjoint J (à S L))
    (P : Ì V) (full : Â P + Þ S a b L ∈ Æ V)
    (q : ∀ U ∈ [T,S \ T], ∃ e₀ ∈ U, ∀ e ∈ U,
      Ὡ (λ u v => ∃ i ∈ U, a i = u ∧ b i = v) (a e₀) (a e)) :
    ∃ C : Ì V, Â C ∈ Æ V ∧ C.map ὦ =
      (∑ e ∈ T, ((L e).length+1)) ::ₘ (∑ e ∈ S \ T, ((L e).length+1)) ::ₘ
        P.map ὦ := by
  have E : Ö (S \ T) a b = J+J := by
    apply add_right_cancel (b := Ö T a b)
    change (∑ i ∈ S \ T, ({a i,b i} : Ὓ V)) + _ = _
    rw [show Ö T a b = ∑ i ∈ T, ({a i,b i} : Ὓ V) by rfl,Finset.sum_sdiff sub]
    exact H.trans (Ὣ ((J+J)+·) G.symm)
  have k (U : ὜ D) (mem : U ∈ [T,S \ T]) (le : U ⊆ S)
      (count : Ö U a b = J+J) :
      ∃ C : ὥ (ὤ V), (C.edges : Ὓ _) = Þ U a b L ∧
        C.length = ∑ i ∈ U, ((L i).length+1) := by
    have ᾗ : Þ U a b L ≤ î V := by
      apply le_trans _ (Ģ full)
      exact (Finset.sum_le_sum_of_subset_of_nonneg le (λ _ _ _ => zero_le _)).trans
        (Multiset.le_add_left ..)
    have ᾖ : à U L ≤ à S L :=
      Finset.sum_le_sum_of_subset_of_nonneg le (λ _ _ _ => zero_le _)
    have W {α} [ὡ α] {A B : Ὓ α} (ᾝ : A ≤ B) (h : B.Nodup) : A.Nodup :=
      ή.mpr (λ e => (le_iff_count.mp ᾝ e).trans (ή.mp h e))
    obtain ⟨e,ᾚ,Q⟩ := q U mem
    apply Ĭ U a b L (W ᾗ (ὤ V).edgeFinset.nodup) _ _
      (W ᾖ Y) _ e ᾚ Q
    · intro z h; exact (show z ≠ z from ᾋ.mp (mem_of_le ᾗ h)) rfl
    · intro z X
      rw [count] at X ⊢
      have h := ὴ.mp Z z ((mem_add.mp X).elim id id)
      simp [h]
    · apply Multiset.disjoint_left.mpr
      intro z X K
      rw [count] at X
      exact Multiset.disjoint_left.mp R ((mem_add.mp X).elim id id) (mem_of_le ᾖ K)
  obtain ⟨A,ᾜ,ᾙ⟩ := k T (by simp) sub G
  obtain ⟨B,ᾛ,ᾘ⟩ := k (S \ T) (by simp) Finset.sdiff_subset E
  refine ⟨A ::ₘ B ::ₘ P,?_,by simp [ᾙ,ᾘ]⟩
  simp only [Â,cons_bind] at full ⊢
  rw [ᾜ,ᾛ]
  rw [show Þ S a b L = Þ (S \ T) a b L + Þ T a b L from
    (Finset.sum_sdiff sub).symm] at full
  convert full using 1
  abel
end
lemma ζ {V : Type*} (L : Ὕ V) (h : 2 ≤ L.length) :
    ∃ q M p, L = q :: (M ++ [p]) := by
  obtain ⟨q,W,rfl⟩ := ὼ (show L ≠ [] by rintro rfl; simp at h)
  obtain ⟨p,M,e⟩ := ὼ (show W.reverse ≠ [] by simp; rintro rfl; simp at h)
  exact ⟨q,M.reverse,p,by simpa using Ὣ (λ w => q :: w.reverse) e⟩
lemma Ż {V} (u p : V) (L : Ὕ V) :
    À u (L ++ [p]) u = À p (u :: L) p := by
  rw [á u p u L [],À,À,←singleton_add,add_comm]
lemma ἄ {V} (x y u v : V) (L : Ὕ V) (f : s(u,v) ∈ À x L y) :
    u ∈ x :: (L ++ [y]) := by
  induction L generalizing x with
  | nil => simp [À] at f ⊢; grind
  | cons t L j =>
    rcases Multiset.mem_cons.mp f with h|h
    · simp at h ⊢; grind
    · exact ώ _ (j _ h)
lemma ϳ {n} (C : ὥ (ὤ (ᾕ n))) (u v : ᾕ n)
    (D : s(u,v) ∈ C.edges) :
    ∃ q M, (u :: v :: (M ++ [q])).Nodup ∧
      (C.edges : Ὓ (὞ (ᾕ n))) = À u (v :: (M ++ [q])) u ∧
      C.length = M.length + 3 := by
  obtain ⟨L,B,E,A,edges,_⟩ := í C u (C.walk.fst_mem_support_of_mem_edges D)
  obtain ⟨i,M,j,rfl⟩ := ζ L E
  have mem : s(u,v) ∈ À u (i :: (M ++ [j])) u := edges ▸ D
  rw [À,á i j u M []] at mem
  have ne : u ≠ i ∧ u ≠ j ∧ u ∉ M := by simp [List.nodup_cons] at B; grind
  have choose : v = i ∨ v = j := by
    rcases Multiset.mem_cons.mp mem with eq|h
    · simp at eq; grind
    · rcases mem_add.mp h with h|h
      · have := ἄ _ _ _ _ _ h
        simp_all
      · simp [À] at h; grind
  rcases choose with rfl|rfl
  · exact ⟨j,M,B,edges,by simp at A; omega⟩
  · refine ⟨i,M.reverse,?_,?_,by simp at A ⊢; omega⟩
    · simp [List.nodup_cons,ὸ] at B ⊢; grind
    · rw [edges]
      simpa [List.reverse_cons,List.append_assoc] using (ĥ u u (i :: (M ++ [v]))).symm
lemma ő {n} (P : Ì (ᾕ n)) (A B : ὥ (ὤ (ᾕ n)))
    (full : Â (A ::ₘ B ::ₘ P) ∈ Æ (ᾕ n)) (u v : ᾕ n)
    (ᾘ : u ∈ A.walk.support) (ᾗ : v ∉ A.walk.support)
    (R : s(u,v) ∈ B.edges) (lb : 4 ≤ B.length) :
    (∃ C : Ì (ᾕ n), Â C ∈ Æ (ᾕ n) ∧
      C.map ὦ = (A.length+1) ::ₘ (B.length-1) ::ₘ P.map ὦ) ∨
    (∃ Q : Ì (ᾕ n), Q.map ὦ = P.map ὦ ∧
      Â Q + ((A.edges : Ὓ (὞ (ᾕ n))).map (Sym2.map (Equiv.swap u v)) +
        (B.edges : Ὓ (὞ (ᾕ n)))) ∈ Æ (ᾕ n)) := by
  obtain ⟨L,Y,X,U,edges,K⟩ := í A u ᾘ
  obtain ⟨q,M,p,rfl⟩ := ζ L X
  obtain ⟨b,W,Z,ᾙ,D⟩ := ϳ B u v R
  obtain ⟨w,N,rfl⟩ := ὼ (show W ≠ [] by rintro rfl; simp at D; omega)
  have V : (A.edges : Ὓ _) = À p (u :: q :: M) p := by
    rw [edges]; exact Ż u p (q :: M)
  have eb' : (B.edges : Ὓ _) = À b (u :: v :: w :: N) b := by
    rw [ᾙ]; exact Ż u b (v :: w :: N)
  have H : (p :: u :: q :: M).Nodup := (List.perm_append_singleton p (u :: q :: M)).nodup_iff.mp Y
  have T : (b :: u :: v :: w :: N).Nodup := (List.perm_append_singleton b (u :: v :: w :: N)).nodup_iff.mp Z
  have j : v ∉ p :: u :: q :: M := by
    have h := mt (K v).1 ᾗ
    simp at h ⊢; grind
  have Ὃ : Â P + (À p (u :: q :: M) p + À b (u :: v :: w :: N) b) ∈ Æ (ᾕ n) := by
    simp only [Â,cons_bind] at full
    rw [V,eb'] at full
    unfold Â
    convert full using 1
    abel
  obtain ⟨C,l,c⟩|⟨Q,lQ,hQ⟩ := π p u q b v w M N H T j P Ὃ
  · left
    refine ⟨C,l,?_⟩
    have ᾖ : A.length+1 = M.length+4 := by simp at U; omega
    have lb' : B.length-1 = N.length+3 := by simp at D; omega
    simpa [ᾖ,lb'] using c
  · right
    refine ⟨Q,lQ,?_⟩
    have G (t : ᾕ n) (h : t ∈ p :: q :: M) : Equiv.swap u v t = t := by
      apply έ <;> simp [List.nodup_cons] at H j h <;> grind
    have J : M.map (Equiv.swap u v) = M := by
      conv_rhs => rw [←List.map_id M]
      exact List.map_congr_left (λ t h => G t (by simp [h]))
    rw [V,eb',ä]
    simpa [G p (by simp),G q (by simp),J] using hQ
def æ {s : ℕ} (T : ὜ (ᾕ s ⊕ ᾕ s)) (b : ᾕ s → ᾕ s ⊕ ᾕ s) :
    ὜ (ᾕ (s+1)) := (Finset.univ.filter (λ i => b i ∈ T)).image Fin.castSucc
lemma Ő {s : ℕ} [Nonempty (ᾕ s)]
    (A B : ᾕ (s+1) ≃ Ὗ (ᾕ s)) (k H : Ὓ (ᾕ (s+1)))
    (gap : k.card+2 ≤ H.card) (G : Prop) (R : Ὓ (ᾕ (s+1)) → Prop)
    (J : R H)
    (὚ : ∀ (i j : ᾕ (s+1)) Z, (i.val + 1 = j.val ∨ j.val + 1 = i.val) →
      R (i ::ₘ Z) → G ∨ R (j ::ₘ Z))
    (C :
      let l : ᾕ s ⊕ ᾕ s → Ὗ (ᾕ s) :=
        Ὤ (λ i => A i.castSucc) (λ i => B i.castSucc)
      let r : ᾕ s ⊕ ᾕ s → Ὗ (ᾕ s) :=
        Ὤ (λ i => A i.succ) (λ i => B i.succ)
      let E := Finset.univ.map (ὰ (α := ᾕ s) (β := ᾕ s))
      ∀ T : ὜ (ᾕ s ⊕ ᾕ s), Ç l r T = Ç l r E →
        Ó l r T → Ó l r Tᶜ → ∀ Z, R Z →
        (k.filter (· ∈ æ T Sum.inl)).card +
          (Z.filter (· ∈ insert (Ὥ s) (æ T Sum.inr))).card = k.card+1 → G) : G := by
  obtain ⟨T,_,deg,c₁,c₂,⟨j,K⟩,_⟩ := ř A B
  have D : j.castSucc ∉ insert (Ὥ s) (æ T Sum.inr) := by
    intro h
    rcases Finset.mem_insert.mp h with e|h
    · have eq := Ὣ Fin.val e
      have := j.isLt
      simp at eq
      omega
    · obtain ⟨i,Q,eq⟩ := Finset.mem_image.mp h
      have e : i = j := Fin.ext (Ὣ (λ z : ᾕ (s+1) => z.val) eq)
      exact K (e ▸ (Finset.mem_filter.mp Q).2)
  have bound : (k.filter (· ∈ æ T Sum.inl)).card ≤ k.card :=
    Multiset.card_le_card (Multiset.filter_le ..)
  exact Ę G R _ (Ὥ s) j.castSucc (Finset.mem_insert_self ..)
    D H _ (k.card+1) (by omega) (by omega) J ὚ (C T deg c₁ c₂)
lemma ϖ {D V : Type*} [ὡ D] [ὡ V]
    (S : ὜ D) (x y : D → V) (v : V) :
    (Ö S x y).count v =
      ∑ e ∈ S, ((if v = x e then 1 else 0) + (if v = y e then 1 else 0)) := by
  induction S using ᾄ with
  | empty => simp [Ö]
  | insert e S k j =>
    unfold Ö at j ⊢
    rw [὿ k,὿ k,ᾎ,j]
    congr 1
    change count v (x e ::ₘ {y e}) = _
    simp [count_cons,count_singleton,add_comm]
lemma Μ {V W : Type*} [ὡ V] [ὡ W]
    (x y : V ⊕ V → Ὗ V) (j : Ὗ V → W) (S T : ὜ (V ⊕ V))
    (B : Ç x y S = Ç x y T) :
    Ö S (j ∘ x) (j ∘ y) = Ö T (j ∘ x) (j ∘ y) := by
  have z : Ö S x y = Ö T x y := by
    ext v
    have A (U : ὜ (V ⊕ V)) : Ç x y U v = (Ö U x y).count v := by
      rw [ϖ]
      induction U using ᾄ with
      | empty => simp [Ç]
      | insert e U D C =>
        unfold Ç at C ⊢
        rw [὿ D,὿ D,Finsupp.add_apply,C,Finsupp.add_apply]
        simp only [Finsupp.single_apply,eq_comm]
    exact (A S).symm.trans ((Ὣ (λ f : Ὗ V →₀ ℕ => f v) B).trans (A T))
  have k (U : ὜ (V ⊕ V)) : (Ö U x y).map j =
      Ö U (j ∘ x) (j ∘ y) := by
    induction U using ᾄ with
    | empty => simp [Ö]
    | insert e U D C =>
      unfold Ö at C ⊢
      simp only [὿ D,map_add,C]
      rfl
  rw [←k,←k,z]
section
variable {V : Type*}
def Ä (B : Ὕ (V × Ὕ V)) := B.flatMap (λ p => p.1 :: p.2)
lemma ϙ [ὡ V] (J : ὜ V) (k : Ὕ V) :
    ∃ (L : Ὕ V) (B : Ὕ (V × Ὕ V)), k = L ++ Ä B ∧
      (∀ x ∈ L, x ∉ J) ∧ ∀ p ∈ B, p.1 ∈ J ∧ ∀ x ∈ p.2, x ∉ J := by
  induction k with
  | nil => exact ⟨[],[],rfl,by simp,by simp⟩
  | cons x k z =>
    obtain ⟨L,B,rfl,j,ὃ⟩ := z
    by_cases q : x ∈ J
    · exact ⟨[],(x,L)::B,rfl,by simp,by simpa using And.intro (And.intro q j) ὃ⟩
    · exact ⟨x::L,B,rfl,by simpa using And.intro q j,ὃ⟩
lemma Λ {B : Ὕ (V × Ὕ V)} (g : (Ä B).Nodup) :
    (B.map Ὢ).Nodup := by
  induction B with
  | nil => simp
  | cons p B j =>
    simp only [Ä,List.flatMap_cons,List.cons_append,ᾅ,
      ὸ,List.mem_append,not_or] at g
    simp only [ᾓ,ᾅ,ᾇ,not_exists]
    refine ⟨?_,j g.2.2.1⟩
    rintro t ⟨ht,eq⟩
    exact g.1.2 (ᾉ.mpr ⟨t,ht,by simp [eq]⟩)
lemma ċ (B : Ὕ (V × Ὕ V)) :
    (B.flatMap Prod.snd).Sublist (Ä B) := by
  induction B with
  | nil => exact .slnil
  | cons p B g =>
    exact List.Sublist.cons _ (g.append_left p.2)
lemma ϯ (B : Ὕ (V × Ὕ V)) :
    (Ä B).length = B.length + (B.map (λ p => p.2.length)).sum := by
  induction B with
  | nil => rfl
  | cons p B ih =>
    simp only [Ä,List.flatMap_cons,List.length_append,List.length_cons,ᾓ,
      List.sum_cons] at *
    omega
lemma ο [ὡ V] (J : ὜ V) (B : Ὕ (V × Ὕ V))
    (ὄ : ∀ p ∈ B, p.1 ∈ J ∧ ∀ x ∈ p.2, x ∉ J) (x : V) :
    x ∈ B.map Ὢ ↔ x ∈ Ä B ∧ x ∈ J := by
  simp only [ᾇ,Ä,ᾉ,ᾈ]
  constructor
  · rintro ⟨p,h,rfl⟩
    exact ⟨⟨p,h,Or.inl rfl⟩,(ὄ p h).1⟩
  · rintro ⟨⟨p,h,eq|mem⟩,hx⟩
    · exact ⟨p,h,eq.symm⟩
    · exact False.elim ((ὄ p h).2 _ mem hx)
lemma Ň {n} (C : Ë n) (x : ᾕ n) :
    x ∈ Á C ↔ x ∈ C.walk.support := by
  simp only [Á,ᾆ]
  constructor
  · exact ὺ
  · intro h
    rw [← C.walk.cons_tail_support,ᾈ] at h
    rcases h with rfl|h
    · rw [← C.walk.support_tail_of_not_nil C.isCycle.not_nil]
      exact C.walk.tail.end_mem_support
    · exact h
structure Ê {n : ℕ} (C : Ë n) (J : ὜ (ᾕ n)) where
  first : ᾕ n
  ἦ : Ὕ (ᾕ n)
  ὃ : Ὕ (ᾕ n × Ὕ (ᾕ n))
  ἧ : first ∈ J
  ὄ : ∀ p ∈ (first,ἦ) :: ὃ, p.1 ∈ J ∧ ∀ x ∈ p.2, x ∉ J
  simple : (first :: (ἦ ++ Ä ὃ)).Nodup
  Ἠ : ∀ x, x ∈ first :: (ἦ ++ Ä ὃ) ↔ x ∈ Á C
  Ἡ : (C.edges : Ὓ _) = À first (ἦ ++ Ä ὃ) first
  length_eq : C.length = (ἦ ++ Ä ὃ).length + 1
lemma Ď {n} (C : Ë n) {J : ὜ (ᾕ n)} (sub : J ⊆ Á C)
    {x} (w : x ∈ J) : ∃ D : Ê C J, D.first = x := by
  obtain ⟨z,E,_,q,edges,k⟩ := í C x ((Ň C x).mp (sub w))
  obtain ⟨L,B,rfl,j,ὄ⟩ := ϙ J z
  exact ⟨⟨x,L,B,w,by simpa using And.intro (And.intro w j) ὄ,E,
    λ v => (k v).trans (Ň C v).symm,edges,q⟩,rfl⟩
lemma Υ (p : V × Ὕ V) (B : Ὕ (V × Ὕ V)) (z : V) :
    À p.1 (p.2 ++ Ä B) z = ∑ i : ᾕ (p::B).length,
      À ((p::B).get i).1 ((p::B).get i).2 (((p::B)[i.val+1]?).elim z Ὢ) := by
  induction B generalizing p with
  | nil => simp [Ä]
  | cons q B j =>
    conv_rhs => change ∑ i : ᾕ ((q :: B).length+1), _
    rw [Fin.sum_univ_succ]
    change À p.1 (p.2 ++ q.1 :: (q.2 ++ Ä B)) z = _
    rw [á,j q]
    rfl
namespace Ê
variable {n} {C : Ë n} {J : ὜ (ᾕ n)} (D : Ê C J)
def ἥ := (D.first,D.ἦ) :: D.ὃ
def ὎ := D.ἥ.flatMap Prod.snd
lemma ὏ : D.὎.Nodup :=
  D.simple.sublist (ċ D.ἥ)
lemma ὐ (x) (f : x ∈ D.὎) : x ∈ Á C ∧ x ∉ J := by
  obtain ⟨p,g,d⟩ := ᾉ.mp f
  exact ⟨(D.Ἠ x).mp ((ċ D.ἥ).subset f),
    (D.ὄ p g).2 x d⟩
lemma ὑ : (C.edges : Ὓ _) = ∑ i : ᾕ D.ἥ.length,
    À (D.ἥ.get i).1 (D.ἥ.get i).2
      ((D.ἥ[i.val+1]?).elim D.first Ὢ) :=
  D.Ἡ.trans (Υ (D.first,D.ἦ) D.ὃ D.first)
lemma ὒ (sub : J ⊆ Á C) : (D.ἥ.map Ὢ).toFinset = J := by
  ext x
  rw [ᾆ,ο J D.ἥ D.ὄ]
  change (x ∈ D.first :: (D.ἦ ++ Ä D.ὃ) ∧ _) ↔ _
  rw [D.Ἠ]
  exact ⟨And.right,λ h => ⟨sub h,h⟩⟩
lemma ὓ (sub : J ⊆ Á C) : D.ἥ.length = J.card := by
  have f := Ὣ Finset.card (D.ὒ sub)
  simpa only [ύ (Λ (B := D.ἥ) D.simple),List.length_map] using f
def ὔ : Ὓ (ᾕ D.ἥ.length) :=
  Finset.univ.val.bind (λ i => replicate (D.ἥ.get i).2.length i)
lemma ὕ : C.length = D.ἥ.length + D.ὔ.card := by
  have j := ϯ D.ἥ
  have k : D.ὔ.card = (D.ἥ.map (λ p => p.2.length)).sum := by
    simp only [ὔ,card_bind,ᾑ,card_replicate]
    change ∑ i : ᾕ D.ἥ.length, (D.ἥ.get i).2.length = _
    rw [← List.sum_ofFn]
    congr 1
    exact List.ext_getElem (by simp) (by simp)
  rw [k,←j]
  simpa [ἥ,Ä] using D.length_eq
noncomputable def ὖ (sub : J ⊆ Á C) : ᾕ D.ἥ.length ≃ J := by
  let f : ᾕ D.ἥ.length → J := λ i =>
    ⟨(D.ἥ.get i).1,(D.ὄ _ (D.ἥ.get_mem i)).1⟩
  apply Equiv.ofBijective f
  constructor
  · intro i j h
    have k := (Λ (B := D.ἥ) D.simple).injective_get
    have eq := Ὣ Subtype.val h
    have H := k (a₁ := i.cast ((List.length_map Ὢ).symm)) (a₂ := j.cast ((List.length_map Ὢ).symm))
    have eq' := H (by simpa [List.get_eq_getElem] using (show (D.ἥ.get i).1 = (D.ἥ.get j).1 from eq))
    exact Fin.ext (Ὣ (λ t : ᾕ (D.ἥ.map Ὢ).length => t.val) eq')
  · intro x
    obtain ⟨x,h⟩ := x
    rw [← D.ὒ sub,ᾆ,ᾇ] at h
    obtain ⟨p,h,e⟩ := h
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp h
    exact ⟨i,Subtype.ext e⟩
end Ê
lemma Ū {n} {A B : Ë n}
    (D : Ê A (Á A ∩ Á B))
    (E : Ê B (Á A ∩ Á B)) :
    (D.὎ ++ E.὎).Nodup := by
  rw [ὸ]
  refine ⟨D.὏,E.὏,?_⟩
  rintro x hx y hy rfl
  have h := D.ὐ x hx
  exact h.2 (Finset.mem_inter.mpr ⟨h.1,(E.ὐ x hy).1⟩)
lemma Ũ {n} (A B : Ë n)
    (K : 2 ≤ (Á A ∩ Á B).card) (gap : A.length + 2 ≤ B.length) :
    let J := Á A ∩ Á B
    ∃ (s : ℕ) (_ : Nonempty (ᾕ s)) (D : Ê A J) (E : Ê B J)
      (d : D.ἥ.length = s+1) (e : E.ἥ.length = s+1)
      (k : Ὗ (ᾕ s) ≃ J)
      (H G : ᾕ (s+1) ≃ Ὗ (ᾕ s)),
      (∀ i, (k (H (Ὦ d i))).val = (D.ἥ.get i).1) ∧
      (∀ i, (k (G (Ὦ e i))).val = (E.ἥ.get i).1) ∧
      (D.ὔ.map (Ὦ d)).card + 2 ≤ (E.ὔ.map (Ὦ e)).card := by
  let J := Á A ∩ Á B
  change 2 ≤ J.card at K
  let s := J.card - 1
  have j : J.card = s+1 := by dsimp [s]; omega
  obtain ⟨x,L⟩ := Finset.card_pos.mp (by omega : 0 < J.card)
  obtain ⟨D,_⟩ := Ď A (J := J) ᾃ L
  obtain ⟨E,_⟩ := Ď B (J := J) ᾂ L
  have d := (D.ὓ ᾃ).trans j
  have e := (E.ὓ ᾂ).trans j
  let w : J ≃ Ὗ (ᾕ s) := (Fintype.equivFinOfCardEq (by simpa using j)).trans (finSuccEquiv s)
  let H := ((finCongr d.symm).trans (D.ὖ ᾃ)).trans w
  let G := ((finCongr e.symm).trans (E.ὖ ᾂ)).trans w
  refine ⟨s,⟨⟨0,by omega⟩⟩,D,E,d,e,w.symm,H,G,?_,?_,?_⟩
  · intro i; simp [H,Ê.ὖ]
  · intro i; simp [G,Ê.ὖ]
  · simp only [card_map]
    have := D.ὕ
    have := E.ὕ
    omega
end
def â {n} (e : ὧ (ᾕ n)) (C : Ë n) : Ë n :=
  let f := (Iso.completeGraph e).toHom
  ⟨e C.base, C.walk.map f, C.isCycle.map (f := f) e.injective⟩
lemma ğ {n} (e : ὧ (ᾕ n)) (C : Ë n) :
    (â e C).edges = C.edges.map (Sym2.map e) := by
  apply Walk.edges_map
lemma č {n} (e : ὧ (ᾕ n)) (C : Ë n) :
    (â e C).walk.support = C.walk.support.map e := by
  apply Walk.support_map
lemma Ĕ {n} (e : ὧ (ᾕ n)) (C : Ë n) :
    (â e C).length = C.length := by
  apply Walk.length_map
lemma ē {n} (P : Ì (ᾕ n)) (A B : Ë n)
    (H : Ø (A ::ₘ B ::ₘ P)) (u v : ᾕ n)
    (G : u ∈ A.walk.support) (D : v ∉ A.walk.support)
    (j : s(u,v) ∈ B.edges) (z : 4 ≤ B.length) :
    Õ n ((A.length+1) ::ₘ (B.length-1) ::ₘ lengths P) ∨
    ∃ Q : Ì (ᾕ n), lengths Q = lengths P ∧
      Ø (â (Equiv.swap u v) A ::ₘ B ::ₘ Q) := by
  obtain ⟨C,full,h⟩ | ⟨Q,h,full⟩ := ő P A B
    ((Í _).mp H) u v G D j z
  · exact Or.inl ⟨C,(Í _).mpr full,h⟩
  · refine Or.inr ⟨Q,h,(Í _).mpr ?_⟩
    convert full using 1
    simp only [Â,cons_bind,ğ,← Multiset.map_coe]
    abel
section
variable {V : Type*}
lemma ϰ (S : Ὕ (V × Ὕ V)) :
    (Ä S).Perm (S.map Ὢ ++ S.flatMap Prod.snd) := by
  induction S with
  | nil => rfl
  | cons p S j =>
    simp only [Ä,List.flatMap_cons,List.cons_append,ᾓ] at j ⊢
    apply List.Perm.cons
    exact (j.append_left p.2).trans (by
      rw [←List.append_assoc,←List.append_assoc]
      exact List.perm_append_comm.append_right _)
lemma ϊ {n} {C : Ë n} {J B : ὜ (ᾕ n)} (D : Ê C J)
    (S : Ὕ (ᾕ n × Ὕ (ᾕ n))) (k : Ä S = Ä D.ἥ)
    (z : (S.map Ὢ).toFinset = B) :
    ∃ E : Ê C B, E.ἥ = S := by
  have simple : (Ä S).Nodup := k ▸ D.simple
  have A := ὸ.mp ((ϰ S).nodup_iff.mp simple)
  have ὄ (p) (G : p ∈ S) : p.1 ∈ B ∧ ∀ x ∈ p.2, x ∉ B := by
    constructor
    · rw [←z]; exact ᾆ.mpr (ᾇ.mpr ⟨p,G,rfl⟩)
    · intro x H h
      rw [←z,ᾆ] at h
      exact A.2.2 x h x (ᾉ.mpr ⟨p,G,H⟩) rfl
  cases S with
  | nil => change [] = D.first :: _ at k; cases k
  | cons p S =>
    have eq : p.1 :: (p.2 ++ Ä S) = D.first :: (D.ἦ ++ Ä D.ὃ) := k
    obtain ⟨first,tail⟩ := List.cons.inj eq
    refine ⟨⟨p.1,p.2,S,(ὄ _ (List.mem_cons_self ..)).1,ὄ,simple,?_,?_,?_⟩,?_⟩
    · intro x; rw [eq]; exact D.Ἠ x
    · rw [first,tail]; exact D.Ἡ
    · rw [tail]; exact D.length_eq
    · cases p; rfl
def ā {V W : Type*} (f : V → W) (p : V × Ὕ V) := (f p.1,p.2.map f)
lemma Ŵ {V W : Type*} (f : V → W) (S : Ὕ (V × Ὕ V)) :
    Ä (S.map (ā f)) = (Ä S).map f := by
  induction S with
  | nil => rfl
  | cons p S g =>
    simp only [Ä,ᾓ,List.flatMap_cons,List.map_append,ᾓ,
      List.cons_append,ā] at g ⊢
    rw [g]
lemma Ō {n} {C : Ë n} {J : ὜ (ᾕ n)} (D : Ê C J)
    (e : ὧ (ᾕ n)) :
    ∃ E : Ê (â e C) (J.map e.toEmbedding),
      E.ἥ = D.ἥ.map (ā e) := by
  let R := D.ὃ.map (ā e)
  have tail : D.ἦ.map e ++ Ä R = (D.ἦ ++ Ä D.ὃ).map e := by
    rw [List.map_append,←Ŵ]
  have z (x : ᾕ n) :
      x ∈ Á (â e C) ↔ e.symm x ∈ Á C := by
    change x ∈ (â e C).walk.support.tail.toFinset ↔ _
    rw [č,←List.map_tail]
    simp only [Á,ᾆ,ᾇ]
    constructor
    · rintro ⟨y,A,rfl⟩; simpa using A
    · intro h; exact ⟨e.symm x,h,e.apply_symm_apply x⟩
  have ὄ (p) (K : p ∈ D.ἥ.map (ā e)) :
      p.1 ∈ J.map e.toEmbedding ∧ ∀ x ∈ p.2, x ∉ J.map e.toEmbedding := by
    obtain ⟨q,H,rfl⟩ := ᾇ.mp K
    have h := D.ὄ q H
    refine ⟨Finset.mem_map.mpr ⟨_,h.1,rfl⟩,?_⟩
    intro x B P
    obtain ⟨y,A,rfl⟩ := ᾇ.mp B
    obtain ⟨w,G,N⟩ := Finset.mem_map.mp P
    exact (h.2 y A) (e.injective N ▸ G)
  refine ⟨⟨e D.first,D.ἦ.map e,R,Finset.mem_map.mpr ⟨_,D.ἧ,rfl⟩,ὄ,?_,?_,?_,?_⟩,rfl⟩
  · rw [tail]; exact D.simple.map e.injective
  · intro x; rw [tail,z,←D.Ἠ]
    change x ∈ (D.first :: (D.ἦ ++ Ä D.ὃ)).map e ↔ _
    rw [ᾇ]
    constructor
    · rintro ⟨y,A,rfl⟩; simpa using A
    · intro h; exact ⟨_,h,e.apply_symm_apply x⟩
  · rw [ğ,←Multiset.map_coe,D.Ἡ,ä,tail]
  · rw [Ĕ,tail,List.length_map,D.length_eq]
end
section
variable {V : Type*}
def È : ℕ → Ὕ (V × Ὕ V) → Ὓ ℕ
  | _, [] => 0
  | k, p :: S => replicate p.2.length k + È (k+1) S
lemma Χ (k : ℕ) (X Y : Ὕ (V × Ὕ V)) :
    È k (X ++ Y) = È k X + È (k+X.length) Y := by
  induction X generalizing k with
  | nil => simp [È]
  | cons p X f => simp [È,f,add_assoc,add_comm 1]
lemma Ŕ (k : ℕ) (X Y : Ὕ (V × Ὕ V)) (p u v : V) (L M : Ὕ V) :
    let j := X ++ (p,L) :: (u,v::M) :: Y
    let q := X ++ (p,L++[u]) :: (v,M) :: Y
    (k+X.length) ::ₘ È k j = (k+X.length+1) ::ₘ È k q := by
  intro j q
  simp [j,q,Χ,È,replicate_succ,←singleton_add,
    add_comm,add_assoc,add_left_comm]
lemma ň (k : ℕ) (S : Ὕ (V × Ὕ V)) (i : ℕ) (A : i < S.length) :
    (È k S).count (k+i) = S[i].2.length := by
  have q (j m : ℕ) (h : j < m) (R : Ὕ (V × Ὕ V)) :
      (È m R).count j = 0 := by
    induction R generalizing m with
    | nil => simp [È]
    | cons p R x => simp [È,count_replicate,show m ≠ j by omega,x (m+1) (by omega)]
  induction S generalizing k i with
  | nil => simp at A
  | cons p S x =>
    cases i with
    | zero => simp [È,q k (k+1) (by omega)]
    | succ i =>
      have lt : i < S.length := by simpa using A
      have ne : k ≠ k+1+i := by omega
      simpa [È,count_replicate,ne,show k+(i+1) = k+1+i by omega] using
        (show (È (k+1) S).count (k+1+i) = S[i].2.length from x (k+1) i lt)
lemma Α {W : Type*} (f : V → W) (k : ℕ) (S : Ὕ (V × Ὕ V)) :
    È k (S.map (λ p => (f p.1,p.2.map f))) = È k S := by
  induction S generalizing k with
  | nil => rfl
  | cons p S j => simp [È,j]
end
section
variable {V : Type*}
lemma ů {v : V} {S : Ὕ (V × Ὕ V)} (h : v ∈ S.map Ὢ) :
    v ∈ Ä S := by
  obtain ⟨p,d,rfl⟩ := ᾇ.mp h
  exact ᾉ.mpr ⟨p,d,by simp⟩
lemma θ {S : Ὕ (V × Ὕ V)} {X Y : Ὕ (V × Ὕ V)}
    {p u v : V} {L M : Ὕ V} (old : S = X ++ (p,L) :: (u,v::M) :: Y)
    (C : (Ä S).Nodup) [ὡ V] :
    ((X ++ (p,L++[u]) :: (v,M) :: Y).map Ὢ) =
      (S.map Ὢ).map (Equiv.swap u v) := by
  subst S
  simp only [Ä,List.flatMap_append,List.flatMap_cons,List.cons_append,
    ὸ,ᾅ,ᾈ,List.mem_append] at C
  have z (x) (B : x ∈ X.map Ὢ) : Equiv.swap u v x = x := by
    have h := ů B
    change x ∈ X.flatMap _ at h
    apply έ <;> grind
  have k (x) (B : x ∈ Y.map Ὢ) : Equiv.swap u v x = x := by
    have h := ů B
    change x ∈ Y.flatMap _ at h
    apply έ <;> grind
  have j {A : Ὕ V} (h : ∀ x ∈ A, Equiv.swap u v x = x) :
      A.map (Equiv.swap u v) = A := by
    conv_rhs => rw [← List.map_id A]
    exact List.map_congr_left h
  have D : Equiv.swap u v p = p := by apply έ <;> grind
  simp only [List.map_append,ᾓ,Equiv.swap_apply_left,
    j z,j k,D]
lemma ġ {V : Type*} (x y z : V) (X Y : Ὕ V) :
    s(x,y) ∈ À z (X ++ x :: y :: Y) z := by
  rw [á z x z X (y::Y)]
  simp [À]
lemma Ϛ {n} (P : Ì (ᾕ n)) (A B : Ë n)
    (S : Ø (A ::ₘ B ::ₘ P)) (R : 4 ≤ B.length)
    {J : ὜ (ᾕ n)} (D : Ê B J)
    (X Y : Ὕ (ᾕ n × Ὕ (ᾕ n))) (p u v : ᾕ n) (L M : Ὕ (ᾕ n))
    (Ὃ : D.ἥ = X ++ (p,L) :: (u,v::M) :: Y)
    (H : u ∈ A.walk.support) (C : v ∉ A.walk.support) :
    let z := X ++ (p,L++[u]) :: (v,M) :: Y
    Ä z = Ä D.ἥ ∧
    z.map Ὢ = (D.ἥ.map Ὢ).map (Equiv.swap u v) ∧
    (Õ n ((A.length+1) ::ₘ (B.length-1) ::ₘ lengths P) ∨
      ∃ Q : Ì (ᾕ n), lengths Q = lengths P ∧
        Ø (â (Equiv.swap u v) A ::ₘ B ::ₘ Q)) := by
  intro z
  refine ⟨?_,θ Ὃ D.simple,?_⟩
  · simp [z,Ὃ,Ä,List.append_assoc]
  apply ē P A B S u v H C _ R
  have N := Ὣ Ä Ὃ
  let K := Ä X ++ p :: L
  let G := M ++ Ä Y
  have split : D.first :: (D.ἦ ++ Ä D.ὃ) = K ++ u :: v :: G := by
    simpa [K,G,Ê.ἥ,Ä,List.append_assoc] using N
  obtain ⟨q,W,eq⟩ := ὼ (show K ≠ [] by simp [K])
  rw [eq] at split
  have tail := (List.cons.inj split).2
  change s(u,v) ∈ (B.edges : Ὓ (὞ (ᾕ n)))
  rw [D.Ἡ,tail]
  exact ġ u v D.first W G
lemma ŷ {n} (P : Ì (ᾕ n)) (A B : Ë n)
    (T : Ø (A ::ₘ B ::ₘ P)) (R : 4 ≤ B.length)
    {J : ὜ (ᾕ n)} (D : Ê B J)
    (X Y : Ὕ (ᾕ n × Ὕ (ᾕ n))) (p u v : ᾕ n) (L M : Ὕ (ᾕ n))
    (Ὃ : D.ἥ = X ++ (p,L++[v]) :: (u,M) :: Y)
    (K : u ∈ A.walk.support) (G : v ∉ A.walk.support) :
    let z := X ++ (p,L) :: (v,u::M) :: Y
    Ä z = Ä D.ἥ ∧
    z.map Ὢ = (D.ἥ.map Ὢ).map (Equiv.swap u v) ∧
    (Õ n ((A.length+1) ::ₘ (B.length-1) ::ₘ lengths P) ∨
      ∃ Q : Ì (ᾕ n), lengths Q = lengths P ∧
        Ø (â (Equiv.swap u v) A ::ₘ B ::ₘ Q)) := by
  intro z
  have C : Ä z = Ä D.ἥ := by
    simp [z,Ὃ,Ä,List.append_assoc]
  refine ⟨C,?_,?_⟩
  · have eq := θ (S := z) (X := X) (Y := Y) (p := p) (u := v) (v := u)
      (L := L) (M := M) rfl (C ▸ D.simple)
    rw [←Ὃ,Equiv.swap_comm v u] at eq
    rw [eq,ᾒ]
    simp
  apply ē P A B T u v K G _ R
  let N := Ä X ++ p :: L
  let H := M ++ Ä Y
  have split : D.first :: (D.ἦ ++ Ä D.ὃ) = N ++ v :: u :: H := by
    simpa [z,N,H,Ê.ἥ,Ä,List.append_assoc] using C.symm
  obtain ⟨q,W,eq⟩ := ὼ (show N ≠ [] by simp [N])
  rw [eq] at split
  change s(u,v) ∈ (B.edges : Ὓ (὞ (ᾕ n)))
  rw [D.Ἡ,(List.cons.inj split).2,ά]
  exact ġ v u D.first W H
end
section
structure ö {n : ℕ} (H K : Ὕ (ᾕ n)) (a b : ℕ) (r red blue : Ὓ ℕ) where
  ὆ : Ë n
  ὇ : Ë n
  ἱ : Ì (ᾕ n)
  full : Ø (὆ ::ₘ ὇ ::ₘ ἱ)
  Ἢ : ὆.length = a
  Ἣ : ὇.length = b
  Ἤ : lengths ἱ = r
  D : Ê ὆ (Á ὆ ∩ Á ὇)
  E : Ê ὇ (Á ὆ ∩ Á ὇)
  labels : ὧ (ᾕ n)
  Ἥ : D.ἥ.map Ὢ = H.map labels
  Ἦ : E.ἥ.map Ὢ = K.map labels
  Ἧ : È 0 D.ἥ = red
  ἰ : È 0 E.ἥ = blue
lemma Ĉ {n} (A : Ë n) (v : ᾕ n) :
    v ∈ Á A ↔ v ∈ A.walk.support := by
  simp only [Á,ᾆ]
  constructor
  · exact ὺ
  · intro h
    rw [← A.walk.cons_tail_support,ᾈ] at h
    rcases h with rfl|h
    · rw [← A.walk.support_tail_of_not_nil A.isCycle.not_nil]
      exact A.walk.tail.end_mem_support
    · exact h
lemma ù {n} {A : Ë n} {J c : ὜ (ᾕ n)}
    (h : J = c) (D : Ê A J) : (h ▸ D : Ê A c).ἥ = D.ἥ := by
  subst c; rfl
lemma υ {n} (A B : Ë n) (u v : ᾕ n)
    (D : u ∈ Á B) (C : v ∈ Á B) :
    (Á A ∩ Á B).map (Equiv.swap u v).toEmbedding =
      Á (â (Equiv.swap u v) A) ∩ Á B := by
  let e := Equiv.swap u v
  have j (x) : e x ∈ Á B ↔ x ∈ Á B := by
    by_cases h : x = u
    · subst x; simp [e,D,C]
    by_cases G : x = v
    · subst x; simp [e,D,C]
    simp [e,έ h G]
  ext x
  simp only [Finset.mem_map,Finset.mem_inter,Equiv.coe_toEmbedding]
  rw [Ĉ (â _ A),č,ᾇ]
  constructor
  · rintro ⟨x,⟨z,k⟩,rfl⟩
    exact ⟨⟨x,(Ĉ A x).mp z,rfl⟩,(j x).mpr k⟩
  · rintro ⟨⟨x,z,rfl⟩,k⟩
    exact ⟨x,⟨(Ĉ A x).mpr z,(j x).mp k⟩,rfl⟩
namespace ö
variable {n a b} {H K : Ὕ (ᾕ n)} {r red blue : Ὓ ℕ}
variable (W : ö H K a b r red blue)
lemma ὗ (u v : ᾕ n) (S : Ὕ (ᾕ n × Ὕ (ᾕ n)))
    (M : u ∈ Á W.὇) (L : v ∈ Á W.὇)
    (A : Ä S = Ä W.E.ἥ)
    (j : S.map Ὢ = (W.E.ἥ.map Ὢ).map (Equiv.swap u v))
    (Q : Ì (ᾕ n)) (C : lengths Q = lengths W.ἱ)
    (P : Ø (â (Equiv.swap u v) W.὆ ::ₘ W.὇ ::ₘ Q)) :
    Nonempty (ö H K a b r red (È 0 S)) := by
  let e := Equiv.swap u v
  let J := Á W.὆ ∩ Á W.὇
  have z := υ W.὆ W.὇ u v M L
  have k : (S.map Ὢ).toFinset = J.map e.toEmbedding := by
    have B : (W.E.ἥ.map Ὢ).toFinset = J := W.E.ὒ ᾂ
    rw [j,←B]
    ext x
    simp only [ᾆ,ᾇ,Finset.mem_map,Equiv.coe_toEmbedding]
    rfl
  obtain ⟨D,d⟩ := Ō W.D e
  obtain ⟨E,G⟩ := ϊ W.E S A k
  change J.map e.toEmbedding = _ at z
  refine ⟨⟨_,_,Q,P,(Ĕ e _).trans W.Ἢ,W.Ἣ,C.trans W.Ἤ,
    z ▸ D,z ▸ E,W.labels.trans e,?_,?_,?_,by rw [ù,G]⟩⟩
  · rw [ù,d,ᾒ]
    change W.D.ἥ.map (e ∘ Ὢ) = _
    rw [←ᾒ,W.Ἥ,ᾒ]
    rfl
  · rw [ù,G,j,W.Ἦ,ᾒ]; rfl
  · rw [ù,d]; exact (Α e 0 W.D.ἥ).trans W.Ἧ
lemma ὘ (q : ᾕ n × Ὕ (ᾕ n)) (mem : q ∈ W.E.ἥ) :
    (q.1 ∈ W.὆.walk.support ∧ q.1 ∈ Á W.὇) ∧
      ∀ v ∈ q.2, v ∉ W.὆.walk.support ∧ v ∈ Á W.὇ := by
  have h := W.E.ὄ q mem
  have m := Finset.mem_inter.mp h.1
  refine ⟨⟨(Ĉ ..).mp m.1,m.2⟩,?_⟩
  intro v g
  have d := (W.E.Ἠ v).mp (show v ∈ Ä W.E.ἥ from
    ᾉ.mpr ⟨q,mem,by simp [g]⟩)
  exact ⟨λ j => (h.2 v g) (Finset.mem_inter.mpr ⟨(Ĉ ..).mpr j,d⟩),d⟩
lemma Ὑ {α : Type*} (S : Ὕ α) (i : ℕ) (j : i+1 < S.length) :
    ∃ X p q Y, S = X ++ p :: q :: Y ∧ X.length = i := by
  refine ⟨S.take i,S[i],S[i+1],S.drop (i+2),?_,by simp; omega⟩
  calc S = S.take i ++ S.drop i := (List.take_append_drop i S).symm
       _ = _ := by rw [List.drop_eq_getElem_cons (show i < S.length by omega), List.drop_eq_getElem_cons j]
lemma ὚ {i j : ℕ} {Z : Ὓ ℕ} (W : ö H K a b r red (i ::ₘ Z))
    (adj : i+1=j ∨ j+1=i) (hi : i < K.length) (hj : j < K.length) (lb : 4 ≤ b) :
    Õ n ((a+1) ::ₘ (b-1) ::ₘ r) ∨ Nonempty (ö H K a b r red (j ::ₘ Z)) := by
  have lenB := W.Ἣ
  have size : W.E.ἥ.length = K.length := by simpa using Ὣ List.length W.Ἦ
  have ᾗ := ň 0 W.E.ἥ i (by omega)
  simp only [zero_add,W.ἰ,count_cons_self] at ᾗ
  have pos : 0 < W.E.ἥ[i].2.length := by omega
  have Ὄ (u v) (ᾙ : u ∈ Á W.὇) (ᾘ : v ∈ Á W.὇)
      (S : Ὕ (ᾕ n × Ὕ (ᾕ n))) (A : Ä S = Ä W.E.ἥ)
      (k : S.map Ὢ = (W.E.ἥ.map Ὢ).map (Equiv.swap u v))
      (C : i ::ₘ È 0 S = j ::ₘ È 0 W.E.ἥ)
      (D : Õ n ((W.὆.length+1) ::ₘ (W.὇.length-1) ::ₘ lengths W.ἱ) ∨
        ∃ Q, lengths Q = lengths W.ἱ ∧
          Ø (â (Equiv.swap u v) W.὆ ::ₘ W.὇ ::ₘ Q)) :
      Õ n ((a+1) ::ₘ (b-1) ::ₘ r) ∨ Nonempty (ö H K a b r red (j ::ₘ Z)) := by
    rcases D with U|⟨Q,ᾖ,ᾚ⟩
    · exact Or.inl (by simpa [W.Ἢ,W.Ἣ,W.Ἤ] using U)
    rw [W.ἰ,cons_swap j i,cons_inj_right] at C
    rw [←C]
    exact Or.inr (W.ὗ u v S ᾙ ᾘ A k Q ᾖ ᾚ)
  rcases adj with rfl|rfl
  · obtain ⟨X,⟨p,L⟩,⟨u,M⟩,Y,Ὃ,sx⟩ := Ὑ W.E.ἥ i (by omega)
    have P : 0 < L.length := by
      simpa [Ὃ,←sx,List.getElem_append_right] using pos
    obtain ⟨v,V,eq⟩ := ὼ (show L.reverse ≠ [] by simp; rintro rfl; simp at P)
    have leq : L = V.reverse ++ [v] := by simpa using Ὣ List.reverse eq
    subst L
    have T := (W.὘ (u,M) (by simp [Ὃ])).1
    have R := (W.὘ (p,V.reverse ++ [v]) (by simp [Ὃ])).2 v (by simp)
    obtain ⟨A,k,G⟩ := ŷ W.ἱ W.὆ W.὇ W.full
      (by omega) W.E X Y p u v V.reverse M Ὃ T.1 R.1
    apply Ὄ u v T.2 R.2 _ A k _ G
    simpa [zero_add,sx,Ὃ] using Ŕ 0 X Y p v u V.reverse M
  · obtain ⟨X,⟨p,L⟩,⟨u,M⟩,Y,Ὃ,sx⟩ := Ὑ W.E.ἥ j (by omega)
    have J : 0 < M.length := by simpa [Ὃ,←sx,List.getElem_append_right] using pos
    obtain ⟨v,M,rfl⟩ := ὼ (show M ≠ [] by rintro rfl; simp at J)
    have T := (W.὘ (u,v::M) (by simp [Ὃ])).1
    have R := (W.὘ (u,v::M) (by simp [Ὃ])).2 v (by simp)
    obtain ⟨A,k,G⟩ := Ϛ W.ἱ W.὆ W.὇ W.full
      (by omega) W.E X Y p u v L M Ὃ T.1 R.1
    apply Ὄ u v T.2 R.2 _ A k _ G
    simpa [zero_add,sx,Ὃ] using (Ŕ 0 X Y p u v L M).symm
end ö
end
section
variable {s : ℕ}
def É {D : Type*} [ὡ D] (T : ὜ D) (h : ὠ) : ὜ (D ⊕ ὠ) :=
  insert (.inr h) (T.map Function.Embedding.inl)
lemma Φ {D : Type*} [ὢ D] [ὡ D] (T : ὜ D) :
    Finset.univ \ É T true = É Tᶜ false := by
  ext i; cases i with
  | inl e => simp [É]
  | inr b => cases b <;> simp [É]
lemma Ι {D V : Type*} [ὡ D] [ὡ V]
    (T : ὜ D) (b : ὠ) (l r : D ⊕ ὠ → V) :
    Ö (É T b) l r =
      {l (.inr b),r (.inr b)} + Ö T (l ∘ Sum.inl) (r ∘ Sum.inl) := by
  simp [Ö,É,Finset.sum_map]
lemma İ {V : Type*} [ὡ V]
    (x y : ᾕ s ⊕ ᾕ s → Ὗ (ᾕ s)) (f : Ὗ (ᾕ s) → V)
    (A C : ὠ → Ὗ (ᾕ s)) (T : ὜ (ᾕ s ⊕ ᾕ s)) (b : ὠ)
    (h : Ó x y T) :
    let l := f ∘ Ὤ x A
    let r := f ∘ Ὤ y C
    ∃ e₀ ∈ É T b, ∀ e ∈ É T b,
      Ὡ (λ u v => ∃ i ∈ É T b, l i = u ∧ r i = v) (l e₀) (l e) := by
  intro l r
  let rel := λ u v => ∃ i ∈ É T b, l i = u ∧ r i = v
  have g (a d) (q : Ὡ (λ u v => ∃ i ∈ T, x i = u ∧ y i = v) a d) :
      Ὡ rel (f a) (f d) := by
    induction q with
    | rel u v k =>
      obtain ⟨i,mem,rfl,rfl⟩ := k
      exact .rel _ _ ⟨.inl i,by simp [É,mem],rfl,rfl⟩
    | refl => exact .refl _
    | symm _ _ _ z => exact .symm _ _ z
    | trans _ _ _ _ _ z B => exact .trans _ _ _ z B
  refine ⟨.inr b,Finset.mem_insert_self ..,λ e _ => ?_⟩
  exact .trans _ _ _ (.symm _ _ (g _ _ (h (A b)))) (g _ _ (h (Ὤ x A e)))
lemma ō {V : Type*} [ὢ V] [ὡ V]
    (x y : ᾕ s ⊕ ᾕ s → Ὗ (ᾕ s)) (f : Ὗ (ᾕ s) → V)
    (S R : ὠ → Ὗ (ᾕ s)) (T k : ὜ (ᾕ s ⊕ ᾕ s))
    (degree : Ç x y T = Ç x y k)
    (H : Ó x y T) (A : Ó x y Tᶜ)
    (L : (ᾕ s ⊕ ᾕ s) ⊕ ὠ → Ὕ V) (J : Ὓ V) (Q : J.Nodup)
    (P : Ì V) :
    let l := f ∘ Ὤ x S
    let r := f ∘ Ὤ y R
    let U := É T true
    Ö Finset.univ l r = (J+J)+(J+J) →
    Ö (É k true) l r = J+J →
    (à Finset.univ L).Nodup → Disjoint J (à Finset.univ L) →
    Â P + Þ Finset.univ l r L ∈ Æ V →
    ∃ C : Ì V, Â C ∈ Æ V ∧ C.map ὦ =
      (∑ e ∈ U, ((L e).length+1)) ::ₘ (∑ e ∈ É Tᶜ false, ((L e).length+1)) ::ₘ
        P.map ὦ := by
  intro l r U z K M E full
  have q : Ö U l r = J+J := by
    rw [←K,Ι,Ι]
    exact Ὣ (_ + ·) (Μ x y f T k degree)
  have G : Finset.univ \ U = É Tᶜ false := Φ T
  rw [←G]
  apply Ł Finset.univ U (Finset.subset_univ _) l r L J Q
    z q M E P full
  intro W h
  simp [G] at h
  rcases h with rfl|rfl
  · exact İ x y f S R T true H
  · exact İ x y f S R Tᶜ false A
end
section
variable {s : ℕ}
abbrev ţ (s : ℕ) := (ᾕ s ⊕ ᾕ s) ⊕ ὠ
def ë {α : Type*} (A B : ᾕ (s+1) → α) : ţ s → α
  | .inl (.inl i) => A i.castSucc
  | .inl (.inr i) => B i.castSucc
  | .inr false => A (Ὥ s)
  | .inr true => B (Ὥ s)
lemma Ē {α : Type*} [AddCommMonoid α] (A B : ᾕ (s+1) → α) :
    (∑ e, ë A B e) = (∑ i, A i) + ∑ i, B i := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_bool,
    Fin.sum_univ_castSucc A,Fin.sum_univ_castSucc B]
  simp only [ë]
  abel
lemma Ϩ (T : ὜ (ᾕ s ⊕ ᾕ s)) (R B : ᾕ (s+1) → ℕ) :
    ∑ e ∈ É T true, ë R B e =
      (∑ i ∈ æ T Sum.inl, R i) +
        ∑ i ∈ insert (Ὥ s) (æ T Sum.inr), B i := by
  have z : Ὥ s ∉ æ T Sum.inr := by
    rintro h
    obtain ⟨i,_,e⟩ := Finset.mem_image.mp h
    exact Fin.castSucc_ne_last i e
  rw [὿ z]
  have k : (Sum.inr true : ţ s) ∉ T.map Function.Embedding.inl := by simp
  simp only [æ,Finset.sum_image (λ a _ b _ h => Fin.castSucc_injective _ h),
    É,὿ k,Finset.sum_map,Function.Embedding.inl_apply,
    ᾁ]
  have split : (∑ e ∈ T, ë R B (.inl e)) =
      (∑ i : ᾕ s, if Sum.inl i ∈ T then R i.castSucc else 0) +
       ∑ i : ᾕ s, if Sum.inr i ∈ T then B i.castSucc else 0 := by
    rw [←ᾁ,←ᾁ]
    have eq : T = (Finset.univ.filter (λ e : ᾕ s ⊕ ᾕ s => e ∈ T)) := by ext; simp
    conv_lhs => rw [eq,ᾁ,Fintype.sum_sum_type]
    simp [ᾁ,ë]
  rw [split]
  change B _ + _ = _
  abel
lemma ĸ (T : ὜ (ᾕ s ⊕ ᾕ s))
    (k j : Ὓ (ᾕ (s+1))) :
    ∑ e ∈ É T true, ë (λ i => k.count i) (λ i => j.count i) e =
      (k.filter (· ∈ æ T Sum.inl)).card +
      (j.filter (· ∈ insert (Ὥ s) (æ T Sum.inr))).card := by
  rw [Ϩ]
  have count (U : ὜ (ᾕ (s+1))) (Z : Ὓ (ᾕ (s+1))) :
      ∑ i ∈ U, Z.count i = (Z.filter (· ∈ U)).card := by
    induction Z using ί with
    | empty => simp
    | cons v Z q =>
      by_cases h : v ∈ U <;> simp [count_cons,ᾀ,q,h]
  rw [count,count]
end
section
variable {s : ℕ} {V : Type*} [ὡ V] [ὢ V]
lemma ϶ {α β : Type*} (f : α → β) (A B : ᾕ (s+1) → α) (e : ţ s) :
    f (ë A B e) = ë (f ∘ A) (f ∘ B) e := by
  rcases e with (i|i)|b
  · rfl
  · rfl
  · cases b <;> rfl
lemma ἁ {α : Type*} [AddCommMonoid α] (B : ᾕ (s+1) → α) (A : ᾕ (s+1) → α) :
    ∑ e ∈ É (Finset.univ.map (ὰ (α := ᾕ s) (β := ᾕ s))) true,
      ë A B e = ∑ i, B i := by
  let T := Finset.univ.map (ὰ (α := ᾕ s) (β := ᾕ s))
  have j : (Sum.inr true : ţ s) ∉ T.map Function.Embedding.inl := by simp
  change ∑ e ∈ É T true, _ = _
  rw [É,὿ j,Finset.sum_map,Fin.sum_univ_castSucc B]
  unfold T
  rw [Finset.sum_map]
  simp [ë,add_comm]
lemma μ (A B : ᾕ (s+1) ≃ Ὗ (ᾕ s)) (f : Ὗ (ᾕ s) → V)
    (Q K : Ὓ (ᾕ (s+1))) (R S : ᾕ (s+1) → Ὕ V)
    (Y : ∀ i, (R i).length = Q.count i) (X : ∀ i, (S i).length = K.count i)
    (J : Ὓ V) (ᾦ : J.Nodup)
    (ᾫ : (∑ i, ({f (A i),f (A (Ὧ _ i))} : Ὓ V)) = J+J)
    (ᾩ : (∑ i, ({f (B i),f (B (Ὧ _ i))} : Ὓ V)) = J+J)
    (ᾠ : ((∑ i, (R i : Ὓ V)) + ∑ i, (S i : Ὓ V)).Nodup)
    (ᾡ : Disjoint J ((∑ i, (R i : Ὓ V)) + ∑ i, (S i : Ὓ V)))
    (P : Ì V)
    (full : Â P + ((∑ i, À (f (A i)) (R i) (f (A (Ὧ _ i)))) +
      ∑ i, À (f (B i)) (S i) (f (B (Ὧ _ i)))) ∈ Æ V) :
    let x : ᾕ s ⊕ ᾕ s → Ὗ (ᾕ s) := Ὤ (λ i => A i.castSucc) (λ i => B i.castSucc)
    let y : ᾕ s ⊕ ᾕ s → Ὗ (ᾕ s) := Ὤ (λ i => A i.succ) (λ i => B i.succ)
    let G := Finset.univ.map (ὰ (α := ᾕ s) (β := ᾕ s))
    ∀ T, Ç x y T = Ç x y G →
      Ó x y T → Ó x y Tᶜ →
      (Q.filter (· ∈ æ T Sum.inl)).card +
        (K.filter (· ∈ insert (Ὥ s) (æ T Sum.inr))).card = Q.card+1 →
      ∃ C : Ì V, Â C ∈ Æ V ∧ C.map ὦ =
        ((s+1)+Q.card+1) ::ₘ ((s+1)+K.card-1) ::ₘ P.map ὦ := by
  intro x y G T degree ᾣ ᾟ ᾚ
  let ᾨ := λ b : ὠ => if b then B (Ὥ s) else A (Ὥ s)
  let ᾧ := λ b : ὠ => if b then B 0 else A 0
  let l := f ∘ Ὤ x ᾨ
  let r := f ∘ Ὤ y ᾧ
  let L := ë R S
  let ᾗ := λ i => ({f (A i),f (A (Ὧ _ i))} : Ὓ V)
  let ᾖ := λ i => ({f (B i),f (B (Ὧ _ i))} : Ὓ V)
  have H {α} (g : V → Ὕ V → V → α) (i : ţ s) :
      g (l i) (L i) (r i) = ë (λ i => g (f (A i)) (R i) (f (A (Ὧ _ i))))
        (λ i => g (f (B i)) (S i) (f (B (Ὧ _ i)))) i := by
    rcases i with (i|i)|b
    · change _ = g _ _ (f (A (Ὧ _ i.castSucc)))
      rw [show Ὧ (s+1) i.castSucc = i.succ from finRotate_of_lt i.isLt]; rfl
    · change _ = g _ _ (f (B (Ὧ _ i.castSucc)))
      rw [show Ὧ (s+1) i.castSucc = i.succ from finRotate_of_lt i.isLt]; rfl
    · cases b <;> simp [l,r,x,y,ᾨ,ᾧ,L,ë]
  have ᾝ (i) : ({l i,r i} : Ὓ V) = ë ᾗ ᾖ i :=
    H (λ a _ b => ({a,b} : Ὓ V)) i
  have ᾘ : Ö Finset.univ l r = (J+J)+(J+J) := by
    simp only [Ö,ᾝ,Ē,ᾫ,ᾩ,ᾗ,ᾖ]
  have W : Ö (É G true) l r = J+J := by
    simp only [Ö,ᾝ,G,ἁ]; exact ᾩ
  have ᾜ : à Finset.univ L = (∑ i, (R i : Ὓ V)) + ∑ i, (S i : Ὓ V) := by
    simp only [à,L,϶ (λ q : Ὕ V => (q : Ὓ V)),Ē,ᾑ]
  have ᾙ : Â P + Þ Finset.univ l r L ∈ Æ V := by
    simp only [Þ,H À,Ē]; exact full
  obtain ⟨C,ᾪ,ᾢ⟩ := ō x y f ᾨ ᾧ T G degree ᾣ ᾟ
    L J ᾦ P ᾘ W (ᾜ ▸ ᾠ) (ᾜ ▸ ᾡ) ᾙ
  have ᾞ : (É T true).card = s+1 := by
    have h := ò x y T
    rw [degree,ò] at h
    simp [G] at h
    simp [É,h]
  have ᾛ (i) : (L i).length = ë (λ i => Q.count i) (λ i => K.count i) i := by
    rcases i with (i|i)|b
    · exact Y _
    · exact X _
    · cases b
      · exact Y _
      · exact X _
  have U (Z : Ὓ (ᾕ (s+1))) : (∑ i, Z.count i) = Z.card :=
    Multiset.sum_count_eq_card (λ i _ => Finset.mem_univ i)
  have first : (∑ e ∈ É T true, ((L e).length+1)) = (s+1)+Q.card+1 := by
    simp only [ᾀ,ᾛ,ĸ,ᾚ,Finset.sum_const,
      nsmul_eq_mul,mul_one,ᾞ,Nat.cast_id]
    omega
  have all : (∑ e, ((L e).length+1)) = (s+1+Q.card)+(s+1+K.card) := by
    simp only [ᾀ,ᾛ,Ē,Finset.sum_const,Finset.card_univ,
      Fintype.card_sum,Fintype.card_fin,Fintype.card_bool,nsmul_eq_mul,mul_one,
      U,ţ,Nat.cast_id]
    omega
  have ᾥ : Finset.univ \ É T true = É Tᶜ false := by
    ext i; rcases i with i|b
    · simp [É]
    · cases b <;> simp [É]
  have ᾤ := Finset.sum_sdiff (s₁ := É T true) (s₂ := Finset.univ)
    (f := λ e => (L e).length+1) (Finset.subset_univ _)
  rw [ᾥ,first,all] at ᾤ
  refine ⟨C,ᾪ,?_⟩
  rw [ᾢ,first,show (∑ e ∈ É Tᶜ false, ((L e).length+1)) = (s+1)+K.card-1 by omega]
end
namespace Ê
variable {n s : ℕ} {C : Ë n} {J : ὜ (ᾕ n)} (D : Ê C J)
def Ὃ (h : D.ἥ.length = s+1) (i : ᾕ (s+1)) : ᾕ n × Ὕ (ᾕ n) :=
  D.ἥ.get (Ὦ h.symm i)
lemma Ἴ (h : D.ἥ.length = s+1) : List.ofFn (D.Ὃ h) = D.ἥ := by
  apply List.ext_getElem (by simp [h])
  intro i hi hi'
  rw [List.getElem_ofFn]; rfl
lemma Ἵ (h : D.ἥ.length = s+1) :
    (C.edges : Ὓ _) = ∑ i, À (D.Ὃ h i).1 (D.Ὃ h i).2
      (D.Ὃ h (Ὧ (s+1) i)).1 := by
  rw [D.ὑ,← (finCongr h.symm).sum_comp]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  induction i using Fin.lastCases with
  | last =>
    rw [finRotate_last]
    have none : D.ἥ[s+1]? = none := List.getElem?_eq_none (by omega)
    change (D.ἥ[s+1]?).elim D.first Ὢ = _
    rw [none]
    rfl
  | cast i =>
    rw [show Ὧ (s+1) i.castSucc = i.succ from finRotate_of_lt i.isLt]
    change (D.ἥ[i.val+1]?).elim D.first Ὢ = _
    rw [List.getElem?_eq_getElem (by have := i.isLt; omega)]
    rfl
lemma Ἶ (h : D.ἥ.length = s+1) :
    ∑ i : ᾕ (s+1), ((D.Ὃ h i).2 : Ὓ (ᾕ n)) = (D.὎ : Ὓ (ᾕ n)) := by
  let Ă := λ p : ᾕ n × Ὕ (ᾕ n) => (p.2 : Ὓ (ᾕ n))
  have j (S : Ὕ (ᾕ n × Ὕ (ᾕ n))) :
      (S.map Ă).sum = (S.flatMap Prod.snd : Ὓ (ᾕ n)) := by
    induction S with
    | nil => rfl
    | cons p S k => simp [Ă] at k ⊢; rw [k]; rfl
  calc _ = ((List.ofFn (D.Ὃ h)).map Ă).sum := by rw [List.map_ofFn,List.sum_ofFn]; rfl
       _ = _ := by rw [D.Ἴ h,j]; rfl
lemma Ἷ {V : Type*} (S : Ὕ (V × Ὕ V)) (k : ℕ) :
    È k S = ∑ i : ᾕ S.length, replicate (S.get i).2.length (k+i.val) := by
  induction S generalizing k with
  | nil => simp [È]
  | cons p S j =>
    change _ = ∑ i : ᾕ (S.length+1), _
    rw [Fin.sum_univ_succ]
    simp only [È,j,Fin.val_zero,add_zero,List.get_eq_getElem,
      List.getElem_cons_zero,Fin.val_succ,List.getElem_cons_succ]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    congr 1; omega
lemma ὀ (h : D.ἥ.length = s+1) :
    È 0 D.ἥ = (D.ὔ.map (Ὦ h)).map Fin.val := by
  rw [Ἷ,Multiset.map_map]
  simp only [ὔ,Multiset.map_bind,Multiset.map_replicate,zero_add,Function.comp_apply,Fin.val_cast]
  rfl
lemma ὁ (h : D.ἥ.length = s+1) (sub : J ⊆ Á C) :
    (∑ i, ({(D.Ὃ h i).1,(D.Ὃ h (Ὧ _ i)).1} : Ὓ (ᾕ n))) = J.val+J.val := by
  let F := (finCongr h.symm).trans (D.ὖ sub)
  have first : (∑ i, ({(D.Ὃ h i).1} : Ὓ (ᾕ n))) = J.val := by
    change ∑ i, ({(F i).val} : Ὓ (ᾕ n)) = J.val
    rw [F.sum_comp (λ j : J => ({j.val} : Ὓ (ᾕ n))),Finset.sum_coe_sort]
    induction J using ᾄ with
    | empty => simp
    | insert v J k ih => simp [k]
  have pair (i) : ({(D.Ὃ h i).1,(D.Ὃ h (Ὧ _ i)).1} : Ὓ (ᾕ n)) =
      {(D.Ὃ h i).1} + {(D.Ὃ h (Ὧ _ i)).1} := (singleton_add ..).symm
  simp only [pair,ᾀ,Equiv.sum_comp (Ὧ (s+1)) (λ i => ({(D.Ὃ h i).1} : Ὓ _)),first]
lemma ὂ (h : D.ἥ.length = s+1)
    (Z : Ὓ (ᾕ (s+1))) (eq : È 0 D.ἥ = Z.map Fin.val) (i : ᾕ (s+1)) :
    (D.Ὃ h i).2.length = Z.count i := by
  have c := ň 0 D.ἥ i.val (by have := i.isLt; omega)
  rw [eq,zero_add,count_map_eq_count' Fin.val Z Fin.val_injective] at c
  exact c.symm
end Ê
lemma Β {n s : ℕ} {U V : Ë n} {I J : ὜ (ᾕ n)}
    (D : Ê U I) (E : Ê V J) (d : D.ἥ.length = s+1)
    (e : E.ἥ.length = s+1) (f : ὧ (ᾕ n))
    (h : E.ἥ.map Ὢ = (D.ἥ.map Ὢ).map f) (i : ᾕ (s+1)) :
    (E.Ὃ e i).1 = f (D.Ὃ d i).1 := by
  have eq := Ὣ (λ l : Ὕ (ᾕ n) => l[i.val]?) h
  simpa [Ê.Ὃ,List.get_eq_getElem,
    List.getElem?_eq_getElem (show i.val < D.ἥ.length by omega),
    List.getElem?_eq_getElem (show i.val < E.ἥ.length by omega)] using eq
lemma equalise_cycles {n} (P : Ì (ᾕ n)) (A B : Ë n)
    (ᾥ : Ø (A ::ₘ B ::ₘ P)) (ᾟ : A.length+2 ≤ B.length)
    (ᾞ : 2 ≤ (Á A ∩ Á B).card) :
    Õ n ((A.length+1) ::ₘ (B.length-1) ::ₘ lengths P) := by
  obtain ⟨s,inst,D,E,d,e,ᾖ,ᾡ,ᾠ,ᾨ,ᾧ,ᾙ⟩ := Ũ A B ᾞ ᾟ
  let G := D.ὔ.map (Ὦ d)
  let V := E.ὔ.map (Ὦ e)
  let H := D.ἥ.map Ὢ
  let K := E.ἥ.map Ὢ
  let R := λ Z : Ὓ (ᾕ (s+1)) => Nonempty
    (ö H K A.length B.length (lengths P) (G.map Fin.val) (Z.map Fin.val))
  have X : R V := ⟨⟨A,B,P,ᾥ,rfl,rfl,rfl,D,E,Equiv.refl _,by simp [H],by simp [K],
    D.ὀ d,E.ὀ e⟩⟩
  apply Ő ᾡ ᾠ G V ᾙ _ R X
  · intro i j Z adj ᾦ
    obtain ⟨W⟩ : Nonempty (ö H K A.length B.length (lengths P) (G.map Fin.val)
        (i.val ::ₘ Z.map Fin.val)) := by simpa [R] using ᾦ
    have ᾗ : 4 ≤ B.length := by have := A.isCycle.three_le_length; change 3 ≤ A.length at this; omega
    simpa [R] using W.὚ adj (by simpa only [K,List.length_map,e] using i.isLt)
      (by simpa only [K,List.length_map,e] using j.isLt) ᾗ
  · intro x y initial T degree ᾚ Y Z ⟨W⟩ S
    let J := Á W.὆ ∩ Á W.὇
    have d' : W.D.ἥ.length = s+1 := by simpa [H,d] using Ὣ List.length W.Ἥ
    have e' : W.E.ἥ.length = s+1 := by simpa [K,e] using Ὣ List.length W.Ἦ
    let f := λ i => W.labels (ᾖ i).val
    have ᾤ (i) : f (ᾡ i) = (W.D.Ὃ d' i).1 := by
      rw [Β D W.D d d' W.labels W.Ἥ]
      exact Ὣ W.labels (by simpa [Ê.Ὃ] using ᾨ (Ὦ d.symm i))
    have ᾣ (i) : f (ᾠ i) = (W.E.Ὃ e' i).1 := by
      rw [Β E W.E e e' W.labels W.Ἦ]
      exact Ὣ W.labels (by simpa [Ê.Ὃ] using ᾧ (Ὦ e.symm i))
    let ᾛ := λ i => (W.D.Ὃ d' i).2
    let ᾜ := λ i => (W.E.Ὃ e' i).2
    have U : (∑ i, (ᾛ i : Ὓ (ᾕ n))) + ∑ i, (ᾜ i : Ὓ (ᾕ n)) =
        ((W.D.὎ ++ W.E.὎ : Ὕ _) : Ὓ _) := by
      rw [W.D.Ἶ d',W.E.Ἶ e']; rfl
    have ᾘ : Disjoint J.val ((∑ i, (ᾛ i : Ὓ (ᾕ n))) + ∑ i, (ᾜ i : Ὓ (ᾕ n))) := by
      rw [U]
      apply Multiset.disjoint_left.mpr
      intro z ᾢ mem
      rcases List.mem_append.mp (show z ∈ W.D.὎ ++ W.E.὎ from mem) with h|h
      · exact (W.D.ὐ z h).2 ᾢ
      · exact (W.E.ὐ z h).2 ᾢ
    have Q := (Í _).mp W.full
    obtain ⟨C,full,ᾝ⟩ := μ ᾡ ᾠ f G Z ᾛ ᾜ
      (W.D.ὂ d' G W.Ἧ) (W.E.ὂ e' Z W.ἰ)
      J.val J.nodup (by simpa only [ᾤ] using W.D.ὁ d' ᾃ)
      (by simpa only [ᾣ] using W.E.ὁ e' ᾂ)
      (U ▸ Ū W.D W.E) ᾘ W.ἱ (by
        simp only [ᾤ,ᾣ,ᾛ,ᾜ,←W.D.Ἵ d',←W.E.Ἵ e']
        simp only [Â,cons_bind] at Q ⊢; convert Q using 1; abel)
      T degree ᾚ Y S
    have a : A.length = (s+1)+G.card := by simpa [G,d] using D.ὕ
    have b : B.length = (s+1)+Z.card := by
      have count := Ὣ Multiset.card W.ἰ
      have sum := W.E.ὕ
      have bl := W.Ἣ
      rw [W.E.ὀ e'] at count
      simp only [card_map] at count
      omega
    refine ⟨C,(Í _).mpr full,?_⟩
    rw [a,b,←W.Ἤ]; exact ᾝ
lemma h2_of_long (b : ∀ n, Even n → 15 ≤ n → š n) : ì :=
  ń b Ŀ Ĳ
lemma Ķ {V : Type*} {G H : ὣ V} (C : Ὓ (ὥ G))
    (q : ∀ c ∈ C, ∀ e ∈ c.edges, e ∈ H.edgeSet) :
    ∃ D : Ὓ (ὥ H), lengths D = lengths C ∧ ∀ e, (D.filter λ c => e ∈ c.edges).card = (C.filter λ c => e ∈ c.edges).card := by
  let j (c : {c // c ∈ C}) : ὥ H := ⟨c.val.base, c.val.walk.transfer H (q _ c.property), c.val.isCycle.transfer _⟩
  have z (c : {c // c ∈ C}) : (j c).edges = c.val.edges := Walk.edges_transfer ..
  refine ⟨C.attach.map j, ?_, ?_⟩
  · unfold lengths; rw [Multiset.map_map]
    exact (ὶ rfl λ c _ => Walk.length_transfer ..).trans (C.attach_map_val' ὦ)
  · intro e; rw [Multiset.filter_map, Multiset.card_map]
    conv_rhs => rw [← C.attach_map_val, Multiset.filter_map, Multiset.card_map]
    exact Ὣ Multiset.card (Multiset.filter_congr λ c _ => by simp [z])
lemma Ċ {V : Type*} [ὡ V] (C : Ì V) (e : ὞ V) :
    (Â C).count e = (C.filter λ c => e ∈ c.edges).card := by
  induction C using ί with
  | empty => simp [Â]
  | cons c C j =>
    rw [show Â (c ::ₘ C) = (c.edges : Ὓ _) + Â C from cons_bind .., ᾎ, j]
    by_cases h : e ∈ c.edges
    · rw [show (c.edges : Ὓ (὞ V)).count e = 1 from ὴ.mp (Multiset.coe_nodup.mpr c.isCycle.isTrail.edges_nodup) _ h]
      simp [h, Nat.add_comm]
    · rw [count_eq_zero_of_notMem h]; simp [h]
lemma evenRealizes_iff {n : ℕ} {m : Ὓ ℕ} :
    (∃ J : (ὤ (ᾕ n)).Subgraph, J.IsPerfectMatching ∧
      ∃ C : Ὓ (ὥ (ὤ (ᾕ n) \ J.spanningCoe)),
        IsCycleDecomposition (ὤ (ᾕ n) \ J.spanningCoe) C ∧ lengths C = m) ↔
    Õ n m := by
  have Q (s : ὜ (὞ (ᾕ n))) (e : ὞ (ᾕ n)) : s.val.count e = if e ∈ s then 1 else 0 := by
    by_cases h : e ∈ s
    · rw [if_pos h]; exact ὴ.mp s.nodup _ h
    · rw [if_neg h, ᾌ]; exact h
  constructor
  · rintro ⟨J, Z, C, ᾛ, ᾗ⟩
    obtain ⟨P, ᾠ, K⟩ := Ķ (H := ὤ (ᾕ n)) C λ c _ e Y =>
      (SimpleGraph.edgeSet_mono le_top) (c.walk.edges_subset_edgeSet Y)
    let U (x : ᾕ n) := (Subgraph.isPerfectMatching_iff.mp Z x).choose
    have adj (x) : J.Adj x (U x) := (Subgraph.isPerfectMatching_iff.mp Z x).choose_spec.1
    refine ⟨P, ⟨J.spanningCoe.edgeFinset.val, ⟨U, λ x => Z.1.eq_of_adj_left (adj _) (adj x).symm,
      λ x => (J.adj_sub (adj x)).symm, λ a b => ?_⟩, ?_⟩, ᾠ.trans ᾗ⟩
    · rw [Q]; by_cases h : U a = b
      · rw [if_pos h, if_pos (ᾋ.mpr (h ▸ adj a))]
      · rw [if_neg h, if_neg (λ Y => h (Z.1.eq_of_adj_left (adj a) (ᾋ.mp Y)))]
    · apply Multiset.ext.mpr; intro e; rw [ᾎ, Ċ, Q]
      have ᾜ : (P.filter λ c => e ∈ c.edges).card = (C.filter λ c => e ∈ c.edges).card := by convert K e
      rw [ᾜ]
      induction e using ὲ with
      | h a b =>
        rw [ė]
        by_cases X : s(a,b) ∈ (ὤ (ᾕ n) \ J.spanningCoe).edgeFinset
        · have ᾞ : (C.filter λ c => s(a,b) ∈ c.edges).card = 1 := by
            convert ᾛ s(a,b) (by convert X)
          have T : ¬J.Adj a b := (ᾋ.mp X).2
          have B : a ≠ b := (ᾋ.mp X).1
          rw [ᾞ, if_neg (λ ᾖ => T (ᾋ.mp ᾖ)), if_neg B]
        · have ᾤ : (C.filter λ c => s(a,b) ∈ c.edges).card = 0 := by
            by_contra B; obtain ⟨c, ᾝ⟩ := Multiset.card_pos_iff_exists_mem.mp (Nat.pos_of_ne_zero B)
            exact X (ᾋ.mpr (c.walk.edges_subset_edgeSet (Multiset.mem_filter.mp ᾝ).2))
          rw [ᾤ, zero_add]; by_cases V : J.Adj a b
          · rw [if_pos (ᾋ.mpr V), if_neg (J.adj_sub V)]
          · have L : a = b := by by_contra B; exact X (ᾋ.mpr ⟨B, V⟩)
            rw [if_neg (λ ᾖ => V (ᾋ.mp ᾖ)), if_pos L]
  · rintro ⟨P, ⟨M, ⟨U, V, ᾣ, Y⟩, K⟩, ᾗ⟩
    let J : (ὤ (ᾕ n)).Subgraph :=
      { verts := Set.univ, Adj := λ x y => U x = y,
        symm := ⟨by rintro x _ rfl; exact V x⟩,
        adj_sub := λ {x _} h e => ᾣ x (h.trans e.symm),
        edge_vert := λ _ => Set.mem_univ _ }
    have ᾟ (a b : ᾕ n) : M.count s(a,b) = if J.Adj a b then 1 else 0 := Y a b
    have ᾢ : ∀ c ∈ P, ∀ e ∈ c.edges, e ∈ (ὤ (ᾕ n) \ J.spanningCoe).edgeSet := by
      intro c ᾝ e ᾚ
      have W : 0 < (Â P).count e := by
        rw [Ċ]; exact Multiset.card_pos_iff_exists_mem.mpr ⟨c, Multiset.mem_filter.mpr ⟨ᾝ, ᾚ⟩⟩
      have h := Ὣ (count e) K; rw [ᾎ] at h
      induction e using ὲ with
      | h a b =>
        rw [ė, ᾟ] at h
        refine ⟨λ L => by change a = b at L; rw [L, if_pos rfl] at h; rw [L] at W; omega, λ ᾘ => ?_⟩
        change J.Adj a b at ᾘ; rw [if_pos ᾘ, if_neg (J.adj_sub ᾘ)] at h; omega
    obtain ⟨D, ᾡ, ᾛ⟩ := Ķ P ᾢ
    refine ⟨J, Subgraph.isPerfectMatching_iff.mpr (λ x => ⟨U x, rfl, λ _ h => Eq.symm h⟩), D, ?_, ᾡ.trans ᾗ⟩
    intro e ᾙ
    have h := Ὣ (count e) K; rw [ᾎ, Ċ] at h
    induction e using ὲ with
    | h a b =>
      have ⟨B, T⟩ : a ≠ b ∧ ¬J.Adj a b := by simpa [edgeFinset] using ᾙ
      rw [ė, ᾟ, if_neg T, if_neg B, add_zero] at h
      have ᾞ : (D.filter λ c => s(a,b) ∈ c.edges).card = (P.filter λ c => s(a,b) ∈ c.edges).card := by convert ᾛ s(a,b)
      convert ᾞ.trans (by convert h)
end A

open SimpleGraph Multiset AlspachConjecture in
open scoped Classical in
theorem OMA_ALSPACH_EVEN.sol :
(∀ (n : ℕ), Even n → 15 ≤ n → ∀ (r : Multiset ℕ) (a b : ℕ),
    3 ≤ a → 3 + a ≤ b → b < n → 3 + a + b ≤ n + 1 →
    (∃ J : (completeGraph (Fin n)).Subgraph, J.IsPerfectMatching ∧
      ∃ C : Multiset (Cycle (completeGraph (Fin n) \ J.spanningCoe)),
        IsCycleDecomposition (completeGraph (Fin n) \ J.spanningCoe) C ∧ lengths C = 3 ::ₘ a ::ₘ b ::ₘ r) →
    ∃ J : (completeGraph (Fin n)).Subgraph, J.IsPerfectMatching ∧
      ∃ C : Multiset (Cycle (completeGraph (Fin n) \ J.spanningCoe)),
        IsCycleDecomposition (completeGraph (Fin n) \ J.spanningCoe) C ∧ lengths C = (3 + a) ::ₘ b ::ₘ r) →
  ∀ (n : ℕ), Even n → 15 ≤ n →
    let admissible := fun m : Multiset ℕ =>
      (∀ k ∈ m, 3 ≤ k ∧ k ≤ n) ∧ m.sum = n.choose 2 - n / 2
    let ancestor := fun m : Multiset ℕ =>
      (m.filter (fun k => 6 ≤ k ∧ k < n)).card ≤ 1 ∧
      (3 ≤ m.count 5 → 2 * m.count 4 + 6 ≤ n) ∧
      (2 ≤ m.count 5 → 3 * m.count 3 + 10 ≤ n) ∧
      (1 ≤ m.count 4 → 1 ≤ m.count 5 → 3 * m.count 3 + 9 ≤ n) ∧
      (1 ≤ m.count 4 → m.count (n - 2) = 0 ∧ m.count (n - 1) = 0) ∧
      (1 ≤ m.count 5 → m.count (n - 4) = 0 ∧ m.count (n - 3) = 0 ∧
        m.count (n - 2) = 0 ∧ m.count (n - 1) = 0)
    let realizes := fun m : Multiset ℕ =>
      ∃ J : (completeGraph (Fin n)).Subgraph, J.IsPerfectMatching ∧
        ∃ C : Multiset (Cycle (completeGraph (Fin n) \ J.spanningCoe)),
          IsCycleDecomposition (completeGraph (Fin n) \ J.spanningCoe) C ∧ lengths C = m
    (∀ m, admissible m → ancestor m → realizes m) →
      ∀ m, admissible m → realizes m :=
  by
  intro j n e hn
  dsimp only
  intro g m a
  apply A.evenRealizes_iff.mpr
  apply A.h2_of_long (λ n e hn => ⟨A.equalise_cycles, λ r a b ha hab hb rm s => A.evenRealizes_iff.mp (j n e hn r a b ha hab hb rm (A.evenRealizes_iff.mpr s))⟩) n e hn _ m a.1 a.2
  intro s b sm ⟨p,q,r,t,u,v⟩
  exact A.evenRealizes_iff.mp (g s ⟨b,sm⟩ ⟨p,q,r,t,λ h => ⟨u h _ (by omega) (by omega),u h _ (by omega) (by omega)⟩,λ h => ⟨v h _ (by omega) (by omega),v h _ (by omega) (by omega),v h _ (by omega) (by omega),v h _ (by omega) (by omega)⟩⟩)

theorem OMA.solution : OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H2_R1.H2 :=
  OMA_ALSPACH_EVEN.sol
