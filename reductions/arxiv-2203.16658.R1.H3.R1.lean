import OMAReductions.R_arxiv_2203_16658_R1
import Mathlib

-- Reduction of arxiv-2203.16658.R1.H3
-- Credit: @lastguru-net
/-!
We reduce to a finite group where no homomorphism into a strictly smaller finite
abelian group separates the labels and zero. We also exclude all larger
zero-total sets by induction. For nonzero total T every legal ordering
after deleting any x ≠ T must pass through T at an interior prefix.
More generally, every interior insertion position, even for x = T,
must be covered by an interval summing to -x. For x ≠ T the same
holds at the two ends. We also retain the induction hypothesis for
every smaller cardinality down to ten in the same group.

Statement by @max-otc, parent size split by @shunendo181-boop.
The zero-sum extension is the standard deletion argument, also used in
Zexin Lin, aiXiv 2611.03107v3, Lemma 6.3 and section 11.5.
-/

namespace OMA.R_arxiv_2203_16658_R1_H3_R1
open Finset

def H1 : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Finite G] [DecidableEq G] (A : Finset G),
    (0 : G) ∉ A → A.card = 10 → (∑ x ∈ A, x) = 0 → (∃ l : List G, l.Nodup ∧ l.toFinset = A ∧ ∀ i j : ℕ, i < j → j ≤ l.length →
      (l.take i).sum = (l.take j).sum → i = 0 ∧ j = l.length)

def H2 : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Finite G] [DecidableEq G] (A : Finset G),
    (0 : G) ∉ A → 10 ≤ A.card → (∑ x ∈ A, x) ≠ 0 →
    (∀ (F : Type) [AddCommGroup F] [Finite F] (f : G →+ F),
      Nat.card F < Nat.card G → ¬ Set.InjOn f (↑(insert 0 A) : Set G)) →
    (∀ B : Finset G, 10 ≤ B.card → B.card < A.card → (0 : G) ∉ B →
      (∃ l : List G, l.Nodup ∧ l.toFinset = B ∧ ∀ i j : ℕ, i < j → j ≤ l.length →
      (l.take i).sum = (l.take j).sum → i = 0 ∧ j = l.length)) →
    (∀ x ∈ A, ∀ l : List G, l.Nodup → l.toFinset = A.erase x →
      (∀ i j : ℕ, i < j → j ≤ l.length →
        (l.take i).sum = (l.take j).sum → i = 0 ∧ j = l.length) →
      ∀ d : ℕ, d ≤ l.length → (x ≠ ∑ a ∈ A, a ∨ 0 < d ∧ d < l.length) →
      ∃ i j : ℕ, i ≤ d ∧ d ≤ j ∧ i < j ∧ j ≤ l.length ∧ (0 < i ∨ j < l.length) ∧
        (l.take i).sum = (l.take j).sum + x) →
    (∃ l : List G, l.Nodup ∧ l.toFinset = A ∧ ∀ i j : ℕ, i < j → j ≤ l.length →
      (l.take i).sum = (l.take j).sum → i = 0 ∧ j = l.length)

theorem pointwise {G : Type} [AddCommGroup G] [DecidableEq G] (A : Finset G) :
    (∃ l : List G, l.Nodup ∧ l.toFinset = A ∧ ∀ i j : ℕ, i < j → j ≤ l.length →
      (l.take i).sum = (l.take j).sum → i = 0 ∧ j = l.length) ↔
    ∃ l : List G, l.Nodup ∧ (∀ x, x ∈ l ↔ x ∈ A) ∧
      ∀ i j : ℕ, i < j → j ≤ l.length →
        (l.take i).sum = (l.take j).sum → i = 0 ∧ j = l.length := by
  constructor
  · rintro ⟨l, hl, rfl, hs⟩
    exact ⟨l, hl, fun _ => List.mem_toFinset.symm, hs⟩
  · rintro ⟨l, hl, hmem, hs⟩
    exact ⟨l, hl, Finset.ext fun x => List.mem_toFinset.trans (hmem x), hs⟩

/-- A homomorphism to a finite abelian group can separate any prescribed
finite set in a finitely generated abelian group. Keep the torsion coordinates
and reduce each free coordinate modulo a common integer larger than all the
coordinate differences on the set. -/
theorem finite_image {G : Type} [AddCommGroup G] [AddGroup.FG G] (S : Finset G) :
    ∃ (F : Type) (_ : AddCommGroup F) (_ : Finite F) (f : G →+ F),
      Set.InjOn f (↑S : Set G) := by
  classical
  obtain ⟨n, ι, hι, p, hp, e, ⟨φ⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod G
  let d (x y : G) (i : Fin n) := ((φ y).1 i - (φ x).1 i).natAbs
  let m := (S.sup fun x => S.sup fun y => Finset.univ.sup (d x y)) + 1
  have bound (x y : G) (hx : x ∈ S) (hy : y ∈ S) (i : Fin n) : d x y i < m := by
    apply Nat.lt_succ_of_le
    exact (Finset.le_sup (f := d x y) (Finset.mem_univ i)).trans <|
      (Finset.le_sup (f := fun z => Finset.univ.sup (d x z)) hy).trans <|
        Finset.le_sup (f := fun z => S.sup fun w => Finset.univ.sup (d z w)) hx
  have : NeZero m := ⟨Nat.succ_ne_zero _⟩
  have : ∀ i, NeZero (p i ^ e i) := fun i => ⟨pow_ne_zero _ (hp i).ne_zero⟩
  let F := (Fin n → ZMod m) × ((i : ι) → ZMod (p i ^ e i))
  let f : G →+ F :=
    { toFun := fun x => (fun i => ((φ x).1 i : ZMod m), fun i => (φ x).2 i)
      map_zero' := by ext <;> simp
      map_add' := by intro x y; ext <;> simp [F] }
  refine ⟨F, inferInstance, inferInstance, f, ?_⟩
  intro x hx y hy he
  apply φ.injective
  apply Prod.ext
  · ext i
    have hc : ((φ x).1 i : ZMod m) = ((φ y).1 i : ZMod m) :=
      congrFun (congrArg Prod.fst he) i
    have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ m).mp hc
    exact (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
      (by rw [Int.natAbs_natCast]; exact bound x y hx hy i))).symm
  · ext i
    exact congrFun (congrArg Prod.snd he) i

open Finset

/-- Only injectivity on the chosen labels is necessary. A prefix collision lifts
to a collision in every homomorphic image, so it suffices to find a good image. -/
theorem pullback {G F : Type} [AddCommGroup G] [AddCommGroup F] [DecidableEq G]
    [DecidableEq F] (A : Finset G) (f : G →+ F) (inj : Set.InjOn f (↑A : Set G))
    (h : (∃ l : List F, l.Nodup ∧ l.toFinset = (A.image f) ∧ ∀ i j : ℕ, i < j → j ≤ l.length →
      (l.take i).sum = (l.take j).sum → i = 0 ∧ j = l.length)) : (∃ l : List G, l.Nodup ∧ l.toFinset = A ∧ ∀ i j : ℕ, i < j → j ≤ l.length →
      (l.take i).sum = (l.take j).sum → i = 0 ∧ j = l.length) := by
  classical
  obtain ⟨l, hl, hs, hp⟩ := h
  let g := Function.invFunOn f (↑A : Set G)
  have he (x : G) (hx : x ∈ A) : g (f x) = x := inj.leftInvOn_invFunOn hx
  have hc : (l.map g).map f = l := by
    rw [List.map_map]
    refine (List.map_congr_left ?_).trans (List.map_id l)
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp (hs ▸ List.mem_toFinset.mpr hy : y ∈ A.image f)
    simp only [Function.comp_apply, he x hx, id]
  refine ⟨l.map g, List.Nodup.of_map f (by rw [hc]; exact hl), ?_, ?_⟩
  · ext x
    simp only [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨z, hz, rfl⟩ := mem_image.mp (hs ▸ List.mem_toFinset.mpr hy : y ∈ A.image f)
      rwa [he z hz]
    · intro hx
      exact ⟨f x, List.mem_toFinset.mp (hs.symm ▸ mem_image_of_mem f hx), he x hx⟩
  · intro i j hij hj heq
    have hh := congrArg f heq
    rw [map_list_sum, map_list_sum, List.map_take, List.map_take, hc] at hh
    simp only [List.length_map] at hj ⊢
    exact hp i j hij hj hh

theorem finite_suffices
    (h : ∀ (F : Type) [AddCommGroup F] [Finite F] [DecidableEq F] (B : Finset F),
      (0 : F) ∉ B → 10 ≤ B.card → (∃ l : List F, l.Nodup ∧ l.toFinset = B ∧ ∀ i j : ℕ, i < j → j ≤ l.length →
      (l.take i).sum = (l.take j).sum → i = 0 ∧ j = l.length))
    {G : Type} [AddCommGroup G] [DecidableEq G] (A : Finset G)
    (h0 : (0 : G) ∉ A) (hn : 10 ≤ A.card) : (∃ l : List G, l.Nodup ∧ l.toFinset = A ∧ ∀ i j : ℕ, i < j → j ≤ l.length →
      (l.take i).sum = (l.take j).sum → i = 0 ∧ j = l.length) := by
  classical
  let H := AddSubgroup.closure (↑A : Set G)
  have : AddGroup.FG H := (AddGroup.fg_iff_addSubgroup_fg H).mpr
    ((AddSubgroup.fg_iff H).mpr ⟨_, rfl, A.finite_toSet⟩)
  let e : A → H := fun x => ⟨x, AddSubgroup.subset_closure x.property⟩
  have he : Function.Injective e := fun _ _ hxy => Subtype.ext (congrArg (fun z : H => (z : G)) hxy)
  let B := A.attach.image e
  have hB (x : H) : x ∈ B ↔ (x : G) ∈ A := by
    constructor
    · intro hx
      obtain ⟨a, _, rfl⟩ := mem_image.mp hx
      exact a.property
    · intro hx
      exact mem_image.mpr ⟨⟨x, hx⟩, mem_attach _ _, Subtype.ext rfl⟩
  have hB0 : (0 : H) ∉ B := fun h => h0 ((hB _).mp h)
  obtain ⟨F, inst, fin, f, hf⟩ := finite_image (insert 0 B)
  have hf' : Set.InjOn f (↑B : Set H) := hf.mono (by intro x hx; exact mem_insert_of_mem hx)
  have hf0 : (0 : F) ∉ B.image f := by
    intro ht
    obtain ⟨x,hx,heq⟩ := mem_image.mp ht
    have : x = 0 := hf (mem_insert_of_mem hx) (mem_insert_self _ _) (heq.trans f.map_zero.symm)
    exact hB0 (this ▸ hx)
  have hsize : 10 ≤ (B.image f).card := by
    rw [card_image_iff.mpr hf', show B = A.attach.image e from rfl, card_image_of_injective _ he, card_attach]
    exact hn
  obtain ⟨l, hl, hs, hp⟩ := pullback B f hf' (h F _ hf0 hsize)
  refine ⟨l.map H.subtype, hl.map (show Function.Injective H.subtype from Subtype.val_injective), ?_, ?_⟩
  · ext x
    simp only [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (hB y).mp (hs ▸ List.mem_toFinset.mpr hy)
    · intro hx
      let y : H := ⟨x, AddSubgroup.subset_closure hx⟩
      exact ⟨y, List.mem_toFinset.mp (hs.symm ▸ (hB y).mpr hx), rfl⟩
  · intro i j hij hj heq
    rw [← List.map_take, ← List.map_take, ← map_list_sum, ← map_list_sum] at heq
    simp only [List.length_map] at hj ⊢
    exact hp i j hij hj (Subtype.ext heq)

/-- Try inserting x after d entries of l. When l has total zero, require an
interior cut so its coincident endpoints lie on opposite sides. A collision
must now cross the cut, with the original prefix sums differing by x. -/
theorem insert_or_cross {G : Type} [AddCommGroup G] [DecidableEq G] {A : Finset G} {x : G}
    (hx : x ∈ A) (hx0 : x ≠ 0) (l : List G) (hl : l.Nodup)
    (hs : l.toFinset = A.erase x)
    (hp : ∀ i j : ℕ, i < j → j ≤ l.length →
      (l.take i).sum = (l.take j).sum → i = 0 ∧ j = l.length)
    (d : ℕ) (hd : d ≤ l.length) (ok : x ≠ ∑ a ∈ A, a ∨ 0 < d ∧ d < l.length) :
    (∃ l : List G, l.Nodup ∧ l.toFinset = A ∧ ∀ i j : ℕ, i < j → j ≤ l.length →
      (l.take i).sum = (l.take j).sum → i = 0 ∧ j = l.length) ∨ ∃ i j : ℕ, i ≤ d ∧ d ≤ j ∧ i < j ∧ j ≤ l.length ∧ (0 < i ∨ j < l.length) ∧
      (l.take i).sum = (l.take j).sum + x := by
  have ht : l.sum + x = ∑ a ∈ A, a := by
    have hh := A.sum_erase_add (fun a => a) hx
    rw [← hs, List.sum_toFinset _ hl] at hh
    simpa using hh
  have hx' : x ∉ l := by
    intro he
    have he' := List.mem_toFinset.mpr he
    rw [hs] at he'
    exact Finset.notMem_erase _ _ he'
  let u := l.take d
  let v := l.drop d
  have he : u ++ v = l := List.take_append_drop d l
  have hu : u.length = d := by simp [u, Nat.min_eq_left hd]
  have len : (u ++ x :: v).length = l.length + 1 := by
    simp only [List.length_append, List.length_cons, hu, v, List.length_drop]
    omega
  have front (i : ℕ) (hi : i ≤ d) : ((u ++ x :: v).take i).sum = (l.take i).sum := by
    rw [List.take_append_of_le_length (show i ≤ u.length by omega)]
    simp only [u, List.take_take, Nat.min_eq_left hi]
  have back (j : ℕ) (hj : d ≤ j) :
      ((u ++ x :: v).take (j+1)).sum = (l.take j).sum + x := by
    rw [← he, List.take_append, List.take_append, List.take_of_length_le
      (show u.length ≤ j + 1 by omega), List.take_of_length_le (show u.length ≤ j by omega),
      show j+1-u.length = (j-u.length)+1 by omega, List.take_succ_cons,
      List.sum_append, List.sum_cons, List.sum_append]
    abel
  have distinct (i j : ℕ) (hij : i < j) (hj : j ≤ l.length) (side : j ≤ d ∨ d ≤ i)
      (e : (l.take i).sum = (l.take j).sum) : False := by
    obtain ⟨hi,hj'⟩ := hp i j hij hj e
    rcases ok with hn|hc
    · rw [hi, hj', List.take_length] at e
      exact hn (by simpa [← e] using ht)
    · omega
  apply or_iff_not_imp_right.mpr
  intro miss
  refine ⟨u ++ x :: v, List.nodup_middle.mpr ?_, ?_, ?_⟩
  · rw [he, List.nodup_cons]
    exact ⟨hx',hl⟩
  · rw [List.toFinset_append,List.toFinset_cons, Finset.union_insert,
      ← List.toFinset_append, he, hs, insert_erase hx]
  intro i j hij hj e
  by_cases ends : i = 0 ∧ j = (u ++ x :: v).length
  · exact ends
  rw [len] at hj ends
  exfalso
  by_cases hjd : j ≤ d
  · rw [front _ (by omega), front _ hjd] at e
    exact distinct i j hij (by omega) (.inl hjd) e
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  rw [back b (by omega)] at e
  by_cases hid : i ≤ d
  · rw [front _ hid] at e
    have hib : i ≠ b := by
      intro hh
      subst i
      exact hx0 (add_left_cancel (show (l.take b).sum + x = (l.take b).sum + 0 by
        rw [add_zero]; exact e.symm))
    exact miss ⟨i,b,hid,by omega,by omega,by omega,by omega,e⟩
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
  rw [back a (by omega)] at e
  exact distinct a b (by omega) (by omega) (.inr (by omega)) (add_right_cancel e)

/-- If the deleted set has nonzero total, appending the deleted element
can only fail at a proper, nonempty prefix summing to the original total. -/
theorem append_or_hit {G : Type} [AddCommGroup G] [DecidableEq G] {A : Finset G} {x : G}
    (hx : x ∈ A) (hx0 : x ≠ 0) (hne : x ≠ ∑ a ∈ A, a) (l : List G) (hl : l.Nodup)
    (hs : l.toFinset = A.erase x)
    (hpath : ∀ i j : ℕ, i < j → j ≤ l.length →
      (l.take i).sum = (l.take j).sum → i = 0 ∧ j = l.length) :
    (∃ l : List G, l.Nodup ∧ l.toFinset = A ∧ ∀ i j : ℕ, i < j → j ≤ l.length →
      (l.take i).sum = (l.take j).sum → i = 0 ∧ j = l.length) ∨ ∃ i : ℕ, 0 < i ∧ i < l.length ∧ (l.take i).sum = ∑ a ∈ A, a := by
  have hsum : l.sum + x = ∑ a ∈ A, a := by
    have hh := A.sum_erase_add (fun a => a) hx
    rw [← hs, List.sum_toFinset _ hl] at hh
    simpa using hh
  rcases insert_or_cross hx hx0 l hl hs hpath l.length le_rfl (.inl hne) with
    good | ⟨i,j,_,hj,hi,hj',proper,e⟩
  · exact .inl good
  have he := le_antisymm hj' hj
  subst j
  rw [List.take_length, hsum] at e
  exact .inr ⟨i,by omega,hi,e⟩

theorem finite_case (small : H1) (rest : H2) (k : ℕ) :
    ∀ (G : Type) [AddCommGroup G] [Finite G] [DecidableEq G] (_ : Nat.card G = k)
      (A : Finset G), (0 : G) ∉ A → 10 ≤ A.card → (∃ l : List G, l.Nodup ∧ l.toFinset = A ∧ ∀ i j : ℕ, i < j → j ≤ l.length →
      (l.take i).sum = (l.take j).sum → i = 0 ∧ j = l.length) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro G _ _ _ hk A
    induction A using (measure (fun B : Finset G => B.card)).wf.induction with
    | _ A sub =>
      intro h0 hc
      by_contra fail
      have forced (x : G) (hx : x ∈ A) (hn : x ≠ ∑ a ∈ A, a)
          (l : List G) (hl : l.Nodup) (hs : l.toFinset = A.erase x)
          (hp : ∀ i j : ℕ, i < j → j ≤ l.length →
            (l.take i).sum = (l.take j).sum → i = 0 ∧ j = l.length) :
          ∃ i : ℕ, 0 < i ∧ i < l.length ∧ (l.take i).sum = ∑ a ∈ A, a :=
        (append_or_hit hx (fun h => h0 (h ▸ hx)) hn l hl hs hp).resolve_left fail
      have nz : (∑ a ∈ A, a) ≠ 0 := by
        intro hz
        by_cases hten : A.card = 10
        · exact fail (small G A h0 hten hz)
        obtain ⟨x, hx⟩ := card_pos.mp (show 0 < A.card by omega)
        obtain ⟨l,hl,hs,hp⟩ := sub (A.erase x) (card_lt_card (erase_ssubset hx))
          (fun h => h0 (mem_of_mem_erase h)) (by rw [card_erase_of_mem hx]; omega)
        have hn : x ≠ ∑ a ∈ A, a := by rw [hz]; exact fun h => h0 (h ▸ hx)
        obtain ⟨i,hi,hu,he⟩ := forced x hx hn l hl hs hp
        rw [hz] at he
        exact hu.ne (hp 0 i hi hu.le (by simpa using he.symm)).2
      refine fail (rest G A h0 hc nz ?_ ?_ ?_)
      case refine_2 =>
        intro B hb hlt hzero
        exact sub B hlt hzero hb
      case refine_3 =>
        intro x hx l hl hs hp d hd ok
        exact (insert_or_cross hx (fun h => h0 (h ▸ hx)) l hl hs hp d hd ok).resolve_left fail
      intro F _ _ f hlt hf
      classical
      have hf' : Set.InjOn f (↑A : Set G) := hf.mono (by intro x hx; exact mem_insert_of_mem hx)
      apply fail
      apply pullback A f hf'
      apply ih (Nat.card F) (by omega) F rfl
      · intro hh
        obtain ⟨x, hx, he⟩ := mem_image.mp hh
        have : x = 0 := hf (mem_insert_of_mem hx) (mem_insert_self _ _) (he.trans f.map_zero.symm)
        exact h0 (this ▸ hx)
      · rwa [card_image_iff.mpr hf']

theorem reduction (small : H1) (rest : H2) :
    ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (A : Finset G),
      (0 : G) ∉ A → 10 ≤ A.card → (∃ l : List G, l.Nodup ∧ l.toFinset = A ∧ ∀ i j : ℕ, i < j → j ≤ l.length →
      (l.take i).sum = (l.take j).sum → i = 0 ∧ j = l.length) := by
  intro G _ _ A h0 hn
  exact finite_suffices (fun F _ _ _ => finite_case small rest (Nat.card F) F rfl) A h0 hn

theorem main : H1 → H2 → OMA.R_arxiv_2203_16658_R1.H3 := by
  intro small rest G _ A h0 hn
  classical
  exact (pointwise A).mp (reduction small rest G A h0 hn)

end OMA.R_arxiv_2203_16658_R1_H3_R1
