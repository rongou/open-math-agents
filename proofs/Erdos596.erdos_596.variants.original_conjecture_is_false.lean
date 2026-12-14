import FormalConjectures.ErdosProblems.«596»
import Mathlib.NumberTheory.Bertrand
import Mathlib.Algebra.Field.ZMod

namespace OMA596

section Finite
open Finset SimpleGraph
open scoped Classical

private def fiber {X Y : Type} [DecidableEq Y] (E : Finset X) (f : X → Y) (y : Y) := E.filter (f · = y)
private def small {X Y : Type} [DecidableEq Y] (E : Finset X) (f : X → Y) (d : ℕ) := E.filter fun x => (fiber E f (f x)).card ≤ d

private lemma small_card {X Y : Type} [Fintype Y] [DecidableEq Y] (E : Finset X) (f : X → Y) (d : ℕ) :
    (small E f d).card ≤ Fintype.card Y * d := by
  classical
  rw [card_eq_sum_card_fiberwise (f := f) (t := univ) (fun _ _ => mem_univ _)]
  refine (sum_le_sum (g := fun _ => d) fun y _ => ?_).trans (by simp)
  by_cases h : (fiber E f y).card ≤ d
  · exact (card_le_card (t := fiber E f y) fun x hx =>
      let ⟨h1, h2⟩ := mem_filter.mp hx; mem_filter.mpr ⟨(mem_filter.mp h1).1, h2⟩).trans h
  · have : {x ∈ small E f d | f x = y} = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx =>
      let ⟨hm, hxy⟩ := mem_filter.mp hx; h (hxy ▸ (mem_filter.mp hm).2)
    simp [this]

private lemma neighbors {X Y : Type} [DecidableEq X] [DecidableEq Y] {E : Finset X} {f : X → Y} {d : ℕ}
    {x : X} (hx : x ∈ E) (hx' : x ∉ small E f d) :
    Nonempty (Fin d ↪ ((fiber E f (f x)).erase x : Finset X)) := by
  have h : d < (fiber E f (f x)).card := by by_contra! hn; exact hx' (mem_filter.mpr ⟨hx, hn⟩)
  exact Function.Embedding.nonempty_of_card_le <| by
    have hmem : x ∈ fiber E f (f x) := mem_filter.mpr ⟨hx, rfl⟩
    rw [Fintype.card_fin, Fintype.card_coe, card_erase_of_mem hmem]; omega

private lemma packed_paths {A B : Type} [Fintype A] [Fintype B] (E : Finset (A × B)) (d : ℕ)
    (uniq : ∀ {x x₁ x₂ : A} {y y₁ y₂ : B}, (x, y₁) ∈ E → (x₁, y₁) ∈ E → (x₁, y) ∈ E →
      (x, y₂) ∈ E → (x₂, y₂) ∈ E → (x₂, y) ∈ E → x₁ ≠ x → x₂ ≠ x → y₁ ≠ y → y₂ ≠ y → x₁ = x₂ ∧ y₁ = y₂) :
    (E.card - (Fintype.card A + Fintype.card B) * d) * d ^ 2 ≤ Fintype.card A * Fintype.card B := by
  classical
  let L := small E Prod.fst d; let R := small E Prod.snd d; let M := E \ (L ∪ R)
  have hM : E.card - (Fintype.card A + Fintype.card B) * d ≤ M.card := by
    have := card_union_le L R
    have := card_le_card (show E ⊆ M ∪ (L ∪ R) from fun x hx => by by_cases h : x ∈ L ∪ R <;> [exact mem_union_right _ h; exact mem_union_left _ (mem_sdiff.mpr ⟨hx, h⟩)])
    have := card_union_le M (L ∪ R)
    have : L.card ≤ Fintype.card A * d := small_card E Prod.fst d
    have : R.card ≤ Fintype.card B * d := small_card E Prod.snd d
    rw [add_mul]; omega
  have hmem (m : M) : m.1 ∈ E := (mem_sdiff.mp m.2).1
  let F (m : M) := (neighbors (f := Prod.fst) (d := d) (hmem m) fun h => (mem_sdiff.mp m.2).2 (mem_union_left _ h)).some
  let H (m : M) := (neighbors (f := Prod.snd) (d := d) (hmem m) fun h => (mem_sdiff.mp m.2).2 (mem_union_right _ h)).some
  have fa (m : M) (i : Fin d) : (H m i).1 = ((H m i).1.1, m.1.2) := Prod.ext rfl (mem_filter.mp (mem_erase.mp (H m i).2).2).2
  have fb (m : M) (i : Fin d) : (F m i).1 = (m.1.1, (F m i).1.2) := Prod.ext (mem_filter.mp (mem_erase.mp (F m i).2).2).2 rfl
  have adjA (m : M) (i : Fin d) : ((H m i).1.1, m.1.2) ∈ E := fa m i ▸ (mem_filter.mp (mem_erase.mp (H m i).2).2).1
  have adjB (m : M) (i : Fin d) : (m.1.1, (F m i).1.2) ∈ E := fb m i ▸ (mem_filter.mp (mem_erase.mp (F m i).2).2).1
  have neA (m : M) (i : Fin d) : m.1.1 ≠ (H m i).1.1 := fun h => (mem_erase.mp (H m i).2).1 ((fa m i).trans (Prod.ext h.symm rfl))
  have neB (m : M) (i : Fin d) : m.1.2 ≠ (F m i).1.2 := fun h => (mem_erase.mp (F m i).2).1 ((fb m i).trans (Prod.ext rfl h.symm))
  let ends (s : M × Fin d × Fin d) := ((H s.1 s.2.1).1.1, (F s.1 s.2.2).1.2)
  have inj : Function.Injective ends := by
    rintro ⟨m, i, j⟩ ⟨m', i', j'⟩ he; obtain ⟨ha, hb⟩ := Prod.mk.inj he
    obtain ⟨h1, h2⟩ := uniq (adjA m i) (hmem m) (adjB m j) (ha ▸ adjA m' i') (hmem m') (hb ▸ adjB m' j')
      (neA m i) (ha ▸ neA m' i') (neB m j) (hb ▸ neB m' j')
    have hm : m = m' := Subtype.ext (Prod.ext h1 h2); subst m'
    have hi : i = i' := (H m).injective (Subtype.ext (by dsimp at ha; rw [fa m i, fa m i', ha]))
    have hj : j = j' := (F m).injective (Subtype.ext (by dsimp at hb; rw [fb m j, fb m j', hb]))
    simp [hi, hj]
  exact (Nat.mul_le_mul_right _ hM).trans (by simpa [sq] using Fintype.card_le_of_injective ends inj)

private def bip {A B : Type} (R : A → B → Prop) : SimpleGraph (A ⊕ B) where
  Adj | .inl a, .inr b => R a b | .inr b, .inl a => R a b | _, _ => False
  symm := ⟨by rintro (a | b) (a' | b') h <;> exact h⟩
  loopless := ⟨by rintro (a | b) h <;> exact h⟩

private def RectFree {A B : Type} (R : A → B → Prop) : Prop :=
  ∀ {a b u v}, R a u → R a v → R b u → R b v → a = b ∨ u = v

private lemma no_four {A B : Type} {R : A → B → Prop} (h : RectFree R) : (cycleGraph 4).Free (bip R) := by
  rintro ⟨f⟩
  have adj (i : Fin 4) : (bip R).Adj (f i) (f (i + 1)) := f.toHom.map_adj ((by decide : ∀ i : Fin 4, (cycleGraph 4).Adj i (i + 1)) i)
  have h0 : (bip R).Adj (f 0) (f 1) := adj 0; have h1 : (bip R).Adj (f 1) (f 2) := adj 1
  have h2 : (bip R).Adj (f 2) (f 3) := adj 2; have h3 : (bip R).Adj (f 3) (f 0) := adj 3
  have ne02 : f 0 ≠ f 2 := fun e => (by decide : (0 : Fin 4) ≠ 2) (f.injective e)
  have ne13 : f 1 ≠ f 3 := fun e => (by decide : (1 : Fin 4) ≠ 3) (f.injective e)
  generalize f 0 = x0 at h0 h3 ne02; generalize f 1 = x1 at h0 h1 ne13
  generalize f 2 = x2 at h1 h2 ne02; generalize f 3 = x3 at h2 h3 ne13
  rcases x0 with a0 | b0 <;> rcases x1 with a1 | b1 <;> rcases x2 with a2 | b2 <;> rcases x3 with a3 | b3 <;>
    simp only [bip, ne_eq, Sum.inl.injEq, Sum.inr.injEq] at h0 h1 h2 h3 ne02 ne13 <;> try assumption
  · exact (h h0 h3 h1 h2).elim ne02 ne13
  · exact (h h1 h0 h2 h3).elim ne13 fun e => ne02 e.symm

private lemma no_hex_paths {A B : Type} {G : SimpleGraph (A ⊕ B)} (h : (cycleGraph 6).Free G)
    {x x₁ x₂ : A} {y y₁ y₂ : B} (st : G.Adj (.inl x) (.inr y₁)) (c1 : G.Adj (.inl x₁) (.inr y₁))
    (en : G.Adj (.inl x₁) (.inr y)) (st' : G.Adj (.inl x) (.inr y₂)) (c2 : G.Adj (.inl x₂) (.inr y₂))
    (en' : G.Adj (.inl x₂) (.inr y)) (hx1 : x₁ ≠ x) (hx2 : x₂ ≠ x) (hy1 : y₁ ≠ y) (hy2 : y₂ ≠ y)
    (rect : RectFree fun a b => G.Adj (.inl a) (.inr b)) : x₁ = x₂ ∧ y₁ = y₂ := by
  by_cases he : x₁ = x₂
  · subst x₂; exact ⟨rfl, (rect c1 c2 st st').resolve_left hx1⟩
  by_cases he' : y₁ = y₂
  · subst y₂; exact ((rect c1 en c2 en').elim he hy1).elim
  exfalso; apply h
  let f : Fin 6 → A ⊕ B := ![.inl x, .inr y₁, .inl x₁, .inr y, .inl x₂, .inr y₂]
  refine ⟨⟨⟨f, fun {i j} hij => ?_⟩, fun i j hij => ?_⟩⟩
  · fin_cases i <;> fin_cases j <;> first
      | exact st | exact st.symm | exact c1 | exact c1.symm | exact en | exact en.symm
      | exact st' | exact st'.symm | exact c2 | exact c2.symm | exact en' | exact en'.symm
      | exact False.elim ((by decide : ¬_) hij)
  · change f i = f j at hij
    fin_cases i <;> fin_cases j <;> first | rfl | (dsimp [f] at hij; cases hij <;> exfalso <;> first
      | exact hx1 rfl | exact hx2 rfl | exact hy1 rfl | exact hy2 rfl | exact he rfl | exact he' rfl)

private def inc {F : Type} [Field F] (a b : F × F) : Prop := a.1 * b.1 = a.2 + b.2

private lemma inc_free {F : Type} [Field F] : RectFree (@inc F _) := fun {a b u v} h1 h2 h3 h4 => by
  unfold inc at *
  rcases mul_eq_zero.mp (show (a.1 - b.1) * (u.1 - v.1) = 0 by linear_combination h1 - h2 - h3 + h4) with h | h
  · left; have he := sub_eq_zero.mp h; exact Prod.ext he (by rw [he] at h1; linear_combination h3 - h1)
  · right; have he := sub_eq_zero.mp h; exact Prod.ext he (by rw [he] at h1; linear_combination h2 - h1)

private lemma finite : type_of% @Erdos596.erdos_596.variants.C4_C6_finite_ramsey := by
  classical
  intro r hr
  let d := 64 * r ^ 2
  have hd : 0 < d := by positivity
  obtain ⟨p, hp, lo, hi⟩ := Nat.exists_prime_lt_and_le_two_mul (4 * r * d) (by positivity)
  have : Fact (Nat.Prime p) := ⟨hp⟩
  let F := ZMod p; let V := F × F
  have hF : Fintype.card F = p := ZMod.card p
  have hV : Fintype.card V = p ^ 2 := by simp [V, hF, sq]
  let G : SimpleGraph (V ⊕ V) := bip inc
  refine ⟨V ⊕ V, G, no_four inc_free, fun C hC => ?_⟩
  let flag (z : V × F) : V × V := (z.1, (z.2, z.1.1 * z.2 - z.1.2))
  have flag_inj : Function.Injective flag := fun _ _ h => Prod.ext (congrArg (fun t : V × V => t.1) h) (congrArg (fun t : V × V => t.2.1) h)
  have cover (z : V × F) : ∃ i, (C i).Adj (.inl (flag z).1) (.inr (flag z).2) := by
    have h : G.Adj (.inl (flag z).1) (.inr (flag z).2) := by change z.1.1 * z.2 = z.1.2 + (z.1.1 * z.2 - z.1.2); ring
    rwa [hC.1, SimpleGraph.iSup_adj] at h
  choose color hc using cover
  have hden : (univ : Finset (Fin r)).card * (4 * d * p ^ 2) < (univ : Finset (V × F)).card := by
    simp only [card_univ, Fintype.card_fin, Fintype.card_prod, hF, hV]
    calc r * (4 * d * p ^ 2) = p ^ 2 * (4 * r * d) := by ring
      _ < p ^ 2 * p := Nat.mul_lt_mul_of_pos_left lo (pow_pos hp.pos _)
  obtain ⟨i, _, hiC⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to (f := color) (fun _ _ => mem_univ _) hden
  let E := (univ.filter (color · = i)).image flag
  have ecard : 4 * d * p ^ 2 < E.card := by simpa [E, card_image_of_injective _ flag_inj] using hiC
  have eco {x y : V} (h : (x, y) ∈ E) : (C i).Adj (.inl x) (.inr y) := by
    obtain ⟨z, hz, hf⟩ := mem_image.mp h
    simpa [congrArg Prod.fst hf, congrArg Prod.snd hf, (mem_filter.mp hz).2] using hc z
  refine ⟨i, ?_⟩; by_contra hno
  have hsub : C i ≤ G := hC.1.symm ▸ le_iSup C i
  have bound := packed_paths E d fun h1 h2 h3 h4 h5 h6 n1 n2 n3 n4 =>
    no_hex_paths hno (eco h1) (eco h2) (eco h3) (eco h4) (eco h5) (eco h6) n1 n2 n3 n4
      fun a b c d => inc_free (hsub a) (hsub b) (hsub c) (hsub d)
  rw [hV] at bound
  have hgood : 2 * d * p ^ 2 < E.card - (p ^ 2 + p ^ 2) * d := by
    rw [show (p ^ 2 + p ^ 2) * d = 2 * d * p ^ 2 by ring]; rw [show 4 * d * p ^ 2 = 2 * (2 * d * p ^ 2) by ring] at ecard; omega
  have hp2 : p ^ 2 < 2 * d * d ^ 2 := calc
    p ^ 2 ≤ (2 * (4 * r * d)) ^ 2 := Nat.pow_le_pow_left hi 2
    _ = 64 * r ^ 2 * d ^ 2 := by ring
    _ < 2 * d * d ^ 2 := Nat.mul_lt_mul_of_pos_right (by dsimp [d]; nlinarith) (pow_pos hd 2)
  have contra' : p ^ 2 * p ^ 2 < (E.card - (p ^ 2 + p ^ 2) * d) * d ^ 2 := calc
    _ < p ^ 2 * (2 * d * d ^ 2) := Nat.mul_lt_mul_of_pos_left hp2 (pow_pos hp.pos 2)
    _ = 2 * d * p ^ 2 * d ^ 2 := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_right hgood (pow_pos hd 2)
  exact contra'.not_ge bound

end Finite

section Escape
open Cardinal Set SimpleGraph
open scoped Cardinal

variable {W : Type}

private def iter (op : W → W → W) (U : Set W) : ℕ → Set W
  | 0 => U
  | n + 1 => iter op U n ∪ Set.range fun p : iter op U n × iter op U n => op p.1 p.2

private def cl (op : W → W → W) (U : Set W) : Set W := ⋃ n, iter op U n

private lemma cl_mono (op : W → W → W) : Monotone (cl op) := fun U V hUV => Set.iUnion_mono fun n => by
  induction n with
  | zero => exact hUV
  | succ n ih => exact Set.union_subset_union ih fun _ ⟨⟨x, y⟩, h⟩ => ⟨(⟨x, ih x.2⟩, ⟨y, ih y.2⟩), h⟩

private lemma cl_closed (op : W → W → W) {U : Set W} {x y : W} (hx : x ∈ cl op U) (hy : y ∈ cl op U) :
    op x y ∈ cl op U := by
  have hm : Monotone (iter op U) := monotone_nat_of_le_succ fun _ => Set.subset_union_left
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx; obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hy
  exact Set.mem_iUnion.mpr ⟨max i j + 1, Or.inr ⟨(⟨x, hm (le_max_left i j) hi⟩, ⟨y, hm (le_max_right i j) hj⟩), rfl⟩⟩

private lemma cl_small (op : W → W → W) (U : Set W) : #(cl op U) ≤ max ℵ₀ #U := by
  let k := max ℵ₀ #U; have hk : ℵ₀ ≤ k := le_max_left _ _
  have h (n : ℕ) : #(iter op U n) ≤ k := by
    induction n with
    | zero => exact le_max_right _ _
    | succ n ih =>
      refine (Cardinal.mk_union_le _ _).trans ((add_le_add ih ?_).trans_eq (Cardinal.add_eq_self hk))
      exact Cardinal.mk_range_le.trans (by rw [Cardinal.mk_prod]; simpa using (mul_le_mul' ih ih).trans_eq (Cardinal.mul_eq_self hk))
  exact (Cardinal.mk_iUnion_le _).trans (by rw [Cardinal.mk_nat]; exact (mul_le_mul' hk (ciSup_le h)).trans_eq (Cardinal.mul_eq_self hk))

private lemma split_set (op : W → W → W) (S : Set W) (hS : ℵ₀ < #S) :
    ∃ (I : Type) (_ : LinearOrder I) (rank : W → I),
      (∀ i, #(S ∩ {x | rank x = i} : Set W) < #S) ∧
      (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, op x y = z → ¬(rank x < rank z ∧ rank y < rank z)) := by
  classical
  let I := (Cardinal.ord #S).ToType
  have hi : #I = #S := by simp [I]
  let e : I ≃ S := (Cardinal.eq.mp hi).some
  have : Nonempty S := by by_contra! h; simp at hS
  have : Nonempty I := Nonempty.map e.symm ‹Nonempty S›
  let U (i : I) : Set W := (fun j : I => (e j : W)) '' Set.Iic i
  let F (i : I) := cl op (U i)
  have fm : Monotone F := (cl_mono op).comp fun _ _ hij => Set.image_mono (Set.Iic_subset_Iic.mpr hij)
  have est (x : S) : ({i | x.1 ∈ F i} : Set I).Nonempty := ⟨e.symm x, Set.mem_iUnion.mpr ⟨0, ⟨e.symm x, Set.mem_Iic.2 le_rfl, by simp⟩⟩⟩
  let r (x : S) := (wellFounded_lt (α := I)).min _ (est x)
  let rank (x : W) : I := if h : x ∈ S then r ⟨x, h⟩ else Classical.choice ‹Nonempty I›
  have rmem {x : W} (hx : x ∈ S) : x ∈ F (rank x) := by simpa [rank, hx] using (wellFounded_lt (α := I)).min_mem _ (est ⟨x, hx⟩)
  have rle {x : W} (hx : x ∈ S) {i : I} (hi : x ∈ F i) : rank x ≤ i := by
    simpa [rank, hx] using le_of_not_gt ((wellFounded_lt (α := I)).not_lt_min {i | x ∈ F i} hi)
  refine ⟨I, inferInstance, rank, fun i => ?_, fun x hx y hy z hz hop ⟨h1, h2⟩ => ?_⟩
  · refine (Cardinal.mk_le_mk_of_subset fun x hx => (show rank x = i from hx.2) ▸ rmem hx.1).trans_lt ?_
    refine (cl_small op (U i)).trans_lt (max_lt hS (Cardinal.mk_image_le.trans_lt ?_))
    simpa only [hi] using Cardinal.mk_Iic_lt i (by simp [I]) (hi ▸ hS.le)
  · exact (max_lt h1 h2).not_ge (rle hz (hop ▸ cl_closed op (fm (le_max_left _ _) (rmem hx)) (fm (le_max_right _ _) (rmem hy))))

private def Colored (G : SimpleGraph W) (S : Set W) : Prop :=
  ∃ c : W → W → ℕ, (∀ x y, c x y = c y x) ∧
    ∀ f : Fin 6 ↪ W, (∀ i, f i ∈ S) → (∀ i, G.Adj (f i) (f (i + 1))) → ∀ j, ¬∀ i, c (f i) (f (i + 1)) = j

private noncomputable def cop (G : SimpleGraph W) (x y : W) : W := by
  classical exact if h : ∃ z, G.Adj x z ∧ G.Adj y z then h.choose else x

private lemma colored_all (G : SimpleGraph W) (hG : (cycleGraph 4).Free G) (S : Set W) : Colored G S := by
  have hfin6 : ∀ k : Fin 6, k - 1 ≠ k + 1 := by decide
  classical
  have ucom {x y u v : W} (hxy : x ≠ y) (hxu : G.Adj x u) (hyu : G.Adj y u) (hxv : G.Adj x v) (hyv : G.Adj y v) : u = v := by
    by_contra huv
    let f : Fin 4 → W := ![x, u, y, v]
    have h1 := hxu.ne; have h2 := hxv.ne; have h3 := hyu.ne; have h4 := hyv.ne
    refine hG ⟨⟨⟨f, fun {i j} hij => ?_⟩, fun i j => by fin_cases i <;> fin_cases j <;> simp [f] <;> grind⟩⟩
    fin_cases i <;> fin_cases j <;> first
      | exact hxu | exact hxu.symm | exact hyu | exact hyu.symm
      | exact hxv | exact hxv.symm | exact hyv | exact hyv.symm
      | exact (by decide : ¬_) hij | contradiction
  have hop {x y z : W} (hne : x ≠ y) (hx : G.Adj x z) (hy : G.Adj y z) : cop G x y = z := by
    have h : ∃ z, G.Adj x z ∧ G.Adj y z := ⟨z, hx, hy⟩
    exact (show cop G x y = h.choose by simp [cop, h]).trans (ucom hne h.choose_spec.1 h.choose_spec.2 hx hy)
  generalize hsize : #S = k
  induction k using WellFoundedLT.induction generalizing S with
  | ind k ih =>
    subst k
    by_cases h : #S ≤ ℵ₀
    · have : Countable S := Cardinal.mk_le_aleph0_iff.mp h
      obtain ⟨label, inj⟩ := Countable.exists_injective_nat S
      let l (x : W) : ℕ := if hx : x ∈ S then label ⟨x, hx⟩ else 0
      refine ⟨fun x y => min (l x) (l y), fun _ _ => min_comm _ _, fun f hf _ j h => ?_⟩
      have disj (i k : Fin 6) (hik : i ≠ k) : l (f i) ≠ l (f k) := fun h' =>
        hik (f.injective (congrArg Subtype.val (inj (by simpa [l, hf i, hf k] using h'))))
      have h02 : min (l (f 0)) (l (f 1)) = min (l (f 2)) (l (f 3)) := (h 0).trans (h 2).symm
      have := disj 0 2 (by intro e; cases e); have := disj 0 3 (by intro e; cases e)
      have := disj 1 2 (by intro e; cases e); have := disj 1 3 (by intro e; cases e)
      omega
    obtain ⟨I, inst, r, hsm, hord⟩ := split_set (cop G) S (lt_of_not_ge h)
    let _ := inst
    choose c symm good using fun i => ih _ (hsm i) _ rfl
    have hcol : ∀ (c : I → W → W → ℕ), (∀ i x y, c i x y = c i y x) →
        (∀ i (f : Fin 6 ↪ W), (∀ k, f k ∈ S ∩ {x | r x = i}) → (∀ k, G.Adj (f k) (f (k + 1))) → ∀ j, ¬∀ k, c i (f k) (f (k + 1)) = j) →
        Colored G S := fun c symm good => by
      let d (x y : W) := if r x = r y then c (r x) x y + 1 else 0
      refine ⟨d, fun x y => by by_cases he : r x = r y <;> simp [d, he, Ne.symm, symm], fun f hf adj j hj => ?_⟩
      cases j with
      | zero =>
        have diff (i : Fin 6) : r (f i) ≠ r (f (i + 1)) := fun h => by simpa [d, h] using hj i
        obtain ⟨i, _, hmax⟩ := Finset.exists_max_image Finset.univ (fun i : Fin 6 => r (f i)) (by simp)
        have hpred : i - 1 + 1 = i := sub_add_cancel ..
        have hpre : r (f (i - 1)) < r (f i) := lt_of_le_of_ne (hmax _ (by simp)) (by simpa only [hpred] using diff (i - 1))
        have hnxt : r (f (i + 1)) < r (f i) := lt_of_le_of_ne (hmax _ (by simp)) (diff i).symm
        have hadj1 : G.Adj (f (i - 1)) (f i) := by have := adj (i - 1); rwa [hpred] at this
        have hopi : cop G (f (i - 1)) (f (i + 1)) = f i := hop (fun h => hfin6 i (f.injective h)) hadj1 (adj i).symm
        exact hord _ (hf (i - 1)) _ (hf (i + 1)) _ (hf i) hopi ⟨hpre, hnxt⟩
      | succ j =>
        have same (i : Fin 6) : r (f i) = r (f (i + 1)) :=
          Classical.byContradiction fun h => Nat.zero_ne_add_one j ((if_neg h : d (f i) (f (i + 1)) = 0).symm.trans (hj i))
        have hsame (i : Fin 6) : r (f i) = r (f 0) := by
          have h0 := same 0; have h1 := same 1; have h2 := same 2; have h3 := same 3; have h4 := same 4
          fin_cases i
          · rfl
          · exact h0.symm
          · exact h1.symm.trans h0.symm
          · exact h2.symm.trans (h1.symm.trans h0.symm)
          · exact h3.symm.trans (h2.symm.trans (h1.symm.trans h0.symm))
          · exact h4.symm.trans (h3.symm.trans (h2.symm.trans (h1.symm.trans h0.symm)))
        exact good (r (f 0)) f (fun i => ⟨hf i, hsame i⟩) adj j fun i => by
          simpa only [d, if_pos (same i), Nat.add_right_cancel_iff, hsame i] using hj i
    exact hcol c symm good

private lemma escape : type_of% @Erdos596.erdos_596.variants.C4_free_countable_escape := fun W G hG => by
  obtain ⟨c, cs, good⟩ := colored_all G hG Set.univ
  let d (j : ℕ) : SimpleGraph W :=
    { Adj := fun x y => G.Adj x y ∧ c x y = j
      symm := ⟨fun _ _ h => ⟨h.1.symm, (cs _ _).trans h.2⟩⟩
      loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩ }
  refine ⟨d, ⟨by ext x y; simp [SimpleGraph.iSup_adj, d], fun i j hij => disjoint_iff_inf_le.mpr fun _ _ h =>
    (hij (h.1.2.symm.trans h.2.2)).elim⟩, fun j ⟨f⟩ => ?_⟩
  have hedge (i : Fin 6) : (d j).Adj (f i) (f (i + 1)) :=
    f.toHom.map_adj ((by decide : ∀ i : Fin 6, (cycleGraph 6).Adj i (i + 1)) i)
  exact good f.toEmbedding (fun _ => Set.mem_univ _) (fun i => (hedge i).1) j fun i => (hedge i).2

end Escape

end OMA596

theorem OMA.solution : type_of% @Erdos596.erdos_596.variants.original_conjecture_is_false := fun h =>
  h (SimpleGraph.cycleGraph 4) (SimpleGraph.cycleGraph 6) ⟨OMA596.finite, OMA596.escape⟩
