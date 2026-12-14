import OMAStatements.S_wp_do_the_henson_graphs_have_the_finite_model_property

/-!
# The finite model property of all Henson graphs

The combinatorial input is the construction in Daniel Carter, *Finite
k-existentially complete triangle-free graphs for all k*, arXiv:2611.38718v2,
Theorem 1.2 and Section 2, https://arxiv.org/abs/2611.38718.
Carter credits the first triangle-free construction to GPT-6.2 Sol;
the clique-free generalization is his. He also reports a companion
formalization of the graph constructions at https://github.com/dcartermath/ectf.
This is an independent implementation, not a priority claim.

We include a direct finite-field induction for the additive input, a single
test plan common to all slots, the clique deletion and extension argument,
and the formula induction needed to pass from bounded extension to sentences.
-/

/-! ## Local extension and a directed simulation criterion -/

section
namespace HensonBuild

def Local {V : Type} (k n : ℕ) (G : SimpleGraph V) : Prop :=
  G.CliqueFree n ∧ ∀ A B : Finset V, A.card ≤ k → B ⊆ A →
   (∀ s ⊆ B, ¬ G.IsNClique (n - 1) s) →
     ∃ v ∉ A, ∀ a ∈ A, (G.Adj v a ↔ a ∈ B)

/-- An oriented type space of large girth and large common in-neighbourhoods. -/
structure Guide (W : Type) (k : ℕ) where
  R : W → W → Prop
  irrefl : ∀ w, ¬ R w w
  asymm : ∀ {x y}, R x y → ¬ R y x
  noTri : ∀ {x y z}, R x y → R y z → ¬ R z x
  cover : ∀ A : Finset W, A.card ≤ k → ∃ x, ∀ y ∈ A, R x y

/-- Finite extension with an edge-preserving map from the full out-neighbourhood. -/
def Simulates {V : Type} (k : ℕ) (R : V → V → Prop) : Prop :=
  ∀ A B : Finset V, A.card ≤ k → B ⊆ A →
  ∃ x ∉ A, (∀ y ∈ A, ¬ R y x) ∧ (∀ y ∈ A, R x y ↔ y ∈ B) ∧
    ∃ f : V → V, (∀ y, R x y → f y ∈ B) ∧
     ∀ y z, R x y → R x z → R y z → R (f y) (f z)

end HensonBuild
end

/-! ## A difference basis avoiding all short zero sums -/

section
open scoped BigOperators

namespace HensonBuild

private theorem sumCount {W R : Type} [Fintype W] [DecidableEq W] [Semiring R]
    (l : List W) (F : W → R) :
    (l.map F).sum = ∑ w, (l.count w : R) * F w := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.sum_cons, ih]
    have hs (w : W) :
        ((i :: l).count w : R) * F w =
          (l.count w : R) * F w + if w = i then F i else 0 := by
      by_cases h : w = i
      · subst w
        simp [add_mul]
      · simp [List.count_cons_of_ne (Ne.symm h), h]
    simp_rw [hs]
    rw [Finset.sum_add_distrib]
    simp [add_comm]

private theorem sumTrue {W R : Type} [AddMonoid R] (l : List (W × Bool)) (F : W → R) :
    (l.map (fun i => if i.2 then F i.1 else 0)).sum =
      (((l.filter Prod.snd).map Prod.fst).map F).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases a with
    | mk w b => cases b <;> simp [ih]

private theorem relationSum {R W : Type} [Ring R] (l : List (W × Bool)) (k U : W → R) :
    (l.map (fun i => 1 - k i.1 * U i.1 + if i.2 then U i.1 else 0)).sum =
      (l.length : R) - ((l.map Prod.fst).map (fun w => k w * U w)).sum +
        (((l.filter Prod.snd).map Prod.fst).map U).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rcases a with ⟨a, b⟩
    cases b <;> simp [ih] <;> abel

private noncomputable def distinct {W : Type} (l : List W) : Finset W :=
  @List.toFinset W (Classical.decEq W) l

private def valid {W : Type} [AddCommGroup W] (m j : ℕ) (f : W → W) : Prop := by
  classical
  exact ∀ l : List (W × Bool), l ≠ [] → l.length ≤ m →
    (distinct (l.map Prod.fst)).card ≤ j →
    (l.map fun i => f i.1 + if i.2 then i.1 else 0).sum ≠ 0

private theorem extend (m j p : ℕ) [Fact p.Prime] (hp : m < p)
    (W : Type) [Fintype W] [AddCommGroup W] (f : W → W) (hf : valid m j f) :
    valid m (j + 1)
      (fun z : W × ((W → ZMod p) → ZMod p) =>
        (f z.1, fun k => 1 - k z.1 * z.2 k)) := by
  classical
  intro l hne hl hcard hzero
  let U := (W → ZMod p) → ZMod p
  let old : List (W × Bool) := l.map fun i => (i.1.1, i.2)
  let S : Finset (W × U) := distinct (l.map Prod.fst)
  have hS : S.card ≤ j + 1 := hcard
  have holdcard : distinct (old.map Prod.fst) = S.image Prod.fst := by
    ext w
    simp only [old, S, distinct, List.mem_toFinset, List.map_map, Function.comp_def,
      Finset.mem_image, List.mem_map]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a.1, ⟨a, ha, rfl⟩, rfl⟩
    · rintro ⟨z, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨a, ha, rfl⟩
  by_cases hc : (S.image Prod.fst).card ≤ j
  · have hpr : (old.map fun i => f i.1 + if i.2 then i.1 else 0).sum = 0 := by
      have HH := congrArg (fun q : W × U => q.1) hzero
      change ((List.map (fun i : (W × U) × Bool =>
        (f i.1.1, fun k => (1 : ZMod p) - k i.1.1 * i.1.2 k) +
          if i.2 then i.1 else 0) l).sum).1 = 0 at HH
      have aux (v : List ((W × U) × Bool)) :
          ((v.map fun i => (f i.1.1, fun k => (1 : ZMod p) - k i.1.1 * i.1.2 k) +
            if i.2 then i.1 else 0).sum).1 =
            ((v.map fun i => (i.1.1, i.2)).map
              fun i => f i.1 + if i.2 then i.1 else 0).sum := by
        induction v with
        | nil => rfl
        | cons a v ih => rcases a with ⟨a, b⟩; cases b <;> simp_all
      rw [aux] at HH
      exact HH
    exact (hf old (by simpa [old] using hne) (by simpa [old] using hl)
      (by rw [holdcard]; exact hc)) hpr
  · have hci : Set.InjOn (@Prod.fst W U) (↑S : Set (W × U)) :=
      Finset.card_image_iff.mp (by
        have hle := Finset.card_image_le (s := S) (f := @Prod.fst W U)
        omega)
    have hfind (w : W) (hw : w ∈ S.image Prod.fst) : ∃ u : U, (w, u) ∈ S := by
      obtain ⟨⟨a,b⟩, hab, rfl⟩ := Finset.mem_image.mp hw
      exact ⟨b, hab⟩
    let u (w : W) : U := if hw : w ∈ S.image Prod.fst then
        Classical.choose (hfind w hw) else 0
    have hu (a : (W × U) × Bool) (ha : a ∈ l) : u a.1.1 = a.1.2 := by
      have hmem : a.1 ∈ S := by
        simp only [S, distinct, List.mem_toFinset, List.mem_map]
        exact ⟨a, ha, rfl⟩
      have hmem' : a.1.1 ∈ S.image Prod.fst := Finset.mem_image_of_mem _ hmem
      have hu_mem : (a.1.1, u a.1.1) ∈ S := by
        simpa only [u, dif_pos hmem'] using Classical.choose_spec (hfind _ hmem')
      exact congrArg Prod.snd (hci hu_mem hmem rfl)
    let N (w : W) := (old.map Prod.fst).count w
    let T (w : W) := ((old.filter Prod.snd).map Prod.fst).count w
    let k (w : W) : ZMod p := (T w : ZMod p) / (N w : ZMod p)
    have hk (w : W) : (N w : ZMod p) * k w = (T w : ZMod p) := by
      by_cases h : w ∈ old.map Prod.fst
      · have hpos : 0 < N w := List.count_pos_iff.mpr h
        have hlt : N w < p := List.count_le_length.trans_lt
          (by simpa [old] using hl.trans_lt hp)
        have hn : (N w : ZMod p) ≠ 0 := fun hz =>
          (not_le_of_gt hlt) (Nat.le_of_dvd hpos ((ZMod.natCast_eq_zero_iff _ _).mp hz))
        dsimp [k]
        rw [mul_comm (N w : ZMod p), div_mul_cancel₀ _ hn]
      · have h0 : N w = 0 := List.count_eq_zero.mpr h
        have h1 : T w = 0 := List.count_eq_zero.mpr (fun ht => h <| by
          obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ht
          exact List.mem_map.mpr ⟨a, List.mem_of_mem_filter ha, rfl⟩)
        simp [h0, h1, k]
    have hpr : (old.map (fun i =>
        1 - k i.1 * u i.1 k + if i.2 then u i.1 k else 0)).sum = 0 := by
      have HH := congrArg (fun z : W × U => z.2 k) hzero
      have aux (v : List ((W × U) × Bool)) :
          ((v.map fun i => (f i.1.1, fun k => (1 : ZMod p) - k i.1.1 * i.1.2 k) +
            if i.2 then i.1 else 0).sum).2 k =
            (v.map fun i => 1 - k i.1.1 * i.1.2 k + if i.2 then i.1.2 k else 0).sum := by
        induction v with
        | nil => rfl
        | cons a v ih => rcases a with ⟨a, b⟩; cases b <;> simp_all
      rw [aux] at HH
      dsimp only [old]
      rw [List.map_map]
      have HH0 : (0 : W × U).2 k = 0 := rfl
      rw [HH0] at HH
      convert HH using 1
      congr 1
      apply List.map_congr_left
      intro a ha
      simp [hu a ha]
    rw [relationSum old k (fun w => u w k), sumCount, sumCount] at hpr
    have hh : (∑ w : W, (N w : ZMod p) * (k w * u w k)) =
        ∑ w : W, (T w : ZMod p) * u w k := by
      apply Finset.sum_congr rfl
      intro w _
      rw [← mul_assoc, hk]
    change (old.length : ZMod p) - (∑ w : W, (N w : ZMod p) * (k w * u w k)) +
      (∑ w : W, (T w : ZMod p) * u w k) = 0 at hpr
    rw [hh, sub_add_cancel] at hpr
    have hp0 : 0 < old.length := by simpa [old] using List.length_pos_iff.mpr hne
    exact (not_le_of_gt (show old.length < p by simpa [old] using hl.trans_lt hp))
      (Nat.le_of_dvd hp0 ((ZMod.natCast_eq_zero_iff _ _).mp hpr))

private theorem graded (m : ℕ) : ∀ j : ℕ,
    ∃ (W : Type) (F : Fintype W) (G : AddCommGroup W) (f : W → W),
      letI := F
      letI := G
      valid m j f := by
  intro j
  induction j with
  | zero =>
    refine ⟨ZMod 1, inferInstance, inferInstance, id, ?_⟩
    classical
    intro l hne hl hc
    have hnil : distinct (l.map Prod.fst) = ∅ :=
      Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hc)
    cases l with
    | nil => exact False.elim (hne rfl)
    | cons a l =>
      have hmem : a.1 ∈ distinct ((a :: l).map Prod.fst) := by simp [distinct]
      rw [hnil] at hmem
      exact False.elim (Finset.notMem_empty _ hmem)
  | succ j ih =>
    obtain ⟨W, F, G, f, hf⟩ := ih
    letI := F
    letI := G
    obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (m + 1)
    classical
    letI : Fact p.Prime := ⟨hprime⟩
    refine ⟨W × ((W → ZMod p) → ZMod p), inferInstance, inferInstance,
      (fun z => (f z.1, fun k => 1 - k z.1 * z.2 k)), ?_⟩
    exact extend m j p (by omega) W f hf

theorem mkSet (m : ℕ) :
    ∃ (W : Type) (_ : Finite W) (G : AddCommGroup W) (f : W → W),
      letI := G
      ∀ l : List (W × Bool), l ≠ [] → l.length ≤ m →
        (l.map fun i => f i.1 + if i.2 then i.1 else 0).sum ≠ 0 := by
  obtain ⟨W, F, G, f, hf⟩ := graded m m
  letI := F
  letI := G
  refine ⟨W, inferInstance, G, f, ?_⟩
  classical
  intro l hne hl
  apply hf l hne hl
  have hh : (distinct (l.map Prod.fst)).card ≤ l.length := by
    simpa [distinct] using (List.toFinset_card_le (l.map Prod.fst))
  exact hh.trans hl

end HensonBuild
end

/-! ## Orienting the types -/

section
namespace HensonBuild

theorem guideOfSet {W : Type} [AddCommGroup W] (k : ℕ) (f : W → W)
    (hf : ∀ l : List (W × Bool), l ≠ [] → l.length ≤ 3 * k →
      (l.map fun i => f i.1 + if i.2 then i.1 else 0).sum ≠ 0) :
    Nonempty (Guide W k) := by
  classical
  let d : W × Bool → W := fun i => f i.1 + if i.2 then i.1 else 0
  let R : W → W → Prop := fun x y =>
    ∃ l : List (W × Bool), l ≠ [] ∧ l.length ≤ k ∧ (l.map d).sum = x - y
  have hnz (l : List (W × Bool)) (hl : l ≠ []) (hk : l.length ≤ 3 * k) :
      (l.map d).sum ≠ 0 := hf l hl hk
  have hcover (A : Finset W) : ∃ x : W, ∀ y ∈ A,
      ∃ l : List (W × Bool), l ≠ [] ∧ l.length ≤ A.card ∧ (l.map d).sum = x - y := by
    induction A using Finset.induction_on with
    | empty =>
      exact ⟨0, by simp⟩
    | @insert u A hu ih =>
      obtain ⟨t, ht⟩ := ih
      let v : W := u - t
      refine ⟨u + f v, ?_⟩
      intro y hy
      rw [Finset.mem_insert] at hy
      rcases hy with rfl | hy
      · refine ⟨[(v, false)], by simp, ?_, ?_⟩
        · simp [Finset.card_insert_of_notMem hu]
        · simp [d]
      · obtain ⟨l, hl, hk, hs⟩ := ht y hy
        refine ⟨l ++ [(v, true)], by simp, ?_, ?_⟩
        · simpa [Finset.card_insert_of_notMem hu] using Nat.succ_le_succ hk
        · simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil,
            List.sum_cons, List.sum_nil, add_zero, hs, d, ↓reduceIte]
          dsimp [v]
          abel
  refine ⟨{ R := R, irrefl := ?_, asymm := ?_, noTri := ?_, cover := ?_ }⟩
  · intro x hx
    obtain ⟨l, hl, hk, hs⟩ := hx
    apply hnz l hl (by omega)
    simpa using hs
  · intro x y hxy hyx
    obtain ⟨l, hl, hlk, hls⟩ := hxy
    obtain ⟨m, hm, hmk, hms⟩ := hyx
    have hlen : (l ++ m).length ≤ 3 * k := by simp only [List.length_append]; omega
    apply hnz (l ++ m) (by simp [hl]) hlen
    simp only [List.map_append, List.sum_append, hls, hms]
    abel
  · intro x y z hxy hyz hzx
    obtain ⟨l, hl, hlk, hls⟩ := hxy
    obtain ⟨m, hm, hmk, hms⟩ := hyz
    obtain ⟨r, hr, hrk, hrs⟩ := hzx
    have hlen : (l ++ m ++ r).length ≤ 3 * k := by simp only [List.length_append]; omega
    apply hnz (l ++ m ++ r) (by simp [hl]) hlen
    simp only [List.map_append, List.sum_append, hls, hms, hrs]
    abel
  · intro A hA
    obtain ⟨x, hx⟩ := hcover A
    refine ⟨x, ?_⟩
    intro y hy
    obtain ⟨l, hl, hlen, hs⟩ := hx y hy
    exact ⟨l, hl, hlen.trans hA, hs⟩

end HensonBuild
end

/-! ## Listing finite samples and choosing a fresh color -/

section
namespace HensonBuild

theorem listCover {V : Type} [Nonempty V] {k : ℕ} (A : Finset V) (hA : A.card ≤ k) :
    ∃ f : Fin k → V, ∀ v ∈ A, ∃ i, f i = v := by
  classical
  let e := A.equivFin
  let f : Fin k → V := fun i =>
    if h : i.val < A.card then (e.symm ⟨i.val, h⟩ : A).val
    else Classical.choice ‹Nonempty V›
  refine ⟨f, ?_⟩
  intro v hv
  let b := e ⟨v, hv⟩
  refine ⟨⟨b.val, lt_of_lt_of_le b.isLt hA⟩, ?_⟩
  change (if h : b.val < A.card then (e.symm ⟨b.val, h⟩ : A).val
    else Classical.choice ‹Nonempty V›) = v
  rw [dif_pos b.isLt]
  exact congrArg Subtype.val (e.symm_apply_apply ⟨v, hv⟩)

theorem newHue {V : Type} {k : ℕ} (A : Finset V) (hA : A.card ≤ k)
    (c : V → Fin (k * k + k + 1)) (ask : V → Fin k → Option (Fin (k * k + k + 1))) :
    ∃ i : Fin (k * k + k + 1), (∀ v ∈ A, i ≠ c v) ∧
      ∀ v ∈ A, ∀ j : Fin k, ask v j ≠ some i := by
  classical
  let f : V × Fin (k+1) → Fin (k*k+k+1) :=
    fun p => if h : p.2.val < k then (ask p.1 ⟨p.2.val,h⟩).getD (c p.1) else c p.1
  let S := (A ×ˢ (Finset.univ : Finset (Fin (k+1)))).image f
  have hs : S.card ≤ k*k+k := by
    calc
      S.card ≤ (A ×ˢ (Finset.univ : Finset (Fin (k+1)))).card := Finset.card_image_le
      _ = A.card * (k+1) := by simp
      _ ≤ k * (k+1) := Nat.mul_le_mul_right (k+1) hA
      _ = k*k+k := by rw [Nat.mul_add, Nat.mul_one]
  obtain ⟨i, hi⟩ : ∃ i : Fin (k*k+k+1), i ∉ S := by
    by_contra! hn
    have he : S = Finset.univ := Finset.eq_univ_of_forall hn
    simpa [he] using hs
  refine ⟨i, ?_, ?_⟩
  · intro v hv he
    apply hi
    refine Finset.mem_image.mpr ⟨(v, ⟨k, Nat.lt_succ_self k⟩), by simp [hv], ?_⟩
    simp [f, he]
  · intro v hv j he
    apply hi
    refine Finset.mem_image.mpr ⟨(v, ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩), by simp [hv], ?_⟩
    simpa [f, j.isLt] using congrArg (fun o => Option.getD o (c v)) he

end HensonBuild
end

/-! ## Testing records with a common finite query plan -/

section
namespace HensonBuild
namespace Ribbon

abbrev Hue (k : ℕ) := Fin (k * k + k + 1)

/-- One shared test plan is used by all slots, including one potential
    counterexample for each ordered pair of sampled records and slot. -/
abbrev Test (k : ℕ) :=
  Bool ⊕ Fin k ⊕ (Fin k × Fin k) ⊕ (Fin k × Fin k × Fin k × Fin 3)

abbrev Loc (k : ℕ) :=
  Bool ⊕ Fin k ⊕ (Fin k × Test k × Bool)

abbrev Val (W : Type) (k : ℕ) :=
  W ⊕ Option (Hue k) ⊕ Loc k

structure Tape (W : Type) (k : ℕ) where
  tag : W
  hue : Hue k
  wish : Fin k → Option (Hue k)
  data : Fin k → Test k → Loc k × Val W k

variable {W : Type} {k : ℕ}

private theorem tapeEq {a b : Tape W k} (h1 : a.tag = b.tag) (h2 : a.hue = b.hue)
    (h3 : a.wish = b.wish) (h4 : a.data = b.data) : a = b := by
  cases a
  cases b
  simp_all

def read (v : Tape W k) : Loc k → Val W k
  | .inl false => .inl v.tag
  | .inl true => .inr (.inl (some v.hue))
  | .inr (.inl s) => .inr (.inl (v.wish s))
  | .inr (.inr (s, r, false)) => .inr (.inr (v.data s r).1)
  | .inr (.inr (s, r, true)) => (v.data s r).2

private theorem sameCell {a v : Tape W k} {s : Fin k} {r : Test k}
    (h0 : read v (.inr (.inr (s,r,false))) = read a (.inr (.inr (s,r,false))))
    (h1 : read v (.inr (.inr (s,r,true))) = read a (.inr (.inr (s,r,true)))) :
    v.data s r = a.data s r := by
  exact Prod.ext (Sum.inr.inj (Sum.inr.inj h0)) h1

theorem read_inj : Function.Injective (read (W := W) (k := k)) := by
  intro a b h
  refine tapeEq (Sum.inl.inj (congrFun h (.inl false)))
    (Option.some.inj (Sum.inl.inj (Sum.inr.inj (congrFun h (.inl true))))) ?_ ?_
  · exact funext fun s => Sum.inl.inj (Sum.inr.inj (congrFun h (.inr (.inl s))))
  · exact funext fun s => funext fun r => sameCell (congrFun h _) (congrFun h _)

instance [Finite W] : Finite (Tape W k) :=
  Finite.of_injective read read_inj

instance [Nonempty W] : Nonempty (Tape W k) := by
  obtain ⟨w⟩ := ‹Nonempty W›
  exact ⟨⟨w, ⟨0, Nat.zero_lt_succ _⟩, fun _ => none,
    fun _ _ => (.inl false, .inl w)⟩⟩

def Arrow (D : Guide W k) (u v : Tape W k) : Prop :=
  D.R u.tag v.tag ∧ ∃ s, u.wish s = some v.hue ∧
    ∀ r, read v (u.data s r).1 = (u.data s r).2

def Matches (L : Test k → Loc k) (v a : Tape W k) : Prop :=
  ∀ r, read v (L r) = read a (L r)

/-- Finite information is enough to preserve every required non-edge.
The same test plan can also distinguish all members of the sample. -/
theorem plan (D : Guide W k) (p : Fin k → Tape W k) :
    ∃ L : Test k → Loc k,
      (∀ i j, Matches L (p i) (p j) → p i = p j) ∧
      ∀ i j v w, Matches L v (p i) → Matches L w (p j) →
        Arrow D v w → Arrow D (p i) (p j) := by
  classical
  have dif (i j : Fin k) :
      ∃ l, read (p i) l = read (p j) l → p i = p j := by
    by_cases h : p i = p j
    · exact ⟨.inl false, fun _ => h⟩
    have ne : read (p i) ≠ read (p j) := fun e => h (read_inj e)
    obtain ⟨l, hl⟩ := Function.ne_iff.mp ne
    exact ⟨l, fun e => (hl e).elim⟩
  choose sep hsep using dif
  have bad (i j s : Fin k) :
      ∃ r, (read (p j) ((p i).data s r).1 = ((p i).data s r).2) →
       ∀ r', read (p j) ((p i).data s r').1 = ((p i).data s r').2 := by
    by_cases h : ∀ r, read (p j) ((p i).data s r).1 = ((p i).data s r).2
    · exact ⟨.inl false, fun _ => h⟩
    obtain ⟨r, hr⟩ := not_forall.mp h
    exact ⟨r, fun e => (hr e).elim⟩
  choose check hcheck using bad
  let L : Test k → Loc k
    | .inl b => .inl b
    | .inr (.inl s) => .inr (.inl s)
    | .inr (.inr (.inl (i,j))) => sep i j
    | .inr (.inr (.inr (i,j,s,c))) =>
        if c = 0 then .inr (.inr (s,check i j s,false))
        else if c = 1 then .inr (.inr (s,check i j s,true))
        else ((p i).data s (check i j s)).1
  refine ⟨L, fun i j h => hsep i j (h (.inr (.inr (.inl (i,j))))), ?_⟩
  rintro i j v w hv hw ⟨hD, s, hs, hread⟩
  have vt : v.tag = (p i).tag := Sum.inl.inj (hv (.inl false))
  have wt : w.tag = (p j).tag := Sum.inl.inj (hw (.inl false))
  have wh : w.hue = (p j).hue :=
    Option.some.inj (Sum.inl.inj (Sum.inr.inj (hw (.inl true))))
  have vs : v.wish s = (p i).wish s :=
    Sum.inl.inj (Sum.inr.inj (hv (.inr (.inl s))))
  refine ⟨vt ▸ wt ▸ hD, s, vs.symm.trans (hs.trans (congrArg some wh)), hcheck i j s ?_⟩
  have he : v.data s (check i j s) = (p i).data s (check i j s) :=
    sameCell (hv (.inr (.inr (.inr (i,j,s,0))))) (hv (.inr (.inr (.inr (i,j,s,1)))))
  have hh : read w ((p i).data s (check i j s)).1 =
      read (p j) ((p i).data s (check i j s)).1 :=
    hw (.inr (.inr (.inr (i,j,s,2))))
  rw [← hh, ← he]
  exact hread _

end Ribbon
end HensonBuild
end

/-! ## Deleting sources and preserving extensions -/

section
namespace HensonBuild
open SimpleGraph

private def undirected {V : Type} (R : V → V → Prop) (hi : ∀ x, ¬ R x x) :
    SimpleGraph V where
  Adj x y := R x y ∨ R y x
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun x h => h.elim (hi x) (hi x)⟩

private theorem cliqueSource {V : Type} (R : V → V → Prop)
    (hi : ∀ x, ¬ R x x) (h3 : ∀ {x y z}, R x y → R y z → ¬ R z x)
    (s : Finset V) (hne : s.Nonempty) (hc : (undirected R hi).IsClique s) :
    ∃ x ∈ s, ∀ y ∈ s, x ≠ y → R x y := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hne).elim
  | @insert v s hv ih =>
    by_cases hs : s.Nonempty
    · have hc' : (undirected R hi).IsClique s :=
        fun x hx y hy hxy => hc (Finset.mem_insert_of_mem hx) (Finset.mem_insert_of_mem hy) hxy
      obtain ⟨x, hx, hsource⟩ := ih hs hc'
      have hxv : x ≠ v := fun e => hv (e ▸ hx)
      have hor : R x v ∨ R v x :=
        hc (Finset.mem_insert_of_mem hx) (Finset.mem_insert_self _ _) hxv
      rcases hor with hxvR | hvxR
      · refine ⟨x, Finset.mem_insert_of_mem hx, ?_⟩
        intro y hy hxy
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact hxvR
        · exact hsource y hy hxy
      · refine ⟨v, Finset.mem_insert_self _ _, ?_⟩
        intro y hy hvy
        have hys : y ∈ s := (Finset.mem_insert.mp hy).resolve_left (Ne.symm hvy)
        by_cases hxy : x = y
        · exact hxy ▸ hvxR
        · have hor' : R v y ∨ R y v :=
            hc (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hys) hvy
          exact hor'.resolve_right (h3 hvxR (hsource y hys hxy))
    · refine ⟨v, Finset.mem_insert_self _ _, ?_⟩
      intro y hy hvy
      exact (hs ⟨y, (Finset.mem_insert.mp hy).resolve_left (Ne.symm hvy)⟩).elim

private theorem imageClique {V W : Type} [DecidableEq W] {G : SimpleGraph V}
    {H : SimpleGraph W} {s : Finset V} {j : ℕ} (hc : G.IsNClique j s)
    (f : V → W) (hf : ∀ x ∈ s, ∀ y ∈ s, G.Adj x y → H.Adj (f x) (f y)) :
    H.IsNClique j (s.image f) := by
  refine ⟨?_, (Finset.card_image_of_injOn ?_).trans hc.card_eq⟩
  · intro x hx y hy hxy
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hy
    exact hf x' hx' y' hy' (hc.isClique hx' hy' (fun e => hxy (congrArg f e)))
  · intro x hx y hy he
    by_contra hxy
    have ha := hf x hx y hy (hc.isClique hx hy hxy)
    rw [he] at ha
    exact H.loopless.irrefl _ ha

theorem survive {V : Type} [Finite V] {k n : ℕ} (hn : 3 ≤ n)
    (R : V → V → Prop) (hi : ∀ x, ¬ R x x) (_h2 : ∀ {x y}, R x y → ¬ R y x)
    (h3 : ∀ {x y z}, R x y → R y z → ¬ R z x) (hs : Simulates k R) :
    ∃ (M : Type) (_ : Fintype M) (_ : Nonempty M) (H : SimpleGraph M), Local k n H := by
  classical
  let U := undirected R hi
  let Good : V → Prop := fun x =>
    ∀ s : Finset V, (∀ y ∈ s, R x y) → ¬ U.IsNClique (n - 1) s
  let M := {x : V // Good x}
  let H : SimpleGraph M := U.comap Subtype.val
  let fM : Fintype M := Fintype.ofFinite M
  have hfAdj (x : V) (s : Finset V) (f : V → V)
      (hout : ∀ y ∈ s, R x y)
      (hf : ∀ y z, R x y → R x z → R y z → R (f y) (f z)) :
      ∀ y ∈ s, ∀ z ∈ s, U.Adj y z → U.Adj (f y) (f z) := by
    intro y hy z hz hor
    exact hor.elim (fun h => Or.inl (hf y z (hout y hy) (hout z hz) h))
      (fun h => Or.inr (hf z y (hout z hz) (hout y hy) h))
  obtain ⟨x0, _, _, _, f0, hf0, he0⟩ := hs ∅ ∅ (by simp) (by simp)
  have gx0 : Good x0 := by
    intro s hout hcl
    have hn0 : s.Nonempty := Finset.card_pos.mp (hcl.card_eq.symm ▸ (by omega : 0 < n - 1))
    obtain ⟨y, hy⟩ := hn0
    exact Finset.notMem_empty _ (hf0 y (hout y hy))
  let m0 : M := ⟨x0, gx0⟩
  refine ⟨M, fM, ⟨m0⟩, H, ?_, ?_⟩
  · intro t ht
    have htv : U.IsNClique n (t.image Subtype.val) :=
      imageClique ht Subtype.val (fun _ _ _ _ ha => ha)
    have hne : (t.image Subtype.val).Nonempty :=
      Finset.card_pos.mp (htv.card_eq.symm ▸ (by omega : 0 < n))
    obtain ⟨x, hx, hsource⟩ := cliqueSource R hi h3 _ hne htv.isClique
    obtain ⟨x', _, rfl⟩ := Finset.mem_image.mp hx
    have hout : ∀ y ∈ (t.image Subtype.val).erase x'.val, R x'.val y := by
      intro y hy
      exact hsource y (Finset.mem_of_mem_erase hy) (Ne.symm (Finset.ne_of_mem_erase hy))
    apply x'.property _ hout
    refine ⟨?_, ?_⟩
    · exact htv.isClique.subset (by intro y hy; exact Finset.mem_of_mem_erase hy)
    · rw [Finset.card_erase_of_mem hx, htv.card_eq]
  · intro A B hcard hB hcl
    let A' := A.image Subtype.val
    let B' := B.image Subtype.val
    have hcA' : A'.card ≤ k := Finset.card_image_le.trans hcard
    have hB' : B' ⊆ A' := Finset.image_subset_image hB
    obtain ⟨x, hx, hnback, hforw, f, hmapB, hf⟩ := hs A' B' hcA' hB'
    have gx : Good x := by
      intro s hout hs'
      let f' : V → M := fun y => if h : Good (f y) then ⟨f y,h⟩ else m0
      have memB (y : V) (hy : y ∈ s) : ∃ b ∈ B, b.val = f y :=
        Finset.mem_image.mp (hmapB y (hout y hy))
      have eqF (y : V) (hy : y ∈ s) : (f' y).val = f y := by
        obtain ⟨b, _, hb⟩ := memB y hy
        have hg : Good (f y) := hb ▸ b.property
        simp [f', hg]
      have him : s.image f' ⊆ B := by
        intro b hb
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
        obtain ⟨b, hb, heq⟩ := memB y hy
        have he : f' y = b := Subtype.ext ((eqF y hy).trans heq.symm)
        exact he.symm ▸ hb
      apply hcl _ him
      apply imageClique hs'
      intro y hy z hz ha
      change U.Adj (f' y).val (f' z).val
      rw [eqF y hy, eqF z hz]
      exact hfAdj x s f hout hf y hy z hz ha
    refine ⟨⟨x, gx⟩, fun hxa => hx (Finset.mem_image_of_mem Subtype.val hxa), ?_⟩
    intro y hy
    have hy' : y.val ∈ A' := Finset.mem_image_of_mem _ hy
    change (R x y.val ∨ R y.val x) ↔ y ∈ B
    rw [or_iff_left (hnback y.val hy'), hforw y.val hy']
    constructor
    · intro h
      obtain ⟨b, hb, heq⟩ := Finset.mem_image.mp h
      exact (Subtype.ext heq) ▸ hb
    · exact Finset.mem_image_of_mem _

end HensonBuild
end

/-! ## Finite graphs with bounded extension -/

section
namespace HensonBuild
namespace Ribbon

theorem simulate {W : Type} [Nonempty W] {k : ℕ} (D : Guide W k) :
    Simulates k (Arrow D) := by
  classical
  intro A B hA hBA
  obtain ⟨p, hp⟩ := listCover A hA
  obtain ⟨L, hsep, harrow⟩ := plan D p
  obtain ⟨c, hc, ha⟩ := newHue A hA Tape.hue Tape.wish
  obtain ⟨t, ht⟩ := D.cover (A.image Tape.tag) (Finset.card_image_le.trans hA)
  let ask (i : Fin k) := if p i ∈ B then some (p i).hue else none
  let x : Tape W k := ⟨t, c, ask, fun i j => (L j, read (p i) (L j))⟩
  have out (y : Tape W k) (hy : Arrow D x y) : ∃ i, p i ∈ B ∧ Matches L y (p i) := by
    obtain ⟨-, i, hi, h⟩ := hy
    refine ⟨i, ?_, h⟩
    by_contra hn
    change ask i = some y.hue at hi
    simp [ask, hn] at hi
  refine ⟨x, fun hx => hc x hx rfl, ?_, ?_, ?_⟩
  · rintro y hy ⟨-, i, hi, -⟩
    exact ha y hy i hi
  · intro y hy
    obtain ⟨i, rfl⟩ := hp y hy
    constructor
    · intro hx
      obtain ⟨j, hj, hm⟩ := out _ hx
      rwa [hsep i j hm]
    · intro hb
      exact ⟨ht _ (Finset.mem_image_of_mem _ hy), i,
        (if_pos hb : ask i = some (p i).hue), fun _ => rfl⟩
  · let g (y : Tape W k) : Tape W k :=
      if h : Arrow D x y then p (out y h).choose else x
    have lifted (y : Tape W k) (hy : Arrow D x y) :
        g y ∈ B ∧ ∃ i, g y = p i ∧ Matches L y (p i) := by
      simp only [g, dif_pos hy]
      exact ⟨(out y hy).choose_spec.1, _, rfl, (out y hy).choose_spec.2⟩
    refine ⟨g, fun y hy => (lifted y hy).1, ?_⟩
    intro y z hy hz he
    obtain ⟨i, hi, hm⟩ := (lifted y hy).2
    obtain ⟨j, hj, hn⟩ := (lifted z hz).2
    rw [hi, hj]
    exact harrow i j y z hm hn he

end Ribbon

theorem approximants (n : ℕ) (hn : 3 ≤ n) (k : ℕ) :
    ∃ (M : Type) (_ : Fintype M) (_ : Nonempty M) (H : SimpleGraph M),
      Local k n H := by
  obtain ⟨W, hw, gw, f, hf⟩ := mkSet (3 * k)
  let _ : Finite W := hw
  let _ : AddCommGroup W := gw
  obtain ⟨D⟩ := guideOfSet k f hf
  exact survive hn (Ribbon.Arrow D) (fun x h => D.irrefl x.tag h.1)
    (fun h' h'' => D.asymm h'.1 h''.1)
    (fun a b c => D.noTri a.1 b.1 c.1) (Ribbon.simulate D)

end HensonBuild
end

/-! ## Back and forth for arbitrary formulas of bounded rank -/

section
open FirstOrder
namespace HensonBuild
open scoped Classical

private def Partial {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W)
    {b : ℕ} (p : Fin b → V) (q : Fin b → W) : Prop :=
  (∀ i j, p i = p j ↔ q i = q j) ∧ (∀ i j, G.Adj (p i) (p j) ↔ H.Adj (q i) (q j))

private theorem partial_symm {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    {b : ℕ} {p : Fin b → V} {q : Fin b → W} (h : Partial G H p q) :
    Partial H G q p := ⟨fun i j => (h.1 i j).symm, fun i j => (h.2 i j).symm⟩

private theorem partial_snoc {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    {b : ℕ} {p : Fin b → V} {q : Fin b → W} {x : V} {y : W}
    (h : Partial G H p q)
    (he : ∀ i, x = p i ↔ y = q i)
    (ha : ∀ i, G.Adj x (p i) ↔ H.Adj y (q i)) :
    Partial G H (Fin.snoc p x) (Fin.snoc q y) := by
  refine ⟨?_, ?_⟩
  · intro i j
    refine Fin.lastCases ?_ (fun i => ?_) i
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · simp
      · simpa only [Fin.snoc_last, Fin.snoc_castSucc] using he j
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · simpa only [Fin.snoc_last, Fin.snoc_castSucc, eq_comm] using he i
      · simpa only [Fin.snoc_castSucc] using h.1 i j
  · intro i j
    refine Fin.lastCases ?_ (fun i => ?_) i
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · simp
      · simpa only [Fin.snoc_last, Fin.snoc_castSucc] using ha j
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · have hh := (G.adj_comm (u := p i) (v := x)).trans
            ((ha i).trans (H.adj_comm (u := y) (v := q i)))
        simpa only [Fin.snoc_last, Fin.snoc_castSucc] using hh
      · simpa only [Fin.snoc_castSucc] using h.2 i j

private theorem partial_extend {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    {k n b : ℕ} (hn : 3 ≤ n) (hb : b ≤ k) (hg : Local k n G) (hh : Local k n H)
    {p : Fin b → V} {q : Fin b → W} (h : Partial G H p q) (x : V) :
    ∃ y : W, Partial G H (Fin.snoc p x) (Fin.snoc q y) := by
  classical
  by_cases hx : ∃ i, p i = x
  · obtain ⟨i, rfl⟩ := hx
    exact ⟨q i, partial_snoc h (h.1 i) (h.2 i)⟩
  let A : Finset W := Finset.univ.image q
  let B : Finset W := (Finset.univ.filter (fun i => G.Adj x (p i))).image q
  have hA : A.card ≤ k := by
    have hc : A.card ≤ b := by
      dsimp [A]
      exact (Finset.card_image_le (s := Finset.univ)).trans (by simp)
    omega
  have hBA : B ⊆ A := Finset.image_subset_image (Finset.filter_subset _ _)
  have hB (i : Fin b) : q i ∈ B ↔ G.Adj x (p i) := by
    constructor
    · intro hi
      obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp hi
      have hpji := (h.1 j i).mpr hji
      simpa only [hpji] using (Finset.mem_filter.mp hj).2
    · intro hi
      exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩
  have hc : ∀ C ⊆ B, ¬ H.IsNClique (n-1) C := by
    intro C hC hc
    have hr (y : W) (hy : y ∈ C) : ∃ i, q i = y := by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (hC hy)
      exact ⟨i, hi⟩
    let j (y : W) : V := if he : ∃ i, q i = y then p (Classical.choose he) else x
    have hj (y : W) (hy : y ∈ C) :
        j y = p (Classical.choose (hr y hy)) := by simp only [j, dif_pos (hr y hy)]
    have hi (y : W) (hy : y ∈ C) :
        q (Classical.choose (hr y hy)) = y := Classical.choose_spec (hr y hy)
    have hinj : Set.InjOn j (↑C : Set W) := by
      intro u hu v hv he
      change u ∈ C at hu
      change v ∈ C at hv
      rw [hj u hu, hj v hv] at he
      simpa only [hi u hu, hi v hv] using (h.1 _ _).mp he
    have hd : G.IsNClique (n-1) (C.image j) := by
      refine ⟨?_, ?_⟩
      · intro u hu v hv hne
        obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hu
        obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp hv
        have hne' : u' ≠ v' := fun he => hne (congrArg j he)
        have hadj : H.Adj u' v' := hc.1 hu' hv' hne'
        rw [hj u' hu', hj v' hv']
        exact (h.2 _ _).mpr (by simpa only [hi u' hu', hi v' hv'])
      · rw [Finset.card_image_of_injOn hinj, hc.2]
    have hadj : ∀ v ∈ C.image j, G.Adj x v := by
      intro v hv
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
      rw [hj u hu, ← hB, hi u hu]
      exact hC hu
    have hxC : G.IsNClique n (insert x (C.image j)) := by
      have ht := hd.insert hadj
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ n)] at ht
    exact hg.1 _ hxC
  obtain ⟨y, hy, hya⟩ := hh.2 A B hA hBA hc
  refine ⟨y, partial_snoc h ?_ ?_⟩
  · intro i
    have hn₁ : x ≠ p i := fun he => hx ⟨i, he.symm⟩
    have hn₂ : y ≠ q i := fun he => hy (he ▸ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩ : q i ∈ A))
    simp [hn₁, hn₂]
  · intro i
    exact (hB i).symm.trans (hya (q i) (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)).symm

private def qr : {b : ℕ} → Language.graph.BoundedFormula Empty b → ℕ
  | _, .falsum => 0
  | _, .equal _ _ => 0
  | _, .rel _ _ => 0
  | _, .imp f g => max (qr f) (qr g)
  | _, .all f => qr f + 1

private def termIndex {b : ℕ} : Language.graph.Term (Empty ⊕ Fin b) → Fin b
  | .var (.inr i) => i
  | .var (.inl e) => e.elim
  | .func f _ => f.elim

private theorem realize_index {V : Type} (G : SimpleGraph V) {b : ℕ}
    (p : Fin b → V) (t : Language.graph.Term (Empty ⊕ Fin b)) :
    letI := G.structure
    t.realize (Sum.elim (fun e : Empty => e.elim) p) = p (termIndex t) := by
  cases t with
  | var i =>
    cases i with
    | inl e => exact e.elim
    | inr i => rfl
  | func f _ => exact f.elim

private theorem realize_partial {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W)
    {k n : ℕ} (hn : 3 ≤ n) (hg : Local k n G) (hh : Local k n H)
    {b : ℕ} (φ : Language.graph.BoundedFormula Empty b) :
    b + qr φ ≤ k → ∀ (p : Fin b → V) (q : Fin b → W), Partial G H p q →
      ((letI := G.structure; φ.Realize (fun e : Empty => e.elim) p) ↔
       (letI := H.structure; φ.Realize (fun e : Empty => e.elim) q)) := by
  induction φ with
  | falsum => intros; exact Iff.rfl
  | equal t u =>
    intro _ p q h
    simpa only [Language.BoundedFormula.Realize, realize_index] using h.1 (termIndex t) (termIndex u)
  | rel R ts =>
    intro _ p q h
    cases R
    letI := G.structure
    letI := H.structure
    change (G.Adj ((ts 0).realize (Sum.elim (fun e : Empty => e.elim) p))
        ((ts 1).realize (Sum.elim (fun e : Empty => e.elim) p))) ↔
      H.Adj ((ts 0).realize (Sum.elim (fun e : Empty => e.elim) q))
        ((ts 1).realize (Sum.elim (fun e : Empty => e.elim) q))
    simpa only [realize_index] using h.2 (termIndex (ts 0)) (termIndex (ts 1))
  | imp f g ihf ihg =>
    intro hbound p q h
    simp only [qr] at hbound
    have hf := ihf (by omega) p q h
    have hg' := ihg (by omega) p q h
    exact imp_congr hf hg'
  | @all b f ih =>
    intro hbound p q h
    simp only [qr] at hbound
    have hb : b ≤ k := by omega
    have hbf : (b+1) + qr f ≤ k := by omega
    constructor
    · intro hall y
      obtain ⟨x, hx⟩ := partial_extend hn hb hh hg (partial_symm h) y
      exact (ih hbf _ _ (partial_symm hx)).mp (hall x)
    · intro hall x
      obtain ⟨y, hy⟩ := partial_extend hn hb hg hh h x
      exact (ih hbf _ _ hy).mpr (hall y)

theorem transfer (n : ℕ) (hn : 3 ≤ n)
    (ex : ∀ k : ℕ, ∃ (M : Type) (_ : Fintype M) (_ : Nonempty M) (H : SimpleGraph M),
      Local k n H)
    (V : Type) (G : SimpleGraph V) (hg : ∀ k : ℕ, Local k n G)
    (φ : Language.graph.Sentence) (hφ : letI := G.structure; V ⊨ φ) :
    ∃ (M : Type) (_ : Fintype M) (_ : Nonempty M) (H : SimpleGraph M),
      letI := H.structure; M ⊨ φ := by
  obtain ⟨M, hM, hMne, H, hH⟩ := ex (qr φ)
  letI := hM
  letI := hMne
  refine ⟨M, hM, hMne, H, ?_⟩
  have hp : Partial G H (Fin.elim0 : Fin 0 → V) (Fin.elim0 : Fin 0 → M) :=
    ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  have hr := realize_partial G H hn (hg (qr φ)) hH φ (by simp) _ _ hp
  have hev : (default : Empty → V) = fun e => e.elim := Subsingleton.elim _ _
  have hem : (default : Empty → M) = fun e => e.elim := Subsingleton.elim _ _
  have hfv : (default : Fin 0 → V) = Fin.elim0 := Subsingleton.elim _ _
  have hfm : (default : Fin 0 → M) = Fin.elim0 := Subsingleton.elim _ _
  simp only [Language.Sentence.Realize, Language.Formula.Realize, hev, hfv] at hφ
  simpa only [Language.Sentence.Realize, Language.Formula.Realize, hem, hfm] using hr.mp hφ

end HensonBuild
end

theorem OMA.solution : type_of% @OMA.S_wp_do_the_henson_graphs_have_the_finite_model_property.main := by
  intro n hn V _ G hg φ hφ
  exact HensonBuild.transfer n hn (HensonBuild.approximants n hn) V G
    (fun _ => ⟨hg.1, fun A B _ h hB => hg.2 A B h hB⟩) φ hφ
