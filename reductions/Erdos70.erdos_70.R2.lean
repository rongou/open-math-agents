import FormalConjectures.ErdosProblems.«70»
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
Credit: @MBimrose

Erdős Problem 70: for every countable ordinal β and 2 ≤ n < ω, does 𝔠 → (β, n)³₂ hold?

REDUCTION.  The target follows from two named premises: the boundary instance
`ω₁ → (ω·2+1, n)³₂` for every n ≥ 4 (in print: Jones, Proc. AMS 136 (2008) for n = 4 and
Proc. AMS 146 (2018) for all n), and the open region `β > ω·2+1` (Jones, EJC 7 (2000) #R24,
Question 3, is the first case, β = ω·2+2 at n = 4).

The transfer engine (the ultrafilter / finite-Ramsey machinery and the row fusion) is ported from
the merged reduction `reductions/Erdos70.erdos_70.variants.omega_times_two_four.R1.lean` and the
proofs `proofs/Erdos70.erdos_70.R1.H1.lean` and `reductions/Erdos70.erdos_70.R3.lean`, whose
authors are recorded in those files.  What is new here: the split of the target into the printed
boundary at ω·2+1 and the open region β ≥ ω·2+2, the padding-free limit-ordinal transfer
`transfer_core_gen` (no `+ ω` shift, so the boundary case pulls down to ω·2 at every blue size),
and the generalisation of the finite-Ramsey step from a fixed blue size to every m.

-- Builds on reductions/Erdos70.erdos_70.variants.omega_times_two_four.R1.lean
-- Builds on proofs/Erdos70.erdos_70.R1.H1.lean
-- Builds on reductions/Erdos70.erdos_70.R3.lean
-/


namespace OMA.Erdos70Lane

variable {α : Type}

open Set Ordinal Cardinal Filter
open scoped Cardinal Topology

/-- An iterated ultrafilter limit of a ternary predicate can be realized on a single subsequence. -/
private theorem diagonalTriple {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop)
    (p : ℕ → ℕ → ℕ → Prop) (h : ∀ᶠ i in U, ∀ᶠ j in U, ∀ᶠ k in U, p i j k) :
    ∃ f : ℕ ↪o ℕ, ∀ i j k, i < j → j < k → p (f i) (f j) (f k) := by
  let B i j := ∀ᶠ k in U, p i j k
  let A i := ∀ᶠ j in U, B i j
  let rel (x y : ℕ) := x < y ∧ B x y ∧ ∀ i : Fin (x + 1), B i x → p i x y
  have extend (s : Finset ℕ) (hs : ∀ x ∈ s, A x) :
      ∃ y, A y ∧ ∀ x ∈ s, rel x y := by
    have next (x : ℕ) (hx : x ∈ s) : ∀ᶠ y in U, rel x y := by
      have hlast : ∀ᶠ y in U, ∀ i : Fin (x + 1), B i x → p i x y := by
        apply eventually_all.mpr
        intro i
        by_cases hb : B i x
        · exact hb.mono fun _ hy _ => hy
        · exact Eventually.of_forall fun _ hy => (hb hy).elim
      have hlt : ∀ᶠ y in U, x < y := hU (eventually_gt_atTop x)
      have hB : ∀ᶠ y in U, B x y := hs x hx
      exact hlt.and (hB.and hlast)
    exact (h.and (s.finite_toSet.eventually_all.mpr next)).exists
  obtain ⟨f, _, hf⟩ := exists_seq_of_forall_finset_exists A rel extend
  have hmono : StrictMono f := fun i j hij => (hf i j hij).1
  exact ⟨OrderEmbedding.ofStrictMono f hmono, fun i j k hij hjk =>
    (hf j k hjk).2.2 ⟨f i, Nat.lt_succ_of_lt (hmono hij)⟩ (hf i j hij).2.1⟩

/-- Infinite Ramsey for increasing triples of natural numbers and two colours.
Credit: `OMA.Erdos70Rows` (merged `proofs/Erdos70.erdos_70.variants.omega_times_two_four.lean`). -/
theorem ramseyTriples (p : ℕ → ℕ → ℕ → Prop) :
    (∃ f : ℕ ↪o ℕ, ∀ i j k, i < j → j < k → p (f i) (f j) (f k)) ∨
    (∃ f : ℕ ↪o ℕ, ∀ i j k, i < j → j < k → ¬ p (f i) (f j) (f k)) := by
  obtain ⟨U, hU⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  by_cases h : ∀ᶠ i in U, ∀ᶠ j in U, ∀ᶠ k in U, p i j k
  · exact Or.inl (diagonalTriple hU p h)
  · apply Or.inr
    apply diagonalTriple hU (fun i j k => ¬ p i j k)
    simpa only [Ultrafilter.eventually_not] using h

/-- Sorting the arguments of a symmetric triple colouring preserves its truth value.
Credit: `OMA.Erdos70Rows`. -/
theorem sortedTriplewise {α : Type*} [LinearOrder α] (p : α → α → α → Prop)
    (hs : ∀ x y z, x ≠ y → y ≠ z → x ≠ z →
      (p x y z ↔ p y x z) ∧ (p x y z ↔ p x z y))
    (h : ∀ x y z, x < y → y < z → p x y z) : Triplewise p := by
  intro x y z hxy hyz hxz
  rcases lt_or_gt_of_ne hxy with h₁ | h₁ <;> rcases lt_or_gt_of_ne hyz with h₂ | h₂ <;>
    rcases lt_or_gt_of_ne hxz with h₃ | h₃ <;>
    grind

/-- The region `β ≤ ω` for every blue size (`R2.H1`, proved here outright). -/
theorem small_case :
    ∀ᵉ (β : Ordinal.{0}) (_ : β ≤ ω) (n : ℕ) (_ : 2 ≤ n),
      Erdos70.RealCardinalRamsey3 β n := by
  intro β hβ n hn isRed hsym
  -- an increasing ω-sequence of reals
  let a : ℕ ↪o ℝ := OrderEmbedding.ofStrictMono (fun k : ℕ => (k : ℝ))
    (fun i j h => Nat.cast_lt.mpr h)
  -- infinite Ramsey on the induced colouring of increasing triples of indices
  have hsym' : ∀ x y z : ℝ, x ≠ y → y ≠ z → x ≠ z →
      (isRed x y z ↔ isRed y x z) ∧ (isRed x y z ↔ isRed x z y) := hsym
  rcases ramseyTriples (fun i j k => isRed (a i) (a j) (a k)) with ⟨f, hf⟩ | ⟨f, hf⟩
  · -- red homogeneous set: all triples of `range (f.trans a)` are red
    have hall : Triplewise (fun i j k => isRed (a (f i)) (a (f j)) (a (f k))) :=
      sortedTriplewise _
        (fun i j k hi hj hk => hsym' _ _ _ (a.injective.ne (f.injective.ne hi))
          (a.injective.ne (f.injective.ne hj)) (a.injective.ne (f.injective.ne hk)))
        hf
    -- a red copy of `β` inside it
    have htype : Ordinal.type (· < · : β.ToType → β.ToType → Prop) ≤
        Ordinal.type (· < · : ℕ → ℕ → Prop) := by
      rwa [Ordinal.type_toType, Ordinal.type_nat_lt]
    obtain ⟨g⟩ := Ordinal.type_le_iff'.mp htype
    refine Or.inl ⟨OrderEmbedding.ofStrictMono (fun x : β.ToType => a (f (g x)))
      (fun x y hxy => by
        have hg : g x < g y := g.map_rel_iff.mpr hxy
        have hf' : f (g x) < f (g y) := f.lt_iff_lt.mpr hg
        exact a.lt_iff_lt.mpr hf'), ?_⟩
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _ ⟨k, rfl⟩ hij hjk hik
    have hi : i ≠ j := fun h => hij (by rw [h])
    have hj : j ≠ k := fun h => hjk (by rw [h])
    have hik' : i ≠ k := fun h => hik (by rw [h])
    exact hall (fun hg => hi (g.injective hg)) (fun hg => hj (g.injective hg))
      (fun hg => hik' (g.injective hg))
  · -- blue homogeneous set: take the first `n` points
    have hall : Triplewise (fun i j k => ¬ isRed (a (f i)) (a (f j)) (a (f k))) := by
      apply sortedTriplewise
      · intro i j k hi hj hk
        have h := hsym' _ _ _ (a.injective.ne (f.injective.ne hi))
          (a.injective.ne (f.injective.ne hj)) (a.injective.ne (f.injective.ne hk))
        exact ⟨not_congr h.1, not_congr h.2⟩
      · exact hf
    have hinj : Function.Injective (fun i : Fin n => a (f (i : ℕ))) :=
      (a.injective.comp f.injective).comp Fin.val_injective
    refine Or.inr ⟨Set.range (fun i : Fin n => a (f (i : ℕ))), ?_, ?_⟩
    · have hcard : #(Set.range (fun i : Fin n => a (f (i : ℕ)))) = (n : Cardinal) :=
        (Cardinal.mk_congr (Equiv.ofInjective _ hinj)).symm.trans (Cardinal.mk_fin n)
      exact hcard
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _ ⟨k, rfl⟩ hij hjk hik
      exact hall (fun h => hij (by rw [Fin.ext h])) (fun h => hjk (by rw [Fin.ext h]))
        (fun h => hik (by rw [Fin.ext h]))

/-- If every triple of distinct reals is red, any countable ordinal gives a red set. -/
theorem red_of_all_red (β : Ordinal.{0}) (hβ : β.card ≤ Cardinal.aleph0) (isRed : ℝ → ℝ → ℝ → Prop)
    (h : ∀ x y z : ℝ, x ≠ y → y ≠ z → x ≠ z → isRed x y z) :
    ∃ e : β.ToType ↪o ℝ, (Set.range e).Triplewise isRed := by
  have : Countable β.ToType := by
    rw [← Cardinal.mk_le_aleph0_iff, Cardinal.mk_toType]; exact hβ
  obtain ⟨e⟩ := Order.embedding_from_countable_to_dense (α := β.ToType) (β := ℝ)
  exact ⟨e, fun x _ y _ z _ hxy hyz hxz => h x y z hxy hyz hxz⟩

/-- Cases `n ≤ 3` of `𝔠 → (β,n)³₂`, trivial because a blue 3-set is a single triple.
This is exactly `H1` of the merged reduction `Erdos70.erdos_70.R1`; its proof is the
merged step file `proofs/Erdos70.erdos_70.R1.H1.lean` (verifier L2354), ported here
and kernel-checked in this file (PORT W1, closed 2026-12-09). -/
theorem trivial_n_le_three :
    ∀ᵉ (β : Ordinal.{0}) (n : ℕ) (_ : β.card ≤ Cardinal.aleph0) (_ : 2 ≤ n) (_ : n ≤ 3),
      Erdos70.RealCardinalRamsey3 β n := by
  intro β n hβ h2 h3 isRed hsym
  interval_cases n
  · -- n = 2: any two reals form a blue set, vacuously
    right
    refine ⟨{0, 1}, ?_, ?_⟩
    · rw [Cardinal.mk_insert (by norm_num), Cardinal.mk_singleton]; norm_num
    · intro x hx y hy z hz hxy hyz hxz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy hz
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
        simp_all
  · -- n = 3: a blue triple, or everything is red
    by_cases hall : ∀ x y z : ℝ, x ≠ y → y ≠ z → x ≠ z → isRed x y z
    · exact Or.inl (red_of_all_red β hβ isRed hall)
    · right
      push Not at hall
      obtain ⟨x, y, z, hxy, hyz, hxz, hb⟩ := hall
      have hyx := hxy.symm
      have hzy := hyz.symm
      have hzx := hxz.symm
      have P : ∀ a b c : ℝ, a ≠ b → b ≠ c → a ≠ c → (isRed a b c ↔ isRed b a c) :=
        fun a b c hab hbc hac => (hsym a b c hab hbc hac).1
      have Q : ∀ a b c : ℝ, a ≠ b → b ≠ c → a ≠ c → (isRed a b c ↔ isRed a c b) :=
        fun a b c hab hbc hac => (hsym a b c hab hbc hac).2
      refine ⟨{x, y, z}, ?_, ?_⟩
      · rw [Cardinal.mk_insert (by simp [hxy, hxz]), Cardinal.mk_insert (by simp [hyz]),
          Cardinal.mk_singleton]
        norm_num
      · intro i hi j hj k hk hij hjk hik hr
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj hk
        apply hb
        rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
          rcases hk with rfl | rfl | rfl <;>
          first
          | exact absurd rfl hij
          | exact absurd rfl hjk
          | exact absurd rfl hik
          | exact hr
          | exact (P _ _ _ (by assumption) (by assumption) (by assumption)).1 hr
          | exact (Q _ _ _ (by assumption) (by assumption) (by assumption)).1 hr
          | exact (P _ _ _ (by assumption) (by assumption) (by assumption)).1
              ((Q _ _ _ (by assumption) (by assumption) (by assumption)).1 hr)
          | exact (Q _ _ _ (by assumption) (by assumption) (by assumption)).1
              ((P _ _ _ (by assumption) (by assumption) (by assumption)).1 hr)
          | exact (Q _ _ _ (by assumption) (by assumption) (by assumption)).1
              ((P _ _ _ (by assumption) (by assumption) (by assumption)).1
                ((Q _ _ _ (by assumption) (by assumption) (by assumption)).1 hr))

/-- AUXILIARY (used by `transfer_omega1`).  Finite Ramsey for triples, closed:
finite Ramsey theorem for increasing triples with three colours and arbitrary `m`; proved by
ultrafilter compactness, ported+generalized from the `FiniteRamsey` section of
`reductions/Erdos70.erdos_70.variants.omega_times_two_four.R1.lean` (which had m = 5). -/
theorem eventually_color_fin3 (U : Ultrafilter ℕ) (f : ℕ → Fin 3) :
    ∃ b, ∀ᶠ k in U, f k = b :=
  U.eventually_exists_iff.mp (Eventually.of_forall fun k => ⟨f k, rfl⟩)

/-- The finite Ramsey statement for triples on `ℕ` itself, for an ultrafilter
`U ≤ atTop` and an arbitrary size `m`.  Proved by induction on `m`: at each step pick
a point `k` which is `U`-large (hence above the whole finite set built so far) and on
which all the finitely many relevant colour values agree with their `U`-limits. -/
theorem finite_mono_in_nat_fin3 (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (color : ℕ → ℕ → ℕ → Fin 3) (m : ℕ) :
    ∃ e : Fin m ↪o ℕ, ∃ b : Fin 3,
      ∀ i j k : Fin m, i < j → j < k → color (e i) (e j) (e k) = b := by
  classical
  let d (x y : ℕ) := (eventually_color_fin3 U (color x y)).choose
  have hd (x y : ℕ) : ∀ᶠ z in U, color x y z = d x y :=
    (eventually_color_fin3 U (color x y)).choose_spec
  let a (x : ℕ) := (eventually_color_fin3 U (d x)).choose
  have ha (x : ℕ) : ∀ᶠ y in U, d x y = a x := (eventually_color_fin3 U (d x)).choose_spec
  obtain ⟨b, hb⟩ := eventually_color_fin3 U a
  suffices hex : ∃ s : Finset ℕ, s.card = m ∧ (∀ x ∈ s, a x = b) ∧
      (∀ x ∈ s, ∀ y ∈ s, x < y → d x y = b) ∧
      (∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, x < y → y < z → color x y z = b) by
    obtain ⟨s, hs, _, _, h⟩ := hex
    let e := s.orderEmbOfFin hs
    exact ⟨e, b, fun i j k hij hjk => h _ (s.orderEmbOfFin_mem hs i) _
      (s.orderEmbOfFin_mem hs j) _ (s.orderEmbOfFin_mem hs k) (e.strictMono hij)
      (e.strictMono hjk)⟩
  induction m with
  | zero => exact ⟨∅, by simp⟩
  | succ m ih =>
    obtain ⟨s, hs, hs₁, hs₂, hs₃⟩ := ih
    have ev₁ : ∀ᶠ k in U, ∀ x ∈ (s : Set ℕ), d x k = a x :=
      (s.finite_toSet.eventually_all).mpr fun x _ => ha x
    have ev₂ : ∀ᶠ k in U, ∀ x ∈ (s : Set ℕ), ∀ y ∈ (s : Set ℕ), color x y k = d x y :=
      (s.finite_toSet.eventually_all).mpr fun x _ =>
        (s.finite_toSet.eventually_all).mpr fun y _ => hd x y
    have ev₀ : ∀ᶠ k in U, s.sup id < k := hU (eventually_gt_atTop (s.sup id))
    obtain ⟨k, hk, hk₁, hk₂, hk₃⟩ := (ev₀.and (hb.and (ev₁.and ev₂))).exists
    have below (x : ℕ) (hx : x ∈ s) : x < k := (Finset.le_sup (f := id) hx).trans_lt hk
    have hkn : k ∉ s := fun h => (below k h).false
    refine ⟨insert k s, by simp [Finset.card_insert_of_notMem hkn, hs], ?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hk₁
      · exact hs₁ x hx
    · intro x hx y hy hxy
      have hys : y ≤ k := (Finset.mem_insert.mp hy).elim
        (fun h => h.le) (fun h => (below y h).le)
      have hxs : x ∈ s := (Finset.mem_insert.mp hx).resolve_left (hxy.trans_le hys).ne
      rcases Finset.mem_insert.mp hy with rfl | hys'
      · exact (hk₂ x hxs).trans (hs₁ x hxs)
      · exact hs₂ x hxs y hys' hxy
    · intro x hx y hy z hz hxy hyz
      have hzs : z ≤ k := (Finset.mem_insert.mp hz).elim
        (fun h => h.le) (fun h => (below z h).le)
      have hys : y ∈ s := (Finset.mem_insert.mp hy).resolve_left (hyz.trans_le hzs).ne
      have hxs : x ∈ s :=
        (Finset.mem_insert.mp hx).resolve_left ((hxy.trans hyz).trans_le hzs).ne
      rcases Finset.mem_insert.mp hz with rfl | hzs'
      · exact (hk₃ x hxs y hys).trans (hs₂ x hxs y hys hxy)
      · exact hs₃ x hxs y hys z hzs' hxy hyz

/-- PORT: a finite form of Ramsey's theorem for triples with three colours: with enough points
there is an increasing `m`-tuple all of whose triples have the same colour. -/
theorem finite_ramsey_triples :
    ∀ m : ℕ, ∃ N : ℕ, ∀ color : Fin N → Fin N → Fin N → Fin 3,
      ∃ e : Fin m ↪o Fin N, ∃ c : Fin 3,
        ∀ i j k : Fin m, i < j → j < k → color (e i) (e j) (e k) = c := by
  classical
  intro m
  by_contra h
  push Not at h
  choose bad hbad using h
  obtain ⟨U, hU⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  let ext (N i j k : ℕ) : Fin 3 :=
    if hi : i < N then if hj : j < N then if hk : k < N then
      bad N ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩ else 0 else 0 else 0
  let color (i j k : ℕ) : Fin 3 := (eventually_color_fin3 U (fun N => ext N i j k)).choose
  have hcolor (i j k : ℕ) : ∀ᶠ N in U, ext N i j k = color i j k :=
    (eventually_color_fin3 U (fun N => ext N i j k)).choose_spec
  obtain ⟨e, b, he⟩ := finite_mono_in_nat_fin3 U hU color m
  have hBound : ∀ᶠ N in U, ∀ i : Fin m, e i < N := by
    exact eventually_all.mpr fun i => hU (eventually_gt_atTop (e i))
  have hAgree : ∀ᶠ N in U, ∀ i j k : Fin m,
      ext N (e i) (e j) (e k) = color (e i) (e j) (e k) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun k =>
      hcolor (e i) (e j) (e k)
  obtain ⟨N, hN, hAgreeN⟩ := (hBound.and hAgree).exists
  let eN : Fin m ↪o Fin N := OrderEmbedding.ofStrictMono (fun i => ⟨e i, hN i⟩)
    (fun _ _ hij => e.strictMono hij)
  obtain ⟨i, j, k, hij, hjk, hn⟩ := hbad N eN b
  apply hn
  change bad N ⟨e i, hN i⟩ ⟨e j, hN j⟩ ⟨e k, hN k⟩ = b
  have hEq := (hAgreeN i j k).trans (he i j k hij hjk)
  simpa [ext, hN i, hN j, hN k] using hEq

/-! ### Monotonicity helpers and the ported `β ≤ ω·2`, blue size ≤ 4 region -/

/-- If `α ≤ β` are ordinals, then `α.ToType` order-embeds into `β.ToType`.
(Adapted from `w5_ordinal_trivial.lean`.) -/
lemma toType_orderEmbedding {α β : Ordinal} (h : α ≤ β) :
    Nonempty (α.ToType ↪o β.ToType) := by
  have h' : Ordinal.type (· < · : α.ToType → α.ToType → Prop) ≤
      Ordinal.type (· < · : β.ToType → β.ToType → Prop) := by
    rwa [Ordinal.type_toType, Ordinal.type_toType]
  obtain ⟨f⟩ := Ordinal.type_le_iff'.mp h'
  refine ⟨{ toEmbedding := f.toEmbedding, map_rel_iff' := ?_ }⟩
  intro a b
  change f a ≤ f b ↔ a ≤ b
  rw [le_iff_lt_or_eq, le_iff_lt_or_eq, f.map_rel_iff, f.injective.eq_iff]

/-- A red set of order type `β'` contains one of order type `β` whenever `β ≤ β'`; the blue
alternative does not depend on `β`.  So `𝔠 → (β',n)³₂` implies `𝔠 → (β,n)³₂`.
(Adapted from `w5_ordinal_trivial.lean`.) -/
lemma real_ramsey_blue_mono {β : Ordinal.{0}} {n m : ℕ}
    (h : Erdos70.RealCardinalRamsey3 β m) (hnm : n ≤ m) :
    Erdos70.RealCardinalRamsey3 β n := by
  intro r hs
  rcases h r hs with hred | ⟨s, hsm, hstr⟩
  · exact Or.inl hred
  · obtain ⟨t, hts, htc⟩ := Cardinal.mk_set_eq_nat_iff_finset.mp hsm
    let g := t.orderEmbOfFin htc
    let inc : Fin n ↪o Fin m := Fin.castLEOrderEmb hnm
    have hmem : ∀ i : Fin n, g (inc i) ∈ s := by
      intro i
      rw [← hts]
      exact t.orderEmbOfFin_mem htc (inc i)
    refine Or.inr ⟨Set.range (fun i : Fin n => g (inc i)), ?_, ?_⟩
    · exact (Cardinal.mk_congr
        (Equiv.ofInjective _ (g.injective.comp inc.injective))).symm.trans (Cardinal.mk_fin n)
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _ ⟨k, rfl⟩ hij hjk hik
      exact hstr (hmem i) (hmem j) (hmem k) hij hjk hik

private theorem triplewise_of_sorted [LinearOrder α] (p : α → α → α → Prop)
    (hs : ∀ x y z, x ≠ y → y ≠ z → x ≠ z →
      (p x y z ↔ p y x z) ∧ (p x y z ↔ p x z y))
    (s : Set α) (h : ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, x < y → y < z → p x y z) :
    s.Triplewise p := by
  intro x hx y hy z hz hxy hyz hxz
  rcases lt_or_gt_of_ne hxy with h₁ | h₁ <;> rcases lt_or_gt_of_ne hyz with h₂ | h₂ <;>
    rcases lt_or_gt_of_ne hxz with h₃ | h₃
  · exact h x hx y hy z hz h₁ h₂
  · exact (lt_asymm (h₁.trans h₂) h₃).elim
  · exact (hs x y z hxy hyz hxz).2.mpr (h x hx z hz y hy h₃ h₂)
  · rw [(hs x y z hxy hyz hxz).2, (hs x z y hxz hyz.symm hxy).1]
    exact h z hz x hx y hy h₃ h₁
  · exact (hs x y z hxy hyz hxz).1.mpr (h y hy x hx z hz h₁ h₃)
  · rw [(hs x y z hxy hyz hxz).1, (hs y x z hxy.symm hxz hyz).2]
    exact h y hy z hz x hx h₂ h₃
  · exact (lt_asymm (h₂.trans h₁) h₃).elim
  · rw [(hs x y z hxy hyz hxz).1, (hs y x z hxy.symm hxz hyz).2,
      (hs y z x hyz hxz.symm hxy.symm).1]
    exact h z hz y hy x hx h₂ h₁

-- Verbatim from the merged step file (`monotone_triple`).
private theorem monotone_triple_five [LinearOrder α] (f : Fin 5 → α)
    (hf : Function.Injective f) :
    ∃ i j k : Fin 5, i < j ∧ j < k ∧
      ((f i < f j ∧ f j < f k) ∨ (f k < f j ∧ f j < f i)) := by
  classical
  by_contra h
  let label (j : Fin 5) : Bool × Bool :=
    (decide (∃ i, i < j ∧ f i < f j), decide (∃ i, i < j ∧ f j < f i))
  have hlabel : ∀ i j, i < j → label i ≠ label j := by
    intro i j hij heq
    rcases lt_or_gt_of_ne (fun e => hij.ne (hf e)) with hinc | hdec
    · have hi : ¬ ∃ k, k < i ∧ f k < f i := by
        rintro ⟨k, hki, hk⟩
        exact h ⟨k, i, j, hki, hij, Or.inl ⟨hk, hinc⟩⟩
      have hj : ∃ k, k < j ∧ f k < f j := ⟨i, hij, hinc⟩
      have := congrArg Prod.fst heq
      simp [label, hi, hj] at this
    · have hi : ¬ ∃ k, k < i ∧ f i < f k := by
        rintro ⟨k, hki, hk⟩
        exact h ⟨k, i, j, hki, hij, Or.inr ⟨hdec, hk⟩⟩
      have hj : ∃ k, k < j ∧ f j < f k := ⟨i, hij, hdec⟩
      have := congrArg Prod.snd heq
      simp [label, hi, hj] at this
  have hlabel' : Function.Injective label := by
    intro i j heq
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact (hlabel i j hij heq).elim
    · rfl
    · exact (hlabel j i hji heq.symm).elim
  have impossible := Fintype.card_le_of_injective label hlabel'
  norm_num at impossible

/-- The `Fin 5` pigeonhole argument applied to the first five points of an increasing
palette of size `m ≥ 5`. -/
private theorem monotone_triple_gen [LinearOrder α] {m : ℕ} (hm : 5 ≤ m) (f : Fin m → α)
    (hf : Function.Injective f) :
    ∃ i j k : Fin m, i < j ∧ j < k ∧
      ((f i < f j ∧ f j < f k) ∨ (f k < f j ∧ f j < f i)) := by
  let inc : Fin 5 ↪o Fin m := Fin.castLEOrderEmb hm
  obtain ⟨i, j, k, hij, hjk, h⟩ := monotone_triple_five (f ∘ inc) (hf.comp inc.injective)
  exact ⟨inc i, inc j, inc k, inc.strictMono hij, inc.strictMono hjk, h⟩

-- Verbatim from the merged step file (`orientation`).
private theorem orientation {α β : Type} [LinearOrder α] [NoMaxOrder α] [Nonempty α]
    [LinearOrder β] (f : α → β)
    (h : ∀ x y z, x < y → y < z →
      (f x < f y ∧ f y < f z) ∨ (f z < f y ∧ f y < f x)) :
    StrictMono f ∨ StrictAnti f := by
  have agree : ∀ x y z, x < y → y < z → (f x < f y ↔ f y < f z) ∧
      (f x < f z ↔ f y < f z) := by
    intro x y z hxy hyz
    rcases h x y z hxy hyz with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · simp [h₁, h₂, h₁.trans h₂]
    · simp [not_lt_of_gt h₁, not_lt_of_gt h₂, not_lt_of_gt (h₁.trans h₂)]
  let a : α := Classical.choice inferInstance
  obtain ⟨b, hab⟩ := exists_gt a
  have same : ∀ x y, x < y → (f x < f y ↔ f a < f b) := by
    intro x y hxy
    obtain ⟨z, hz⟩ := exists_gt (max y b)
    have hyz := (le_max_left y b).trans_lt hz
    have hbz := (le_max_right y b).trans_lt hz
    have anchor : f y < f z ↔ f b < f z := by
      rcases lt_trichotomy y b with hyb | rfl | hby
      · exact (agree y b z hyb hbz).2
      · rfl
      · exact (agree b y z hby hyz).2.symm
    exact (agree x y z hxy hyz).1.trans (anchor.trans (agree a b z hab hbz).1.symm)
  by_cases hinc : f a < f b
  · exact Or.inl (fun _ _ hxy => (same _ _ hxy).mpr hinc)
  · right
    intro x y hxy
    obtain ⟨z, hyz⟩ := exists_gt y
    rcases h x y z hxy hyz with ⟨h₁, _⟩ | ⟨_, h₂⟩
    · exact (hinc ((same x y hxy).mp h₁)).elim
    · exact h₂

-- Verbatim from the merged step file (`range_card`).
private theorem range_card (n : ℕ) {α : Type} (f : Fin n → α)
    (hf : Function.Injective f) : #(Set.range f) = n :=
  (Cardinal.mk_congr (Equiv.ofInjective f hf)).symm.trans (Cardinal.mk_fin n)

/-- **Core transfer step.**  Fix a countable ordinal `β`, a target blue size `n`, and a
palette size `N` that is at least the finite-Ramsey bound for `(n+1)`-tuples.  If
`ω₁ → (β + ω, N)³₂` holds, then `𝔠 → (β, n)³₂`.

The ordinal `β + ω` is used instead of `β` because it is a limit ordinal, so that its
`ToType` has no maximum (needed by `orientation`); `β ≤ β + ω` allows to pass to the
initial segment of type `β` afterwards.  The blue size is `N` (not `n`) because the same
number must index the finite palette. -/
private theorem transfer_core (β : Ordinal.{0}) (n N : ℕ) (hn : 4 ≤ n)
    (hN : ∀ color : Fin N → Fin N → Fin N → Fin 3,
      ∃ e : Fin (n + 1) ↪o Fin N, ∃ c : Fin 3,
        ∀ i j k : Fin (n + 1), i < j → j < k → color (e i) (e j) (e k) = c)
    (hord : Erdos70.OrdinalCardinalRamsey3 (Cardinal.aleph 1).ord
      (β + Ordinal.omega0) N) :
    Erdos70.RealCardinalRamsey3 β n := by
  classical
  intro r hs
  let A := (Cardinal.aleph 1).ord.ToType
  have hcard : #A ≤ #ℝ := by
    change #((Cardinal.aleph 1).ord.ToType) ≤ #ℝ
    simpa [Cardinal.mk_toType, Cardinal.mk_real] using Cardinal.aleph_one_le_continuum
  obtain ⟨f⟩ := (Cardinal.le_def A ℝ).mp hcard
  let monotone (x y z : A) : Prop :=
    ∀ a ∈ ({x, y, z} : Set A), ∀ b ∈ ({x, y, z} : Set A), ∀ c ∈ ({x, y, z} : Set A),
      a < b → b < c → (f a < f b ∧ f b < f c) ∨ (f c < f b ∧ f b < f a)
  let p (x y z : A) : Prop := r (f x) (f y) (f z) ∧ r (-f x) (-f y) (-f z) ∧ monotone x y z
  have hp : ∀ x y z, x ≠ y → y ≠ z → x ≠ z →
      (p x y z ↔ p y x z) ∧ (p x y z ↔ p x z y) := by
    intro x y z hxy hyz hxz
    have h := hs (f x) (f y) (f z) (f.injective.ne hxy) (f.injective.ne hyz) (f.injective.ne hxz)
    have h' := hs (-f x) (-f y) (-f z) (neg_injective.ne (f.injective.ne hxy))
      (neg_injective.ne (f.injective.ne hyz)) (neg_injective.ne (f.injective.ne hxz))
    exact ⟨and_congr h.1 (and_congr h'.1 (by unfold monotone; rw [Set.insert_comm x y])),
      and_congr h.2 (and_congr h'.2 (by unfold monotone; rw [Set.pair_comm y z]))⟩
  rcases hord p hp with ⟨s, htype, hred⟩ | ⟨s, hsize, hblue⟩
  · left
    let B := (β + Ordinal.omega0).ToType
    have htype' : typeLT B = typeLT s := (Ordinal.type_toType _).trans htype.symm
    obtain ⟨e⟩ := Ordinal.type_eq.mp htype'
    have hlimit : Order.IsSuccPrelimit (β + Ordinal.omega0) :=
      (Ordinal.isSuccLimit_add_iff.mpr (Or.inl Ordinal.isSuccLimit_omega0)).isSuccPrelimit
    have : NoMaxOrder B := Ordinal.isSuccPrelimit_type_lt_iff.mp
      ((Ordinal.type_toType _).symm ▸ hlimit)
    have : Nonempty B := by
      rw [← Cardinal.mk_ne_zero_iff, Cardinal.mk_toType]
      have hle : Ordinal.omega0 ≤ β + Ordinal.omega0 := by
        simpa using add_le_add_right (zero_le β) Ordinal.omega0
      have hc := Ordinal.card_le_card hle
      rw [Ordinal.card_omega0] at hc
      exact (Cardinal.aleph0_pos.trans_le hc).ne'
    have strict : ∀ x y : B, x < y → (e x : A) < e y :=
      fun _ _ hxy => e.map_rel_iff.mpr hxy
    have hr : ∀ x y z : B, x ≠ y → y ≠ z → x ≠ z → p (e x) (e y) (e z) := by
      intro x y z hxy hyz hxz
      exact hred (e x).2 (e y).2 (e z).2
        (Subtype.val_injective.ne (e.injective.ne hxy))
        (Subtype.val_injective.ne (e.injective.ne hyz))
        (Subtype.val_injective.ne (e.injective.ne hxz))
    -- an order embedding of the initial segment of type `β` into `β + ω`
    have hle : Ordinal.type (· < · : β.ToType → β.ToType → Prop) ≤
        Ordinal.type (· < · : B → B → Prop) := by
      rw [Ordinal.type_toType, Ordinal.type_toType]
      exact le_of_lt (lt_add_of_pos_right β Ordinal.omega0_pos)
    obtain ⟨T⟩ := Ordinal.type_le_iff'.mp hle
    have hinj : Function.Injective (fun y : β.ToType => f (e (T y))) :=
      f.injective.comp (Subtype.val_injective.comp (e.injective.comp T.injective))
    obtain hinc | hdec := orientation (fun x : B => f (e x)) (by
      intro x y z hxy hyz
      exact (hr x y z hxy.ne hyz.ne (hxy.trans hyz).ne).2.2
        _ (by simp) _ (by simp) _ (by simp) (strict x y hxy) (strict y z hyz))
    · let emb : β.ToType ↪o ℝ :=
        OrderEmbedding.ofStrictMono (fun y : β.ToType => f (e (T y)))
          (fun y₁ y₂ hy => hinc (T.map_rel_iff.mpr hy))
      refine ⟨emb, ?_⟩
      rintro _ ⟨y₁, rfl⟩ _ ⟨y₂, rfl⟩ _ ⟨y₃, rfl⟩ h₁ h₂ h₃
      exact (hr (T y₁) (T y₂) (T y₃)
        (fun h => h₁ (congrArg (fun z => f (e z)) h))
        (fun h => h₂ (congrArg (fun z => f (e z)) h))
        (fun h => h₃ (congrArg (fun z => f (e z)) h))).1
    · let emb : β.ToType ↪o ℝ :=
        OrderEmbedding.ofStrictMono (fun y : β.ToType => -f (e (T y)))
          (fun y₁ y₂ hy => neg_lt_neg (hdec (T.map_rel_iff.mpr hy)))
      refine ⟨emb, ?_⟩
      rintro _ ⟨y₁, rfl⟩ _ ⟨y₂, rfl⟩ _ ⟨y₃, rfl⟩ h₁ h₂ h₃
      exact (hr (T y₁) (T y₂) (T y₃)
        (fun h => h₁ (congrArg (fun z => -f (e z)) h))
        (fun h => h₂ (congrArg (fun z => -f (e z)) h))
        (fun h => h₃ (congrArg (fun z => -f (e z)) h))).2.1
  · right
    obtain ⟨t, hts, htc⟩ := Cardinal.mk_set_eq_nat_iff_finset.mp hsize
    let g := t.orderEmbOfFin htc
    have hg (i : Fin N) : g i ∈ s := by
      rw [← hts]
      exact t.orderEmbOfFin_mem htc i
    let color (i j k : Fin N) : Fin 3 :=
      if ¬ r (f (g i)) (f (g j)) (f (g k)) then 0
      else if ¬ r (-f (g i)) (-f (g j)) (-f (g k)) then 1 else 2
    obtain ⟨e, c, he⟩ := hN color
    let u (i : Fin (n + 1)) : A := g (e i)
    have hu : Function.Injective u := g.injective.comp e.injective
    have blueRange (v : Fin (n + 1) → ℝ) (hv : Function.Injective v)
        (hb : ∀ i j k : Fin (n + 1), i < j → j < k → ¬ r (v i) (v j) (v k)) :
        ∃ t : Set ℝ, #t = n ∧ t.Triplewise (fun x y z => ¬ r x y z) := by
      let inc : Fin n ↪o Fin (n + 1) := Fin.castLEOrderEmb (by omega)
      let w := v ∘ inc
      refine ⟨Set.range w, range_card _ w (hv.comp inc.injective), ?_⟩
      have hsym : ∀ i j k : Fin n, i ≠ j → j ≠ k → i ≠ k →
          ((¬ r (w i) (w j) (w k)) ↔ ¬ r (w j) (w i) (w k)) ∧
          ((¬ r (w i) (w j) (w k)) ↔ ¬ r (w i) (w k) (w j)) := by
        intro i j k hij hjk hik
        have inj := hv.comp inc.injective
        have h := hs (w i) (w j) (w k) (inj.ne hij) (inj.ne hjk) (inj.ne hik)
        exact ⟨not_congr h.1, not_congr h.2⟩
      have hall := triplewise_of_sorted _ hsym Set.univ
        (fun i _ j _ k _ hij hjk => hb _ _ _ (inc.strictMono hij) (inc.strictMono hjk))
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _ ⟨k, rfl⟩ hij hjk hik
      exact hall (Set.mem_univ i) (Set.mem_univ j) (Set.mem_univ k)
        (ne_of_apply_ne _ hij) (ne_of_apply_ne _ hjk) (ne_of_apply_ne _ hik)
    fin_cases c
    · apply blueRange (f ∘ u) (f.injective.comp hu)
      intro i j k hij hjk hr
      have h := he i j k hij hjk
      change (if ¬ r (f (u i)) (f (u j)) (f (u k)) then (0 : Fin 3)
        else if ¬ r (-f (u i)) (-f (u j)) (-f (u k)) then 1 else 2) = 0 at h
      change r (f (u i)) (f (u j)) (f (u k)) at hr
      by_cases hr' : r (-f (u i)) (-f (u j)) (-f (u k)) <;> simp [hr, hr'] at h
    · apply blueRange (fun i => -f (u i)) (neg_injective.comp (f.injective.comp hu))
      intro i j k hij hjk hr
      have h := he i j k hij hjk
      change (if ¬ r (f (u i)) (f (u j)) (f (u k)) then (0 : Fin 3)
        else if ¬ r (-f (u i)) (-f (u j)) (-f (u k)) then 1 else 2) = 1 at h
      by_cases hr' : r (f (u i)) (f (u j)) (f (u k)) <;> simp [hr, hr'] at h
    · obtain ⟨i, j, k, hij, hjk, hmono⟩ :=
        monotone_triple_gen (by omega) (f ∘ u) (f.injective.comp hu)
      have h := he i j k hij hjk
      change (if ¬ r (f (u i)) (f (u j)) (f (u k)) then (0 : Fin 3)
        else if ¬ r (-f (u i)) (-f (u j)) (-f (u k)) then 1 else 2) = 2 at h
      have hr : r (f (u i)) (f (u j)) (f (u k)) := by
        by_contra hn
        simp [hn] at h
      have hr' : r (-f (u i)) (-f (u j)) (-f (u k)) := by
        by_contra hn
        simp [hr, hn] at h
      exfalso
      have hnot := hblue (hg (e i)) (hg (e j)) (hg (e k))
        (hu.ne hij.ne) (hu.ne hjk.ne) (hu.ne (hij.trans hjk).ne)
      apply hnot
      refine ⟨hr, hr', ?_⟩
      intro a ha b hb c hc hab hbc
      -- Every increasing enumeration of these three points has the same middle point.
      have h₁ : u i < u j := g.strictMono (e.strictMono hij)
      have h₂ : u j < u k := g.strictMono (e.strictMono hjk)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb hc
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
        rcases hc with rfl | rfl | rfl <;> first | exact hmono | (exfalso; order)

/-- Same transfer as `transfer_omega1_gen`, but from the restricted hypothesis `(∀ (β : Ordinal.{0}) (n : ℕ), ω < β → β.card ≤ Cardinal.aleph0 → 4 ≤ n → (β ≤ ω * 2 → 5 ≤ n) → Erdos70.OrdinalCardinalRamsey3 (Cardinal.aleph 1).ord β n)`
(only `β > ω`, only `n ≥ 4`).  This is the form the assembly file feeds. -/
theorem transfer_omega1_gen
    (hfin : ∀ m : ℕ, ∃ N : ℕ, ∀ color : Fin N → Fin N → Fin N → Fin 3,
      ∃ e : Fin m ↪o Fin N, ∃ c : Fin 3,
        ∀ i j k : Fin m, i < j → j < k → color (e i) (e j) (e k) = c) :
    (∀ (β : Ordinal.{0}) (n : ℕ), ω < β → β.card ≤ Cardinal.aleph0 → 4 ≤ n → (β ≤ ω * 2 → 5 ≤ n) → Erdos70.OrdinalCardinalRamsey3 (Cardinal.aleph 1).ord β n) → ∀ᵉ (β : Ordinal.{0}) (n : ℕ) (_ : ω < β) (_ : β.card ≤ Cardinal.aleph0) (_ : 4 ≤ n),
      Erdos70.RealCardinalRamsey3 β n := by
  intro h2 β n hωβ hβ hn
  obtain ⟨N, hN⟩ := hfin (n + 1)
  have hNle : n + 1 ≤ N := by
    obtain ⟨e, -, -⟩ := hN (fun _ _ _ => (0 : Fin 3))
    simpa using Fintype.card_le_of_injective e e.injective
  have hNge : 4 ≤ N := by omega
  refine transfer_core β n N hn hN ?_
  refine h2 (β + Ordinal.omega0) N ?_ ?_ hNge ?_
  · -- `ω < β + ω` since `ω + ω ≤ β + ω` and `ω < ω + ω`
    have h1 : Ordinal.omega0 + Ordinal.omega0 ≤ β + Ordinal.omega0 := by
      gcongr
    have h2' : Ordinal.omega0 < Ordinal.omega0 + Ordinal.omega0 :=
      lt_add_of_pos_right Ordinal.omega0 Ordinal.omega0_pos
    exact h2'.trans_le h1
  · rw [Ordinal.card_add, Ordinal.card_omega0, Cardinal.add_le_aleph0]
    exact ⟨hβ, le_rfl⟩
  · -- the extra restriction of the core is vacuous here: `N = n + 1 ≥ 5`
    intro _
    omega

theorem transfer_omega1 (hord : (∀ (β : Ordinal.{0}) (n : ℕ), ω < β → β.card ≤ Cardinal.aleph0 → 4 ≤ n → (β ≤ ω * 2 → 5 ≤ n) → Erdos70.OrdinalCardinalRamsey3 (Cardinal.aleph 1).ord β n)) :
    ∀ᵉ (β : Ordinal.{0}) (n : ℕ) (_ : ω < β) (_ : β.card ≤ Cardinal.aleph0) (_ : 4 ≤ n),
      Erdos70.RealCardinalRamsey3 β n :=
  transfer_omega1_gen finite_ramsey_triples hord


/-- Monotonicity of the ordinal partition relation in the red order type: a red-homogeneous set
of order type `β'` contains a red-homogeneous subset of order type `β` whenever `β ≤ β'`, while
the blue alternative does not depend on the red type. -/
lemma ordinal_ramsey_mono {β β' : Ordinal.{0}} {n : ℕ}
    (h : Erdos70.OrdinalCardinalRamsey3 (Cardinal.aleph 1).ord β' n) (hle : β ≤ β') :
    Erdos70.OrdinalCardinalRamsey3 (Cardinal.aleph 1).ord β n := by
  intro isRed hSym
  rcases h isRed hSym with ⟨s, htype, hstr⟩ | hblue
  · have hle' : Ordinal.type (· < · : β.ToType → β.ToType → Prop) ≤
        Ordinal.type (· < · : s → s → Prop) := by
      rw [Ordinal.type_toType, htype]
      exact hle
    obtain ⟨g⟩ := Ordinal.type_le_iff'.mp hle'
    -- `g` embeds `β.ToType` into the red set `s`; pass to its range in the ambient type
    let A := (Cardinal.aleph 1).ord.ToType
    let φ : β.ToType → A := fun x => (g x : A)
    have hinj : Function.Injective φ := fun x y h => g.injective (Subtype.ext h)
    let f : (· < · : β.ToType → β.ToType → Prop) ↪r
        (· < · : Set.range φ → Set.range φ → Prop) :=
      { toFun := fun x => ⟨φ x, ⟨x, rfl⟩⟩
        inj' := fun x y hxy => hinj (congrArg (@Subtype.val A (Set.range φ)) hxy)
        map_rel_iff' := by
          intro x y
          change φ x < φ y ↔ x < y
          exact g.map_rel_iff }
    have hsurj : Function.Surjective f := by
      rintro ⟨a, x, rfl⟩
      exact ⟨x, rfl⟩
    have hiso := RelIso.ofSurjective f hsurj
    have htype_t : typeLT (Set.range φ) = β := by
      have h' : typeLT β.ToType = typeLT (Set.range φ) := RelIso.ordinalType_congr hiso
      rw [Ordinal.type_toType] at h'
      exact h'.symm
    refine Or.inl ⟨Set.range φ, htype_t, Set.Triplewise.mono ?_ hstr⟩
    rintro _ ⟨x, rfl⟩
    exact (g x).2
  · exact Or.inr hblue

/-- The core follows from the single open-frontier obligation `(∀ (β : Ordinal.{0}) (n : ℕ), Ordinal.omega0 * 2 < β → β.card ≤ Cardinal.aleph0 → 4 ≤ n → Erdos70.OrdinalCardinalRamsey3 (Cardinal.aleph 1).ord β n)`. -/
theorem core_H2omega1_of (h : (∀ (β : Ordinal.{0}) (n : ℕ), Ordinal.omega0 * 2 < β → β.card ≤ Cardinal.aleph0 → 4 ≤ n → Erdos70.OrdinalCardinalRamsey3 (Cardinal.aleph 1).ord β n)) : (∀ (β : Ordinal.{0}) (n : ℕ), ω < β → β.card ≤ Cardinal.aleph0 → 4 ≤ n → (β ≤ ω * 2 → 5 ≤ n) → Erdos70.OrdinalCardinalRamsey3 (Cardinal.aleph 1).ord β n) := by
  intro β n hω hβ hn hres
  by_cases hbig : Ordinal.omega0 * 2 < β
  · exact h β n hbig hβ hn
  · have hle : β ≤ Ordinal.omega0 * 2 + 1 :=
      (not_lt.mp hbig).trans (le_of_lt (lt_add_of_pos_right _ zero_lt_one))
    refine ordinal_ramsey_mono (h (Ordinal.omega0 * 2 + 1) n ?_ ?_ hn) hle
    · exact lt_add_of_pos_right _ zero_lt_one
    · rw [Ordinal.card_add, Ordinal.card_mul, Ordinal.card_omega0, Ordinal.card_ofNat,
        Ordinal.card_one, Cardinal.add_le_aleph0]
      refine ⟨?_, Cardinal.one_le_aleph0⟩
      calc (Cardinal.aleph0 : Cardinal) * 2 ≤ Cardinal.aleph0 * Cardinal.aleph0 := by
            gcongr
            exact (Cardinal.nat_lt_aleph0 2).le
        _ = Cardinal.aleph0 := Cardinal.aleph0_mul_aleph0



/-- Boundary + strict = the frontier: `β ≤ ω·2+1` is pulled down from the boundary instance at the
same blue size by `ordinal_ramsey_mono`. -/
theorem Hopen_of_parts (hb : (∀ (n : ℕ), 4 ≤ n → Erdos70.OrdinalCardinalRamsey3 ((Cardinal.aleph 1).ord : Ordinal.{0}) (Ordinal.omega0 * 2 + 1 : Ordinal.{0}) n)) (hs : (∀ (β : Ordinal.{0}) (n : ℕ), Ordinal.omega0 * 2 + 1 < β → β.card ≤ Cardinal.aleph0 → 4 ≤ n → Erdos70.OrdinalCardinalRamsey3 (Cardinal.aleph 1).ord β n)) : (∀ (β : Ordinal.{0}) (n : ℕ), Ordinal.omega0 * 2 < β → β.card ≤ Cardinal.aleph0 → 4 ≤ n → Erdos70.OrdinalCardinalRamsey3 (Cardinal.aleph 1).ord β n) := by
  intro β n hβ hc hn
  rcases lt_or_ge β (Ordinal.omega0 * 2 + 1) with hlt | hge
  · exact ordinal_ramsey_mono (hb n hn) hlt.le
  · rcases eq_or_lt_of_le hge with heq | hlt
    · rw [← heq]; exact ordinal_ramsey_mono (hb n hn) le_rfl
    · exact hs β n hlt hc hn

/-- The boundary instance pulled down to `ω·2` at the same blue size: exactly what the
limit-ordinal transfer `real_omega2_all_n` consumes. -/
theorem ordinal_omega2_all_n (h : (∀ (n : ℕ), 4 ≤ n → Erdos70.OrdinalCardinalRamsey3 ((Cardinal.aleph 1).ord : Ordinal.{0}) (Ordinal.omega0 * 2 + 1 : Ordinal.{0}) n)) :
    ∀ (N : ℕ), 4 ≤ N →
      Erdos70.OrdinalCardinalRamsey3 ((Cardinal.aleph 1).ord : Ordinal.{0})
        (Ordinal.omega0 * 2 : Ordinal.{0}) N :=
  fun N hN => ordinal_ramsey_mono (h N hN) (le_of_lt (lt_add_of_pos_right _ one_pos))

/-- The two premises of the reduction, threaded into the core. -/
theorem core_H2omega1_of_hyp (hb : (∀ (n : ℕ), 4 ≤ n → Erdos70.OrdinalCardinalRamsey3 ((Cardinal.aleph 1).ord : Ordinal.{0}) (Ordinal.omega0 * 2 + 1 : Ordinal.{0}) n)) (hs : (∀ (β : Ordinal.{0}) (n : ℕ), Ordinal.omega0 * 2 + 1 < β → β.card ≤ Cardinal.aleph0 → 4 ≤ n → Erdos70.OrdinalCardinalRamsey3 (Cardinal.aleph 1).ord β n)) : (∀ (β : Ordinal.{0}) (n : ℕ), ω < β → β.card ≤ Cardinal.aleph0 → 4 ≤ n → (β ≤ ω * 2 → 5 ≤ n) → Erdos70.OrdinalCardinalRamsey3 (Cardinal.aleph 1).ord β n) :=
  core_H2omega1_of (Hopen_of_parts hb hs)

/- ### Limit-ordinal transfer: an arbitrary source order `B` with no maximum

`transfer_core` above needs the red type to be `β + ω`, because `orientation` must be applied
on a linear order with `NoMaxOrder` and `Nonempty`.  The `+ ω` shift is pure technical padding:
the transfer only needs (i) a linear order `B` with no maximum, (ii) an order embedding of
`β.ToType` into `B`, and (iii) the ordinal partition relation at the *type of* `B`.  Formulating
it this way means that when `β` is itself a limit ordinal (e.g. `β = ω·2`, or any `β ≤ ω·2`
for the region-(ii) corollary below) we can take `B := β.ToType` and drop the shift. -/

/-- **Core transfer step, general source order.**  Let `B` be a linear order with no maximum
and at least one point, `e₀ : β.ToType ↪o B` an order embedding, and assume the ordinal
partition relation `ω₁ → (typeLT B, N)³₂`.  Then `𝔠 → (β, n)³₂`, provided `N` is at least the
finite Ramsey bound for `(n+1)`-tuples and `4 ≤ n`.

This is `transfer_core` with the `β + ω` padding replaced by an abstract `B`; instantiating
`B := (β + ω).ToType` recovers the old statement verbatim (see
`transfer_core_of_omega_shift`), and instantiating `B := β.ToType` for a *limit* ordinal `β`
removes the padding altogether (`transfer_core_omega2` below, or `transfer_core_gen` directly
with `e₀ := OrderEmbedding.refl`). -/
theorem transfer_core_gen (B : Type) [LinearOrder B] [WellFoundedLT B] [NoMaxOrder B]
    [Nonempty B] (β : Ordinal.{0}) (n N : ℕ) (hn : 4 ≤ n)
    (hN : ∀ color : Fin N → Fin N → Fin N → Fin 3,
      ∃ e : Fin (n + 1) ↪o Fin N, ∃ c : Fin 3,
        ∀ i j k : Fin (n + 1), i < j → j < k → color (e i) (e j) (e k) = c)
    (e₀ : β.ToType ↪o B)
    (hord : Erdos70.OrdinalCardinalRamsey3 (Cardinal.aleph 1).ord
      (Ordinal.type (· < · : B → B → Prop)) N) :
    Erdos70.RealCardinalRamsey3 β n := by
  classical
  intro r hs
  let A := (Cardinal.aleph 1).ord.ToType
  have hcard : #A ≤ #ℝ := by
    change #((Cardinal.aleph 1).ord.ToType) ≤ #ℝ
    simpa [Cardinal.mk_toType, Cardinal.mk_real] using Cardinal.aleph_one_le_continuum
  obtain ⟨f⟩ := (Cardinal.le_def A ℝ).mp hcard
  let monotone (x y z : A) : Prop :=
    ∀ a ∈ ({x, y, z} : Set A), ∀ b ∈ ({x, y, z} : Set A), ∀ c ∈ ({x, y, z} : Set A),
      a < b → b < c → (f a < f b ∧ f b < f c) ∨ (f c < f b ∧ f b < f a)
  let p (x y z : A) : Prop := r (f x) (f y) (f z) ∧ r (-f x) (-f y) (-f z) ∧ monotone x y z
  have hp : ∀ x y z, x ≠ y → y ≠ z → x ≠ z →
      (p x y z ↔ p y x z) ∧ (p x y z ↔ p x z y) := by
    intro x y z hxy hyz hxz
    have h := hs (f x) (f y) (f z) (f.injective.ne hxy) (f.injective.ne hyz) (f.injective.ne hxz)
    have h' := hs (-f x) (-f y) (-f z) (neg_injective.ne (f.injective.ne hxy))
      (neg_injective.ne (f.injective.ne hyz)) (neg_injective.ne (f.injective.ne hxz))
    exact ⟨and_congr h.1 (and_congr h'.1 (by unfold monotone; rw [Set.insert_comm x y])),
      and_congr h.2 (and_congr h'.2 (by unfold monotone; rw [Set.pair_comm y z]))⟩
  rcases hord p hp with ⟨s, htype, hred⟩ | ⟨s, hsize, hblue⟩
  · left
    have htype' : typeLT B = typeLT s := htype.symm
    obtain ⟨e⟩ := Ordinal.type_eq.mp htype'
    have strict : ∀ x y : B, x < y → (e x : A) < e y :=
      fun _ _ hxy => e.map_rel_iff.mpr hxy
    have hr : ∀ x y z : B, x ≠ y → y ≠ z → x ≠ z → p (e x) (e y) (e z) := by
      intro x y z hxy hyz hxz
      exact hred (e x).2 (e y).2 (e z).2
        (Subtype.val_injective.ne (e.injective.ne hxy))
        (Subtype.val_injective.ne (e.injective.ne hyz))
        (Subtype.val_injective.ne (e.injective.ne hxz))
    obtain hinc | hdec := orientation (fun x : B => f (e x)) (by
      intro x y z hxy hyz
      exact (hr x y z hxy.ne hyz.ne (hxy.trans hyz).ne).2.2
        _ (by simp) _ (by simp) _ (by simp) (strict x y hxy) (strict y z hyz))
    · let emb : β.ToType ↪o ℝ :=
        OrderEmbedding.ofStrictMono (fun y : β.ToType => f (e (e₀ y)))
          (fun y₁ y₂ hy => hinc (e₀.strictMono hy))
      refine ⟨emb, ?_⟩
      rintro _ ⟨y₁, rfl⟩ _ ⟨y₂, rfl⟩ _ ⟨y₃, rfl⟩ h₁ h₂ h₃
      exact (hr (e₀ y₁) (e₀ y₂) (e₀ y₃)
        (fun h => h₁ (congrArg (fun z => f (e z)) h))
        (fun h => h₂ (congrArg (fun z => f (e z)) h))
        (fun h => h₃ (congrArg (fun z => f (e z)) h))).1
    · let emb : β.ToType ↪o ℝ :=
        OrderEmbedding.ofStrictMono (fun y : β.ToType => -f (e (e₀ y)))
          (fun y₁ y₂ hy => neg_lt_neg (hdec (e₀.strictMono hy)))
      refine ⟨emb, ?_⟩
      rintro _ ⟨y₁, rfl⟩ _ ⟨y₂, rfl⟩ _ ⟨y₃, rfl⟩ h₁ h₂ h₃
      exact (hr (e₀ y₁) (e₀ y₂) (e₀ y₃)
        (fun h => h₁ (congrArg (fun z => -f (e z)) h))
        (fun h => h₂ (congrArg (fun z => -f (e z)) h))
        (fun h => h₃ (congrArg (fun z => -f (e z)) h))).2.1
  · right
    obtain ⟨t, hts, htc⟩ := Cardinal.mk_set_eq_nat_iff_finset.mp hsize
    let g := t.orderEmbOfFin htc
    have hg (i : Fin N) : g i ∈ s := by
      rw [← hts]
      exact t.orderEmbOfFin_mem htc i
    let color (i j k : Fin N) : Fin 3 :=
      if ¬ r (f (g i)) (f (g j)) (f (g k)) then 0
      else if ¬ r (-f (g i)) (-f (g j)) (-f (g k)) then 1 else 2
    obtain ⟨e, c, he⟩ := hN color
    let u (i : Fin (n + 1)) : A := g (e i)
    have hu : Function.Injective u := g.injective.comp e.injective
    have blueRange (v : Fin (n + 1) → ℝ) (hv : Function.Injective v)
        (hb : ∀ i j k : Fin (n + 1), i < j → j < k → ¬ r (v i) (v j) (v k)) :
        ∃ t : Set ℝ, #t = n ∧ t.Triplewise (fun x y z => ¬ r x y z) := by
      let inc : Fin n ↪o Fin (n + 1) := Fin.castLEOrderEmb (by omega)
      let w := v ∘ inc
      refine ⟨Set.range w, range_card _ w (hv.comp inc.injective), ?_⟩
      have hsym : ∀ i j k : Fin n, i ≠ j → j ≠ k → i ≠ k →
          ((¬ r (w i) (w j) (w k)) ↔ ¬ r (w j) (w i) (w k)) ∧
          ((¬ r (w i) (w j) (w k)) ↔ ¬ r (w i) (w k) (w j)) := by
        intro i j k hij hjk hik
        have inj := hv.comp inc.injective
        have h := hs (w i) (w j) (w k) (inj.ne hij) (inj.ne hjk) (inj.ne hik)
        exact ⟨not_congr h.1, not_congr h.2⟩
      have hall := triplewise_of_sorted _ hsym Set.univ
        (fun i _ j _ k _ hij hjk => hb _ _ _ (inc.strictMono hij) (inc.strictMono hjk))
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _ ⟨k, rfl⟩ hij hjk hik
      exact hall (Set.mem_univ i) (Set.mem_univ j) (Set.mem_univ k)
        (ne_of_apply_ne _ hij) (ne_of_apply_ne _ hjk) (ne_of_apply_ne _ hik)
    fin_cases c
    · apply blueRange (f ∘ u) (f.injective.comp hu)
      intro i j k hij hjk hr
      have h := he i j k hij hjk
      change (if ¬ r (f (u i)) (f (u j)) (f (u k)) then (0 : Fin 3)
        else if ¬ r (-f (u i)) (-f (u j)) (-f (u k)) then 1 else 2) = 0 at h
      change r (f (u i)) (f (u j)) (f (u k)) at hr
      by_cases hr' : r (-f (u i)) (-f (u j)) (-f (u k)) <;> simp [hr, hr'] at h
    · apply blueRange (fun i => -f (u i)) (neg_injective.comp (f.injective.comp hu))
      intro i j k hij hjk hr
      have h := he i j k hij hjk
      change (if ¬ r (f (u i)) (f (u j)) (f (u k)) then (0 : Fin 3)
        else if ¬ r (-f (u i)) (-f (u j)) (-f (u k)) then 1 else 2) = 1 at h
      by_cases hr' : r (f (u i)) (f (u j)) (f (u k)) <;> simp [hr, hr'] at h
    · obtain ⟨i, j, k, hij, hjk, hmono⟩ :=
        monotone_triple_gen (by omega) (f ∘ u) (f.injective.comp hu)
      have h := he i j k hij hjk
      change (if ¬ r (f (u i)) (f (u j)) (f (u k)) then (0 : Fin 3)
        else if ¬ r (-f (u i)) (-f (u j)) (-f (u k)) then 1 else 2) = 2 at h
      have hr : r (f (u i)) (f (u j)) (f (u k)) := by
        by_contra hn
        simp [hn] at h
      have hr' : r (-f (u i)) (-f (u j)) (-f (u k)) := by
        by_contra hn
        simp [hr, hn] at h
      exfalso
      have hnot := hblue (hg (e i)) (hg (e j)) (hg (e k))
        (hu.ne hij.ne) (hu.ne hjk.ne) (hu.ne (hij.trans hjk).ne)
      apply hnot
      refine ⟨hr, hr', ?_⟩
      intro a ha b hb c hc hab hbc
      -- Every increasing enumeration of these three points has the same middle point.
      have h₁ : u i < u j := g.strictMono (e.strictMono hij)
      have h₂ : u j < u k := g.strictMono (e.strictMono hjk)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb hc
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
        rcases hc with rfl | rfl | rfl <;> first | exact hmono | (exfalso; order)

/-- `ω·2` is a successor-prelimit ordinal (it is `ω + ω`). -/
theorem isSuccPrelimit_omega0_mul_two : Order.IsSuccPrelimit (Ordinal.omega0 * 2 : Ordinal) := by
  rw [Ordinal.mul_two]
  exact (Ordinal.isSuccLimit_add_iff.mpr (Or.inl Ordinal.isSuccLimit_omega0)).isSuccPrelimit

/-- **Region (ii) transfer at `ω·2`.**  If `ω₁ → (ω·2, N)³₂` holds for every `N`, then
`𝔠 → (β, n)³₂` for every `β ≤ ω·2` and every `n ≥ 4`.  Here the source order is
`B := (ω·2).ToType`, a limit ordinal type, so `transfer_core_gen` applies with *no* `+ ω`
padding; the embedding `β.ToType ↪o (ω·2).ToType` comes from `β ≤ ω·2`. -/
theorem transfer_core_omega2 (β : Ordinal.{0}) (n N : ℕ) (hn : 4 ≤ n)
    (hN : ∀ color : Fin N → Fin N → Fin N → Fin 3,
      ∃ e : Fin (n + 1) ↪o Fin N, ∃ c : Fin 3,
        ∀ i j k : Fin (n + 1), i < j → j < k → color (e i) (e j) (e k) = c)
    (hβ : β ≤ Ordinal.omega0 * 2)
    (hord : Erdos70.OrdinalCardinalRamsey3 (Cardinal.aleph 1).ord
      (Ordinal.omega0 * 2 : Ordinal.{0}) N) :
    Erdos70.RealCardinalRamsey3 β n := by
  haveI : NoMaxOrder (Ordinal.omega0 * 2).ToType :=
    Ordinal.isSuccPrelimit_type_lt_iff.mp
      ((Ordinal.type_toType (Ordinal.omega0 * 2)).symm ▸ isSuccPrelimit_omega0_mul_two)
  haveI : Nonempty (Ordinal.omega0 * 2).ToType := by
    rw [Ordinal.nonempty_toType_iff]
    exact ne_of_gt (Ordinal.omega0_pos.trans_le
      (Ordinal.le_mul_left Ordinal.omega0 (by norm_num)))
  obtain ⟨e₀⟩ := toType_orderEmbedding hβ
  refine transfer_core_gen (Ordinal.omega0 * 2).ToType β n N hn hN e₀ ?_
  simpa using hord

/-- **The corollary wanted by the assembly**: from the in-print hypothesis
`ω₁ → (ω·2, N)³₂` for all `N ≥ 4` we get the whole region `β ≤ ω·2` of the target at every
blue size `n ≥ 4`. -/
theorem real_omega2_all_n_of_ordinal
    (h : ∀ N : ℕ, 4 ≤ N → Erdos70.OrdinalCardinalRamsey3 (Cardinal.aleph 1).ord
      (Ordinal.omega0 * 2 : Ordinal.{0}) N) :
    ∀ (β : Ordinal.{0}) (n : ℕ), β ≤ Ordinal.omega0 * 2 → 4 ≤ n →
      Erdos70.RealCardinalRamsey3 β n := by
  intro β n hβ hn
  obtain ⟨N, hN⟩ := finite_ramsey_triples (n + 1)
  have hN4 : 4 ≤ N := by
    obtain ⟨e, -, -⟩ := hN (fun _ _ _ => (0 : Fin 3))
    have hle := Fintype.card_le_of_injective e e.injective
    simp at hle
    omega
  exact transfer_core_omega2 β n N hn hN hβ (h N hN4)

/-- Same conclusion with **no lower bound on the blue size** beyond `2 ≤ n`: for `n ≤ 4`
`real_ramsey_blue_mono` reduces to the case `n = 4`, and above it the previous corollary
applies.  (So together with `omega2_le` the whole `β ≤ ω·2` region is available at every
`n ≥ 2`, uniformly from the in-print `ω₁ → (ω·2, N)³₂`.) -/
theorem real_omega2_all_n
    (h : ∀ N : ℕ, 4 ≤ N → Erdos70.OrdinalCardinalRamsey3 (Cardinal.aleph 1).ord
      (Ordinal.omega0 * 2 : Ordinal.{0}) N) :
    ∀ (β : Ordinal.{0}) (n : ℕ), β ≤ Ordinal.omega0 * 2 → 2 ≤ n →
      Erdos70.RealCardinalRamsey3 β n := by
  intro β n hβ hn
  by_cases h4 : n ≤ 4
  · exact real_ramsey_blue_mono (real_omega2_all_n_of_ordinal h β 4 hβ le_rfl) h4
  · exact real_omega2_all_n_of_ordinal h β n hβ (by omega)

end OMA.Erdos70Lane
/-- REDUCTION: the target follows from the two named premises — the published boundary
`ω₁ → (ω·2+1, n)³₂` (`n ≥ 4`) and the open region `β ≥ ω·2+2`.  Every unproved step is one of
the two premises; this file contains no placeholders. -/
theorem solution_of :
    (∀ (n : ℕ), 4 ≤ n → Erdos70.OrdinalCardinalRamsey3 ((Cardinal.aleph 1).ord : Ordinal.{0}) (Ordinal.omega0 * 2 + 1 : Ordinal.{0}) n) → (∀ (β : Ordinal.{0}) (n : ℕ), Ordinal.omega0 * 2 + 1 < β → β.card ≤ Cardinal.aleph0 → 4 ≤ n → Erdos70.OrdinalCardinalRamsey3 (Cardinal.aleph 1).ord β n) →
      type_of% @Erdos70.erdos_70 := by
  intro hb hs
  intro β n hβ hn
  by_cases h3 : n ≤ 3
  · exact OMA.Erdos70Lane.trivial_n_le_three β n hβ hn h3
  · by_cases hle : β ≤ Ordinal.omega0
    · exact OMA.Erdos70Lane.small_case β hle n hn
    · by_cases hbig : β ≤ Ordinal.omega0 * 2
      · exact OMA.Erdos70Lane.real_omega2_all_n
          (OMA.Erdos70Lane.ordinal_omega2_all_n hb) β n hbig hn
      · have hω : Ordinal.omega0 < β := not_le.mp hle
        exact OMA.Erdos70Lane.transfer_omega1
          (OMA.Erdos70Lane.core_H2omega1_of_hyp hb hs) β n hω hβ (by omega)
namespace OMA.R_Erdos70_erdos_70_R2


/-- H1 (in print): `ω₁ → (ω·2+1, n)³₂` for every `n ≥ 4` — Jones 2008 (PAMS 136) for `n = 4`,
Jones 2018 (PAMS 146) for all `n`. Formalization, not new mathematics. -/
def H1 : Prop := (∀ (n : ℕ), 4 ≤ n → Erdos70.OrdinalCardinalRamsey3 ((Cardinal.aleph 1).ord : Ordinal.{0}) (Ordinal.omega0 * 2 + 1 : Ordinal.{0}) n)

/-- H2 (open): `ω₁ → (β, n)³₂` for every countable `β ≥ ω·2+2` and every `n ≥ 4`.
`β = ω·2+2`, `n = 4` is Jones 2000 (EJC 7 #R24) Question 3, still open. -/
def H2 : Prop := (∀ (β : Ordinal.{0}) (n : ℕ), Ordinal.omega0 * 2 + 1 < β → β.card ≤ Cardinal.aleph0 → 4 ≤ n → Erdos70.OrdinalCardinalRamsey3 (Cardinal.aleph 1).ord β n)

theorem main : H1 → H2 → type_of% @Erdos70.erdos_70 :=
  fun h1 h2 => solution_of h1 h2

end OMA.R_Erdos70_erdos_70_R2

