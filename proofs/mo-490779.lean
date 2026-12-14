/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @jeremyfo (upstream commit 613930d644760974d07ad07a3e43ddc3a2c95e40).
Proof from @bufoproover (PR #187542, commit c7e797976492451ff7395d417c3c285e44c385d4).
Source: https://github.com/bufoproover/open-math-agents/blob/c7e797976492451ff7395d417c3c285e44c385d4/proofs/mo-490779.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_mo_490779

namespace OMA.CZExample

open Set Filter TopologicalSpace OMA.S_mo_490779

universe u

abbrev E := ℕ ↪ ℝ

inductive P : Type u
  | col : ℝ → P
  | row : ℕ → E → P
  | dot : ℕ → E → ℕ → P

open P

theorem tail (m : ℕ) : ∀ᶠ k in ↑(hyperfilter ℕ), m ≤ k :=
  Nat.hyperfilter_le_atTop (eventually_ge_atTop m)

theorem avoid (e : E) (b : ℝ) : ∀ᶠ k in ↑(hyperfilter ℕ), e k ≠ b := by
  by_cases h : ∃ j, e j = b
  · obtain ⟨j, rfl⟩ := h
    filter_upwards [tail (j + 1)] with k hk
    exact fun h => by have := e.injective h; omega
  · exact Eventually.of_forall fun k hk => h ⟨k, hk⟩

def Open (U : Set P) : Prop :=
  (∀ n e, row n e ∈ U → ∀ᶠ k in ↑(hyperfilter ℕ), dot n e k ∈ U) ∧
  (∀ b, col b ∈ U → ∃ m : ℕ, ∀ n e k, m ≤ n → e k = b → dot n e k ∈ U)

instance : TopologicalSpace P where
  IsOpen := Open
  isOpen_univ := ⟨fun _ _ _ => Eventually.of_forall fun _ => trivial,
    fun _ _ => ⟨0, fun _ _ _ _ _ => trivial⟩⟩
  isOpen_inter := by
    intro U V hU hV
    exact ⟨fun n e h => (hU.1 n e h.1).and (hV.1 n e h.2), fun b h => by
      obtain ⟨i, hi⟩ := hU.2 b h.1
      obtain ⟨j, hj⟩ := hV.2 b h.2
      exact ⟨max i j, fun n e k hn he =>
        ⟨hi n e k (le_trans (le_max_left _ _) hn) he,
          hj n e k (le_trans (le_max_right _ _) hn) he⟩⟩⟩
  isOpen_sUnion := by
    intro S hS
    constructor
    · intro n e h
      obtain ⟨U, hU, hu⟩ := mem_sUnion.mp h
      exact ((hS U hU).1 n e hu).mono fun k hk => mem_sUnion.mpr ⟨U, hU, hk⟩
    · intro b h
      obtain ⟨U, hU, hu⟩ := mem_sUnion.mp h
      obtain ⟨m, hm⟩ := (hS U hU).2 b hu
      exact ⟨m, fun n e k hn he => mem_sUnion.mpr ⟨U, hU, hm n e k hn he⟩⟩

theorem closed {U : Set P} (h : Open Uᶜ) : IsClosed U := ⟨h⟩

theorem clopen {U : Set P}
    (hr : ∀ n e, ∀ᶠ k in ↑(hyperfilter ℕ), (dot n e k ∈ U ↔ row n e ∈ U))
    (hc : ∀ b, ∃ m : ℕ, ∀ n e k, m ≤ n → e k = b → (dot n e k ∈ U ↔ col b ∈ U)) :
    IsClopen U := by
  refine ⟨closed ?_, ?_⟩
  · refine ⟨fun n e h => (hr n e).mono fun _ hk hd => h (hk.mp hd), ?_⟩
    intro b h
    obtain ⟨m, hm⟩ := hc b
    exact ⟨m, fun n e k hn he hd => h ((hm n e k hn he).mp hd)⟩
  · change Open U
    refine ⟨fun n e h => (hr n e).mono fun _ hk => hk.mpr h, ?_⟩
    intro b h
    obtain ⟨m, hm⟩ := hc b
    exact ⟨m, fun n e k hn he => (hm n e k hn he).mpr h⟩

def box (n : ℕ) (e : E) (S : Set ℕ) : Set P := {p | match p with
  | col _ => False
  | row i f => i = n ∧ f = e
  | dot i f k => i = n ∧ f = e ∧ k ∈ S}

theorem box_clopen (n : ℕ) (e : E) {S : Set ℕ} (hS : S ∈ (hyperfilter ℕ : Filter ℕ)) : IsClopen (box n e S) := by
  apply clopen
  · intro i f
    filter_upwards [hS] with k hk
    show (i = n ∧ f = e ∧ k ∈ S) ↔ (i = n ∧ f = e)
    simp [hk]
  · exact fun b => ⟨n + 1, fun i f k hi _ => by
      show (i = n ∧ f = e ∧ k ∈ S) ↔ False
      have : i ≠ n := by omega
      simp [this]⟩

def stalk (b : ℝ) (m : ℕ) : Set P := {p | match p with
  | col a => a = b
  | row _ _ => False
  | dot n e k => m ≤ n ∧ e k = b}

theorem stalk_clopen (b : ℝ) (m : ℕ) : IsClopen (stalk b m) := by
  apply clopen
  · intro n e
    filter_upwards [avoid e b] with k hk
    show (m ≤ n ∧ e k = b) ↔ False
    simp [hk]
  · exact fun a => ⟨m, fun n e k hn he => by
      show (m ≤ n ∧ e k = b) ↔ a = b
      simp [hn, he]⟩

def dotSlice (A : Set P) (n k : ℕ) : Set P := {p | match p with
  | dot i _ j => i = n ∧ j = k ∧ p ∈ A
  | _ => False}

theorem dotSlice_clopen (A : Set P) (n k : ℕ) : IsClopen (dotSlice A n k) := by
  apply clopen
  · intro i f
    filter_upwards [tail (k + 1)] with j hj
    have : j ≠ k := by omega
    simp [dotSlice, this]
  · intro b
    refine ⟨n + 1, fun i f j hi _ => ?_⟩
    have : i ≠ n := by omega
    simp [dotSlice, this]

theorem dot_clopen (n : ℕ) (e : E) (k : ℕ) : IsClopen ({dot n e k} : Set P) := by
  convert dotSlice_clopen {dot n e k} n k using 1
  ext p
  cases p <;> simp [dotSlice]
  aesop

theorem basis : IsTopologicalBasis {U : Set P | IsClopen U} := by
  apply isTopologicalBasis_of_isOpen_of_nhds (fun _ h => IsClopen.isOpen h)
  intro p U hp hU
  change Open U at hU
  cases p with
  | col b =>
    obtain ⟨m, hm⟩ := hU.2 b hp
    refine ⟨stalk b m, stalk_clopen b m, rfl, ?_⟩
    intro p h
    cases p with
    | col a => change a = b at h; simpa [h]
    | row _ _ => exact False.elim h
    | dot n e k => exact hm n e k h.1 h.2
  | row n e =>
    refine ⟨box n e {k | dot n e k ∈ U}, box_clopen n e (hU.1 n e hp), ⟨rfl, rfl⟩, ?_⟩
    intro p h
    cases p with
    | col _ => exact False.elim h
    | row i f => obtain ⟨rfl, rfl⟩ := h; exact hp
    | dot i f k => obtain ⟨rfl, rfl, hk⟩ := h; exact hk
  | dot n e k => exact ⟨_, dot_clopen n e k, rfl, singleton_subset_iff.mpr hp⟩

instance : T1Space P where
  t1 p := by
    apply closed
    cases p with
    | col b => exact ⟨fun _ _ _ => Eventually.of_forall fun _ => by simp,
        fun _ _ => ⟨0, fun _ _ _ _ _ => by simp⟩⟩
    | row n e => exact ⟨fun _ _ _ => Eventually.of_forall fun _ => by simp,
        fun _ _ => ⟨0, fun _ _ _ _ _ => by simp⟩⟩
    | dot n e k => exact (dot_clopen n e k).1.isOpen_compl

instance : T35Space P := (t35Space_iff P).mpr
  ⟨inferInstance, CompletelyRegularSpace.of_isTopologicalBasis_clopens basis⟩

theorem not_normal : ¬ NormalSpace P.{u} := by
  intro h
  have hc : IsClosed (range (col : ℝ → P.{u})) := closed
    ⟨fun _ _ _ => Eventually.of_forall fun _ => by simp,
      fun b hb => False.elim (hb ⟨b, rfl⟩)⟩
  have hr : IsClosed (range (fun ne : ℕ × E => (row ne.1 ne.2 : P.{u}))) := closed
    ⟨fun n e hr => False.elim (hr ⟨(n,e), rfl⟩), fun _ _ => ⟨0, fun _ _ _ _ _ => by simp⟩⟩
  have hd : Disjoint (range (col : ℝ → P.{u})) (range (fun ne : ℕ × E => row ne.1 ne.2)) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨b,rfl⟩ ⟨⟨n,e⟩, hh⟩
    cases hh
  obtain ⟨U, V, hU, hV, hCU, hRV, hUV⟩ := @normal_separation P.{u} _ h _ _ hc hr hd
  change Open U at hU
  change Open V at hV
  choose m hm using fun b : ℝ => hU.2 b (hCU ⟨b,rfl⟩)
  let D (n : ℕ) : Set ℝ := {b | m b ≤ n}
  have hinf : ∃ n, (D n).Infinite := by
    by_contra! hf
    have heq : (⋃ n, D n) = (univ : Set ℝ) := by
      ext b
      exact ⟨fun _ => trivial, fun _ => mem_iUnion.mpr ⟨m b, show m b ≤ m b from le_rfl⟩⟩
    have hcount := Set.countable_iUnion (fun n => (hf n).countable)
    rw [heq] at hcount
    exact not_countable (Set.countable_univ_iff.mp hcount)
  obtain ⟨n, hn⟩ := hinf
  let f := Set.Infinite.natEmbedding (D n) hn
  let e : E := ⟨fun k => (f k).val, fun _ _ he => f.injective (Subtype.ext he)⟩
  have hv := hV.1 n e (hRV ⟨(n,e),rfl⟩)
  obtain ⟨k,hk⟩ := hv.exists
  exact Set.disjoint_left.mp hUV (hm (e k) n e k (f k).property rfl) hk

theorem zero_of_clopen {S : Set P} (hS : IsClopen S) : IsZeroSet S := by
  classical
  refine ⟨⟨Sᶜ.indicator (fun _ => (1 : ℝ)), hS.compl.continuous_indicator continuous_const⟩, ?_⟩
  ext p
  by_cases hp : p ∈ S <;> simp [hp]

theorem decay_pos (n : ℕ) : 0 < (1 / 2 : ℝ) ^ n := pow_pos (by norm_num) _

theorem decay_lim : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (nhds 0) :=
  tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num)

def rowSlice (A : Set P) (n : ℕ) : Set P := {p | match p with
  | row i _ => i = n ∧ p ∈ A
  | _ => False}

theorem row_zero (A : Set P) (n : ℕ) : IsZeroSet (rowSlice A n) := by
  classical
  let decay (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n
  let R (i : ℕ) (e : E) : Prop := i = n ∧ row i e ∈ A
  let f : P → ℝ := fun p => match p with
    | col _ => 1
    | row i e => if R i e then 0 else 1
    | dot i e k => if R i e then decay k else 1
  have hf : Continuous f := by
    apply continuous_def.mpr
    intro V hV
    change Open (f ⁻¹' V)
    constructor
    · intro i e hi
      by_cases h : R i e
      · have h0 : (0 : ℝ) ∈ V := by simpa [f, h] using hi
        have hev : ∀ᶠ k in atTop, decay k ∈ V := decay_lim (hV.mem_nhds h0)
        filter_upwards [Nat.hyperfilter_le_atTop hev] with k hk
        simpa [f, h] using hk
      · exact Eventually.of_forall fun k => by simpa [f, h] using hi
    · intro b hb
      refine ⟨n+1, fun i e k hi _ => ?_⟩
      have hn : ¬ R i e := fun h => by have := h.1; omega
      simpa [f, hn] using hb
  refine ⟨⟨f,hf⟩, ?_⟩
  ext p
  change (p ∈ rowSlice A n) ↔ f p = 0
  cases p with
  | col => simp [rowSlice, f]
  | row i e =>
    change R i e ↔ (if R i e then (0 : ℝ) else 1) = 0
    by_cases h : R i e <;> simp [h]
  | dot i e k =>
    have hk : decay k ≠ 0 := (decay_pos k).ne'
    by_cases h : R i e <;> simp [rowSlice, f, h, hk]

def colSlice (A : Set P) : Set P := {p | match p with
  | col _ => p ∈ A
  | _ => False}

def extendCols (A : Set P) : Set P := {p | match p with
  | col b => col b ∈ A
  | row _ e => ∀ᶠ k in ↑(hyperfilter ℕ), col (e k) ∈ A
  | dot _ e k => col (e k) ∈ A}

theorem extendCols_clopen (A : Set P) : IsClopen (extendCols A) := by
  apply clopen
  · intro n e
    obtain h | h := (hyperfilter ℕ).em (fun k => col (e k) ∈ A)
    · exact h.mono fun k hk => iff_of_true hk h
    · have hn : ¬ (∀ᶠ k in ↑(hyperfilter ℕ), col (e k) ∈ A) := Ultrafilter.eventually_not.mp h
      exact h.mono fun k hk => iff_of_false hk hn
  · exact fun b => ⟨0, fun n e k _ he => by simp [extendCols, he]⟩

theorem col_zero (A : Set P) : IsZeroSet (colSlice A) := by
  classical
  let decay (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n
  let f : P → ℝ := fun p => match p with
    | col _ => 0
    | row n _ | dot n _ _ => decay n
  have hf : Continuous f := by
    apply continuous_def.mpr
    intro V hV
    change Open (f ⁻¹' V)
    constructor
    · exact fun n e h => Eventually.of_forall fun _ => h
    · intro b hb
      have hev : ∀ᶠ n in atTop, decay n ∈ V := decay_lim (hV.mem_nhds hb)
      obtain ⟨m, hm⟩ := eventually_atTop.mp hev
      exact ⟨m, fun n e k hn _ => hm n hn⟩
  let C := extendCols A
  let g := Cᶜ.indicator (fun _ : P => (1 : ℝ))
  have hg : Continuous g := (extendCols_clopen A).compl.continuous_indicator continuous_const
  refine ⟨⟨f + g, hf.add hg⟩, ?_⟩
  ext p
  change p ∈ colSlice A ↔ f p + g p = 0
  have hgn : 0 ≤ g p := by
    by_cases hp : p ∈ C <;> simp [g, hp]
  cases p with
  | col b =>
    have he : col b ∈ C ↔ col b ∈ A := Iff.rfl
    by_cases hb : col b ∈ A <;> simp [colSlice, f, g, he, hb]
  | row n e =>
    have hp : 0 < f (row n e) := decay_pos n
    exact iff_of_false (by simp [colSlice]) (ne_of_gt (add_pos_of_pos_of_nonneg hp hgn))
  | dot n e k =>
    have hp : 0 < f (dot n e k) := decay_pos n
    exact iff_of_false (by simp [colSlice]) (ne_of_gt (add_pos_of_pos_of_nonneg hp hgn))

def slice (A : Set P) : ℕ → ℕ → Set P
  | 0, _ => colSlice A
  | n+1, 0 => rowSlice A n
  | n+1, k+1 => dotSlice A n k

theorem slice_zero (A : Set P) (n k : ℕ) : IsZeroSet (slice A n k) := by
  cases n with
  | zero => exact col_zero A
  | succ n =>
    cases k with
    | zero => exact row_zero A n
    | succ k => exact zero_of_clopen (dotSlice_clopen A n k)

theorem slice_cover (A : Set P) : A = ⋃ j : ℕ, slice A j.unpair.1 j.unpair.2 := by
  apply Subset.antisymm
  · intro p hp
    have aux (n k : ℕ) (h : p ∈ slice A n k) : p ∈ ⋃ j : ℕ, slice A j.unpair.1 j.unpair.2 :=
      mem_iUnion.mpr ⟨Nat.pair n k, by simpa using h⟩
    cases p with
    | col b => exact aux 0 0 hp
    | row n e => exact aux (n+1) 0 ⟨rfl, hp⟩
    | dot n e k => exact aux (n+1) (k+1) ⟨rfl, rfl, hp⟩
  · intro p hp
    obtain ⟨j,hj⟩ := mem_iUnion.mp hp
    clear hp
    generalize j.unpair.1 = n at hj
    generalize j.unpair.2 = k at hj
    cases n <;> cases k <;> cases p <;> simp_all [slice, colSlice, rowSlice, dotSlice] <;> aesop

theorem allCZ (A : Set P) : IsCZSet A :=
  ⟨fun j => slice A j.unpair.1 j.unpair.2, fun j => slice Aᶜ j.unpair.1 j.unpair.2,
   fun _ => slice_zero A _ _, fun _ => slice_zero Aᶜ _ _, slice_cover A, slice_cover Aᶜ⟩

end OMA.CZExample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_490779.main) := by
  intro h
  exact OMA.CZExample.not_normal (h OMA.CZExample.P fun A _ => OMA.CZExample.allCZ A)